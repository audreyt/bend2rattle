// A kernel for each function that the source calls with `!`: WGSL that runs the
// call on a GPU as a queue of tasks. It gives the answer of wasm or an error, and a
// function that it cannot do that for is refused with the reason.
import type { IrExpr, IrModule } from "./ir.ts";
import { Names, zeros, type Env } from "./gpu_expr.ts";
import { Flat } from "./gpu_flat.ts";
import { Refused, refuse } from "./gpu_layout.ts";
import { planKernel } from "./gpu_plan.ts";
import { Segments } from "./gpu_segments.ts";
import { walk } from "./gpu_terms.ts";
import { HDR, STACK, shader, TASK_HEAD } from "./gpu_wgsl.ts";

export interface GpuKernel {
  /** shortName of the function after `!` */
  readonly fn: string;
  readonly wgsl: string;
  readonly layout: {
    readonly args: number;
    readonly answer: number;
    readonly task: number;
    readonly node: number;
    readonly heap: boolean;
    readonly heapOut: boolean;
    readonly shadow: boolean;
  };
  /** It computes with F32, whose last digit may differ on a GPU. */
  readonly approximate: boolean;
}

function kernel(ir: IrModule, fn: string): GpuKernel {
  const plan = planKernel(ir, fn);
  const names = new Names();
  const flat = new Flat(plan, names);
  const functions = [...plan.defs.values()].filter((p) => !p.pauses).flatMap((p) => flat.write(p));
  const segments = new Segments(plan, names);
  const { def } = plan.root;
  // The first task is the call itself, with the arguments as the host lays them out.
  const env: Env = new Map(def.params.map((p) => [p.rustName, zeros(plan.layout.width(p.type))]));
  const call: IrExpr = { kind: "Call", fn: def.shortName, args: def.params.map((p) => ({ kind: "Var", name: p.rustName })) };
  segments.entry(call, env);
  segments.finish();
  const { entries, frames, forks } = segments;
  for (const [name, need] of frames) {
    if (need > STACK) refuse(`a task needs ${need} words of stack (${name}), more than the ${STACK} of a lane`);
  }
  const root = entries[0]!;
  const task = TASK_HEAD + Math.max(1, ...entries.map((e) => e.args));
  const widest = Math.max(0, ...frames.values());
  // Room for the stack of a fork that is one call below the first frame; a deeper one takes more nodes.
  const node = Math.max(root.answer, HDR + widest + Math.max(0, ...forks.map((f) => f.answers + frames.get(f.frame)!)));
  const ret = Math.max(1, ...entries.map((e) => e.answer), ...[...plan.defs.values()].filter((p) => p.pauses).map((p) => plan.layout.width(p.def.returnType)));
  const { heap, arrays, nodes } = plan.layout;
  const heapOut = heap && (def.params.some((p) => plan.layout.hasArray(p.type)) || plan.layout.hasHeap(def.returnType));
  return {
    fn,
    wgsl: shader({
      fn, heap, arrays, nodes, loops: segments.hasLoops, approximate: plan.approximate, elementary: plan.elementary,
      natDiv: plan.natDiv, task, node, ret, frames, entries, segments: segments.segs, functions,
    }),
    layout: { args: root.args, answer: root.answer, task, node, heap, heapOut, shadow: arrays },
    approximate: plan.approximate,
  };
}

/** The kernels of a module, from the calls with `!` in it, and the functions after `!` that have none. */
export function gpuKernels(ir: IrModule): { readonly kernels: readonly GpuKernel[]; readonly refused: readonly { readonly fn: string; readonly reason: string }[] } {
  const source = ir.shared ?? ir;
  const marked = new Set<string>();
  for (const def of source.defs) {
    walk(def.body, (e) => {
      if (e.kind === "Call" && e.bang) marked.add(e.fn);
    });
  }
  const kernels: GpuKernel[] = [];
  const refused: { fn: string; reason: string }[] = [];
  for (const fn of marked) {
    try {
      kernels.push(kernel(source, fn));
    } catch (cause) {
      if (!(cause instanceof Refused)) throw cause;
      refused.push({ fn, reason: cause.message });
    }
  }
  for (const fn of new Set([...(ir.lostMarks ?? []), ...(source.lostMarks ?? [])])) {
    if (!marked.has(fn)) refused.push({ fn, reason: "its call was expanded in place, so there is no call to give to the GPU" });
  }
  return { kernels, refused };
}
