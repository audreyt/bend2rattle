import type { IrDef, IrModule } from "./ir.ts";

/** Only the structural equations append(nil,b) = b and
 * append(cons(h,t),b) = cons(h,append(t,b)). No name-based shortcut. */
export function appendLoop(ir: IrModule, def: IrDef, shared?: ReadonlySet<string>): string | undefined {
  const { body, params, returnType } = def;
  if (returnType.kind !== "Adt" || !shared?.has(returnType.name) || params.length !== 2 ||
      def.typeParams?.length || body.kind !== "Match" || body.arms.length !== 2 ||
      body.scrutinee.kind !== "Var" || body.scrutinee.name !== params[0]?.rustName) return;
  const type = returnType.name;
  const adt = ir.adtByName.get(type);
  const [end, link] = body.arms;
  const right = params[1]?.rustName;
  if (!right || adt?.kind !== "enum" || adt.ctors.length !== 2 ||
      end?.pattern.kind !== "Ctor" || end.pattern.adt !== type || end.pattern.binds.length ||
      end.body.kind !== "Var" || end.body.name !== right || link?.pattern.kind !== "Ctor" ||
      link.pattern.adt !== type || link.pattern.binds.length !== 2 ||
      link.body.kind !== "Ctor" || link.body.adt !== type || link.body.ctor !== link.pattern.ctor ||
      link.body.args.length !== 2 || link.pattern.binds.includes(right)) return;
  const [head, call] = link.body.args;
  if (head?.kind !== "Var" || head.name !== link.pattern.binds[0] ||
      call?.kind !== "Call" || call.bang || call.fn !== def.shortName || call.args.length !== 2 ||
      call.args[0]?.kind !== "Var" || call.args[0].name !== link.pattern.binds[1] ||
      call.args[1]?.kind !== "Var" || call.args[1].name !== right) return;
  const name = link.pattern.ctor;
  const ctor = `${type}::${name}`;
  const node = adt.ctors.find(c => c.shortName === name);
  if (node?.fields[0]?.type.kind !== "Char" || node.fields[1]?.type.kind !== "Adt" ||
      node.fields[1].type.name !== type) return;
  return `    let (mut cursor, mut result) = (${body.scrutinee.name}, ${right});
    let mut prefix = ::std::vec::Vec::new();
    while let ${ctor}(head, rest) = cursor {
        prefix.push(head);
        cursor = ::std::rc::Rc::unwrap_or_clone(rest);
    }
    for head in prefix.into_iter().rev() {
        result = ${ctor}(head, ::std::rc::Rc::new(result));
    }
    result`;
}
