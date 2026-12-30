// not Bend: b2r's TypeScript backend describes the IR's datatypes to the Python runtime.
import { instantiateType, stripPrefix, typeMap, type IrAdt, type IrAdtCtor, type IrModule, type IrType } from "./ir.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";
import { isProof, runtimeTag } from "./wasm.ts";

/** The numbers of a String's constructors. */
export interface TextCtors { readonly nil: number; readonly cons: number }

/** How the runtime names a type: a scalar by its name, any other by its place in _TYPES. */
export type PythonKind = string | number;

/** Why a value of some type cannot go between Python and the module. */
export interface Obstacle {
  readonly reason: string;
  /** Only a host could go on from there, so not even the rest of the module is of use. */
  readonly host?: true;
}

export const PROGRAM: Obstacle = { reason: "it is a program in IO", host: true };

const quote = (text: string) => JSON.stringify(text);
const tuple = (items: readonly string[]) => `(${items.join(", ")}${items.length === 1 ? "," : ""})`;

/** Whether this field of an Array's node is another Array of the same type. */
const itself = (adt: IrAdt, type: IrType) => type.kind === "Adt" && type.name === adt.shortName;

export class PythonTypes {
  private readonly places = new Map<string, number>();
  private readonly rows: string[] = [];

  constructor(private readonly ir: IrModule) {}

  adt(name: string): IrAdt {
    const adt = this.ir.adtByName.get(name);
    if (!adt) throw new Bend2RattleUnsupportedError("Python 3.9", `unknown type ${name}`);
    return adt;
  }

  /** A constructor has its place in the declaration as its number, whatever it is called. */
  number(adt: IrAdt, ctor: string, fields: number): number {
    const n = adt.ctors.findIndex((c) => c.shortName === ctor);
    if (n < 0 || adt.ctors[n]!.fields.length !== fields) {
      throw new Bend2RattleUnsupportedError("Python 3.9", `constructor ${ctor} of ${adt.shortName} with ${fields} fields`);
    }
    return n;
  }

  private named(adt: IrAdt, fullName: string, fits: (ctor: IrAdtCtor) => boolean): number {
    const n = adt.ctors.findIndex((c) => c.fullName === fullName && fits(c));
    if (n < 0 || adt.ctors.length !== 2) throw new Bend2RattleUnsupportedError("Python 3.9", `the layout of ${adt.shortName}`);
    return n;
  }

  get text(): TextCtors | undefined {
    const adt = this.ir.adts.find((a) => a.fullName === "String");
    return adt && this.textOf(adt);
  }

  private textOf(adt: IrAdt): TextCtors {
    return {
      nil: this.named(adt, "SNil", (c) => c.fields.length === 0),
      cons: this.named(adt, "SCon", ({ fields: [head, tail, more] }) => head?.type.kind === "Char" && !!tail && itself(adt, tail.type) && !more),
    };
  }

  /** What a value of this type meets on its way between Python and the module. As in wasm.ts. */
  obstacles(type: IrType, seen = new Set<string>()): Obstacle[] {
    if (type.kind === "TypeVar") return [{ reason: "it is generic" }];
    if (type.kind === "Maybe" || type.kind === "List") return [{ reason: `it has the type ${type.kind} of another mode` }];
    if (type.kind !== "Adt") return [];
    const key = JSON.stringify(type);
    if (seen.has(key)) return [];
    seen.add(key);
    const adt = this.adt(type.name);
    const name = stripPrefix(adt.fullName, "");
    if (adt.fullName === "IO.OP" || adt.given?.program || adt.given?.io) return [PROGRAM];
    if (adt.given) return [{ reason: "it takes or returns a function" }];
    if (adt.handle) {
      // A type that a pattern hides is a handle too, but the module makes its values.
      const reason = `it has a ${name}, which only a host can make`;
      return [adt.fullName === "#Hidden" ? { reason } : { reason, host: true }];
    }
    if (adt.empty) return [{ reason: `it has a value of ${name}, and there is none` }];
    if (adt.union) return [{ reason: "it has a type that depends on a value" }];
    return this.ctors(type, adt).flatMap(({ ctor, fields }) => {
      // A dict would keep only one of the two.
      const twice = new Set(["$", ...ctor.fields.map((f) => f.name)]).size !== ctor.fields.length + 1;
      return [
        ...(twice ? [{ reason: `${stripPrefix(ctor.fullName, "")} has two fields of one name` }] : []),
        ...fields.flatMap((field) => this.obstacles(field, seen)),
      ];
    });
  }

  private ctors({ typeArgs }: Extract<IrType, { kind: "Adt" }>, adt: IrAdt) {
    const map = typeMap(adt.typeParams, typeArgs);
    return adt.ctors.map((ctor) => ({ ctor, fields: ctor.fields.map((f) => instantiateType(f.type, map)) }));
  }

  /** Describe a type that has no obstacle. */
  kind(type: IrType): PythonKind {
    if (type.kind !== "Adt") return type.kind;
    const key = JSON.stringify(type);
    const known = this.places.get(key);
    if (known !== undefined) return known;
    const place = this.places.size;
    // A type can hold itself, so it needs its place first.
    this.places.set(key, place);
    const adt = this.adt(type.name);
    const row = (view: string, ctors: string) => { this.rows[place] = `    (${quote(adt.shortName)}, '${view}', ${ctors}),`; };
    if (isProof(adt)) row("proof", "()");
    else if (adt.fullName === "String") {
      this.textOf(adt);
      row("text", "()");
    } else if (adt.fullName === "Array") {
      const leaf = this.named(adt, "ALeaf", (c) => c.fields.length === 1);
      const node = this.named(adt, "ANode", (c) => c.fields.length === 2 && c.fields.every((f) => itself(adt, f.type)));
      row("array", `(${leaf}, ${node}, ${this.printed(this.ctors(type, adt)[leaf]!.fields[0]!)})`);
    } else {
      row("data", tuple(this.ctors(type, adt).map(({ ctor, fields }) =>
        `(${quote(runtimeTag(ctor.fullName))}, ${tuple(ctor.fields.map((f) => quote(f.name)))}, ${tuple(fields.map((f) => this.printed(f)))})`)));
    }
    return place;
  }

  private printed(type: IrType): string {
    const kind = this.kind(type);
    return typeof kind === "string" ? `'${kind}'` : String(kind);
  }

  get table(): string | undefined {
    return this.rows.length ? `_TYPES = (\n${this.rows.join("\n")}\n)` : undefined;
  }
}
