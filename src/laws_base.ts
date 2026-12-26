// Proved AnTT helper lemmas for Bend Base string equality and ordering definitions.
// All lemmas are kernel-checked in proofs/Lib.antt (zero axioms, zero holes) and emitted
// only when the corresponding Base definitions exist in the translated module.
import type { IrDef, IrModule } from "./ir.ts";

export interface BaseProofLemmas {
  readonly lines: readonly string[];
  readonly names: readonly string[];
  forLaw(mentioned: ReadonlySet<IrDef>): string[];
}

export function emitBaseProofLemmas(
  ir: IrModule,
  baseNames: ReadonlySet<string>,
  closed: ReadonlySet<IrDef>,
): BaseProofLemmas {
  const empty: BaseProofLemmas = { lines: [], names: [], forLaw: () => [] };
  if (!ir.structural || ir.laws.length === 0) return empty;

  const baseDef = (fullName: string): IrDef | undefined =>
    baseNames.has(fullName) ? ir.defs.find((d) => d.fullName === fullName) : undefined;
  const textAdt = baseNames.has("String") ? ir.adts.find((a) => a.fullName === "String") : undefined;
  if (!textAdt) return empty;
  const snil = textAdt.ctors.find((c) => c.fields.length === 0)?.shortName;
  const scon = textAdt.ctors.find((c) => c.fields.length === 2)?.shortName;
  if (!snil || !scon) return empty;

  const T = `specs.${textAdt.shortName}`;
  const NIL = `specs.${snil}`;
  const CON = `specs.${scon}`;
  const unf = (defs: readonly (IrDef | undefined)[]): string[] => {
    const names = defs.filter((d): d is IrDef => Boolean(d && closed.has(d))).map((d) => `specs.${d.anttName}`);
    return names.length > 0 ? [`unfolding ${names.join(" ")}`] : [];
  };

  const lines: string[] = [];
  const names: string[] = [];
  const eqLemmas: string[] = [];
  const orderLemmas: string[] = [];
  const leLemmas: string[] = [];
  const ltLemmas: string[] = [];
  const ltLeLemmas: string[] = [];

  const strEq = baseDef("String.eq");
  const charEq = baseDef("Char.is_eq");
  if (strEq && charEq) {
    const E = `specs.${strEq.anttName}`;
    lines.push(
      `b2r_base_str_eq_refl : (s : ${T}) → ${E} s s ≡ true`,
      ...unf([strEq, charEq]),
      `b2r_base_str_eq_refl ${NIL} = refl`,
      `b2r_base_str_eq_refl (${CON} h t) = grind (default_tactic, b2r_base_str_eq_refl t)`,
      "",
      `b2r_base_str_eq_sound : (a : ${T}) → (b : ${T}) → ${E} a b ≡ true → a ≡ b`,
      ...unf([strEq, charEq]),
      `b2r_base_str_eq_sound ${NIL} ${NIL} h = refl`,
      `b2r_base_str_eq_sound ${NIL} (${CON} _ _) h = grind (default_tactic)`,
      `b2r_base_str_eq_sound (${CON} _ _) ${NIL} h = grind (default_tactic)`,
      `b2r_base_str_eq_sound (${CON} h1 t1) (${CON} h2 t2) h = grind (default_tactic, b2r_base_str_eq_sound t1 t2)`,
      "",
    );
    eqLemmas.push("b2r_base_str_eq_refl", "b2r_base_str_eq_sound");
    names.push(...eqLemmas);
  }

  const cmpAdt = baseNames.has("Cmp") ? ir.adts.find((a) => a.fullName === "Cmp") : undefined;
  const strOrder = baseDef("String.order");
  const strOrderGo = baseDef("String.order.go");
  if (cmpAdt && strOrder && strOrderGo) {
    const ltCtor = cmpAdt.ctors.find((c) => c.fullName === "LT")?.shortName;
    const eqCtor = cmpAdt.ctors.find((c) => c.fullName === "EQ")?.shortName;
    const gtCtor = cmpAdt.ctors.find((c) => c.fullName === "GT")?.shortName;
    if (ltCtor && eqCtor && gtCtor) {
      const O = `specs.${strOrder.anttName}`;
      const OG = `specs.${strOrderGo.anttName}`;
      const LT = `specs.${ltCtor}`;
      const EQ = `specs.${eqCtor}`;
      const GT = `specs.${gtCtor}`;

      lines.push(
        `b2r_base_str_order_go_lt : (a : ${T}) → (b : ${T}) → ${OG} a b ${LT} ≡ ${LT}`,
        ...unf([strOrderGo]),
        `b2r_base_str_order_go_lt ${NIL} ${NIL} = refl`,
        `b2r_base_str_order_go_lt ${NIL} (${CON} _ _) = refl`,
        `b2r_base_str_order_go_lt (${CON} _ _) ${NIL} = refl`,
        `b2r_base_str_order_go_lt (${CON} _ _) (${CON} _ _) = refl`,
        "",
        `b2r_base_str_order_go_gt : (a : ${T}) → (b : ${T}) → ${OG} a b ${GT} ≡ ${GT}`,
        ...unf([strOrderGo]),
        `b2r_base_str_order_go_gt ${NIL} ${NIL} = refl`,
        `b2r_base_str_order_go_gt ${NIL} (${CON} _ _) = refl`,
        `b2r_base_str_order_go_gt (${CON} _ _) ${NIL} = refl`,
        `b2r_base_str_order_go_gt (${CON} _ _) (${CON} _ _) = refl`,
        "",
        `b2r_base_str_order_refl : (s : ${T}) → ${O} s s ≡ ${EQ}`,
        ...unf([strOrder, strOrderGo]),
        `b2r_base_str_order_refl ${NIL} = refl`,
        `b2r_base_str_order_refl (${CON} h t) = grind (default_tactic, b2r_base_str_order_refl t)`,
        "",
        `b2r_base_str_order_anti : (a : ${T}) → (b : ${T}) → ${O} a b ≡ ${LT} → ${O} b a ≡ ${GT}`,
        ...unf([strOrder, strOrderGo]),
        `b2r_base_str_order_anti ${NIL} ${NIL} h = grind (default_tactic)`,
        `b2r_base_str_order_anti ${NIL} (${CON} _ _) h = refl`,
        `b2r_base_str_order_anti (${CON} _ _) ${NIL} h = grind (default_tactic)`,
        `b2r_base_str_order_anti (${CON} h1 t1) (${CON} h2 t2) h = grind (default_tactic, b2r_base_str_order_go_lt, b2r_base_str_order_go_gt, b2r_base_str_order_anti t1 t2)`,
        "",
        `b2r_base_str_order_eq : (a : ${T}) → (b : ${T}) → ${O} a b ≡ ${EQ} → a ≡ b`,
        ...unf([strOrder, strOrderGo]),
        `b2r_base_str_order_eq ${NIL} ${NIL} h = refl`,
        `b2r_base_str_order_eq ${NIL} (${CON} _ _) h = grind (default_tactic)`,
        `b2r_base_str_order_eq (${CON} _ _) ${NIL} h = grind (default_tactic)`,
        `b2r_base_str_order_eq (${CON} h1 t1) (${CON} h2 t2) h = grind (default_tactic, b2r_base_str_order_go_lt, b2r_base_str_order_go_gt, b2r_base_str_order_eq t1 t2)`,
        "",
        `b2r_base_str_lt_trans : (a : ${T}) → (b : ${T}) → (c : ${T}) → ${O} a b ≡ ${LT} → ${O} b c ≡ ${LT} → ${O} a c ≡ ${LT}`,
        ...unf([strOrder, strOrderGo]),
        `b2r_base_str_lt_trans ${NIL} ${NIL} c h1 h2 = grind (default_tactic)`,
        `b2r_base_str_lt_trans ${NIL} (${CON} _ _) ${NIL} h1 h2 = grind (default_tactic)`,
        `b2r_base_str_lt_trans ${NIL} (${CON} _ _) (${CON} _ _) h1 h2 = refl`,
        `b2r_base_str_lt_trans (${CON} _ _) ${NIL} c h1 h2 = grind (default_tactic)`,
        `b2r_base_str_lt_trans (${CON} _ _) (${CON} _ _) ${NIL} h1 h2 = grind (default_tactic)`,
        `b2r_base_str_lt_trans (${CON} h1 t1) (${CON} h2 t2) (${CON} h3 t3) p q = grind (default_tactic, b2r_base_str_order_go_lt, b2r_base_str_order_go_gt, b2r_base_str_lt_trans t1 t2 t3)`,
        "",
      );
      orderLemmas.push("b2r_base_str_order_refl", "b2r_base_str_order_anti", "b2r_base_str_order_eq", "b2r_base_str_lt_trans");
      names.push("b2r_base_str_order_go_lt", "b2r_base_str_order_go_gt", ...orderLemmas);

      const strLe = baseDef("String.is_le");
      const cmpLe = baseDef("Cmp.is_le");
      if (strLe && cmpLe) {
        const LE = `specs.${strLe.anttName}`;
        lines.push(
          `b2r_base_str_le_trans : (a : ${T}) → (b : ${T}) → (c : ${T}) → ${LE} a b ≡ true → ${LE} b c ≡ true → ${LE} a c ≡ true`,
          ...unf([strLe, cmpLe]),
          `b2r_base_str_le_trans a b c h1 h2 = grind (default_tactic, b2r_base_str_order_eq a b, b2r_base_str_order_eq b c, b2r_base_str_lt_trans a b c)`,
          "",
        );
        leLemmas.push("b2r_base_str_le_trans");
        names.push("b2r_base_str_le_trans");
      }

      const strLt = baseDef("String.is_lt");
      const cmpLt = baseDef("Cmp.is_lt");
      if (strLt && cmpLt) {
        const SLT = `specs.${strLt.anttName}`;
        lines.push(
          `b2r_base_str_lt_irrefl : (s : ${T}) → ${SLT} s s ≡ false`,
          ...unf([strLt, cmpLt]),
          `b2r_base_str_lt_irrefl s = grind (default_tactic, b2r_base_str_order_refl s)`,
          "",
          `b2r_base_str_lt_not_sym : (a : ${T}) → (b : ${T}) → ${SLT} a b ≡ true → ${SLT} b a ≡ false`,
          ...unf([strLt, cmpLt]),
          `b2r_base_str_lt_not_sym a b h = grind (default_tactic, b2r_base_str_order_anti a b)`,
          "",
        );
        ltLemmas.push("b2r_base_str_lt_irrefl", "b2r_base_str_lt_not_sym");
        names.push(...ltLemmas);

        if (strLe && cmpLe) {
          const LE = `specs.${strLe.anttName}`;
          lines.push(
            `b2r_base_str_lt_le_trans : (a : ${T}) → (b : ${T}) → (c : ${T}) → ${SLT} a b ≡ true → ${LE} b c ≡ true → ${SLT} a c ≡ true`,
            ...unf([strLt, strLe, cmpLt, cmpLe]),
            `b2r_base_str_lt_le_trans a b c h1 h2 = grind (default_tactic, b2r_base_str_order_eq b c, b2r_base_str_lt_trans a b c)`,
            "",
            `b2r_base_str_le_not_gt : (a : ${T}) → (b : ${T}) → ${LE} a b ≡ true → ${SLT} b a ≡ false`,
            ...unf([strLe, strLt, cmpLe, cmpLt]),
            `b2r_base_str_le_not_gt a b h = grind (default_tactic, b2r_base_str_order_eq a b, b2r_base_str_order_refl a, b2r_base_str_order_anti a b)`,
            "",
          );
          ltLeLemmas.push("b2r_base_str_lt_le_trans", "b2r_base_str_le_not_gt");
          names.push(...ltLeLemmas);
        }
      }
    }
  }

  return {
    lines,
    names,
    forLaw(mentioned: ReadonlySet<IrDef>): string[] {
      const out: string[] = [];
      if (strEq && mentioned.has(strEq)) out.push(...eqLemmas);
      if (strOrder && mentioned.has(strOrder)) {
        const hasLe = leLemmas.length > 0 && [...mentioned].some((d) => d.fullName === "String.is_le");
        const hasLt = ltLemmas.length > 0 && [...mentioned].some((d) => d.fullName === "String.is_lt");
        if (hasLe) out.push(...leLemmas);
        if (hasLt) out.push(...ltLemmas);
        if (hasLe && hasLt) out.push(...ltLeLemmas);
        if (!hasLe && !hasLt) out.push(...orderLemmas);
      }
      return out;
    },
  };
}
