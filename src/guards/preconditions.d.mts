type Tag<T extends string> = { readonly $: T };

export type BendList<T> =
  | Tag<"Nil">
  | (Tag<"Con"> & { readonly head: T; readonly tail: BendList<T> });

export type BendExpr =
  | (Tag<"BoolVal"> & { readonly val: boolean })
  | (Tag<"NatVal"> & { readonly val: number })
  | (Tag<"Pow2"> & { readonly bits: number })
  | (Tag<"Leaf"> & { readonly id: number })
  | (Tag<"Add"> & { readonly id: number; readonly a: BendExpr; readonly b: BendExpr })
  | (Tag<"Mul"> & { readonly id: number; readonly a: BendExpr; readonly b: BendExpr })
  | (Tag<"Lt"> & { readonly a: BendExpr; readonly b: BendExpr })
  | (Tag<"And"> & { readonly a: BendExpr; readonly b: BendExpr })
  | (Tag<"OpApp"> & { readonly id: number; readonly args: BendExpr })
  | (Tag<"Call"> & { readonly id: number; readonly fn: number; readonly args: BendExpr })
  | (Tag<"DerivedCall"> & { readonly id: number; readonly fn: number; readonly args: BendExpr })
  | (Tag<"Impossible"> & { readonly id: number })
  | (Tag<"If"> & { readonly id: number; readonly cond: BendExpr; readonly yes: BendExpr; readonly no: BendExpr })
  | (Tag<"Let"> & { readonly id: number; readonly var_id: number; readonly val: BendExpr; readonly body: BendExpr })
  | (Tag<"ParLet"> & { readonly id: number; readonly binds: BendExpr; readonly body: BendExpr })
  | (Tag<"Match"> & { readonly id: number; readonly scrut: BendExpr; readonly arms: BendExpr })
  | Tag<"SeqNil">
  | (Tag<"SeqCons"> & { readonly head: BendExpr; readonly tail: BendExpr })
  | Tag<"BindNil">
  | (Tag<"BindCons"> & { readonly bind_id: number; readonly var_id: number; readonly val: BendExpr; readonly rest: BendExpr })
  | Tag<"ArmNil">
  | (Tag<"ArmCons"> & { readonly arm_id: number; readonly tag: number; readonly body: BendExpr; readonly rest: BendExpr });

export type BendDef = Tag<"Def"> & {
  readonly fn: number;
  readonly antt_name: string;
  readonly body: BendExpr;
};

export type BendGuardDef = Tag<"GuardDef"> & {
  readonly fn: number;
  readonly antt_name: string;
  readonly body: BendExpr;
};

export type BendColor = Tag<"Red"> | Tag<"Blk">;

export type BendNatTree =
  | Tag<"NTip">
  | (Tag<"NNode"> & { readonly c: BendColor; readonly l: BendNatTree; readonly k: number; readonly r: BendNatTree });

export type BendStrSet =
  | Tag<"STip">
  | (Tag<"SNode"> & {
      readonly c: BendColor;
      readonly l: BendStrSet;
      readonly k: number;
      readonly vs: BendList<string>;
      readonly r: BendStrSet;
    });

declare const guardsPass: {
  str_in(xs: BendList<string>, s: string): boolean;
  nat_has(t: BendNatTree, x: number): boolean;
  nat_ins(t: BendNatTree, x: number): BendNatTree;
  sset_has(t: BendStrSet, s: string): boolean;
  sset_ins(t: BendStrSet, s: string): BendStrSet;
  sset_from_list(xs: BendList<string>, acc: BendStrSet): BendStrSet;
  is_true(e: BendExpr): boolean;
  is_zero(e: BendExpr): boolean;
  combine_and(a: BendExpr, b: BendExpr): BendExpr;
  combine_add(a: BendExpr, b: BendExpr): BendExpr;
  all_arms_true(arms: BendExpr): boolean;
  all_arms_zero(arms: BendExpr): boolean;
  expr_needs(e: BendExpr, needed: BendNatTree): boolean;
  compute_needed(defs: BendList<BendDef>): BendNatTree;
  fits_go(e: BendExpr, needed: BendNatTree, tail: BendExpr, acc: BendExpr): BendExpr;
  fits_expr(e: BendExpr, needed: BendNatTree): BendExpr;
  count_go(e: BendExpr, target: number, tail: BendExpr, acc: BendExpr): BendExpr;
  count_expr(e: BendExpr, target: number): BendExpr;
  call_count_body(body: BendExpr, target: number): BendExpr;
  fresh_fits_name(taken: BendList<string>, base: string): string;
  build_guards(defs: BendList<BendDef>, needed: BendNatTree, taken: BendList<string>): BendList<BendGuardDef>;
  derive_preconditions(defs: BendList<BendDef>, taken: BendList<string>): BendList<BendGuardDef>;
};

export default guardsPass;
