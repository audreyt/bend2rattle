// not Bend: TypeScript declaration for the Bend-generated checker/policy/base_unsafe.mjs policy module.
type Tag<T extends string> = { readonly $: T };

export type BaseUnsafeKind =
  | Tag<"SafeDef">
  | Tag<"ArrayGet">
  | Tag<"ArrayGetUnchecked">
  | Tag<"ArrayFork">
  | Tag<"ArrayJoin">
  | Tag<"OtherBaseUnsafe">;

export type CheckContext =
  | Tag<"StructuralNoLaws">
  | Tag<"NonStructural">
  | Tag<"VerifiedOrLaws">
  | Tag<"ReadBack">;

export type UnsafeDecision =
  | Tag<"Allow">
  | Tag<"OutsideCells">
  | Tag<"RefuseUnchecked">
  | Tag<"RefuseUnsafe">;

declare const baseUnsafePolicy: {
  classify_base_unsafe(is_unsafe: boolean, name: string): BaseUnsafeKind;
  decide_base_unsafe(kind: BaseUnsafeKind, ctx: CheckContext): UnsafeDecision;
  decide_readback_base_unsafe(kind: BaseUnsafeKind, has_cells: boolean): UnsafeDecision;
  decision_allows(d: UnsafeDecision): boolean;
  NAT_TABLE_MAX(): number;
  nat_table_allowed(table_size: number): boolean;
};

export default baseUnsafePolicy;
