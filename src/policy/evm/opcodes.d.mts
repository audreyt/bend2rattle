// not Bend: declaration for the pinned Bend compiler's generated EVM opcode policy.
declare const policy: {
  width(op: number): number;
  state_width(op: number): number;
  payee(slot: number, people: number): boolean;
  writable(slot: number, people: number, fields: number): boolean;
};
export default policy;
