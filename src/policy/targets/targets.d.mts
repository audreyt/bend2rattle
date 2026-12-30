// not Bend: type declaration for the Bend-generated comparison policy.
declare const policy: {
  targets(native: boolean, wasm: boolean, rust: boolean, python: boolean, count: number): 0 | 3 | 4;
};
export default policy;
