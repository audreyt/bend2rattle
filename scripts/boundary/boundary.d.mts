// not Bend: TypeScript declaration for the Bend-generated scripts/boundary/boundary.mjs module.
declare const boundary: {
  zone(path: string): { readonly $: string };
  edge(from: string, to: string): boolean;
};

export default boundary;
