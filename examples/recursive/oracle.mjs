import K from "./kernel.bend";

function encode(code) {
  switch (code.$) {
    case "Push": return code.bit ? "1" : "0";
    case "Negate": return "!" + encode(code.arg);
    case "Conjoin": return "&" + encode(code.lhs) + encode(code.rhs);
    case "Disjoin": return "|" + encode(code.lhs) + encode(code.rhs);
    default: throw new TypeError(code.$);
  }
}

function row(tree) {
  const code = K.compile(tree);
  const source = K.eval(tree);
  const target = K.execute(code);
  const text = encode(code);
  const twin = encode(K.unwrap(K.duplicate(tree)));
  if (source !== target || twin !== `&${text}!${text}`) throw new RangeError(text);
  console.log([source, target, text, K.depth(code), twin].join(" "));
}

const apply = (op, left, right) => ({ $: "Apply", op: { $: op }, left, right });
const bits = [false, true].map(value => ({ $: "Bit", value }));
let trees = bits;
for (let level = 0; level < 2; level++) {
  const next = [...bits];
  for (const op of ["Both", "EitherBit", "Invert"]) {
    for (const l of trees) for (const r of trees) next.push(apply(op, l, r));
  }
  trees = next;
}
trees.forEach(row);
for (const x of [false, true]) row(K.sample(x));
let spine = bits[1];
for (let i = 0; i < 64; i++) {
  spine = apply("Invert", spine, bits[0]);
  row(spine);
}
