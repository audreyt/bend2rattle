# Recursive data types

Use `--recursive` to translate directly recursive user types. The default
frontend still rejects cycles. The programmatic entry point is
`extractIrModule(bundle, { recursive: true })` after `loadVerifiedBendBundle`.
The ordinary `emitRattleCrate` consumes that IR.

With the pinned compiler already set up, run from the repository root:

```sh
bash scripts/recursive.sh --rust
bun test ./src/recursive.test.ts
```

To generate just the library in a fresh directory:

```sh
bun src/cli.ts --compiler-lock bend-compiler.lock.json --recursive \
  --kernel examples/recursive/kernel.bend --laws examples/recursive/LAWS.bend \
  --proof examples/recursive/PROOF.bend --crate-name trees --out out/trees
```

## Example and representation

[The kernel](../examples/recursive/kernel.bend) turns an `Expr` tree into a
different `Code` tree. `Invert` has two input subtrees but generates unary
`Negate` with only the left result. `execute` evaluates the generated tree;
`depth` traverses it to compute its height. The [Bend proof](../examples/recursive/PROOF.bend)
establishes `execute(compile(e)) == eval(e)` by induction, using `lowers`
at internal nodes.

In `src/kernel.rt`, `Apply(Gate, Box<Expr>, Box<Expr>)` stores both children.
Construction boxes just the self fields. Matching consumes the tree and
moves each child out of its box. Tree types and their enclosing records
and enums derive `Clone`, not `Copy`. A backwards use analysis preserves
values needed again on the same path, including the repeated `e` in
`duplicate`. Ordinary one-pass folds move both children without cloning.
Untyped let and wildcard bindings are treated conservatively. Cloning can
copy an entire subtree. The manifest's `owned_mode` still describes the
string/list ABI, independently of tree storage.

`specs/Lib.antt` models `Apply` as `Gate → Expr → Expr → Expr`. It gives
each recursive type a natural-number measure: one for the constructor,
plus the sizes of **all** its self fields. `proofs/Invariants.antt` uses
that function on each traversal's first parameter. This count differs
from the example's runtime height. Neither boxes nor nonrecursive fields
contribute extra nodes.

## Boundaries

* Monomorphic ADTs only, with `Bool`, `Nat` or user ADT fields and at
  least one constructor without self fields. Mutually recursive types,
  recursive occurrences through another type, and `List`/`Maybe` signatures
  over tree-owning elements are outside this mode. `Box` is reserved.
* Tree recursion requires a top-level match on the first parameter.
  Every self-call must pass a variable bound to a strict subtree in the
  current branch, not an alias, a reconstruction or an unchanged tree.
  Mutual function recursion is rejected in tree modules. The existing
  restrictions on `Nat` and list recursion still apply.
* The shell test compares the pinned Bend runtime against the Rust
  projection on all 590 input trees up to two operator levels, two
  constructed examples and 64 increasingly deep spines. Each row contains
  two Boolean results, the complete prefix encoding of `Code`, its height
  and the encoding of the duplicated program. It also checks deterministic
  re-emission and five rejections, including a Bend-accepted function
  decreasing only its second argument. Artifacts stay in the printed directory.
* The Rust projection removes contracts and models. The Bun test inspects
  generated AnTT and contract text, not a verifier verdict. The Bend proofs
  do not establish Rattle support for the generated box operations or
  validate target proofs. Allocation, recursion and recursive drops can
  exhaust heap or stack; the ordinary machine arithmetic limits still apply.
