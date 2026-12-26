# Batch transfer conservation

`TransferClient.lean` proves conservation over an arbitrary finite set of
independent transfers. It uses Mathlib's `Finset.sum_congr` and the single
transfer theorem in [`B2R.lean`](../generated-transfer/B2R.lean), generated
from [the Bend source and law](../transfer). It also proves `batch_total`
by induction on the depth of the actual binary reduction tree. Mathlib's
`Finset.sum_range_add` identifies each join with the sum over adjacent
blocks of leaves. [Run the same source on Metal or CUDA](../../docs/lean.md#run-the-same-batch-on-metal-or-cuda).

From this directory with Lean and Lake 4.37.1:

```sh
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic
lake build
```

This project needs no local installation of bend2rattle. To regenerate the
library or check the translation against Bend, see [the walkthrough](../../docs/lean.md).
The theorem is about the Lean definitions, not the native executable.
