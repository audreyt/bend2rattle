# Direct EVM emission

`--evm` lowers b2r's structural IR directly to bytecode. **Experimental: no outside
audit, and no proof of the emitter.** It writes **one pure
contract per entry**, not a validator, pooled account, token or withdrawal
address. Do not send assets to these contracts. They cannot send them back.

## Reproduce a quote

From this checkout, after setup, with the pinned compiler:

```sh
d=examples/plural-stake
bun src/cli.ts --structural --read-back --require-core --evm \
  --kernel "$d/kernel.bend" --laws "$d/LAWS.bend" --proof "$d/PROOF.bend" --out out/plural
bun src/cli.ts receipt --require-core --evm --kernel "$d/kernel.bend" \
  --laws "$d/LAWS.bend" --proof "$d/PROOF.bend" --out out/plural --json
```

The `b2r-evm-raw-v1` artifact in `out/plural/evm/kernel.json` lists `name`,
`inputs`, `output`, `memory`, `init` and `runtime`. The last two fields are
`0x` hex. `memory` is the number of bytes, from address 0, that the runtime
uses for its own words (see below).
`init` returns `runtime`. Use an isolated EVM, `value = 0`, and **no function
selector**: each argument occupies exactly one 32-byte big-endian word, in
order. Expect one such word back. This is not a Solidity ABI dispatcher.

For instance `mint(8000, 32140, 32000)` takes these three words concatenated:

```text
0000000000000000000000000000000000000000000000000000000000001f40
0000000000000000000000000000000000000000000000000000000000007d8c
0000000000000000000000000000000000000000000000000000000000007d00
```

Result: `7965` whole lots. The depositor brings 8 ETH to an existing pool
worth 32.140 ETH with 32000 lots outstanding. `mint` divides the incoming
amount times the **old** supply by **pre-deposit** assets, rounding down.
The first depositor into an empty pool receives one lot per milli-ETH. If
only one of assets and supply is zero, no lots are quoted. A zero quote
means do not proceed; it is **not** consent to accept a donation.

`redeem(burn, assets, supply)` rounds down, pays nothing on excess burn,
and never pays more than assets. `remaining` subtracts that same quote.
Amounts are hypothetical integer milli-ETH, **not wei or gwei**. No code
here authenticates balances, tracks ownership, reconciles pending deposits,
accounts for rewards in transit, authorizes withdrawals, or calls Ethereum
system contracts. In particular these bytes cannot change an existing
validator's withdrawal credentials.

## Limits and refusals

- `Nat` is restricted to `[0, 2^48)` at input and after every addition and
  multiplication. Even a product later divided down must fit. `Bool` is 0 or
  1. Nonzero call value, invalid words, wrong calldata length and overflow
  revert. Nat subtraction saturates. Base defines division by zero as zero
  and modulo zero as the dividend. `Bool.pick` evaluates both arms; Boolean
  `match` executes only the selected arm.
- The backend inlines acyclic calls and uses aligned memory words for
  intermediate values, including single-constructor products such as
  `Nat.divmod`'s pair. Unsupported types, recursion, IO and oversized
  runtime code fail emission. There is no general U256 source type.
- `src/policy/evm/opcodes.bend` restricts **runtime** instructions; immediate
  data are skipped. Storage, logs, external calls, contract creation and
  destruction are not on the list. The whitelist alone says nothing about
  arithmetic or jump correctness. The fixed nonpayable creation prefix uses
  `CODECOPY` and is tested separately.

## If you inline a body

Called as a contract, each runtime has its own memory. A linker that copies
the body into a larger program does not give it that. The body then writes
over `[0, memory)`, so keep your own data at or above `memory`, and check
that again after every change of the kernel: a longer formula uses more words.
We once placed a cursor at 1024, and a new formula grew past it. The stored
records were right and the next read failed. Emission refuses a runtime that
touches a word outside the number it declares. Jump targets are absolute and
need relocation. b2r has no linker of its own.

## Evidence and trust boundary

1. Bend checks the source proof, including `redeem_conserves` in `PROOF.bend`
   for all natural inputs. The AnTT run below independently checks the six
   laws in `LAWS.bend` (one universal seed law and five concrete pricing and
   balance examples), **not** the extra induction in the proof file. A second
   run checks six concrete opcode laws. Neither run proves the EVM backend.

   ```sh
   bun src/cli.ts verify examples/plural-stake/kernel.bend --proof antt \
     --require-core --mutations examples/plural-stake/mutants --compare native,wasm,rust \
     --workers 3 --release --receipt out/stake.json
   bun src/cli.ts verify src/policy/evm/opcodes.bend --proof antt \
     --require-core --mutations src/policy/evm --compare native,wasm,rust \
     --workers 3 --release --receipt out/opcodes.json
   ```

2. `receipt --evm` re-emits and compares the bytes, not their meaning. For
   these three specific runtimes, an independent decoder enumerates forward
   paths and asks Z3 4.16.0 whether any input disagrees with a separately
   stated integer quote or revert condition. It ranges over 256-bit words,
   including invalid inputs, call value and length. Short inputs are
   overapproximated by unconstrained words. The script requires three `unsat`
   results and a `sat` counterexample after changing the actual `SUB` to `ADD`.
   It trusts the handwritten decoder, specification, SMT translation and Z3;
   it is not a general compiler equivalence proof. It excludes deployment,
   gas exhaustion and all stateful behavior.

   ```sh
   bun examples/plural-stake/check-runtime.ts out/plural/evm/kernel.json
   ```

3. With a local eth-rattle client (tested with v0.3.1), run the integration
   test below. It starts a throwaway client with loopback ports and no peers,
   invokes creation via `eth_call`, and calls the same runtimes preloaded in
   the test genesis. No transaction, private key, or public RPC is needed.
   Without both environment variables this integration case is not run.

   ```sh
   ETH_RATTLE_CLIENT=/path/to/eth-rattle/target/release/client \
   ETH_RATTLE_GENESIS=/path/to/eth-rattle/bin/client/tests/genesis.json \
   bun test src/evm.test.ts
   ```
