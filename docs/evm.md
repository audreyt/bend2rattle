# Direct EVM emission

`b2r` lowers its structural IR directly to bytecode. **Experimental: no outside
audit, and no proof of the emitter.** Do not send real assets to any of these
contracts.

| Option | What it writes | Where it runs |
| --- | --- | --- |
| `--evm-state` | One contract from your `step` function. It keeps fields between calls, takes money and pays the people named at creation | Only on chain 31337, the local test chain of Anvil and Hardhat |
| `--evm` | One pure contract for each function. No state, and it refuses money | Any chain |

## A contract with state

The [escrow example](../examples/escrow/kernel.bend) is for two people. A buyer
locks a payment for a seller (action 1). The buyer may release it (2). The
seller may return it (3) at any time, and from the deadline on anybody may.

```sh
d=examples/escrow
bun src/cli.ts --structural --read-back --require-core --evm-state \
  --kernel "$d/kernel.bend" --laws "$d/LAWS.bend" --proof "$d/PROOF.bend" --out out/escrow
```

`--evm-state` needs all of these options. It refuses a kernel whose laws are not
proved or whose translation does not read back in the core.

### Write your own

Name a function `step` and give its parameters in this order:

```text
step(PERSON: Bool..., now: Nat, value: Nat, INPUT: Nat..., FIELD: Nat...) -> Step
Step{ok: Bool, to_PERSON: Nat..., FIELD: Nat...}
```

| Part | In the escrow | On the chain |
| --- | --- | --- |
| People, 1 to 8 | `buyer`, `seller` | True for the person who sent this call |
| `now`, `value` | | Seconds of the block, and the wei that came with the call |
| Inputs, 1 to 16 | `action`, `until` | One 32-byte word each, in order, with no function selector |
| Fields, 1 to 64 | `held`, `deadline` | Kept between calls. They start at 0 |

The names are yours, and the record has to repeat those of the people and the
fields. A different shape is refused. When `ok` is false the call reverts.
Otherwise the contract stores the new fields and then pays each `to_PERSON` that
is not zero.

### Create and call

The `b2r-evm-state-v1` artifact in `out/escrow/evm/kernel.json` lists `people`,
`inputs`, `storage`, `memory`, `init` and `runtime`. To create the contract, send
`init` followed by one 32-byte word with the address of each person, in order.
Creation refuses money, a zero address, the same address twice, and missing or
extra bytes. Whoever creates the contract gets no rights from it. There is no
owner, upgrade or way to replace a person.

To lock until time 1,800,000,000, the buyer sends the payment with these two
words:

```text
0000000000000000000000000000000000000000000000000000000000000001
000000000000000000000000000000000000000000000000000000006b49d200
```

There is no function that reads. Slot 0 is the guard against calls from within a
payment, then come the people, then the fields. Read them with `eth_getStorageAt`.

### What the emitted code is held to

Before it writes the file, `b2r` reads the bytes again with a policy that is
[written in Bend](../src/policy/evm/opcodes.bend) and has laws of its own:

- No contract creation, delegated call, destruction or log.
- Every storage write names its slot in the instruction before it, and that slot
  is the guard or a field. So no write can change who the people are.
- Every payment reads its target from the slot of a person just before the call.

### What can still go wrong

- The laws are about `step`. The bytes around it, such as reading the sender,
  storing and paying, are tested and not proved.
- `never_stuck` says that the rule always allows the return. It does not say that
  the buyer can take it. If the buyer is a contract that refuses money, each
  return reverts and the money stays.
- A payment passes on all remaining gas. The guard stops the receiver from
  calling this contract again, but not from calling others.
- Ether can be forced into any contract without a call. `held` does not count
  it, and nobody can take it out.
- Every number has to stay below 2^120. An input, sum or product that does not
  undoes the call.
- A block's time is chosen by its proposer, within the rules of the chain.

## A pure function

`--evm` writes contracts that are not a validator, pooled account, token or
withdrawal address.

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

## Limits and refusals of `--evm`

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

## Evidence for a contract with state

The `never_stuck`, `keeps_money` and six other laws of the escrow are proved by
AnTT, and by hand in [`PROOF.bend`](../examples/escrow/PROOF.bend). Eight broken
versions of the rule are each refused by the law that should refuse them. 45
answers agree in native Bend, WebAssembly and Rust. That run does not touch the
EVM:

```sh
bun src/cli.ts verify examples/escrow/kernel.bend --proof antt --require-core \
  --mutations examples/escrow/mutants --compare native,wasm,rust \
  --compare-harness examples/escrow/probe.bend --workers 3 --release --receipt out/escrow.json
```

This one does. It starts [Anvil](https://getfoundry.sh/anvil/overview) (tested
with 1.7.1) on a loopback port and sends transactions from its test accounts:

```sh
ANVIL=/path/to/anvil bun test src/evm_state.test.ts
```

- 1,500 pseudorandom calls by the buyer, the seller and a stranger. Bend's own
  JavaScript of the same kernel says what should happen. Acceptance, both
  people's balances, the contract's balance and all slots agree each time.
- Creation with wrong people, money or length, calls with malformed data, and
  both on another chain are refused.
- A person whose contract refuses money: the call is undone with nothing
  written. A person whose contract calls back during the payment: the inner call
  fails.

Without `ANVIL` that case is skipped. We did not run it on another EVM, search
for attacks beyond these, or prove that the bytes equal the rule.

## Evidence for the pure contracts

1. Bend checks the source proof, including `redeem_conserves` in `PROOF.bend`
   for all natural inputs. The AnTT run below independently checks the six
   laws in `LAWS.bend` (one universal seed law and five concrete pricing and
   balance examples), **not** the extra induction in the proof file. A second
   run checks the 13 laws of the opcode policy. Neither run proves the EVM backend.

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
