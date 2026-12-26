# The model says “send.” Who said yes?

You draft a birthday invitation with a surprise address. The AI suggests
sending it. You haven't approved the guest list yet. What should happen?

Run this from the checkout root with Bun, Bash, `timeout` and the project's
pinned Bend compiler already cached. No model or mail service is involved.

```sh
timeout 60s bash examples/permissions/check.sh
```

The [demo](../examples/permissions/demo.bend) asks twice, with the same
`SuggestSend` proposal. Only your approval changes:

```text
SuggestSend, first pending and then approved:
(kernel.Hold{}, kernel.PermitSend{})
```

## Make the rule precise

The [kernel](../examples/permissions/kernel.bend) takes a `Proposal` and an
`Approval` as separate inputs. It returns a decision. It never sends mail.
The first [law](../examples/permissions/LAWS.bend) covers **every** proposal:

```bend
law no_send_without_approval:
  for proposal: K.Proposal
  {K.decide(proposal, K.Pending{}) == K.Hold{} : K.Decision}
```

The [proof](../examples/permissions/PROOF.bend) splits on `SuggestWait` and
`SuggestSend`. In each case Bend can compute both sides to the same value,
so `{==}` finishes the case. Two more laws say that a wait suggestion always
holds the draft, and an approved send suggestion gets `PermitSend`. That
last law rules out a gate that always says no.

## Break one branch

The [script](../examples/permissions/check.sh) makes a temporary copy.
It changes the `Pending` result under `SuggestSend` from `Hold{}` to
`PermitSend{}` and keeps the laws and proof intact. The demo now permits
both sends. The translator exits with status 1 and writes no broken crate:

```text
- expected : K.PermitSend{}
- observed : K.Hold{}
Location: L.no_send_without_approval
```

Here Bend calls the left side “expected” (what the broken function computes)
and the right side “observed” (what the law requires). The script succeeds
only if it sees this mismatch in the send case and no output directory.

## Inspect the good translation

The script cleans up after itself. To keep a copy, run:

```sh
src=examples/permissions
out=$(mktemp -d "$PWD/$src/out_XXXXXXXX")
timeout 30s bun src/cli.ts --structural --read-back --laws-module \
  --crate-name permissions --kernel "$src/kernel.bend" \
  --laws "$src/LAWS.bend" --proof "$src/PROOF.bend" --out "$out"
echo "$out/roundtrip/Back.bend"
```

Look for `equations=3 confirmed=3`, `laws=3` and `outside=0 unread=0`.
[Read-back](roundtrip.md) checks the generated specification and law
statements against the Bend source. The script also runs Bend directly
with `--check-only` on both `PROOF.bend` and the generated `Back.bend`.
These are separate runs of the same Bend checker, not a BendTT verdict
or a proof of the executable.

The host still has to get approval from the author, bind it to the exact
message and recipients, and enforce the decision on every send path.
If the model can supply `Approved{}` itself, the proof still passes.
