# Flat instructions for the bootstrap

`src/fir.ts` walks the checked IR in postorder, once for `src/kernel.rt`
and once for `specs/Lib.antt`. Each walk produces a separate UTF-8 tape.
The two tapes describe the same checked module. The general CLI uses the
independent emitter in `src/emit_rattle.ts`.

Each instruction occupies one line. A tab separates the opcode from its
operand. Even an empty operand requires the tab. The final `end` has no tab.
For example, using `\t` for an actual tab:

```text
atom\tx
atom\ty
LogicAnd\t
end
```

The result is `(x && y)`. `atom` pushes a token. For any other operation
except `end`, the driver pops zero to three strings, restores their left-to-right
order, and calls `emit(form, a, b, c, pad)`. The result goes back on the stack.
The operand supplies indentation. An `end` must leave one string and no
further lines. The driver writes that string without adding a newline.

The arities in `src/fir.ts` determine the opcode dispatch in `boot/wire.rt`.
Seed generation compares the opcode names with the constructors of `Form`
in `boot/backend.bend`. The wire checks framing and stack shape. Only the
trusted frontend checks tokens and selects operations. Do not accept tapes
from untrusted senders.

The frontend supplies names, type tokens, literal tokens or UTF-8 octets,
tree traversal, borrowing decisions and indentation. Bend supplies the
templates for enum declarations, model implementations, function signatures,
expressions, `def_eq` clauses, named equations, AnTT definitions and module assembly.
`SPrelude` assumes string append support. The bootstrap targets the
particular subset used by the backend: nullary enum variants, Boolean
expressions, owned string results, first-order calls and matches.
TypeScript still chooses the target of each law with `planLaws`. FIR
represents the supported direct equations with separate instructions for
model references, equality, implications and the `ensures` clause. The
backend gets tokens and operands, not a preprinted contract. The FIR path
rejects witnesses, extra quantified variables, explicit hypotheses, payload
matching and recursive definitions. The general CLI supports a wider range.
