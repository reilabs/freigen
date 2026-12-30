# One portable circuit DSL

[Freiwire.Circuit](../freiwire/Freiwire/Circuit) is the source language for
both prime-field and bounded-integer backends. The standalone F2Z language,
examples, proofs, serialization and witness benchmark have been retired.
New algorithms will start from independent specifications in the shared DSL.
Porting the old examples is outside this milestone.

## Writing a portable circuit

Use `WI n` for an unsigned witness of width `n`. Its value is a `BitVec n`,
so ordinary arithmetic wraps. Use `NF` for a native witness with value in
`ZMod P`. A field-specific entry point may assume `[Prime]`. This establishes
native support only. Proofs needing primality or invertibility must state
those hypotheses separately.

[Context.lean](../freiwire/Freiwire/Circuit/Context.lean) defines the operations
and their meanings. A `Valuation` assigns a value of the right type to each
witness. Its laws require agreement with `PureOp.denote` and, when the
precondition holds, `PartialOp.denote`.

[Defs.lean](../freiwire/Freiwire/Circuit/Defs.lean) separates constraint
effects from hint effects.

| Source operation | Obligation |
|---|---|
| Pure arithmetic, bit operations, conversions | Preserve the exact value, including wrapping and truncation. |
| `assertEq`, `assertEqF` | Require equality and return a certificate of it. |
| `checked` | Establish the precondition and the result equation. A checked narrowing doubles as a range check. |
| `unchecked` | Supply a source certificate of the precondition. The backend can omit that check and must preserve the result. |
| `hint` | Compute fresh witnesses of the declared shape. Constrain any property the caller relies on. |
| `read`, `readF`, `fail` | Read a captured witness or abort witness generation inside a hint. |

A hint may return a scalar, a pair, a vector or a nested combination.
Every new integer witness must be in range. An honest hint computation alone
establishes no equation about its result.

## Backend selection

The concrete configuration fixes the modulus `P`, native support and bit
commitments for a run. Queries are deterministic. A negative answer is
a successful query.

| Query | Positive answer |
|---|---|
| `hasPrime` | `native` |
| `primeEq x` | `native` and `P = x.toNat` |
| `primeGt x` | `native` and `x.toNat < P` |
| `hasBitCommitments` | `bits` |

[Paths.lean](../freiwire/Freiwire/Circuit/Examples/Paths.lean) computes the
bitwise majority of three bytes and adds the first byte modulo 256. It uses
bitwise operations when bit commitments are available, a checked hint when
the native modulus exceeds 2^18, and portable arithmetic otherwise.
[PathsSpec.lean](../freiwire/Freiwire/Circuit/Examples/PathsSpec.lean)
states one result for every configuration. In general a circuit may return
different results for different configurations.

## What the proofs establish

1. **Source correctness.** [Semantics.lean](../freiwire/Freiwire/Circuit/Semantics.lean)
   interprets the source on concrete values with the identity valuation.
   `Sound.wp c Q` requires `Q` for every possible hint output satisfying
   the constraints. A failed assertion leaves no satisfying execution.
   `Sound.cert` and `Sound.certW` extract assertions from returned proofs.
   `Complete.run c = some r` proves that deterministic evaluation succeeds
   with result `r`. It runs hint bodies and returns `none` on a failed hint,
   assertion or checked precondition. `Sound.of_run` gives `Q r` from the two
   statements. [VCGen.lean](../freiwire/Freiwire/Circuit/VCGen.lean) supplies
   Hoare rules for both interpretations. [VCGenTest.lean](../freiwire/Freiwire/Circuit/Examples/VCGenTest.lean)
   proves both directions for a loop with a backend-dependent branch.
2. **Lifting.** [Lift.lean](../freiwire/Freiwire/Circuit/Lift.lean) maps
   witness integers, native witnesses and known field values to `wint`,
   `fwire` and `field`. A `lift_program` certificate relates the source to
   the lifted AST under the lift's representations, which erase proofs.
   `Lift.emit` also eliminates join points. Transporting a certificate
   through this pass requires `Program.Wf`. For example,
   `blake2s32_emit_correct` still takes that premise explicitly.
3. **Backend correctness.** An interpreter must respect the representations
   and erased evidence. Each backend must show that satisfying assignments
   implement the source operations and constraints, and that successful
   witness generation can produce such assignments. These obligations remain
   separate from the source and lifting proofs. The
   [Mavros contract](mavros-freiwire-v2.md) describes the expected lowering.

## Validation and follow-up

Run `lake build --fail-fast --wfail` at the repository root and again in
`freiwire/`. In `rust/`, run `cargo fmt --check`,
`cargo clippy --all-targets -- -D warnings` and `cargo test`.
Lean examples guard printed programs and certificate axioms. Rust tests
parse, type-check and reprint fixtures. When changing the emitter, compare
the fixtures with the corresponding Lean output too.

Future work includes new algorithm specifications and proofs, extending
Blake2s beyond the 32-byte example, backend adequacy and measuring constraint
costs. Add shared arithmetic abstractions and macro features as concrete
circuits need them.
