# Freiwire

Freiwire is a Lean DSL for circuits that can target different backends.
Start with [Paths.lean](Freiwire/Circuit/Examples/Paths.lean) and
[PathsSpec.lean](Freiwire/Circuit/Examples/PathsSpec.lean). They show how to
select an implementation using backend capabilities and prove the same
result for every configuration.

## Proving a circuit

[Semantics.lean](Freiwire/Circuit/Semantics.lean) gives two ways to interpret
a circuit under a fixed configuration.

- `Sound.wp c Q` requires `Q` for every result allowed by the constraints.
  A hint can return any value of the declared shape. Use assertions to
  enforce the properties you rely on.
- `Complete.run c = some r` shows that running the hint bodies produces
  `r` and passes every assertion and checked precondition. A failed hint
  stops this run even if the constraints admit a solution.

`Sound.of_run` combines these proofs to establish `Q r`. For loops, see
[the verification condition generator example](Freiwire/Circuit/Examples/VCGenTest.lean).

## Handing a circuit to a backend

[`lift_program`](Freiwire/Circuit/Lift.lean) produces an AST and a certificate
relating it to the source. `Lift.emit` eliminates join points before printing.
Transferring the certificate through that pass requires a well-formedness proof
for the AST. Backend lowering has its own correctness obligations.

A backend must keep every `WI n` witness in range, including inputs and hint
outputs, and preserve the [operation semantics](Freiwire/Circuit/Context.lean).
It must enforce checked preconditions. For unchecked operations the source
supplies a proof. Every capability query must agree with the same configuration
throughout a run, since the answer can change the result.

The [Rust crate](../rust/freiwire/src/lib.rs) documents the printed operations.
When changing the format, compare `Lift.emit` output with the
[fixtures](../rust/fixtures/freiwire/). The Rust round-trip tests check that
the parser and printer agree with each other.
