# Design: one portable circuit DSL

Status: steps 1, 2 and 4 done; step 3 partly done (blocked on the macro rework).

## Goal

One DSL for every backend (prime-field, F2Z), changed only on the DSL side:

1. A circuit that uses only witness integers ports to every system unchanged.
2. On a prime system, a circuit can branch on the prime (`= X`, `> X`) and
   use the native field there.
3. A circuit can branch on whether the system has bit commitments.
4. F2Z code works with bounded integers, never with `Z` directly.
5. `assertEq` is the only assertion. Range checks are checked conversions
   (`narrow`, `toWI`). No R1CS or spread asserts.
6. Few special ops. Arithmetic is ordinary Lean notation, and constants
   coerce.

Certificates and parametricity in the certificate system (WF) stay the
soundness story.

## Sorts and pure ops

```lean
inductive Sort | wi (n : Nat) | nf          -- closed for now

def Sort.Val [Context] : Sort → Type
| .wi n => BitVec n
| .nf   => ZMod P
```

`WI n := W (.wi n)` is a witness integer of `n` bits. `NF := W .nf` is a
native field witness. `WI 1` is the bit type.

Pure ops are **data**: one enumeration, with a meaning on values.

```lean
/-- Total pure witness operations. -/
inductive PureOp : List Sort → Sort → Type
-- BitVec arithmetic, wrapping
| add n | sub n | mul n | neg n | udiv n | umod n          -- BitVec semantics (x / 0 = 0)
| and n | or n | xor n | not n
| shl n (k : Nat) | lshr n (k : Nat) | rotr n (k : Nat) | …  -- by constants
| shlW n | lshrW n | …                                      -- by witnesses
| extract n (i k : Nat) | append n m | setWidth n m | signExtend n m
-- comparisons and selection: witness bits, not Bool
| eq n | ult n | ule n                   : … → PureOp _ (.wi 1)
| select n                                : PureOp [.wi 1, .wi n, .wi n] (.wi n)
-- spreads
| spread n   : PureOp [.wi n] (.wi (2 * n))
| evenBits n : PureOp [.wi (2 * n)] (.wi n)
| oddBits n  : PureOp [.wi (2 * n)] (.wi n)
-- native field
| nfAdd | nfSub | nfMul | nfNeg | nfInv                     -- 0⁻¹ = 0
| toNF n : PureOp [.wi n] .nf                               -- toNat, cast into ZMod P
-- constants
| const (v : BitVec n) : PureOp [] (.wi n)
| constNF (k : Nat)    : PureOp [] .nf

def PureOp.denote : PureOp as s → HList Sort.Val as → s.Val

/-- Partial operations: a precondition, and a meaning where it holds. -/
inductive PartialOp : List Sort → Sort → Type
| addNoOvf n | subNoOvf n | mulNoOvf n                     -- unsigned only
| narrow n k : PartialOp [.wi n] (.wi k)                   -- the value fits in k bits
| toWI n : PartialOp [.nf] (.wi n)                         -- the value fits in n bits
-- room for division by nonzero, shifts in range, …

def PartialOp.pre    : PartialOp as s → HList Sort.Val as → Prop
def PartialOp.denote : PartialOp as s → HList Sort.Val as → s.Val
```

Notation instances on `WI n` and `NF` (`+`, `*`, `^^^`, `>>>`, `++`, …) and
the coercions `BitVec n → WI n`, `Nat → NF` are all defined by `apply`. They
are unconditional. The sorts carry no algebraic classes, because nobody proves
equalities between witness terms, only between their valuations.

Bits are not special. A hint computes them from the `BitVec`, and the circuit
ties them back with `assertEq x (b₃ ++ b₂ ++ b₁ ++ b₀)` or reads one with
`extract`.

## Context and valuations

```lean
class Context where
  P : Nat                        -- the system's prime; meaningful under HasPrime; never in the AST
  HasPrime : Prop
  W : Sort → Type
  apply  : PureOp as s → HList W as → W s
  applyU : (o : PartialOp as s) → (xs : HList W as) →
    Cert (fun ρ => o.pre (xs.map ρ.val)) → W s
  Cert : Assertion → Type
  [certLogic : CertLogic Cert]
  [certSubsingleton : ∀ A, Subsingleton (Cert A)]

structure Valuation [Context] where
  val : W s → s.Val
  lawful  : ∀ (o : PureOp as s) xs, val (apply o xs) = o.denote (xs.map val)
  lawfulU : ∀ (o : PartialOp as s) xs h,
    o.pre (xs.map val) → val (applyU o xs h) = o.denote (xs.map val)

abbrev Assertion [Context] := Valuation → Prop
```

(`Valuation` and `Cert` refer to each other through `Assertion`. Ordering the
definitions, e.g. by splitting `Context` in two, is a detail.)

- **One law per family.** Simp lemmas such as `ρ.val (a + b) = ρ.val a +
  ρ.val b` follow from `lawful` by unfolding the instance and `denote`. A new
  op means a constructor and a `denote` case, and no new law.
- **The range is built in.** `val : WI n → BitVec n` makes "a `WI n` is an
  `n`-bit value" part of the type. The backend makes it hold for fresh
  witnesses.
- **Unchecked ops** are `applyU`. The certificate is required, because in a
  backend an unchecked op is undefined behaviour when its precondition fails.
  The law is conditional because a certificate guarantees the precondition only
  for satisfying valuations, while the law quantifies over all of them. The
  DSL wraps it, e.g. `a.addNoOvf b h`.

## Effects

`.constraint` scope:

```lean
assertEq (a b : WI n) : Circuit (Cert (fun ρ => ρ.val a = ρ.val b))
assertEq [HasPrime] (a b : NF) : Circuit (Cert (fun ρ => ρ.val a = ρ.val b))

/-- The checked form of a partial op: the circuit is unsatisfiable where `pre` fails. -/
checked (o : PartialOp as s) (xs : HList W as) :
  Circuit (CertW s (fun r ρ => o.pre (xs.map ρ.val) ∧ ρ.val r = o.denote (xs.map ρ.val)))

hint [WitnessOf V β] (body : Hint V) : Circuit β

-- queries
hasPrime  : Circuit (Option (PLift HasPrime))
primeEq (x : BitVec k) : Circuit (Option (PLift (HasPrime ∧ P = x.toNat)))
primeGt (x : BitVec k) : Circuit (Option (PLift (HasPrime ∧ x.toNat < P)))
hasBitCommitments : Circuit Bool
```

`.hint` scope:

```lean
read : W s → Hint s.Val          -- the witness's value
fail : String → Hint α
```

- **`checked` and `applyU` use the same `PartialOp` family.** `checked` is an
  effect because it emits its check. Its result is a fresh witness with a
  certificate.
- **`toWI`** exists only as checked or unchecked. There is no silent-mod
  conversion from `NF`.
- **Range checks are checked conversions.** `checked (narrow n k) x` gives a
  `WI k` with the same value, and makes the circuit unsatisfiable when the
  value doesn't fit in `k` bits. `checked (toWI n) x` does the same from `NF`.
  The backend lowers both: lookups or decomposition on prime, bit commitments
  on F2Z.
- **`NF` effects** (`assertEq`, `NF` hint outputs, `toWI` from `NF`) take
  `[HasPrime]`. Pure `NF` arithmetic outside a `HasPrime` branch never reaches
  a constraint, so it is dead code.
- **Query results.** A query returns evidence when the branch needs a fact in
  its proofs, and a `Bool` when it only affects cost. The evidence is a `Prop`
  about the abstract `P`. Under `P = x.toNat`, `Coe (ZMod x.toNat) NF` is
  available, and `primeGt` makes `toNF` injective on `WI n` for
  `2^n ≤ x.toNat`. Query arguments are ordinary pure values. The backend knows
  them when it builds the circuit.

### Hints

- **No arguments.** The body reads captured witnesses with `read`, as Mavros
  does.
- **The output type is inferred** from what the body returns:

  ```lean
  class WitnessOf (V : Type) (β : outParam Type)
  -- BitVec n ↦ WI n, ZMod P ↦ NF, products, vectors (structures later)
  ```

- **Under the hood,** the effect is indexed by a shape code (a tree of
  `Sort`s), which the instance computes with `β = shape.denoteW` by `rfl`.
  `denoteW` is defined by `casesOn`, so it reduces whatever its indices are.
- **Fresh `WI` outputs are range-checked by the backend.** Fresh `NF` outputs
  are raw and need `[HasPrime]`.

```lean
let (q, r) ← hint do
  let x ← read a; let y ← read b
  pure (x / y, x % y)
```

## Library-level escape hatches

The DSL doesn't hardcode native-field gadgets. Library code builds them, e.g.
for ECDSA:

```lean
class FieldOps (T : Type) …        -- instances: NF (under P = N), WIMod N (WI-based)

match ← primeEq N with
| some ⟨h⟩ => haveI := h; ecdsa (T := NF)
| none     => ecdsa (T := WIMod N)
```

The macro specializes `T` statically, so there is one AST copy per instance.

## Semantics

- **Soundness** (`Sound.interp`): op results are chosen universally, as for
  certificates and hint outputs today. That covers query answers too:
  `wp (primeEq x) Q := Q none ∧ ∀ h, Q (some h)`. Answers don't need to be
  consistent with each other: evidence rules out contradictory `some`s, and
  each branch is certified on its own.
- **WF** is parametricity in the certificate system, unchanged.
- **Witness generation** builds a valuation step by step: `read w` returns
  `ρ.val w` for the assignment so far. A failing hint, or a `checked` op whose
  precondition fails, fails witgen. Completeness is stated against
  `Valuation`.

## The lift

- AST bases: `wint n`, `fwire`, and `field` for hint values. The model is
  parametric in `[Context]`.
- **`PureOp` is the set of AST primitives on witness bases.** The model's
  primitive denotation is `ctx.apply o`, so one generic lift rule covers every
  pure witness op.
- **What the macro needs:** reducing the hint's shape and the query arguments
  to AST terms, and erasing subsingleton arguments (certificates in `applyU`,
  `PLift` evidence) plus `match` on `Option (PLift _)`. The last two come
  from the structs/subsingletons branch.
- Theorem: `∀ [Context], ProgramCert (lift) …`, which is today's form. No
  change in `Freigen/Free`, `Freigen/CompM` or `Freigen/Ast/Cert.lean`.

## Backends

- **Concrete contexts.**
  - Prime: `HasPrime := True`, `P := p`, `W s :=` expression trees over
    committed witnesses, `val :=` evaluation, which makes `lawful` hold by
    construction.
  - F2Z: `HasPrime := False`, `P` arbitrary, `WI n` represented as bounded
    integers or bits, whichever the backend chooses.
- **Folding queries.** The backend folds queries to its own answers. A
  `some` answer is possible only when it can produce the evidence.
- **The backend owns lowering:** wrapping reductions, spreads (lookups on
  prime, rewiring on F2Z), range checks on fresh witnesses, materialization
  and CSE. Wrapping `*` on wide `WI` is expensive, and that's accepted.
- **Adequacy, per backend:** a satisfying assignment of the emitted system
  yields a lawful `Valuation` under which the certified assertions hold.

## Removed

From the circuit DSL: `assertR1C`, `rangeCheck` (now checked `narrow`/`toWI`), `assertSpread`, the
`intOp*`/`intCast`/`intSExt`/`intConst`/`assertIntEq` effects (now pure ops,
partial ops and `assertEq`), the module structure on `W`, hint arguments, and
the old `Valuation` with its per-op laws.

From F2Z: the `LC ℤ` side and `f2z`. The F2Z backend picks how to represent
`WI n`.

## Plan

Each step ends green (`cd freiwire && lake build`, `cargo test` in `rust/`)
and is a separate PR.

### 1. Infrastructure

The new DSL lived next to the old one until step 2 deleted the old one: it
went in `freiwire/Freiwire/Wire/`, so the old `Circuit/` and its examples kept
building. Step 2 renamed `Wire/` to `Circuit/`.

- `Wire/Context.lean`:
  - `Sort`, `Sort.Val`.
  - `PureOp` and `PartialOp` with `denote`/`pre`.
  - `Context`, `Valuation` (`lawful`, `lawfulU`), `Assertion`, `Cert`,
    `CertLogic`, `CertW s`.
  - Generic lemma `Valuation.val_apply`, plus a simp set that unfolds
    notation into `denote`.
- `Wire/Defs.lean`:
  - scopes `.constraint` / `.hint` and the effects (`assertEq` on `WI n` and
    on `NF`, `checked`, `hint`, the four queries, `read`, `fail`);
  - notation instances and coercions via `apply`;
  - `applyU` wrappers (`addNoOvf`, `narrow`, …);
  - `WitnessOf` and the shape code (`denoteW` by `casesOn`).
- `Wire/Lift.lean`:
  - bases `wint n` / `fwire` / `field`;
  - prims: `PureOp`, plus `field` value prims for hint bodies;
  - the AST ops and the model over `[Context]`;
  - `Rep` (`self`, `cert`, `certW`), `OpRep`, the `Print` instance;
  - one generic lift rule for `apply o xs`, and rules for the effects.
- Rust `rust/freiwire`: the new bases, prims and ops in the `Language` impl,
  so fixtures parse and type-check.
- **Dependency:** `applyU` certificates, query evidence and `match` on
  `Option (PLift _)` need the structs/subsingletons branch. If it hasn't
  landed, step 1 ships those as DSL only, and their lift follows in step 2.
- **Done when** a smoke example per effect lifts, with `#guard_msgs` on the
  AST and `#print axioms` clean.

### 2. Port the ZMod circuits, regenerate fixtures

- Port the old `Circuit/Examples/*` to `Wire/Examples/`:
  - **Int, Loop, Div:** `intOp`… become pure and checked ops; Div's hand
    certificate is redone.
  - **Gadgets** (cube, select, isZero, byteSum, pow8): field gadgets over
    `NF` under `[HasPrime]`, with the evidence an erased parameter of the
    entry point.
  - **Sha256:** hint + `assertSpread` become pure `spread`/`evenBits` plus
    `assertEq`.
  - **Blake2s:** `WI` pure ops.
  - **Struct** (on the structs branch).
- Lift every entry point with `lift_program`, and update the `#guard_msgs`
  goldens.
- Regenerate `rust/fixtures/freiwire/*.sexp` from the new outputs (replacing
  `cube`, `select`, `is_zero`, `byte_sum`, `pow8`, `blake2s_32`). Add `int`,
  `loop`, `div` and `sha256`. Bump the fixture count in
  `rust/freiwire/tests/round_trip.rs`.
- Delete the old DSL: `Circuit/{Context,Defs,Lift,Semantics,Basic,Spread}.lean`
  and `Circuit/Examples/`. Then rename `Wire/` to `Circuit/` (done: the
  namespace is `Freiwire.Circuit`, the monad `Freiwire.Circuit`).
- **Done when** every old example has a lifted counterpart with its
  certificate, and the fixtures round-trip in Rust.
- **Status:** done. Two macro gaps found on the way are in
  `Freigen/Ast/ROADMAP.md` §3: list/vector literals of more than 32 elements
  and pure helpers with parameters such as `[Context]`.

### 3. Port the F2Z circuits, delete the F2Z machinery

- Port the implementations to `Circuit/Examples/`:
  - **Sha256:** deferred to the optimization work (step 5). For now
    `Circuit/Examples/Paths.lean` shows the ways of writing it on a small
    function (`maj` and an addition of bytes): bits (`hasBitCommitments`),
    spread (`primeGt`, hint plus one equation with unchecked additions),
    portable. A full three-path SHA-256 (bits with `2·ch`/`2·maj` through
    xors; mavros' BN254 spread circuit) is in commit `10add0c`; a variant
    for primes above `2^44` (Goldilocks) cuts each spread equation in two
    pieces at a slot boundary, with words in six chunks (cuts at the
    rotation amounts `r` and at `k + r`), every value at most 44 bits.
  - **Modular, P256, EcdsaP256** (`…/Impl.lean`): plain `WI` versions for
    now, with modular arithmetic via checked ops and hints. The `NF`
    branches come in step 5.
- Keep the specifications for step 5: `P256/Reference.lean`,
  `EcdsaP256/Reference.lean`, `Sha256/Model.lean` and `Parameters.lean`. Cut
  them loose from the old `Impl` imports and move them to
  `Circuit/Examples/*/Spec.lean`.
- Lift each port; add goldens and fixtures.
- **Delete:**
  - `F2Z/{Eff,Defs,Gadgets,LC,Semantics,Serialization,SerializationTest,TreeMap,Nondet,Basic}.lean`
    and `F2Z/Correctness/`;
  - `F2Z/Examples/**` except the moved specs: Lemmas, WF, Proofs,
    Correctness, FastWitgen*, Full, Stats;
  - `BenchSha256FastWitgen.lean` and its `lean_exe` in
    `freiwire/lakefile.lean`.
- **Done when** `F2Z/` is gone and every F2Z circuit has a lifted `Circuit`
  counterpart. No correctness proofs yet: they come back in step 5.

### 4. Unified semantics

- **WF** = parametricity in the certificate system. The `circuit-sem` work
  (`CertSys`, `ctx.withCerts`, `Rel`, `WF`, `circuit_wf`) isn't on main, so
  re-establish it in `Circuit/WF.lean` for the new effects. `Rel` cases cover
  `assertEq`, `checked`, `hint` (the bodies' `read`s equal), and queries
  (answers related, evidence irrelevant).
- **Soundness:** `Circuit/Sound.lean`.
  - `Sound.interp ρ`: assertions assumed at a lawful `ρ`. Certificates, hint
    outputs and query answers are chosen universally.
  - The **cert → postcondition theorem**: for a WF circuit, the assertions of
    the returned certificates hold at every lawful `ρ` that satisfies the
    circuit's assertions. Corollaries for `Cert`, `CertW` and structures of
    them.
- **Completeness:** `Circuit/Complete.lean`.
  - Witgen semantics: it extends a partial valuation; `read` is the current
    value; `fail` and a failed `checked` precondition fail.
  - Triples `⦃pre⦄ c ⦃post⦄`: witgen succeeds, the result valuation is lawful
    and satisfies every assertion, and `post` holds.
  - Rules for every effect, bind, `forIn`, `ite`, `match`. A tactic in the
    spirit of `circuit_wf`.
- **Done when** these are proved for the step 2 examples (`Int`, `Gadgets`,
  `Div`), sorry-free.

**Done** (`Circuit/Semantics.lean`; specs in `Circuit/Examples/{Gadgets,Int,Div}Spec.lean`).
Where it differs from the above:

- One file, not three. Constraint scope interprets into predicate transformers
  `PT`, hint scope into `Option`; `soundHandler ρ` (assertions assumed, results
  universal) and `completeHandler ρ` (assertions proved, a checked op's result
  and hint outputs chosen existentially, queries universal) are two handlers
  of the same effects.
- Completeness is stated at a fixed total valuation `ρ` (the one witgen is
  meant to build), over the truth certificate system `ctx.truth ρ`
  (`Cert A := PLift (A ρ)`): `Complete.wp ρ c Q` says the assertions hold at
  `ρ`, every hint body runs at `ρ` to the values `ρ` gives its outputs, and
  `Q` holds. Partial valuations and the order witgen assigns in are not
  modelled.
- WF is `∀ S₁ S₂, Rel R (c S₁) (c S₂)`; `WF.sound`, `WF.cert`, `WF.certW` read
  returned certificates off at every satisfying valuation. Use `wf_eq` for
  ordinary results and `wf_certified` for certified witnesses. The examples
  use `circuit_wf [srcDiv]` and similar calls. A general `match` rule remains
  open.
- `complete_at` selects the truth system. `circuit_wp` simplifies the effects
  in soundness and completeness proofs. `circuit_hint` checks a proposed hint
  value. See the [review plan](circuit-semantics-review.md) for a walkthrough.
- Witness notation (`WI`, `NF`, pure ops, their `Valuation` lemmas,
  `CheckedAssertion`) now takes `[Wires]` rather than `[Context]`, so it is
  shared by contexts that differ only in certificates; without that the
  valuation lemmas don't fire over `ctx.truth ρ`.
- `HasPrime` says the system has a native field, not that its modulus is
  prime. Specs that divide assume `IsUnit` of the divisor (or
  `Fact (Nat.Prime ctx.P)`).

### 5. Correctness, unification, optimization

- **Blake2s for any length.** `Circuit/Examples/Blake2s.lean` is one block,
  `N = 32`. Make it generic in `N` (`ceil(N/64)` compressions, static zero
  padding).
- **Blake2s reference.** A spec `blake2s : ByteArray → ByteArray`, and
  known-answer tests (RFC 7693, plus fixed 32-byte preimages) comparing it
  with the source under a concrete context (`WI n := BitVec n`). So far the
  circuit has only been checked against Python's `hashlib.blake2s` by a
  throwaway evaluator.
- **Correctness of every circuit against its spec:** soundness through the
  cert → postcondition theorem, completeness through triples. Blake2s,
  Sha256 (against `Spec`), Modular, P256 (against Mathlib's affine points),
  EcdsaP256.
- **One implementation per algorithm:**
  - **Sha256:** one copy with bits, spread (wide and Goldilocks) and
    portable paths; see step 3.
  - **Modular / P256 / ECDSA:** a `FieldOps` library with an `NF` instance
    (under `primeEq` of the curve's base or scalar field) and a `WIMod N`
    instance. Each algorithm is written once over `FieldOps`.
- **Optimize** per backend, using constraint counts. Step 3 deletes the F2Z
  counter (`Stats.lean`), so this needs counts from the Rust backends. Until
  they exist, optimization is limited to op counts on the AST.
- **Done when** every circuit has soundness and completeness theorems, each
  algorithm exists once, and `#print axioms` is clean throughout.
