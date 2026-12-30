# Mavros: updating to the new freiwire circuit language

The freiwire circuit language changed. The old language (R1C, range-check and
spread assertions, `wire` linear combinations, checked `IntOp`s) is gone, and
one portable language replaces both it and F2Z. This note is what the mavros
lowering needs to catch up: it lists only the differences from the language
mavros already implements. The core language (blocks, `let`/`if`/loops,
`define`s, `(int n)`/`bool`/`unit`/`prod`/`vec`, the entry point)
is unchanged.

Sources of truth:

- Lean: `freiwire/Freiwire/Circuit/Context.lean` (the sorts and the meaning of
  every operation: `PureOp.denote`, `PartialOp.pre`/`denote`),
  `freiwire/Freiwire/Circuit/Defs.lean` (the effects) and
  `freiwire/Freiwire/Circuit/Lift.lean` (how each prints).
- Rust: `rust/freiwire/src/lib.rs`, with every form's signature in its
  documentation; it parses and prints the whole language.
- Fixtures: `rust/fixtures/freiwire/*.sexp`, all regenerated. `blake2s_32` is
  still the goal program, rewritten in the new language.

## The contract, in one paragraph

A lift certificate relates the source to the lifted AST under the DSL's
representations. The join-point pass used by `Lift.emit` additionally requires
a well-formed AST. Mavros is responsible for preserving those semantics in
the emitted constraints. It must keep every `(wint n)` in `[0, 2^n)`, constrain
operation results to their exact values (including wrapping), enforce
assertions and checked preconditions, and answer queries according to the
configured capabilities. Unchecked operations carry precondition proofs in
the source. See [the proof obligations](arch-case.md#what-the-proofs-establish).

## Types

| Printed | Meaning | Likely HLSSA |
|---|---|---|
| `(wint n)` | witness integer, value in `[0, 2^n)` | `WitnessOf(U(n))` |
| `fwire` | witness element of the native field | `WitnessOf(Field)` |
| `field` | known field element, in hints | `Field` |
| `(int n)`, `bool`, `unit`, `prod`, `vec` | as before | as before |

`wire` is gone; `fwire` replaces it, with no linear-combination structure (it is
just a field element).

## Calling conventions

- **Primitives** (pure operations, unchecked operations, `embed`, the `field`
  operations) take their arguments in order: `(op (add 32) a b)`,
  `(op nfMul a b)`, `(op (unchecked (narrow 8 4)) a)`.
- **Constraint operations** take one argument, the tuple of their arguments:
  `(op (assertEq 32) p)` with `p : (prod (wint 32) (wint 32))`,
  `(op (checked (addNoOvf 8)) p)`. With a single argument, it is that argument:
  `(op (checked (toWI 8)) x)`.
- Operations with no input (`hint`, `hasPrime`, `hasBitCommitments`) take
  `unit`; constants (`const`, `constNF`, `fLit`) take nothing.

## Pure operations on witnesses

Pure: no constraint of their own beyond fixing the result's value. All integer
operations wrap, as Lean's `BitVec`. The backend decides how to constrain them
(for example, `add 256` on BN254 needs a carry and a range check; `xor` needs a
decomposition or a lookup). `n` is the operand width.

| Printed | Signature | Value |
|---|---|---|
| `(add n)` `(sub n)` `(mul n)` | `wint n, wint n → wint n` | mod `2^n` |
| `(neg n)` | `wint n → wint n` | `-a mod 2^n` |
| `(udiv n)` | `wint n, wint n → wint n` | `a / b`, `x / 0 = 0` |
| `(umod n)` | `wint n, wint n → wint n` | `a % b`, `x % 0 = x` |
| `(and n)` `(or n)` `(xor n)` | `wint n, wint n → wint n` | bitwise |
| `(not n)` | `wint n → wint n` | bitwise |
| `(shl n k)` `(lshr n k)` | `wint n → wint n` | by the constant `k`; bits shifted out are lost |
| `(rotr n k)` | `wint n → wint n` | rotate right by the constant `k` |
| `(extract n i k)` | `wint n → wint k` | `k` bits starting at bit `i` (bits past `n` are 0) |
| `(append n m)` | `wint n, wint m → wint (n+m)` | `a ++ b`: `a` in the high bits |
| `(setWidth n m)` | `wint n → wint m` | zero-extend or truncate |
| `(signExtend n m)` | `wint n → wint m` | sign-extend or truncate |
| `(eq n)` `(ult n)` `(ule n)` | `wint n, wint n → wint 1` | `1` if true, else `0` (unsigned) |
| `(select n)` | `wint 1, wint n, wint n → wint n` | `c = 1 ? a : b` |
| `(spread n)` | `wint n → wint 2n` | bit `i` of `a` at bit `2i`, zeros between |
| `(evenBits n)` `(oddBits n)` | `wint 2n → wint n` | the bits at even/odd positions |
| `nfAdd` `nfSub` `nfMul` | `fwire, fwire → fwire` | field arithmetic |
| `nfNeg` | `fwire → fwire` | `-a` |
| `nfInv` | `fwire → fwire` | `a⁻¹`, `0⁻¹ = 0` |
| `(toNF n)` | `wint n → fwire` | `a mod p` |
| `(const n v)` | `→ wint n` | the constant `v` |
| `(constNF k)` | `→ fwire` | `k mod p` |
| `(embed n)` | `int n → wint n` | a known integer as a witness (was `toWitness`) |
| `embedF` | `field → fwire` | a known field element as a witness |

The usual spread tricks arrive as plain arithmetic, for example SHA-256's
`ch(e, f, g) = oddBits(spread e + spread f) ^ oddBits(spread ¬e + spread g)`
(`add 64` on the spreads, which never carries between 2-bit slots). Recognising
these patterns, and lowering `spread`/`evenBits`/`oddBits` to spread lookups,
is a mavros optimisation, not a requirement.

## Partial operations: checked and unchecked

| Printed | Signature | Precondition | Value |
|---|---|---|---|
| `(addNoOvf n)` | `wint n, wint n → wint n` | `a + b < 2^n` | `a + b` |
| `(subNoOvf n)` | `wint n, wint n → wint n` | `b ≤ a` | `a - b` |
| `(mulNoOvf n)` | `wint n, wint n → wint n` | `a · b < 2^n` | `a · b` |
| `(narrow n k)` | `wint n → wint k` | `a < 2^k` | `a` |
| `(toWI n)` | `fwire → wint n` | `a.val < 2^n` | `a` |

- **`(checked o)`**, a constraint operation: the result is a fresh witness. The
  circuit must be unsatisfiable when the precondition fails, and the result
  must equal the value. This is how range checks are expressed now
  (`(checked (narrow n k))`, `(checked (toWI n))`).
- **`(unchecked o)`**, a primitive: the source proved the precondition. Mavros
  may compile it without checking (for example, `addNoOvf` as a plain field add
  with no carry). The result must still equal the value. Emitting nothing for a
  violated precondition is undefined behaviour, but Lean rules that out.

## Assertions

- `(assertEq n)`: `(prod (wint n) (wint n)) → unit`, equality.
- `assertEqF`: `(prod fwire fwire) → unit`, equality.

These are the only assertions. `assertR1C`, `rangeCheck`, `assertSpread` and
`assertIntEq` are gone.

## Hints

```
(let v2 fwire
  (op (hint fwire) v1                ; v1 : unit
    (block body hint (v3 unit)
      (let v4 fwire (fst v0))        ; v0: a witness from the enclosing scope
      (let v5 field (op readF v4))
      (let v8 field (op fInv v5))
      (ret v8))))
```

- `(hint shape)`: `unit → shape`. A shape is `(wint n)`, `fwire`, or
  `prod`/`vec` of shapes.
- The block `body` runs in the `hint` context, takes `unit` and returns the
  shape's values: `(int n)` for `(wint n)` and `field` for `fwire`.
- Hints have no inputs. The body reads witnesses it captures lexically from
  the enclosing scope: `(read n)` for `wint n → int n`, and `readF` for
  `fwire → field`.
- `(op fail v)`: witness generation fails. The result type is any.
- The `field` operations (`fAdd fSub fMul fNeg fInv fEq (fLit n)`) are as
  before. `fDiv` is gone; use `fInv` and `fMul`.
- **Range:** every `(wint n)` a hint returns must be range-checked by the
  backend (`[0, 2^n)`). Only explicit circuit constraints relate the
  outputs to the captured inputs. A failed hint aborts witness
  generation. Its body is ignored when checking soundness.

## Queries

The program can branch on the backend. Each query prints as an operation
returning `bool`, and mavros answers with a constant, then folds the branch:

| Printed | Input | Mavros (BN254) answers |
|---|---|---|
| `hasPrime` | `unit` | `true` |
| `(primeEq k)` | `(int k)` value `x` | `x = p` |
| `(primeGt k)` | `(int k)` value `x` | `x < p` |
| `hasBitCommitments` | `unit` | `false` |

Answers must match the same configuration throughout a run. Without native
support, all three prime queries return `false`. A spurious `true` can supply
invalid evidence. A spurious `false` can change the program's result.
The field operations that constrain (`assertEqF`, `toWI`, hints returning
`fwire`) only appear under a `hasPrime`-style branch, or in a program whose
entry point assumes a prime (like `cube` or `div`). On a prime backend all
field code is native arithmetic, so mavros never needs to reject it.

## Entry point

As before: one input, the private parameter `input`, with a public return.
Mavros range-checks every `(wint n)` in the input (`PrepareEntryPoint`).
`fwire` inputs need no check.

## Old to new

| Old | New |
|---|---|
| `wire` | `fwire` |
| `(uAdd n)` `(uSub n)` `(uMul n)` (rejecting on overflow) | `(checked (addNoOvf n))` `(checked (subNoOvf n))` `(checked (mulNoOvf n))` |
| wrapping add as `bvCast` up, `uAdd`, `bvCast` down | `(add n)`; likewise `(sub n)`, `(mul n)`, `(neg n)` |
| `(uDiv n)` `(uRem n)` | `(udiv n)` `(umod n)`: total now, `x / 0 = 0`, `x % 0 = x` |
| `sAdd sSub sMul sDiv sRem sShr` | gone: no signed operations |
| `(bvAnd n)` `(bvOr n)` `(bvXor n)` | `(and n)` `(or n)` `(xor n)` |
| `(uShl n)` `(uShr n)`, and their `pure` (`IntOpC`) forms | `(shl n k)` `(lshr n k)`: constant amounts only, wrapping; plus `(rotr n k)` |
| `(bvCast n m)` | `(setWidth n m)` |
| `(bvSExt n m)` | `(signExtend n m)` |
| `(toWitness n)` | `(embed n)`, or `(const n v)` for a literal |
| `(assertEq n)` | `(assertEq n)` (unchanged) |
| `wAdd wSub wNeg wScale wOne` | `nfAdd nfSub nfNeg nfMul (constNF 1)` |
| `assertR1C` | `nfMul` and `assertEqF` |
| `(rangeCheck n)` | `(checked (toWI n))` on `fwire`, `(checked (narrow m n))` on `wint m` |
| `(assertSpread n)` | `(spread n)` and `assertEq` |
| `(hint n m) ws` with a `(vec n field)` input | `(hint shape)` with no input, plus `read`/`readF` in the body |
| `fDiv` | `fInv` and `fMul` |
