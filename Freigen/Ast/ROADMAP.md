# AST Roadmap (proposal)

What is still missing between the current AST pipeline and F2Z circuits.
This list covers only what remains. The code says how the parts that exist
work. Items are roughly in priority order. Each one names a decision that
must be made before work starts, where there is one.

## 0. Lifting `Circuit` programs: open points

`lift_program … via lift` lifts simple circuits
(`freiwire/Freiwire/Circuit/Examples/Div.lean`). Still missing or rough:

- **Field literals** in the circuit language are `fLit n`, from numerals
  (`0`, `1` and `n ≥ 2` have separate rules). Wires have no literals.
- **Vector literals** have one rule per size (up to 4).
- **Repeated subterms** are translated at each occurrence (`ins[0]` three times
  in `srcMore`), as for every language.
- **Erased values in branches.** Branches (`ite`) reflect their result type,
  so they cannot return values represented by a relation (`Cert`,
  `CertW`). Join points over such values are untested.
- **Representatives.** A value without an AST type is represented by its
  erasure, which must be an atom in scope or a subterm of the source. A
  `Cert` built where no unit value is in scope cannot be represented.
- **Semantics behind the lift.** The circuit lift represents each DSL
  operation by an AST operation, erasing results, block inputs and block
  results at fixed representations. What a certificate means for running a circuit needs
  a theorem: interpreters of the AST and the DSL whose operations commute
  with the erasure (a hint returns fresh wires carrying its block's results, an assertion its
  certificate) give results that agree up to erasure. It needs the DSL's
  semantics as an interpreter first.
- **Binder names in errors.** Errors name a certificate by the rule's binder
  (`r`), not the source's (`c`): the source continuation is substituted
  before its binder name is read.
- **Developer experience.**
  - Rules must type the AST's binders as `(model P).V t`. This is checked (the
    AST may not mention the language's parameters), but the error is
    internal-sounding.
  - The language's parameters keep their binder kinds, so certificates read
    `(P : ℕ) [ctx : Context P]`.
  - Hand-written certificates need many explicit arguments, because Lean cannot
    infer the source context, and elaborates rule arguments before the goal.

## 1. Recursive definitions

**Blocker for most real programs.** `ProgCert.define` certifies a body for
any self-reference, without a function certificate for it, so a body
that calls itself cannot be certified.

- A rule for self-referencing definitions. The function certificate is
  proved by well-founded induction that mirrors the source's termination
  argument. The induction hypothesis certifies recursive calls on smaller
  arguments, so AST termination follows from the same argument.
- Macro support for recursion through the equation compiler (pattern
  matching, `termination_by`): emit a self-referencing AST definition, and
  prove the function certificate by `f.induct` (functional induction) with
  motive `fun y => ∀ x, Ri x y → ExprCert … (src y)`. Each case rewrites
  `src` by `f.eq_def` and walks the body as today; at a recursive call,
  `app` takes that call's induction hypothesis. `f.induct` carries Lean's
  own termination proof, so the macro never derives a measure.
  - Both are generated for structural and well-founded recursion alike
    (checked on v4.37), and keep the body as written: recursive calls to `f`
    itself and `have` bindings. So the macro never needs to recognize the
    compiled form: `Nat.brecOn` for structural recursion, or an
    `@[irreducible]` `f` defined through `f._unary` and `WellFounded.fix`
    over packed arguments for well-founded recursion.
  - Open point: `f.induct` gives one case per control path, with the branch
    conditions as hypotheses, while the walk follows the term (`ite`
    certifies both branches). Each case must first simplify the body by its
    branch conditions. Spike this first.
  - Structural recursion on non-`Nat` arguments (lists, trees, nested or
    mutual types) gets `f.induct` too; it is blocked only on representing
    the argument in the AST.
- Recursors written directly (`Nat.rec`, `List.rec`, `Nat.fold`,
  `List.foldr`, …) have no `f.induct`: `f` is not recursive to Lean. Certify
  them by shape lemmas, one per recursor and proved by its own induction, as
  `forIn'` does for counted loops. Only the recursors F2Z sources use.
- Out of scope: `partial def` (opaque, nothing to prove against) and
  `partial_fixpoint` (needs a `CCPO`, which `Free` cannot have without a
  divergence element; certificates would then only give partial
  correctness, whereas `Corr` proves termination). Sources that loop until a
  condition holds take explicit fuel instead.
- Tests pin that recursion stays symbolic in the emitted AST.

## 2. Loops

`for h : i in lo...<hi` with a `BitVec n` counter and step 1
lifts to `Expr.forRange` (`Ast/Loop.lean`), including `break` with or without
`else` and several mutable variables. Since Lean v4.32, the `do` elaborator
threads mutable variables through the loop as one nested-`Prod` state, which
lifts through `pair`/`fst`/`snd` (`liftedTwoVars` in `Examples/Loop.lean`).
`Examples/ElabShapes.lean` pins the elaborated forms these rely on. Still
missing:

- **`continue` without `else`**, untested. `break` without `else` inlines
  the rest of the body into the branches (`liftedEarly`).
- **`Nat` ranges** (`[a:b]`), which all current F2Z sources use. Their
  counter has no injective `int 32` representation, so they need a bound
  `hi < 2^32` as a side condition.
- **Other ranges**: closed and open bounds, steps other than 1, and
  iteration over arrays and vectors.
- **`while` and `repeat`.** These elaborate to `forIn` over `Lean.Loop`, and
  `Loop.forIn` is `repeatM`. Its unfolding lemma (`repeatM_eq`, through
  `Init.Internal.Order.While`) needs a `MonadTail` instance for the source
  monad, so supporting them means providing one for `Src`. Decide together
  with the general `Expr.loop` below.
- **General `Expr.loop`**, certified against source functions defined by
  well-founded recursion with an explicit measure. Decide together with
  item 7 whether F2Z sources need it.

## 3. Source fragment gaps

The macro rejects constructs that ordinary source code produces:

- **Non-dependent conditions on propositions** (`if x < y`, without `h :`).
  The dependent form is supported, so `ite` on a decidable proposition can
  be certified as `dite` with constant branches.
- **Destructuring / `match`**, at least on products (and on `Bool`/`Option`
  if F2Z sources need them). The AST has n-ary sums and `Expr.match`
  (#31), so this is lifter work only.
- **Join points with several arguments**, which come from `let mut` before
  a branch. The `do` elaborator gives them as curried functions: a unit
  `__r`, then one argument per mutable variable (`fun __r a b => …`, called
  as `jp () a b`; pinned in `Examples/ElabShapes.lean`). They need either
  tupling those arguments through `pair`/`fst`/`snd`, or join points with
  several parameters.
- **Functions with several arguments.** Helpers and the entry point take
  exactly one argument. Either curry through tuples automatically, or
  extend definitions.
- **More array forms.** `xs[i.toNat]'h` and `xs.set i.toNat v h` are
  supported, with `BitVec 32` indices and a bounds proof. Missing: `xs[i]!` and
  `getD` (a builtin with a default, or a bounds check in the AST), indices
  of other types, and array literals (`#[a, b]`).
- **List and vector literals of more than 32 elements.** From 33 elements,
  Lean's `[…]` (and so `#v[…]`) elaborates as `%[…]`: chunks joined by
  non-dependent `have`s (`Init/Data/List/Notation.lean`). The lift rejects a
  `have` in a value ("unsupported value"). Zeta-reduce non-dependent `have`s
  in values before walking them. (SHA-256's round constants hit it, as of
  commit `10add0c`: a 4×16 table instead of a flat 64-element vector.)
- **`if` as a value.** `x ^^^ WI.ofBV (if f then 0xFFFFFFFF else 0)` fails
  with "unsupported value": only a monadic `if` lifts. Worked around in
  `Circuit/Examples/Blake2s.lean` (the last-block flag picks between two
  constants with `if … then pure … else pure …`).
- **Bounds conditions on `toNat`.** `if h : i.toNat < n` fails with "no
  builtin decides the condition"; only `if h : i < n` on `BitVec`s lifts.
- **Pure helpers with parameters.** `pureSourceFn` gives up on any implicit or
  instance parameter (e.g. `[ctx : Context]`): a pure helper has no effects to
  unify with the language's, so nothing determines them ("cannot determine the
  parameters of the pure definition"). Fill them from the entry point's
  parameters and assumptions by type, as `assumeParams` does for assumptions.
  Worked around in `Circuit/Examples/Paths.lean`: `majBits` and `majPortable`
  are `Circuit` helpers instead of pure functions on `WI 8`.

## 4. Macro scaling and ergonomics

- **Automatic planning.** Collect the definitions reachable from the entry
  point and put them in dependency order, instead of the explicit `using`
  list.
- **Lazy certificate moves.** `withHeap` moves every function certificate
  at every new heap, so the cost grows with the number of definitions times
  the number of closures. Move only the certificates a body actually uses.
- **`bindLet` is quadratic in the body length.** Each `let` wraps the
  certificate of the whole rest of the body (`mkLetFVars #[y] p`), traversing
  a term the size of the rest. On the old Blake2s compression function this
  was 6.3s of 17s over 511 `let`s (`builtinSucceeds` another 1.3s). Fixing it
  needs a different way to bind atoms in the certificate. Its cost also
  depended on what was lifted earlier in the same file (some cache carries
  over; not pinned down).
- **Lean core slowness, worked around in sources; report upstream.**
  - `get_elem_tactic`'s range extension
    (`Init/Data/Range/Polymorphic/GetElemTactic.lean`) runs nine
    `rw [Std.R*.mem_iff] at *` over every hypothesis for each bounds proof,
    which is slow inside `do` blocks (4.1s vs 0.2s on Blake2s's round loop).
    `Blake2s.lean` adds a `local macro_rules` trying `decide` first.
  - Index proofs by tactic inside dependent binds make the new `do`
    elaborator roughly double its work per bind (0.17s, 0.45s, 1.52s for 2,
    4, 6 binds; out of memory at 8). Term-mode proofs avoid it. Not
    reproduced in plain `Id`; needs a minimal repro.
- **Large definitions.** Profiled on the SHA-256 example of commit `10add0c`
  (`freiwire/Freiwire/Circuit/Examples/Sha256.lean`, since removed; temporary `profileitM` sections around every function of the macro;
  exclusive times). The SHA-256 lift took about 2 minutes, `roundSpread`
  alone about 45s: 33s of it deciding how source types are represented
  (`structTpOf?` 22.8s, `liftRepOf?` 5.5s, `isObj` 4.5s), by trying to
  elaborate a representation in `try`/`catch`, on every `let`, operand and
  rule argument, for `State` (38 leaves) again and again. These answers are
  now cached by type for the lift (`Ctx.typeCache`): `roundSpread` takes
  8.7s, the whole lift about 25s. Heartbeats are counted per definition
  (`withCurrHeartbeats` around each definition's `premise` in `trProgram`),
  as Lean does per declaration. What is left is flat: `astOf` 3.0s,
  `applyEntry` 2.7s, `builtinSucceeds` 2.1s, `applyRule` 2.0s, `matchDefEq`
  1.7s, `discharge` 1.6s, `RuleInst.set` 1.5s, `findRep?` 1.1s (a linear
  scan of `reps` with `isDefEq`), `withHeap` 0.9s. `compressSpread` still
  needs between 200k and 300k heartbeats; not pinned down.
- **Scale tests.** Pin elaboration time and proof size on large generated
  inputs: long definition lists, many call sites, deep binds, and long chains
  of sequential branches.

## 5. Registered rules

- **Rules for source functions.** Users register entries ("this source function ↦
  this AST, with this proof") in the macro's table from outside the macro.
  A hand-lifted definition with its own function certificate is the base
  case. This covers algorithm changes, such as a source recursion
  implemented by an AST loop. Representation changes go through registered
  relations (see item 6).
- **Infer tail-position rules.** Every `_tail` rule (`ite_tail`,
  `dite_tail`, `op_eq_tail`, `app_tail`, and the Circuit ones) is its bind
  rule with `tk := pure` and `k := .ret`, and `x >>= pure` is `x` by `rfl` for
  `Free`. The macro can treat a source `x` in tail position as `x >>= pure`
  and apply the bind rule, discharging the continuation by `ret`. The
  `_tail` theorems, the entries' `tailRule`/`tailArgs` and the `.tail` rule
  kind then go, and rule authors write only the bind form. Hand-written
  certificates using the tail rules are rewritten with the bind rules.

## 6. Closures as values

Closures are call targets only: lambdas passed as values, and function-typed
arguments and results, need a representation of functions, whose erasure
would relate source functions to AST closures. Closures are heap references,
so this is not a function of the value alone. Deferred until a source program
needs it. Representations could also change data layouts (source lists as AST
arrays), which no rule does yet.

## 6b. User-extensible representations

The macro represents a source value in one of three ways. A value of an object
type (`BitVec n`, `Bool`, arrays, vectors and pairs of these) *is* its AST
value: the source variable stands for the AST variable, and every rule relies
on it. A value of another type is represented by the lift (`Lift.Rep`, with an
injective erasure, such as `CertW` by its wire): it is a "ghost" with no AST
variable, only at the top of a type, and only for the lift's own types. A user
structure whose data fields depend on no other field (and a pair of such) is
its packing into the product of its data fields, built into the macro; proof
fields (invariants) are dropped from the packing and carried by the source. Any other source type is
rejected, `UInt32` included (use `BitVec 32`).

Structures still missing:

- **Data fields whose AST type depends on another field** (`n` and
  `Vector α n`): the AST has no dependent types. Such a field could only be
  lifted once `n` is static, by monomorphisation; a structure *parameter*
  (`structure Buf (n : Nat)`) already works.
- **Array literals** (`#[a, b]`), for structures as for any element type.
  Vector literals of structures work.
- **Shared packings.** A structure field read twice is read twice from its
  atom (`snd v` twice); only packings bound for the AST alone are shared.

The goal is one mechanism, open to users, so that custom data is lifted
without changing the macro:

- **Representations.** A representation of a source type `α` is an AST type
  `t` with an injective `enc : α → V t`, registered by the user
  (`@[lift_rep]`). Object types have the identity, `CertW` is its wire, and
  `UInt32` is `int 32` by `toBitVec`. `Lift.Rep` becomes the lift's own
  instances of this.
- **Composition.** Pairs, arrays and vectors of represented types are
  represented by generic instances (`Prod.map`, `Array.map`, `Vector.map`),
  with injectivity and the `get`/`set`/`push` lemmas proved once. Structures
  are an equivalence to a product of their non-`Prop` fields, the one
  generated part an auditor checks.
- **Operations are rules.** Operations on a represented type are ordinary
  `@[lift_rule]`s relating them to AST code through `enc`, e.g. `UInt32`'s
  `+` as `bvAdd`, by `toBitVec (a + b) = toBitVec a + toBitVec b`. No source
  rewriting, no special entries.
- **One relation.** Every source variable has a representation, and every
  premise relates an AST value to a source value by `v = enc a`. The identity
  keeps today's path, where the source variable is the AST variable; the
  ghost machinery, generalized, handles the rest. Rules take represented
  operands with relation premises, discharged from what is known of each
  ghost.
- **Programs.** Program certificates state their input and output through
  representations, so an entry point may take and return represented types
  (today inputs are AST values, and outputs the lift's representations).
- **Several representations** of one source type (`Fin n` kept or as
  `int 32`), each with a default, overridable explicitly; the macro inserts
  conversions where two choices meet.

First test case: `UInt32` sources lowered uniformly with `BitVec 32` (main's
`UInt32` examples, now over `BitVec 32`, should lift to the same ASTs from
`UInt32` sources). A prototype that special-cased `UInt32` in the macro
(definitional rewriting of the source to `BitVec 32`) was dropped: it does
not extend to user types.

## 7. F2Z

The goal of the whole roadmap. It needs its own design pass, which items
1–3 should not wait for.

- An F2Z language, and a handler that encodes AST operations as
  circuit gadgets.
- **Decision:** how payloads that are not data today, such as linear
  combinations, cross effect boundaries: an encoding as data, or new data
  types.
- **Decision:** the numeric types (field elements, bit-vectors of other
  widths) and their builtins.
- Macro support for the F2Z source language, including whatever iteration
  form item 2 settles on.

## 8. External format

`Ast/Print.lean` prints programs as S-expressions with a documented grammar.
Still needed:

- The format's semantics written down for the external compiler, in terms of
  the evaluator: division and remainder by zero, `bv…` wrap-around,
  array lengths modulo 2^32, and when evaluation fails (out-of-bounds access,
  and checked operations where they reject, `Freigen/IntSemantics.lean`).
- A parser and a round-trip test, since the printer promises the format
  can be parsed back. (Done in Rust: `rust/freigen-ast`, with round-trip tests
  on every fixture.)
- **The version header.** `; freigen-sexp v1 <commit>` as the first line of
  every printed program. The Rust parser reads it (`Program::header`), but
  `Lift.emit` does not print it yet.
- **A reference interpreter in Rust.** An `Eval` extension of `Language` in
  `freigen-ast`, mirroring `Ast/Eval`: values for base types, primitive
  results (`Option`, for failure), handlers for operations. `freiwire`
  implements it: witness integers as bigints, fields from a modulus,
  assertions checked, hints run. Test: each fixture's result agrees with
  Lean's. Mavros' tests can use it as the reference for witness generation.

## 9. Passes

Join-point elimination (`Program.joinPoints`) is proved to preserve
`CompM.Eutt`, and so certificates, for well-formed programs. Still missing:

- **Proving `Wf` for lifted programs.** freiwire's `Lift.emit` runs the
  pass before printing, but its correctness needs `Program.Wf`, which nothing
  proves for lifted programs: `blake2s32_emit_correct` takes it as a
  hypothesis. `ast_wf` reaches the maximum recursion depth on Blake2s, by
  `simp only` unfolding and by `delta` alike. Needs a different tactic, or
  `Wf` established by the lift itself.
- **Closures that stay.** A join point with an early-return path, or one
  called more than once outside tail position, stays a closure. Single-use
  closures could be inlined; join points with several arguments (from
  `let mut` before a branch) need the macro to support them first (item 3).
- **Shared infrastructure.** Further passes reuse `Eutt`, `Wf` and the
  reference-relating simulation of `Ast/JoinPoints/Rel.lean`, which is
  specific to this pass today.
