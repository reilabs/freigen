import Freigen.IntSemantics
import Lean.Data.Json

/-!
Conformance vectors for `Freigen.IntSemantics`, one JSON object per line of
`vectors.jsonl`, checked against the Lean model. The format, which mavros'
`int-semantics` crate can emit from `eval` and `CmpOp`s:

```
{"op": "UAdd", "width": 8, "args": ["200", "100"], "result": {"reject": "Overflow"}}
{"op": "UAdd", "width": 8, "args": ["200", "55"],  "result": {"value": "255"}}
{"op": "ULt",  "width": 8, "args": ["251", "2"],   "result": {"bool": false}}
```

`op` is the crate's `IntOp` (`UAdd` … `Shl`, `UShr`, `SShr`) or `CmpOp`
(`Eq`, `ULt`, `SLt`) name; operands and values are unsigned bit patterns in
decimal; a rejection names the crate's `Reject`. The checked-in file holds the
cases the crate pins in its own tests; generated sweeps replace it.
-/

namespace Freigen.IntSemantics.Vectors

open Lean IntSemantics

def intOp? : String → Option IntOp
| "UAdd" => some .uAdd | "SAdd" => some .sAdd | "USub" => some .uSub | "SSub" => some .sSub
| "UMul" => some .uMul | "SMul" => some .sMul | "UDiv" => some .uDiv | "SDiv" => some .sDiv
| "URem" => some .uRem | "SRem" => some .sRem | "And" => some .and | "Or" => some .or
| "Xor" => some .xor | "Shl" | "UShl" | "SShl" => some .shl | "UShr" => some .uShr
| "SShr" => some .sShr | _ => none

def cmpOp? : String → Option CmpOp
| "Eq" => some .eq | "ULt" => some .uLt | "SLt" => some .sLt | _ => none

def reject? : String → Option Reject
| "Overflow" => some .overflow | "DivByZero" => some .divByZero
| "DivOverflow" => some .divOverflow | "ShiftAmount" => some .shiftAmount | _ => none

def nat (j : Json) : Except String Nat := do
  let s ← j.getStr?
  s.toNat?.elim (.error s!"not a decimal: {s}") pure

/-- Check one vector: `none` if the model agrees. -/
def check (j : Json) : Except String (Option String) := do
  let opName ← j.getObjValAs? String "op"
  let n ← j.getObjValAs? Nat "width"
  let args ← j.getObjValAs? (Array Json) "args"
  let #[a, b] := args | throw s!"two operands expected: {j.compress}"
  let a := BitVec.ofNat n (← nat a)
  let b := BitVec.ofNat n (← nat b)
  let res ← j.getObjVal? "result"
  let disagree := some s!"disagrees: {j.compress}"
  if let some op := intOp? opName then
    let got := eval op a b
    match res.getObjVal? "value", res.getObjValAs? String "reject" with
    | .ok v, _ => return if got == .ok (BitVec.ofNat n (← nat v)) then none else disagree
    | _, .ok r =>
      let some r := reject? r | throw s!"unknown rejection {r}"
      return if got == .error r then none else disagree
    | _, _ => throw s!"bad result: {j.compress}"
  else if let some op := cmpOp? opName then
    let v ← res.getObjValAs? Bool "bool"
    return if cmp op a b == v then none else disagree
  else throw s!"unknown operation {opName}"

/-- Check every vector in a file: the number checked, and the failures. -/
def checkFile (path : System.FilePath) : IO (Nat × Array String) := do
  let mut n := 0
  let mut bad := #[]
  for line in (← IO.FS.lines path) do
    if line.trimAscii.isEmpty then continue
    n := n + 1
    match Json.parse line >>= check with
    | .ok none => pure ()
    | .ok (some e) | .error e => bad := bad.push e
  return (n, bad)

/-- info: 45 vectors, 0 disagreements -/
#guard_msgs in
#eval do
  let (n, bad) ← checkFile "Freigen/Examples/IntSemantics/vectors.jsonl"
  for e in bad.toList.take 10 do IO.println e
  IO.println s!"{n} vectors, {bad.size} disagreements"

end Freigen.IntSemantics.Vectors
