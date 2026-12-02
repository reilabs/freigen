import Freigen.IntSemantics

/-!
The cases `mavros-int-semantics` pins in its own tests (`int-semantics/src/tests.rs`),
checked against the Lean transcription. Negative values are written as their
8-bit patterns (`-7` is `249`).
-/

namespace Freigen.IntSemantics.Examples

open IntSemantics

def ev (op : IntOp) (n a b : Nat) : Outcome n := eval op (BitVec.ofNat n a) (BitVec.ofNat n b)

def val (n v : Nat) : Outcome n := .ok (BitVec.ofNat n v)

/-! ### `arithmetic_overflow_is_rejected_not_wrapped` -/

#guard ev .uAdd 8 200 100 == .error .overflow
#guard ev .uSub 8 1 2 == .error .overflow
#guard ev .uMul 8 16 16 == .error .overflow
#guard ev .sAdd 8 127 1 == .error .overflow
#guard ev .uAdd 8 200 55 == val 8 255
#guard ev .sAdd 8 200 55 == val 8 255

/-! ### `division_rejects_a_zero_divisor_and_the_signed_overflow` -/

#guard [IntOp.uDiv, .sDiv, .uRem, .sRem].all fun op => ev op 8 7 0 == .error .divByZero
#guard ev .sDiv 8 128 255 == .error .divOverflow
#guard ev .sRem 8 128 255 == .error .divOverflow
#guard ev .uDiv 8 128 255 == val 8 0

/-! ### `signed_division_truncates_toward_zero` -/

#guard ev .sDiv 8 249 2 == val 8 253
#guard ev .sRem 8 249 2 == val 8 255
#guard ev .sShr 8 249 1 == val 8 252
#guard ev .sDiv 8 7 254 == val 8 253
#guard ev .sRem 8 7 254 == val 8 1

/-! ### `a_left_shift_wraps_and_only_the_amount_can_reject` -/

#guard ev .shl 8 200 1 == val 8 144
#guard ev .uMul 8 200 2 == .error .overflow
#guard ev .shl 8 64 1 == val 8 128
#guard ev .shl 8 1 7 == val 8 0x80

/-! ### `a_shift_amount_at_or_above_the_width_is_rejected` -/

#guard [IntOp.shl, .uShr, .sShr].all fun op =>
  (ev op 8 1 7).toBool && ev op 8 1 8 == .error .shiftAmount && ev op 8 1 100 == .error .shiftAmount
#guard [IntOp.shl, .uShr].all fun op => ev op 64 1 100 == .error .shiftAmount
#guard ev .shl 32 1 (2 ^ 32 - 1) == .error .shiftAmount

/-! ### `a_right_shift_fills_by_its_reading` -/

#guard ev .uShr 8 0xF0 2 == val 8 0x3C
#guard ev .sShr 8 0xF0 2 == val 8 0xFC
#guard ev .sShr 8 0xF0 7 == val 8 255
#guard ev .sShr 8 0 7 == val 8 0

/-! ### `bitwise_operations_have_no_reading_and_never_reject` -/

#guard ev .and 8 0xF0 0x3C == val 8 0x30
#guard ev .or 8 0xF0 0x3C == val 8 0xFC
#guard ev .xor 8 0xF0 0x3C == val 8 0xCC

/-! ### `comparison_reads_the_patterns_as_the_operation_says` -/

#guard cmp .sLt (0xFB : BitVec 8) 2
#guard !cmp .uLt (0xFB : BitVec 8) 2
#guard cmp .eq (0xFB : BitVec 8) 0xFB
#guard !cmp .eq (0xFB : BitVec 8) 2

/-! ### `a_signed_reading_no_longer_stops_where_the_lowerings_do` -/

#guard ev .sAdd 128 (2 ^ 128 - 1) 1 == val 128 0
#guard ev .sAdd 128 (2 ^ 127) (2 ^ 128 - 1) == .error .overflow
#guard ev .sMul 1000 (2 ^ 1000 - 1) (2 ^ 1000 - 1) == val 1000 1

/-! ### Field casts (`an_integer_cast_into_a_field_…`, `a_field_cast_into_an_integer_…`) -/

abbrev goldilocks : Nat := 2 ^ 64 - 2 ^ 32 + 1

#guard (intToField goldilocks (255 : BitVec 8)).val == 255
#guard (intToField goldilocks (BitVec.ofNat 64 (2 ^ 64 - 1))).val == 2 ^ 32 - 2
#guard (intToField goldilocks (BitVec.ofNat 64 goldilocks)).val == 0
#guard (intToField goldilocks (BitVec.ofNat 64 (goldilocks + 1))).val == 1
#guard fieldToInt 32 (-1 : ZMod goldilocks) == 0
#guard fieldToInt 33 (-1 : ZMod goldilocks) == BitVec.ofNat 33 (2 ^ 32)
#guard fieldToInt 64 (-1 : ZMod goldilocks) == BitVec.ofNat 64 0xFFFF_FFFF_0000_0000
#guard (fieldToInt 1000 (-1 : ZMod goldilocks)).toNat == goldilocks - 1

end Freigen.IntSemantics.Examples
