module
public import Proofs.Scalar.Heea.I256.Basic
public import Proofs.Representation.Scalar
public import Proofs.Curve25519.Basic
import Proofs.Helpers.AsNat
import Proofs.Helpers.Bitwise
import Proofs.Constants.BasepointOrder
public section

/-! # `I256`: conversions from and to bytes -/

open Aeneas Aeneas.Std Result Aeneas.Std.WP

/-- A little-endian byte list read as a bit vector has the value of its digits in radix `256`. -/
private theorem BitVec.toNat_fromLEBytes (l : List Byte) :
    (BitVec.fromLEBytes l).toNat = Nat.ofDigits 256 (l.map BitVec.toNat) := by
  induction l with
  | nil => simp [BitVec.fromLEBytes]
  | cons b l ih =>
    have hlt : (BitVec.fromLEBytes l).toNat < 2 ^ (8 * l.length) := (BitVec.fromLEBytes l).isLt
    have hb : b.toNat < 2 ^ 8 := b.isLt
    have hpow : 2 ^ (8 * l.length) * 2 ^ 8 = 2 ^ (8 * (l.length + 1)) := by
      rw [← Nat.pow_add]; ring_nf
    have hlt' : (BitVec.fromLEBytes l).toNat < 2 ^ (8 * (l.length + 1)) :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hsh : (BitVec.fromLEBytes l).toNat <<< 8 < 2 ^ (8 * (l.length + 1)) := by
      rw [Nat.shiftLeft_eq, ← hpow]
      exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    have hb' : b.toNat < 2 ^ (8 * (l.length + 1)) :=
      lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, List.length_cons, Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hlt',
      Nat.mod_eq_of_lt hsh, Nat.or_shiftLeft_eq_add_pow_mul _ hb, ih, List.map_cons,
      Nat.ofDigits_cons]
    rfl

/-- `u64::from_le_bytes` of eight explicit bytes. -/
@[local step]
private theorem U64_from_le_bytes_make_spec (b0 b1 b2 b3 b4 b5 b6 b7 : U8) (h) :
    lift (core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7] h))
      ⦃ (y : U64) => y.val = b0.val + 2 ^ 8 * b1.val + 2 ^ 16 * b2.val + 2 ^ 24 * b3.val +
        2 ^ 32 * b4.val + 2 ^ 40 * b5.val + 2 ^ 48 * b6.val + 2 ^ 56 * b7.val ⦄ := by
  simp only [spec_ok, lift, core.num.U64.from_le_bytes]
  simp only [UScalar.val, BitVec.toNat_cast, BitVec.toNat_fromLEBytes]
  simp only [Array.make, Array.from_val, List.map_cons, List.map_nil, Nat.ofDigits_cons,
    Nat.ofDigits_nil]
  ring

/-- The eight little-endian bytes of a 64-bit `l`, followed by the higher digits `r`. -/
private theorem limb_digits (l r : ℕ) (hl : l < 2 ^ 64) :
    l % 2 ^ 8 + 2 ^ 8 * (l / 2 ^ 8 % 2 ^ 8 + 2 ^ 8 * (l / 2 ^ 16 % 2 ^ 8 +
      2 ^ 8 * (l / 2 ^ 24 % 2 ^ 8 + 2 ^ 8 * (l / 2 ^ 32 % 2 ^ 8 + 2 ^ 8 * (l / 2 ^ 40 % 2 ^ 8 +
      2 ^ 8 * (l / 2 ^ 48 % 2 ^ 8 + 2 ^ 8 * (l / 2 ^ 56 % 2 ^ 8 + 2 ^ 8 * r))))))) =
      l + 2 ^ 64 * r := by
  omega

namespace Curve25519Dalek.scalar.heea.I256

/-- `from_le_bytes`: the non-negative little-endian value. -/
@[step]
theorem from_le_bytes_spec (bytes : Array U8 32#usize) :
    from_le_bytes bytes ⦃ (r : I256) => r.mag = bytes.asNat 8 ∧ r.negative = false ⦄ := by
  unfold from_le_bytes
  step*
  rw [mag_eq, Array.asNat_eq_sum]
  simp [Finset.sum_range_succ, Array.make, Array.getElem!_Nat_eq, *]
  ring

/-- `From<&Scalar>`: the scalar's (unreduced) value, non-negative. -/
@[step]
theorem from_scalar_spec (s : Scalar) :
    Insts.CoreConvertFromShared0Scalar.from s ⦃ (r : I256) =>
      r.mag = s.asNat ∧ r.negative = false ⦄ := by
  unfold Insts.CoreConvertFromShared0Scalar.from Scalar.to_bytes
  rw [Scalar.asNat_def]
  step*

/-- `(&BASEPOINT_ORDER).into()`: `L`, non-negative. -/
@[step]
theorem into_BASEPOINT_ORDER_spec :
    core.convert.IntoFrom.into Insts.CoreConvertFromShared0Scalar constants.BASEPOINT_ORDER
      ⦃ (r : I256) => r.mag = curve25519.L ∧ r.negative = false ⦄ := by
  rw [← constants.BASEPOINT_ORDER_spec]
  exact from_scalar_spec _

/-- `to_le_bytes`: the little-endian encoding of the magnitude. -/
@[step]
theorem to_le_bytes_spec (x : I256) :
    to_le_bytes x ⦃ (b : Array U8 32#usize) => b.asNat 8 = x.mag ⦄ := by
  unfold to_le_bytes
  step*
  have e0 : x.limbs[0]!.val = i.val := by simp [i_post, Array.getElem!_Nat_eq]
  have e1 : x.limbs[1]!.val = i16.val := by simp [i16_post, Array.getElem!_Nat_eq]
  have e2 : x.limbs[2]!.val = i32.val := by simp [i32_post, Array.getElem!_Nat_eq]
  have e3 : x.limbs[3]!.val = i48.val := by simp [i48_post, Array.getElem!_Nat_eq]
  have h0 := i.hBounds
  have h1 := i16.hBounds
  have h2 := i32.hBounds
  have h3 := i48.hBounds
  rw [mag_eq, e0, e1, e2, e3, Array.asNat_def, Array.make_val]
  simp only [List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil,
    UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, UScalarTy.U64_numBits_eq,
    Nat.shiftRight_eq_div_pow, *] at *
  rw [limb_digits _ _ h0, limb_digits _ _ h1, limb_digits _ _ h2, limb_digits _ _ h3]
  ring

end Curve25519Dalek.scalar.heea.I256
