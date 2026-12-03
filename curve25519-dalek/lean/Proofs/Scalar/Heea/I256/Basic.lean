module
public import Curve25519Dalek.Funs
public import ForHumans.Specs.Representation.Array
import Proofs.Helpers.AsNat
public section

/-! # `I256`: the value of a signed 256-bit integer

`heea.rs` represents a signed integer as a magnitude (four little-endian `u64` limbs) and a sign
flag. The flag may be set on a zero magnitude ("negative zero"); its value is still `0`. -/

open Aeneas Aeneas.Std

namespace Curve25519Dalek.scalar.heea.I256

/-- The magnitude: the little-endian value of the four limbs. -/
@[expose] def mag (x : I256) : ℕ := x.limbs.asNat 64

/-- The value: the magnitude, negated if the sign flag is set. -/
@[expose] def val (x : I256) : ℤ := if x.negative then -(x.mag : ℤ) else x.mag

/-- `asNat` of four digits, unfolded. -/
theorem asNat_four {ty : UScalarTy} (bits : ℕ) (a : Array (UScalar ty) 4#usize) :
    a.asNat bits = a[0]!.val + 2 ^ bits * a[1]!.val + 2 ^ (2 * bits) * a[2]!.val
      + 2 ^ (3 * bits) * a[3]!.val := by
  have h : a.val.length = 4 := by simp
  simp only [Array.asNat_def, Array.getElem!_Nat_eq]
  generalize a.val = l at h ⊢
  match l, h with
  | [x0, x1, x2, x3], _ =>
    simp only [Nat.ofDigits, List.map_cons, List.map_nil, Nat.cast_id, List.getElem!_cons_zero,
      List.getElem!_cons_succ]
    ring

/-- The magnitude in terms of the limbs. -/
theorem mag_eq (x : I256) : x.mag = x.limbs[0]!.val + 2 ^ 64 * x.limbs[1]!.val +
    2 ^ 128 * x.limbs[2]!.val + 2 ^ 192 * x.limbs[3]!.val := by
  rw [mag, asNat_four]

theorem mag_lt (x : I256) : x.mag < 2 ^ 256 := by
  have := (x.limbs[0]!).hBounds
  have := (x.limbs[1]!).hBounds
  have := (x.limbs[2]!).hBounds
  have := (x.limbs[3]!).hBounds
  simp only [UScalarTy.U64_numBits_eq] at *
  rw [mag_eq]
  omega

@[simp] theorem natAbs_val (x : I256) : x.val.natAbs = x.mag := by
  unfold val; split <;> simp

theorem abs_val (x : I256) : |x.val| = x.mag := by
  rw [Int.abs_eq_natAbs, natAbs_val]

theorem val_of_not_negative {x : I256} (h : x.negative = false) : x.val = x.mag := by
  simp [val, h]

theorem val_of_negative {x : I256} (h : x.negative = true) : x.val = -(x.mag : ℤ) := by
  simp [val, h]

theorem val_neg_iff (x : I256) : x.val < 0 ↔ x.negative = true ∧ x.mag ≠ 0 := by
  unfold val; split <;> rename_i h <;> simp [h, Nat.pos_iff_ne_zero]

theorem mag_ZERO : ZERO.mag = 0 := by
  unfold ZERO; rw [mag_eq]; simp [Array.repeat]

theorem negative_ZERO : ZERO.negative = false := by unfold ZERO; rfl

theorem val_ZERO : ZERO.val = 0 := by simp [val, negative_ZERO, mag_ZERO]

theorem mag_ONE : ONE.mag = 1 := by
  unfold ONE; rw [mag_eq]; simp [Array.make]

theorem negative_ONE : ONE.negative = false := by unfold ONE; rfl

theorem val_ONE : ONE.val = 1 := by simp [val, negative_ONE, mag_ONE]

end Curve25519Dalek.scalar.heea.I256
