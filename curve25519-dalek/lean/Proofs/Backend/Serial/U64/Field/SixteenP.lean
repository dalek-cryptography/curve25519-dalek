module
public import Curve25519Dalek.Funs
public import Proofs.Representation.FieldElement51
public import Proofs.Curve25519.Basic
public import Proofs.Helpers.ByteValues
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open Curve25519Dalek.backend.serial.u64.field (FieldElement51)

namespace Curve25519Dalek.backend.serial.u64.field

/-- The limbs that `SIXTEEN_P` evaluates to. -/
def sixteenP : Array U64 5#usize :=
  Array.make 5#usize [
    36028797018963664#u64, 36028797018963952#u64, 36028797018963952#u64,
    36028797018963952#u64, 36028797018963952#u64
    ]

/-- Computing `SIXTEEN_P = p_times(16)` does not overflow, and yields `sixteenP`. -/
@[step]
theorem SIXTEEN_P_step : SIXTEEN_P ⦃ (r : Array U64 5#usize) => r = sixteenP ⦄ := by
  unfold SIXTEEN_P p_times P_LIMBS sixteenP
  step* <;> simp_all [Array.eq_iff, Array.make, UScalar.eq_equiv, U64.max, U64.size, U64.numBits]

theorem SIXTEEN_P_spec :
    FieldElement51.asNat sixteenP = 16 * p ∧
      (∀ i : ℕ, i < 5 → 2 ^ 55 ≤ sixteenP[i]!.val + 304) ∧
        FieldElement51.LimbsLt 55 sixteenP := by
  unfold sixteenP
  simp only [field.FieldElement51.asNat_def, Array.asNat_def]
  refine ⟨?_, by decide⟩
  apply Nat.add_right_cancel (m := 16 * 19)
  rw [← Nat.mul_add, p_add_nineteen]
  decide
end Curve25519Dalek.backend.serial.u64.field
