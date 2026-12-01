module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
import Proofs.Backend.Serial.U32.Constants.SafegcdScale
import Proofs.Backend.Serial.U32.Safegcd.ScaledDiv
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u32.safegcd

/-- **The translated field inversion** is the run of `scaled_div` from the cofactor `2 ^ -600`. -/
@[step]
theorem invert_spec (z : field.FieldElement2625) (hz : Limbs.Curve25519.U32.Tight (L10 z)) :
    invert z ⦃ (r : field.FieldElement2625) =>
      r.toField = scaledDivR 15 15 15 19 Limbs.Curve25519.U32.P
        ((2 : ZMod curve25519.p) ^ 600)⁻¹ (Limbs.Curve25519.U32.freeze (L10 z)) ∧
        r.LimbsLt 26 ⦄ := by
  unfold invert
  step as ⟨fe, hfe, hfeb⟩
  step with scaled_div_spec fe z hfeb hz as ⟨r, hr, hrb⟩
  exact ⟨by rw [hr, eq_inv_of_mul_eq_one_left hfe], hrb⟩

/-- **Correctness of `safegcd::invert`.** On ten limbs within the bounds of the weak reduction
(below `2 ^ 26` at even positions and below `2 ^ 25 + 2 ^ 18` at odd ones), the function never
panics, its result has limbs below `2 ^ 26`, and it represents the inverse in the field of
integers modulo `p` of the element its argument represents (with the inverse of zero being
zero). -/
theorem invert_correct (z : field.FieldElement2625)
    (hz : ∀ i : ℕ, i < 10 → z[i]!.val < field.FieldElement2625.limbRadix i + i % 2 * 2 ^ 18) :
    invert z ⦃ (r : field.FieldElement2625) => r.toField = z.toField⁻¹ ∧ r.LimbsLt 26 ⦄ := by
  have h2 : (2 : ZMod curve25519.p) ^ 600 ≠ 0 :=
    right_ne_zero_of_mul_eq_one Limbs.Curve25519.U32.scale_mul_two_pow
  refine WP.spec_mono (invert_spec z (tight_L10 hz)) fun r ⟨hr, hb⟩ => ⟨?_, hb⟩
  rw [hr, Limbs.Curve25519.U32.scaledDivR_freeze (tight_L10 hz), inv_mul_cancel₀ h2, value_L10,
    ← field.FieldElement2625.toField_def, one_div]

end Curve25519Dalek.backend.serial.u32.safegcd
