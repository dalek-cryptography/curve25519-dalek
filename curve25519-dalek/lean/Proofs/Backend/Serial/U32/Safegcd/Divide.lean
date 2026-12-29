module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
import Proofs.Backend.Serial.U32.Constants.SafegcdScale
import Proofs.Backend.Serial.U32.Safegcd.ScaledDiv
import Proofs.Backend.Serial.U32.Field.Mul
import Proofs.Helpers.ToField2625
public section

open Aeneas Aeneas.Std Result
open Safegcd
open Curve25519Dalek.SharedAFieldElement2625.Insts
  (CoreOpsArithMulSharedBFieldElement2625FieldElement2625.mul_spec)

namespace Curve25519Dalek.backend.serial.u32.safegcd

/-- **The translated field division** is the run of `scaled_div` from the cofactor
`x * 2 ^ -600`. -/
@[step]
theorem divide_spec (x z : field.FieldElement2625)
    (hx : ∀ i : ℕ, i < 10 → x[i]!.val < 3 * 2 ^ 26)
    (hz : Limbs.Curve25519.U32.Tight (L10 z)) :
    divide x z ⦃ (r : field.FieldElement2625) =>
      r.toField = scaledDivR 15 15 15 19 Limbs.Curve25519.U32.P
        (x.toField * ((2 : ZMod curve25519.p) ^ 600)⁻¹)
        (Limbs.Curve25519.U32.freeze (L10 z)) ∧ r.LimbsLt 26 ⦄ := by
  unfold divide
  step as ⟨sc, hsc, hscb⟩
  have hS : ∀ i : ℕ, i < 10 → sc[i]!.val < 3 * 2 ^ 26 :=
    fun j hj => lt_trans (hscb j hj) (by norm_num)
  step with CoreOpsArithMulSharedBFieldElement2625FieldElement2625.mul_spec x sc hx hS
    as ⟨fe, hfe, hfeb⟩
  step with scaled_div_spec fe z hfeb hz as ⟨r, hr, hrb⟩
  exact ⟨by rw [hr, field.FieldElement2625.toField_mul_of_mod hfe,
    eq_inv_of_mul_eq_one_left hsc], hrb⟩

/-- **Correctness of `safegcd::divide`.** For `x` with limbs below `3 * 2 ^ 26` and `z` with limbs
within the bounds of the weak reduction (below `2 ^ 26` at even positions and below
`2 ^ 25 + 2 ^ 18` at odd ones), the function never panics, its result has limbs below `2 ^ 26`,
and it represents the quotient in the field of integers modulo `p` of the elements its
arguments represent (with a quotient by zero being zero). -/
theorem divide_correct (x z : field.FieldElement2625)
    (hx : ∀ i : ℕ, i < 10 → x[i]!.val < 3 * 2 ^ 26)
    (hz : ∀ i : ℕ, i < 10 → z[i]!.val < field.FieldElement2625.limbRadix i + i % 2 * 2 ^ 18) :
    divide x z ⦃ (r : field.FieldElement2625) =>
      r.toField = x.toField / z.toField ∧ r.LimbsLt 26 ⦄ := by
  have h2 : (2 : ZMod curve25519.p) ^ 600 ≠ 0 :=
    right_ne_zero_of_mul_eq_one Limbs.Curve25519.U32.scale_mul_two_pow
  refine WP.spec_mono (divide_spec x z hx (tight_L10 hz)) fun r ⟨hr, hb⟩ => ⟨?_, hb⟩
  rw [hr, Limbs.Curve25519.U32.scaledDivR_freeze (tight_L10 hz), mul_assoc, inv_mul_cancel₀ h2,
    mul_one, value_L10, ← field.FieldElement2625.toField_def]

end Curve25519Dalek.backend.serial.u32.safegcd
