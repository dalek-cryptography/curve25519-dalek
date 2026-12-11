module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd
import Proofs.Backend.Serial.U64.Constants.SafegcdScale
import Proofs.Backend.Serial.U64.Safegcd.ScaledDiv
import Proofs.Backend.Serial.U64.Field.Mul
import Proofs.Helpers.ToField
public section

open Aeneas Aeneas.Std Result
open Safegcd
open Curve25519Dalek.Shared0FieldElement51.Insts
  (CoreOpsArithMulSharedAFieldElement51FieldElement51.mul_spec)

namespace Curve25519Dalek.backend.serial.u64.safegcd

/-- **The translated field division** is the run of `scaled_div` from the cofactor
`x * 2 ^ -590`. -/
@[step]
theorem divide_spec (x z : field.FieldElement51) (hx : x.LimbsLt 54)
    (hz : Limbs.Curve25519.Tight (L5 z)) :
    divide x z ⦃ (r : field.FieldElement51) =>
      r.toField = scaledDivR 31 30 29 9 Limbs.Curve25519.P
        (x.toField * ((2 : ZMod curve25519.p) ^ 590)⁻¹) (Limbs.Curve25519.freeze (L5 z)) ∧
        r.LimbsLt 52 ⦄ := by
  unfold divide
  step as ⟨sc, hsc, hscb⟩
  have hS : sc.LimbsLt 54 := fun j hj => lt_trans (hscb j hj) (by norm_num)
  step with CoreOpsArithMulSharedAFieldElement51FieldElement51.mul_spec x sc hx hS
    as ⟨fe, hfe, hfeb⟩
  step with scaled_div_spec fe z hfeb hz as ⟨r, hr, hrb⟩
  exact ⟨by rw [hr, field.FieldElement51.toField_mul_of_mod hfe,
    eq_inv_of_mul_eq_one_left hsc], hrb⟩

/-- **Correctness of `safegcd::divide`.** For `x` with limbs below `2 ^ 54` and `z` with limbs
of at most `2 ^ 51 + 2 ^ 23`, the function never panics, its result has limbs below `2 ^ 52`,
and it represents the quotient in the field of integers modulo `p` of the elements its
arguments represent (with a quotient by zero being zero). -/
theorem divide_correct (x z : field.FieldElement51) (hx : x.LimbsLt 54)
    (hz : ∀ i : ℕ, i < 5 → z[i]!.val ≤ 2 ^ 51 + 2 ^ 23) :
    divide x z ⦃ (r : field.FieldElement51) =>
      r.toField = x.toField / z.toField ∧ r.LimbsLt 52 ⦄ := by
  have h2 : (2 : ZMod curve25519.p) ^ 590 ≠ 0 :=
    right_ne_zero_of_mul_eq_one Limbs.Curve25519.scale_mul_two_pow
  refine WP.spec_mono (divide_spec x z hx (tight_L5 hz)) fun r ⟨hr, hb⟩ => ⟨?_, hb⟩
  rw [hr, Limbs.Curve25519.scaledDivR_freeze (tight_L5 hz), mul_assoc, inv_mul_cancel₀ h2,
    mul_one, value_L5, ← field.FieldElement51.toField_def]

end Curve25519Dalek.backend.serial.u64.safegcd
