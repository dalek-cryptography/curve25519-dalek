module
public import Curve25519Dalek.Funs
public import Proofs.Representation.FieldElement2625
public import Proofs.Curve25519.Basic
import Proofs.Backend.Serial.U32.Field.FromLimbs
import Proofs.Helpers.FieldElement2625
import Proofs.Helpers.Safegcd.Field32
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP
open Curve25519Dalek.backend.serial.u32.field (FieldElement2625)
open curve25519 (p)
open Safegcd

namespace Curve25519Dalek.backend.serial.u32.constants

/-- The constant `SAFEGCD_SCALE` is `2 ^ -600` in the field, with limbs below `2 ^ 26`. -/
@[step]
theorem SAFEGCD_SCALE_spec :
    SAFEGCD_SCALE ⦃ (r : FieldElement2625) => r.toField * 2 ^ 600 = 1 ∧ r.LimbsLt 26 ⦄ := by
  unfold SAFEGCD_SCALE
  step*
  subst_vars
  refine ⟨?_, by decide⟩
  rw [field.FieldElement2625.toField_def]
  have h : FieldElement2625.asNat (Array.make 10#usize [14499966#u32, 1022434#u32,
      10038445#u32, 18775610#u32, 37923014#u32, 92948#u32, 26054951#u32, 28848299#u32,
      2279685#u32, 17934181#u32]) = Limbs.Curve25519.U32.scale := by
    simp only [field.FieldElement2625.asNat_def, Array.asNat2625_make]
    decide
  rw [h]
  exact Limbs.Curve25519.U32.scale_mul_two_pow

end Curve25519Dalek.backend.serial.u32.constants
