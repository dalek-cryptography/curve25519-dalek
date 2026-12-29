module
public import Curve25519Dalek.Funs
public import Proofs.Representation.FieldElement51
public import Proofs.Curve25519.Basic
import Proofs.Backend.Serial.U64.Field.FromLimbs
import Proofs.Helpers.Safegcd.Field
import Proofs.Helpers.ToField
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP
open Curve25519Dalek.backend.serial.u64.field (FieldElement51)
open curve25519 (p)
open Safegcd

namespace Curve25519Dalek.backend.serial.u64.constants

/-- The constant `SAFEGCD_SCALE` is `2 ^ -590` in the field, with limbs below `2 ^ 51`. -/
@[step]
theorem SAFEGCD_SCALE_spec :
    SAFEGCD_SCALE ⦃ (r : FieldElement51) => r.toField * 2 ^ 590 = 1 ∧ r.LimbsLt 51 ⦄ := by
  unfold SAFEGCD_SCALE
  step*
  subst_vars
  refine ⟨?_, by decide⟩
  rw [field.FieldElement51.toField_def]
  have h : FieldElement51.asNat (Array.make 5#usize [455350100828313#u64, 2220611450614815#u64,
      1883777129454140#u64, 856202640923650#u64, 693038257280880#u64]) =
      Limbs.Curve25519.scale := by
    simp only [field.FieldElement51.asNat_def, Array.asNat_def]
    decide
  rw [h]
  exact Limbs.Curve25519.scale_mul_two_pow

end Curve25519Dalek.backend.serial.u64.constants
