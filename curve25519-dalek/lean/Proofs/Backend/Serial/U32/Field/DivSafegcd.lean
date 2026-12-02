module
public import Curve25519Dalek.Funs
public import Proofs.Representation.FieldElement2625
public import Proofs.Curve25519.Basic
public import Proofs.Helpers.Backend.U32
public import Proofs.Curve25519.Prime
public import Mathlib.Algebra.Field.ZMod
import Proofs.Backend.Serial.U32.Safegcd.Divide
import Proofs.Backend.Serial.U32.Field.WeakReduce
import Proofs.Helpers.ToField2625
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open Curve25519Dalek.backend.serial.u32.field (FieldElement2625)

namespace Curve25519Dalek.backend.serial.u32.field.FieldElement2625

/-- `div_safegcd` returns the quotient modulo `p`, and zero for a divisor that is zero, with limbs
below `2^26`. There is no condition on the limbs of the arguments: `weak_reduce` brings them
within the bounds of `safegcd::divide`. -/
@[step]
theorem div_safegcd_spec (self rhs : FieldElement2625) :
    div_safegcd self rhs ⦃ (r : FieldElement2625) =>
      (rhs.asNat % p ≠ 0 → r.asNat * rhs.asNat % p = self.asNat % p) ∧
      (rhs.asNat % p = 0 → r.asNat % p = 0) ∧ r.LimbsLt 26 ⦄ := by
  unfold div_safegcd
  step with weak_reduce_spec as ⟨fe, hmod, hfe26, _⟩
  step with weak_reduce_spec as ⟨fe1, hmod1, _, hfe1b⟩
  step with safegcd.divide_correct fe fe1 (fun i hi => (hfe26 i hi).trans (by norm_num)) hfe1b
    as ⟨r, hr, hrb⟩
  obtain ⟨h1, h0⟩ := mod_of_toField_div hr
  refine ⟨fun hx => ?_, fun hx => h0 (hmod1.trans hx), hrb⟩
  rw [Nat.mul_mod, ← hmod1, ← Nat.mul_mod, ← hmod]
  exact h1 (by rwa [hmod1])

/-- `div_safegcd` on the field elements: the quotient, with `x / 0 = 0`. -/
theorem div_safegcd_toField_spec (self rhs : FieldElement2625) :
    div_safegcd self rhs ⦃ (r : FieldElement2625) =>
      r.toField = self.toField / rhs.toField ∧ r.LimbsLt 26 ⦄ :=
  spec_mono (div_safegcd_spec self rhs) fun _ ⟨h1, h0, hb⟩ => ⟨toField_div_of_mod h1 h0, hb⟩

end Curve25519Dalek.backend.serial.u32.field.FieldElement2625

namespace Curve25519Dalek.Backend

/-- The division of the `u32` backend, as a `Backend` spec. -/
theorem U32.div_spec : U32.DivSpec := fun a b =>
  spec_mono (FieldElement2625.div_safegcd_toField_spec a b) fun _ ⟨h, hb⟩ => ⟨h, hb⟩

end Curve25519Dalek.Backend
