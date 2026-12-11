module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u32.safegcd

/-- The constant `P` is computed without overflow, and is the modulus `2 ^ 255 - 19` on eight
limbs. -/
@[step]
theorem P_spec : P ⦃ r => L8 r = Limbs.Curve25519.U32.P ⦄ := by
  unfold P
  step*
  · decide
  · have hi : i = 4294967277#u32 := UScalar.eq_of_val_eq (by rw [i_post]; rfl)
    have hi1 : i1 = 2147483647#u32 := UScalar.eq_of_val_eq (by rw [i1_post]; rfl)
    rw [hi, hi1]
    rfl

end Curve25519Dalek.backend.serial.u32.safegcd
