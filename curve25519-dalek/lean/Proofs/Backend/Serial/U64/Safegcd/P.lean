module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u64.safegcd

/-- The constant `P` is computed without overflow, and is the modulus `2 ^ 255 - 19` on four
limbs. -/
@[step]
theorem P_spec : P ⦃ r => L4 r = Limbs.Curve25519.P ⦄ := by
  have h : Limbs.Curve25519.P =
      #v[18446744073709551597#64, 18446744073709551615#64, 18446744073709551615#64,
        9223372036854775807#64] := by decide
  unfold P
  step*
  · decide
  · have hi : i = 18446744073709551597#u64 := UScalar.eq_of_val_eq (by rw [i_post]; rfl)
    have hi1 : i1 = 9223372036854775807#u64 := UScalar.eq_of_val_eq (by rw [i1_post]; rfl)
    rw [hi, hi1, h]
    rfl

end Curve25519Dalek.backend.serial.u64.safegcd
