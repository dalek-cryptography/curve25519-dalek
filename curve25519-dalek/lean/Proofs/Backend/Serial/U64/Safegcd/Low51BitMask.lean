module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u64.safegcd

@[step]
theorem LOW_51_BIT_MASK_spec :
    LOW_51_BIT_MASK ⦃ r => UScalar.bv r = 0x7FFFFFFFFFFFF#64 ⦄ := by
  unfold LOW_51_BIT_MASK
  step*

end Curve25519Dalek.backend.serial.u64.safegcd
