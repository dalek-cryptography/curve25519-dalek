module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u32.safegcd

@[step]
theorem LOW_25_BITS_spec : LOW_25_BITS ⦃ r => UScalar.bv r = 0x1FFFFFF#32 ⦄ := by
  unfold LOW_25_BITS
  step*

end Curve25519Dalek.backend.serial.u32.safegcd
