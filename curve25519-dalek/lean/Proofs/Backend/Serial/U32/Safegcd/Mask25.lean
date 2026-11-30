module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u32.safegcd

@[step]
theorem MASK25_spec : MASK25 ⦃ r => UScalar.bv r = 0x1FFFFFF#32 ⦄ := by
  unfold MASK25
  step*

end Curve25519Dalek.backend.serial.u32.safegcd
