module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u64.safegcd

@[step]
theorem MASK51_spec : MASK51 ⦃ r => UScalar.bv r = 0x7FFFFFFFFFFFF#64 ⦄ := by
  unfold MASK51
  step*

end Curve25519Dalek.backend.serial.u64.safegcd
