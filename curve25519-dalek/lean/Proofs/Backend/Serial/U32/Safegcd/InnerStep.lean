module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u32.safegcd

/-- **A division step on words is `InnerW.step`.** -/
@[step]
theorem inner_step_spec (s : Inner) :
    inner_step s ⦃ r => r.toW = InnerW.step s.toW ⦄ := by
  unfold inner_step
  step*
  simp [Inner.toW, InnerW.step, *]

end Curve25519Dalek.backend.serial.u32.safegcd
