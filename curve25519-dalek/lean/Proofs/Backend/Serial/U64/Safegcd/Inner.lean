module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd
import Proofs.Backend.Serial.U64.Safegcd.Run
import Proofs.Backend.Serial.U64.Safegcd.UnpackRow
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u64.safegcd

/-- **The division steps of a round are `innerW`**: a run of 30 steps and a run of 29 steps on
the lowest words of the operands, and the product of the two matrices, once their rows are
unpacked. -/
@[step]
theorem inner_spec (zeta f g : U64) :
    inner zeta f g ⦃ r => r.toW = innerW 31 30 29 zeta.bv f.bv g.bv ⦄ := by
  unfold inner
  step*
  have e1 := congrArg InnerW.zeta s1_post
  have e2 := congrArg InnerW.hf s1_post
  have e3 := congrArg InnerW.g s1_post
  have e4 := congrArg InnerW.uv s1_post
  have e5 := congrArg InnerW.qr s1_post
  simp only [Inner.toW] at e1 e2 e3 e4 e5
  rw [e1, e2, e3] at s2_post
  have f1 := congrArg InnerW.zeta s2_post
  have f4 := congrArg InnerW.uv s2_post
  have f5 := congrArg InnerW.qr s2_post
  simp only [Inner.toW] at f1 f4 f5
  simp [Matrix.toW, innerW, *]

end Curve25519Dalek.backend.serial.u64.safegcd
