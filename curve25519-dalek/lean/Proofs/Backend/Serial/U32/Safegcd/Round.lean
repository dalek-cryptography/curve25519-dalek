module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
import Proofs.Backend.Serial.U32.Safegcd.ApplyRow
import Proofs.Backend.Serial.U32.Safegcd.CofRow
import Proofs.Backend.Serial.U32.Safegcd.Inner
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u32.safegcd

/-- **A round is `roundR`**, when the rows of its matrix have absolute sum at most `2^30`,
which is what applying them to the cofactors needs. The cofactors keep limbs below `2^26`. -/
@[step]
theorem round_spec (s : State) (hd : s.d.LimbsLt 26) (he : s.e.LimbsLt 26)
    (hM : (nextW 15 15 15 s.toR).RowsLe 30) :
    round s ⦃ r => r.toR = roundR 15 15 15 s.toR ∧ r.d.LimbsLt 26 ∧ r.e.LimbsLt 26 ⦄ := by
  unfold round
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨t, ht⟩
  step as ⟨a, ha⟩
  have hi' : i.bv = (L8 s.f)[0] := by
    rw [hi]
    rfl
  have hi1' : i1.bv = (L8 s.g)[0] := by
    rw [hi1]
    rfl
  have htW : t.toW = nextW 15 15 15 s.toR := by
    rw [ht, hi', hi1']
    rfl
  have hu : t.u.bv = (nextW 15 15 15 s.toR).u := congrArg MatW.u htW
  have hv : t.v.bv = (nextW 15 15 15 s.toR).v := congrArg MatW.v htW
  have hq : t.q.bv = (nextW 15 15 15 s.toR).q := congrArg MatW.q htW
  have hr : t.r.bv = (nextW 15 15 15 s.toR).r := congrArg MatW.r htW
  have hzeta : t.zeta.bv = (nextW 15 15 15 s.toR).zeta := congrArg MatW.zeta htW
  obtain ⟨hb1, hb2⟩ := hM
  step with cof_row_spec s.d s.e t.u t.v false hd he (by rw [hu, hv]; exact hb1)
    as ⟨d1, hd1, hd1b⟩
  step as ⟨a1, ha1⟩
  step with cof_row_spec s.d s.e t.q t.r false hd he (by rw [hq, hr]; exact hb2)
    as ⟨e1, he1, he1b⟩
  refine ⟨?_, hd1b, he1b⟩
  simp only [State.toR, roundR, ha, ha1, hd1, he1]
  rw [hu, hv, hq, hr, hzeta]
  rfl

end Curve25519Dalek.backend.serial.u32.safegcd
