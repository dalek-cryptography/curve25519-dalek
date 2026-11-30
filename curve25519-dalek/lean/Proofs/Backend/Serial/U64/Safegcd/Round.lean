module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd
import Proofs.Backend.Serial.U64.Safegcd.ApplyRow
import Proofs.Backend.Serial.U64.Safegcd.CofRow
import Proofs.Backend.Serial.U64.Safegcd.Inner
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u64.safegcd

/-- **A round is `roundR`**, when the rows of its matrix have absolute sum at most `2^59`,
which is what applying them to the cofactors needs. The cofactors keep limbs below `2^52`. -/
@[step]
theorem round_spec (s : State) (hd : s.d.LimbsLt 52) (he : s.e.LimbsLt 52)
    (hM : (nextW 31 30 29 s.toR).RowsLe 59) :
    round s ⦃ r => r.toR = roundR 31 30 29 s.toR ∧ r.d.LimbsLt 52 ∧ r.e.LimbsLt 52 ⦄ := by
  unfold round
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨t, ht⟩
  step as ⟨a, ha⟩
  have hi' : i.bv = (L4 s.f)[0] := by
    rw [hi]
    rfl
  have hi1' : i1.bv = (L4 s.g)[0] := by
    rw [hi1]
    rfl
  have htW : t.toW = nextW 31 30 29 s.toR := by
    rw [ht, hi', hi1']
    rfl
  have hu : t.u.bv = (nextW 31 30 29 s.toR).u := congrArg MatW.u htW
  have hv : t.v.bv = (nextW 31 30 29 s.toR).v := congrArg MatW.v htW
  have hq : t.q.bv = (nextW 31 30 29 s.toR).q := congrArg MatW.q htW
  have hr : t.r.bv = (nextW 31 30 29 s.toR).r := congrArg MatW.r htW
  have hzeta : t.zeta.bv = (nextW 31 30 29 s.toR).zeta := congrArg MatW.zeta htW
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

end Curve25519Dalek.backend.serial.u64.safegcd
