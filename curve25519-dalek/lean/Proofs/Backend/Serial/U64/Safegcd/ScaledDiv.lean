module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd
import Proofs.Backend.Serial.U64.Safegcd.ApplyRow
import Proofs.Backend.Serial.U64.Safegcd.CofRow
import Proofs.Backend.Serial.U64.Safegcd.Freeze
import Proofs.Backend.Serial.U64.Safegcd.Inner
import Proofs.Backend.Serial.U64.Safegcd.P
import Proofs.Backend.Serial.U64.Safegcd.Round
import Proofs.Backend.Serial.U64.Safegcd.Rounds
import Proofs.Backend.Serial.U64.Field.Zero
import Proofs.External.Subtle.Contract
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u64.safegcd

/-- The state before the rounds: the counter `-1`, the modulus with the cofactor `0`, and the
canonical form of `z` with the cofactor `u`. -/
private noncomputable def start (u z : field.FieldElement51) :
    Word 64 × Limbs 64 4 × ZMod curve25519.p × Limbs 64 4 × ZMod curve25519.p :=
  (BitVec.allOnes 64, Limbs.Curve25519.P, 0, Limbs.Curve25519.freeze (L5 z), u.toField)

/-- The loop of `scaled_div`: the rounds that remain, as iterations of `roundR`. Along the
run, the rows of the matrix of each round are small enough for the cofactors
(`Limbs.Curve25519.matBound_innerW`). -/
@[local step]
private theorem scaled_div_loop_spec (u z : field.FieldElement51)
    (hz : Limbs.Curve25519.Tight (L5 z)) (iter : core.ops.range.Range U32) (s : State)
    (hi1 : 1 ≤ iter.start.val) (hi : iter.start.val ≤ iter.end.val)
    (hend : iter.end.val = 10)
    (hs : s.toR = (roundR 31 30 29)^[iter.start.val - 1] (start u z))
    (hd : s.d.LimbsLt 52) (he : s.e.LimbsLt 52) :
    scaled_div_loop iter s ⦃ r =>
      r.toR = (roundR 31 30 29)^[9] (start u z) ∧ r.d.LimbsLt 52 ∧
        r.e.LimbsLt 52 ⦄ := by
  unfold scaled_div_loop
  apply loop.spec_decr_nat (measure := fun (it, _) => 10 - it.start.val)
    (inv := fun (it, s') => it.end.val = 10 ∧ 1 ≤ it.start.val ∧ it.start.val ≤ 10 ∧
      s'.d.LimbsLt 52 ∧ s'.e.LimbsLt 52 ∧
      s'.toR = (roundR 31 30 29)^[it.start.val - 1] (start u z))
  · rintro ⟨it, s'⟩ ⟨hend', hi1', hi', hd', he', hinv⟩
    unfold scaled_div_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec
        as ⟨o, it1, ho, hstart1, hend1⟩
      subst ho
      have hM : (nextW 31 30 29 s'.toR).RowsLe 59 := by
        rw [hinv]
        exact Limbs.Curve25519.matBound_innerW hz u.toField (by omega)
      step as ⟨s1, hs1, hs1d, hs1e⟩
      have hk : it1.start.val - 1 = (it.start.val - 1) + 1 := by omega
      refine ⟨by rw [hend1]; exact hend', by omega, by omega, hs1d, hs1e, ?_, by omega⟩
      rw [hs1, hinv, hk, Function.iterate_succ_apply']
    · step with core.iter.range.IteratorRange.next_U32_none_spec as ⟨o, it1, ho, hit1⟩
      subst ho
      simp only [WP.spec_ok]
      have hk : it.start.val - 1 = 9 := by omega
      refine ⟨?_, hd', he'⟩
      rw [hinv, hk]
  · exact ⟨hend, hi1, by omega, hd, he, hs⟩

/-- **The translated run is `scaledDivR`**, with the cofactors in the field: 10 rounds of 59
division steps on the modulus and the canonical form of `z`, from the cofactor `u`, of which
the last one only computes `f` and its cofactor, from the row of the matrix with the sign of
that `f`. -/
@[step]
theorem scaled_div_spec (u z : field.FieldElement51) (hu : u.LimbsLt 52)
    (hz : Limbs.Curve25519.Tight (L5 z)) :
    scaled_div u z ⦃ (r : field.FieldElement51) =>
      r.toField = scaledDivR 31 30 29 9 Limbs.Curve25519.P u.toField
        (Limbs.Curve25519.freeze (L5 z)) ∧ r.LimbsLt 52 ⦄ := by
  unfold scaled_div
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  step as ⟨fe, hfe, hfeb⟩
  have hfeb' : fe.LimbsLt 52 := fun j hj => lt_trans (hfeb j hj) (by norm_num)
  have hfe0 : fe.toField = 0 := by
    rw [field.FieldElement51.toField_def, hfe]
    exact Nat.cast_zero
  have hinit : ({ zeta := core.num.U64.MAX, f := a1, d := fe, g := a, e := u } : State).toR =
      start u z := by
    simp only [State.toR, start, ha, ha1, hfe0]
    rfl
  step with scaled_div_loop_spec u z hz { start := 1#u32, «end» := ROUNDS } _ (by scalar_tac)
    (by simp [ROUNDS_val]) ROUNDS_val (by rw [hinit]; rfl) hfeb' hu as ⟨s, hs, hsd, hse⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨t, ht⟩
  step as ⟨f, hf⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have hi' : i.bv = (L4 s.f)[0] := by
    rw [hi]
    rfl
  have hi1' : i1.bv = (L4 s.g)[0] := by
    rw [hi1]
    rfl
  have htW : t.toW = nextW 31 30 29 s.toR := by
    rw [ht, hi', hi1']
    rfl
  have htu : t.u.bv = (nextW 31 30 29 s.toR).u := congrArg MatW.u htW
  have htv : t.v.bv = (nextW 31 30 29 s.toR).v := congrArg MatW.v htW
  obtain ⟨hb1, -⟩ : (nextW 31 30 29 s.toR).RowsLe 59 := by
    rw [hs]
    exact Limbs.Curve25519.matBound_innerW hz u.toField le_rfl
  rw [← htu, ← htv] at hb1
  -- the `Choice` is the sign of `f`
  have hi4' : i4 = bif (L4 f).back.msb then 1#u8 else 0#u8 := by
    rw [hi4, u8_of_shr63 i2 i3 hi3, hi2]
    rfl
  step with subtle.Choice.Insts.CoreConvertFromU8.from_spec i4
    (by rw [hi4']; exact isValid_cond _) as ⟨neg, hneg, hneg'⟩
  rw [hi4'] at hneg'
  step as ⟨i5, hi5⟩
  step with U64.Insts.SubtleConditionallySelectable.conditional_select_spec t.u i5 neg hneg
    as ⟨u1, hu1a, hu1b⟩
  step as ⟨i6, hi6⟩
  step with U64.Insts.SubtleConditionallySelectable.conditional_select_spec t.v i6 neg hneg
    as ⟨v1, hv1a, hv1b⟩
  -- the row of the matrix, negated when `f` is negative
  have h0 : UScalar.bv 0#u64 = 0#64 := rfl
  have hu1 : u1.bv = bif (L4 f).back.msb then -t.u.bv else t.u.bv := by
    rw [eq_cond_of_choice hneg' ⟨hu1a, hu1b⟩, Bool.apply_cond U64.bv, hi5]
    simp only [core.num.U64.wrapping_sub_bv_eq, h0, U64.bv, BitVec.zero_sub]
  have hv1 : v1.bv = bif (L4 f).back.msb then -t.v.bv else t.v.bv := by
    rw [eq_cond_of_choice hneg' ⟨hv1a, hv1b⟩, Bool.apply_cond U64.bv, hi6]
    simp only [core.num.U64.wrapping_sub_bv_eq, h0, U64.bv, BitVec.zero_sub]
  step with cof_row_spec s.d s.e u1 v1 hsd hse
    (by rw [hu1, hv1]; exact abs_cond_neg_add_le (by norm_num) hb1 _) as ⟨r, hr, hrb⟩
  refine ⟨?_, hrb⟩
  have hs' : s.toR = (roundR 31 30 29)^[9] (BitVec.allOnes 64, Limbs.Curve25519.P,
      (0 : ZMod curve25519.p), Limbs.Curve25519.freeze (L5 z), u.toField) := hs
  rw [hr, hu1, hv1, hf, htu, htv, scaledDivR, ← hs']
  rfl

end Curve25519Dalek.backend.serial.u64.safegcd
