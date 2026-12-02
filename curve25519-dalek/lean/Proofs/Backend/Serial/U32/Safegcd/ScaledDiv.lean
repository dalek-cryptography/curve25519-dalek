module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
import Proofs.Backend.Serial.U32.Safegcd.ApplyRow
import Proofs.Backend.Serial.U32.Safegcd.CofRow
import Proofs.Backend.Serial.U32.Safegcd.Freeze
import Proofs.Backend.Serial.U32.Safegcd.Inner
import Proofs.Backend.Serial.U32.Safegcd.P
import Proofs.Backend.Serial.U32.Safegcd.Round
import Proofs.Backend.Serial.U32.Safegcd.Rounds
import Proofs.Backend.Serial.U32.Field.Zero
import Proofs.External.Subtle.Contract
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u32.safegcd

/-- The state before the rounds: the counter `-1`, the modulus with the cofactor `0`, and the
canonical form of `z` with the cofactor `u`. -/
private noncomputable def start (u z : field.FieldElement2625) :
    Word 32 × Limbs 32 8 × ZMod curve25519.p × Limbs 32 8 × ZMod curve25519.p :=
  (BitVec.allOnes 32, Limbs.Curve25519.U32.P, 0, Limbs.Curve25519.U32.freeze (L10 z), u.toField)

/-- The loop of `scaled_div`: the rounds that remain, as iterations of `roundR`. Along the
run, the rows of the matrix of each round are small enough for the cofactors
(`Limbs.Curve25519.U32.matBound_innerW`). -/
@[local step]
private theorem scaled_div_loop_spec (u z : field.FieldElement2625)
    (hz : Limbs.Curve25519.U32.Tight (L10 z)) (iter : core.ops.range.Range U32) (s : State)
    (hi1 : 1 ≤ iter.start.val) (hi : iter.start.val ≤ iter.end.val)
    (hend : iter.end.val = 20)
    (hs : s.toR = (roundR 15 15 15)^[iter.start.val - 1] (start u z))
    (hd : s.d.LimbsLt 26) (he : s.e.LimbsLt 26) :
    scaled_div_loop iter s ⦃ r =>
      r.toR = (roundR 15 15 15)^[19] (start u z) ∧ r.d.LimbsLt 26 ∧
        r.e.LimbsLt 26 ⦄ := by
  unfold scaled_div_loop
  apply loop.spec_decr_nat (measure := fun (it, _) => 20 - it.start.val)
    (inv := fun (it, s') => it.end.val = 20 ∧ 1 ≤ it.start.val ∧ it.start.val ≤ 20 ∧
      s'.d.LimbsLt 26 ∧ s'.e.LimbsLt 26 ∧
      s'.toR = (roundR 15 15 15)^[it.start.val - 1] (start u z))
  · rintro ⟨it, s'⟩ ⟨hend', hi1', hi', hd', he', hinv⟩
    unfold scaled_div_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec
        as ⟨o, it1, ho, hstart1, hend1⟩
      subst ho
      have hM : (nextW 15 15 15 s'.toR).RowsLe 30 := by
        rw [hinv]
        exact Limbs.Curve25519.U32.matBound_innerW hz u.toField (by omega)
      step as ⟨s1, hs1, hs1d, hs1e⟩
      have hk : it1.start.val - 1 = (it.start.val - 1) + 1 := by omega
      refine ⟨by rw [hend1]; exact hend', by omega, by omega, hs1d, hs1e, ?_, by omega⟩
      rw [hs1, hinv, hk, Function.iterate_succ_apply']
    · step with core.iter.range.IteratorRange.next_U32_none_spec as ⟨o, it1, ho, hit1⟩
      subst ho
      simp only [WP.spec_ok]
      have hk : it.start.val - 1 = 19 := by omega
      refine ⟨?_, hd', he'⟩
      rw [hinv, hk]
  · exact ⟨hend, hi1, by omega, hd, he, hs⟩

/-- **The translated run is `scaledDivR`**, with the cofactors in the field: 20 rounds of 30
division steps on the modulus and the canonical form of `z`, from the cofactor `u`, of which
the last one only computes `f` and its cofactor, from the row of the matrix with the sign of
that `f`. -/
@[step]
theorem scaled_div_spec (u z : field.FieldElement2625) (hu : u.LimbsLt 26)
    (hz : Limbs.Curve25519.U32.Tight (L10 z)) :
    scaled_div u z ⦃ (r : field.FieldElement2625) =>
      r.toField = scaledDivR 15 15 15 19 Limbs.Curve25519.U32.P u.toField
        (Limbs.Curve25519.U32.freeze (L10 z)) ∧ r.LimbsLt 26 ⦄ := by
  unfold scaled_div
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  step as ⟨fe, hfe, hfeb⟩
  have hfeb' : fe.LimbsLt 26 := hfeb
  have hfe0 : fe.toField = 0 := by
    rw [field.FieldElement2625.toField_def, hfe]
    exact Nat.cast_zero
  have hinit : ({ zeta := core.num.U32.MAX, f := a1, d := fe, g := a, e := u } : State).toR =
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
  have hi' : i.bv = (L8 s.f)[0] := by
    rw [hi]
    rfl
  have hi1' : i1.bv = (L8 s.g)[0] := by
    rw [hi1]
    rfl
  have htW : t.toW = nextW 15 15 15 s.toR := by
    rw [ht, hi', hi1']
    rfl
  have htu : t.u.bv = (nextW 15 15 15 s.toR).u := congrArg MatW.u htW
  have htv : t.v.bv = (nextW 15 15 15 s.toR).v := congrArg MatW.v htW
  obtain ⟨hb1, -⟩ : (nextW 15 15 15 s.toR).RowsLe 30 := by
    rw [hs]
    exact Limbs.Curve25519.U32.matBound_innerW hz u.toField le_rfl
  rw [← htu, ← htv] at hb1
  -- the `Choice` is the sign of `f`
  have hi4' : i4 = bif (L8 f).back.msb then 1#u8 else 0#u8 := by
    rw [hi4, u8_of_shr31 i2 i3 hi3, hi2]
    rfl
  step with subtle.Choice.Insts.CoreConvertFromU8.from_spec i4
    (by rw [hi4']; exact isValid_cond _) as ⟨neg, hneg, hneg'⟩
  rw [hi4'] at hneg'
  step as ⟨i5, hi5⟩
  step with U32.Insts.SubtleConditionallySelectable.conditional_select_spec t.u i5 neg hneg
    as ⟨u1, hu1a, hu1b⟩
  step as ⟨i6, hi6⟩
  step with U32.Insts.SubtleConditionallySelectable.conditional_select_spec t.v i6 neg hneg
    as ⟨v1, hv1a, hv1b⟩
  -- the row of the matrix, negated when `f` is negative
  have h0 : UScalar.bv 0#u32 = 0#32 := rfl
  have hu1 : u1.bv = bif (L8 f).back.msb then -t.u.bv else t.u.bv := by
    rw [eq_cond_of_choice hneg' ⟨hu1a, hu1b⟩, Bool.apply_cond U32.bv, hi5]
    simp only [core.num.U32.wrapping_sub_bv_eq, h0, U32.bv, BitVec.zero_sub]
  have hv1 : v1.bv = bif (L8 f).back.msb then -t.v.bv else t.v.bv := by
    rw [eq_cond_of_choice hneg' ⟨hv1a, hv1b⟩, Bool.apply_cond U32.bv, hi6]
    simp only [core.num.U32.wrapping_sub_bv_eq, h0, U32.bv, BitVec.zero_sub]
  step with cof_row_spec s.d s.e u1 v1 hsd hse
    (by rw [hu1, hv1]; exact abs_cond_neg_add_le (by norm_num) hb1 _) as ⟨r, hr, hrb⟩
  refine ⟨?_, hrb⟩
  have hs' : s.toR = (roundR 15 15 15)^[19] (BitVec.allOnes 32, Limbs.Curve25519.U32.P,
      (0 : ZMod curve25519.p), Limbs.Curve25519.U32.freeze (L10 z), u.toField) := hs
  rw [hr, hu1, hv1, hf, htu, htv, scaledDivR, ← hs']
  rfl

end Curve25519Dalek.backend.serial.u32.safegcd
