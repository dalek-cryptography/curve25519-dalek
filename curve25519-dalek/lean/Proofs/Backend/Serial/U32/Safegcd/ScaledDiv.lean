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
private noncomputable def start (u : field.FieldElement2625) (z : Array U32 10#usize) :
    Word 32 × Limbs 32 8 × ZMod curve25519.p × Limbs 32 8 × ZMod curve25519.p :=
  (BitVec.allOnes 32, Limbs.Curve25519.U32.P, 0, Limbs.Curve25519.U32.freeze (L10 z), u.toField)

/-- The loop of `scaled_div`: the rounds that remain, as iterations of `roundR`. Along the
run, the rows of the matrix of each round are small enough for the cofactors
(`Limbs.Curve25519.U32.matBound_innerW`). -/
@[local step]
private theorem scaled_div_loop_spec (u : field.FieldElement2625) (z : Array U32 10#usize)
    (hz : Limbs.Curve25519.U32.Tight (L10 z)) (s : State) (i : U32) (hi1 : 1 ≤ i.val)
    (hi : i.val ≤ 20) (hs : s.toR = (roundR 15 15 15)^[i.val - 1] (start u z))
    (hd : s.d.LimbsLt 26) (he : s.e.LimbsLt 26) :
    scaled_div_loop s i ⦃ r =>
      r.toR = (roundR 15 15 15)^[19] (start u z) ∧ r.d.LimbsLt 26 ∧ r.e.LimbsLt 26 ⦄ := by
  have hR := ROUNDS_val
  unfold scaled_div_loop
  apply loop.spec_decr_nat (measure := fun x => 20 - x.2.val)
    (inv := fun x => 1 ≤ x.2.val ∧ x.2.val ≤ 20 ∧ x.1.d.LimbsLt 26 ∧ x.1.e.LimbsLt 26 ∧
      x.1.toR = (roundR 15 15 15)^[x.2.val - 1] (start u z))
  · rintro ⟨s', i'⟩ ⟨hi1', hi', hd', he', hinv⟩
    simp only at hi1' hi' hd' he' hinv ⊢
    unfold scaled_div_loop.body
    by_cases h : i' < ROUNDS
    · simp only [h, ↓reduceIte]
      have hM : (nextW 15 15 15 s'.toR).RowsLe 30 := by
        rw [hinv]
        exact Limbs.Curve25519.U32.matBound_innerW hz u.toField (by scalar_tac)
      step as ⟨s1, hs1, hs1d, hs1e⟩
      step as ⟨i1, hi1v⟩
      have hk : i1.val - 1 = (i'.val - 1) + 1 := by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, hs1d, hs1e, ?_, by scalar_tac⟩
      rw [hs1, hinv, hk, Function.iterate_succ_apply']
    · simp only [h, ↓reduceIte, WP.spec_ok]
      have hk : i'.val - 1 = 19 := by scalar_tac
      refine ⟨?_, hd', he'⟩
      rw [hinv, hk]
  · exact ⟨hi1, hi, hd, he, hs⟩

/-- **The translated run is `scaledDivR`**, with the cofactors in the field: 20 rounds of 30
division steps on the modulus and the canonical form of `z`, from the cofactor `u`, of which
the last one only computes `f` and its cofactor, from the row of the matrix with the sign of
that `f`. -/
@[step]
theorem scaled_div_spec (u : field.FieldElement2625) (z : Array U32 10#usize)
    (hu : u.LimbsLt 26) (hz : Limbs.Curve25519.U32.Tight (L10 z)) :
    scaled_div u z ⦃ (r : field.FieldElement2625) =>
      r.toField = scaledDivR 15 15 15 19 Limbs.Curve25519.U32.P u.toField
        (Limbs.Curve25519.U32.freeze (L10 z)) ∧ r.LimbsLt 26 ⦄ := by
  unfold scaled_div
  step as ⟨a, ha⟩
  step as ⟨fe, hfe, hfeb⟩
  have hfeb' : fe.LimbsLt 26 := hfeb
  have hfe0 : fe.toField = 0 := by
    rw [field.FieldElement2625.toField_def, hfe]
    exact Nat.cast_zero
  have hinit : ({ zeta := core.num.U32.MAX, f := P, d := fe, g := a, e := u } : State).toR =
      start u z := by
    simp only [State.toR, start, ha, L8_P, hfe0]
    rfl
  step with scaled_div_loop_spec u z hz _ 1#u32 (by scalar_tac) (by scalar_tac)
    (by rw [hinit]; rfl) hfeb' hu as ⟨s, hs, hsd, hse⟩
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
