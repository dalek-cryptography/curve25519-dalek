module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
import Proofs.Backend.Serial.U32.Safegcd.Low25Bits
import Proofs.Backend.Serial.U32.Safegcd.Low26Bits
import Proofs.Backend.Serial.U32.Safegcd.P
import Proofs.Backend.Serial.U32.Safegcd.Sub8
import Proofs.External.Subtle.Contract
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u32.safegcd

/-! `freeze` is split in two phases, which are the functions `carry` and `pack` of
`Limbs.Curve25519.U32`; a conditional subtraction follows them. -/

set_option linter.hashCommand false in
#decompose freeze freeze_decomp
  letRange 0 59 => freezeCarry
  letRange 1 24 => freezePack

/-- First phase of `freeze`: the assertions on the limbs, then the carry pass. -/
add_decl_doc freezeCarry

/-- Second phase of `freeze`: the carried limbs packed in eight words. -/
add_decl_doc freezePack

/-- A limb of a tight element, as `index_usize` returns it. -/
private theorem limb_lt {a : field.FieldElement2625} (ha : Limbs.Curve25519.U32.Tight (L10 a))
    (j : ℕ) (hj : j < 10) :
    (a.val[j]'(by scalar_tac)).val < 2 ^ (26 - j % 2) + j % 2 * 2 ^ 18 := by
  have h := ha j hj
  rwa [toNat_L10_getElem a j hj, Array.getElem!_Nat_eq, getElem!_pos a.val j (by scalar_tac)]
    at h

/-- **The carry pass of `freeze` is `Limbs.Curve25519.U32.carry`**, on limbs below `2^26` at
even positions and below `2^25 + 2^18` at odd ones: the bound that the assertions check, under
which no addition overflows. -/
@[local step]
private theorem freezeCarry_spec (a : field.FieldElement2625)
    (ha : Limbs.Curve25519.U32.Tight (L10 a)) :
    freezeCarry a ⦃ (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 c : U32) =>
      (#v[r0.bv, r1.bv, r2.bv, r3.bv, r4.bv, r5.bv, r6.bv, r7.bv, r8.bv, r9.bv],
        c.bv) = Limbs.Curve25519.U32.carry (L10 a) ⦄ := by
  unfold freezeCarry
  have ha0 : (a.val[0]'(by scalar_tac)).val < 2 ^ 26 := by
    simpa using limb_lt ha 0 (by norm_num)
  have ha1 : (a.val[1]'(by scalar_tac)).val < 2 ^ 25 + 2 ^ 18 := by
    simpa using limb_lt ha 1 (by norm_num)
  have ha2 : (a.val[2]'(by scalar_tac)).val < 2 ^ 26 := by
    simpa using limb_lt ha 2 (by norm_num)
  have ha3 : (a.val[3]'(by scalar_tac)).val < 2 ^ 25 + 2 ^ 18 := by
    simpa using limb_lt ha 3 (by norm_num)
  have ha4 : (a.val[4]'(by scalar_tac)).val < 2 ^ 26 := by
    simpa using limb_lt ha 4 (by norm_num)
  have ha5 : (a.val[5]'(by scalar_tac)).val < 2 ^ 25 + 2 ^ 18 := by
    simpa using limb_lt ha 5 (by norm_num)
  have ha6 : (a.val[6]'(by scalar_tac)).val < 2 ^ 26 := by
    simpa using limb_lt ha 6 (by norm_num)
  have ha7 : (a.val[7]'(by scalar_tac)).val < 2 ^ 25 + 2 ^ 18 := by
    simpa using limb_lt ha 7 (by norm_num)
  have ha8 : (a.val[8]'(by scalar_tac)).val < 2 ^ 26 := by
    simpa using limb_lt ha 8 (by norm_num)
  have ha9 : (a.val[9]'(by scalar_tac)).val < 2 ^ 25 + 2 ^ 18 := by
    simpa using limb_lt ha 9 (by norm_num)
  step*
  simp only [L10, Limbs.Curve25519.U32.carry, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ, bv_add_of_val s1_post, bv_add_of_val s2_post,
    bv_add_of_val s3_post, bv_add_of_val s4_post, bv_add_of_val s5_post, bv_add_of_val s6_post,
    bv_add_of_val s7_post, bv_add_of_val s8_post, bv_add_of_val s9_post, i_post, i2_post, i6_post,
    i7_post, i9_post, i10_post, i12_post, i13_post, i15_post, i16_post, i18_post1, i19_post1,
    i20_post1, i21_post1, i22_post1, i23_post1, i24_post1, i25_post1, i26_post1, i27_post,
    i28_post, r0_post1, r1_post1, r2_post1, r3_post1, r4_post1, r5_post1, r6_post1, r7_post1,
    r8_post1, r9_post1, c_post1, U32.bv]

/-- **The packing of `freeze` is `Limbs.Curve25519.U32.pack`**, on limbs below `2^26` at even
positions and below `2^25` at odd ones: the pieces of a word do not overlap, so that no
addition overflows. -/
@[local step]
private theorem freezePack_spec (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 c : U32)
    (hr : Limbs.Curve25519.U32.Reduced
      #v[r0.bv, r1.bv, r2.bv, r3.bv, r4.bv, r5.bv, r6.bv, r7.bv, r8.bv, r9.bv]) :
    freezePack r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 c ⦃ (w0 w1 w2 w3 w4 w5 w6 w7 : U32) =>
      #v[w0.bv, w1.bv, w2.bv, w3.bv, w4.bv, w5.bv, w6.bv, w7.bv] =
        Limbs.Curve25519.U32.pack
          #v[r0.bv, r1.bv, r2.bv, r3.bv, r4.bv, r5.bv, r6.bv, r7.bv, r8.bv, r9.bv] c.bv ⦄ := by
  unfold freezePack
  have h0 : r0.val < 2 ^ 26 := by simpa using hr 0 (by norm_num)
  have h1 : r1.val < 2 ^ 25 := by simpa using hr 1 (by norm_num)
  have h2 : r2.val < 2 ^ 26 := by simpa using hr 2 (by norm_num)
  have h3 : r3.val < 2 ^ 25 := by simpa using hr 3 (by norm_num)
  have h4 : r4.val < 2 ^ 26 := by simpa using hr 4 (by norm_num)
  have h5 : r5.val < 2 ^ 25 := by simpa using hr 5 (by norm_num)
  have h6 : r6.val < 2 ^ 26 := by simpa using hr 6 (by norm_num)
  have h7 : r7.val < 2 ^ 25 := by simpa using hr 7 (by norm_num)
  have h8 : r8.val < 2 ^ 26 := by simpa using hr 8 (by norm_num)
  have h9 : r9.val < 2 ^ 25 := by simpa using hr 9 (by norm_num)
  step*
  simp only [Limbs.Curve25519.U32.pack, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ, bv_add_of_val i30_post,
    bv_add_of_val i33_post, bv_add_of_val i36_post, bv_add_of_val i39_post,
    bv_add_of_val i41_post, bv_add_of_val i44_post, bv_add_of_val i47_post,
    bv_add_of_val i50_post, bv_add_of_val i52_post, i29_post1, i31_post1, i32_post1, i34_post1,
    i35_post1, i37_post1, i38_post1, i40_post1, i42_post1, i43_post1, i45_post1, i46_post1,
    i48_post1, i49_post1, i51_post1, U32.bv]

/-- **`freeze` is `Limbs.Curve25519.U32.freeze`**, on limbs below `2^26` at even positions and
below `2^25 + 2^18` at odd ones: the carry pass, the packing and one conditional subtraction. -/
@[step]
theorem freeze_spec (a : field.FieldElement2625) (ha : Limbs.Curve25519.U32.Tight (L10 a)) :
    freeze a ⦃ r => L8 r = Limbs.Curve25519.U32.freeze (L10 a) ⦄ := by
  rw [freeze_decomp]
  step as ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, c, hcarry⟩
  have hred : Limbs.Curve25519.U32.Reduced
      #v[r0.bv, r1.bv, r2.bv, r3.bv, r4.bv, r5.bv, r6.bv, r7.bv, r8.bv, r9.bv] := by
    have h := (Limbs.Curve25519.U32.carry_spec ha).2.1
    rwa [← hcarry] at h
  step as ⟨w0, w1, w2, w3, w4, w5, w6, w7, hpack⟩
  step*
  · intro x y
    exact U32.Insts.SubtleConditionallySelectable.conditional_assign_spec x y c1 c1_post
  · -- the `Choice` is the borrow of the subtraction
    have hc : c1 = bif decide (borrow.val = 1) then 1#u8 else 0#u8 := by
      rw [c1_post1, i53_post]
      exact u8_of_borrow borrow ‹borrow.val ≤ 1›
    have hsub := ‹L8 _ = (Limbs.subb _ _ false).1›
    have hb := ‹decide (borrow.val = 1) = _›
    have hP := ‹L8 a1 = Limbs.Curve25519.U32.P›
    rw [eq_cond_of_choice hc ⟨r_post, r_post1⟩, Bool.apply_cond L8, ← Limbs.select_eq_cond,
      hsub, hb, hP, L8_make, hpack, Limbs.Curve25519.U32.freeze, ← hcarry]
    simp only [Limbs.condSub, Bool.not_false, Bool.and_true]

end Curve25519Dalek.backend.serial.u32.safegcd
