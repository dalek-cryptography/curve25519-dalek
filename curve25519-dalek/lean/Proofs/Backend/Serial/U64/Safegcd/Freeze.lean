module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd
import Proofs.Backend.Serial.U64.Safegcd.Low51BitMask
import Proofs.Backend.Serial.U64.Safegcd.P
import Proofs.Backend.Serial.U64.Safegcd.Sub4
import Proofs.External.Subtle.Contract
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u64.safegcd

private theorem ofNat_mod_eq_and (s : Word 64) :
    BitVec.ofNat 64 (s.toNat % 2 ^ 51) = s &&& 0x7FFFFFFFFFFFF#64 := by
  apply BitVec.eq_of_toNat_eq
  have h := s.isLt
  rw [Limbs.Curve25519.toNat_and_mask51, BitVec.toNat_ofNat]
  omega

/-- `Limbs.carry 51` on five limbs, unfolded. -/
private theorem carry_five_aux (a0 a1 a2 a3 a4 : Word 64) :
    Limbs.carry 51 (#v[a0, a1, a2, a3, a4] : Limbs 64 5) 0#64 =
      (#v[BitVec.ofNat 64 ((a0 + 0#64).toNat % 2 ^ 51),
          BitVec.ofNat 64 ((a1 + (a0 + 0#64) >>> 51).toNat % 2 ^ 51),
          BitVec.ofNat 64 ((a2 + (a1 + (a0 + 0#64) >>> 51) >>> 51).toNat % 2 ^ 51),
          BitVec.ofNat 64 ((a3 + (a2 + (a1 + (a0 + 0#64) >>> 51) >>> 51) >>> 51).toNat % 2 ^ 51),
          BitVec.ofNat 64
            ((a4 + (a3 + (a2 + (a1 + (a0 + 0#64) >>> 51) >>> 51) >>> 51) >>> 51).toNat % 2 ^ 51)],
        (a4 + (a3 + (a2 + (a1 + (a0 + 0#64) >>> 51) >>> 51) >>> 51) >>> 51) >>> 51) := rfl

/-- `Limbs.carry 51` on five limbs: a carry pass with shifts and masks. -/
private theorem carry_five (a0 a1 a2 a3 a4 : Word 64) :
    Limbs.carry 51 (#v[a0, a1, a2, a3, a4] : Limbs 64 5) 0#64 =
      (#v[a0 &&& 0x7FFFFFFFFFFFF#64,
          (a1 + a0 >>> 51) &&& 0x7FFFFFFFFFFFF#64,
          (a2 + (a1 + a0 >>> 51) >>> 51) &&& 0x7FFFFFFFFFFFF#64,
          (a3 + (a2 + (a1 + a0 >>> 51) >>> 51) >>> 51) &&& 0x7FFFFFFFFFFFF#64,
          (a4 + (a3 + (a2 + (a1 + a0 >>> 51) >>> 51) >>> 51) >>> 51) &&& 0x7FFFFFFFFFFFF#64],
        (a4 + (a3 + (a2 + (a1 + a0 >>> 51) >>> 51) >>> 51) >>> 51) >>> 51) := by
  rw [carry_five_aux]
  simp only [BitVec.add_zero, ofNat_mod_eq_and]

/-! `freeze` is split in two phases, which are the functions `Limbs.carry` and
`Limbs.Curve25519.pack`; a conditional subtraction follows them. -/

set_option linter.hashCommand false in
#decompose freeze freeze_decomp
  letRange 0 32 => freezeCarry
  letRange 1 13 => freezePack

/-- First phase of `freeze`: the assertions on the limbs, then the carry pass. -/
add_decl_doc freezeCarry

/-- Second phase of `freeze`: the carried limbs packed in four words. -/
add_decl_doc freezePack

/-- A limb of a tight element, as `index_usize` returns it. -/
private theorem limb_le {a : field.FieldElement51} (ha : Limbs.Curve25519.Tight (L5 a)) (j : ℕ)
    (hj : j < 5) : (a.val[j]'(by scalar_tac)).val ≤ 2 ^ 51 + 2 ^ 23 := by
  have h := ha j hj
  rwa [toNat_L5_getElem a j hj, Array.getElem!_Nat_eq, getElem!_pos a.val j (by scalar_tac)] at h

/-- **The carry pass of `freeze` is `Limbs.carry`**, on limbs of at most `2^51 + 2^23`: the
bound that the assertions check, under which no addition overflows. -/
@[local step]
private theorem freezeCarry_spec (a : field.FieldElement51)
    (ha : Limbs.Curve25519.Tight (L5 a)) :
    freezeCarry a ⦃ (r0 r1 r2 r3 r4 c : U64) =>
      (#v[r0.bv, r1.bv, r2.bv, r3.bv, r4.bv], c.bv) = Limbs.carry 51 (L5 a) 0#64 ⦄ := by
  unfold freezeCarry
  have ha0 := limb_le ha 0 (by norm_num)
  have ha1 := limb_le ha 1 (by norm_num)
  have ha2 := limb_le ha 2 (by norm_num)
  have ha3 := limb_le ha 3 (by norm_num)
  have ha4 := limb_le ha 4 (by norm_num)
  step*
  simp only [L5, carry_five, bv_add_of_val s1_post, bv_add_of_val s2_post,
    bv_add_of_val s3_post, bv_add_of_val s4_post, i_post, i4_post, i6_post, i8_post, i10_post,
    i12_post1, i13_post1, i14_post1, i15_post1, i16_post, r0_post1, r1_post1, r2_post1,
    r3_post1, r4_post1, c_post1, U64.bv]

/-- **The packing of `freeze` is `Limbs.Curve25519.pack`**, on limbs below `2^51`: the pieces
of a word do not overlap, so that no addition overflows. -/
@[local step]
private theorem freezePack_spec (r0 r1 r2 r3 r4 c : U64)
    (hr : Limbs.Bounded (#v[r0.bv, r1.bv, r2.bv, r3.bv, r4.bv] : Limbs 64 5) (2 ^ 51 - 1)) :
    freezePack r0 r1 r2 r3 r4 c ⦃ (w0 w1 w2 w3 : U64) =>
      #v[w0.bv, w1.bv, w2.bv, w3.bv] =
        Limbs.Curve25519.pack #v[r0.bv, r1.bv, r2.bv, r3.bv, r4.bv] c.bv ⦄ := by
  unfold freezePack
  have h0 : r0.val < 2 ^ 51 := by have h := hr 0 (by norm_num); simp at h; omega
  have h1 : r1.val < 2 ^ 51 := by have h := hr 1 (by norm_num); simp at h; omega
  have h2 : r2.val < 2 ^ 51 := by have h := hr 2 (by norm_num); simp at h; omega
  have h3 : r3.val < 2 ^ 51 := by have h := hr 3 (by norm_num); simp at h; omega
  have h4 : r4.val < 2 ^ 51 := by have h := hr 4 (by norm_num); simp at h; omega
  step*
  simp only [Limbs.Curve25519.pack, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ, bv_add_of_val i18_post,
    bv_add_of_val i21_post, bv_add_of_val i24_post, bv_add_of_val i27_post,
    bv_add_of_val i29_post, i17_post1, i19_post1, i20_post1, i22_post1, i23_post1, i25_post1,
    i26_post1, i28_post1, U64.bv]

/-- **`freeze` is `Limbs.Curve25519.freeze`**, on limbs of at most `2^51 + 2^23`: the carry
pass, the packing and one conditional subtraction. -/
@[step]
theorem freeze_spec (a : field.FieldElement51) (ha : Limbs.Curve25519.Tight (L5 a)) :
    freeze a ⦃ r => L4 r = Limbs.Curve25519.freeze (L5 a) ⦄ := by
  rw [freeze_decomp]
  step as ⟨r0, r1, r2, r3, r4, c, hcarry⟩
  have hred : Limbs.Bounded (#v[r0.bv, r1.bv, r2.bv, r3.bv, r4.bv] : Limbs 64 5) (2 ^ 51 - 1) := by
    obtain ⟨-, h, -⟩ := Limbs.carry_spec 51 (c := 0#64) (γ := 1) ha (by simp) (by norm_num)
      (by norm_num)
    rwa [← hcarry] at h
  step as ⟨w0, w1, w2, w3, hpack⟩
  step*
  · intro x y
    exact U64.Insts.SubtleConditionallySelectable.conditional_assign_spec x y c1 c1_post
  · -- the `Choice` is the borrow of the subtraction
    have hc : c1 = bif decide (borrow.val = 1) then 1#u8 else 0#u8 := by
      rw [c1_post1, i30_post]
      exact u8_of_borrow borrow ‹borrow.val ≤ 1›
    have hsub := ‹L4 _ = (Limbs.subb _ _ false).1›
    have hb := ‹decide (borrow.val = 1) = _›
    have hP := ‹L4 a1 = Limbs.Curve25519.P›
    rw [eq_cond_of_choice hc ⟨r_post, r_post1⟩, Bool.apply_cond L4, ← Limbs.select_eq_cond,
      hsub, hb, hP, L4_make, hpack, Limbs.Curve25519.freeze, ← hcarry]
    simp only [Limbs.condSub, Bool.not_false, Bool.and_true]

end Curve25519Dalek.backend.serial.u64.safegcd
