module
public import Proofs.Scalar.Heea.I256.Basic
public import Mathlib.Data.Nat.Size
import Proofs.Helpers.Iterator
public section

/-! # `I256`: left shift and bit length -/

open Aeneas Aeneas.Std Result Aeneas.Std.WP

namespace Curve25519Dalek.scalar.heea

namespace I256

private theorem U64_size : U64.size = 2 ^ 64 := by rw [U64.size_eq]; norm_num

private theorem val_eq_of_mag {x r : I256} {n : ℕ} (hn : r.negative = x.negative ∨ x.mag = 0)
    (hm : r.mag = x.mag * 2 ^ n) : r.val = x.val * 2 ^ n := by
  rcases hn with hn | hx
  · unfold val
    rw [hn, hm]
    split <;> push_cast <;> ring
  · rw [hx, zero_mul] at hm
    rw [Int.natAbs_eq_zero.mp ((natAbs_val r).trans hm),
      Int.natAbs_eq_zero.mp ((natAbs_val x).trans hx), zero_mul]

private theorem limb_split (u : U64) (b c : ℕ) (hb : b < 64) (hc : c = 64 - b) :
    u.val * 2 ^ b = u.val <<< b % U64.size + 2 ^ 64 * (u.val >>> c) := by
  subst hc
  have h64 : (2 : ℕ) ^ 64 = 2 ^ (64 - b) * 2 ^ b := by rw [← pow_add]; congr 1; omega
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, U64_size, h64]
  have := Nat.mod_add_div (u.val * 2 ^ b) (2 ^ (64 - b) * 2 ^ b)
  rw [Nat.mul_div_mul_right _ _ (by positivity)] at this
  linarith

private theorem limb_or (u v : U64) (b c : ℕ) (hb0 : 0 < b) (hb : b < 64) (hc : c = 64 - b) :
    u.val <<< b % U64.size ||| v.val >>> c = u.val <<< b % U64.size + v.val >>> c := by
  subst hc
  have h64 : (2 : ℕ) ^ 64 = 2 ^ (64 - b) * 2 ^ b := by rw [← pow_add]; congr 1; omega
  have hv : v.val >>> (64 - b) < 2 ^ b := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm, ← h64]
    exact v.hBounds
  rw [Nat.shiftLeft_eq, U64_size, h64, Nat.mul_mod_mul_right, Nat.mul_comm _ (2 ^ b)]
  exact (Nat.two_pow_add_eq_or_of_lt hv _).symm

/-- `wrapping_shl`: multiplication by `2^shift`, when the magnitude doesn't overflow. -/
@[step]
theorem wrapping_shl_spec (x : I256) (shift : U32) (h : x.mag * 2 ^ shift.val < 2 ^ 256) :
    wrapping_shl x shift ⦃ (r : I256) => r.val = x.val * 2 ^ shift.val ∧
      r.mag = x.mag * 2 ^ shift.val ⦄ := by
  suffices hs : wrapping_shl x shift ⦃ (r : I256) => (r.negative = x.negative ∨ x.mag = 0) ∧
      r.mag = x.mag * 2 ^ shift.val ⦄ from
    spec_mono hs fun r ⟨hn, hm⟩ => ⟨val_eq_of_mag hn hm, hm⟩
  unfold wrapping_shl
  split
  · rename_i h0
    have : shift.val = 0 := by simp [h0]
    simp [this]
  split
  · rename_i _ hge
    have hs : 256 ≤ shift.val := by scalar_tac
    have hm0 : x.mag = 0 := by
      by_contra hne
      have : 2 ^ 256 ≤ 2 ^ shift.val := Nat.pow_le_pow_right (by norm_num) hs
      have : 2 ^ shift.val ≤ x.mag * 2 ^ shift.val :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
      omega
    simp [mag_ZERO, hm0]
  rename_i hne hlt
  have hne' : shift.val ≠ 0 := by scalar_tac
  have hlt' : shift.val < 256 := by scalar_tac
  step as ⟨q, hq⟩
  step as ⟨ls, hls⟩
  step as ⟨bs, hbs, _⟩
  have hlsv : ls.val = shift.val / 64 := by scalar_tac
  have hbsv : bs.val = shift.val % 64 := by
    rw [hbs, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
  have hsh : shift.val = 64 * ls.val + bs.val := by omega
  obtain ⟨a0, ha0⟩ : ∃ a, x.limbs[0]! = a := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a, x.limbs[1]! = a := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a, x.limbs[2]! = a := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a, x.limbs[3]! = a := ⟨_, rfl⟩
  have hmx : x.mag * 2 ^ shift.val = 2 ^ (64 * ls.val) * (a0.val * 2 ^ bs.val +
      2 ^ 64 * (a1.val * 2 ^ bs.val) + 2 ^ 128 * (a2.val * 2 ^ bs.val) +
      2 ^ 192 * (a3.val * 2 ^ bs.val)) := by
    rw [hsh, mag_eq, pow_add, ha0, ha1, ha2, ha3]; ring
  split
  · rename_i hb0
    have hb : bs.val = 0 := by simp [hb0]
    simp only [hb, pow_zero, mul_one] at hmx
    split
    · omega
    · rename_i heq
      step*
      refine ⟨by simp, ?_⟩
      have e0 : i1 = a0 := by simp [i1_post, ← ha0]
      have e1 : i2 = a1 := by simp [i2_post, ← ha1]
      have e2 : i3 = a2 := by simp [i3_post, ← ha2]
      subst e0 e1 e2
      rw [heq] at hmx
      rw [hmx] at h ⊢
      rw [mag_eq]
      simp [result3_post, result2_post, result1_post]
      omega
    · rename_i heq
      step*
      refine ⟨by simp, ?_⟩
      have e0 : i1 = a0 := by simp [i1_post, ← ha0]
      have e1 : i2 = a1 := by simp [i2_post, ← ha1]
      subst e0 e1
      rw [heq] at hmx
      rw [hmx] at h ⊢
      rw [mag_eq]
      simp [result2_post, result1_post]
      omega
    · rename_i heq
      step*
      refine ⟨by simp, ?_⟩
      have e0 : i1 = a0 := by simp [i1_post, ← ha0]
      subst e0
      rw [heq] at hmx
      rw [hmx] at h ⊢
      rw [mag_eq]
      simp [result1_post]
      omega
    · rename_i h0 h1 h2 h3
      exfalso
      rcases (by omega : ls.val = 0 ∨ ls.val = 1 ∨ ls.val = 2 ∨ ls.val = 3) with e | e | e | e
      exacts [h0 e, h1 e, h2 e, h3 e]
  rename_i hb0
  have hbpos : 0 < bs.val := Nat.pos_of_ne_zero fun h0 => hb0 (UScalar.eq_of_val_eq (by simp [h0]))
  have hb64 : bs.val < 64 := by omega
  step as ⟨c, hc⟩
  rw [limb_split a0 _ _ hb64 hc, limb_split a1 _ _ hb64 hc, limb_split a2 _ _ hb64 hc,
    limb_split a3 _ _ hb64 hc] at hmx
  split
  · rename_i heq
    step*
    refine ⟨by simp, ?_⟩
    have e0 : i1 = a0 := by simp [i1_post, ← ha0]
    have e1 : i3 = a1 := by simp [i3_post, ← ha1]
    have e2 : i7 = a2 := by simp [i7_post, ← ha2]
    have e3 : i11 = a3 := by simp [i11_post, ← ha3]
    subst e0 e1 e2 e3
    rw [UScalar.val_or, i4_post, i5_post, limb_or _ _ _ _ hbpos hb64 hc] at i6_post
    rw [UScalar.val_or, i8_post, i9_post, limb_or _ _ _ _ hbpos hb64 hc] at i10_post
    rw [UScalar.val_or, i12_post, i13_post, limb_or _ _ _ _ hbpos hb64 hc] at i14_post
    rw [heq] at hmx
    rw [hmx] at h ⊢
    rw [mag_eq]
    simp [result4_post, result3_post, result2_post, result1_post]
    omega
  · rename_i heq
    step*
    refine ⟨by simp, ?_⟩
    have e0 : i1 = a0 := by simp [i1_post, ← ha0]
    have e1 : i3 = a1 := by simp [i3_post, ← ha1]
    have e2 : i7 = a2 := by simp [i7_post, ← ha2]
    subst e0 e1 e2
    rw [UScalar.val_or, i4_post, i5_post, limb_or _ _ _ _ hbpos hb64 hc] at i6_post
    rw [UScalar.val_or, i8_post, i9_post, limb_or _ _ _ _ hbpos hb64 hc] at i10_post
    rw [heq] at hmx
    rw [hmx] at h ⊢
    rw [mag_eq]
    simp [result4_post, result2_post, result1_post]
    omega
  · rename_i heq
    step*
    refine ⟨by simp, ?_⟩
    have e0 : i1 = a0 := by simp [i1_post, ← ha0]
    have e1 : i3 = a1 := by simp [i3_post, ← ha1]
    subst e0 e1
    rw [UScalar.val_or, i4_post, i5_post, limb_or _ _ _ _ hbpos hb64 hc] at i6_post
    rw [heq] at hmx
    rw [hmx] at h ⊢
    rw [mag_eq]
    simp [result4_post, result1_post]
    omega
  · rename_i heq
    step*
    refine ⟨by simp, ?_⟩
    have e0 : i1 = a0 := by simp [i1_post, ← ha0]
    subst e0
    rw [heq] at hmx
    rw [hmx] at h ⊢
    rw [mag_eq]
    simp [result4_post]
    omega
  · rename_i h0 h1 h2 h3
    exfalso
    rcases (by omega : ls.val = 0 ∨ ls.val = 1 ∨ ls.val = 2 ∨ ls.val = 3) with e | e | e | e
    exacts [h0 e, h1 e, h2 e, h3 e]

/-- `Shl::shl` is `wrapping_shl`. -/
@[step]
theorem shl_spec (x : I256) (shift : U32) (h : x.mag * 2 ^ shift.val < 2 ^ 256) :
    Insts.CoreOpsBitShlU32I256.shl x shift ⦃ (r : I256) => r.val = x.val * 2 ^ shift.val ∧
      r.mag = x.mag * 2 ^ shift.val ⦄ := by
  unfold Insts.CoreOpsBitShlU32I256.shl
  exact wrapping_shl_spec x shift h

end I256

private theorem mag_div_mod (v : I256) (j : ℕ) (hj : j < 4) :
    v.mag / 2 ^ (64 * j) % 2 ^ 64 = v.limbs[j]!.val := by
  have := (v.limbs[0]!).hBounds
  have := (v.limbs[1]!).hBounds
  have := (v.limbs[2]!).hBounds
  have := (v.limbs[3]!).hBounds
  simp only [UScalarTy.U64_numBits_eq] at *
  rw [I256.mag_eq]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals omega

private theorem size_eq_log_succ {n : ℕ} (hn : n ≠ 0) : n.size = Nat.log 2 n + 1 := by
  apply le_antisymm
  · exact Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) n)
  · exact Nat.lt_size.mpr (Nat.pow_log_le_self 2 hn)

private theorem size_mul_pow_add {n l low : ℕ} (hl : l ≠ 0) (hlow : low < 2 ^ n) :
    (2 ^ n * l + low).size = n + l.size := by
  have hs : 0 < l.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hl)
  have hlt : l < 2 ^ l.size := Nat.lt_size_self l
  have hge : 2 ^ (l.size - 1) ≤ l := Nat.lt_size.mp (by omega)
  apply le_antisymm
  · rw [Nat.size_le, pow_add]
    calc 2 ^ n * l + low < 2 ^ n * l + 2 ^ n := by omega
      _ = 2 ^ n * (l + 1) := by ring
      _ ≤ 2 ^ n * 2 ^ l.size := Nat.mul_le_mul_left _ hlt
  · have hsub : n + l.size - 1 = n + (l.size - 1) := by omega
    have : n + l.size - 1 < (2 ^ n * l + low).size := by
      rw [Nat.lt_size, hsub, pow_add]
      exact le_add_right (Nat.mul_le_mul_left _ hge)
    omega

private theorem leading_zeros_val (l : U64) (hl : l.val ≠ 0) :
    (core.num.U64.leading_zeros l).val = 64 - l.val.size := by
  have hbv : l.bv ≠ 0 := by
    intro h0
    apply hl
    have := congrArg BitVec.toNat h0
    simpa using this
  have hlog : Nat.log 2 l.val < 64 := by
    have := l.hBounds
    simp only [UScalarTy.U64_numBits_eq] at this
    exact Nat.log_lt_of_lt_pow hl this
  simp only [core.num.U64.leading_zeros, BitVec.leadingZeros, hbv, ↓reduceIte, UScalar.bv_toNat,
    size_eq_log_succ hl]
  change (BitVec.ofNat 32 (64 - Nat.log 2 l.val - 1)).toNat = _
  rw [BitVec.toNat_ofNat]
  omega

private theorem bit_length_loop_spec (v : I256) (k : Usize) (hk : k.val ≤ 4)
    (hv : v.mag < 2 ^ (64 * k.val)) :
    bit_length_i256_loop { iter := { start := 0#usize, «end» := k } } v
      ⦃ (r : U32) => r.val = Nat.size v.mag ⦄ := by
  unfold bit_length_i256_loop
  apply loop.spec_decr_nat (measure := fun it => it.iter.end.val)
    (inv := fun it => it.iter.start = 0#usize ∧ it.iter.end.val ≤ 4 ∧
      v.mag < 2 ^ (64 * it.iter.end.val))
  · rintro ⟨⟨start, k⟩⟩ ⟨hstart, hk, hv⟩
    dsimp only at hstart hk hv
    subst hstart
    unfold bit_length_i256_loop.body
    by_cases hpos : 0 < k.val
    · step with core.iter.adapters.rev.Rev.next_Usize_some_spec
        as ⟨o, it1, e, ho, he, hs, hend⟩
      subst ho
      simp only
      step as ⟨limb, hlimb⟩
      have he4 : e.val < v.limbs.val.length := by simp; omega
      have hl : v.limbs[e.val]! = limb := by simp [hlimb, List.getElem?_eq_getElem he4]
      have hdiv := mag_div_mod v e.val (by omega)
      rw [hl] at hdiv
      have hpow : 2 ^ (64 * k.val) = 2 ^ (64 * e.val) * 2 ^ 64 := by
        rw [← pow_add]; congr 1; omega
      have hq : v.mag / 2 ^ (64 * e.val) = limb.val := by
        rw [← hdiv, Nat.mod_eq_of_lt]
        rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm, ← hpow]
        exact hv
      have hdm := Nat.div_add_mod v.mag (2 ^ (64 * e.val))
      rw [hq] at hdm
      have hlow : v.mag % 2 ^ (64 * e.val) < 2 ^ (64 * e.val) := Nat.mod_lt _ (by positivity)
      split
      · rename_i hne
        have hlv : limb.val ≠ 0 := by
          intro h0
          simp [UScalar.eq_of_val_eq (j := 0#u64) (by simpa using h0)] at hne
        have hlz := leading_zeros_val limb hlv
        have hsz : limb.val.size ≤ 64 := Nat.size_le.mpr (by simpa using limb.hBounds)
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        have hi1v : i1.val = e.val := by rw [hi1]; scalar_tac
        subst hi3
        rw [← hdm, size_mul_pow_add hlv hlow]
        omega
      · rename_i hz
        have hz' : limb.val = 0 := by simp at hz; simp [hz]
        rw [hz', Nat.mul_zero, Nat.zero_add] at hdm
        simp only [WP.spec_ok, hend]
        exact ⟨hs, by omega, hdm ▸ hlow, by omega⟩
    · step with core.iter.adapters.rev.Rev.next_Usize_none_spec as ⟨o, it1, ho⟩
      subst ho
      have hk0 : k.val = 0 := by omega
      rw [hk0] at hv
      have hm : v.mag = 0 := by simpa using hv
      simp [hm]
  · exact ⟨rfl, hk, hv⟩

/-- `bit_length_i256`: the bit length of the magnitude. -/
@[step]
theorem bit_length_i256_spec (v : I256) :
    bit_length_i256 v ⦃ (r : U32) => r.val = Nat.size v.mag ⦄ := by
  unfold bit_length_i256
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, bind_ok]
  exact bit_length_loop_spec v 4#usize (by simp) (by simpa using I256.mag_lt v)

end Curve25519Dalek.scalar.heea
