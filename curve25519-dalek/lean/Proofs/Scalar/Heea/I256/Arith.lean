module
public import Proofs.Scalar.Heea.I256.Basic
import Proofs.Helpers.AsNat
import Proofs.Helpers.Iterator
public section

/-! # `I256`: comparison, negation, addition, subtraction

Addition and subtraction are only specified when the magnitudes don't overflow: then they are the
integer operations on `val`. -/

open Aeneas Aeneas.Std Result Aeneas.Std.WP

namespace Curve25519Dalek.scalar.heea

private theorem ite_ok_or (b c : Bool) :
    (if b = true then ok true else ok c : Result Bool) = ok (b || c) := by
  cases b <;> rfl

private theorem add_post {x y r : U64} {c : Bool}
    (h : if x.val + y.val > UScalar.max .U64 then r.val + U64.size = x.val + y.val ∧ c = true
      else r.val = x.val + y.val ∧ c = false) :
    r.val + 2 ^ 64 * c.toNat = x.val + y.val := by
  split_ifs at h <;> obtain ⟨h, rfl⟩ := h <;> simp only [Bool.toNat_true, Bool.toNat_false] <;>
    scalar_tac

private theorem adc {x y s r : U64} {c ca cb : Bool}
    (h1 : s.val + 2 ^ 64 * ca.toNat = x.val + y.val)
    (h2 : r.val + 2 ^ 64 * cb.toNat = s.val + c.toNat) :
    r.val + 2 ^ 64 * (ca || cb).toNat = x.val + y.val + c.toNat := by
  have := x.hBounds; have := y.hBounds; have := s.hBounds; have := r.hBounds
  simp only [UScalarTy.U64_numBits_eq] at *
  cases ca <;> cases cb <;> cases c <;> simp at * <;> omega

private theorem sub_post {x y r : U64} {c : Bool}
    (h : if x.val < y.val then r.val + y.val = x.val + U64.size ∧ c = true
      else r.val = x.val - y.val ∧ c = false) :
    r.val + y.val = x.val + 2 ^ 64 * c.toNat := by
  split_ifs at h <;> obtain ⟨h, rfl⟩ := h <;> simp only [Bool.toNat_true, Bool.toNat_false] <;>
    scalar_tac

private theorem sbb {x y s r : U64} {c ca cb : Bool}
    (h1 : s.val + y.val = x.val + 2 ^ 64 * ca.toNat)
    (h2 : r.val + c.toNat = s.val + 2 ^ 64 * cb.toNat) :
    r.val + y.val + c.toNat = x.val + 2 ^ 64 * (ca || cb).toNat := by
  have := x.hBounds; have := y.hBounds; have := s.hBounds; have := r.hBounds
  simp only [UScalarTy.U64_numBits_eq] at *
  cases ca <;> cases cb <;> cases c <;> simp at * <;> omega

/-- `add_limbs`: the 256-bit sum, with the carry out. -/
@[step]
theorem add_limbs_spec (a b : Array U64 4#usize) :
    add_limbs a b ⦃ (r : Array U64 4#usize) (c : Bool) =>
      r.asNat 64 + 2 ^ 256 * c.toNat = a.asNat 64 + b.asNat 64 ⦄ := by
  unfold add_limbs
  simp only [ite_ok_or]
  step*
  have h0 := add_post r0_post
  have h1 := adc (add_post r1_base_post) (i4_post ▸ add_post r1_post)
  have h2 := adc (add_post r2_base_post) (i7_post ▸ add_post r2_post)
  have h3 := adc (add_post r3_base_post) (i10_post ▸ add_post r3_post)
  rw [I256.asNat_four, I256.asNat_four _ a, I256.asNat_four _ b]
  subst_vars
  simp [Array.getElem!_Nat_eq]
  omega

/-- `sub_limbs`: the difference, when it is not negative. -/
@[step]
theorem sub_limbs_spec (a b : Array U64 4#usize) (h : b.asNat 64 ≤ a.asNat 64) :
    sub_limbs a b ⦃ (r : Array U64 4#usize) (_ : Bool) =>
      r.asNat 64 = a.asNat 64 - b.asNat 64 ⦄ := by
  unfold sub_limbs
  simp only [ite_ok_or]
  step*
  have h0 := sub_post r0_post
  have h1 := sbb (sub_post r1_base_post) (i4_post ▸ sub_post r1_post)
  have h2 := sbb (sub_post r2_base_post) (i7_post ▸ sub_post r2_post)
  have h3 := sbb (sub_post r3_base_post) (i10_post ▸ sub_post r3_post)
  have := r0.hBounds; have := r1.hBounds; have := r2.hBounds; have := r3.hBounds
  rw [I256.asNat_four _ a, I256.asNat_four _ b] at h
  rw [I256.asNat_four, I256.asNat_four _ a, I256.asNat_four _ b]
  subst_vars
  simp [Array.getElem!_Nat_eq] at *
  omega

/-- If the limbs above `i` agree and limb `i` of `a` is smaller, then `a` is smaller. -/
private theorem asNat_lt_of_high (a b : Array U64 4#usize) (i : ℕ) (hi : i < 4)
    (heq : ∀ j, i < j → j < 4 → a[j]!.val = b[j]!.val) (hlt : a[i]!.val < b[i]!.val) :
    a.asNat 64 < b.asNat 64 := by
  have := (a[0]!).hBounds; have := (a[1]!).hBounds; have := (a[2]!).hBounds
  have := (a[3]!).hBounds; have := (b[0]!).hBounds; have := (b[1]!).hBounds
  have := (b[2]!).hBounds; have := (b[3]!).hBounds
  simp only [UScalarTy.U64_numBits_eq] at *
  rw [I256.asNat_four, I256.asNat_four _ b]
  interval_cases i
  · have := heq 1; have := heq 2; have := heq 3; omega
  · have := heq 2; have := heq 3; omega
  · have := heq 3; omega
  · omega

private theorem cmp_magnitude_loop_spec (a b : Array U64 4#usize)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (hstart : iter.iter.start.val = 0) (hend : iter.iter.end.val ≤ 4)
    (heq : ∀ j, iter.iter.end.val ≤ j → j < 4 → a[j]!.val = b[j]!.val) :
    cmp_magnitude_loop iter a b ⦃ (o : Ordering) => o = compare (a.asNat 64) (b.asNat 64) ⦄ := by
  unfold cmp_magnitude_loop
  apply loop.spec_decr_nat (measure := fun it => it.iter.end.val)
    (inv := fun it => it.iter.start.val = 0 ∧ it.iter.end.val ≤ 4 ∧
      ∀ j, it.iter.end.val ≤ j → j < 4 → a[j]!.val = b[j]!.val)
  · rintro it ⟨hst, hen, hit⟩
    unfold cmp_magnitude_loop.body
    by_cases hlt : 0 < it.iter.end.val
    · step with core.iter.adapters.rev.Rev.next_Usize_some_spec as ⟨o, it1, i, ho, hi, hs1, he1⟩
      subst ho
      step*
      have ha : a[i.val]!.val = i1.val := by
        rw [i1_post, Array.getElem!_Nat_eq, getElem!_pos]
      have hb : b[i.val]!.val = i2.val := by
        rw [i2_post, Array.getElem!_Nat_eq, getElem!_pos]
      have hhi : ∀ j, i.val < j → j < 4 → a[j]!.val = b[j]!.val := fun j hj hj' =>
        hit j (by omega) hj'
      simp only [lift, core.cmp.impls.OrdU64.cmp, bind_ok]
      rcases lt_trichotomy i1.val i2.val with h | h | h
      · simp only [compare_lt_iff_lt.mpr h, WP.spec_ok]
        exact (compare_lt_iff_lt.mpr
          (asNat_lt_of_high a b i.val (by omega) hhi (by rw [ha, hb]; exact h))).symm
      · simp only [compare_eq_iff_eq.mpr h, WP.spec_ok]
        refine ⟨by rw [hs1, hst], by rw [he1]; omega, fun j hj hj' => ?_, by rw [he1]; omega⟩
        rw [he1] at hj
        rcases Nat.lt_or_eq_of_le hj with hj | rfl
        · exact hhi j hj hj'
        · rw [ha, hb, h]
      · simp only [compare_gt_iff_gt.mpr h, WP.spec_ok]
        exact (compare_gt_iff_gt.mpr (asNat_lt_of_high b a i.val (by omega)
          (fun j hj hj' => (hhi j hj hj').symm) (by rw [ha, hb]; exact h))).symm
    · step with core.iter.adapters.rev.Rev.next_Usize_none_spec as ⟨o, it1, ho⟩
      subst ho
      simp only [WP.spec_ok]
      have h0 := hit 0 (by omega) (by omega); have h1 := hit 1 (by omega) (by omega)
      have h2 := hit 2 (by omega) (by omega); have h3 := hit 3 (by omega) (by omega)
      refine (compare_eq_iff_eq.mpr ?_).symm
      rw [I256.asNat_four, I256.asNat_four _ b, h0, h1, h2, h3]
  · exact ⟨hstart, hend, heq⟩

/-- `cmp_magnitude`: compares the 256-bit values. -/
@[step]
theorem cmp_magnitude_spec (a b : Array U64 4#usize) :
    cmp_magnitude a b ⦃ (o : Ordering) => o = compare (a.asNat 64) (b.asNat 64) ⦄ := by
  unfold cmp_magnitude
  step as ⟨iter, hiter⟩
  exact cmp_magnitude_loop_spec a b iter (by rw [hiter]; rfl) (by rw [hiter]; decide)
    (by rw [hiter]; intro j hj hj'; simp at hj; omega)

namespace I256

@[step]
theorem is_zero_spec (x : I256) : is_zero x ⦃ (b : Bool) => b = decide (x.mag = 0) ⦄ := by
  unfold is_zero
  step*
  all_goals
    subst_vars
    simp_all [mag_eq, Array.getElem!_Nat_eq, UScalar.eq_equiv]

@[step]
theorem is_negative_spec (x : I256) :
    is_negative x ⦃ (b : Bool) => b = decide (x.val < 0) ⦄ := by
  unfold is_negative
  split
  · step as ⟨b, hb⟩
    simp [val_neg_iff, *]
  · simp [val_neg_iff, *]

@[step]
theorem abs_spec (x : I256) :
    I256.abs x ⦃ (r : I256) => r.mag = x.mag ∧ r.negative = false ⦄ := by
  unfold I256.abs
  simp [mag]

/-- `wrapping_neg`: the same magnitude, with the sign flipped (and a zero made non-negative). -/
@[step]
theorem wrapping_neg_spec (x : I256) :
    wrapping_neg x ⦃ (r : I256) =>
      r.val = -x.val ∧ r.mag = x.mag ∧ (x.negative = true → r.negative = false) ⦄ := by
  unfold wrapping_neg
  step as ⟨b, hb⟩
  split
  · have h0 : x.mag = 0 := by simpa [hb] using ‹b = true›
    have hv : x.val = 0 := by simp [val, h0]
    simp [val_ZERO, mag_ZERO, negative_ZERO, hv, h0]
  · unfold val mag
    cases x.negative <;> simp

/-- `Neg::neg` is `wrapping_neg`. -/
@[step]
theorem neg_spec (x : I256) :
    Insts.CoreOpsArithNegI256.neg x ⦃ (r : I256) =>
      r.val = -x.val ∧ r.mag = x.mag ∧ (x.negative = true → r.negative = false) ⦄ := by
  unfold Insts.CoreOpsArithNegI256.neg
  exact wrapping_neg_spec x

/-- `wrapping_add`: the sum, when the magnitudes don't overflow. -/
@[step]
theorem wrapping_add_spec (x y : I256) (h : x.mag + y.mag < 2 ^ 256) :
    wrapping_add x y ⦃ (r : I256) => r.val = x.val + y.val ⦄ := by
  unfold wrapping_add
  split
  · rename_i hs
    step as ⟨limbs, c, hl⟩
    have hm : limbs.asNat 64 = x.mag + y.mag := by
      cases c <;> simp only [mag, Bool.toNat_true, Bool.toNat_false] at * <;> omega
    simp only [val, mag] at hm ⊢
    rw [hm, ← hs]
    cases x.negative <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
  · rename_i hs
    step as ⟨o, ho⟩
    split
    · have hlt := compare_lt_iff_lt.mp ho.symm
      step with sub_limbs_spec _ _ hlt.le as ⟨limbs, c, hl⟩
      simp only [val, mag] at hl ⊢
      rw [hl]
      cases hx : x.negative <;> cases hy : y.negative <;> simp_all <;> omega
    · have he := compare_eq_iff_eq.mp ho.symm
      simp only [WP.spec_ok, val_ZERO]
      simp only [val, mag] at he ⊢
      cases hx : x.negative <;> cases hy : y.negative <;> simp_all
    · have hlt := compare_gt_iff_gt.mp ho.symm
      step with sub_limbs_spec _ _ hlt.le as ⟨limbs, c, hl⟩
      simp only [val, mag] at hl ⊢
      rw [hl]
      cases hx : x.negative <;> cases hy : y.negative <;> simp_all <;> omega

/-- `wrapping_sub`: the difference, when the magnitudes don't overflow. -/
@[step]
theorem wrapping_sub_spec (x y : I256) (h : x.mag + y.mag < 2 ^ 256) :
    wrapping_sub x y ⦃ (r : I256) => r.val = x.val - y.val ⦄ := by
  unfold wrapping_sub
  step as ⟨n, hv, hm, _⟩
  step with wrapping_add_spec x n (by rw [hm]; exact h) as ⟨r, hr⟩
  rw [hr, hv, sub_eq_add_neg]

/-- `<` on non-negative values compares the magnitudes. -/
@[step]
theorem lt_spec (x y : I256) (hx : x.negative = false) (hy : y.negative = false) :
    core.cmp.PartialOrd.lt.trait_default Insts.CoreCmpPartialOrdI256 x y
      ⦃ (b : Bool) => b = decide (x.mag < y.mag) ⦄ := by
  unfold core.cmp.PartialOrd.lt.trait_default core.cmp.PartialOrd.lt.default
    core.cmp.PartialOrd.lt_body
  dsimp only [Insts.CoreCmpPartialOrdI256]
  unfold Insts.CoreCmpPartialOrdI256.partial_cmp Insts.CoreCmpOrd.cmp
  simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, bind_tc_eq, Std.bind_assoc, bind_ok]
  step as ⟨o, ho⟩
  simp only [ho, mag, compare_lt_iff_lt, Option.some.injEq]
  exact decide_eq_decide.mpr Iff.rfl

/-- `x < ZERO` tests the sign flag. -/
@[step]
theorem lt_ZERO_spec (x : I256) :
    core.cmp.PartialOrd.lt.trait_default Insts.CoreCmpPartialOrdI256 x ZERO
      ⦃ (b : Bool) => b = x.negative ⦄ := by
  unfold core.cmp.PartialOrd.lt.trait_default core.cmp.PartialOrd.lt.default
    core.cmp.PartialOrd.lt_body
  dsimp only [Insts.CoreCmpPartialOrdI256]
  unfold Insts.CoreCmpPartialOrdI256.partial_cmp Insts.CoreCmpOrd.cmp
  simp only [negative_ZERO, Bool.false_eq_true, ↓reduceIte]
  split
  · simp [*]
  · simp only [bind_tc_eq, Std.bind_assoc, bind_ok]
    step as ⟨o, ho⟩
    have hz : ZERO.limbs.asNat 64 = 0 := mag_ZERO
    simp_all [compare_lt_iff_lt]

/-- `x >= ZERO` holds when the sign flag is clear. -/
@[step]
theorem ge_ZERO_spec (x : I256) (hx : x.negative = false) :
    core.cmp.PartialOrd.ge.trait_default Insts.CoreCmpPartialOrdI256 x ZERO
      ⦃ (b : Bool) => b = true ⦄ := by
  unfold core.cmp.PartialOrd.ge.trait_default core.cmp.PartialOrd.ge.default
    core.cmp.PartialOrd.ge_body
  dsimp only [Insts.CoreCmpPartialOrdI256]
  unfold Insts.CoreCmpPartialOrdI256.partial_cmp Insts.CoreCmpOrd.cmp
  simp only [hx, negative_ZERO, Bool.false_eq_true, ↓reduceIte, bind_tc_eq, Std.bind_assoc, bind_ok]
  step as ⟨o, ho⟩
  have hz : ZERO.limbs.asNat 64 = 0 := mag_ZERO
  simp [ho, hz, compare_gt_iff_gt]
  omega

end I256

end Curve25519Dalek.scalar.heea
