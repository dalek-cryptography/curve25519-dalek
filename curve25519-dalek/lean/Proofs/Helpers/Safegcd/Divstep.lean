module
public import Proofs.Helpers.Safegcd.Hull
public import Mathlib.Tactic.LinearCombination

/-! # Transition matrices of division steps

A run of division steps is linear in `(f, g)`: after `n` steps from `(f₀, g₀)`,
`2 ^ n * f = u * f₀ + v * g₀` and `2 ^ n * g = q * f₀ + r * g₀`, for a matrix `(u, v, q, r)` of
integers that only depends on the decisions of the steps. `safegcd.rs` computes this matrix on
words while it runs the steps on the lowest words of `f` and `g`, then applies it to the
operands and to their cofactors.

This file has the matrix on integers: its bounds, which are what the words and the packing of
the rows need, and the matrix of two consecutive runs, which is the product of their two
matrices.

## Main definitions and results

* `abs_iterate_hdivstep_fst_le`, `abs_iterate_hdivstep_le`: along division steps the counter
  moves by one per step, and `|f|`, `|g|` stay below any common bound.
* `mstep`, `xstep`: a division step with the transition matrix.
* `MatInv`, `matInv_iterate`: `2 ^ n * f = u * f₀ + v * g₀` and `2 ^ n * g = q * f₀ + r * g₀`.
* `MatBound`, `matBound_iterate`: after `j` steps each row has absolute sum at most `2 ^ j`,
  and each entry is in `(-2 ^ j, 2 ^ j]`.
* `mmul`, `xstep_iterate_add`: the matrix of `n₁ + n₂` steps is the product of the matrix of
  the last `n₂` steps and the matrix of the first `n₁`.
* `xstep_iterate_of_snd_eq_zero`: from `g = 0`, the entry `v` stays `0`. -/

@[expose] public section

namespace Safegcd

/-! ### Bounds along division steps -/

/-- A division step moves the counter by at most one. -/
theorem abs_hdivstep_fst_le (t : ℤ × ℤ × ℤ) : |(hdivstep t).1| ≤ |t.1| + 1 := by
  unfold hdivstep
  split_ifs
  · rw [abs_neg]
    linarith
  · have := abs_add_le t.1 1
    rw [abs_one] at this
    exact this

theorem abs_iterate_hdivstep_fst_le (t : ℤ × ℤ × ℤ) (n : ℕ) :
    |(hdivstep^[n] t).1| ≤ |t.1| + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := abs_hdivstep_fst_le (hdivstep^[n] t)
    push_cast
    linarith

/-- A division step keeps `f` and `g` below a common bound. -/
theorem abs_hdivstep_le {t : ℤ × ℤ × ℤ} {B : ℤ} (hf : |t.2.1| ≤ B) (hg : |t.2.2| ≤ B) :
    |(hdivstep t).2.1| ≤ B ∧ |(hdivstep t).2.2| ≤ B := by
  obtain ⟨i, f, g⟩ := t
  dsimp only at hf hg
  obtain ⟨hf1, hf2⟩ := abs_le.mp hf
  obtain ⟨hg1, hg2⟩ := abs_le.mp hg
  unfold hdivstep
  split_ifs with h
  · exact ⟨hg, abs_le.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
  · refine ⟨hf, abs_le.mpr ?_⟩
    dsimp only
    rcases Int.emod_two_eq_zero_or_one g with h0 | h1
    · rw [h0, zero_mul, add_zero]
      constructor <;> omega
    · rw [h1, one_mul]
      constructor <;> omega

theorem abs_iterate_hdivstep_le {t : ℤ × ℤ × ℤ} {B : ℤ} (hf : |t.2.1| ≤ B) (hg : |t.2.2| ≤ B)
    (n : ℕ) : |(hdivstep^[n] t).2.1| ≤ B ∧ |(hdivstep^[n] t).2.2| ≤ B := by
  induction n with
  | zero => exact ⟨hf, hg⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact abs_hdivstep_le ih.1 ih.2

/-! ### The transition matrix -/

/-- The transition matrix `(u, v, q, r)` after a division step from `t`: the row `(u, v)` of
`f` and the row `(q, r)` of `g` follow `f` and `g`, except that the row of `f` is doubled
where `g` is halved. So the matrix of `n` steps is `2 ^ n` times the linear map of these
steps. -/
def mstep (t : ℤ × ℤ × ℤ) (c : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  if 0 ≤ t.1 ∧ t.2.2 % 2 = 1 then (2 * c.2.2.1, 2 * c.2.2.2, c.2.2.1 - c.1, c.2.2.2 - c.2.1)
  else (2 * c.1, 2 * c.2.1, c.2.2.1 + t.2.2 % 2 * c.1, c.2.2.2 + t.2.2 % 2 * c.2.1)

/-- A division step that also updates the transition matrix. -/
def xstep (p : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)) : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) :=
  (hdivstep p.1, mstep p.1 p.2)

theorem xstep_iterate_fst (n : ℕ) (p : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)) :
    (xstep^[n] p).1 = hdivstep^[n] p.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

/-- The invariant of division steps with their matrix, after `n` steps from `(f₀, g₀)`. -/
def MatInv (f₀ g₀ : ℤ) (n : ℕ) (p : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)) : Prop :=
  p.1.2.1 % 2 = 1 ∧ 2 ^ n * p.1.2.1 = p.2.1 * f₀ + p.2.2.1 * g₀ ∧
    2 ^ n * p.1.2.2 = p.2.2.2.1 * f₀ + p.2.2.2.2 * g₀

theorem matInv_xstep {f₀ g₀ : ℤ} {n : ℕ} {p : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)}
    (hp : MatInv f₀ g₀ n p) : MatInv f₀ g₀ (n + 1) (xstep p) := by
  obtain ⟨⟨i, f, g⟩, u, v, q, r⟩ := p
  obtain ⟨hodd, hf, hg⟩ := hp
  simp only at hodd hf hg
  unfold MatInv xstep hdivstep mstep
  simp only
  split_ifs with h
  · have hdiv : 2 * ((g - f) / 2) = g - f := Int.mul_ediv_cancel' (by omega)
    refine ⟨h.2, ?_, ?_⟩
    · simp only
      linear_combination 2 * hg
    · simp only
      rw [pow_succ, mul_assoc, hdiv]
      linear_combination hg - hf
  · have hb := Int.emod_two_eq_zero_or_one g
    have hev : (g + g % 2 * f) % 2 = 0 := by rcases hb with h' | h' <;> rw [h'] <;> omega
    have hdiv : 2 * ((g + g % 2 * f) / 2) = g + g % 2 * f :=
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hev)
    refine ⟨hodd, ?_, ?_⟩
    · simp only
      linear_combination 2 * hf
    · simp only
      rw [pow_succ, mul_assoc, hdiv]
      linear_combination hg + g % 2 * hf

/-- After `n` division steps from `(i, f₀, g₀)` with the identity matrix,
`2 ^ n * f = u * f₀ + v * g₀` and `2 ^ n * g = q * f₀ + r * g₀`, whatever `i`. -/
theorem matInv_iterate {i f₀ g₀ : ℤ} (hf : f₀ % 2 = 1) (n : ℕ) :
    MatInv f₀ g₀ n (xstep^[n] ((i, f₀, g₀), (1, 0, 0, 1))) := by
  induction n with
  | zero => exact ⟨hf, by simp, by simp⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact matInv_xstep ih

/-! ### Bounds on the matrix -/

/-- After `j` steps from the identity, each row of the transition matrix has absolute sum at
most `2 ^ j`, and each entry is above `-2 ^ j`: the entries are in `(-2 ^ j, 2 ^ j]`. -/
def MatBound (j : ℕ) (c : ℤ × ℤ × ℤ × ℤ) : Prop :=
  |c.1| + |c.2.1| ≤ 2 ^ j ∧ |c.2.2.1| + |c.2.2.2| ≤ 2 ^ j ∧
    -2 ^ j < c.1 ∧ -2 ^ j < c.2.1 ∧ -2 ^ j < c.2.2.1 ∧ -2 ^ j < c.2.2.2

theorem matBound_mstep (t : ℤ × ℤ × ℤ) {j : ℕ} {c : ℤ × ℤ × ℤ × ℤ} (h : MatBound j c) :
    MatBound (j + 1) (mstep t c) := by
  obtain ⟨u, v, q, r⟩ := c
  obtain ⟨h1, h2, hu, hv, hq, hr⟩ := h
  dsimp only at h1 h2 hu hv hq hr
  have hu' := le_abs_self u
  have hv' := le_abs_self v
  have hq0 := abs_nonneg q
  have hr0 := abs_nonneg r
  have hu0 := abs_nonneg u
  have hv0 := abs_nonneg v
  unfold mstep MatBound
  rw [pow_succ]
  split_ifs
  · dsimp only
    have := abs_sub q u
    have := abs_sub r v
    refine ⟨by rw [abs_mul, abs_mul, abs_two]; linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  · dsimp only
    rcases Int.emod_two_eq_zero_or_one t.2.2 with h0 | h1'
    · rw [h0, zero_mul, zero_mul, add_zero, add_zero]
      refine ⟨by rw [abs_mul, abs_mul, abs_two]; linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith⟩
    · rw [h1', one_mul, one_mul]
      have := abs_add_le q u
      have := abs_add_le r v
      refine ⟨by rw [abs_mul, abs_mul, abs_two]; linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith⟩

theorem matBound_iterate (t : ℤ × ℤ × ℤ) (j : ℕ) :
    MatBound j (xstep^[j] (t, (1, 0, 0, 1))).2 := by
  induction j with
  | zero => simp [MatBound]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact matBound_mstep _ ih

/-! ### Two runs -/

/-- The product of two matrices. -/
def mmul (a b : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (a.1 * b.1 + a.2.1 * b.2.2.1, a.1 * b.2.1 + a.2.1 * b.2.2.2,
    a.2.2.1 * b.1 + a.2.2.2 * b.2.2.1, a.2.2.1 * b.2.1 + a.2.2.2 * b.2.2.2)

theorem one_mmul (b : ℤ × ℤ × ℤ × ℤ) : mmul (1, 0, 0, 1) b = b := by
  simp [mmul]

/-- A division step multiplies the matrix on the left. -/
theorem mstep_mmul (t : ℤ × ℤ × ℤ) (a b : ℤ × ℤ × ℤ × ℤ) :
    mstep t (mmul a b) = mmul (mstep t a) b := by
  unfold mstep mmul
  split_ifs <;> (simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring)

theorem xstep_iterate_mmul (n : ℕ) (t : ℤ × ℤ × ℤ) (a b : ℤ × ℤ × ℤ × ℤ) :
    (xstep^[n] (t, mmul a b)).2 = mmul (xstep^[n] (t, a)).2 b := by
  induction n generalizing t a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    change (xstep^[n] (hdivstep t, mstep t (mmul a b))).2 =
      mmul (xstep^[n] (hdivstep t, mstep t a)).2 b
    rw [mstep_mmul]
    exact ih _ _

/-- The matrix of `n₁ + n₂` steps is the product of the matrix of the last `n₂` steps and the
matrix of the first `n₁`. -/
theorem xstep_iterate_add (n₁ n₂ : ℕ) (t : ℤ × ℤ × ℤ) :
    (xstep^[n₁ + n₂] (t, (1, 0, 0, 1))).2 =
      mmul (xstep^[n₂] (hdivstep^[n₁] t, (1, 0, 0, 1))).2 (xstep^[n₁] (t, (1, 0, 0, 1))).2 := by
  have h : xstep^[n₁] (t, (1, 0, 0, 1)) =
      (hdivstep^[n₁] t, mmul (1, 0, 0, 1) (xstep^[n₁] (t, (1, 0, 0, 1))).2) := by
    rw [one_mmul]
    exact Prod.ext (xstep_iterate_fst _ _) rfl
  calc (xstep^[n₁ + n₂] (t, (1, 0, 0, 1))).2
      = (xstep^[n₂] (xstep^[n₁] (t, (1, 0, 0, 1)))).2 := by
        rw [add_comm, Function.iterate_add_apply]
    _ = (xstep^[n₂] (hdivstep^[n₁] t,
          mmul (1, 0, 0, 1) (xstep^[n₁] (t, (1, 0, 0, 1))).2)).2 := by rw [← h]
    _ = _ := xstep_iterate_mmul _ _ _ _

/-! ### From `g = 0` -/

/-- From `g = 0` every step halves `g` and doubles the row of `f`: an entry `v = 0` stays
`0`. -/
theorem xstep_iterate_of_snd_eq_zero {t : ℤ × ℤ × ℤ} (ht : t.2.2 = 0) (n : ℕ)
    {c : ℤ × ℤ × ℤ × ℤ} (hc : c.2.1 = 0) : (xstep^[n] (t, c)).2.2.1 = 0 := by
  induction n generalizing t c with
  | zero => exact hc
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine ih (t := hdivstep t) (hdivstep_snd_eq_zero ht) (c := mstep t c) ?_
    unfold mstep
    rw [ht]
    simp [hc]

end Safegcd
