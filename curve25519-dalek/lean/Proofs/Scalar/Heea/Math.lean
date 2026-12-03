module
public import Proofs.Curve25519.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
public section

/-! # The half-extended Euclidean algorithm (HEEA), on integers

`curve25519_heea_vartime v` runs a binary variant of the extended Euclidean algorithm on `(L, v)`.
Its state is two remainders `r₀, r₁` and two cofactors `t₀, t₁`, with `rᵢ ≡ tᵢ·v (mod L)`. A step
subtracts (or adds, whichever shrinks `|r₀|`) `2^s·r₁` from `r₀`, where `s` is the difference of
their bit lengths, and the same multiple of `t₁` from `t₀`; then it swaps the pairs if the new
remainder is no longer longer than `r₁`. It stops once `r₁` has at most 127 bits.

The invariant `Inv` below bounds the cofactors by the bit lengths `B₀, B₁` of the remainders:
`|t₁|·2^B₀ ≤ 2L` and `|t₀|·2^B₁ ≤ 2L`. With `|r₀ t₁ - r₁ t₀| = L` it is preserved by a step
(`step_inv`): writing `t = t₀ ∓ 2^s t₁`, either `t₀, ±t₁` have the same sign and `|t|` is at most
the larger of the two terms, or they have opposite signs, and then the determinant is the *sum*
`|r₀||t₁| + |r₁||t₀| = L`, which bounds `|t|·2^B₁ ≤ |t₀|·2|r₁| + |t₁|·2|r₀| = 2L`.

At the end `B₀ ≥ 128`, so `|t₁| < 2^126`; `t₁ ≠ 0` because `t₁ = 0` would force `r₁ = 0`
(`r₁ ≡ 0 mod L` and `|r₁| < L`), contradicting the determinant (`final`). -/

namespace Curve25519Dalek.scalar.heea.Math

open curve25519

/-- The bit length of the magnitude of an integer. -/
abbrev bitLen (x : ℤ) : ℕ := Nat.size x.natAbs

/-- The state of the loop: remainders `r0, r1` and cofactors `t0, t1`. -/
structure State where
  /-- The longer remainder. -/
  r0 : ℤ
  /-- The shorter remainder. -/
  r1 : ℤ
  /-- The cofactor of `r0`: `r0 ≡ t0 * v (mod L)`. -/
  t0 : ℤ
  /-- The cofactor of `r1`: `r1 ≡ t1 * v (mod L)`. -/
  t1 : ℤ

/-- The new remainder of a step: `r0 ∓ 2^s·r1`, subtracting when `r0, r1` have the same sign. -/
@[expose] def newR (S : State) : ℤ :=
  if (S.r0 < 0 ↔ S.r1 < 0) then S.r0 - S.r1 * 2 ^ (bitLen S.r0 - bitLen S.r1)
  else S.r0 + S.r1 * 2 ^ (bitLen S.r0 - bitLen S.r1)

/-- The new cofactor of a step: the same combination of `t0, t1`. -/
@[expose] def newT (S : State) : ℤ :=
  if (S.r0 < 0 ↔ S.r1 < 0) then S.t0 - S.t1 * 2 ^ (bitLen S.r0 - bitLen S.r1)
  else S.t0 + S.t1 * 2 ^ (bitLen S.r0 - bitLen S.r1)

/-- One step of the loop: replace `(r0, t0)` by `(newR, newT)`, then swap the two pairs if the
new remainder is not longer than `r1`. -/
@[expose] def step (S : State) : State :=
  if bitLen S.r1 < bitLen (newR S) then ⟨newR S, S.r1, newT S, S.t1⟩
  else ⟨S.r1, newR S, S.t1, newT S⟩

/-- The loop invariant, for the input `v`. -/
@[expose] def Inv (v : ℤ) (S : State) : Prop :=
  |S.r0 * S.t1 - S.r1 * S.t0| = L ∧ S.r0 ≡ S.t0 * v [ZMOD L] ∧ S.r1 ≡ S.t1 * v [ZMOD L] ∧
    bitLen S.r1 ≤ bitLen S.r0 ∧ 128 ≤ bitLen S.r0 ∧ bitLen S.r0 ≤ 253 ∧
    |S.t1| * 2 ^ bitLen S.r0 ≤ 2 * L ∧ |S.t0| * 2 ^ bitLen S.r1 ≤ 2 * L

/-! ## Bit lengths -/

theorem abs_lt_two_pow_bitLen (x : ℤ) : |x| < 2 ^ bitLen x := by
  have h := Nat.lt_size_self (n := x.natAbs)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

theorem two_pow_bitLen_le {x : ℤ} (hx : x ≠ 0) : 2 ^ bitLen x ≤ 2 * |x| := by
  have hpos : 0 < bitLen x := Nat.size_pos.mpr (Int.natAbs_pos.mpr hx)
  have h : 2 ^ (bitLen x - 1) ≤ x.natAbs := Nat.lt_size.mp (show bitLen x - 1 < bitLen x by omega)
  have h2 : (2 : ℤ) ^ bitLen x = 2 * 2 ^ (bitLen x - 1) := by
    rw [← pow_succ']; congr 1; omega
  have : ((2 ^ (bitLen x - 1) : ℕ) : ℤ) ≤ x.natAbs := by exact_mod_cast h
  rw [← Int.abs_eq_natAbs] at this
  push_cast at this
  rw [h2]
  linarith

theorem bitLen_le_of_abs_lt {x : ℤ} {k : ℕ} (h : |x| < 2 ^ k) : bitLen x ≤ k := by
  apply Nat.size_le.mpr
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

theorem bitLen_pos {x : ℤ} (hx : x ≠ 0) : 0 < bitLen x :=
  Nat.size_pos.mpr (Int.natAbs_pos.mpr hx)

theorem ne_zero_of_bitLen_pos {x : ℤ} (hx : 0 < bitLen x) : x ≠ 0 := by
  rintro rfl
  exact absurd hx (by decide)

theorem bitLen_L : bitLen (L : ℤ) = 253 := by
  have h1 : L < 2 ^ 253 := L_lt_two_pow_253
  have h2 : 2 ^ 252 ≤ L := by rw [L_def]; omega
  rw [bitLen, Int.natAbs_natCast]
  apply le_antisymm (Nat.size_le.mpr h1) (Nat.lt_size.mpr h2)

/-! ## The step -/

/-- The cofactor bound in normalized form: `a = |r₀|`, `b = |r₁|`, `u₀, u₁` the cofactors
multiplied by the signs of their remainders, `c = 2^s`, `P = 2^B₁`. -/
theorem key (a b u0 u1 c P : ℤ) (hP : 0 < P) (hc : 0 < c) (ha : c * P ≤ 2 * a) (hb : P ≤ 2 * b)
    (hdet : |a * u1 - b * u0| = L) (h1 : |u1| * (c * P) ≤ 2 * L) (h0 : |u0| * P ≤ 2 * L) :
    |u0 - c * u1| * P ≤ 2 * L := by
  have hcP : 0 < c * P := mul_pos hc hP
  rcases le_total 0 u0 with hu0 | hu0 <;> rcases le_total 0 u1 with hu1 | hu1
  · -- same signs: `|u₀ - c u₁| ≤ max u₀ (c u₁)`
    rw [abs_of_nonneg hu0] at h0
    rw [abs_of_nonneg hu1] at h1
    rcases le_total (c * u1) u0 with h | h
    · rw [abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_nonpos (by linarith)]; nlinarith
  · -- opposite signs: the determinant is a sum
    have hdet' : b * u0 - a * u1 = L := by
      rw [abs_of_nonpos (by nlinarith)] at hdet; linarith
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  · have hdet' : a * u1 - b * u0 = L := by
      rw [abs_of_nonneg (by nlinarith)] at hdet; linarith
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith
  · rw [abs_of_nonpos hu0] at h0
    rw [abs_of_nonpos hu1] at h1
    rcases le_total (c * u1) u0 with h | h
    · rw [abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_nonpos (by linarith)]; nlinarith

/-- `newR` and `newT` in normalized form, by the signs of `r0, r1`: there are signs `ε₀, ε₁`
with `|r₀| = ε₀ r₀`, `|r₁| = ε₁ r₁`, and `newR = ε₀ (|r₀| - 2^s |r₁|)`,
`newT = ε₀ (ε₀ t₀ - 2^s ε₁ t₁)`. -/
theorem normalize (S : State) (h0 : S.r0 ≠ 0) (h1 : S.r1 ≠ 0) :
    ∃ e0 e1 : ℤ, (e0 = 1 ∨ e0 = -1) ∧ (e1 = 1 ∨ e1 = -1) ∧ |S.r0| = e0 * S.r0 ∧
      |S.r1| = e1 * S.r1 ∧
      newR S = e0 * (|S.r0| - 2 ^ (bitLen S.r0 - bitLen S.r1) * |S.r1|) ∧
      newT S = e0 * (e0 * S.t0 - 2 ^ (bitLen S.r0 - bitLen S.r1) * (e1 * S.t1)) := by
  set c : ℤ := 2 ^ (bitLen S.r0 - bitLen S.r1)
  unfold newR newT
  rcases lt_or_gt_of_ne h0 with h0 | h0 <;> rcases lt_or_gt_of_ne h1 with h1 | h1
  · refine ⟨-1, -1, by simp, by simp, ?_, ?_, ?_, ?_⟩ <;>
      simp only [abs_of_neg h0, abs_of_neg h1, h0, h1, iff_self, ite_true] <;> ring
  · refine ⟨-1, 1, by simp, by simp, ?_, ?_, ?_, ?_⟩ <;>
      simp only [abs_of_neg h0, abs_of_pos h1, h0, not_lt.mpr h1.le, iff_false, not_true,
        ite_false] <;> ring
  · refine ⟨1, -1, by simp, by simp, ?_, ?_, ?_, ?_⟩ <;>
      simp only [abs_of_pos h0, abs_of_neg h1, not_lt.mpr h0.le, h1, false_iff, not_true,
        ite_false] <;> ring
  · refine ⟨1, 1, by simp, by simp, ?_, ?_, ?_, ?_⟩ <;>
      simp only [abs_of_pos h0, abs_of_pos h1, not_lt.mpr h0.le, not_lt.mpr h1.le, iff_self,
        ite_true] <;> ring

/-- The facts about one step that both outcomes (keep or swap) need: the new remainder is
shorter than `r0`, the new cofactor satisfies the bound for `r1`'s bit length, and the
determinant and congruences carry over. -/
theorem step_core (v : ℤ) (S : State) (h : Inv v S) (hr1 : 128 ≤ bitLen S.r1) :
    bitLen (newR S) < bitLen S.r0 ∧ |newT S| * 2 ^ bitLen S.r1 ≤ 2 * L ∧
      newR S * S.t1 - S.r1 * newT S = S.r0 * S.t1 - S.r1 * S.t0 ∧
      newR S ≡ newT S * v [ZMOD L] := by
  obtain ⟨hdet, hc0, hc1, hB, -, -, ht1, ht0⟩ := h
  have h1 : S.r1 ≠ 0 := ne_zero_of_bitLen_pos (by omega)
  have h0 : S.r0 ≠ 0 := ne_zero_of_bitLen_pos (by omega)
  set B0 := bitLen S.r0
  set B1 := bitLen S.r1
  have hpow : (2 : ℤ) ^ (B0 - B1) * 2 ^ B1 = 2 ^ B0 := by rw [← pow_add]; congr 1; omega
  have hlinR : newR S =
      S.r0 - (if (S.r0 < 0 ↔ S.r1 < 0) then 1 else -1) * 2 ^ (B0 - B1) * S.r1 := by
    unfold newR; split <;> ring
  have hlinT : newT S =
      S.t0 - (if (S.r0 < 0 ↔ S.r1 < 0) then 1 else -1) * 2 ^ (B0 - B1) * S.t1 := by
    unfold newT; split <;> ring
  obtain ⟨e0, e1, he0, he1, ha, hb, hR, hT⟩ := normalize S h0 h1
  have hc : (0 : ℤ) < 2 ^ (B0 - B1) := by positivity
  have hP : (0 : ℤ) < 2 ^ B1 := by positivity
  have hA0 := abs_lt_two_pow_bitLen S.r0
  have hA1 := abs_lt_two_pow_bitLen S.r1
  have hL0 := two_pow_bitLen_le h0
  have hL1 := two_pow_bitLen_le h1
  have he0' : |e0| = 1 := by rcases he0 with rfl | rfl <;> simp
  have he1' : |e1| = 1 := by rcases he1 with rfl | rfl <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `|newR| = ||r₀| - 2^s|r₁|| < 2^(B₀-1)`
    have hlt : 2 * |newR S| < 2 ^ B0 := by
      rw [hR, abs_mul, he0', one_mul]
      have hcb1 : 2 ^ (B0 - B1) * |S.r1| < 2 ^ B0 := by rw [← hpow]; nlinarith
      have hcb2 : 2 ^ B0 ≤ 2 * (2 ^ (B0 - B1) * |S.r1|) := by rw [← hpow]; nlinarith
      rcases abs_cases (|S.r0| - 2 ^ (B0 - B1) * |S.r1|) with ⟨heq, -⟩ | ⟨heq, -⟩ <;>
        rw [heq] <;> linarith
    have hB0 : 0 < B0 := by omega
    have : |newR S| < 2 ^ (B0 - 1) := by
      have h2 : (2 : ℤ) ^ B0 = 2 * 2 ^ (B0 - 1) := by rw [← pow_succ']; congr 1; omega
      linarith
    have := bitLen_le_of_abs_lt this
    omega
  · rw [hT, abs_mul, he0', one_mul]
    apply key |S.r0| |S.r1| (e0 * S.t0) (e1 * S.t1) _ _ hP hc
    · rw [hpow]; exact hL0
    · exact hL1
    · have : |S.r0| * (e1 * S.t1) - |S.r1| * (e0 * S.t0) =
          (e0 * e1) * (S.r0 * S.t1 - S.r1 * S.t0) := by rw [ha, hb]; ring
      rw [this, abs_mul, abs_mul, he0', he1', one_mul, one_mul, hdet]
    · rw [abs_mul, he1', one_mul, hpow]; exact ht1
    · rw [abs_mul, he0', one_mul]; exact ht0
  · rw [hlinR, hlinT]; ring
  · rw [hlinR, hlinT]
    have := (hc0.sub (hc1.mul_left
      ((if (S.r0 < 0 ↔ S.r1 < 0) then 1 else -1) * 2 ^ (B0 - B1))))
    convert this using 1; ring

/-- A step preserves the invariant, and shrinks the total bit length of the remainders. -/
theorem step_inv (v : ℤ) (S : State) (h : Inv v S) (hr1 : 128 ≤ bitLen S.r1) :
    Inv v (step S) ∧ bitLen (step S).r0 + bitLen (step S).r1 < bitLen S.r0 + bitLen S.r1 := by
  obtain ⟨hlt, hT, hdet', hcong⟩ := step_core v S h hr1
  have h' := h
  obtain ⟨hdet, hc0, hc1, hB, hB0, hB253, ht1, ht0⟩ := h'
  have ht1' : |S.t1| * 2 ^ bitLen (newR S) ≤ 2 * L :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hlt.le) (abs_nonneg _))
      ht1
  unfold step
  split
  · unfold Inv
    dsimp only
    refine ⟨⟨?_, hcong, hc1, by omega, by omega, by omega, ht1', hT⟩, by omega⟩
    rw [← hdet, ← hdet']
  · unfold Inv
    dsimp only
    refine ⟨⟨?_, hc1, hcong, by omega, by omega, by omega, hT, ht1'⟩, by omega⟩
    rw [← hdet, ← hdet', ← abs_neg]; congr 1; ring

/-- The sizes of the values in a step, which keep the 256-bit implementation from overflowing. -/
theorem step_bounds (v : ℤ) (S : State) (h : Inv v S) :
    |S.r0| < 2 ^ 253 ∧ |S.r1| * 2 ^ (bitLen S.r0 - bitLen S.r1) < 2 ^ 253 ∧
      |S.t0| < 2 ^ 254 ∧ |S.t1| * 2 ^ (bitLen S.r0 - bitLen S.r1) < 2 ^ 254 := by
  obtain ⟨-, -, -, hB, -, hB253, ht1, ht0⟩ := h
  have hL : (2 : ℤ) * L < 2 ^ 254 := by
    have : (L : ℤ) < 2 ^ 253 := by exact_mod_cast L_lt_two_pow_253
    linarith
  have hpow : (2 : ℤ) ^ (bitLen S.r0 - bitLen S.r1) * 2 ^ bitLen S.r1 = 2 ^ bitLen S.r0 := by
    rw [← pow_add]; congr 1; omega
  have h253 : (2 : ℤ) ^ bitLen S.r0 ≤ 2 ^ 253 := pow_le_pow_right₀ (by norm_num) hB253
  have hA0 := abs_lt_two_pow_bitLen S.r0
  have hA1 := abs_lt_two_pow_bitLen S.r1
  have hc : (1 : ℤ) ≤ 2 ^ (bitLen S.r0 - bitLen S.r1) := one_le_pow₀ (by norm_num)
  have hP : (1 : ℤ) ≤ 2 ^ bitLen S.r1 := one_le_pow₀ (by norm_num)
  have ha1 := abs_nonneg S.t1
  have ha0 := abs_nonneg S.t0
  refine ⟨by linarith, ?_, by nlinarith, ?_⟩
  · have : |S.r1| * 2 ^ (bitLen S.r0 - bitLen S.r1) < 2 ^ bitLen S.r1 * 2 ^ (bitLen S.r0 -
        bitLen S.r1) := by gcongr
    linarith
  · nlinarith

/-- The invariant holds initially: `(r0, r1, t0, t1) = (L, v, 0, 1)`. -/
theorem init_inv (v : ℤ) (hv0 : 0 ≤ v) (hv : v < L) : Inv v ⟨L, v, 0, 1⟩ := by
  have hL : bitLen (L : ℤ) = 253 := bitLen_L
  have hvL : bitLen v ≤ 253 := bitLen_le_of_abs_lt (by
    rw [abs_of_nonneg hv0]
    have : (L : ℤ) < 2 ^ 253 := by exact_mod_cast L_lt_two_pow_253
    linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hL]
  · simp
  · simp [Int.ModEq, Int.emod_self]
  · simp [Int.ModEq.refl]
  · exact hvL
  · norm_num
  · norm_num
  · have : 2 ^ 252 ≤ L := by rw [L_def]; omega
    simp only [abs_one, one_mul]
    exact_mod_cast (by omega : 2 ^ 253 ≤ 2 * L)
  · simp

/-- When the loop stops (`r1` has at most 127 bits): `|r1| < 2^127`, `0 < |t1| < 2^126`, and
`r1 ≡ t1·v (mod L)`. -/
theorem final (v : ℤ) (S : State) (h : Inv v S) (hr1 : bitLen S.r1 ≤ 127) :
    |S.r1| < 2 ^ 127 ∧ 0 < |S.t1| ∧ |S.t1| < 2 ^ 126 ∧ S.r1 ≡ S.t1 * v [ZMOD L] := by
  obtain ⟨hdet, -, hc1, -, hB0, -, ht1, -⟩ := h
  have hr : |S.r1| < 2 ^ 127 := by
    have := abs_lt_two_pow_bitLen S.r1
    calc |S.r1| < 2 ^ bitLen S.r1 := this
      _ ≤ 2 ^ 127 := pow_le_pow_right₀ (by norm_num) hr1
  have hL253 : (L : ℤ) < 2 ^ 253 := by exact_mod_cast L_lt_two_pow_253
  have hL127 : (2 : ℤ) ^ 127 < L := by
    have : 2 ^ 252 ≤ L := by rw [L_def]; omega
    have : (2 : ℤ) ^ 252 ≤ L := by exact_mod_cast this
    linarith [show (2 : ℤ) ^ 127 < 2 ^ 252 by norm_num]
  refine ⟨hr, ?_, ?_, hc1⟩
  · rw [abs_pos]
    rintro ht
    rw [ht, zero_mul] at hc1
    have hdvd : (L : ℤ) ∣ S.r1 := by simpa using hc1.symm.dvd
    have : S.r1 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (by linarith)
    rw [this, ht] at hdet
    simp at hdet
    exact absurd hdet.symm (by have := L_pos; omega)
  · have h128 : (2 : ℤ) ^ 128 ≤ 2 ^ bitLen S.r0 := pow_le_pow_right₀ (by norm_num) hB0
    have : |S.t1| * 2 ^ 128 < 2 ^ 254 := by
      calc |S.t1| * 2 ^ 128 ≤ |S.t1| * 2 ^ bitLen S.r0 := by gcongr
        _ ≤ 2 * L := ht1
        _ < 2 ^ 254 := by linarith
    nlinarith

end Curve25519Dalek.scalar.heea.Math
