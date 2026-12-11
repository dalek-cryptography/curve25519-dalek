module
public import Proofs.Helpers.Safegcd.Signed
public import Proofs.Helpers.Safegcd.Steps
public import Mathlib.Algebra.Field.ZMod

/-! # Rounds of division steps, with the cofactors in a field

A round of `safegcd.rs` runs its division steps on the lowest words of `f` and `g`
(`innerW`), then applies the rows of their transition matrix to the operands, in two's
complement on limbs and with an exact division (`Limbs.applyRow`), and to the cofactors.

The cofactors only matter modulo `m`: they are elements of a ring, and a row is applied to
them without any division (`cofR`). After `N` steps from `f = m` and `g = x`, the cofactors
`d` and `e` satisfy `d * x = 2 ^ N * f * u₀` and `e * x = 2 ^ N * g * u₀`, where `u₀` is the
cofactor that `e` started from. When the steps end, `g` is `0` and `f` is `1` or `-1`: the
cofactor `d`, with the sign of `f`, is `2 ^ N * u₀ / x`. So the run computes a quotient by `x`
up to the factor `2 ^ N`, which the Rust code removes by starting from `u₀ = 2 ^ -N`.

## Main definitions and results

* `cofR`: a row of the transition matrix applied to two cofactors.
* `roundR`, `scaledDivR`: a round, and the run, on the state `(zeta, f, d, g, e)`.
* `RelS`, `round_facts`, `relS_iterate`: the rounds follow the division steps on integers.
* `nextW`, `MatW.RowsLe`, `matBound_innerW_iterate`: along a run, the rows of the matrix of the
  next round have absolute sum at most `2 ^ (N₁ + N₂)`.
* `scaledDivR_spec`: for an odd prime `p` and `y < p`, the run ends on
  `u * 2 ^ ((N₁ + N₂) * (r + 1)) / y` in the field, as soon as its rounds amount to
  `hiterations b` steps for `p ≤ 2 ^ b`. -/

@[expose] public section

namespace Safegcd

/-- The lowest limb of a number in two's complement is the number modulo `2 ^ w`. -/
theorem Limbs.head_modEq {w n : ℕ} (a : Limbs w (n + 1)) :
    (a[0].toNat : ℤ) ≡ a.toInt [ZMOD 2 ^ w] := by
  have h1 : (a[0].toNat : ℤ) ≡ a.toNat [ZMOD 2 ^ w] := by
    rw [← Limbs.toNat_mod_two_pow a]
    push_cast
    exact Int.mod_modEq _ _
  have hdvd : (2 : ℤ) ^ w ∣ 2 ^ (w * (n + 1)) := pow_dvd_pow 2 (by nlinarith)
  exact h1.trans (Int.ModEq.of_dvd hdvd (Limbs.toInt_modEq a)).symm

/-! ### A limb of a row of cofactors -/

/-- A limb `c + a * f + b * g` of a row of cofactors, for signed words `f` and `g`, computed on
longer words with wrapping operations: when the value is in the unsigned range, it is exact. -/
theorem toNat_add_mul_signExtend {w v : ℕ} (hwv : w ≤ v) (c : Word v) (a b f g : Word w)
    (h0 : 0 ≤ (c.toNat : ℤ) + a.toNat * f.toInt + b.toNat * g.toInt)
    (h1 : (c.toNat : ℤ) + a.toNat * f.toInt + b.toNat * g.toInt < 2 ^ v) :
    ((c + a.setWidth v * f.signExtend v + b.setWidth v * g.signExtend v).toNat : ℤ) =
      c.toNat + a.toNat * f.toInt + b.toNat * g.toInt := by
  have hofInt : ∀ {u : ℕ} (_ : u ≤ v) (x : Word u),
      x.setWidth v = BitVec.ofInt v (x.toNat : ℤ) := by
    intro u hu x
    apply BitVec.eq_of_toNat_eq
    have hx : x.toNat < 2 ^ v := lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) hu)
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, Nat.mod_eq_of_lt hx,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hx), Int.toNat_natCast]
  have hc : c = BitVec.ofInt v (c.toNat : ℤ) := by
    rw [← hofInt le_rfl, BitVec.setWidth_eq]
  have e : c + a.setWidth v * f.signExtend v + b.setWidth v * g.signExtend v =
      BitVec.ofInt v ((c.toNat : ℤ) + a.toNat * f.toInt + b.toNat * g.toInt) := by
    rw [BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_mul, ← hc,
      ← hofInt hwv, ← hofInt hwv]
    rfl
  rw [e, BitVec.toNat_ofInt, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]
  exact Int.toNat_of_nonneg h0

/-- The word `±f` has the signed value `±f`, for `f` away from the most negative word. -/
theorem toInt_cond_neg {w K : ℕ} (hw : K + 2 ≤ w) {f : Word w} (hf : |f.toInt| ≤ 2 ^ K)
    (neg : Bool) : (bif neg then -f else f).toInt = bif neg then -f.toInt else f.toInt := by
  cases neg
  · rfl
  · exact Word.toInt_neg_of_inSRange (Word.inSRange_of_abs_le hw (by rwa [abs_neg]))

section Ring

variable {R : Type*} [CommRing R]

/-- `d * f + e * g` for a row `(f, g)` of the transition matrix, read as signed integers.
There is no division by a power of two. -/
def cofR {w : ℕ} (d e : R) (f g : Word w) : R :=
  d * (f.toInt : R) + e * (g.toInt : R)

/-- One round with the cofactors in a ring, on the state `(zeta, f, d, g, e)`: the division
steps on the lowest limbs of `f` and `g`, then the rows of their matrix applied to the
operands, with the exact division, and to the cofactors, without division. -/
def roundR {w n : ℕ} (K N₁ N₂ : ℕ) (s : Word w × Limbs w (n + 1) × R × Limbs w (n + 1) × R) :
    Word w × Limbs w (n + 1) × R × Limbs w (n + 1) × R :=
  let t := innerW K N₁ N₂ s.1 s.2.1[0] s.2.2.2.1[0]
  (t.zeta, Limbs.applyRow s.2.1 s.2.2.2.1 t.u t.v (N₁ + N₂),
    cofR s.2.2.1 s.2.2.2.2 t.u t.v,
    Limbs.applyRow s.2.1 s.2.2.2.1 t.q t.r (N₁ + N₂),
    cofR s.2.2.1 s.2.2.2.2 t.q t.r)

/-- The run with the cofactors in a ring: `r` rounds from `f = m`, `g = y` and the cofactors
`0` and `u`, then a last round of which only `f` and its cofactor are computed. The row of
the matrix is negated when that `f` is negative, so that its sign goes to the cofactor. -/
def scaledDivR {w n : ℕ} (K N₁ N₂ r : ℕ) (m : Limbs w (n + 1)) (u : R) (y : Limbs w (n + 1)) :
    R :=
  let s := (roundR K N₁ N₂)^[r] (BitVec.allOnes w, m, 0, y, u)
  let t := innerW K N₁ N₂ s.1 s.2.1[0] s.2.2.2.1[0]
  let f := Limbs.applyRow s.2.1 s.2.2.2.1 t.u t.v (N₁ + N₂)
  cofR s.2.2.1 s.2.2.2.2 (bif f.back.msb then -t.u else t.u)
    (bif f.back.msb then -t.v else t.v)

/-- The matrix of the next round of a state: the division steps on the lowest limbs of its
operands. -/
def nextW {w n : ℕ} (K N₁ N₂ : ℕ) (s : Word w × Limbs w (n + 1) × R × Limbs w (n + 1) × R) :
    MatW w :=
  innerW K N₁ N₂ s.1 s.2.1[0] s.2.2.2.1[0]

end Ring

/-- Each row of the matrix has absolute sum at most `2 ^ N`. -/
def MatW.RowsLe {w : ℕ} (M : MatW w) (N : ℕ) : Prop :=
  |M.u.toInt| + |M.v.toInt| ≤ 2 ^ N ∧ |M.q.toInt| + |M.r.toInt| ≤ 2 ^ N

/-! ### The rounds follow the division steps -/

/-- A state with cofactors in `ZMod m`, after `N` division steps from `(f₀, x)` with `f₀`
a multiple of `m`, against the state `t` of the steps on integers: the counter and the
operands are those of `t`, and the cofactors `d` and `e` satisfy `d * x = 2 ^ N * f * u₀` and
`e * x = 2 ^ N * g * u₀`. When `x` is `0`, so are `g` and `d`. -/
def RelS (m : ℕ) (x : ℤ) (u₀ : ZMod m) (N : ℕ) {w n : ℕ}
    (s : Word w × Limbs w (n + 1) × ZMod m × Limbs w (n + 1) × ZMod m) (t : ℤ × ℤ × ℤ) : Prop :=
  s.1.toInt = -t.1 - 1 ∧ s.2.1.toInt = t.2.1 ∧ s.2.2.2.1.toInt = t.2.2 ∧
    s.2.2.1 * (x : ZMod m) = 2 ^ N * (t.2.1 : ZMod m) * u₀ ∧
    s.2.2.2.2 * (x : ZMod m) = 2 ^ N * (t.2.2 : ZMod m) * u₀ ∧
    (x = 0 → t.2.2 = 0 ∧ s.2.2.1 = 0)

/-- What the division steps of a round give, for a state that represents `t`: the counter,
the two operands and the two cofactors after `N₁ + N₂` steps. -/
theorem round_facts {w n K N₁ N₂ N : ℕ} (hw : w = 2 * K + 2) (hN₁ : N₁ ≤ K) (hN₂ : N₂ ≤ K)
    (hN : N₁ + N₂ + 2 ≤ w) {m : ℕ} {x : ℤ} {u₀ : ZMod m}
    {s : Word w × Limbs w (n + 1) × ZMod m × Limbs w (n + 1) × ZMod m} {t : ℤ × ℤ × ℤ}
    (h : RelS m x u₀ N s t) (hodd : t.2.1 % 2 = 1) {B : ℤ} (hf : |t.2.1| ≤ B)
    (hg : |t.2.2| ≤ B) (hB : 2 * B < 2 ^ (w * (n + 1)))
    (hi : 2 * (|t.1| + (N₁ + N₂ : ℕ) + 1) ≤ 2 ^ w) :
    let M := innerW K N₁ N₂ s.1 s.2.1[0] s.2.2.2.1[0]
    M.zeta.toInt = -(hdivstep^[N₁ + N₂] t).1 - 1 ∧
      (Limbs.applyRow s.2.1 s.2.2.2.1 M.u M.v (N₁ + N₂)).toInt = (hdivstep^[N₁ + N₂] t).2.1 ∧
      (Limbs.applyRow s.2.1 s.2.2.2.1 M.q M.r (N₁ + N₂)).toInt = (hdivstep^[N₁ + N₂] t).2.2 ∧
      cofR s.2.2.1 s.2.2.2.2 M.u M.v * (x : ZMod m) =
        2 ^ (N + (N₁ + N₂)) * ((hdivstep^[N₁ + N₂] t).2.1 : ZMod m) * u₀ ∧
      cofR s.2.2.1 s.2.2.2.2 M.q M.r * (x : ZMod m) =
        2 ^ (N + (N₁ + N₂)) * ((hdivstep^[N₁ + N₂] t).2.2 : ZMod m) * u₀ ∧
      (x = 0 → cofR s.2.2.1 s.2.2.2.2 M.u M.v = 0) := by
  obtain ⟨i, F, G⟩ := t
  obtain ⟨hz, hF, hG, hd, he, hd0⟩ := h
  dsimp only at hz hF hG hd he hd0 hodd hf hg hi
  intro M
  obtain ⟨hMz, hMu, hMv, hMq, hMr⟩ := innerW_spec hw hN₁ hN₂ hN (t := (i, F, G)) hz
    (by rw [← hF]; exact Limbs.head_modEq _) (by rw [← hG]; exact Limbs.head_modEq _) hodd hi
  obtain ⟨-, hI1, hI2⟩ := matInv_iterate (i := i) (f₀ := F) (g₀ := G) hodd (N₁ + N₂)
  obtain ⟨hb1, hb2, -⟩ := matBound_iterate (i, F, G) (N₁ + N₂)
  rw [xstep_iterate_fst] at hI1 hI2
  rw [← hMu, ← hMv] at hI1 hb1
  rw [← hMq, ← hMr] at hI2 hb2
  have hA1 : 2 ^ (N₁ + N₂) * (hdivstep^[N₁ + N₂] (i, F, G)).2.1 =
      s.2.1.toInt * M.u.toInt + s.2.2.2.1.toInt * M.v.toInt := by
    rw [hF, hG]
    linarith
  have hA2 : 2 ^ (N₁ + N₂) * (hdivstep^[N₁ + N₂] (i, F, G)).2.2 =
      s.2.1.toInt * M.q.toInt + s.2.2.2.1.toInt * M.r.toInt := by
    rw [hF, hG]
    linarith
  refine ⟨hMz, ?_, ?_, ?_, ?_, ?_⟩
  · exact Limbs.applyRow_spec hN _ _ hb1 hA1 (by rw [hF]; exact hf) (by rw [hG]; exact hg) hB
  · exact Limbs.applyRow_spec hN _ _ hb2 hA2 (by rw [hF]; exact hf) (by rw [hG]; exact hg) hB
  · have e := congrArg (Int.cast : ℤ → ZMod m) hI1
    push_cast at e
    simp only [cofR]
    rw [pow_add]
    linear_combination (M.u.toInt : ZMod m) * hd + (M.v.toInt : ZMod m) * he -
      2 ^ N * u₀ * e
  · have e := congrArg (Int.cast : ℤ → ZMod m) hI2
    push_cast at e
    simp only [cofR]
    rw [pow_add]
    linear_combination (M.q.toInt : ZMod m) * hd + (M.r.toInt : ZMod m) * he -
      2 ^ N * u₀ * e
  · intro hx
    obtain ⟨hG0, hd0'⟩ := hd0 hx
    have hv := xstep_iterate_of_snd_eq_zero (t := (i, F, G)) hG0 (N₁ + N₂) (c := (1, 0, 0, 1))
      rfl
    simp only [cofR]
    rw [hd0', hMv, hv]
    simp

/-- A round keeps the relation with the division steps on integers. -/
theorem relS_roundR {w n K N₁ N₂ N : ℕ} (hw : w = 2 * K + 2) (hN₁ : N₁ ≤ K) (hN₂ : N₂ ≤ K)
    (hN : N₁ + N₂ + 2 ≤ w) {m : ℕ} {x : ℤ} {u₀ : ZMod m}
    {s : Word w × Limbs w (n + 1) × ZMod m × Limbs w (n + 1) × ZMod m} {t : ℤ × ℤ × ℤ}
    (h : RelS m x u₀ N s t) (hodd : t.2.1 % 2 = 1) {B : ℤ} (hf : |t.2.1| ≤ B)
    (hg : |t.2.2| ≤ B) (hB : 2 * B < 2 ^ (w * (n + 1)))
    (hi : 2 * (|t.1| + (N₁ + N₂ : ℕ) + 1) ≤ 2 ^ w) :
    RelS m x u₀ (N + (N₁ + N₂)) (roundR K N₁ N₂ s) (hdivstep^[N₁ + N₂] t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := round_facts hw hN₁ hN₂ hN h hodd hf hg hB hi
  exact ⟨h1, h2, h3, h4, h5, fun hx =>
    ⟨iterate_hdivstep_snd_eq_zero (h.2.2.2.2.2 hx).1 _, h6 hx⟩⟩

/-- `r` rounds are `(N₁ + N₂) * r` division steps. -/
theorem relS_iterate {w n K N₁ N₂ : ℕ} (hw : w = 2 * K + 2) (hN₁ : N₁ ≤ K) (hN₂ : N₂ ≤ K)
    (hN : N₁ + N₂ + 2 ≤ w) {m : ℕ} {x : ℤ} {u₀ : ZMod m}
    {s : Word w × Limbs w (n + 1) × ZMod m × Limbs w (n + 1) × ZMod m} {t : ℤ × ℤ × ℤ}
    (h : RelS m x u₀ 0 s t) (hodd : t.2.1 % 2 = 1) {B : ℤ} (hf : |t.2.1| ≤ B)
    (hg : |t.2.2| ≤ B) (hB : 2 * B < 2 ^ (w * (n + 1))) (r : ℕ)
    (hi : 2 * (|t.1| + ((N₁ + N₂) * r : ℕ) + 1) ≤ 2 ^ w) :
    RelS m x u₀ ((N₁ + N₂) * r) ((roundR K N₁ N₂)^[r] s) (hdivstep^[(N₁ + N₂) * r] t) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    have hi' : (((N₁ + N₂) * (r + 1) : ℕ) : ℤ) = ((N₁ + N₂) * r : ℕ) + (N₁ + N₂ : ℕ) := by
      push_cast
      ring
    rw [hi'] at hi
    have hk := ih (by linarith [Int.natCast_nonneg (N₁ + N₂)])
    have hb := abs_iterate_hdivstep_le hf hg ((N₁ + N₂) * r)
    have hc := abs_iterate_hdivstep_fst_le t ((N₁ + N₂) * r)
    have hs := relS_roundR hw hN₁ hN₂ hN hk (iterate_hdivstep_odd hodd _) hb.1 hb.2 hB
      (by linarith)
    rw [Function.iterate_succ_apply', Nat.mul_succ, add_comm ((N₁ + N₂) * r) (N₁ + N₂),
      Function.iterate_add_apply, add_comm (N₁ + N₂) ((N₁ + N₂) * r)]
    exact hs

/-- Negating a row, away from the most negative word, keeps the sum of the absolute values of
its entries. -/
theorem abs_cond_neg_add_le {w K : ℕ} (hw : K + 2 ≤ w) {f g : Word w}
    (hfg : |f.toInt| + |g.toInt| ≤ 2 ^ K) (neg : Bool) :
    |(bif neg then -f else f).toInt| + |(bif neg then -g else g).toInt| ≤ 2 ^ K := by
  have hf : |f.toInt| ≤ 2 ^ K := by linarith [abs_nonneg g.toInt]
  have hg : |g.toInt| ≤ 2 ^ K := by linarith [abs_nonneg f.toInt]
  rw [toInt_cond_neg hw hf, toInt_cond_neg hw hg]
  cases neg
  · exact hfg
  · simpa only [Bool.cond_true, abs_neg] using hfg

/-- A row with both entries negated, away from the most negative word, gives the opposite. -/
theorem cofR_cond_neg {R : Type*} [CommRing R] {w K : ℕ} (hw : K + 2 ≤ w) (d e : R)
    {f g : Word w} (hfg : |f.toInt| + |g.toInt| ≤ 2 ^ K) (neg : Bool) :
    cofR d e (bif neg then -f else f) (bif neg then -g else g) =
      bif neg then -cofR d e f g else cofR d e f g := by
  have hf : |f.toInt| ≤ 2 ^ K := by linarith [abs_nonneg g.toInt]
  have hg : |g.toInt| ≤ 2 ^ K := by linarith [abs_nonneg f.toInt]
  simp only [cofR, toInt_cond_neg hw hf, toInt_cond_neg hw hg]
  cases neg
  · rfl
  · simp only [Bool.cond_true]
    push_cast
    ring

/-- Along a run, the rows of the matrix of the next round have absolute sum at most
`2 ^ (N₁ + N₂)`. This is the bound that applying a row to the cofactors needs. -/
theorem matBound_innerW_iterate {w n K N₁ N₂ r : ℕ} (hw : w = 2 * K + 2) (hN₁ : N₁ ≤ K)
    (hN₂ : N₂ ≤ K) (hN : N₁ + N₂ + 2 ≤ w) {p : ℕ} (hodd : p % 2 = 1) (m : Limbs w (n + 1))
    (hm : m.toNat = p) (hmB : 2 * p < 2 ^ (w * (n + 1))) (y : Limbs w (n + 1))
    (hy : y.toNat < p) (hi : 2 * ((N₁ + N₂) * (r + 1) + 1) ≤ 2 ^ w) (u : ZMod p) {k : ℕ}
    (hk : k ≤ r) :
    (nextW K N₁ N₂ ((roundR K N₁ N₂)^[k] (BitVec.allOnes w, m, (0 : ZMod p), y, u))).RowsLe
      (N₁ + N₂) := by
  have hw0 : 0 < w := by omega
  have hmI : m.toInt = p := by rw [Limbs.toInt_of_lt (by rw [hm]; exact hmB), hm]
  have hyI : y.toInt = y.toNat := Limbs.toInt_of_lt (by omega)
  have hpodd : (p : ℤ) % 2 = 1 := by omega
  have hB : (2 : ℤ) * p < 2 ^ (w * (n + 1)) := by exact_mod_cast hmB
  have hiZ : (2 : ℤ) * (((N₁ + N₂) * (r + 1) : ℕ) + 1) ≤ 2 ^ w := by exact_mod_cast hi
  have hkr : (((N₁ + N₂) * k : ℕ) : ℤ) + (N₁ + N₂ : ℕ) ≤ ((N₁ + N₂) * (r + 1) : ℕ) := by
    have : (N₁ + N₂) * k + (N₁ + N₂) ≤ (N₁ + N₂) * (r + 1) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast this
  have h0 : RelS p (y.toNat : ℤ) u 0 (BitVec.allOnes w, m, (0 : ZMod p), y, u)
      (0, (p : ℤ), (y.toNat : ℤ)) := by
    refine ⟨?_, hmI, hyI, ?_, ?_, fun hx => ⟨hx, rfl⟩⟩
    · simp only [BitVec.toInt_allOnes, hw0, ↓reduceIte]
      norm_num
    · simp
    · simp [mul_comm]
  have hfB : |((0 : ℤ), (p : ℤ), (y.toNat : ℤ)).2.1| ≤ (p : ℤ) := by simp
  have hgB : |((0 : ℤ), (p : ℤ), (y.toNat : ℤ)).2.2| ≤ (p : ℤ) := by
    simp only [Nat.abs_cast]
    exact_mod_cast hy.le
  obtain ⟨hz, hF, hG, -⟩ := relS_iterate hw hN₁ hN₂ hN h0 hpodd hfB hgB hB k
    (by simp only [abs_zero]; linarith [Int.natCast_nonneg (N₁ + N₂)])
  have hc := abs_iterate_hdivstep_fst_le ((0 : ℤ), (p : ℤ), (y.toNat : ℤ)) ((N₁ + N₂) * k)
  rw [abs_zero, zero_add] at hc
  obtain ⟨-, hMu, hMv, hMq, hMr⟩ := innerW_spec hw hN₁ hN₂ hN hz
    (by rw [← hF]; exact Limbs.head_modEq _) (by rw [← hG]; exact Limbs.head_modEq _)
    (iterate_hdivstep_odd hpodd _) (by linarith)
  obtain ⟨hb1, hb2, -⟩ := matBound_iterate
    (hdivstep^[(N₁ + N₂) * k] ((0 : ℤ), (p : ℤ), (y.toNat : ℤ))) (N₁ + N₂)
  unfold MatW.RowsLe nextW
  rw [hMu, hMv, hMq, hMr]
  exact ⟨hb1, hb2⟩

/-- **The run with the cofactors in a field.** For an odd prime `p` below half the range of
the limbs, of at most `b` bits, and `y < p`, `r + 1` rounds that amount to
`⌈(9437 * b + 1) / 4096⌉` division steps on `p` and `y`, from the cofactor `u`, end on
`u * 2 ^ ((N₁ + N₂) * (r + 1)) / y` in the field, which is `0` when `y` is `0`. -/
theorem scaledDivR_spec {w n K N₁ N₂ r : ℕ} (hw : w = 2 * K + 2) (hN₁ : N₁ ≤ K) (hN₂ : N₂ ≤ K)
    (hN : N₁ + N₂ + 2 ≤ w) {p : ℕ} [Fact p.Prime] (hodd : p % 2 = 1) (m : Limbs w (n + 1))
    (hm : m.toNat = p) (hmB : 2 * p < 2 ^ (w * (n + 1))) (y : Limbs w (n + 1))
    (hy : y.toNat < p) {b : ℕ} (hpb : p ≤ 2 ^ b) (hr : hiterations b ≤ (N₁ + N₂) * (r + 1))
    (hi : 2 * ((N₁ + N₂) * (r + 1) + 1) ≤ 2 ^ w) (u : ZMod p) :
    scaledDivR K N₁ N₂ r m u y = u * 2 ^ ((N₁ + N₂) * (r + 1)) / (y.toNat : ZMod p) := by
  have hp := (Fact.out : p.Prime)
  have hw0 : 0 < w := by omega
  have hmI : m.toInt = p := by rw [Limbs.toInt_of_lt (by rw [hm]; exact hmB), hm]
  have hyI : y.toInt = y.toNat := Limbs.toInt_of_lt (by omega)
  have hpodd : (p : ℤ) % 2 = 1 := by omega
  have hB : (2 : ℤ) * p < 2 ^ (w * (n + 1)) := by exact_mod_cast hmB
  have hiZ : (2 : ℤ) * (((N₁ + N₂) * (r + 1) : ℕ) + 1) ≤ 2 ^ w := by exact_mod_cast hi
  have hsplit : (((N₁ + N₂) * (r + 1) : ℕ) : ℤ) = ((N₁ + N₂) * r : ℕ) + (N₁ + N₂ : ℕ) := by
    push_cast
    ring
  -- the state before the rounds
  have h0 : RelS p (y.toNat : ℤ) u 0 (BitVec.allOnes w, m, (0 : ZMod p), y, u)
      (0, (p : ℤ), (y.toNat : ℤ)) := by
    refine ⟨?_, hmI, hyI, ?_, ?_, fun hx => ⟨hx, rfl⟩⟩
    · simp only [BitVec.toInt_allOnes, hw0, ↓reduceIte]
      norm_num
    · simp
    · simp [mul_comm]
  have hfB : |((0 : ℤ), (p : ℤ), (y.toNat : ℤ)).2.1| ≤ (p : ℤ) := by simp
  have hgB : |((0 : ℤ), (p : ℤ), (y.toNat : ℤ)).2.2| ≤ (p : ℤ) := by
    simp only [Nat.abs_cast]
    exact_mod_cast hy.le
  -- `r` rounds, then the last one
  have hR := relS_iterate hw hN₁ hN₂ hN h0 hpodd hfB hgB hB r
    (by simp only [abs_zero]; linarith [Int.natCast_nonneg (N₁ + N₂)])
  have hb := abs_iterate_hdivstep_le hfB hgB ((N₁ + N₂) * r)
  have hc := abs_iterate_hdivstep_fst_le ((0 : ℤ), (p : ℤ), (y.toNat : ℤ)) ((N₁ + N₂) * r)
  rw [abs_zero, zero_add] at hc
  obtain ⟨-, hf', -, hd', -, hd0'⟩ := round_facts hw hN₁ hN₂ hN hR
    (iterate_hdivstep_odd hpodd _) hb.1 hb.2 hB (by linarith)
  rw [← Function.iterate_add_apply, add_comm (N₁ + N₂) ((N₁ + N₂) * r), ← Nat.mul_succ]
    at hf' hd'
  simp only [Nat.succ_eq_add_one] at hf' hd'
  -- the steps end on `g = 0` and `|f| = gcd p y`
  have hg0 : (hdivstep^[(N₁ + N₂) * (r + 1)] ((0 : ℤ), (p : ℤ), (y.toNat : ℤ))).2.2 = 0 :=
    iterate_hdivstep_hiterations hpodd (Int.natCast_nonneg _) (by exact_mod_cast hy.le)
      (by exact_mod_cast hpb) hr
  have hgcd := natAbs_eq_gcd_of_iterate_hdivstep (t := ((0 : ℤ), (p : ℤ), (y.toNat : ℤ)))
    hpodd hg0
  simp only [Int.gcd_natCast_natCast] at hgcd
  -- the sign of the last `f` is the top bit of its top limb
  have hmsb : ∀ a : Limbs w (n + 1), a.back.msb = decide (a.toInt < 0) := fun a =>
    Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true ((Limbs.toInt_neg_iff hw0 a).mpr h),
      fun h => (Limbs.toInt_neg_iff hw0 a).mp (of_decide_eq_true h)⟩
  obtain ⟨hrow, -⟩ := matBound_innerW_iterate hw hN₁ hN₂ hN hodd m hm hmB y hy hi u (le_refl r)
  simp only [nextW] at hrow
  simp only [scaledDivR]
  rw [cofR_cond_neg hN _ _ hrow, hmsb, hf']
  rw [Int.cast_natCast] at hd'
  rcases Nat.eq_zero_or_pos y.toNat with hy0 | hy0
  · -- `y = 0`: the cofactor of `f` stays `0`
    rw [hd0' (by rw [hy0]; rfl), hy0]
    simp
  · have hx0 : (y.toNat : ZMod p) ≠ 0 :=
      (ZMod.natCast_eq_zero_iff y.toNat p).not.mpr (Nat.not_dvd_of_pos_of_lt hy0 hy)
    have hco : Nat.gcd p y.toNat = 1 :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_of_pos_of_lt hy0 hy)
    rw [hco] at hgcd
    rcases Int.natAbs_eq (hdivstep^[(N₁ + N₂) * (r + 1)]
      ((0 : ℤ), (p : ℤ), (y.toNat : ℤ))).2.1 with hF | hF
    · rw [hgcd] at hF
      rw [hF] at hd' ⊢
      simp only [Nat.cast_one, Int.cast_one, mul_one] at hd'
      refine eq_div_of_mul_eq hx0 ?_
      simp only [Nat.cast_one, show ¬((1 : ℤ) < 0) by norm_num, decide_false, Bool.cond_false]
      rw [hd']
      ring
    · rw [hgcd] at hF
      rw [hF] at hd' ⊢
      simp only [Nat.cast_one, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_mul] at hd'
      refine eq_div_of_mul_eq hx0 ?_
      simp only [Nat.cast_one, show ((-1 : ℤ) < 0) by norm_num, decide_true, Bool.cond_true]
      rw [neg_mul, hd']
      ring

end Safegcd
