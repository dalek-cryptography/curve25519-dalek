module
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Division steps from `δ = 1/2`, and their number by stable hulls

The inversion of `safegcd.rs` runs the division steps of Bernstein and Yang, *Fast
constant-time gcd computation and modular inversion* (2019), started from `δ = 1/2` instead of
`δ = 1`. This file has these steps on integers, and the number of them that brings `g` to `0`:
Theorem 1 of Bernstein, Chen, Harrison, Huang, Maxwell, Wang, Wuille and Yang, *Accelerating
and verifying constant-time modular inversion* (EUROCRYPT 2026). For `f` odd and
`0 ≤ g ≤ f ≤ 2 ^ b`, `g` is `0` after `⌈(9437 * b + 1) / 4096⌉` steps, which is 588 steps for
the 255 bits of `2 ^ 255 - 19`.

With `δ` a half-integer, the state here is `(i, f, g)` where `i` stands for `δ - 1/2`: the step
swaps when `0 ≤ i` and `g` is odd. The Rust code keeps the counter `ζ = -δ - 1/2 = -i - 1`.

## The proof

The proof follows the one checked by HOL Light (`Divstep/hull_light.ml` in its distribution,
by D. J. Bernstein, with the connection to division steps by J. Harrison). For each `i` there
is a convex region `W i` of the plane such that a division step followed by a division by
`s = 30902639 / 41749730 ≈ 0.74019` sends `W i` into `W i'`, where `i'` is the next value of
`i`. So `(f, g)` stays in `u * s ^ n * W i` after `n` steps: the regions are *stable*, and
`(f, g)` shrinks by the factor `s` at every step. Once the region is too small to contain a
point of the integer lattice with `g ≠ 0`, `g` is `0`.

The regions are given by two polygons `H0` and `H1` of 80 sides each, as lists of inequalities
`a * x + b * y ≤ c` with integer coefficients: `W (-1)` is `H0`, and every other `W i` is the
image of `H1` by a linear map that depends on `i`. Everything about all `i` follows, by
convexity, from eight inclusions between images of these two polygons. An inclusion is
checked inequality by inequality: an inequality that holds on a polygon is a nonnegative
combination of two of its sides. The two sides are named by a certificate, found by a search
outside Lean, and the check is run by the kernel on integers (`incl`, `mem_of_incl`).

## Main definitions and results

* `hdivstep`, `gcd_hdivstep`, `natAbs_eq_gcd_of_iterate_hdivstep`: the division step from
  `δ = 1/2`; it preserves the gcd.
* `Hull.Mem`, `Hull.incl`, `Hull.mem_of_incl`: polygons, and the certified inclusion of the
  image of a polygon in another one.
* `Hull.s`, `Hull.H0`, `Hull.H1`, `Hull.W`: the scaling factor, the two polygons, and the
  regions.
* `Hull.W_even`, `Hull.W_odd_neg`, `Hull.W_odd_nonneg`, `Hull.W_iterate`: the regions are
  stable under the three cases of a division step, hence along the division steps.
* `Hull.lattice`: for `0 ≤ i`, a point of `c * W i` with integer coordinates and `g ≠ 0`
  forces `3047 / 2048 < c * s ^ i`.
* `Hull.two_pow_mul_s_pow_le`: `2 ^ b * s ^ n ≤ 8388391 / 8388608` when
  `9437 * b + 1 ≤ 4096 * n`.
* `iterate_hdivstep_bound`: **Theorem 1**, for `f` odd and `0 ≤ g ≤ f ≤ 2 ^ b`.
* `hiterations`, `iterate_hdivstep_hiterations`: the number of steps
  `⌈(9437 * b + 1) / 4096⌉`. -/

@[expose] public section

namespace Safegcd

/-! ### Division steps from `δ = 1/2` -/

/-- One division step on `(i, f, g)`, where `i` stands for `δ - 1/2`: if `δ > 0`, that is
`0 ≤ i`, and `g` is odd, the state becomes `(1 - δ, g, (g - f) / 2)`; otherwise it becomes
`(1 + δ, f, (g + (g mod 2) * f) / 2)`. -/
def hdivstep (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if 0 ≤ t.1 ∧ t.2.2 % 2 = 1 then (-t.1, t.2.2, (t.2.2 - t.2.1) / 2)
  else (t.1 + 1, t.2.1, (t.2.2 + t.2.2 % 2 * t.2.1) / 2)

theorem hdivstep_swap {i f g : ℤ} (hi : 0 ≤ i) (hg : g % 2 = 1) :
    hdivstep (i, f, g) = (-i, g, (g - f) / 2) := by
  simp [hdivstep, hi, hg]

theorem hdivstep_noswap {i f g : ℤ} (h : i < 0 ∨ g % 2 = 0) :
    hdivstep (i, f, g) = (i + 1, f, (g + g % 2 * f) / 2) := by
  have : ¬(0 ≤ i ∧ g % 2 = 1) := by omega
  simp [hdivstep, this]

/-- A division step keeps `f` odd. -/
theorem hdivstep_odd {t : ℤ × ℤ × ℤ} (ht : t.2.1 % 2 = 1) : (hdivstep t).2.1 % 2 = 1 := by
  unfold hdivstep
  split_ifs with h
  · exact h.2
  · exact ht

theorem iterate_hdivstep_odd {t : ℤ × ℤ × ℤ} (ht : t.2.1 % 2 = 1) (n : ℕ) :
    (hdivstep^[n] t).2.1 % 2 = 1 := by
  induction n with
  | zero => exact ht
  | succ n ih => rw [Function.iterate_succ_apply']; exact hdivstep_odd ih

/-- Once `g = 0`, it stays `0`. -/
theorem hdivstep_snd_eq_zero {t : ℤ × ℤ × ℤ} (ht : t.2.2 = 0) : (hdivstep t).2.2 = 0 := by
  simp [hdivstep, ht]

theorem iterate_hdivstep_snd_eq_zero {t : ℤ × ℤ × ℤ} (ht : t.2.2 = 0) (k : ℕ) :
    (hdivstep^[k] t).2.2 = 0 := by
  induction k with
  | zero => exact ht
  | succ k ih => rw [Function.iterate_succ_apply']; exact hdivstep_snd_eq_zero ih

theorem coprime_two_of_odd {y : ℕ} (h : y % 2 = 1) : Nat.Coprime 2 y := by
  have h₁ := Nat.gcd_dvd_left 2 y
  have h₂ := Nat.gcd_dvd_right 2 y
  have hle := Nat.le_of_dvd (by norm_num) h₁
  change Nat.gcd 2 y = 1
  generalize Nat.gcd 2 y = g at *
  have hg : g ≠ 0 := by
    rintro rfl
    simp at h₁
  rcases (by omega : g = 1 ∨ g = 2) with rfl | rfl
  · rfl
  · omega

/-- Halving an even number does not change its gcd with an odd one. -/
theorem gcd_half {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 0) :
    Int.gcd a (b / 2) = Int.gcd a b := by
  have hb' : b = 2 * (b / 2) := by omega
  have hco : Nat.Coprime 2 a.natAbs := coprime_two_of_odd (by omega)
  conv_rhs => rw [hb']
  rw [Int.gcd_def, Int.gcd_def, Int.natAbs_mul]
  exact (Nat.Coprime.gcd_mul_left_cancel_right _ hco).symm

/-- A division step preserves the gcd of `f` and `g`. -/
theorem gcd_hdivstep {t : ℤ × ℤ × ℤ} (ht : t.2.1 % 2 = 1) :
    Int.gcd (hdivstep t).2.1 (hdivstep t).2.2 = Int.gcd t.2.1 t.2.2 := by
  obtain ⟨i, f, g⟩ := t
  simp only at ht
  by_cases h : 0 ≤ i ∧ g % 2 = 1
  · rw [hdivstep_swap h.1 h.2]
    simp only
    rw [gcd_half h.2 (by omega), Int.gcd_self_sub_right, Int.gcd_comm]
  · rw [hdivstep_noswap (by omega)]
    simp only
    have hb := Int.emod_two_eq_zero_or_one g
    rw [gcd_half ht (by rcases hb with h' | h' <;> rw [h'] <;> omega),
      Int.gcd_add_mul_right_right]

theorem gcd_iterate_hdivstep {t : ℤ × ℤ × ℤ} (ht : t.2.1 % 2 = 1) (n : ℕ) :
    Int.gcd (hdivstep^[n] t).2.1 (hdivstep^[n] t).2.2 = Int.gcd t.2.1 t.2.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', gcd_hdivstep (iterate_hdivstep_odd ht n), ih]

/-- When `g` has reached `0`, `|f|` is the gcd of the inputs. -/
theorem natAbs_eq_gcd_of_iterate_hdivstep {t : ℤ × ℤ × ℤ} (ht : t.2.1 % 2 = 1) {n : ℕ}
    (hn : (hdivstep^[n] t).2.2 = 0) :
    (hdivstep^[n] t).2.1.natAbs = Int.gcd t.2.1 t.2.2 := by
  rw [← gcd_iterate_hdivstep ht n, hn, Int.gcd_zero_right]

namespace Hull

/-! ### Polygons and certified inclusions -/

/-- The point `(x, y)` satisfies every inequality `a * x + b * y ≤ c` of the list: it is in
the convex polygon that the list describes. -/
def Mem (P : List (ℤ × ℤ × ℤ)) (x y : ℚ) : Prop :=
  ∀ h ∈ P, (h.1 : ℚ) * x + h.2.1 * y ≤ h.2.2

theorem Mem.getD {P : List (ℤ × ℤ × ℤ)} {x y : ℚ} (h : Mem P x y) (j : ℕ) :
    ((P.getD j (0, 0, 0)).1 : ℚ) * x + (P.getD j (0, 0, 0)).2.1 * y ≤
      (P.getD j (0, 0, 0)).2.2 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < P.length
  · rw [List.getElem?_eq_getElem hj, Option.getD_some]
    exact h _ (List.getElem_mem hj)
  · rw [List.getElem?_eq_none (by omega), Option.getD_none]
    simp

/-- A polygon is convex. -/
theorem Mem.convex {P : List (ℤ × ℤ × ℤ)} {x₀ y₀ x₁ y₁ t : ℚ} (h₀ : Mem P x₀ y₀)
    (h₁ : Mem P x₁ y₁) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    Mem P ((1 - t) * x₀ + t * x₁) ((1 - t) * y₀ + t * y₁) := by
  intro h hh
  have e₀ := mul_le_mul_of_nonneg_left (h₀ h hh) (sub_nonneg.mpr ht₁)
  have e₁ := mul_le_mul_of_nonneg_left (h₁ h hh) ht₀
  linarith

/-- A polygon that contains the origin contains the segment from the origin to each of its
points. -/
theorem Mem.shrink {P : List (ℤ × ℤ × ℤ)} (h0 : ∀ h ∈ P, (0 : ℤ) ≤ h.2.2) {x y t : ℚ}
    (h : Mem P x y) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : Mem P (t * x) (t * y) := by
  intro p hp
  have e := mul_le_mul_of_nonneg_left (h p hp) ht₀
  have hc : (0 : ℚ) ≤ p.2.2 := by exact_mod_cast h0 p hp
  nlinarith

/-- Is `n₁ * x + n₂ * y ≤ r` a nonnegative combination of the inequalities `p` and `q`? The
coefficients of the combination are those of Cramer's rule, up to the determinant, which is
asked to be positive. -/
def comb (p q : ℤ × ℤ × ℤ) (n₁ n₂ r : ℤ) : Bool :=
  decide (0 < p.1 * q.2.1 - q.1 * p.2.1) && decide (0 ≤ n₁ * q.2.1 - n₂ * q.1) &&
    decide (0 ≤ p.1 * n₂ - p.2.1 * n₁) &&
    decide ((n₁ * q.2.1 - n₂ * q.1) * p.2.2 + (p.1 * n₂ - p.2.1 * n₁) * q.2.2 ≤
      (p.1 * q.2.1 - q.1 * p.2.1) * r)

theorem comb_sound {p q : ℤ × ℤ × ℤ} {n₁ n₂ r : ℤ} (h : comb p q n₁ n₂ r = true) {x y : ℚ}
    (hp : (p.1 : ℚ) * x + p.2.1 * y ≤ p.2.2) (hq : (q.1 : ℚ) * x + q.2.1 * y ≤ q.2.2) :
    (n₁ : ℚ) * x + n₂ * y ≤ r := by
  simp only [comb, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd, hμ⟩, hν⟩, hc⟩ := h
  have hd' : (0 : ℚ) < p.1 * q.2.1 - q.1 * p.2.1 := by exact_mod_cast hd
  have hμ' : (0 : ℚ) ≤ n₁ * q.2.1 - n₂ * q.1 := by exact_mod_cast hμ
  have hν' : (0 : ℚ) ≤ p.1 * n₂ - p.2.1 * n₁ := by exact_mod_cast hν
  have hc' : ((n₁ * q.2.1 - n₂ * q.1) * p.2.2 + (p.1 * n₂ - p.2.1 * n₁) * q.2.2 : ℚ) ≤
      (p.1 * q.2.1 - q.1 * p.2.1) * r := by exact_mod_cast hc
  have e₁ := mul_le_mul_of_nonneg_left hp hμ'
  have e₂ := mul_le_mul_of_nonneg_left hq hν'
  refine le_of_mul_le_mul_left ?_ hd'
  linarith

/-- The inequalities of `Q`, one after the other, with the two sides of `P` that the
certificate names for each. -/
def inclAux (P : List (ℤ × ℤ × ℤ)) (m₀₀ m₀₁ m₁₀ m₁₁ L R : ℤ) :
    List (ℤ × ℤ × ℤ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | t :: Q, jk :: cert =>
    comb (P.getD jk.1 (0, 0, 0)) (P.getD jk.2 (0, 0, 0)) (L * (t.1 * m₀₀ + t.2.1 * m₁₀))
      (L * (t.1 * m₀₁ + t.2.1 * m₁₁)) (t.2.2 * R) && inclAux P m₀₀ m₀₁ m₁₀ m₁₁ L R Q cert
  | _, _ => false

/-- Is the image of the polygon `P` by
`(x, y) ↦ ((m₀₀ * x + m₀₁ * y) * L / R, (m₁₀ * x + m₁₁ * y) * L / R)` inside the polygon `Q`?
The certificate names, for each inequality of `Q`, two sides of `P` of which the inequality,
read on `P`, is a nonnegative combination. -/
def incl (P Q : List (ℤ × ℤ × ℤ)) (m₀₀ m₀₁ m₁₀ m₁₁ L R : ℤ) (cert : List (ℕ × ℕ)) : Bool :=
  decide (0 < R) && inclAux P m₀₀ m₀₁ m₁₀ m₁₁ L R Q cert

/-- **A certified inclusion is an inclusion.** -/
theorem mem_of_incl {P Q : List (ℤ × ℤ × ℤ)} {m₀₀ m₀₁ m₁₀ m₁₁ L R : ℤ} {cert : List (ℕ × ℕ)}
    (h : incl P Q m₀₀ m₀₁ m₁₀ m₁₁ L R cert = true) {x y : ℚ} (hP : Mem P x y) :
    Mem Q ((m₀₀ * x + m₀₁ * y) * L / R) ((m₁₀ * x + m₁₁ * y) * L / R) := by
  simp only [incl, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hR, h⟩ := h
  have hR' : (0 : ℚ) < R := by exact_mod_cast hR
  induction Q generalizing cert with
  | nil =>
    intro t ht
    simp at ht
  | cons t Q ih =>
    cases cert with
    | nil => simp [inclAux] at h
    | cons jk cert =>
      simp only [inclAux, Bool.and_eq_true] at h
      intro t' ht'
      rcases List.mem_cons.mp ht' with rfl | ht'
      · have key := comb_sound h.1 (hP.getD jk.1) (hP.getD jk.2)
        push_cast at key
        rw [show (t'.1 : ℚ) * ((m₀₀ * x + m₀₁ * y) * L / R) +
            t'.2.1 * ((m₁₀ * x + m₁₁ * y) * L / R) =
            (L * (t'.1 * m₀₀ + t'.2.1 * m₁₀) * x + L * (t'.1 * m₀₁ + t'.2.1 * m₁₁) * y) / R by
          ring, div_le_iff₀ hR']
        exact key
      · exact ih h.2 t' ht'

/-- Is the point `(xn / d, yn / d)` outside the polygon: does one of the inequalities fail? -/
def outside (P : List (ℤ × ℤ × ℤ)) (xn yn d : ℤ) : Bool :=
  decide (0 < d) && P.any fun h => decide (h.2.2 * d < h.1 * xn + h.2.1 * yn)

theorem not_mem_of_outside {P : List (ℤ × ℤ × ℤ)} {xn yn d : ℤ}
    (h : outside P xn yn d = true) : ¬Mem P (xn / d) (yn / d) := by
  simp only [outside, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨hd, p, hp, hlt⟩ := h
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hlt' : (p.2.2 * d : ℚ) < p.1 * xn + p.2.1 * yn := by exact_mod_cast hlt
  intro hmem
  have e := hmem p hp
  rw [show (p.1 : ℚ) * (xn / d) + p.2.1 * (yn / d) = (p.1 * xn + p.2.1 * yn) / d by ring,
    div_le_iff₀ hd'] at e
  linarith

/-- Are all the points `(X * a / d, Y * b / d)`, for `X` and `Y` in two lists, outside the
polygon? -/
def outsideGrid (P : List (ℤ × ℤ × ℤ)) (xs ys : List ℤ) (a b d : ℤ) : Bool :=
  xs.all fun X => ys.all fun Y => outside P (X * a) (Y * b) d

theorem not_mem_of_outsideGrid {P : List (ℤ × ℤ × ℤ)} {xs ys : List ℤ} {a b d : ℤ}
    (h : outsideGrid P xs ys a b d = true) {X Y : ℤ} (hX : X ∈ xs) (hY : Y ∈ ys) :
    ¬Mem P (X * a / d) (Y * b / d) := by
  simp only [outsideGrid, List.all_eq_true] at h
  have := not_mem_of_outside (h X hX Y hY)
  push_cast at this
  exact this

/-! ### The two polygons -/

/-- The factor by which the regions shrink at every division step. -/
def s : ℚ := 30902639 / 41749730

theorem s_pos : 0 < s := by norm_num [s]

theorem s_le_one : s ≤ 1 := by norm_num [s]

/-- The polygon of the region for `δ = -1/2`. -/
def H0 : List (ℤ × ℤ × ℤ) :=
  [(-413007872, -32178176, 275907781), (-32309248, -6881280, 21583161),
   (-137199616, -37961728, 91847345), (-27099136, -7733248, 18176645),
   (-68321280, -23134208, 46464197), (-26869760, -10027008, 18466107),
   (-52412416, -19972096, 36108393), (-7979008, -3162112, 5552625),
   (-121733120, -53051392, 86950107), (-124731392, -66289664, 95315653),
   (-165806080, -105447424, 137755571), (-22740992, -15466496, 19572823),
   (-3604480, -2555904, 3177943), (-5537792, -5177344, 5799491),
   (-289406976, -340459520, 355053887), (-2048000, -2605056, 2671329),
   (-26116096, -42532864, 41635449), (-66748416, -154992640, 144601685),
   (-3899392, -17530880, 15704445), (-65536, -91619328, 79611463), (9371648, -118292480, 101844089),
   (753664, -5898240, 5057377), (129499136, -923729920, 791274703), (1130496, -7061504, 6069771),
   (481280, -1114112, 1004531), (44220416, -66781184, 62719715), (75169792, -86212608, 85043005),
   (113278976, -111640576, 116276001), (11419648, -10895360, 11507295),
   (4050944, -3178496, 3679349), (13631488, -9502720, 11699263), (540934144, -365101056, 457442411),
   (8454144, -5439488, 7031327), (34471936, -19202048, 27364823), (20946944, -9748480, 15848215),
   (24879104, -8986624, 18073405), (131072, -32768, 92351), (191823872, -40435712, 133937273),
   (9568256, -1769472, 6651805), (5767168, -196608, 3914969), (413007872, 32178176, 275907781),
   (32309248, 6881280, 21583161), (137199616, 37961728, 91847345), (27099136, 7733248, 18176645),
   (68321280, 23134208, 46464197), (26869760, 10027008, 18466107), (52412416, 19972096, 36108393),
   (7979008, 3162112, 5552625), (121733120, 53051392, 86950107), (124731392, 66289664, 95315653),
   (165806080, 105447424, 137755571), (22740992, 15466496, 19572823), (3604480, 2555904, 3177943),
   (5537792, 5177344, 5799491), (289406976, 340459520, 355053887), (2048000, 2605056, 2671329),
   (26116096, 42532864, 41635449), (66748416, 154992640, 144601685), (3899392, 17530880, 15704445),
   (65536, 91619328, 79611463), (-9371648, 118292480, 101844089), (-753664, 5898240, 5057377),
   (-129499136, 923729920, 791274703), (-1130496, 7061504, 6069771), (-481280, 1114112, 1004531),
   (-44220416, 66781184, 62719715), (-75169792, 86212608, 85043005),
   (-113278976, 111640576, 116276001), (-11419648, 10895360, 11507295),
   (-4050944, 3178496, 3679349), (-13631488, 9502720, 11699263), (-540934144, 365101056, 457442411),
   (-8454144, 5439488, 7031327), (-34471936, 19202048, 27364823), (-20946944, 9748480, 15848215),
   (-24879104, 8986624, 18073405), (-131072, 32768, 92351), (-191823872, 40435712, 133937273),
   (-9568256, 1769472, 6651805), (-5767168, 196608, 3914969)]

/-- The polygon of which the regions for the other `δ` are images. -/
def H1 : List (ℤ × ℤ × ℤ) :=
  [(-5865472, -950272, 6035371), (-439386112, -185892864, 480443643),
   (-49741824, -27000832, 57079641), (-33521664, -25640960, 41914863),
   (-1867776, -1490944, 2368161), (-7634944, -7815168, 10605687), (-950272, -1130496, 1407123),
   (-438239232, -539754496, 659132513), (-13041664, -17039360, 20256657),
   (-7733248, -11943936, 13225515), (-897024, -2035712, 1977153), (-1275904, -4450304, 3928715),
   (-2211840, -9404416, 8039969), (-7733248, -38076416, 31944087), (-1966080, -55902208, 42311631),
   (11730944, -156696576, 110400449), (22740992, -117506048, 77682557),
   (166330368, -684523520, 441063407), (33882112, -135659520, 87245513),
   (50659328, -175046656, 111549985), (11010048, -34930688, 22163375),
   (145883136, -455802880, 288985723), (3457024, -10452992, 6651805),
   (58130432, -162430976, 104374325), (290521088, -691929088, 457690221),
   (14442496, -29925376, 20669487), (19062784, -37560320, 26430931),
   (15433728, -29458432, 21015329), (5660672, -8896512, 6951751),
   (373096448, -503644160, 426281637), (5701632, -7340032, 6407825),
   (46596096, -51871744, 49963991), (84901888, -79036416, 86789633),
   (134447104, -97124352, 131957561), (100401152, -50266112, 95584823),
   (64782336, -27295744, 61112343), (12943360, -4784128, 12157023),
   (1012072448, -364183552, 949861697), (3866624, -1310720, 3642043),
   (39124992, -2621440, 38657149), (5865472, 950272, 6035371), (439386112, 185892864, 480443643),
   (49741824, 27000832, 57079641), (33521664, 25640960, 41914863), (1867776, 1490944, 2368161),
   (7634944, 7815168, 10605687), (950272, 1130496, 1407123), (438239232, 539754496, 659132513),
   (13041664, 17039360, 20256657), (7733248, 11943936, 13225515), (897024, 2035712, 1977153),
   (1275904, 4450304, 3928715), (2211840, 9404416, 8039969), (7733248, 38076416, 31944087),
   (1966080, 55902208, 42311631), (-11730944, 156696576, 110400449),
   (-22740992, 117506048, 77682557), (-166330368, 684523520, 441063407),
   (-33882112, 135659520, 87245513), (-50659328, 175046656, 111549985),
   (-11010048, 34930688, 22163375), (-145883136, 455802880, 288985723),
   (-3457024, 10452992, 6651805), (-58130432, 162430976, 104374325),
   (-290521088, 691929088, 457690221), (-14442496, 29925376, 20669487),
   (-19062784, 37560320, 26430931), (-15433728, 29458432, 21015329), (-5660672, 8896512, 6951751),
   (-373096448, 503644160, 426281637), (-5701632, 7340032, 6407825),
   (-46596096, 51871744, 49963991), (-84901888, 79036416, 86789633),
   (-134447104, 97124352, 131957561), (-100401152, 50266112, 95584823),
   (-64782336, 27295744, 61112343), (-12943360, 4784128, 12157023),
   (-1012072448, 364183552, 949861697), (-3866624, 1310720, 3642043),
   (-39124992, 2621440, 38657149)]

/-- The triangle `0 ≤ y ≤ x ≤ 1`, where `(f, g) / M` is at the start. -/
def T0 : List (ℤ × ℤ × ℤ) := [(0, -1, 0), (1, 0, 1), (-1, 1, 0)]

/-- The rectangle `|x| ≤ 8193 / 8192`, `|y| ≤ 379 / 512`, which contains `H1`. -/
def Box : List (ℤ × ℤ × ℤ) := [(0, -512, 379), (8192, 0, 8193), (0, 512, 379), (-8192, 0, 8193)]

/-- The certificate of `mem_H1_of_H0_even`. -/
def certE0 : List (ℕ × ℕ) :=
  [(0, 1), (0, 1), (0, 2), (0, 7), (0, 8), (0, 9), (0, 10), (0, 10), (0, 11), (0, 13), (0, 14),
   (0, 17), (0, 17), (0, 18), (0, 19), (0, 23), (0, 24), (14, 25), (14, 25), (16, 25), (17, 25),
   (18, 25), (0, 25), (25, 26), (25, 26), (26, 27), (27, 28), (25, 28), (26, 29), (0, 31), (26, 32),
   (33, 34), (20, 34), (35, 36), (33, 36), (37, 38), (38, 39), (38, 39), (36, 39), (25, 40),
   (24, 41), (2, 41), (4, 42), (9, 47), (12, 48), (11, 49), (13, 50), (13, 50), (13, 51), (19, 53),
   (16, 54), (24, 57), (19, 57), (26, 58), (25, 59), (24, 63), (33, 64), (54, 65), (54, 65),
   (56, 65), (57, 65), (58, 65), (29, 65), (65, 66), (65, 66), (66, 67), (67, 68), (65, 68),
   (66, 69), (34, 71), (66, 72), (73, 74), (60, 74), (75, 0), (73, 76), (77, 0), (78, 0), (78, 0),
   (76, 0), (65, 0)]

/-- The certificate of `mem_H1_of_H0_odd`. -/
def certO0 : List (ℕ × ℕ) :=
  [(41, 0), (0, 1), (1, 2), (0, 2), (0, 3), (0, 4), (0, 5), (6, 7), (6, 7), (0, 8), (9, 10),
   (6, 10), (0, 11), (12, 13), (8, 13), (1, 14), (16, 17), (16, 17), (14, 17), (14, 18), (12, 18),
   (10, 18), (5, 18), (0, 18), (0, 19), (0, 19), (0, 20), (0, 20), (0, 24), (0, 25), (0, 25),
   (0, 26), (0, 29), (0, 33), (2, 36), (0, 36), (0, 37), (0, 37), (0, 38), (0, 39), (1, 40),
   (40, 41), (41, 42), (21, 42), (30, 43), (26, 44), (39, 45), (46, 47), (46, 47), (29, 48),
   (49, 50), (46, 50), (17, 51), (52, 53), (48, 53), (41, 54), (56, 57), (56, 57), (54, 57),
   (54, 58), (52, 58), (50, 58), (45, 58), (36, 58), (40, 59), (24, 59), (26, 60), (24, 60),
   (34, 64), (34, 65), (30, 65), (29, 66), (34, 69), (34, 73), (42, 76), (39, 76), (39, 77),
   (39, 77), (40, 78), (40, 79)]

/-- The certificate of `mem_H1_swap`. -/
def certS0 : List (ℕ × ℕ) :=
  [(15, 16), (15, 16), (1, 17), (0, 19), (0, 19), (0, 23), (5, 24), (1, 24), (0, 24), (5, 25),
   (16, 28), (0, 28), (8, 29), (0, 29), (15, 32), (19, 33), (29, 34), (33, 34), (34, 35), (35, 36),
   (36, 37), (11, 37), (38, 39), (38, 39), (35, 39), (33, 40), (29, 40), (24, 40), (16, 41),
   (11, 42), (20, 43), (5, 44), (10, 46), (33, 50), (35, 51), (40, 52), (50, 53), (52, 53),
   (51, 53), (54, 55), (55, 56), (55, 56), (41, 57), (32, 59), (25, 59), (34, 63), (45, 64),
   (41, 64), (38, 64), (45, 65), (56, 68), (29, 68), (48, 69), (39, 69), (55, 72), (59, 73),
   (69, 74), (73, 74), (74, 0), (75, 0), (76, 0), (51, 77), (78, 0), (78, 79), (75, 79), (73, 0),
   (69, 0), (64, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (0, 10), (0, 11), (0, 12), (10, 13),
   (12, 13), (11, 13), (14, 15)]

/-- The certificate of `mem_H0_swap`. -/
def certS1 : List (ℕ × ℕ) :=
  [(15, 16), (14, 16), (17, 18), (0, 18), (19, 20), (17, 20), (21, 22), (22, 23), (0, 23), (24, 25),
   (7, 25), (26, 27), (22, 27), (28, 29), (2, 29), (29, 31), (22, 31), (32, 33), (0, 33), (3, 34),
   (35, 36), (34, 36), (37, 38), (36, 38), (34, 39), (40, 41), (40, 41), (36, 42), (41, 43),
   (28, 44), (41, 45), (40, 45), (41, 46), (15, 48), (49, 50), (34, 50), (51, 52), (45, 52),
   (46, 53), (54, 55), (55, 56), (54, 56), (57, 58), (29, 58), (59, 60), (57, 60), (61, 0), (62, 0),
   (39, 63), (64, 0), (47, 65), (66, 0), (62, 67), (68, 69), (42, 69), (69, 71), (62, 71), (72, 0),
   (39, 73), (43, 74), (75, 76), (74, 76), (77, 0), (76, 78), (74, 79), (0, 1), (0, 1), (0, 2),
   (1, 3), (0, 4), (1, 5), (0, 5), (1, 6), (0, 8), (9, 10), (0, 10), (11, 12), (5, 12), (6, 13),
   (14, 15)]

/-- The certificate of `mem_H0_of_H1_even`. -/
def certE2 : List (ℕ × ℕ) :=
  [(0, 16), (0, 17), (0, 19), (0, 19), (0, 20), (0, 23), (0, 23), (0, 24), (0, 24), (0, 25),
   (0, 28), (0, 28), (0, 28), (0, 30), (3, 32), (0, 32), (5, 33), (14, 34), (1, 35), (23, 39),
   (17, 39), (15, 39), (14, 39), (7, 39), (32, 41), (8, 41), (42, 43), (15, 43), (11, 44), (45, 46),
   (41, 46), (10, 47), (41, 48), (49, 50), (49, 50), (45, 51), (32, 52), (25, 53), (43, 54),
   (39, 55), (39, 56), (30, 57), (29, 59), (28, 59), (23, 60), (28, 63), (25, 63), (34, 64),
   (31, 64), (29, 65), (40, 68), (35, 68), (33, 68), (32, 70), (43, 72), (40, 72), (45, 73),
   (54, 74), (41, 75), (63, 79), (57, 79), (55, 79), (54, 79), (47, 79), (0, 1), (0, 1), (2, 3),
   (0, 3), (0, 4), (5, 6), (1, 6), (0, 7), (1, 8), (9, 10), (9, 10), (5, 11), (0, 12), (0, 13),
   (3, 14), (0, 15)]

/-- The certificate of `mem_H0_of_H1_odd`. -/
def certO2 : List (ℕ × ℕ) :=
  [(0, 15), (0, 16), (0, 17), (0, 17), (2, 19), (11, 20), (10, 20), (0, 20), (0, 22), (19, 24),
   (20, 25), (18, 25), (16, 25), (23, 28), (12, 28), (21, 29), (0, 29), (15, 31), (5, 32), (1, 33),
   (17, 34), (16, 34), (15, 34), (14, 34), (19, 39), (1, 39), (3, 40), (14, 41), (11, 41), (3, 42),
   (10, 43), (6, 43), (15, 45), (13, 46), (14, 49), (15, 50), (14, 51), (14, 52), (14, 53),
   (39, 55), (16, 55), (29, 56), (34, 57), (32, 57), (42, 59), (51, 60), (50, 60), (40, 60),
   (29, 62), (59, 64), (60, 65), (58, 65), (56, 65), (63, 68), (52, 68), (61, 69), (35, 69),
   (55, 71), (45, 72), (41, 73), (57, 74), (56, 74), (55, 74), (54, 74), (59, 79), (41, 79),
   (43, 0), (0, 1), (0, 1), (0, 2), (0, 3), (0, 3), (0, 5), (0, 6), (0, 9), (0, 10), (0, 11),
   (0, 12), (0, 13), (0, 15)]

/-- The certificate of `mem_H1_shear_pos`. -/
def certE3 : List (ℕ × ℕ) :=
  [(0, 1), (1, 3), (0, 3), (1, 5), (0, 5), (0, 6), (5, 9), (5, 9), (1, 9), (5, 10), (5, 11),
   (0, 12), (0, 13), (3, 14), (1, 15), (1, 16), (0, 17), (0, 19), (0, 19), (0, 20), (0, 22),
   (0, 23), (0, 23), (0, 24), (0, 25), (0, 27), (10, 28), (5, 28), (0, 29), (3, 31), (0, 31),
   (0, 32), (8, 33), (13, 34), (0, 36), (32, 39), (32, 39), (32, 39), (31, 39), (25, 40), (31, 41),
   (41, 43), (40, 43), (41, 45), (40, 45), (29, 46), (45, 49), (45, 49), (41, 49), (45, 50),
   (45, 51), (35, 52), (31, 53), (43, 54), (41, 55), (41, 56), (34, 57), (34, 59), (33, 59),
   (28, 60), (24, 62), (33, 63), (29, 63), (39, 64), (39, 65), (30, 67), (50, 68), (45, 68),
   (39, 69), (43, 71), (39, 71), (40, 72), (48, 73), (53, 74), (39, 76), (72, 79), (72, 79),
   (72, 79), (71, 79), (65, 0)]

/-- The certificate of `mem_H1_shear_neg`. -/
def certO3 : List (ℕ × ℕ) :=
  [(56, 0), (0, 1), (0, 1), (0, 3), (0, 3), (0, 5), (0, 6), (0, 6), (0, 6), (0, 9), (0, 10),
   (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 17), (0, 19), (0, 20),
   (0, 20), (0, 21), (1, 23), (12, 24), (15, 25), (0, 25), (5, 26), (16, 28), (17, 29), (14, 29),
   (17, 31), (18, 32), (18, 33), (17, 34), (11, 34), (15, 35), (14, 35), (10, 35), (16, 39),
   (16, 40), (16, 41), (2, 41), (15, 43), (14, 43), (15, 45), (15, 46), (14, 46), (9, 46), (15, 49),
   (14, 50), (14, 51), (14, 52), (14, 53), (15, 54), (16, 55), (25, 56), (31, 57), (20, 57),
   (34, 59), (39, 60), (34, 60), (28, 61), (41, 63), (52, 64), (55, 65), (33, 65), (45, 66),
   (56, 68), (57, 69), (54, 69), (57, 71), (58, 72), (58, 73), (57, 74), (51, 74), (55, 75),
   (54, 75), (50, 75), (56, 79)]

/-- The certificate of `mem_H1_of_T0`. -/
def certInit : List (ℕ × ℕ) :=
  [(2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0),
   (2, 0), (2, 0), (2, 0), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1),
   (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1),
   (0, 1), (0, 1), (0, 1), (0, 1), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2),
   (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2),
   (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2),
   (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0)]

/-- The certificate of `mem_Box`. -/
def certOut : List (ℕ × ℕ) :=
  [(14, 15), (39, 40), (54, 55), (79, 0)]

theorem H1_nonneg : ∀ h ∈ H1, (0 : ℤ) ≤ h.2.2 := by decide +kernel

/-! ### The inclusions between the polygons -/

/-- From `δ = -1/2`, an even step: `(x, y / 2) / s`. -/
theorem mem_H1_of_H0_even {x y : ℚ} (h : Mem H0 x y) : Mem H1 (x / s) (y / (2 * s)) := by
  have key := mem_of_incl
    (by decide +kernel : incl H0 H1 2 0 0 1 41749730 61805278 certE0 = true) h
  convert key using 1 <;> (simp only [s]; push_cast; ring)

/-- From `δ = -1/2`, an odd step: `(x, (x + y) / 2) / s`. -/
theorem mem_H1_of_H0_odd {x y : ℚ} (h : Mem H0 x y) : Mem H1 (x / s) ((y + x) / (2 * s)) := by
  have key := mem_of_incl
    (by decide +kernel : incl H0 H1 2 0 1 1 41749730 61805278 certO0 = true) h
  convert key using 1 <;> (simp only [s]; push_cast; ring)

/-- From `δ = 1/2`, a swap: `(y, (y - x) / 2) / s`. -/
theorem mem_H1_swap {x y : ℚ} (h : Mem H1 x y) : Mem H1 (y / s) ((y - x) / (2 * s)) := by
  have key := mem_of_incl
    (by decide +kernel : incl H1 H1 0 2 (-1) 1 41749730 61805278 certS0 = true) h
  convert key using 1 <;> (simp only [s]; push_cast; ring)

/-- From `δ = 3/2`, a swap, in the coordinates of `H1`: `(y / 2, -x / 2 + y / 4) / s ^ 2`. -/
theorem mem_H0_swap {x y : ℚ} (h : Mem H1 x y) :
    Mem H0 (1 / 2 * y / s ^ 2) ((-1 / 2 * x + 1 / 4 * y) / s ^ 2) := by
  have key := mem_of_incl
    (by decide +kernel : incl H1 H0 0 2 (-2) 1 1743039955072900 3819892388657284 certS1 = true) h
  convert key using 1 <;> (simp only [s]; push_cast; ring)

/-- From `δ = -3/2`, an even step, in the coordinates of `H1`:
`(y / 4, -x / 4 + y / 16) / s ^ 4`. -/
theorem mem_H0_of_H1_even {x y : ℚ} (h : Mem H1 x y) :
    Mem H0 (1 / 4 * y / s ^ 4) ((-1 / 4 * x + 1 / 16 * y) / s ^ 4) := by
  have key := mem_of_incl (by decide +kernel : incl H1 H0 0 4 (-4) 1
    3038188284980537250444314410000 14591577860921850841140406256656 certE2 = true) h
  convert key using 1 <;> (simp only [s]; push_cast; ring)

/-- From `δ = -3/2`, an odd step, in the coordinates of `H1`:
`(y / 4, -x / 4 + 3 * y / 16) / s ^ 4`. -/
theorem mem_H0_of_H1_odd {x y : ℚ} (h : Mem H1 x y) :
    Mem H0 (1 / 4 * y / s ^ 4) ((-1 / 4 * x + 3 / 16 * y) / s ^ 4) := by
  have key := mem_of_incl (by decide +kernel : incl H1 H0 0 4 (-4) 3
    3038188284980537250444314410000 14591577860921850841140406256656 certO2 = true) h
  convert key using 1 <;> (simp only [s]; push_cast; ring)

/-- The start: the triangle `0 ≤ y ≤ x ≤ 1`, scaled by `2753 / 4096`, is in `H1`. -/
theorem mem_H1_of_T0 {x y : ℚ} (h : Mem T0 x y) :
    Mem H1 (2753 / 4096 * x) (2753 / 4096 * y) := by
  have key := mem_of_incl
    (by decide +kernel : incl T0 H1 1 0 0 1 2753 4096 certInit = true) h
  convert key using 1 <;> (push_cast; ring)

/-- `H1` is in the rectangle `|x| ≤ 8193 / 8192`, `|y| ≤ 379 / 512`. -/
theorem mem_Box {x y : ℚ} (h : Mem H1 x y) :
    -(8193 / 8192) ≤ x ∧ x ≤ 8193 / 8192 ∧ -(379 / 512) ≤ y ∧ y ≤ 379 / 512 := by
  have key := mem_of_incl (by decide +kernel : incl H1 Box 1 0 0 1 1 1 certOut = true) h
  have e₁ := key (0, -512, 379) (by simp [Box])
  have e₂ := key (8192, 0, 8193) (by simp [Box])
  have e₃ := key (0, 512, 379) (by simp [Box])
  have e₄ := key (-8192, 0, 8193) (by simp [Box])
  push_cast at e₁ e₂ e₃ e₄
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- From `δ = -5/2`, an even step, in the coordinates of `H1`:
`(33 * x / 64 + 33 * y / 512, 33 * y / 64) / s ^ 2`. -/
theorem mem_H1_shear_pos {x y : ℚ} (h : Mem H1 x y) :
    Mem H1 ((33 / 64 * x + 33 / 512 * y) / s ^ 2) (33 / 64 * y / s ^ 2) := by
  have key := mem_of_incl (by decide +kernel : incl H1 H1 264 33 0 264 1743039955072900
    488946225748132352 certE3 = true) h
  convert key using 1 <;> (simp only [s]; push_cast; ring)

/-- From `δ = -5/2`, an odd step, in the coordinates of `H1`:
`(33 * x / 64 - 33 * y / 512, 33 * y / 64) / s ^ 2`. -/
theorem mem_H1_shear_neg {x y : ℚ} (h : Mem H1 x y) :
    Mem H1 ((33 / 64 * x - 33 / 512 * y) / s ^ 2) (33 / 64 * y / s ^ 2) := by
  have key := mem_of_incl (by decide +kernel : incl H1 H1 264 (-33) 0 264 1743039955072900
    488946225748132352 certO3 = true) h
  convert key using 1 <;> (simp only [s]; push_cast; ring)

/-- In the coordinates of `H1`, the maps `(x / 2 + ε * y, y / 2) / s ^ 2` with `|ε| ≤ 1 / 16`
send `H1` into itself: for `ε = ±1 / 16` these are the two maps above, scaled by `32 / 33`,
and `H1` is convex. These maps are the steps between the `δ` below `-5/2`. -/
theorem mem_H1_shear {x y ε : ℚ} (h : Mem H1 x y) (hε : |ε| ≤ 1 / 16) :
    Mem H1 ((1 / 2 * x + ε * y) / s ^ 2) (1 / 2 * y / s ^ 2) := by
  have kp := (mem_H1_shear_pos h).shrink H1_nonneg (t := 32 / 33) (by norm_num) (by norm_num)
  have kn := (mem_H1_shear_neg h).shrink H1_nonneg (t := 32 / 33) (by norm_num) (by norm_num)
  obtain ⟨hε₁, hε₂⟩ := abs_le.mp hε
  have key := kp.convex kn (t := 1 / 2 - 8 * ε) (by linarith) (by linarith)
  convert key using 1 <;> ring

/-! ### The regions -/

/-- The region of `(f, g)`, up to scaling, when `δ = i + 1/2`: the polygon `H0` for `i = -1`,
and an image of `H1` otherwise. -/
def W (i : ℤ) (x y : ℚ) : Prop :=
  if 0 ≤ i then
    if i ≤ 2 then Mem H1 (x * s ^ i.toNat) (y * (2 * s) ^ i.toNat)
    else Mem H1 (32 / 33 * (x * s ^ i.toNat)) (32 / 33 * (y * (2 * s) ^ i.toNat))
  else if i = -1 then Mem H0 x y
  else if i = -2 then Mem H1 ((x - 2 * y) * s ^ 3) (4 * x * s ^ 3)
  else Mem H1 (32 / 33 * ((x - 2 * y) * s ^ (1 - i).toNat))
    (32 / 33 * (x * s ^ (1 - i).toNat * 2 ^ (-i).toNat))

theorem W_natCast_of_le {n : ℕ} (hn : n ≤ 2) {x y : ℚ} :
    W n x y ↔ Mem H1 (x * s ^ n) (y * (2 * s) ^ n) := by
  have h₁ : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have h₂ : (n : ℤ) ≤ 2 := by exact_mod_cast hn
  simp only [W, h₁, h₂, ↓reduceIte, Int.toNat_natCast]

theorem W_natCast_of_lt {n : ℕ} (hn : 2 < n) {x y : ℚ} :
    W n x y ↔ Mem H1 (32 / 33 * (x * s ^ n)) (32 / 33 * (y * (2 * s) ^ n)) := by
  have h₁ : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have h₂ : ¬(n : ℤ) ≤ 2 := by omega
  simp only [W, h₁, h₂, ↓reduceIte, Int.toNat_natCast]

theorem W_neg_one {x y : ℚ} : W (-1) x y ↔ Mem H0 x y := by
  simp [W]

theorem W_neg_two {x y : ℚ} : W (-2) x y ↔ Mem H1 ((x - 2 * y) * s ^ 3) (4 * x * s ^ 3) := by
  simp [W]

theorem W_neg_of_le (k : ℕ) {x y : ℚ} :
    W (-((k : ℤ) + 3)) x y ↔
      Mem H1 (32 / 33 * ((x - 2 * y) * s ^ (k + 4)))
        (32 / 33 * (x * s ^ (k + 4) * 2 ^ (k + 3))) := by
  have h₁ : ¬(0 : ℤ) ≤ -((k : ℤ) + 3) := by omega
  have h₂ : ¬-((k : ℤ) + 3) = -1 := by omega
  have h₃ : ¬-((k : ℤ) + 3) = -2 := by omega
  have e₁ : (1 - -((k : ℤ) + 3)).toNat = k + 4 := by omega
  have e₂ : (- -((k : ℤ) + 3)).toNat = k + 3 := by omega
  simp only [W, h₁, h₂, h₃, ↓reduceIte, e₁, e₂]

/-! ### The regions are stable -/

theorem s_ne_zero : s ≠ 0 := s_pos.ne'

theorem abs_inv_two_pow_le (k : ℕ) : |(1 : ℚ) / 2 ^ (k + 5)| ≤ 1 / 16 := by
  have h : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by norm_num), pow_add]
  linarith

/-- **An even step keeps the regions.** -/
theorem W_even {i : ℤ} {x y : ℚ} (h : W i x y) : W (i + 1) (x / s) (y / (2 * s)) := by
  have hs := s_ne_zero
  rcases lt_or_ge i 0 with hi | hi
  · rcases (by omega : i = -1 ∨ i = -2 ∨ i = -3 ∨ i ≤ -4) with rfl | rfl | rfl | hi4
    · rw [W_neg_one] at h
      rw [show (-1 : ℤ) + 1 = ((0 : ℕ) : ℤ) by norm_num, W_natCast_of_le (by norm_num)]
      simpa using mem_H1_of_H0_even h
    · rw [W_neg_two] at h
      rw [show (-2 : ℤ) + 1 = -1 by norm_num, W_neg_one]
      convert mem_H0_of_H1_even h using 1 <;>
        first | (field_simp; ring) | field_simp
    · rw [show (-3 : ℤ) = -(((0 : ℕ) : ℤ) + 3) by norm_num, W_neg_of_le] at h
      rw [show (-3 : ℤ) + 1 = -2 by norm_num, W_neg_two]
      convert mem_H1_shear_pos h using 1 <;> (field_simp; ring)
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = -(((k + 1 : ℕ) : ℤ) + 3) := ⟨(-i - 4).toNat, by omega⟩
      rw [W_neg_of_le] at h
      rw [show -(((k + 1 : ℕ) : ℤ) + 3) + 1 = -((k : ℤ) + 3) by push_cast; ring, W_neg_of_le]
      convert mem_H1_shear h (abs_inv_two_pow_le k) using 1 <;> (field_simp; ring)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl]
    rcases (by omega : n ≤ 1 ∨ n = 2 ∨ 3 ≤ n) with hn | rfl | hn
    · rw [W_natCast_of_le (by omega)] at h ⊢
      convert h using 1 <;> (field_simp; ring)
    · rw [W_natCast_of_le (by norm_num)] at h
      rw [W_natCast_of_lt (by norm_num)]
      convert h.shrink H1_nonneg (t := 32 / 33) (by norm_num) (by norm_num) using 1 <;>
        first | (field_simp; ring) | field_simp
    · rw [W_natCast_of_lt (by omega)] at h ⊢
      convert h using 1 <;> (field_simp; ring)

/-- **An odd step without a swap keeps the regions.** -/
theorem W_odd_neg {i : ℤ} {x y : ℚ} (hi : i < 0) (h : W i x y) :
    W (i + 1) (x / s) ((y + x) / (2 * s)) := by
  have hs := s_ne_zero
  rcases (by omega : i = -1 ∨ i = -2 ∨ i = -3 ∨ i ≤ -4) with rfl | rfl | rfl | hi4
  · rw [W_neg_one] at h
    rw [show (-1 : ℤ) + 1 = ((0 : ℕ) : ℤ) by norm_num, W_natCast_of_le (by norm_num)]
    simpa using mem_H1_of_H0_odd h
  · rw [W_neg_two] at h
    rw [show (-2 : ℤ) + 1 = -1 by norm_num, W_neg_one]
    convert mem_H0_of_H1_odd h using 1 <;>
      first | (field_simp; ring) | field_simp
  · rw [show (-3 : ℤ) = -(((0 : ℕ) : ℤ) + 3) by norm_num, W_neg_of_le] at h
    rw [show (-3 : ℤ) + 1 = -2 by norm_num, W_neg_two]
    convert mem_H1_shear_neg h using 1 <;> (field_simp; ring)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = -(((k + 1 : ℕ) : ℤ) + 3) := ⟨(-i - 4).toNat, by omega⟩
    rw [W_neg_of_le] at h
    rw [show -(((k + 1 : ℕ) : ℤ) + 3) + 1 = -((k : ℤ) + 3) by push_cast; ring, W_neg_of_le]
    have hε : |(-(1 / 2 ^ (k + 5)) : ℚ)| ≤ 1 / 16 := by
      rw [abs_neg]
      exact abs_inv_two_pow_le k
    convert mem_H1_shear h hε using 1 <;> (field_simp; ring)

/-- **A swap keeps the regions.** -/
theorem W_odd_nonneg {i : ℤ} {x y : ℚ} (hi : 0 ≤ i) (h : W i x y) :
    W (-i) (y / s) ((y - x) / (2 * s)) := by
  have hs := s_ne_zero
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn
  · rw [W_natCast_of_le (by norm_num)] at h
    rw [show -((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) by norm_num, W_natCast_of_le (by norm_num)]
    simp only [pow_zero, mul_one] at h ⊢
    exact mem_H1_swap h
  · rw [W_natCast_of_le (by norm_num)] at h
    rw [show -((1 : ℕ) : ℤ) = -1 by norm_num, W_neg_one]
    convert mem_H0_swap h using 1 <;>
      first | (field_simp; ring) | field_simp
  · rw [W_natCast_of_le (by norm_num)] at h
    rw [show -((2 : ℕ) : ℤ) = -2 by norm_num, W_neg_two]
    convert h using 1 <;> (field_simp; ring)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [W_natCast_of_lt (by omega)] at h
    rw [show -((k + 3 : ℕ) : ℤ) = -((k : ℤ) + 3) by push_cast; rfl, W_neg_of_le]
    convert h using 1 <;> (field_simp; ring)

/-- **A division step, followed by a division by `s`, keeps the regions.** -/
theorem W_hdivstep {t : ℤ × ℤ × ℤ} (ht : t.2.1 % 2 = 1) {c : ℚ}
    (h : W t.1 (t.2.1 / c) (t.2.2 / c)) :
    W (hdivstep t).1 ((hdivstep t).2.1 / (c * s)) ((hdivstep t).2.2 / (c * s)) := by
  obtain ⟨i, f, g⟩ := t
  simp only at ht h ⊢
  rcases Int.emod_two_eq_zero_or_one g with hg | hg
  · rw [hdivstep_noswap (Or.inr hg), hg]
    simp only [zero_mul, add_zero]
    rw [Int.cast_div (Int.dvd_of_emod_eq_zero hg) (by norm_num)]
    convert W_even h using 1 <;> (push_cast; ring)
  · by_cases hi : 0 ≤ i
    · rw [hdivstep_swap hi hg]
      simp only
      rw [Int.cast_div (by omega) (by norm_num)]
      convert W_odd_nonneg hi h using 1 <;> (push_cast; ring)
    · rw [hdivstep_noswap (Or.inl (by omega)), hg, one_mul]
      simp only
      rw [Int.cast_div (by omega) (by norm_num)]
      convert W_odd_neg (by omega) h using 1 <;> (push_cast; ring)

/-- **The regions are stable.** If `(f, g) / u` starts in `H1`, then after `n` division steps
from `δ = 1/2`, `(f, g) / (u * s ^ n)` is in the region of the current `δ`. -/
theorem W_iterate {f g : ℤ} (hf : f % 2 = 1) {u : ℚ} (h : Mem H1 (f / u) (g / u)) (n : ℕ) :
    W (hdivstep^[n] (0, f, g)).1 ((hdivstep^[n] (0, f, g)).2.1 / (u * s ^ n))
      ((hdivstep^[n] (0, f, g)).2.2 / (u * s ^ n)) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero, id, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl,
      W_natCast_of_le (by norm_num)]
    simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    exact W_hdivstep (iterate_hdivstep_odd hf n) ih

/-! ### Points of the integer lattice -/

theorem lattice_zero_points {X Y : ℤ} (hX : X ∈ ([-1, 0, 1] : List ℤ))
    (hY : Y ∈ ([-1, 1] : List ℤ)) : ¬Mem H1 (X * 2048 / 3047) (Y * 2048 / 3047) := by
  have key := not_mem_of_outsideGrid
    (by decide +kernel : outsideGrid H1 [-1, 0, 1] [-1, 1] 2048 2048 3047 = true) hX hY
  push_cast at key
  exact key

theorem lattice_one_points {X Y : ℤ} (hX : X ∈ ([-2, -1, 0, 1, 2] : List ℤ))
    (hY : Y ∈ ([-1, 1] : List ℤ)) :
    ¬Mem H1 (X * 1955784902992529408 / 5311042743107126300)
      (Y * 3911569805985058816 / 5311042743107126300) := by
  have key := not_mem_of_outsideGrid (by decide +kernel : outsideGrid H1 [-2, -1, 0, 1, 2]
    [-1, 1] 1955784902992529408 3911569805985058816 5311042743107126300 = true) hX hY
  push_cast at key
  exact key

/-- **A region that contains a lattice point with `g ≠ 0` is not small.** For `δ = n + 1/2`
with `0 ≤ n`: if `(X, Y) / c` is in the region, with `X` and `Y` integers and `Y ≠ 0`, then
`3047 / 2048 < c * s ^ n`. -/
theorem lattice {n : ℕ} {X Y : ℤ} (hY : Y ≠ 0) {c : ℚ} (hc : 0 < c)
    (h : W n (X / c) (Y / c)) : 3047 / 2048 < c * s ^ n := by
  have hs := s_pos
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · rw [W_natCast_of_le (by norm_num)] at h
    simp only [pow_zero, mul_one] at h ⊢
    by_contra hle
    rw [not_lt] at hle
    have h' := h.shrink H1_nonneg (t := c * (2048 / 3047)) (by positivity) (by linarith)
    rw [show c * (2048 / 3047) * (X / c) = X * 2048 / 3047 by field_simp,
      show c * (2048 / 3047) * (Y / c) = Y * 2048 / 3047 by field_simp] at h'
    obtain ⟨b₁, b₂, b₃, b₄⟩ := mem_Box h'
    have hX₁ : X < 2 := by exact_mod_cast (by linarith : (X : ℚ) < 2)
    have hX₂ : -2 < X := by exact_mod_cast (by linarith : (-2 : ℚ) < X)
    have hY₁ : Y < 2 := by exact_mod_cast (by linarith : (Y : ℚ) < 2)
    have hY₂ : -2 < Y := by exact_mod_cast (by linarith : (-2 : ℚ) < Y)
    exact lattice_zero_points (by simp; omega) (by simp; omega) h'
  · rw [W_natCast_of_le (by norm_num)] at h
    simp only [pow_one] at h ⊢
    by_contra hle
    rw [not_lt] at hle
    have hcs : 0 < c * s := mul_pos hc hs
    have h' := h.shrink H1_nonneg (t := c * s * (2048 / 3047)) (by positivity) (by linarith)
    rw [show c * s * (2048 / 3047) * (X / c * s) =
        X * 1955784902992529408 / 5311042743107126300 by
          simp only [s]; field_simp; ring,
      show c * s * (2048 / 3047) * (Y / c * (2 * s)) =
        Y * 3911569805985058816 / 5311042743107126300 by
          simp only [s]; field_simp; ring] at h'
    obtain ⟨b₁, b₂, b₃, b₄⟩ := mem_Box h'
    have hX₁ : X < 3 := by exact_mod_cast (by linarith : (X : ℚ) < 3)
    have hX₂ : -3 < X := by exact_mod_cast (by linarith : (-3 : ℚ) < X)
    have hY₁ : Y < 2 := by exact_mod_cast (by linarith : (Y : ℚ) < 2)
    have hY₂ : -2 < Y := by exact_mod_cast (by linarith : (-2 : ℚ) < Y)
    exact lattice_one_points (by simp; omega) (by simp; omega) h'
  · have p : Mem H1 (32 / 33 * (X / c * s ^ n)) (32 / 33 * (Y / c * (2 * s) ^ n)) := by
      rcases Nat.lt_or_ge 2 n with h2 | h2
      · exact (W_natCast_of_lt h2).mp h
      · exact ((W_natCast_of_le h2).mp h).shrink H1_nonneg (by norm_num) (by norm_num)
    obtain ⟨-, -, b₃, b₄⟩ := mem_Box p
    have hY1 : (1 : ℚ) ≤ |(Y : ℚ)| := by exact_mod_cast Int.one_le_abs hY
    have h2s : (0 : ℚ) < (2 * s) ^ n := by positivity
    have hq : 0 < 32 / 33 * (2 * s) ^ n / c := by positivity
    rw [show 32 / 33 * (Y / c * (2 * s) ^ n) = Y * (32 / 33 * (2 * s) ^ n / c) by ring]
      at b₃ b₄
    have habs : |(Y : ℚ) * (32 / 33 * (2 * s) ^ n / c)| ≤ 379 / 512 := abs_le.mpr ⟨b₃, b₄⟩
    rw [abs_mul, abs_of_pos hq] at habs
    have hq' := (div_le_iff₀ hc).mp ((le_mul_of_one_le_left hq.le hY1).trans habs)
    have hpow : (2 * s ^ 2) ^ 2 ≤ (2 * s ^ 2) ^ n := pow_le_pow_right₀ (by norm_num [s]) hn
    have hmul : (2 * s) ^ n * s ^ n = (2 * s ^ 2) ^ n := by
      rw [← mul_pow]
      ring
    have hsn : 0 < s ^ n := pow_pos hs n
    calc (3047 / 2048 : ℚ) < 512 / 379 * (32 / 33) * (2 * s ^ 2) ^ 2 := by norm_num [s]
      _ ≤ 512 / 379 * (32 / 33) * (2 * s ^ 2) ^ n :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = 512 / 379 * (32 / 33 * (2 * s) ^ n) * s ^ n := by rw [← hmul]; ring
      _ ≤ c * s ^ n := mul_le_mul_of_nonneg_right (by linarith) hsn.le

/-! ### The number of steps -/

/-- The number of steps after which a state with `δ = i + 1/2` is at `0 ≤ δ - 1/2` again, or
was there: `-i - 1` for `i < 0`, and `i` otherwise. -/
def slack (i : ℤ) : ℕ := if i < 0 then (-i - 1).toNat else i.toNat

/-- **While `g ≠ 0`, the regions are not small.** -/
theorem lt_mul_s_pow {f g : ℤ} (hf : f % 2 = 1) {u : ℚ} (hu : 0 < u)
    (h : Mem H1 (f / u) (g / u)) (n : ℕ) (hn : (hdivstep^[n] (0, f, g)).2.2 ≠ 0) :
    3047 / 2048 < u * s ^ (n + slack (hdivstep^[n] (0, f, g)).1) := by
  induction n with
  | zero =>
    have key := lattice (n := 0) hn (c := u * s ^ 0) (by simpa using hu)
      (by simpa using W_iterate hf h 0)
    simpa [slack] using key
  | succ n ih =>
    have hW := W_iterate hf h (n + 1)
    rw [Function.iterate_succ_apply'] at hn hW ⊢
    have ih' := ih fun h0 => hn (hdivstep_snd_eq_zero h0)
    generalize hdivstep^[n] (0, f, g) = t at *
    obtain ⟨i, F, G⟩ := t
    by_cases hi' : 0 ≤ (hdivstep (i, F, G)).1
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hi'
      rw [hk] at hW
      have key := lattice hn (mul_pos hu (pow_pos s_pos _)) hW
      rw [mul_assoc, ← pow_add] at key
      rw [show slack (hdivstep (i, F, G)).1 = k by rw [hk]; simp [slack]]
      exact key
    · have e : n + 1 + slack (hdivstep (i, F, G)).1 = n + slack i := by
        by_cases hsw : 0 ≤ i ∧ G % 2 = 1
        · rw [hdivstep_swap hsw.1 hsw.2] at hi' ⊢
          simp only [slack] at hi' ⊢
          split_ifs <;> omega
        · rw [hdivstep_noswap (by omega)] at hi' ⊢
          simp only [slack] at hi' ⊢
          split_ifs <;> omega
      rw [e]
      exact ih'

/-- `2 ^ b * s ^ n ≤ 8388391 / 8388608` for `9437 * b + 1 ≤ 4096 * n`: the ratio `9437 / 4096`
is just above `-1 / log₂ s`. -/
theorem two_pow_mul_s_pow_le {b n : ℕ} (h : 9437 * b + 1 ≤ 4096 * n) :
    (2 : ℚ) ^ b * s ^ n ≤ 8388391 / 8388608 := by
  have hs := s_pos
  have h₁ : (2 : ℚ) ^ 4096 * s ^ 9437 ≤ 1 := by
    have key : 2 ^ 4096 * 30902639 ^ 9437 ≤ 41749730 ^ 9437 := by decide +kernel
    have key' := (Nat.cast_le (α := ℚ)).mpr key
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at key'
    rw [s, div_pow, ← mul_div_assoc, div_le_one (by positivity)]
    exact key'
  have h₂ : s ≤ (8388391 / 8388608 : ℚ) ^ 4096 := by
    have key : 30902639 * 8388608 ^ 4096 ≤ 8388391 ^ 4096 * 41749730 := by decide +kernel
    have key' := (Nat.cast_le (α := ℚ)).mpr key
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at key'
    rw [s, div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
    exact key'
  have h₃ : ((2 : ℚ) ^ b * s ^ n) ^ 4096 ≤ (8388391 / 8388608 : ℚ) ^ 4096 :=
    calc ((2 : ℚ) ^ b * s ^ n) ^ 4096 = 2 ^ (4096 * b) * s ^ (4096 * n) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b, mul_comm n]
      _ ≤ 2 ^ (4096 * b) * s ^ (9437 * b + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le s_le_one h) (by positivity)
      _ = (2 ^ 4096 * s ^ 9437) ^ b * s := by
          rw [pow_succ, ← mul_assoc, mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ 1 ^ b * s :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg hs.le _)) h₁ b) hs.le
      _ = s := by rw [one_pow, one_mul]
      _ ≤ _ := h₂
  exact (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) (pow_nonneg hs.le _))
    (by norm_num) (by norm_num)).mp h₃

end Hull

open Hull in
/-- **Theorem 1** of Bernstein, Chen, Harrison, Huang, Maxwell, Wang, Wuille and Yang: for `f`
odd and `0 ≤ g ≤ f ≤ 2 ^ b`, the division steps from `δ = 1/2` bring `g` to `0` in `n` steps
as soon as `9437 * b + 1 ≤ 4096 * n`. -/
theorem iterate_hdivstep_bound {f g : ℤ} (hf : f % 2 = 1) (hg : 0 ≤ g) (hgf : g ≤ f) {b : ℕ}
    (hfb : f ≤ 2 ^ b) {n : ℕ} (hn : 9437 * b + 1 ≤ 4096 * n) :
    (hdivstep^[n] (0, f, g)).2.2 = 0 := by
  by_contra hne
  have hp : (0 : ℚ) < 2 ^ b := by positivity
  have hu : (0 : ℚ) < 2 ^ b * (4096 / 2753) := by positivity
  have h1 : (0 : ℚ) ≤ g := by exact_mod_cast hg
  have h2 : (g : ℚ) ≤ f := by exact_mod_cast hgf
  have h3 : (f : ℚ) ≤ 2 ^ b := by exact_mod_cast hfb
  have hT : Mem T0 ((f : ℚ) / 2 ^ b) ((g : ℚ) / 2 ^ b) := by
    intro p hp'
    simp only [T0, List.mem_cons, List.not_mem_nil, or_false] at hp'
    have e₁ := div_nonneg h1 hp.le
    have e₂ := (div_le_one hp).mpr h3
    have e₃ := div_le_div_of_nonneg_right h2 hp.le
    rcases hp' with rfl | rfl | rfl <;> push_cast <;> linarith
  have h0 : Mem H1 ((f : ℚ) / (2 ^ b * (4096 / 2753))) ((g : ℚ) / (2 ^ b * (4096 / 2753))) := by
    convert mem_H1_of_T0 hT using 1 <;> (field_simp)
  have key := lt_mul_s_pow hf hu h0 n hne
  have h₁ : (2 : ℚ) ^ b * (4096 / 2753) * s ^ (n + slack (hdivstep^[n] (0, f, g)).1) ≤
      2 ^ b * (4096 / 2753) * s ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one s_pos.le s_le_one (Nat.le_add_right _ _))
      hu.le
  have h₂ := two_pow_mul_s_pow_le hn
  have e : (2 : ℚ) ^ b * (4096 / 2753) * s ^ n = 2 ^ b * s ^ n * (4096 / 2753) := by ring
  linarith

/-- The number of division steps from `δ = 1/2` for inputs of `b` bits:
`⌈(9437 * b + 1) / 4096⌉`, which is 588 for 255 bits and 590 for 256 bits. -/
def hiterations (b : ℕ) : ℕ := (9437 * b + 4096) / 4096

/-- For `f` odd and `0 ≤ g ≤ f ≤ 2 ^ b`, after `hiterations b` division steps from `δ = 1/2`,
or more, `g` is `0`. -/
theorem iterate_hdivstep_hiterations {f g : ℤ} (hf : f % 2 = 1) (hg : 0 ≤ g) (hgf : g ≤ f)
    {b : ℕ} (hfb : f ≤ 2 ^ b) {n : ℕ} (hn : hiterations b ≤ n) :
    (hdivstep^[n] (0, f, g)).2.2 = 0 :=
  iterate_hdivstep_bound hf hg hgf hfb (by unfold hiterations at hn; omega)

end Safegcd
