module
public import Proofs.Helpers.Safegcd.Limbs
public import Mathlib.Algebra.Order.Ring.Abs

/-! # Signed linear combinations of multi-limb integers

A signed integer is represented here by `n` unsigned low limbs `r` and one signed top word
`c`, with value `r + 2 ^ (w * n) * c`. This is what a word-by-word loop with a signed carry
produces, and it is enough to apply a matrix with small signed entries to two multi-limb
operands, as the rounds of division steps do.

The operands `f` and `g` of the division steps are themselves signed: they are kept in two's
complement, `Limbs.toInt`. A row of the transition matrix is applied to them by
`Limbs.applyRow`: the low limbs of the operands are multiplied as unsigned words, their top
limbs as signed words, and the result is divided by a power of two, exactly. -/

@[expose] public section

namespace Safegcd

namespace Word

variable {w : ℕ}

/-- `a * f + b * g + c` with `a`, `b` unsigned and `f`, `g`, `c` signed: the low word, and the
high word as a signed carry. -/
def smulAdd2 (a b f g c : Word w) : Word w × Word w :=
  let z := a.toNat * f.toInt + b.toNat * g.toInt + c.toInt
  (BitVec.ofInt w z, BitVec.ofInt w (z / 2 ^ w))

theorem smulAdd2_spec (a b f g c : Word w)
    (h : InSRange w ((a.toNat * f.toInt + b.toNat * g.toInt + c.toInt) / 2 ^ w)) :
    ((smulAdd2 a b f g c).1.toNat : ℤ) + 2 ^ w * (smulAdd2 a b f g c).2.toInt =
        a.toNat * f.toInt + b.toNat * g.toInt + c.toInt ∧
      (smulAdd2 a b f g c).2.toInt =
        (a.toNat * f.toInt + b.toNat * g.toInt + c.toInt) / 2 ^ w := by
  have hP : (0 : ℤ) < 2 ^ w := by positivity
  simp only [smulAdd2]
  rw [toInt_ofInt_of_inSRange h, BitVec.toNat_ofInt]
  refine ⟨?_, rfl⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  push_cast
  exact Int.emod_add_mul_ediv _ _

end Word

namespace Limbs

variable {w n : ℕ}

/-- `a * f + b * g` for unsigned multi-limb `a`, `b` and signed words `f`, `g`: the `n` low
limbs and a signed carry word. -/
def linComb : {n : ℕ} → Limbs w n → Limbs w n → Word w → Word w → Limbs w n × Word w
  | 0, _, _, _, _ => (#v[], 0)
  | _ + 1, a, b, f, g =>
    let r := linComb a.pop b.pop f g
    let s := Word.smulAdd2 a.back b.back f g r.2
    (r.1.push s.1, s.2)

/-- For `|f| + |g| ≤ S ≤ 2 ^ (w - 2)`, the value of `linComb` is `a * f + b * g` and its
carry is at most `S` in absolute value. -/
theorem linComb_spec (a b : Limbs w n) (f g : Word w) {S : ℤ}
    (hS : |f.toInt| + |g.toInt| ≤ S) (hw : 4 * S ≤ 2 ^ w) :
    (toNat (linComb a b f g).1 : ℤ) + 2 ^ (w * n) * (linComb a b f g).2.toInt =
        a.toNat * f.toInt + b.toNat * g.toInt ∧ |(linComb a b f g).2.toInt| ≤ S := by
  have hS0 : 0 ≤ S := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) hS
  induction n with
  | zero => simp [linComb, toNat_zero, hS0]
  | succ n ih =>
    obtain ⟨h₁, hc⟩ := ih a.pop b.pop
    have hP : (0 : ℤ) < 2 ^ w := by positivity
    have hA : (a.back.toNat : ℤ) ≤ 2 ^ w - 1 := by
      have : (a.back.toNat : ℤ) < 2 ^ w := by exact_mod_cast a.back.isLt
      linarith
    have hB : (b.back.toNat : ℤ) ≤ 2 ^ w - 1 := by
      have : (b.back.toNat : ℤ) < 2 ^ w := by exact_mod_cast b.back.isLt
      linarith
    have hAf : |(a.back.toNat : ℤ) * f.toInt| ≤ (2 ^ w - 1) * |f.toInt| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hA (abs_nonneg _)
    have hBg : |(b.back.toNat : ℤ) * g.toInt| ≤ (2 ^ w - 1) * |g.toInt| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hB (abs_nonneg _)
    have hSS : (2 ^ w - 1) * (|f.toInt| + |g.toInt|) ≤ (2 ^ w - 1) * S :=
      mul_le_mul_of_nonneg_left hS (by linarith)
    obtain ⟨hc1, hc2⟩ := abs_le.mp hc
    obtain ⟨hf1, hf2⟩ := abs_le.mp hAf
    obtain ⟨hg1, hg2⟩ := abs_le.mp hBg
    set z := (a.back.toNat : ℤ) * f.toInt + b.back.toNat * g.toInt +
      (linComb a.pop b.pop f g).2.toInt with hz
    have hz1 : -S * 2 ^ w ≤ z := by rw [hz]; nlinarith
    have hz2 : z ≤ S * 2 ^ w := by rw [hz]; nlinarith
    have hq1 : -S ≤ z / 2 ^ w := Int.le_ediv_of_mul_le hP hz1
    have hq2 : z / 2 ^ w ≤ S := Int.ediv_le_of_le_mul hP hz2
    obtain ⟨h₂, h₃⟩ := Word.smulAdd2_spec a.back b.back f g (linComb a.pop b.pop f g).2
      ⟨by rw [← hz]; linarith, by rw [← hz]; linarith⟩
    rw [← hz] at h₂ h₃
    simp only [linComb, toNat_push, Nat.add_one_sub_one]
    refine ⟨?_, by rw [h₃]; exact abs_le.mpr ⟨hq1, hq2⟩⟩
    rw [toNat_eq_pop_add a, toNat_eq_pop_add b, Nat.mul_succ, pow_add]
    push_cast
    linear_combination h₁ + 2 ^ (w * n) * h₂

end Limbs

namespace Word

variable {w : ℕ}

/-- `a * f + b * g + c` with all five words signed: the low word, and the high word as a
signed carry. This is the last step of a linear combination of operands in two's complement,
on their top limbs. -/
def ssmulAdd2 (a b f g c : Word w) : Word w × Word w :=
  let z := a.toInt * f.toInt + b.toInt * g.toInt + c.toInt
  (BitVec.ofInt w z, BitVec.ofInt w (z / 2 ^ w))

theorem ssmulAdd2_spec (a b f g c : Word w)
    (h : InSRange w ((a.toInt * f.toInt + b.toInt * g.toInt + c.toInt) / 2 ^ w)) :
    ((ssmulAdd2 a b f g c).1.toNat : ℤ) + 2 ^ w * (ssmulAdd2 a b f g c).2.toInt =
      a.toInt * f.toInt + b.toInt * g.toInt + c.toInt := by
  have hP : (0 : ℤ) < 2 ^ w := by positivity
  simp only [ssmulAdd2]
  rw [toInt_ofInt_of_inSRange h, BitVec.toNat_ofInt]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  push_cast
  exact Int.emod_add_mul_ediv _ _

end Word

namespace Limbs

variable {w n : ℕ}

/-! ### Two's complement -/

/-- The value of `a` as a signed integer, in two's complement. -/
def toInt (a : Limbs w n) : ℤ :=
  if 2 * a.toNat < 2 ^ (w * n) then (a.toNat : ℤ) else (a.toNat : ℤ) - 2 ^ (w * n)

theorem toInt_modEq (a : Limbs w n) : a.toInt ≡ a.toNat [ZMOD 2 ^ (w * n)] := by
  unfold toInt
  split_ifs
  · rfl
  · exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩

/-- The signed value is in the signed range of `w * n` bits. -/
theorem inSRange_toInt (a : Limbs w n) : Word.InSRange (w * n) a.toInt := by
  have h : (a.toNat : ℤ) < 2 ^ (w * n) := by exact_mod_cast toNat_lt a
  have h0 : (0 : ℤ) ≤ a.toNat := by positivity
  unfold toInt Word.InSRange
  split_ifs with h2
  · have h2' : (2 : ℤ) * a.toNat < 2 ^ (w * n) := by exact_mod_cast h2
    constructor <;> linarith
  · have h2' : (2 : ℤ) ^ (w * n) ≤ 2 * a.toNat := by exact_mod_cast not_lt.mp h2
    constructor <;> linarith

/-- The signed value is the only integer of the signed range that is congruent to the
unsigned value. -/
theorem toInt_eq_of_modEq {a : Limbs w n} {X : ℤ} (h : X ≡ a.toNat [ZMOD 2 ^ (w * n)])
    (hX : Word.InSRange (w * n) X) : a.toInt = X := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (h.trans (toInt_modEq a).symm)
  obtain ⟨h1, h2⟩ := inSRange_toInt a
  obtain ⟨h3, h4⟩ := hX
  have hM : (0 : ℤ) < 2 ^ (w * n) := by positivity
  generalize (2 : ℤ) ^ (w * n) = M at *
  have hk1 : k < 1 := by
    by_contra hc
    have : M * 1 ≤ M * k := mul_le_mul_of_nonneg_left (by omega) hM.le
    linarith
  have hk2 : -1 < k := by
    by_contra hc
    have : M * k ≤ M * (-1) := mul_le_mul_of_nonneg_left (by omega) hM.le
    linarith
  obtain rfl : k = 0 := by omega
  linarith

/-- A number below half the range is its own signed value. -/
theorem toInt_of_lt {a : Limbs w n} (h : 2 * a.toNat < 2 ^ (w * n)) : a.toInt = a.toNat := by
  simp only [toInt, h, ↓reduceIte]

/-- A number in two's complement is its low limbs, unsigned, and its top limb, signed. -/
theorem toInt_eq_pop_add (hw : 0 < w) (a : Limbs w (n + 1)) :
    a.toInt = toNat a.pop + 2 ^ (w * n) * a.back.toInt := by
  have hM : (0 : ℤ) < 2 ^ (w * n) := by positivity
  have hp0 : (0 : ℤ) ≤ toNat a.pop := by positivity
  have hpM : (toNat a.pop : ℤ) < 2 ^ (w * n) := by exact_mod_cast toNat_lt a.pop
  have hb1 := BitVec.le_two_mul_toInt (x := a.back)
  have hb2 := BitVec.two_mul_toInt_lt (x := a.back)
  have hH : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpow : (2 : ℤ) ^ (w * (n + 1)) = 2 ^ (w * n) * 2 ^ w := by rw [Nat.mul_succ, pow_add]
  rw [hH] at hb1 hb2
  have hlo : 2 ^ (w * n) * -2 ^ (w - 1) ≤ 2 ^ (w * n) * a.back.toInt :=
    mul_le_mul_of_nonneg_left (by linarith) hM.le
  have hhi : 2 ^ (w * n) * a.back.toInt ≤ 2 ^ (w * n) * (2 ^ (w - 1) - 1) :=
    mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt (by linarith)) hM.le
  refine toInt_eq_of_modEq ?_ ⟨?_, ?_⟩
  · rw [toNat_eq_pop_add a]
    push_cast
    refine Int.ModEq.add_left _ ?_
    rw [hpow]
    refine Int.ModEq.mul_left' ?_
    rw [BitVec.toInt_eq_toNat_cond]
    split_ifs
    · rfl
    · exact Int.modEq_iff_dvd.mpr ⟨1, by push_cast; ring⟩
  · rw [hpow, hH]
    linarith
  · rw [hpow, hH]
    linarith

/-- The sign is the top bit of the top limb. -/
theorem toInt_neg_iff (hw : 0 < w) (a : Limbs w (n + 1)) :
    a.toInt < 0 ↔ a.back.msb = true := by
  have hM : (0 : ℤ) < 2 ^ (w * n) := by positivity
  have hp0 : (0 : ℤ) ≤ toNat a.pop := by positivity
  have hpM : (toNat a.pop : ℤ) < 2 ^ (w * n) := by exact_mod_cast toNat_lt a.pop
  rw [toInt_eq_pop_add hw, BitVec.msb_eq_toInt, decide_eq_true_eq]
  constructor
  · intro h
    by_contra hc
    have := mul_nonneg hM.le (not_lt.mp hc)
    linarith
  · intro h
    have : 2 ^ (w * n) * a.back.toInt ≤ 2 ^ (w * n) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) hM.le
    linarith

/-! ### Signed linear combinations of operands in two's complement -/

/-- `a * f + b * g` for multi-limb `a`, `b` in two's complement and signed words `f`, `g`:
the low limbs and a signed carry word. The low limbs of the operands are unsigned, and their
top limbs are signed. -/
def linCombS (a b : Limbs w (n + 1)) (f g : Word w) : Limbs w (n + 1) × Word w :=
  let r := linComb a.pop b.pop f g
  let s := Word.ssmulAdd2 a.back b.back f g r.2
  (r.1.push s.1, s.2)

/-- For `|f| + |g| ≤ S ≤ 2 ^ (w - 2)`, the value of `linCombS` is `a * f + b * g`. -/
theorem linCombS_spec (hw : 0 < w) (a b : Limbs w (n + 1)) (f g : Word w) {S : ℤ}
    (hS : |f.toInt| + |g.toInt| ≤ S) (hwS : 4 * S ≤ 2 ^ w) :
    (toNat (linCombS a b f g).1 : ℤ) + 2 ^ (w * (n + 1)) * (linCombS a b f g).2.toInt =
      a.toInt * f.toInt + b.toInt * g.toInt := by
  have hP : (0 : ℤ) < 2 ^ w := by positivity
  have hS0 : 0 ≤ S := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) hS
  obtain ⟨h₁, hc⟩ := linComb_spec a.pop b.pop f g hS hwS
  simp only [Nat.add_one_sub_one] at h₁
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  have h2w : (2 : ℤ) ≤ 2 ^ w := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hw
  have h2S : 2 * S ≤ 2 ^ w * S := mul_le_mul_of_nonneg_right h2w hS0
  have hpS : 2 ^ w * (|f.toInt| + |g.toInt|) ≤ 2 ^ w * S := mul_le_mul_of_nonneg_left hS hP.le
  -- a signed top limb is below `2 ^ (w - 1)` in absolute value
  have hA : |2 * a.back.toInt| ≤ 2 ^ w :=
    abs_le.mpr ⟨BitVec.le_two_mul_toInt, BitVec.two_mul_toInt_lt.le⟩
  have hB : |2 * b.back.toInt| ≤ 2 ^ w :=
    abs_le.mpr ⟨BitVec.le_two_mul_toInt, BitVec.two_mul_toInt_lt.le⟩
  have hAf : |2 * a.back.toInt * f.toInt| ≤ 2 ^ w * |f.toInt| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hA (abs_nonneg _)
  have hBg : |2 * b.back.toInt * g.toInt| ≤ 2 ^ w * |g.toInt| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hB (abs_nonneg _)
  obtain ⟨hf1, hf2⟩ := abs_le.mp hAf
  obtain ⟨hg1, hg2⟩ := abs_le.mp hBg
  set z := a.back.toInt * f.toInt + b.back.toInt * g.toInt +
    (linComb a.pop b.pop f g).2.toInt with hz
  have hz1 : -S * 2 ^ w ≤ z := by rw [hz]; linarith
  have hz2 : z ≤ S * 2 ^ w := by rw [hz]; linarith
  have hq1 : -S ≤ z / 2 ^ w := Int.le_ediv_of_mul_le hP hz1
  have hq2 : z / 2 ^ w ≤ S := Int.ediv_le_of_le_mul hP hz2
  have h₂ := Word.ssmulAdd2_spec a.back b.back f g (linComb a.pop b.pop f g).2
    ⟨by rw [← hz]; linarith, by rw [← hz]; linarith⟩
  rw [← hz] at h₂
  simp only [linCombS, toNat_push]
  rw [toInt_eq_pop_add hw a, toInt_eq_pop_add hw b, Nat.mul_succ, pow_add]
  push_cast
  linear_combination h₁ + 2 ^ (w * n) * h₂

/-! ### Exact division by a power of two -/

/-- The exact quotient by `2 ^ k` of the signed number with low limbs `r` and signed top
word `c`, in two's complement on the limbs of `r`. -/
def shrS (r : Limbs w n) (c : Word w) (k : ℕ) : Limbs w n := (shr (r.push c) k).1.pop

/-- If `r + 2 ^ (w * n) * c = 2 ^ k * A` with `A` in the signed range of `w * n` bits, then
`shrS` returns `A`. -/
theorem toInt_shrS (r : Limbs w n) (c : Word w) {k : ℕ} (hk : k < w) {A : ℤ}
    (hV : (toNat r : ℤ) + 2 ^ (w * n) * c.toInt = 2 ^ k * A) (hA : Word.InSRange (w * n) A) :
    (shrS r c k).toInt = A := by
  have hkpos : (0 : ℤ) < 2 ^ k := by positivity
  refine toInt_eq_of_modEq ?_ hA
  obtain ⟨T, hT⟩ : ∃ T : ℤ, (c.toNat : ℤ) = c.toInt + 2 ^ k * T := by
    rcases Nat.lt_or_ge (2 * c.toNat) (2 ^ w) with h | h
    · exact ⟨0, by rw [Word.toInt_eq_toNat_of_lt h]; ring⟩
    · refine ⟨2 ^ (w - k), ?_⟩
      rw [Word.toInt_eq_toNat_sub_of_le h, ← pow_add, show k + (w - k) = w by omega]
      ring
  rw [shrS, toNat_pop, toNat_shr_fst _ hk, toNat_push]
  push_cast
  rw [hT, show (toNat r : ℤ) + 2 ^ (w * n) * (c.toInt + 2 ^ k * T) =
    2 ^ k * (A + 2 ^ (w * n) * T) by linear_combination hV,
    Int.mul_ediv_cancel_left _ hkpos.ne', Int.add_mul_emod_self_left]
  exact (Int.mod_modEq _ _).symm

/-- `(a * f + b * g) / 2 ^ k` for multi-limb `a`, `b` in two's complement and a row `(f, g)`
of a transition matrix, in two's complement. -/
def applyRow (a b : Limbs w (n + 1)) (f g : Word w) (k : ℕ) : Limbs w (n + 1) :=
  let r := linCombS a b f g
  shrS r.1 r.2 k

/-- For a row of absolute sum at most `2 ^ k` with `k + 2 ≤ w`, and operands bounded by `B`
below half the range, `applyRow` returns the exact quotient of `a * f + b * g` by `2 ^ k`. -/
theorem applyRow_spec {k : ℕ} (hk : k + 2 ≤ w) (a b : Limbs w (n + 1)) {f g : Word w}
    (hfg : |f.toInt| + |g.toInt| ≤ 2 ^ k) {A : ℤ}
    (hA : 2 ^ k * A = a.toInt * f.toInt + b.toInt * g.toInt) {B : ℤ} (ha : |a.toInt| ≤ B)
    (hb : |b.toInt| ≤ B) (hB : 2 * B < 2 ^ (w * (n + 1))) : (applyRow a b f g k).toInt = A := by
  have hK : (0 : ℤ) < 2 ^ k := by positivity
  have h4 : (4 : ℤ) * 2 ^ k ≤ 2 ^ w := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hk
    rw [pow_succ, pow_succ] at this
    linarith
  have hv := linCombS_spec (by omega) a b f g hfg h4
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) ha
  -- `|A| ≤ B`, since the row has absolute sum at most `2 ^ k`
  have hbound : 2 ^ k * |A| ≤ 2 ^ k * B := by
    calc 2 ^ k * |A| = |2 ^ k * A| := by rw [abs_mul, abs_of_pos hK]
      _ = |a.toInt * f.toInt + b.toInt * g.toInt| := by rw [hA]
      _ ≤ |a.toInt * f.toInt| + |b.toInt * g.toInt| := abs_add_le _ _
      _ = |a.toInt| * |f.toInt| + |b.toInt| * |g.toInt| := by rw [abs_mul, abs_mul]
      _ ≤ B * |f.toInt| + B * |g.toInt| :=
          add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
      _ = B * (|f.toInt| + |g.toInt|) := by ring
      _ ≤ B * 2 ^ k := mul_le_mul_of_nonneg_left hfg hB0
      _ = 2 ^ k * B := by ring
  obtain ⟨hA1, hA2⟩ := abs_le.mp (le_of_mul_le_mul_left hbound hK)
  exact toInt_shrS _ _ (by omega) (hv.trans hA.symm) ⟨by linarith, by linarith⟩

end Limbs

end Safegcd
