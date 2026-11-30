module
public import Proofs.Helpers.Safegcd.Divstep
public import Proofs.Helpers.Safegcd.Word

/-! # Division steps on words

The division steps of `safegcd.rs` run on single words. A step reads the sign of the counter
and the lowest bit of `g`, so the lowest words of `f` and `g` are enough: after `j` steps
they are still right modulo `2 ^ (w - j)`. This file has the step on words, for any bitwidth,
and proves that it follows the division steps on integers of
`Proofs/Helpers/Safegcd/Divstep.lean`, with their transition matrix.

Three things differ from the step on integers.

* The counter is `ζ = -i - 1`, where `i` is the counter of `hdivstep`: the step swaps when
  `ζ` is negative, and the new counter is the complement of `ζ` minus one after a swap,
  `ζ - 1` otherwise.
* `f` is always odd, and it is kept halved: the word `hf` stands for `(f - 1) / 2`. With `g`
  odd, `(g - f) / 2` is `g / 2 - hf` and `(g + f) / 2` is `g / 2 + hf + 1`, with `g / 2`
  rounded down.
* The two entries of a row of the transition matrix share one word, as
  `u + 2 ^ (K + 1) * v` modulo `2 ^ w` with `w = 2 * K + 2`. The packing is linear, so the
  operations of a step on packed rows act on their entries. A run of at most `K` steps keeps
  the entries in `(-2 ^ K, 2 ^ K]`, where the two halves can be told apart; a round is two
  runs, and its matrix is the product of their two matrices.

## Main definitions and results

* `pack`, `unpack`, `unpack_pack`: packed rows.
* `InnerW`, `InnerW.step`, `InnerW.step_eq`: the state and the step on words, and the step as
  selections.
* `Refines`, `refines_step`, `refines_iterate`: the steps on words follow `xstep`.
* `runW`, `MatW`, `innerW`, `innerW_spec`: the two runs of a round compute the counter and the
  transition matrix of `N₁ + N₂` division steps. -/

@[expose] public section

namespace Safegcd

/-! ### Packed rows -/

/-- A row `(f, g)` of the transition matrix in one word: `f + 2 ^ (K + 1) * g` modulo
`2 ^ w`. -/
def pack {w : ℕ} (K : ℕ) (f g : Word w) : Word w := f + g <<< (K + 1)

theorem pack_add {w : ℕ} (K : ℕ) (f g f' g' : Word w) :
    pack K f g + pack K f' g' = pack K (f + f') (g + g') := by
  simp only [pack, BitVec.shiftLeft_eq_mul_twoPow]
  ring

theorem pack_sub {w : ℕ} (K : ℕ) (f g f' g' : Word w) :
    pack K f g - pack K f' g' = pack K (f - f') (g - g') := by
  simp only [pack, BitVec.shiftLeft_eq_mul_twoPow]
  ring

/-! ### Unpacking -/

/-- The word `2 ^ K - 1`. Added to an entry in `(-2 ^ K, 2 ^ K]`, it gives a value in
`[0, 2 ^ (K + 1))`. -/
def bias (w K : ℕ) : Word w := BitVec.ofNat w (2 ^ K - 1)

/-- The two entries of a packed row: `2 ^ K - 1` is added to both halves, which makes them
nonnegative, the word is split, and `2 ^ K - 1` is subtracted from each half. -/
def unpack {w : ℕ} (K : ℕ) (fg : Word w) : Word w × Word w :=
  let t := fg + pack K (bias w K) (bias w K)
  ((t &&& BitVec.ofNat w (2 ^ (K + 1) - 1)) - bias w K, (t >>> (K + 1)) - bias w K)

/-- An entry in `(-2 ^ K, 2 ^ K]`, once `2 ^ K - 1` is added, fits in `K + 1` bits. -/
theorem toNat_add_bias_lt {w K : ℕ} (hw : K + 2 ≤ w) {x : Word w}
    (h : -2 ^ K < x.toInt ∧ x.toInt ≤ 2 ^ K) : (x + bias w K).toNat < 2 ^ (K + 1) := by
  have hx := x.isLt
  have hA : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have hW : 2 ^ (K + 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hcast : ((2 ^ K : ℕ) : ℤ) = 2 ^ K := by push_cast; rfl
  rw [pow_succ, pow_succ] at hW
  have hb : (bias w K).toNat = 2 ^ K - 1 := by
    rw [bias, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toInt_eq_toNat_cond, ← hcast] at h
  rw [BitVec.toNat_add, hb, pow_succ]
  generalize 2 ^ K = A at *
  generalize 2 ^ w = W at *
  rcases Nat.lt_or_ge (x.toNat + (A - 1)) W with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    split_ifs at h <;> omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The low half of a packed row is its first entry, when it fits in `K + 1` bits. -/
theorem pack_and_mask {w K : ℕ} (hw : w = 2 * K + 2) {F : Word w} (G : Word w)
    (hF : F.toNat < 2 ^ (K + 1)) : pack K F G &&& BitVec.ofNat w (2 ^ (K + 1) - 1) = F := by
  have hH : 2 ^ (K + 1) ∣ 2 ^ w := pow_dvd_pow 2 (by omega)
  have hlt : 2 ^ (K + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 0 < 2 ^ (K + 1) := by positivity
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.and_two_pow_sub_one_eq_mod, pack, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ hH, Nat.add_mod, Nat.mod_mod_of_dvd _ hH,
    Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hF]

/-- The high half of a packed row is its second entry, when both fit in `K + 1` bits. -/
theorem pack_shiftRight {w K : ℕ} (hw : w = 2 * K + 2) {F G : Word w}
    (hF : F.toNat < 2 ^ (K + 1)) (hG : G.toNat < 2 ^ (K + 1)) : pack K F G >>> (K + 1) = G := by
  have hW : 2 ^ w = 2 ^ (K + 1) * 2 ^ (K + 1) := by rw [← pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (K + 1) := by positivity
  have hmul := Nat.mul_le_mul_right (2 ^ (K + 1)) (Nat.succ_le_of_lt hG)
  rw [Nat.succ_mul] at hmul
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pack, BitVec.toNat_add,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hW,
    Nat.mod_eq_of_lt (by omega : G.toNat * 2 ^ (K + 1) < 2 ^ (K + 1) * 2 ^ (K + 1)),
    Nat.mod_eq_of_lt (by omega), Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hF,
    Nat.zero_add]

/-- **Unpacking recovers the entries**, when they are in `(-2 ^ K, 2 ^ K]`, on words of
`2 * K + 2` bits. -/
theorem unpack_pack {w K : ℕ} (hw : w = 2 * K + 2) {f g : Word w}
    (hf : -2 ^ K < f.toInt ∧ f.toInt ≤ 2 ^ K) (hg : -2 ^ K < g.toInt ∧ g.toInt ≤ 2 ^ K) :
    unpack K (pack K f g) = (f, g) := by
  have hF := toNat_add_bias_lt (by omega : K + 2 ≤ w) hf
  have hG := toNat_add_bias_lt (by omega : K + 2 ≤ w) hg
  unfold unpack
  dsimp only
  rw [pack_add, pack_and_mask hw _ hF, pack_shiftRight hw hF hG, add_sub_cancel_right,
    add_sub_cancel_right]

/-! ### Words modulo a power of two -/

namespace Word

variable {w : ℕ}

theorem toNat_one (hw : 0 < w) : (1 : Word w).toNat = 1 := by
  change (BitVec.ofNat w 1).toNat = 1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]

theorem toInt_one (hw : 2 ≤ w) : (1 : Word w).toInt = 1 := by
  have h4 : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hn := toNat_one (w := w) (by omega)
  rw [Word.toInt_eq_toNat_of_lt (by rw [hn]; omega), hn]
  rfl

theorem toNat_add_modEq (a b : Word w) :
    ((a + b).toNat : ℤ) ≡ a.toNat + b.toNat [ZMOD 2 ^ w] := by
  rw [BitVec.toNat_add]
  push_cast
  exact Int.mod_modEq _ _

theorem toNat_neg_modEq (a : Word w) :
    ((-a).toNat : ℤ) ≡ -(a.toNat : ℤ) [ZMOD 2 ^ w] := by
  have h := a.isLt
  rw [BitVec.toNat_neg]
  push_cast [Nat.cast_sub h.le]
  exact (Int.mod_modEq _ _).trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)

/-- Halving, rounded down, turns a congruence modulo `2 ^ (t + 1)` into one modulo `2 ^ t`. -/
theorem half_modEq {t : ℕ} {X G : ℤ} (h : X ≡ G [ZMOD 2 ^ (t + 1)]) :
    X / 2 ≡ G / 2 [ZMOD 2 ^ t] := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  refine Int.modEq_iff_dvd.mpr ⟨k, ?_⟩
  rw [pow_succ, show (2 : ℤ) ^ t * 2 * k = 2 * (2 ^ t * k) by ring] at hk
  generalize (2 : ℤ) ^ t * k = T at hk ⊢
  omega

theorem shiftRight_one_modEq {t : ℕ} {x : Word w} {G : ℤ}
    (h : (x.toNat : ℤ) ≡ G [ZMOD 2 ^ (t + 1)]) :
    ((x >>> 1).toNat : ℤ) ≡ G / 2 [ZMOD 2 ^ t] := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]
  push_cast
  exact half_modEq h

/-- The mask of the sign: `0 - (a >>> (w - 1))` is all ones if the top bit of `a` is set, and
zero otherwise. -/
theorem zero_sub_ushiftRight (hw : 0 < w) (a : Word w) :
    0 - (a >>> (w - 1)) = mask w a.msb := by
  have hlt := a.isLt
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 0 < 2 ^ (w - 1) := by positivity
  have h1 := toNat_one hw
  have h : (a >>> (w - 1)).toNat = a.toNat / 2 ^ (w - 1) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [BitVec.msb_eq_decide]
  by_cases hm : 2 ^ (w - 1) ≤ a.toNat
  · have e : a >>> (w - 1) = 1 := BitVec.eq_of_toNat_eq (by
      rw [h, h1]
      exact Nat.div_eq_of_lt_le (by omega) (by omega))
    rw [e]
    simp [mask, hm, BitVec.neg_one_eq_allOnes]
  · have e : a >>> (w - 1) = 0 := BitVec.eq_of_toNat_eq (by
      rw [h]
      exact Nat.div_eq_of_lt (by omega))
    rw [e]
    simp [mask, hm]

end Word

/-! ### The step on words -/

/-- The state of a run of division steps on `w`-bit words: the counter `zeta`, the lowest
word of `f` halved, the lowest word of `g`, and the two packed rows of the transition
matrix. -/
structure InnerW (w : ℕ) where
  /-- The counter `ζ = -i - 1`. -/
  zeta : Word w
  /-- The lowest word of `(f - 1) / 2`. -/
  hf : Word w
  /-- The lowest word of `g`. -/
  g : Word w
  /-- The row of `f`, packed. -/
  uv : Word w
  /-- The row of `g`, packed. -/
  qr : Word w

/-- One division step on words, as `safegcd.rs` writes it: the two decisions are masks. -/
def InnerW.step {w : ℕ} (s : InnerW w) : InnerW w :=
  let pos := 0 - (s.zeta >>> (w - 1))
  let odd := 0 - (s.g &&& 1)
  let swap := pos &&& odd
  let hg := s.g >>> 1
  { zeta := (s.zeta ^^^ swap) - 1
    hf := s.hf ^^^ ((s.hf ^^^ hg) &&& swap)
    g := hg + (((s.hf ^^^ pos) + 1) &&& odd)
    uv := (s.uv ^^^ ((s.uv ^^^ s.qr) &&& swap)) <<< 1
    qr := s.qr + (((s.uv ^^^ pos) - pos) &&& odd) }

/-- The step, with the masks read as selections. -/
theorem InnerW.step_eq {w : ℕ} (hw : 0 < w) (s : InnerW w) :
    s.step =
      { zeta := (bif s.zeta.msb && decide (s.g.toNat % 2 = 1) then ~~~s.zeta else s.zeta) - 1
        hf := bif s.zeta.msb && decide (s.g.toNat % 2 = 1) then s.g >>> 1 else s.hf
        g := s.g >>> 1 + (bif decide (s.g.toNat % 2 = 1) then
          (bif s.zeta.msb then -s.hf else s.hf + 1) else 0)
        uv := (bif s.zeta.msb && decide (s.g.toNat % 2 = 1) then s.qr else s.uv) +
          (bif s.zeta.msb && decide (s.g.toNat % 2 = 1) then s.qr else s.uv)
        qr := s.qr + (bif decide (s.g.toNat % 2 = 1) then
          (bif s.zeta.msb then -s.uv else s.uv) else 0) } := by
  have hnot : ∀ x : Word w, ~~~x + 1#w = -x := fun x => (BitVec.neg_eq_not_add x).symm
  have hnot' : ∀ x : Word w, ~~~x - BitVec.allOnes w = -x := fun x => by
    rw [← BitVec.neg_one_eq_allOnes, BitVec.sub_eq_add_neg, neg_neg]
    exact hnot x
  unfold InnerW.step
  simp only [Word.zero_sub_ushiftRight hw, Word.zero_sub_and_one, Word.shiftLeft_one]
  cases s.zeta.msb <;> cases decide (s.g.toNat % 2 = 1) <;>
    simp [Word.mask, hnot, hnot', Word.xor_xor_cancel_left]

/-! ### The steps on words follow the steps on integers -/

theorem ofInt_sub {w : ℕ} (a b : ℤ) :
    BitVec.ofInt w (a - b) = BitVec.ofInt w a - BitVec.ofInt w b := by
  rw [sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

/-- The state on words after `j` steps of a round, against the state on integers: the counter
is `-i - 1`, the words `hf` and `g` are right modulo `2 ^ (w - 1 - j)` and `2 ^ (w - j)`, and
the packed rows hold the entries of the matrix, as words. -/
def Refines {w : ℕ} (K j : ℕ) (s : InnerW w) (p : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)) : Prop :=
  s.zeta.toInt = -p.1.1 - 1 ∧
    (s.hf.toNat : ℤ) ≡ (p.1.2.1 - 1) / 2 [ZMOD 2 ^ (w - 1 - j)] ∧
    (s.g.toNat : ℤ) ≡ p.1.2.2 [ZMOD 2 ^ (w - j)] ∧
    s.uv = pack K (BitVec.ofInt w p.2.1) (BitVec.ofInt w p.2.2.1) ∧
    s.qr = pack K (BitVec.ofInt w p.2.2.2.1) (BitVec.ofInt w p.2.2.2.2)

theorem refines_step {w K j : ℕ} (hw : 2 ≤ w) (hj : j < w) {s : InnerW w}
    {p : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)} (h : Refines K j s p) (hodd : p.1.2.1 % 2 = 1)
    (hi : 2 * (|p.1.1| + 2) ≤ 2 ^ w) : Refines K (j + 1) s.step (xstep p) := by
  obtain ⟨zw, hfw, gw, uvw, qrw⟩ := s
  obtain ⟨⟨i, f, g⟩, u, v, q, r⟩ := p
  obtain ⟨hz, hhf, hg, rfl, rfl⟩ := h
  dsimp only at hz hhf hg hodd hi
  obtain ⟨hi1, hi2⟩ := abs_le.mp (le_refl |i|)
  -- the sign of the counter and the parity of `g`
  have hmsb : zw.msb = decide (0 ≤ i) := by
    rw [BitVec.msb_eq_toInt, hz]
    exact decide_eq_decide.mpr (by omega)
  have hpar : (gw.toNat : ℤ) % 2 = g % 2 :=
    Int.ModEq.of_dvd (dvd_pow_self 2 (by omega)) hg
  have hdec : decide (gw.toNat % 2 = 1) = decide (g % 2 = 1) :=
    decide_eq_decide.mpr (by omega)
  -- the two updates of the counter
  have h1 : (1 : Word w).toInt = 1 := Word.toInt_one hw
  have hsub : (zw - 1).toInt = -(i + 1) - 1 := by
    rw [Word.toInt_sub_of_inSRange (by rw [hz, h1]; constructor <;> linarith), hz, h1]
    ring
  have hneg : (-zw).toInt = i + 1 := by
    rw [Word.toInt_neg_of_inSRange (by rw [hz]; constructor <;> linarith), hz]
    ring
  have hnot : (~~~zw - 1).toInt = -(-i) - 1 := by
    have h1' : (1#w).toInt = 1 := h1
    rw [BitVec.not_eq_neg_add]
    have e : (-zw - 1#w).toInt = i := by
      rw [Word.toInt_sub_of_inSRange (by rw [hneg, h1']; constructor <;> linarith), hneg, h1']
      ring
    rw [Word.toInt_sub_of_inSRange (by rw [e, h1]; constructor <;> linarith), e, h1]
    ring
  -- the congruences lose one bit
  have hwj : w - j = (w - 1 - j) + 1 := by omega
  have hhg : ((gw >>> 1).toNat : ℤ) ≡ g / 2 [ZMOD 2 ^ (w - 1 - j)] :=
    Word.shiftRight_one_modEq (hwj ▸ hg)
  have hdvd : (2 : ℤ) ^ (w - 1 - (j + 1)) ∣ 2 ^ (w - 1 - j) := pow_dvd_pow 2 (by omega)
  have hdvdw : (2 : ℤ) ^ (w - 1 - j) ∣ 2 ^ w := pow_dvd_pow 2 (by omega)
  have hwj' : w - (j + 1) = w - 1 - j := by omega
  by_cases hg1 : g % 2 = 1
  · by_cases hpos : 0 ≤ i
    · -- `0 ≤ i` and `g` is odd: swap
      have hstep : xstep ((i, f, g), (u, v, q, r)) =
          ((-i, g, (g - f) / 2), (2 * q, 2 * r, q - u, r - v)) := by
        simp [xstep, hdivstep, mstep, hpos, hg1]
      have hstepW : InnerW.step ⟨zw, hfw, gw, pack K (BitVec.ofInt w u) (BitVec.ofInt w v),
            pack K (BitVec.ofInt w q) (BitVec.ofInt w r)⟩ =
          ⟨~~~zw - 1, gw >>> 1, gw >>> 1 + -hfw,
            pack K (BitVec.ofInt w q) (BitVec.ofInt w r) +
              pack K (BitVec.ofInt w q) (BitVec.ofInt w r),
            pack K (BitVec.ofInt w q) (BitVec.ofInt w r) +
              -pack K (BitVec.ofInt w u) (BitVec.ofInt w v)⟩ := by
        rw [InnerW.step_eq (by omega)]
        dsimp only
        rw [hmsb, hdec, decide_eq_true hpos, decide_eq_true hg1]
        rfl
      rw [hstep, hstepW]
      refine ⟨hnot, ?_, ?_, ?_, ?_⟩
      · have e : (g - 1) / 2 = g / 2 := by omega
        dsimp only
        rw [e]
        exact Int.ModEq.of_dvd hdvd hhg
      · have e : (g - f) / 2 = g / 2 + -((f - 1) / 2) := by omega
        dsimp only
        rw [hwj', e]
        exact (Int.ModEq.of_dvd hdvdw (Word.toNat_add_modEq _ _)).trans
          (hhg.add ((Int.ModEq.of_dvd hdvdw (Word.toNat_neg_modEq hfw)).trans hhf.neg))
      · dsimp only
        rw [pack_add, two_mul, two_mul, BitVec.ofInt_add, BitVec.ofInt_add]
      · dsimp only
        rw [← BitVec.sub_eq_add_neg, pack_sub, ofInt_sub, ofInt_sub]
    · -- `i < 0` and `g` is odd: add
      have hstep : xstep ((i, f, g), (u, v, q, r)) =
          ((i + 1, f, (g + f) / 2), (2 * u, 2 * v, q + u, r + v)) := by
        simp [xstep, hdivstep, mstep, hpos, hg1]
      have hstepW : InnerW.step ⟨zw, hfw, gw, pack K (BitVec.ofInt w u) (BitVec.ofInt w v),
            pack K (BitVec.ofInt w q) (BitVec.ofInt w r)⟩ =
          ⟨zw - 1, hfw, gw >>> 1 + (hfw + 1),
            pack K (BitVec.ofInt w u) (BitVec.ofInt w v) +
              pack K (BitVec.ofInt w u) (BitVec.ofInt w v),
            pack K (BitVec.ofInt w q) (BitVec.ofInt w r) +
              pack K (BitVec.ofInt w u) (BitVec.ofInt w v)⟩ := by
        rw [InnerW.step_eq (by omega)]
        dsimp only
        rw [hmsb, hdec, decide_eq_false hpos, decide_eq_true hg1]
        rfl
      rw [hstep, hstepW]
      refine ⟨hsub, Int.ModEq.of_dvd hdvd hhf, ?_, ?_, ?_⟩
      · have e : (g + f) / 2 = g / 2 + ((f - 1) / 2 + 1) := by omega
        have h1n : ((1 : Word w).toNat : ℤ) = 1 := by
          rw [Word.toNat_one (by omega)]
          rfl
        dsimp only
        rw [hwj', e]
        refine (Int.ModEq.of_dvd hdvdw (Word.toNat_add_modEq _ _)).trans (hhg.add ?_)
        refine (Int.ModEq.of_dvd hdvdw (Word.toNat_add_modEq _ _)).trans ?_
        rw [h1n]
        exact hhf.add_right 1
      · dsimp only
        rw [pack_add, two_mul, two_mul, BitVec.ofInt_add, BitVec.ofInt_add]
      · dsimp only
        rw [pack_add, BitVec.ofInt_add, BitVec.ofInt_add]
  · -- `g` is even: halve
    have hg0 : g % 2 = 0 := by omega
    have hstep : xstep ((i, f, g), (u, v, q, r)) =
        ((i + 1, f, g / 2), (2 * u, 2 * v, q, r)) := by
      simp [xstep, hdivstep, mstep, hg0]
    have hstepW : InnerW.step ⟨zw, hfw, gw, pack K (BitVec.ofInt w u) (BitVec.ofInt w v),
          pack K (BitVec.ofInt w q) (BitVec.ofInt w r)⟩ =
        ⟨zw - 1, hfw, gw >>> 1 + 0,
          pack K (BitVec.ofInt w u) (BitVec.ofInt w v) +
            pack K (BitVec.ofInt w u) (BitVec.ofInt w v),
          pack K (BitVec.ofInt w q) (BitVec.ofInt w r) + 0⟩ := by
      rw [InnerW.step_eq (by omega)]
      dsimp only
      rw [hmsb, hdec, decide_eq_false hg1, Bool.and_false]
      rfl
    rw [hstep, hstepW]
    refine ⟨hsub, Int.ModEq.of_dvd hdvd hhf, ?_, ?_, ?_⟩
    · dsimp only
      rw [hwj', add_zero]
      exact hhg
    · dsimp only
      rw [pack_add, two_mul, two_mul, BitVec.ofInt_add, BitVec.ofInt_add]
    · dsimp only
      rw [add_zero]

theorem refines_iterate {w K j : ℕ} (hw : 2 ≤ w) {s : InnerW w}
    {p : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)} (h : Refines K j s p) (hodd : p.1.2.1 % 2 = 1)
    (n : ℕ) (hn : j + n ≤ w) (hi : 2 * (|p.1.1| + n + 1) ≤ 2 ^ w) :
    Refines K (j + n) (InnerW.step^[n] s) (xstep^[n] p) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    push_cast at hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← add_assoc]
    refine refines_step hw (by omega) (ih (by omega) (by linarith)) ?_ ?_
    · rw [xstep_iterate_fst]
      exact iterate_hdivstep_odd hodd n
    · rw [xstep_iterate_fst]
      have := abs_iterate_hdivstep_fst_le p.1 n
      linarith

/-! ### Runs and rounds -/

/-- A run of `N` steps on words, from the identity matrix. -/
def runW {w : ℕ} (K N : ℕ) (zeta hf g : Word w) : InnerW w :=
  InnerW.step^[N] ⟨zeta, hf, g, pack K 1 0, pack K 0 1⟩

/-- A run follows the division steps on integers from the identity matrix: after `j` earlier
steps of the round, the counter and the words `hf` and `g` are those of the state `t`. -/
theorem refines_runW {w K j N : ℕ} (hw : 2 ≤ w) {zeta hf g : Word w} {t : ℤ × ℤ × ℤ}
    (hz : zeta.toInt = -t.1 - 1) (hhf : (hf.toNat : ℤ) ≡ (t.2.1 - 1) / 2 [ZMOD 2 ^ (w - 1 - j)])
    (hg : (g.toNat : ℤ) ≡ t.2.2 [ZMOD 2 ^ (w - j)]) (hodd : t.2.1 % 2 = 1) (hN : j + N ≤ w)
    (hi : 2 * (|t.1| + N + 1) ≤ 2 ^ w) :
    Refines K (j + N) (runW K N zeta hf g) (xstep^[N] (t, (1, 0, 0, 1))) :=
  refines_iterate hw (s := ⟨zeta, hf, g, pack K 1 0, pack K 0 1⟩) (p := (t, (1, 0, 0, 1)))
    ⟨hz, hhf, hg, by simp, by simp⟩ hodd N hN hi

/-- The transition matrix of a round, four signed words, and the counter after the round. -/
structure MatW (w : ℕ) where
  /-- The counter after the round. -/
  zeta : Word w
  /-- The entry of `f` in the row of `f`. -/
  u : Word w
  /-- The entry of `g` in the row of `f`. -/
  v : Word w
  /-- The entry of `f` in the row of `g`. -/
  q : Word w
  /-- The entry of `g` in the row of `g`. -/
  r : Word w

/-- The division steps of a round on the lowest words `f` and `g`: a run of `N₁` steps, a run
of `N₂` steps, and the product of their two matrices. -/
def innerW {w : ℕ} (K N₁ N₂ : ℕ) (zeta f g : Word w) : MatW w :=
  let s₁ := runW K N₁ zeta (f >>> 1) g
  let s₂ := runW K N₂ s₁.zeta s₁.hf s₁.g
  let a₁ := unpack K s₁.uv
  let b₁ := unpack K s₁.qr
  let a₂ := unpack K s₂.uv
  let b₂ := unpack K s₂.qr
  { zeta := s₂.zeta
    u := a₂.1 * a₁.1 + a₂.2 * b₁.1
    v := a₂.1 * a₁.2 + a₂.2 * b₁.2
    q := b₂.1 * a₁.1 + b₂.2 * b₁.1
    r := b₂.1 * a₁.2 + b₂.2 * b₁.2 }

/-- Unpacking a row whose entries are in `(-2 ^ N, 2 ^ N]` with `N ≤ K`. -/
theorem unpack_ofInt {w K N : ℕ} (hw : w = 2 * K + 2) (hN : N ≤ K) {a b : ℤ}
    (ha : -2 ^ N < a ∧ a ≤ 2 ^ N) (hb : -2 ^ N < b ∧ b ≤ 2 ^ N) :
    unpack K (pack K (BitVec.ofInt w a) (BitVec.ofInt w b)) =
      (BitVec.ofInt w a, BitVec.ofInt w b) := by
  have hpow : (2 : ℤ) ^ N ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hN
  have hr : ∀ x : ℤ, -2 ^ N < x ∧ x ≤ 2 ^ N → (BitVec.ofInt w x).toInt = x := fun x hx =>
    Word.toInt_ofInt_of_inSRange
      (Word.inSRange_of_abs_le (by omega : K + 2 ≤ w) (abs_le.mpr ⟨by linarith, by linarith⟩))
  exact unpack_pack hw (by rw [hr a ha]; constructor <;> linarith)
    (by rw [hr b hb]; constructor <;> linarith)

/-- **The two runs of a round compute the counter and the transition matrix** of `N₁ + N₂`
division steps, from words `f` and `g` that are right modulo `2 ^ w`. -/
theorem innerW_spec {w K N₁ N₂ : ℕ} (hw : w = 2 * K + 2) (hN₁ : N₁ ≤ K) (hN₂ : N₂ ≤ K)
    (hN : N₁ + N₂ + 2 ≤ w) {zeta f g : Word w} {t : ℤ × ℤ × ℤ} (hz : zeta.toInt = -t.1 - 1)
    (hf : (f.toNat : ℤ) ≡ t.2.1 [ZMOD 2 ^ w]) (hg : (g.toNat : ℤ) ≡ t.2.2 [ZMOD 2 ^ w])
    (hodd : t.2.1 % 2 = 1) (hi : 2 * (|t.1| + (N₁ + N₂ : ℕ) + 1) ≤ 2 ^ w) :
    (innerW K N₁ N₂ zeta f g).zeta.toInt = -(hdivstep^[N₁ + N₂] t).1 - 1 ∧
      (innerW K N₁ N₂ zeta f g).u.toInt = (xstep^[N₁ + N₂] (t, (1, 0, 0, 1))).2.1 ∧
      (innerW K N₁ N₂ zeta f g).v.toInt = (xstep^[N₁ + N₂] (t, (1, 0, 0, 1))).2.2.1 ∧
      (innerW K N₁ N₂ zeta f g).q.toInt = (xstep^[N₁ + N₂] (t, (1, 0, 0, 1))).2.2.2.1 ∧
      (innerW K N₁ N₂ zeta f g).r.toInt = (xstep^[N₁ + N₂] (t, (1, 0, 0, 1))).2.2.2.2 := by
  have hw2 : 2 ≤ w := by omega
  push_cast at hi
  -- the first run
  have hhf : ((f >>> 1).toNat : ℤ) ≡ (t.2.1 - 1) / 2 [ZMOD 2 ^ (w - 1 - 0)] := by
    have e : (t.2.1 - 1) / 2 = t.2.1 / 2 := by omega
    rw [e]
    exact Word.shiftRight_one_modEq (by rw [show w - 1 - 0 + 1 = w by omega]; exact hf)
  have h₁ := refines_runW (K := K) (j := 0) (N := N₁) hw2 hz hhf hg hodd (by omega)
    (by linarith)
  rw [zero_add] at h₁
  obtain ⟨hz₁, hhf₁, hg₁, huv₁, hqr₁⟩ := h₁
  rw [xstep_iterate_fst] at hz₁ hhf₁ hg₁
  -- the second run
  have hodd₁ : (hdivstep^[N₁] t).2.1 % 2 = 1 := iterate_hdivstep_odd hodd N₁
  have hi₁ := abs_iterate_hdivstep_fst_le t N₁
  have h₂ := refines_runW (K := K) (j := N₁) (N := N₂) hw2 hz₁ hhf₁ hg₁ hodd₁ (by omega)
    (by linarith)
  obtain ⟨hz₂, -, -, huv₂, hqr₂⟩ := h₂
  rw [xstep_iterate_fst, ← Function.iterate_add_apply, add_comm N₂ N₁] at hz₂
  -- the two matrices are unpacked
  obtain ⟨-, -, b1, b2, b3, b4⟩ := matBound_iterate t N₁
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := matBound_iterate (hdivstep^[N₁] t) N₂
  obtain ⟨d1, d2, -, -, -, -⟩ := matBound_iterate t (N₁ + N₂)
  obtain ⟨a1, a2, -, -, -, -⟩ := matBound_iterate t N₁
  have hle : ∀ x y : ℤ, |x| + |y| ≤ 2 ^ N₁ → x ≤ 2 ^ N₁ ∧ y ≤ 2 ^ N₁ := fun x y h =>
    ⟨by linarith [le_abs_self x, abs_nonneg y], by linarith [le_abs_self y, abs_nonneg x]⟩
  have hle' : ∀ x y : ℤ, |x| + |y| ≤ 2 ^ N₂ → x ≤ 2 ^ N₂ ∧ y ≤ 2 ^ N₂ := fun x y h =>
    ⟨by linarith [le_abs_self x, abs_nonneg y], by linarith [le_abs_self y, abs_nonneg x]⟩
  have ea₁ := unpack_ofInt hw hN₁ ⟨b1, (hle _ _ a1).1⟩ ⟨b2, (hle _ _ a1).2⟩
  have eb₁ := unpack_ofInt hw hN₁ ⟨b3, (hle _ _ a2).1⟩ ⟨b4, (hle _ _ a2).2⟩
  have ea₂ := unpack_ofInt hw hN₂ ⟨c3, (hle' _ _ c1).1⟩ ⟨c4, (hle' _ _ c1).2⟩
  have eb₂ := unpack_ofInt hw hN₂ ⟨c5, (hle' _ _ c2).1⟩ ⟨c6, (hle' _ _ c2).2⟩
  rw [← huv₁] at ea₁
  rw [← hqr₁] at eb₁
  rw [← huv₂] at ea₂
  rw [← hqr₂] at eb₂
  -- the entries of the product are in the signed range
  have hr : ∀ x : ℤ, |x| ≤ 2 ^ (N₁ + N₂) → (BitVec.ofInt w x).toInt = x := fun x hx =>
    Word.toInt_ofInt_of_inSRange (Word.inSRange_of_abs_le hN hx)
  have hadd := xstep_iterate_add N₁ N₂ t
  have hu := abs_nonneg (xstep^[N₁ + N₂] (t, (1, 0, 0, 1))).2.1
  have hv := abs_nonneg (xstep^[N₁ + N₂] (t, (1, 0, 0, 1))).2.2.1
  have hq := abs_nonneg (xstep^[N₁ + N₂] (t, (1, 0, 0, 1))).2.2.2.1
  have hrr := abs_nonneg (xstep^[N₁ + N₂] (t, (1, 0, 0, 1))).2.2.2.2
  have eu : (innerW K N₁ N₂ zeta f g).u =
      BitVec.ofInt w (xstep^[N₁ + N₂] (t, (1, 0, 0, 1))).2.1 := by
    rw [hadd]
    simp only [innerW, ea₁, eb₁, ea₂, eb₂, mmul, BitVec.ofInt_add, BitVec.ofInt_mul]
  have ev : (innerW K N₁ N₂ zeta f g).v =
      BitVec.ofInt w (xstep^[N₁ + N₂] (t, (1, 0, 0, 1))).2.2.1 := by
    rw [hadd]
    simp only [innerW, ea₁, eb₁, ea₂, eb₂, mmul, BitVec.ofInt_add, BitVec.ofInt_mul]
  have eq : (innerW K N₁ N₂ zeta f g).q =
      BitVec.ofInt w (xstep^[N₁ + N₂] (t, (1, 0, 0, 1))).2.2.2.1 := by
    rw [hadd]
    simp only [innerW, ea₁, eb₁, ea₂, eb₂, mmul, BitVec.ofInt_add, BitVec.ofInt_mul]
  have er : (innerW K N₁ N₂ zeta f g).r =
      BitVec.ofInt w (xstep^[N₁ + N₂] (t, (1, 0, 0, 1))).2.2.2.2 := by
    rw [hadd]
    simp only [innerW, ea₁, eb₁, ea₂, eb₂, mmul, BitVec.ofInt_add, BitVec.ofInt_mul]
  rw [eu, ev, eq, er]
  exact ⟨hz₂, hr _ (by linarith), hr _ (by linarith), hr _ (by linarith), hr _ (by linarith)⟩

end Safegcd
