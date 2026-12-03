module
public import Proofs.Scalar.Heea.Math
public import Proofs.Scalar.Heea.I256.Arith
public import Proofs.Scalar.Heea.I256.Shift
public import Proofs.Scalar.Heea.I256.Bytes
public section

/-! # `curve25519_heea_vartime`

The loop implements `Math.step` on the values of its `I256`s (with the bit lengths cached in
`bl_r0`, `bl_r1`), so `Math.Inv` is its invariant; `Math.final` gives the result. -/

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519

namespace Curve25519Dalek.scalar.heea

open Math (bitLen Inv State)

/-- The loop invariant on the `I256` state: `Math.Inv` of the values, with the cached bit lengths
correct. -/
def LoopInv (v : ℤ) (s : I256 × I256 × I256 × I256 × U32 × U32) : Prop :=
  Inv v ⟨s.1.val, s.2.1.val, s.2.2.1.val, s.2.2.2.1.val⟩ ∧
    s.2.2.2.2.1.val = bitLen s.1.val ∧ s.2.2.2.2.2.val = bitLen s.2.1.val

theorem bitLen_val (x : I256) : bitLen x.val = Nat.size x.mag := by
  simp [bitLen]

/-- The loop: `(r1, t1)` with `|r1| < 2^127`, `0 < |t1| < 2^126`, `r1 ≡ t1·v (mod L)`. -/
theorem curve25519_heea_vartime_loop_spec (v : ℤ) (r0 r1 t0 t1 : I256) (bl0 bl1 : U32)
    (h : LoopInv v (r0, r1, t0, t1, bl0, bl1)) :
    curve25519_heea_vartime_loop r0 r1 t0 t1 bl0 bl1 ⦃ (rho : I256) (tau : I256) =>
      |rho.val| < 2 ^ 127 ∧ 0 < |tau.val| ∧ |tau.val| < 2 ^ 126 ∧
        rho.val ≡ tau.val * v [ZMOD L] ⦄ := by
  unfold curve25519_heea_vartime_loop
  apply loop.spec_decr_nat (measure := fun s => s.2.2.2.2.1.val + s.2.2.2.2.2.val)
    (inv := LoopInv v)
  · rintro ⟨r0, r1, t0, t1, bl0, bl1⟩ ⟨hinv, hb0, hb1⟩
    dsimp only at hinv hb0 hb1
    set S : State := ⟨r0.val, r1.val, t0.val, t1.val⟩ with hS
    dsimp only
    unfold curve25519_heea_vartime_loop.body
    split
    · rename_i hgt
      have hgt' : 128 ≤ bitLen S.r1 := by scalar_tac
      obtain ⟨hr0, hr1s, ht0, ht1s⟩ := Math.step_bounds v S hinv
      have hsv : (bl0.val - bl1.val) = bitLen S.r0 - bitLen S.r1 := by rw [hb0, hb1]
      simp only [hS, I256.abs_val] at hr0 hr1s ht0 ht1s
      have hr0' : r0.mag < 2 ^ 253 := by exact_mod_cast hr0
      have ht0' : t0.mag < 2 ^ 254 := by exact_mod_cast ht0
      have hr1' : r1.mag * 2 ^ (bitLen S.r0 - bitLen S.r1) < 2 ^ 253 := by exact_mod_cast hr1s
      have ht1' : t1.mag * 2 ^ (bitLen S.r0 - bitLen S.r1) < 2 ^ 254 := by exact_mod_cast ht1s
      have hB : bitLen S.r1 ≤ bitLen S.r0 := by unfold Math.Inv at hinv; exact hinv.2.2.2.1
      have hb0' : bl0.val = bitLen S.r0 := hb0
      have hb1' : bl1.val = bitLen S.r1 := hb1
      step as ⟨s, hs⟩
      have hs' : s.val = bitLen S.r0 - bitLen S.r1 := by rw [hs, ← hsv]
      step with I256.is_negative_spec as ⟨n0, hn0⟩
      step with I256.is_negative_spec as ⟨n1, hn1⟩
      have hsame : (n0 = n1) ↔ (S.r0 < 0 ↔ S.r1 < 0) := by
        rw [hn0, hn1, decide_eq_decide]
      have hr1s' : r1.mag * 2 ^ s.val < 2 ^ 256 := by
        rw [hs']; exact lt_of_lt_of_le hr1' (by norm_num)
      have ht1s' : t1.mag * 2 ^ s.val < 2 ^ 256 := by
        rw [hs']; exact lt_of_lt_of_le ht1' (by norm_num)
      -- the new remainder and cofactor are `Math.newR S` and `Math.newT S`
      have hpair : (if n0 = n1 then do
            let i ← I256.Insts.CoreOpsBitShlU32I256.shl r1 s
            let i1 ← r0.wrapping_sub i
            let i2 ← I256.Insts.CoreOpsBitShlU32I256.shl t1 s
            let i3 ← t0.wrapping_sub i2
            ok (i1, i3)
          else do
            let i ← I256.Insts.CoreOpsBitShlU32I256.shl r1 s
            let i1 ← r0.wrapping_add i
            let i2 ← I256.Insts.CoreOpsBitShlU32I256.shl t1 s
            let i3 ← t0.wrapping_add i2
            ok (i1, i3)) ⦃ (r : I256) (t : I256) =>
            r.val = Math.newR S ∧ t.val = Math.newT S ⦄ := by
        split
        · rename_i heq
          have hsame' := hsame.mp heq
          step with I256.shl_spec r1 s hr1s' as ⟨i, hi, him⟩
          step with I256.wrapping_sub_spec r0 i (by rw [him, hs']; omega) as ⟨i1, hi1⟩
          step with I256.shl_spec t1 s ht1s' as ⟨i2, hi2, hi2m⟩
          step with I256.wrapping_sub_spec t0 i2 (by rw [hi2m, hs']; omega) as ⟨i3, hi3⟩
          refine ⟨?_, ?_⟩
          · rw [hi1, hi, hs']; simp [Math.newR, hsame', S]
          · rw [hi3, hi2, hs']; simp [Math.newT, hsame', S]
        · rename_i hne
          have hsame' : ¬ (S.r0 < 0 ↔ S.r1 < 0) := fun h => hne (hsame.mpr h)
          step with I256.shl_spec r1 s hr1s' as ⟨i, hi, him⟩
          step with I256.wrapping_add_spec r0 i (by rw [him, hs']; omega) as ⟨i1, hi1⟩
          step with I256.shl_spec t1 s ht1s' as ⟨i2, hi2, hi2m⟩
          step with I256.wrapping_add_spec t0 i2 (by rw [hi2m, hs']; omega) as ⟨i3, hi3⟩
          refine ⟨?_, ?_⟩
          · rw [hi1, hi, hs']; simp [Math.newR, hsame', S]
          · rw [hi3, hi2, hs']; simp [Math.newT, hsame', S]
      step with hpair as ⟨r, t, hr, ht⟩
      step with bit_length_i256_spec as ⟨bl, hbl⟩
      have hblr : bl.val = bitLen (Math.newR S) := by rw [hbl, ← hr, bitLen_val]
      obtain ⟨hinv', hmeas⟩ := Math.step_inv v S hinv hgt'
      unfold Math.step at hinv' hmeas
      split
      · rename_i hlt
        have hlt' : bitLen S.r1 < bitLen (Math.newR S) := by scalar_tac
        simp only [hlt', ite_true] at hinv' hmeas
        simp only [WP.spec_ok]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · dsimp only; rw [hr, ht]; exact hinv'
        · dsimp only; rw [hr]; exact hblr
        · exact hb1
        · omega
      · rename_i hlt
        have hlt' : ¬ bitLen S.r1 < bitLen (Math.newR S) := by scalar_tac
        simp only [hlt', ite_false] at hinv' hmeas
        simp only [WP.spec_ok]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · dsimp only; rw [hr, ht]; exact hinv'
        · exact hb1
        · dsimp only; rw [hr]; exact hblr
        · omega
    · rename_i hle
      have hle' : bitLen S.r1 ≤ 127 := by scalar_tac
      simp only [WP.spec_ok]
      exact Math.final v S hinv hle'
  · exact h

end Curve25519Dalek.scalar.heea

namespace Curve25519Dalek.scalar.heea

/-- `curve25519_heea_vartime v`, for `0 ≤ v < L`: `(ρ, τ)` with `|ρ| < 2^127`, `0 < |τ| < 2^126`
and `ρ ≡ τ·v (mod L)`. -/
@[step]
theorem curve25519_heea_vartime_spec (v : I256) (hv : v.negative = false)
    (hvL : v.mag < curve25519.L) :
    curve25519_heea_vartime v ⦃ (rho : I256) (tau : I256) =>
      |rho.val| < 2 ^ 127 ∧ 0 < |tau.val| ∧ |tau.val| < 2 ^ 126 ∧
        rho.val ≡ tau.val * v.mag [ZMOD curve25519.L] ⦄ := by
  unfold curve25519_heea_vartime
  step with I256.into_BASEPOINT_ORDER_spec as ⟨r0, hr0, hr0n⟩
  step with I256.abs_spec as ⟨a, ha, han⟩
  step with I256.lt_spec a r0 han hr0n as ⟨b, hb⟩
  have hb' : b = true := by rw [hb, ha, hr0]; simpa using hvL
  simp only [hb', massert, ite_true, bind_ok]
  step with bit_length_i256_spec as ⟨bl1, hbl1⟩
  apply curve25519_heea_vartime_loop_spec
  have hvv : v.val = v.mag := I256.val_of_not_negative hv
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [I256.val_of_not_negative hr0n, hr0, I256.val_ZERO, I256.val_ONE, ← hvv]
    exact Math.init_inv v.val (by rw [hvv]; positivity) (by rw [hvv]; exact_mod_cast hvL)
  · dsimp only
    rw [I256.val_of_not_negative hr0n, hr0, Math.bitLen_L]; rfl
  · dsimp only
    rw [hbl1, bitLen_val]

end Curve25519Dalek.scalar.heea
