module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u64.safegcd

/-- The borrows are words equal to `0` or `1`, read as the booleans `· = 1`. -/
@[step]
theorem subb_spec (a b c : U64) (hc : c.val ≤ 1) :
    subb a b c ⦃ (s : U64) (k : U64) =>
      k.val ≤ 1 ∧ s.bv = (Word.subb a.bv b.bv (decide (c.val = 1))).1 ∧
        decide (k.val = 1) = (Word.subb a.bv b.bv (decide (c.val = 1))).2 ⦄ := by
  unfold subb
  step*
  have ha : a.val < 2 ^ 64 := by scalar_tac
  have hb : b.val < 2 ^ 64 := by scalar_tac
  have hcb : (decide (c.val = 1)).toNat = c.val := by
    rcases (by omega : c.val = 0 ∨ c.val = 1) with h | h <;> simp [h]
  have hi : i.val = a.val := by simp [i_post]
  have h1 : i1.val = b.val := by simp [i1_post]
  have h3 : i3.val = c.val := by simp [i3_post]
  have hsize : UScalar.size .U128 = 2 ^ 128 := by simp [U128.size, U128.numBits]
  -- the difference on 128 bits: `a - b - c` if there is no borrow, `2 ^ 128 + a - b - c` otherwise
  have h2 : i2.val = (a.val + (2 ^ 128 - b.val)) % 2 ^ 128 := by
    rw [i2_post, core.num.U128.wrapping_sub_val_eq, hi, h1, hsize]
  have hz : z.val = (a.val + 2 ^ 128 - (b.val + c.val)) % 2 ^ 128 := by
    rw [z_post, core.num.U128.wrapping_sub_val_eq, h2, h3, hsize]
    omega
  have h4v : i4.val = z.val % 2 ^ 64 := by simp [i4_post]
  have h4 : i4.bv = BitVec.ofNat 64 (a.val + 2 ^ 64 - (b.val + c.val)) := by
    apply BitVec.eq_of_toNat_eq
    rw [U64.bv_toNat, h4v, hz, BitVec.toNat_ofNat]
    omega
  -- the borrow is the top bit of that difference
  have h5 : i5.val = if a.val < b.val + c.val then 1 else 0 := by
    rw [i5_post, Nat.shiftRight_eq_div_pow, hz]
    split <;> omega
  have h6 : i6.val = i5.val := by
    rw [i6_post, UScalar.cast_val_eq, h5]
    split <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h6, h5]
    split <;> omega
  · simp only [Word.subb, U64.bv_toNat, hcb, h4]
  · simp only [Word.subb, U64.bv_toNat, hcb, h6, h5]
    split <;> simp [*]

end Curve25519Dalek.backend.serial.u64.safegcd
