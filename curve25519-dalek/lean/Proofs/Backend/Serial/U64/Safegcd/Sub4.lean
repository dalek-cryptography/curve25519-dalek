module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd
import Proofs.Backend.Serial.U64.Safegcd.Subb
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u64.safegcd

/-- `Limbs.subb` on four limbs, unfolded. -/
private theorem subb_four (a0 a1 a2 a3 b0 b1 b2 b3 : Word 64) (c : Bool) :
    Limbs.subb #v[a0, a1, a2, a3] #v[b0, b1, b2, b3] c =
      (#v[(Word.subb a0 b0 c).1,
          (Word.subb a1 b1 (Word.subb a0 b0 c).2).1,
          (Word.subb a2 b2 (Word.subb a1 b1 (Word.subb a0 b0 c).2).2).1,
          (Word.subb a3 b3 (Word.subb a2 b2 (Word.subb a1 b1 (Word.subb a0 b0 c).2).2).2).1],
        (Word.subb a3 b3 (Word.subb a2 b2 (Word.subb a1 b1 (Word.subb a0 b0 c).2).2).2).2) :=
  rfl

@[step]
theorem sub4_spec (a b : Array U64 4#usize) :
    sub4 a b ⦃ (r : Array U64 4#usize) (k : U64) =>
      k.val ≤ 1 ∧ L4 r = (Limbs.subb (L4 a) (L4 b) false).1 ∧
        decide (k.val = 1) = (Limbs.subb (L4 a) (L4 b) false).2 ⦄ := by
  unfold sub4
  step*
  subst i_post i1_post i2_post i3_post i4_post i5_post i6_post i7_post
  -- each borrow goes into the next limb
  rw [show decide ((0 : ℕ) = 1) = false from rfl] at r0_post1 r0_post2
  rw [r0_post2] at r1_post1 r1_post2
  rw [r1_post2] at r2_post1 r2_post2
  rw [r2_post2] at r3_post1 r3_post2
  simp only [L4_make]
  rw [r0_post1, r1_post1, r2_post1, r3_post1, r3_post2, L4, L4, subb_four]
  exact ⟨r3_post, rfl, rfl⟩

end Curve25519Dalek.backend.serial.u64.safegcd
