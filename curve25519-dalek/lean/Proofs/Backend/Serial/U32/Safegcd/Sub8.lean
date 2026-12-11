module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
import Proofs.Backend.Serial.U32.Safegcd.Subb
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u32.safegcd

/-- `Limbs.subb` on eight limbs, unfolded. -/
private theorem subb_eight (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Word 32) (c : Bool) :
    Limbs.subb #v[a0, a1, a2, a3, a4, a5, a6, a7] #v[b0, b1, b2, b3, b4, b5, b6, b7] c =
      (#v[(Word.subb a0 b0 c).1,
          (Word.subb a1 b1 (Word.subb a0 b0 c).2).1,
          (Word.subb a2 b2 (Word.subb a1 b1 (Word.subb a0 b0 c).2).2).1,
          (Word.subb a3 b3 (Word.subb a2 b2 (Word.subb a1 b1 (Word.subb a0 b0 c).2).2).2).1,
          (Word.subb a4 b4 (Word.subb a3 b3 (Word.subb a2 b2 (Word.subb a1 b1 (Word.subb a0 b0
            c).2).2).2).2).1,
          (Word.subb a5 b5 (Word.subb a4 b4 (Word.subb a3 b3 (Word.subb a2 b2 (Word.subb a1 b1
            (Word.subb a0 b0 c).2).2).2).2).2).1,
          (Word.subb a6 b6 (Word.subb a5 b5 (Word.subb a4 b4 (Word.subb a3 b3 (Word.subb a2 b2
            (Word.subb a1 b1 (Word.subb a0 b0 c).2).2).2).2).2).2).1,
          (Word.subb a7 b7 (Word.subb a6 b6 (Word.subb a5 b5 (Word.subb a4 b4 (Word.subb a3 b3
            (Word.subb a2 b2 (Word.subb a1 b1 (Word.subb a0 b0 c).2).2).2).2).2).2).2).1],
        (Word.subb a7 b7 (Word.subb a6 b6 (Word.subb a5 b5 (Word.subb a4 b4 (Word.subb a3 b3
          (Word.subb a2 b2 (Word.subb a1 b1 (Word.subb a0 b0 c).2).2).2).2).2).2).2).2) :=
  rfl

@[step]
theorem sub8_spec (a b : Array U32 8#usize) :
    sub8 a b ⦃ (r : Array U32 8#usize) (k : U32) =>
      k.val ≤ 1 ∧ L8 r = (Limbs.subb (L8 a) (L8 b) false).1 ∧
        decide (k.val = 1) = (Limbs.subb (L8 a) (L8 b) false).2 ⦄ := by
  unfold sub8
  step*
  subst i_post i1_post i2_post i3_post i4_post i5_post i6_post i7_post i8_post i9_post i10_post
    i11_post i12_post i13_post i14_post i15_post
  -- each borrow goes into the next limb
  rw [show decide ((0 : ℕ) = 1) = false from rfl] at r0_post1 r0_post2
  rw [r0_post2] at r1_post1 r1_post2
  rw [r1_post2] at r2_post1 r2_post2
  rw [r2_post2] at r3_post1 r3_post2
  rw [r3_post2] at r4_post1 r4_post2
  rw [r4_post2] at r5_post1 r5_post2
  rw [r5_post2] at r6_post1 r6_post2
  rw [r6_post2] at r7_post1 r7_post2
  simp only [L8_make]
  rw [r0_post1, r1_post1, r2_post1, r3_post1, r4_post1, r5_post1, r6_post1, r7_post1, r7_post2,
    L8, L8, subb_eight]
  exact ⟨r7_post, rfl, rfl⟩

end Curve25519Dalek.backend.serial.u32.safegcd
