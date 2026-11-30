module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
import Proofs.Backend.Serial.U32.Safegcd.ShrLow
import Proofs.Backend.Serial.U32.Safegcd.SmulAdd2
import Proofs.Backend.Serial.U32.Safegcd.SsmulAdd2
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u32.safegcd

/-- `Limbs.applyRow` on eight limbs, unfolded: seven unsigned limbs, a signed top limb, and
the shift of the nine words. -/
private theorem applyRow_eight (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 f g : Word 32)
    (k : ℕ) :
    Limbs.applyRow #v[a0, a1, a2, a3, a4, a5, a6, a7] #v[b0, b1, b2, b3, b4, b5, b6, b7] f g k =
      (Limbs.shr ((#v[
          (Word.smulAdd2 a0 b0 f g 0).1,
          (Word.smulAdd2 a1 b1 f g (Word.smulAdd2 a0 b0 f g 0).2).1,
          (Word.smulAdd2 a2 b2 f g (Word.smulAdd2 a1 b1 f g (Word.smulAdd2 a0 b0 f g 0).2).2).1,
          (Word.smulAdd2 a3 b3 f g (Word.smulAdd2 a2 b2 f g (Word.smulAdd2 a1 b1 f g
            (Word.smulAdd2 a0 b0 f g 0).2).2).2).1,
          (Word.smulAdd2 a4 b4 f g (Word.smulAdd2 a3 b3 f g (Word.smulAdd2 a2 b2 f g
            (Word.smulAdd2 a1 b1 f g (Word.smulAdd2 a0 b0 f g 0).2).2).2).2).1,
          (Word.smulAdd2 a5 b5 f g (Word.smulAdd2 a4 b4 f g (Word.smulAdd2 a3 b3 f g
            (Word.smulAdd2 a2 b2 f g (Word.smulAdd2 a1 b1 f g (Word.smulAdd2 a0 b0 f g
            0).2).2).2).2).2).1,
          (Word.smulAdd2 a6 b6 f g (Word.smulAdd2 a5 b5 f g (Word.smulAdd2 a4 b4 f g
            (Word.smulAdd2 a3 b3 f g (Word.smulAdd2 a2 b2 f g (Word.smulAdd2 a1 b1 f g
            (Word.smulAdd2 a0 b0 f g 0).2).2).2).2).2).2).1,
          (Word.ssmulAdd2 a7 b7 f g (Word.smulAdd2 a6 b6 f g (Word.smulAdd2 a5 b5 f g
            (Word.smulAdd2 a4 b4 f g (Word.smulAdd2 a3 b3 f g (Word.smulAdd2 a2 b2 f g
            (Word.smulAdd2 a1 b1 f g (Word.smulAdd2 a0 b0 f g 0).2).2).2).2).2).2).2).1] :
            Limbs 32 8).push
        (Word.ssmulAdd2 a7 b7 f g (Word.smulAdd2 a6 b6 f g (Word.smulAdd2 a5 b5 f g (Word.smulAdd2
          a4 b4 f g (Word.smulAdd2 a3 b3 f g (Word.smulAdd2 a2 b2 f g (Word.smulAdd2 a1 b1 f g
          (Word.smulAdd2 a0 b0 f g 0).2).2).2).2).2).2).2).2) k).1.pop := rfl

/-- **A row of the matrix applied to the operands is `Limbs.applyRow`**: the linear
combination of the two operands in two's complement, divided by `2 ^ 30`. -/
@[step]
theorem apply_row_spec (a b : Array U32 8#usize) (f g : U32) :
    apply_row a b f g ⦃ x => L8 x = Limbs.applyRow (L8 a) (L8 b) f.bv g.bv 30 ⦄ := by
  unfold apply_row
  step*
  simp only [L8_make] at x_post
  rw [x_post, L8, L8, applyRow_eight]
  simp [*]

end Curve25519Dalek.backend.serial.u32.safegcd
