module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd
import Proofs.Backend.Serial.U64.Safegcd.ShrLow
import Proofs.Backend.Serial.U64.Safegcd.SmulAdd2
import Proofs.Backend.Serial.U64.Safegcd.SsmulAdd2
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u64.safegcd

/-- `Limbs.applyRow` on four limbs, unfolded: three unsigned limbs, a signed top limb, and the
shift of the five words. -/
private theorem applyRow_four (a0 a1 a2 a3 b0 b1 b2 b3 f g : Word 64) (k : ℕ) :
    Limbs.applyRow #v[a0, a1, a2, a3] #v[b0, b1, b2, b3] f g k =
      (Limbs.shr ((#v[(Word.smulAdd2 a0 b0 f g 0).1,
          (Word.smulAdd2 a1 b1 f g (Word.smulAdd2 a0 b0 f g 0).2).1,
          (Word.smulAdd2 a2 b2 f g
            (Word.smulAdd2 a1 b1 f g (Word.smulAdd2 a0 b0 f g 0).2).2).1,
          (Word.ssmulAdd2 a3 b3 f g
            (Word.smulAdd2 a2 b2 f g
              (Word.smulAdd2 a1 b1 f g (Word.smulAdd2 a0 b0 f g 0).2).2).2).1] :
            Limbs 64 4).push
        (Word.ssmulAdd2 a3 b3 f g
          (Word.smulAdd2 a2 b2 f g
            (Word.smulAdd2 a1 b1 f g (Word.smulAdd2 a0 b0 f g 0).2).2).2).2) k).1.pop := rfl

/-- **A row of the matrix applied to the operands is `Limbs.applyRow`**: the linear
combination of the two operands in two's complement, divided by `2 ^ 59`. -/
@[step]
theorem apply_row_spec (a b : Array U64 4#usize) (f g : U64) :
    apply_row a b f g ⦃ x => L4 x = Limbs.applyRow (L4 a) (L4 b) f.bv g.bv 59 ⦄ := by
  unfold apply_row
  step*
  simp only [L4_make] at x_post
  rw [x_post, L4, L4, applyRow_four]
  simp [*]

end Curve25519Dalek.backend.serial.u64.safegcd
