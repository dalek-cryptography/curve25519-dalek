module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
import Proofs.Helpers.Bitwise
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u32.safegcd

/-- The signed multiply-add `Word.ssmulAdd2`, as a computation on 64-bit vectors with
wrapping operations: sign extensions of all five words. -/
private theorem ssmulAdd2_eq (a b f g c : Word 32) :
    Word.ssmulAdd2 a b f g c =
      ((a.signExtend 64 * f.signExtend 64 + b.signExtend 64 * g.signExtend 64 +
          c.signExtend 64).setWidth 32,
        ((a.signExtend 64 * f.signExtend 64 + b.signExtend 64 * g.signExtend 64 +
          c.signExtend 64) >>> 32).setWidth 32) := by
  have hZ : a.signExtend 64 * f.signExtend 64 + b.signExtend 64 * g.signExtend 64 +
      c.signExtend 64 =
      BitVec.ofInt 64 (a.toInt * f.toInt + b.toInt * g.toInt + c.toInt) := by
    rw [BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_mul]
    rfl
  rw [hZ]
  unfold Word.ssmulAdd2
  generalize a.toInt * f.toInt + b.toInt * g.toInt + c.toInt = z
  refine Prod.ext ?_ ?_
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    omega

@[step]
theorem ssmul_add2_spec (a b f g c : U32) :
    ssmul_add2 a b f g c ⦃ (lo : U32) (hi : U32) =>
      lo.bv = (Word.ssmulAdd2 a.bv b.bv f.bv g.bv c.bv).1 ∧
        hi.bv = (Word.ssmulAdd2 a.bv b.bv f.bv g.bv c.bv).2 ⦄ := by
  unfold ssmul_add2
  step*
  rw [ssmulAdd2_eq]
  simp [*]

end Curve25519Dalek.backend.serial.u32.safegcd
