module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u32.safegcd

@[step]
theorem select_spec (c : Bool) (a b : U32) :
    select c a b ⦃ r => r.bv = Word.select c a.bv b.bv ⦄ := by
  unfold select
  step*
  have hi : i.bv = BitVec.ofNat 32 c.toNat := by
    apply BitVec.eq_of_toNat_eq
    cases c <;> simp_all
  have hm : i1.bv = Word.mask 32 c := by
    rw [i1_post, core.num.U32.wrapping_sub_bv_eq, hi]
    cases c <;> decide
  clear i1_post hi
  simp [Word.select, *]

end Curve25519Dalek.backend.serial.u32.safegcd
