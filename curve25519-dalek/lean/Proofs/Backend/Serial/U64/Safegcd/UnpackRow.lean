module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u64.safegcd

/-- `unpack 31` with its constants written out: add `2 ^ 31 - 1` to both halves, split
the word, and subtract `2 ^ 31 - 1` from each half. -/
private theorem unpack_eq (fg : Word 64) :
    unpack 31 fg =
      (((fg + 0x7FFFFFFF7FFFFFFF#64) &&& 0xFFFFFFFF#64) - 0x7FFFFFFF#64,
        ((fg + 0x7FFFFFFF7FFFFFFF#64) >>> 32) - 0x7FFFFFFF#64) := by
  have h1 : pack 31 (0x7FFFFFFF#64 : Word 64) 0x7FFFFFFF#64 = 0x7FFFFFFF7FFFFFFF#64 := by
    decide
  have h2 : bias 64 31 = 0x7FFFFFFF#64 := by decide
  have h3 : BitVec.ofNat 64 (2 ^ (31 + 1) - 1) = 0xFFFFFFFF#64 := by decide
  simp only [unpack, h2, h1, h3, Nat.reduceAdd]

@[step]
theorem unpack_row_spec (fg : U64) :
    unpack_row fg ⦃ (f : U64) (g : U64) =>
      f.bv = (unpack 31 fg.bv).1 ∧ g.bv = (unpack 31 fg.bv).2 ⦄ := by
  unfold unpack_row
  step*
  simp [unpack_eq, *]

end Curve25519Dalek.backend.serial.u64.safegcd
