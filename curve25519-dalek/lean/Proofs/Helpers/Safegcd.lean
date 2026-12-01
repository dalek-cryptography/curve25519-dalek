module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd.Field
public import Proofs.Representation.FieldElement51
import Proofs.Helpers.AsNat
import Proofs.Helpers.Limbs

/-! # The data of `safegcd.rs` as vectors of words

The functions of `safegcd.rs` are specified in two steps. Functions on vectors of words, for
any bitwidth and any number of limbs, are defined and proved correct in the files of
`Proofs/Helpers/Safegcd/`. The specs in `Proofs/Backend/Serial/U64/Safegcd/` then state that
each translated function computes one of them, at 64 bits and four limbs.

This file has the maps through which the arrays and the structures of the Rust code are read:
`L4` for the four limbs of an operand, `L5` for the five limbs of a field element, whose value
in radix `2 ^ 51` is `FieldElement51.asNat`, `Inner.toW` for the state of a run of division
steps, `Matrix.toW` for the matrix of a round, and `State.toR` for the state of the algorithm.
It also has the lemmas on machine integers that several of these specs use. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open Safegcd
open Curve25519Dalek.backend.serial.u64.field (FieldElement51)

namespace Curve25519Dalek.backend.serial.u64.safegcd

/-! ### Four limbs -/

/-- Four limbs, as a vector of 64-bit words. -/
def L4 (x : Array U64 4#usize) : Limbs 64 4 :=
  #v[(x.val[0]'(by scalar_tac)).bv, (x.val[1]'(by scalar_tac)).bv,
    (x.val[2]'(by scalar_tac)).bv, (x.val[3]'(by scalar_tac)).bv]

@[simp]
theorem L4_make (r0 r1 r2 r3 : U64) (h) :
    L4 (Array.make 4#usize [r0, r1, r2, r3] h) = #v[r0.bv, r1.bv, r2.bv, r3.bv] := rfl

/-! ### Five limbs -/

/-- Five limbs, as a vector of 64-bit words. -/
def L5 (x : Array U64 5#usize) : Limbs 64 5 :=
  #v[(x.val[0]'(by scalar_tac)).bv, (x.val[1]'(by scalar_tac)).bv,
    (x.val[2]'(by scalar_tac)).bv, (x.val[3]'(by scalar_tac)).bv,
    (x.val[4]'(by scalar_tac)).bv]

/-- The limbs of `L5 x` are those of `x`. -/
theorem toNat_L5_getElem (x : FieldElement51) (i : ℕ) (hi : i < 5) :
    (L5 x)[i].toNat = x[i]!.val := by
  rw [Array.getElem!_Nat_eq, getElem!_pos x.val i (by scalar_tac)]
  interval_cases i <;> rfl

/-- The value of `L5 x` in radix `2 ^ 51` is `asNat`. -/
theorem value_L5 (x : FieldElement51) : Limbs.Curve25519.value (L5 x) = x.asNat := by
  rw [Limbs.Curve25519.value, Limbs.Curve25519.eval_five, field.FieldElement51.asNat_eq,
    toNat_L5_getElem x 0 (by norm_num), toNat_L5_getElem x 1 (by norm_num),
    toNat_L5_getElem x 2 (by norm_num), toNat_L5_getElem x 3 (by norm_num),
    toNat_L5_getElem x 4 (by norm_num)]
  norm_num

/-- Limbs of at most `2 ^ 51 + 2 ^ 23` are tight. -/
theorem tight_L5 {x : FieldElement51} (h : ∀ i : ℕ, i < 5 → x[i]!.val ≤ 2 ^ 51 + 2 ^ 23) :
    Limbs.Curve25519.Tight (L5 x) := by
  intro i hi
  rw [toNat_L5_getElem x i hi]
  exact h i hi

/-! ### States -/

/-- The state of a run of division steps, as a state on words. -/
def Inner.toW (s : Inner) : InnerW 64 :=
  ⟨s.zeta.bv, s.hf.bv, s.g.bv, s.uv.bv, s.qr.bv⟩

/-- The transition matrix of a round and the counter after it, as words. -/
def Matrix.toW (t : Matrix) : MatW 64 :=
  ⟨t.zeta.bv, t.u.bv, t.v.bv, t.q.bv, t.r.bv⟩

/-- The state of the algorithm, as the tuple `(zeta, f, d, g, e)`: the counter as a word, the
operands on limbs, the cofactors in the field. -/
noncomputable def State.toR (s : State) :
    Word 64 × Limbs 64 4 × ZMod curve25519.p × Limbs 64 4 × ZMod curve25519.p :=
  (s.zeta.bv, L4 s.f, s.d.toField, L4 s.g, s.e.toField)

/-! ### Machine integers -/

/-- A sum computed without overflow is the sum of the words. -/
theorem bv_add_of_val {x y z : U64} (h : z.val = x.val + y.val) :
    UScalar.bv z = UScalar.bv x + UScalar.bv y := by
  apply BitVec.eq_of_toNat_eq
  have hz : z.val < 2 ^ 64 := by scalar_tac
  rw [BitVec.toNat_add]
  change z.val = (x.val + y.val) % 2 ^ 64
  omega

/-- A borrow, `0` or `1`, cast to a byte, as `Choice::from` takes it. -/
theorem u8_of_borrow (c : U64) (hc : c.val ≤ 1) :
    UScalar.cast .U8 c = bif decide (c.val = 1) then 1#u8 else 0#u8 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  rcases (by omega : c.val = 0 ∨ c.val = 1) with h | h <;> rw [h] <;> rfl

/-- The sign bit of a word cast to a byte, as `Choice::from` takes it. -/
theorem u8_of_shr63 (c i : U64) (hi : i.val = c.val >>> 63) :
    UScalar.cast .U8 i = bif c.bv.msb then 1#u8 else 0#u8 := by
  have hi' : i.val = c.val / 2 ^ 63 := by rw [hi, Nat.shiftRight_eq_div_pow]
  have hc : c.val < 2 ^ 64 := by scalar_tac
  have hm : c.bv.msb = decide (2 ^ 63 ≤ c.val) := by rw [BitVec.msb_eq_decide, U64.bv_toNat]
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, hi', hm]
  by_cases h : 2 ^ 63 ≤ c.val
  · rw [decide_eq_true h, show c.val / 2 ^ 63 = 1 by omega]
    rfl
  · rw [decide_eq_false h, show c.val / 2 ^ 63 = 0 by omega]
    rfl

/-- A byte made from a boolean is a valid `Choice`. -/
theorem isValid_cond (b : Bool) :
    (bif b then 1#u8 else 0#u8 : U8) = 0#u8 ∨ (bif b then 1#u8 else 0#u8 : U8) = 1#u8 := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- What a selection of `subtle` returns for a `Choice` made from a boolean. -/
theorem eq_cond_of_choice {α : Type} {a b r : α} {c : U8} {m : Bool}
    (hc : c = bif m then 1#u8 else 0#u8) (h : (c = 0#u8 → r = a) ∧ (c = 1#u8 → r = b)) :
    r = bif m then b else a := by
  subst hc
  cases m
  · exact h.1 rfl
  · exact h.2 rfl

end Curve25519Dalek.backend.serial.u64.safegcd
