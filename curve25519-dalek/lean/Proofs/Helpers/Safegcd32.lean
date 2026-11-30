module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd.Field32
public import Proofs.Helpers.FieldElement2625
public import Proofs.Representation.Array
public import Proofs.Representation.FieldElement2625
import Proofs.Helpers.AsNat

/-! # The data of `backend/serial/u32/safegcd.rs` as vectors of words

The functions of `backend/serial/u32/safegcd.rs` are specified like those of the 64-bit backend
(`Proofs/Helpers/Safegcd.lean`): the specs in `Proofs/Backend/Serial/U32/Safegcd/` state that
each translated function computes one of the functions on vectors of words of
`Proofs/Helpers/Safegcd/`, at 32 bits and eight limbs.

This file has the maps through which the arrays and the structures of the Rust code are read:
`L8` for the eight limbs of an operand, `L10` for the ten limbs of a field element, whose value
is `FieldElement2625.asNat`, `Inner.toW` for the state of a run of division steps,
`Matrix.toW` for the matrix of a round, and `State.toR` for the state of the algorithm. It also
has the lemmas on machine integers that several of these specs use. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open Safegcd
open Curve25519Dalek.backend.serial.u32.field (FieldElement2625)

namespace Curve25519Dalek.backend.serial.u32.safegcd

/-! ### Eight limbs -/

/-- Eight limbs, as a vector of 32-bit words. -/
def L8 (x : Array U32 8#usize) : Limbs 32 8 :=
  #v[(x.val[0]'(by scalar_tac)).bv, (x.val[1]'(by scalar_tac)).bv,
    (x.val[2]'(by scalar_tac)).bv, (x.val[3]'(by scalar_tac)).bv,
    (x.val[4]'(by scalar_tac)).bv, (x.val[5]'(by scalar_tac)).bv,
    (x.val[6]'(by scalar_tac)).bv, (x.val[7]'(by scalar_tac)).bv]

@[simp]
theorem L8_make (r0 r1 r2 r3 r4 r5 r6 r7 : U32) (h) :
    L8 (Array.make 8#usize [r0, r1, r2, r3, r4, r5, r6, r7] h) =
      #v[r0.bv, r1.bv, r2.bv, r3.bv, r4.bv, r5.bv, r6.bv, r7.bv] := rfl

/-! ### Ten limbs -/

/-- Ten limbs, as a vector of 32-bit words. -/
def L10 (x : Array U32 10#usize) : Limbs 32 10 :=
  #v[(x.val[0]'(by scalar_tac)).bv, (x.val[1]'(by scalar_tac)).bv,
    (x.val[2]'(by scalar_tac)).bv, (x.val[3]'(by scalar_tac)).bv,
    (x.val[4]'(by scalar_tac)).bv, (x.val[5]'(by scalar_tac)).bv,
    (x.val[6]'(by scalar_tac)).bv, (x.val[7]'(by scalar_tac)).bv,
    (x.val[8]'(by scalar_tac)).bv, (x.val[9]'(by scalar_tac)).bv]

/-- The limbs of `L10 x` are those of `x`. -/
theorem toNat_L10_getElem (x : FieldElement2625) (i : ℕ) (hi : i < 10) :
    (L10 x)[i].toNat = x[i]!.val := by
  rw [Array.getElem!_Nat_eq, getElem!_pos x.val i (by scalar_tac)]
  interval_cases i <;> rfl

/-- The value of `L10 x` is `asNat`. -/
theorem value_L10 (x : FieldElement2625) : Limbs.Curve25519.U32.value (L10 x) = x.asNat := by
  rw [Limbs.Curve25519.U32.value, field.FieldElement2625.asNat_expand,
    toNat_L10_getElem x 0 (by norm_num), toNat_L10_getElem x 1 (by norm_num),
    toNat_L10_getElem x 2 (by norm_num), toNat_L10_getElem x 3 (by norm_num),
    toNat_L10_getElem x 4 (by norm_num), toNat_L10_getElem x 5 (by norm_num),
    toNat_L10_getElem x 6 (by norm_num), toNat_L10_getElem x 7 (by norm_num),
    toNat_L10_getElem x 8 (by norm_num), toNat_L10_getElem x 9 (by norm_num)]

/-- Limbs within the bounds of the weak reduction are tight. -/
theorem tight_L10 {x : FieldElement2625}
    (h : ∀ i : ℕ, i < 10 → x[i]!.val < field.FieldElement2625.limbRadix i + i % 2 * 2 ^ 18) :
    Limbs.Curve25519.U32.Tight (L10 x) := by
  intro i hi
  rw [toNat_L10_getElem x i hi]
  exact h i hi

/-! ### States -/

/-- The state of a run of division steps, as a state on words. -/
def Inner.toW (s : Inner) : InnerW 32 :=
  ⟨s.zeta.bv, s.hf.bv, s.g.bv, s.uv.bv, s.qr.bv⟩

/-- The transition matrix of a round and the counter after it, as words. -/
def Matrix.toW (t : Matrix) : MatW 32 :=
  ⟨t.zeta.bv, t.u.bv, t.v.bv, t.q.bv, t.r.bv⟩

/-- The state of the algorithm, as the tuple `(zeta, f, d, g, e)`: the counter as a word, the
operands on limbs, the cofactors in the field. -/
noncomputable def State.toR (s : State) :
    Word 32 × Limbs 32 8 × ZMod curve25519.p × Limbs 32 8 × ZMod curve25519.p :=
  (s.zeta.bv, L8 s.f, s.d.toField, L8 s.g, s.e.toField)

/-! ### Machine integers -/

theorem U64.eq_zero_iff_val (x : U64) : x = 0#u64 ↔ x.val = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩

/-- The sign bit of a word, as the Rust code reads it. -/
theorem msb_of_shr31 (c i : U32) (hi : i.val = c.val >>> 31) :
    decide (i = 1#u32) = c.bv.msb := by
  have hi' : i.val = c.val / 2 ^ 31 := by rw [hi, Nat.shiftRight_eq_div_pow]
  have hiff : i = 1#u32 ↔ i.val = 1 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have hc : c.val < 2 ^ 32 := by scalar_tac
  rw [BitVec.msb_eq_decide, decide_eq_decide, hiff, hi', U32.bv_toNat]
  omega

end Curve25519Dalek.backend.serial.u32.safegcd
