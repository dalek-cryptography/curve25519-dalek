module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd
import Proofs.Backend.Serial.U64.Safegcd.CarryWide
import Proofs.Backend.Serial.U64.Safegcd.CofLimb
import Proofs.Helpers.Limbs
public section

open Aeneas Aeneas.Std Result
open Safegcd curve25519

namespace Curve25519Dalek.backend.serial.u64.safegcd

/-- A limb of a field element with limbs below `2^52`, as `index_usize` returns it. -/
private theorem limb_lt {u : field.FieldElement51} (hu : u.LimbsLt 52) (j : ℕ) (hj : j < 5) :
    (u.val[j]'(by scalar_tac)).val < 2 ^ 52 := by
  have h := hu j hj
  rwa [Array.getElem!_Nat_eq, getElem!_pos u.val j (by scalar_tac)] at h

private theorem limb_eq (u : field.FieldElement51) (j : ℕ) (hj : j < 5) :
    ((u.val[j]'(by scalar_tac)).val : ℤ) = u[j]!.val := by
  rw [Array.getElem!_Nat_eq, getElem!_pos u.val j (by scalar_tac)]

/-- The first limb of `2^61 * p` is computed without overflow. -/
@[local step]
private theorem P61_0_spec : P61_0 ⦃ r => r.val = 5192296858534783817513321269035008 ⦄ := by
  unfold P61_0 field.p_times field.P_LIMBS
  step*

/-- Each of the other limbs of `2^61 * p` is computed without overflow. -/
@[local step]
private theorem P61_I_spec : P61_I ⦃ r => r.val = 5192296858534825322687487115526144 ⦄ := by
  unfold P61_I field.p_times field.P_LIMBS
  step*
  simp_all [Array.make, U64.size, U64.numBits, U128.size, U128.numBits]

/-- **A row of the transition matrix applied to the cofactors**, without division: the result
represents `u * f + v * g` in the field, with limbs below `2^52`. -/
@[step]
theorem cof_row_spec (u v : field.FieldElement51) (f g : U64)
    (hu : u.LimbsLt 52) (hv : v.LimbsLt 52) (hfg : |f.bv.toInt| + |g.bv.toInt| ≤ 2 ^ 59) :
    cof_row u v f g ⦃ (r : field.FieldElement51) =>
      r.toField = cofR u.toField v.toField f.bv g.bv ∧ r.LimbsLt 52 ⦄ := by
  unfold cof_row
  have hu0 := limb_lt hu 0 (by norm_num)
  have hu1 := limb_lt hu 1 (by norm_num)
  have hu2 := limb_lt hu 2 (by norm_num)
  have hu3 := limb_lt hu 3 (by norm_num)
  have hu4 := limb_lt hu 4 (by norm_num)
  have hv0 := limb_lt hv 0 (by norm_num)
  have hv1 := limb_lt hv 1 (by norm_num)
  have hv2 := limb_lt hv 2 (by norm_num)
  have hv3 := limb_lt hv 3 (by norm_num)
  have hv4 := limb_lt hv 4 (by norm_num)
  step*
  refine ⟨?_, r_post1⟩
  -- the limbs sum to `2^61 * p + u * f + v * g`
  have hsum : ((i12.val + 2 ^ 51 * i14.val + 2 ^ 102 * i15.val + 2 ^ 153 * i16.val +
      2 ^ 204 * i17.val : ℕ) : ℤ) =
      2 ^ 61 * p + u.asNat * f.bv.toInt + v.asNat * g.bv.toInt := by
    push_cast
    rw [i12_post, i14_post, i15_post, i16_post, i17_post, i11_post, i13_post, i_post, i2_post,
      i3_post, i4_post, i5_post, i6_post, i7_post, i8_post, i9_post, i10_post,
      limb_eq u 0 (by norm_num), limb_eq u 1 (by norm_num), limb_eq u 2 (by norm_num),
      limb_eq u 3 (by norm_num), limb_eq u 4 (by norm_num), limb_eq v 0 (by norm_num),
      limb_eq v 1 (by norm_num), limb_eq v 2 (by norm_num), limb_eq v 3 (by norm_num),
      limb_eq v 4 (by norm_num), field.FieldElement51.asNat_eq u,
      field.FieldElement51.asNat_eq v, p_eq_numeral]
    push_cast
    ring
  have hr : (r.asNat : ZMod p) = u.toField * (f.bv.toInt : ZMod p) +
      v.toField * (g.bv.toInt : ZMod p) := by
    rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mpr r_post, ← Int.cast_natCast, hsum,
      field.FieldElement51.toField_def, field.FieldElement51.toField_def]
    push_cast
    rw [ZMod.natCast_self]
    ring
  rw [field.FieldElement51.toField_def r, hr, cofR]

end Curve25519Dalek.backend.serial.u64.safegcd
