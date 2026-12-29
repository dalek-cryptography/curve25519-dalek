module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
import Proofs.Backend.Serial.U32.Safegcd.CofLimb
import Proofs.Backend.Serial.U32.Field.Reduce
import Proofs.Helpers.FieldElement2625
public section

open Aeneas Aeneas.Std Result
open Safegcd curve25519
open Curve25519Dalek.backend.serial.u32.field.FieldElement2625 (getElem!_make_le)

namespace Curve25519Dalek.backend.serial.u32.safegcd

/-- A limb of a field element with limbs below `2^26`, as `index_usize` returns it. -/
private theorem limb_lt {u : field.FieldElement2625} (hu : u.LimbsLt 26) (j : ℕ) (hj : j < 10) :
    (u.val[j]'(by scalar_tac)).val < 2 ^ 26 := by
  have h := hu j hj
  rwa [Array.getElem!_Nat_eq, getElem!_pos u.val j (by scalar_tac)] at h

private theorem limb_eq (u : field.FieldElement2625) (j : ℕ) (hj : j < 10) :
    ((u.val[j]'(by scalar_tac)).val : ℤ) = u[j]!.val := by
  rw [Array.getElem!_Nat_eq, getElem!_pos u.val j (by scalar_tac)]

/-- The first limb of `2^32 * p` is computed without overflow. -/
@[local step]
private theorem P32_0_spec : P32_0 ⦃ r => r.val = 288230294547333120 ⦄ := by
  unfold P32_0
  step*

/-- Each of the limbs of `2^32 * p` at odd positions is computed without overflow. -/
@[local step]
private theorem P32_ODD_spec : P32_ODD ⦃ r => r.val = 144115183780888576 ⦄ := by
  unfold P32_ODD
  step*

/-- Each of the other limbs of `2^32 * p` at even positions is computed without overflow. -/
@[local step]
private theorem P32_EVEN_spec : P32_EVEN ⦃ r => r.val = 288230371856744448 ⦄ := by
  unfold P32_EVEN
  step*

/-- **A row of the transition matrix applied to the cofactors**, without division: the result
represents `u * f + v * g` in the field, with limbs below `2^26`. -/
@[step]
theorem cof_row_spec (u v : field.FieldElement2625) (f g : U32)
    (hu : u.LimbsLt 26) (hv : v.LimbsLt 26) (hfg : |f.bv.toInt| + |g.bv.toInt| ≤ 2 ^ 30) :
    cof_row u v f g ⦃ (r : field.FieldElement2625) =>
      r.toField = cofR u.toField v.toField f.bv g.bv ∧ r.LimbsLt 26 ⦄ := by
  unfold cof_row
  have hu0 := limb_lt hu 0 (by norm_num)
  have hu1 := limb_lt hu 1 (by norm_num)
  have hu2 := limb_lt hu 2 (by norm_num)
  have hu3 := limb_lt hu 3 (by norm_num)
  have hu4 := limb_lt hu 4 (by norm_num)
  have hu5 := limb_lt hu 5 (by norm_num)
  have hu6 := limb_lt hu 6 (by norm_num)
  have hu7 := limb_lt hu 7 (by norm_num)
  have hu8 := limb_lt hu 8 (by norm_num)
  have hu9 := limb_lt hu 9 (by norm_num)
  have hv0 := limb_lt hv 0 (by norm_num)
  have hv1 := limb_lt hv 1 (by norm_num)
  have hv2 := limb_lt hv 2 (by norm_num)
  have hv3 := limb_lt hv 3 (by norm_num)
  have hv4 := limb_lt hv 4 (by norm_num)
  have hv5 := limb_lt hv 5 (by norm_num)
  have hv6 := limb_lt hv 6 (by norm_num)
  have hv7 := limb_lt hv 7 (by norm_num)
  have hv8 := limb_lt hv 8 (by norm_num)
  have hv9 := limb_lt hv 9 (by norm_num)
  step*
  · -- the limbs are within the range of `reduce`
    exact getElem!_make_le _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, r_post1⟩
  rw [Array.asNat2625_make] at r_post
  -- the limbs sum to `2^32 * p + u * f + v * g`
  have hsum : ((i22.val + 2 ^ 26 * i24.val + 2 ^ 51 * i26.val + 2 ^ 77 * i27.val +
      2 ^ 102 * i28.val + 2 ^ 128 * i29.val + 2 ^ 153 * i30.val + 2 ^ 179 * i31.val +
      2 ^ 204 * i32.val + 2 ^ 230 * i33.val : ℕ) : ℤ) =
      2 ^ 32 * p + u.asNat * f.bv.toInt + v.asNat * g.bv.toInt := by
    push_cast
    rw [i22_post, i24_post, i26_post, i27_post, i28_post, i29_post, i30_post, i31_post, i32_post,
      i33_post, i21_post, i23_post, i25_post, i_post, i2_post, i3_post, i4_post, i5_post, i6_post,
      i7_post, i8_post, i9_post, i10_post, i11_post, i12_post, i13_post, i14_post, i15_post,
      i16_post, i17_post, i18_post, i19_post, i20_post, limb_eq u 0 (by norm_num),
      limb_eq u 1 (by norm_num), limb_eq u 2 (by norm_num), limb_eq u 3 (by norm_num),
      limb_eq u 4 (by norm_num), limb_eq u 5 (by norm_num), limb_eq u 6 (by norm_num),
      limb_eq u 7 (by norm_num), limb_eq u 8 (by norm_num), limb_eq u 9 (by norm_num),
      limb_eq v 0 (by norm_num), limb_eq v 1 (by norm_num), limb_eq v 2 (by norm_num),
      limb_eq v 3 (by norm_num), limb_eq v 4 (by norm_num), limb_eq v 5 (by norm_num),
      limb_eq v 6 (by norm_num), limb_eq v 7 (by norm_num), limb_eq v 8 (by norm_num),
      limb_eq v 9 (by norm_num), field.FieldElement2625.asNat_expand u,
      field.FieldElement2625.asNat_expand v, p_eq_numeral]
    push_cast
    ring
  have hr : (r.asNat : ZMod p) = u.toField * (f.bv.toInt : ZMod p) +
      v.toField * (g.bv.toInt : ZMod p) := by
    rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mpr r_post, ← Int.cast_natCast, hsum,
      field.FieldElement2625.toField_def, field.FieldElement2625.toField_def]
    push_cast
    rw [ZMod.natCast_self]
    ring
  rw [field.FieldElement2625.toField_def r, hr, cofR]

end Curve25519Dalek.backend.serial.u32.safegcd
