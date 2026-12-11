module
public import Proofs.Scalar.Heea.Vartime
public import Proofs.Representation.Scalar
import Proofs.Helpers.AsNat
import Proofs.Scalar.HalfWidthFromBytes
public section

/-! # `Scalar::heea_decompose`

`heea_decompose h` runs `curve25519_heea_vartime` on `h` and returns the magnitudes of `(ρ, τ)`
as `HalfWidthScalar`s, with a flag telling whether their signs differ. -/

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open Curve25519Dalek.scalar (Scalar HalfWidthScalar)

/-- An array with digits below `2 ^ bits` is below `2 ^ (bits * m)` iff its digits from `m` on
are zero. -/
private theorem Aeneas.Std.Array.asNat_lt_pow_iff' {ty : UScalarTy} {n : Usize} (bits m : ℕ)
    (a : Array (UScalar ty) n) (hmn : m ≤ n.val) (ha : ∀ j < n.val, a[j]!.val < 2 ^ bits) :
    a.asNat bits < 2 ^ (bits * m) ↔ ∀ j, m ≤ j → j < n.val → a[j]!.val = 0 := by
  rw [Array.asNat_eq_sum, ← Finset.sum_range_add_sum_Ico _ hmn]
  constructor
  · intro hlt j hmj hjn
    by_contra hne
    have hle : 2 ^ (bits * j) * a[j]!.val ≤
        ∑ k ∈ Finset.Ico m n.val, 2 ^ (bits * k) * a[k]!.val :=
      Finset.single_le_sum (f := fun k => 2 ^ (bits * k) * a[k]!.val) (fun _ _ => Nat.zero_le _)
        (Finset.mem_Ico.mpr ⟨hmj, hjn⟩)
    have hpow : 2 ^ (bits * m) ≤ 2 ^ (bits * j) * a[j]!.val :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hmj)).trans
        (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne))
    exact absurd hlt (Nat.not_lt.mpr (hpow.trans (hle.trans (Nat.le_add_left _ _))))
  · intro hz
    have h0 : ∑ k ∈ Finset.Ico m n.val, 2 ^ (bits * k) * a[k]!.val = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [Finset.mem_Ico] at hk
        rw [hz k hk.1 hk.2, Nat.mul_zero]
    rw [h0, Nat.add_zero]
    exact Nat.sum_pow_mul_lt bits m (fun j => a[j]!.val) fun j hj => ha j (hj.trans_le hmn)

/-- An array whose first `m` digits are those of `b` and whose other digits are zero has the
value of `b`. -/
private theorem Aeneas.Std.Array.asNat_eq_of_prefix' {ty : UScalarTy} {n m : Usize} (bits : ℕ)
    (a : Array (UScalar ty) n) (b : Array (UScalar ty) m) (hmn : m.val ≤ n.val)
    (hb : ∀ j < m.val, a[j]!.val = b[j]!.val)
    (hz : ∀ j, m.val ≤ j → j < n.val → a[j]!.val = 0) :
    a.asNat bits = b.asNat bits := by
  rw [Array.asNat_eq_sum, Array.asNat_eq_sum, ← Finset.sum_range_add_sum_Ico _ hmn]
  have h0 : ∑ j ∈ Finset.Ico m.val n.val, 2 ^ (bits * j) * a[j]!.val = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [Finset.mem_Ico] at hj
      rw [hz j hj.1 hj.2, Nat.mul_zero]
  rw [h0, Nat.add_zero]
  exact Finset.sum_congr rfl fun j hj => by rw [hb j (Finset.mem_range.mp hj)]

namespace Curve25519Dalek.scalar

namespace HalfWidthScalar

/-- `from_positive_i256`: the magnitude, for a non-negative `I256` below `2^128`. -/
@[step]
theorem from_positive_i256_spec (x : heea.I256) (hx : x.negative = false)
    (h : x.mag < 2 ^ 128) :
    from_positive_i256 x ⦃ (r : HalfWidthScalar) => r.asNat = x.mag ⦄ := by
  unfold from_positive_i256
  rw [show core.cmp.impls.PartialOrdShared.ge heea.I256.Insts.CoreCmpPartialOrdI256 x
      heea.I256.ZERO = core.cmp.PartialOrd.ge.trait_default heea.I256.Insts.CoreCmpPartialOrdI256 x
      heea.I256.ZERO from rfl]
  step with heea.I256.ge_ZERO_spec x hx as ⟨b, hb⟩
  simp only [hb, massert, ite_true, bind_ok]
  step with heea.I256.to_le_bytes_spec as ⟨bytes, hbytes⟩
  have hz : ∀ j, 16 ≤ j → j < 32 → bytes[j]!.val = 0 := by
    have := (Array.asNat_lt_pow_iff' 8 16 bytes (by simp) fun j _ => (bytes[j]!).hBounds).mp
      (by rw [hbytes]; simpa using h)
    simpa using this
  -- the `debug_assert!` ORs bytes `16..32`, which are all zero
  have hidx : ∀ k : Usize, 16 ≤ k.val → k.val < 32 → Array.index_usize bytes k = ok 0#u8 := by
    intro k hk hk32
    have hlen : bytes.val.length = 32 := bytes.property
    have hk0 := hz k.val hk hk32
    rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)] at hk0
    have hk0' : bytes.val[k.val] = 0#u8 := UScalar.eq_of_val_eq (by simpa using hk0)
    unfold Array.index_usize
    rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega), hk0']
  simp only [hidx 16#usize (by decide) (by decide), hidx 17#usize (by decide) (by decide),
    hidx 18#usize (by decide) (by decide), hidx 19#usize (by decide) (by decide),
    hidx 20#usize (by decide) (by decide), hidx 21#usize (by decide) (by decide),
    hidx 22#usize (by decide) (by decide), hidx 23#usize (by decide) (by decide),
    hidx 24#usize (by decide) (by decide), hidx 25#usize (by decide) (by decide),
    hidx 26#usize (by decide) (by decide), hidx 27#usize (by decide) (by decide),
    hidx 28#usize (by decide) (by decide), hidx 29#usize (by decide) (by decide),
    hidx 30#usize (by decide) (by decide), hidx 31#usize (by decide) (by decide), bind_ok,
    show (lift (0#u8 ||| 0#u8) : Result U8) = ok 0#u8 from rfl, ite_true]
  step*
  have hlen : bytes.val.length = 32 := bytes.property
  have hlo : (to_slice_mut_back s2).val = bytes.val.take 16 := by
    rw [to_slice_mut_back_post, s2_post, Array.from_slice_val _ _ (by
      rw [s1_post, List.slice_length, Array.val_to_slice, hlen]; rfl), s1_post,
      Array.val_to_slice, List.slice_zero_j]
  rw [r_post1, ← hbytes]
  symm
  apply Array.asNat_eq_of_prefix' 8 bytes _ (by simp)
  · intro j hj
    simp only [Array.getElem!_Nat_eq, hlo, List.getElem!_eq_getElem?_getD, List.getElem?_take]
    simp only [UScalar.ofNatCore_val_eq] at hj
    simp [show j < 16 by simpa using hj]
  · intro j hj hj32
    exact hz j (by simpa using hj) (by simpa using hj32)

end HalfWidthScalar

/-- From `ρ' ≡ τ'·h (mod L)` for signed `ρ', τ'`: the magnitudes satisfy `ρ ≡ ±τ·h`, with `-`
exactly when the signs differ. -/
private theorem signed_rel (r t hv : ℕ) (sr st : Bool)
    (hcong : (if sr then -(r : ℤ) else r) ≡ (if st then -(t : ℤ) else t) * hv [ZMOD L]) :
    (xor sr st = false → r % L = t * hv % L) ∧ (xor sr st = true → (r + t * hv) % L = 0) := by
  have hpos : (0 : ℤ) ≤ L := by positivity
  have hplus : (r : ℤ) ≡ t * hv [ZMOD L] → r % L = t * hv % L := fun h => by
    unfold Int.ModEq at h; exact_mod_cast h
  have hminus : -(r : ℤ) ≡ t * hv [ZMOD L] → (r + t * hv) % L = 0 := fun h => by
    have hd : (L : ℤ) ∣ (r + t * hv : ℕ) := by
      have := h.dvd; push_cast; convert this using 1; ring
    exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast hd)
  cases sr <;> cases st <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_true,
    Bool.not_false, ite_true, ite_false, true_implies, Bool.false_eq_true,
    and_true, true_and, reduceCtorEq, IsEmpty.forall_iff] at hcong ⊢
  · exact hplus hcong
  · exact hminus (by simpa [neg_mul] using hcong.neg)
  · exact hminus hcong
  · exact hplus (by simpa [neg_mul] using hcong.neg)

namespace Scalar.Insts.Curve25519_dalekTraitsHEEADecomposition

/-- `heea_decompose h`, for `h < L`: `(ρ, τ, flip)` with `ρ < 2^127`, `0 < τ < 2^126`, and
`ρ ≡ τ·h (mod L)` if `flip` is clear, `ρ ≡ -τ·h (mod L)` if it is set. -/
@[step]
theorem heea_decompose_spec (h : Scalar) (hh : h.asNat < L) :
    heea_decompose h ⦃ (rho : HalfWidthScalar) (tau : HalfWidthScalar) (flip : Bool) =>
      rho.asNat < 2 ^ 127 ∧ 0 < tau.asNat ∧ tau.asNat < 2 ^ 126 ∧
        (flip = false → rho.asNat % L = tau.asNat * h.asNat % L) ∧
        (flip = true → (rho.asNat + tau.asNat * h.asNat) % L = 0) ⦄ := by
  unfold heea_decompose
  simp only [core.convert.IntoFrom.into]
  step with heea.I256.from_scalar_spec as ⟨v, hv, hvn⟩
  step with heea.curve25519_heea_vartime_spec v hvn (by rw [hv]; exact hh)
    as ⟨rho, tau, hrho, htau0, htau, hcong⟩
  rw [hv] at hcong
  rw [heea.I256.abs_val] at hrho htau0 htau
  have hrho' : rho.mag < 2 ^ 127 := by exact_mod_cast hrho
  have htau' : tau.mag < 2 ^ 126 := by exact_mod_cast htau
  have htau0' : 0 < tau.mag := by exact_mod_cast htau0
  have hcong' : (if rho.negative then -(rho.mag : ℤ) else rho.mag) ≡
      (if tau.negative then -(tau.mag : ℤ) else tau.mag) * h.asNat [ZMOD L] := hcong
  have hrel := signed_rel rho.mag tau.mag h.asNat rho.negative tau.negative hcong'
  -- making `ρ'` and `τ'` non-negative, and recording whether their signs differ
  have habs : ∀ (x : heea.I256) (f : Bool),
      (if x.negative = true then do
          let y ← heea.I256.Insts.CoreOpsArithNegI256.neg x
          ok (y, decide ¬f = true)
        else ok (x, f)) ⦃ (y : heea.I256) (g : Bool) =>
        y.mag = x.mag ∧ y.negative = false ∧ g = xor x.negative f ⦄ := by
    intro x f
    split
    · rename_i hxn
      step with heea.I256.neg_spec as ⟨y, _, hym, hyn⟩
      exact ⟨hym, hyn hxn, by rw [hxn]; cases f <;> rfl⟩
    · rename_i hxn
      simp only [Bool.not_eq_true] at hxn
      simp [hxn]
  step with heea.I256.lt_ZERO_spec as ⟨b, hb⟩
  subst hb
  step with habs rho false as ⟨rho1, flip, hrm, hrn, hflip⟩
  step with heea.I256.lt_ZERO_spec as ⟨b1, hb1⟩
  subst hb1
  step with habs tau flip as ⟨tau1, flip1, htm, htn, hflip1⟩
  step with HalfWidthScalar.from_positive_i256_spec rho1 hrn (by rw [hrm]; omega) as ⟨r, hr⟩
  step with HalfWidthScalar.from_positive_i256_spec tau1 htn (by rw [htm]; omega) as ⟨t, ht⟩
  rw [hr, ht, hrm, htm]
  have hx : flip1 = xor rho.negative tau.negative := by
    rw [hflip1, hflip]; cases rho.negative <;> cases tau.negative <;> rfl
  refine ⟨hrho', htau0', htau', fun hf => hrel.1 (hx ▸ hf), fun hf => hrel.2 (hx ▸ hf)⟩

end Scalar.Insts.Curve25519_dalekTraitsHEEADecomposition

end Curve25519Dalek.scalar
