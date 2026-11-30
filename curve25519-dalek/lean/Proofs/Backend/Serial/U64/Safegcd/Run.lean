module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd
import Proofs.Backend.Serial.U64.Safegcd.InnerStep
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u64.safegcd

/-- The loop of `run`: the steps that remain, on the state on words. -/
@[local step]
private theorem run_loop_spec (N : U32) (s : Inner) (i : U32) (hi : i.val ≤ N.val) :
    run_loop N s i ⦃ r => r.toW = InnerW.step^[N.val - i.val] s.toW ⦄ := by
  unfold run_loop
  apply loop.spec_decr_nat (measure := fun x => N.val - x.2.val)
    (inv := fun x => x.2.val ≤ N.val ∧
      InnerW.step^[N.val - x.2.val] x.1.toW = InnerW.step^[N.val - i.val] s.toW)
  · rintro ⟨s', i'⟩ ⟨hi', hinv⟩
    simp only at hi' hinv ⊢
    unfold run_loop.body
    by_cases h : i' < N
    · simp only [h, ↓reduceIte]
      step*
      have hk : N.val - i'.val = (N.val - i1.val) + 1 := by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [← hinv, hk, Function.iterate_succ_apply, s1_post]
    · simp only [h, ↓reduceIte, WP.spec_ok]
      have hk : N.val - i'.val = 0 := by scalar_tac
      rw [← hinv, hk]
      rfl
  · exact ⟨hi, rfl⟩

/-- **A run of division steps is `runW`**: `N` steps of `InnerW.step` from the identity
matrix, whose rows are packed, each in one word as `u + 2 ^ 32 * v`. -/
@[step]
theorem run_spec (N : U32) (zeta hf g : U64) :
    run N zeta hf g ⦃ r => r.toW = runW 31 N.val zeta.bv hf.bv g.bv ⦄ := by
  unfold run
  step*
  have hinit : ({ zeta := zeta, hf := hf, g := g, uv := 1#u64, qr := 4294967296#u64 } :
      Inner).toW = ⟨zeta.bv, hf.bv, g.bv, pack 31 1 0, pack 31 0 1⟩ := by
    have h1 : pack 31 (1 : Word 64) 0 = 1#64 := by decide
    have h2 : pack 31 (0 : Word 64) 1 = 4294967296#64 := by decide
    rw [h1, h2]
    rfl
  rw [r_post, Nat.sub_zero, hinit]
  rfl

end Curve25519Dalek.backend.serial.u64.safegcd
