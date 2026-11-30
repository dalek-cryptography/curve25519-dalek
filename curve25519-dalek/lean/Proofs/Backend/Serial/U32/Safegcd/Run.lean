module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
import Proofs.Backend.Serial.U32.Safegcd.InnerStep
import Proofs.Backend.Serial.U32.Safegcd.Rounds
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u32.safegcd

/-- The loop of `run`: the steps that remain, on the state on words. -/
@[local step]
private theorem run_loop_spec (s : Inner) (i : U32) (hi : i.val ≤ 15) :
    run_loop s i ⦃ r => r.toW = InnerW.step^[15 - i.val] s.toW ⦄ := by
  have hR := RUN_val
  unfold run_loop
  apply loop.spec_decr_nat (measure := fun x => 15 - x.2.val)
    (inv := fun x => x.2.val ≤ 15 ∧
      InnerW.step^[15 - x.2.val] x.1.toW = InnerW.step^[15 - i.val] s.toW)
  · rintro ⟨s', i'⟩ ⟨hi', hinv⟩
    simp only at hi' hinv ⊢
    unfold run_loop.body
    by_cases h : i' < RUN
    · simp only [h, ↓reduceIte]
      step*
      have hk : 15 - i'.val = (15 - i1.val) + 1 := by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [← hinv, hk, Function.iterate_succ_apply, s1_post]
    · simp only [h, ↓reduceIte, WP.spec_ok]
      have hk : 15 - i'.val = 0 := by scalar_tac
      rw [← hinv, hk]
      rfl
  · exact ⟨hi, rfl⟩

/-- **A run of division steps is `runW`**: 15 steps of `InnerW.step` from the identity
matrix, whose rows are packed, each in one word as `u + 2 ^ 16 * v`. -/
@[step]
theorem run_spec (zeta hf g : U32) :
    run zeta hf g ⦃ r => r.toW = runW 15 15 zeta.bv hf.bv g.bv ⦄ := by
  unfold run
  step*
  have hinit : ({ zeta := zeta, hf := hf, g := g, uv := 1#u32, qr := 65536#u32 } :
      Inner).toW = ⟨zeta.bv, hf.bv, g.bv, pack 15 1 0, pack 15 0 1⟩ := by
    have h1 : pack 15 (1 : Word 32) 0 = 1#32 := by decide
    have h2 : pack 15 (0 : Word 32) 1 = 65536#32 := by decide
    rw [h1, h2]
    rfl
  rw [r_post, Nat.sub_zero, hinit]
  rfl

end Curve25519Dalek.backend.serial.u32.safegcd
