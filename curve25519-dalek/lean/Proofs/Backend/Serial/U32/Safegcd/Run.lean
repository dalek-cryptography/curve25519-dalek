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
private theorem run_loop_spec (iter : core.ops.range.Range U32) (s : Inner)
    (hiter : iter.start.val ≤ iter.end.val) :
    run_loop iter s ⦃ r => r.toW = InnerW.step^[iter.end.val - iter.start.val] s.toW ⦄ := by
  unfold run_loop
  apply loop.spec_decr_nat (measure := fun (it, _) => it.end.val - it.start.val)
    (inv := fun (it, s') => it.end = iter.end ∧ it.start.val ≤ it.end.val ∧
      InnerW.step^[it.end.val - it.start.val] s'.toW =
        InnerW.step^[iter.end.val - iter.start.val] s.toW)
  · rintro ⟨it, s'⟩ ⟨hend, hle, hinv⟩
    unfold run_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec
        as ⟨o, it1, ho, hstart1, hend1⟩
      subst ho
      step as ⟨s1, hs1⟩
      have hk : it.end.val - it.start.val = (it1.end.val - it1.start.val) + 1 := by
        rw [hend1]
        scalar_tac
      refine ⟨hend1.trans hend, by rw [hend1]; scalar_tac, ?_, by rw [hend1]; scalar_tac⟩
      rw [← hinv, hk, Function.iterate_succ_apply, hs1]
    · have hs'' : it.start.val = it.end.val := Nat.le_antisymm hle (Nat.le_of_not_lt hlt)
      step with core.iter.range.IteratorRange.next_U32_none_spec as ⟨o, it1, ho, hit1⟩
      subst ho
      simp only [WP.spec_ok]
      rw [← hinv, hs'', Nat.sub_self]
      rfl
  · exact ⟨rfl, hiter, rfl⟩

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
  rw [r_post, hinit, RUN_val]
  rfl

end Curve25519Dalek.backend.serial.u32.safegcd
