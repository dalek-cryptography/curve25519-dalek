module
public import Curve25519Dalek.Funs
public import Proofs.Helpers.Safegcd32
public section

open Aeneas Aeneas.Std Result
open Safegcd

namespace Curve25519Dalek.backend.serial.u32.safegcd

theorem ROUNDS_val : ROUNDS.val = 20 := by
  unfold ROUNDS
  rfl

theorem RUN_val : RUN.val = 15 := by
  unfold RUN
  rfl

end Curve25519Dalek.backend.serial.u32.safegcd
