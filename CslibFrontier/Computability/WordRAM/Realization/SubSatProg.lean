/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic

/-!
# Saturating Natural Subtraction `Memory.Prog` Primitive

Provides `subSatProg`, a zero-memory-cost (`memoryCost = 0`) pure-register `Memory.Prog`
computing truncated natural subtraction `a - b` without Word-RAM underflow, together with its
`Memory.spec` characterization and frontier-bounded `RealizesBounded .exact` certificate.

## Main definitions

* `Cslib.WordRAM.Realization.subSatProg`: pure `Memory.Prog` computing `a - b` via a branch on
  `a < b`.

## Main results

* `Cslib.WordRAM.Realization.clientResult_subSatProg`: `subSatProg (a, b)` evaluates to truncated
  natural subtraction `a - b`.
* `Cslib.WordRAM.Realization.realizesBounded_subSat`: parameter-free `RealizesBounded .exact`
  (`¬ReadsWidth`) realization certificate for `subSatProg`.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure Cslib.DataStructure.Memory

/-- Saturating natural subtraction `a - b` in `Memory.Prog` without underflow. -/
def subSatProg : ℕ × ℕ → Memory.Prog ℕ
  | (a, b) => if a < b then pure 0 else pure (a - b)

/-- `subSatProg (a, b)` evaluates to truncated natural subtraction `a - b`. -/
@[simp] theorem clientResult_subSatProg (a b : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (subSatProg (a, b)) = a - b := by
  dsimp only [subSatProg]
  split_ifs with h
  · change 0 = a - b
    omega
  · rfl

/-- `subSatProg` leaves the memory state unchanged. -/
theorem clientState_subSatProg (p : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (subSatProg p) = s := by
  rcases p with ⟨a, b⟩
  dsimp only [subSatProg]
  split_ifs <;> rfl

/-- `subSatProg` issues zero memory operations. -/
@[simp] theorem memoryCost_subSatProg (p : ℕ × ℕ) (s : Memory.State) :
    memoryCost (subSatProg p) s = 0 := by
  rcases p with ⟨a, b⟩
  dsimp only [subSatProg]
  split_ifs <;> rfl

/-- `subSatProg` is unconditionally history-admissible at every word width `w`. -/
theorem validHistory_subSatProg {w : ℕ} (p : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (subSatProg p)) := by
  rcases p with ⟨a, b⟩
  dsimp only [subSatProg]
  split_ifs <;> trivial

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for `subSatProg`. -/
theorem realizesBounded_subSat :
    RealizesBounded .exact subSatProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  rcases d with ⟨a, b⟩
  dsimp only at *
  omega

end Cslib.WordRAM.Realization
