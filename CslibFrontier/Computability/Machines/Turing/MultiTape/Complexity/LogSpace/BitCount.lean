/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic

/-!
# Counting bits of a word in logarithmic space

A one-state finite-state transducer scans a bit word once and emits `true` for every occurrence of
a fixed target bit `b`, computing `fun w => w.count b` in unary in logarithmic space
(`Turing.MultiTapeTM.ComputableInLogSpace.bitsCount`).

## Main results

* `Turing.MultiTapeTM.ComputableInLogSpace.bitsCount`: counting occurrences of a bit in unary is
  computable in logarithmic space and registered with `fun_prop`.
-/

public section

namespace Turing.MultiTapeTM

@[simps q₀ step final]
private def countBitT (b : Bool) : Transducer Bool Unit where
  q₀ := ()
  step _ x := ((), if x == b then [true] else [])
  final _ := []
  length_step_le _ x := by cases x <;> cases b <;> simp
  length_final_le _ := by simp

private theorem countBitT_run (b : Bool) (w : List Bool) :
    (countBitT b).run () w = List.replicate (w.count b) true := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;> cases b <;> simp [Transducer.run_cons, ih, List.replicate_succ]

/-- Counting occurrences of a bit `b` in a bit word, in unary, is computable in logarithmic
space. -/
@[fun_prop]
theorem ComputableInLogSpace.bitsCount (b : Bool) :
    ComputableInLogSpace (fun w : List Bool => w.count b) encBits encUnary :=
  (countBitT b).computableInLogSpace fun w => (countBitT_run b w).symm

end Turing.MultiTapeTM
