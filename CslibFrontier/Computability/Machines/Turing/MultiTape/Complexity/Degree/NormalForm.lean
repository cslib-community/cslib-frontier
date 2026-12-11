/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm

/-!
# Public tidy-machine normal forms for `ComputableInDegree`

Exposes tidy-machine extraction for `ComputableInDegree` certificates so downstream clients do not
need to import `MultiTape.Internal.NormalForm` directly.

## Main results

* `Turing.MultiTapeTM.ComputableInDegree.exists_tidyMachine`: normalize any `ComputableInDegree`
  certificate to a single tidy machine with degree-`d` time and space bounds.
* `Turing.MultiTapeTM.ComputableInDegree.exists_tidyLinear`: normalize a degree-`(1, e)`
  certificate to a single tidy machine with linear time and space bounds.
-/

public section

namespace Turing.MultiTapeTM.ComputableInDegree

variable {α β : Type*} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool}

/-- Normalize a `ComputableInDegree` certificate to a single tidy machine with degree-`d` time and
workspace bounds. -/
theorem exists_tidyMachine {f : α → β} {d e : ℕ}
    (h : ComputableInDegree f encIn encMid d e) :
    ∃ t s : α → ℕ, DegreeBounded (fun a => (encIn a).length) t d ∧
      DegreeBounded (fun a => (encIn a).length) s d ∧
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
        ∀ a, tm.ComputesTidilyInTimeAndSpace (encIn a) (encMid (f a)) (t a) (s a) :=
  Internal.NormalForm.degree h

/-- Normalize a degree-`(1, e)` certificate to a single tidy machine with linear time and
workspace bounds `c * (|encIn a| + 1)`. -/
theorem exists_tidyLinear {f : α → β} {e : ℕ}
    (h : ComputableInDegree f encIn encMid 1 e) :
    ∃ c : ℕ, ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
      ∀ a, tm.ComputesTidilyInTimeAndSpace (encIn a) (encMid (f a))
        (c * ((encIn a).length + 1)) (c * ((encIn a).length + 1)) :=
  Internal.NormalForm.linear h

end Turing.MultiTapeTM.ComputableInDegree
