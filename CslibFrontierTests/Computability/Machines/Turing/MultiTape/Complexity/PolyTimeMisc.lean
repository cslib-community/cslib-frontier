/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Digraph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RatList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RatSum
import Mathlib.Tactic.NormNum

/-!
# PolyTime Digraph, Rational List, and Rational Sum Tests

Ordinary-import boundary checks exercising:
* zero-step reflexive self-reachability (`boolMatGet_reachMat`) versus positive self-reachability
  (`boolMatGet_reachMatPos`) on a loopless 1-vertex digraph;
* cancellation in a rational list sum (`rat_listSum` on `[1/2, 1/3, -5/6] = 0`);
* an empty batch rational oracle reduction (`polyTimeOracleProgram_of_batchRat`).
-/

set_option linter.privateModule false

namespace Cslib.Complexity.PolyTime.Tests

open Cslib.Complexity Cslib.Complexity.PolyTime.Digraph Cslib.Complexity.PolyTime.RatList
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Loopless 1-vertex digraph: vertex `0` is reflexively self-reachable (`reachMat = true`),
but not positively self-reachable (`reachMatPos = false`). -/
private def looplessSingleton : DigraphInstance :=
  { n := 1, adj := fun _ _ => false }

example :
    boolMatGet 1 (reachMat 1 (adjacencyMatrix looplessSingleton.adj)) 0 0 = true ∧
    boolMatGet 1 (reachMatPos 1 (adjacencyMatrix looplessSingleton.adj)) 0 0 = false := by
  have h1 : boolMatGet 1 (reachMat 1 (adjacencyMatrix looplessSingleton.adj)) 0 0 = true :=
    (boolMatGet_reachMat looplessSingleton ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩).mpr .refl
  have h2 : boolMatGet 1 (reachMatPos 1 (adjacencyMatrix looplessSingleton.adj)) 0 0 ≠ true := by
    intro ht
    have htr :=
      (boolMatGet_reachMatPos looplessSingleton ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩).mp ht
    cases htr with
    | single h => simp [looplessSingleton] at h
    | tail _ h => simp [looplessSingleton] at h
  exact ⟨h1, Bool.eq_false_iff.mpr h2⟩

/-- Cancellation in a rational sum: `[1/2, 1/3, -5/6]` sums to `0`, and `rat_listSum` certifies
polynomial-time summation. -/
example : ([1 / 2, 1 / 3, -5 / 6] : List ℚ).sum = 0 := by
  norm_num

example : ComputableInPolyTime (List.sum : List ℚ → ℚ) (encList encRat) encRat :=
  rat_listSum

/-- Empty-batch oracle reduction: `queries = fun _ => []` with `bound = fun _ => 0` yields a valid
`PolyTimeOracleProgram` returning `0 : ℚ` against any oracle satisfying `AnswersRatBits`. -/
example (g : ℕ → ℚ) :
    PolyTimeOracleProgram encNat encRat (AnswersRatBits encNat g) (· = fun _ => (0 : ℚ)) :=
  polyTimeOracleProgram_of_batchRat
    (queries := fun _ : ℕ => ([] : List ℕ))
    (bound := fun _ : ℕ => 0)
    (combine := fun _ : ℕ × List ℚ => (0 : ℚ))
    (const []) (const 0) (const 0)
    (fun _ _ hb => by simp at hb)
    (fun _ => rfl)

/-- Total extension via `Decoder.nat` in `PolyTime.Extension`. -/
example :
    ∃ g : List Bool → ℕ, ComputableInPolyTime g encBits encNat ∧ ∀ n : ℕ, g (encNat n) = n :=
  exists_extension_of_decoder Decoder.nat id'

end Cslib.Complexity.PolyTime.Tests
