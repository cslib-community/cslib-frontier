/-
Copyright (c) 2026 Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Cherepanov
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthThreeConjecture
public import CslibFrontier.Computability.Complexity.Classes.P

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.DepthThreeConjecture`

Concrete non-vacuity witnesses for depth-3 unbounded-fan-in circuits under `Unbounded.andOrCost`,
membership of a concrete language in polynomial-size depth-3 circuits, and interaction of
`DepthThreeStronglyExpForP` with `exists_not_polySizeDepthThree`.
-/

@[expose] public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.DepthThreeConjecture

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM Cslib.Complexity

/-- Concrete 2-input `AND` gate over `Unbounded.signature`. -/
def unbAnd2 : Circuit Unbounded.signature 2 1 :=
  Circuit.oneGate (Unbounded.Op.and 2) id

/-- `unbAnd2` has `andOrCost`-depth at most 3 and evaluates to `x 0 && x 1`. -/
example :
    unbAnd2.depthWith Unbounded.andOrCost ≤ 3 ∧
    unbAnd2.eval Unbounded.interpretation ![true, true] 0 = true ∧
    unbAnd2.eval Unbounded.interpretation ![true, false] 0 = false := by
  refine ⟨?_, ?_, ?_⟩
  · simp [unbAnd2, Circuit.depthWith_oneGate, Unbounded.andOrCost]
  · simp [unbAnd2, Circuit.eval_oneGate, Unbounded.interpretation]
  · simp [unbAnd2, Circuit.eval_oneGate, Unbounded.interpretation]

/-- The class of languages with polynomial-size depth-3 circuits is non-empty (witnessed by the
constant-false language). -/
example :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
      ∃ C : Circuit Unbounded.signature n 1,
        C.Computes Unbounded.interpretation
          (single ((Language.ofSlices (fun _ _ => false)).slice n)) ∧
        C.depthWith Unbounded.andOrCost ≤ 3 ∧
        C.size ≤ s n := by
  refine ⟨fun _ => 1, polynomiallyBounded_iff_le.2 ⟨1, 0, fun _ => by simp⟩, fun n => ?_⟩
  let C : Circuit Unbounded.signature n 1 :=
    Circuit.oneGate (Unbounded.Op.or 0) Fin.elim0
  refine ⟨C, fun x => ?_, ?_, ?_⟩
  · funext i
    fin_cases i
    simp [C, Circuit.eval_oneGate, Unbounded.interpretation, single]
  · simp [C, Circuit.depthWith_oneGate, Unbounded.andOrCost]
  · simp [C, Circuit.size_oneGate]

/-- Sanity check that `DepthThreeStronglyExpForP` yields a language in `P` outside polynomial-size
depth-3 circuits. -/
example : DepthThreeStronglyExpForP → ∃ L, (L : Set (List Bool)) ∈ P encBits := by
  intro h
  obtain ⟨L, hLP, _⟩ := DepthThreeStronglyExpForP.exists_not_polySizeDepthThree h
  exact ⟨L, hLP⟩

end CslibFrontierTests.Computability.Circuit.Boolean.DepthThreeConjecture
