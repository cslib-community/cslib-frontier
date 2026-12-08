/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Frege.BoundedDepthCountTwo

/-!
# Client tests for bounded-depth Frege lower bounds and Frege upper bounds on `Count₂`

Exercises the public interface of `CslibFrontier.Logics.Propositional.Frege.BoundedDepthCountTwo`
from a strict `module` client (ordinary `import`, no `import all`):

* Concrete `PartialGraphMatching` insertion, erasure, extension, and `extensions` membership on
  `Fin 3` (`n = 1`).
* Concrete `GraphMatchingTree` height, negation involution, and leaf evaluation on `Fin 3`.
* Concrete 1-line `DMFrege` refutation of `Count₂(1)` via `DMFrege.countTwoHypotheses 0`.
* Concrete instantiation of the `d = 0` stretched-exponential lower bounds at `n = 256 ^ 2`
  (`2 ≤ proofSize L`), the polynomial `Frege` upper bound on `Count₂(3)`, and the depth-`2`
  `AC⁰`-Frege vs `Frege` separation.
-/

namespace CslibFrontierTests.Logics.Propositional.Frege.BoundedDepthCountTwo

open Cslib Cslib.Logic.PL Cslib.Logic.PL.CountTwo

example :
    let ρ₀ : PartialGraphMatching (2 * 1 + 1) := .empty
    let ρ₁ := ρ₀.insertEdge 0 1 (by decide) rfl rfl
    ρ₀.freePairs = 1 ∧ ρ₁.size = 1 ∧ ρ₁.freePairs = 0 ∧
      ρ₁.Extends ρ₀ ∧ ρ₁.eraseEdge 0 = ρ₀ := by
  refine ⟨PartialGraphMatching.freePairs_empty, ?_, ?_, ?_, ?_⟩
  · simpa using PartialGraphMatching.size_insertEdge
      (PartialGraphMatching.empty : PartialGraphMatching (2 * 1 + 1))
      (u := 0) (v := 1) (by decide) rfl rfl
  · simpa using PartialGraphMatching.freePairs_insertEdge
      (PartialGraphMatching.empty : PartialGraphMatching (2 * 1 + 1))
      (u := 0) (v := 1) (by decide) rfl rfl
  · exact PartialGraphMatching.extends_insertEdge (by decide) rfl rfl
  · exact PartialGraphMatching.eraseEdge_insertEdge _ (by decide) rfl rfl

example :
    let ρ₀ : PartialGraphMatching (2 * 1 + 1) := .empty
    let ρ₁ := ρ₀.insertEdge 0 1 (by decide) rfl rfl
    ρ₁ ∈ ρ₀.extensions 0 ∧ ρ₀ ∈ ρ₀.extensions 1 := by
  refine ⟨PartialGraphMatching.mem_extensions_iff.mpr ⟨?_, ?_⟩,
    PartialGraphMatching.mem_extensions_iff.mpr ⟨.refl _, PartialGraphMatching.freePairs_empty⟩⟩
  · exact PartialGraphMatching.extends_insertEdge (by decide) rfl rfl
  · simpa using PartialGraphMatching.freePairs_insertEdge
      (PartialGraphMatching.empty : PartialGraphMatching (2 * 1 + 1))
      (u := 0) (v := 1) (by decide) rfl rfl

example :
    let T : GraphMatchingTree 3 := .queryVertex 0 fun u => .leaf (decide (u = 1))
    let ρ₁ := (PartialGraphMatching.empty : PartialGraphMatching 3).insertEdge
      0 1 (by decide) rfl rfl
    T.neg.neg = T ∧ GraphMatchingTree.leaves ρ₁ T = [(ρ₁, true)] := by
  refine ⟨GraphMatchingTree.neg_neg _, ?_⟩
  rw [GraphMatchingTree.leaves_queryVertex_matched
    (PartialGraphMatching.insertEdge_toFun_left _ (by decide) rfl rfl)]
  simp

example :
    ∃ L : List (PHP.DMFormula (CountEdge 1)),
      PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses 0) L ∧
      .or [] ∈ L ∧ PHP.DMFrege.proofSize L = 1 := by
  have hmem : PHP.DMFormula.or [] ∈ CountTwo.DMFrege.countTwoHypotheses 0 :=
    CountTwo.DMFrege.mem_countTwoHypotheses.mpr (Or.inl ⟨0, by simp [List.finRange]⟩)
  exact ⟨[.or []], .hyp .nil hmem, List.mem_cons_self .., by simp [PHP.DMFrege.proofSize]⟩

example (L : List (Frege.Formula (CountEdge (2 * 256 ^ 2 + 1))))
    (hproof : Frege.IsProof ((CNF.countTwo (2 * 256 ^ 2 + 1)).map Clause.toFormula) L)
    (href : ⊥ ∈ L) (hdepth : ∀ φ ∈ L, Frege.Formula.altDepth φ ≤ 0) :
    2 ^ (Nat.floor (((256 ^ 2 : ℕ) : ℝ) ^ (1 / (2 * 4 ^ 0 : ℝ))) / 256) ≤ Frege.proofSize L :=
  Frege.two_pow_le_symbolSize_of_countTwo_refutation hproof href hdepth (by decide)

example :
    (∃ L, Frege.IsProof ((CNF.countTwo 3).map Clause.toFormula) L ∧
      ⊥ ∈ L ∧ Frege.proofSize L ≤ Frege.countTwoFregeSizeBound 1) ∧
    PolynomiallyBounded Frege.countTwoFregeSizeBound ∧
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
      (∃ L, Frege.IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L ∧
        ⊥ ∈ L ∧ Frege.proofSize L ≤ s) →
      ∃ L', Frege.IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L' ∧
        ⊥ ∈ L' ∧ (∀ φ ∈ L', Frege.Formula.altDepth φ ≤ 2) ∧ Frege.proofSize L' ≤ f s :=
  ⟨Frege.exists_isProof_symbolSize_countTwo 1,
    Frege.polynomiallyBounded_countTwoFregeSizeBound,
    Frege.not_exists_polynomiallyBounded_bdFrege_simulates_countTwo 2⟩

end CslibFrontierTests.Logics.Propositional.Frege.BoundedDepthCountTwo
