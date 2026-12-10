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

* Concrete `PartialMatching (⊤ : SimpleGraph (Fin 3))` insertion, erasure, extension, and
  `extensions` membership, plus `MatchingTree` negation involution and leaf evaluation on `Fin 3`.
* Non-vacuous instantiation of `CountTwo.exists_extension_canonTree_height_lt` at `n = 128`,
  `r = 1, ℓ = 1, s = 1`.
* Concrete 1-line `DMFrege` refutation of `Count₂(1)` via `DMFrege.countTwoHypotheses 0`.
* Concrete instantiation of the `d = 0` stretched-exponential lower bounds at `n = 256 ^ 2`
  (`2 ≤ proofSize L`), the polynomial `Frege` upper bound on `Count₂(3)`, and the depth-`2`
  `AC⁰`-Frege vs `Frege` separation.
-/

namespace CslibFrontierTests.Logics.Propositional.Frege.BoundedDepthCountTwo

open Cslib Cslib.Logic.PL Cslib.Logic.PL.CountTwo

example :
    let ρ₀ : PHP.PartialMatching (⊤ : SimpleGraph (Fin (2 * 1 + 1))) := .empty
    let ρ₁ := ρ₀.insertEdge 0 1 (by decide)
      (PHP.PartialMatching.empty_toFun _) (PHP.PartialMatching.empty_toFun _)
    ρ₁.size = 1 ∧ ρ₁.Extends ρ₀ ∧ ρ₁.eraseEdge 0 = ρ₀ ∧
      ρ₁ ∈ ρ₀.extensions 1 0 ∧ ρ₀ ∈ ρ₀.extensions 1 1 := by
  intro ρ₀ ρ₁
  have hsz : ρ₁.size = 1 := by
    rw [show ρ₁ = ρ₀.insertEdge 0 1 (by decide)
      (PHP.PartialMatching.empty_toFun _) (PHP.PartialMatching.empty_toFun _) from rfl,
      PHP.PartialMatching.size_insertEdge]
    simp [ρ₀]
  have hExt : ρ₁.Extends ρ₀ :=
    PHP.PartialMatching.extends_insertEdge (by decide)
      (PHP.PartialMatching.empty_toFun _) (PHP.PartialMatching.empty_toFun _)
  refine ⟨hsz, hExt, PHP.PartialMatching.eraseEdge_insertEdge _ (by decide) _ _,
    PHP.PartialMatching.mem_extensions_iff.mpr ⟨hExt, by omega⟩,
    PHP.PartialMatching.mem_extensions_iff.mpr ⟨.refl _, by simp [ρ₀]⟩⟩

example :
    let T : PHP.MatchingTree (Fin 3) := .queryVertex 0 fun u => .leaf (decide (u = 1))
    let ρ₁ := (PHP.PartialMatching.empty : PHP.PartialMatching (⊤ : SimpleGraph (Fin 3))).insertEdge
      0 1 (by decide) (PHP.PartialMatching.empty_toFun _) (PHP.PartialMatching.empty_toFun _)
    T.neg.neg = T ∧ PHP.MatchingTree.leaves ρ₁ T = [(ρ₁, true)] := by
  refine ⟨PHP.MatchingTree.neg_neg _, ?_⟩
  rw [PHP.MatchingTree.leaves_queryVertex_matched
    (PHP.PartialMatching.insertEdge_toFun_left _ (by decide) _ _)]
  simp

example :
    let ρ₀ : PHP.PartialMatching (⊤ : SimpleGraph (Fin (2 * 128 + 1))) := .empty
    let e01 := ρ₀.insertEdge 0 1 (by decide)
      (PHP.PartialMatching.empty_toFun _) (PHP.PartialMatching.empty_toFun _)
    ∃ ρ ∈ ρ₀.extensions 128 1, (PHP.canonTree [e01] ρ).height < 2 := by
  intro ρ₀ e01
  have hF : ∀ F ∈ ({[e01]} : Finset _), ∀ π ∈ F, π.size ≤ 1 := by
    intro F hF π hπ
    simp only [Finset.mem_singleton] at hF
    subst hF
    simp only [List.mem_singleton] at hπ
    subst hπ
    dsimp only [e01]
    rw [PHP.PartialMatching.size_insertEdge]
    simp [ρ₀]
  obtain ⟨ρ, hρ, hlt⟩ := CountTwo.exists_extension_canonTree_height_lt
    (ρ₀ := ρ₀) (ℓ := 1) (s := 1) (r := 1) hF (by simp) (by simp [ρ₀]) (by simp [ρ₀])
  exact ⟨ρ, hρ, hlt [e01] (Finset.mem_singleton_self _)⟩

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
