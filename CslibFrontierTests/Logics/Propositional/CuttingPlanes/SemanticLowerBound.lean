/-
Copyright (c) 2026 Colin Wilkinson, Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Wilkinson, Alexey Cherepanov
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoring
import CslibFrontier.Logics.Propositional.CuttingPlanes.Interpolation
import CslibFrontier.Logics.Propositional.CuttingPlanes.Resolution
import CslibFrontier.Logics.Propositional.CuttingPlanes.SemanticLowerBound
import CslibFrontier.Logics.Propositional.LineProof.SemanticDerivation

set_option linter.privateModule false

/-!
# Tests for `CslibFrontier.Logics.Propositional.CuttingPlanes.SemanticLowerBound`

Concrete witnesses exercising:

* `IsSemanticRefutation.exists_monRealDAG_optInt` on a 3-line semantic cutting planes refutation
  over infinite private variable types `Y = ℕ` and `Z = ℕ` (confirming no finiteness hypothesis is
  required), yielding a `MonRealDAG 1 (WithBot ℤ)` with `D.binCount ≤ 3` strictly separating
  `![true]` from `![false]`;
* paired non-vacuity and nontrivial lower bound (`16 ≤ k`) at `t = 1` for
  `two_pow_le_of_isSemanticRefutation_ineq_cliqueColoring`, constructing an actual semantic
  refutation via `LineProof.toSemanticRefutation`;
* concrete cubic-bound instantiation (`edgeCount (rpN t) ^ 3`) of
  `not_exists_polynomiallyBounded_isSemanticRefutation_cliqueColoring`;
* instantiation of `exists_isSemanticRefutation_not_exists_monRealDAG_of_nonmonotone` at
  `WithBot ℤ`.
-/

namespace CslibFrontierTests.CuttingPlanesSemanticLowerBound

open Cslib Cslib.BitString.Graph Cslib.Logic.PL Cslib.Logic.PL.CuttingPlanes

/-- Concrete 3-line semantic Cutting Planes refutation over infinite private types `Y = ℕ` and
`Z = ℕ` (`2 * x₀ ≥ 1` and `-3 * x₀ ≥ 0` semantically imply `Ineq.contra`), producing a
`MonRealDAG 1 (WithBot ℤ)` with `D.binCount ≤ 3` strictly separating `![true]` from `![false]`. -/
example :
    ∃ D : MonRealDAG 1 (WithBot ℤ),
      D.binCount ≤ 3 ∧ ((0 : ℤ) : WithBot ℤ) ≤ D.eval ![true] ∧
        ¬ ((0 : ℤ) : WithBot ℤ) ≤ D.eval ![false] := by
  let E₀ : Ineq (Fin 1 ⊕ ℕ) := ⟨Finsupp.single (.inl 0) 2, 1⟩
  let F₀ : Ineq (Fin 1 ⊕ ℕ) := ⟨Finsupp.single (.inl 0) (-3), 0⟩
  let I : Fin 3 → Ineq (Fin 1 ⊕ (ℕ ⊕ ℕ))
    | ⟨0, _⟩ => E₀.relabel (Sum.map id Sum.inl)
    | ⟨1, _⟩ => F₀.relabel (Sum.map id Sum.inr)
    | ⟨2, _⟩ => Ineq.contra
  have hsem : IsSemanticRefutation
      (SemanticDerivation.initSets
        ((fun E : Ineq (Fin 1 ⊕ ℕ) => {σ | E.Holds σ}) '' {E₀})
        ((fun F : Ineq (Fin 1 ⊕ ℕ) => {σ | F.Holds σ}) '' {F₀}))
      (fun j => {σ | (I j).Holds σ}) := by
    refine ⟨fun j => ?_, ⟨2, by decide⟩, Set.eq_empty_iff_forall_notMem.2 Ineq.not_holds_contra⟩
    match j with
    | ⟨0, _⟩ =>
      exact Or.inl (Or.inl ⟨{σ | E₀.Holds σ}, ⟨E₀, rfl, rfl⟩, (setOf_holds_relabel_inl E₀).symm⟩)
    | ⟨1, _⟩ =>
      exact Or.inl (Or.inr ⟨{σ | F₀.Holds σ}, ⟨F₀, rfl, rfl⟩, (setOf_holds_relabel_inr F₀).symm⟩)
    | ⟨2, _⟩ =>
      refine Or.inr (Or.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide +revert, by decide +revert,
        ?_⟩)
      rintro σ ⟨h0, h1⟩
      have h0' : E₀.Holds (σ ∘ Sum.map id Sum.inl) := by
        simpa [I, setOf_holds_relabel_inl, SemanticDerivation.leftCylinder] using h0
      have h1' : F₀.Holds (σ ∘ Sum.map id Sum.inr) := by
        simpa [I, setOf_holds_relabel_inr, SemanticDerivation.rightCylinder] using h1
      dsimp only [E₀, F₀] at h0' h1'
      rw [Ineq.Holds, Ineq.lhs_mk_single] at h0' h1'
      dsimp only [Function.comp_apply, Sum.map_inl, id_eq] at h0' h1'
      cases hb : σ (.inl 0) <;> rw [hb] at h0' h1' <;>
        simp only [Bool.toInt_false, Bool.toInt_true] at h0' h1' <;> omega
  have hpos : ∀ E ∈ ({E₀} : Set (Ineq (Fin 1 ⊕ ℕ))), ∀ i : Fin 1, 0 ≤ E.coeff (.inl i) := by
    rintro _ rfl i
    fin_cases i
    simp [E₀]
  have hunit : ∀ E ∈ ({E₀} : Set (Ineq (Fin 1 ⊕ ℕ))), ∀ i₁ i₂ : Fin 1,
      E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂ :=
    fun _ _ i₁ i₂ _ _ => Subsingleton.elim i₁ i₂
  obtain ⟨D, hbin, hA, hB⟩ := IsSemanticRefutation.exists_monRealDAG_optInt hsem hpos hunit
  refine ⟨D, hbin, hA ![true] (fun _ => false) ?_, hB ![false] (fun _ => false) ?_⟩
  · rintro _ rfl
    dsimp only [E₀]
    rw [Ineq.Holds, Ineq.lhs_mk_single]
    decide
  · rintro _ rfl
    dsimp only [F₀]
    rw [Ineq.Holds, Ineq.lhs_mk_single]
    decide

/-- Paired non-vacuity and nontrivial lower bound at `t = 1`: there exists a canonical semantic
Cutting Planes refutation of `(CNF.clique (rpN 1) (rpK 1)).toIneqs` and
`(CNF.coloring (rpN 1) (rpK 1 - 1)).toIneqs`, and every such refutation has `16 ≤ k` lines. -/
example :
    ∃ (k : ℕ)
      (I : Fin k → Ineq (Fin (edgeCount (rpN 1)) ⊕
        (Fin (rpK 1) × Fin (rpN 1) ⊕ Fin (rpN 1) × Fin (rpK 1 - 1)))),
      IsSemanticRefutation
        (SemanticDerivation.initSets
          ((fun E => {σ | E.Holds σ}) '' (CNF.clique (rpN 1) (rpK 1)).toIneqs)
          ((fun F => {σ | F.Holds σ}) '' (CNF.coloring (rpN 1) (rpK 1 - 1)).toIneqs))
        (fun j => {σ | (I j).Holds σ}) ∧ 16 ≤ k := by
  have hk : rpK 1 - 1 < rpK 1 := by decide
  obtain ⟨_, ls, hls, hc, -⟩ := exists_refutableInSize_iff_not_satisfiable.2
    (CNF.not_satisfiable_cliqueColoring (n := rpN 1) hk)
  rw [CNF.cliqueColoring, CNF.toIneqs_appendShared] at hls
  have hsem := (isProof_iff_lineProof.1 hls).toSemanticRefutation
    (models := fun J => {σ | J.Holds σ})
    (init := SemanticDerivation.initSets
      ((fun E => {σ | E.Holds σ}) '' (CNF.clique (rpN 1) (rpK 1)).toIneqs)
      ((fun F => {σ | F.Holds σ}) '' (CNF.coloring (rpN 1) (rpK 1 - 1)).toIneqs))
    (fun J hJ => by
      rcases hJ with ⟨E, hE, rfl⟩ | ⟨F, hF, rfl⟩
      · exact Or.inl ⟨_, ⟨E, hE, rfl⟩, (setOf_holds_relabel_inl E).symm⟩
      · exact Or.inr ⟨_, ⟨F, hF, rfl⟩, (setOf_holds_relabel_inr F).symm⟩)
    (fun _ hr => rules_premises_length_le hr)
    (fun _ hr _ hp => rules_sound hr hp)
    hc Ineq.not_holds_contra
  exact ⟨ls.reverse.length, fun j => ls.reverse[j], hsem,
    two_pow_le_of_isSemanticRefutation_ineq_cliqueColoring le_rfl hsem⟩

/-- No cubic function `edgeCount (rpN t) ^ 3` upper-bounds semantic Cutting Planes refutation line
count on `CNF.clique` vs. `CNF.coloring`. -/
example :
    ¬ ∀ t ≥ 1,
      ∃ (k : ℕ)
        (I : Fin k → Ineq (Fin (edgeCount (rpN t)) ⊕
          (Fin (rpK t) × Fin (rpN t) ⊕ Fin (rpN t) × Fin (rpK t - 1)))),
        k ≤ edgeCount (rpN t) ^ 3 ∧
        IsSemanticRefutation
          (SemanticDerivation.initSets
            ((fun E => {σ | E.Holds σ}) '' (CNF.clique (rpN t) (rpK t)).toIneqs)
            ((fun F => {σ | F.Holds σ}) '' (CNF.coloring (rpN t) (rpK t - 1)).toIneqs))
          (fun j => {σ | (I j).Holds σ}) := fun h =>
  not_exists_polynomiallyBounded_isSemanticRefutation_cliqueColoring
    ⟨fun m => m ^ 3, ⟨3, Filter.Eventually.of_forall fun _ => le_rfl⟩, h⟩

/-- Concrete non-monotonicity obstruction instantiated at `V = WithBot ℤ` and threshold `0`. -/
example :
    ∃ (ΓA ΓB : Set (Ineq (Fin 1 ⊕ Empty))) (I : Fin 3 → Ineq (Fin 1 ⊕ (Empty ⊕ Empty))),
      IsSemanticRefutation
        (SemanticDerivation.initSets
          ((fun E => {σ | E.Holds σ}) '' ΓA)
          ((fun F => {σ | F.Holds σ}) '' ΓB))
        (fun j => {σ | (I j).Holds σ}) ∧
      ∀ (D : MonRealDAG 1 (WithBot ℤ)),
        ¬ ((∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → ((0 : ℤ) : WithBot ℤ) ≤ D.eval u) ∧
           (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) → ¬ ((0 : ℤ) : WithBot ℤ) ≤ D.eval v)) := by
  obtain ⟨ΓA, ΓB, I, -, hsem, -, -, hno⟩ :=
    exists_isSemanticRefutation_not_exists_monRealDAG_of_nonmonotone
  exact ⟨ΓA, ΓB, I, hsem, fun D => hno (WithBot ℤ) D ((0 : ℤ) : WithBot ℤ)⟩

end CslibFrontierTests.CuttingPlanesSemanticLowerBound
