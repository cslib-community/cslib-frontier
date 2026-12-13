/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Frege.BoundedDepthCountTwo
import CslibFrontier.Logics.Propositional.Frege.BoundedDepthPHP
import CslibFrontier.Logics.Propositional.Frege.BoundedDepthTseitin
import CslibFrontier.Logics.Propositional.Frege.MatchingTree
import CslibFrontier.Logics.Propositional.Frege.PHPSwitching
import Mathlib.Tactic.NormNum

/-! # Tests for bounded-depth Frege lower bounds, matching trees, and PHP -/

set_option linter.privateModule false

/-! ## Logics/Propositional/Frege/BoundedDepthPHP.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Frege.BoundedDepthPHP

open Cslib.Logic.PL
open Cslib.Logic.PL.PHP

/-! ### Boundary tightness on `PHP^1_0` (`n = 0, d = 0`) -/

/-- Concrete 1-line `DMFrege` refutation of `PHP^1_0`: `proofSize = 1` matches the lower bound
`2 ^ (⌊0 ^ (1 / 2)⌋ / 64) = 1`. -/
example :
    ∃ L : List (DMFormula (Fin 1 × Fin 0)),
      DMFrege.IsProof ((CNF.pigeonhole 1 0).map DMFormula.ofClause) L ∧
      .or [] ∈ L ∧ (∀ f ∈ L, f.depth ≤ 0) ∧
      2 ^ (Nat.floor ((0 : ℝ) ^ (1 / (2 * 4 ^ 0 : ℝ))) / 64) ≤ DMFrege.proofSize L ∧
      DMFrege.proofSize L = 1 := by
  have hmem : DMFormula.ofClause (CNF.pigeonClause (m := 1) 0 0) ∈
      (CNF.pigeonhole 1 0).map DMFormula.ofClause :=
    List.mem_map_of_mem (CNF.mem_pigeonhole.mpr (Or.inl ⟨0, rfl⟩))
  have hnil : DMFormula.ofClause (CNF.pigeonClause (m := 1) 0 0) = .or [] := rfl
  rw [hnil] at hmem
  refine ⟨[.or []], .hyp .nil hmem, List.mem_cons_self .., fun f hf => ?_, ?_, ?_⟩
  · simp only [List.mem_singleton] at hf
    subst hf
    simp
  · simpa using DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation (d := 0)
      (.hyp .nil hmem) (List.mem_cons_self ..) fun f hf => by
        simp only [List.mem_singleton] at hf
        subst hf
        simp
  · simp [DMFrege.proofSize]

/-- Concrete 1-line `Frege` refutation of `PHP^1_0`: `Frege.proofSize = 1` matches the lower bound
at `n = 0, d = 0`. -/
example :
    ∃ L : List (Frege.Formula (Fin 1 × Fin 0)),
      Frege.IsProof ((CNF.pigeonhole 1 0).map Clause.toFormula) L ∧
      ⊥ ∈ L ∧ (∀ φ ∈ L, Frege.Formula.altDepth φ ≤ 0) ∧
      2 ^ (Nat.floor ((0 : ℝ) ^ (1 / (2 * 4 ^ 0 : ℝ))) / 64) ≤ Frege.proofSize L ∧
      Frege.proofSize L = 1 := by
  have hmem : Clause.toFormula (CNF.pigeonClause (m := 1) 0 0) ∈
      (CNF.pigeonhole 1 0).map Clause.toFormula :=
    List.mem_map_of_mem (CNF.mem_pigeonhole.mpr (Or.inl ⟨0, rfl⟩))
  have hbot : Clause.toFormula (CNF.pigeonClause (m := 1) 0 0) = ⊥ := rfl
  rw [hbot] at hmem
  have hdep : ∀ φ ∈ [(⊥ : Frege.Formula (Fin 1 × Fin 0))], Frege.Formula.altDepth φ ≤ 0 := by
    intro φ hφ
    simp only [List.mem_singleton] at hφ
    subst hφ
    simp [Frege.Formula.altDepth]
  refine ⟨[⊥], .hyp .nil hmem, List.mem_cons_self .., hdep, ?_, ?_⟩
  · simpa using Frege.two_pow_le_proofSize_of_pigeonhole_refutation
      (.hyp .nil hmem) (List.mem_cons_self ..) hdep
  · simp [Frege.proofSize, Proposition.size]

/-! ### Concrete multi-step `DMFrege` refutation of `PHP^2_1` (`n = 1, d = 1`) -/

/-- Explicit depth-1 `DMFrege` refutation of `PHP^2_1` using `hyp` and two `cut` steps, and its
soundness witness (`¬ (CNF.pigeonhole 2 1).Satisfiable`). -/
example :
    ∃ L : List (DMFormula (Fin 2 × Fin 1)),
      DMFrege.IsProof ((CNF.pigeonhole 2 1).map DMFormula.ofClause) L ∧
      .or [] ∈ L ∧ (∀ f ∈ L, f.depth ≤ 1) ∧
      ¬ (CNF.pigeonhole 2 1).Satisfiable := by
  let Γ := (CNF.pigeonhole 2 1).map DMFormula.ofClause
  have hp0 : DMFormula.or [.lit ((0 : Fin 2), (0 : Fin 1)) true] ∈ Γ :=
    List.mem_map_of_mem (CNF.mem_pigeonhole.mpr (Or.inl ⟨0, rfl⟩))
  have hp1 : DMFormula.or [.lit ((1 : Fin 2), (0 : Fin 1)) true] ∈ Γ :=
    List.mem_map_of_mem (CNF.mem_pigeonhole.mpr (Or.inl ⟨1, rfl⟩))
  have hh01 :
      DMFormula.or [.lit ((0 : Fin 2), (0 : Fin 1)) false,
        .lit ((1 : Fin 2), (0 : Fin 1)) false] ∈ Γ :=
    List.mem_map_of_mem (CNF.mem_pigeonhole.mpr (Or.inr ⟨0, 1, 0, by decide, rfl⟩))
  let L₁ : List (DMFormula (Fin 2 × Fin 1)) := [.or [.lit (0, 0) true]]
  let L₂ := .or [.lit (1, 0) true] :: L₁
  let L₃ := .or [.lit (0, 0) false, .lit (1, 0) false] :: L₂
  let L₄ := .or [.lit (1, 0) false] :: L₃
  let L₅ := .or [] :: L₄
  have h1 : DMFrege.IsProof Γ L₁ := .hyp .nil hp0
  have h2 : DMFrege.IsProof Γ L₂ := .hyp h1 hp1
  have h3 : DMFrege.IsProof Γ L₃ := .hyp h2 hh01
  have h4 : DMFrege.IsProof Γ L₄ := by
    have hcut := DMFrege.IsProof.cut h3
      (a := .lit ((0 : Fin 2), (0 : Fin 1)) true) (fs := [])
      (gs := [.lit ((1 : Fin 2), (0 : Fin 1)) false]) (by simp [L₃, L₂, L₁]) (by simp [L₃])
    simpa [L₄] using hcut
  have h5 : DMFrege.IsProof Γ L₅ := by
    have hcut := DMFrege.IsProof.cut h4
      (a := .lit ((1 : Fin 2), (0 : Fin 1)) true) (fs := []) (gs := [])
      (by simp [L₄, L₃, L₂]) (by simp [L₄])
    simpa [L₅] using hcut
  have hdep : ∀ f ∈ L₅, f.depth ≤ 1 := by
    intro f hf
    simp only [L₅, L₄, L₃, L₂, L₁, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · simp
    · exact DMFormula.depth_or_le fun g hg => by
        simp only [List.mem_singleton] at hg
        subst hg
        simp
    · exact DMFormula.depth_or_le fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> simp
    · exact DMFormula.depth_or_le fun g hg => by
        simp only [List.mem_singleton] at hg
        subst hg
        simp
    · exact DMFormula.depth_or_le fun g hg => by
        simp only [List.mem_singleton] at hg
        subst hg
        simp
  refine ⟨L₅, h5, List.mem_cons_self .., hdep, fun ⟨σ, hσ⟩ => ?_⟩
  have hΓ : ∀ γ ∈ Γ, γ.eval σ = true := by
    intro γ hγ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hγ
    rw [DMFormula.eval_ofClause]
    exact List.all_eq_true.mp hσ c hc
  have hbot := h5.eval hΓ (.or []) (List.mem_cons_self ..)
  simp at hbot

/-! ### `DMFrege` structural rules & `Formula.toDM` faithfulness -/

/-- Exercise `excludedMiddle`, `orUnmerge`, `orMerge`, `weaken`, and `andIntro` with
`IsProof.eval`. -/
example (σ : Fin 1 → Bool) :
    let a : DMFormula (Fin 1) := .lit 0 true
    (DMFormula.or [.and [a], a.neg]).eval σ = true := by
  intro a
  let L₁ : List (DMFormula (Fin 1)) := [.or [a, a.neg]]
  let L₂ := .or [.or [a], a.neg] :: L₁
  let L₃ := .or [a, a.neg] :: L₂
  let L₄ := .or [.and [a], a.neg] :: L₃
  have h1 : DMFrege.IsProof [] L₁ := .excludedMiddle a .nil
  have h2 : DMFrege.IsProof [] L₂ :=
    .orUnmerge (fs₁ := []) (fs₂ := [a]) (fs₃ := [a.neg]) h1 (List.mem_cons_self ..)
  have h3 : DMFrege.IsProof [] L₃ :=
    .orMerge (fs₁ := []) (fs₂ := [a]) (fs₃ := [a.neg]) h2 (List.mem_cons_self ..)
  have h4 : DMFrege.IsProof [] L₄ :=
    .andIntro (fs := [a.neg]) (gs := [a]) h3 fun g hg => by
      simp only [List.mem_singleton] at hg
      subst hg
      exact List.mem_cons_self ..
  exact h4.eval (fun _ h => by cases h) _ (List.mem_cons_self ..)

/-- Every clause of `PHP^{n+1}_n` has constant alternation depth `≤ 1` under both
`DMFormula.ofClause` and `Clause.toFormula`, and `Formula.toDM` preserves Boolean evaluation. -/
example (n : ℕ) (c : Clause (Fin (n + 1) × Fin n)) (σ : Fin (n + 1) × Fin n → Bool) :
    (DMFormula.ofClause c).depth ≤ 1 ∧
    Frege.Formula.altDepth (Clause.toFormula c) ≤ 1 ∧
    (Frege.Formula.toDM (Clause.toFormula c)).eval σ = (Clause.toFormula c).eval σ :=
  ⟨DMFormula.depth_ofClause_le c, Frege.Formula.altDepth_toFormula_clause_le c,
    Frege.Formula.eval_toDM σ _⟩

/-! ### Non-trivial stretched-exponential lower bound at `d = 0, n = 4096` -/

/-- At `d = 0` and `n = 4096 = 64 ^ 2`, the stretched-exponential lower bound gives `2 ≤ proofSize`
for both `DMFrege` and `Frege` depth-`0` refutations of `PHP^{4097}_{4096}`. -/
example :
    (∀ L : List (DMFormula (Fin 4097 × Fin 4096)),
      DMFrege.IsProof ((CNF.pigeonhole 4097 4096).map DMFormula.ofClause) L →
      .or [] ∈ L → (∀ f ∈ L, f.depth ≤ 0) → 2 ≤ DMFrege.proofSize L) ∧
    (∀ L : List (Frege.Formula (Fin 4097 × Fin 4096)),
      Frege.IsProof ((CNF.pigeonhole 4097 4096).map Clause.toFormula) L →
      ⊥ ∈ L → (∀ φ ∈ L, Frege.Formula.altDepth φ ≤ 0) → 2 ≤ Frege.proofSize L) := by
  have hbase : 2 ≤ 2 ^ (Nat.floor ((4096 : ℝ) ^ (1 / (2 * 4 ^ 0 : ℝ))) / 64) := by
    have h64 : (64 : ℝ) ≤ (4096 : ℝ) ^ (1 / (2 * 4 ^ 0 : ℝ)) := by
      rw [show (1 / (2 * 4 ^ 0 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
        Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    have hfl : 64 ≤ Nat.floor ((4096 : ℝ) ^ (1 / (2 * 4 ^ 0 : ℝ))) := Nat.le_floor h64
    have hdiv : 1 ≤ Nat.floor ((4096 : ℝ) ^ (1 / (2 * 4 ^ 0 : ℝ))) / 64 :=
      Nat.div_pos hfl (by omega)
    exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by omega) hdiv)
  exact ⟨fun L hproof href hdep =>
      hbase.trans (DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation hproof href hdep),
    fun L hproof href hdep =>
      hbase.trans (Frege.two_pow_le_proofSize_of_pigeonhole_refutation hproof href hdep)⟩

end CslibFrontierTests.Logics.Propositional.Frege.BoundedDepthPHP
end

/-! ## Logics/Propositional/Frege/BoundedDepthCountTwo.lean -/

section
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
end

/-! ## Logics/Propositional/Frege/BoundedDepthTseitin.lean -/

section
namespace Merged.BoundedDepthTseitin

open Finset Cslib.Logic.PL Cslib.Logic.PL.Tseitin Cslib.Logic.PL.Frege

/-- Concrete `3 × 3` (`n = 1`) 2D grid defining equation, degree, charge, width-`≤ 4`, polynomial
clause-count bound via `CNF.length_tseitinFormula_le`, and unsatisfiability checks. -/
example :
    gridTseitinCNF 1 = CNF.tseitinFormula (gridEnds 3) (gridCharge 1) ∧
    (∀ n, (gridTseitinCNF n).length ≤ 16 * (2 * n + 1) ^ 2) ∧
    (gridTseitinCNF 1).length ≤ 144 ∧
    (∀ v : GridVertex 3, (Cslib.Multigraph.incidence (gridEnds 3) v).card ≤ 4) ∧
    Cslib.parityOn Finset.univ (gridCharge 1) = true ∧
    ¬ (gridTseitinCNF 1).Satisfiable ∧
    (∀ c ∈ gridTseitinCNF 1, c.length ≤ 4) := by
  have hlen : ∀ n, (gridTseitinCNF n).length ≤ 16 * (2 * n + 1) ^ 2 := fun n => by
    have h := CNF.length_tseitinFormula_le (χ := gridCharge n)
      (card_incidence_gridEnds_le (2 * n + 1))
    have hcard : Fintype.card (GridVertex (2 * n + 1)) * 2 ^ 4 = 16 * (2 * n + 1) ^ 2 := by
      simp only [GridVertex, Fintype.card_prod, Fintype.card_fin, sq]
      change (2 * n + 1) * (2 * n + 1) * 16 = 16 * ((2 * n + 1) * (2 * n + 1))
      ac_rfl
    exact h.trans_eq hcard
  exact ⟨rfl, hlen, hlen 1, card_incidence_gridEnds_le 3, parityOn_gridCharge 1,
    not_satisfiable_gridTseitinCNF 1, fun _ hc => width_le_four_gridTseitinCNF hc⟩

/-- Concrete degree-3 vertex-split 2-layer `3 × 3` (`n = 1`) grid defining equation, degree,
charge, `3-CNF` width-`≤ 3`, polynomial clause-count bound via `CNF.length_tseitinFormula_le`, and
unsatisfiability checks. -/
example :
    grid3TseitinCNF 1 = CNF.tseitinFormula (grid3Ends 3) (grid3Charge 1) ∧
    (∀ n, (grid3TseitinCNF n).length ≤ 16 * (2 * n + 1) ^ 2) ∧
    (grid3TseitinCNF 1).length ≤ 144 ∧
    (∀ v : Grid3Vertex 3, (Cslib.Multigraph.incidence (grid3Ends 3) v).card ≤ 3) ∧
    Cslib.parityOn Finset.univ (grid3Charge 1) = true ∧
    ¬ (grid3TseitinCNF 1).Satisfiable ∧
    (∀ c ∈ grid3TseitinCNF 1, c.length ≤ 3) := by
  have hlen : ∀ n, (grid3TseitinCNF n).length ≤ 16 * (2 * n + 1) ^ 2 := fun n => by
    have h := CNF.length_tseitinFormula_le (χ := grid3Charge n)
      (card_incidence_grid3Ends_le (2 * n + 1))
    have hcard : Fintype.card (Grid3Vertex (2 * n + 1)) * 2 ^ 3 = 16 * (2 * n + 1) ^ 2 := by
      simp only [Grid3Vertex, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, sq]
      change (2 * n + 1) * ((2 * n + 1) * 2) * 8 = (2 * 8) * ((2 * n + 1) * (2 * n + 1))
      ac_rfl
    exact h.trans_eq hcard
  exact ⟨rfl, hlen, hlen 1, card_incidence_grid3Ends_le 3, parityOn_grid3Charge 1,
    not_satisfiable_grid3TseitinCNF 1, fun _ hc => width_le_three_grid3TseitinCNF hc⟩

/-- Concrete depth-stability check for `altDepth_subst_le` on a depth-`≤ 1` clause substitution. -/
example :
    Formula.altDepth
      (Proposition.subst
        (fun b : Bool =>
          Clause.toFormula (if b then [(0, true), (1, true)] else [(2, true)]))
        (.imp (.atom true) (.atom false))) ≤
      Formula.altDepth (.imp (.atom true) (.atom false) : Formula Bool) + 1 :=
  altDepth_subst_le _ (fun _ => Formula.altDepth_toFormula_clause_le _) _

/-- Direct instantiation of the `DMFrege` stretched-exponential lower bounds and Hilbert `Frege`
non-polynomial-simulation separations on `3-CNF` and `4-CNF` Tseitin families. -/
example :
    (∀ d, ∃ n₀, ∀ n ≥ n₀, ∀ L : List (PHP.DMFormula (Grid3Edge (2 * n + 1))),
      PHP.DMFrege.IsProof ((grid3TseitinCNF n).map PHP.DMFormula.ofClause) L →
      .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512) ≤ PHP.DMFrege.proofSize L) ∧
    (∀ d, ¬ ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧ ∀ n s,
      (∃ L, IsProof ((gridTseitinCNF n).map Clause.toFormula) L ∧ ⊥ ∈ L ∧ proofSize L ≤ s) →
      ∃ L', IsProof ((gridTseitinCNF n).map Clause.toFormula) L' ∧ ⊥ ∈ L' ∧
        (∀ φ ∈ L', Formula.altDepth φ ≤ d) ∧ proofSize L' ≤ f s) ∧
    (∀ d, ¬ ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧ ∀ n s,
      (∃ L, IsProof ((grid3TseitinCNF n).map Clause.toFormula) L ∧ ⊥ ∈ L ∧ proofSize L ≤ s) →
      ∃ L', IsProof ((grid3TseitinCNF n).map Clause.toFormula) L' ∧ ⊥ ∈ L' ∧
        (∀ φ ∈ L', Formula.altDepth φ ≤ d) ∧ proofSize L' ≤ f s) :=
  ⟨two_pow_le_proofSize_of_grid3Tseitin_dmFrege_refutation,
    not_exists_polynomiallyBounded_bdFrege_simulates_gridTseitin,
    not_exists_polynomiallyBounded_bdFrege_simulates_grid3Tseitin⟩

end Merged.BoundedDepthTseitin
end

/-! ## Logics/Propositional/Frege/MatchingTree.lean -/

section
-- Regression tests intentionally export no declarations.

namespace CslibFrontierTests.Logics.Propositional.Frege.MatchingTree

open Cslib.Logic.PL.PHP

private def match00 : PartialMatching (bipartiteGraph 3 2) :=
  PartialMatching.empty.insertEdge (toLex (Sum.inl 0)) (toLex (Sum.inr 0))
    (bipartiteGraph_adj_inl_inr 0 0) (PartialMatching.empty_toFun _) (PartialMatching.empty_toFun _)

private def match11 : PartialMatching (bipartiteGraph 3 2) :=
  PartialMatching.empty.insertEdge (toLex (Sum.inl 1)) (toLex (Sum.inr 1))
    (bipartiteGraph_adj_inl_inr 1 1) (PartialMatching.empty_toFun _) (PartialMatching.empty_toFun _)

private def match10 : PartialMatching (bipartiteGraph 3 2) :=
  PartialMatching.empty.insertEdge (toLex (Sum.inl 1)) (toLex (Sum.inr 0))
    (bipartiteGraph_adj_inl_inr 1 0) (PartialMatching.empty_toFun _) (PartialMatching.empty_toFun _)

/-- Consistent matchings admit a least-upper-bound `union`; colliding matchings are inconsistent. -/
example :
    match00.Consistent match11 ∧
    ¬ match00.Consistent match10 ∧
    ∀ h : match00.Consistent match11,
      (match00.union match11 h).toFun (toLex (Sum.inl 0)) = some (toLex (Sum.inr 0)) ∧
      (match00.union match11 h).toFun (toLex (Sum.inl 1)) = some (toLex (Sum.inr 1)) ∧
      (match00.union match11 h).toFun (toLex (Sum.inl 2)) = none := by
  refine ⟨by decide, by decide, fun h => ⟨?_, ?_, ?_⟩⟩
  · exact PartialMatching.extends_union_left match00 match11 h _ _ (by simp [match00])
  · exact PartialMatching.extends_union_right match00 match11 h _ _ (by simp [match11])
  · exact PartialMatching.union_toFun_eq_none h (by decide) (by decide)

/-- Exact extension counts for `K_{3,2}`: `1` at `ℓ = 2`, `6` at `ℓ = 1`, `6` at `ℓ = 0`, and
empty at `ℓ = 3 > 2`. -/
example :
    ((PartialMatching.empty : PartialMatching (bipartiteGraph 3 2)).extensions 2 2).card = 1 ∧
    ((PartialMatching.empty : PartialMatching (bipartiteGraph 3 2)).extensions 2 1).card = 6 ∧
    ((PartialMatching.empty : PartialMatching (bipartiteGraph 3 2)).extensions 2 0).card = 6 ∧
    (PartialMatching.empty : PartialMatching (bipartiteGraph 3 2)).extensions 2 3 = ∅ := by
  let ρ₀ : PartialMatching (bipartiteGraph 3 2) := PartialMatching.empty
  have hext2 : (ρ₀.extensions 2 2).card = 1 := by
    have hsub : ρ₀.extensions 2 2 = {ρ₀} := by
      ext ρ
      simp only [PartialMatching.mem_extensions_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsz⟩
        have hsz0 : ρ.size = 0 := by omega
        refine PartialMatching.ext (funext fun u => ?_)
        cases hu : ρ.toFun u with
        | none => rfl
        | some v =>
          have hmem : (if u < v then (u, v) else (v, u)) ∈ ρ.edges := by
            split_ifs with hlt
            · exact PartialMatching.mem_edges_iff.mpr ⟨hlt, hu⟩
            · exact PartialMatching.mem_edges_iff.mpr
                ⟨lt_of_le_of_ne (not_lt.mp hlt) (ρ.adj hu).ne', ρ.symm hu⟩
          have hpos : 0 < ρ.size := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
      · rintro rfl
        exact ⟨.refl _, by simp [ρ₀]⟩
    rw [hsub, Finset.card_singleton]
  have hfree0 : ρ₀.freeRight.card = 2 := by simp [ρ₀]
  have h1 := PartialMatching.card_extensions_sub_one_mul (by decide)
    (ρ := ρ₀) (ℓ := 2) (by decide) (by omega)
  rw [hfree0, hext2] at h1
  have hext1 : (ρ₀.extensions 2 1).card = 6 := by
    norm_num at h1
    exact h1
  have h0 := PartialMatching.card_extensions_sub_one_mul (by decide)
    (ρ := ρ₀) (ℓ := 1) (by decide) (by omega)
  rw [hfree0, hext1] at h0
  have hext0 : (ρ₀.extensions 2 0).card = 6 := by
    norm_num at h0
    omega
  exact ⟨hext2, hext1, hext0, PartialMatching.extensions_eq_empty_of_lt (by simp)⟩

/-- Instantiating `card_extensionsOfSize_add_mul_pow_le` and `bipartite_extensions_nonempty` on
`K_{3,2}`. -/
example :
    let ρ₀ : PartialMatching (bipartiteGraph 3 2) := PartialMatching.empty
    (ρ₀.extensionsOfSize 2).card * 1 ^ 2 ≤ (ρ₀.extensionsOfSize 0).card * (2 * 3) ^ 2 ∧
    (ρ₀.extensions 2 0).Nonempty := by
  intro ρ₀
  refine ⟨?_, PartialMatching.bipartite_extensions_nonempty (by decide) ρ₀ (by simp [ρ₀])⟩
  have h := PartialMatching.card_extensionsOfSize_add_mul_pow_le (ρ := ρ₀) (k := 0) (s := 2)
    (M := 2 * 3) (by simp [ρ₀]) fun τ hτ => by
      have hsz := (PartialMatching.mem_extensionsOfSize_iff.mp hτ).2
      have hl := τ.card_freeLeft_add_size
      have hr := τ.card_freeRight_add_size
      rw [τ.card_freeEdges_bipartite, show τ.freeLeft.card = 3 by omega,
        show τ.freeRight.card = 2 by omega]
  simpa [ρ₀] using h

/-- Non-bipartite check on the complete graph `⊤ : SimpleGraph (Fin 3)`. -/
example :
    let ρ₀ : PartialMatching (⊤ : SimpleGraph (Fin 3)) := .empty
    let ρ₁ := ρ₀.insertEdge 0 1 (by decide) rfl rfl
    ρ₁.size = 1 ∧ ρ₁.free.card = 1 ∧ (ρ₁.diff ρ₀).size = 1 ∧ ρ₁.eraseEdge 0 = ρ₀ := by
  intro ρ₀ ρ₁
  have hsz : ρ₁.size = 1 := by
    simpa [ρ₀] using PartialMatching.size_insertEdge ρ₀ (u := 0) (v := 1) (by decide) rfl rfl
  have hfree : ρ₁.free.card = 1 := by
    have h := ρ₁.card_free_add_two_mul_size
    rw [Fintype.card_fin, hsz] at h
    omega
  have hdiff : (ρ₁.diff ρ₀).size = 1 := by
    rw [PartialMatching.size_diff (PartialMatching.extends_empty ρ₁), hsz]
    simp
  exact ⟨hsz, hfree, hdiff, PartialMatching.eraseEdge_insertEdge ρ₀ (by decide) rfl rfl⟩

/-- Matching decision tree height, negation, determinism, and validity. -/
example :
    let T : MatchingTree (Fin 3 ⊕ₗ Fin 2) :=
      .queryVertex (toLex (Sum.inl 0)) fun u =>
        .queryVertex u fun v => .leaf (v == toLex (Sum.inl 0))
    T.height = 2 ∧
    T.neg.height = 2 ∧
    T.IsValid (PartialMatching.empty : PartialMatching (bipartiteGraph 3 2)) ∧
    T.IsValid match00 ∧
    MatchingTree.leaves match00 T = [(match00, true)] ∧
    ¬ (MatchingTree.leaf false : MatchingTree (Fin 2 ⊕ₗ Fin 1)).IsValid
        (PartialMatching.empty : PartialMatching (bipartiteGraph 2 1)) := by
  intro T
  have hheight : T.height = 2 := by decide
  have hvalid : T.IsValid (PartialMatching.empty : PartialMatching (bipartiteGraph 3 2)) := by
    intro π b hmem
    obtain ⟨u, ⟨hadj, hu⟩, humem⟩ :=
      (MatchingTree.mem_leaves_queryVertex_free_iff (PartialMatching.empty_toFun _)).mp hmem
    rw [MatchingTree.leaves_queryVertex_matched (u := toLex (Sum.inl 0)) (by simp)] at humem
    simp only [MatchingTree.leaves_leaf, beq_self_eq_true, List.mem_singleton,
      Prod.mk.injEq] at humem
    exact humem.2
  have hvalid00 : T.IsValid match00 := hvalid.mono (PartialMatching.extends_empty match00)
  have hmem00 : (match00, true) ∈
      MatchingTree.leaves (PartialMatching.empty : PartialMatching (bipartiteGraph 3 2)) T := by
    refine (MatchingTree.mem_leaves_queryVertex_free_iff (PartialMatching.empty_toFun _)).mpr
      ⟨toLex (Sum.inr 0), ⟨bipartiteGraph_adj_inl_inr 0 0, PartialMatching.empty_toFun _⟩, ?_⟩
    have hm : match00.toFun (toLex (Sum.inr 0)) = some (toLex (Sum.inl 0)) := by simp [match00]
    change (match00, true) ∈ MatchingTree.leaves match00
      (.queryVertex (toLex (Sum.inr 0)) fun v => .leaf (v == toLex (Sum.inl 0)))
    rw [MatchingTree.leaves_queryVertex_matched hm]
    simp
  have hdet : MatchingTree.leaves match00 T = [(match00, true)] :=
    MatchingTree.leaves_of_extends_mem_leaves hmem00 (.refl match00)
  exact ⟨hheight, by rw [MatchingTree.height_neg, hheight], hvalid, hvalid00, hdet,
    MatchingTree.not_isValid_leaf_false _⟩

/-- Boundary witness: querying an unmatched left vertex when `freeRight.card = 0 < height` yields
no leaves, showing `ρ.size + T.height ≤ N` in `exists_mem_leaves_of_height_le` is needed. -/
example :
    let ρ : PartialMatching (bipartiteGraph 2 1) :=
      PartialMatching.empty.insertEdge (toLex (Sum.inl 0)) (toLex (Sum.inr 0))
        (bipartiteGraph_adj_inl_inr 0 0) (PartialMatching.empty_toFun _)
        (PartialMatching.empty_toFun _)
    let T : MatchingTree (Fin 2 ⊕ₗ Fin 1) := .queryVertex (toLex (Sum.inl 1)) fun _ => .leaf true
    ρ.freeRight.card = 0 ∧ T.height = 1 ∧ MatchingTree.leaves ρ T = [] := by
  intro ρ T
  have hsz : ρ.size = 1 := by
    have h := PartialMatching.size_insertEdge
      (PartialMatching.empty : PartialMatching (bipartiteGraph 2 1))
      (bipartiteGraph_adj_inl_inr 0 0) (PartialMatching.empty_toFun _)
      (PartialMatching.empty_toFun _)
    rw [PartialMatching.size_empty] at h
    exact h
  have hfree : ρ.freeRight.card = 0 := by
    have := ρ.card_freeRight_add_size
    omega
  have hleaves : MatchingTree.leaves ρ T = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    rintro ⟨π, b⟩ hmem
    have h1 : ρ.toFun (toLex (Sum.inl 1)) = none := by decide
    obtain ⟨u, ⟨hadj, hu⟩, -⟩ := (MatchingTree.mem_leaves_queryVertex_free_iff h1).mp hmem
    obtain ⟨j, rfl⟩ := bipartiteGraph_adj_inl_iff.mp hadj
    have hpos : 0 < ρ.freeRight.card :=
      Finset.card_pos.mpr ⟨j, PartialMatching.mem_freeRight_iff.mpr hu⟩
    omega
  exact ⟨hfree, by decide, hleaves⟩

end CslibFrontierTests.Logics.Propositional.Frege.MatchingTree
end

/-! ## Logics/Propositional/Frege/PHPSwitching.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Frege.PHPSwitching

open Cslib.Logic.PL.PHP

/-! ### Leaf soundness of `canonTree` on `K_{2,1}` -/

private def pair00 (m n : ℕ) [NeZero m] [NeZero n] : PartialMatching (bipartiteGraph m n) :=
  PartialMatching.empty.insertEdge (toLex (Sum.inl 0)) (toLex (Sum.inr 0))
    (bipartiteGraph_adj_inl_inr 0 0) (PartialMatching.empty_toFun _) (PartialMatching.empty_toFun _)

/-- Every `true`-leaf of `canonTree [δ]` extends `δ`, every `false`-leaf is inconsistent with `δ`,
and `canonTree []` has no `true`-leaves. -/
example :
    let δ : PartialMatching (bipartiteGraph 2 1) := pair00 2 1
    let ρ₀ : PartialMatching (bipartiteGraph 2 1) := PartialMatching.empty
    let T := canonTree [δ] ρ₀
    (∀ π, (π, true) ∈ MatchingTree.leaves ρ₀ T → π.Extends δ) ∧
    (∀ π, (π, false) ∈ MatchingTree.leaves ρ₀ T → ¬ π.Consistent δ) ∧
    (∀ π, (π, true) ∉ MatchingTree.leaves ρ₀ (canonTree [] ρ₀)) := by
  intro δ ρ₀ T
  refine ⟨fun π hmem => ?_, fun π hmem => ?_, fun π hmem => ?_⟩
  · obtain ⟨δ', hδ', hExt⟩ := (canonTree_leaf_true_iff hmem).mp rfl
    simp only [List.mem_singleton] at hδ'
    subst hδ'
    exact hExt
  · exact (canonTree_leaf_false_iff hmem).mp rfl δ (List.mem_singleton.mpr rfl)
  · obtain ⟨δ', hδ', -⟩ := (canonTree_leaf_true_iff hmem).mp rfl
    cases hδ'

/-! ### Non-vacuous switching witness on `K_{n+33, n+32}` -/

/-- Non-vacuous instantiation of the counting bound, `2 ^ (-s)` fraction bound, and simultaneous
union-bound collapse on `K_{k+1, k}` (`k = n + 32, r = 1, ℓ = 1, s = 1`) for
`ℱ = {[pair00 (k + 1) k]}`. -/
example (n : ℕ) :
    let ρ₀ : PartialMatching (bipartiteGraph (n + 32 + 1) (n + 32)) := PartialMatching.empty
    let F : List (PartialMatching (bipartiteGraph (n + 32 + 1) (n + 32))) :=
      [pair00 (n + 32 + 1) (n + 32)]
    ((ρ₀.extensions (n + 32) 1).filter fun ρ => 2 ≤ (canonTree F ρ).height).card * (n + 32) ≤
      (ρ₀.extensions (n + 32) 1).card * 8 ∧
    2 * ((ρ₀.extensions (n + 32) 1).filter fun ρ => 2 ≤ (canonTree F ρ).height).card ≤
      (ρ₀.extensions (n + 32) 1).card ∧
    ∃ ρ ∈ ρ₀.extensions (n + 32) 1, (canonTree F ρ).height < 2 := by
  intro ρ₀ F
  have hF : ∀ π ∈ F, π.size ≤ 1 := by
    intro π hπ
    simp only [F, List.mem_singleton] at hπ
    subst hπ
    have hsz := PartialMatching.size_insertEdge
      (PartialMatching.empty : PartialMatching (bipartiteGraph (n + 32 + 1) (n + 32)))
      (bipartiteGraph_adj_inl_inr 0 0) (PartialMatching.empty_toFun _)
      (PartialMatching.empty_toFun _)
    rw [PartialMatching.size_empty] at hsz
    exact hsz.le
  have hfree : ρ₀.freeRight.card = n + 32 := by simp [ρ₀]
  have hsub : n + 32 - 1 + 1 = n + 32 := by omega
  have hcount := card_bad_canonTree_mul_pow_le (ρ₀ := ρ₀) (ℓ := 1) (s := 1) (r := 1) hF
  have hfrac := two_pow_mul_card_bad_le (ρ₀ := ρ₀) (ℓ := 1) (s := 1) (r := 1) hF (by omega)
  have hℱ : ∀ G ∈ ({F} : Finset _), ∀ π ∈ G, π.size ≤ 1 := by
    intro G hG
    simp only [Finset.mem_singleton] at hG
    exact hG ▸ hF
  obtain ⟨ρ, hρ, hlt⟩ := exists_extension_canonTree_height_lt (ρ₀ := ρ₀) (ℓ := 1) (s := 1) (r := 1)
    hℱ (by simp) (by omega) (by omega)
  refine ⟨?_, ?_, ρ, hρ, hlt F (Finset.mem_singleton_self F)⟩
  · simpa [hfree, hsub] using hcount
  · simpa using hfrac

/-! ### Boundary checks at `s = 0`, `r = 0`, and `ℓ > n` -/

/-- Boundary check: `s = 0`, `r = 0` at full `ℓ = 2` on `K_{3,2}`, and `ℓ = 3 > 2` (empty). -/
example :
    let ρ₀ : PartialMatching (bipartiteGraph (2 + 1) 2) := PartialMatching.empty
    let F0 : List (PartialMatching (bipartiteGraph (2 + 1) 2)) := [PartialMatching.empty]
    ((ρ₀.extensions 2 2).filter fun ρ => 2 * 0 ≤ (canonTree F0 ρ).height).card *
        (ρ₀.freeRight.card - 2 + 1) ^ 0 ≤
      (ρ₀.extensions 2 2).card * (2 * 0 * (2 * (2 + 1)) ^ 2) ^ 0 ∧
    2 * ((ρ₀.extensions 2 2).filter fun ρ => 2 * 1 ≤ (canonTree F0 ρ).height).card ≤
      (ρ₀.extensions 2 2).card ∧
    2 * ((ρ₀.extensions 2 3).filter fun ρ => 2 * 1 ≤ (canonTree F0 ρ).height).card ≤
      (ρ₀.extensions 2 3).card ∧
    ∃ ρ ∈ ρ₀.extensions 2 2, (canonTree F0 ρ).height < 2 * 1 := by
  intro ρ₀ F0
  have hF0 : ∀ π ∈ F0, π.size ≤ 0 := by
    intro π hπ
    simp only [F0, List.mem_singleton] at hπ
    subst hπ
    simp
  have hfree : ρ₀.freeRight.card = 2 := by simp [ρ₀]
  have hs0 := card_bad_canonTree_mul_pow_le (ρ₀ := ρ₀) (ℓ := 2) (s := 0) (r := 0) hF0
  have hr0 := two_pow_mul_card_bad_le (ρ₀ := ρ₀) (ℓ := 2) (s := 1) (r := 0) hF0 (by simp)
  have hgt := two_pow_mul_card_bad_le (ρ₀ := ρ₀) (ℓ := 3) (s := 1) (r := 0) hF0 (by simp)
  have hℱ0 : ∀ G ∈ ({F0} : Finset _), ∀ π ∈ G, π.size ≤ 0 := by
    intro G hG
    simp only [Finset.mem_singleton] at hG
    exact hG ▸ hF0
  obtain ⟨ρ, hρ, hlt⟩ := exists_extension_canonTree_height_lt (ρ₀ := ρ₀) (ℓ := 2) (s := 1) (r := 0)
    hℱ0 (by simp) (by omega) (by simp)
  exact ⟨hs0, by simpa using hr0, by simpa using hgt, ρ, hρ, hlt F0 (Finset.mem_singleton_self F0)⟩

/-- Generic switching lemma instantiated on the non-bipartite complete graph `K₃`. -/
example :
    let ρ₀ : PartialMatching (⊤ : SimpleGraph (Fin 3)) := .empty
    let e01 : PartialMatching (⊤ : SimpleGraph (Fin 3)) := ρ₀.insertEdge 0 1 (by decide) rfl rfl
    ((ρ₀.extensionsOfSize 0).filter fun ρ => 2 * 1 ≤ (canonTree [e01] ρ).height).card * 1 ^ 1 ≤
      (ρ₀.extensionsOfSize 0).card * (2 * 1 * 2 * 2 * 3) ^ 1 := by
  intro ρ₀ e01
  have hF : ∀ π ∈ [e01], π.size ≤ 1 := by
    intro π hπ
    simp only [List.mem_singleton] at hπ
    subst hπ
    simpa [ρ₀] using (PartialMatching.size_insertEdge ρ₀ (u := 0) (v := 1) (by decide) rfl rfl).le
  have hdeg : ∀ ρ ∈ ρ₀.extensionsOfSize 0, ∀ e ∈ ρ.freeEdges,
      (ρ.freeNeighbors e.1).card ≤ 2 ∧ (ρ.freeNeighbors e.2).card ≤ 2 := by
    intro ρ _ e _
    have hle : ∀ v : Fin 3, (ρ.freeNeighbors v).card ≤ 2 := fun v => by
      have hsub : ρ.freeNeighbors v ⊆ Finset.univ.erase v := fun u hu =>
        Finset.mem_erase.mpr ⟨(PartialMatching.mem_freeNeighbors_iff.mp hu).1.symm,
          Finset.mem_univ u⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    exact ⟨hle e.1, hle e.2⟩
  have hM : ∀ ρ ∈ ρ₀.extensionsOfSize 0, ρ.freeEdges.card ≤ 3 := by
    intro ρ _
    have hsub : ρ.freeEdges ⊆ Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2 := fun _ he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (PartialMatching.mem_freeEdges_iff.mp he).1⟩
    exact (Finset.card_le_card hsub).trans (by decide)
  have h := card_bad_canonTree_ofSize_mul_pow_le (ρ₀ := ρ₀) (k := 0) (s := 1) hF hdeg hM
  simpa [ρ₀] using h

end CslibFrontierTests.Logics.Propositional.Frege.PHPSwitching
end
