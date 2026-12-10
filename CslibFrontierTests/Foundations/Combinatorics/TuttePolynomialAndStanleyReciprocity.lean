/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.TuttePolynomialAndStanleyReciprocity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests and finite non-vacuity checks for `TuttePolynomialAndStanleyReciprocity`

Exercises the multigraph Tutte polynomial, deletion–contraction, universal recipe, Crapo activity
and beta-invariant duality, Whitney NBC, Tutte `H`-flows (`ZMod 4` vs `ZMod 2 × ZMod 2`) and
integer `k`-flows, and Stanley chromatic reciprocity on concrete finite multigraphs (`K_3`, digon,
loop, bridge, edgeless).
-/

assert_not_exists Real

set_option linter.privateModule false

open Finset Cslib.Combinatorics.TuttePolynomial

namespace CslibFrontierTests.TuttePolynomialAndStanleyReciprocity

/-- Edgeless graph on `Fin 2`. -/
private def edgelessGraph : EdgeGraph (Fin 2) (Fin 0) where
  ends e := e.elim0

/-- Single bridge on `Fin 2`. -/
private def bridgeGraph : EdgeGraph (Fin 2) (Fin 1) where
  ends _ := (0, 1)

/-- Single self-loop on `Fin 1`. -/
private def loopGraph : EdgeGraph (Fin 1) (Fin 1) where
  ends _ := (0, 0)

/-- Digon (`2` parallel edges on `Fin 2`). -/
private def digonGraph : EdgeGraph (Fin 2) (Fin 2) where
  ends _ := (0, 1)

/-- Triangle `K_3` on `Fin 3` with 3 edges. -/
private def triangleGraph : EdgeGraph (Fin 3) (Fin 3) where
  ends
    | 0 => (0, 1)
    | 1 => (1, 2)
    | 2 => (2, 0)

/-- Concrete Tutte polynomials on edgeless, loop, and bridge multigraphs. -/
example :
    tuttePoly edgelessGraph = 1 ∧
    tuttePoly loopGraph = MvPolynomial.X 1 ∧
    tuttePoly bridgeGraph = MvPolynomial.X 0 := by
  refine ⟨tuttePoly_of_isEmpty edgelessGraph, ?_, ?_⟩
  · have h := tuttePoly_of_isLoop loopGraph (e := 0) rfl
    have : IsEmpty {e' : Fin 1 // e' ≠ 0} :=
      ⟨fun ⟨x, hx⟩ => hx (Subsingleton.elim x 0)⟩
    rw [tuttePoly_of_isEmpty (deleteEdge loopGraph 0), mul_one] at h
    exact h
  · have hbr : IsBridge bridgeGraph (0 : Fin 1) := by unfold IsBridge; decide
    have h := tuttePoly_of_isBridge bridgeGraph hbr
    have : IsEmpty {e' : Fin 1 // e' ≠ 0} :=
      ⟨fun ⟨x, hx⟩ => hx (Subsingleton.elim x 0)⟩
    rw [tuttePoly_of_isEmpty (deleteEdge bridgeGraph 0), mul_one] at h
    exact h

/-- Explicit `tuttePoly digonGraph = X + Y` via ordinary deletion–contraction. -/
private theorem tuttePoly_digon :
    tuttePoly digonGraph = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  have hord : IsOrdinary digonGraph (0 : Fin 2) := by
    refine ⟨by unfold IsLoop; decide, ?_⟩
    unfold IsBridge; decide
  rw [tuttePoly_of_isOrdinary digonGraph hord]
  let e1 : {e' : Fin 2 // e' ≠ 0} := ⟨1, by decide⟩
  have hbr : IsBridge (deleteEdge digonGraph (0 : Fin 2)) e1 := by
    unfold IsBridge; decide
  have hlp : IsLoop (contractEdge digonGraph (0 : Fin 2)) e1 := by
    change Quotient.mk (connSetoid digonGraph {0}) (0 : Fin 2) =
      Quotient.mk (connSetoid digonGraph {0}) (1 : Fin 2)
    exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨0, mem_singleton_self 0, Or.inl rfl⟩)
  rw [tuttePoly_of_isBridge _ hbr, tuttePoly_of_isLoop _ hlp]
  have : IsEmpty {e' : {e' : Fin 2 // e' ≠ 0} // e' ≠ e1} :=
    ⟨fun ⟨⟨x, hx0⟩, hx1⟩ => by
      fin_cases x
      · exact hx0 rfl
      · exact hx1 (Subtype.ext rfl)⟩
  rw [tuttePoly_of_isEmpty (deleteEdge (deleteEdge digonGraph 0) e1),
    tuttePoly_of_isEmpty (deleteEdge (contractEdge digonGraph 0) e1),
    mul_one, mul_one]

/-- Disjoint union multiplicativity and orientation invariance on finite multigraphs. -/
example :
    tuttePoly (edgeDisjointUnion loopGraph bridgeGraph) =
      MvPolynomial.X 1 * MvPolynomial.X 0 ∧
    tuttePoly (flipOrient triangleGraph (fun e => e == 0)) = tuttePoly triangleGraph := by
  refine ⟨?_, tuttePoly_flipOrient triangleGraph _⟩
  rw [tuttePoly_edgeDisjointUnion]
  have h1 := tuttePoly_of_isLoop loopGraph (e := 0) rfl
  have : IsEmpty {e' : Fin 1 // e' ≠ 0} := ⟨fun ⟨x, hx⟩ => hx (Subsingleton.elim x 0)⟩
  rw [tuttePoly_of_isEmpty (deleteEdge loopGraph 0), mul_one] at h1
  have hbr : IsBridge bridgeGraph (0 : Fin 1) := by unfold IsBridge; decide
  have h2 := tuttePoly_of_isBridge bridgeGraph hbr
  rw [tuttePoly_of_isEmpty (deleteEdge bridgeGraph 0), mul_one] at h2
  rw [h1, h2]

/-- Evaluation atlas on `K_3` and digon: `(1, 1)`, `(2, 1)`, `(1, 2)`, `(2, 2)`, `(0, 0)`. -/
example :
    MvPolynomial.eval ![1, 1] (tuttePoly digonGraph) = 2 ∧
    MvPolynomial.eval ![2, 1] (tuttePoly digonGraph) = 3 ∧
    MvPolynomial.eval ![1, 2] (tuttePoly digonGraph) = 3 ∧
    MvPolynomial.eval ![2, 2] (tuttePoly triangleGraph) = 8 ∧
    MvPolynomial.eval ![0, 0] (tuttePoly triangleGraph) = 0 := by
  refine ⟨?_, ?_, ?_, by simpa using eval_tuttePoly_two_two triangleGraph,
    eval_tuttePoly_zero_zero triangleGraph⟩
  · rw [tuttePoly_digon]; simp
  · rw [tuttePoly_digon]; simp
  · rw [tuttePoly_digon]; simp

/-- Nonnegativity of coefficients and degree bounds on `digonGraph`. -/
example :
    0 ≤ (tuttePoly triangleGraph).coeff (Finsupp.single 0 1) ∧
    ((tuttePoly digonGraph).coeff (Finsupp.single 0 1) ≠ 0 →
      (Finsupp.single (0 : Fin 2) 1) 0 ≤ edgeRank digonGraph univ ∧
      (Finsupp.single (0 : Fin 2) 1) 1 ≤ edgeNullity digonGraph univ) :=
  ⟨coeff_tuttePoly_nonneg triangleGraph _,
   fun h => degree_bounds_of_coeff_tuttePoly_ne_zero digonGraph h⟩

/-- Universal recipe check: `2 ^ |E|` satisfies the Tutte–Grothendieck recipe at `(1, 1, 2, 2)`. -/
example :
    (2 : ℤ) ^ Fintype.card (Fin 3) = tutteRecipeEval triangleGraph 1 1 2 2 :=
  eq_tutteRecipeEval (R := ℤ) 1 1 2 2
    (fun {W F} _ _ _ _ _ => (2 : ℤ) ^ Fintype.card F)
    (fun {W F} _ _ _ _ _ _ => by simp [Fintype.card_eq_zero])
    (fun {W F} _ _ _ _ _ e _ => by
      have hcard : Fintype.card {e' : F // e' ≠ e} + 1 = Fintype.card F := by
        have hpos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨e⟩
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      rw [← hcard, pow_succ]; ring)
    (fun {W F} _ _ _ _ _ e _ => by
      have hcard : Fintype.card {e' : F // e' ≠ e} + 1 = Fintype.card F := by
        have hpos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨e⟩
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      rw [← hcard, pow_succ]; ring)
    (fun {W F} _ _ _ _ _ e _ => by
      have hcard : Fintype.card {e' : F // e' ≠ e} + 1 = Fintype.card F := by
        have hpos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨e⟩
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      rw [← hcard, pow_succ]; ring)
    triangleGraph

/-- Crapo activity expansion and beta-invariant duality on finite multigraphs. -/
example :
    tuttePoly triangleGraph = ∑ F ∈ univ.filter (IsMaxForest triangleGraph),
      MvPolynomial.X 0 ^ intActivity triangleGraph F *
        MvPolynomial.X 1 ^ extActivity triangleGraph F ∧
    betaInvariant digonGraph = (tuttePoly digonGraph).coeff (Finsupp.single 1 1) ∧
    betaInvariant loopGraph = 0 :=
  ⟨tuttePoly_eq_sum_activities triangleGraph,
   (betaInvariant_nonneg_and_duality digonGraph).right.left (by decide),
   (betaInvariant_nonneg_and_duality loopGraph).right.right.left ⟨0, rfl⟩⟩

/-- Chromatic evaluation and Whitney NBC theorem on `digonGraph` and `triangleGraph`. -/
example :
    (chromPoly digonGraph).eval 3 = 6 ∧
    (chromPoly digonGraph).eval 1 = 0 ∧
    chromPoly triangleGraph = ∑ j ∈ range (edgeRank triangleGraph univ + 1),
      (-1 : Polynomial ℤ) ^ j * Polynomial.C (nbcCount triangleGraph j : ℤ) *
        Polynomial.X ^ (Fintype.card (Fin 3) - j) := by
  refine ⟨?_, ?_, chromPoly_eq_sum_nbcCount triangleGraph⟩
  · rw [(eval_chromPoly_nat_and_tutte digonGraph 3 3).right, tuttePoly_digon]
    have hr : edgeRank digonGraph univ = 1 := by decide
    have hc : compCount digonGraph univ = 1 := by decide
    rw [hr, hc]; norm_num
  · rw [(eval_chromPoly_nat_and_tutte digonGraph 1 1).right, tuttePoly_digon]
    have hr : edgeRank digonGraph univ = 1 := by decide
    have hc : compCount digonGraph univ = 1 := by decide
    rw [hr, hc]; norm_num

/-- Tutte's group-independent nowhere-zero `H`-flow theorem: `ZMod 4` vs `ZMod 2 × ZMod 2` on
`K_3`, plus existence of an integer nowhere-zero `2`-flow on `digonGraph` and nonexistence on
`bridgeGraph`. -/
example :
    ((univ.filter (IsNowhereZeroFlow (H := ZMod 4) triangleGraph)).card : ℤ) =
      ((univ.filter (IsNowhereZeroFlow (H := ZMod 2 × ZMod 2) triangleGraph)).card : ℤ) ∧
    (∃ f : Fin 2 → ℤ, IsIntNowhereZeroKFlow digonGraph 2 f) ∧
    ¬ (∃ f : Fin 1 → ℤ, IsIntNowhereZeroKFlow bridgeGraph 2 f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_nowhereZeroFlows_eq_tuttePoly, card_nowhereZeroFlows_eq_tuttePoly]
    have h1 : Fintype.card (ZMod 4) = 4 := ZMod.card 4
    have h2 : Fintype.card (ZMod 2 × ZMod 2) = 4 := by simp [Fintype.card_prod, ZMod.card]
    rw [h1, h2]
  · rw [exists_intNowhereZeroKFlow_iff digonGraph (k := 2) le_rfl, tuttePoly_digon]
    have hn : edgeNullity digonGraph univ = 1 := by decide
    rw [hn]; norm_num
  · rw [exists_intNowhereZeroKFlow_iff bridgeGraph (k := 2) le_rfl]
    have hbr : IsBridge bridgeGraph (0 : Fin 1) := by unfold IsBridge; decide
    have h := tuttePoly_of_isBridge bridgeGraph hbr
    have : IsEmpty {e' : Fin 1 // e' ≠ 0} := ⟨fun ⟨x, hx⟩ => hx (Subsingleton.elim x 0)⟩
    rw [tuttePoly_of_isEmpty (deleteEdge bridgeGraph 0), mul_one] at h
    rw [h]; norm_num

/-- Stanley's chromatic reciprocity theorem at `k = 2` on `digonGraph` and at `k = 1`
(acyclic orientations) on `triangleGraph`. -/
example :
    ((univ.filter (IsStanleyCompatible digonGraph (k := 2))).card : ℤ) = 6 ∧
    ((univ.filter (IsAcyclicOrient triangleGraph)).card : ℤ) =
      (-1 : ℤ) ^ 3 * (chromPoly triangleGraph).eval (-1) ∧
    ((univ.filter (IsAcyclicOrient triangleGraph)).card : ℤ) =
      MvPolynomial.eval ![2, 0] (tuttePoly triangleGraph) := by
  refine ⟨?_, (card_acyclicOrientations_eq_chromPoly_neg_one_and_tutte triangleGraph).left,
    (card_acyclicOrientations_eq_chromPoly_neg_one_and_tutte triangleGraph).right⟩
  rw [← stanley_chromatic_reciprocity digonGraph (k := 2)]
  rw [(eval_chromPoly_nat_and_tutte digonGraph 0 (-(2 : ℕ))).right, tuttePoly_digon]
  have hr : edgeRank digonGraph univ = 1 := by decide
  have hc : compCount digonGraph univ = 1 := by decide
  rw [hr, hc]; norm_num

end CslibFrontierTests.TuttePolynomialAndStanleyReciprocity
