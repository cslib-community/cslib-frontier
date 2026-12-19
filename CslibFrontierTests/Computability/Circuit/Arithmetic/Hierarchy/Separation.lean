/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Arithmetic.Hierarchy.Separation
import Mathlib.FieldTheory.Finite.Basic -- shake: keep (Field (ZMod 2))

/-!
# Plain-`import` client tests for Valiant's arithmetic hierarchy

Ordinary-`import` client checks (no `import all`, zero exported declarations, zero `native_decide`,
zero `sorry`) exercising `Cslib.Circuits.Arithmetic.Hierarchy`:
1. Concrete formula-to-ABP compilation (`Formula.exists_affineABP`) and ABP-to-circuit simulation
   (`AffineABP.exists_circuit`) on `x₀ * (x₁ + 1)` over `ℤ` and base-changed to `ZMod 2`.
2. Concrete unconditional inclusions (`valiant_inclusions`, `valiant_hierarchy_with_VP_ssubset_VNP`)
   over `ℚ` and `ZMod 2`.
3. Concrete path contraction calculations (`path_order`, `path_degree_le`, `path_cutwidth`,
   `path_component_card`, `path_exists_affineABP`, `pathContractionFamily_mem_VBP`) and homogeneity
   check on `(path 3).contraction ℤ 2`.
4. Concrete complete binary tree invariants (`BinaryTree.card_vertices`,
   `BinaryTree.degree_le_three`, `BinaryTree.treewidth_one`, `BinaryTree.not_cutwidth_odd`,
   `BinaryTree.exists_circuit_contraction`, `completeBinaryTreesContractionFamily_mem_VP`).
5. Exact-to-border reductions (`polynomialBorderFormula_of_mem_VF`,
   `polynomialBorderABP_of_mem_VBP`, `polynomialBorderCircuit_of_mem_VP`),
   `not_degreeBorderAtMost_iff`, and external-module API smoke check for
   `valiant_hierarchy_strict_of_graphBorderNecessity`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ArithmeticHierarchy

open Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.Circuits.Arithmetic.Hierarchy
open Cslib.BranchingPrograms MvPolynomial

/-! ### 1. Concrete formula compilation, scalar base change, and ABP-to-circuit simulation -/

/-- Concrete arithmetic formula `x₀ * (x₁ + 1)` over `ℤ`. -/
private def sampleFormula : Formula (arithSignature ℤ) 2 :=
  Formula.gate .mul ![Formula.input 0,
    Formula.gate .add ![Formula.input 1, Formula.gate (.const 1) Fin.elim0]]

private theorem sampleFormula_arithPoly :
    sampleFormula.arithPoly = X (0 : Fin 2) * (X 1 + C 1) := by
  simp [sampleFormula, Formula.arithPoly]

private theorem sampleFormula_size : sampleFormula.size = 3 := by
  simp [sampleFormula, Fin.sum_univ_two]

example :
    ∃ (m : ℕ) (P : AffineABP ℤ 2 m) (c : Circuit (arithSignature ℤ) 2 1),
      P.polynomial = X (0 : Fin 2) * (X 1 + C 1) ∧
      P.size ≤ 20 ∧
      c.polynomial 0 = X (0 : Fin 2) * (X 1 + C 1) ∧
      c.size ≤ 202 := by
  obtain ⟨m, P, hPpoly, hPsize⟩ := Formula.exists_affineABP sampleFormula
  obtain ⟨c, hcpoly, hcsize⟩ := P.exists_circuit
  have hPeq : P.polynomial = X (0 : Fin 2) * (X 1 + C 1) := hPpoly.trans sampleFormula_arithPoly
  have hP20 : P.size ≤ 20 := by
    rw [sampleFormula_size] at hPsize
    omega
  have hedge : P.edgeCount ≤ 20 := (Nat.le_add_left _ _).trans hP20
  refine ⟨m, P, c, hPeq, hP20, hcpoly.trans hPeq, ?_⟩
  omega

example :
    (sampleFormula.mapOp (ArithOp.map (Int.castRingHom (ZMod 2)))).arithPoly =
      X (0 : Fin 2) * (X 1 + C 1) ∧
    (sampleFormula.mapOp (ArithOp.map (Int.castRingHom (ZMod 2)))).size = 3 := by
  refine ⟨?_, by simp [sampleFormula_size]⟩
  rw [arithPoly_mapOp_ringHom, sampleFormula_arithPoly]
  simp

/-! ### 2. Unconditional inclusions and `VP ⊂ VNP` over `ℚ` and `ZMod 2` -/

example :
    VF ℤ ⊆ VBP ℤ ∧ VBP ℤ ⊆ VP ℤ ∧ VP ℤ ⊆ VNP ℤ :=
  valiant_inclusions ℤ

example :
    (VF ℚ ⊆ VBP ℚ ∧ VBP ℚ ⊆ VP ℚ ∧ VP ℚ ⊂ VNP ℚ) ∧
    (VF (ZMod 2) ⊆ VBP (ZMod 2) ∧ VBP (ZMod 2) ⊆ VP (ZMod 2) ∧ VP (ZMod 2) ⊂ VNP (ZMod 2)) :=
  ⟨valiant_hierarchy_with_VP_ssubset_VNP ℚ, valiant_hierarchy_with_VP_ssubset_VNP (ZMod 2)⟩

/-! ### 3. Concrete path witness invariants and `VBP` membership -/

example :
    Fintype.card (IncidenceGraph.path 4).V = 4 ∧
    (∀ v : (IncidenceGraph.path 4).V, (IncidenceGraph.path 4).degree v ≤ 2) ∧
    ((IncidenceGraph.path 4).component (0 : Fin 4)).card = 4 ∧
    (IncidenceGraph.path 4).CutwidthAtMost 1 ∧
    ((IncidenceGraph.path 3).contraction ℤ 2).IsHomogeneous 3 ∧
    contractionFamily ℚ IncidenceGraph.path ∈ VBP ℚ ∧
    contractionFamily (ZMod 2) IncidenceGraph.path ∈ VBP (ZMod 2) :=
  ⟨IncidenceGraph.path_order 4,
    IncidenceGraph.path_degree_le 4,
    IncidenceGraph.path_component_card 4 (0 : Fin 4),
    IncidenceGraph.path_cutwidth 4,
    by simpa [IncidenceGraph.path_order] using
      (IncidenceGraph.path 3).contraction_isHomogeneous ℤ (q := 2),
    pathContractionFamily_mem_VBP ℚ,
    pathContractionFamily_mem_VBP (ZMod 2)⟩

example :
    ∃ (m : ℕ) (P : AffineABP ℚ (Fintype.card ((IncidenceGraph.path 3).TableVar 3)) m),
      P.polynomial = (IncidenceGraph.path 3).contractionPoly ℚ 3 ∧
      P.size ≤ 194 :=
  path_exists_affineABP ℚ 3

/-! ### 4. Concrete complete binary tree invariants and `VP` membership -/

example :
    Fintype.card (BinaryTree.V 2) = 7 ∧
    Fintype.card (BinaryTree.E 2) = 6 ∧
    (∀ v : (BinaryTree.graph 2).V, (BinaryTree.graph 2).degree v ≤ 3) ∧
    (BinaryTree.graph 2).TreewidthAtMost 1 ∧
    ¬ (BinaryTree.graph 3).CutwidthAtMost 1 ∧
    contractionFamily ℚ completeBinaryTrees ∈ VP ℚ ∧
    contractionFamily (ZMod 2) completeBinaryTrees ∈ VP (ZMod 2) := by
  have hv : Fintype.card (BinaryTree.V 2) = 7 := by
    have h := BinaryTree.card_vertices 2
    omega
  have he : Fintype.card (BinaryTree.E 2) = 6 := by
    have h := BinaryTree.card_edges_add_one 2
    omega
  exact ⟨hv, he, BinaryTree.degree_le_three 2, BinaryTree.treewidth_one 2,
    BinaryTree.not_cutwidth_odd 1,
    completeBinaryTreesContractionFamily_mem_VP ℚ,
    completeBinaryTreesContractionFamily_mem_VP (ZMod 2)⟩

example :
    ∃ c : Circuit (arithSignature ℚ) (Fintype.card ((BinaryTree.graph 1).TableVar 2)) 1,
      c.polynomial 0 = (BinaryTree.graph 1).contractionPoly ℚ 2 ∧
      c.size ≤ 57 :=
  BinaryTree.exists_circuit_contraction ℚ 1 2 (by decide)

/-! ### 5. Exact-to-border reductions and conditional hierarchy smoke check -/

example :
    GraphFamily.PolynomialBorderABP IncidenceGraph.path ℚ ∧
    completeBinaryTrees.PolynomialBorderCircuit ℚ :=
  ⟨GraphFamily.polynomialBorderABP_of_mem_VBP IncidenceGraph.path ℚ
      (pathContractionFamily_mem_VBP ℚ),
    GraphFamily.polynomialBorderCircuit_of_mem_VP completeBinaryTrees ℚ
      (completeBinaryTreesContractionFamily_mem_VP ℚ)⟩

example (F : Type*) [Field F] (hNec : GraphBorderNecessity F) :
    (VF F ⊂ VBP F ∧ VBP F ⊂ VP F ∧ VP F ⊂ VNP F) ∧
      ¬ GraphFamily.PolynomialBorderFormula IncidenceGraph.path F ∧
      ¬ completeBinaryTrees.PolynomialBorderABP F :=
  valiant_hierarchy_strict_of_graphBorderNecessity F hNec

end CslibFrontierTests.ArithmeticHierarchy
