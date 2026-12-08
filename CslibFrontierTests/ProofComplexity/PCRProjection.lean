/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PCRProjection
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Checked witnesses for PCR → PC degree projection and linear PCR Tseitin degree bounds

Non-vacuous finite witnesses exercising all three public theorems in `PCRProjection.lean`:
* `PC.RefutableInDegree.of_pcr` on `(x₀) ∧ (¬x₀)` over `ZMod 3`;
* `Tseitin.minBalancedCut_le_two_mul_of_pcr_refutableInDegree` on the triangle `K₃` over `ℚ`;
* `CNF.exists_forall_pcr_refutableInDegree_le` at `n = 4320001` over `ZMod 3`.
-/

namespace CslibFrontierTests.ProofComplexity.PCRProjection

open Cslib Cslib.Logic.PL Cslib.Logic.PL.Algebraic Finset MvPolynomial

/-- The unsatisfiable 1-variable formula `(x₀) ∧ (¬x₀)`. -/
private def contraCNF : CNF (Fin 1) :=
  [[(0, true)], [(0, false)]]

/-- Non-vacuous witness of `PCR → PC` degree projection over `ZMod 3`. -/
example :
    PC.RefutableInDegree (contraCNF.toBoolPolys (ZMod 3) ++ boolAxioms (Fin 1) (ZMod 3)) 1 := by
  have hpcr : PC.RefutableInDegree (contraCNF.toPCRPolys (ZMod 3)) 1 := by
    let q₁ : MvPolynomial (Literal (Fin 1)) (ZMod 3) := X (0, false)
    let q₂ : MvPolynomial (Literal (Fin 1)) (ZMod 3) := X (0, true)
    let qc : MvPolynomial (Literal (Fin 1)) (ZMod 3) := PCR.complementAxiom 0
    have hq₁ : q₁ ∈ contraCNF.toPCRPolys (ZMod 3) := by
      have : Clause.toPCRPoly [(0, true)] (ZMod 3) = q₁ := by
        simp [q₁, Clause.toPCRPoly_eq_prod, Std.Sat.Literal.negate]
      exact this ▸ CNF.toPCRPoly_mem_toPCRPolys (by simp [contraCNF])
    have hq₂ : q₂ ∈ contraCNF.toPCRPolys (ZMod 3) := by
      have : Clause.toPCRPoly [(0, false)] (ZMod 3) = q₂ := by
        simp [q₂, Clause.toPCRPoly_eq_prod, Std.Sat.Literal.negate]
      exact this ▸ CNF.toPCRPoly_mem_toPCRPolys (by simp [contraCNF])
    have hqc : qc ∈ contraCNF.toPCRPolys (ZMod 3) :=
      contraCNF.axioms_subset_toPCRPolys (PCR.complementAxiom_mem_axioms 0)
    have h1 : PC.IsProof (contraCNF.toPCRPolys (ZMod 3)) [1, q₁ + q₂, qc, q₂, q₁] := by
      have h0 := ((PC.IsProof.nil.mem hq₁).mem hq₂).mem hqc
      have hsum : (C (1 : ZMod 3) * q₁ + C (1 : ZMod 3) * q₂) = q₁ + q₂ := by simp
      have ha : PC.IsProof (contraCNF.toPCRPolys (ZMod 3)) [q₁ + q₂, qc, q₂, q₁] :=
        hsum ▸ h0.linear 1 1 (by simp) (by simp)
      have hone : (C (1 : ZMod 3) * (q₁ + q₂) + C (-1 : ZMod 3) * qc) = 1 := by
        simp [q₁, q₂, qc, PCR.complementAxiom]
        ring
      exact hone ▸ ha.linear 1 (-1) (by simp) (by simp)
    refine ⟨_, h1, by simp, ?_⟩
    rw [PC.degree_le_iff]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · simp
    · exact (totalDegree_add _ _).trans (max_le
        ((totalDegree_monomial_le _ _).trans (by simp))
        ((totalDegree_monomial_le _ _).trans (by simp)))
    · exact PCR.totalDegree_complementAxiom_le 0
    · exact (totalDegree_monomial_le _ _).trans (by simp)
    · exact (totalDegree_monomial_le _ _).trans (by simp)
  exact hpcr.of_pcr (k := 1) fun c hc => by
    simp only [contraCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp

/-- Triangle graph `K₃` with a single charged vertex. -/
private def triangleEnds : Fin 3 → Sym2 (Fin 3)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(2, 0)

private def triangleCharge : Fin 3 → Bool
  | 0 => true
  | _ => false

private theorem triangle_connected : (Multigraph.toSimpleGraph triangleEnds).Connected :=
  (Multigraph.connected_toSimpleGraph_iff triangleEnds).2 ⟨⟨0⟩, by decide⟩

private theorem triangle_incidence_le (v : Fin 3) :
    #(Multigraph.incidence triangleEnds v) ≤ 2 := by
  fin_cases v <;> decide

/-- Graph-level `PCR` degree lower bound instantiated on `K₃` over `ℚ`. -/
example {d : ℕ}
    (hd : PC.RefutableInDegree ((CNF.tseitinFormula triangleEnds triangleCharge).toPCRPolys ℚ) d) :
    Multigraph.minBalancedCut triangleEnds ≤ 2 * max d 2 :=
  Tseitin.minBalancedCut_le_two_mul_of_pcr_refutableInDegree two_ne_zero triangle_connected
    triangle_incidence_le hd

/-- Non-vacuous instantiation of the linear `PCR` degree lower bound at `n = 4320001` over
`ZMod 3`. -/
example : ∃ m ≤ 120 * 4320001, ∃ φ : CNF (Fin m), ¬ φ.Satisfiable ∧
    ∀ d, PC.RefutableInDegree (φ.toPCRPolys (ZMod 3)) d → 4320001 ≤ 36000 * d := by
  obtain ⟨m, hm, φ, -, -, hunsat, hpcr⟩ :=
    CNF.exists_forall_pcr_refutableInDegree_le.{0} 4320001 le_rfl
  exact ⟨m, hm, φ, hunsat, hpcr (ZMod 3) (by decide)⟩

end CslibFrontierTests.ProofComplexity.PCRProjection
