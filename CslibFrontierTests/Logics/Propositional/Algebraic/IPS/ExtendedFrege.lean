/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.IPS.ExtendedFrege
import Mathlib.Data.ZMod.Basic

/-!
# Concrete checks for `EF ≤ IPS_LIN` and `Frege ≤ VP-IPS_LIN`

Verified witnesses via strict `module` import:

* Explicit `EF.IsProof` exercising `hyp`, `ax` (`dne`), `mp`, and `ext` (fresh extension variable
  `1 : Fin 2` defined via `1 ↔ 0 ∧ 0`) on the unsatisfiable duplicate-free CNF
  `[[(0, true)], [(0, false)]]`, compiled into `IPS_LIN` over both `ℤ` and `ZMod 2` (char 2) and
  certifying unsatisfiability via `CNF.not_satisfiable_of_ips`.
* Explicit `EF` and `Frege` refutations on a CNF with duplicate literals
  `[[(0, true), (0, true)], [(0, false)]]` compiled via `CNF.ips_refutableInLinearSize_of_ef` and
  `CNF.ips_refutableInLinearSizeAndDegree_of_frege` over `ℤ` and `ZMod 2`.
* Concrete `Proposition.eval_truthPoly`, `Proposition.eval_falsityPoly`, and duplicate-literal
  `Clause.falsityPoly_toFormula` witnesses.
-/

-- Regression tests intentionally export no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.Algebraic.IPS.ExtendedFrege

open Cslib.Logic.PL Cslib.Logic.PL.Algebraic Frege.Formula

/-! ### 1. Explicit `EF` refutation with `ext`, `ax`, `mp`, `hyp` over `ℤ` and `ZMod 2` -/

private def unitUnsatCNF : CNF (Fin 2) := [[(0, true)], [(0, false)]]

private theorem ef_refutation_unitUnsat :
    ∃ s, EF.RefutableInSize (unitUnsatCNF.map Clause.toFormula) s := by
  let Γ := unitUnsatCNF.map Clause.toFormula
  let v0 : Frege.Formula (Fin 2) := var 0
  let v1 : Frege.Formula (Fin 2) := var 1
  let hpos : Frege.Formula (Fin 2) := imp (Proposition.neg v0) ⊥
  let hneg : Frege.Formula (Fin 2) := imp v0 ⊥
  let extLine : Frege.Formula (Fin 2) := Frege.Formula.iff v1 (.and v0 v0)
  let dneLine : Frege.Formula (Fin 2) := imp (Proposition.neg (Proposition.neg v0)) v0
  have h1 : EF.IsProof Γ ⊥ [hpos] :=
    EF.IsProof.nil.hyp (List.mem_map.2 ⟨[(0, true)], by simp [unitUnsatCNF], rfl⟩)
  have h2 : EF.IsProof Γ ⊥ [hneg, hpos] :=
    h1.hyp (List.mem_map.2 ⟨[(0, false)], by simp [unitUnsatCNF], rfl⟩)
  have h3 : EF.IsProof Γ ⊥ [extLine, hneg, hpos] :=
    h2.ext (v := (1 : Fin 2)) (ψ := .and v0 v0)
      (by simp [v0, Proposition.atoms])
      (by
        intro γ hγ
        simp only [Γ, unitUnsatCNF, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hγ
        rcases hγ with rfl | rfl <;>
          simp [Clause.toFormula, Frege.Formula.imps, Literal.negFormula, var, Proposition.atoms])
      (by simp [Proposition.atoms])
      (by
        intro χ hχ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl <;>
          simp [hneg, hpos, v0, Proposition.atoms])
  have h4 : EF.IsProof Γ ⊥ [dneLine, extLine, hneg, hpos] :=
    h3.ax (Frege.IsAxiom.dne v0)
  have h5 : EF.IsProof Γ ⊥ [v0, dneLine, extLine, hneg, hpos] :=
    h4.mp (ψ := hpos) (by simp) (by simp [dneLine, hpos, Proposition.neg])
  have h6 : EF.IsProof Γ ⊥ [⊥, v0, dneLine, extLine, hneg, hpos] :=
    h5.mp (ψ := v0) (by simp) (by simp [hneg])
  exact ⟨Frege.proofSize _, _, h6, List.mem_cons_self, le_rfl⟩

example :
    (∃ s, IPS.RefutableInLinearSize (unitUnsatCNF.toBoolPolys ℤ ++ boolAxioms (Fin 2) ℤ) s) ∧
    ¬ unitUnsatCNF.Satisfiable := by
  obtain ⟨s, hs⟩ := ef_refutation_unitUnsat
  have hnd : ∀ c ∈ unitUnsatCNF, c.Nodup := by
    intro c hc
    simp only [unitUnsatCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp
  have hips := CNF.ips_refutableInLinearSize_of_ef_of_nodup (R := ℤ) hnd hs
  exact ⟨⟨23 * s, hips⟩, CNF.not_satisfiable_of_ips hips.refutableInSize⟩

example :
    ∃ s, IPS.RefutableInLinearSize
      (unitUnsatCNF.toBoolPolys (ZMod 2) ++ boolAxioms (Fin 2) (ZMod 2)) s := by
  obtain ⟨s, hs⟩ := ef_refutation_unitUnsat
  exact ⟨_, CNF.ips_refutableInLinearSize_of_ef hs⟩

example :
    ∃ s d, IPS.RefutableInLinearSizeAndDegree
      (unitUnsatCNF.toBoolPolys ℤ ++ boolAxioms (Fin 2) ℤ) s d := by
  let Γ := unitUnsatCNF.map Clause.toFormula
  let v0 : Frege.Formula (Fin 2) := var 0
  let hpos : Frege.Formula (Fin 2) := imp (Proposition.neg v0) ⊥
  let hneg : Frege.Formula (Fin 2) := imp v0 ⊥
  let dneLine : Frege.Formula (Fin 2) := imp (Proposition.neg (Proposition.neg v0)) v0
  have h1 : Frege.IsProof Γ [hpos] :=
    Frege.IsProof.nil.hyp (List.mem_map.2 ⟨[(0, true)], by simp [unitUnsatCNF], rfl⟩)
  have h2 : Frege.IsProof Γ [hneg, hpos] :=
    h1.hyp (List.mem_map.2 ⟨[(0, false)], by simp [unitUnsatCNF], rfl⟩)
  have h3 : Frege.IsProof Γ [dneLine, hneg, hpos] := h2.ax (Frege.IsAxiom.dne v0)
  have h4 : Frege.IsProof Γ [v0, dneLine, hneg, hpos] :=
    h3.mp (φ := hpos) (by simp) (by simp [dneLine, hpos, Proposition.neg])
  have h5 : Frege.IsProof Γ [⊥, v0, dneLine, hneg, hpos] :=
    h4.mp (φ := v0) (by simp) (by simp [hneg])
  have hnd : ∀ c ∈ unitUnsatCNF, c.Nodup := by
    intro c hc
    simp only [unitUnsatCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp
  exact ⟨_, _, CNF.ips_refutableInLinearSizeAndDegree_of_frege_of_nodup hnd h5 List.mem_cons_self⟩

/-! ### 2. Duplicate-literal CNF refutation over `ℤ` and `ZMod 2` -/

private def dupUnsatCNF : CNF (Fin 1) := [[(0, true), (0, true)], [(0, false)]]

private theorem frege_refutation_dupUnsat :
    ∃ L, Frege.IsProof (dupUnsatCNF.map Clause.toFormula) L ∧ (⊥ : Frege.Formula (Fin 1)) ∈ L := by
  let Γ := dupUnsatCNF.map Clause.toFormula
  let v0 : Frege.Formula (Fin 1) := var 0
  let hpos : Frege.Formula (Fin 1) := imp (Proposition.neg v0) ⊥
  let hneg : Frege.Formula (Fin 1) := imp v0 ⊥
  let dneLine : Frege.Formula (Fin 1) := imp (Proposition.neg (Proposition.neg v0)) v0
  have h1 : Frege.IsProof Γ [hpos] :=
    Frege.IsProof.nil.hyp
      (List.mem_map.2 ⟨[(0, true), (0, true)], by simp [dupUnsatCNF], by decide⟩)
  have h2 : Frege.IsProof Γ [hneg, hpos] :=
    h1.hyp (List.mem_map.2 ⟨[(0, false)], by simp [dupUnsatCNF], rfl⟩)
  have h3 : Frege.IsProof Γ [dneLine, hneg, hpos] :=
    h2.ax (Frege.IsAxiom.dne v0)
  have h4 : Frege.IsProof Γ [v0, dneLine, hneg, hpos] :=
    h3.mp (φ := hpos) (by simp) (by simp [dneLine, hpos, Proposition.neg])
  have h5 : Frege.IsProof Γ [⊥, v0, dneLine, hneg, hpos] :=
    h4.mp (φ := v0) (by simp) (by simp [hneg])
  exact ⟨_, h5, List.mem_cons_self⟩

example :
    ∃ s d, IPS.RefutableInLinearSizeAndDegree
      (dupUnsatCNF.toBoolPolys ℤ ++ boolAxioms (Fin 1) ℤ) s d := by
  obtain ⟨L, hL, hbot⟩ := frege_refutation_dupUnsat
  exact ⟨_, _, CNF.ips_refutableInLinearSizeAndDegree_of_frege hL hbot⟩

example :
    ∃ s, IPS.RefutableInLinearSize
      (dupUnsatCNF.toBoolPolys (ZMod 2) ++ boolAxioms (Fin 1) (ZMod 2)) s := by
  obtain ⟨L, hL, hbot⟩ := frege_refutation_dupUnsat
  exact ⟨_, CNF.ips_refutableInLinearSize_of_ef ⟨L, hL.toEF ⊥, hbot, le_rfl⟩⟩

/-! ### 3. Concrete proposition arithmetization and duplicate-clause witnesses -/

example :
    MvPolynomial.eval (Cslib.BitString.bitPoint (fun _ : Fin 1 => true))
      ((Proposition.imp (.atom 0) ⊥).falsityPoly ℤ) = 1 ∧
    ((Clause.toFormula ([(0, true), (0, true)] : Clause (Fin 1))).falsityPoly ℤ) =
      Clause.toBoolPoly ℤ [(0, true)] := by
  refine ⟨?_, ?_⟩
  · rw [Proposition.eval_falsityPoly]
    decide
  · rw [Clause.falsityPoly_toFormula]
    rfl

end CslibFrontierTests.Logics.Propositional.Algebraic.IPS.ExtendedFrege
