/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Logics.Propositional.ExtendedFrege
import Mathlib.Tactic.FinCases

/-!
# Client tests for Extended Frege (`EF`)

Exercises `CslibFrontier.Logics.Propositional.ExtendedFrege` from a strict `module` client using
ordinary `import` (zero `import all`, zero `native_decide`):

* Concrete Extended Frege refutation introducing a fresh Cook–Reckhow extension atom `1 : Fin 2`,
  replaying a Frege subproof via `EF.IsProof.cut_frege`, and certifying CNF unsatisfiability via
  `CNF.not_satisfiable_of_ef`.
* Implicational soundness/completeness (`EF.exists_isProof_iff_forall_eval`), CNF completeness
  (`CNF.exists_ef_refutation_iff_not_satisfiable`), `Frege.IsProof.toEF`, and a non-provability
  soundness check on a free atom `var 0`.
* Concrete 2-gate De Morgan Boolean circuit compiled into `EF.circuitExtLines` (`length = 2`,
  `proofSize ≤ 22`), verifying `EF.isProof_circuitExtLines` and both directions of
  `EF.eval_circuitExtLines_iff_eq_trace`.
* Boundary test for `EF.isProof_circuitExtLines` with a non-injective wire map that binds two
  distinct circuit inputs to the same atom `0 : Fin 3` while keeping gate atoms fresh (`1, 2`).
-/

-- Regression tests intentionally export no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.ExtendedFrege

open Cslib.Circuits Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula

/-! ### Concrete Extended Frege extension proof and CNF refutation -/

/-- Unsatisfiable 2-unit CNF `(x₀) ∧ (¬x₀)` over `Fin 2`, leaving atom `1 : Fin 2` fresh for an
`EF` extension step. -/
private def unsatCNF2 : CNF (Fin 2) := [[(0, true)], [(0, false)]]

example : ¬ unsatCNF2.Satisfiable := by
  let Γ : List (Formula (Fin 2)) := unsatCNF2.map Clause.toFormula
  have h1_not_var0 : (1 : Fin 2) ∉ (var (0 : Fin 2)).atoms := by simp [Proposition.atoms]
  have h1_not_Γ : ∀ γ ∈ Γ, (1 : Fin 2) ∉ γ.atoms := by
    simp [Γ, unsatCNF2, Clause.toFormula, Literal.negFormula, Proposition.atoms]
  have h1_not_bot : (1 : Fin 2) ∉ (⊥ : Formula (Fin 2)).atoms := by simp [Proposition.atoms]
  have hExt : EF.IsProof Γ ⊥ [Formula.iff (var 1) (var 0)] :=
    EF.IsProof.nil.ext h1_not_var0 h1_not_Γ h1_not_bot (by simp)
  have hpos_mem : imp (Proposition.neg (var 0)) ⊥ ∈ Γ := by decide
  have hneg_mem : imp (var 0) ⊥ ∈ Γ := List.mem_cons_of_mem _ (by decide)
  have hFrege : Frege.IsProof (Γ ++ [Formula.iff (var 1) (var 0)])
      [⊥, Proposition.neg (var 0), imp (Proposition.neg (var 0)) ⊥] := by
    have p1 : Frege.IsProof (Γ ++ [Formula.iff (var 1) (var 0)])
        [imp (Proposition.neg (var 0)) ⊥] :=
      Frege.IsProof.nil.hyp (List.mem_append_left _ hpos_mem)
    have p2 : Frege.IsProof (Γ ++ [Formula.iff (var 1) (var 0)])
        [Proposition.neg (var 0), imp (Proposition.neg (var 0)) ⊥] :=
      p1.hyp (List.mem_append_left _ hneg_mem)
    exact p2.mp List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨M', hEF, -, hMsize, hmem⟩ :=
    hExt.cut_frege hFrege (fun δ hδ => by simpa using hδ)
  have hRef : EF.RefutableInSize Γ
      (proofSize [⊥, Proposition.neg (var 0), imp (Proposition.neg (var 0)) ⊥] +
        proofSize [Formula.iff (var 1) (var 0)]) :=
    ⟨M' ++ [Formula.iff (var 1) (var 0)], hEF, hmem ⊥ List.mem_cons_self, by
      rw [proofSize_append]
      exact Nat.add_le_add_right hMsize _⟩
  exact CNF.not_satisfiable_of_ef (hRef.mono le_rfl)

example :
    (∃ L, EF.IsProof (unsatCNF2.map Clause.toFormula) ⊥ L ∧ (⊥ : Formula (Fin 2)) ∈ L) ∧
    (∀ φ : Formula (Fin 2), EF.DerivableInSize [φ] φ φ.size) ∧
    (¬ ∃ L, EF.IsProof ([] : List (Formula (Fin 2))) (var 0) L ∧ var 0 ∈ L) := by
  refine ⟨CNF.exists_ef_refutation_iff_not_satisfiable.2 ?_, fun φ => ?_, ?_⟩
  · rintro ⟨σ, hσ⟩
    simp only [unsatCNF2, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true] at hσ
    cases σ 0 <;> simp at hσ
  · refine ⟨[φ], (Frege.IsProof.nil.hyp List.mem_cons_self).toEF φ, List.mem_cons_self, ?_⟩
    simp
  · rw [EF.exists_isProof_iff_forall_eval]
    intro h
    have := h (fun _ => false) (by simp)
    simp at this

/-! ### Concrete Boolean circuit wire-extension compilation in Extended Frege -/

/-- Two-gate De Morgan circuit on 1 input computing `¬x₀ ∧ x₀`. -/
private abbrev contradictionCircuit : Circuit Boolean.signature 1 1 where
  size := 2
  program :=
    (Program.empty.gate (σ := Boolean.signature) ⟨Boolean.Op.not, fun _ => .input 0⟩).gate
      ⟨Boolean.Op.and, fun a => if a = 0 then .gate 0 else .input 0⟩
  outputs := fun _ => .gate 1

example :
    (EF.circuitExtLines id contradictionCircuit.program).length = 2 ∧
    proofSize (EF.circuitExtLines id contradictionCircuit.program) ≤ 22 ∧
    EF.IsProof ([] : List (Formula (Wire 1 2))) ⊥
      (EF.circuitExtLines id contradictionCircuit.program) ∧
    (∀ σ : Wire 1 2 → Bool,
      (∀ χ ∈ EF.circuitExtLines id contradictionCircuit.program, χ.eval σ = true) →
        σ (.gate 1) = false) ∧
    (∀ x : Fin 1 → Bool,
      ∀ χ ∈ EF.circuitExtLines id contradictionCircuit.program,
        χ.eval (contradictionCircuit.program.trace Boolean.interpretation x) = true) := by
  refine ⟨EF.length_circuitExtLines id contradictionCircuit.program,
    EF.proofSize_circuitExtLines_le id contradictionCircuit.program,
    EF.isProof_circuitExtLines (fun _ _ h => h) contradictionCircuit.program
      (fun _ _ h => nomatch h) (by simp [Proposition.atoms]),
    fun σ hσ => ?_,
    fun x => (EF.eval_circuitExtLines_iff_eq_trace id contradictionCircuit.program).2 fun _ => rfl⟩
  have hout :=
    (EF.eval_circuitExtLines_iff_eq_trace id contradictionCircuit.program).1 hσ
      (contradictionCircuit.outputs 0)
  have heval : contradictionCircuit.eval Boolean.interpretation (fun i => σ (.input i)) 0 =
      false := by
    change contradictionCircuit.program.eval Boolean.interpretation
      (fun i => σ (.input i)) (Fin.last 1) = false
    simp only [contradictionCircuit, Program.eval_gate_last, Line.eval, Boolean.interpretation]
    change (!(σ (.input 0)) && σ (.input 0)) = false
    cases σ (.input 0) <;> rfl
  exact hout.trans heval

/-! ### Non-injective input-sharing boundary witness for `isProof_circuitExtLines` -/

/-- Two-input De Morgan program computing `¬x₁ ∧ x₀`. -/
private abbrev twoInputProgram : Program Boolean.signature 2 2 :=
  (Program.empty.gate (σ := Boolean.signature) ⟨Boolean.Op.not, fun _ => .input 1⟩).gate
    ⟨Boolean.Op.and, fun a => if a = 0 then .gate 0 else .input 0⟩

/-- Non-injective wire map binding both inputs `.input 0` and `.input 1` to atom `0 : Fin 3`,
while mapping gates `0, 1` to fresh distinct atoms `1, 2 : Fin 3`. -/
private def sharedInputMap : Wire 2 2 → Fin 3
  | .input _ => 0
  | .gate 0 => 1
  | .gate 1 => 2

example :
    EF.IsProof ([] : List (Formula (Fin 3))) (var 0)
      (EF.circuitExtLines sharedInputMap twoInputProgram) ∧
    ∀ σ : Fin 3 → Bool,
      (∀ χ ∈ EF.circuitExtLines sharedInputMap twoInputProgram, χ.eval σ = true) →
        σ 2 = false := by
  refine ⟨EF.isProof_circuitExtLines ?_ twoInputProgram (fun _ _ h => nomatch h) ?_, fun σ hσ => ?_⟩
  · intro k u hu
    fin_cases k <;> cases u with
    | input i => fin_cases i <;> simp [sharedInputMap] at hu
    | gate j => fin_cases j <;> simp [sharedInputMap] at hu ⊢
  · intro k
    fin_cases k <;> simp [sharedInputMap, Proposition.atoms]
  · have hout :=
      (EF.eval_circuitExtLines_iff_eq_trace sharedInputMap twoInputProgram).1 hσ (.gate 1)
    have htrace : twoInputProgram.trace Boolean.interpretation
        (fun i => σ (sharedInputMap (.input i))) (.gate 1) = false := by
      change twoInputProgram.eval Boolean.interpretation
        (fun i => σ (sharedInputMap (.input i))) (Fin.last 1) = false
      simp only [twoInputProgram, Program.eval_gate_last, Line.eval, Boolean.interpretation,
        sharedInputMap]
      change (!(σ 0) && σ 0) = false
      cases σ 0 <;> rfl
    exact hout.trans htrace

end CslibFrontierTests.Logics.Propositional.ExtendedFrege
