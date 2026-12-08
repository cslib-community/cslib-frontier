/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CNF.XorCNF

/-!
# Tests for `XorCNF`
-/

namespace CslibFrontierTests.Logics.Propositional.CNF.XorCNF

open Finset Cslib.Logic.PL

/-- A single 3-variable parity equation `x₀ ⊕ x₁ ⊕ x₂ = true` expands to 4 clauses of length 3,
is satisfied by `x = (· = 0)` (odd weight `1`), and is falsified by `x = (· ≠ 2)`
(even weight `2`). -/
example :
    let H : Fin 1 → Finset (Fin 3) := fun _ => {0, 1, 2}
    let b : Fin 1 → Bool := fun _ => true
    let aSat : Fin 3 → Bool := fun i => decide (i = 0)
    let aUnsat : Fin 3 → Bool := fun i => decide (i ≠ 2)
    (xorCNF H b).length = 4 ∧
      (∀ c ∈ xorCNF H b, c.length = 3) ∧
      (xorCNF H b).eval aSat = true ∧
      (xorCNF H b).eval aUnsat = false := by
  intro H b aSat aUnsat
  have hk : ∀ e : Fin 1, #(H e) = 3 := fun _ => rfl
  refine ⟨length_xorCNF_eq_four_mul hk b, fun c hc => length_of_mem_xorCNF hk b hc, ?_, ?_⟩
  · rw [CNF.eval_eq_true_iff]
    intro c hc
    simp only [xorCNF, List.mem_flatMap, List.mem_finRange, true_and] at hc
    obtain ⟨e, he⟩ := hc
    exact (CNF.eval_eq_true_iff aSat _).1
      ((CNF.eval_parityOnEq_eq_true_iff (H e) (b e) aSat).2 (by decide)) c he
  · rw [Bool.eq_false_iff]
    intro heval
    have h0 := (CNF.eval_parityOnEq_eq_true_iff (H 0) (b 0) aUnsat).1 <|
      (CNF.eval_eq_true_iff aUnsat _).2 fun c hc =>
        (CNF.eval_eq_true_iff aUnsat _).1 heval c
          (List.mem_flatMap.2 ⟨0, List.mem_finRange 0, hc⟩)
    exact absurd h0 (by decide)

/-- Two copies of `{0, 1, 2}` with opposite parities (`false` vs `true`) yield an unsatisfiable
8-clause 3-CNF. -/
example :
    let H : Fin 2 → Finset (Fin 3) := fun _ => {0, 1, 2}
    let b : Fin 2 → Bool := fun e => decide (e = 1)
    (xorCNF H b).length = 8 ∧ ¬ (xorCNF H b).Satisfiable := by
  intro H b
  refine ⟨length_xorCNF_eq_four_mul (fun _ => rfl) b, fun ⟨a, ha⟩ => ?_⟩
  have hmem (e : Fin 2) : (CNF.parityOnEq (H e) (b e)).eval a = true :=
    (CNF.eval_eq_true_iff a _).2 fun c hc =>
      (CNF.eval_eq_true_iff a _).1 ha c (List.mem_flatMap.2 ⟨e, List.mem_finRange e, hc⟩)
  have h0 := (CNF.eval_parityOnEq_eq_true_iff (H 0) (b 0) a).1 (hmem 0)
  have h1 := (CNF.eval_parityOnEq_eq_true_iff (H 1) (b 1) a).1 (hmem 1)
  exact Bool.false_ne_true (h0.symm.trans h1)

/-- General `CNF.length_parityOnEq`: a 1-variable parity constraint expands to `1` clause and a
4-variable parity constraint expands to `8` clauses. -/
example :
    (CNF.parityOnEq ({0} : Finset (Fin 4)) false).length = 1 ∧
      (CNF.parityOnEq ({0, 1, 2, 3} : Finset (Fin 4)) true).length = 8 :=
  ⟨CNF.length_parityOnEq (by decide) false, CNF.length_parityOnEq (by decide) true⟩

end CslibFrontierTests.Logics.Propositional.CNF.XorCNF
