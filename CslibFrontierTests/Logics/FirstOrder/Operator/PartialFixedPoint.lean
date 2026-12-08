/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Logics.FirstOrder.Operator.PartialFixedPoint
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests: First-Order Logic with Partial Fixed Points (`FO(PFP)`)

Concrete finite witnesses exercising:
* stabilizing monotone, non-monotone stabilizing, and oscillating non-stabilizing operators under
  `PFP.pfpVal` (`pfpVal_eq_of_fix`, `pfpVal_eq_empty_of_forall_ne`);
* syntactic and semantic separation between `PFP.policy` (unrestricted) and `LFP.policy` (positive
  recursion) on a non-positive oscillating formula;
* `LFPDefinable.pfpDefinable` on a concrete ordered query.
-/

set_option linter.privateModule false

open FirstOrder Language Cslib.Logic Cslib.Logic.FO

namespace CslibFrontierTests.Logics.FirstOrder.Operator.PartialFixedPoint

/-! ### 1. Monotone stabilizing, oscillating, and non-monotone stabilizing `PFP.pfpVal` witnesses -/

private def reachStep (S : Set (Fin 3)) : Set (Fin 3) :=
  {x | x = 0 ∨ ∃ y ∈ S, y.val + 1 = x.val}

example : PFP.pfpVal reachStep = Set.univ := by
  have h1 : reachStep^[1] ∅ = {0} := by
    ext x
    fin_cases x <;> simp [reachStep]
  have h2 : reachStep^[2] ∅ = {0, 1} := by
    rw [Function.iterate_succ_apply', h1]
    ext x
    fin_cases x <;> simp [reachStep]
  have h3 : reachStep^[3] ∅ = Set.univ := by
    rw [Function.iterate_succ_apply', h2]
    ext x
    fin_cases x <;> simp [reachStep]
  have h4 : reachStep^[4] ∅ = reachStep^[3] ∅ := by
    rw [Function.iterate_succ_apply', h3]
    ext x
    fin_cases x
    · simp only [reachStep, Set.mem_univ, Set.mem_ofPred_eq, iff_true]
      exact Or.inl rfl
    · simp only [reachStep, Set.mem_univ, Set.mem_ofPred_eq, iff_true]
      exact Or.inr ⟨0, trivial, rfl⟩
    · simp only [reachStep, Set.mem_univ, Set.mem_ofPred_eq, iff_true]
      exact Or.inr ⟨1, trivial, rfl⟩
  rw [PFP.pfpVal_eq_of_fix h4, h3]

private theorem pfpVal_compl_eq_empty {α : Type*} [Nonempty α] :
    PFP.pfpVal (fun R : Set α => Rᶜ) = ∅ := by
  have hiter : ∀ t : ℕ, (fun R : Set α => Rᶜ)^[t] ∅ =
      if t % 2 = 0 then ∅ else Set.univ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases h : t % 2 = 0
      · rw [ite_eq_left h, ite_eq_right (by omega : (t + 1) % 2 ≠ 0), Set.compl_empty]
      · rw [ite_eq_right h, ite_eq_left (by omega : (t + 1) % 2 = 0), Set.compl_univ]
  obtain ⟨z⟩ := ‹Nonempty α›
  refine PFP.pfpVal_eq_empty_of_forall_ne fun t ht => ?_
  rw [hiter (t + 1), hiter t] at ht
  by_cases h : t % 2 = 0
  · rw [ite_eq_left h, ite_eq_right (by omega : (t + 1) % 2 ≠ 0)] at ht
    exact Set.notMem_empty z (ht ▸ Set.mem_univ z)
  · rw [ite_eq_right h, ite_eq_left (by omega : (t + 1) % 2 = 0)] at ht
    exact Set.notMem_empty z (ht.symm ▸ Set.mem_univ z)

example : PFP.pfpVal (fun S : Set (Fin 2) => Sᶜ) = ∅ :=
  pfpVal_compl_eq_empty

private noncomputable def nonMonoStab (S : Set (Fin 2)) : Set (Fin 2) :=
  by classical exact if S = ∅ then Set.univ else {(1 : Fin 2)}

example : ¬ Monotone nonMonoStab ∧ PFP.pfpVal nonMonoStab = {(1 : Fin 2)} := by
  refine ⟨?_, ?_⟩
  · intro hmono
    have hsub : nonMonoStab ∅ ⊆ nonMonoStab Set.univ := hmono (Set.empty_subset _)
    have h0 : (0 : Fin 2) ∈ nonMonoStab ∅ := by simp [nonMonoStab]
    have h0' : (0 : Fin 2) ∈ nonMonoStab Set.univ := hsub h0
    have hne : (Set.univ : Set (Fin 2)) ≠ ∅ := Set.univ_nonempty.ne_empty
    simp [nonMonoStab, hne] at h0'
  · have h1 : nonMonoStab^[1] ∅ = Set.univ := by simp [nonMonoStab]
    have hne : (Set.univ : Set (Fin 2)) ≠ ∅ := Set.univ_nonempty.ne_empty
    have h2 : nonMonoStab^[2] ∅ = {(1 : Fin 2)} := by
      rw [Function.iterate_succ_apply', h1]
      simp [nonMonoStab, hne]
    have hne1 : ({(1 : Fin 2)} : Set (Fin 2)) ≠ ∅ := (Set.singleton_nonempty _).ne_empty
    have h3 : nonMonoStab^[3] ∅ = nonMonoStab^[2] ∅ := by
      rw [Function.iterate_succ_apply', h2]
      simp [nonMonoStab, hne1]
    rw [PFP.pfpVal_eq_of_fix h3, h2]

/-! ### 2. Unrestricted `PFP.policy` vs positive `LFP.policy` and ordered `PFPDefinable` -/

private abbrev L0 := Ordered.language Language.empty

private def oscFormula : PFP.Formula L0 [] Empty :=
  PFP.pfp (.neg (.rel .here ![.var (.inr 0)])) ![Ordered.zero Language.empty]

example : oscFormula.wellFormed LFP.policy = false := by decide

example : oscFormula.wellFormed PFP.policy = true := by decide

/-- Evaluating `oscFormula` on any ordered structure yields `False`, since negation oscillates. -/
example (M : Ordered.Structure Language.empty) :
    ¬ oscFormula.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim := by
  rw [oscFormula, PFP.realize_pfp]
  have hstep : PFP.step (L := L0) (.neg (.rel .here ![.var (.inr 0)]))
      ScopedEnv.empty Empty.elim = fun R : Set (Fin 1 → M) => Rᶜ := by
    funext R
    ext xs
    simp only [PFP.step, Operator.Formula.Realize, Set.mem_ofPred_eq, Set.mem_compl_iff]
    have hxs : (fun i : Fin 1 =>
        (![(Term.var (Sum.inr 0) : L0.Term (Empty ⊕ Fin 1))] i).realize
          (Sum.elim Empty.elim xs)) = xs :=
      funext fun i => by fin_cases i; rfl
    rw [hxs]
    rfl
  have : Nonempty (Fin 1 → M) := ⟨fun _ => ⟨0, by have := M.size_ge_two; omega⟩⟩
  rw [hstep, pfpVal_compl_eq_empty]
  exact Set.notMem_empty _

example : Ordered.PFPDefinable (Set.univ : Ordered.Query Language.empty) := by
  have h : Ordered.Definable (Set.univ : Ordered.Query Language.empty) := ⟨⊤, fun _ => by simp⟩
  exact h.lfpDefinable.pfpDefinable

end CslibFrontierTests.Logics.FirstOrder.Operator.PartialFixedPoint
