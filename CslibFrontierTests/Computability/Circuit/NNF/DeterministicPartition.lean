/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.NNF.DeterministicPartition
import Mathlib.Tactic.FinCases

/-! # Tests for disjoint balanced-rectangle partitions of deterministic decomposable NNFs -/

namespace CslibFrontierTests.Computability.Circuit.NNF.DeterministicPartition

open Set Function Cslib.Circuits Cslib.Circuits.NNF Cslib.Communication.MultiPartition

-- Concrete 3-node d-DNNF computing `x 0 && x 1` on `Fin 3` partitions its accepted set into
-- 3 pairwise-disjoint balanced rectangles.
example : ∃ R : Fin 3 → Set (Fin 3 → Bool),
    IsCover ((fun x : Fin 3 → Bool => x 0 && x 1) ⁻¹' {true}) R ∧ Pairwise (Disjoint on R) := by
  let C : NNF (Fin 3) (Fin 3) :=
    { gate := fun | 0 => .lit 0 true | 1 => .lit 1 true | 2 => .and 0 1
      rank := Fin.val
      root := 2
      and_lt := fun v l r h => by
        fin_cases v <;> cases h
        decide
      or_lt := fun v l r h => by
        fin_cases v <;> cases h }
  have hdec : C.IsDecomposable := fun v l r h => by
    fin_cases v <;> cases h
    rw [C.vars_lit (v := 0) rfl, C.vars_lit (v := 1) rfl]
    decide
  have hdet : C.IsDeterministic := fun v l r h => by
    fin_cases v <;> cases h
  have hf : C.toFun = fun x : Fin 3 → Bool => x 0 && x 1 := funext fun x => by
    change C.eval x 2 = _
    rw [C.eval_and rfl, C.eval_lit (v := 0) rfl, C.eval_lit (v := 1) rfl]
    simp
  have h := exists_disjoint_balanced_partition hdec hdet (by decide)
  rw [hf] at h
  rwa [show C.size = 3 from Fintype.card_fin 3] at h

-- Concrete 7-node d-DNNF computing `x 0 || (!x 0 && (x 1 && x 2))` on `Fin 4`, exercising an
-- unbalanced deterministic `∨`-root with a small left child (`3 * 1 < 4`) and descent along the
-- right child through an unbalanced `∧`-gate to a balanced `∧`-gate.
example : ∃ R : Fin 7 → Set (Fin 4 → Bool),
    IsCover ((fun x : Fin 4 → Bool => x 0 || (!x 0 && (x 1 && x 2))) ⁻¹' {true}) R ∧
    Pairwise (Disjoint on R) := by
  let C : NNF (Fin 4) (Fin 7) :=
    { gate := fun
        | 0 => .lit 0 true
        | 1 => .lit 0 false
        | 2 => .lit 1 true
        | 3 => .lit 2 true
        | 4 => .and 2 3
        | 5 => .and 1 4
        | 6 => .or 0 5
      rank := Fin.val
      root := 6
      and_lt := fun v l r h => by
        fin_cases v <;> cases h <;> decide
      or_lt := fun v l r h => by
        fin_cases v <;> cases h
        decide }
  have hv0 : C.vars 0 = {0} := C.vars_lit rfl
  have hv1 : C.vars 1 = {0} := C.vars_lit rfl
  have hv2 : C.vars 2 = {1} := C.vars_lit rfl
  have hv3 : C.vars 3 = {2} := C.vars_lit rfl
  have hv4 : C.vars 4 = {1, 2} := by
    rw [C.vars_and rfl, hv2, hv3]
    rfl
  have hdec : C.IsDecomposable := fun v l r h => by
    fin_cases v <;> cases h
    · rw [hv2, hv3]
      decide
    · rw [hv1, hv4]
      decide
  have hdet : C.IsDeterministic := fun v l r h x ⟨hl, hr⟩ => by
    fin_cases v <;> cases h
    have h0 : C.eval x 0 = x 0 := by
      rw [C.eval_lit rfl]
      simp
    have h1 : C.eval x 1 = !x 0 := by
      rw [C.eval_lit rfl]
      simp
    have h5 : C.eval x 5 = (!x 0 && C.eval x 4) := by
      rw [C.eval_and rfl, h1]
    rw [h0] at hl
    rw [h5, hl] at hr
    simp at hr
  have hf : C.toFun = fun x : Fin 4 → Bool => x 0 || (!x 0 && (x 1 && x 2)) := funext fun x => by
    change C.eval x 6 = _
    rw [C.eval_or rfl, C.eval_lit (v := 0) rfl, C.eval_and (v := 5) rfl,
      C.eval_lit (v := 1) rfl, C.eval_and (v := 4) rfl, C.eval_lit (v := 2) rfl,
      C.eval_lit (v := 3) rfl]
    simp
  have h := exists_disjoint_balanced_partition hdec hdet (by decide)
  rw [hf] at h
  rwa [show C.size = 7 from Fintype.card_fin 7] at h

end CslibFrontierTests.Computability.Circuit.NNF.DeterministicPartition
