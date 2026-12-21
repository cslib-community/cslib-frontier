/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Space.Savitch
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT.Tautology

/-! Concrete `TQBF` and `TAUTOLOGY` tests, explicit-stack evaluator runs, Savitch's formula on
concrete graphs, and the `[propext]` axiom guard for `QBF.tokens_append_inj`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.TQBF

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Complexity.TQBF Cslib.Reachability

private def forallExistsIff : QBF ℕ := .all 0 (.ex 1 (QBF.iff (.var 0) (.var 1)))
private def existsForallIff : QBF ℕ := .ex 0 (.all 1 (QBF.iff (.var 0) (.var 1)))

/-! ### Concrete formulas, encodings, and `TAUTOLOGY` boundaries -/

example : forallExistsIff ∈ TQBF ∧ existsForallIff ∉ TQBF ∧
    (QBF.ex 0 (.var 0)).and (QBF.all 1 (.var 1)).not ∈ TQBF ∧
    QBF.ex 0 (.all 0 (.var 0)) ∉ TQBF ∧ QBF.all 0 (.ex 0 (.var 0)) ∈ TQBF ∧
    (QBF.var 0).or (QBF.var 0).not ∉ TQBF ∧ QBF.all 1 ((QBF.var 0).or (QBF.var 0).not) ∉ TQBF ∧
    QBF.top ∈ TQBF ∧ QBF.bot ∉ TQBF ∧ QBF.var 7 ∉ TQBF ∧
    (QBF.top.and QBF.bot).not ∈ TQBF ∧ QBF.all 3 QBF.top ∈ TQBF ∧
    QBF.ofCNF [[]] ∉ TQBF :=
  ⟨⟨by decide, rfl⟩, fun h => absurd h.2 (by decide), ⟨by decide, rfl⟩,
    fun h => absurd h.2 (by decide), ⟨by decide, rfl⟩,
    fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide),
    ⟨rfl, rfl⟩, fun h => absurd h.2 (by decide), fun h => absurd h.1 (by decide),
    ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, fun h => absurd h.2 (by decide)⟩

example : (QBF.var 0).or (QBF.var 0).not ∈ TAUTOLOGY ∧
    QBF.var 0 ∉ TAUTOLOGY ∧ QBF.all 0 QBF.top ∉ TAUTOLOGY ∧
    ((QBF.var 0).and (QBF.var 1).not).tokens.reverse.foldl
      (QBF.evalStep fun v => [0].contains v) [] = [true] := by
  refine ⟨mem_TAUTOLOGY.2 ⟨by simp, fun σ => by cases σ 0 <;> simp_all⟩,
    fun h => by simpa using (mem_TAUTOLOGY.1 h).2 fun _ => false,
    fun h => by simpa using (mem_TAUTOLOGY.1 h).1, ?_⟩
  rw [QBF.foldl_evalStep (by simp)]; simp

example : QBF.top.tokens = [(.top, 0)] ∧
    encQBF .top = [true, true, true, true, true, false, false] ∧
    forallExistsIff.tokens = [(.all, 0), (.ex, 1), (.or, 0), (.and, 0), (.var, 0), (.var, 1),
      (.and, 0), (.not, 0), (.var, 0), (.not, 0), (.var, 1)] ∧
    QBF.conj ([] : List (QBF ℕ)) = .top ∧ QBF.ofClause ([] : Clause ℕ) = .bot ∧
    QBF.ofCNF ([] : CNF ℕ) = .top :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example (φ : QBF ℕ) : encQBF φ ≠ [] ∧ encQBF existsForallIff ≠ encQBF forallExistsIff :=
  ⟨fun h => by
      have := three_mul_length_tokens_le φ; rw [h] at this
      exact QBF.tokens_ne_nil φ (List.eq_nil_of_length_eq_zero (by simpa using this)),
    fun h => absurd (encQBF.injective h) (by decide)⟩

/-! ### Explicit-stack evaluator runs -/

example : callSteps forallExistsIff = 77 ∧
    step^[77] (init forallExistsIff) = ⟨[], [], some true, true⟩ ∧
    step^[77] (init existsForallIff) = ⟨[], [], some false, true⟩ ∧
    step^[5] (init (.ex 0 (.var 0))) = ⟨[], [], some true, true⟩ ∧
    step (init (.var 3)) = ⟨[], [], some false, false⟩ ∧
    (step^[7] (init ((QBF.var 0).or (QBF.var 0).not))).answer = false ∧
    step ⟨[], [], none, true⟩ = ⟨[], [], some false, true⟩ ∧
    evaluate forallExistsIff = true ∧ evaluate existsForallIff = false :=
  ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, evaluate_eq_true_iff.mpr ⟨by decide, rfl⟩,
    by rw [evaluate_eq]; decide⟩

/-! ### Savitch's formula on concrete graphs -/

private theorem base_top (σ : ℕ → Bool) :
    QBF.top.eval σ = reach (fun _ _ => true) 1 0 (block σ 1 0 0) (block σ 1 1 0) := by
  simp [reach]

private theorem base_eq (σ : ℕ → Bool) :
    (eqBlock 1 0 0 1 0).eval σ = reach (fun _ _ => false) 1 0 (block σ 1 0 0) (block σ 1 1 0) := by
  simp [reach, eval_eqBlock]

private theorem freeVars_eq :
    ∀ x ∈ (eqBlock 1 0 0 1 0).freeVars, x ∈ blockVars 1 0 0 ∨ x ∈ blockVars 1 1 0 :=
  fun _ hx => mem_freeVars_eqBlock hx

example : savitchFormula 1 1 .top [false] [true] ∈ TQBF ∧
    savitchFormula 1 2 (eqBlock 1 0 0 1 0) [false] [true] ∉ TQBF ∧
    savitchFormula 1 2 (eqBlock 1 0 0 1 0) [true] [true] ∈ TQBF ∧
    savitchFormula 0 3 .top [] [] ∈ TQBF := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_TQBF_iff_of_closed (closed_savitchFormula (by simp) 1 _ _) (fun _ => false),
      eval_savitchFormula base_top 1 rfl rfl]; decide
  · rw [mem_TQBF_iff_of_closed (closed_savitchFormula freeVars_eq 2 _ _) (fun _ => false),
      eval_savitchFormula base_eq 2 rfl rfl]; decide
  · rw [mem_TQBF_iff_of_closed (closed_savitchFormula freeVars_eq 2 _ _) (fun _ => false),
      eval_savitchFormula base_eq 2 rfl rfl]; decide
  · have hbase (σ : ℕ → Bool) :
        QBF.top.eval σ = reach (fun _ _ => false) 0 0 (block σ 0 0 0) (block σ 0 1 0) := by
      simp [reach, block, blockVars]
    rw [mem_TQBF_iff_of_closed (closed_savitchFormula (by simp) 3 _ _) (fun _ => false),
      eval_savitchFormula hbase 3 rfl rfl]; decide

/-! ### Axioms -/

/--
info: 'Cslib.Logic.PL.QBF.tokens_append_inj' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.PL.QBF.tokens_append_inj

end CslibFrontierTests.TQBF
