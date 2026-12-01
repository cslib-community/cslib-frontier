/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

import CslibFrontier.Logics.Propositional.Frege.Pigeonhole
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! Concrete computational tests for ripple-carry addition (`Frege.addBits`), binary counting trees
(`Frege.countBits`), the public predicate evaluation laws (`Formula.eval_eqNat`,
`Formula.eval_relNat`, `Formula.eval_leAddNat`), and ruling out a concrete cubic translation from
Frege AST size to resolution line count on `PHP^{n+1}_n`. -/

namespace CslibFrontierTests.ProofComplexity.FregePigeonhole

open Cslib.BitString (lsbValue)
open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula

/-- Concrete ripple-carry propagation through `addBits`: adding `3` (`[true, true]`) and `1`
(`[true, false]`) propagates a carry across both positions to produce `4` (`[false, false, true]`),
and `3 + 3 = 6` (`[false, true, true]`). -/
example :
    let σ₁ : Fin 4 → Bool | 0 => true | 1 => true | 2 => true | 3 => false
    let σ₂ : Fin 4 → Bool | 0 => true | 1 => true | 2 => true | 3 => true
    let S : List (Formula (Fin 4)) := addBits [var 0, var 1] [var 2, var 3]
    S.map (Proposition.eval σ₁) = [false, false, true] ∧
      lsbValue (S.map (Proposition.eval σ₁)) = 4 ∧
      S.map (Proposition.eval σ₂) = [false, true, true] ∧
      lsbValue (S.map (Proposition.eval σ₂)) = 6 := by
  decide

/-- Concrete 4-leaf `countBits` tree at height `2`: evaluates `[true, false, true, true]` to binary
`3` (`[true, true, false]`) and `[true, true, true, true]` to binary `4` (`[false, false, true]`).
-/
example :
    let σ₁ : ℕ → Bool | 0 => true | 1 => false | 2 => true | 3 => true | _ => false
    let σ₂ : ℕ → Bool | i => decide (i < 4)
    let C : List (Formula ℕ) := countBits var 2 0
    C.map (Proposition.eval σ₁) = [true, true, false] ∧
      lsbValue (C.map (Proposition.eval σ₁)) = 3 ∧
      C.map (Proposition.eval σ₂) = [false, false, true] ∧
      lsbValue (C.map (Proposition.eval σ₂)) = 4 := by
  decide

/-- Ordinary clients can evaluate opaque `Formula.eqNat`, `Formula.relNat`, and `Formula.leAddNat`
formulas via their public evaluation laws. -/
example :
    let σ : Fin 3 → Bool | 0 => true | 1 => false | 2 => true
    (Formula.eqNat [var 0, var 1, var 2] 5).eval σ = true ∧
      (Formula.relNat (var 1) (var 2) [var 0, var 1] [var 1, var 2]).eval σ = true ∧
      (Formula.leAddNat 4 (var 0) [var 0, var 1, var 2]).eval σ = true := by
  intro σ
  refine ⟨?_, ?_, ?_⟩
  · rw [Formula.eval_eqNat]; decide
  · rw [Formula.eval_relNat]; decide
  · rw [Formula.eval_leAddNat]; decide

/-- No concrete cubic translation `s ↦ s ^ 3 + 10` maps Frege AST refutation size on `PHP^{n+1}_n`
to resolution line count. -/
example :
    ¬ ∀ n s,
      (∃ L, Frege.IsProof ((CNF.pigeonhole (n + 1) n).map Clause.toFormula) L ∧
        (⊥ : Frege.Formula (Fin (n + 1) × Fin n)) ∈ L ∧ Frege.proofSize L ≤ s) →
      (CNF.pigeonhole (n + 1) n).RefutableInSize (s ^ 3 + 10) :=
  fun h => CNF.not_exists_polynomiallyBounded_frege_to_resolution_pigeonhole
    ⟨fun s => s ^ 3 + 10, by fun_prop, h⟩

end CslibFrontierTests.ProofComplexity.FregePigeonhole
