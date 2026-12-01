/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

import CslibFrontier.Logics.Propositional.Frege.Pigeonhole
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! Concrete clients for `Frege.addBits`, `Frege.countBits`, the exposed predicate evaluation laws
(`Formula.eval_eqNat`, `Formula.eval_relNat`, `Formula.eval_leAddNat`), Buss's polynomial-size
Frege refutation of `PHP^4_3`, and the non-simulation of Frege by resolution on `PHP^{n+1}_n`. -/

namespace CslibFrontierTests.ProofComplexity.FregePigeonhole

open Cslib.BitString (lsbValue)
open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula

/-- `addBits` adds two equal-length bit vectors semantically and produces one extra carry bit. -/
example (σ : Fin 4 → Bool) :
    let X : List (Formula (Fin 4)) := [var 0, var 1]
    let Y : List (Formula (Fin 4)) := [var 2, var 3]
    (addBits X Y).length = 3 ∧
      lsbValue ((addBits X Y).map (Proposition.eval σ)) =
        lsbValue (X.map (Proposition.eval σ)) + lsbValue (Y.map (Proposition.eval σ)) :=
  ⟨addBits_length _ _ rfl, lsbValue_map_addBits σ _ _ rfl⟩

/-- `countBits` at height `H` over atom leaves produces `H + 1` count bits each bounded by
`2 * 90 ^ H`, and evaluates under any valuation `σ` to the number of true leaves in
`[0, 2 ^ H)`. -/
example (σ : ℕ → Bool) (H : ℕ) :
    let leaf : ℕ → Formula ℕ := var
    (countBits leaf H 0).length = H + 1 ∧
      lsbValue ((countBits leaf H 0).map (Proposition.eval σ)) =
        cntRange (fun i => (leaf i).eval σ) 0 (2 ^ H) ∧
      ∀ x ∈ countBits leaf H 0, x.size ≤ 2 * 90 ^ H * 1 :=
  ⟨countBits_length _ H 0, lsbValue_map_countBits σ _ H 0,
    countBits_size_le _ le_rfl (fun _ => le_rfl) le_rfl 0⟩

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

/-- Buss's polynomial-size Frege refutation instantiated at `PHP^4_3`. -/
example :
    ∃ L, Frege.IsProof ((CNF.pigeonhole 4 3).map Clause.toFormula) L ∧
      (⊥ : Frege.Formula (Fin 4 × Fin 3)) ∈ L ∧
      Frege.proofSize L ≤ 2 ^ 92 * 5 ^ 20 :=
  CNF.exists_frege_refutation_pigeonhole_poly 3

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
