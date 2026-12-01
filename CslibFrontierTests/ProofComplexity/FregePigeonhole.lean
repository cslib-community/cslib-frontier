/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

import CslibFrontier.Logics.Propositional.Frege.Pigeonhole

/-! Concrete clients for `Frege.addBits`, `Frege.countBits`,
`CNF.exists_frege_refutation_pigeonhole_poly`, `CNF.frege_pigeonhole_poly_and_resolution_exp`, and
`CNF.frege_exponential_separation_resolution`. -/

namespace CslibFrontierTests.ProofComplexity.FregePigeonhole

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula

/-- `bval` interprets little-endian bit lists as natural numbers. -/
example : bval [true, false, true] = 5 := by decide

/-- `addBits` adds two equal-length bit vectors semantically and produces one extra carry bit. -/
example (σ : Fin 4 → Bool) :
    let X : List (Formula (Fin 4)) := [var 0, var 1]
    let Y : List (Formula (Fin 4)) := [var 2, var 3]
    (addBits X Y).length = 3 ∧
      bval ((addBits X Y).map (Proposition.eval σ)) =
        bval (X.map (Proposition.eval σ)) + bval (Y.map (Proposition.eval σ)) :=
  ⟨addBits_length _ _ rfl, bval_map_addBits σ _ _ rfl⟩

/-- `countBits` at height `H` over atom leaves produces `H + 1` count bits each bounded by
`2 * 90 ^ H`, and evaluates under any valuation `σ` to the number of true leaves in
`[0, 2 ^ H)`. -/
example (σ : ℕ → Bool) (H : ℕ) :
    let leaf : ℕ → Formula ℕ := var
    (countBits leaf H 0).length = H + 1 ∧
      bval ((countBits leaf H 0).map (Proposition.eval σ)) =
        cntRange (fun i => (leaf i).eval σ) 0 (2 ^ H) ∧
      ∀ x ∈ countBits leaf H 0, x.size ≤ 2 * 90 ^ H * 1 :=
  ⟨countBits_length _ H 0, bval_map_countBits σ _ H 0,
    countBits_size_le _ le_rfl (fun _ => le_rfl) le_rfl 0⟩

/-- Buss's polynomial-size Frege refutation of `PHP^4_3`. -/
example :
    ∃ L, Frege.IsProof ((CNF.pigeonhole 4 3).map Clause.toFormula) L ∧
      (⊥ : Frege.Formula (Fin 4 × Fin 3)) ∈ L ∧
      Frege.proofSize L ≤ 2 ^ 92 * 5 ^ 20 :=
  CNF.exists_frege_refutation_pigeonhole_poly 3

/-- Simultaneous polynomial Frege upper bound and Haken's exponential resolution lower bound on
`PHP^{n+1}_n`. -/
example (n : ℕ) :
    (∃ L, Frege.IsProof ((CNF.pigeonhole (n + 1) n).map Clause.toFormula) L ∧
      (⊥ : Frege.Formula (Fin (n + 1) × Fin n)) ∈ L ∧
      Frege.proofSize L ≤ 2 ^ 92 * (n + 2) ^ 20) ∧
    (∀ s, (CNF.pigeonhole (n + 1) n).RefutableInSize s → 2 ^ (n / 24) ≤ s) :=
  CNF.frege_pigeonhole_poly_and_resolution_exp n

/-- Exponential separation of Frege from resolution on `PHP^{n+1}_n`. -/
example (c d : ℕ) :
    ∃ n, (∃ L, Frege.IsProof ((CNF.pigeonhole (n + 1) n).map Clause.toFormula) L ∧
        (⊥ : Frege.Formula (Fin (n + 1) × Fin n)) ∈ L ∧
        Frege.proofSize L ≤ 2 ^ 92 * (n + 2) ^ 20) ∧
      ∀ s ≤ c * (n + 2) ^ d, ¬ (CNF.pigeonhole (n + 1) n).RefutableInSize s :=
  CNF.frege_exponential_separation_resolution c d

end CslibFrontierTests.ProofComplexity.FregePigeonhole
