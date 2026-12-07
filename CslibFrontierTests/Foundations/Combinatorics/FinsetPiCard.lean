/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.FinsetPiCard

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.FinsetPiCard`

Concrete cardinality checks for `Finset.card_filter_pi_on`, `Finset.card_filter_forall_ne`, and
`Finset.card_filter_forall_eq`, including empty-subset and empty-predicate boundary cases.
-/

public section

namespace CslibFrontierTests.Foundations.Combinatorics.FinsetPiCard

/-- Functions `Fin 4 → Fin 3` with values `< 2` on `{0, 2}` number `2 ^ 2 * 3 ^ 2 = 36`. -/
example :
    (Finset.univ.filter fun f : Fin 4 → Fin 3 =>
      ∀ j ∈ ({0, 2} : Finset (Fin 4)), (f j).val < 2).card = 36 := by
  rw [Finset.card_filter_pi_on ({0, 2} : Finset (Fin 4)) (fun c : Fin 3 => c.val < 2)]
  decide

/-- An empty constraint set leaves all `2 ^ 3 = 8` functions `Fin 3 → Bool`. -/
example :
    (Finset.univ.filter fun f : Fin 3 → Bool =>
      ∀ j ∈ (∅ : Finset (Fin 3)), f j = true).card = 8 := by
  rw [Finset.card_filter_pi_on (∅ : Finset (Fin 3)) (fun c : Bool => c = true)]
  decide

/-- An unsatisfiable predicate on a nonempty subset yields `0` functions. -/
example :
    (Finset.univ.filter fun f : Fin 2 → Bool =>
      ∀ j ∈ ({0} : Finset (Fin 2)), (fun _ : Bool => False) (f j)).card = 0 := by
  rw [Finset.card_filter_pi_on ({0} : Finset (Fin 2)) (fun _ : Bool => False)]
  decide

/-- Functions `Fin 3 → Fin 3` avoiding `0` on `{0, 1}` number `2 ^ 2 * 3 ^ 1 = 12`. -/
example :
    (Finset.univ.filter fun f : Fin 3 → Fin 3 =>
      ∀ j ∈ ({0, 1} : Finset (Fin 3)), f j ≠ 0).card = 12 := by
  rw [Finset.card_filter_forall_ne]
  decide

/-- Functions `Fin 4 → Fin 3` equal to `2` on `{1, 3}` number `3 ^ (4 - 2) = 9`. -/
example :
    (Finset.univ.filter fun f : Fin 4 → Fin 3 =>
      ∀ j ∈ ({1, 3} : Finset (Fin 4)), f j = 2).card = 9 := by
  rw [Finset.card_filter_forall_eq]
  decide

end CslibFrontierTests.Foundations.Combinatorics.FinsetPiCard
