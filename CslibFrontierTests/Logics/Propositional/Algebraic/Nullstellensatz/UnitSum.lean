/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.UnitSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# Client tests for unit-multiplier Nullstellensatz combinations

Exercises the public theorems of
`CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.UnitSum` from a strict `module`
client on concrete polynomial systems over `ℤ` and `ZMod 2`:

* `Cslib.Logic.PL.NS.exists_isProof_of_unit_sum`: unit-sum refutation of `[1 - X 0, X 0]` over `ℤ`,
  empty sum boundary case, and repeated-summand cancellation over `ZMod 2`.
* `Cslib.Logic.PL.NS.exists_isProof_append_right`: appending a higher-degree axiom preserves exact
  monomial size and degree.
-/

namespace CslibFrontierTests.Logics.Propositional.Algebraic.Nullstellensatz.UnitSum

open Cslib.Logic.PL MvPolynomial

/-- Unit-multiplier refutation of `[1 - X 0, X 0]` over `ℤ` and preservation of exact size and
degree when appending a quadratic axiom on the right. -/
example :
    let F : List (MvPolynomial (Fin 2) ℤ) := [1 - X 0, X 0]
    let G : List (MvPolynomial (Fin 2) ℤ) := [X 1 ^ 2 - X 1]
    ∃ Q, NS.IsProof (F ++ G) Q 1 ∧ NS.degree (F ++ G) Q ≤ 1 ∧
      NS.size (F ++ G) Q ≤ ∑ i : Fin F.length, (F.get i).support.card := by
  intro F G
  let f : Fin 2 → MvPolynomial (Fin 2) ℤ := fun t => if t = 0 then 1 - X 0 else X 0
  have hf : ∀ t ∈ (Finset.univ : Finset (Fin 2)), f t ∈ F := by
    rintro ⟨_ | _ | n, hn⟩ _
    · simp [F, f]
    · simp [F, f]
    · omega
  have h1X : (1 - X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg, ← neg_one_mul,
      show (-1 : MvPolynomial (Fin 2) ℤ) = C (-1) by rw [map_neg, map_one]]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have hd : ∀ t ∈ (Finset.univ : Finset (Fin 2)), (f t).totalDegree ≤ 1 := by
    rintro ⟨_ | _ | n, hn⟩ _
    · simpa [f] using h1X
    · simp [f]
    · omega
  obtain ⟨P, hP, hPs, hPd⟩ :=
    NS.exists_isProof_of_unit_sum (F := F) Finset.univ f hf hd
  have hsum : (∑ t : Fin 2, f t) = 1 := by
    simp [Fin.sum_univ_two, f]
  rw [hsum] at hP
  obtain ⟨Q, hQ, hQs, hQd⟩ := NS.exists_isProof_append_right (G := G) hP
  exact ⟨Q, hQ, hQd.le.trans hPd, hQs.le.trans hPs⟩

/-- Repeated summands mapping to the same input over `ZMod 2` cancel cleanly (`1 + 1 = 0`), while
keeping the size and degree bounds. -/
example :
    let F : List (MvPolynomial (Fin 1) (ZMod 2)) := [X 0]
    ∃ P, NS.IsProof F P 0 ∧ NS.degree F P ≤ 1 ∧
      NS.size F P ≤ (X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 2)).support.card := by
  intro F
  let f : Fin 2 → MvPolynomial (Fin 1) (ZMod 2) := fun _ => X 0
  have hf : ∀ t ∈ (Finset.univ : Finset (Fin 2)), f t ∈ F := fun _ _ => by simp [F, f]
  have hd : ∀ t ∈ (Finset.univ : Finset (Fin 2)), (f t).totalDegree ≤ 1 := fun _ _ => by
    simp [f, totalDegree_X]
  obtain ⟨P, hP, hPs, hPd⟩ :=
    NS.exists_isProof_of_unit_sum (F := F) Finset.univ f hf hd
  have hsum : (∑ t : Fin 2, f t) = 0 := by
    simp only [Fin.sum_univ_two, f, ← two_mul]
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero, zero_mul]
  rw [hsum] at hP
  exact ⟨P, hP, hPd, by simpa [F] using hPs⟩

/-- Empty unit sum gives a degree-`0` Nullstellensatz proof of `0` from the empty input list. -/
example :
    ∃ P, NS.IsProof ([] : List (MvPolynomial (Fin 1) ℤ)) P 0 ∧
      NS.size ([] : List (MvPolynomial (Fin 1) ℤ)) P = 0 ∧
      NS.degree ([] : List (MvPolynomial (Fin 1) ℤ)) P = 0 := by
  obtain ⟨P, hP, hPs, hPd⟩ := NS.exists_isProof_of_unit_sum
    (F := ([] : List (MvPolynomial (Fin 1) ℤ))) (∅ : Finset (Fin 1)) (fun _ => 0)
    (fun _ h => absurd h (Finset.notMem_empty _)) (d := 0)
    (fun _ h => absurd h (Finset.notMem_empty _))
  simp only [Finset.sum_empty, List.length_nil, Finset.univ_eq_empty, Nat.le_zero] at hP hPs hPd
  exact ⟨P, hP, hPs, hPd⟩

end CslibFrontierTests.Logics.Propositional.Algebraic.Nullstellensatz.UnitSum
