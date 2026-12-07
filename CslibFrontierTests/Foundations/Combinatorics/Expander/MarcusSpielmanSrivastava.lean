/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava
import Mathlib.Tactic.NormNum

/-!
# Tests for Marcus–Spielman–Srivastava Interlacing Families and Bipartite Ramanujan Graphs

Concrete boundary witnesses exercising matching polynomials, Godsil–Gutman expected characteristic
polynomials, the Heilmann–Lieb root bound at `x = 2 √(d - 1)`, signed 2-lifts, interlacing root
selection, and bipartite Ramanujan graph families (`d = 3`).
-/

set_option linter.privateModule false

open Cslib.Ramanujan

section ConcreteWitnesses

-- Convex real-rooted max-root principle on `X - 1` and `X - 3` at midpoint `t₀ = 1 / 2`:
-- the midpoint `X - 2` has root `2`, and `p₀ = X - 1` has all roots `≤ 2` (while `p₁` has `3 > 2`).
example :
    (∀ r ∈ (Polynomial.X - Polynomial.C (1 : ℝ)).roots, r ≤ 2) ∨
      (∀ r ∈ (Polynomial.X - Polynomial.C (3 : ℝ)).roots, r ≤ 2) := by
  have hlin (t : ℝ) : Polynomial.C (1 - t) * (Polynomial.X - Polynomial.C (1 : ℝ)) +
      Polynomial.C t * (Polynomial.X - Polynomial.C (3 : ℝ)) =
      Polynomial.X - Polynomial.C (1 + 2 * t) := by
    simp only [map_sub, map_add, map_mul, map_one, map_ofNat]
    ring
  refine exists_roots_le_of_convex_splits
    (Polynomial.monic_X_sub_C 1) (Polynomial.monic_X_sub_C 3)
    (Polynomial.natDegree_X_sub_C 1) (Polynomial.natDegree_X_sub_C 3)
    (fun t _ _ => by rw [hlin t, Polynomial.roots_X_sub_C, Multiset.card_singleton])
    (t₀ := 1 / 2) (by norm_num) (by norm_num) (fun r hr => ?_)
  have hmid : Polynomial.C (1 - (1 / 2 : ℝ)) * (Polynomial.X - Polynomial.C (1 : ℝ)) +
      Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - Polynomial.C (3 : ℝ)) =
      Polynomial.X - Polynomial.C (2 : ℝ) := by
    have h := hlin (1 / 2)
    rwa [show (1 + 2 * (1 / 2 : ℝ)) = 2 by norm_num] at h
  rw [hmid, Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hr
  linarith

private theorem matchingPoly_K2 :
    matchingPoly (⊤ : SimpleGraph (Fin 2)) = Polynomial.X ^ 2 - 1 := by
  have hmf : matchingsFinset (⊤ : SimpleGraph (Fin 2)) = {∅, {s(0, 1)}} := by decide
  rw [matchingPoly]
  trans ∑ M ∈ ({∅, {s(0, 1)}} : Finset (Finset (Sym2 (Fin 2)))),
      ((-1 : ℝ) ^ M.card) • Polynomial.X ^ (Fintype.card (Fin 2) - 2 * M.card)
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    rw [← hmf]
    ext M
    simp only [Finset.mem_filter, mem_matchingsFinset, Finset.mem_powerset]
  · rw [Finset.sum_pair (by decide : (∅ : Finset (Sym2 (Fin 2))) ≠ {s(0, 1)})]
    simp [sub_eq_add_neg]

-- Complete graph `K₂` has matching polynomial `X ^ 2 - 1`: roots at `±1`, `μ(2) = 3`.
example : (matchingPoly (⊤ : SimpleGraph (Fin 2))).eval 2 = 3 ∧
    (matchingPoly (⊤ : SimpleGraph (Fin 2))).eval 1 = 0 := by
  rw [matchingPoly_K2]
  norm_num

-- Godsil–Gutman expected characteristic polynomial on `K₂` evaluated at `2` equals `3`.
example :
    (Polynomial.C ((1 / 2 : ℝ) ^ (⊤ : SimpleGraph (Fin 2)).edgeFinset.card) *
      ∑ s : {e : Sym2 (Fin 2) // e ∈ (⊤ : SimpleGraph (Fin 2)).edgeFinset} → Bool,
        (signedAdjMatrix (⊤ : SimpleGraph (Fin 2)) fun e =>
          if h : e ∈ (⊤ : SimpleGraph (Fin 2)).edgeFinset then s ⟨e, h⟩ else false).charpoly).eval
      2 = 3 := by
  rw [expected_charpoly_signedAdj_eq_matchingPoly, matchingPoly_K2]
  norm_num

-- Exact Heilmann–Lieb boundary witness on `K₃` (`d = 2`, `2 √(d - 1) = 2`): `μ_{K₃}(2) > 0`.
example : 0 < (matchingPoly (⊤ : SimpleGraph (Fin 3))).eval 2 := by
  have hdeg : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v ≤ 2 := by decide
  have hx : 2 * Real.sqrt ((2 : ℕ) - 1) ≤ (2 : ℝ) := by norm_num
  exact matchingPoly_pos_of_two_mul_sqrt_le (⊤ : SimpleGraph (Fin 3)) (by decide) hdeg hx

-- Concrete 2-lift sheet behavior on `K₂`: all-false preserves sheets, all-true swaps sheets.
example :
    (twoLift (⊤ : SimpleGraph (Fin 2)) fun _ => false).Adj (0, 0) (1, 0) ∧
    ¬ (twoLift (⊤ : SimpleGraph (Fin 2)) fun _ => false).Adj (0, 0) (1, 1) ∧
    (twoLift (⊤ : SimpleGraph (Fin 2)) fun _ => true).Adj (0, 0) (1, 1) ∧
    ¬ (twoLift (⊤ : SimpleGraph (Fin 2)) fun _ => true).Adj (0, 0) (1, 0) := by
  simp [twoLift]

-- Signed adjacency matrix symmetry and sign-flip on `K₂`.
example :
    (signedAdjMatrix (⊤ : SimpleGraph (Fin 2)) fun _ => true).IsSymm ∧
    signedAdjMatrix (⊤ : SimpleGraph (Fin 2)) (fun _ => false) 0 1 = 1 ∧
    signedAdjMatrix (⊤ : SimpleGraph (Fin 2)) (fun _ => true) 0 1 = -1 := by
  refine ⟨signedAdjMatrix_isSymm _ _, ?_, ?_⟩ <;> simp [signedAdjMatrix]

-- Signing theorem on irregular max-degree-`≤ 2` path `P₃` and Ramanujan family at
-- `d = 3, k = 0` (`6` vertices) and `d = 3, k = 1` (`12` vertices).
private def path3 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

private instance : DecidableRel path3.Adj := fun _ _ => by unfold path3; infer_instance

example :
    (∃ s : Sym2 (Fin 3) → Bool,
      ∀ r ∈ (signedAdjMatrix path3 s).charpoly.roots, r ≤ 2) ∧
    (∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsRamanujanBipartite G 3) ∧
    (∃ (G : SimpleGraph (Fin 12)) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsRamanujanBipartite G 3) := by
  refine ⟨?_, exists_bipartite_ramanujan_family (d := 3) (by decide) 0,
    exists_bipartite_ramanujan_family (d := 3) (by decide) 1⟩
  have hdeg : ∀ v : Fin 3, path3.degree v ≤ 2 := by decide
  obtain ⟨s, hs⟩ := exists_signing_charpoly_roots_le path3 (by decide) hdeg
  exact ⟨s, fun r hr => (hs r hr).trans (by norm_num)⟩

end ConcreteWitnesses
