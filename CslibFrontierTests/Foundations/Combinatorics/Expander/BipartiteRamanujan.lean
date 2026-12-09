/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteRamanujan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checked Witnesses, Failing Controls, and Axiom Audits for `BipartiteRamanujan`

Exercises the bipartite `d`-regular Ramanujan spectral-gap interface (`λ₂ ≤ 2 √(d - 1)`) on
concrete small graphs with zero vacuity:

1. **`K_{3,3}` (`d = 3`, `N = 3` per side):** exact `σ₂ = λ₂ = 0 ≤ 2 √2 / 3`, `IsRamanujan`,
   `IsRamanujanBipartite`, `walkEuclidean.eigenvalues` at index `1`, bipartite EML, and Kahale
   vertex expansion.
2. **`C_6` (`d = 2`, `N = 3` per side):** nontrivial exact singular value and second eigenvalue
   `σ₂ = λ₂ = 1 / 2 ≤ 1 = 2 √(2 - 1) / 2`, certifying `IsRamanujan`, `IsRamanujanBipartite`,
   non-vacuous nontrivial eigenvector (`μ = 1`) bounds (`abs_eigenvalue_le_of_isRamanujanBipartite`,
   `norm_sq_adjMatrix_mulVec_le_of_isRamanujanBipartite`), and nontrivial-deviation bipartite EML
   (`abs_card_interedges_sub_le_of_isRamanujanBipartite` on `|U| = 1, |W| = 2, e(U, W) = 2 ≠ 4/3`).
3. **Disconnected failing control `K_{3,3} ⊔ K_{3,3}` (`d = 3`, `N = 6` per side):**
   `3`-regular and bipartite (`decide`), yet **not** Ramanujan (`σ₂ = λ₂ = 1 > 2 √2 / 3` and
   mean-zero balanced eigenvector with eigenvalue `3 > 2 √2`).
4. **Boundary witness `K_{1,1}` (`d = 1`, `N = 1` per side):** `σ₂ = 0` while `λ₂ = -1 < 0`,
   showing sharpness of `[Nontrivial L]` in
   `secondEigenvalue_toRotationMap_eq_nontrivialSingularValue`.
5. **Infinite family (`d = 3`, `k = 0, 1`):** instantiates
   `exists_strict_bipartiteRotation_ramanujan_family` on `6` and `12` vertices.
6. **Standard-axiom `#guard_msgs in #print axioms` guards** for all `42 / 42` public
   declarations of `Cslib.BipartiteRamanujan`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Combinatorics.Expander.BipartiteRamanujan

open Finset Matrix Cslib Cslib.RotationMap Cslib.BipartiteRotationMap Cslib.BipartiteRamanujan
open scoped BigOperators

/-! ### 1. `K_{3,3}` (`d = 3`, `N = 3` per side): `σ₂ = λ₂ = 0` -/

private def k33Bipartite : BipartiteRotationMap (Fin 3) (Fin 3) (Fin 3) where
  toRight := Equiv.prodComm (Fin 3) (Fin 3)

private theorem k33Bipartite_isSimple : k33Bipartite.toRotationMap.IsSimple :=
  ⟨by decide, by decide⟩

private theorem k33Bipartite_nontrivialSingularValue :
    k33Bipartite.nontrivialSingularValue = 0 := by
  refine le_antisymm ((k33Bipartite.nontrivialSingularValue_le_iff le_rfl).2 fun g hg => ?_)
    k33Bipartite.nontrivialSingularValue_nonneg
  have hw : ∀ u : Fin 3, k33Bipartite.walkLeft g u = 0 := fun u => by
    change (𝔼 i : Fin 3, g i) = 0
    exact hg
  simp [hw]

private theorem k33Bipartite_isRamanujan : IsRamanujan k33Bipartite := by
  rw [IsRamanujan, k33Bipartite_nontrivialSingularValue]
  positivity

private theorem finrank_fin3_sum :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3 ⊕ Fin 3)) = 6 := by
  simp [finrank_euclideanSpace]

example :
    k33Bipartite.toRotationMap.secondEigenvalue = 0 ∧
    IsRamanujan k33Bipartite ∧
    Cslib.Ramanujan.IsRamanujanBipartite k33Bipartite.toRotationMap.toSimpleGraph 3 ∧
    (∀ S : Finset (Fin 3 ⊕ Fin 3), 2 * #S ≤ Fintype.card (Fin 3 ⊕ Fin 3) →
      ((3 : ℝ) - 2 * Real.sqrt 2) * #S / 2 ≤
        #(k33Bipartite.toRotationMap.interedges S Sᶜ)) := by
  have h2 : k33Bipartite.toRotationMap.secondEigenvalue = 0 := by
    rw [secondEigenvalue_toRotationMap_eq_nontrivialSingularValue,
      k33Bipartite_nontrivialSingularValue]
  refine ⟨h2, k33Bipartite_isRamanujan,
    isRamanujanBipartite_toSimpleGraph_of_isRamanujan (by decide) k33Bipartite
      k33Bipartite_isSimple k33Bipartite_isRamanujan,
    fun S hS => ?_⟩
  simpa only [Fintype.card_fin, Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num] using
    card_interedges_compl_ge_of_isRamanujan k33Bipartite_isRamanujan hS

example :
    k33Bipartite.toRotationMap.isSymmetric_walkEuclidean.eigenvalues
      finrank_fin3_sum ⟨1, by decide⟩ ≤
      2 * Real.sqrt ((3 : ℕ) - 1) / (3 : ℕ) :=
  secondEigenvalue_walkEuclidean_le_of_isRamanujanBipartite
    k33Bipartite.toRotationMap.toSimpleGraph (by decide)
    (isRamanujanBipartite_toSimpleGraph_of_isRamanujan (by decide) k33Bipartite
      k33Bipartite_isSimple k33Bipartite_isRamanujan)
    k33Bipartite.toRotationMap k33Bipartite_isSimple rfl
    finrank_fin3_sum (by decide)

/-! ### 2. `C_6` (`d = 2`, `N = 3` per side): exact nontrivial `σ₂ = λ₂ = 1 / 2 ≤ 1` -/

private def c6ToRight : Fin 3 × Fin 2 ≃ Fin 3 × Fin 2 where
  toFun p := if p.2 = 0 then (p.1, 0) else (p.1 + 1, 1)
  invFun q := if q.2 = 0 then (q.1, 0) else (q.1 - 1, 1)
  left_inv p := by
    rcases p with ⟨u, i⟩
    fin_cases i <;> simp
  right_inv q := by
    rcases q with ⟨v, j⟩
    fin_cases j <;> simp

private def c6Bipartite : BipartiteRotationMap (Fin 3) (Fin 3) (Fin 2) where
  toRight := c6ToRight

private theorem c6Bipartite_isSimple : c6Bipartite.toRotationMap.IsSimple :=
  ⟨by decide, by decide⟩

private theorem c6Bipartite_nontrivialSingularValue :
    c6Bipartite.nontrivialSingularValue = 1 / 2 := by
  have hle : c6Bipartite.nontrivialSingularValue ≤ 1 / 2 := by
    refine (c6Bipartite.nontrivialSingularValue_le_iff (by norm_num)).2 fun g hg => ?_
    have hsum : g 0 + g 1 + g 2 = 0 := by
      have h' : (g 0 + g 1 + g 2) / 3 = 0 := by
        simpa [Fintype.expect_eq_sum_div_card, Fin.sum_univ_three, add_assoc] using hg
      linarith
    have hw : ∀ u : Fin 3, c6Bipartite.walkLeft g u = (g u + g (u + 1)) / 2 := fun u => by
      simp [walkLeft_apply, neighborRight, c6Bipartite, c6ToRight, Fintype.expect_eq_sum_div_card,
        Fin.sum_univ_two]
    have h01 : (0 : Fin 3) + 1 = 1 := by decide
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    have h21 : (2 : Fin 3) + 1 = 0 := by decide
    have hL : 𝔼 u : Fin 3, c6Bipartite.walkLeft g u ^ 2 =
        ((g 0 + g 1) ^ 2 + (g 1 + g 2) ^ 2 + (g 2 + g 0) ^ 2) / 12 := by
      rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_three]
      simp only [hw, Fin.isValue, h01, h11, h21, Fintype.card_fin]
      norm_num; ring
    have hR : (1 / 2 : ℝ) ^ 2 * 𝔼 v : Fin 3, g v ^ 2 =
        (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) / 12 := by
      rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_three, Fintype.card_fin]
      norm_num; ring
    rw [hL, hR]
    have hid : (g 0 + g 1) ^ 2 + (g 1 + g 2) ^ 2 + (g 2 + g 0) ^ 2 =
        (g 0 + g 1 + g 2) ^ 2 + (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) := by ring
    rw [hid, hsum, zero_pow two_ne_zero, zero_add]
  refine le_antisymm hle ?_
  let g : Fin 3 → ℝ := fun i => if i = 0 then 1 else if i = 1 then -1 else 0
  have hg : 𝔼 v : Fin 3, g v = 0 := by
    rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_three]
    simp only [g, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fintype.card_fin]
    norm_num
  have hbd := c6Bipartite.expect_walkLeft_sq_le hg
  have h01 : (0 : Fin 3) + 1 = 1 := by decide
  have h11 : (1 : Fin 3) + 1 = 2 := by decide
  have h21 : (2 : Fin 3) + 1 = 0 := by decide
  have h1 : 𝔼 u : Fin 3, c6Bipartite.walkLeft g u ^ 2 = 1 / 6 := by
    rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_three]
    simp only [walkLeft_apply, neighborRight, c6Bipartite, c6ToRight,
      Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, Equiv.coe_fn_mk, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, h01, h11, h21, Fintype.card_fin, g]
    norm_num
  have h2 : 𝔼 v : Fin 3, g v ^ 2 = 2 / 3 := by
    rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_three]
    simp only [g, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fintype.card_fin]
    norm_num
  rw [h1, h2] at hbd
  nlinarith [c6Bipartite.nontrivialSingularValue_nonneg]

example :
    c6Bipartite.toRotationMap.secondEigenvalue = 1 / 2 ∧
    IsRamanujan c6Bipartite ∧
    Cslib.Ramanujan.IsRamanujanBipartite c6Bipartite.toRotationMap.toSimpleGraph 2 := by
  have hlam : c6Bipartite.toRotationMap.secondEigenvalue = 1 / 2 := by
    rw [secondEigenvalue_toRotationMap_eq_nontrivialSingularValue,
      c6Bipartite_nontrivialSingularValue]
  have hram : IsRamanujan c6Bipartite := by
    rw [IsRamanujan, c6Bipartite_nontrivialSingularValue, Fintype.card_fin]
    norm_num
  exact ⟨hlam, hram,
    isRamanujanBipartite_toSimpleGraph_of_isRamanujan (by decide) c6Bipartite
      c6Bipartite_isSimple hram⟩

/-! ### 3. Disconnected Failing Control: `K_{3,3} ⊔ K_{3,3}` (`d = 3`, `N = 6` per side) -/

private def k33DisjointBipartite :
    BipartiteRotationMap (Fin 2 × Fin 3) (Fin 2 × Fin 3) (Fin 3) where
  toRight :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }

private theorem k33DisjointBipartite_isSimple : k33DisjointBipartite.toRotationMap.IsSimple :=
  ⟨by decide, by decide⟩

/-- Failing control: `K_{3,3} ⊔ K_{3,3}` is `3`-regular and bipartite, yet violates both
`IsRamanujan` (`σ₂ ≥ 1 > 2 √2 / 3`) and `Cslib.Ramanujan.IsRamanujanBipartite` (`λ₂ = 3 > 2 √2`).
-/
example :
    k33DisjointBipartite.toRotationMap.toSimpleGraph.IsRegularOfDegree 3 ∧
    Nonempty (k33DisjointBipartite.toRotationMap.toSimpleGraph.Coloring Bool) ∧
    ¬ IsRamanujan k33DisjointBipartite ∧
    ¬ Cslib.Ramanujan.IsRamanujanBipartite k33DisjointBipartite.toRotationMap.toSimpleGraph 3 := by
  have hreg : k33DisjointBipartite.toRotationMap.toSimpleGraph.IsRegularOfDegree 3 := by
    simpa only [Fintype.card_fin] using k33DisjointBipartite_isSimple.isRegularOfDegree
  let c : k33DisjointBipartite.toRotationMap.toSimpleGraph.Coloring Bool :=
    SimpleGraph.Coloring.mk (Sum.elim (fun _ => true) (fun _ => false)) fun {x y} hxy => by
      obtain ⟨_, _, hi⟩ := hxy
      rcases x with u | v <;> rcases y with u' | v' <;> cases hi <;>
        simp only [Sum.elim_inl, Sum.elim_inr] <;> decide
  have hnot_ram : ¬ IsRamanujan k33DisjointBipartite := by
    intro hram
    let g : Fin 2 × Fin 3 → ℝ := fun p => if p.1 = 0 then 1 else -1
    have hg : 𝔼 v : Fin 2 × Fin 3, g v = 0 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [g, Fin.sum_univ_three, Fintype.card_prod, Fintype.card_fin, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]
      norm_num
    have hw : ∀ u : Fin 2 × Fin 3, k33DisjointBipartite.walkLeft g u = g u := fun ⟨b, _⟩ => by
      simp only [walkLeft_apply, neighborRight, k33DisjointBipartite, Equiv.coe_fn_mk, g]
      exact Fintype.expect_const _
    have h1 : 𝔼 u : Fin 2 × Fin 3, k33DisjointBipartite.walkLeft g u ^ 2 = 1 := by
      simp_rw [hw]
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [g, Fin.sum_univ_three, Fintype.card_prod, Fintype.card_fin, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]
      norm_num
    have h2 : 𝔼 v : Fin 2 × Fin 3, g v ^ 2 = 1 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [g, Fin.sum_univ_three, Fintype.card_prod, Fintype.card_fin, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]
      norm_num
    have hbd := (k33DisjointBipartite.nontrivialSingularValue_le_iff
      k33DisjointBipartite.nontrivialSingularValue_nonneg).1 le_rfl g hg
    rw [h1, h2, mul_one] at hbd
    have hsig1 : 1 ≤ k33DisjointBipartite.nontrivialSingularValue := by
      nlinarith [k33DisjointBipartite.nontrivialSingularValue_nonneg, hbd]
    have hlt : 2 * Real.sqrt ((3 : ℕ) - 1) / (3 : ℕ) < 1 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hlt3 : 2 * Real.sqrt 2 < 3 := by nlinarith [Real.sqrt_nonneg 2, hsq]
      rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num, div_lt_one (by norm_num)]
      exact hlt3
    rw [IsRamanujan, Fintype.card_fin] at hram
    linarith
  have hnot_sg : ¬ Cslib.Ramanujan.IsRamanujanBipartite
      k33DisjointBipartite.toRotationMap.toSimpleGraph 3 := by
    intro hsg
    have hlam := ((isRamanujanBipartite_iff_secondEigenvalue_le
      k33DisjointBipartite.toRotationMap.toSimpleGraph (by decide)
      k33DisjointBipartite.toRotationMap k33DisjointBipartite_isSimple rfl).1 hsg).2
    have h1 : k33DisjointBipartite.nontrivialSingularValue ≤
        k33DisjointBipartite.toRotationMap.secondEigenvalue :=
      (secondEigenvalue_toRotationMap_eq_nontrivialSingularValue k33DisjointBipartite).symm.le
    apply hnot_ram
    rw [IsRamanujan, Fintype.card_fin]
    exact h1.trans hlam
  exact ⟨hreg, ⟨c⟩, hnot_ram, hnot_sg⟩

/-! ### 4. Boundary Witness `K_{1,1}` (`d = 1`, `N = 1`): `λ₂ = -1 < 0 = σ₂` -/

private def k11Bipartite : BipartiteRotationMap Unit Unit Unit where
  toRight := Equiv.refl (Unit × Unit)

example :
    k11Bipartite.nontrivialSingularValue = 0 ∧
    k11Bipartite.toRotationMap.secondEigenvalue = -1 ∧
    k11Bipartite.toRotationMap.secondEigenvalue ≤ k11Bipartite.nontrivialSingularValue ∧
    IsRamanujan k11Bipartite := by
  have hsig : k11Bipartite.nontrivialSingularValue = 0 := by
    refine le_antisymm ((k11Bipartite.nontrivialSingularValue_le_iff le_rfl).2 fun g hg => ?_)
      k11Bipartite.nontrivialSingularValue_nonneg
    have hw : k11Bipartite.walkLeft g () = 0 := by
      rw [walkLeft_apply, Fintype.expect_eq_sum_div_card, Fintype.sum_unique, Fintype.card_unique,
        Nat.cast_one, div_one]
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_unique, Fintype.card_unique,
        Nat.cast_one, div_one] at hg
      exact hg
    simp [hw]
  have hlam : k11Bipartite.toRotationMap.secondEigenvalue = -1 := by
    refine le_antisymm (k11Bipartite.toRotationMap.secondEigenvalue_le_iff.2 fun f hf => ?_) ?_
    · have hsum : f (.inl ()) + f (.inr ()) = 0 := by
        simpa [Fintype.expect_eq_sum_div_card, Fintype.sum_sum_type] using hf
      have hw : k11Bipartite.toRotationMap.walk f (.inl ()) = f (.inr ()) ∧
          k11Bipartite.toRotationMap.walk f (.inr ()) = f (.inl ()) := by
        simp [walk_apply, RotationMap.neighbor, BipartiteRotationMap.toRotationMap, k11Bipartite]
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique,
        Fintype.sum_unique, Fintype.sum_unique, Fintype.card_sum, Fintype.card_unique,
        hw.1, hw.2]
      have h1 : f (.inr ()) = -f (.inl ()) := by linarith
      rw [h1]
      ring_nf
      exact le_rfl
    · exact k11Bipartite.toRotationMap.neg_one_le_secondEigenvalue
  have hram : IsRamanujan k11Bipartite := by
    rw [IsRamanujan, hsig]; positivity
  exact ⟨hsig, hlam, by linarith, hram⟩

/-! ### 5. Infinite Family, `SimpleGraph` Bridge, EML, and Vertex Expansion Witnesses -/

example :
    (∃ B : BipartiteRotationMap (Fin (3 * 2 ^ 0)) (Fin (3 * 2 ^ 0)) (Fin 3),
      B.toRotationMap.IsSimple ∧ B.toRotationMap.toSimpleGraph.Connected ∧ IsRamanujan B ∧
      B.nontrivialSingularValue < 2 * Real.sqrt ((3 : ℝ) - 1) / (3 : ℝ) ∧
      B.toRotationMap.secondEigenvalue < 2 * Real.sqrt ((3 : ℝ) - 1) / (3 : ℝ)) ∧
    (∃ B : BipartiteRotationMap (Fin (3 * 2 ^ 1)) (Fin (3 * 2 ^ 1)) (Fin 3),
      B.toRotationMap.IsSimple ∧ B.toRotationMap.toSimpleGraph.Connected ∧ IsRamanujan B ∧
      B.nontrivialSingularValue < 2 * Real.sqrt ((3 : ℝ) - 1) / (3 : ℝ) ∧
      B.toRotationMap.secondEigenvalue < 2 * Real.sqrt ((3 : ℝ) - 1) / (3 : ℝ)) :=
  ⟨exists_strict_bipartiteRotation_ramanujan_family (d := 3) (by decide) 0,
   exists_strict_bipartiteRotation_ramanujan_family (d := 3) (by decide) 1⟩

example :
    let G := k33Bipartite.toRotationMap.toSimpleGraph
    have hR := isRamanujanBipartite_toSimpleGraph_of_isRamanujan (by decide) k33Bipartite
      k33Bipartite_isSimple k33Bipartite_isRamanujan
    ∀ (c : G.Coloring Bool),
      IsRamanujan (bipartiteRotationOfColoring G hR.1 c) ∧
      Nonempty (G ≃g (bipartiteRotationOfColoring G hR.1 c).toRotationMap.toSimpleGraph) := by
  intro G hR c
  exact ⟨isRamanujan_bipartiteRotationOfColoring G (by decide) hR c,
    ⟨bipartiteRotationOfColoringIso G hR.1 c⟩⟩

example :
    ∀ (U W : Finset (Fin 3)),
      |(#(k33Bipartite.interedges U W) : ℝ) - 3 * #U * #W / 3| ≤
        2 * Real.sqrt ((3 : ℝ) - 1) * √((#U : ℝ) * #W) := by
  intro U W
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    abs_card_interedges_sub_le_mul_sqrt_of_isRamanujan k33Bipartite_isRamanujan U W

example :
    let G := k33Bipartite.toRotationMap.toSimpleGraph
    have hR := isRamanujanBipartite_toSimpleGraph_of_isRamanujan (by decide) k33Bipartite
      k33Bipartite_isSimple k33Bipartite_isRamanujan
    ∀ (c : G.Coloring Bool) (S : Finset (Fin 3 ⊕ Fin 3)),
      (∀ u ∈ S, c u = true) →
      (3 : ℝ) ^ 2 * #S * Fintype.card {v // c v = true} ≤
        (4 * ((3 : ℝ) - 1) * (Fintype.card {v // c v = true} - #S) + (3 : ℝ) ^ 2 * #S) *
          #(S.biUnion fun u => G.neighborFinset u) := by
  intro G hR c S hS
  exact mul_card_neighbors_ge_of_isRamanujanBipartite G (by decide) hR c S hS

/-- Concrete non-vacuity witness on `C_6` (`d = 2, N = 3`): nonzero balanced eigenvector `f` with
eigenvalue `μ = 1` (`|1| ≤ 2 √(2 - 1)` and `‖A *ᵥ f‖² ≤ 4 (2 - 1) ‖f‖²`), and nontrivial-deviation
bipartite EML (`U = {.inl 0}`, `W = {.inr 0, .inr 1}`, `e(U, W) = 2 ≠ 4 / 3`). -/
example :
    let G := c6Bipartite.toRotationMap.toSimpleGraph
    let c : G.Coloring Bool :=
      SimpleGraph.Coloring.mk (Sum.elim (fun _ => true) (fun _ => false)) fun {x y} hxy => by
        obtain ⟨_, _, hi⟩ := hxy
        rcases x with u | v <;> rcases y with u' | v' <;> cases hi <;>
          simp only [Sum.elim_inl, Sum.elim_inr] <;> decide
    let U : Finset (Fin 3 ⊕ Fin 3) := {.inl 0}
    let W : Finset (Fin 3 ⊕ Fin 3) := {.inr 0, .inr 1}
    let f : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim
      (fun u => if u = 0 then 1 else if u = 1 then -1 else 0)
      (fun v => if v = 0 then 1 else if v = 2 then -1 else 0)
    f ≠ 0 ∧
    (∑ v, f v = 0) ∧
    (∑ v, (if c v then (1 : ℝ) else -1) * f v = 0) ∧
    (G.adjMatrix ℝ *ᵥ f = (1 : ℝ) • f) ∧
    |(1 : ℝ)| ≤ 2 * Real.sqrt ((2 : ℝ) - 1) ∧
    (G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ≤ 4 * ((2 : ℝ) - 1) * (f ⬝ᵥ f) ∧
    #(G.interedges U W) = 2 ∧
    |(#(G.interedges U W) : ℝ) -
        (2 : ℝ) * #U * #W / Fintype.card {v // c v = true}| ≤
      2 * Real.sqrt ((2 : ℝ) - 1) * √((#U : ℝ) * #W) := by
  intro G c U W f
  have hram : IsRamanujan c6Bipartite := by
    rw [IsRamanujan, c6Bipartite_nontrivialSingularValue, Fintype.card_fin]
    norm_num
  have hR : Cslib.Ramanujan.IsRamanujanBipartite G 2 :=
    isRamanujanBipartite_toSimpleGraph_of_isRamanujan (by decide) c6Bipartite
      c6Bipartite_isSimple hram
  have hf0 : f ≠ 0 := fun h => by
    have h1 := congrFun h (.inl 0)
    simp only [f, Sum.elim_inl, ↓reduceIte, Pi.zero_apply, one_ne_zero] at h1
  have hf1 : ∑ v, f v = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [f, Sum.elim_inl, Sum.elim_inr, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    norm_num
  have hf2 : ∑ v, (if c v then (1 : ℝ) else -1) * f v = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
    have hct : ∀ u : Fin 3, c (.inl u) = true := fun _ => rfl
    have hcf : ∀ v : Fin 3, c (.inr v) = false := fun _ => rfl
    simp only [hct, hcf, f, Sum.elim_inl, Sum.elim_inr,
      Fin.isValue, Fin.reduceEq, Bool.false_eq_true, ↓reduceIte]
    norm_num
  have heig : G.adjMatrix ℝ *ᵥ f = (1 : ℝ) • f := by
    ext x
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
      one_mul, Fintype.sum_sum_type, Fin.sum_univ_three]
    rcases x with u | v
    · fin_cases u <;>
        (simp only [f, Sum.elim_inl, Sum.elim_inr, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          mul_zero, add_zero, mul_one, mul_neg]
         norm_num [G, c6Bipartite, c6ToRight, RotationMap.toSimpleGraph, RotationMap.neighbor,
          BipartiteRotationMap.toRotationMap])
    · fin_cases v <;>
        (simp only [f, Sum.elim_inl, Sum.elim_inr, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          mul_zero, add_zero, mul_one, mul_neg]
         norm_num [G, c6Bipartite, c6ToRight, RotationMap.toSimpleGraph, RotationMap.neighbor,
          BipartiteRotationMap.toRotationMap])
      decide
  have hU : ∀ u ∈ U, c u = true := by decide
  have hW : ∀ w ∈ W, c w = false := by decide
  have hinter : #(G.interedges U W) = 2 := by decide
  refine ⟨hf0, hf1, hf2, heig,
    abs_eigenvalue_le_of_isRamanujanBipartite G hR c hf0 hf1 hf2 heig,
    norm_sq_adjMatrix_mulVec_le_of_isRamanujanBipartite G (by decide) hR c hf1 hf2,
    hinter,
    abs_card_interedges_sub_le_of_isRamanujanBipartite G (by decide) hR c U W hU hW⟩

/-! ### 6. Standard-Axiom `#guard_msgs` Audits for All `42 / 42` Public Declarations -/

/--
info: 'Cslib.BipartiteRamanujan.adjMatrix_mulVec_const'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.adjMatrix_mulVec_const

/--
info: 'Cslib.BipartiteRamanujan.sum_adjMatrix_mulVec'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.sum_adjMatrix_mulVec

/--
info: 'Cslib.BipartiteRamanujan.adjMatrix_mulVec_bipartitionSign_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.adjMatrix_mulVec_bipartitionSign_mul

/--
info: 'Cslib.BipartiteRamanujan.bipartitionSign_mul_dotProduct_adjMatrix_mulVec'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.bipartitionSign_mul_dotProduct_adjMatrix_mulVec

/--
info: 'Cslib.BipartiteRamanujan.sum_bipartitionSign_mul_adjMatrix_mulVec'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.sum_bipartitionSign_mul_adjMatrix_mulVec

/--
info: 'Cslib.BipartiteRamanujan.adjMatrix_mulVec_bipartitionSign'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.adjMatrix_mulVec_bipartitionSign

/--
info: 'Cslib.BipartiteRamanujan.secondEigenvalue_toRotationMap_le_nontrivialSingularValue'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.secondEigenvalue_toRotationMap_le_nontrivialSingularValue

/--
info: 'Cslib.BipartiteRamanujan.secondEigenvalue_toRotationMap_eq_nontrivialSingularValue'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.secondEigenvalue_toRotationMap_eq_nontrivialSingularValue

/--
info: 'Cslib.BipartiteRamanujan.IsRamanujan'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.IsRamanujan

/--
info: 'Cslib.BipartiteRamanujan.isRamanujan_iff_secondEigenvalue_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.isRamanujan_iff_secondEigenvalue_le

/--
info: 'Cslib.BipartiteRamanujan.secondEigenvalue_toRotationMap_le_of_isRamanujan'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.secondEigenvalue_toRotationMap_le_of_isRamanujan

/--
info: 'Cslib.BipartiteRamanujan.isRamanujan_doubleCover_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.isRamanujan_doubleCover_iff

/--
info: 'Cslib.BipartiteRamanujan.abs_card_interedges_sub_le_of_isRamanujan'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.abs_card_interedges_sub_le_of_isRamanujan

/--
info: 'Cslib.BipartiteRamanujan.abs_card_interedges_sub_le_mul_sqrt_of_isRamanujan'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.abs_card_interedges_sub_le_mul_sqrt_of_isRamanujan

/--
info: 'Cslib.BipartiteRamanujan.card_interedges_compl_ge_of_isRamanujan'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.card_interedges_compl_ge_of_isRamanujan

/--
info: 'Cslib.BipartiteRamanujan.mul_card_neighbors_ge_of_nontrivialSingularValue_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.mul_card_neighbors_ge_of_nontrivialSingularValue_le

/--
info: 'Cslib.BipartiteRamanujan.mul_card_neighbors_ge_of_isRamanujan'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.mul_card_neighbors_ge_of_isRamanujan

/--
info: 'Cslib.BipartiteRamanujan.bipartiteRotationOfColoring'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.bipartiteRotationOfColoring

/--
info: 'Cslib.BipartiteRamanujan.toRotationMap_isSimple_bipartiteRotationOfColoring'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.toRotationMap_isSimple_bipartiteRotationOfColoring

/--
info: 'Cslib.BipartiteRamanujan.card_color_eq_of_isRegularOfDegree'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.card_color_eq_of_isRegularOfDegree

/--
info: 'Cslib.BipartiteRamanujan.coloringEquiv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.coloringEquiv

/--
info: 'Cslib.BipartiteRamanujan.bipartiteRotationOfColoringIso'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.bipartiteRotationOfColoringIso

/--
info: 'Cslib.BipartiteRamanujan.nontrivialSingularValue_bipartiteRotationOfColoring_le_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.nontrivialSingularValue_bipartiteRotationOfColoring_le_iff

/--
info: 'Cslib.BipartiteRamanujan.rayleigh_le_of_isRamanujanBipartite'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.rayleigh_le_of_isRamanujanBipartite

/--
info: 'Cslib.BipartiteRamanujan.abs_dotProduct_adjMatrix_le_of_isRamanujanBipartite'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.abs_dotProduct_adjMatrix_le_of_isRamanujanBipartite

/--
info: 'Cslib.BipartiteRamanujan.isRamanujanBipartite_iff_forall_sum_eq_zero_rayleigh_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.isRamanujanBipartite_iff_forall_sum_eq_zero_rayleigh_le

/--
info: 'Cslib.BipartiteRamanujan.rayleigh_nontrivial_le_iff_adjMatrix_mulVec_sq_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.rayleigh_nontrivial_le_iff_adjMatrix_mulVec_sq_le

/--
info: 'Cslib.BipartiteRamanujan.norm_sq_adjMatrix_mulVec_le_of_isRamanujanBipartite'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.norm_sq_adjMatrix_mulVec_le_of_isRamanujanBipartite

/--
info: 'Cslib.BipartiteRamanujan.abs_eigenvalue_le_of_isRamanujanBipartite'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.abs_eigenvalue_le_of_isRamanujanBipartite

/--
info: 'Cslib.BipartiteRamanujan.isRamanujanBipartite_iff_secondEigenvalue_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.isRamanujanBipartite_iff_secondEigenvalue_le

/--
info: 'Cslib.BipartiteRamanujan.secondEigenvalue_walkEuclidean_le_of_isRamanujanBipartite'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.secondEigenvalue_walkEuclidean_le_of_isRamanujanBipartite

/--
info: 'Cslib.BipartiteRamanujan.isRamanujan_bipartiteRotationOfColoring'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.isRamanujan_bipartiteRotationOfColoring

/--
info: 'Cslib.BipartiteRamanujan.isRamanujanBipartite_iff_exists_bipartiteRotation_isRamanujan'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.isRamanujanBipartite_iff_exists_bipartiteRotation_isRamanujan

/--
info: 'Cslib.BipartiteRamanujan.isRamanujanBipartite_toSimpleGraph_of_isRamanujan'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.isRamanujanBipartite_toSimpleGraph_of_isRamanujan

/--
info: 'Cslib.BipartiteRamanujan.abs_card_interedges_sub_le_of_isRamanujanBipartite'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.abs_card_interedges_sub_le_of_isRamanujanBipartite

/--
info: 'Cslib.BipartiteRamanujan.mul_card_neighbors_ge_of_isRamanujanBipartite'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.mul_card_neighbors_ge_of_isRamanujanBipartite

/--
info: 'Cslib.BipartiteRamanujan.reindexBipartite'
  depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.reindexBipartite

/--
info: 'Cslib.BipartiteRamanujan.nontrivialSingularValue_reindexBipartite'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.nontrivialSingularValue_reindexBipartite

/--
info: 'Cslib.BipartiteRamanujan.toRotationMap_isSimple_reindexBipartite'
  depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.toRotationMap_isSimple_reindexBipartite

/--
info: 'Cslib.BipartiteRamanujan.toSimpleGraph_connected_reindexBipartite'
  depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.toSimpleGraph_connected_reindexBipartite

/--
info: 'Cslib.BipartiteRamanujan.strict_spectral_bound_of_isStrictRamanujanBipartite'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.strict_spectral_bound_of_isStrictRamanujanBipartite

/--
info: 'Cslib.BipartiteRamanujan.exists_strict_bipartiteRotation_ramanujan_family'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.exists_strict_bipartiteRotation_ramanujan_family

end CslibFrontierTests.Foundations.Combinatorics.Expander.BipartiteRamanujan
