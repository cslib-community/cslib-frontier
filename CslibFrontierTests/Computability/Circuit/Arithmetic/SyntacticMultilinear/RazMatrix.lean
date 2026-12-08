/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear.RazMatrix
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Tests for Raz's Multilinear Partial-Derivative Matrix

Concrete small-dimension rank checks, boundary witnesses (including `sgn = 0`), and a non-vacuous
instantiation of `exists_balanced_partition_unbalanced_on_families` at `r = 10` using ordinary
`import` (not `import all`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.SyntacticMultilinear.RazMatrix

open Cslib.Circuits.Arithmetic Finset MvPolynomial

/-- Canonical bijection `Fin m ⊕ Fin m ≃ Fin (2 * m)` pairing `inl t` with `2 * t` and `inr t`
with `2 * t + 1`. -/
def pairEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun
    | .inl t => ⟨2 * t.val, by omega⟩
    | .inr t => ⟨2 * t.val + 1, by omega⟩
  invFun i :=
    if h : i.val % 2 = 0 then .inl ⟨i.val / 2, by omega⟩ else .inr ⟨i.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl t =>
      simp only [Nat.mul_mod_right, ↓reduceDIte]
      refine congrArg Sum.inl (Fin.ext ?_)
      dsimp
      omega
    | inr t =>
      have h : (2 * t.val + 1) % 2 ≠ 0 := by omega
      simp only [h, ↓reduceDIte]
      refine congrArg Sum.inr (Fin.ext ?_)
      dsimp
      omega
  right_inv i := by
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceDIte]
      refine Fin.ext ?_
      dsimp
      omega
    · simp only [h, ↓reduceDIte]
      refine Fin.ext ?_
      dsimp
      omega

/-- Exact full rank `4 = 2 ^ 2` for `pairedProdPoly` over `ℚ` (with `sgn = -1` and `sgn = 2`) and
over `ZMod 2` (with `sgn = 1`). -/
example :
    let e := pairEquiv 2
    let A := Finset.univ.image fun t : Fin 2 => e (.inl t)
    let B := Finset.univ.image fun t : Fin 2 => e (.inr t)
    (razMatrix A B (pairedProdPoly ℚ (-1) e)).rank = 4 ∧
      (razMatrix A B (pairedProdPoly ℚ 2 e)).rank = 4 ∧
      (razMatrix A B (pairedProdPoly (ZMod 2) 1 e)).rank = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using rank_razMatrix_pairedProdPoly (K := ℚ) (m := 2) (sgn := -1) (by norm_num)
      (pairEquiv 2)
  · simpa using rank_razMatrix_pairedProdPoly (K := ℚ) (m := 2) (sgn := 2) (by norm_num)
      (pairEquiv 2)
  · simpa using rank_razMatrix_pairedProdPoly (K := ZMod 2) (m := 2) (sgn := 1) one_ne_zero
      (pairEquiv 2)

/-- Boundary witness showing `sgn ≠ 0` is essential in `rank_razMatrix_pairedProdPoly`: when
`sgn = 0`, `pairedProdPoly ℚ 0 (pairEquiv 2) = 1`, whose `razMatrix` has rank at most `1 < 4`. -/
example :
    let e := pairEquiv 2
    let A := Finset.univ.image fun t : Fin 2 => e (.inl t)
    let B := Finset.univ.image fun t : Fin 2 => e (.inr t)
    (razMatrix A B (pairedProdPoly ℚ 0 e)).rank ≤ 1 := by
  intro e A B
  have h1 : pairedProdPoly ℚ 0 e = 1 := by
    simp [pairedProdPoly]
  rw [h1]
  simpa using rank_razMatrix_le_of_vars_subset (K := ℚ) (A := A) (B := B)
    (U := ∅) (f := (1 : MvPolynomial (Fin 4) ℚ)) (by simp)

/-- Concrete variable-disjoint product and unused-variable rank drops on `Fin 4`:
for `f = X 0 * X 1` (vars `⊆ {0, 1}`) and `A = {0, 2}`, `B = {1, 3}`, `f` has `2` unused variables
so `(razMatrix A Aᶜ f).rank ≤ 2 ^ (2 - 1) = 2`; and multiplying `X 0` (`⊆ {0}`) by `X 2`
(`⊆ {2}`) drops the rank of `razMatrix A B (X 0 * X 2)` to at most `1`. -/
example :
    let A : Finset (Fin 4) := {0, 2}
    let B : Finset (Fin 4) := {1, 3}
    (razMatrix A Aᶜ (X 0 * X 1 : MvPolynomial (Fin 4) ℚ)).rank ≤ 2 ∧
      (razMatrix A B (X 0 * X 2 : MvPolynomial (Fin 4) ℚ)).rank ≤ 1 := by
  refine ⟨?_, ?_⟩
  · have hvars : (X 0 * X 1 : MvPolynomial (Fin 4) ℚ).vars ⊆ ({0, 1} : Finset (Fin 4)) := by
      refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
      · rw [MvPolynomial.vars_X]
        decide
      · rw [MvPolynomial.vars_X]
        decide
    simpa using rank_razMatrix_le_of_unused_card (K := ℚ) (m := 2) (D := 1)
      ({0, 2} : Finset (Fin 4)) hvars (by decide)
  · have hmul := rank_razMatrix_mul_le (K := ℚ) (A := ({0, 2} : Finset (Fin 4)))
      (B := ({1, 3} : Finset (Fin 4))) (S := ({0} : Finset (Fin 4))) (T := ({2} : Finset (Fin 4)))
      (by decide) (by rw [MvPolynomial.vars_X]) (by rw [MvPolynomial.vars_X])
    refine hmul.trans ?_
    have h1 : (razMatrix ({0, 2} ∩ {0}) ({1, 3} ∩ {0}) (X 0 : MvPolynomial (Fin 4) ℚ)).rank ≤ 1 :=
      (rank_razMatrix_le_two_pow_min _ _ _).trans_eq (by decide)
    have h2 : (razMatrix ({0, 2} ∩ {2}) ({1, 3} ∩ {2}) (X 2 : MvPolynomial (Fin 4) ℚ)).rank ≤ 1 :=
      (rank_razMatrix_le_two_pow_min _ _ _).trans_eq (by decide)
    exact (Nat.mul_le_mul h1 h2).trans_eq (by decide)

/-- Non-vacuity witness for `exists_balanced_partition_unbalanced_on_families` at the threshold
`r = 10`, `m = 2 ^ 60`, `S = 1`: `10` pairwise disjoint contiguous blocks of size `2 ^ 40` inside
`Fin (2 * 2 ^ 60)` satisfy every hypothesis, yielding a balanced partition `A` (`A.card = 2 ^ 60`)
that `2 ^ 10`-unbalances at least one block. -/
example :
    ∃ A : Finset (Fin (2 * 2 ^ 60)), A.card = 2 ^ 60 ∧
      ∃ j : Fin 10,
        let U : Fin 10 → Finset (Fin (2 * 2 ^ 60)) := fun k =>
          Finset.univ.filter fun x => k.val * 2 ^ 40 ≤ x.val ∧ x.val < (k.val + 1) * 2 ^ 40
        2 * min (A ∩ U j).card (Aᶜ ∩ U j).card + 2 * 2 ^ 10 ≤ (U j).card := by
  let L : ℕ := 2 ^ 40
  let M : ℕ := 2 * 2 ^ 60
  have h10L : 10 * L ≤ M := by
    calc 10 * 2 ^ 40 ≤ 2 ^ 4 * 2 ^ 40 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ 44 := by rw [← pow_add]
      _ ≤ 2 ^ 61 := Nat.pow_le_pow_right (by decide) (by decide)
      _ = 2 * 2 ^ 60 := by rw [pow_succ']
  let U : Fin 10 → Finset (Fin M) := fun k =>
    Finset.univ.filter fun x => k.val * L ≤ x.val ∧ x.val < (k.val + 1) * L
  have hdisj : Pairwise fun j₁ j₂ : Fin 10 => Disjoint (U j₁) (U j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have hlt : j₁.val < j₂.val ∨ j₂.val < j₁.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    rcases hlt with h | h
    · have : (j₁.val + 1) * L ≤ j₂.val * L := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
      omega
    · have : (j₂.val + 1) * L ≤ j₁.val * L := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
      omega
  have hcard : ∀ j : Fin 10, L ≤ (U j).card := by
    intro j
    have hlt_M : ∀ t : Fin L, j.val * L + t.val < M := fun t => by
      have h1 : (j.val + 1) * L ≤ 10 * L := Nat.mul_le_mul_right _ j.isLt
      have h2 : j.val * L + t.val < (j.val + 1) * L := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left t.isLt (j.val * L)
      exact lt_of_lt_of_le h2 (h1.trans h10L)
    let f : Fin L → Fin M := fun t => ⟨j.val * L + t.val, hlt_M t⟩
    have hmaps : ∀ t ∈ (Finset.univ : Finset (Fin L)), f t ∈ U j := by
      intro t _
      simp only [U, f, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Nat.le_add_right _ _, ?_⟩
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left t.isLt (j.val * L)
    have hinj : Set.InjOn f (Finset.univ : Finset (Fin L)) := by
      intro t₁ _ t₂ _ heq
      have hval := congrArg Fin.val heq
      dsimp [f] at hval
      exact Fin.ext (Nat.add_left_cancel hval)
    simpa using Finset.card_le_card_of_injOn f hmaps hinj
  obtain ⟨A, hAcard, hA⟩ := exists_balanced_partition_unbalanced_on_families (r := 10) (m := 2 ^ 60)
    (S := 1) (by decide) le_rfl (by norm_num) (fun _ => U) (fun _ => hdisj) (fun _ => hcard)
  exact ⟨A, hAcard, hA 0⟩

end CslibFrontierTests.Computability.Circuit.Arithmetic.SyntacticMultilinear.RazMatrix
