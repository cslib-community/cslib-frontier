/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperplane arrangements, weighted medians, and basic rational feasibility

This module establishes combinatorial, order-theoretic, and linear-algebraic primitives for
linear decision trees and hyperplane arrangements over `ℝ^r`:

* **Ternary hyperplane arrangement bound (`card_ternaryPatterns_subspace_le`,
  `card_ternaryPatterns_le`)**: `N` hyperplanes in a `d`-dimensional subspace of `ℝ^r` realize at
  most `(2N + 1)^d` distinct ternary sign patterns in `{-1, 0, 1}^N`.
* **Weighted median (`exists_weighted_median`)**: every list of natural weights with positive sum
  admits a pivot index whose strict prefix and strict suffix each carry at most half the total
  weight.
* **Basic-solution rational realizability (`exists_basic_rat_solution_of_real_feasible`)**: a
  linear system `E u = 0, A u ≥ 1` with integer coefficients is real-feasible if and only if some
  column support `J ⊆ Fin r` and active row subset `R` of size `|R| ≤ |J|` yield a unique rational
  solution via exact fraction-free Gaussian elimination (`Cslib.LinearAlgebra.ratSolve`) that
  satisfies all constraints.
-/

public section

namespace CslibFrontier.Foundations.Geometry

open Finset Matrix
open scoped BigOperators Matrix

/-! ### Ternary hyperplane arrangement bound -/

/-- Real ternary sign `∈ {-1, 0, 1}`. -/
@[expose] noncomputable def realSignInt (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Ternary sign pattern of `u` against a list of real vectors `V`. -/
@[expose] noncomputable def ternaryPattern {r : ℕ} (V : List (Fin r → ℝ)) (u : Fin r → ℝ) :
    List ℤ :=
  V.map fun v => realSignInt (∑ i : Fin r, v i * u i)

/-- **Ternary hyperplane arrangement bound**: on any subspace `W ⊆ ℝ^r` of dimension `d`, `N`
hyperplanes induce at most `(2N + 1)^d` distinct ternary sign patterns in `{-1, 0, 1}^N`. -/
theorem card_ternaryPatterns_subspace_le {r : ℕ} (W : Submodule ℝ (Fin r → ℝ))
    (V : List (Fin r → ℝ)) :
    ∀ (S : Finset (List ℤ)), (∀ σ ∈ S, ∃ u ∈ W, ternaryPattern V u = σ) →
      S.card ≤ (2 * V.length + 1) ^ Module.finrank ℝ W := by
  classical
  induction hsum : V.length + Module.finrank ℝ W using Nat.strong_induction_on generalizing W V with
  | ind k ih =>
    intro S hS
    cases V with
    | nil =>
      have hsub : S ⊆ {[]} := by
        intro σ hσ
        obtain ⟨u, _, rfl⟩ := hS σ hσ
        simp [ternaryPattern]
      exact (Finset.card_le_card hsub).trans (by simp)
    | cons v Vs =>
      by_cases hd : Module.finrank ℝ W = 0
      · have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hd
        have hsub : S ⊆ {ternaryPattern (v :: Vs) 0} := by
          intro σ hσ
          obtain ⟨u, hu, rfl⟩ := hS σ hσ
          rw [hWbot, Submodule.mem_bot] at hu
          subst hu
          simp
        exact (Finset.card_le_card hsub).trans (by simp [hd])
      · let φ : W →ₗ[ℝ] ℝ :=
          { toFun := fun u => ∑ i : Fin r, v i * u.val i
            map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun c x => by simp [mul_left_comm, Finset.mul_sum] }
        let H : Submodule ℝ (Fin r → ℝ) := (LinearMap.ker φ).map W.subtype
        have hHle : H ≤ W := Submodule.map_subtype_le W _
        by_cases hker : LinearMap.ker φ = ⊤
        · -- `⟨v, u⟩ = 0` for all `u ∈ W`, so head bit is always `0`.
          let tails : Finset (List ℤ) := S.image List.tail
          have hinj : ∀ σ ∈ S, 0 :: σ.tail = σ := by
            intro σ hσ
            obtain ⟨u, hu, rfl⟩ := hS σ hσ
            have h0 : φ ⟨u, hu⟩ = 0 := by
              have : (⟨u, hu⟩ : W) ∈ LinearMap.ker φ := by rw [hker]; trivial
              exact this
            simp [ternaryPattern, realSignInt, show ∑ i, v i * u i = 0 from h0]
          have hcardS : S.card ≤ tails.card := by
            refine Finset.card_le_card_of_injOn List.tail
              (fun σ hσ => Finset.mem_image_of_mem _ hσ) ?_
            intro σ₁ h₁ σ₂ h₂ heq
            rw [← hinj σ₁ h₁, ← hinj σ₂ h₂, heq]
          have htails : tails.card ≤ (2 * Vs.length + 1) ^ Module.finrank ℝ W :=
            ih (Vs.length + Module.finrank ℝ W) (by simp at hsum; omega) W Vs rfl tails
              (fun τ hτ => by
                obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
                obtain ⟨u, hu, rfl⟩ := hS σ hσ
                exact ⟨u, hu, by simp [ternaryPattern]⟩)
          exact (hcardS.trans htails).trans
            (Nat.pow_le_pow_left (by simp) _)
        · -- `φ ≠ 0`, so `finrank H = finrank W - 1`.
          have hrange_pos : Module.finrank ℝ (LinearMap.range φ) = 1 := by
            have hle1 : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
              simpa using Submodule.finrank_le (LinearMap.range φ)
            have hne0 : Module.finrank ℝ (LinearMap.range φ) ≠ 0 := by
              intro h0
              have hrbot := Submodule.finrank_eq_zero.mp h0
              apply hker
              rw [eq_top_iff]
              intro x _
              have hx : φ x ∈ (⊥ : Submodule ℝ ℝ) := hrbot ▸ LinearMap.mem_range_self φ x
              rwa [Submodule.mem_bot] at hx
            omega
          have hfinH : Module.finrank ℝ H = Module.finrank ℝ W - 1 := by
            have hmap : Module.finrank ℝ H = Module.finrank ℝ (LinearMap.ker φ) :=
              Submodule.finrank_map_subtype_eq W (LinearMap.ker φ)
            have hrn := LinearMap.finrank_range_add_finrank_ker φ
            rw [hrange_pos] at hrn
            omega
          let tails : Finset (List ℤ) := S.image List.tail
          -- Any tail `τ` with `≥ 2` extensions in `S` is realized inside `H`.
          let splitTails : Finset (List ℤ) := tails.filter fun τ =>
            2 ≤ (S.filter fun σ => σ.tail = τ).card
          have hsplit_in_H : ∀ τ ∈ splitTails, ∃ u ∈ H, ternaryPattern Vs u = τ := by
            intro τ hτ
            have hge2 : 2 ≤ (S.filter fun σ => σ.tail = τ).card := (Finset.mem_filter.mp hτ).2
            obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hne⟩ :=
              Finset.one_lt_card.mp (by omega : 1 < (S.filter fun σ => σ.tail = τ).card)
            obtain ⟨hσ₁S, hτ₁⟩ := Finset.mem_filter.mp hσ₁
            obtain ⟨hσ₂S, hτ₂⟩ := Finset.mem_filter.mp hσ₂
            obtain ⟨u₁, hu₁, rfl⟩ := hS σ₁ hσ₁S
            obtain ⟨u₂, hu₂, rfl⟩ := hS σ₂ hσ₂S
            have ht₁ : ternaryPattern Vs u₁ = τ := by simpa [ternaryPattern] using hτ₁
            have ht₂ : ternaryPattern Vs u₂ = τ := by simpa [ternaryPattern] using hτ₂
            let a₁ := ∑ i : Fin r, v i * u₁ i
            let a₂ := ∑ i : Fin r, v i * u₂ i
            have ha_ne : realSignInt a₁ ≠ realSignInt a₂ := by
              intro heq
              apply hne
              change realSignInt a₁ :: ternaryPattern Vs u₁ = realSignInt a₂ :: ternaryPattern Vs u₂
              rw [heq, ht₁, ht₂]
            -- If either `a₁ = 0` or `a₂ = 0`, that vector already lies in `H`.
            by_cases h10 : a₁ = 0
            · refine ⟨u₁, Submodule.mem_map.mpr ⟨⟨u₁, hu₁⟩, h10, rfl⟩, ht₁⟩
            · by_cases h20 : a₂ = 0
              · refine ⟨u₂, Submodule.mem_map.mpr ⟨⟨u₂, hu₂⟩, h20, rfl⟩, ht₂⟩
              · -- Otherwise `a₁` and `a₂` have opposite nonzero signs; convex combination hits `H`.
                have hopp : (0 < a₁ ∧ a₂ < 0) ∨ (a₁ < 0 ∧ 0 < a₂) := by
                  rcases lt_or_gt_of_ne h10 with h1 | h1 <;> rcases lt_or_gt_of_ne h20 with h2 | h2
                  · exfalso; apply ha_ne; simp [realSignInt, h1, h2, not_lt.mpr h1.le,
                    not_lt.mpr h2.le]
                  · exact Or.inr ⟨h1, h2⟩
                  · exact Or.inl ⟨h1, h2⟩
                  · exfalso; apply ha_ne; simp [realSignInt, h1, h2]
                obtain ⟨uPos, huPos, uNeg, huNeg, hpos, hneg, htPos, htNeg⟩ :
                    ∃ uPos ∈ W, ∃ uNeg ∈ W,
                      0 < ∑ i, v i * uPos i ∧ ∑ i, v i * uNeg i < 0 ∧
                      ternaryPattern Vs uPos = τ ∧ ternaryPattern Vs uNeg = τ := by
                  rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact ⟨u₁, hu₁, u₂, hu₂, h1, h2, ht₁, ht₂⟩
                  · exact ⟨u₂, hu₂, u₁, hu₁, h2, h1, ht₂, ht₁⟩
                let cPos := -(∑ i, v i * uNeg i)
                let cNeg := ∑ i, v i * uPos i
                have hcPos : 0 < cPos := neg_pos.mpr hneg
                have hcNeg : 0 < cNeg := hpos
                let uMid : Fin r → ℝ := cPos • uPos + cNeg • uNeg
                have huMidW : uMid ∈ W := W.add_mem (W.smul_mem _ huPos) (W.smul_mem _ huNeg)
                have huMid0 : ∑ i, v i * uMid i = 0 := by
                  have : ∑ i, v i * uMid i =
                      cPos * (∑ i, v i * uPos i) + cNeg * (∑ i, v i * uNeg i) := by
                    simp only [uMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
                      Finset.sum_add_distrib]
                    congr 1 <;>
                      (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring)
                  rw [this]; dsimp [cPos, cNeg]; ring
                refine ⟨uMid, Submodule.mem_map.mpr ⟨⟨uMid, huMidW⟩, huMid0, rfl⟩, ?_⟩
                rw [← htPos]
                have hpat_eq : ∀ w ∈ Vs,
                    realSignInt (∑ i, w i * uMid i) = realSignInt (∑ i, w i * uPos i) := by
                  intro w hw
                  have hsame : realSignInt (∑ i, w i * uPos i) =
                    realSignInt (∑ i, w i * uNeg i) := by
                    have h := htPos.trans htNeg.symm
                    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hw
                    have hget := congrArg (fun l => l[idx]?) h
                    simpa [ternaryPattern, hidx] using hget
                  have hlin : ∑ i, w i * uMid i =
                      cPos * (∑ i, w i * uPos i) + cNeg * (∑ i, w i * uNeg i) := by
                    simp only [uMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
                      Finset.sum_add_distrib]
                    congr 1 <;>
                      (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring)
                  rw [hlin]
                  set x₁ := ∑ i, w i * uPos i
                  set x₂ := ∑ i, w i * uNeg i
                  rcases lt_trichotomy x₁ 0 with hx1 | hx1 | hx1
                  · have hx2 : x₂ < 0 := by
                      by_contra h
                      have hx2ge := not_lt.mp h
                      rcases eq_or_lt_of_le hx2ge with h0 | hp
                      · simp [realSignInt, hx1, not_lt.mpr hx1.le, ← h0] at hsame
                      · simp [realSignInt, hx1, not_lt.mpr hx1.le, hp] at hsame
                    have hnegM : cPos * x₁ + cNeg * x₂ < 0 := by nlinarith
                    simp [realSignInt, hx1, hnegM, not_lt.mpr hx1.le, not_lt.mpr hnegM.le]
                  · have hx2 : x₂ = 0 := by
                      by_contra h
                      rcases lt_or_gt_of_ne h with hlt | hgt
                      · simp [realSignInt, hx1, hlt, not_lt.mpr hlt.le] at hsame
                      · simp [realSignInt, hx1, hgt] at hsame
                    simp [realSignInt, hx1, hx2]
                  · have hx2 : 0 < x₂ := by
                      by_contra h
                      have hx2le := not_lt.mp h
                      rcases eq_or_lt_of_le hx2le with h0 | hn
                      · simp [realSignInt, hx1, h0] at hsame
                      · simp [realSignInt, hx1, hn, not_lt.mpr hn.le] at hsame
                    have hposM : 0 < cPos * x₁ + cNeg * x₂ := by nlinarith
                    simp [realSignInt, hx1, hposM]
                exact List.map_congr_left hpat_eq
          -- Every tail `τ` has at most 3 extensions in `S` (head in `{-1, 0, 1}`).
          have hfiber_le3 (τ : List ℤ) : (S.filter fun σ => σ.tail = τ).card ≤ 3 := by
            have hsub : (S.filter fun σ => σ.tail = τ) ⊆ {1 :: τ, -1 :: τ, 0 :: τ} := by
              intro σ hσ
              obtain ⟨hσS, hτ⟩ := Finset.mem_filter.mp hσ
              obtain ⟨u, _, rfl⟩ := hS σ hσS
              have hτ' : ternaryPattern Vs u = τ := by simpa [ternaryPattern] using hτ
              change realSignInt (∑ i, v i * u i) :: ternaryPattern Vs u ∈
                ({1 :: τ, -1 :: τ, 0 :: τ} : Finset (List ℤ))
              rw [hτ']
              unfold realSignInt
              split_ifs <;> simp
            exact (Finset.card_le_card hsub).trans (by
              calc ({1 :: τ, -1 :: τ, 0 :: τ} : Finset (List ℤ)).card
                  ≤ 1 + ({-1 :: τ, 0 :: τ} : Finset (List ℤ)).card := Finset.card_insert_le _ _
                _ ≤ 1 + (1 + ({0 :: τ} : Finset (List ℤ)).card) :=
                    Nat.add_le_add_left (Finset.card_insert_le _ _) 1
                _ = 3 := by simp)
          have hcardS : S.card ≤ tails.card + 2 * splitTails.card := by
            have hfib : S.card = ∑ τ ∈ tails, (S.filter fun σ => σ.tail = τ).card := by
              rw [← Finset.card_biUnion]
              · congr 1
                ext σ
                simp only [tails, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
                exact ⟨fun h => ⟨σ.tail, ⟨σ, h, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
              · intro τ₁ _ τ₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro σ h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            rw [hfib]
            have hbound : ∀ τ ∈ tails,
                (S.filter fun σ => σ.tail = τ).card ≤ 1 + if τ ∈ splitTails then 2 else 0 := by
              intro τ hτ
              by_cases hs : τ ∈ splitTails
              · simp only [hs, ↓reduceIte]; exact hfiber_le3 τ
              · simp only [hs, ↓reduceIte, add_zero]
                simp only [splitTails, Finset.mem_filter, hτ, true_and, not_le] at hs
                omega
            calc ∑ τ ∈ tails, (S.filter fun σ => σ.tail = τ).card
                ≤ ∑ τ ∈ tails, (1 + if τ ∈ splitTails then 2 else 0) :=
                  Finset.sum_le_sum hbound
              _ = tails.card + 2 * splitTails.card := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
                    Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                    Finset.sum_const, smul_eq_mul, mul_comm]
          have htails : tails.card ≤ (2 * Vs.length + 1) ^ Module.finrank ℝ W :=
            ih (Vs.length + Module.finrank ℝ W) (by simp at hsum; omega) W Vs rfl tails
              (fun τ hτ => by
                obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
                obtain ⟨u, hu, rfl⟩ := hS σ hσ
                exact ⟨u, hu, by simp [ternaryPattern]⟩)
          have hsplit : splitTails.card ≤ (2 * Vs.length + 1) ^ (Module.finrank ℝ W - 1) := by
            rw [← hfinH]
            exact ih (Vs.length + Module.finrank ℝ H) (by simp at hsum; omega) H Vs rfl splitTails
              hsplit_in_H
          have hd1 : 1 ≤ Module.finrank ℝ W := Nat.pos_of_ne_zero hd
          have halg : (2 * Vs.length + 1) ^ Module.finrank ℝ W +
              2 * (2 * Vs.length + 1) ^ (Module.finrank ℝ W - 1) ≤
              (2 * (Vs.length + 1) + 1) ^ Module.finrank ℝ W := by
            set d := Module.finrank ℝ W - 1
            have hdeq : Module.finrank ℝ W = d + 1 := by omega
            rw [hdeq, pow_succ, pow_succ]
            have hbase : (2 * Vs.length + 1) ^ d ≤ (2 * (Vs.length + 1) + 1) ^ d :=
              Nat.pow_le_pow_left (by omega) d
            nlinarith
          have hlen_cons : (v :: Vs).length = Vs.length + 1 := rfl
          rw [hlen_cons]
          omega

/-- Corollary on all of `ℝ^r`: `N` hyperplanes induce at most `(2N + 1)^r` ternary sign patterns. -/
theorem card_ternaryPatterns_le {r : ℕ} (V : List (Fin r → ℝ)) (S : Finset (List ℤ))
    (hS : ∀ σ ∈ S, ∃ u : Fin r → ℝ, ternaryPattern V u = σ) :
    S.card ≤ (2 * V.length + 1) ^ r := by
  have h := card_ternaryPatterns_subspace_le (⊤ : Submodule ℝ (Fin r → ℝ)) V S
    (fun σ hσ => let ⟨u, hu⟩ := hS σ hσ; ⟨u, trivial, hu⟩)
  simpa using h

/-! ### Fredman weighted median -/

/-- **Weighted median index**: any list of nonnegative integer weights with positive total sum
admits an index `p` whose strict prefix and strict suffix each hold at most half the total sum. -/
theorem exists_weighted_median (ws : List ℕ) (hpos : 0 < ws.sum) :
    ∃ p < ws.length, 2 * (ws.take p).sum ≤ ws.sum ∧ 2 * (ws.drop (p + 1)).sum ≤ ws.sum := by
  have hex : ∃ p ≤ ws.length, ws.sum < 2 * (ws.take p).sum :=
    ⟨ws.length, le_rfl, by rw [List.take_length]; omega⟩
  classical
  let q := Nat.find hex
  have hq : q ≤ ws.length ∧ ws.sum < 2 * (ws.take q).sum := Nat.find_spec hex
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    have := hq.2
    rw [hq0] at this
    simp at this
  let p := q - 1
  have hp_lt : p < ws.length := by omega
  have hp_le : 2 * (ws.take p).sum ≤ ws.sum := by
    have hmin := Nat.find_min hex (show p < q by omega)
    push Not at hmin
    exact hmin (by omega)
  have hsplit : (ws.take q).sum + (ws.drop q).sum = ws.sum := by
    rw [← List.sum_append, List.take_append_drop]
  have hp_suf : 2 * (ws.drop (p + 1)).sum ≤ ws.sum := by
    have hp1 : p + 1 = q := by omega
    rw [hp1]
    omega
  exact ⟨p, hp_lt, hp_le, hp_suf⟩

/-! ### Basic-solution realizability for weak orders and `ratSolve` bridge -/

/-- Build the `Cslib.LinearAlgebra.LinearSystemInput` for column subset `J` (a list of column
indices `< r`) and active inequality rows `Asub` alongside equality rows `E`. -/
@[expose] def buildSubSystem (J : List ℕ) (E Asub : List (List ℤ)) :
    Cslib.LinearAlgebra.LinearSystemInput where
  matrix :=
    { numRows := E.length + Asub.length
      numCols := J.length
      rows := (E ++ Asub).map fun row => J.map fun j => (row.getD j 0 : ℚ) }
  rhs := List.replicate E.length (0 : ℚ) ++ List.replicate Asub.length (1 : ℚ)

/-- Lift a rational solution on columns `J` back to `Fin r → ℚ` by padding `0` outside `J`. -/
@[expose] def padSolution (r : ℕ) (J : List ℕ) (x : List ℚ) : Fin r → ℚ :=
  fun col =>
    match (J.zip x).find? (fun p => p.1 == col.val) with
    | some p => p.2
    | none => 0

theorem padSolution_getElem {r : ℕ} {J : List ℕ} (hJnodup : J.Nodup) {x : List ℚ}
    (hxlen : x.length = J.length) (k : Fin J.length) (hk : J[k.val] < r) :
    padSolution r J x ⟨J[k.val], hk⟩ = x[k.val]'(hxlen.symm ▸ k.isLt) := by
  unfold padSolution
  have hfind :
      (J.zip x).find? (fun p =>
        p.1 == J[k.val]) = some (J[k.val], x[k.val]'(hxlen.symm ▸ k.isLt)) := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, k.val, by simp [hxlen], by simp, fun j hj => ?_⟩
    simp only [List.getElem_zip, Bool.not_eq_true', beq_eq_false_iff_ne]
    intro heq
    exact hj.ne ((hJnodup.getElem_inj_iff).mp heq)
  rw [hfind]

theorem padSolution_notMem {r : ℕ} {J : List ℕ} {x : List ℚ} {col : Fin r} (hcol : col.val ∉ J) :
    padSolution r J x col = 0 := by
  unfold padSolution
  have hnone : (J.zip x).find? (fun p => p.1 == col.val) = none :=
    List.find?_eq_none.mpr fun ⟨a, _⟩ hmem => by
      simp only [beq_iff_eq]
      intro h; subst h
      exact hcol (List.of_mem_zip hmem).1
  rw [hnone]

private theorem solve_full_column_rank_rat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (uJ : Fin n → ℝ)
    (hMuJ : M.map (Rat.cast : ℚ → ℝ) *ᵥ uJ = fun i => (b i : ℝ))
    (hM_ker : ∀ z : Fin n → ℝ, M.map (Rat.cast : ℚ → ℝ) *ᵥ z = 0 → z = 0) :
    ∃ xQ : Fin n → ℚ, (fun k => (xQ k : ℝ)) = uJ ∧ M *ᵥ xQ = b := by
  let G : Matrix (Fin n) (Fin n) ℚ := Mᵀ * M
  have hG_det_ne : G.det ≠ 0 := by
    intro h0
    have h0R : (G.map (Rat.cast : ℚ → ℝ)).det = 0 := by
      change ((Rat.castHom ℝ).mapMatrix G).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    obtain ⟨z, hz0, hGz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0R
    have hGmap : G.map (Rat.cast : ℚ → ℝ) =
        (M.map (Rat.cast : ℚ → ℝ))ᵀ * M.map (Rat.cast : ℚ → ℝ) := by
      ext a c; simp [G, Matrix.mul_apply]
    rw [hGmap, ← Matrix.mulVec_mulVec] at hGz
    have hsq : ∑ i : Fin m, (M.map (Rat.cast : ℚ → ℝ) *ᵥ z) i ^ 2 = 0 := by
      have hdot : dotProduct z ((M.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ
          (M.map (Rat.cast : ℚ → ℝ) *ᵥ z)) = 0 := by
        rw [hGz, dotProduct_zero]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hdot
      simpa [dotProduct, sq] using hdot
    have hMz : M.map (Rat.cast : ℚ → ℝ) *ᵥ z = 0 := by
      funext i
      have hle :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsq i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hle
    exact hz0 (hM_ker z hMz)
  let xQ : Fin n → ℚ := G⁻¹ *ᵥ (Mᵀ *ᵥ b)
  have hxQ_eq_uJ : (fun k => (xQ k : ℝ)) = uJ := by
    have hGxQ : G *ᵥ xQ = Mᵀ *ᵥ b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG_det_ne),
        Matrix.one_mulVec]
    have hGxR : (M.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ
        (M.map (Rat.cast : ℚ → ℝ) *ᵥ (fun k => (xQ k : ℝ))) =
        (M.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ (M.map (Rat.cast : ℚ → ℝ) *ᵥ uJ) := by
      rw [hMuJ]
      have hlhs : (M.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ
          (M.map (Rat.cast : ℚ → ℝ) *ᵥ (fun k => (xQ k : ℝ))) =
          (fun k => ((G *ᵥ xQ) k : ℝ)) := by
        rw [Matrix.mulVec_mulVec]
        funext k
        simp only [G, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Rat.cast_sum, Rat.cast_mul]
      have hrhs : (M.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ (fun i => (b i : ℝ)) =
          (fun k => ((Mᵀ *ᵥ b) k : ℝ)) := by
        funext k
        simp [Matrix.mulVec, dotProduct]
      rw [hlhs, hrhs, hGxQ]
    have hdiff : (M.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ
        (M.map (Rat.cast : ℚ → ℝ) *ᵥ ((fun k => (xQ k : ℝ)) - uJ)) = 0 := by
      simp [Matrix.mulVec_sub, hGxR]
    have hsq : ∑ i : Fin m,
        (M.map (Rat.cast : ℚ → ℝ) *ᵥ ((fun k => (xQ k : ℝ)) - uJ)) i ^ 2 = 0 := by
      have hdot : dotProduct ((fun k => (xQ k : ℝ)) - uJ)
          ((M.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ
            (M.map (Rat.cast : ℚ → ℝ) *ᵥ ((fun k => (xQ k : ℝ)) - uJ))) = 0 := by
        rw [hdiff, dotProduct_zero]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hdot
      simpa [dotProduct, sq] using hdot
    have hMdiff : M.map (Rat.cast : ℚ → ℝ) *ᵥ ((fun k => (xQ k : ℝ)) - uJ) = 0 := by
      funext i
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsq
        i (Finset.mem_univ i))
    exact sub_eq_zero.mp (hM_ker _ hMdiff)
  have hMxQ : M *ᵥ xQ = b := by
    funext i
    apply Rat.cast_injective (α := ℝ)
    have h := congrFun hMuJ i
    rw [← hxQ_eq_uJ] at h
    simpa [Matrix.mulVec, dotProduct] using h
  exact ⟨xQ, hxQ_eq_uJ, hMxQ⟩

/-- **Basic-solution realizability theorem**: if `E u = 0` and `A u ≥ 1` has a real solution
`u : Fin r → ℝ`, then there exist a strictly increasing column subset `J` of `{0, ..., r - 1}` and
a strictly increasing row subset `R` of `{0, ..., A.length - 1}` with `R.length ≤ J.length` such
that `Cslib.LinearAlgebra.ratSolve (buildSubSystem J E (R.map fun i => A.getD i []))` returns
`some x` whose zero-padded vector `u₀ = padSolution r J x : Fin r → ℚ` satisfies `E u₀ = 0` and
`A u₀ ≥ 1`. -/
theorem exists_basic_rat_solution_of_real_feasible {r : ℕ} (E A : List (List ℤ))
    (hfeas : ∃ u : Fin r → ℝ,
      (∀ e ∈ E, ∑ j : Fin r, (e.getD j.val 0 : ℝ) * u j = 0) ∧
      (∀ a ∈ A, 1 ≤ ∑ j : Fin r, (a.getD j.val 0 : ℝ) * u j)) :
    ∃ (J : List ℕ) (R : List ℕ),
      J.Pairwise (· < ·) ∧ (∀ j ∈ J, j < r) ∧
      R.Pairwise (· < ·) ∧ (∀ i ∈ R, i < A.length) ∧
      R.length ≤ J.length ∧
      ∃ x : List ℚ,
        (Cslib.LinearAlgebra.ratSolve (buildSubSystem J E (R.map fun i => A.getD i []))).solution =
          some x ∧
        (∀ e ∈ E, ∑ j : Fin r, (e.getD j.val 0 : ℚ) * padSolution r J x j = 0) ∧
        (∀ a ∈ A, 1 ≤ ∑ j : Fin r, (a.getD j.val 0 : ℚ) * padSolution r J x j) := by
  classical
  let Feas (u : Fin r → ℝ) : Prop :=
    (∀ e ∈ E, ∑ j : Fin r, (e.getD j.val 0 : ℝ) * u j = 0) ∧
    (∀ a ∈ A, 1 ≤ ∑ j : Fin r, (a.getD j.val 0 : ℝ) * u j)
  -- Phase 1: Choose `u₁` minimizing support size `#{j | u j ≠ 0}`.
  have hex1 : ∃ s : ℕ, ∃ u : Fin r → ℝ, Feas u ∧ (Finset.univ.filter fun j => u j ≠ 0).card = s :=
    let ⟨u, hu⟩ := hfeas; ⟨_, u, hu, rfl⟩
  let sMin := Nat.find hex1
  obtain ⟨u₁, hu₁, hu₁_card⟩ := Nat.find_spec hex1
  let Jset : Finset (Fin r) := Finset.univ.filter fun j => u₁ j ≠ 0
  have hker_J : ∀ v : Fin r → ℝ, (∀ j ∉ Jset, v j = 0) →
      (∀ e ∈ E, ∑ j : Fin r, (e.getD j.val 0 : ℝ) * v j = 0) →
      (∀ a ∈ A, ∑ j : Fin r, (a.getD j.val 0 : ℝ) * v j = 0) → v = 0 := by
    intro v hvJ hvE hvA
    by_contra hv0
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
    have hj₀J : j₀ ∈ Jset := by
      by_contra hnot; exact hj₀ (hvJ j₀ hnot)
    let u' : Fin r → ℝ := fun j => u₁ j - (u₁ j₀ / v j₀) * v j
    have hu'Feas : Feas u' := by
      refine ⟨fun e he => ?_, fun a ha => ?_⟩
      · have h1 := hu₁.1 e he
        have h2 := hvE e he
        have hrew : ∑ j : Fin r, (e.getD j.val 0 : ℝ) * u' j =
            (∑ j : Fin r, (e.getD j.val 0 : ℝ) * u₁ j) -
            (u₁ j₀ / v j₀) * (∑ j : Fin r, (e.getD j.val 0 : ℝ) * v j) := by
          simp only [u', mul_sub, Finset.sum_sub_distrib, mul_left_comm, ← Finset.mul_sum]
        rw [hrew, h1, h2, mul_zero, sub_zero]
      · have h1 := hu₁.2 a ha
        have h2 := hvA a ha
        have hrew : ∑ j : Fin r, (a.getD j.val 0 : ℝ) * u' j =
            (∑ j : Fin r, (a.getD j.val 0 : ℝ) * u₁ j) -
            (u₁ j₀ / v j₀) * (∑ j : Fin r, (a.getD j.val 0 : ℝ) * v j) := by
          simp only [u', mul_sub, Finset.sum_sub_distrib, mul_left_comm, ← Finset.mul_sum]
        rw [hrew, h2, mul_zero, sub_zero]
        exact h1
    have hsub : (Finset.univ.filter fun j => u' j ≠ 0) ⊂ Jset := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j hj => ?_, fun heq => ?_⟩
      · by_contra hjJ
        have h1 : u₁ j = 0 := by simpa [Jset] using hjJ
        have h2 : v j = 0 := hvJ j hjJ
        have : u' j = 0 := by simp [u', h1, h2]
        exact (Finset.mem_filter.mp hj).2 this
      · have hj₀_in : j₀ ∈ Finset.univ.filter fun j => u' j ≠ 0 := heq.symm ▸ hj₀J
        have : u' j₀ = 0 := by simp [u', div_mul_cancel₀ _ hj₀]
        exact (Finset.mem_filter.mp hj₀_in).2 this
    have hlt : (Finset.univ.filter fun j => u' j ≠ 0).card < sMin := by
      dsimp only [sMin]; rw [← hu₁_card]; exact Finset.card_lt_card hsub
    exact Nat.find_min hex1 hlt ⟨u', hu'Feas, rfl⟩
  -- Phase 2: Among feasible `u` supported in `Jset`, maximize number of tight rows in `A`.
  have hex2 : ∃ k : ℕ, ∃ u : Fin r → ℝ, Feas u ∧ (∀ j ∉ Jset, u j = 0) ∧
      A.length - (Finset.univ.filter fun i : Fin A.length =>
        ∑ j : Fin r, (A[i.val].getD j.val 0 : ℝ) * u j = 1).card = k :=
    ⟨_, u₁, hu₁, fun j hj => by simpa [Jset] using hj, rfl⟩
  let kMin := Nat.find hex2
  obtain ⟨u₂, hu₂, hu₂J, hu₂_slack⟩ := Nat.find_spec hex2
  let Rall : Finset (Fin A.length) := Finset.univ.filter fun i : Fin A.length =>
    ∑ j : Fin r, (A[i.val].getD j.val 0 : ℝ) * u₂ j = 1
  have hker_Rall : ∀ v : Fin r → ℝ, (∀ j ∉ Jset, v j = 0) →
      (∀ e ∈ E, ∑ j : Fin r, (e.getD j.val 0 : ℝ) * v j = 0) →
      (∀ i ∈ Rall, ∑ j : Fin r, (A[i.val].getD j.val 0 : ℝ) * v j = 0) → v = 0 := by
    intro v hvJ hvE hvR
    by_contra hv0
    have hneA : ∃ i₀ : Fin A.length, ∑ j : Fin r, (A[i₀.val].getD j.val 0 : ℝ) * v j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (hker_J v hvJ hvE fun a ha => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        exact hall ⟨i, hi⟩)
    obtain ⟨i₀, hi₀⟩ := hneA
    -- Orient `v'` so `⟨A[i₀], v'⟩ < 0`.
    obtain ⟨v', hv'J, hv'E, hv'R, hi₀'⟩ :
        ∃ v' : Fin r → ℝ, (∀ j ∉ Jset, v' j = 0) ∧
          (∀ e ∈ E, ∑ j : Fin r, (e.getD j.val 0 : ℝ) * v' j = 0) ∧
          (∀ i ∈ Rall, ∑ j : Fin r, (A[i.val].getD j.val 0 : ℝ) * v' j = 0) ∧
          ∑ j : Fin r, (A[i₀.val].getD j.val 0 : ℝ) * v' j < 0 := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact ⟨v, hvJ, hvE, hvR, hlt⟩
      · refine ⟨-v, fun j hj => by simp [hvJ j hj], fun e he => ?_, fun i hi => ?_, ?_⟩
        · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hvE e he, neg_zero]
        · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hvR i hi, neg_zero]
        · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; linarith
    let negSet : Finset (Fin A.length) := Finset.univ.filter fun i =>
      ∑ j : Fin r, (A[i.val].getD j.val 0 : ℝ) * v' j < 0
    have hneg_ne : negSet.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀'⟩⟩
    let ratio (i : Fin A.length) : ℝ :=
      ((∑ j : Fin r, (A[i.val].getD j.val 0 : ℝ) * u₂ j) - 1) /
      (-(∑ j : Fin r, (A[i.val].getD j.val 0 : ℝ) * v' j))
    obtain ⟨iStar, hiStar_mem, hiStar_min⟩ := Finset.exists_min_image negSet ratio hneg_ne
    have hiStar_neg : ∑ j : Fin r, (A[iStar.val].getD j.val 0 : ℝ) * v' j < 0 :=
      (Finset.mem_filter.mp hiStar_mem).2
    have hiStar_notR : iStar ∉ Rall := fun h => by linarith [hv'R iStar h]
    have hiStar_gt : 1 < ∑ j : Fin r, (A[iStar.val].getD j.val 0 : ℝ) * u₂ j :=
      lt_of_le_of_ne (hu₂.2 _ (List.getElem_mem _)) fun h =>
        hiStar_notR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
    let t := ratio iStar
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    let u' : Fin r → ℝ := fun j => u₂ j + t * v' j
    have hu'_dot (row : List ℤ) :
        ∑ j : Fin r, (row.getD j.val 0 : ℝ) * u' j =
          (∑ j : Fin r, (row.getD j.val 0 : ℝ) * u₂ j) +
          t * (∑ j : Fin r, (row.getD j.val 0 : ℝ) * v' j) := by
      simp only [u', mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hu'Feas : Feas u' := by
      refine ⟨fun e he => ?_, fun a ha => ?_⟩
      · rw [hu'_dot, hu₂.1 e he, hv'E e he]; ring
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        rw [hu'_dot]
        by_cases hneg : ∑ j : Fin r, (A[i].getD j.val 0 : ℝ) * v' j < 0
        · have hle : t ≤ ratio ⟨i, hi⟩ :=
            hiStar_min ⟨i, hi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩)
          have hden : 0 < -(∑ j : Fin r, (A[i].getD j.val 0 : ℝ) * v' j) := by linarith
          have hmul := (le_div_iff₀ hden).mp hle
          linarith
        · have hge := not_lt.mp hneg
          have h1 := hu₂.2 _ (List.getElem_mem hi)
          nlinarith
    have hu'J : ∀ j ∉ Jset, u' j = 0 := fun j hj => by simp [u', hu₂J j hj, hv'J j hj]
    have hRsub : Rall ⊂ (Finset.univ.filter fun i : Fin A.length =>
        ∑ j : Fin r, (A[i.val].getD j.val 0 : ℝ) * u' j = 1) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun i hi => ?_, fun heq => ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hu'_dot, (Finset.mem_filter.mp hi).2, hv'R i hi]; ring
      · have hiStar_tight : ∑ j : Fin r, (A[iStar.val].getD j.val 0 : ℝ) * u' j = 1 := by
          have hcancel : t * (∑ j : Fin r, (A[iStar.val].getD j.val 0 : ℝ) * v' j) =
              -((∑ j : Fin r, (A[iStar.val].getD j.val 0 : ℝ) * u₂ j) - 1) := by
            dsimp only [t, ratio]
            have hne_d : ∑ j : Fin r, (A[iStar.val].getD j.val 0 : ℝ) * v' j ≠ 0 := by linarith
            field_simp [hne_d]
          rw [hu'_dot, hcancel]; ring
        have : iStar ∈ Rall := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiStar_tight⟩
        exact hiStar_notR this
    have hlt : A.length - (Finset.univ.filter fun i : Fin A.length =>
        ∑ j : Fin r, (A[i.val].getD j.val 0 : ℝ) * u' j = 1).card < kMin := by
      have hcard_lt := Finset.card_lt_card hRsub
      dsimp only [Rall] at hcard_lt
      have hle_len : (Finset.univ.filter fun i : Fin A.length =>
          ∑ j : Fin r, (A[i.val].getD j.val 0 : ℝ) * u' j = 1).card ≤ A.length :=
        (Finset.card_filter_le _ _).trans (by simp)
      dsimp only [kMin]; rw [← hu₂_slack]; omega
    exact Nat.find_min hex2 hlt ⟨u', hu'Feas, hu'J, rfl⟩
  -- Phase 3: Choose minimal `Rset ⊆ Rall` with trivial kernel on `Jset`, proving `Rset.card ≤
  -- Jset.card`.
  have hex3 : ∃ m : ℕ, ∃ Rset : Finset (Fin A.length), Rset ⊆ Rall ∧ Rset.card = m ∧
      ∀ v : Fin r → ℝ, (∀ j ∉ Jset, v j = 0) →
        (∀ e ∈ E, ∑ j : Fin r, (e.getD j.val 0 : ℝ) * v j = 0) →
        (∀ i ∈ Rset, ∑ j : Fin r, (A[i.val].getD j.val 0 : ℝ) * v j = 0) → v = 0 :=
    ⟨Rall.card, Rall, Finset.Subset.rfl, rfl, hker_Rall⟩
  obtain ⟨Rset, hRsub, hRcard_eq, hker_R⟩ := Nat.find_spec hex3
  have hR_le_J : Rset.card ≤ Jset.card := by
    have hex_w (i : Rset) : ∃ w : Jset → ℝ,
        (∀ e ∈ E, ∑ j : Jset, (e.getD j.val.val 0 : ℝ) * w j = 0) ∧
        (∀ i' ∈ Rset.erase i.val, ∑ j : Jset, (A[i'.val].getD j.val.val 0 : ℝ) * w j = 0) ∧
        ∑ j : Jset, (A[i.val.val].getD j.val.val 0 : ℝ) * w j ≠ 0 := by
      have hmin := Nat.find_min hex3 (show (Rset.erase i.val).card < Nat.find hex3 by
        rw [← hRcard_eq, Finset.card_erase_of_mem i.property]
        have := Finset.card_pos.mpr ⟨i.val, i.property⟩; omega)
      push Not at hmin
      obtain ⟨v, hvJ, hvE, hvEr, hv0⟩ :=
        hmin (Rset.erase i.val) ((Finset.erase_subset _ _).trans hRsub) rfl
      have hsum_J (row : List ℤ) :
          ∑ j : Fin r, (row.getD j.val 0 : ℝ) * v j =
          ∑ j : Jset, (row.getD j.val.val 0 : ℝ) * v j.val := by
        rw [Finset.sum_coe_sort Jset (fun j => (row.getD j.val 0 : ℝ) * v j)]
        exact (Finset.sum_subset (Finset.subset_univ Jset) fun j _ hj => by
          rw [hvJ j hj, mul_zero]).symm
      refine ⟨fun j => v j.val, fun e he => by rw [← hsum_J]; exact hvE e he,
        fun i' hi' => by rw [← hsum_J]; exact hvEr i' hi', fun h0 => ?_⟩
      apply hv0
      refine hker_R v hvJ hvE fun i' hi' => ?_
      by_cases heq : i' = i.val
      · subst heq; rwa [hsum_J]
      · exact hvEr i' (Finset.mem_erase.mpr ⟨heq, hi'⟩)
    choose w hwE hwEr hwNe using hex_w
    have hli : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hpair : ∑ j : Jset, (A[i.val.val].getD j.val.val 0 : ℝ) *
        (∑ k : Rset, g k • w k) j = 0 := by
        rw [hg]; simp
      have hrew : ∑ j : Jset, (A[i.val.val].getD j.val.val 0 : ℝ) * (∑ k : Rset, g k • w k) j =
          ∑ k : Rset, g k * (∑ j : Jset, (A[i.val.val].getD j.val.val 0 : ℝ) * w k j) := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, Finset.sum_eq_single i] at hpair
      · exact (mul_eq_zero.mp hpair).resolve_right (hwNe i)
      · intro k _ hki
        have hmem : i.val ∈ Rset.erase k.val :=
          Finset.mem_erase.mpr ⟨fun h => hki (Subtype.ext h.symm), i.property⟩
        rw [hwEr k i.val hmem, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hcard_le := hli.fintype_card_le_finrank
    simpa [Fintype.card_coe, Module.finrank_fin_fun] using hcard_le
  -- Phase 4: Build strictly increasing lists `J` and `R` and solve via `ratSolve` + normal
  -- equations.
  let J : List ℕ := (List.range r).filter fun j => decide (∃ hj : j < r, ⟨j, hj⟩ ∈ Jset)
  let R : List ℕ := (List.range A.length).filter fun i =>
    decide (∃ hi : i < A.length, ⟨i, hi⟩ ∈ Rset)
  have hJpw : J.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hRpw : R.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hJlt : ∀ j ∈ J, j < r := fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1
  have hRlt : ∀ i ∈ R, i < A.length := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
  have hJmem (x : Fin r) : x.val ∈ J ↔ x ∈ Jset := by
    simp only [J, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨x.isLt, x.isLt, hx⟩⟩
  have hRmem (x : Fin A.length) : x.val ∈ R ↔ x ∈ Rset := by
    simp only [R, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨x.isLt, x.isLt, hx⟩⟩
  have hJlen : J.length = Jset.card := by
    rw [← List.toFinset_card_of_nodup hJpw.nodup]
    refine Finset.card_bij (fun j hj => ⟨j, hJlt j (List.mem_toFinset.mp hj)⟩)
      (fun j hj => (hJmem _).mp (List.mem_toFinset.mp hj))
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun x hx => ⟨x.val, List.mem_toFinset.mpr ((hJmem x).mpr hx), rfl⟩)
  have hRlen : R.length = Rset.card := by
    rw [← List.toFinset_card_of_nodup hRpw.nodup]
    refine Finset.card_bij (fun i hi => ⟨i, hRlt i (List.mem_toFinset.mp hi)⟩)
      (fun i hi => (hRmem _).mp (List.mem_toFinset.mp hi))
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun x hx => ⟨x.val, List.mem_toFinset.mpr ((hRmem x).mpr hx), rfl⟩)
  let Asub := R.map fun i => A.getD i []
  let sys := buildSubSystem J E Asub
  have hsys_rows : sys.matrix.numRows = E.length + R.length := by simp [sys, buildSubSystem, Asub]
  have hsys_cols : sys.matrix.numCols = J.length := rfl
  let M : Matrix (Fin sys.matrix.numRows) (Fin sys.matrix.numCols) ℚ := sys.matrix.toMatrix
  let b : Fin sys.matrix.numRows → ℚ := fun i => sys.rhs.getD i.val 0
  let uJ : Fin sys.matrix.numCols → ℝ := fun k => u₂ ⟨J[k.val], hJlt _ (List.getElem_mem _)⟩
  -- Helper: matrix entries match `(E ++ Asub)[i].getD J[k] 0`.
  have hM_apply (i : Fin sys.matrix.numRows) (k : Fin sys.matrix.numCols) :
      M i k = (((E ++ Asub)[i.val]'(by simpa [sys, buildSubSystem,
        Asub] using i.isLt)).getD J[k.val] 0 : ℚ) := by
    have hi : i.val < (E ++ Asub).length := by simpa [sys, buildSubSystem, Asub] using i.isLt
    have hk : k.val < J.length := k.isLt
    have hrow_aux : ∀ (idx : ℕ) (hidx : idx < (E ++ Asub).length),
        (buildSubSystem J E Asub).matrix.rows.getD idx [] =
          J.map fun j => (((E ++ Asub)[idx]'hidx).getD j 0 : ℚ) := by
      intro idx hidx
      dsimp only [buildSubSystem]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hidx), List.getElem_map]
    have hcol_aux : ∀ (row : List ℤ) (c : ℕ) (hc : c < J.length),
        (J.map fun j => (row.getD j 0 : ℚ)).getD c 0 = (row.getD J[c] 0 : ℚ) := by
      intro row c hc
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hc), List.getElem_map]
    change (sys.matrix.rows.getD i.val []).getD k.val 0 = _
    rw [hrow_aux i.val hi, hcol_aux _ k.val hk]
  -- `M_ℝ *ᵥ uJ = b_ℝ`.
  have hMuJ : M.map (Rat.cast : ℚ → ℝ) *ᵥ uJ = fun i => (b i : ℝ) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    have hsum_eq (row : List ℤ) :
        ∑ k : Fin sys.matrix.numCols, ((row.getD J[k.val] 0 : ℚ) : ℝ) * uJ k =
        ∑ j : Fin r, (row.getD j.val 0 : ℝ) * u₂ j := by
      have h1 : ∑ j : Fin r, (row.getD j.val 0 : ℝ) * u₂ j =
          ∑ j ∈ Jset, (row.getD j.val 0 : ℝ) * u₂ j :=
        (Finset.sum_subset (Finset.subset_univ Jset) fun j _ hj => by
          rw [hu₂J j hj, mul_zero]).symm
      rw [h1]
      refine Finset.sum_nbij (fun k : Fin sys.matrix.numCols => ⟨J[k.val],
        hJlt _ (List.getElem_mem _)⟩)
        (fun k _ => (hJmem _).mp (List.getElem_mem _))
        (fun k₁ _ k₂ _ heq => Fin.ext ((hJpw.nodup.getElem_inj_iff).mp (congrArg Fin.val heq)))
        (fun x hx => by
          obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp ((hJmem x).mpr hx)
          exact ⟨⟨k, hk⟩, Finset.mem_univ _, Fin.ext hke⟩)
        (fun k _ => by simp [uJ])
    have hi : i.val < (E ++ Asub).length := by simpa [sys, buildSubSystem, Asub] using i.isLt
    have hrow_eq : ∑ k : Fin sys.matrix.numCols, (M i k : ℝ) * uJ k =
        ∑ j : Fin r, (((E ++ Asub)[i.val]'hi).getD j.val 0 : ℝ) * u₂ j := by
      rw [← hsum_eq]
      refine Finset.sum_congr rfl fun k _ => by rw [hM_apply]
    rw [hrow_eq]
    by_cases hiE : i.val < E.length
    · have hb0 : b i = 0 := by
        simp only [b, sys, buildSubSystem]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp [hiE]),
          List.getElem_replicate]
      rw [hb0, Rat.cast_zero, List.getElem_append_left hiE]
      exact hu₂.1 _ (List.getElem_mem hiE)
    · have hiA : i.val - E.length < Asub.length := by simp [Asub]; omega
      have hb1 : b i = 1 := by
        simp only [b, sys, buildSubSystem]
        rw [List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_replicate]
      rw [hb1, Rat.cast_one, List.getElem_append_right (not_lt.mp hiE)]
      have hidxR : i.val - E.length < R.length := by simpa [Asub] using hiA
      have hgetAsub :
          Asub[i.val - E.length]'hiA =
            A[R[i.val - E.length]'hidxR]'(hRlt _ (List.getElem_mem hidxR)) := by
        simp only [Asub, List.getElem_map]
        exact List.getD_eq_getElem _ _ (hRlt _ (List.getElem_mem hidxR))
      rw [hgetAsub]
      have hmemR :
          (⟨R[i.val - E.length]'hidxR, hRlt _ (List.getElem_mem hidxR)⟩ : Fin A.length) ∈ Rset :=
        (hRmem _).mp (List.getElem_mem hidxR)
      exact (Finset.mem_filter.mp (hRsub hmemR)).2
  -- `M_ℝ` has trivial kernel!
  have hM_ker : ∀ z : Fin sys.matrix.numCols → ℝ, M.map (Rat.cast : ℚ → ℝ) *ᵥ z = 0 → z = 0 := by
    intro z hz
    -- Extend `z` to `Fin r → ℝ` by `0` outside `Jset`.
    let v : Fin r → ℝ := fun col =>
      if h : ∃ k : Fin sys.matrix.numCols, J[k.val]'(hsys_cols ▸ k.isLt) = col.val then
        z (Classical.choose h)
      else 0
    have hv_at (k : Fin sys.matrix.numCols) :
        v ⟨J[k.val]'(hsys_cols ▸ k.isLt),
          hJlt _ (List.getElem_mem (hsys_cols ▸ k.isLt))⟩ = z k := by
      have hex : ∃ k' : Fin sys.matrix.numCols,
          J[k'.val]'(hsys_cols ▸ k'.isLt) = J[k.val]'(hsys_cols ▸ k.isLt) := ⟨k, rfl⟩
      simp only [v, hex, ↓reduceDIte]
      have hch : Classical.choose hex = k :=
        Fin.ext ((hJpw.nodup.getElem_inj_iff).mp (Classical.choose_spec hex))
      rw [hch]
    have hv_zero (j : Fin r) (hj : j ∉ Jset) : v j = 0 := by
      have hnot : ¬ ∃ k : Fin sys.matrix.numCols, J[k.val]'(hsys_cols ▸ k.isLt) = j.val := by
        rintro ⟨k, hk⟩
        exact hj ((hJmem j).mp (hk ▸ List.getElem_mem (hsys_cols ▸ k.isLt)))
      simp [v, hnot]
    have hsum_v (row : List ℤ) :
        ∑ j : Fin r, (row.getD j.val 0 : ℝ) * v j =
        ∑ k : Fin sys.matrix.numCols,
          ((row.getD (J[k.val]'(hsys_cols ▸ k.isLt)) 0 : ℚ) : ℝ) * z k := by
      have h1 : ∑ j : Fin r, (row.getD j.val 0 : ℝ) * v j =
          ∑ j ∈ Jset, (row.getD j.val 0 : ℝ) * v j :=
        (Finset.sum_subset (Finset.subset_univ Jset) fun j _ hj => by
          rw [hv_zero j hj, mul_zero]).symm
      rw [h1]
      refine (Finset.sum_nbij
        (fun k : Fin sys.matrix.numCols =>
          (⟨J[k.val]'(hsys_cols ▸ k.isLt), hJlt _ (List.getElem_mem (hsys_cols ▸ k.isLt))⟩ : Fin r))
        (fun k _ => (hJmem _).mp (List.getElem_mem (hsys_cols ▸ k.isLt)))
        (fun k₁ _ k₂ _ heq => Fin.ext ((hJpw.nodup.getElem_inj_iff).mp (congrArg Fin.val heq)))
        (fun x hx => by
          obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp ((hJmem x).mpr hx)
          exact ⟨⟨k, hsys_cols.symm ▸ hk⟩, Finset.mem_univ _, Fin.ext hke⟩)
        (fun k _ => by dsimp only; rw [hv_at k]; simp)).symm
    have hv0 : v = 0 := hker_R v hv_zero
      (fun e he => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
        rw [hsum_v]
        have hrow := congrFun hz ⟨i, by rw [hsys_rows]; omega⟩
        simpa [Matrix.mulVec, dotProduct, hM_apply, List.getElem_append_left hi] using hrow)
      (fun i hi => by
        obtain ⟨t, ht, hte⟩ := List.mem_iff_getElem.mp ((hRmem i).mpr hi)
        rw [hsum_v]
        have hrow := congrFun hz ⟨E.length + t, by rw [hsys_rows]; omega⟩
        have hget : (E ++ Asub)[E.length + t]'(by simp [Asub]; omega) = A[i.val] := by
          simp only [List.getElem_append_right (by omega : E.length ≤ E.length + t),
            Nat.add_sub_cancel_left, Asub, List.getElem_map, hte, List.getD_eq_getElem _ _ i.isLt]
        simpa [Matrix.mulVec, dotProduct, hM_apply, hget] using hrow)
    funext k
    rw [← hv_at k, hv0]; rfl
  -- Normal equations `G = Mᵀ * M` is nonsingular over `ℚ`, so `x_ℚ = G⁻¹ Mᵀ b` satisfies `x_ℝ =
  -- uJ`.
  obtain ⟨xQ, _, hMxQ⟩ := solve_full_column_rank_rat M b uJ hMuJ hM_ker
  -- Therefore `ratSolve sys` returns `some x`, and by uniqueness `x = xQ`, so `padSolution r J x =
  -- u₂`!
  have hspec := Cslib.LinearAlgebra.ratSolve_spec sys
  obtain ⟨x, hx⟩ : ∃ x, (Cslib.LinearAlgebra.ratSolve sys).solution = some x := by
    cases hsol : (Cslib.LinearAlgebra.ratSolve sys).solution with
    | none => exact absurd ⟨xQ, hMxQ⟩ (hspec.2.mp hsol)
    | some x => exact ⟨x, rfl⟩
  obtain ⟨hxlen, hMx⟩ := hspec.1 x hx
  have hx_eq_uJ : (fun k : Fin sys.matrix.numCols => (x.getD k.val 0 : ℝ)) = uJ := by
    have hMxR : M.map (Rat.cast : ℚ → ℝ) *ᵥ (fun k : Fin sys.matrix.numCols =>
      (x.getD k.val 0 : ℝ)) =
        M.map (Rat.cast : ℚ → ℝ) *ᵥ uJ := by
      rw [hMuJ]
      funext i
      have h := congrFun hMx i
      have hR := congrArg (Rat.cast : ℚ → ℝ) h
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul] at hR ⊢
      exact hR
    exact sub_eq_zero.mp (hM_ker _ (by rw [Matrix.mulVec_sub, hMxR, sub_self]))
  have hpad_eq_u2 (col : Fin r) : (padSolution r J x col : ℝ) = u₂ col := by
    by_cases hmem : col.val ∈ J
    · obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hmem
      have hcol : col = ⟨J[k], hJlt _ (List.getElem_mem hk)⟩ := Fin.ext hke.symm
      rw [hcol, padSolution_getElem hJpw.nodup hxlen ⟨k, hk⟩ (hJlt _ (List.getElem_mem hk))]
      have h1 := congrFun hx_eq_uJ ⟨k, hsys_cols.symm ▸ hk⟩
      have hkx : k < x.length := by rw [hxlen, hsys_cols]; exact hk
      rw [List.getD_eq_getElem _ _ hkx] at h1
      exact h1
    · rw [padSolution_notMem hmem, Rat.cast_zero]
      have hnotJ : col ∉ Jset := fun hc => hmem ((hJmem col).mpr hc)
      exact (hu₂J col hnotJ).symm
  refine ⟨J, R, hJpw, hJlt, hRpw, hRlt, by omega, x, hx, fun e he => ?_, fun a ha => ?_⟩
  · apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_zero, Rat.cast_sum]
    simpa only [Rat.cast_mul, Rat.cast_intCast, hpad_eq_u2] using hu₂.1 e he
  · rw [← Rat.cast_le (K := ℝ), Rat.cast_one, Rat.cast_sum]
    simpa only [Rat.cast_mul, Rat.cast_intCast, hpad_eq_u2] using hu₂.2 a ha

end CslibFrontier.Foundations.Geometry
