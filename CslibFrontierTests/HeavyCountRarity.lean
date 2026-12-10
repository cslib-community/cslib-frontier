/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.LogSpaceDerandomization.HeavyCount
import CslibFrontier.Computability.LogSpaceDerandomization.HeavyCountRarity
import CslibFrontier.Computability.LogSpaceDerandomization.HeavyCountTail
import CslibFrontier.Computability.LogSpaceDerandomization.PairwiseIndependentHash.HeavyCount
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.NormNum

/-!
# Tests for heavy-count rarity and deterministic mean errors

The heavy endpoints in the first example are perfectly correlated except for one always-kept
endpoint. The integrated examples use a separate event coordinate, correlated source/endpoint
masks, and nonzero signed fourth-moment errors. A noise counterexample records why the mean
error must be independent of the environment after fixing the source and endpoint.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.HeavyCountRarity

open Finset Cslib Cslib.Probability
open scoped BigOperators

private abbrev correlated (σ y : Fin 5) : Prop := y = 0 ∨ σ = 0

-- All four non-forced endpoints appear together with probability `1/5`.
example : ({σ | correlated σ 1 ∧ correlated σ 2} : Finset (Fin 5)) = {0} := by
  decide

private theorem heavy_iff (σ : Fin 5) :
    heavyCountEvent correlated univ (fun _ => 1 / 3) 1 8 σ ↔ σ = 0 := by
  classical
  by_cases hσ : σ = 0
  · subst σ
    norm_num [heavyCountEvent, correlated]
  · have hsingle : ({y : Fin 5 | y = 0} : Finset (Fin 5)) = {0} := by
      ext y
      simp
    norm_num [heavyCountEvent, correlated, hσ, hsingle]

-- The rare event has positive probability, and the explicit upper bound is below one.
open scoped Classical in
example : (dens {σ | heavyCountEvent correlated univ (fun _ => 1 / 3) 1 8 σ} : ℝ) = 1 / 5 := by
  classical
  have hevent : ({σ | heavyCountEvent correlated univ (fun _ => 1 / 3) 1 8 σ} :
      Finset (Fin 5)) = {0} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact heavy_iff σ
  rw [hevent, dens_eq_card_div_card]
  norm_num

open scoped Classical in
example : (#{σ : Fin 5 | heavyCountEvent correlated univ (fun _ => 1 / 3) 1 8 σ} : ℝ) ≤
    (7 / 12) * Fintype.card (Fin 5) := by
  classical
  have hpair : ∀ y : Fin 5, y ≠ 0 →
      (#{σ ∈ (univ : Finset (Fin 5)) | correlated σ y} : ℝ) ≤
        (1 : ℝ) * (1 / 5) * #(univ : Finset (Fin 5)) := by
    intro y hy
    have hs : ({σ : Fin 5 | correlated σ y} : Finset (Fin 5)) = {0} := by
      ext σ
      simp [correlated, hy]
    norm_num [hs]
  have h := card_filter_heavyCountEvent_le correlated univ univ (0 : Fin 5)
    (a := 1 / 5) (ρ := 1) (c := 1) (M := 1 / 3) (d := fun _ => 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) (by norm_num)
    (by
      intro w _ _ hw
      convert hpair w hw using 1
      congr 2
      ext σ
      simp) (n := 8) (by decide)
  norm_num at h ⊢
  exact h

-- An odd capacity requires rounding up; equality with the heavy threshold is excluded.
example : ¬ heavyCountEvent (fun (_ : Unit) (y : Fin 3) => y = 0)
    univ (fun _ => 1) 1 3 () := by
  classical
  norm_num [heavyCountEvent, show ({y : Fin 3 | y = 0} : Finset (Fin 3)) = {0} by decide]

example : heavyCountEvent (fun (_ : Unit) (y : Fin 3) => y ≠ 2)
    univ (fun _ => 1) 1 3 () := by
  classical
  norm_num [heavyCountEvent, show ({y : Fin 3 | y ≠ 2} : Finset (Fin 3)) = {0, 1} by decide]

example : ¬ heavyCountEvent (fun (_ : Unit) (_ : Fin 3) => True)
    univ (fun _ => 1 / 4) 1 1 () := by
  classical
  norm_num [heavyCountEvent]

private abbrev kept (σ : Fin 2 × Fin 2) (x : Fin 2) : Prop := σ.1 = x
private abbrev rare (σ : Fin 2 × Fin 2) (_ : Fin 2) : Prop := σ.2 = 0
private def meanError (x _ : Fin 2) : ℝ := if x = 0 then -2 else 3

private theorem rare_on_slice (x y : Fin 2) :
    (#{σ | kept σ x ∧ kept σ y ∧ rare σ x} : ℝ) ≤
      (1 / 2) * #{σ | kept σ x ∧ kept σ y} := by
  have hn : ∀ x y : Fin 2, #{σ | kept σ x ∧ kept σ y ∧ rare σ x} =
      if x = y then 1 else 0 := by decide
  have hd : ∀ x y : Fin 2, #{σ | kept σ x ∧ kept σ y} =
      if x = y then 2 else 0 := by decide
  rw [hn, hd]
  split_ifs <;> norm_num

example :
    rowNormPow 4 2 (1 / 2) kept kept
        (fun σ x y => if rare σ x then meanError x y else 0) ≤
      (1 / 2) * rowNormPow 4 2 (1 / 2) kept kept (fun _ x y => meanError x y) :=
  rowNormPow_event_le (by decide) (by norm_num) rare_on_slice meanError

example :
    vertexNormPow 4 2 (1 / 2) kept (fun σ x =>
        if rare σ x then kthLargest 1 {y | kept σ y} (fun y => |meanError x y|) else 0) ≤
      (1 / 2) * rowNormPow 4 2 (1 / 2) kept kept (fun _ x y => meanError x y) :=
  vertexNormPow_kthLargest_event_le (by decide) (by norm_num) rare_on_slice meanError

example :
    vertexNormPow 4 2 (1 / 2) kept
        (fun σ x => if rare σ x then meanError x x else 0) ≤
      (1 / 2) * rowNormPow 4 2 (1 / 2) kept kept (fun _ x y => meanError x y) := by
  apply vertexNormPow_event_le_rowNormPow (by decide) (by norm_num) rare_on_slice meanError
    (fun _ x => meanError x x)
  intro σ x hx
  have hY : ({y | kept σ y} : Finset (Fin 2)) = {x} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_singleton, kept]
    rw [show σ.1 = x from hx]
    exact eq_comm
  rw [hY, sum_singleton]

private theorem card_kept (x : Fin 2) : #{y : Fin 2 | x = y} = 1 := by
  have h : ({y : Fin 2 | x = y} : Finset (Fin 2)) = {x} := by
    ext y
    simp [eq_comm]
  rw [h, card_singleton]

private theorem full_mean_power :
    rowNormPow 4 2 (1 / 2) kept kept (fun _ x y => meanError x y) = 97 / 2 := by
  norm_num [rowNormPow, kept, meanError, sum_filter, expect_eq_sum_div_card,
    Fintype.sum_prod_type, Fin.sum_univ_two, card_kept]

private theorem masked_mean_power :
    rowNormPow 4 2 (1 / 2) kept kept
      (fun σ x y => if rare σ x then meanError x y else 0) = 97 / 4 := by
  norm_num [rowNormPow, kept, rare, meanError, sum_filter, expect_eq_sum_div_card,
    Fintype.sum_prod_type, Fin.sum_univ_two, card_kept]

-- Both means are nonzero, and masking halves the integrated fourth moment exactly.
example :
    rowNormPow 4 2 (1 / 2) kept kept
        (fun σ x y => if rare σ x then meanError x y else 0) =
      (1 / 2) * rowNormPow 4 2 (1 / 2) kept kept (fun _ x y => meanError x y) := by
  rw [masked_mean_power, full_mean_power]
  norm_num

private def noise (σ : Fin 2 × Fin 2) (x y : Fin 2) : ℝ :=
  if rare σ x then meanError x y else 0

-- Environment-dependent noise concentrated on the rare event receives no rarity gain.
example :
    ¬ rowNormPow 4 2 (1 / 2) kept kept
        (fun σ x y => if rare σ x then noise σ x y else 0) ≤
      (1 / 2) * rowNormPow 4 2 (1 / 2) kept kept noise := by
  norm_num [rowNormPow, kept, rare, noise, meanError, sum_filter, expect_eq_sum_div_card,
    Fintype.sum_prod_type, Fin.sum_univ_two, card_kept]

-- Empty conditioning slices and an empty environment have zero integrated contribution.
example : rowNormPow 4 2 (1 / 2) (fun (_ : Fin 2 × Fin 2) (_ : Fin 2) => False)
    kept (fun _ x y => meanError x y) = 0 := by
  simp [rowNormPow]

example : rowNormPow 4 1 1 (fun (_ : Empty) (_ : Fin 1) => True)
    (fun _ _ => True) (fun _ _ _ => 5) = 0 := by
  simp [rowNormPow]

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- The concrete affine channel has a conditional bound strictly below one.
open scoped Classical in
example :
    (#{σ | affineRetains 5 1 1 σ 0 ∧ heavyCountEvent
      (fun σ (y : ZMod 5) => affineRetains 5 1 1 σ y) univ (fun _ => 1 / 3) 1 8 σ} : ℝ) ≤
      (11 / 12) * #{σ | affineRetains 5 1 1 σ 0} := by
  classical
  have h := card_heavyCountEvent_affineRetains_le univ
    (V := ZMod 5) (P := 5) (H := 1) (ident := id) Function.injective_id
    (a := 1 / 5) (by norm_num) (by norm_num) (Lt := 1) (by norm_num)
    (d := fun _ => 1 / 3) (ρ := 1) (M := 1 / 3)
    (by norm_num) (by norm_num) (fun _ _ => by norm_num) (by norm_num)
    (n := 8) (by decide) 0
  norm_num at h ⊢
  exact h

private abbrev forced (_ : Fin 5) (y : Fin 5) : Prop := y = 0

-- The actual nonempty heavy event controls the retained maximum after narrowing the usage mask.
open scoped Classical in
example :
    vertexNormPow 4 5 1 (fun (_ _ : Fin 5) => True) (fun σ _ =>
      if heavyCountEvent correlated univ (fun _ => 1 / 3) 1 8 σ then
        kthLargest 1 {y | forced σ y} (fun _ => |(2 : ℝ)|) else 0) ≤
      (7 / 12) * rowNormPow 4 5 1 (fun (_ _ : Fin 5) => True) forced (fun _ _ _ => 2) := by
  classical
  have hpair : ∀ x y w : Fin 5, w ≠ y →
      (#{σ | True ∧ forced σ y ∧ correlated σ w} : ℝ) ≤
        (1 : ℝ) * (1 / 5) * #{σ | True ∧ forced σ y} := by
    intro _ y w hwy
    by_cases hy : y = 0
    · subst y
      have hs : ({σ : Fin 5 | correlated σ w} : Finset (Fin 5)) = {0} := by
        ext σ
        simp [correlated, hwy]
      norm_num [forced, hs]
    · simp [forced, hy]
  have h := vertexNormPow_heavyCountEvent_le (Ω := Fin 5) (V := Fin 5)
    (s := 4) (N := 5) (u := 1)
    (by decide) (by norm_num) (fun (_ _ : Fin 5) => True) correlated forced
    (a := 1 / 5) (ρ := 1) (c := 1) (M := 1 / 3) (n := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (fun _ _ => 1 / 3) (fun _ _ => by norm_num) (fun _ => by norm_num)
    (by
      intro x y w _ hwy
      convert hpair x y w hwy using 1
      congr 2
      ext σ
      simp) (fun _ _ => 2)
  have hfactor : (2 * (1 + 4 * (1 : ℝ) * (1 / 3)) / (((8 : ℕ) : ℝ) * 1)) = 7 / 12 := by
    norm_num
  rw [hfactor] at h
  exact h

end CslibFrontierTests.HeavyCountRarity

/-!
# Nonzero heavy-event mean and correlated noise

A heavy event occurs on one of two equally likely environments. A deterministic unit mean gains
that factor one half, while unit noise concentrated on the event retains its unconditional
moment one half: multiplying its moment by rarity again would be false.
-/


namespace CslibFrontierTests.HeavyCountTail

open Finset Cslib Cslib.Probability Cslib.RowCompression
open scoped BigOperators

/-- The rank channel retains its sole endpoint on exactly one Boolean draw. -/
abbrev rankKept (σ : Bool) (_ : Unit) : Prop := σ = true

private theorem heavy_iff (σ : Bool) :
    heavyCountEvent rankKept univ (fun (_ : Unit) => 1) 1 1 σ ↔ σ = true := by
  classical
  cases σ <;> norm_num [heavyCountEvent, rankKept]

/-- Unit noise concentrated on the very same rare event. -/
def noise (σ : Bool) (_ : Unit) : ℝ := if σ then 1 else 0

private theorem max_unit : kthLargest 1 (univ : Finset Unit) (fun _ => |(1 : ℝ)|) = 1 := by
  norm_num [kthLargest]

private theorem mean_budget :
    rowNormPow 4 1 1 (fun (_ : Bool) (_ : Unit) => True) (fun _ _ => True)
      (fun _ _ _ => (1 : ℝ)) ≤ 1 ^ 4 := by
  norm_num [rowNormPow, Fintype.expect_bool]

open Classical in
private theorem rarity :
    (#{σ : Bool | True ∧ True ∧ heavyCountEvent rankKept univ (fun (_ : Unit) => 1) 1 1 σ} : ℝ) ≤
      (1 / 2 : ℝ) * #{_σ : Bool | True ∧ True} := by
  have heq : ({σ : Bool | True ∧ True ∧
      heavyCountEvent rankKept univ (fun (_ : Unit) => 1) 1 1 σ} : Finset Bool) = {true} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact heavy_iff σ
  rw [heq]
  norm_num

/-- The event and its weighted deterministic mean tail are genuinely nonzero. -/
theorem rare_mean_moment :
    vertexNormPow 4 1 1 (fun (_ : Bool) (_ : Unit) => True)
      (eventTail 1 (fun _ σ (_ : Unit) =>
        heavyCountEvent rankKept univ (fun (_ : Unit) => 1) 1 1 σ) (fun _ => 1)
        (fun _ _ _ => kthLargest 1 (univ : Finset Unit) (fun _ => |(1 : ℝ)|))) = 1 / 2 := by
  classical
  simp only [vertexNormPow, eventTail, sum_range_one, Nat.Ico_zero_eq_range,
    one_mul, max_unit]
  rw [Fintype.expect_bool]
  norm_num [heavyCountEvent, rankKept]

/-- The new actual-heavy-event theorem applies to that finite instance. -/
theorem rare_mean_bound :
    vertexNormPow 4 1 1 (fun (_ : Bool) (_ : Unit) => True)
      (eventTail 1 (fun _ σ (_ : Unit) =>
        heavyCountEvent rankKept univ (fun (_ : Unit) => 1) 1 1 σ) (fun _ => 1)
        (fun _ _ _ => kthLargest 1 (univ : Finset Unit) (fun _ => |(1 : ℝ)|))) ≤
      ((1 / 2 : ℝ) ^ (4⁻¹ : ℝ)) ^ 4 := by
  classical
  have h := vertexNormPow_heavyCountTail_le (p := 4) (N := 1) (u := 1) (by decide)
    (by norm_num) (fun (_ : Bool) (_ : Unit) => True) rankKept (fun _ _ => True)
    1 (fun _ _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1 / 2)
    (fun _ => 1) (fun _ => 1) (fun _ _ _ => 1)
    (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    (fun _ _ _ _ => rarity) (fun _ _ => mean_budget)
  simpa [Nat.Ico_zero_eq_range] using h

/-- Correlated noise has positive unconditional moment even though its support is rare. -/
theorem noise_moment : vertexNormPow 4 1 1
    (fun (_ : Bool) (_ : Unit) => True) noise = 1 / 2 := by
  unfold vertexNormPow
  rw [Fintype.expect_bool]
  norm_num [noise]

/-- Applying the mean's rarity factor to correlated noise would give a false inequality. -/
theorem noise_cannot_gain_rarity : ¬ vertexNormPow 4 1 1
    (fun (_ : Bool) (_ : Unit) => True) noise ≤
      (1 / 2 : ℝ) * vertexNormPow 4 1 1 (fun (_ : Bool) (_ : Unit) => True) noise := by
  rw [noise_moment]
  norm_num

/-- An actual compression run overflows immediately, before its single weighted tail. -/
def initialRow : State Unit := ⟨0, 0⟩

/-- The nonzero increment makes the actual first threshold exceed its floor. -/
def increments (_ : ℕ) (_ : Unit) (_ : Fin 2) : ℝ := 2

private theorem first_overflow :
    IsFirstOverflow univ (fun _ => 1) (fun _ => 1) (fun _ => 1) increments initialRow 0 := by
  constructor
  · intro i hi; omega
  · norm_num [stepThreshold, inputRow, iterate, initialRow, increments, threshold,
      kthLargest, entrySize]

/-- The actual true-overflow mean/noise tail is nonzero and shares its rare noise environment. -/
noncomputable def actualTail (σ : Bool) (_x : Unit) : ℝ := by
  classical
  exact ∑ j ∈ range 1,
    if IsFirstOverflow univ (fun _ => 1) (fun _ => 1) (fun _ => 1) increments initialRow j ∧
        heavyCountEvent rankKept univ (fun (_ : Unit) => 1) 1 1 σ then
      ∑ i ∈ Ico j 1, (1 : ℝ) * (kthLargest 1 (univ : Finset Unit)
        (fun _ => |(1 : ℝ)|) + noise σ ()) else 0

open Classical in
private theorem actualTail_eq : actualTail = (fun σ x =>
    if heavyCountEvent rankKept univ (fun (_ : Unit) => 1) 1 1 σ then 1 + noise σ x else 0) := by
  classical
  funext σ x
  unfold actualTail
  simp only [sum_range_one, first_overflow, true_and, Nat.Ico_zero_eq_range, one_mul, max_unit]

theorem actual_mixed_moment :
    vertexNormPow 4 1 1 (fun (_ : Bool) (_ : Unit) => True) actualTail = 8 := by
  classical
  rw [actualTail_eq]
  unfold vertexNormPow
  rw [Fintype.expect_bool]
  norm_num [noise, heavyCountEvent, rankKept]

/-- The direct integrated theorem handles this actual mixed compression tail. -/
theorem actual_mixed_bound :
    vertexNormPow 4 1 1 (fun (_ : Bool) (_ : Unit) => True) actualTail ≤
      ((1 / 2 : ℝ) ^ (4⁻¹ : ℝ) + 1) ^ 4 := by
  classical
  have h := vertexNormPow_trueOverflowTail_le (p := 4) (N := 1) (u := 1) (by decide)
    (by norm_num) (fun (_ : Bool) (_ : Unit) => True) rankKept (fun _ _ => True)
    1 (fun _ _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1 / 2)
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ _ _ => 1)
    (by intros; norm_num) (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    (fun _ _ _ _ => rarity) (fun _ _ => mean_budget)
    (fun _ _ => (univ : Finset Unit)) (fun _ => 1) (fun _ => 1)
    (fun _ _ => increments) (fun _ _ => initialRow) (fun _ => noise)
    (by intro i hi σ x hx; cases σ <;> norm_num [noise])
    (by intro i hi; rw [noise_moment]; norm_num)
  rw [actualTail_eq]
  simp only [sum_range_one, Nat.Ico_zero_eq_range, first_overflow, true_and, one_mul,
    mul_one, filter_true, abs_one] at h
  have hone : kthLargest 1 (univ : Finset Unit) (fun _ => (1 : ℝ)) = 1 := by
    norm_num [kthLargest]
  simpa only [hone, noise, Nat.cast_ofNat] using h

/-- The allowed zero normalization remains well-defined for the same nonzero tail array. -/
example : vertexNormPow 4 0 1 (fun (_ : Bool) (_ : Unit) => True) actualTail = 0 := by
  simp [vertexNormPow]

end CslibFrontierTests.HeavyCountTail
