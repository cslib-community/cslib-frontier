/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.FairDivision.Indivisible.MaximinShare
public import CslibFrontier.GameTheory.FairDivision.Indivisible.MMSPopulation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Exact MMS existence and the logarithmic item threshold

Complete allocations are functions assigning every item to an agent. The
partition-comparison definitions below express exact goods and chores MMS
without choosing an ordering or an extremum representation for the benchmark:
for goods, every competing partition has a bundle worth at most the assigned
bundle; for chores, every competing partition has a bundle costing at least it.
For finite nonempty agent sets these are precisely the max-min and min-max
benchmarks in [EzraGarbuz2027], Section 1.1 (PDF pp. 3–5).

`not_goodsExistenceBudget` and `not_choresExistenceBudget` prove the negative
logarithmic threshold direction for all n ≥ 65536. Positive integer
counterexamples suffice to refute the guarantee over real additive instances.

## Main results

- `not_goodsExistenceBudget`: no universal exact goods MMS guarantee at the
  explicit logarithmic item budget, for every sufficiently large n.
- `not_choresExistenceBudget`: the corresponding exact chores obstruction.
-/

public section

open scoped BigOperators

namespace Cslib.GameTheory.FairDivision.Indivisible

open MMSAsymptotic

private theorem gap_pos (n : ℕ) (hn : 65536 ≤ n) : 0 < populationGap n := by
  have hr : 16 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hn)
  have hr' : (0 : ℝ) < Nat.log 2 n := by exact_mod_cast (show 0 < Nat.log 2 n by omega)
  dsimp only [populationGap]
  positivity

private theorem target_pos (n : ℕ) : 0 < 204 * (populationLength n : ℝ) ^ 3 := by
  have hk : 0 < populationLength n := by dsimp [populationLength]; omega
  positivity

private theorem not_mms_of_partition {Item Agent : Type*} [Fintype Item] [DecidableEq Agent]
    (f : Item → ℤ) (a p : Item → Agent) (i : Agent) (target : ℤ)
    (r : ℤ → ℤ → Prop) (compare : ℝ → ℝ → Prop)
    (of_cast : ∀ x y : ℤ, compare (x : ℝ) (y : ℝ) → r x y)
    (trans : ∀ {x y z}, r x y → r y z → r x z)
    (hpart : ∀ j, r target (bundleValue f p j)) (hbad : ¬ r target (bundleValue f a i)) :
    ¬ ∃ j, compare (bundleValue (fun g => (f g : ℝ)) p j)
      (bundleValue (fun g => (f g : ℝ)) a i) := by
  rintro ⟨j, hj⟩
  simp only [bundleValue, ← Int.cast_sum] at hj
  exact hbad (trans (hpart j) (of_cast _ _ hj))

/-- For every sufficiently large n, no universal exact-MMS goods guarantee can
cover n+640 floor(log₂ n) items. This ranges over all finite real additive instances. -/
theorem not_goodsExistenceBudget (n : ℕ) (hn : 65536 ≤ n) :
    ¬ GoodsExistenceBudget n (n + 640 * Nat.log 2 n) := by
  intro h
  obtain ⟨S, hp, hM, hg, _, _, hitems⟩ := population_hardness n hn
  let k := populationLength n
  let d := populationDummies n
  obtain ⟨a, ha⟩ := h (Good k d) (HighGood k d) (card_population n hn) hitems
    (fun i g => (goodsValue k d (S i) g : ℝ)) (by intro i g; exact_mod_cast (hp i g).1.le)
  obtain ⟨i, hi⟩ := hg a
  obtain ⟨p, hpart⟩ := ((hM i (204 * (k : ℤ) ^ 3)).1).mpr le_rfl
  apply not_mms_of_partition (goodsValue k d (S i)) a p i (204 * (k : ℤ) ^ 3)
    (· ≤ ·) (· ≤ ·) (by intro x y hxy; exact_mod_cast hxy) (fun h₁ h₂ => le_trans h₁ h₂) hpart
    ?_ (ha i p)
  change ¬ (204 * (k : ℤ) ^ 3 ≤ ∑ g ∈ assignmentFiber a i, goodsValue k d (S i) g)
  intro hcap
  have hc : (204 * (k : ℝ) ^ 3 ≤
      ((∑ g ∈ assignmentFiber a i, goodsValue k d (S i) g : ℤ) : ℝ)) := by exact_mod_cast hcap
  nlinarith [mul_pos (gap_pos n hn) (target_pos n)]

/-- The same quantified item-budget obstruction for chores. -/
theorem not_choresExistenceBudget (n : ℕ) (hn : 65536 ≤ n) :
    ¬ ChoresExistenceBudget n (n + 640 * Nat.log 2 n) := by
  intro h
  obtain ⟨S, hp, hM, _, hc, _, hitems⟩ := population_hardness n hn
  let k := populationLength n
  let d := populationDummies n
  obtain ⟨a, ha⟩ := h (Good k d) (HighGood k d) (card_population n hn) hitems
    (fun i g => (choreCost k d (S i) g : ℝ)) (by intro i g; exact_mod_cast (hp i g).2.le)
  obtain ⟨i, hi⟩ := hc a
  obtain ⟨p, hpart⟩ := ((hM i (204 * (k : ℤ) ^ 3)).2).mpr le_rfl
  apply not_mms_of_partition (choreCost k d (S i)) a p i (204 * (k : ℤ) ^ 3)
    (· ≥ ·) (· ≥ ·) (by intro x y hxy; exact_mod_cast hxy) (fun h₁ h₂ => ge_trans h₁ h₂) hpart
    ?_ (ha i p)
  change ¬ (204 * (k : ℤ) ^ 3 ≥ ∑ g ∈ assignmentFiber a i, choreCost k d (S i) g)
  intro hcap
  have hc : (204 * (k : ℝ) ^ 3 ≥
      ((∑ g ∈ assignmentFiber a i, choreCost k d (S i) g : ℤ) : ℝ)) := by exact_mod_cast hcap
  nlinarith [mul_pos (gap_pos n hn) (target_pos n)]

end Cslib.GameTheory.FairDivision.Indivisible
