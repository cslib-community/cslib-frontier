/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.FairDivision.Indivisible.MaximinShare
public import Mathlib.Data.Nat.Log
import CslibFrontier.GameTheory.FairDivision.Indivisible.MMSPopulation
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

private theorem not_either_budget (n : ℕ) (hn : 65536 ≤ n)
    (h : GoodsExistenceBudget n (n + 640 * Nat.log 2 n) ∨
      ChoresExistenceBudget n (n + 640 * Nat.log 2 n)) : False := by
  let k := populationLength n
  let d := populationDummies n
  obtain ⟨S, hp, hM, hg, hc, _, hitems⟩ := population_hardness n hn
  let goods := fun i : HighGood k d => goodsValue k d (S i)
  let chores := fun i : HighGood k d => choreCost k d (S i)
  let target : ℤ := 204 * (k : ℤ) ^ 3
  have hn' := card_population n hn
  have hmargin := mul_pos (gap_pos n hn) (target_pos n)
  have of_positive (f : HighGood k d → Good k d → ℤ) (hf : ∀ i g, 0 < f i g) :
      ∀ i g, (0 : ℝ) ≤ (f i g : ℝ) := fun i g => by exact_mod_cast (hf i g).le
  rcases h with h | h
  · obtain ⟨a, ha⟩ := h (Good k d) (HighGood k d) hn' hitems
      (fun i g => (goods i g : ℝ)) (of_positive goods (fun i g => (hp i g).1))
    obtain ⟨i, hi⟩ := hg a
    obtain ⟨p, hpart⟩ := ((hM i target).1).mpr le_rfl
    refine not_mms_of_partition (goods i) a p i target
      (· ≤ ·) (· ≤ ·) (by intro x y hxy; exact_mod_cast hxy) le_trans hpart ?_ (ha i p)
    intro hcap
    have hc' : (204 * (k : ℝ) ^ 3) ≤ ((bundleValue (goods i) a i : ℤ) : ℝ) := by
      exact_mod_cast hcap
    change ((bundleValue (goods i) a i : ℤ) : ℝ) < _ at hi
    nlinarith
  · obtain ⟨a, ha⟩ := h (Good k d) (HighGood k d) hn' hitems
      (fun i g => (chores i g : ℝ)) (of_positive chores (fun i g => (hp i g).2))
    obtain ⟨i, hi⟩ := hc a
    obtain ⟨p, hpart⟩ := ((hM i target).2).mpr le_rfl
    refine not_mms_of_partition (chores i) a p i target
      (· ≥ ·) (· ≥ ·) (by intro x y hxy; exact_mod_cast hxy) ge_trans hpart ?_ (ha i p)
    intro hcap
    have hc' : ((bundleValue (chores i) a i : ℤ) : ℝ) ≤ 204 * (k : ℝ) ^ 3 := by
      exact_mod_cast hcap
    change _ < ((bundleValue (chores i) a i : ℤ) : ℝ) at hi
    nlinarith

/-- At the explicit logarithmic item budget, some finite real additive goods instance has no
exact MMS allocation for every n ≥ 65536. -/
theorem not_goodsExistenceBudget (n : ℕ) (hn : 65536 ≤ n) :
    ¬ GoodsExistenceBudget n (n + 640 * Nat.log 2 n) :=
  fun h => not_either_budget n hn (.inl h)

/-- The same quantified item-budget obstruction for chores. -/
theorem not_choresExistenceBudget (n : ℕ) (hn : 65536 ≤ n) :
    ¬ ChoresExistenceBudget n (n + 640 * Nat.log 2 n) :=
  fun h => not_either_budget n hn (.inr h)

end Cslib.GameTheory.FairDivision.Indivisible
