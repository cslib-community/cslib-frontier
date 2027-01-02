/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.ListUpdate.Uniform.Basic
import CslibFrontier.DataStructure.ListUpdate.Uniform.Preference
import CslibFrontier.DataStructure.ListUpdate.Uniform.TwoMarkerTable
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A rule with two markers for list update with uniform swap cost, with ratio `3.2297`

Every item has two markers in the list and one bit. At a request to `z` there are three actions
(`acts`). If the bit is `false`, `z` stays or goes to one of its markers; if it is `true`, `z` goes
to its first marker (two variants) or its second. The rule takes the action with the smallest sum of
cost and new potential. The table of `CslibFrontier.DataStructure.ListUpdate.Uniform.TwoMarkerTable`
shows for every pair that a fixed weighted mean of the three actions stays within the bound, so the
best action does as well.

## Main definitions

* `Uniform.twoMarker`: the rule as an `Online.DetStrategy`.

## Main results

* `twoMarker_cost_add_le`: the bound against every offline schedule, from any two initial lists.
* `twoMarker_cost_le`: ratio `3.2297` from a common initial list, with no additive constant.

## References

* [M. Basiak et al., *A 3.3904-Competitive Online Algorithm for List Update with Uniform
  Costs*][BasiakEtAl2025]
-/

public section

namespace Cslib.DataStructure.ListUpdate.Uniform

open Finset Cslib.DataStructure.Online

variable {α : Type}

/-- State of the rule: `k x 0` is the key of the item `x`, `k x 1` and `k x 2` are the keys of its
markers; a smaller key is further in front. `pf` is the preference between two items. -/
private structure Data2 (α : Type) where
  /-- Keys of the item and its two markers. -/
  k : α → Fin 3 → ℤ
  /-- The bit of an item. -/
  bit : α → Bool
  /-- Preference between two items. -/
  pf : α → α → ℤ

/-- The state of the pair `x`, `y`. -/
private def ps (d : Data2 α) (x y : α) : PS :=
  ⟨fun i j => decide (d.k x i < d.k y j), d.pf x y, d.bit x, d.bit y⟩

/-- The invariant of the rule. -/
private structure Good2 (d : Data2 α) : Prop where
  /-- The preferences are well formed. -/
  pf : PfGood d.pf
  /-- Objects of different items have different keys. -/
  dis : ∀ x y, x ≠ y → ∀ i j, d.k x i ≠ d.k y j
  /-- Every pair is in a state of the table. -/
  ok : ∀ x y, x ≠ y → ps d x y ∈ states

private theorem Good2.inj {d : Data2 α} (h : Good2 d) : Function.Injective fun x => d.k x 0 := by
  intro x y hxy
  by_contra hne
  exact h.dis x y hne 0 0 hxy

private theorem ps_flip {d : Data2 α} (hp : PfGood d.pf)
    (hd : ∀ x y, x ≠ y → ∀ i j, d.k x i ≠ d.k y j) {x y : α} (hxy : x ≠ y) :
    ps d y x = (ps d x y).flip := by
  refine PS.ext' (hp.anti x y) rfl rfl fun i j => ?_
  have h1 := hd x y hxy j i
  simp only [ps, PS.flip]
  rw [← decide_not, decide_eq_decide]
  omega

/-- A key in front of all objects. -/
private def front2 [Fintype α] (d : Data2 α) : ℤ := -(1 + ∑ y, ∑ i, |d.k y i|)

private theorem front2_lt [Fintype α] (d : Data2 α) (x : α) (i : Fin 3) : front2 d < d.k x i := by
  have h1 : |d.k x i| ≤ ∑ i, |d.k x i| :=
    Finset.single_le_sum (f := fun i => |d.k x i|) (fun i _ => abs_nonneg _) (mem_univ i)
  have h2 : ∑ i, |d.k x i| ≤ ∑ y, ∑ i, |d.k y i| :=
    Finset.single_le_sum (f := fun y => ∑ i, |d.k y i|)
      (fun y _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (mem_univ x)
  have h3 := neg_abs_le (d.k x i)
  unfold front2
  linarith

/-- The new keys of the requested item `z` under the action `a`. -/
private def newKey [Fintype α] (d : Data2 α) (z : α) (a : Act) (i : Fin 3) : ℤ :=
  (a.src i).elim (front2 d) (d.k z)

/-- One request to `z`, handled by the action `a`. -/
private def step2 [Fintype α] [DecidableEq α] (d : Data2 α) (z : α) (a : Act) : Data2 α where
  k := Function.update d.k z (newKey d z a)
  bit := Function.update d.bit z a.b
  pf := pfNext d.pf z

private theorem newKey_ne [Fintype α] {d : Data2 α}
    (hd : ∀ x y, x ≠ y → ∀ i j, d.k x i ≠ d.k y j) {z y : α}
    (hy : y ≠ z) (a : Act) (i j : Fin 3) : newKey d z a i ≠ d.k y j := by
  unfold newKey
  cases a.src i with
  | none => exact (front2_lt d y j).ne
  | some l => exact hd z y hy.symm l j

private theorem ps_step [Fintype α] [DecidableEq α] (d : Data2 α) {z y : α} (hy : y ≠ z) (a : Act) :
    ps (step2 d z a) z y = (ps d z y).next a := by
  refine PS.ext' ?_ ?_ ?_ fun i j => ?_
  · simp [ps, step2, PS.next, pfNext, hy]
  · simp [ps, step2, PS.next]
  · simp [ps, step2, PS.next, hy]
  · simp only [ps, step2, PS.next, Function.update_self, Function.update_of_ne hy, newKey]
    cases a.src i with
    | none => exact decide_eq_true (front2_lt d y j)
    | some l => rfl

private theorem dis_step [Fintype α] [DecidableEq α] {d : Data2 α}
    (hd : ∀ x y, x ≠ y → ∀ i j, d.k x i ≠ d.k y j) (z : α) (a : Act) :
    ∀ x y, x ≠ y → ∀ i j, (step2 d z a).k x i ≠ (step2 d z a).k y j := by
  intro x y hxy i j
  by_cases hx : x = z
  · subst hx
    simp only [step2, Function.update_self, Function.update_of_ne hxy.symm]
    exact newKey_ne hd hxy.symm a i j
  · by_cases hy : y = z
    · subst hy
      simp only [step2, Function.update_self, Function.update_of_ne hx]
      exact (newKey_ne hd hx a j i).symm
    · simp only [step2, Function.update_of_ne hx, Function.update_of_ne hy]
      exact hd x y hxy i j

private theorem Good2.step [Fintype α] [DecidableEq α] {d : Data2 α}
    (h : Good2 d) (z : α) (c : Fin 3) :
    Good2 (step2 d z (acts (d.bit z) c)) := by
  have hp : PfGood (step2 d z (acts (d.bit z) c)).pf := h.pf.next z
  have hd := dis_step h.dis z (acts (d.bit z) c)
  have key : ∀ y, y ≠ z → ps (step2 d z (acts (d.bit z) c)) z y ∈ states := by
    intro y hy
    rw [ps_step d hy]
    exact next_ok _ (h.ok z y hy.symm) c
  refine ⟨hp, hd, fun x y hxy => ?_⟩
  by_cases hx : x = z
  · subst hx; exact key y hxy.symm
  · by_cases hy : y = z
    · subst hy
      rw [ps_flip hp hd (Ne.symm hx)]
      exact (flip_ok _ (key x hx)).1
    · have e : ps (step2 d z (acts (d.bit z) c)) x y = ps d x y := by
        simp [ps, step2, pfNext, hx, hy]
      rw [e]; exact h.ok x y hxy

/-- The potential; every pair is counted in both orders. -/
private noncomputable def Phi2 [Fintype α] [DecidableEq α] (d : Data2 α) : ℝ :=
  ∑ x, ∑ y, if x = y then 0 else ((ps d x y).pot : ℝ) / 20000

private theorem Phi2_nonneg [Fintype α] [DecidableEq α] (d : Data2 α) : 0 ≤ Phi2 d :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- The list of the items in a state of the rule. -/
private noncomputable def Data2.list [Fintype α] (d : Data2 α) : List α := byKey fun x => d.k x 0

/-- Access cost and swaps of one pair. -/
private theorem cost_eq [Fintype α] (d : Data2 α)
    (hd : ∀ x y, x ≠ y → ∀ i j, d.k x i ≠ d.k y j) {z y : α} (hy : y ≠ z) (a : Act) :
    (((ps d z y).cost a : ℕ) : ℝ) = (if d.k y 0 < d.k z 0 then 1 else 0)
      + ((if d.k z 0 < d.k y 0 ∧ d.k y 0 < newKey d z a 0 then 1 else 0)
        + (if d.k y 0 < d.k z 0 ∧ newKey d z a 0 < d.k y 0 then 1 else 0)) := by
  classical
  have h1 := hd z y hy.symm 0 0
  have h2 := newKey_ne hd hy a 0 0
  have h3 : ((ps d z y).next a).m 0 0 = decide (newKey d z a 0 < d.k y 0) := by
    rw [← ps_step d hy a]
    simp only [ps, step2, Function.update_self, Function.update_of_ne hy]
  have h4 : (ps d z y).m 0 0 = decide (d.k z 0 < d.k y 0) := rfl
  rw [PS.cost, h3, h4]
  rcases lt_or_gt_of_ne h1 with h5 | h5 <;> rcases lt_or_gt_of_ne h2 with h6 | h6 <;>
    first
    | (simp [h5, h6, not_lt_of_gt h5, not_lt_of_gt h6]; done)
    | (simp [h5, h6, not_lt_of_gt h5, not_lt_of_gt h6]; norm_num)

/-- Cost of a step plus change of the potential, as a sum over the other items. -/
private theorem step2_eq [Fintype α] [DecidableEq α] {d : Data2 α} (h : Good2 d) (z : α) (a : Act)
    (hG : Good2 (step2 d z a)) :
    ((d.list.idxOf z : ℕ) : ℝ) + inversions d.list (step2 d z a).list
      + (Phi2 (step2 d z a) - Phi2 d)
      - 3.2297 * inc d.pf z = ∑ y, if y = z then 0 else (ps d z y).val a := by
  have hzz : d.pf z z = 0 := by have := h.pf.anti z z; omega
  have h1 := sum_cross (fun x y => if d.k x 0 < d.k y 0 ∧ (step2 d z a).k y 0 < (step2 d z a).k x 0
      then (1 : ℝ) else 0) z
    (by
      intro x y hx hy
      have : ¬ (d.k x 0 < d.k y 0 ∧ d.k y 0 < d.k x 0) := by omega
      simp only [step2, Function.update_of_ne hx, Function.update_of_ne hy, this, ↓reduceIte])
    (by simp)
  have h2 := sum_cross (fun x y =>
      (if x = y then 0 else ((ps (step2 d z a) x y).pot : ℝ) / 20000)
        - (if x = y then 0 else ((ps d x y).pot : ℝ) / 20000)) z
    (by
      intro x y hx hy
      have e : ps (step2 d z a) x y = ps d x y := by simp [ps, step2, pfNext, hx, hy]
      rw [e, sub_self]) (by simp)
  simp only [Finset.sum_sub_distrib] at h2
  unfold Data2.list
  rw [idxOf_eq_sum (isArrangement_byKey _), inversions_eq_sum]
  simp only [idxOf_byKey_lt h.inj, idxOf_byKey_lt hG.inj]
  unfold Phi2 inc
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y = z
  · subst hy; simp [hzz]
  · have e1 : (ps d y z).pot = (ps d z y).pot := by
      rw [ps_flip h.pf h.dis (Ne.symm hy)]; exact (flip_ok _ (h.ok z y (Ne.symm hy))).2
    have e2 : (ps (step2 d z a) y z).pot = ((ps d z y).next a).pot := by
      rw [ps_flip hG.pf hG.dis (Ne.symm hy), (flip_ok _ (hG.ok z y (Ne.symm hy))).2, ps_step d hy]
    have e3 : (d.pf y z = 1) = (d.pf z y = -1) := by
      have := h.pf.anti z y
      apply propext; omega
    have e4 : (ps d z y).a = d.pf z y := rfl
    rw [PS.val, cost_eq d h.dis hy a, e1, e2, ps_step d hy, e4]
    simp only [hy, Ne.symm hy, ite_false, e3, step2, Function.update_self, Function.update_of_ne hy]
    ring

/-- What the rule compares: swaps plus new potentials, up to terms that are the same for the
three actions. -/
private noncomputable def value [Fintype α] [DecidableEq α] (d : Data2 α) (z : α) (c : Fin 3) : ℝ :=
  ∑ y, if y = z then 0 else (ps d z y).val (acts (d.bit z) c)

/-- The rule takes an action of least value. -/
private noncomputable def choice [Fintype α] [DecidableEq α] (d : Data2 α) (z : α) : Fin 3 :=
  (Finite.exists_min (value d z)).choose

private theorem value_choice [Fintype α] [DecidableEq α] {d : Data2 α} (h : Good2 d) (z : α) :
    value d z (choice d z) ≤ 0 := by
  have hmin := (Finite.exists_min (value d z)).choose_spec
  change ∀ c, value d z (choice d z) ≤ value d z c at hmin
  have hw := weights (d.bit z)
  have hsum : ((acts (d.bit z) 0).w : ℝ) * value d z 0 + (acts (d.bit z) 1).w * value d z 1
      + (acts (d.bit z) 2).w * value d z 2 ≤ 0 := by
    unfold value
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun y _ => ?_
    by_cases hy : y = z
    · simp [hy]
    · simp only [hy, ite_false]
      exact mean_le (h.ok z y (Ne.symm hy))
  have hw' : ((acts (d.bit z) 0).w : ℝ) + (acts (d.bit z) 1).w + (acts (d.bit z) 2).w = 10000 := by
    exact_mod_cast hw
  have g : ∀ c, ((acts (d.bit z) c).w : ℝ) * value d z (choice d z)
      ≤ (acts (d.bit z) c).w * value d z c := fun c =>
    mul_le_mul_of_nonneg_left (hmin c) (Nat.cast_nonneg _)
  have h0 := g 0
  have h1 := g 1
  have h2 := g 2
  have h3 : (10000 : ℝ) * value d z (choice d z) ≤ 0 := by
    rw [← hw', add_mul, add_mul]; linarith
  linarith

/-- The step inequality for the rule. -/
private theorem step2_le [Fintype α] [DecidableEq α] {d : Data2 α} (h : Good2 d) (z : α) :
    ((d.list.idxOf z : ℕ) : ℝ)
      + inversions d.list (step2 d z (acts (d.bit z) (choice d z))).list
      + Phi2 (step2 d z (acts (d.bit z) (choice d z))) ≤ Phi2 d + 3.2297 * inc d.pf z := by
  have h₁ := step2_eq h z _ (h.step z (choice d z))
  have h₂ := value_choice h z
  unfold value at h₂
  rw [← h₁] at h₂
  linarith

/-! ### The strategy -/

/-- The start: both markers of an item at the place of the item, every bit `true`. -/
private def startData2 [DecidableEq α] (l : List α) : Data2 α where
  k x _ := ((l.idxOf x : ℕ) : ℤ)
  bit _ := true
  pf := startPf l

private theorem start_ps [DecidableEq α] {l : List α} (hl : IsArrangement l) {x y : α} (h : x ≠ y) :
    ps (startData2 l) x y = PS.start ∨ ps (startData2 l) x y = PS.start.flip := by
  have hne : l.idxOf x ≠ l.idxOf y := fun e => h (hl.idxOf_inj.1 e)
  rcases lt_or_gt_of_ne hne with h₁ | h₁
  · left
    refine PS.ext' ?_ rfl rfl fun i j => ?_
    · simp [ps, startData2, startPf, PS.start, h, h₁]
    · change decide (((l.idxOf x : ℕ) : ℤ) < ((l.idxOf y : ℕ) : ℤ)) = true
      exact decide_eq_true (by omega)
  · right
    refine PS.ext' ?_ rfl rfl fun i j => ?_
    · simp [ps, startData2, startPf, PS.start, PS.flip, h, not_lt_of_gt h₁]
    · change decide (((l.idxOf x : ℕ) : ℤ) < ((l.idxOf y : ℕ) : ℤ)) = false
      exact decide_eq_false (by omega)

private theorem startData2_good [DecidableEq α] {l : List α} (hl : IsArrangement l) :
    Good2 (startData2 l) := by
  refine ⟨startPf_good hl, fun x y h _ _ e => h (hl.idxOf_inj.1 ?_), fun x y h => ?_⟩
  · simpa [startData2] using e
  · rcases start_ps hl h with e | e <;> rw [e]
    · exact start_mem.1
    · exact start_mem.2.1

private theorem Phi2_startData2 [Fintype α] [DecidableEq α] {l : List α} (hl : IsArrangement l) :
    Phi2 (startData2 l) = 0 := by
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases h : x = y
  · simp [h]
  · simp only [h, ↓reduceIte]
    rcases start_ps hl h with e | e <;> rw [e]
    · simp [start_mem.2.2.1]
    · simp [start_mem.2.2.2]

/-- The rule with two markers and one bit per item as a deterministic online strategy. -/
noncomputable def twoMarker (α : Type) [Fintype α] [DecidableEq α] :
    DetStrategy (uniformProblem α) where
  Mem := Data2 α
  ValidMem := Good2
  project := Data2.list
  init := startData2
  step d z := step2 d z (acts (d.bit z) (choice d z))
  valid_init hs := ⟨startData2_good hs, byKey_eq hs (startData2_good hs).inj fun x y => by
    simp only [startData2]; omega⟩
  valid_step z hd := ⟨hd.step z _, isArrangement_byKey _, isArrangement_byKey _⟩

/-- The rule against every offline schedule, where the two lists may start differently. The term
with `reqs.length` says that the ratio also holds when a request costs the number of items in front
of the requested one. -/
theorem twoMarker_cost_add_le [Fintype α] [DecidableEq α] {m₀ s₀ : List α}
    (hm₀ : IsArrangement m₀) {reqs : List α} {states : List (List α)}
    (hv : (uniformProblem α).ValidSchedule s₀ reqs states) :
    ((twoMarker α).cost m₀ reqs : ℝ) + 2.2297 * reqs.length
      ≤ 3.2297 * ((uniformProblem α).scheduleCost s₀ reqs states + inversions m₀ s₀) := by
  rw [DetStrategy.cost_eq_costFrom (twoMarker α) hm₀]
  have h₁ := costFrom_add_le (twoMarker α) (c := 3.2297) (by norm_num)
    (Φ := fun d : Data2 α => Phi2 d) (pf := fun d : Data2 α => d.pf)
    (fun d _ => Phi2_nonneg d) (fun _ hd => hd.pf) (fun _ _ => rfl)
    (fun _ z hd => step2_le hd z) hv (startData2_good hm₀)
  have h₂ := lag_move hm₀ s₀ (startPf m₀)
  rw [lag_startPf, zero_add] at h₂
  change _ ≤ Phi2 (startData2 m₀) + 3.2297 * (_ + lag s₀ (startPf m₀)) at h₁
  rw [Phi2_startData2 hm₀] at h₁
  change ((twoMarker α).costFrom (startData2 m₀) reqs : ℝ) + _ ≤ _
  linarith

/-- **Main theorem.** From a common initial list the rule pays at most `3.2297` times the cost of
every offline schedule, for every request sequence, with no additive constant. -/
theorem twoMarker_cost_le [Fintype α] [DecidableEq α] {s₀ : List α} (hs₀ : IsArrangement s₀)
    {reqs : List α} {states : List (List α)}
    (hv : (uniformProblem α).ValidSchedule s₀ reqs states) :
    ((twoMarker α).cost s₀ reqs : ℝ)
      ≤ 3.2297 * (uniformProblem α).scheduleCost s₀ reqs states := by
  have h₁ := twoMarker_cost_add_le hs₀ hv
  have h₂ : (0 : ℝ) ≤ reqs.length := Nat.cast_nonneg _
  rw [inversions_self, Nat.cast_zero, add_zero] at h₁
  linarith

end Cslib.DataStructure.ListUpdate.Uniform
