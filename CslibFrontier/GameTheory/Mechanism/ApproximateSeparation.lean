/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Sharp separation between joint and additive approximate-IC payments

The first coordinate has two valuable forward edges separated by a chain of zero-value edges.
The second coordinate has a valuable edge at every forward step. A joint payment can use the
relative positions in the two chains. An additive payment must satisfy a weighted collection
of incentive inequalities whose internal terms cancel.

For `k ≥ 1` and `c ≥ 0`, set the admitted incentive error to `k * c` and the baseline payment
to zero. The least uniform radius is `k * c / 2` for arbitrary joint payments and
`(2 * k - 1) * c / 2` for additive payments. Both component allocation rules admit exact
incentive-compatible payments. Taking `c = 1` and increasing `k` shows that the ratio can
approach two, so every constant strictly below two fails uniformly.

The matrices below are values of a fixed allocation: the report is the outcome, and the row
indexed by the true type gives that type's value for each outcome. Their diagonal values are
zero. Thus the displayed inequalities are the usual quasi-linear approximate incentive
constraints, and payments range over all functions on the indicated finite domains.

These constructions and their uniform-repair separation proof are original to this development;
no claim of priority over the mechanism-design literature is made.

## Main definitions

* `ApproximateSeparation.firstValue`: the two-reward coordinate.
* `ApproximateSeparation.secondValue`: the repeated-reward coordinate.

## Main results

* `ApproximateSeparation.exists_exact_component_payments`: both components are exactly
  implementable.
* `ApproximateSeparation.exists_joint_payment_iff`: exact optimum among all joint payments.
* `ApproximateSeparation.exists_additive_payment_iff`: exact optimum among all additive payments.
* `ApproximateSeparation.exists_separation_above`: every factor below two is exceeded.
-/

public section

namespace Cslib.GameTheory.Mechanism.ApproximateSeparation

open scoped BigOperators

/-- A chain with a reward `H` at its first and last edge, zero at all intermediate forward
edges and on the diagonal, and `-(k + 1) * H` on every remaining edge. Types and outcomes
are both `Fin (k + 2)`; the allocation returns the reported outcome. -/
@[expose] def firstValue (k : ℕ) (H : ℝ) (t r : Fin (k + 2)) : ℝ :=
  if r.val = t.val + 1 ∧ (t.val = 0 ∨ t.val = k) then H
  else if r.val = t.val ∨ r.val = t.val + 1 then 0
  else -((k : ℝ) + 1) * H

/-- A chain with reward `H` on every forward edge, zero on the diagonal, and
`-(k + 1) * H` on every remaining edge. Types and outcomes are both `Fin (k + 1)`;
the allocation returns the reported outcome. -/
@[expose] def secondValue (k : ℕ) (H : ℝ) (t r : Fin (k + 1)) : ℝ :=
  if r.val = t.val + 1 then H
  else if r.val = t.val then 0
  else -((k : ℝ) + 1) * H

private def highRegion (k : ℕ) (t : Fin (k + 2) × Fin (k + 1)) : Prop :=
  (0 < t.1.val ∧ t.1.val ≤ t.2.val) ∨ (t.1.val = k + 1 ∧ 0 < t.2.val)

private instance (k : ℕ) (t : Fin (k + 2) × Fin (k + 1)) :
    Decidable (highRegion k t) := inferInstanceAs (Decidable
      ((0 < t.1.val ∧ t.1.val ≤ t.2.val) ∨ (t.1.val = k + 1 ∧ 0 < t.2.val)))

private noncomputable def jointPayment (k : ℕ) (H : ℝ)
    (t : Fin (k + 2) × Fin (k + 1)) : ℝ :=
  if highRegion k t then H / 2 else -(H / 2)

private theorem jointPayment_spec (k : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    (∀ t, |jointPayment k H t| ≤ H / 2) ∧
    ∀ t r, firstValue k H t.1 r.1 + secondValue k H t.2 r.2 -
      jointPayment k H r ≤ -jointPayment k H t + H := by
  have hKH : 0 ≤ (k : ℝ) * H := mul_nonneg (Nat.cast_nonneg k) hH
  constructor
  · intro t
    simp only [jointPayment]
    split_ifs <;> simp [abs_of_nonneg (by positivity : 0 ≤ H / 2)]
  · intro t r
    have hti := t.1.isLt
    have htj := t.2.isLt
    have hri := r.1.isLt
    have hrj := r.2.isLt
    by_cases ht : highRegion k t <;> by_cases hr : highRegion k r <;>
      simp only [jointPayment, ht, hr, ite_true, ite_false] <;>
      simp only [highRegion] at ht hr <;>
      simp only [firstValue, secondValue] <;>
      split_ifs <;> first | omega | nlinarith

/-- Every component in the family admits exact incentive-compatible payments. For positive
`k`, the first component's prefix payments are `0, H, …, H, 2H`; at `k = 0` they are
`0, H`. The second component's payments are `j * H`. -/
theorem exists_exact_component_payments (k : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    (∃ p : Fin (k + 2) → ℝ, ∀ t r, firstValue k H t r ≤ p r - p t) ∧
    ∃ p : Fin (k + 1) → ℝ, ∀ t r, secondValue k H t r ≤ p r - p t := by
  constructor
  · by_cases hk : k = 0
    · subst k
      refine ⟨fun i => if i.val = 0 then 0 else H, ?_⟩
      intro t r
      have hti := t.isLt
      have hri := r.isLt
      simp only [firstValue]
      split_ifs <;> first | omega | nlinarith
    · have hkR : (1 : ℝ) ≤ k := by
        exact_mod_cast (by omega : 1 ≤ k)
      have hKH : H ≤ (k : ℝ) * H := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hkR hH
      refine ⟨fun i => if i.val = 0 then 0 else if i.val = k + 1 then 2 * H else H, ?_⟩
      intro t r
      have hti := t.isLt
      have hri := r.isLt
      simp only [firstValue]
      split_ifs <;> first | omega | nlinarith
  · refine ⟨fun i => (i.val : ℝ) * H, ?_⟩
    intro t r
    have ht : (t.val : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ t.isLt
    have htH := mul_le_mul_of_nonneg_right ht hH
    have hrH : 0 ≤ (r.val : ℝ) * H := mul_nonneg (Nat.cast_nonneg r.val) hH
    simp only [secondValue]
    split_ifs with hstep heq
    · have hstepR : (r.val : ℝ) = (t.val : ℝ) + 1 := by exact_mod_cast hstep
      nlinarith
    · have heqR : (r.val : ℝ) = (t.val : ℝ) := by exact_mod_cast heq
      nlinarith
    · nlinarith

/-- The least uniform payment radius for an arbitrary joint payment is exactly `H / 2`.
The competitor may depend on both coordinates in any way. -/
theorem exists_joint_payment_iff (k : ℕ) (hk : 1 ≤ k) {H δ : ℝ} (hH : 0 ≤ H) :
    (∃ q : Fin (k + 2) × Fin (k + 1) → ℝ,
      (∀ t r, firstValue k H t.1 r.1 + secondValue k H t.2 r.2 - q r ≤ -q t + H) ∧
      ∀ t, |q t| ≤ δ) ↔ H / 2 ≤ δ := by
  constructor
  · rintro ⟨q, hic, hb⟩
    let t : Fin (k + 2) × Fin (k + 1) := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let r : Fin (k + 2) × Fin (k + 1) := (⟨1, by omega⟩, ⟨1, by omega⟩)
    have h := hic t r
    have ht := (abs_le.mp (hb t)).1
    have hr := (abs_le.mp (hb r)).2
    have hw : firstValue k H t.1 r.1 + secondValue k H t.2 r.2 = H + H := by
      norm_num [t, r, firstValue, secondValue]
    rw [hw] at h
    linarith
  · intro hδ
    obtain ⟨hb, hic⟩ := jointPayment_spec k hH
    exact ⟨jointPayment k H, hic, fun t => (hb t).trans hδ⟩

private def firstPayment (k : ℕ) (c : ℝ) (i : Fin (k + 2)) : ℝ :=
  if i.val = 0 then 0
  else if i.val = k + 1 then ((k : ℝ) - 1) * c
  else ((k : ℝ) - (i.val : ℝ)) * c

private theorem firstPayment_bounds (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 0 ≤ c)
    (i : Fin (k + 2)) :
    0 ≤ firstPayment k c i ∧ firstPayment k c i ≤ ((k : ℝ) - 1) * c := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htop : 0 ≤ ((k : ℝ) - 1) * c := mul_nonneg (sub_nonneg.mpr hkR) hc
  simp only [firstPayment]
  split_ifs with hzero hlast
  · exact ⟨le_rfl, htop⟩
  · exact ⟨htop, le_rfl⟩
  · have hi : 1 ≤ i.val ∧ i.val ≤ k := by omega
    have hiR : (1 : ℝ) ≤ i.val ∧ (i.val : ℝ) ≤ k := by exact_mod_cast hi
    have hl := mul_nonneg (sub_nonneg.mpr hiR.2) hc
    have hu := mul_le_mul_of_nonneg_right hiR.1 hc
    constructor <;> nlinarith

private theorem firstPayment_step (k : ℕ) (c : ℝ) (i : Fin (k + 1)) :
    firstPayment k c i.succ - firstPayment k c i.castSucc =
      if i.val = 0 ∨ i.val = k then ((k : ℝ) - 1) * c else -c := by
  by_cases hzero : i.val = 0
  · simp [firstPayment, hzero]
  · by_cases hlast : i.val = k
    · have hk0 : k ≠ 0 := by omega
      simp [firstPayment, hlast, hk0]
    · have hisucc : i.val + 1 ≠ k + 1 := by omega
      have hine : i.val ≠ k + 1 := by omega
      simp only [firstPayment, Fin.val_succ, Fin.val_castSucc, Nat.add_one_ne_zero,
        ite_false, hisucc, hzero, hine, hlast, false_or, Nat.cast_add, Nat.cast_one]
      ring

private theorem firstPayment_incentive (k : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (t r : Fin (k + 2)) :
    firstValue k ((k : ℝ) * c) t r ≤ firstPayment k c r - firstPayment k c t + c := by
  by_cases hzero : k = 0
  · subst k
    have hp (i : Fin 2) :
        firstPayment 0 c i = if i.val = 0 then 0 else -c := by
      have hiBound := i.isLt
      by_cases hi : i.val = 0
      · simp [firstPayment, hi]
      · have hi1 : i.val = 1 := by omega
        simp [firstPayment, hi1]
    simp only [firstValue, Nat.cast_zero, zero_mul, mul_zero, ite_self, hp]
    split_ifs <;> nlinarith
  · have hk : 1 ≤ k := by omega
    have ht := firstPayment_bounds k hk hc t
    have hr := firstPayment_bounds k hk hc r
    have hH : 0 ≤ (k : ℝ) * c := mul_nonneg (Nat.cast_nonneg k) hc
    have hKH : 0 ≤ (k : ℝ) * ((k : ℝ) * c) := mul_nonneg (Nat.cast_nonneg k) hH
    by_cases hstep : r.val = t.val + 1
    · let i : Fin (k + 1) := ⟨t.val, by omega⟩
      have hit : i.castSucc = t := Fin.ext rfl
      have hir : i.succ = r := Fin.ext hstep.symm
      have hs := firstPayment_step k c i
      rw [hit, hir] at hs
      have hi : i.val = t.val := rfl
      rw [hi] at hs
      simp only [firstValue, hstep, true_and, or_true, ite_true]
      split_ifs with hend <;> simp only [hend, ite_true, ite_false] at hs <;> nlinarith
    · by_cases heq : r.val = t.val
      · have hrt : r = t := Fin.ext heq
        subst r
        simp [firstValue, hc]
      · simp only [firstValue, hstep, false_and, heq, false_or, ite_false]
        nlinarith

private theorem secondPayment_incentive (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 0 ≤ c)
    (t r : Fin (k + 1)) :
    secondValue k ((k : ℝ) * c) t r ≤
      (r.val : ℝ) * c - (t.val : ℝ) * c + ((k : ℝ) - 1) * c := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : (t.val : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ t.isLt
  have htC := mul_le_mul_of_nonneg_right ht hc
  have hrC : 0 ≤ (r.val : ℝ) * c := mul_nonneg (Nat.cast_nonneg r.val) hc
  have hH : 0 ≤ (k : ℝ) * c := mul_nonneg (Nat.cast_nonneg k) hc
  have hKH : 0 ≤ (k : ℝ) * ((k : ℝ) * c) := mul_nonneg (Nat.cast_nonneg k) hH
  simp only [secondValue]
  split_ifs with hstep heq
  · have hstepR : (r.val : ℝ) = (t.val : ℝ) + 1 := by exact_mod_cast hstep
    nlinarith
  · have heqR : (r.val : ℝ) = (t.val : ℝ) := by exact_mod_cast heq
    nlinarith [mul_nonneg (sub_nonneg.mpr hkR) hc]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hkR) hc]

-- Sum k copies of (0, 0) → (1, 1), then all (i, j) → (i + 1, j + 1)
-- with 1 ≤ i ≤ k and 1 ≤ j < k. Additivity cancels the internal payment terms.
private theorem additive_lower_bound (k : ℕ) (H δ : ℝ)
    (a : Fin (k + 2) → ℝ) (b : Fin (k + 1) → ℝ)
    (hic : ∀ t r : Fin (k + 2) × Fin (k + 1),
      firstValue k H t.1 r.1 + secondValue k H t.2 r.2 - (a r.1 + b r.2) ≤
        -(a t.1 + b t.2) + H)
    (hb : ∀ t : Fin (k + 2) × Fin (k + 1), |a t.1 + b t.2| ≤ δ) :
    (2 * (k : ℝ) - 1) * H ≤ 2 * (k : ℝ) * δ := by
  cases k with
  | zero =>
    have h := hic (0, 0) (0, 0)
    norm_num [firstValue, secondValue] at h ⊢
    linarith
  | succ n =>
    have hedge (i : Fin (n + 2)) (j : Fin (n + 1)) :
        (if i.val = 0 ∨ i.val = n + 1 then H else 0) ≤
          (a i.succ - a i.castSucc) + (b j.succ - b j.castSucc) := by
      have h := hic (i.castSucc, j.castSucc) (i.succ, j.succ)
      simp only [firstValue, secondValue, Fin.val_succ, Fin.val_castSucc,
        true_and, or_true, ite_true] at h
      linarith
    have hsumA :
        (∑ i : Fin (n + 1), (a i.succ.succ - a i.succ.castSucc)) =
          a (Fin.last (n + 2)) - a (0 : Fin (n + 2)).succ := by
      simpa only [sub_self, Finset.sum_const_zero, zero_add,
        Fin.succ_castSucc, Fin.succ_last] using
        Fin.sum_univ_adjacent_differences (fun i : Fin (n + 2) => a i.succ)
          (fun i : Fin (n + 2) => a i.succ)
    have hsumB :
        (∑ j : Fin n, (b j.succ.succ - b j.succ.castSucc)) =
          b (Fin.last (n + 1)) - b (0 : Fin (n + 1)).succ := by
      simpa only [sub_self, Finset.sum_const_zero, zero_add,
        Fin.succ_castSucc, Fin.succ_last] using
        Fin.sum_univ_adjacent_differences (fun j : Fin (n + 1) => b j.succ)
          (fun j : Fin (n + 1) => b j.succ)
    have hreward :
        (∑ i : Fin (n + 1), (if i.val + 1 = 0 ∨ i.val + 1 = n + 1 then H else 0)) =
          H := by
      have hiff (i : Fin (n + 1)) :
          (i.val + 1 = 0 ∨ i.val + 1 = n + 1) ↔ i = Fin.last n := by
        simp only [Fin.ext_iff, Fin.val_last]
        omega
      simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have htail (j : Fin n) :
        H ≤ a (Fin.last (n + 2)) - a (0 : Fin (n + 2)).succ +
          ((n : ℝ) + 1) * (b j.succ.succ - b j.succ.castSucc) := by
      have h := Finset.sum_le_sum (s := Finset.univ)
        (fun (i : Fin (n + 1)) (_ : i ∈ Finset.univ) => hedge i.succ j.succ)
      simp only [Fin.val_succ] at h
      rw [hreward, Finset.sum_add_distrib, hsumA, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      (fun (j : Fin n) (_ : j ∈ Finset.univ) => htail j)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsumB] at hsum
    have hfirst := hedge 0 0
    simp only [Fin.val_zero, true_or, ite_true, Fin.castSucc_zero] at hfirst
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hfirst' := mul_le_mul_of_nonneg_left hfirst hn1
    have hupper₁ := (abs_le.mp
      (hb ((0 : Fin (n + 2)).succ, Fin.last (n + 1)))).2
    have hupper₂ := mul_le_mul_of_nonneg_left
      (abs_le.mp (hb (Fin.last (n + 2), Fin.last (n + 1)))).2 hn
    have hlower := mul_le_mul_of_nonneg_left (abs_le.mp (hb (0, 0))).1 hn1
    dsimp only at hupper₁ hupper₂ hlower
    simp only [Nat.cast_succ]
    nlinarith only [hfirst', hsum, hupper₁, hupper₂, hlower]

/-- With error `k * c`, the least uniform radius among all additive payments is exactly
`(2 * k - 1) * c / 2`. Constants may be distributed between the two component payments
arbitrarily. The lower bound does not assume any particular component error allocation. -/
theorem exists_additive_payment_iff (k : ℕ) (hk : 1 ≤ k) {c δ : ℝ} (hc : 0 ≤ c) :
    (∃ (a : Fin (k + 2) → ℝ) (b : Fin (k + 1) → ℝ),
      (∀ t r : Fin (k + 2) × Fin (k + 1),
        firstValue k ((k : ℝ) * c) t.1 r.1 +
          secondValue k ((k : ℝ) * c) t.2 r.2 - (a r.1 + b r.2) ≤
            -(a t.1 + b t.2) + (k : ℝ) * c) ∧
      ∀ t : Fin (k + 2) × Fin (k + 1), |a t.1 + b t.2| ≤ δ) ↔
        (2 * (k : ℝ) - 1) * c / 2 ≤ δ := by
  constructor
  · rintro ⟨a, b, hic, hb⟩
    have h := additive_lower_bound k ((k : ℝ) * c) δ a b hic hb
    have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h' : (2 * (k : ℝ) - 1) * c ≤ 2 * δ := by
      apply (mul_le_mul_iff_right₀ hkR).mp
      convert h using 1 <;> ring
    linarith
  · intro hδ
    let D := (2 * (k : ℝ) - 1) * c / 2
    refine ⟨firstPayment k c, fun j => (j.val : ℝ) * c - D, ?_, ?_⟩
    · intro t r
      have h₁ := firstPayment_incentive k hc t.1 r.1
      have h₂ := secondPayment_incentive k hk hc t.2 r.2
      dsimp only
      linarith
    · intro t
      have ha := firstPayment_bounds k hk hc t.1
      have hj : (t.2.val : ℝ) ≤ k := by
        exact_mod_cast Nat.le_of_lt_succ t.2.isLt
      have hb0 : 0 ≤ (t.2.val : ℝ) * c := mul_nonneg (Nat.cast_nonneg _) hc
      have hb1 := mul_le_mul_of_nonneg_right hj hc
      apply (abs_le.mpr ?_).trans hδ
      dsimp only [D]
      constructor <;> nlinarith

/-- No constant below two bounds the additive-payment repair radius by the joint-payment
radius uniformly, even for finite type spaces and exactly implementable component allocations.
The witnesses use `c = 1`, positive error `k`, and `k ≥ 2`. -/
theorem exists_separation_above {C : ℝ} (hC : C < 2) :
    ∃ k : ℕ, 2 ≤ k ∧
      (∃ q : Fin (k + 2) × Fin (k + 1) → ℝ,
        (∀ t r, firstValue k (k : ℝ) t.1 r.1 +
          secondValue k (k : ℝ) t.2 r.2 - q r ≤ -q t + (k : ℝ)) ∧
        ∀ t, |q t| ≤ (k : ℝ) / 2) ∧
      ∀ (a : Fin (k + 2) → ℝ) (b : Fin (k + 1) → ℝ) (δ : ℝ),
        (∀ t r : Fin (k + 2) × Fin (k + 1),
          firstValue k (k : ℝ) t.1 r.1 + secondValue k (k : ℝ) t.2 r.2 -
            (a r.1 + b r.2) ≤ -(a t.1 + b t.2) + (k : ℝ)) →
        (∀ t : Fin (k + 2) × Fin (k + 1), |a t.1 + b t.2| ≤ δ) →
        C * ((k : ℝ) / 2) < δ := by
  have hpos : 0 < 2 - C := sub_pos.mpr hC
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 - C))
  have hn' : 1 < (n : ℝ) * (2 - C) := (div_lt_iff₀ hpos).mp hn
  let k := n + 2
  have hk : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hgap : C * ((k : ℝ) / 2) < (2 * (k : ℝ) - 1) / 2 := by
    dsimp only [k]
    push_cast
    nlinarith
  refine ⟨k, hk, (exists_joint_payment_iff k hk1 (Nat.cast_nonneg k)).2 le_rfl, ?_⟩
  intro a b δ hic hb
  have hδ : (2 * (k : ℝ) - 1) / 2 ≤ δ := by
    have h := (exists_additive_payment_iff k hk1 (c := 1) (δ := δ) zero_le_one).1
    apply (by simpa only [mul_one] using h)
    exact ⟨a, b, by simpa only [mul_one] using hic, hb⟩
  exact hgap.trans_le hδ

end Cslib.GameTheory.Mechanism.ApproximateSeparation
