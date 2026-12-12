/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Lines
public import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.SlackRange
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.ClampedRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The tables of the estimator from clamped rows

The states of the compression of a row can be clamped after every group to a power of two whose
exponent is linear in the slack of the group. The tables of the estimator do not change.

## Main definitions

* `clampRange`: the range after a group.
* `clampedState`, `clampedTable`: the clamped compressed row of a source and its table.

## Main results

* `rowTable_eq_clampedTable`: the tables agree.
* `abs_taskRowIncrement_le_clampRange`: each task increment fits in the clamping range.
* `taskTable_eq_taskClamped_of_le`: the task tables agree with their clamped tables at every
  sufficiently large clamping exponent.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression
  NormalizedMoments Cslib.RotationMap Matrix.FourthRootHierarchyParams.NormalizedRow
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime]

/-! ### The scales of the lines -/

theorem gridMass_div_le {a k : ℕ} (h : a ≤ k) :
    gridMass P a / gridMass P k ≤ 16 * ((2 : ℝ) ^ (k - a)) ^ 4 := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hk := side_pos P k (Fact.out : P.Prime).pos
  have hk' : (0 : ℝ) < side P k := by exact_mod_cast hk
  have hside : (side P a : ℝ) ≤ 2 * 2 ^ (k - a) * side P k := by
    have h₁ : side P a ≤ 2 ^ (k - a) * side P k := by
      refine (ceilDiv_le_iff_le_mul (by positivity)).2 ?_
      have h₂ : P ≤ 2 ^ k * side P k := by
        have := le_smul_ceilDiv (by positivity : 0 < 2 ^ k) (b := P)
        simpa [smul_eq_mul, side] using this
      refine h₂.trans_eq ?_
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
    have h₁' : (side P a : ℝ) ≤ 2 ^ (k - a) * side P k := by exact_mod_cast h₁
    have : (0 : ℝ) ≤ 2 ^ (k - a) * side P k := by positivity
    linarith
  rw [gridMass, gridMass, ← div_pow, div_div_div_cancel_right₀ hP.ne']
  have : (side P a : ℝ) / side P k ≤ 2 * 2 ^ (k - a) := (div_le_iff₀ hk').2 hside
  calc ((side P a : ℝ) / side P k) ^ 4 ≤ (2 * 2 ^ (k - a)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) this 4
    _ = _ := by ring

/-- The scale of a line is bounded by its offset, for all exponents. -/
theorem lineScale_le_pow (a k : ℕ) :
    lineScale P a k ≤ 16 * (2 : ℝ) ^ (lineOffset a k).natAbs := by
  rcases le_total k a with h | h
  · have hd := (gridMass_pos (P := P) a).ne'
    have hoff : (lineOffset a k).natAbs = 4 * (a - k) := by unfold lineOffset; omega
    rw [lineScale, max_eq_left h, div_self hd, mul_one, hoff, pow_mul]
    have hr : rate k / rate a = ((2 : ℝ) ^ 4) ^ (a - k) := by
      rw [rate_div_eq, show (lineOffset a k : ℤ) = ((4 * (a - k) : ℕ) : ℤ) by
        unfold lineOffset; omega]
      rw [show ((((4 * (a - k) : ℕ) : ℤ)) : ℝ) = ((4 * (a - k) : ℕ) : ℝ) by norm_cast,
        Real.rpow_natCast, pow_mul]
    rw [hr]
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ 4) ^ (a - k) := by positivity
    linarith
  · have hr : rate k / rate a * ((2 : ℝ) ^ (k - a)) ^ 4 = 1 := by
      rw [rate_div_eq, show (lineOffset a k : ℤ) = -((4 * (k - a) : ℕ) : ℤ) by
        unfold lineOffset; omega]
      rw [show ((-(((4 * (k - a) : ℕ) : ℤ)) : ℤ) : ℝ) = -((4 * (k - a) : ℕ) : ℝ) by norm_cast,
        Real.rpow_neg (by norm_num), Real.rpow_natCast, ← pow_mul, mul_comm (k - a) 4]
      exact inv_mul_cancel₀ (by positivity)
    rw [lineScale, max_eq_right h]
    have h0 : 0 ≤ rate k / rate a := (div_pos (rate_pos k) (rate_pos a)).le
    calc rate k / rate a * (gridMass P a / gridMass P k)
        ≤ rate k / rate a * (16 * ((2 : ℝ) ^ (k - a)) ^ 4) :=
          mul_le_mul_of_nonneg_left (gridMass_div_le h) h0
      _ = 16 * 1 := by rw [← hr]; ring
      _ ≤ _ := by
          have : (1 : ℝ) ≤ 2 ^ (lineOffset a k).natAbs := one_le_pow₀ (by norm_num)
          linarith

/-! ### Clamped tables -/

/-- The range of the states after the group `j` of the budget `M`. -/
@[expose] def clampRange (b M j : ℕ) : ℝ := 2 ^ (b + 3 * dyadicSlack (groups M) j)

section Table

variable {J : ℕ} (F : RowFrame P J) (D : ZMod P) (l K : ℕ) (η ζ : ℝ) {I : Type} (S : Finset I)
  (ℓ : I → RowLine P J) (A : ℕ → Environment P J → ZMod P → ZMod P → ℝ)
  (H : ℝ → ℝ → ℝ → ℝ) (b : ℕ)

/-- The increment of a group. -/
@[expose] noncomputable def rowIncrement (M : ℕ) (σ : Environment P J) (x : ZMod P) :
    ℕ → ZMod P → Fin 2 → ℝ :=
  prefixIncrement (fun j => scheduledPrefix (F.walk D F.a) (F.walk D F.t) l M 2 S
    (fun i => lineOffset F.a (ℓ i).k) (fun i m => (ℓ i).table F.a m) ζ A
    (dyadicSlack (groups M) j)) σ x

open Classical in
/-- The clamped compressed row of a source, after `j` groups. -/
@[expose] noncomputable def clampedState (M : ℕ) (σ : Environment P J) (x : ZMod P) (j : ℕ) :
    State (ZMod P) :=
  clampedIterate {z | F.Y D F.a σ z} (compatibleCapacity K (groups M)) (fun _ => K)
    (dyadicFloor η (groups M)) (clampRange b M) (rowIncrement F D l ζ S ℓ A M σ x) ⟨0, 0⟩ j

open Classical in
/-- The table of a row function, evaluated on the clamped rows. -/
@[expose] noncomputable def clampedTable (M : ℕ) (σ : Environment P J) (x y : ZMod P) : ℝ :=
  let a := clampedState F D l K η ζ S ℓ A b M σ x (groups M)
  H (a.row y 0) (a.row y 1) (firstRank {z | F.Y D F.a σ z} K a.defaultValue a.row)

variable {F D l K η ζ S ℓ A H b}

open Classical in
/-- The increments vanish outside the source mask or the terminal mask of the rank. -/
theorem rowIncrement_off {M : ℕ} {σ : Environment P J} {x y : ZMod P}
    (hoff : (¬F.X D σ x) ∨ (¬F.Y D F.a σ y)) (j : ℕ) :
    rowIncrement F D l ζ S ℓ A M σ x j y = 0 := by
  have husage : (¬F.X D σ x) ∨ (¬F.Y D F.t σ y) :=
    hoff.imp_right fun hy h => hy (retainedMask_mono F.usage_le h)
  have h (d : ℕ) (ν : Fin 2) : scheduledPrefix (F.walk D F.a) (F.walk D F.t) l M 2 S
      (fun i => lineOffset F.a (ℓ i).k) (fun i m => (ℓ i).table F.a m) ζ A d σ x y ν = 0 := by
    unfold scheduledPrefix
    split_ifs
    · exact slackPrefix_zero_off _ _ _ _ _ _ _ _ _ _ _ hoff
    · exact slackPrefix_zero_off _ _ _ _ _ _ _ _ _ _ _ husage
  funext ν
  unfold rowIncrement prefixIncrement
  split_ifs <;> simp [h]

theorem groups_slack (M : ℕ) : M < 2 * dyadicSlack (groups M) 0 := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) M
  simpa [dyadicSlack, groups, pow_succ, mul_comm] using h

open Classical in
/-- **The range of the increments.** -/
theorem abs_rowIncrement_le {R : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ z, #{i ∈ S | lineOffset F.a (ℓ i).k = z} ≤ R) {σ : Environment P J} {x y : ZMod P}
    (hℓ : ∀ i ∈ S, ∀ m σ, |(ℓ i).table F.a (m + 1) σ x y - (ℓ i).table F.a m σ x y| ≤
      C * 2 ^ (lineOffset F.a (ℓ i).k).natAbs)
    (hA : ∀ m σ, |ζ * A (m + 1) σ x y - ζ * A m σ x y| ≤ C) {M j : ℕ} (hj : j < groups M)
    (ν : Fin 2) : |rowIncrement F D l ζ S ℓ A M σ x j y ν| ≤
      2 * (R + 1) * C * 2 ^ (3 * dyadicSlack (groups M) j) := by
  set d := dyadicSlack (groups M) j with hd
  have hd1 : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
  -- one signal
  have key {E E' : Type} [Fintype E] [Fintype E'] {X Y : Environment P J → ZMod P → Prop}
      [∀ σ x, Decidable (X σ x)] [∀ σ y, Decidable (Y σ y)] {I : Type}
      (G : ∀ x y, RotationMap (RetainedPairSlice X Y x y) E) (S : Finset I) (h : I → ℤ)
      (Z : I → ℕ → Environment P J → ZMod P → ZMod P → ℝ) {r : ℕ} (hr : r ≤ R + 1)
      (hcard : ∀ z, #{i ∈ S | h i = z} ≤ r)
      (hZ : ∀ i ∈ S, ∀ m σ, |Z i (m + 1) σ x y - Z i m σ x y| ≤ C * 2 ^ (h i).natAbs) :
      |slackPrefix G l M 2 S h Z d σ x y - if j = 0 then 0 else
        slackPrefix G l M 2 S h Z (dyadicSlack (groups M) (j - 1)) σ x y| ≤
      2 * (R + 1) * C * 2 ^ (3 * d) := by
    have hprev : (if j = 0 then 0 else
        slackPrefix G l M 2 S h Z (dyadicSlack (groups M) (j - 1)) σ x y) =
        slackPrefix G l M 2 S h Z (2 * d) σ x y := by
      split_ifs with h0
      · subst h0
        exact (slackPrefix_eq_zero G l M S h Z (groups_slack M).le σ x y).symm
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [Nat.add_sub_cancel, dyadicSlack_succ hj]
    rw [hprev]
    refine (abs_slackPrefix_sub_le G l M S h Z hC hcard hZ σ).trans ?_
    have hr' : (r : ℝ) ≤ R + 1 := by exact_mod_cast hr
    calc 2 * (d : ℝ) * r * (d * (C * 2 ^ d))
        ≤ 2 * 2 ^ d * (R + 1) * (2 ^ d * (C * 2 ^ d)) := by gcongr
      _ = _ := by rw [mul_comm 3 d, pow_mul]; ring
  unfold rowIncrement prefixIncrement scheduledPrefix
  by_cases hν : ν = 0
  · subst hν
    exact key (E' := Unit) (F.walk D F.a) S _ _ (Nat.le_succ R) hR hℓ
  · simp only [hν, ↓reduceIte]
    refine key (E' := Unit) (F.walk D F.t) {()} _ _ (Nat.le_add_left 1 R) (fun z => ?_)
      fun _ _ m σ => ?_
    · exact (card_filter_le _ _).trans (by simp)
    · simpa using hA m σ

/-- The increments that are still to come. -/
theorem sum_slack_le {m : ℕ} (j : ℕ) : ∑ i ∈ Ico (j + 1) m, (2 : ℝ) ^ (3 * dyadicSlack m i) ≤
    2 ^ (3 * dyadicSlack m j) := by
  induction hn : m - j generalizing j with
  | zero =>
    rw [Ico_eq_empty (by omega), sum_empty]
    positivity
  | succ n ih =>
    rcases Nat.lt_or_ge (j + 1) m with hj | hj
    · rw [sum_eq_sum_Ico_succ_bot hj, dyadicSlack_succ hj]
      have h := ih (j + 1) (by omega)
      have hd := dyadicSlack_pos m (j + 1)
      set d := dyadicSlack m (j + 1)
      calc (2 : ℝ) ^ (3 * d) + ∑ i ∈ Ico (j + 1 + 1) m, (2 : ℝ) ^ (3 * dyadicSlack m i)
          ≤ 2 ^ (3 * d) + 2 ^ (3 * d) := by linarith
        _ = 2 ^ (3 * d + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (3 * (2 * d)) := pow_le_pow_right₀ (by norm_num) (by omega)
    · rw [Ico_eq_empty (by omega), sum_empty]
      positivity

open Classical in
/-- **The tables from clamped rows.** The row function saturates from `L` on in the entry, and in
the second signal on both sides. -/
theorem rowTable_eq_clampedTable {e g η₀ T R₀ Lip L : ℝ} (h : RowFunction H e g η₀ T R₀ Lip)
    (hK : 0 < K) (hTL : T ≤ L)
    (hsat : ∀ x v v' q, (L ≤ v ∧ L ≤ v') ∨ (v ≤ -L ∧ v' ≤ -L) → H x v q = H x v' q)
    {R : ℕ} {C : ℝ} (hC : 0 ≤ C) (hb : L + 4 * (R + 1) * C ≤ 2 ^ b)
    (hR : ∀ z, #{i ∈ S | lineOffset F.a (ℓ i).k = z} ≤ R) {M : ℕ} {σ : Environment P J}
    {x : ZMod P} (hℓ : ∀ i ∈ S, ∀ m σ y, |(ℓ i).table F.a (m + 1) σ x y -
      (ℓ i).table F.a m σ x y| ≤ C * 2 ^ (lineOffset F.a (ℓ i).k).natAbs)
    (hA : ∀ m σ y, |ζ * A (m + 1) σ x y - ζ * A m σ x y| ≤ C) (y : ZMod P) :
    rowTable F D l K η ζ S ℓ A H M σ x y = clampedTable F D l K η ζ S ℓ A H b M σ x y := by
  have hL : 0 ≤ L := h.cap_pos.le.trans hTL
  have hdef : (⟨0, fun _ _ => 0⟩ : State (ZMod P)) = ⟨0, 0⟩ := rfl
  unfold rowTable clampedTable clampedState rowState
  rw [hdef]
  refine (h.clamped_eq_all (δ := fun j => 2 * (R + 1) * C * 2 ^ (3 * dyadicSlack (groups M) j))
    hTL hsat (fun j _ => hK.trans_le (compatibleCapacity_bounds K _ j).1) (fun _ _ => hK)
    (fun j _ => by positivity) (fun j hj y _ ν => abs_rowIncrement_le hC hR
      (fun i hi m σ => hℓ i hi m σ y) (fun m σ => hA m σ y) hj ν) (fun j hj => ?_)
    (fun j _ y hy => rowIncrement_off
      (Or.inr fun h => hy (by simpa using h)) j) hK y).symm
  have h1 : (1 : ℝ) ≤ 2 ^ (3 * dyadicSlack (groups M) j) := one_le_pow₀ (by norm_num)
  rw [← mul_sum, clampRange, pow_add]
  have hsum := sum_slack_le (m := groups M) j
  calc L + 2 * (R + 1) * C * ∑ i ∈ Ico (j + 1) (groups M), (2 : ℝ) ^ (3 * dyadicSlack (groups M) i)
      ≤ L * 2 ^ (3 * dyadicSlack (groups M) j) +
        2 * (R + 1) * C * 2 ^ (3 * dyadicSlack (groups M) j) := by
        refine add_le_add (le_mul_of_one_le_right hL h1) (mul_le_mul_of_nonneg_left hsum
          (by positivity))
    _ = (L + 2 * (R + 1) * C) * 2 ^ (3 * dyadicSlack (groups M) j) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hb) (by positivity)
        have : (0 : ℝ) ≤ (R + 1) * C := by positivity
        linarith

end Table

/-! ### The tables of the tasks -/

section Task

variable {HP : FourthRootHierarchyParams 16 1 16 32 8}

/-- The tables of the lines are bounded, for all tasks. -/
theorem line_est_mem_all {B : HierarchyBase HP} {n : ℕ} {τ : RowTask P HP}
    {E : ℕ → Estimates P HP} {m : ℕ} (hE : (E m).Shaped) (ix : LineIx (Fin (HP.m + 1)))
    (σ : Environment P 3) (x y : ZMod P) :
    (lineOf B n E τ ix).est m σ x y ∈ Set.Icc 0 (lineCap HP) := by
  have hshape := hE.row
  have hmem (τ : RowTask P HP) (σ x y) : (E m).row τ σ x y ∈ Set.Icc 0 (lineCap HP) :=
    ⟨((hshape τ).mem σ x y).1, ((hshape τ).mem σ x y).2.trans tableCap_le_lineCap⟩
  cases ix with
  | direct k => exact hmem (τ.direct k) σ x y
  | product k =>
    simp only [lineOf]
    rcases τ.leftKind with _ | κ
    · exact ⟨le_rfl, lineCap_nonneg⟩
    · exact productTable_mem (fun σ x z => (hshape (τ.left κ)).mem σ x z)
        (fun σ z y => (hshape (τ.right k)).mem σ z y)
        (fun σ x => (hshape (τ.left κ)).row σ x) σ x y
  | copy k i j =>
    have h := copyTable_mem (HP := HP) (i := i) (j := j)
      (w := fun σ x => copyWeightFn i (maxVec (fun i' =>
        (E m).vec (sourceDetector (τ.copyFrame k i j) (τ.stage - 1) i')) HP.k σ x))
      (fun σ x => copyWeightFn_mem i _) (hmem (τ.copy k i j)) σ x y
    exact h
  | neg => exact hmem τ.negative σ x y
  | exact k =>
    by_cases h0 : m = 0
    · have hest : (lineOf B n E τ (.exact k)).est m σ x y = 0 := by
        simp only [lineOf, h0, ↓reduceIte, Pi.zero_apply]
      rw [hest]
      exact ⟨le_rfl, lineCap_nonneg⟩
    · have hest : (lineOf B n E τ (.exact k)).est m σ x y = exactTable B τ k σ x y := by
        simp only [lineOf, h0, ↓reduceIte]
      rw [hest]
      unfold exactTable
      split_ifs
      · obtain ⟨h1, h2⟩ := binFn_mem HP k one_mem (B.stage P τ.stage x y / rate k)
        exact ⟨h1, h2.trans (max_le_tableCap.trans tableCap_le_lineCap)⟩
      · exact ⟨le_rfl, lineCap_nonneg⟩
  | tail => exact ⟨le_rfl, lineCap_nonneg⟩

theorem prepEst_mem {E : ℕ → Estimates P HP} {m : ℕ} (hE : (E m).Shaped) (τ : RowTask P HP)
    (σ : Environment P 3) (x y : ZMod P) : prepEst E τ m σ x y ∈ Set.Icc 0 (lineCap HP) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (lineCap HP) := ⟨le_rfl, lineCap_nonneg⟩
  have hmem : (E m).row τ.preparation σ x y ∈ Set.Icc 0 (lineCap HP) :=
    ⟨((hE.row _).mem σ x y).1, ((hE.row _).mem σ x y).2.trans tableCap_le_lineCap⟩
  obtain ⟨F, l, κ, b⟩ := τ
  cases κ <;> cases b <;> first | exact h0 | exact hmem

variable (p : EstimatorParams) (B : HierarchyBase HP) (E : ℕ → Estimates P HP) (M : ℕ)

open Classical in
/-- The final clamped state shared by all row decoders of a task. -/
noncomputable abbrev taskClampedState (b : ℕ) (τ : RowTask P HP) (σ : Environment P 3)
    (x : ZMod P) : State (ZMod P) :=
  clampedState τ.frame (copyBase P HP) p.walk HP.K p.η p.ζ
    (lineSet p.roof p.pad τ) (lineOf B p.roof E τ) (prepEst E τ) b M σ x (groups M)

/-- The table of a row function on the clamped rows of a task. -/
@[expose] noncomputable def taskClamped (b : ℕ) (τ : RowTask P HP) (H : ℝ → ℝ → ℝ → ℝ) :
    Environment P 3 → ZMod P → ZMod P → ℝ :=
  clampedTable τ.frame (copyBase P HP) p.walk HP.K p.η p.ζ (lineSet p.roof p.pad τ)
    (lineOf B p.roof E τ) (prepEst E τ) H b M

variable {p B E M}

private theorem abs_diff_le {a b C : ℝ} (ha : a ∈ Set.Icc 0 C) (hb : b ∈ Set.Icc 0 C) :
    |a - b| ≤ C :=
  abs_sub_le_iff.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩

private theorem abs_line_table_sub_le (hE : ∀ m, (E m).Shaped) (τ : RowTask P HP)
    (ix : LineIx (Fin (HP.m + 1))) (m : ℕ) (σ : Environment P 3) (x y : ZMod P) :
    |(lineOf B p.roof E τ ix).table τ.frame.a (m + 1) σ x y -
      (lineOf B p.roof E τ ix).table τ.frame.a m σ x y| ≤
        16 * lineCap HP * 2 ^ (lineOffset τ.frame.a (lineOf B p.roof E τ ix).k).natAbs := by
  have hd := abs_diff_le (line_est_mem_all (B := B) (n := p.roof) (τ := τ) (hE (m + 1)) ix σ x y)
    (line_est_mem_all (B := B) (n := p.roof) (τ := τ) (hE m) ix σ x y)
  have hs := lineScale_le_pow (P := P) τ.frame.a (lineOf B p.roof E τ ix).k
  have hs0 := lineScale_nonneg (P := P) τ.frame.a (lineOf B p.roof E τ ix).k
  unfold RowLine.table
  rw [← mul_sub, ← mul_sub, abs_mul, line_sign, one_mul, abs_mul, abs_of_nonneg hs0]
  calc _ ≤ 16 * 2 ^ (lineOffset τ.frame.a (lineOf B p.roof E τ ix).k).natAbs * lineCap HP :=
        mul_le_mul hs hd (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem abs_prep_table_sub_le (hζ0 : 0 ≤ p.ζ) (hζ : p.ζ ≤ 1) (hE : ∀ m, (E m).Shaped)
    (τ : RowTask P HP) (m : ℕ) (σ : Environment P 3) (x y : ZMod P) :
    |p.ζ * prepEst E τ (m + 1) σ x y - p.ζ * prepEst E τ m σ x y| ≤ 16 * lineCap HP := by
  have hcap := lineCap_nonneg (HP := HP)
  have hd := abs_diff_le (prepEst_mem (hE (m + 1)) τ σ x y) (prepEst_mem (hE m) τ σ x y)
  rw [← mul_sub, abs_mul, abs_of_nonneg hζ0]
  calc p.ζ * _ ≤ 1 * lineCap HP := mul_le_mul hζ hd (abs_nonneg _) zero_le_one
    _ ≤ _ := by linarith

/-- The clamping range bounds every increment of a task with shaped estimates. -/
theorem abs_taskRowIncrement_le_clampRange {b j : ℕ}
    (hb : 32 * (scaleCount HP + 1) * lineCap HP ≤ 2 ^ b) (hζ0 : 0 ≤ p.ζ) (hζ : p.ζ ≤ 1)
    (hE : ∀ m, (E m).Shaped) (τ : RowTask P HP) (σ : Environment P 3) (x y : ZMod P)
    (hj : j < groups M) (ν : Fin 2) :
    |rowIncrement τ.frame (copyBase P HP) p.walk p.ζ (lineSet p.roof p.pad τ)
      (lineOf B p.roof E τ) (prepEst E τ) M σ x j y ν| ≤ clampRange b M j := by
  have hcap := lineCap_nonneg (HP := HP)
  refine (abs_rowIncrement_le (C := 16 * lineCap HP) (R := scaleCount HP) (by positivity)
    (fun z => card_offset_le E _ _ z) (fun ix _ m σ' => abs_line_table_sub_le hE τ ix m σ' x y)
    (fun m σ' => abs_prep_table_sub_le hζ0 hζ hE τ m σ' x y) hj ν).trans ?_
  rw [clampRange, pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    _ = 32 * (scaleCount HP + 1) * lineCap HP := by ring
    _ ≤ _ := hb

/-- **The tables of the tasks from clamped rows**, for a row function with the cap `T` that
saturates in the second signal beyond `L`. -/
theorem taskTable_eq_taskClamped {H : ℝ → ℝ → ℝ → ℝ} {e g η₀ T R₀ Lip L : ℝ}
    (h : RowFunction H e g η₀ T R₀ Lip) (hTL : T ≤ L)
    (hsat : ∀ x v v' q, (L ≤ v ∧ L ≤ v') ∨ (v ≤ -L ∧ v' ≤ -L) → H x v q = H x v' q) {b : ℕ}
    (hb : L + 64 * (scaleCount HP + 1) * lineCap HP ≤ 2 ^ b) (hζ0 : 0 ≤ p.ζ) (hζ : p.ζ ≤ 1)
    (hE : ∀ m, (E m).Shaped) (τ : RowTask P HP) (σ : Environment P 3) (x y : ZMod P) :
    taskTable p B E M τ H σ x y = taskClamped p B E M b τ H σ x y := by
  have hcap := lineCap_nonneg (HP := HP)
  refine rowTable_eq_clampedTable h HierarchyBase.K_pos hTL hsat
    (R := scaleCount HP) (C := 16 * lineCap HP) (by positivity) ?_
    (fun z => card_offset_le E _ _ z) (fun ix _ m σ y => abs_line_table_sub_le hE τ ix m σ x y)
    (fun m σ y => abs_prep_table_sub_le hζ0 hζ hE τ m σ x y) y
  · refine le_trans (le_of_eq ?_) hb
    ring

omit [Fact P.Prime] in
private theorem taskFn_second_saturates (τ : RowTask P HP) {L : ℝ}
    (hζ : 0 < p.ζ) (hL : p.ζ ≤ L) (x v v' q : ℝ)
    (h : (L ≤ v ∧ L ≤ v') ∨ (v ≤ -L ∧ v' ≤ -L)) :
    taskFn p τ x v q = taskFn p τ x v' q := by
  have hhigh (z : ℝ) (hz : L ≤ z) : clip (z / p.ζ) = 1 := by
    have hdiv : 1 ≤ z / p.ζ := (le_div_iff₀ hζ).2 (by simpa using hL.trans hz)
    rw [clip, min_eq_left hdiv]
    norm_num
  have hlow (z : ℝ) (hz : z ≤ -L) : clip (z / p.ζ) = 1 / 2 := by
    have hdiv := div_nonpos_of_nonpos_of_nonneg (by linarith : z ≤ 0) hζ.le
    rw [clip, min_eq_right (by linarith), max_eq_left (by linarith)]
  have he : clip (v / p.ζ) = clip (v' / p.ζ) := by
    rcases h with ⟨hv, hv'⟩ | ⟨hv, hv'⟩
    · rw [hhigh v hv, hhigh v' hv']
    · rw [hlow v hv, hlow v' hv']
  cases hk : τ.kind <;> cases hp : τ.prep <;> simp [taskFn, hk, hp, entryOutput, he]

/-- In the actual task table, clipping the second signal preserves the decoder once the
clamp covers the denominator's scale. -/
private theorem taskTable_eq_taskClamped_taskFn (τ : RowTask P HP) {e g η₀ T R₀ Lip L : ℝ}
    (h : RowFunction (taskFn p τ) e g η₀ T R₀ Lip) (hTL : T ≤ L)
    (hζ : 0 < p.ζ) (hζ1 : p.ζ ≤ 1) (hL : p.ζ ≤ L) {b : ℕ}
    (hb : L + 64 * (scaleCount HP + 1) * lineCap HP ≤ 2 ^ b)
    (hE : ∀ m, (E m).Shaped) (σ : Environment P 3) (x y : ZMod P) :
    taskTable p B E M τ (taskFn p τ) σ x y =
      taskClamped p B E M b τ (taskFn p τ) σ x y :=
  taskTable_eq_taskClamped h hTL (taskFn_second_saturates τ hζ hL) hb hζ.le hζ1 hE τ σ x y

open Classical in
/-- A source outside the retention mask has a row of default entries. The decoder sends each
default entry to zero, regardless of the baseline chosen by compression. -/
theorem rowEst_zero_off_source (hζ : 0 < p.ζ) (τ : RowTask P HP) (σ : Environment P 3)
    (x y : ZMod P) (hx : ¬τ.frame.X (copyBase P HP) σ x) :
    rowEst p B E M τ σ x y = 0 := by
  let state := rowState τ.frame (copyBase P HP) p.walk HP.K p.η p.ζ
    (lineSet p.roof p.pad τ) (lineOf B p.roof E τ) (prepEst E τ) M σ x
  have hstate : state.row y = defaultEntry state.defaultValue :=
    iterate_off (fun j _ => rowIncrement_off (Or.inl hx) j)
  obtain ⟨_, _, _, _, hH, _, _⟩ := exists_taskFn_rowFunction p hζ τ
  have htable : taskTable p B E M τ (taskFn p τ) σ x y = 0 := by
    change taskFn p τ (state.row y 0) (state.row y 1)
      (firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K
        state.defaultValue state.row) = 0
    rw [hstate]
    exact hH.default_eq_zero default_le_firstRank
  unfold rowEst preTable
  split_ifs <;> simp [htable]

/-- **The tables of the tasks from clamped rows**, at every clamping exponent `b` whose range
covers the increments and the saturation threshold of the decoders, for all table budgets and
positive denominator scales at most one. The condition on `b` depends only on the hierarchy
parameters. -/
theorem taskTable_eq_taskClamped_of_le {b : ℕ}
    (hb : max 1 (max HP.toHierarchyParams.atomCap (max (entryCap HP) 16)) +
      64 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b)
    (hζ : 0 < p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (E m).Shaped) (τ : RowTask P HP)
    (σ : Environment P 3) (x y : ZMod P) :
    taskTable p B E M τ (taskFn p τ) σ x y = taskClamped p B E M b τ (taskFn p τ) σ x y := by
  obtain ⟨e, T, R₀, K, hH, _, hT⟩ := exists_taskFn_rowFunction p hζ τ
  exact taskTable_eq_taskClamped_taskFn τ hH (hT.trans (le_max_right _ _))
    hζ hζ1 (hζ1.trans (le_max_left _ _)) hb hE σ x y

end Task

end Matrix.HierarchyParams.H4RankEnvironment
