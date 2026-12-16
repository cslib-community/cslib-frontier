/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ParentRewardDigits

/-!
# Digits of the midpoint line of a reward

The midpoint line of a reward sums, over the ports of its correction at the parent of the
cursor, the port value times the preceding reward at the port's midpoint, with the midpoint
factor. A port whose midpoint fails the terminal mask contributes zero. The sum is taken in a
unit `2 ^ r` that covers the number of ports, and then multiplied by the copy weight. As for the
parent line, a cursor with a different copy symbol reads zero.

## Main definitions

* `midpointRewardSumDigits`: the digits of the sum of the midpoint products of the ports.
* `VecCallData.midpointRewardDigit`: the digits of the midpoint line of a reward.

## Main results

* `midpointRewardSumDigits_spec`: the digits represent the correction sum of the line.
* `VecCallData.midpointRewardDigit_value`: the digits represent the midpoint line, in the unit
  `2 ^ (c + r)`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib Cslib.Probability Cslib.SignedDigitStream Finset
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open scoped BigOperators

/-- The digits of the sum over the `N ≤ 2 ^ r` ports of the midpoint products: the digits `row`
of a port with an accepted position `z` times the reward `reward z`, with the midpoint factor of
stage `l`. A port without an accepted position contributes zero. The unit is that of the rows
times `2 ^ r`. -/
@[expose] def midpointRewardSumDigits (P l N r : ℕ) (position : ℕ → Option ℕ)
    (row reward : ℕ → ℕ → Dig) : ℕ → Dig :=
  scaledSumDigits 1 N r fun i => (position i).elim (fun _ => zeroDig) fun z =>
    midpointProductDigits P l (row i) (reward z)

variable {P N : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP}

open Classical in
/-- The sum over the ports with a position in `s` of the port value times `reward` is the sum
over `s` of the row times `reward`. -/
private theorem sum_filter_ports (Q : PortSystem P B N) (τ : RowTask P HP) {M : ℕ}
    (hcover : Q.CoversRowsAt E M) (σ : Environment P 3) (x : ZMod P) (s : Finset (ZMod P))
    (reward : ZMod P → ℝ) :
    ∑ i : Fin N, ((Q.pos τ M σ x i).filter (fun z => decide (z ∈ s))).elim 0
      (fun z => Q.val E τ M σ x i * reward z) =
    ∑ z ∈ s, (E M).row τ σ x z * reward z := by
  have hrow := Q.sparse_row τ hcover σ x
  have h (z : ZMod P) : (E M).row τ σ x z * reward z =
      ∑ i : Fin N, if Q.pos τ M σ x i = some z then Q.val E τ M σ x i * reward z else 0 := by
    rw [hrow z, sum_mul]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  simp only [h, sum_comm (s := s)]
  refine sum_congr rfl fun i _ => ?_
  cases Q.pos τ M σ x i with
  | none => simp
  | some z => by_cases hz : z ∈ s <;> simp [Option.filter, sum_ite_eq, hz]

open Classical in
/-- **The digits of the correction sum.** If the positions are those of the ports of the
correction with a midpoint in the terminal mask, the rows are read in the unit `2 ^ c` bounding
the table, and the rewards at the midpoints are read correctly, then the digits are in `[0, 1]`
and represent the correction sum of the midpoint line in the unit `2 ^ (c + r)`. -/
theorem midpointRewardSumDigits_spec (Q : PortSystem P B N) (v : VecTask P) (M c r : ℕ)
    (σ : Environment P 3) (x : ZMod P) (i : Fin (HP.m + 1))
    (hcover : Q.CoversRowsAt E M) (hE : (E M).Shaped) (hN : N ≤ 2 ^ r)
    (hcap : tableCap HP ≤ (2 : ℝ) ^ c)
    (position : ℕ → Option ℕ) (row reward : ℕ → ℕ → Dig) :
    let τ := v.corr i
    let l := v.stage - 1
    let s : Finset (ZMod P) := {z | τ.frame.Y (copyBase P HP) l σ z}
    (∀ p : Fin N, position p.val =
      ((Q.pos τ M σ x p).filter (fun z => decide (z ∈ s))).map ZMod.val) →
    (∀ p : Fin N, (2 : ℝ) ^ c * streamVal (fun t => (row p.val t).val) = Q.val E τ M σ x p) →
    (∀ z : ZMod P, (streamVal fun t => (reward z.val t).val) = (E M).vec v.next σ z) →
    let value := streamVal fun t => (midpointRewardSumDigits P l N r position row reward t).val
    value ∈ Set.Icc (0 : ℝ) 1 ∧
      (2 : ℝ) ^ (c + r) * value =
        midScale P l * ∑ z ∈ s, (E M).row τ σ x z * (E M).vec v.next σ z := by
  intro τ l s hp hrow hre
  let U : ℝ := 2 ^ c
  have hU : 0 < U := by positivity
  let pos p := (Q.pos τ M σ x p).filter (fun z => decide (z ∈ s))
  let a p := streamVal fun t => (row (p : Fin N).val t).val
  let W z := (E M).vec v.next σ z
  let digits j := (position j).elim (fun _ => zeroDig) fun z =>
    midpointProductDigits P l (row j) (reward z)
  let value p := (pos p).elim 0 fun z => midScale P l * (a p * W z)
  have ha (p : Fin N) : a p ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hn, hu⟩ := Q.val_mem hE τ σ x p
    have hv : U * a p = Q.val E τ M σ x p := hrow p
    constructor
    · exact nonneg_of_mul_nonneg_right (by rwa [hv]) hU
    · apply (mul_le_mul_iff_left₀ hU).mp
      rw [mul_comm (a p) U, hv, one_mul]
      exact hu.trans hcap
  have hmem (p : Fin N) : value p ∈ Set.Icc (0 : ℝ) 1 := by
    cases hz : pos p with
    | none => exact ⟨by simp [value, hz], by simp [value, hz]⟩
    | some z =>
      simp only [value, hz, Option.elim_some]
      have hw := hE.vec v.next σ z
      have hmid := midScale_mem (P := P) l
      refine ⟨mul_nonneg hmid.1 (mul_nonneg (ha p).1 hw.1), ?_⟩
      exact (mul_le_of_le_one_left (mul_nonneg (ha p).1 hw.1) hmid.2).trans
        ((mul_le_of_le_one_right (ha p).1 hw.2).trans (ha p).2)
  have hdigit (p : Fin N) : (streamVal fun t => (digits p.val t).val) = value p := by
    have hpos : position p.val = (pos p).map ZMod.val := hp p
    have hab : |a p| ≤ 1 := by
      rw [abs_of_nonneg (ha p).1]
      exact (ha p).2
    cases hz : pos p with
    | none => simp [digits, hpos, hz, value, streamVal, zeroDig]
    | some z =>
      have hw := hE.vec v.next σ z
      have hb : |W z| ≤ 1 := by
        rw [abs_of_nonneg hw.1]
        exact hw.2
      simpa only [digits, hpos, hz, Option.map_some, Option.elim_some, value] using
        midpointProductDigits_value P l (left := row p.val) rfl (hre z) hab hb
  have hsum :
      ∑ j ∈ range N, streamVal (fun t => (digits j t).val) = ∑ p : Fin N, value p := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => streamVal fun t => (digits j t).val)]
    exact sum_congr rfl fun p _ => hdigit p
  have hscale : (2 : ℝ) ^ 1 / 2 ^ (r + 1) = ((2 : ℝ) ^ r)⁻¹ := by
    rw [pow_one, pow_succ]
    field_simp
  have hsumMem :
      (2 : ℝ) ^ 1 / 2 ^ (r + 1) * (∑ j ∈ range N, streamVal (fun t => (digits j t).val)) ∈
        Set.Icc 0 1 := by
    rw [hsum, hscale]
    refine ⟨mul_nonneg (by positivity) (sum_nonneg fun p _ => (hmem p).1), ?_⟩
    calc
      ((2 : ℝ) ^ r)⁻¹ * ∑ p : Fin N, value p ≤
          ((2 : ℝ) ^ r)⁻¹ * ∑ _p : Fin N, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => (hmem p).2) (by positivity)
      _ ≤ 1 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [← div_eq_inv_mul, div_le_one (by positivity)]
        exact_mod_cast hN
  have hdig (j : ℕ) (hj : j < N) : |streamVal fun t => (digits j t).val| ≤ 1 := by
    rw [hdigit ⟨j, hj⟩, abs_of_nonneg (hmem _).1]
    exact (hmem _).2
  have hs := streamVal_scaledSumDigits digits
    (hN.trans (Nat.pow_le_pow_right (by norm_num) r.le_succ)) hdig
    ((abs_of_nonneg hsumMem.1).trans_le hsumMem.2)
  change (streamVal fun t => (scaledSumDigits 1 N r digits t).val) ∈ Set.Icc 0 1 ∧
    (2 : ℝ) ^ (c + r) * (streamVal fun t => (scaledSumDigits 1 N r digits t).val) = _
  rw [hs]
  refine ⟨hsumMem, ?_⟩
  rw [hsum, hscale, pow_add, ← mul_assoc, mul_assoc U, mul_inv_cancel₀ (by positivity), mul_one,
    mul_sum]
  calc
    ∑ p : Fin N, U * value p =
        midScale P l * ∑ p : Fin N, (pos p).elim 0 (fun z => Q.val E τ M σ x p * W z) := by
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      cases hz : pos p with
      | none => simp [value, hz]
      | some z =>
        simp only [value, hz, Option.elim_some]
        have hv : U * a p = Q.val E τ M σ x p := hrow p
        rw [← hv]
        ring
    _ = _ := congrArg (midScale P l * ·) (sum_filter_ports Q τ hcover σ x s W)

/-- The digits of the midpoint line with the symbol `i` of the reward call `a` at the cursor `x`:
at the parent of `x`, the sum `midpointRewardSumDigits` over the ports of the correction whose
position passes the terminal mask, times the copy weight. A cursor with a different symbol
reads zero. -/
@[expose] noncomputable def VecCallData.midpointRewardDigit {m : ℕ} (a : VecCallData)
    (P rounds N r : ℕ) (i : Fin (m + 1)) (position : RowCallData m → ℕ → Option ℕ)
    (readRow : RowCallData m → ℕ → ℕ → Dig) (readVec : VecCallData → ℕ → ℕ → Dig)
    (x t : ℕ) : Dig :=
  CopyParentRead.digit i (fun z =>
    let child j := a.correctionCall P rounds i j
    let accepted j := (position (child j) z).filter ((child j).acceptsMidpoint P)
    copyDigits (decide (i = 0)) rounds
      (midpointRewardSumDigits P (a.task.stage - 1) N r accepted (fun j => readRow (child j) z)
        (readVec a.midpointRewardCall))
      (fun j => readVec ((child 0).sourceDetectorCall j) z) t) x

open Classical in
/-- **The digits of the midpoint line represent it** at a cursor with the line's symbol, in the
unit `2 ^ (c + r)`, if the positions and rows of the correction at the parent are read correctly
in the unit `2 ^ c` bounding the table, and the vectors at the call's clock and environment are
read correctly. -/
theorem VecCallData.midpointRewardDigit_value {B : HierarchyBase concreteParams}
    {E : ℕ → Estimates P concreteParams} (Q : PortSystem P B N) (v : VecTask P)
    (M c r : ℕ) (σ : Environment P 3) (x : ZMod P) (i : Fin (concreteParams.m + 1))
    (hkind : v.kind = .reward)
    (hi : HierarchyBase.symbol concreteParams x = i)
    (hcover : Q.CoversRowsAt E M) (hE : (E M).Shaped) (hN : N ≤ 2 ^ r)
    (hcap : tableCap concreteParams ≤ (2 : ℝ) ^ c)
    (position : RowCallData concreteParams.m → ℕ → Option ℕ)
    (readRow : RowCallData concreteParams.m → ℕ → ℕ → Dig)
    (readVec : VecCallData → ℕ → ℕ → Dig) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    let u := HierarchyBase.parent concreteParams x
    let τ := v.corr i
    (∀ p : Fin N, position (a.correctionCall P concreteParams.k i p.val) u.val =
      (Q.pos τ M σ u p).map ZMod.val) →
    (∀ p : Fin N, (2 : ℝ) ^ c * streamVal (fun t =>
      (readRow (a.correctionCall P concreteParams.k i p.val) u.val t).val) = Q.val E τ M σ u p) →
    (∀ (w : VecTask P) (z : ZMod P),
      (streamVal fun t => (readVec ⟨.ofTask w, M, ofEnv σ⟩ z.val t).val) =
        (E M).vec w σ z) →
    (2 : ℝ) ^ (c + r) * streamVal (fun t =>
      (a.midpointRewardDigit P concreteParams.k N r i position readRow readVec x.val t).val) =
      v.line (E M).row (E M).vec (v.weights (E M).vec) (true, i) σ x := by
  intro a u τ hp hrow hv
  let child j := a.correctionCall P concreteParams.k i j
  let l := v.stage - 1
  let s : Finset (ZMod P) := {z | τ.frame.Y (copyBase P concreteParams) l σ z}
  let accepted j := (position (child j) u.val).filter ((child j).acceptsMidpoint P)
  have ha (p : Fin N) : accepted p.val =
      ((Q.pos τ M σ u p).filter (fun z => decide (z ∈ s))).map ZMod.val := by
    have hc : child p.val = ⟨.ofTask τ, M, ofEnv σ, p.val⟩ :=
      VecCallData.correctionCall_ofTask v M p.val i σ
    have hpos : position (child p.val) u.val = (Q.pos τ M σ u p).map ZMod.val := hp p
    unfold accepted
    rw [hpos, hc]
    cases Q.pos τ M σ u p with
    | none => rfl
    | some z =>
      let q : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, p.val⟩
      change (some z.val).filter (q.acceptsMidpoint P) = _
      have hfit : q.acceptsMidpoint P z.val = true ↔ z ∈ s := by
        have hτ : τ.stage = l := rfl
        simpa only [hτ, s, mem_filter, mem_univ, true_and] using
          RowCallData.acceptsMidpoint_ofTask τ σ z M p.val
      have hf : q.acceptsMidpoint P z.val = decide (z ∈ s) := by
        by_cases h : z ∈ s
        · rw [decide_eq_true h]
          exact hfit.mpr h
        · rw [decide_eq_false h]
          exact Bool.eq_false_iff.mpr (fun hz => h (hfit.mp hz))
      simp [Option.filter, hf]
  let R j := readRow (child j) u.val
  let V := readVec a.midpointRewardCall
  have hv' (z : ZMod P) : (streamVal fun t => (V z.val t).val) = (E M).vec v.next σ z := by
    unfold V
    rw [VecCallData.midpointRewardCall_ofTask]
    exact hv v.next z
  obtain ⟨hvalue, hsum⟩ :=
    midpointRewardSumDigits_spec Q v M c r σ u i hcover hE hN hcap accepted R V ha hrow hv'
  let D j := readVec ((child 0).sourceDetectorCall j) u.val
  have hd (j : ℕ) : (streamVal fun t => (D j t).val) =
      (E M).vec (sourceDetector (v.corrFrame i) l j) σ u := by
    unfold D child
    rw [VecCallData.correctionCall_ofTask, RowCallData.sourceDetectorCall_ofTask]
    exact hv _ u
  have hU : (0 : ℝ) < 2 ^ (c + r) := by positivity
  have hbound : |midScale P l * ∑ z ∈ s, (E M).row τ σ u z * (E M).vec v.next σ z| ≤
      2 ^ (c + r) := by
    rw [← hsum, abs_of_nonneg (mul_nonneg hU.le hvalue.1)]
    exact mul_le_of_le_one_right hU.le hvalue.2
  have h := copyDigits_value i σ u (fun j => (E M).vec (sourceDetector (v.corrFrame i) l j))
    (detector := D) hU hsum hbound fun _ j _ => ⟨hd j, hE.vec _ σ u⟩
  rw [VecTask.line, hkind, ite_eq_left hi]
  have he := (copyEnter_eq_true_iff i x u).mpr ⟨hi, rfl⟩
  simp only [VecCallData.midpointRewardDigit, CopyParentRead.digit, he, ↓reduceIte,
    VecTask.weights]
  exact h

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
