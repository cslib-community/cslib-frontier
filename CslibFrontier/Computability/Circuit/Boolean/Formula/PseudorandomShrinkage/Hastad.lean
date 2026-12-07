/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.PseudorandomShrinkage
import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Håstad `p²` shrinkage under limited independence

Combines `Cslib.Circuits.Formula.Hastad.expected_formulaSize_restrict_le` (Håstad's `p²` De Morgan
formula shrinkage theorem) with the block-tree decomposition in
`Cslib.Circuits.Boolean.BlockTree.exists_blockTree_decomp` to obtain `p²` shrinkage under
`d`-wise independent restrictions for `p = 2 ^ (-k)` and `2 ^ (2 * k) ≤ d`.

## Main results

* `Cslib.Circuits.Boolean.expect_formulaSize_comp_hashFill_hastad_le`: for `k ≥ 1` and
  `2 ^ (2 * k) ≤ d`, every `d`-wise independent restriction with free probability `2 ^ (-k)`
  and balanced fixed values shrinks expected De Morgan formula leaf size to at most
  `(24010 * k ^ 2 / 2 ^ (2 * k)) * formulaSize f + 2`.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString Function Finset
open Cslib.Circuits.Formula.Hastad (coordWeight rpWeight rpExpect)
open scoped BigOperators Finset

private theorem expect_decode_sum_eq_one {Y : Type*} [Fintype Y] [Nonempty Y]
    (decode : Y → Option Bool) {p q : ℚ≥0}
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = p)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q) :
    (q : ℝ) = (1 - (p : ℝ)) / 2 := by
  have hpoint (y : Y) :
      (if decode y = none then (1 : ℚ≥0) else 0) +
        (if decode y = some false then (1 : ℚ≥0) else 0) +
        (if decode y = some true then (1 : ℚ≥0) else 0) = 1 := by
    cases decode y with
    | none => simp
    | some b => cases b <;> simp
  have hsum : p + q + q = 1 := by
    calc p + q + q
      _ = (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) +
            (𝔼 y, if decode y = some false then (1 : ℚ≥0) else 0) +
            (𝔼 y, if decode y = some true then (1 : ℚ≥0) else 0) := by
          rw [hp, hq false, hq true]
      _ = 𝔼 y, ((if decode y = none then (1 : ℚ≥0) else 0) +
            (if decode y = some false then (1 : ℚ≥0) else 0) +
            (if decode y = some true then (1 : ℚ≥0) else 0)) := by
          rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
      _ = 1 := by simp_rw [hpoint]; exact Fintype.expect_const _
  have hsumR : (p : ℝ) + (q : ℝ) + (q : ℝ) = 1 := by exact_mod_cast hsum
  linarith

private theorem expect_decode_fiber_eq_rpWeight {n : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    (decode : Y → Option Bool) {p q : ℚ≥0}
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = p)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q)
    (ρ : PartialAssignment (Fin n)) :
    (𝔼 y : Fin n → Y, if (fun j => decode (y j)) = ρ then (1 : ℝ) else 0) =
      rpWeight (p : ℝ) ρ := by
  classical
  have hpoint (y : Fin n → Y) :
      (if (fun j => decode (y j)) = ρ then (1 : ℝ) else 0) =
        ∏ j, if decode (y j) = ρ j then (1 : ℝ) else 0 := by
    by_cases h : (fun j => decode (y j)) = ρ
    · simp [congrFun h]
    · simp only [h, ite_false]
      obtain ⟨j, hj⟩ := not_forall.mp fun hall => h (funext hall)
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
  simp_rw [hpoint]
  have hh := Probability.isKWiseIndependentHash_id (X := Fin n) (Y := Y) n
  have hprod := hh.expect_prod (T := Finset.univ) (by simp)
    (fun j y => if decode y = ρ j then (1 : ℝ) else 0)
  rw [show (𝔼 y : Fin n → Y, ∏ j, if decode (y j) = ρ j then (1 : ℝ) else 0) =
      ∏ j, (𝔼 y, if decode y = ρ j then (1 : ℝ) else 0) from hprod]
  have hqR : (q : ℝ) = (1 - (p : ℝ)) / 2 := expect_decode_sum_eq_one decode hp hq
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hj : ρ j with
  | none =>
    have hpR : (𝔼 y, if decode y = none then (1 : ℝ) else 0) = (p : ℝ) := by
      simpa [Fintype.expect_eq_sum_div_card] using congrArg ((↑) : ℚ≥0 → ℝ) hp
    simpa [coordWeight] using hpR
  | some b =>
    have hqbR : (𝔼 y, if decode y = some b then (1 : ℝ) else 0) = (q : ℝ) := by
      simpa [Fintype.expect_eq_sum_div_card] using congrArg ((↑) : ℚ≥0 → ℝ) (hq b)
    simpa [coordWeight, hqR] using hqbR

private theorem log_term_le_sq {k : ℕ} (hk : 1 ≤ k) (L : ℝ) :
    Real.logb 2 (max 2 (min ((2 : ℝ) ^ k) L)) *
        Real.sqrt (Real.logb 2 (max 2 (min ((2 : ℝ) ^ k) L))) ≤
      (k : ℝ) ^ 2 := by
  set u : ℝ := max 2 (min ((2 : ℝ) ^ k) L)
  set M : ℝ := Real.logb 2 u
  have hk2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (show 2 ^ 1 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk)
  have hu2 : (2 : ℝ) ≤ u := le_max_left _ _
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu2
  have hu_le : u ≤ (2 : ℝ) ^ k := max_le hk2 (min_le_left _ _)
  have hM0 : 0 ≤ M := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hu2
    simpa [M, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using le_trans (by norm_num) this
  have hMk : M ≤ (k : ℝ) := by
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hu_pos hu_le
    rw [← Real.rpow_natCast (2 : ℝ) k,
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
    exact hlog
  have hsqrt : Real.sqrt M ≤ (k : ℝ) := by
    calc Real.sqrt M
      _ ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt (by cast_nlinarith [hk])
      _ = (k : ℝ) := Real.sqrt_sq (by positivity)
  nlinarith [Real.sqrt_nonneg M]

private theorem expect_formulaSize_comp_independent_hastad_le {n k : ℕ} (hk : 1 ≤ k)
    {Y : Type*} [Fintype Y] [Nonempty Y] (decode : Y → Option Bool) {q : ℚ≥0}
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = ((2 : ℚ≥0) ^ k)⁻¹)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q)
    (F : Formula signature n) :
    (𝔼 y : Fin n → Y,
      (formulaSize (F.eval interpretation ∘
        PartialAssignment.fill (fun j => decode (y j))) : ℝ)) ≤
      (12001 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (F.leafSize : ℝ) + 1 := by
  let p : ℚ≥0 := ((2 : ℚ≥0) ^ k)⁻¹
  have hpR : (p : ℝ) = ((2 : ℝ) ^ k)⁻¹ := by simp [p]
  have hp0 : (0 : ℝ) < (p : ℝ) := by rw [hpR]; positivity
  have hp1 : (p : ℝ) ≤ 1 := by
    rw [hpR]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hrp :
      (𝔼 y : Fin n → Y, (formulaSize (F.eval interpretation ∘
        PartialAssignment.fill (fun j => decode (y j))) : ℝ)) =
        rpExpect (p : ℝ) (fun ρ => (formulaSize (F.eval interpretation ∘ ρ.fill) : ℝ)) := by
    let draw : (Fin n → Y) → PartialAssignment (Fin n) := fun y j => decode (y j)
    let cost : PartialAssignment (Fin n) → ℝ := fun ρ =>
      (formulaSize (F.eval interpretation ∘ ρ.fill) : ℝ)
    change (𝔼 y : Fin n → Y, cost (draw y)) = _
    rw [expect_comp_eq_sum_fiber draw cost]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [expect_decode_fiber_eq_rpWeight decode hp hq ρ]
  rw [hrp]
  have hsh := _root_.Cslib.Circuits.Formula.Hastad.expected_formulaSize_restrict_le hp0 hp1 F
  have hinv : 1 / (p : ℝ) = (2 : ℝ) ^ k := by rw [hpR, one_div, inv_inv]
  have hlog := log_term_le_sq hk (F.leafSize : ℝ)
  have hL0 : 0 ≤ (F.leafSize : ℝ) := Nat.cast_nonneg _
  have ham : 2 * (p : ℝ) * Real.sqrt (F.leafSize : ℝ) ≤
      (p : ℝ) ^ 2 * (F.leafSize : ℝ) + 1 := by
    have hsq : 0 ≤ ((p : ℝ) * Real.sqrt (F.leafSize : ℝ) - 1) ^ 2 := sq_nonneg _
    have hs : Real.sqrt (F.leafSize : ℝ) ^ 2 = (F.leafSize : ℝ) := Real.sq_sqrt hL0
    nlinarith [hs]
  have hp2 : (p : ℝ) ^ 2 = 1 / (2 : ℝ) ^ (2 * k) := by
    rw [hpR, inv_pow, ← pow_mul, mul_comm k 2, one_div]
  have hcoef : 12000 * (p : ℝ) ^ 2 * (F.leafSize : ℝ) *
      Real.logb 2 (max 2 (min (1 / (p : ℝ)) (F.leafSize : ℝ))) *
      Real.sqrt (Real.logb 2 (max 2 (min (1 / (p : ℝ)) (F.leafSize : ℝ)))) ≤
      (12000 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (F.leafSize : ℝ) := by
    rw [hinv]
    calc _ ≤ 12000 * (p : ℝ) ^ 2 * (F.leafSize : ℝ) * (k : ℝ) ^ 2 := by
          rw [mul_assoc (12000 * (p : ℝ) ^ 2 * (F.leafSize : ℝ))]; gcongr
      _ = (12000 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (F.leafSize : ℝ) := by rw [hp2]; ring
  have h1k : (p : ℝ) ^ 2 * (F.leafSize : ℝ) ≤
      ((k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (F.leafSize : ℝ) := by
    rw [hp2]
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by cast_nlinarith [hk]
    gcongr
  have hsum_coef : (12000 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (F.leafSize : ℝ) +
      ((k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (F.leafSize : ℝ) =
      (12001 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (F.leafSize : ℝ) := by ring
  linarith [hsh, hcoef, ham, h1k, hsum_coef]

/-- For `d`-wise independent restrictions with free rate `p = 2 ^ (-k)` and `2 ^ (2 * k) ≤ d`,
the expected De Morgan formula leaf size is at most `(24010 * k² / 2 ^ (2 * k)) * L + 2`. -/
theorem expect_formulaSize_comp_hashFill_hastad_le {n : ℕ} {ι Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] {h : ι → Fin n → Y} {d k : ℕ} (hk : 1 ≤ k)
    (hh : Probability.IsKWiseIndependentHash d h) (decode : Y → Option Bool)
    (hd : 2 ^ (2 * k) ≤ d) {q : ℚ≥0}
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = ((2 : ℚ≥0) ^ k)⁻¹)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q)
    (f : BooleanFunction n) :
    (𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0)) ≤
      ((24010 * k ^ 2 : ℚ≥0) / (2 : ℚ≥0) ^ (2 * k)) * formulaSize f + 2 := by
  have h1d : 1 ≤ d := (Nat.one_le_pow _ 2 (by decide)).trans hd
  have hind := expect_formulaSize_comp_hashFill_le_of_independent (n := n) h1d hh decode
    (by positivity) (expect_formulaSize_comp_independent_hastad_le hk decode hp hq) f
  have hdiv : 8 / (d : ℝ) ≤ 8 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k) := by
    have h8k : (8 : ℝ) ≤ 8 * (k : ℝ) ^ 2 := by cast_nlinarith [hk]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast h1d
    have h2pow_le : (2 : ℝ) ^ (2 * k) ≤ (d : ℝ) := by exact_mod_cast hd
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) h2pow_le).trans
      (div_le_div_of_nonneg_right h8k (by positivity))
  have hL0 : (0 : ℝ) ≤ (formulaSize f : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hdiv hL0
  have hsum_eq :
      (2 * (12001 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) +
        8 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (formulaSize f : ℝ) =
      24010 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k) * (formulaSize f : ℝ) := by ring
  have hfinR :
      ((𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0) : ℚ≥0) :
          ℝ) ≤
        (((24010 * k ^ 2 : ℚ≥0) / (2 : ℚ≥0) ^ (2 * k) * formulaSize f + 2 : ℚ≥0) : ℝ) := by
    push_cast
    linarith [hind, hmul, hsum_eq]
  exact_mod_cast hfinR

end Cslib.Circuits.Boolean
