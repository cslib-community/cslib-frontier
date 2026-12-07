/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage
public import CslibFrontier.Computability.Circuit.Boolean.Formula.PseudorandomShrinkage
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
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
open scoped BigOperators Finset

private noncomputable abbrev rpWeight {n : ℕ} := @_root_.Cslib.Circuits.Formula.Hastad.rpWeight n
private noncomputable abbrev rpExpect {n : ℕ} := @_root_.Cslib.Circuits.Formula.Hastad.rpExpect n
private noncomputable abbrev coordWeight := _root_.Cslib.Circuits.Formula.Hastad.coordWeight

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

private theorem expect_comp_eq_sum_fiber_real {n : ℕ} {Y : Type*} [Fintype Y]
    (draw : Y → PartialAssignment (Fin n)) (cost : PartialAssignment (Fin n) → ℝ) :
    (𝔼 y, cost (draw y)) = ∑ ρ, (𝔼 y, if draw y = ρ then (1 : ℝ) else 0) * cost ρ := by
  classical
  have h (y : Y) : cost (draw y) = ∑ ρ, (if draw y = ρ then (1 : ℝ) else 0) * cost ρ := by
    simp [ite_mul]
  simp_rw [h]
  rw [Finset.expect_sum_comm]
  simp_rw [Finset.expect_mul]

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
    simpa [coordWeight, _root_.Cslib.Circuits.Formula.Hastad.coordWeight] using hpR
  | some b =>
    have hqbR : (𝔼 y, if decode y = some b then (1 : ℝ) else 0) = (q : ℝ) := by
      simpa [Fintype.expect_eq_sum_div_card] using congrArg ((↑) : ℚ≥0 → ℝ) (hq b)
    simpa [coordWeight, _root_.Cslib.Circuits.Formula.Hastad.coordWeight, hqR] using hqbR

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
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hM_sq : M ≤ (k : ℝ) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt M ≤ (k : ℝ) := by
    calc Real.sqrt M
      _ ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt hM_sq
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
    rw [expect_comp_eq_sum_fiber_real draw cost]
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
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hcoef : 12000 * (p : ℝ) ^ 2 * (F.leafSize : ℝ) *
      Real.logb 2 (max 2 (min (1 / (p : ℝ)) (F.leafSize : ℝ))) *
      Real.sqrt (Real.logb 2 (max 2 (min (1 / (p : ℝ)) (F.leafSize : ℝ)))) ≤
      (12000 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (F.leafSize : ℝ) := by
    rw [hinv]
    calc 12000 * (p : ℝ) ^ 2 * (F.leafSize : ℝ) *
          Real.logb 2 (max 2 (min ((2 : ℝ) ^ k) (F.leafSize : ℝ))) *
          Real.sqrt (Real.logb 2 (max 2 (min ((2 : ℝ) ^ k) (F.leafSize : ℝ))))
      _ = 12000 * (p : ℝ) ^ 2 * (F.leafSize : ℝ) *
          (Real.logb 2 (max 2 (min ((2 : ℝ) ^ k) (F.leafSize : ℝ))) *
            Real.sqrt (Real.logb 2 (max 2 (min ((2 : ℝ) ^ k) (F.leafSize : ℝ))))) := by ring
      _ ≤ 12000 * (p : ℝ) ^ 2 * (F.leafSize : ℝ) * (k : ℝ) ^ 2 := by gcongr
      _ = (12000 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (F.leafSize : ℝ) := by rw [hp2]; ring
  have h1k : (p : ℝ) ^ 2 * (F.leafSize : ℝ) ≤
      ((k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (F.leafSize : ℝ) := by
    rw [hp2]
    have hmul : (1 / (2 : ℝ) ^ (2 * k)) * (F.leafSize : ℝ) ≤
        ((k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (F.leafSize : ℝ) := by gcongr
    exact hmul
  have hsum_coef :
      (12000 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (F.leafSize : ℝ) +
        ((k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (F.leafSize : ℝ) =
      (12001 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (F.leafSize : ℝ) := by ring
  linarith [hsh, hcoef, ham, h1k, hsum_coef]

private theorem BlockTree.expect_restrictedCost_hastad_le {n k : ℕ} (hk : 1 ≤ k)
    {Y : Type*} [Fintype Y] [Nonempty Y] (decode : Y → Option Bool) {q : ℚ≥0}
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = ((2 : ℚ≥0) ^ k)⁻¹)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q)
    (T : BlockTree n) :
    (𝔼 y : Fin n → Y, (T.restrictedCost (fun j => decode (y j)) : ℝ)) ≤
      (24002 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (T.origLeaves : ℝ) +
        2 * (T.numBlocks : ℝ) := by
  let c : ℝ := 12001 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)
  rw [show 24002 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k) = 2 * c by dsimp only [c]; ring]
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  induction T with
  | leaf F =>
    simp only [BlockTree.restrictedCost, BlockTree.origLeaves, BlockTree.numBlocks,
      Nat.cast_one, mul_one]
    refine (expect_formulaSize_comp_independent_hastad_le hk decode hp hq F).trans ?_
    change c * (F.leafSize : ℝ) + 1 ≤ 2 * c * (F.leafSize : ℝ) + 2
    nlinarith [Nat.cast_nonneg (α := ℝ) F.leafSize]
  | unary F t ih =>
    simp only [BlockTree.restrictedCost, BlockTree.origLeaves, BlockTree.numBlocks,
      Nat.cast_add, Nat.cast_one, Finset.expect_add_distrib]
    have hF (b : Bool) := expect_formulaSize_comp_independent_hastad_le hk decode hp hq
      (F.substLast (Cslib.Circuits.Formula.const b))
    simp only [_root_.Cslib.Circuits.Formula.leafSize_substLast_const] at hF
    linarith [hF false, hF true, ih]
  | binary _ t₁ t₂ ih₁ ih₂ =>
    simp only [BlockTree.restrictedCost, BlockTree.origLeaves, BlockTree.numBlocks,
      Nat.cast_add, Finset.expect_add_distrib]
    linarith [ih₁, ih₂]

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
  obtain ⟨F, hF, hsize⟩ := exists_computes_leafSize_eq f
  obtain ⟨T, ht, he, hl, hblocks⟩ := BlockTree.exists_blockTree_decomp h1d F
  have heval : T.eval = f := funext fun x => (he x).trans (hF x)
  have htreeQ :
      (𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0)) ≤
        (𝔼 y : Fin n → Y, (T.restrictedCost (fun j => decode (y j)) : ℚ≥0)) := by
    rw [← heval, ← T.expect_restrictedCost_comp_hash_eq hh decode ht]
    refine Finset.expect_le_expect fun i _ => ?_
    exact_mod_cast T.formulaSize_restrict_le_sum ht _
  have hcast :
      ((𝔼 y : Fin n → Y, (T.restrictedCost (fun j => decode (y j)) : ℚ≥0) : ℚ≥0) : ℝ) =
        𝔼 y : Fin n → Y, (T.restrictedCost (fun j => decode (y j)) : ℝ) := by
    simp only [Fintype.expect_eq_sum_div_card, ← Nat.cast_sum, NNRat.cast_div, NNRat.cast_natCast]
  have htreeR :
      ((𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0) : ℚ≥0) :
          ℝ) ≤
        (24002 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (T.origLeaves : ℝ) +
          2 * (T.numBlocks : ℝ) := by
    have h1 :
        ((𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0) : ℚ≥0) :
            ℝ) ≤
          (𝔼 y : Fin n → Y, (T.restrictedCost (fun j => decode (y j)) : ℝ)) := by
      rw [← hcast]
      exact_mod_cast htreeQ
    exact h1.trans (T.expect_restrictedCost_hastad_le hk decode hp hq)
  rw [hl, hsize] at htreeR
  have hcount : (d : ℝ) * (T.numBlocks : ℝ) ≤ 4 * (formulaSize f : ℝ) + (d : ℝ) := by
    rw [hsize] at hblocks
    exact_mod_cast hblocks
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast h1d
  have h2pow_le : (2 : ℝ) ^ (2 * k) ≤ (d : ℝ) := by exact_mod_cast hd
  have hB1 : (T.numBlocks : ℝ) ≤ 4 * (formulaSize f : ℝ) / (d : ℝ) + 1 := by
    rw [← div_self hdR.ne', ← add_div]
    exact (le_div_iff₀ hdR).mpr (by linarith)
  have hB2 : 4 * (formulaSize f : ℝ) / (d : ℝ) ≤
      4 * (formulaSize f : ℝ) / (2 : ℝ) ^ (2 * k) := by
    gcongr
  have hB3 : 4 * (formulaSize f : ℝ) / (2 : ℝ) ^ (2 * k) =
      4 / (2 : ℝ) ^ (2 * k) * (formulaSize f : ℝ) := by ring
  have hB4 : 2 * (4 / (2 : ℝ) ^ (2 * k) * (formulaSize f : ℝ) + 1) =
      8 / (2 : ℝ) ^ (2 * k) * (formulaSize f : ℝ) + 2 := by ring
  have hB : 2 * (T.numBlocks : ℝ) ≤ 8 / (2 : ℝ) ^ (2 * k) * (formulaSize f : ℝ) + 2 := by
    linarith [hB1, hB2, hB3, hB4]
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have h8k : (8 : ℝ) ≤ 8 * (k : ℝ) ^ 2 := by nlinarith
  have h8 : (8 : ℝ) / (2 : ℝ) ^ (2 * k) * (formulaSize f : ℝ) ≤
      (8 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (formulaSize f : ℝ) := by
    have hL0 : (0 : ℝ) ≤ (formulaSize f : ℝ) := Nat.cast_nonneg _
    have hpow0 : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h8k hpow0.le) hL0
  have hsum :
      (24002 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (formulaSize f : ℝ) +
        (8 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (formulaSize f : ℝ) =
      (24010 * (k : ℝ) ^ 2 / (2 : ℝ) ^ (2 * k)) * (formulaSize f : ℝ) := by ring
  have hfinR :
      ((𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0) : ℚ≥0) :
          ℝ) ≤
        (((24010 * k ^ 2 : ℚ≥0) / (2 : ℚ≥0) ^ (2 * k) * formulaSize f + 2 : ℚ≥0) : ℝ) := by
    push_cast
    linarith [htreeR, hB, h8, hsum]
  exact_mod_cast hfinR

end Cslib.Circuits.Boolean
