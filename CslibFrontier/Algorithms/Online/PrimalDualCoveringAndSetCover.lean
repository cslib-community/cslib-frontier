/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.NumberTheory.Harmonic.Defs
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Primal–Dual Fractional Covering and Online Set Cover Pincers

This module formalizes two foundational online optimization frameworks:

1. **Online primal–dual fractional covering (`[BuchbinderNaor2009]`):**
   * `bnSolve`: deterministic monotone online primal–dual covering algorithm achieving primal
     feasibility and a scaled dual certificate with competitive ratio
     `2 (e - 1) (log (d / aMin + 1) + 1)` (`bnSolve_feasible_and_dual_bound`,
     `bnSolve_primalCost_le`).
   * `bnSolveTruncated`: `aMin`-free truncated covering compiler producing an unconstrained
     (`x ≥ 0`) feasible cover with competitive ratio `4 (e - 1) (log (2 d² + 1) + 1)` against any
     `[0, 1]`-bounded feasible optimum `xStar ≤ 1` (`bnSolveTruncated_primalCost_le`).
   * `exists_fractional_harmonic_witness`: matching exact `harmonic d` lower bound for every
     deterministic monotone online fractional covering solver (`OnlineFractionalSolver`).

2. **Online set cover pincer (`[AlonAwerbuchAzarBuchbinderNaor2009]`):**
   * `onlineSetCoverRound`: online *randomized* integral set cover via `r` independent
     telescoping-coin rounding streams driven by `bnSolve`, achieving support feasibility and
     expected cost `O(log d · log n) · OPT` at `r = ⌈log n⌉₊` (`onlineSetCoverRound_spec`,
     `onlineSetCoverRound_log_mul_log`). Note: `[AlonAwerbuchAzarBuchbinderNaor2009]` further
     derandomizes threshold rounding to obtain a deterministic `O(log m · log n)` algorithm; this
     module formalizes the online randomized rounding step rather than the derandomization.
   * `exists_treeCube_lower_bound`, `exists_binaryTree_setCover_lower_bound`, and
     `log_mul_log_le_treeCube_alg`: the deterministic tree–hypercube lower bound `k (r - 1)` vs
     `OPT = 1`, giving `log m · log n / (log log m + log log n) ≤ 6 * ALG` for every deterministic
     monotone online set cover algorithm (`IsDetOnlineSetCover`).

## Main definitions

* `Cslib.Algorithms.Online.PrimalDualCovering.primalCost`, `dualObj`, `IsPrimalFeasible`,
  `IsDualFeasible`: covering LP objective and feasibility predicates.
* `Cslib.Algorithms.Online.PrimalDualCovering.ValidRow`, `bnSolve`, `bnSolveTruncated`:
  Buchbinder–Naor online fractional covering solver and `aMin`-free truncated compiler.
* `Cslib.Algorithms.Online.PrimalDualCovering.OnlineFractionalSolver`: deterministic monotone
  online fractional covering solver interface.
* `Cslib.Algorithms.Online.PrimalDualCovering.integralCost`, `onlineSetCoverRound`: integral set
  cover cost and online randomized telescoping-coin rounding solver.
* `Cslib.Algorithms.Online.PrimalDualCovering.IsDetOnlineSetCover`, `TreeCubeElem`, `TreeCubeSet`,
  `treeCubeCovers`: deterministic online set cover interface and tree–hypercube hard family.

## Main results

* `Cslib.Algorithms.Online.PrimalDualCovering.dualObj_le_primalCost`: weak covering LP duality.
* `Cslib.Algorithms.Online.PrimalDualCovering.bnSolve_mono_append`,
  `bnSolve_feasible_and_dual_bound`, `bnSolve_primalCost_le`: monotonicity, feasibility, dual
  certificate, and competitive ratio of `bnSolve`.
* `Cslib.Algorithms.Online.PrimalDualCovering.bnSolveTruncated_primalCost_le`: `aMin`-free
  feasibility and competitive ratio against `[0, 1]`-bounded optima.
* `Cslib.Algorithms.Online.PrimalDualCovering.exists_fractional_harmonic_witness`: exact
  `harmonic d` fractional online covering lower bound.
* `Cslib.Algorithms.Online.PrimalDualCovering.onlineSetCoverRound_spec`,
  `onlineSetCoverRound_log_mul_log`: support feasibility and `O(log d · log n)` expected cost of
  online randomized set cover.
* `Cslib.Algorithms.Online.PrimalDualCovering.card_treeCube`, `exists_treeCube_lower_bound`,
  `exists_binaryTree_setCover_lower_bound`, `log_mul_log_le_treeCube_alg`: tree–hypercube
  deterministic online set cover lower bounds.

## References

* [N. Buchbinder and J. Naor, *Online Primal-Dual Algorithms for Covering and
  Packing*][BuchbinderNaor2009]
* [N. Alon, B. Awerbuch, Y. Azar, N. Buchbinder, and J. Naor, *The Online Set Cover
  Problem*][AlonAwerbuchAzarBuchbinderNaor2009]
-/

public section

namespace Cslib.Algorithms.Online.PrimalDualCovering

open Finset Cslib.Probability
open scoped BigOperators ENNReal unitInterval

/-! ### 1. Covering LP Duality -/

/-- Linear objective `∑ j, c j * x j` of a fractional primal vector `x : Fin n → ℝ`. -/
@[expose] noncomputable def primalCost {n : ℕ} (c x : Fin n → ℝ) : ℝ := ∑ j, c j * x j

/-- Dual objective `∑ t, y t` of a dual vector `y : Fin m → ℝ`. -/
@[expose] noncomputable def dualObj {m : ℕ} (y : Fin m → ℝ) : ℝ := ∑ t, y t

/-- Primal feasibility `x ≥ 0` and `∀ a ∈ rows, 1 ≤ a · x`. -/
@[expose] def IsPrimalFeasible {n : ℕ} (rows : List (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ a ∈ rows, 1 ≤ ∑ j, a j * x j

/-- Dual feasibility `y ≥ 0` and `Aᵀ y ≤ c`. -/
@[expose] def IsDualFeasible {n : ℕ} (rows : List (Fin n → ℝ)) (c : Fin n → ℝ)
    (y : Fin rows.length → ℝ) : Prop :=
  (∀ t, 0 ≤ y t) ∧ ∀ j, (∑ t : Fin rows.length, rows[t.val] j * y t) ≤ c j

/-- **Weak LP duality for covering programs:** `dualObj y ≤ primalCost c x`. -/
theorem dualObj_le_primalCost {n : ℕ} {rows : List (Fin n → ℝ)} {c x : Fin n → ℝ}
    {y : Fin rows.length → ℝ} (hx : IsPrimalFeasible rows x) (hy : IsDualFeasible rows c y) :
    dualObj y ≤ primalCost c x := by
  calc
    dualObj y = ∑ t : Fin rows.length, 1 * y t := by simp only [dualObj, one_mul]
    _ ≤ ∑ t : Fin rows.length, (∑ j, rows[t.val] j * x j) * y t := by
      refine Finset.sum_le_sum fun t _ => ?_
      exact mul_le_mul_of_nonneg_right (hx.2 rows[t.val] (List.getElem_mem t.isLt)) (hy.1 t)
    _ = ∑ j, (∑ t : Fin rows.length, rows[t.val] j * y t) * x j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    _ ≤ ∑ j, c j * x j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hy.2 j) (hx.1 j)
    _ = primalCost c x := rfl

/-! ### 2. Buchbinder–Naor Online Primal–Dual Fractional Covering -/

open scoped Classical in
/-- Well-formed `(d, aMin)`-bounded covering row with positive entries in `[aMin, 1]`. -/
@[expose] def ValidRow {n : ℕ} (d : ℕ) (aMin : ℝ) (a : Fin n → ℝ) : Prop :=
  (∃ j, 0 < a j) ∧ #{j : Fin n | 0 < a j} ≤ d ∧
    (∀ j, 0 ≤ a j ∧ a j ≤ 1) ∧ ∀ j, 0 < a j → aMin ≤ a j

open scoped Classical in
/-- Single discrete multiplicative primal–dual update with bottleneck step `δ = min c_j / a_j`. -/
private noncomputable def bnStep {n : ℕ} (d : ℕ) (c a x : Fin n → ℝ) : (Fin n → ℝ) × ℝ :=
  let supp := univ.filter fun j : Fin n => 0 < a j
  if h : supp.Nonempty then
    let δ := supp.inf' h fun j => c j / a j
    (fun j => if 0 < a j then (x j + 1 / (d : ℝ)) * Real.exp (a j * δ / c j) - 1 / (d : ℝ)
              else x j, δ)
  else (x, 0)

open scoped Classical in
/-- Fuel-bounded inner loop raising `∑ j, a j * x j` to at least `1` monotonically. -/
private noncomputable def bnServeAux {n : ℕ} (d : ℕ) (c a : Fin n → ℝ) :
    ℕ → (Fin n → ℝ) → ℝ → (Fin n → ℝ) × ℝ
  | 0, x, yt => (x, yt)
  | fuel + 1, x, yt =>
      if 1 ≤ ∑ j, a j * x j then (x, yt)
      else
        let p := bnStep d c a x
        bnServeAux d c a fuel p.1 (yt + p.2)

/-- Serve one arriving row using iteration budget `⌈log (d / aMin + 1)⌉₊ + 1`. -/
private noncomputable def bnServeRow {n : ℕ} (d : ℕ) (aMin : ℝ) (c a x : Fin n → ℝ) :
    (Fin n → ℝ) × ℝ :=
  bnServeAux d c a (⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ + 1) x 0

/-- Online primal–dual execution emitting monotone primal states and unscaled dual variables. -/
private noncomputable def bnRunFrom {n : ℕ} (d : ℕ) (aMin : ℝ) (c x : Fin n → ℝ) :
    List (Fin n → ℝ) → List (Fin n → ℝ) × List ℝ
  | [] => ([], [])
  | a :: rs =>
      let step := bnServeRow d aMin c a x
      let rest := bnRunFrom d aMin c step.1 rs
      (step.1 :: rest.1, step.2 :: rest.2)

/-- Final fractional primal solution produced online from `0`. -/
noncomputable def bnSolve {n : ℕ} (d : ℕ) (aMin : ℝ) (c : Fin n → ℝ)
    (rows : List (Fin n → ℝ)) : Fin n → ℝ :=
  (bnRunFrom d aMin c (fun _ => 0) rows).1.getLastD (fun _ => 0)

/-- On the empty arrival list, `bnSolve` outputs the zero vector. -/
theorem bnSolve_nil {n : ℕ} (d : ℕ) (aMin : ℝ) (c : Fin n → ℝ) :
    bnSolve d aMin c [] = fun _ => 0 := by
  rfl

private theorem exp_sub_one_le_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ (Real.exp 1 - 1) * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hu1) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  linarith

private theorem bnStep_mono {n d : ℕ} {c a x : Fin n → ℝ} (hc : ∀ j, 0 < c j) (hd : 1 ≤ d)
    (hx : ∀ j, 0 ≤ x j) :
    (∀ j, x j ≤ (bnStep d c a x).1 j) ∧ 0 ≤ (bnStep d c a x).2 := by
  classical
  unfold bnStep
  set supp := univ.filter fun j : Fin n => 0 < a j
  by_cases h : supp.Nonempty
  · simp only [h, ↓reduceDIte]
    set δ := supp.inf' h fun j => c j / a j
    have hδ_pos : 0 < δ :=
      (Finset.lt_inf'_iff h).mpr fun j hj => div_pos (hc j) (Finset.mem_filter.mp hj).2
    refine ⟨fun j => ?_, hδ_pos.le⟩
    by_cases haj : 0 < a j
    · simp only [haj, ↓reduceIte]
      have harg : 0 ≤ a j * δ / c j := div_nonneg (mul_nonneg haj.le hδ_pos.le) (hc j).le
      have hexp : 1 ≤ Real.exp (a j * δ / c j) := Real.one_le_exp harg
      have hxd : 0 ≤ x j + 1 / (d : ℝ) := add_nonneg (hx j) (by positivity)
      nlinarith
    · simp only [haj, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceDIte, le_refl, implies_true, and_self]

private theorem bnServeAux_mono {n d : ℕ} {c a : Fin n → ℝ} (hc : ∀ j, 0 < c j) (hd : 1 ≤ d) :
    ∀ (fuel : ℕ) (x : Fin n → ℝ) (yt : ℝ), (∀ j, 0 ≤ x j) →
      (∀ j, x j ≤ (bnServeAux d c a fuel x yt).1 j) ∧ yt ≤ (bnServeAux d c a fuel x yt).2 := by
  intro fuel
  induction fuel with
  | zero => intro x yt _; exact ⟨fun _ => le_refl _, le_refl _⟩
  | succ fuel ih =>
    intro x yt hx
    unfold bnServeAux
    split_ifs
    · exact ⟨fun _ => le_refl _, le_refl _⟩
    · obtain ⟨hstep_x, hstep_y⟩ := bnStep_mono (a := a) hc hd hx
      obtain ⟨hrest_x, hrest_y⟩ := ih (bnStep d c a x).1 (yt + (bnStep d c a x).2)
        (fun j => le_trans (hx j) (hstep_x j))
      exact ⟨fun j => le_trans (hstep_x j) (hrest_x j), by linarith⟩

private theorem bnRunFrom_append {n d : ℕ} {aMin : ℝ} {c x : Fin n → ℝ}
    (rows₁ rows₂ : List (Fin n → ℝ)) :
    (bnRunFrom d aMin c x (rows₁ ++ rows₂)).1 =
      (bnRunFrom d aMin c x rows₁).1 ++
        (bnRunFrom d aMin c ((bnRunFrom d aMin c x rows₁).1.getLastD x) rows₂).1 := by
  induction rows₁ generalizing x with
  | nil => rfl
  | cons a rs ih =>
    simp only [List.cons_append, bnRunFrom, List.getLastD_cons]
    rw [ih]

private theorem getLastD_append_cons {α : Type*} (l₁ : List α) (b : α) (bs : List α) (d : α) :
    (l₁ ++ (b :: bs)).getLastD d = (b :: bs).getLastD b := by
  induction l₁ generalizing d with
  | nil => simp only [List.nil_append, List.getLastD_cons]
  | cons a as ih => simp only [List.cons_append, List.getLastD_cons, ih]

private theorem bnRunFrom_last_mono {n d : ℕ} {aMin : ℝ} {c : Fin n → ℝ}
    (hc : ∀ j, 0 < c j) (hd : 1 ≤ d) :
    ∀ (rows : List (Fin n → ℝ)) (x : Fin n → ℝ), (∀ j, 0 ≤ x j) →
      ∀ j, x j ≤ (bnRunFrom d aMin c x rows).1.getLastD x j := by
  intro rows
  induction rows with
  | nil => intro x _ _; exact le_refl _
  | cons a rs ih =>
    intro x hx j
    simp only [bnRunFrom, List.getLastD_cons]
    have h1 := (bnServeAux_mono (a := a) hc hd (⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ + 1) x 0 hx).1
    exact le_trans (h1 j) (ih _ (fun k => le_trans (hx k) (h1 k)) j)

theorem bnSolve_mono_append {n d : ℕ} {aMin : ℝ} {c : Fin n → ℝ} (hc : ∀ j, 0 < c j)
    (hd : 1 ≤ d) (rows₁ rows₂ : List (Fin n → ℝ)) (j : Fin n) :
    bnSolve d aMin c rows₁ j ≤ bnSolve d aMin c (rows₁ ++ rows₂) j := by
  unfold bnSolve
  have hx1 : ∀ k, 0 ≤ (bnRunFrom d aMin c (fun _ => 0) rows₁).1.getLastD (fun _ => 0) k :=
    fun k => bnRunFrom_last_mono hc hd rows₁ (fun _ => 0) (fun _ => le_refl 0) k
  rw [bnRunFrom_append]
  cases h2 : (bnRunFrom d aMin c
      ((bnRunFrom d aMin c (fun _ => 0) rows₁).1.getLastD (fun _ => 0)) rows₂).1 with
  | nil => simp only [List.append_nil, le_refl]
  | cons b bs =>
    rw [getLastD_append_cons]
    have hmono := bnRunFrom_last_mono (aMin := aMin) hc hd rows₂ _ hx1 j
    rw [h2] at hmono
    simpa only [List.getLastD_cons] using hmono

private theorem bnStep_primalCost_diff_le {n d : ℕ} {aMin δ : ℝ} {c a x : Fin n → ℝ}
    (hd : 1 ≤ d) (hc : ∀ j, 0 < c j) (ha : ValidRow d aMin a)
    (hx_nonneg : ∀ j, 0 ≤ x j) (hsum_lt : ∑ j, a j * x j < 1)
    (hδ_pos : 0 < δ) (hδ_le : ∀ j, 0 < a j → a j * δ / c j ≤ 1) :
    primalCost c (fun j => if 0 < a j then
        (x j + 1 / (d : ℝ)) * Real.exp (a j * δ / c j) - 1 / (d : ℝ) else x j) -
      primalCost c x ≤ 2 * (Real.exp 1 - 1) * δ := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  obtain ⟨_, hcard, hbounds, _⟩ := ha
  set supp := univ.filter fun j : Fin n => 0 < a j
  unfold primalCost
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin n,
      c j * (if 0 < a j then (x j + 1 / (d : ℝ)) * Real.exp (a j * δ / c j) - 1 / (d : ℝ)
        else x j) - c j * x j ≤
      (Real.exp 1 - 1) * δ * (a j * x j + (1 / (d : ℝ)) * a j) := by
    intro j
    by_cases haj : 0 < a j
    · simp only [haj, ↓reduceIte]
      have hdiff : c j * ((x j + 1 / (d : ℝ)) * Real.exp (a j * δ / c j) - 1 / (d : ℝ)) -
          c j * x j = c j * (x j + 1 / (d : ℝ)) * (Real.exp (a j * δ / c j) - 1) := by ring
      rw [hdiff]
      have hexp := exp_sub_one_le_mul (div_nonneg (mul_nonneg haj.le hδ_pos.le) (hc j).le)
        (hδ_le j haj)
      have hcoef : 0 ≤ c j * (x j + 1 / (d : ℝ)) :=
        mul_nonneg (hc j).le (add_nonneg (hx_nonneg j) (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hexp hcoef
      have hsimp : c j * (x j + 1 / (d : ℝ)) * ((Real.exp 1 - 1) * (a j * δ / c j)) =
          (Real.exp 1 - 1) * δ * (a j * x j + (1 / (d : ℝ)) * a j) := by
        have hcj : c j ≠ 0 := (hc j).ne'
        field_simp
      linarith
    · have ha0 : a j = 0 := le_antisymm (not_lt.mp haj) (hbounds j).1
      rw [ite_eq_right haj, ha0, zero_mul, mul_zero, add_zero, sub_self, mul_zero]
  calc
    ∑ j : Fin n, (c j * (if 0 < a j then
          (x j + 1 / (d : ℝ)) * Real.exp (a j * δ / c j) - 1 / (d : ℝ) else x j) - c j * x j)
        ≤ ∑ j : Fin n, (Real.exp 1 - 1) * δ * (a j * x j + (1 / (d : ℝ)) * a j) :=
      Finset.sum_le_sum fun j _ => hterm j
    _ = (Real.exp 1 - 1) * δ * ((∑ j, a j * x j) + (1 / (d : ℝ)) * ∑ j, a j) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (Real.exp 1 - 1) * δ * (1 + 1) := by
      have hsum_a : ∑ j, a j ≤ (d : ℝ) := by
        calc
          ∑ j, a j = ∑ j ∈ supp, a j := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
            have hnotpos : ¬0 < a j := fun h =>
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact le_antisymm (not_lt.mp hnotpos) (hbounds j).1
          _ ≤ ∑ _ ∈ supp, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hbounds j).2
          _ = (supp.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (d : ℝ) := by exact_mod_cast hcard
      have hdiv_le : (1 / (d : ℝ)) * ∑ j, a j ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hd_pos]
        exact hsum_a
      have he1 : 0 ≤ (Real.exp 1 - 1) * δ :=
        mul_nonneg (sub_nonneg.mpr (Real.one_le_exp zero_le_one)) hδ_pos.le
      exact mul_le_mul_of_nonneg_left (by linarith) he1
    _ = 2 * (Real.exp 1 - 1) * δ := by ring

private theorem bnStep_dual_bound {n d : ℕ} {aMin δ : ℝ} {c a x z : Fin n → ℝ}
    (hd : 1 ≤ d) (haMin : 0 < aMin) (ha : ValidRow d aMin a)
    (hx_nonneg : ∀ j, 0 ≤ x j) (hsum_lt : ∑ j, a j * x j < 1)
    (hinv : ∀ j, x j + 1 / (d : ℝ) = (1 / (d : ℝ)) * Real.exp (z j / c j))
    (hz_le : ∀ j, z j / c j ≤ Real.log ((d : ℝ) / aMin + 1) + 1)
    (hδ_le : ∀ j, 0 < a j → a j * δ / c j ≤ 1) (j : Fin n) :
    (z j + a j * δ) / c j ≤ Real.log ((d : ℝ) / aMin + 1) + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hbounds := ha.2.2.1
  have hmin := ha.2.2.2
  by_cases haj : 0 < a j
  · have hax_lt : a j * x j < 1 := by
      have hle : a j * x j ≤ ∑ k, a k * x k :=
        Finset.single_le_sum (f := fun k => a k * x k)
          (fun k _ => mul_nonneg (hbounds k).1 (hx_nonneg k)) (Finset.mem_univ j)
      linarith
    have hxj_lt : x j < 1 / aMin := by
      have h1 : aMin * x j ≤ a j * x j := mul_le_mul_of_nonneg_right (hmin j haj) (hx_nonneg j)
      rw [lt_div_iff₀ haMin]
      linarith
    have hexp_lt : Real.exp (z j / c j) < (d : ℝ) / aMin + 1 := by
      have h1 : (1 / (d : ℝ)) * Real.exp (z j / c j) < 1 / aMin + 1 / (d : ℝ) := by
        rw [← hinv j]
        linarith
      have h2 := mul_lt_mul_of_pos_left h1 hd_pos
      have hL : (d : ℝ) * ((1 / (d : ℝ)) * Real.exp (z j / c j)) = Real.exp (z j / c j) := by
        field_simp
      have hR : (d : ℝ) * (1 / aMin + 1 / (d : ℝ)) = (d : ℝ) / aMin + 1 := by field_simp
      linarith
    have hz_lt : z j / c j < Real.log ((d : ℝ) / aMin + 1) := by
      rw [← Real.log_exp (z j / c j)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    have hinc : a j * δ / c j ≤ 1 := hδ_le j haj
    have hsplit : (z j + a j * δ) / c j = z j / c j + a j * δ / c j := add_div _ _ _
    linarith
  · have ha0 : a j = 0 := le_antisymm (not_lt.mp haj) (hbounds j).1
    simpa only [ha0, zero_mul, add_zero] using hz_le j

private theorem bnStep_invariants {n d : ℕ} {aMin : ℝ} {c a x z : Fin n → ℝ}
    (hd : 1 ≤ d) (haMin : 0 < aMin) (hc : ∀ j, 0 < c j) (ha : ValidRow d aMin a)
    {j₀ : Fin n} (hj₀ : 0 < a j₀) (hbot : ∀ j, 0 < a j → c j₀ / a j₀ ≤ c j / a j)
    (hx_nonneg : ∀ j, 0 ≤ x j) (hsum_lt : ∑ j, a j * x j < 1)
    (hinv : ∀ j, x j + 1 / (d : ℝ) = (1 / (d : ℝ)) * Real.exp (z j / c j))
    (hz_le : ∀ j, z j / c j ≤ Real.log ((d : ℝ) / aMin + 1) + 1) :
    let p := bnStep d c a x
    (∀ j, 0 ≤ p.1 j) ∧ 0 < p.2 ∧
    (∀ j, p.1 j + 1 / (d : ℝ) = (1 / (d : ℝ)) * Real.exp ((z j + a j * p.2) / c j)) ∧
    (∀ j, (z j + a j * p.2) / c j ≤ Real.log ((d : ℝ) / aMin + 1) + 1) ∧
    primalCost c p.1 - primalCost c x ≤ 2 * (Real.exp 1 - 1) * p.2 ∧
    p.1 j₀ + 1 / (d : ℝ) = (x j₀ + 1 / (d : ℝ)) * Real.exp 1 := by
  classical
  have hbounds := ha.2.2.1
  set supp := univ.filter fun j : Fin n => 0 < a j
  have hj₀_mem : j₀ ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
  have hne : supp.Nonempty := ⟨j₀, hj₀_mem⟩
  set δ := supp.inf' hne fun j => c j / a j
  have hδ_eq : δ = c j₀ / a j₀ := le_antisymm
    (Finset.inf'_le (fun k => c k / a k) hj₀_mem)
    (Finset.le_inf' hne _ fun j hj => hbot j (Finset.mem_filter.mp hj).2)
  have hδ_pos : 0 < δ := by
    rw [hδ_eq]
    exact div_pos (hc j₀) hj₀
  have hδ_le : ∀ j, 0 < a j → a j * δ / c j ≤ 1 := fun j haj => by
    have hle : δ ≤ c j / a j := by
      rw [hδ_eq]
      exact hbot j haj
    rw [div_le_one (hc j)]
    exact (le_div_iff₀ haj).mp hle |> fun h => by linarith
  have hp_eq : bnStep d c a x =
      (fun j => if 0 < a j then (x j + 1 / (d : ℝ)) * Real.exp (a j * δ / c j) - 1 / (d : ℝ)
        else x j, δ) := by
    unfold bnStep
    simp only [supp, hne, ↓reduceDIte, δ]
  rw [hp_eq]
  dsimp only
  have hx'_nonneg : ∀ j, 0 ≤ (if 0 < a j then
      (x j + 1 / (d : ℝ)) * Real.exp (a j * δ / c j) - 1 / (d : ℝ) else x j) := fun j => by
    have hm := (bnStep_mono (a := a) hc hd hx_nonneg).1 j
    rw [hp_eq] at hm
    exact le_trans (hx_nonneg j) hm
  refine ⟨hx'_nonneg, hδ_pos, ?_,
    bnStep_dual_bound hd haMin ha hx_nonneg hsum_lt hinv hz_le hδ_le,
    bnStep_primalCost_diff_le hd hc ha hx_nonneg hsum_lt hδ_pos hδ_le, ?_⟩
  · intro j
    by_cases haj : 0 < a j
    · simp only [haj, ↓reduceIte, sub_add_cancel, hinv j, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · have ha0 : a j = 0 := le_antisymm (not_lt.mp haj) (hbounds j).1
      rw [ite_eq_right haj, ha0, zero_mul, add_zero]
      exact hinv j
  · have hratio : a j₀ * δ / c j₀ = 1 := by
      rw [hδ_eq]
      have ha0 : a j₀ ≠ 0 := hj₀.ne'
      have hc0 : c j₀ ≠ 0 := (hc j₀).ne'
      field_simp
    simp only [hj₀, ↓reduceIte, hratio, sub_add_cancel]

private theorem bnServeAux_invariants {n d : ℕ} {aMin : ℝ} {c a : Fin n → ℝ}
    (hd : 1 ≤ d) (haMin : 0 < aMin) (hc : ∀ j, 0 < c j) (ha : ValidRow d aMin a)
    {j₀ : Fin n} (hj₀ : 0 < a j₀) (hbot : ∀ j, 0 < a j → c j₀ / a j₀ ≤ c j / a j) :
    ∀ (fuel : ℕ) (x z : Fin n → ℝ) (yt : ℝ),
      (∀ j, 0 ≤ x j) →
      (∀ j, x j + 1 / (d : ℝ) = (1 / (d : ℝ)) * Real.exp (z j / c j)) →
      (∀ j, z j / c j ≤ Real.log ((d : ℝ) / aMin + 1) + 1) →
      let res := bnServeAux d c a fuel x yt
      (∀ j, 0 ≤ res.1 j) ∧ yt ≤ res.2 ∧
      (∀ j, res.1 j + 1 / (d : ℝ) =
        (1 / (d : ℝ)) * Real.exp ((z j + a j * (res.2 - yt)) / c j)) ∧
      (∀ j, (z j + a j * (res.2 - yt)) / c j ≤ Real.log ((d : ℝ) / aMin + 1) + 1) ∧
      primalCost c res.1 - primalCost c x ≤ 2 * (Real.exp 1 - 1) * (res.2 - yt) ∧
      ((1 ≤ ∑ j, a j * res.1 j) ∨
        (x j₀ + 1 / (d : ℝ)) * Real.exp (fuel : ℝ) ≤ res.1 j₀ + 1 / (d : ℝ)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x z yt hx hinv hz
    refine ⟨hx, le_refl _, ?_, ?_, ?_, Or.inr ?_⟩
    · intro j
      simpa only [bnServeAux, sub_self, mul_zero, add_zero] using hinv j
    · intro j
      simpa only [bnServeAux, sub_self, mul_zero, add_zero] using hz j
    · simp only [bnServeAux, sub_self, mul_zero, le_refl]
    · simp only [bnServeAux, Nat.cast_zero, Real.exp_zero, mul_one, le_refl]
  | succ fuel ih =>
    intro x z yt hx hinv hz
    unfold bnServeAux
    by_cases hcov : 1 ≤ ∑ j, a j * x j
    · rw [ite_eq_left hcov]
      refine ⟨hx, le_refl _, ?_, ?_, ?_, Or.inl hcov⟩
      · intro j
        simpa only [sub_self, mul_zero, add_zero] using hinv j
      · intro j
        simpa only [sub_self, mul_zero, add_zero] using hz j
      · simp only [sub_self, mul_zero, le_refl]
    · rw [ite_eq_right hcov]
      obtain ⟨hx1, hδ_pos, hinv1, hz1, hcost1, hgrow1⟩ :=
        bnStep_invariants hd haMin hc ha hj₀ hbot hx (not_le.mp hcov) hinv hz
      set p := bnStep d c a x
      set z1 : Fin n → ℝ := fun j => z j + a j * p.2
      obtain ⟨hx2, hy2, hinv2, hz2, hcost2, hcov2⟩ := ih p.1 z1 (yt + p.2) hx1 hinv1 hz1
      have hshift : ∀ j, z1 j + a j * ((bnServeAux d c a fuel p.1 (yt + p.2)).2 - (yt + p.2)) =
          z j + a j * ((bnServeAux d c a fuel p.1 (yt + p.2)).2 - yt) := fun j => by
        simp only [z1]
        ring
      refine ⟨hx2, by linarith, fun j => by rw [← hshift j]; exact hinv2 j,
        fun j => by rw [← hshift j]; exact hz2 j, by linarith, ?_⟩
      rcases hcov2 with hok | hgrow2
      · exact Or.inl hok
      · right
        calc
          (x j₀ + 1 / (d : ℝ)) * Real.exp ((fuel + 1 : ℕ) : ℝ)
              = (x j₀ + 1 / (d : ℝ)) * (Real.exp 1 * Real.exp (fuel : ℝ)) := by
                push_cast
                rw [add_comm (fuel : ℝ) 1, Real.exp_add]
          _ = ((x j₀ + 1 / (d : ℝ)) * Real.exp 1) * Real.exp (fuel : ℝ) := by ring
          _ = (p.1 j₀ + 1 / (d : ℝ)) * Real.exp (fuel : ℝ) := by rw [← hgrow1]
          _ ≤ (bnServeAux d c a fuel p.1 (yt + p.2)).1 j₀ + 1 / (d : ℝ) := hgrow2

private theorem bnServeRow_invariants {n d : ℕ} {aMin : ℝ} {c a x z : Fin n → ℝ}
    (hd : 1 ≤ d) (haMin : 0 < aMin) (hc : ∀ j, 0 < c j) (ha : ValidRow d aMin a)
    (hx : ∀ j, 0 ≤ x j)
    (hinv : ∀ j, x j + 1 / (d : ℝ) = (1 / (d : ℝ)) * Real.exp (z j / c j))
    (hz : ∀ j, z j / c j ≤ Real.log ((d : ℝ) / aMin + 1) + 1) :
    let res := bnServeRow d aMin c a x
    (∀ j, 0 ≤ res.1 j) ∧ 0 ≤ res.2 ∧ (1 ≤ ∑ j, a j * res.1 j) ∧
    (∀ j, res.1 j + 1 / (d : ℝ) = (1 / (d : ℝ)) * Real.exp ((z j + a j * res.2) / c j)) ∧
    (∀ j, (z j + a j * res.2) / c j ≤ Real.log ((d : ℝ) / aMin + 1) + 1) ∧
    primalCost c res.1 - primalCost c x ≤ 2 * (Real.exp 1 - 1) * res.2 := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have ⟨⟨j1, hj1⟩, _, hbounds, hmin⟩ := ha
  set supp := univ.filter fun j : Fin n => 0 < a j
  have hne : supp.Nonempty := ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩⟩
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hne fun j => c j / a j
  have hj₀ : 0 < a j₀ := (Finset.mem_filter.mp hj₀_mem).2
  have hbot : ∀ j, 0 < a j → c j₀ / a j₀ ≤ c j / a j := fun j hj => by
    rw [← hj₀_eq]
    exact Finset.inf'_le (fun k => c k / a k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  unfold bnServeRow
  obtain ⟨hx1, hy1, hinv1, hz1, hcost1, hcov1⟩ :=
    bnServeAux_invariants hd haMin hc ha hj₀ hbot (⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ + 1)
      x z 0 hx hinv hz
  simp only [sub_zero] at hinv1 hz1 hcost1
  refine ⟨hx1, hy1, ?_, hinv1, hz1, hcost1⟩
  rcases hcov1 with hok | hgrow
  · exact hok
  · have hlog_le : Real.log ((d : ℝ) / aMin + 1) ≤
        ((⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ + 1 : ℕ) : ℝ) := by
      have h1 : Real.log ((d : ℝ) / aMin + 1) ≤ (⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ : ℝ) :=
        Nat.le_ceil _
      cast_linarith
    have hexp_ge : (d : ℝ) / aMin + 1 ≤
        Real.exp ((⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ + 1 : ℕ) : ℝ) := by
      calc
        (d : ℝ) / aMin + 1 = Real.exp (Real.log ((d : ℝ) / aMin + 1)) :=
          (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ + 1 : ℕ) : ℝ) :=
          Real.exp_le_exp.mpr hlog_le
    have hx_ge : 1 / aMin ≤ (bnServeAux d c a (⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ + 1) x 0).1 j₀ := by
      have h1 : (1 / (d : ℝ)) * ((d : ℝ) / aMin + 1) ≤
          (x j₀ + 1 / (d : ℝ)) * Real.exp ((⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ + 1 : ℕ) : ℝ) := by
        have hxd : 1 / (d : ℝ) ≤ x j₀ + 1 / (d : ℝ) := by linarith [hx j₀]
        have hxd_nn : 0 ≤ x j₀ + 1 / (d : ℝ) := by
          have : (0 : ℝ) < 1 / (d : ℝ) := by positivity
          linarith [hx j₀]
        exact mul_le_mul hxd hexp_ge (by positivity) hxd_nn
      have hL : (1 / (d : ℝ)) * ((d : ℝ) / aMin + 1) = 1 / aMin + 1 / (d : ℝ) := by field_simp
      linarith
    have hterm : 1 ≤ a j₀ * (bnServeAux d c a (⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ + 1) x 0).1 j₀ := by
      calc
        (1 : ℝ) = aMin * (1 / aMin) := by field_simp
        _ ≤ a j₀ * (bnServeAux d c a (⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ + 1) x 0).1 j₀ :=
          mul_le_mul (hmin j₀ hj₀) hx_ge (by positivity) (hbounds j₀).1
    exact le_trans hterm (Finset.single_le_sum
      (f := fun k => a k * (bnServeAux d c a (⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ + 1) x 0).1 k)
      (fun k _ => mul_nonneg (hbounds k).1 (hx1 k)) (Finset.mem_univ j₀))

private theorem bnRunFrom_snd_length {n d : ℕ} {aMin : ℝ} {c x : Fin n → ℝ}
    (rows : List (Fin n → ℝ)) :
    (bnRunFrom d aMin c x rows).2.length = rows.length := by
  induction rows generalizing x with
  | nil => rfl
  | cons a rs ih => simp only [bnRunFrom, List.length_cons, ih]

private theorem bnRunFrom_invariants {n d : ℕ} {aMin : ℝ} {c : Fin n → ℝ}
    (hd : 1 ≤ d) (haMin : 0 < aMin) (hc : ∀ j, 0 < c j) :
    ∀ (rows : List (Fin n → ℝ)) (x z : Fin n → ℝ),
      (∀ a ∈ rows, ValidRow d aMin a) →
      (∀ j, 0 ≤ x j) →
      (∀ j, x j + 1 / (d : ℝ) = (1 / (d : ℝ)) * Real.exp (z j / c j)) →
      (∀ j, z j / c j ≤ Real.log ((d : ℝ) / aMin + 1) + 1) →
      let res := bnRunFrom d aMin c x rows
      let xEnd := res.1.getLastD x
      IsPrimalFeasible rows xEnd ∧
      (∀ t : Fin rows.length, 0 ≤ res.2[t.val]'(by rw [bnRunFrom_snd_length]; exact t.isLt)) ∧
      (∀ j, (z j + ∑ t : Fin rows.length,
          rows[t.val] j * res.2[t.val]'(by rw [bnRunFrom_snd_length]; exact t.isLt)) / c j ≤
        Real.log ((d : ℝ) / aMin + 1) + 1) ∧
      primalCost c xEnd - primalCost c x ≤
        2 * (Real.exp 1 - 1) *
          ∑ t : Fin rows.length, res.2[t.val]'(by rw [bnRunFrom_snd_length]; exact t.isLt) := by
  intro rows
  induction rows with
  | nil =>
    intro x z _ hx _ hz
    refine ⟨⟨hx, fun _ h => absurd h List.not_mem_nil⟩, fun t => t.elim0, ?_, ?_⟩
    · intro j
      simpa only [List.length_nil, Fin.sum_univ_zero, add_zero] using hz j
    · simp only [bnRunFrom, List.getLastD_nil, sub_self, List.length_nil, Fin.sum_univ_zero,
        mul_zero, le_refl]
  | cons a rs ih =>
    intro x z hrows hx hinv hz
    have ha : ValidRow d aMin a := hrows a List.mem_cons_self
    have hrs : ∀ b ∈ rs, ValidRow d aMin b := fun b hb => hrows b (List.mem_cons_of_mem a hb)
    obtain ⟨hx1, hy1, hcov1, hinv1, hz1, hcost1⟩ :=
      bnServeRow_invariants hd haMin hc ha hx hinv hz
    set step := bnServeRow d aMin c a x
    set z1 : Fin n → ℝ := fun j => z j + a j * step.2
    obtain ⟨hfeas, hy_nonneg, hz_end, hcost_end⟩ := ih step.1 z1 hrs hx1 hinv1 hz1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [bnRunFrom, List.getLastD_cons]
      refine ⟨hfeas.1, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hbrs
      · have hmono := bnRunFrom_last_mono (aMin := aMin) hc hd rs step.1 hx1
        exact le_trans hcov1 (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hmono j) (ha.2.2.1 j).1)
      · exact hfeas.2 b hbrs
    · intro t
      cases t using Fin.cases with
      | zero => simpa only [bnRunFrom, Fin.val_zero, List.getElem_cons_zero] using hy1
      | succ t' => simpa only [bnRunFrom, Fin.val_succ, List.getElem_cons_succ] using hy_nonneg t'
    · intro j
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [bnRunFrom, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, ← add_assoc]
      exact hz_end j
    · simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [bnRunFrom, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, List.getLastD_cons]
      linarith

/-- **Buchbinder–Naor online primal–dual covering (`[BuchbinderNaor2009]`):** primal feasibility
and scaled dual certificate establishing the competitive ratio
`2 (e - 1) (log (d / aMin + 1) + 1)`. -/
theorem bnSolve_feasible_and_dual_bound {n d : ℕ} {aMin : ℝ} {c : Fin n → ℝ}
    {rows : List (Fin n → ℝ)} (hd : 1 ≤ d) (haMin : 0 < aMin) (hc : ∀ j, 0 < c j)
    (hrows : ∀ a ∈ rows, ValidRow d aMin a) :
    IsPrimalFeasible rows (bnSolve d aMin c rows) ∧
      ∃ yScaled : Fin rows.length → ℝ, IsDualFeasible rows c yScaled ∧
        primalCost c (bnSolve d aMin c rows) ≤
          2 * (Real.exp 1 - 1) * (Real.log ((d : ℝ) / aMin + 1) + 1) * dualObj yScaled := by
  have hd_div : (0 : ℝ) < (d : ℝ) / aMin := by positivity
  have hlog_nonneg : 0 ≤ Real.log ((d : ℝ) / aMin + 1) := Real.log_nonneg (by linarith)
  have hL_pos : 0 < Real.log ((d : ℝ) / aMin + 1) + 1 := by linarith
  obtain ⟨hfeas, hy_nonneg, hz_end, hcost⟩ :=
    bnRunFrom_invariants hd haMin hc rows (fun _ => 0) (fun _ => 0) hrows
      (fun _ => le_refl 0)
      (fun j => by simp only [zero_div, Real.exp_zero, mul_one, zero_add])
      (fun j => by simp only [zero_div]; linarith)
  have hcost0 : primalCost c (fun _ => 0) = 0 := by
    simp only [primalCost, mul_zero, Finset.sum_const_zero]
  rw [hcost0, sub_zero] at hcost
  set L := Real.log ((d : ℝ) / aMin + 1) + 1
  let yScaled : Fin rows.length → ℝ := fun t =>
    (bnRunFrom d aMin c (fun _ => 0) rows).2[t.val]'(by rw [bnRunFrom_snd_length]; exact t.isLt) / L
  refine ⟨hfeas, yScaled, ⟨fun t => div_nonneg (hy_nonneg t) hL_pos.le, fun j => ?_⟩, ?_⟩
  · have hzj := hz_end j
    simp only [zero_add] at hzj
    have hmul : (∑ t : Fin rows.length, rows[t.val] j *
        (bnRunFrom d aMin c (fun _ => 0) rows).2[t.val]'(by
          rw [bnRunFrom_snd_length]; exact t.isLt)) ≤ c j * L :=
      (div_le_iff₀ (hc j)).mp hzj |> fun h => by linarith
    have hfactor : (∑ t : Fin rows.length, rows[t.val] j * yScaled t) =
        (∑ t : Fin rows.length, rows[t.val] j *
          (bnRunFrom d aMin c (fun _ => 0) rows).2[t.val]'(by
            rw [bnRunFrom_snd_length]; exact t.isLt)) / L := by
      simp only [yScaled, mul_div_assoc, Finset.sum_div]
    rw [hfactor, div_le_iff₀ hL_pos]
    exact hmul
  · have hdual : dualObj yScaled =
        (∑ t : Fin rows.length, (bnRunFrom d aMin c (fun _ => 0) rows).2[t.val]'(by
          rw [bnRunFrom_snd_length]; exact t.isLt)) / L := by
      simp only [dualObj, yScaled, Finset.sum_div]
    rw [hdual]
    have hL_ne : L ≠ 0 := hL_pos.ne'
    have hcancel : 2 * (Real.exp 1 - 1) * L *
        ((∑ t : Fin rows.length,
          (bnRunFrom d aMin c (fun _ => 0) rows).2[t.val]'(by
            rw [bnRunFrom_snd_length]; exact t.isLt)) / L) =
        2 * (Real.exp 1 - 1) *
          ∑ t : Fin rows.length, (bnRunFrom d aMin c (fun _ => 0) rows).2[t.val]'(by
            rw [bnRunFrom_snd_length]; exact t.isLt) := by
      field_simp
    rw [hcancel]
    exact hcost

/-- **Buchbinder–Naor competitive ratio against every feasible fractional solution**. -/
theorem bnSolve_primalCost_le {n d : ℕ} {aMin : ℝ} {c xStar : Fin n → ℝ}
    {rows : List (Fin n → ℝ)} (hd : 1 ≤ d) (haMin : 0 < aMin) (hc : ∀ j, 0 < c j)
    (hrows : ∀ a ∈ rows, ValidRow d aMin a) (hfeas : IsPrimalFeasible rows xStar) :
    primalCost c (bnSolve d aMin c rows) ≤
      2 * (Real.exp 1 - 1) * (Real.log ((d : ℝ) / aMin + 1) + 1) * primalCost c xStar := by
  obtain ⟨_, yScaled, hdual, hbound⟩ := bnSolve_feasible_and_dual_bound hd haMin hc hrows
  have hd_div : (0 : ℝ) < (d : ℝ) / aMin := by positivity
  have hlog_nonneg : 0 ≤ Real.log ((d : ℝ) / aMin + 1) := Real.log_nonneg (by linarith)
  have hcoef : 0 ≤ 2 * (Real.exp 1 - 1) * (Real.log ((d : ℝ) / aMin + 1) + 1) := by
    have he1 : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
    nlinarith
  exact le_trans hbound (mul_le_mul_of_nonneg_left (dualObj_le_primalCost hfeas hdual) hcoef)

open scoped Classical in
/-- **`aMin`-free truncated online fractional covering compiler:** truncates small row entries
below `1 / (2 d)` and runs unconstrained (`x ≥ 0`, not box-clamped to `x ≤ 1`) `bnSolve`,
giving an `aMin`-free feasible cover benchmarked against `[0, 1]`-bounded optima `xStar ≤ 1`. -/
noncomputable def bnSolveTruncated {n : ℕ} (d : ℕ) (c : Fin n → ℝ)
    (rows : List (Fin n → ℝ)) : Fin n → ℝ :=
  bnSolve d (1 / (2 * (d : ℝ))) c
    (rows.map fun a j => if 1 / (2 * (d : ℝ)) ≤ a j then a j else 0)

open scoped Classical in
private theorem truncated_row_half_cover {n d : ℕ} {a xStar : Fin n → ℝ} (hd : 1 ≤ d)
    (hcard : #{j : Fin n | 0 < a j} ≤ d) (hbounds : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (hcov : 1 ≤ ∑ j, a j * xStar j) (hbox : ∀ j, xStar j ≤ 1) :
    let τ : ℝ := 1 / (2 * (d : ℝ))
    (1 / 2 : ℝ) ≤ ∑ j, (if τ ≤ a j then a j else 0) * xStar j := by
  intro τ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hτ_pos : 0 < τ := by positivity
  let trunc : Fin n → ℝ := fun j => if τ ≤ a j then a j else 0
  have hsmall : ∑ j, (a j - trunc j) * xStar j ≤ 1 / 2 := by
    set supp := univ.filter fun j : Fin n => 0 < a j
    have hsub : ∑ j, (a j - trunc j) * xStar j = ∑ j ∈ supp, (a j - trunc j) * xStar j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
      have ha0 : a j = 0 := le_antisymm (not_lt.mp fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hbounds j).1
      simp only [trunc, ha0, not_le.mpr hτ_pos, ↓reduceIte, sub_self, zero_mul]
    rw [hsub]
    calc
      ∑ j ∈ supp, (a j - trunc j) * xStar j ≤ ∑ _ ∈ supp, τ := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hge : τ ≤ a j
        · simp only [trunc, hge, ↓reduceIte, sub_self, zero_mul, hτ_pos.le]
        · simp only [trunc, hge, ↓reduceIte, sub_zero]
          exact le_trans (mul_le_of_le_one_right (hbounds j).1 (hbox j))
            (le_of_lt (not_le.mp hge))
      _ = (supp.card : ℝ) * τ := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hτ_pos.le
      _ = 1 / 2 := by
        simp only [τ]
        field_simp
  have hsplit : ∑ j, a j * xStar j =
      (∑ j, trunc j * xStar j) + ∑ j, (a j - trunc j) * xStar j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  linarith

open scoped Classical in
private theorem truncated_row_valid {n d : ℕ} {a xStar : Fin n → ℝ} {τ : ℝ}
    (hcard : #{j : Fin n | 0 < a j} ≤ d) (hbounds : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (hhalf : (1 / 2 : ℝ) ≤ ∑ j, (if τ ≤ a j then a j else 0) * xStar j) :
    ValidRow d τ (fun j => if τ ≤ a j then a j else 0) := by
  let trunc : Fin n → ℝ := fun j => if τ ≤ a j then a j else 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hzero : ∑ j, trunc j * xStar j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hge0 : 0 ≤ trunc j := by
        simp only [trunc]
        split_ifs
        · exact (hbounds j).1
        · exact le_refl 0
      have hle0 : trunc j ≤ 0 := hno j
      rw [le_antisymm hle0 hge0, zero_mul]
    linarith
  · refine le_trans (Finset.card_le_card fun j hj => ?_) hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    split_ifs at hj
    · exact hj
    · exact absurd hj (lt_irrefl _)
  · intro j
    dsimp only
    split_ifs
    · exact hbounds j
    · exact ⟨le_refl 0, zero_le_one⟩
  · intro j hj
    dsimp only at hj ⊢
    split_ifs at hj with hge
    · simp only [hge, ↓reduceIte]
    · exact absurd hj (lt_irrefl _)

open scoped Classical in
/-- Feasibility (unconstrained `x ≥ 0`) and competitive guarantee of `bnSolveTruncated` against
any `[0, 1]`-bounded feasible optimum `xStar ≤ 1`. -/
theorem bnSolveTruncated_primalCost_le {n d : ℕ} {c xStar : Fin n → ℝ} {rows : List (Fin n → ℝ)}
    (hd : 1 ≤ d) (hc : ∀ j, 0 < c j)
    (hrows : ∀ a ∈ rows, #{j : Fin n | 0 < a j} ≤ d ∧ ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (hfeas : IsPrimalFeasible rows xStar) (hbox : ∀ j, xStar j ≤ 1) :
    IsPrimalFeasible rows (bnSolveTruncated d c rows) ∧
      primalCost c (bnSolveTruncated d c rows) ≤
        4 * (Real.exp 1 - 1) * (Real.log (2 * (d : ℝ) ^ 2 + 1) + 1) *
          primalCost c xStar := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set τ : ℝ := 1 / (2 * (d : ℝ))
  have hτ_pos : 0 < τ := by positivity
  let trunc : (Fin n → ℝ) → (Fin n → ℝ) := fun a j => if τ ≤ a j then a j else 0
  set rows' := rows.map trunc
  have hhalf : ∀ a ∈ rows, (1 / 2 : ℝ) ≤ ∑ j, trunc a j * xStar j := fun a ha =>
    truncated_row_half_cover hd (hrows a ha).1 (hrows a ha).2 (hfeas.2 a ha) hbox
  have hrows' : ∀ a' ∈ rows', ValidRow d τ a' := by
    intro a' ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    exact truncated_row_valid (hrows a ha).1 (hrows a ha).2 (hhalf a ha)
  have hfeas' : IsPrimalFeasible rows' (fun j => 2 * xStar j) := by
    refine ⟨fun j => by linarith [hfeas.1 j], fun a' ha' => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    have hmul : ∑ j, trunc a j * (2 * xStar j) = 2 * ∑ j, trunc a j * xStar j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith [hhalf a ha]
  have hsolve := bnSolve_feasible_and_dual_bound hd hτ_pos hc hrows'
  have hbound := bnSolve_primalCost_le hd hτ_pos hc hrows' hfeas'
  refine ⟨⟨hsolve.1.1, fun a ha => ?_⟩, ?_⟩
  · have hcov' := hsolve.1.2 (trunc a) (List.mem_map_of_mem ha)
    refine le_trans hcov' (Finset.sum_le_sum fun j _ => ?_)
    have hle : trunc a j ≤ a j := by
      simp only [trunc]
      split_ifs
      · exact le_refl _
      · exact ((hrows a ha).2 j).1
    exact mul_le_mul_of_nonneg_right hle (hsolve.1.1 j)
  · have harg : (d : ℝ) / τ + 1 = 2 * (d : ℝ) ^ 2 + 1 := by
      simp only [τ]
      field_simp
    have hcost2 : primalCost c (fun j => 2 * xStar j) = 2 * primalCost c xStar := by
      simp only [primalCost, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [harg, hcost2] at hbound
    change primalCost c (bnSolve d τ c rows') ≤ _
    linarith

/-! ### 3. Exact `harmonic d` Fractional Online Covering Lower Bound -/

/-- Deterministic monotone online fractional covering solver on `n` variables. -/
structure OnlineFractionalSolver (n : ℕ) where
  /-- Current fractional solution after seeing prefix `rows`. -/
  solve : List (Fin n → ℝ) → Fin n → ℝ
  /-- Nonnegativity at every prefix. -/
  nonneg : ∀ rows j, 0 ≤ solve rows j
  /-- Monotonicity on row arrival. -/
  mono : ∀ rows a j, solve rows j ≤ solve (rows ++ [a]) j
  /-- Immediate coverage of every valid unit-minimum covering row after valid prefixes. -/
  covers : ∀ rows a, (∀ b ∈ rows, ValidRow n 1 b) → ValidRow n 1 a →
    1 ≤ ∑ j, a j * solve (rows ++ [a]) j

private theorem validRow_indicator {n d : ℕ} (S : Finset (Fin n)) (hSne : S.Nonempty)
    (hcard : #S ≤ d) : ValidRow d 1 (fun j => if j ∈ S then 1 else 0) := by
  classical
  obtain ⟨j0, hj0⟩ := hSne
  refine ⟨⟨j0, by simp only [hj0, ↓reduceIte, zero_lt_one]⟩, ?_, ?_, ?_⟩
  · have hfilt : (univ.filter fun j : Fin n => (0 : ℝ) < if j ∈ S then 1 else 0) = S := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hj <;> simp [hj]
    rw [hfilt]
    exact hcard
  · intro j
    dsimp only
    split_ifs <;> norm_num
  · intro j hj
    dsimp only at hj ⊢
    split_ifs at hj with hjS
    · simp only [hjS, ↓reduceIte, le_refl]
    · exact absurd hj (lt_irrefl _)

private theorem fractional_harmonic_prefix {d : ℕ} (A : OnlineFractionalSolver d) :
    ∀ k ≤ d, ∃ (rows : List (Fin d → ℝ)) (S : Finset (Fin d)),
      rows.length = k ∧ S.card = d - k ∧
      (∀ a ∈ rows, ValidRow d 1 a ∧ ∀ j ∈ S, a j = 1) ∧
      (∑ i ∈ range k, ((d - i : ℕ) : ℝ)⁻¹) ≤ ∑ j ∈ Sᶜ, A.solve rows j := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], Finset.univ, rfl, by simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_zero],
      fun _ h => absurd h List.not_mem_nil, ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, Finset.compl_univ, le_refl]
  | succ k ih =>
    intro hk
    obtain ⟨rows, S, hlen, hcard, hrows, hsum⟩ := ih (by omega)
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a : Fin d → ℝ := fun j => if j ∈ S then 1 else 0
    have ha_valid : ValidRow d 1 a := validRow_indicator S hSne (by omega)
    have hcov : 1 ≤ ∑ j ∈ S, A.solve (rows ++ [a]) j := by
      have h1 := A.covers rows a (fun b hb => (hrows b hb).1) ha_valid
      have hsum_eq : ∑ j, a j * A.solve (rows ++ [a]) j = ∑ j ∈ S, A.solve (rows ++ [a]) j := by
        simp only [a, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      linarith
    obtain ⟨jMax, hjMax_mem, hjMax_le⟩ :=
      Finset.exists_max_image S (fun j => A.solve (rows ++ [a]) j) hSne
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hSne)
    have hjMax_ge : ((d - k : ℕ) : ℝ)⁻¹ ≤ A.solve (rows ++ [a]) jMax := by
      have hle : ∑ j ∈ S, A.solve (rows ++ [a]) j ≤
          (S.card : ℝ) * A.solve (rows ++ [a]) jMax := by
        calc
          ∑ j ∈ S, A.solve (rows ++ [a]) j ≤ ∑ _ ∈ S, A.solve (rows ++ [a]) jMax :=
            Finset.sum_le_sum fun j hj => hjMax_le j hj
          _ = (S.card : ℝ) * A.solve (rows ++ [a]) jMax := by
            simp only [Finset.sum_const, nsmul_eq_mul]
      have h1 : 1 ≤ ((d - k : ℕ) : ℝ) * A.solve (rows ++ [a]) jMax := by
        rw [← hcard]
        linarith
      have hpos : (0 : ℝ) < ((d - k : ℕ) : ℝ) := by
        rw [← hcard]
        exact hcard_pos
      rw [inv_le_iff_one_le_mul₀ hpos]
      linarith
    refine ⟨rows ++ [a], S.erase jMax, by simp only [List.length_append, List.length_singleton,
      hlen], by rw [Finset.card_erase_of_mem hjMax_mem, hcard]; omega, ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hbr | hba
      · exact ⟨(hrows b hbr).1, fun j hj => (hrows b hbr).2 j (Finset.mem_of_mem_erase hj)⟩
      · simp only [List.mem_singleton] at hba
        subst hba
        exact ⟨ha_valid, fun j hj => by simp only [a, Finset.mem_of_mem_erase hj, ↓reduceIte]⟩
    · have hcompl : (S.erase jMax)ᶜ = insert jMax Sᶜ := by
        ext j
        simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
        tauto
      have hnotmem : jMax ∉ Sᶜ := by simp only [Finset.mem_compl, not_not, hjMax_mem]
      rw [Finset.sum_range_succ, hcompl, Finset.sum_insert hnotmem]
      have hmono_prev : ∑ j ∈ Sᶜ, A.solve rows j ≤ ∑ j ∈ Sᶜ, A.solve (rows ++ [a]) j :=
        Finset.sum_le_sum fun j _ => A.mono rows a j
      linarith

private theorem harmonic_eq_rev_sum_add_one {d : ℕ} (hd : 1 ≤ d) :
    (harmonic d : ℝ) = (∑ i ∈ range (d - 1), ((d - i : ℕ) : ℝ)⁻¹) + 1 := by
  unfold harmonic
  push_cast
  have hd_eq : d = (d - 1) + 1 := by omega
  conv_lhs => rw [hd_eq, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, inv_one]
  congr 1
  refine Finset.sum_bij (fun i _ => d - 2 - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_range] at hi₁ hi₂
    omega
  · intro b hb
    simp only [Finset.mem_range] at hb
    exact ⟨d - 2 - b, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    simp only [Finset.mem_range] at hi
    have heq : d - (d - 2 - i) = i + 1 + 1 := by omega
    rw [heq]
    push_cast
    ring

/-- **Exact `harmonic d` fractional online covering lower bound** (`1 ≤ d`,
`[BuchbinderNaor2009]`). -/
theorem exists_fractional_harmonic_witness {d : ℕ} (hd : 1 ≤ d) (A : OnlineFractionalSolver d) :
    ∃ (rows : List (Fin d → ℝ)) (jStar : Fin d),
      rows.length = d ∧ (∀ a ∈ rows, ValidRow d 1 a ∧ a jStar = 1) ∧
      (harmonic d : ℝ) ≤ primalCost (fun _ => 1) (A.solve rows) := by
  classical
  obtain ⟨rows, S, hlen, hcard, hrows, hsum⟩ :=
    fractional_harmonic_prefix A (d - 1) (Nat.sub_le d 1)
  have hcard1 : S.card = 1 := by omega
  obtain ⟨jStar, hjStar_eq⟩ := Finset.card_eq_one.mp hcard1
  let aLast : Fin d → ℝ := fun j => if j ∈ ({jStar} : Finset (Fin d)) then 1 else 0
  have haLast_valid : ValidRow d 1 aLast :=
    validRow_indicator {jStar} (Finset.singleton_nonempty jStar) (by simp [hd])
  have hcovLast : 1 ≤ A.solve (rows ++ [aLast]) jStar := by
    have h1 := A.covers rows aLast (fun b hb => (hrows b hb).1) haLast_valid
    have hsum_eq : ∑ j, aLast j * A.solve (rows ++ [aLast]) j =
        A.solve (rows ++ [aLast]) jStar := by
      simp only [aLast, Finset.mem_singleton, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    linarith
  refine ⟨rows ++ [aLast], jStar,
    (by simp only [List.length_append, List.length_singleton, hlen]; omega), ?_, ?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with hbr | hbl
    · exact ⟨(hrows b hbr).1, (hrows b hbr).2 jStar
        (by rw [hjStar_eq]; exact Finset.mem_singleton_self _)⟩
    · simp only [List.mem_singleton] at hbl
      subst hbl
      exact ⟨haLast_valid, by simp only [aLast, Finset.mem_singleton, ↓reduceIte]⟩
  · have hcompl : Sᶜ = Finset.univ.erase jStar := by
      ext j
      simp only [Finset.mem_compl, hjStar_eq, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_univ, and_true]
    have hcost : primalCost (fun _ => 1) (A.solve (rows ++ [aLast])) =
        A.solve (rows ++ [aLast]) jStar + ∑ j ∈ Sᶜ, A.solve (rows ++ [aLast]) j := by
      simp only [primalCost, one_mul, hcompl, Finset.add_sum_erase _ _ (Finset.mem_univ jStar)]
    have hmono_prev : ∑ j ∈ Sᶜ, A.solve rows j ≤ ∑ j ∈ Sᶜ, A.solve (rows ++ [aLast]) j :=
      Finset.sum_le_sum fun j _ => A.mono rows aLast j
    rw [harmonic_eq_rev_sum_add_one hd, hcost]
    linarith

/-! ### 4. AAABN Online Randomized Integral Set Cover (`O(log d · log n)`) -/

/-- Characteristic `{0, 1}` covering row of `S : Finset (Fin m)`. -/
private noncomputable def setCoverRow {m : ℕ} (S : Finset (Fin m)) (j : Fin m) : ℝ :=
  if j ∈ S then 1 else 0

/-- Cost `∑ j ∈ C, c j` of an integral subfamily `C : Finset (Fin m)`. -/
@[expose] noncomputable def integralCost {m : ℕ} (c : Fin m → ℝ) (C : Finset (Fin m)) : ℝ :=
  ∑ j ∈ C, c j

open scoped Classical in
/-- Conditional telescoping inclusion probability raising marginal `p` to `q` in `[0, 1]`. -/
private noncomputable def telescopeProb (p q : ℝ) : I :=
  let p' := max 0 (min 1 p)
  let q' := max p' (min 1 q)
  ⟨if p' = 1 then 1 else (q' - p') / (1 - p'), by
    have hp0 : 0 ≤ p' := le_max_left 0 _
    have hp1 : p' ≤ 1 := max_le zero_le_one (min_le_left 1 p)
    have hqp : p' ≤ q' := le_max_left p' _
    have hq1 : q' ≤ 1 := max_le hp1 (min_le_left 1 q)
    split_ifs with h
    · exact ⟨zero_le_one, le_refl 1⟩
    · have hpos : 0 < 1 - p' := sub_pos.mpr (lt_of_le_of_ne hp1 h)
      exact ⟨div_nonneg (sub_nonneg.mpr hqp) hpos.le,
        (div_le_one hpos).mpr (by linarith)⟩⟩

open scoped Classical in
private noncomputable def roundStep {m r : ℕ} (c : Fin m → ℝ) (S : Finset (Fin m))
    (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m))
    (flips : Fin r → Fin m → Bool) : (Fin r → Finset (Fin m)) × Finset (Fin m) :=
  let streams' : Fin r → Finset (Fin m) := fun k =>
    streams k ∪ univ.filter fun j => flips k j = true
  let randCov := univ.biUnion streams'
  let backup' :=
    if (S ∩ (randCov ∪ backup)).Nonempty then backup
    else if hS : S.Nonempty then insert (S.exists_min_image c hS).choose backup else backup
  (streams', backup')

open scoped Classical in
/-- Online randomized set-cover rounding with `r` independent telescoping `PMF.coin` streams
driven by `bnServeRow d 1 c` plus minimum-cost backup on uncovered arrivals. -/
private noncomputable def onlineSetCoverRoundAux {m : ℕ} (d r : ℕ) (c x : Fin m → ℝ)
    (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m)) :
    List (Finset (Fin m)) → PMF (List (Finset (Fin m)))
  | [] => PMF.pure []
  | S :: rest =>
      let x' := (bnServeRow d 1 c (setCoverRow S) x).1
      (PMF.pi fun _ : Fin r => PMF.pi fun j : Fin m =>
        PMF.coin (telescopeProb (x j) (x' j))).bind fun flips =>
        let st := roundStep c S streams backup flips
        let cur := univ.biUnion st.1 ∪ st.2
        (onlineSetCoverRoundAux d r c x' st.1 st.2 rest).map (cur :: ·)

/-- Online randomized integral set-cover solver starting from `x = 0` and empty sets. -/
noncomputable def onlineSetCoverRound {m : ℕ} (d r : ℕ) (c : Fin m → ℝ)
    (arrivals : List (Finset (Fin m))) : PMF (List (Finset (Fin m))) :=
  onlineSetCoverRoundAux d r c (fun _ => 0) (fun _ => ∅) ∅ arrivals

private theorem telescopeProb_one_sub {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    (1 - min 1 p) * (1 - (telescopeProb p q : ℝ)) = 1 - min 1 q := by
  have hp' : max 0 (min 1 p) = min 1 p := max_eq_right (le_min zero_le_one hp)
  have hmin : min 1 p ≤ min 1 q := min_le_min_left 1 hpq
  unfold telescopeProb
  dsimp only
  rw [hp', max_eq_right hmin]
  by_cases h1 : min 1 p = 1
  · have hq1 : min 1 q = 1 := le_antisymm (min_le_left 1 q) (by linarith)
    simp only [h1, hq1, ↓reduceIte, sub_self, mul_zero]
  · simp only [h1, ↓reduceIte]
    have hne : 1 - min 1 p ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    field_simp
    ring

private theorem onlineSetCoverRoundAux_support {m d r : ℕ} {c : Fin m → ℝ} :
    ∀ (arrivals : List (Finset (Fin m))) (x : Fin m → ℝ)
      (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m)),
      (∀ S ∈ arrivals, S.Nonempty) →
      ∀ traj ∈ (onlineSetCoverRoundAux d r c x streams backup arrivals).support,
        ∃ hlen : traj.length = arrivals.length,
          traj.IsChain (· ⊆ ·) ∧
          (∀ hne : traj ≠ [], univ.biUnion streams ∪ backup ⊆ traj.head hne) ∧
          ∀ t : Fin arrivals.length,
            (arrivals[t.val] ∩ traj[t.val]'(by rw [hlen]; exact t.isLt)).Nonempty := by
  intro arrivals
  induction arrivals with
  | nil =>
    intro x streams backup _ traj htraj
    simp only [onlineSetCoverRoundAux, PMF.support_pure, Set.mem_singleton_iff] at htraj
    subst htraj
    exact ⟨rfl, List.IsChain.nil, fun h => absurd rfl h, fun t => t.elim0⟩
  | cons S rest ih =>
    intro x streams backup hne traj htraj
    simp only [onlineSetCoverRoundAux, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at htraj
    obtain ⟨flips, _, restTraj, hrest_supp, rfl⟩ := htraj
    set st := roundStep c S streams backup flips
    set cur := univ.biUnion st.1 ∪ st.2
    obtain ⟨hlen, hchain, hhead, hcov⟩ :=
      ih (bnServeRow d 1 c (setCoverRow S) x).1 st.1 st.2
        (fun T hT => hne T (List.mem_cons_of_mem S hT)) restTraj hrest_supp
    have hsub_prev : univ.biUnion streams ∪ backup ⊆ cur := by
      have hs1 : univ.biUnion streams ⊆ univ.biUnion st.1 := by
        intro j hj
        obtain ⟨k, _, hjk⟩ := Finset.mem_biUnion.mp hj
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_union_left _ hjk⟩
      have hs2 : backup ⊆ st.2 := by
        simp only [st, roundStep]
        split_ifs
        · exact Finset.Subset.refl _
        · exact Finset.subset_insert _ _
        · exact Finset.Subset.refl _
      exact Finset.union_subset_union hs1 hs2
    have hcur_cov : (S ∩ cur).Nonempty := by
      by_cases hhit : (S ∩ (univ.biUnion st.1 ∪ backup)).Nonempty
      · simp only [cur, st, roundStep] at hhit ⊢
        simp only [hhit, ↓reduceIte]
      · have hS : S.Nonempty := hne S List.mem_cons_self
        have hmemS : (S.exists_min_image c hS).choose ∈ S := (S.exists_min_image c hS).choose_spec.1
        refine ⟨(S.exists_min_image c hS).choose, Finset.mem_inter.mpr ⟨hmemS, ?_⟩⟩
        simp only [cur, st, roundStep] at hhit ⊢
        simp only [hhit, hS, ↓reduceIte, ↓reduceDIte, Finset.mem_union, Finset.mem_insert,
          true_or, or_true]
    refine ⟨by simp only [List.length_cons, hlen], ?_, fun _ => hsub_prev, ?_⟩
    · cases restTraj with
      | nil => exact List.isChain_singleton cur
      | cons c2 cs =>
        exact List.IsChain.cons_cons (hhead (List.cons_ne_nil c2 cs)) hchain
    · intro t
      cases t using Fin.cases with
      | zero => simpa only [Fin.val_zero, List.getElem_cons_zero, cur, st, roundStep] using hcur_cov
      | succ t' => simpa only [Fin.val_succ, List.getElem_cons_succ] using hcov t'

private theorem tsum_toReal_map_mul {α β : Type*} [Fintype α] (p : PMF α) (g : α → β)
    (score : β → ℝ) (hscore : ∀ b, 0 ≤ score b) :
    (∑' b, ((p.map g) b).toReal * score b) = ∑ a, (p a).toReal * score (g a) := by
  have htsum := PMF.tsum_map_mul p g (fun b => ENNReal.ofReal (score b))
  conv_rhs at htsum => rw [tsum_fintype]
  have h1 := ENNReal.tsum_toReal_eq (f := fun b => (p.map g) b * ENNReal.ofReal (score b))
    fun b => ENNReal.mul_ne_top (PMF.apply_ne_top _ b) ENNReal.ofReal_ne_top
  have h2 := ENNReal.toReal_sum (s := Finset.univ)
    (f := fun a => p a * ENNReal.ofReal (score (g a)))
    fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top p a) ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hscore _)] at h1 h2
  exact h1.symm.trans ((congrArg ENNReal.toReal htsum).trans h2)

private noncomputable def bnXSeq {m : ℕ} (d : ℕ) (c : Fin m → ℝ) :
    (Fin m → ℝ) → List (Finset (Fin m)) → List (Fin m → ℝ)
  | x, [] => [x]
  | x, S :: rest => x :: bnXSeq d c (bnServeRow d 1 c (setCoverRow S) x).1 rest

private theorem bnXSeq_length {m d : ℕ} {c : Fin m → ℝ} (x : Fin m → ℝ)
    (arrivals : List (Finset (Fin m))) :
    (bnXSeq d c x arrivals).length = arrivals.length + 1 := by
  induction arrivals generalizing x with
  | nil => rfl
  | cons S rest ih => simp only [bnXSeq, List.length_cons, ih]

private theorem bnXSeq_last_eq_bnSolve {m d : ℕ} {c : Fin m → ℝ} (x : Fin m → ℝ)
    (arrivals : List (Finset (Fin m))) :
    (bnXSeq d c x arrivals)[arrivals.length]'(by rw [bnXSeq_length]; omega) =
      (bnRunFrom d 1 c x (arrivals.map setCoverRow)).1.getLastD x := by
  induction arrivals generalizing x with
  | nil => rfl
  | cons S rest ih =>
    simp only [bnXSeq, List.map_cons, bnRunFrom, List.getLastD_cons, List.length_cons,
      List.getElem_cons_succ]
    exact ih _

private noncomputable def setCoverFlipsPMF {m : ℕ} (d r : ℕ) (c x : Fin m → ℝ)
    (arrivals : List (Finset (Fin m))) :
    PMF (Fin arrivals.length → Fin r → Fin m → Bool) :=
  let xs := bnXSeq d c x arrivals
  PMF.pi fun t : Fin arrivals.length =>
    PMF.pi fun _ : Fin r =>
      PMF.pi fun j : Fin m =>
        PMF.coin (telescopeProb
          ((xs[t.val]'(by rw [bnXSeq_length]; omega)) j)
          ((xs[t.val + 1]'(by rw [bnXSeq_length]; omega)) j))

open scoped Classical in
private noncomputable def replaySetCover {m : ℕ} (d r : ℕ) (c x : Fin m → ℝ)
    (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m)) :
    (arrivals : List (Finset (Fin m))) →
      (Fin arrivals.length → Fin r → Fin m → Bool) → List (Finset (Fin m))
  | [], _ => []
  | S :: rest, flips =>
      let x' := (bnServeRow d 1 c (setCoverRow S) x).1
      let st := roundStep c S streams backup (flips 0)
      let cur := univ.biUnion st.1 ∪ st.2
      cur :: replaySetCover d r c x' st.1 st.2 rest (Fin.tail flips)

private theorem onlineSetCoverRoundAux_eq_map_replay {m d r : ℕ} {c : Fin m → ℝ} :
    ∀ (arrivals : List (Finset (Fin m))) (x : Fin m → ℝ)
      (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m)),
      onlineSetCoverRoundAux d r c x streams backup arrivals =
        (setCoverFlipsPMF d r c x arrivals).map
          (replaySetCover d r c x streams backup arrivals) := by
  intro arrivals
  induction arrivals with
  | nil =>
    intro x streams backup
    ext traj
    simp only [onlineSetCoverRoundAux, replaySetCover, PMF.map_apply, PMF.pure_apply]
    by_cases h : traj = []
    · subst h
      simp only [↓reduceIte, PMF.tsum_coe]
    · simp only [h, ↓reduceIte, tsum_zero]
  | cons S rest ih =>
    intro x streams backup
    unfold onlineSetCoverRoundAux
    rw [setCoverFlipsPMF, PMF.pi_fin_succ_dep]
    simp only [PMF.map_bind, PMF.map_comp]
    have h0_eq : (bnXSeq d c x (S :: rest))[(0 : Fin (S :: rest).length).val]'(by
        rw [bnXSeq_length]; omega) = x := rfl
    have h1_eq : (bnXSeq d c x (S :: rest))[(0 : Fin (S :: rest).length).val + 1]'(by
        rw [bnXSeq_length]; omega) = (bnServeRow d 1 c (setCoverRow S) x).1 := by
      cases rest <;> rfl
    have hfirst : (PMF.pi fun _ : Fin r => PMF.pi fun j : Fin m =>
        PMF.coin (telescopeProb
          (((bnXSeq d c x (S :: rest))[(0 : Fin (S :: rest).length).val]'(by
            rw [bnXSeq_length]; omega)) j)
          (((bnXSeq d c x (S :: rest))[(0 : Fin (S :: rest).length).val + 1]'(by
            rw [bnXSeq_length]; omega)) j))) =
      (PMF.pi fun _ : Fin r => PMF.pi fun j : Fin m =>
        PMF.coin (telescopeProb (x j) ((bnServeRow d 1 c (setCoverRow S) x).1 j))) := by
      simp only [h0_eq, h1_eq]
    rw [hfirst]
    refine congrArg (PMF.bind _) (funext fun f0 => ?_)
    set st := roundStep c S streams backup f0
    have hrec := ih (bnServeRow d 1 c (setCoverRow S) x).1 st.1 st.2
    change (onlineSetCoverRoundAux d r c (bnServeRow d 1 c (setCoverRow S) x).1 st.1 st.2 rest).map
        ((univ.biUnion st.1 ∪ st.2) :: ·) = _
    rw [hrec, PMF.map_comp]
    have hpi_eq : setCoverFlipsPMF d r c (bnServeRow d 1 c (setCoverRow S) x).1 rest =
        PMF.pi (fun t : Fin rest.length =>
          PMF.pi fun _ : Fin r => PMF.pi fun j : Fin m =>
            PMF.coin (telescopeProb
              (((bnXSeq d c x (S :: rest))[t.succ.val]'(by
                rw [bnXSeq_length, List.length_cons]; omega)) j)
              (((bnXSeq d c x (S :: rest))[t.succ.val + 1]'(by
                rw [bnXSeq_length, List.length_cons]; omega)) j))) := rfl
    rw [hpi_eq]
    rfl

private theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (s t : Finset α) :
    ∑ a ∈ s ∪ t, f a ≤ (∑ a ∈ s, f a) + ∑ a ∈ t, f a := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hi : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg fun a _ => hf a
  linarith

private theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (idx : Finset ι) (g : ι → Finset α) :
    ∑ a ∈ idx.biUnion g, f a ≤ ∑ i ∈ idx, ∑ a ∈ g i, f a := by
  classical
  induction idx using Finset.induction_on with
  | empty => simp only [Finset.biUnion_empty, Finset.sum_empty, le_refl]
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact le_trans (sum_union_le_of_nonneg hf (g i) (s.biUnion g)) (add_le_add (le_refl _) ih)

private theorem roundStep_backup_cost_le {m r : ℕ} {c : Fin m → ℝ} {opt : Finset (Fin m)}
    (hc : ∀ j, 0 < c j) {S : Finset (Fin m)} (hS : S.Nonempty) (hSopt : (S ∩ opt).Nonempty)
    (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m))
    (f0 : Fin r → Fin m → Bool) :
    integralCost c (roundStep c S streams backup f0).2 ≤ integralCost c backup +
      if ∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧ f0 k j = false
      then integralCost c opt else 0 := by
  classical
  set st := roundStep c S streams backup f0
  have hopt_nonneg : 0 ≤ integralCost c opt := Finset.sum_nonneg fun j _ => (hc j).le
  by_cases hhit : (S ∩ (univ.biUnion st.1 ∪ backup)).Nonempty
  · have hst2 : st.2 = backup := by
      simp only [st, roundStep] at hhit ⊢
      simp only [hhit, ↓reduceIte]
    rw [hst2]
    split_ifs <;> linarith
  · have hall : ∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧ f0 k j = false := by
      intro k j hjS
      have hj_not : j ∉ univ.biUnion st.1 := fun h =>
        hhit ⟨j, Finset.mem_inter.mpr ⟨hjS, Finset.mem_union_left _ h⟩⟩
      have hj_notk : j ∉ st.1 k := fun h =>
        hj_not (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, h⟩)
      simp only [st, roundStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hj_notk
      exact ⟨hj_notk.1, Bool.eq_false_iff.mpr hj_notk.2⟩
    rw [ite_eq_left hall]
    have hb'_eq : st.2 = insert (S.exists_min_image c hS).choose backup := by
      simp only [st, roundStep] at hhit ⊢
      simp only [hhit, hS, ↓reduceIte, ↓reduceDIte]
    rw [hb'_eq]
    obtain ⟨jStar, hjStar⟩ := hSopt
    have hmin_le : c (S.exists_min_image c hS).choose ≤ c jStar :=
      (S.exists_min_image c hS).choose_spec.2 jStar (Finset.mem_inter.mp hjStar).1
    have hc_le_opt : c jStar ≤ integralCost c opt :=
      Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_inter.mp hjStar).2
    have hins : integralCost c (insert (S.exists_min_image c hS).choose backup) ≤
        c (S.exists_min_image c hS).choose + integralCost c backup := by
      unfold integralCost
      by_cases hm : (S.exists_min_image c hS).choose ∈ backup
      · rw [Finset.insert_eq_of_mem hm]
        linarith [hc (S.exists_min_image c hS).choose]
      · rw [Finset.sum_insert hm]
    linarith

private theorem replaySetCover_backup_sum_cons {m r : ℕ} (c : Fin m → ℝ) (opt : Finset (Fin m))
    (S S2 : Finset (Fin m)) (rest2 : List (Finset (Fin m)))
    (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m))
    (flips : Fin (S :: S2 :: rest2).length → Fin r → Fin m → Bool) :
    let st := roundStep c S streams backup (flips 0)
    (∑ t : Fin (S :: S2 :: rest2).length,
      if ∀ k : Fin r, ∀ j ∈ (S :: S2 :: rest2)[t.val],
        j ∉ streams k ∧ ∀ s : Fin (S :: S2 :: rest2).length, s.val ≤ t.val → flips s k j = false
      then integralCost c opt else 0) =
    (if ∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧ flips 0 k j = false
      then integralCost c opt else 0) +
    ∑ t : Fin (S2 :: rest2).length,
      if ∀ k : Fin r, ∀ j ∈ (S2 :: rest2)[t.val],
        j ∉ st.1 k ∧ ∀ s : Fin (S2 :: rest2).length, s.val ≤ t.val → Fin.tail flips s k j = false
      then integralCost c opt else 0 := by
  classical
  dsimp only
  set st := roundStep c S streams backup (flips 0)
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, List.getElem_cons_zero]
    have hiff : (∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧
        ∀ s : Fin (rest2.length + 1 + 1), s.val ≤ 0 → flips s k j = false) ↔
      (∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧ flips 0 k j = false) := by
      constructor <;> intro h k j hj
      · exact ⟨(h k j hj).1, (h k j hj).2 0 (le_refl 0)⟩
      · exact ⟨(h k j hj).1, fun s hs => by
          have hs0 : s = 0 := Fin.ext (Nat.eq_zero_of_le_zero hs)
          subst hs0
          exact (h k j hj).2⟩
    simp only [hiff]
  · refine Finset.sum_congr rfl fun t _ => ?_
    have hiff : (∀ k : Fin r, ∀ j ∈ (S2 :: rest2)[t.val],
          j ∉ streams k ∧ ∀ s : Fin (rest2.length + 1 + 1), s.val ≤ t.val + 1 →
            flips s k j = false) ↔
        (∀ k : Fin r, ∀ j ∈ (S2 :: rest2)[t.val],
          j ∉ st.1 k ∧ ∀ s : Fin (rest2.length + 1), s.val ≤ t.val →
            Fin.tail flips s k j = false) := by
      constructor <;> intro h k j hj
      · obtain ⟨hns, hall⟩ := h k j hj
        refine ⟨?_, fun s hs => hall s.succ (Nat.add_le_add_right hs 1)⟩
        simp only [st, roundStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, not_or]
        have h0 := hall 0 (Nat.zero_le _)
        exact ⟨hns, h0.symm ▸ Bool.false_ne_true⟩
      · obtain ⟨hns', hall⟩ := h k j hj
        simp only [st, roundStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, not_or] at hns'
        refine ⟨hns'.1, fun s hs => ?_⟩
        cases s using Fin.cases with
        | zero => exact Bool.eq_false_iff.mpr hns'.2
        | succ s' => exact hall s' (Nat.le_of_succ_le_succ hs)
    simp only [Fin.val_succ, List.getElem_cons_succ, hiff]

private theorem replaySetCover_cost_le_singleton {m d r : ℕ} {c : Fin m → ℝ}
    {opt : Finset (Fin m)} (hc : ∀ j, 0 < c j) (x : Fin m → ℝ) (S : Finset (Fin m))
    (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m))
    (flips : Fin ([S] : List (Finset (Fin m))).length → Fin r → Fin m → Bool)
    (hS : S.Nonempty) (hSopt : (S ∩ opt).Nonempty) :
    integralCost c ((replaySetCover d r c x streams backup [S] flips).getLastD ∅) ≤
      integralCost c backup +
      (∑ k : Fin r, ∑ j : Fin m,
        if j ∈ streams k ∨ ∃ t : Fin ([S] : List _).length, flips t k j = true then c j else 0) +
      (∑ t : Fin ([S] : List _).length,
        if ∀ k : Fin r, ∀ j ∈ ([S] : List _)[t.val],
          j ∉ streams k ∧ ∀ s : Fin ([S] : List _).length, s.val ≤ t.val → flips s k j = false
        then integralCost c opt else 0) := by
  classical
  set st := roundStep c S streams backup (flips 0)
  set cur := univ.biUnion st.1 ∪ st.2
  have hbackup_step := roundStep_backup_cost_le hc hS hSopt streams backup (flips 0)
  have hlast : (replaySetCover d r c x streams backup [S] flips).getLastD ∅ = cur := rfl
  rw [hlast]
  have hcov_le : integralCost c cur ≤ integralCost c st.2 +
      ∑ k : Fin r, ∑ j : Fin m, if j ∈ st.1 k then c j else 0 := by
    have h1 : integralCost c cur ≤ integralCost c (univ.biUnion st.1) + integralCost c st.2 :=
      sum_union_le_of_nonneg (fun j => (hc j).le) (univ.biUnion st.1) st.2
    have h2 : integralCost c (univ.biUnion st.1) ≤
        ∑ k : Fin r, ∑ j : Fin m, if j ∈ st.1 k then c j else 0 := by
      calc
        ∑ j ∈ univ.biUnion st.1, c j ≤ ∑ k : Fin r, ∑ j ∈ st.1 k, c j :=
          sum_biUnion_le_of_nonneg (fun j => (hc j).le) Finset.univ st.1
        _ = ∑ k : Fin r, ∑ j : Fin m, if j ∈ st.1 k then c j else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Finset.sum_ite_mem, Finset.univ_inter]
    linarith
  have hs_eq : (∑ k : Fin r, ∑ j : Fin m, if j ∈ st.1 k then c j else 0) =
      ∑ k : Fin r, ∑ j : Fin m,
        if j ∈ streams k ∨ ∃ t : Fin ([S] : List _).length, flips t k j = true
        then c j else 0 := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    have hiff : j ∈ st.1 k ↔
        j ∈ streams k ∨ ∃ t : Fin ([S] : List _).length, flips t k j = true := by
      simp only [st, roundStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        List.length_singleton, Fin.exists_fin_one]
    simp only [hiff]
  have hb_eq : (∑ t : Fin ([S] : List _).length,
        if ∀ k : Fin r, ∀ j ∈ ([S] : List _)[t.val],
          j ∉ streams k ∧ ∀ s : Fin ([S] : List _).length, s.val ≤ t.val → flips s k j = false
        then integralCost c opt else 0) =
      if ∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧ flips 0 k j = false
      then integralCost c opt else 0 := by
    simp only [List.length_singleton]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, List.getElem_cons_zero]
    have hiff : (∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧
          ∀ s : Fin 1, s.val ≤ 0 → flips s k j = false) ↔
        (∀ k : Fin r, ∀ j ∈ S, j ∉ streams k ∧ flips 0 k j = false) := by
      constructor <;> intro h k j hj
      · exact ⟨(h k j hj).1, (h k j hj).2 0 (le_refl 0)⟩
      · exact ⟨(h k j hj).1, fun s _ => by
          rw [Fin.eq_zero s]
          exact (h k j hj).2⟩
    simp only [hiff]
  rw [hb_eq, ← hs_eq]
  linarith

private theorem replaySetCover_cost_le {m d r : ℕ} {c : Fin m → ℝ} {opt : Finset (Fin m)}
    (hc : ∀ j, 0 < c j) :
    ∀ (arrivals : List (Finset (Fin m))) (x : Fin m → ℝ)
      (streams : Fin r → Finset (Fin m)) (backup : Finset (Fin m))
      (flips : Fin arrivals.length → Fin r → Fin m → Bool),
      (∀ S ∈ arrivals, S.Nonempty ∧ (S ∩ opt).Nonempty) →
      integralCost c ((replaySetCover d r c x streams backup arrivals flips).getLastD ∅) ≤
        integralCost c backup +
        (∑ k : Fin r, ∑ j : Fin m,
          if j ∈ streams k ∨ ∃ t : Fin arrivals.length, flips t k j = true then c j else 0) +
        (∑ t : Fin arrivals.length,
          if ∀ k : Fin r, ∀ j ∈ arrivals[t.val],
            j ∉ streams k ∧ ∀ s : Fin arrivals.length, s.val ≤ t.val → flips s k j = false
          then integralCost c opt else 0) := by
  classical
  intro arrivals
  induction arrivals with
  | nil =>
    intro x streams backup flips _
    have h0 : integralCost c ((replaySetCover d r c x streams backup [] flips).getLastD ∅) = 0 := by
      simp only [replaySetCover, List.getLastD_nil, integralCost, Finset.sum_empty]
    have hb : 0 ≤ integralCost c backup := Finset.sum_nonneg fun j _ => (hc j).le
    have hs : 0 ≤ ∑ k : Fin r, ∑ j : Fin m, if j ∈ streams k ∨ ∃ t : Fin 0, flips t k j = true
        then c j else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun j _ => by
        split_ifs <;> [exact (hc j).le; exact le_refl 0]
    rw [h0]
    simp only [List.length_nil, Fin.sum_univ_zero, add_zero]
    linarith
  | cons S rest ih =>
    intro x streams backup flips harr
    cases rest with
    | nil =>
      exact replaySetCover_cost_le_singleton hc x S streams backup flips
        (harr S List.mem_cons_self).1 (harr S List.mem_cons_self).2
    | cons S2 rest2 =>
      set x' := (bnServeRow d 1 c (setCoverRow S) x).1
      set st := roundStep c S streams backup (flips 0)
      have hbackup_step := roundStep_backup_cost_le hc (harr S List.mem_cons_self).1
        (harr S List.mem_cons_self).2 streams backup (flips 0)
      have hlast : (replaySetCover d r c x streams backup (S :: S2 :: rest2) flips).getLastD ∅ =
          (replaySetCover d r c x' st.1 st.2 (S2 :: rest2) (Fin.tail flips)).getLastD ∅ := by
        simp only [replaySetCover, List.getLastD_cons]
        rfl
      rw [hlast]
      have hih := ih x' st.1 st.2 (Fin.tail flips)
        (fun T hT => harr T (List.mem_cons_of_mem S hT))
      have hs_eq : (∑ k : Fin r, ∑ j : Fin m,
            if j ∈ st.1 k ∨ ∃ t : Fin (S2 :: rest2).length, Fin.tail flips t k j = true
            then c j else 0) =
          ∑ k : Fin r, ∑ j : Fin m,
            if j ∈ streams k ∨ ∃ t : Fin (S :: S2 :: rest2).length, flips t k j = true
            then c j else 0 := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        have hiff : (j ∈ st.1 k ∨ ∃ t : Fin (S2 :: rest2).length, Fin.tail flips t k j = true) ↔
            (j ∈ streams k ∨ ∃ t : Fin (S :: S2 :: rest2).length, flips t k j = true) := by
          simp only [st, roundStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            List.length_cons, Fin.exists_fin_succ, Fin.tail, or_assoc]
        simp only [hiff]
      rw [replaySetCover_backup_sum_cons c opt S S2 rest2 streams backup flips, ← hs_eq]
      linarith

private theorem prob_all_false_factor {L r m : ℕ} (p : Fin L → Fin m → I)
    (T : Finset (Fin L)) (K : Finset (Fin r)) (S : Finset (Fin m))
    (flips : Fin L → Fin r → Fin m → Bool) :
    ((PMF.pi fun t : Fin L => PMF.pi fun _ : Fin r => PMF.pi fun j : Fin m =>
        PMF.coin (p t j)) flips).toReal *
      (if ∀ t ∈ T, ∀ k ∈ K, ∀ j ∈ S, flips t k j = false then (1 : ℝ) else 0) =
    ∏ t : Fin L, ∏ k : Fin r, ∏ j : Fin m,
      ((PMF.coin (p t j) (flips t k j)).toReal *
        if t ∈ T ∧ k ∈ K ∧ j ∈ S then (if flips t k j = false then (1 : ℝ) else 0) else 1) := by
  classical
  simp only [PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
  congr 1
  by_cases hall : ∀ t ∈ T, ∀ k ∈ K, ∀ j ∈ S, flips t k j = false
  · rw [ite_eq_left hall]
    symm
    refine Finset.prod_eq_one fun t _ => Finset.prod_eq_one fun k _ =>
      Finset.prod_eq_one fun j _ => ?_
    split_ifs with h1 h2
    · rfl
    · exact absurd (hall t h1.1 k h1.2.1 j h1.2.2) h2
    · rfl
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨t, ht, k, hk, j, hj, hne⟩ := hall
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [ite_eq_left ⟨ht, hk, hj⟩, ite_eq_right hne]

private theorem prob_all_false_prefix {L r m : ℕ} (p : Fin L → Fin m → I)
    (T : Finset (Fin L)) (K : Finset (Fin r)) (S : Finset (Fin m)) :
    (∑ flips : Fin L → Fin r → Fin m → Bool,
      ((PMF.pi fun t : Fin L => PMF.pi fun _ : Fin r => PMF.pi fun j : Fin m =>
        PMF.coin (p t j)) flips).toReal *
      (if ∀ t ∈ T, ∀ k ∈ K, ∀ j ∈ S, flips t k j = false then (1 : ℝ) else 0)) =
      ∏ t ∈ T, ∏ _ ∈ K, ∏ j ∈ S, (1 - (p t j : ℝ)) := by
  classical
  simp_rw [prob_all_false_factor p T K S]
  rw [← Fintype.prod_sum (fun (t : Fin L) (f : Fin r → Fin m → Bool) =>
    ∏ k : Fin r, ∏ j : Fin m,
      ((PMF.coin (p t j) (f k j)).toReal *
        if t ∈ T ∧ k ∈ K ∧ j ∈ S then (if f k j = false then (1 : ℝ) else 0) else 1))]
  have hinner : ∀ t : Fin L,
      (∑ f : Fin r → Fin m → Bool, ∏ k : Fin r, ∏ j : Fin m,
        ((PMF.coin (p t j) (f k j)).toReal *
          if t ∈ T ∧ k ∈ K ∧ j ∈ S then (if f k j = false then (1 : ℝ) else 0) else 1)) =
      if t ∈ T then ∏ _ ∈ K, ∏ j ∈ S, (1 - (p t j : ℝ)) else 1 := by
    intro t
    rw [← Fintype.prod_sum (fun (k : Fin r) (g : Fin m → Bool) =>
      ∏ j : Fin m,
        ((PMF.coin (p t j) (g j)).toReal *
          if t ∈ T ∧ k ∈ K ∧ j ∈ S then (if g j = false then (1 : ℝ) else 0) else 1))]
    have hinner2 : ∀ k : Fin r,
        (∑ g : Fin m → Bool, ∏ j : Fin m,
          ((PMF.coin (p t j) (g j)).toReal *
            if t ∈ T ∧ k ∈ K ∧ j ∈ S then (if g j = false then (1 : ℝ) else 0) else 1)) =
        if t ∈ T ∧ k ∈ K then ∏ j ∈ S, (1 - (p t j : ℝ)) else 1 := by
      intro k
      rw [← Fintype.prod_sum (fun (j : Fin m) (b : Bool) =>
        (PMF.coin (p t j) b).toReal *
          if t ∈ T ∧ k ∈ K ∧ j ∈ S then (if b = false then (1 : ℝ) else 0) else 1)]
      have hbit : ∀ j : Fin m,
          (∑ b : Bool, (PMF.coin (p t j) b).toReal *
            if t ∈ T ∧ k ∈ K ∧ j ∈ S then (if b = false then (1 : ℝ) else 0) else 1) =
          if t ∈ T ∧ k ∈ K ∧ j ∈ S then 1 - (p t j : ℝ) else 1 := by
        intro j
        rw [Fintype.sum_bool]
        simp only [PMF.coin_apply_toReal, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
        split_ifs <;> ring
      simp_rw [hbit]
      by_cases htk : t ∈ T ∧ k ∈ K
      · simp only [htk, true_and, ↓reduceIte, Finset.prod_ite_mem, Finset.univ_inter]
      · have hnot : ∀ j : Fin m, ¬(t ∈ T ∧ k ∈ K ∧ j ∈ S) := fun _ h => htk ⟨h.1, h.2.1⟩
        simp only [htk, hnot, ↓reduceIte, Finset.prod_const_one]
    simp_rw [hinner2]
    by_cases ht : t ∈ T
    · simp only [ht, true_and, ↓reduceIte, Finset.prod_ite_mem, Finset.univ_inter]
    · simp only [ht, false_and, ↓reduceIte, Finset.prod_const_one]
  simp_rw [hinner]
  simp only [Finset.prod_ite_mem, Finset.univ_inter]

private theorem prod_telescope_one_sub {m L : ℕ} (xs : Fin (L + 1) → Fin m → ℝ)
    (hx0 : ∀ j, xs 0 j = 0) (hmono : ∀ t : Fin L, ∀ j, xs t.castSucc j ≤ xs t.succ j)
    (j : Fin m) :
    ∀ (k : ℕ) (hk : k ≤ L),
      (∏ t ∈ Finset.univ.filter (fun t : Fin L => t.val < k),
        (1 - (telescopeProb (xs t.castSucc j) (xs t.succ j) : ℝ))) =
      1 - min 1 (xs ⟨k, by omega⟩ j) := by
  have hx_nonneg : ∀ (k : ℕ) (hk : k ≤ L), 0 ≤ xs ⟨k, by omega⟩ j := by
    intro k
    induction k with
    | zero => intro _; rw [show (⟨0, _⟩ : Fin (L + 1)) = 0 from Fin.ext rfl, hx0]
    | succ k ih =>
      intro hk
      exact le_trans (ih (by omega)) (hmono ⟨k, by omega⟩ j)
  intro k
  induction k with
  | zero =>
    intro _
    have hempty : (Finset.univ.filter fun t : Fin L => t.val < 0) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_lt_zero,
        Finset.notMem_empty]
    rw [hempty, Finset.prod_empty, show (⟨0, _⟩ : Fin (L + 1)) = 0 from Fin.ext rfl, hx0]
    simp only [min_eq_right zero_le_one, sub_zero]
  | succ k ih =>
    intro hk
    set tLast : Fin L := ⟨k, by omega⟩
    have hsplit : (Finset.univ.filter fun t : Fin L => t.val < k + 1) =
        insert tLast (Finset.univ.filter fun t : Fin L => t.val < k) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, tLast,
        Fin.ext_iff]
      omega
    have hnotmem : tLast ∉ (Finset.univ.filter fun t : Fin L => t.val < k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tLast, lt_self_iff_false,
        not_false_eq_true]
    rw [hsplit, Finset.prod_insert hnotmem, mul_comm, ih (by omega)]
    exact telescopeProb_one_sub (hx_nonneg k (by omega)) (hmono tLast j)

private theorem bnXSeq_mono_and_covers {m d : ℕ} {c : Fin m → ℝ}
    (hd : 1 ≤ d) (hc : ∀ j, 0 < c j)
    (arrivals : List (Finset (Fin m)))
    (hvalid : ∀ S ∈ arrivals, ValidRow d 1 (setCoverRow S)) :
    let xs : Fin (arrivals.length + 1) → Fin m → ℝ :=
      fun t => (bnXSeq d c (fun _ => 0) arrivals)[t.val]'(by rw [bnXSeq_length]; omega)
    (∀ j, xs 0 j = 0) ∧
    (∀ t : Fin arrivals.length, ∀ j, xs t.castSucc j ≤ xs t.succ j) ∧
    (∀ t : Fin arrivals.length, 1 ≤ ∑ j ∈ arrivals[t.val], xs t.succ j) := by
  classical
  have haux : ∀ (arr : List (Finset (Fin m))) (x z : Fin m → ℝ),
      (∀ S ∈ arr, ValidRow d 1 (setCoverRow S)) →
      (∀ j, 0 ≤ x j) →
      (∀ j, x j + 1 / (d : ℝ) = (1 / (d : ℝ)) * Real.exp (z j / c j)) →
      (∀ j, z j / c j ≤ Real.log ((d : ℝ) / 1 + 1) + 1) →
      (∀ t : Fin arr.length, ∀ j,
        ((bnXSeq d c x arr)[t.val]'(by rw [bnXSeq_length]; omega)) j ≤
          ((bnXSeq d c x arr)[t.val + 1]'(by rw [bnXSeq_length]; omega)) j) ∧
      (∀ t : Fin arr.length,
        1 ≤ ∑ j ∈ arr[t.val],
          ((bnXSeq d c x arr)[t.val + 1]'(by rw [bnXSeq_length]; omega)) j) := by
    intro arr
    induction arr with
    | nil => intro _ _ _ _ _ _; exact ⟨fun t => t.elim0, fun t => t.elim0⟩
    | cons S rest ih =>
      intro x z hvr hx hinv hz
      obtain ⟨hx1, _, hcov1, hinv1, hz1, _⟩ :=
        bnServeRow_invariants hd zero_lt_one hc (hvr S List.mem_cons_self) hx hinv hz
      have hmono1 := (bnServeAux_mono (a := setCoverRow S) hc hd
        (⌈Real.log ((d : ℝ) / 1 + 1)⌉₊ + 1) x 0 hx).1
      obtain ⟨hrest_m, hrest_c⟩ := ih (bnServeRow d 1 c (setCoverRow S) x).1
        (fun j => z j + setCoverRow S j * (bnServeRow d 1 c (setCoverRow S) x).2)
        (fun T hT => hvr T (List.mem_cons_of_mem S hT)) hx1 hinv1 hz1
      have hcov1' : 1 ≤ ∑ j ∈ S, (bnServeRow d 1 c (setCoverRow S) x).1 j := by
        have hsum : ∑ j, setCoverRow S j * (bnServeRow d 1 c (setCoverRow S) x).1 j =
            ∑ j ∈ S, (bnServeRow d 1 c (setCoverRow S) x).1 j := by
          simp only [setCoverRow, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
            Finset.univ_inter]
        linarith
      constructor
      · intro t j
        cases t using Fin.cases with
        | zero => cases rest <;> exact hmono1 j
        | succ t' => exact hrest_m t' j
      · intro t
        cases t using Fin.cases with
        | zero => cases rest <;> exact hcov1'
        | succ t' => exact hrest_c t'
  have h0 : ∀ j, ((bnXSeq d c (fun _ => 0) arrivals)[0]'(by rw [bnXSeq_length]; omega)) j = 0 :=
    fun _ => by cases arrivals <;> rfl
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog : 0 ≤ Real.log ((d : ℝ) / 1 + 1) := Real.log_nonneg (by linarith)
  obtain ⟨hm, hcv⟩ := haux arrivals (fun _ => 0) (fun _ => 0) hvalid (fun _ => le_refl 0)
    (fun _ => by simp only [zero_div, Real.exp_zero, mul_one, zero_add])
    (fun _ => by
      simp only [zero_div]
      linarith)
  exact ⟨h0, hm, hcv⟩

private theorem prob_stream_hit_eq {L r m : ℕ} (xs : Fin (L + 1) → Fin m → ℝ)
    (h0 : ∀ j, xs 0 j = 0) (hmono : ∀ t : Fin L, ∀ j, xs t.castSucc j ≤ xs t.succ j)
    (k : Fin r) (j : Fin m) :
    let p : Fin L → Fin m → I := fun t j => telescopeProb (xs t.castSucc j) (xs t.succ j)
    let μ := PMF.pi fun t : Fin L => PMF.pi fun _ : Fin r => PMF.pi fun j : Fin m =>
      PMF.coin (p t j)
    (∑ flips, (μ flips).toReal * (if ∃ t : Fin L, flips t k j = true then (1 : ℝ) else 0)) =
      min 1 (xs ⟨L, Nat.lt_succ_self L⟩ j) := by
  classical
  dsimp only
  let p : Fin L → Fin m → I := fun t j => telescopeProb (xs t.castSucc j) (xs t.succ j)
  have hcomp : ∀ flips : Fin L → Fin r → Fin m → Bool,
      (if ∃ t : Fin L, flips t k j = true then (1 : ℝ) else 0) =
      1 - (if ∀ t ∈ (Finset.univ : Finset (Fin L)), ∀ k' ∈ ({k} : Finset (Fin r)),
          ∀ j' ∈ ({j} : Finset (Fin m)), flips t k' j' = false then (1 : ℝ) else 0) := by
    intro flips
    have hiff : (∀ t ∈ (Finset.univ : Finset (Fin L)), ∀ k' ∈ ({k} : Finset (Fin r)),
          ∀ j' ∈ ({j} : Finset (Fin m)), flips t k' j' = false) ↔
        ¬(∃ t : Fin L, flips t k j = true) := by
      simp only [Finset.mem_univ, Finset.mem_singleton, forall_eq, true_implies, not_exists,
        Bool.not_eq_true]
    by_cases hex : ∃ t : Fin L, flips t k j = true
    · rw [ite_eq_left hex, ite_eq_right (fun h => (hiff.mp h) hex), sub_zero]
    · rw [ite_eq_right hex, ite_eq_left (hiff.mpr hex), sub_self]
  simp_rw [hcomp, mul_sub, mul_one, Finset.sum_sub_distrib, PMF.sum_toReal]
  rw [prob_all_false_prefix p Finset.univ {k} {j}]
  simp only [Finset.prod_singleton]
  have hall : (Finset.univ : Finset (Fin L)) = Finset.univ.filter fun t : Fin L => t.val < L := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_filter, t.isLt, and_self]
  rw [hall, prod_telescope_one_sub xs h0 hmono j L (le_refl L)]
  ring

private theorem prob_backup_round_le_exp {L r m : ℕ} (xs : Fin (L + 1) → Fin m → ℝ)
    (h0 : ∀ j, xs 0 j = 0) (hmono : ∀ t : Fin L, ∀ j, xs t.castSucc j ≤ xs t.succ j)
    {t : Fin L} {S : Finset (Fin m)} (hcov : 1 ≤ ∑ j ∈ S, xs t.succ j) :
    let p : Fin L → Fin m → I := fun t j => telescopeProb (xs t.castSucc j) (xs t.succ j)
    let μ := PMF.pi fun t : Fin L => PMF.pi fun _ : Fin r => PMF.pi fun j : Fin m =>
      PMF.coin (p t j)
    (∑ flips, (μ flips).toReal *
      (if ∀ k : Fin r, ∀ j ∈ S, ∀ s : Fin L, s.val ≤ t.val → flips s k j = false
        then (1 : ℝ) else 0)) ≤ Real.exp (-(r : ℝ)) := by
  classical
  dsimp only
  let p : Fin L → Fin m → I := fun t j => telescopeProb (xs t.castSucc j) (xs t.succ j)
  set T : Finset (Fin L) := Finset.univ.filter fun s : Fin L => s.val < t.val + 1
  have hcond : ∀ flips : Fin L → Fin r → Fin m → Bool,
      (∀ k : Fin r, ∀ j ∈ S, ∀ s : Fin L, s.val ≤ t.val → flips s k j = false) ↔
      (∀ s ∈ T, ∀ k ∈ (Finset.univ : Finset (Fin r)), ∀ j ∈ S, flips s k j = false) := by
    intro flips
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    exact ⟨fun h s hs k _ j hj => h k j hj s hs, fun h k j hj s hs => h s hs k trivial j hj⟩
  simp_rw [hcond]
  rw [prob_all_false_prefix p T Finset.univ S]
  have hswap : (∏ s ∈ T, ∏ _ ∈ (Finset.univ : Finset (Fin r)),
        ∏ j ∈ S, (1 - (p s j : ℝ))) = (∏ j ∈ S, ∏ s ∈ T, (1 - (p s j : ℝ))) ^ r := by
    rw [Finset.prod_comm]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_comm]
  rw [hswap]
  have htele : ∀ j ∈ S, ∏ s ∈ T, (1 - (p s j : ℝ)) = 1 - min 1 (xs t.succ j) := fun j _ =>
    prod_telescope_one_sub xs h0 hmono j (t.val + 1) t.isLt
  rw [Finset.prod_congr rfl htele]
  have hbase_nonneg : 0 ≤ ∏ j ∈ S, (1 - min 1 (xs t.succ j)) :=
    Finset.prod_nonneg fun j _ => sub_nonneg.mpr (min_le_left 1 _)
  have hbase_le : ∏ j ∈ S, (1 - min 1 (xs t.succ j)) ≤ Real.exp (-1) := by
    by_cases hbig : ∃ j ∈ S, 1 ≤ xs t.succ j
    · obtain ⟨j, hj, hge1⟩ := hbig
      rw [Finset.prod_eq_zero hj (by rw [min_eq_left hge1, sub_self])]
      exact (Real.exp_pos _).le
    · push Not at hbig
      calc
        ∏ j ∈ S, (1 - min 1 (xs t.succ j)) = ∏ j ∈ S, (1 - xs t.succ j) :=
          Finset.prod_congr rfl fun j hj => by rw [min_eq_right (hbig j hj).le]
        _ ≤ ∏ j ∈ S, Real.exp (-xs t.succ j) := by
          have hle : ∀ (s : Finset (Fin m)), (∀ j ∈ s, xs t.succ j < 1) →
              ∏ j ∈ s, (1 - xs t.succ j) ≤ ∏ j ∈ s, Real.exp (-xs t.succ j) := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp only [Finset.prod_empty, le_refl]
            | insert a s ha ih =>
              intro hs
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              have h1 : 1 - xs t.succ a ≤ Real.exp (-xs t.succ a) := by
                linarith [Real.add_one_le_exp (-xs t.succ a)]
              have h2 := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
              have hnn : 0 ≤ ∏ j ∈ s, (1 - xs t.succ j) :=
                Finset.prod_nonneg fun j hj => by linarith [hs j (Finset.mem_insert_of_mem hj)]
              exact mul_le_mul h1 h2 hnn (Real.exp_pos _).le
          exact hle S hbig
        _ = Real.exp (-∑ j ∈ S, xs t.succ j) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
        _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (neg_le_neg hcov)
  calc
    (∏ j ∈ S, (1 - min 1 (xs t.succ j))) ^ r ≤ (Real.exp (-1)) ^ r :=
      pow_le_pow_left₀ hbase_nonneg hbase_le r
    _ = Real.exp (-(r : ℝ)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring

private theorem onlineSetCoverRound_expect_split {m d r : ℕ} {c : Fin m → ℝ}
    {arrivals : List (Finset (Fin m))} {opt : Finset (Fin m)} (hc : ∀ j, 0 < c j)
    (harr : ∀ S ∈ arrivals, S.Nonempty ∧ (S ∩ opt).Nonempty) :
    let L := arrivals.length
    let μ := setCoverFlipsPMF d r c (fun _ => 0) arrivals
    (∑ flips, (μ flips).toReal * integralCost c
        ((replaySetCover d r c (fun _ => 0) (fun _ => ∅) ∅ arrivals flips).getLastD ∅)) ≤
      (∑ k : Fin r, ∑ j : Fin m, c j *
        ∑ flips, (μ flips).toReal * (if ∃ t : Fin L, flips t k j = true then (1 : ℝ) else 0)) +
      (∑ t : Fin L, integralCost c opt *
        ∑ flips, (μ flips).toReal *
          (if ∀ k : Fin r, ∀ j ∈ arrivals[t.val], ∀ s : Fin L, s.val ≤ t.val →
            flips s k j = false then (1 : ℝ) else 0)) := by
  classical
  intro L μ
  have hpt : ∀ flips, integralCost c
      ((replaySetCover d r c (fun _ => 0) (fun _ => ∅) ∅ arrivals flips).getLastD ∅) ≤
      (∑ k : Fin r, ∑ j : Fin m, if ∃ t : Fin L, flips t k j = true then c j else 0) +
      (∑ t : Fin L, if ∀ k : Fin r, ∀ j ∈ arrivals[t.val],
          ∀ s : Fin L, s.val ≤ t.val → flips s k j = false
        then integralCost c opt else 0) := fun flips => by
    have h := replaySetCover_cost_le (d := d) (r := r) (opt := opt) hc arrivals (fun _ => 0)
      (fun _ => ∅) ∅ flips harr
    simpa only [integralCost, Finset.sum_empty, zero_add, Finset.notMem_empty, false_or,
      not_false_eq_true, true_and] using h
  refine (Finset.sum_le_sum fun flips _ =>
    mul_le_mul_of_nonneg_left (hpt flips) ENNReal.toReal_nonneg).trans_eq ?_
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun flips _ => by split_ifs <;> ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun flips _ => by split_ifs <;> ring

private theorem setCoverRow_opt_feasible {m : ℕ} {arrivals : List (Finset (Fin m))}
    {opt : Finset (Fin m)} (harr : ∀ S ∈ arrivals, (S ∩ opt).Nonempty) :
    IsPrimalFeasible (arrivals.map setCoverRow) (setCoverRow opt) := by
  refine ⟨fun j => by simp only [setCoverRow]; split_ifs <;> norm_num, fun a ha => ?_⟩
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j0, hj0⟩ := harr S hS
  exact le_trans (by simp only [setCoverRow, (Finset.mem_inter.mp hj0).1,
      (Finset.mem_inter.mp hj0).2, ↓reduceIte, mul_one, le_refl])
    (Finset.single_le_sum (f := fun j => setCoverRow S j * setCoverRow opt j)
      (fun j _ => by simp only [setCoverRow]; split_ifs <;> norm_num) (Finset.mem_univ j0))

private theorem onlineSetCoverRound_stream_term_le {m d r : ℕ} {c : Fin m → ℝ}
    {arrivals : List (Finset (Fin m))} (hc : ∀ j, 0 < c j)
    (h0 : ∀ j, ((bnXSeq d c (fun _ => 0) arrivals)[0]'(by rw [bnXSeq_length]; omega)) j = 0)
    (hmono : ∀ t : Fin arrivals.length, ∀ j,
      ((bnXSeq d c (fun _ => 0) arrivals)[t.val]'(by rw [bnXSeq_length]; omega)) j ≤
      ((bnXSeq d c (fun _ => 0) arrivals)[t.val + 1]'(by rw [bnXSeq_length]; omega)) j) :
    let L := arrivals.length
    let μ := setCoverFlipsPMF d r c (fun _ => 0) arrivals
    (∑ k : Fin r, ∑ j : Fin m, c j *
      ∑ flips, (μ flips).toReal * (if ∃ t : Fin L, flips t k j = true then (1 : ℝ) else 0)) ≤
      (r : ℝ) * primalCost c (bnSolve d 1 c (arrivals.map setCoverRow)) := by
  classical
  intro L μ
  let xs : Fin (L + 1) → Fin m → ℝ :=
    fun t => (bnXSeq d c (fun _ => 0) arrivals)[t.val]'(by rw [bnXSeq_length]; omega)
  have hx_end : xs ⟨L, Nat.lt_succ_self L⟩ = bnSolve d 1 c (arrivals.map setCoverRow) :=
    bnXSeq_last_eq_bnSolve (fun _ => 0) arrivals
  have hst : ∀ (k : Fin r) (j : Fin m),
      (∑ flips, (μ flips).toReal * (if ∃ t : Fin L, flips t k j = true then (1 : ℝ) else 0)) =
      min 1 (xs ⟨L, Nat.lt_succ_self L⟩ j) := fun k j =>
    prob_stream_hit_eq xs h0 hmono k j
  simp_rw [hst, hx_end]
  exact (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (min_le_right 1 _) (hc j).le).trans_eq
    (by simp only [primalCost, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- **Online randomized set cover (`[AlonAwerbuchAzarBuchbinderNaor2009]` +
`[BuchbinderNaor2009]`):** support feasibility and expected cost bound for `r` independent
telescoping-coin rounding streams driven by `bnSolve`. -/
theorem onlineSetCoverRound_spec {m d r : ℕ} {c : Fin m → ℝ}
    {arrivals : List (Finset (Fin m))} {opt : Finset (Fin m)}
    (hd : 1 ≤ d) (hc : ∀ j, 0 < c j)
    (harr : ∀ S ∈ arrivals, S.Nonempty ∧ #S ≤ d ∧ (S ∩ opt).Nonempty) :
    (∀ traj ∈ (onlineSetCoverRound d r c arrivals).support,
      ∃ hlen : traj.length = arrivals.length, traj.IsChain (· ⊆ ·) ∧
        ∀ t : Fin arrivals.length,
          (arrivals[t.val] ∩ traj[t.val]'(by rw [hlen]; exact t.isLt)).Nonempty) ∧
    (∑' traj, ((onlineSetCoverRound d r c arrivals) traj).toReal *
        integralCost c (traj.getLastD ∅)) ≤
      (2 * (Real.exp 1 - 1) * (Real.log ((d : ℝ) + 1) + 1) * (r : ℝ) +
        (arrivals.length : ℝ) * Real.exp (-(r : ℝ))) * integralCost c opt := by
  classical
  constructor
  · intro traj htraj
    obtain ⟨hlen, hchain, _, hcov⟩ :=
      onlineSetCoverRoundAux_support arrivals (fun _ => 0) (fun _ => ∅) ∅
        (fun S hS => (harr S hS).1) traj htraj
    exact ⟨hlen, hchain, hcov⟩
  · unfold onlineSetCoverRound
    rw [onlineSetCoverRoundAux_eq_map_replay,
      tsum_toReal_map_mul _ _ (fun traj : List (Finset (Fin m)) => integralCost c (traj.getLastD ∅))
        (fun traj => Finset.sum_nonneg fun j _ => (hc j).le)]
    set L := arrivals.length
    let xs : Fin (L + 1) → Fin m → ℝ :=
      fun t => (bnXSeq d c (fun _ => 0) arrivals)[t.val]'(by rw [bnXSeq_length]; omega)
    let μ := setCoverFlipsPMF d r c (fun _ => 0) arrivals
    have hvalid_rows : ∀ a ∈ arrivals.map setCoverRow, ValidRow d 1 a := fun a ha => by
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ha
      exact validRow_indicator S (harr S hS).1 (harr S hS).2.1
    have hx_props := bnXSeq_mono_and_covers hd hc arrivals
      (fun S hS => hvalid_rows _ (List.mem_map_of_mem hS))
    have hsum_le := onlineSetCoverRound_expect_split (d := d) (r := r) (opt := opt) hc
      (fun S hS => ⟨(harr S hS).1, (harr S hS).2.2⟩)
    have hbn := bnSolve_primalCost_le hd zero_lt_one hc hvalid_rows
      (setCoverRow_opt_feasible fun S hS => (harr S hS).2.2)
    have hopt_cost : primalCost c (setCoverRow opt) = integralCost c opt := by
      simp only [primalCost, integralCost, setCoverRow, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_mem, Finset.univ_inter]
    rw [hopt_cost, div_one] at hbn
    have hA_le := onlineSetCoverRound_stream_term_le (d := d) (r := r) hc hx_props.1 hx_props.2.1
    have hB_le : (∑ t : Fin L, integralCost c opt *
          ∑ flips, (μ flips).toReal *
            (if ∀ k : Fin r, ∀ j ∈ arrivals[t.val], ∀ s : Fin L, s.val ≤ t.val →
              flips s k j = false then (1 : ℝ) else 0)) ≤
        (L : ℝ) * Real.exp (-(r : ℝ)) * integralCost c opt := by
      have hopt_nonneg : 0 ≤ integralCost c opt := Finset.sum_nonneg fun j _ => (hc j).le
      calc
        _ ≤ ∑ _ : Fin L, integralCost c opt * Real.exp (-(r : ℝ)) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
            (prob_backup_round_le_exp xs hx_props.1 hx_props.2.1 (hx_props.2.2 t))
            hopt_nonneg
        _ = (L : ℝ) * Real.exp (-(r : ℝ)) * integralCost c opt := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    have hA_final := mul_le_mul_of_nonneg_left hbn (Nat.cast_nonneg r)
    linarith

/-- **Explicit `O(log d · log n)` competitive corollary** at `r = ⌈log n⌉₊` (`|arrivals| ≤ n`). -/
theorem onlineSetCoverRound_log_mul_log {m d n : ℕ} {c : Fin m → ℝ}
    {arrivals : List (Finset (Fin m))} {opt : Finset (Fin m)}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hlen : arrivals.length ≤ n) (hc : ∀ j, 0 < c j)
    (harr : ∀ S ∈ arrivals, S.Nonempty ∧ #S ≤ d ∧ (S ∩ opt).Nonempty) :
    (∑' traj, ((onlineSetCoverRound d ⌈Real.log n⌉₊ c arrivals) traj).toReal *
        integralCost c (traj.getLastD ∅)) ≤
      (2 * (Real.exp 1 - 1) * (Real.log ((d : ℝ) + 1) + 1) * (⌈Real.log n⌉₊ : ℝ) + 1) *
        integralCost c opt := by
  have hspec := (onlineSetCoverRound_spec (r := ⌈Real.log n⌉₊) hd hc harr).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hexp_le : Real.exp (-(⌈Real.log n⌉₊ : ℝ)) ≤ (n : ℝ)⁻¹ := by
    calc
      Real.exp (-(⌈Real.log n⌉₊ : ℝ)) ≤ Real.exp (-Real.log n) :=
        Real.exp_le_exp.mpr (neg_le_neg (Nat.le_ceil _))
      _ = (Real.exp (Real.log n))⁻¹ := Real.exp_neg _
      _ = (n : ℝ)⁻¹ := by rw [Real.exp_log hn_pos]
  have hlen_mul : (arrivals.length : ℝ) * Real.exp (-(⌈Real.log n⌉₊ : ℝ)) ≤ 1 := by
    calc
      (arrivals.length : ℝ) * Real.exp (-(⌈Real.log n⌉₊ : ℝ))
          ≤ (n : ℝ) * (n : ℝ)⁻¹ :=
        mul_le_mul (by exact_mod_cast hlen) hexp_le (Real.exp_pos _).le hn_pos.le
      _ = 1 := mul_inv_cancel₀ hn_pos.ne'
  have hopt_nonneg : 0 ≤ integralCost c opt := Finset.sum_nonneg fun j _ => (hc j).le
  have hstep := mul_le_mul_of_nonneg_right
    (add_le_add (le_refl (2 * (Real.exp 1 - 1) * (Real.log ((d : ℝ) + 1) + 1) *
      (⌈Real.log n⌉₊ : ℝ))) hlen_mul) hopt_nonneg
  exact le_trans hspec hstep

/-! ### 5. AAABN Tree–Hypercube Deterministic Online Set Cover Lower Bound -/

/-- Valid deterministic monotone online set cover algorithm. -/
@[expose] def IsDetOnlineSetCover {X S : Type} (covers : S → X → Prop)
    (alg : List X → Finset S) : Prop :=
  (∀ reqs x, alg reqs ⊆ alg (reqs ++ [x])) ∧
    ∀ reqs x, (∃ s, covers s x) → ∃ s ∈ alg (reqs ++ [x]), covers s x

/-- Ground-set elements of the `(k, r)` tree–hypercube set system. -/
abbrev TreeCubeElem (k r : ℕ) : Type := Σ i : Fin k, (Fin i.val → Fin r) × (Fin r → Bool)

/-- Set indices of the `(k, r)` tree–hypercube set system (`m = r ^ k` sets). -/
abbrev TreeCubeSet (k r : ℕ) : Type := Fin k → Fin r

/-- Incidence predicate of the `(k, r)` tree–hypercube set system. -/
@[expose] def treeCubeCovers {k r : ℕ} (f : TreeCubeSet k r) : TreeCubeElem k r → Prop
  | ⟨i, (pref, mask)⟩ =>
      (∀ j : Fin i.val, f ⟨j.val, j.isLt.trans i.isLt⟩ = pref j) ∧ mask (f i) = true

theorem card_treeCube (k r : ℕ) :
    Fintype.card (TreeCubeSet k r) = r ^ k ∧
      Fintype.card (TreeCubeElem k r) = ∑ i ∈ range k, r ^ i * 2 ^ r := by
  constructor
  · simp only [TreeCubeSet, Fintype.card_fun, Fintype.card_fin]
  · simp only [TreeCubeElem, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
    exact Fin.sum_univ_eq_sum_range (fun i => r ^ i * 2 ^ r) k

private theorem isDetOnlineSetCover_mono_append {X S : Type} {covers : S → X → Prop}
    {alg : List X → Finset S} (halg : IsDetOnlineSetCover covers alg) (reqs₁ reqs₂ : List X) :
    alg reqs₁ ⊆ alg (reqs₁ ++ reqs₂) := by
  induction reqs₂ using List.reverseRecOn with
  | nil => simp only [List.append_nil, Finset.Subset.refl]
  | append_singleton rs x ih =>
    rw [← List.append_assoc]
    exact Finset.Subset.trans ih (halg.1 (reqs₁ ++ rs) x)

private theorem treeCube_level_adversary {k r : ℕ} (hr : 2 ≤ r)
    {alg : List (TreeCubeElem k r) → Finset (TreeCubeSet k r)}
    (halg : IsDetOnlineSetCover treeCubeCovers alg)
    (i : ℕ) (hi : i < k) (p : Fin i → Fin r) (reqs₀ : List (TreeCubeElem k r))
    (hnod₀ : reqs₀.Nodup) (hlt₀ : ∀ e ∈ reqs₀, e.1.val < i) :
    ∀ t ≤ r - 1,
      ∃ (reqs : List (TreeCubeElem k r)) (B : Finset (Fin r)),
        reqs₀ <+: reqs ∧ reqs.Nodup ∧
        (∀ e ∈ reqs, e ∈ reqs₀ ∨
          ∃ S : Finset (Fin r),
            S.card < t ∧ S ⊆ B ∧ e = ⟨⟨i, hi⟩, (p, fun b => decide (b ∉ S))⟩) ∧
        B.card = t ∧
        (∀ b ∈ B, ∃ f ∈ alg reqs,
          (∀ j : Fin i, f ⟨j.val, j.isLt.trans hi⟩ = p j) ∧ f ⟨i, hi⟩ = b) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨reqs₀, ∅, List.prefix_refl _, hnod₀, fun _ he => Or.inl he,
      Finset.card_empty, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | succ t ih =>
    intro ht
    obtain ⟨reqs, B, hpre, hnod, hmem, hcardB, hwit⟩ := ih (by omega)
    obtain ⟨b0, _, hb0⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B)
      (t := (Finset.univ : Finset (Fin r)))
      (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
    let eNew : TreeCubeElem k r := ⟨⟨i, hi⟩, (p, fun b => decide (b ∉ B))⟩
    have hcov_ex : ∃ f : TreeCubeSet k r, treeCubeCovers f eNew := by
      refine ⟨fun l => if hlt : l.val < i then p ⟨l.val, hlt⟩ else b0, ?_, ?_⟩
      · intro j
        simp only [j.isLt, ↓reduceDIte]
      · simp only [lt_self_iff_false, ↓reduceDIte, decide_eq_true_eq]
        exact hb0
    obtain ⟨fNew, hfNew_mem, hfNew_cov⟩ := halg.2 reqs eNew hcov_ex
    have hbNew_not : fNew ⟨i, hi⟩ ∉ B := by
      have h := hfNew_cov.2
      simp only [decide_eq_true_eq] at h
      exact h
    have heNew_not : eNew ∉ reqs := fun hmem_new => by
      rcases hmem eNew hmem_new with he0 | ⟨S, hScard, _, heq⟩
      · exact lt_irrefl i (hlt₀ eNew he0)
      · have hmask : (fun b : Fin r => decide (b ∉ B)) = (fun b : Fin r => decide (b ∉ S)) :=
          congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
        have hSB : B = S := by
          ext b
          have hb := congrFun hmask b
          simp only [decide_eq_decide] at hb
          tauto
        rw [hSB] at hcardB
        omega
    refine ⟨reqs ++ [eNew], insert (fNew ⟨i, hi⟩) B,
      hpre.trans (List.prefix_append reqs [eNew]),
      List.nodup_append.mpr ⟨hnod, List.nodup_singleton eNew, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact fun h => heNew_not (h ▸ hx)⟩,
      ?_, by rw [Finset.card_insert_of_notMem hbNew_not, hcardB], ?_⟩
    · intro e he
      rcases List.mem_append.mp he with her | hee
      · rcases hmem e her with he0 | ⟨S, hScard, hSB, heq⟩
        · exact Or.inl he0
        · exact Or.inr ⟨S, Nat.lt_succ_of_lt hScard, hSB.trans (Finset.subset_insert _ _), heq⟩
      · simp only [List.mem_singleton] at hee
        subst hee
        exact Or.inr ⟨B, by omega, Finset.subset_insert _ _, rfl⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hbB
      · exact ⟨fNew, hfNew_mem, hfNew_cov.1, rfl⟩
      · obtain ⟨f, hf, hfp, hfb⟩ := hwit b hbB
        exact ⟨f, halg.1 reqs eNew hf, hfp, hfb⟩

private theorem treeCube_outer_step_covers {k r m : ℕ} (hm : m + 1 ≤ k)
    {reqs₀ reqs : List (TreeCubeElem k r)} {p₀ : Fin m → Fin r} {B : Finset (Fin r)}
    {bStar : Fin r} (hbStar : bStar ∉ B)
    (hcov₀ : ∀ e ∈ reqs₀, ∀ f : TreeCubeSet k r,
      (∀ j : Fin m, f ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hm)⟩ = p₀ j) →
      treeCubeCovers f e)
    (hmem : ∀ e ∈ reqs, e ∈ reqs₀ ∨
      ∃ S : Finset (Fin r),
        S.card < r - 1 ∧ S ⊆ B ∧ e = ⟨⟨m, hm⟩, (p₀, fun b => decide (b ∉ S))⟩) :
    ∀ e ∈ reqs, ∀ f : TreeCubeSet k r,
      (∀ j : Fin (m + 1),
        f ⟨j.val, j.isLt.trans_le hm⟩ = Fin.snoc (α := fun _ => Fin r) p₀ bStar j) →
      treeCubeCovers f e := by
  intro e he f hf
  rcases hmem e he with he0 | ⟨S, _, hSB, heq⟩
  · exact hcov₀ e he0 f fun j => by
      have := hf j.castSucc
      simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using this
  · rw [heq]
    constructor
    · intro j
      have h1 := hf j.castSucc
      simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using h1
    · have hf_last := hf (Fin.last m)
      simp only [Fin.snoc_last] at hf_last
      change decide (f ⟨m, hm⟩ ∉ S) = true
      rw [show (⟨m, hm⟩ : Fin k) = ⟨(Fin.last m).val, (Fin.last m).isLt.trans_le hm⟩ from
        Fin.ext rfl, hf_last, decide_eq_true_eq]
      exact fun hmemS => hbStar (hSB hmemS)

private theorem treeCube_outer_adversary {k r : ℕ} (hr : 2 ≤ r)
    {alg : List (TreeCubeElem k r) → Finset (TreeCubeSet k r)}
    (halg : IsDetOnlineSetCover treeCubeCovers alg) :
    ∀ (m : ℕ) (hm : m ≤ k),
      ∃ (reqs : List (TreeCubeElem k r)) (p : Fin m → Fin r)
        (Bs : Fin m → Finset (Fin r)),
        reqs.Nodup ∧ (∀ e ∈ reqs, e.1.val < m) ∧
        (∀ e ∈ reqs, ∀ f : TreeCubeSet k r,
          (∀ j : Fin m, f ⟨j.val, j.isLt.trans_le hm⟩ = p j) → treeCubeCovers f e) ∧
        (∀ i : Fin m, (Bs i).card = r - 1 ∧ p i ∉ Bs i ∧
          ∀ b ∈ Bs i, ∃ f ∈ alg reqs,
            (∀ j : Fin i.val, f ⟨j.val, j.isLt.trans (i.isLt.trans_le hm)⟩ =
              p ⟨j.val, j.isLt.trans i.isLt⟩) ∧
            f ⟨i.val, i.isLt.trans_le hm⟩ = b) := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨[], Fin.elim0, Fin.elim0, List.nodup_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, fun i => i.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨reqs₀, p₀, Bs₀, hnod₀, hlt₀, hcov₀, hwit₀⟩ := ih (by omega)
    have hm_lt : m < k := by omega
    obtain ⟨reqs, B, hpre, hnod, hmem, hcardB, hwitB⟩ :=
      treeCube_level_adversary hr halg m hm_lt p₀ reqs₀ hnod₀ hlt₀ (r - 1) (le_refl _)
    obtain ⟨bStar, _, hbStar⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B)
      (t := (Finset.univ : Finset (Fin r)))
      (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
    let p : Fin (m + 1) → Fin r := Fin.snoc p₀ bStar
    let Bs : ∀ i : Fin (m + 1), Finset (Fin r) := Fin.snoc Bs₀ B
    obtain ⟨suf, hsuf⟩ := hpre
    have hmono_alg : alg reqs₀ ⊆ alg reqs := by
      rw [← hsuf]
      exact isDetOnlineSetCover_mono_append halg reqs₀ suf
    refine ⟨reqs, p, Bs, hnod, ?_, treeCube_outer_step_covers hm hbStar hcov₀ hmem, ?_⟩
    · intro e he
      rcases hmem e he with he0 | ⟨_, _, _, heq⟩
      · have := hlt₀ e he0
        omega
      · rw [heq]
        dsimp only
        omega
    · intro i
      cases i using Fin.lastCases with
      | last =>
        refine ⟨by simpa only [Bs, Fin.snoc_last] using hcardB,
          by simpa only [p, Bs, Fin.snoc_last] using hbStar, fun b hb => ?_⟩
        simp only [Bs, Fin.snoc_last] at hb
        obtain ⟨f, hf, hfp, hfb⟩ := hwitB b hb
        refine ⟨f, hf, fun j => ?_, hfb⟩
        simpa only [p, show (⟨j.val, _⟩ : Fin (m + 1)) = j.castSucc from Fin.ext rfl,
          Fin.snoc_castSucc] using hfp j
      | cast i' =>
        obtain ⟨hc, hnp, hw⟩ := hwit₀ i'
        refine ⟨by simpa only [Bs, Fin.snoc_castSucc] using hc,
          by simpa only [p, Bs, Fin.snoc_castSucc] using hnp, fun b hb => ?_⟩
        simp only [Bs, Fin.snoc_castSucc] at hb
        obtain ⟨f, hf, hfp, hfb⟩ := hw b hb
        refine ⟨f, hmono_alg hf, fun j => ?_, hfb⟩
        simpa only [p, show (⟨j.val, _⟩ : Fin (m + 1)) =
          (⟨j.val, j.isLt.trans i'.isLt⟩ : Fin m).castSucc from Fin.ext rfl,
          Fin.snoc_castSucc] using hfp j

/-- **AAABN deterministic online set cover lower bound (`[AlonAwerbuchAzarBuchbinderNaor2009]`):**
`k * (r - 1)` sets selected vs `OPT = 1` on the `(k, r)` tree–hypercube family. -/
theorem exists_treeCube_lower_bound {k r : ℕ} (hr : 2 ≤ r)
    {alg : List (TreeCubeElem k r) → Finset (TreeCubeSet k r)}
    (halg : IsDetOnlineSetCover treeCubeCovers alg) :
    ∃ (reqs : List (TreeCubeElem k r)) (fStar : TreeCubeSet k r),
      reqs.Nodup ∧ (∀ e ∈ reqs, treeCubeCovers fStar e) ∧ k * (r - 1) ≤ #(alg reqs) := by
  classical
  obtain ⟨reqs, fStar, Bs, hnod, _, hcov, hwit⟩ := treeCube_outer_adversary hr halg k (le_refl k)
  refine ⟨reqs, fStar, hnod, fun e he => hcov e he fStar (fun _ => rfl), ?_⟩
  let pick : (Σ i : Fin k, {b : Fin r // b ∈ Bs i}) → TreeCubeSet k r := fun x =>
    ((hwit x.1).2.2 x.2.val x.2.property).choose
  have hpick_mem : ∀ x, pick x ∈ alg reqs := fun x =>
    ((hwit x.1).2.2 x.2.val x.2.property).choose_spec.1
  have hpick_inj : Function.Injective pick := by
    rintro ⟨i₁, b₁, hb₁⟩ ⟨i₂, b₂, hb₂⟩ heq
    dsimp only [pick] at heq
    have hs1 := ((hwit i₁).2.2 b₁ hb₁).choose_spec.2
    have hs2 := ((hwit i₂).2.2 b₂ hb₂).choose_spec.2
    have hi_eq : i₁ = i₂ := by
      rcases lt_trichotomy i₁ i₂ with hlt | heqi | hgt
      · have h1 := hs1.2
        have h2 := hs2.1 ⟨i₁.val, hlt⟩
        rw [← heq] at h2
        exact absurd ((h2.symm.trans h1) ▸ hb₁) (hwit i₁).2.1
      · exact heqi
      · have h2 := hs2.2
        have h1 := hs1.1 ⟨i₂.val, hgt⟩
        rw [heq] at h1
        exact absurd ((h1.symm.trans h2) ▸ hb₂) (hwit i₂).2.1
    subst hi_eq
    have hb_eq : b₁ = b₂ := by
      have h1 := hs1.2
      have h2 := hs2.2
      rw [heq] at h1
      exact h1.symm.trans h2
    subst hb_eq
    rfl
  have hcard_dom : Fintype.card (Σ i : Fin k, {b : Fin r // b ∈ Bs i}) = k * (r - 1) := by
    simp only [Fintype.card_sigma, Fintype.card_coe]
    calc
      ∑ i : Fin k, (Bs i).card = ∑ _ : Fin k, (r - 1) :=
        Finset.sum_congr rfl fun i _ => (hwit i).1
      _ = k * (r - 1) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
  calc
    k * (r - 1) = Fintype.card (Σ i : Fin k, {b : Fin r // b ∈ Bs i}) := hcard_dom.symm
    _ = (Finset.univ.image pick).card := by
      rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ]
    _ ≤ #(alg reqs) := Finset.card_le_card (Finset.image_subset_iff.mpr fun x _ => hpick_mem x)

/-- **Binary-tree specialization (`r = 2`):** `k = log₂ m ≤ #(alg reqs)` vs `OPT = 1`. -/
theorem exists_binaryTree_setCover_lower_bound {k : ℕ}
    {alg : List (TreeCubeElem k 2) → Finset (TreeCubeSet k 2)}
    (halg : IsDetOnlineSetCover treeCubeCovers alg) :
    ∃ (reqs : List (TreeCubeElem k 2)) (fStar : TreeCubeSet k 2),
      (∀ e ∈ reqs, treeCubeCovers fStar e) ∧ k ≤ #(alg reqs) := by
  obtain ⟨reqs, fStar, _, hcov, hcard⟩ := exists_treeCube_lower_bound (le_refl 2) halg
  exact ⟨reqs, fStar, hcov, by simpa only [Nat.reduceSub, mul_one] using hcard⟩

private theorem treeCube_log_n_upper {k r : ℕ} (hk : 1 ≤ k) (hr : 4 ≤ r)
    (hkr : (k : ℝ) * Real.log r ≤ r) :
    Real.log (Fintype.card (TreeCubeElem k r) : ℝ) ≤ 2 * (r : ℝ) := by
  have hn_card := (card_treeCube k r).2
  set n := Fintype.card (TreeCubeElem k r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hn_pos : 0 < n := by
    rw [hn_card]
    have h0 : 0 ∈ range k := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i => r ^ i * 2 ^ r) (fun _ _ => Nat.zero_le _) h0
    simp only [pow_zero, one_mul] at hle
    exact lt_of_lt_of_le (Nat.two_pow_pos r) hle
  have hsum_geom : ∀ t : ℕ, ∑ i ∈ range t, r ^ i ≤ r ^ t := by
    intro t
    induction t with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_le]
    | succ j ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hmul : r ^ j * 2 ≤ r ^ j * r := Nat.mul_le_mul_left (r ^ j) (by omega)
      omega
  have hn_le : n ≤ r ^ k * 2 ^ r := by
    rw [hn_card, ← Finset.sum_mul]
    exact Nat.mul_le_mul_right (2 ^ r) (hsum_geom k)
  have h1 : Real.log (n : ℝ) ≤ Real.log (((r ^ k * 2 ^ r : ℕ) : ℝ)) :=
    Real.log_le_log (by exact_mod_cast hn_pos) (by exact_mod_cast hn_le)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
  nlinarith

private theorem treeCube_log_bounds {k r : ℕ} (hk : 1 ≤ k) (hr : 4 ≤ r)
    (hkr : (k : ℝ) * Real.log r ≤ r) :
    let m := Fintype.card (TreeCubeSet k r)
    let n := Fintype.card (TreeCubeElem k r)
    Real.log (m : ℝ) = (k : ℝ) * Real.log (r : ℝ) ∧
    0 < Real.log (Real.log (m : ℝ)) + Real.log (Real.log (n : ℝ)) ∧
    (1 / 2 : ℝ) * Real.log (r : ℝ) ≤
      Real.log (Real.log (m : ℝ)) + Real.log (Real.log (n : ℝ)) ∧
    Real.log (n : ℝ) ≤ 2 * (r : ℝ) := by
  dsimp only
  obtain ⟨hm_card, hn_card⟩ := card_treeCube k r
  set m := Fintype.card (TreeCubeSet k r)
  set n := Fintype.card (TreeCubeElem k r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have he1_lt4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have h4 : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := by
      norm_num
      linarith
    have hlog4 : (1 : ℝ) < 2 * Real.log 2 := by
      have h := Real.log_lt_log (Real.exp_pos 1) h4
      rw [Real.log_exp, Real.log_pow] at h
      push_cast at h
      exact h
    linarith
  have hlogm_eq : Real.log (m : ℝ) = (k : ℝ) * Real.log (r : ℝ) := by
    rw [hm_card, Nat.cast_pow, Real.log_pow]
  have hlogr_gt1 : 1 < Real.log (r : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he1_lt4 (by exact_mod_cast hr))
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
    rw [hlogm_eq]
    cast_nlinarith
  have hloglogm_pos : 0 < Real.log (Real.log (m : ℝ)) := Real.log_pos hlogm_gt1
  have hn_ge : (2 ^ r : ℕ) ≤ n := by
    rw [hn_card]
    have h0 : 0 ∈ range k := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i => r ^ i * 2 ^ r) (fun _ _ => Nat.zero_le _) h0
    simpa only [pow_zero, one_mul] using hle
  have hlogn_ge : (r : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 : Real.log ((2 ^ r : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hn_ge)
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using h1
  have hlogn_ge_half_r : (r : ℝ) / 2 ≤ Real.log (n : ℝ) := by nlinarith
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by cast_linarith
  have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  have hdenom_ge : (1 / 2 : ℝ) * Real.log (r : ℝ) ≤
      Real.log (Real.log (m : ℝ)) + Real.log (Real.log (n : ℝ)) := by
    have hsq : (r : ℝ) ≤ ((r : ℝ) / 2) ^ (2 : ℕ) := by cast_nlinarith
    have hlog_sq : Real.log (r : ℝ) ≤ 2 * Real.log ((r : ℝ) / 2) := by
      have h := Real.log_le_log hr_pos hsq
      rw [Real.log_pow] at h
      push_cast at h
      exact h
    have hlog_mono : Real.log ((r : ℝ) / 2) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (by positivity) hlogn_ge_half_r
    linarith
  exact ⟨hlogm_eq, by linarith, hdenom_ge, treeCube_log_n_upper hk hr hkr⟩

/-- **Quantitative `Ω(log m · log n / (log log m + log log n))` lower bound**
(`k * log r ≤ r`, `[AlonAwerbuchAzarBuchbinderNaor2009]`). -/
theorem log_mul_log_le_treeCube_alg {k r : ℕ} (hk : 1 ≤ k) (hr : 4 ≤ r)
    (hkr : (k : ℝ) * Real.log r ≤ r)
    {alg : List (TreeCubeElem k r) → Finset (TreeCubeSet k r)}
    (halg : IsDetOnlineSetCover treeCubeCovers alg) :
    let m := Fintype.card (TreeCubeSet k r)
    let n := Fintype.card (TreeCubeElem k r)
    0 < Real.log (Real.log m) + Real.log (Real.log n) ∧
      ∃ (reqs : List (TreeCubeElem k r)) (fStar : TreeCubeSet k r),
        (∀ e ∈ reqs, treeCubeCovers fStar e) ∧
        Real.log m * Real.log n / (Real.log (Real.log m) + Real.log (Real.log n)) ≤
          6 * (#(alg reqs) : ℝ) := by
  dsimp only
  set m := Fintype.card (TreeCubeSet k r)
  set n := Fintype.card (TreeCubeElem k r)
  obtain ⟨hlogm_eq, hdenom_pos, hdenom_ge, hlogn_le⟩ := treeCube_log_bounds hk hr hkr
  refine ⟨hdenom_pos, ?_⟩
  obtain ⟨reqs, fStar, _, hcov, hcard⟩ := exists_treeCube_lower_bound (by omega : 2 ≤ r) halg
  refine ⟨reqs, fStar, hcov, ?_⟩
  have hcard_real : (k : ℝ) * ((r : ℝ) - 1) ≤ (#(alg reqs) : ℝ) := by
    have h1 : ((k * (r - 1) : ℕ) : ℝ) ≤ (#(alg reqs) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h1
    exact h1
  have h6alg : 4 * ((k : ℝ) * (r : ℝ)) ≤ 6 * (#(alg reqs) : ℝ) := by
    have h34 : (3 / 4 : ℝ) * (r : ℝ) ≤ (r : ℝ) - 1 := by cast_linarith
    have hk_mul : (3 / 4 : ℝ) * ((k : ℝ) * (r : ℝ)) ≤ (k : ℝ) * ((r : ℝ) - 1) := by nlinarith
    linarith
  have hlogr_nonneg : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by cast_linarith)
  rw [div_le_iff₀ hdenom_pos]
  calc
    Real.log (m : ℝ) * Real.log (n : ℝ)
        ≤ ((k : ℝ) * Real.log (r : ℝ)) * (2 * (r : ℝ)) := by
          rw [hlogm_eq]
          exact mul_le_mul_of_nonneg_left hlogn_le (by positivity)
    _ = 4 * ((k : ℝ) * (r : ℝ)) * ((1 / 2 : ℝ) * Real.log (r : ℝ)) := by ring
    _ ≤ 6 * (#(alg reqs) : ℝ) * (Real.log (Real.log (m : ℝ)) + Real.log (Real.log (n : ℝ))) :=
      mul_le_mul h6alg hdenom_ge (by positivity) (by positivity)

end Cslib.Algorithms.Online.PrimalDualCovering
