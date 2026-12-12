/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Tactic.CheckNatIntervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Approximate EFX and Pareto efficiency

Theorem 2 of [MahabadiRamakrishnanTarnawski2026], introduction PDF p. 3 and §4,
PDF pp. 9–11: for every real `α > 2/3` some strictly positive additive four-agent,
nine-good instance has no complete allocation that is both `α`-EFX and Pareto optimal.
`ApproximateCounterexample.valuation K` is the exact table in §4, in order `x,y,a,b,c,d,e,p,q`.
For every integer `K ≥ 6` the exclusion holds when `α > 2/3 + 1/K`.

## Main definitions

* `MonotoneValuation.IsApproximateEFX`: multiplicative EFX with a real factor and
  natural-valued bundles.
* `ApproximateCounterexample.valuation`: the paper's parameterized table.

## Main results

* `ApproximateCounterexample.not_isApproximateEFX_and_isParetoOptimal`: the parameterized exclusion.
* `ApproximateCounterexample.exists_isApproximateEFX_and_isParetoOptimal_iff`: original tightness
  characterization showing that for every `K ≥ 6` and real `α`, `valuation K` admits a complete
  `α`-EFX and Pareto optimal allocation if and only if `α ≤ 2/3 + 1/K`.
* `ApproximateCounterexample.exists_counterexample`: the arbitrary-real-factor endpoint.

The proof uses symbolic certificates, not a bound on `K`: write `K = 6 + z` and check
nonnegative coefficients of `(2K+3) r - 3K u`, where `u` is own utility and `r` is utility
after removal. Since `α > (2K+3)/(3K)`, this certifies an EFX violation. Otherwise a
listed allocation (the paper's trades and their symmetries), or swapping `x,y`, dominates:
its utility differences have nonnegative constant and linear coefficients, and a positive
constant coefficient for some agent. Ordinary kernel reduction checks all ownership functions;
the subsequent algebra proves validity for every `z ≥ 0`. No desired inequality is assumed.
-/

public section

namespace Cslib.GameTheory.FairDivision.Indivisible

open Finset

/-- Multiplicative approximate EFX for natural-valued bundles. The value remaining after
removing any good from the envied bundle is multiplied by the real factor `α`. -/
@[expose] def MonotoneValuation.IsApproximateEFX {n m : ℕ}
    (V : MonotoneValuation n m ℕ) (α : ℝ) (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ g ∈ A.bundle j,
    α * (V.val i (A.bundle j \ {g}) : ℝ) ≤ (V.val i (A.bundle i) : ℝ)

/-- Factor one gives the ordinary EFX condition. -/
theorem MonotoneValuation.isApproximateEFX_one_iff {n m : ℕ}
    (V : MonotoneValuation n m ℕ) (A : BundleAllocation n m) :
    V.IsApproximateEFX 1 A ↔ V.IsEFX A := by
  simp only [IsApproximateEFX, IsEFX, one_mul, Nat.cast_le]
  exact ⟨fun h i j g hg => by
    rcases eq_or_ne i j with rfl | hij
    · exact V.mono i Finset.sdiff_subset
    · exact h i j hij g hg,
    fun h i j _ g hg => h i j g hg⟩

namespace ApproximateCounterexample

/-- Theorem 2's table, with goods ordered `x,y,a,b,c,d,e,p,q`. -/
@[expose] def valuation (K : ℕ) : AdditiveValuation 4 9 ℕ where
  weight := ![![3*K,2*K+2,K,K,1,1,K,2,1], ![2*K+2,3*K,1,K,K,1,K,1,2],
    ![3*K,2*K+2,1,1,K,K,K,2,1], ![2*K+2,3*K,K,1,1,K,K,1,2]]
  weight_nonneg _ _ := Nat.zero_le _

/-- All item values are positive throughout the parameter range. -/
theorem values_pos {K : ℕ} (hK : 6 ≤ K) (i : Fin 4) (g : Fin 9) :
    0 < (valuation K).weight i g := by
  fin_cases i <;> fin_cases g <;> simp [valuation] <;> omega

private abbrev values (K : ℕ) := (valuation K).weight

private abbrev Allocation := Fin 9 → Fin 4

-- This form avoids constructing finsets during kernel evaluation of the certificate.
private def bundleValue (v : Fin 4 → Fin 9 → ℕ) (a : Allocation) (i j : Fin 4) : ℕ :=
  ∑ g, if a g = j then v i g else 0

private def slope : Fin 4 → Fin 9 → ℕ :=
  ![![3,2,1,1,0,0,1,0,0], ![2,3,0,1,1,0,1,0,0],
    ![3,2,0,0,1,1,1,0,0], ![2,3,1,0,0,1,1,0,0]]

private theorem values_affine {K : ℕ} (hK : 6 ≤ K) (i : Fin 4) (g : Fin 9) :
    values K i g = values 6 i g + (K-6) * slope i g := by
  fin_cases i <;> fin_cases g <;> simp [values, valuation, slope] <;> omega

private theorem bundle_affine {K : ℕ} (hK : 6 ≤ K) (a : Fin 9 → Fin 4)
    (i j : Fin 4) :
    bundleValue (values K) a i j =
      bundleValue (values 6) a i j + (K-6) * bundleValue slope a i j := by
  simp only [bundleValue, values_affine hK, Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  split_ifs <;> simp

private theorem item_le_bundle (v : Fin 4 → Fin 9 → ℕ) (a : Fin 9 → Fin 4)
    (i : Fin 4) (g : Fin 9) : v i g ≤ bundleValue v a i (a g) := by
  have h := Finset.single_le_sum (f := fun k => if a k = a g then v i k else 0)
    (fun k (_ : k ∈ (univ : Finset (Fin 9))) => Nat.zero_le _) (mem_univ g)
  simpa only [bundleValue, ite_true] using h

private theorem removed_affine {K : ℕ} (hK : 6 ≤ K) (a : Fin 9 → Fin 4)
    (i : Fin 4) (g : Fin 9) :
    bundleValue (values K) a i (a g) - values K i g =
      (bundleValue (values 6) a i (a g) - values 6 i g) +
      (K-6) * (bundleValue slope a i (a g) - slope i g) := by
  rw [bundle_affine hK, values_affine hK]
  have hb := item_le_bundle (values 6) a i g
  have hs := item_le_bundle slope a i g
  rw [Nat.mul_sub_left_distrib]
  have hm := Nat.mul_le_mul_left (K-6) hs
  omega

private def allocation (n : ℕ) : Allocation :=
  fun g => ⟨n / 4^g.val % 4, Nat.mod_lt _ (by decide)⟩

private def utility (v : Fin 4 → Fin 9 → ℕ) (a : Allocation) (i j : Fin 4) : ℕ :=
  (if a 0 = j then v i 0 else 0) +
  (if a 1 = j then v i 1 else 0) +
  (if a 2 = j then v i 2 else 0) +
  (if a 3 = j then v i 3 else 0) +
  (if a 4 = j then v i 4 else 0) +
  (if a 5 = j then v i 5 else 0) +
  (if a 6 = j then v i 6 else 0) +
  (if a 7 = j then v i 7 else 0) +
  (if a 8 = j then v i 8 else 0)

private theorem utility_eq (v : Fin 4 → Fin 9 → ℕ) (a : Allocation) (i j : Fin 4) :
    utility v a i j = bundleValue v a i j := by
  simp [utility, bundleValue, Fin.sum_univ_succ, Nat.add_assoc]

private def violates (a : Allocation) (i : Fin 4) (g : Fin 9) : Prop :=
    let j := a g
    let u := utility (values 6) a i i
    let t := utility slope a i i
    let r := utility (values 6) a i j - values 6 i g
    let s := utility slope a i j - slope i g
    i ≠ j ∧ 0 < r ∧ 18*u ≤ 15*r ∧ 3*u+18*t ≤ 2*r+15*s ∧ 3*t ≤ 2*s

-- Try low-value goods first, since their removal leaves more value in the envied bundle.
private def violationOrder : List (Fin 9) := [8, 7, 2, 3, 4, 5, 6, 0, 1]

private def violation (a : Allocation) : Prop :=
  ∃ i, ∃ g ∈ violationOrder, violates a i g

private instance (a : Allocation) (i : Fin 4) (g : Fin 9) : Decidable (violates a i g) := by
  unfold violates
  infer_instance

private def improves (b a : Allocation) : Prop :=
  (∀ i, utility (values 6) a i i ≤ utility (values 6) b i i ∧
    utility slope a i i ≤ utility slope b i i) ∧
  ∃ i, utility (values 6) a i i < utility (values 6) b i i

private def witnesses : List Allocation :=
  [![0,2,3,1,1,3,1,2,3], ![0,2,3,1,1,3,3,2,1],
   ![3,1,0,0,2,2,0,2,3], ![3,1,0,0,2,2,2,0,3],
   ![2,0,3,1,1,3,1,0,3], ![2,0,3,1,1,3,3,0,1],
   ![1,3,0,0,2,2,0,2,1], ![1,3,0,0,2,2,2,0,1],
   ![0,1,3,1,2,3,2,2,3], ![0,3,3,1,1,2,2,2,1],
   ![0,1,3,0,2,2,3,2,3], ![2,1,0,0,2,3,3,0,3],
   ![2,1,3,0,1,3,0,0,3], ![2,3,0,1,1,3,0,0,1],
   ![0,3,0,1,2,2,1,2,1], ![2,3,0,0,1,2,1,0,1]]

private def swapLarge (a : Allocation) : Allocation :=
  fun g => if g = 0 then a 1 else if g = 1 then a 0 else a g

private def verified (n : ℕ) : Prop :=
  let a := allocation n
  violation a ∨ improves (swapLarge a) a ∨ ∃ b ∈ witnesses, improves b a

private instance (a : Allocation) : Decidable (violation a) :=
  decidable_of_iff
    ((List.finRange 4).any (fun i => violationOrder.any (fun g => decide (violates a i g))) =
      true)
    (by simp [violation, List.any_eq_true])

private instance (b a : Allocation) : Decidable (improves b a) := by
  unfold improves
  infer_instance

private instance (n : ℕ) : Decidable (verified n) := by
  unfold verified
  infer_instance

private theorem bundleVal_sdiff_ofAssignment {K : ℕ} (a : Allocation) (i : Fin 4) (g : Fin 9) :
    (valuation K).bundleVal i ((BundleAllocation.ofAssignment a).bundle (a g) \ {g}) =
      bundleValue (values K) a i (a g) - values K i g := by
  have h := (valuation K).bundleVal_sdiff_singleton_add (i := i)
    ((BundleAllocation.mem_ofAssignment (f := a) (g := g)).mpr rfl)
  rw [AdditiveValuation.bundleVal_ofAssignment] at h
  exact Nat.eq_sub_of_add_eq h

private theorem violation_not_approximateEFX {K : ℕ} (hK : 6 ≤ K)
    {α : ℝ} (hα : 2 / 3 + 1 / (K : ℝ) < α) (a : Allocation)
    (hv : violation a) :
    ¬ (valuation K).toMonotoneValuation.IsApproximateEFX α
      (BundleAllocation.ofAssignment a) := by
  simp only [violation, violates, utility_eq] at hv
  obtain ⟨i, g, _, hij, hr, h0, h1, h2⟩ := hv
  intro ha
  have hfair := ha i (a g) hij g (BundleAllocation.mem_ofAssignment.mpr rfl)
  simp only [AdditiveValuation.toMonotoneValuation_val, bundleVal_sdiff_ofAssignment,
    AdditiveValuation.bundleVal_ofAssignment, ← bundleValue.eq_def] at hfair
  rw [removed_affine hK, bundle_affine hK] at hfair
  let u := bundleValue (values 6) a i i
  let t := bundleValue slope a i i
  let r := bundleValue (values 6) a i (a g) - values 6 i g
  let s := bundleValue slope a i (a g) - slope i g
  let z : ℝ := (K-6 : ℕ)
  have hz : 0 ≤ z := Nat.cast_nonneg _
  have hu : 0 ≤ (u : ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have h0' : 18*(u : ℝ) ≤ 15*r := by exact_mod_cast h0
  have h1' : 3*(u : ℝ)+18*t ≤ 2*r+15*s := by exact_mod_cast h1
  have h2' : 3*(t : ℝ) ≤ 2*s := by exact_mod_cast h2
  have hK' : (K : ℝ) = 6+z := by
    dsimp [z]
    have : K = 6+(K-6) := by omega
    exact_mod_cast this
  have hpoly : (18+3*z)*((u : ℝ)+z*t) ≤ (15+2*z)*((r : ℝ)+z*s) := by
    nlinarith [mul_nonneg hz (sub_nonneg.mpr h1'),
      mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h2')]
  have hkpos : 0 < (K : ℝ) := by rw [hK']; positivity
  have halpha : 2*(K : ℝ)+3 < α*(3*K) := by
    have hm := mul_lt_mul_of_pos_right hα hkpos
    field_simp at hm
    nlinarith
  have hrz : 0 < (r : ℝ)+z*s := by positivity
  have hstrict := mul_lt_mul_of_pos_right halpha hrz
  push_cast at hfair
  change α*((r : ℝ)+z*s) ≤ (u : ℝ)+z*t at hfair
  rw [hK'] at hstrict
  nlinarith [mul_nonneg (show 0 ≤ 18+3*z by positivity) (sub_nonneg.mpr hfair)]

private theorem improves_dominates {K : ℕ} (hK : 6 ≤ K) (b a : Allocation)
    (h : improves b a) :
    (∀ i, (valuation K).bundleVal i ((BundleAllocation.ofAssignment a).bundle i) ≤
      (valuation K).bundleVal i ((BundleAllocation.ofAssignment b).bundle i)) ∧
    ∃ i, (valuation K).bundleVal i ((BundleAllocation.ofAssignment a).bundle i) <
      (valuation K).bundleVal i ((BundleAllocation.ofAssignment b).bundle i) := by
  simp only [improves, utility_eq] at h
  simp only [AdditiveValuation.bundleVal_ofAssignment, ← bundleValue.eq_def]
  constructor
  · intro i
    rw [bundle_affine hK, bundle_affine hK]
    exact Nat.add_le_add (h.1 i).1 (Nat.mul_le_mul_left _ (h.1 i).2)
  · obtain ⟨i, hi⟩ := h.2
    refine ⟨i, ?_⟩
    rw [bundle_affine hK, bundle_affine hK]
    exact Nat.add_lt_add_of_lt_of_le hi (Nat.mul_le_mul_left _ (h.1 i).2)

check_nat_intervals verified_all for verified with 64 blocks of depth 12

/-- Theorem 2 of [MahabadiRamakrishnanTarnawski2026], submission PDF pp. 9–11.
For each integer `K ≥ 6` and real factor `α > 2/3 + 1/K`, no allocation for the table is both
`α`-EFX and Pareto optimal. -/
theorem not_isApproximateEFX_and_isParetoOptimal {K : ℕ} (hK : 6 ≤ K)
    {α : ℝ} (hα : 2 / 3 + 1 / (K : ℝ) < α) (A : BundleAllocation 4 9) :
    ¬ ((valuation K).toMonotoneValuation.IsApproximateEFX α A ∧
      (valuation K).toMonotoneValuation.IsParetoOptimal A) := by
  rintro ⟨ha, hcomplete, hoptimal⟩
  have hmem := BundleAllocation.mem_completeAllocationList_iff.mpr hcomplete
  rw [BundleAllocation.completeAllocationList, List.mem_map] at hmem
  obtain ⟨a, _, rfl⟩ := hmem
  have hid : allocation (finFunctionFinEquiv a).val = a :=
    finFunctionFinEquiv.symm_apply_apply a
  have hc := verified_all (finFunctionFinEquiv a)
  unfold verified at hc
  rw [hid] at hc
  have hcontra (b : Allocation) (hb : improves b a) : False :=
    hoptimal ⟨BundleAllocation.ofAssignment b, BundleAllocation.isComplete_ofAssignment b,
      improves_dominates hK b a hb⟩
  rcases hc with hv | hb | ⟨b, _, hb⟩
  · exact violation_not_approximateEFX hK hα a hv ha
  · exact hcontra (swapLarge a) hb
  · exact hcontra b hb

-- One assignment achieves the endpoint throughout the parameter range.
private def endpoint : Allocation := ![2, 3, 0, 1, 1, 2, 0, 0, 0]

-- Charge the large goods three units, each ordinary good one, and the two small goods zero.
private def unitWeight : Fin 9 → ℕ := ![3, 3, 1, 1, 1, 1, 1, 0, 0]

private def units (a : Allocation) (i : Fin 4) : ℕ :=
  ∑ g : Fin 9, if a g = i then unitWeight g else 0

private theorem units_total (a : Allocation) : ∑ i, units a i = 11 := by
  simp only [units]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  decide

private theorem utility_cap {K : ℕ} (hK : 6 ≤ K) (a : Allocation) (i : Fin 4) :
    bundleValue (values K) a i i ≤ units a i * K +
      (if a 7 = i then 2 else 0) + (if a 8 = i then if i = 0 then 1 else 2 else 0) := by
  have h (g : Fin 9) : values K i g ≤ unitWeight g * K + (if g = 7 then 2 else 0) +
      (if g = 8 then if i = 0 then 1 else 2 else 0) := by
    fin_cases i <;> fin_cases g <;> simp [values, valuation, unitWeight] <;> omega
  have hs := Finset.sum_le_sum (s := Finset.univ) fun (g : Fin 9) _ =>
    show (if a g = i then values K i g else 0) ≤
      (if a g = i then unitWeight g else 0) * K +
      (if g = 7 then if a g = i then 2 else 0 else 0) +
      (if g = 8 then if a g = i then if i = 0 then 1 else 2 else 0 else 0) from by
        by_cases he : a g = i
        · simpa only [he, ite_true] using h g
        · simp [he]
  simpa only [bundleValue, units, sum_add_distrib, ← sum_mul, Finset.sum_ite_eq',
    mem_univ, ite_true] using hs

private theorem endpoint_optimal {K : ℕ} (hK : 6 ≤ K) :
    (valuation K).toMonotoneValuation.IsParetoOptimal (BundleAllocation.ofAssignment endpoint) := by
  refine ⟨BundleAllocation.isComplete_ofAssignment _, ?_⟩
  rintro ⟨B, hB, hw, j, hj⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp (BundleAllocation.mem_completeAllocationList_iff.mpr hB)
  simp only [AdditiveValuation.toMonotoneValuation_val, AdditiveValuation.bundleVal_ofAssignment,
    ← bundleValue.eq_def] at hw hj
  let need : Fin 4 → ℕ := ![2, 2, 4, 3]
  have hu (i : Fin 4) : bundleValue (values K) endpoint i i =
      need i * K + if i = 0 then 3 else 0 := by
    rw [← utility_eq]
    fin_cases i <;> simp [utility, endpoint, values, valuation, need] <;> omega
  have hl (i : Fin 4) : need i ≤ units a i := by
    by_contra hbad
    have h := (hw i).trans (utility_cap hK a i)
    rw [hu] at h
    have hm : (units a i + 1) * K ≤ need i * K := Nat.mul_le_mul_right K (by omega)
    rw [Nat.add_mul, one_mul] at hm
    split_ifs at h <;> omega
  have he (i : Fin 4) : units a i = need i :=
    ((Finset.sum_eq_sum_iff_of_le fun k _ => hl k).mp
      (by rw [units_total]; decide) i (mem_univ i)).symm
  have small : a 7 = 0 ∧ a 8 = 0 := by
    have h := (hw 0).trans (utility_cap hK a 0)
    rw [hu, he] at h
    by_cases h₇ : a 7 = 0 <;> by_cases h₈ : a 8 = 0 <;> simp [h₇, h₈] at h ⊢
  have h := hj.trans_le (utility_cap hK a j)
  rw [hu, he, small.1, small.2] at h
  rcases eq_or_ne j 0 with rfl | hz
  · simp [Nat.add_assoc] at h
  · simp [hz, hz.symm] at h

private theorem endpoint_fair {K : ℕ} (hK : 6 ≤ K) :
    (valuation K).toMonotoneValuation.IsApproximateEFX (2 / 3 + 1 / (K : ℝ))
      (BundleAllocation.ofAssignment endpoint) := by
  intro i j hij g hg
  obtain rfl := BundleAllocation.mem_ofAssignment.mp hg
  have hc : ∀ (i : Fin 4) (g : Fin 9), i ≠ endpoint g →
      let u := utility (values 6) endpoint i i
      let t := utility slope endpoint i i
      let r := utility (values 6) endpoint i (endpoint g) - values 6 i g
      let s := utility slope endpoint i (endpoint g) - slope i g
      15 * r ≤ 18 * u ∧ 2 * r + 15 * s ≤ 3 * u + 18 * t ∧ 2 * s ≤ 3 * t := by
    decide +kernel
  obtain ⟨h₀, h₁, h₂⟩ := by simpa only [utility_eq] using hc i g hij
  simp only [AdditiveValuation.toMonotoneValuation_val, bundleVal_sdiff_ofAssignment,
    AdditiveValuation.bundleVal_ofAssignment, ← bundleValue.eq_def]
  rw [removed_affine hK, bundle_affine hK]
  have hk : (0 : ℝ) < K := by positivity
  have hs : (K : ℝ) = 6 + ((K - 6 : ℕ) : ℝ) := by exact_mod_cast (by omega : K = 6 + (K - 6))
  have hnat := Nat.add_le_add (Nat.add_le_add h₀ (Nat.mul_le_mul_left (K - 6) h₁))
    (Nat.mul_le_mul_left ((K - 6) ^ 2) h₂)
  have hr' : (_ : ℝ) ≤ _ := (Nat.cast_le (α := ℝ)).mpr hnat
  push_cast at hr' ⊢
  field_simp
  rw [hs]
  linarith only [hr']

/-- Original tightness characterization for `valuation K`: for every `K ≥ 6` and real `α`,
there exists a complete allocation that is both `α`-EFX and Pareto optimal if and only if
`α ≤ 2 / 3 + 1 / K`. For all `K ≥ 6`, the same allocation attains the threshold `2 / 3 + 1 / K`
with utility vector `(2K + 3, 2K, 4K, 3K)`. -/
theorem exists_isApproximateEFX_and_isParetoOptimal_iff {K : ℕ} (hK : 6 ≤ K) (α : ℝ) :
    (∃ A, (valuation K).toMonotoneValuation.IsApproximateEFX α A ∧
      (valuation K).toMonotoneValuation.IsParetoOptimal A) ↔ α ≤ 2 / 3 + 1 / (K : ℝ) := by
  constructor
  · rintro ⟨A, hA⟩
    exact le_of_not_gt fun h => not_isApproximateEFX_and_isParetoOptimal hK h A hA
  · intro h
    refine ⟨_, ?_, endpoint_optimal hK⟩
    intro i j hij g hg
    exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
      (endpoint_fair hK i j hij g hg)

-- Concrete regime check at `K = 6` (`2 / 3 + 1 / 6 = 5 / 6`): `endpoint` achieves the sharp
-- threshold with positive utilities `(15, 12, 24, 18)`, whereas `α = 1` is infeasible.
private example :
    (fun i : Fin 4 =>
      (valuation 6).bundleVal i ((BundleAllocation.ofAssignment endpoint).bundle i)) =
        ![15, 12, 24, 18] ∧
      (∃ A, (valuation 6).toMonotoneValuation.IsApproximateEFX (5 / 6) A ∧
        (valuation 6).toMonotoneValuation.IsParetoOptimal A) ∧
      ¬ ∃ A, (valuation 6).toMonotoneValuation.IsApproximateEFX 1 A ∧
        (valuation 6).toMonotoneValuation.IsParetoOptimal A := by
  refine ⟨by decide, ?_, ?_⟩
  · exact (exists_isApproximateEFX_and_isParetoOptimal_iff (by decide) _).2 (by push_cast; linarith)
  · rw [exists_isApproximateEFX_and_isParetoOptimal_iff (by decide)]
    push_cast
    linarith

/-- Archimedean choice supplies a valid integer parameter for every real factor above `2/3`.
There is no restriction to rational approximation factors or to a fixed finite set of parameters. -/
private theorem exists_parameter {α : ℝ} (hα : 2 / 3 < α) :
    ∃ K : ℕ, 6 ≤ K ∧ 2 / 3 + 1 / (K : ℝ) < α := by
  have hgap : 0 < α - 2 / 3 := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (max 6 (1 / (α - 2 / 3)))
  have h6 : (6 : ℝ) < K := lt_of_le_of_lt (le_max_left _ _) hK
  have hbound : 1 / (α - 2 / 3) < (K : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hK
  have hpos : 0 < (K : ℝ) := by linarith
  have hrec : 1 / (K : ℝ) < α - 2 / 3 := (one_div_lt hpos hgap).mpr hbound
  refine ⟨K, ?_, by linarith⟩
  exact_mod_cast le_of_lt h6

/-- The arbitrary-factor endpoint in the introduction (PDF p. 3): for each real
`α > 2/3` there are strictly positive additive valuations for four agents and nine goods
for which every complete allocation fails `α`-EFX or Pareto optimality. The construction is
the integer-valued family of Theorem 2, so it also supplies ordinary rational or real valuations
by the canonical embeddings; no normalization or computational resource convention is imposed. -/
theorem exists_counterexample {α : ℝ} (hα : 2 / 3 < α) :
    ∃ W : AdditiveValuation 4 9 ℕ, (∀ i g, 0 < W.weight i g) ∧
      ∀ A : BundleAllocation 4 9,
        ¬ (W.toMonotoneValuation.IsApproximateEFX α A ∧
          W.toMonotoneValuation.IsParetoOptimal A) := by
  obtain ⟨K, hK, hαK⟩ := exists_parameter hα
  exact ⟨valuation K, values_pos hK, not_isApproximateEFX_and_isParetoOptimal hK hαK⟩

end ApproximateCounterexample

end Cslib.GameTheory.FairDivision.Indivisible
