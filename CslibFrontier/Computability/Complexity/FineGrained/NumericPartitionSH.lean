/-
Copyright (c) 2026 Erik Demaine, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.FineGrained.SatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.IntegerProgramming
public import CslibFrontier.Computability.Complexity.Problems.JobSequencing
public import CslibFrontier.Computability.Complexity.Problems.Knapsack
public import CslibFrontier.Computability.Complexity.Problems.MaxCut
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple
public import CslibFrontier.Computability.Complexity.Problems.Partition
public import CslibFrontier.Computability.Complexity.Problems.SubsetSum
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fine-grained SH and rSH lower bounds for numeric, partitioning, and cut problems

Under the deterministic Satisfiability Hypothesis (`Cslib.Complexity.SH`) and its bounded-error
randomized counterpart (`Cslib.Complexity.rSH`), polynomial-time reductions from width-three SAT
rule out fixed power savings in the exponent of the running time, up to polynomial overhead in the
native binary encoded input length [MITHardnessGroup2026SH, v2, §3, Theorem 3.1]
[MITHardnessGroup2026SH, v2, §7, Theorem 7.1(b)].

## Scope

This module transfers `SH` and `rSH` across existing certified polynomial-time reductions for
seven classic numeric, partitioning, scheduling, and cut problems:

* `SubsetSum` (`Cslib.Complexity.ThreeSAT.toSubsetSum`): linear in item count plus target
  bit-length (`0 < p < 1`), ruling out fixed power savings in item count and in target bit-length.
* `Partition` (`Cslib.Complexity.SubsetSum.toPartition`): linear in list length plus total-sum
  bit-length (`0 < p < 1`).
* `Knapsack` (`Cslib.Complexity.SubsetSum.toKnapsack`): linear in item count plus capacity and
  goal bit-lengths (`0 < p < 1`).
* `ZeroOneIP` (`Cslib.Complexity.SubsetSum.toZeroOneIP`): linear in equation count plus total
  coefficient entries (`0 < p < 1`).
* `JobSequencing` (`Cslib.Complexity.SubsetSum.toJobSequencing`): linear in job count plus
  penalty-bound bit-length (`0 < p < 1`).
* Weighted `MaxCut` (`Cslib.Complexity.Partition.toMaxCut`): linear in distinct endpoint count
  (`0 < p < 1`) and quadratic in weighted edge count (`0 < p < 1 / 2`) via the complete weighted
  graph construction.
* Unweighted `SimpleMaxCut` (`Cslib.Complexity.toSimpleMaxCut` composed with
  `Cslib.Complexity.toNAEEUThreeSAT` and `Cslib.Complexity.toPositiveOneInExactThreeSATThree`):
  linear in edge count (`0 < p < 1`), contrasting with the quadratic edge blowup of the weighted
  complete-graph reduction from `Partition`.

## Main results

* `Cslib.Complexity.SH.not_decidableInPowerExpTime_SubsetSum` and
  `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_SubsetSum` (with item-count and
  target bit-length corollaries).
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_Partition` and
  `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_Partition` (with length and sum
  bit-length corollaries).
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_Knapsack` and
  `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_Knapsack` (with item-count and
  capacity bit-length corollaries).
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_ZeroOneIP` and
  `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_ZeroOneIP` (with coefficient-count
  corollaries).
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_JobSequencing` and
  `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_JobSequencing` (with job-count
  corollaries).
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_MaxCut_vertices`,
  `Cslib.Complexity.SH.not_decidableInPowerExpTime_MaxCut_edges`, and their `rSH` counterparts.
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_SimpleMaxCut_edges` and
  `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_SimpleMaxCut_edges`.

## References

* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, §3, Theorem 3.1
  and §7, Theorem 7.1(b).
* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972].
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013].
* [M. R. Garey and D. S. Johnson, *Computers and Intractability*][GareyJohnson1979].
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak07].
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL PromiseProblem Turing.MultiTapeTM

/-! ### Private transfer helpers -/

private theorem solvesWithErrorInPowerExpTime_mono_measure
    {α : Type} {enc : α ↪ List Bool} {Q : PromiseProblem α} {E : ErrorModel}
    {μ ν : α → ℕ} {p : ℝ} (h : SolvesWithErrorInPowerExpTime Q enc E μ p)
    (hμ : ∀ a, μ a ≤ ν a) (hp : 0 ≤ p) :
    SolvesWithErrorInPowerExpTime Q enc E ν p := by
  simpa only [one_mul] using h.of_polyTime_promiseReduction (r := id)
    ComputableInPolyTime.id' (fun _ ha => ha) (fun _ ha => ha) (b := 1) (K := 0)
    (fun a => by
      rw [Nat.cast_zero, zero_add, one_mul, Real.rpow_one]
      exact_mod_cast Nat.add_le_add_right (hμ a) 1) zero_le_one hp

private theorem sh_of_polyTime_threeSAT (hSH : SH)
    {β : Type} {enc : β ↪ List Bool} {B : Set β} {μ : β → ℕ} {f : CNF ℕ → β} {b p : ℝ}
    (hb : 0 < b) (hp : 0 < p) (hbp : b * p < 1)
    (hf : ComputableInPolyTime f encCNF enc)
    (hmem : ∀ φ, φ ∈ ThreeSAT ↔ f φ ∈ B) {K : ℕ}
    (hsize : ∀ φ, (μ (f φ) + 1 : ℝ) ≤ (K + 1 : ℝ) * ((φ.numVars + φ.length : ℕ) + 1 : ℝ) ^ b) :
    ¬DecidableInPowerExpTime B enc μ p := by
  intro hsolver
  apply (SH_iff_KSAT (k := 3) le_rfl).mp hSH (b * p) (mul_pos hb hp) hbp
  rw [KSAT_three]
  exact hsolver.of_polyTime_reduction hf hmem (K := K) hsize hb.le hp.le

private theorem rSH_of_polyTime_threeSAT (hSH : rSH)
    {β : Type} {enc : β ↪ List Bool} {B : Set β} {μ : β → ℕ} {f : CNF ℕ → β} {b p : ℝ}
    (hb : 0 < b) (hp : 0 < p) (hbp : b * p < 1)
    (hf : ComputableInPolyTime f encCNF enc)
    (hmem : ∀ φ, φ ∈ ThreeSAT ↔ f φ ∈ B) {K : ℕ}
    (hsize : ∀ φ, (μ (f φ) + 1 : ℝ) ≤ (K + 1 : ℝ) * ((φ.numVars + φ.length : ℕ) + 1 : ℝ) ^ b) :
    ¬SolvesWithErrorInPowerExpTime (ofSet B) enc ErrorModel.bounded μ p := by
  intro hsolver
  apply (rSH_iff_KSAT (k := 3) le_rfl).mp hSH (b * p) (mul_pos hb hp) hbp
  rw [KSAT_three]
  exact hsolver.of_polyTime_promiseReduction (A := ofSet ThreeSAT) hf
    (fun φ hφ => (hmem φ).mp hφ) (fun φ hφ => mt (hmem φ).mpr hφ)
    (K := K) hsize hb.le hp.le

private theorem linear_real_bound {μ : CNF ℕ → ℕ} {K : ℕ}
    (h : ∀ φ, μ φ ≤ K * (φ.numVars + φ.length + 1)) (φ : CNF ℕ) :
    (μ φ + 1 : ℝ) ≤ (K + 1 : ℝ) * ((φ.numVars + φ.length : ℕ) + 1 : ℝ) ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  have hnat : μ φ + 1 ≤ (K + 1) * (φ.numVars + φ.length + 1) := by
    have := h φ
    nlinarith
  exact_mod_cast hnat

private theorem quad_real_bound {μ : CNF ℕ → ℕ} {K : ℕ}
    (h : ∀ φ, μ φ ≤ K * (φ.numVars + φ.length + 1) ^ 2) (φ : CNF ℕ) :
    (μ φ + 1 : ℝ) ≤ (K + 1 : ℝ) * ((φ.numVars + φ.length : ℕ) + 1 : ℝ) ^ (2 : ℝ) := by
  rw [Real.rpow_two]
  have hone : 1 ≤ (φ.numVars + φ.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hnat : μ φ + 1 ≤ (K + 1) * (φ.numVars + φ.length + 1) ^ 2 := by
    have := h φ
    nlinarith
  exact_mod_cast hnat

private theorem sh_of_linear_threeSAT (hSH : SH)
    {β : Type} {enc : β ↪ List Bool} {B : Set β} {μ : β → ℕ} {f : CNF ℕ → β} {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hf : ComputableInPolyTime f encCNF enc)
    (hmem : ∀ φ, φ ∈ ThreeSAT ↔ f φ ∈ B) {K : ℕ}
    (hsize : ∀ φ, μ (f φ) ≤ K * (φ.numVars + φ.length + 1)) :
    ¬DecidableInPowerExpTime B enc μ p :=
  sh_of_polyTime_threeSAT hSH zero_lt_one hp (by simpa using hp1) hf hmem (K := K)
    (linear_real_bound hsize)

private theorem rSH_of_linear_threeSAT (hSH : rSH)
    {β : Type} {enc : β ↪ List Bool} {B : Set β} {μ : β → ℕ} {f : CNF ℕ → β} {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hf : ComputableInPolyTime f encCNF enc)
    (hmem : ∀ φ, φ ∈ ThreeSAT ↔ f φ ∈ B) {K : ℕ}
    (hsize : ∀ φ, μ (f φ) ≤ K * (φ.numVars + φ.length + 1)) :
    ¬SolvesWithErrorInPowerExpTime (ofSet B) enc ErrorModel.bounded μ p :=
  rSH_of_polyTime_threeSAT hSH zero_lt_one hp (by simpa using hp1) hf hmem (K := K)
    (linear_real_bound hsize)

/-! ### Quantitative bounds on Sipser's digit construction -/

private theorem list_sum_le_mul {l : List ℕ} {M : ℕ} (h : ∀ a ∈ l, a ≤ M) :
    l.sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have ha := h a (List.mem_cons_self)
    have ht := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    omega

private theorem length_digitNumbers (φ : CNF ℕ) :
    (ThreeSAT.digitNumbers φ).length = 2 * (φ.numVars + φ.length) := by
  unfold ThreeSAT.digitNumbers
  simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, CNF.length_distinctVars]
  ring

private theorem eight_pow_eq (k : ℕ) : 8 ^ k = 2 ^ (3 * k) := by
  rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]

private theorem size_digitTarget_le (φ : CNF ℕ) :
    (ThreeSAT.digitTarget φ).size ≤ 3 * (φ.numVars + φ.length) := by
  rw [Nat.size_le, ← eight_pow_eq, ← CNF.length_distinctVars]
  exact ThreeSAT.digitTarget_lt

private theorem sum_digitNumbers_lt (φ : CNF ℕ) :
    (ThreeSAT.digitNumbers φ).sum < 2 ^ (4 * (φ.numVars + φ.length) + 1) := by
  let s := φ.numVars + φ.length
  have hle : (ThreeSAT.digitNumbers φ).sum ≤ (ThreeSAT.digitNumbers φ).length * 2 ^ (3 * s) :=
    list_sum_le_mul fun a ha => by
      have hlt : a < 8 ^ (φ.distinctVars.length + φ.length) := ThreeSAT.lt_of_mem_digitNumbers ha
      rw [CNF.length_distinctVars, eight_pow_eq] at hlt
      exact hlt.le
  have hlen : 2 * s < 2 ^ (s + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide)
  calc
    (ThreeSAT.digitNumbers φ).sum ≤ 2 * s * 2 ^ (3 * s) := by
      simpa [length_digitNumbers, s] using hle
    _ < 2 ^ (s + 1) * 2 ^ (3 * s) := Nat.mul_lt_mul_of_pos_right hlen (by positivity)
    _ = 2 ^ (4 * s + 1) := by
      rw [← pow_add]
      congr 1
      omega

private theorem toSubsetSum_bounds (φ : CNF ℕ) :
    (ThreeSAT.toSubsetSum φ).numbers.length ≤ 2 * (φ.numVars + φ.length) ∧
      (ThreeSAT.toSubsetSum φ).target.size ≤ 3 * (φ.numVars + φ.length) + 1 ∧
      (ThreeSAT.toSubsetSum φ).numbers.sum < 2 ^ (4 * (φ.numVars + φ.length) + 1) := by
  unfold ThreeSAT.toSubsetSum
  split_ifs with h
  · refine ⟨(length_digitNumbers φ).le, ?_, sum_digitNumbers_lt φ⟩
    exact (size_digitTarget_le φ).trans (Nat.le_succ _)
  · refine ⟨by simp, ?_, ?_⟩
    · simp only [Nat.size_one]
      omega
    · simp only [List.sum_nil]
      positivity

private theorem toSubsetSum_target_lt (φ : CNF ℕ) :
    (ThreeSAT.toSubsetSum φ).target < 2 ^ (3 * (φ.numVars + φ.length) + 1) :=
  Nat.size_le.mp (toSubsetSum_bounds φ).2.1

private theorem toSubsetSum_size_le (φ : CNF ℕ) :
    (ThreeSAT.toSubsetSum φ).numbers.length + (ThreeSAT.toSubsetSum φ).target.size ≤
      5 * (φ.numVars + φ.length + 1) := by
  have ⟨h1, h2, _⟩ := toSubsetSum_bounds φ
  omega

/-! ### SubsetSum -/

/-- Under SH, `SubsetSum` has no fixed power saving below one in the exponent measured in the
number of candidate numbers plus the binary bit-length of the target. -/
theorem SH.not_decidableInPowerExpTime_SubsetSum (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime SubsetSum encSubsetSum
      (fun x => x.numbers.length + x.target.size) p :=
  sh_of_linear_threeSAT h hp hp1 ThreeSAT.computableInPolyTime_toSubsetSum
    (fun φ => (ThreeSAT.toSubsetSum_mem_iff φ).symm) (K := 5) toSubsetSum_size_le

/-- Under SH, `SubsetSum` has no fixed power saving below one in the exponent measured in the
number of candidate numbers. -/
theorem SH.not_decidableInPowerExpTime_SubsetSum_length (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime SubsetSum encSubsetSum (fun x => x.numbers.length) p :=
  fun hFast => h.not_decidableInPowerExpTime_SubsetSum hp hp1
    (hFast.mono_measure (fun _ => Nat.le_add_right _ _) hp.le)

/-- Under SH, `SubsetSum` has no fixed power saving below one in the exponent measured in the
binary bit-length of the target. -/
theorem SH.not_decidableInPowerExpTime_SubsetSum_targetSize (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime SubsetSum encSubsetSum (fun x => x.target.size) p :=
  fun hFast => h.not_decidableInPowerExpTime_SubsetSum hp hp1
    (hFast.mono_measure (fun _ => Nat.le_add_left _ _) hp.le)

/-- Under rSH, `SubsetSum` has no bounded-error solver with a fixed power saving below one in
the exponent measured in the number of candidate numbers plus the target bit-length. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_SubsetSum (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet SubsetSum) encSubsetSum ErrorModel.bounded
      (fun x => x.numbers.length + x.target.size) p :=
  rSH_of_linear_threeSAT h hp hp1 ThreeSAT.computableInPolyTime_toSubsetSum
    (fun φ => (ThreeSAT.toSubsetSum_mem_iff φ).symm) (K := 5) toSubsetSum_size_le

/-- Under rSH, `SubsetSum` has no bounded-error solver with a fixed power saving below one in
the exponent measured in the number of candidate numbers. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_SubsetSum_length (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet SubsetSum) encSubsetSum ErrorModel.bounded
      (fun x => x.numbers.length) p :=
  fun hFast => h.not_solvesWithErrorInPowerExpTime_SubsetSum hp hp1
    (solvesWithErrorInPowerExpTime_mono_measure hFast (fun _ => Nat.le_add_right _ _) hp.le)

/-- Under rSH, `SubsetSum` has no bounded-error solver with a fixed power saving below one in
the exponent measured in the binary bit-length of the target. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_SubsetSum_targetSize (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet SubsetSum) encSubsetSum ErrorModel.bounded
      (fun x => x.target.size) p :=
  fun hFast => h.not_solvesWithErrorInPowerExpTime_SubsetSum hp hp1
    (solvesWithErrorInPowerExpTime_mono_measure hFast (fun _ => Nat.le_add_left _ _) hp.le)

/-! ### Partition -/

private theorem toPartition_sum_lt (φ : CNF ℕ) :
    (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ)).sum <
      2 ^ (4 * (φ.numVars + φ.length) + 3) := by
  have ⟨_, _, hsum⟩ := toSubsetSum_bounds φ
  have ht := toSubsetSum_target_lt φ
  have hpow : 2 ^ (3 * (φ.numVars + φ.length) + 1) ≤ 2 ^ (4 * (φ.numVars + φ.length) + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have heq : (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ)).sum =
      2 * (ThreeSAT.toSubsetSum φ).numbers.sum + 2 * (ThreeSAT.toSubsetSum φ).target + 2 := by
    simp only [SubsetSum.toPartition, List.sum_append, List.sum_cons, List.sum_nil]
    omega
  have hexp : 2 ^ (4 * (φ.numVars + φ.length) + 3) = 4 * 2 ^ (4 * (φ.numVars + φ.length) + 1) := by
    rw [show 4 * (φ.numVars + φ.length) + 3 = (4 * (φ.numVars + φ.length) + 1) + 2 by omega,
      pow_add]
    ring
  omega

private theorem toPartition_size_le (φ : CNF ℕ) :
    let l := SubsetSum.toPartition (ThreeSAT.toSubsetSum φ)
    l.length + l.sum.size ≤ 6 * (φ.numVars + φ.length + 1) := by
  have ⟨h1, _, _⟩ := toSubsetSum_bounds φ
  have hlen : (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ)).length =
      (ThreeSAT.toSubsetSum φ).numbers.length + 2 := by
    simp [SubsetSum.toPartition]
  have hsize : (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ)).sum.size ≤
      4 * (φ.numVars + φ.length) + 3 :=
    Nat.size_le.mpr (toPartition_sum_lt φ)
  dsimp only
  omega

/-- Under SH, `Partition` has no fixed power saving below one in the exponent measured in the
list length plus the binary bit-length of the total sum. -/
theorem SH.not_decidableInPowerExpTime_Partition (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime Partition (encList encNat) (fun l => l.length + l.sum.size) p :=
  sh_of_linear_threeSAT h hp hp1
    (SubsetSum.computableInPolyTime_toPartition.comp ThreeSAT.computableInPolyTime_toSubsetSum)
    (fun φ => ((SubsetSum.toPartition_mem_iff _).trans (ThreeSAT.toSubsetSum_mem_iff φ)).symm)
    (K := 6) toPartition_size_le

/-- Under SH, `Partition` has no fixed power saving below one in the exponent measured in the
number of elements. -/
theorem SH.not_decidableInPowerExpTime_Partition_length (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime Partition (encList encNat) List.length p :=
  fun hFast => h.not_decidableInPowerExpTime_Partition hp hp1
    (hFast.mono_measure (fun _ => Nat.le_add_right _ _) hp.le)

/-- Under SH, `Partition` has no fixed power saving below one in the exponent measured in the
binary bit-length of the total sum. -/
theorem SH.not_decidableInPowerExpTime_Partition_sumSize (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime Partition (encList encNat) (fun l => l.sum.size) p :=
  fun hFast => h.not_decidableInPowerExpTime_Partition hp hp1
    (hFast.mono_measure (fun _ => Nat.le_add_left _ _) hp.le)

/-- Under rSH, `Partition` has no bounded-error solver with a fixed power saving below one in
the exponent measured in the list length plus the total-sum bit-length. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_Partition (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet Partition) (encList encNat) ErrorModel.bounded
      (fun l => l.length + l.sum.size) p :=
  rSH_of_linear_threeSAT h hp hp1
    (SubsetSum.computableInPolyTime_toPartition.comp ThreeSAT.computableInPolyTime_toSubsetSum)
    (fun φ => ((SubsetSum.toPartition_mem_iff _).trans (ThreeSAT.toSubsetSum_mem_iff φ)).symm)
    (K := 6) toPartition_size_le

/-- Under rSH, `Partition` has no bounded-error solver with a fixed power saving below one in
the exponent measured in the number of elements. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_Partition_length (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet Partition) (encList encNat) ErrorModel.bounded
      List.length p :=
  fun hFast => h.not_solvesWithErrorInPowerExpTime_Partition hp hp1
    (solvesWithErrorInPowerExpTime_mono_measure hFast (fun _ => Nat.le_add_right _ _) hp.le)

/-- Under rSH, `Partition` has no bounded-error solver with a fixed power saving below one in
the exponent measured in the binary bit-length of the total sum. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_Partition_sumSize (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet Partition) (encList encNat) ErrorModel.bounded
      (fun l => l.sum.size) p :=
  fun hFast => h.not_solvesWithErrorInPowerExpTime_Partition hp hp1
    (solvesWithErrorInPowerExpTime_mono_measure hFast (fun _ => Nat.le_add_left _ _) hp.le)

/-! ### Knapsack -/

private theorem toKnapsack_size_le (φ : CNF ℕ) :
    let x := SubsetSum.toKnapsack (ThreeSAT.toSubsetSum φ)
    x.items.length + x.capacity.size + x.goal.size ≤ 8 * (φ.numVars + φ.length + 1) := by
  have ⟨h1, h2, _⟩ := toSubsetSum_bounds φ
  simp only [SubsetSum.toKnapsack, List.length_map]
  omega

/-- Under SH, `Knapsack` has no fixed power saving below one in the exponent measured in the
item count plus the binary bit-lengths of the capacity and goal. -/
theorem SH.not_decidableInPowerExpTime_Knapsack (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime Knapsack encKnapsack
      (fun x => x.items.length + x.capacity.size + x.goal.size) p :=
  sh_of_linear_threeSAT h hp hp1
    (SubsetSum.computableInPolyTime_toKnapsack.comp ThreeSAT.computableInPolyTime_toSubsetSum)
    (fun φ => ((SubsetSum.toKnapsack_mem_iff _).trans (ThreeSAT.toSubsetSum_mem_iff φ)).symm)
    (K := 8) toKnapsack_size_le

/-- Under SH, `Knapsack` has no fixed power saving below one in the exponent measured in the
number of items. -/
theorem SH.not_decidableInPowerExpTime_Knapsack_items (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime Knapsack encKnapsack (fun x => x.items.length) p :=
  fun hFast => h.not_decidableInPowerExpTime_Knapsack hp hp1
    (hFast.mono_measure (fun _ => by omega) hp.le)

/-- Under SH, `Knapsack` has no fixed power saving below one in the exponent measured in the
binary bit-length of the capacity. -/
theorem SH.not_decidableInPowerExpTime_Knapsack_capacitySize (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime Knapsack encKnapsack (fun x => x.capacity.size) p :=
  fun hFast => h.not_decidableInPowerExpTime_Knapsack hp hp1
    (hFast.mono_measure (fun _ => by omega) hp.le)

/-- Under rSH, `Knapsack` has no bounded-error solver with a fixed power saving below one in
the exponent measured in the item count plus the capacity and goal bit-lengths. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_Knapsack (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet Knapsack) encKnapsack ErrorModel.bounded
      (fun x => x.items.length + x.capacity.size + x.goal.size) p :=
  rSH_of_linear_threeSAT h hp hp1
    (SubsetSum.computableInPolyTime_toKnapsack.comp ThreeSAT.computableInPolyTime_toSubsetSum)
    (fun φ => ((SubsetSum.toKnapsack_mem_iff _).trans (ThreeSAT.toSubsetSum_mem_iff φ)).symm)
    (K := 8) toKnapsack_size_le

/-- Under rSH, `Knapsack` has no bounded-error solver with a fixed power saving below one in
the exponent measured in the number of items. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_Knapsack_items (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet Knapsack) encKnapsack ErrorModel.bounded
      (fun x => x.items.length) p :=
  fun hFast => h.not_solvesWithErrorInPowerExpTime_Knapsack hp hp1
    (solvesWithErrorInPowerExpTime_mono_measure hFast (fun _ => by omega) hp.le)

/-- Under rSH, `Knapsack` has no bounded-error solver with a fixed power saving below one in
the exponent measured in the binary bit-length of the capacity. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_Knapsack_capacitySize (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet Knapsack) encKnapsack ErrorModel.bounded
      (fun x => x.capacity.size) p :=
  fun hFast => h.not_solvesWithErrorInPowerExpTime_Knapsack hp hp1
    (solvesWithErrorInPowerExpTime_mono_measure hFast (fun _ => by omega) hp.le)

/-! ### ZeroOneIP -/

private theorem toZeroOneIP_size_le (φ : CNF ℕ) :
    let C := SubsetSum.toZeroOneIP (ThreeSAT.toSubsetSum φ)
    C.length + (C.map fun c => c.coeffs.length).sum ≤ 2 * (φ.numVars + φ.length + 1) := by
  have ⟨h1, _, _⟩ := toSubsetSum_bounds φ
  simp only [SubsetSum.toZeroOneIP, List.length_singleton, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  omega

/-- Under SH, `ZeroOneIP` has no fixed power saving below one in the exponent measured in the
number of equations plus total variable-coefficient entries. -/
theorem SH.not_decidableInPowerExpTime_ZeroOneIP (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime ZeroOneIP encZeroOneIP
      (fun C => C.length + (C.map fun c => c.coeffs.length).sum) p :=
  sh_of_linear_threeSAT h hp hp1
    (SubsetSum.computableInPolyTime_toZeroOneIP.comp ThreeSAT.computableInPolyTime_toSubsetSum)
    (fun φ => ((SubsetSum.toZeroOneIP_mem_iff _).trans (ThreeSAT.toSubsetSum_mem_iff φ)).symm)
    (K := 2) toZeroOneIP_size_le

/-- Under SH, `ZeroOneIP` has no fixed power saving below one in the exponent measured in the
total number of variable-coefficient entries. -/
theorem SH.not_decidableInPowerExpTime_ZeroOneIP_coeffs (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime ZeroOneIP encZeroOneIP
      (fun C => (C.map fun c => c.coeffs.length).sum) p :=
  fun hFast => h.not_decidableInPowerExpTime_ZeroOneIP hp hp1
    (hFast.mono_measure (fun _ => Nat.le_add_left _ _) hp.le)

/-- Under rSH, `ZeroOneIP` has no bounded-error solver with a fixed power saving below one in
the exponent measured in the number of equations plus total coefficient entries. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_ZeroOneIP (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet ZeroOneIP) encZeroOneIP ErrorModel.bounded
      (fun C => C.length + (C.map fun c => c.coeffs.length).sum) p :=
  rSH_of_linear_threeSAT h hp hp1
    (SubsetSum.computableInPolyTime_toZeroOneIP.comp ThreeSAT.computableInPolyTime_toSubsetSum)
    (fun φ => ((SubsetSum.toZeroOneIP_mem_iff _).trans (ThreeSAT.toSubsetSum_mem_iff φ)).symm)
    (K := 2) toZeroOneIP_size_le

/-- Under rSH, `ZeroOneIP` has no bounded-error solver with a fixed power saving below one in
the exponent measured in the total number of variable-coefficient entries. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_ZeroOneIP_coeffs (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet ZeroOneIP) encZeroOneIP ErrorModel.bounded
      (fun C => (C.map fun c => c.coeffs.length).sum) p :=
  fun hFast => h.not_solvesWithErrorInPowerExpTime_ZeroOneIP hp hp1
    (solvesWithErrorInPowerExpTime_mono_measure hFast (fun _ => Nat.le_add_left _ _) hp.le)

/-! ### JobSequencing -/

private theorem toJobSequencing_size_le (φ : CNF ℕ) :
    let x := SubsetSum.toJobSequencing (ThreeSAT.toSubsetSum φ)
    x.jobs.length + x.bound.size ≤ 6 * (φ.numVars + φ.length + 1) := by
  have ⟨h1, _, hsum⟩ := toSubsetSum_bounds φ
  dsimp only [SubsetSum.toJobSequencing]
  split_ifs with ht
  · have hbound : ((ThreeSAT.toSubsetSum φ).numbers.sum - (ThreeSAT.toSubsetSum φ).target).size ≤
        4 * (φ.numVars + φ.length) + 1 :=
      Nat.size_le.mpr ((Nat.sub_le _ _).trans_lt hsum)
    simp only [List.length_map]
    omega
  · simp only [List.length_singleton, Nat.size_zero, add_zero]
    omega

/-- Under SH, `JobSequencing` has no fixed power saving below one in the exponent measured in
the number of jobs plus the binary bit-length of the penalty bound. -/
theorem SH.not_decidableInPowerExpTime_JobSequencing (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime JobSequencing encJobSequencing
      (fun x => x.jobs.length + x.bound.size) p :=
  sh_of_linear_threeSAT h hp hp1
    (SubsetSum.computableInPolyTime_toJobSequencing.comp ThreeSAT.computableInPolyTime_toSubsetSum)
    (fun φ => ((SubsetSum.toJobSequencing_mem_iff _).trans (ThreeSAT.toSubsetSum_mem_iff φ)).symm)
    (K := 6) toJobSequencing_size_le

/-- Under SH, `JobSequencing` has no fixed power saving below one in the exponent measured in
the number of jobs. -/
theorem SH.not_decidableInPowerExpTime_JobSequencing_jobs (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime JobSequencing encJobSequencing (fun x => x.jobs.length) p :=
  fun hFast => h.not_decidableInPowerExpTime_JobSequencing hp hp1
    (hFast.mono_measure (fun _ => Nat.le_add_right _ _) hp.le)

/-- Under rSH, `JobSequencing` has no bounded-error solver with a fixed power saving below one
in the exponent measured in the number of jobs plus the penalty-bound bit-length. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_JobSequencing (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet JobSequencing) encJobSequencing ErrorModel.bounded
      (fun x => x.jobs.length + x.bound.size) p :=
  rSH_of_linear_threeSAT h hp hp1
    (SubsetSum.computableInPolyTime_toJobSequencing.comp ThreeSAT.computableInPolyTime_toSubsetSum)
    (fun φ => ((SubsetSum.toJobSequencing_mem_iff _).trans (ThreeSAT.toSubsetSum_mem_iff φ)).symm)
    (K := 6) toJobSequencing_size_le

/-- Under rSH, `JobSequencing` has no bounded-error solver with a fixed power saving below one
in the exponent measured in the number of jobs. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_JobSequencing_jobs (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet JobSequencing) encJobSequencing ErrorModel.bounded
      (fun x => x.jobs.length) p :=
  fun hFast => h.not_solvesWithErrorInPowerExpTime_JobSequencing hp hp1
    (solvesWithErrorInPowerExpTime_mono_measure hFast (fun _ => Nat.le_add_right _ _) hp.le)

/-! ### Weighted MaxCut -/

private theorem card_endpoints_productEdges_le (a : List ℕ) (n : ℕ) :
    (MaxCut.endpoints (Partition.productEdges a n)).toFinset.card ≤ n := by
  have hsub : (MaxCut.endpoints (Partition.productEdges a n)).toFinset ⊆ Finset.range n := by
    intro v hv
    rw [List.mem_toFinset] at hv
    simp only [MaxCut.endpoints, Partition.productEdges, List.mem_flatMap, List.mem_map,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hv
    obtain ⟨e, ⟨j, hj, i, hi, rfl⟩, rfl | rfl⟩ := hv
    · exact Finset.mem_range.mpr (hi.trans hj)
    · exact Finset.mem_range.mpr hj
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range n)

private theorem length_productEdges_le (a : List ℕ) (n : ℕ) :
    (Partition.productEdges a n).length ≤ n ^ 2 := by
  induction n with
  | zero => simp [Partition.productEdges]
  | succ n ih =>
    have hstep : Partition.productEdges a (n + 1) = Partition.productEdges a n ++
        (List.range n).map fun i => ⟨i, n, a.getD i 0 * a.getD n 0⟩ := by
      simp only [Partition.productEdges, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    rw [hstep, List.length_append, List.length_map, List.length_range]
    nlinarith

private theorem toMaxCut_vertices_le (φ : CNF ℕ) :
    let x := Partition.toMaxCut (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ))
    (MaxCut.endpoints x.edges).toFinset.card ≤ 2 * (φ.numVars + φ.length + 1) := by
  have ⟨h1, _, _⟩ := toSubsetSum_bounds φ
  have hcard := card_endpoints_productEdges_le
    (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ))
    (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ)).length
  have hlen : (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ)).length =
      (ThreeSAT.toSubsetSum φ).numbers.length + 2 := by
    simp [SubsetSum.toPartition]
  dsimp only [Partition.toMaxCut]
  omega

private theorem toMaxCut_edges_le (φ : CNF ℕ) :
    (Partition.toMaxCut (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ))).edges.length ≤
      4 * (φ.numVars + φ.length + 1) ^ 2 := by
  have ⟨h1, _, _⟩ := toSubsetSum_bounds φ
  have hedge := length_productEdges_le
    (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ))
    (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ)).length
  have hlen : (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ)).length ≤
      2 * (φ.numVars + φ.length + 1) := by
    simp only [SubsetSum.toPartition, List.length_append, List.length_cons, List.length_nil]
    omega
  dsimp only [Partition.toMaxCut]
  nlinarith

/-- Under SH, weighted `MaxCut` has no fixed power saving below one in the exponent measured
in the number of distinct endpoint vertices. -/
theorem SH.not_decidableInPowerExpTime_MaxCut_vertices (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime MaxCut encMaxCut
      (fun x => (MaxCut.endpoints x.edges).toFinset.card) p :=
  sh_of_linear_threeSAT h hp hp1
    (Partition.computableInPolyTime_toMaxCut.comp
      (SubsetSum.computableInPolyTime_toPartition.comp ThreeSAT.computableInPolyTime_toSubsetSum))
    (fun φ => ((Partition.toMaxCut_mem_iff _).trans
      ((SubsetSum.toPartition_mem_iff _).trans (ThreeSAT.toSubsetSum_mem_iff φ))).symm)
    (K := 2) toMaxCut_vertices_le

/-- Under SH, weighted `MaxCut` has no fixed power saving below one half in the exponent
measured in the number of weighted edges. -/
theorem SH.not_decidableInPowerExpTime_MaxCut_edges (h : SH) {p : ℝ}
    (hp : 0 < p) (hp2 : p < 1 / 2) :
    ¬DecidableInPowerExpTime MaxCut encMaxCut (fun x => x.edges.length) p :=
  sh_of_polyTime_threeSAT h (b := 2) (by norm_num) hp (by linarith)
    (Partition.computableInPolyTime_toMaxCut.comp
      (SubsetSum.computableInPolyTime_toPartition.comp ThreeSAT.computableInPolyTime_toSubsetSum))
    (fun φ => ((Partition.toMaxCut_mem_iff _).trans
      ((SubsetSum.toPartition_mem_iff _).trans (ThreeSAT.toSubsetSum_mem_iff φ))).symm)
    (K := 4) (quad_real_bound toMaxCut_edges_le)

/-- Under rSH, weighted `MaxCut` has no bounded-error solver with a fixed power saving below
one in the exponent measured in the number of distinct endpoint vertices. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_MaxCut_vertices (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet MaxCut) encMaxCut ErrorModel.bounded
      (fun x => (MaxCut.endpoints x.edges).toFinset.card) p :=
  rSH_of_linear_threeSAT h hp hp1
    (Partition.computableInPolyTime_toMaxCut.comp
      (SubsetSum.computableInPolyTime_toPartition.comp ThreeSAT.computableInPolyTime_toSubsetSum))
    (fun φ => ((Partition.toMaxCut_mem_iff _).trans
      ((SubsetSum.toPartition_mem_iff _).trans (ThreeSAT.toSubsetSum_mem_iff φ))).symm)
    (K := 2) toMaxCut_vertices_le

/-- Under rSH, weighted `MaxCut` has no bounded-error solver with a fixed power saving below
one half in the exponent measured in the number of weighted edges. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_MaxCut_edges (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp2 : p < 1 / 2) :
    ¬SolvesWithErrorInPowerExpTime (ofSet MaxCut) encMaxCut ErrorModel.bounded
      (fun x => x.edges.length) p :=
  rSH_of_polyTime_threeSAT h (b := 2) (by norm_num) hp (by linarith)
    (Partition.computableInPolyTime_toMaxCut.comp
      (SubsetSum.computableInPolyTime_toPartition.comp ThreeSAT.computableInPolyTime_toSubsetSum))
    (fun φ => ((Partition.toMaxCut_mem_iff _).trans
      ((SubsetSum.toPartition_mem_iff _).trans (ThreeSAT.toSubsetSum_mem_iff φ))).symm)
    (K := 4) (quad_real_bound toMaxCut_edges_le)

/-! ### Unweighted SimpleMaxCut -/

private theorem toNAEEUThreeSAT_of_positive (φ : CNF ℕ) :
    toNAEEUThreeSAT (toPositiveOneInExactThreeSATThree φ) =
      (toPositiveOneInExactThreeSATThree φ).flatMap NAEEUThreeSAT.clause := by
  have hcheck : PositiveOneInExactThreeSAT.syntaxCheck (toPositiveOneInExactThreeSATThree φ) =
      true :=
    (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mpr
      ⟨exactClauses_toPositiveOneInExactThreeSATThree φ,
        positive_toPositiveOneInExactThreeSATThree φ⟩
  simp [toNAEEUThreeSAT, hcheck]

private theorem toSimpleMaxCut_of_threeSAT_mem_iff (φ : CNF ℕ) :
    φ ∈ ThreeSAT ↔
      toSimpleMaxCut (toNAEEUThreeSAT (toPositiveOneInExactThreeSATThree φ)) ∈ SimpleMaxCut := by
  set ψ₁ := toPositiveOneInExactThreeSATThree φ
  set ψ₂ := toNAEEUThreeSAT ψ₁
  have hexact : ψ₂.IsExactThreeDistinct := by
    rw [show ψ₂ = ψ₁.flatMap NAEEUThreeSAT.clause from toNAEEUThreeSAT_of_positive φ]
    intro c hc
    obtain ⟨d, hd, hcd⟩ := List.mem_flatMap.mp hc
    exact NAEEUThreeSAT.exact_clause d (exactClauses_toPositiveOneInExactThreeSATThree φ d hd) c hcd
  rw [toSimpleMaxCut_mem_iff fun c hc => (hexact c hc).1]
  have hnae : ψ₂.NAESatisfiable ↔ ψ₂ ∈ NAEEUThreeSAT :=
    ⟨fun h => ⟨hexact, h⟩, fun h => h.2⟩
  rw [hnae, mem_NAEEUThreeSAT_toNAEEUThreeSAT_iff,
    mem_PositiveOneInExactThreeSAT_toPositiveOneInExactThreeSATThree_iff]

private theorem length_edges_toSimpleMaxCut_of_threeSAT (φ : CNF ℕ) :
    (toSimpleMaxCut (toNAEEUThreeSAT (toPositiveOneInExactThreeSATThree φ))).graph.edges.length ≤
      48672 * (φ.numVars + φ.length + 1) := by
  have hcl : ∀ c : Clause ℕ, (NAEEUThreeSAT.clause c).length = 4 := fun _ => rfl
  rw [length_edges_toSimpleMaxCut, toNAEEUThreeSAT_of_positive, List.length_flatMap]
  simp only [hcl, List.map_const', List.sum_replicate, smul_eq_mul]
  have hpos : (toPositiveOneInExactThreeSATThree φ).length ≤ 169 * (toThreeSATThree φ).length :=
    CNF.PositiveExactOneCompile.length_formula_le (toThreeSATThree φ)
  have hsplit : (toThreeSATThree φ).length ≤ 4 * φ.length + 1 := by
    by_cases hw : ∀ c ∈ φ, c.length ≤ 3
    · have hvars := CNF.length_vars_le_mul_length hw
      rw [length_toThreeSATThree φ hw]
      omega
    · have hg : φ.all (fun c => decide (c.length ≤ 3)) = false := by simpa using hw
      simp [toThreeSATThree, hg]
  omega

/-- Under SH, unweighted `SimpleMaxCut` has no fixed power saving below one in the exponent
measured in the number of edges. -/
theorem SH.not_decidableInPowerExpTime_SimpleMaxCut_edges (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime SimpleMaxCut encSimpleMaxCut (fun x => x.graph.edges.length) p :=
  sh_of_linear_threeSAT h hp hp1
    (computableInPolyTime_toSimpleMaxCut.comp
      (computableInPolyTime_toNAEEUThreeSAT.comp
        computableInPolyTime_toPositiveOneInExactThreeSATThree))
    toSimpleMaxCut_of_threeSAT_mem_iff (K := 48672) length_edges_toSimpleMaxCut_of_threeSAT

/-- Under rSH, unweighted `SimpleMaxCut` has no bounded-error solver with a fixed power saving
below one in the exponent measured in the number of edges. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_SimpleMaxCut_edges (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet SimpleMaxCut) encSimpleMaxCut ErrorModel.bounded
      (fun x => x.graph.edges.length) p :=
  rSH_of_linear_threeSAT h hp hp1
    (computableInPolyTime_toSimpleMaxCut.comp
      (computableInPolyTime_toNAEEUThreeSAT.comp
        computableInPolyTime_toPositiveOneInExactThreeSATThree))
    toSimpleMaxCut_of_threeSAT_mem_iff (K := 48672) length_edges_toSimpleMaxCut_of_threeSAT

end Cslib.Complexity
