/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Syndrome Decoding over finite fields

This module defines the canonical search and decision Syndrome Decoding (SD) games over an
arbitrary finite field `F` (specializing directly to `ZMod 2`), reusing `Cslib.Code.syndrome` and
Mathlib's `hammingNorm`.

Given parameters `p : SDParams` (`rows = r`, `cols = n`, `weight = w ≤ n`), a Syndrome Decoding
instance `inst : SDInstance F r n` carries a parity-check matrix `H : Matrix (Fin r) (Fin n) F`,
a target syndrome `s : Fin r → F`, and a Hamming weight bound `w`. A witness `e : Fin n → F`
solves `inst` (`inst.IsSolution e`) when `hammingWeight e ≤ inst.weight` and
`Cslib.Code.syndrome inst.parityCheck e = inst.syndrome`, and is an exact-weight solution
(`inst.IsExactSolution e`) when `hammingWeight e = inst.weight`.

The search game `sdSearchGame` samples a uniform parity-check matrix `H` and a uniform error
vector `e` of exact Hamming weight `w`, hands `⟨H, H *ᵥ e, w⟩` to the solver, and accepts iff the
returned vector is a valid solution. The decision games `sdRealGame` and `sdUniformGame` compare
`⟨H, H *ᵥ e, w⟩` against `⟨H, s, w⟩` for uniform `s : Fin r → F`, measured by `Game.advantage` in
`ℝ≥0` (and real-valued `Pr[...]` probabilities).

## Main definitions

* `Cslib.Crypto.PostQuantum.SyndromeDecoding.SDParams`: syndrome-decoding parameter record
  `(rows, cols, weight)` with `weight ≤ cols`.
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.SDInstance`: concrete instance `(H, s, w)` with
  `IsSolution` and `IsExactSolution`.
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.hammingWeight`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.weightSphere`: Hamming weight (`hammingNorm`) and
  exact-weight sphere `{e | hammingWeight e = w}`.
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdSearchExperiment`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdSearchGame`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdRealExperiment`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdRealGame`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdUniformExperiment`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdUniformGame`: canonical search and decision SD
  experiments and games.
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.SDSearchHard`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.SDDecisionHard`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.SDSearchWithin`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.SDDecisionWithin`: asymptotic and concrete hardness
  predicates (novel to this library).
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdZeroSolver`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdZeroDistinguisher`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdWeightOneFind`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdWeightOneSolver`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdDummyDistinguisher`: explicit attack and
  non-vacuity adversaries.

## Main results

* `Cslib.Crypto.PostQuantum.SyndromeDecoding.succProbability_sdSearchGame_zeroSolver_weight_zero`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.advantage_sdZeroDistinguisher_weight_zero`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.half_le_advantage_sdZeroDistinguisher_weight_zero`:
  exact `w = 0` search (`succProbability = 1`) and decision (`advantage = 1 - |F|^{-r} ≥ 1/2`)
  attacks.
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.succProbability_sdSearchGame_weightOneSolver`:
  computable `O(n r)` column-lookup attack achieving `succProbability = 1` at `w = 1`.
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.succProbability_sdSearchGame_zeroSolver_pos`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.succProbability_sdSearchGame_zeroSolver_lt_one`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.advantage_sdDummyDistinguisher`: non-vacuity bounds
  (`< 1` and `= 0`) on non-degenerate parameters.
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.not_sdSearchHard_weight_zero`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.not_sdDecisionHard_weight_zero`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.not_sdSearchHard_weight_one`: refutations of the
  asymptotic hardness predicates on broken parameter schedules.

## References

* E. R. Berlekamp, R. J. McEliece, and H. C. A. van Tilborg, *On the Inherent Intractability of
  Certain Coding Problems*, IEEE Trans. Inform. Theory 24(3), 1978
  ([BerlekampMcElieceVanTilborg1978]).
-/

public section

namespace Cslib.Crypto.PostQuantum

open Cslib.Probability
open scoped NNReal

/-! ### Shared finite-field probability helpers -/

/-- Pushing `PMF.uniformOfFintype G` forward along any surjective additive homomorphism `f : G →+ H`
between finite types yields `PMF.uniformOfFintype H`. -/
theorem uniformOfFintype_map_of_surjective_addHom {G H : Type*} [AddGroup G] [Fintype G]
    [Nonempty G] [AddCommMonoid H] [Fintype H] [Nonempty H]
    (f : G →+ H) (hf : Function.Surjective f) :
    (PMF.uniformOfFintype G).map f = PMF.uniformOfFintype H := by
  classical
  ext y
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  have hsum : ∑ a : G, (if y = f a then PMF.uniformOfFintype G a else 0) =
      ((Finset.univ.filter fun a : G => f a = y).card : ENNReal) *
        (Fintype.card G : ENNReal)⁻¹ := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : f a = y
    · simp [h, PMF.uniformOfFintype_apply]
    · simp [h, Ne.symm h]
  rw [hsum]
  have hcard : ((Finset.univ.filter fun a : G => f a = y).card : ENNReal) *
      (Fintype.card H : ENNReal) = (Fintype.card G : ENNReal) := by
    exact_mod_cast AddMonoidHom.card_filter_eq_mul_card_of_surjective f hf y
  have hG0 : (Fintype.card G : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hGtop : (Fintype.card G : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hH0 : (Fintype.card H : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hHtop : (Fintype.card H : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ((Finset.univ.filter fun a : G => f a = y).card : ENNReal) *
          (Fintype.card G : ENNReal)⁻¹
      = ((Finset.univ.filter fun a : G => f a = y).card : ENNReal) *
          ((Fintype.card H : ENNReal) * (Fintype.card H : ENNReal)⁻¹) *
          (Fintype.card G : ENNReal)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hH0 hHtop, mul_one]
    _ = ((Finset.univ.filter fun a : G => f a = y).card : ENNReal) *
          (Fintype.card H : ENNReal) * (Fintype.card G : ENNReal)⁻¹ *
          (Fintype.card H : ENNReal)⁻¹ := by ring
    _ = (Fintype.card H : ENNReal)⁻¹ := by
        rw [hcard, ENNReal.mul_inv_cancel hG0 hGtop, one_mul]

/-- For `1 ≤ r` and `2 ≤ q`, the inverse power `q⁻¹ ^ r` in `ℝ≥0` is at most `1 / 2`. -/
theorem inv_pow_le_half_nnreal {q r : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) :
    (q : ℝ≥0)⁻¹ ^ r ≤ (1 / 2 : ℝ≥0) := by
  have h2_le_pow : (2 : ℝ≥0) ≤ (q : ℝ≥0) ^ r := by
    calc (2 : ℝ≥0) ≤ (q : ℝ≥0) := by exact_mod_cast hq
      _ = (q : ℝ≥0) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℝ≥0) ^ r := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q by omega)) hr
  rw [one_div, inv_pow]
  exact inv_anti₀ (by norm_num) h2_le_pow

/-- For `1 ≤ r` and `2 ≤ q`, `1 / 2 ≤ 1 - q⁻¹ ^ r` in `ℝ≥0`. -/
theorem half_le_one_sub_inv_pow_nnreal {q r : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) :
    (1 / 2 : ℝ≥0) ≤ 1 - (q : ℝ≥0)⁻¹ ^ r := by
  have hle := inv_pow_le_half_nnreal hr hq
  rw [← NNReal.coe_le_coe] at hle ⊢
  have hle1 : (q : ℝ≥0)⁻¹ ^ r ≤ 1 := hle.trans (by norm_num)
  rw [NNReal.coe_sub hle1]
  push_cast at hle ⊢
  linarith

/-- For `1 ≤ r` and `2 ≤ q`, `q⁻¹ ^ r < 1` in `ℝ≥0`. -/
theorem inv_pow_lt_one_nnreal {q r : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) :
    (q : ℝ≥0)⁻¹ ^ r < 1 :=
  (inv_pow_le_half_nnreal hr hq).trans_lt (by norm_num)

/-- A constant nonnegative advantage bounded below by `1 / 2` is not negligible. -/
theorem not_negligible_of_half_le {f : ℕ → ℝ≥0} (h : ∀ κ, (1 / 2 : ℝ≥0) ≤ f κ) :
    ¬ Negligible f := by
  intro hneg
  have ht := Metric.tendsto_atTop.mp (hneg 1) 1 zero_lt_one
  obtain ⟨N, hN⟩ := ht
  have hm := hN (max N 2) (le_max_left _ _)
  simp only [pow_one, NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.coe_mul,
    NNReal.coe_natCast, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _))] at hm
  have hprod : (1 : ℝ) ≤ ((max N 2 : ℕ) : ℝ) * (f (max N 2) : ℝ) := by
    calc (1 : ℝ) = (2 : ℝ) * (1 / 2 : ℝ) := by norm_num
      _ ≤ ((max N 2 : ℕ) : ℝ) * (f (max N 2) : ℝ) :=
        mul_le_mul (by exact_mod_cast le_max_right N 2) (NNReal.coe_le_coe.mpr (h (max N 2)))
          (by norm_num) (Nat.cast_nonneg _)
  exact not_lt_of_ge hprod hm

namespace SyndromeDecoding

open Matrix

/-! ### 1. Parameters, instances, Hamming weight, and 4-tier `simp` / `grind` API -/

/-- Hamming weight of a finite vector over a type with zero, reusing Mathlib's `hammingNorm`. -/
abbrev hammingWeight {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    (v : ι → α) : ℕ :=
  hammingNorm v

/-- The zero vector has Hamming weight `0`. -/
theorem hammingWeight_zero {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α] :
    hammingWeight (0 : ι → α) = 0 :=
  hammingNorm_zero

/-- A vector has Hamming weight `0` iff it is `0`. -/
@[scoped grind =]
theorem hammingWeight_eq_zero {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    {v : ι → α} : hammingWeight v = 0 ↔ v = 0 :=
  hammingNorm_eq_zero

/-- A single-coordinate vector `Pi.single j c` with `c ≠ 0` has Hamming weight `1`. -/
@[simp, scoped grind =]
theorem hammingWeight_single_of_ne_zero {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Zero α] [DecidableEq α] (j : ι) {c : α} (hc : c ≠ 0) :
    hammingWeight (Pi.single j c : ι → α) = 1 := by
  classical
  simp only [hammingWeight, hammingNorm]
  have hfilt : Finset.univ.filter (fun i : ι => (Pi.single j c : ι → α) i ≠ 0) = {j} := by
    ext i
    by_cases hi : i = j
    · subst hi; simp [hc]
    · simp [hi]
  rw [hfilt, Finset.card_singleton]

/-- Hamming weight is bounded by the ambient coordinate cardinality. -/
theorem hammingWeight_le_card {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    (v : ι → α) : hammingWeight v ≤ Fintype.card ι :=
  Finset.card_filter_le _ _

scoped grind_pattern hammingWeight_le_card => hammingWeight v

/-- Hamming weight is additive across `Fin.append`. -/
@[scoped grind =]
theorem hammingWeight_append {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (x : Fin m → α) (y : Fin n → α) :
    hammingWeight (Fin.append x y) = hammingWeight x + hammingWeight y := by
  simp only [hammingWeight, hammingNorm, Finset.card_filter]
  rw [← finSumFinEquiv.sum_comp]
  simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.append_left, Fin.append_right]

/-- A vector has Hamming weight `1` iff it equals `Pi.single j c` for some `j` and `c ≠ 0`. -/
theorem hammingWeight_eq_one_iff {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Zero α] [DecidableEq α] {v : ι → α} :
    hammingWeight v = 1 ↔ ∃ (j : ι) (c : α), c ≠ 0 ∧ v = Pi.single j c := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
    have hj_mem : j ∈ Finset.univ.filter (fun i : ι => v i ≠ 0) := by simp [hj]
    have hvj : v j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
    refine ⟨j, v j, hvj, funext fun i => ?_⟩
    by_cases hi : i = j
    · subst hi; simp
    · simp only [Pi.single_eq_of_ne hi]
      by_contra hvi
      have hi_mem : i ∈ Finset.univ.filter (fun k : ι => v k ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
      rw [hj, Finset.mem_singleton] at hi_mem
      exact hi hi_mem
  · rintro ⟨j, c, hc, rfl⟩
    exact hammingWeight_single_of_ne_zero j hc

/-- Fixed-parameter specification for Syndrome Decoding: `rows` parity checks, block length
`cols`, and target error Hamming weight `weight ≤ cols`. -/
structure SDParams where
  /-- Number of parity-check rows `r`. -/
  rows : ℕ
  /-- Code block length `n`. -/
  cols : ℕ
  /-- Target error Hamming weight `w`. -/
  weight : ℕ
  /-- The target error weight fits within the block length (`w ≤ n`). -/
  weight_le_cols : weight ≤ cols

scoped grind_pattern SDParams.weight_le_cols => self.weight

/-- A concrete Syndrome Decoding instance `(H, s, w)` over a ring `F`: parity-check matrix
`H : Matrix (Fin r) (Fin n) F`, target syndrome `s : Fin r → F`, and weight bound `w`. -/
structure SDInstance (F : Type*) (r n : ℕ) where
  /-- Parity-check matrix `H : Matrix (Fin r) (Fin n) F`. -/
  parityCheck : Matrix (Fin r) (Fin n) F
  /-- Target syndrome `s : Fin r → F`. -/
  syndrome : Fin r → F
  /-- Target Hamming weight bound `w`. -/
  weight : ℕ

/-- Evaluate the syndrome of a candidate error vector `e` under `inst.parityCheck`. -/
@[expose] def SDInstance.evalSyndrome {F : Type*} [CommRing F] {r n : ℕ}
    (inst : SDInstance F r n) (e : Fin n → F) : Fin r → F :=
  Cslib.Code.syndrome inst.parityCheck e

/-- Evaluating an instance's syndrome equals `inst.parityCheck *ᵥ e`. -/
@[simp, scoped grind =]
theorem SDInstance.evalSyndrome_eq {F : Type*} [CommRing F] {r n : ℕ}
    (inst : SDInstance F r n) (e : Fin n → F) :
    inst.evalSyndrome e = inst.parityCheck *ᵥ e :=
  Cslib.Code.syndrome_eq inst.parityCheck e

/-- Evaluating an instance's syndrome at `0` yields `0`. -/
@[scoped grind =]
theorem SDInstance.evalSyndrome_zero {F : Type*} [CommRing F] {r n : ℕ}
    (inst : SDInstance F r n) :
    inst.evalSyndrome 0 = 0 := by
  simp [SDInstance.evalSyndrome_eq]

/-- Bounded-weight syndrome-decoding solution predicate: `hammingWeight e ≤ inst.weight` and
`Cslib.Code.syndrome inst.parityCheck e = inst.syndrome`. -/
@[expose] def SDInstance.IsSolution {F : Type*} [CommRing F] [DecidableEq F] {r n : ℕ}
    (inst : SDInstance F r n) (e : Fin n → F) : Prop :=
  hammingWeight e ≤ inst.weight ∧ Cslib.Code.syndrome inst.parityCheck e = inst.syndrome

/-- Exact-weight syndrome-decoding solution predicate: `hammingWeight e = inst.weight` and
`Cslib.Code.syndrome inst.parityCheck e = inst.syndrome`. -/
@[expose] def SDInstance.IsExactSolution {F : Type*} [CommRing F] [DecidableEq F] {r n : ℕ}
    (inst : SDInstance F r n) (e : Fin n → F) : Prop :=
  hammingWeight e = inst.weight ∧ Cslib.Code.syndrome inst.parityCheck e = inst.syndrome

instance {F : Type*} [CommRing F] [DecidableEq F] {r n : ℕ}
    (inst : SDInstance F r n) (e : Fin n → F) : Decidable (inst.IsSolution e) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance {F : Type*} [CommRing F] [DecidableEq F] {r n : ℕ}
    (inst : SDInstance F r n) (e : Fin n → F) : Decidable (inst.IsExactSolution e) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Every exact-weight SD solution is a bounded-weight SD solution. -/
theorem SDInstance.IsExactSolution.isSolution {F : Type*} [CommRing F] [DecidableEq F] {r n : ℕ}
    {inst : SDInstance F r n} {e : Fin n → F} (h : inst.IsExactSolution e) :
    inst.IsSolution e :=
  ⟨h.1.le, h.2⟩

/-- At weight `0`, `e` solves `inst` iff `e = 0` and `inst.syndrome = 0`. -/
@[simp, scoped grind =]
theorem SDInstance.isSolution_weight_zero_iff {F : Type*} [CommRing F] [DecidableEq F] {r n : ℕ}
    {inst : SDInstance F r n} (hw : inst.weight = 0) (e : Fin n → F) :
    inst.IsSolution e ↔ e = 0 ∧ inst.syndrome = 0 := by
  simp only [IsSolution, hw, Nat.le_zero, hammingWeight_eq_zero, Cslib.Code.syndrome_eq]
  constructor
  · rintro ⟨rfl, hs⟩
    exact ⟨rfl, by simpa using hs.symm⟩
  · rintro ⟨rfl, hs⟩
    exact ⟨rfl, by simp [hs]⟩

/-! ### 2. Exact-weight spheres and canonical SD search & decision games -/

/-- The finite sphere of vectors in `Fin n → F` of exact Hamming weight `w`. -/
@[expose] def weightSphere (F : Type*) [Zero F] [Fintype F] [DecidableEq F] (n w : ℕ) :
    Finset (Fin n → F) :=
  Finset.univ.filter fun e => hammingWeight e = w

/-- Membership in `weightSphere F n w` is exact Hamming weight `w`. -/
@[simp, scoped grind =]
theorem mem_weightSphere {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {n w : ℕ}
    {e : Fin n → F} :
    e ∈ weightSphere F n w ↔ hammingWeight e = w := by
  simp [weightSphere]

/-- Canonical vector of exact Hamming weight `w` when `w ≤ n` over a nontrivial semiring:
`1` on the first `w` coordinates and `0` elsewhere. -/
@[expose] def canonicalWeightVec (F : Type*) [Zero F] [One F] (n w : ℕ) : Fin n → F :=
  fun i => if i.val < w then 1 else 0

/-- `canonicalWeightVec F n w` has exact Hamming weight `w` whenever `w ≤ n` and `Nontrivial F`. -/
theorem hammingWeight_canonicalWeightVec {F : Type*} [Semiring F] [Nontrivial F] [DecidableEq F]
    {n w : ℕ} (hw : w ≤ n) :
    hammingWeight (canonicalWeightVec F n w) = w := by
  simp only [hammingWeight, hammingNorm]
  have hmem : ∀ i : Fin n, canonicalWeightVec F n w i ≠ 0 ↔ i.val < w := fun i => by
    by_cases h : i.val < w <;> simp [canonicalWeightVec, h]
  have hcard : (Finset.univ.filter fun i : Fin n => canonicalWeightVec F n w i ≠ 0).card =
      Fintype.card (Fin w) := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (hmem i).mp (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin w => x.val) h))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hw⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem _).mpr j.isLt⟩, rfl⟩)
  simpa using hcard

/-- The exact-weight sphere `weightSphere F n w` is nonempty whenever `w ≤ n`. -/
theorem weightSphere_nonempty {F : Type*} [Semiring F] [Nontrivial F] [Fintype F] [DecidableEq F]
    {n w : ℕ} (hw : w ≤ n) : (weightSphere F n w).Nonempty :=
  ⟨canonicalWeightVec F n w, mem_weightSphere.mpr (hammingWeight_canonicalWeightVec hw)⟩

instance instNonemptyWeightSphere {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : SDParams) : Nonempty ↥(weightSphere F p.cols p.weight) :=
  (weightSphere_nonempty p.weight_le_cols).coe_sort

/-- A probabilistic Syndrome Decoding search solver. -/
abbrev SDSolver (F : Type) (r n : ℕ) : Type :=
  SDInstance F r n → ProbComp (Fin n → F)

/-- A probabilistic Syndrome Decoding distinguisher. -/
abbrev SDDistinguisher (F : Type) (r n : ℕ) : Type :=
  SDInstance F r n → ProbComp Bool

/-- The Syndrome Decoding search experiment over finite field `F` at parameters `p`:
draw uniform `H` and uniform exact-weight-`w` error `e`, pass `⟨H, H *ᵥ e, w⟩` to `A`, and accept
iff the solver's output `e'` satisfies `inst.IsSolution e'`. -/
@[expose] noncomputable def sdSearchExperiment (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : SDParams) (A : SDSolver F p.rows p.cols) : Experiment := do
  let H ← $ᵗ Matrix (Fin p.rows) (Fin p.cols) F
  let e ← $ᵗ ↥(weightSphere F p.cols p.weight)
  let inst : SDInstance F p.rows p.cols := ⟨H, Cslib.Code.syndrome H e.val, p.weight⟩
  let e' ← A inst
  return decide (inst.IsSolution e')

/-- The Syndrome Decoding search game (`Game := PMF Bool`). -/
@[expose] noncomputable def sdSearchGame (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : SDParams) (A : SDSolver F p.rows p.cols) : Game :=
  ProbComp.eval (sdSearchExperiment F p A)

/-- The real Syndrome Decoding decision experiment: sample `H` uniformly and `s = H *ᵥ e` for a
uniform exact-weight-`w` error `e`. -/
@[expose] noncomputable def sdRealExperiment (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : SDParams) (D : SDDistinguisher F p.rows p.cols) : Experiment := do
  let H ← $ᵗ Matrix (Fin p.rows) (Fin p.cols) F
  let e ← $ᵗ ↥(weightSphere F p.cols p.weight)
  D ⟨H, Cslib.Code.syndrome H e.val, p.weight⟩

/-- The real Syndrome Decoding decision game (`Game := PMF Bool`). -/
@[expose] noncomputable def sdRealGame (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : SDParams) (D : SDDistinguisher F p.rows p.cols) : Game :=
  ProbComp.eval (sdRealExperiment F p D)

/-- The uniform Syndrome Decoding decision experiment: sample `H` and `s` independently and
uniformly. -/
@[expose] noncomputable def sdUniformExperiment (F : Type) [Field F] [Fintype F]
    (p : SDParams) (D : SDDistinguisher F p.rows p.cols) : Experiment := do
  let H ← $ᵗ Matrix (Fin p.rows) (Fin p.cols) F
  let s ← $ᵗ (Fin p.rows → F)
  D ⟨H, s, p.weight⟩

/-- The uniform Syndrome Decoding decision game (`Game := PMF Bool`). -/
@[expose] noncomputable def sdUniformGame (F : Type) [Field F] [Fintype F]
    (p : SDParams) (D : SDDistinguisher F p.rows p.cols) : Game :=
  ProbComp.eval (sdUniformExperiment F p D)

/-! ### 3. Concrete and asymptotic SD hardness predicates -/

/-- Concrete bounded-error Search Syndrome Decoding hardness against adversary class `Admissible`:
novel to this library. Parameterized by an arbitrary finite-field schedule `F`, parameter schedule
`P`, adversary class `Admissible`, and error budget `ε : ℕ → ℝ≥0`. -/
def SDSearchWithin (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → SDParams)
    (Admissible : (∀ κ, SDSolver (F κ) (P κ).rows (P κ).cols) → Prop) (ε : ℕ → ℝ≥0) : Prop :=
  Game.IndistinguishableWithError (fun A κ => sdSearchGame (F κ) (P κ) (A κ))
    (fun _ _ => PMF.pure false) Admissible ε

/-- Asymptotic Search Syndrome Decoding hardness against adversary class `Admissible`:
novel to this library. Parameterized by an arbitrary finite-field schedule `F`, parameter schedule
`P`, and caller-supplied adversary class `Admissible`, asserting negligible `Game.succProbability`
in `sdSearchGame`. Related to classical binary Syndrome Decoding (Berlekamp–McEliece–van Tilborg
1978) when `F κ = ZMod 2` and `Admissible` is a uniform PPT solver class; fails on degenerate
schedules such as `weight = 0` or `weight = 1`. -/
def SDSearchHard (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → SDParams)
    (Admissible : (∀ κ, SDSolver (F κ) (P κ).rows (P κ).cols) → Prop) : Prop :=
  Game.Indistinguishable (fun A κ => sdSearchGame (F κ) (P κ) (A κ))
    (fun _ _ => PMF.pure false) Admissible

/-- Concrete bounded-error Decision Syndrome Decoding hardness against distinguisher class
`Admissible`: novel to this library. -/
def SDDecisionWithin (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → SDParams)
    (Admissible : (∀ κ, SDDistinguisher (F κ) (P κ).rows (P κ).cols) → Prop)
    (ε : ℕ → ℝ≥0) : Prop :=
  Game.IndistinguishableWithError (fun D κ => sdRealGame (F κ) (P κ) (D κ))
    (fun D κ => sdUniformGame (F κ) (P κ) (D κ)) Admissible ε

/-- Asymptotic Decision Syndrome Decoding hardness against distinguisher class `Admissible`:
novel to this library. Parameterized by an arbitrary finite-field schedule `F`, parameter schedule
`P`, and caller-supplied distinguisher class `Admissible`, asserting negligible `Game.advantage`
between `sdRealGame` and `sdUniformGame`. Fails on degenerate schedules such as `weight = 0`. -/
def SDDecisionHard (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → SDParams)
    (Admissible : (∀ κ, SDDistinguisher (F κ) (P κ).rows (P κ).cols) → Prop) : Prop :=
  Game.Indistinguishable (fun D κ => sdRealGame (F κ) (P κ) (D κ))
    (fun D κ => sdUniformGame (F κ) (P κ) (D κ)) Admissible

/-! ### 4. Negative attack witnesses (`w = 0` and `w = 1`) -/

/-- The trivial zero-vector solver returning `0 : Fin n → F`. -/
@[expose] def sdZeroSolver {F : Type} [Zero F] {r n : ℕ} : SDSolver F r n :=
  fun _ => pure 0

/-- The zero-syndrome distinguisher returning `decide (inst.syndrome = 0)`. -/
@[expose] def sdZeroDistinguisher {F : Type} [Zero F] [DecidableEq F] {r n : ℕ} :
    SDDistinguisher F r n :=
  fun inst => pure (decide (inst.syndrome = 0))

/-- **Negative search attack (`w = 0`):** on any weight-`0` SD parameter set, `sdZeroSolver`
succeeds with probability `1`. -/
theorem succProbability_sdSearchGame_zeroSolver_weight_zero (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) (hw : p.weight = 0) :
    Game.succProbability (sdSearchGame F p sdZeroSolver) = 1 := by
  have heval : sdSearchGame F p sdZeroSolver = PMF.pure true := by
    simp only [sdSearchGame, sdSearchExperiment, sdZeroSolver, pmf_norm]
    have hconst : ∀ (H : Matrix (Fin p.rows) (Fin p.cols) F)
        (e : ↥(weightSphere F p.cols p.weight)),
        decide (SDInstance.IsSolution ⟨H, Cslib.Code.syndrome H e.val, p.weight⟩ 0) = true := by
      intro H e
      have he0 : e.val = 0 := hammingWeight_eq_zero.mp (hw ▸ mem_weightSphere.mp e.property)
      simp [SDInstance.IsSolution, hw, he0]
    simp only [hconst, PMF.bind_const]
  simp [heval, Game.succProbability]

/-- Real-valued `Pr[...]` form of `succProbability_sdSearchGame_zeroSolver_weight_zero`. -/
theorem pr_sdSearchExperiment_zeroSolver_weight_zero (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) (hw : p.weight = 0) :
    Pr[sdSearchExperiment F p sdZeroSolver] = 1 := by
  have h := succProbability_sdSearchGame_zeroSolver_weight_zero F p hw
  simpa [sdSearchGame, Game.coe_succProbability] using congrArg NNReal.toReal h

/-- Exact acceptance probability of `sdZeroDistinguisher` in `sdUniformGame`: `|F|^{-r}`. -/
theorem succProbability_sdUniformGame_zeroDistinguisher (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) :
    Game.succProbability (sdUniformGame F p sdZeroDistinguisher) =
      (Fintype.card F : ℝ≥0)⁻¹ ^ p.rows := by
  have hlaw : sdUniformGame F p sdZeroDistinguisher =
      (PMF.uniformOfFintype (Fin p.rows → F)).bind (fun s => PMF.pure (decide (s = 0))) := by
    simp only [sdUniformGame, sdUniformExperiment, sdZeroDistinguisher, pmf_norm,
      ProbComp.eval_uniform]
    exact PMF.bind_const (PMF.uniformOfFintype _)
      ((PMF.uniformOfFintype (Fin p.rows → F)).bind (fun s => PMF.pure (decide (s = 0))))
  rw [hlaw, Game.succProbability, Probability.PMF.bind_pure_decide_eq_apply_true',
    PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin]
  ennreal_to_nnreal
  rw [Nat.cast_pow, inv_pow]

/-- **Negative decision attack (`w = 0`):** on any weight-`0` SD parameter set,
`sdZeroDistinguisher` achieves exact advantage `1 - |F|^{-r}`. -/
theorem advantage_sdZeroDistinguisher_weight_zero (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) (hw : p.weight = 0) :
    Game.advantage (sdRealGame F p sdZeroDistinguisher)
        (sdUniformGame F p sdZeroDistinguisher) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ ^ p.rows := by
  have hreal : sdRealGame F p sdZeroDistinguisher = PMF.pure true := by
    simp only [sdRealGame, sdRealExperiment, sdZeroDistinguisher, pmf_norm]
    have hconst : ∀ (H : Matrix (Fin p.rows) (Fin p.cols) F)
        (e : ↥(weightSphere F p.cols p.weight)),
        decide (Cslib.Code.syndrome H e.val = 0) = true := by
      intro H e
      have he0 : e.val = 0 := hammingWeight_eq_zero.mp (hw ▸ mem_weightSphere.mp e.property)
      simp [he0]
    simp only [hconst, PMF.bind_const]
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq,
    succProbability_sdUniformGame_zeroDistinguisher]

/-- **Quantitative decision attack (`w = 0`):** for `1 ≤ p.rows` and `2 ≤ |F|`,
`sdZeroDistinguisher` achieves advantage at least `1 / 2`. -/
theorem half_le_advantage_sdZeroDistinguisher_weight_zero (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) (hw : p.weight = 0) (hr : 1 ≤ p.rows)
    (hF : 2 ≤ Fintype.card F) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage (sdRealGame F p sdZeroDistinguisher)
        (sdUniformGame F p sdZeroDistinguisher) := by
  rw [advantage_sdZeroDistinguisher_weight_zero F p hw]
  exact half_le_one_sub_inv_pow_nnreal hr hF

/-- Real-valued `Pr[...]` form of `advantage_sdZeroDistinguisher_weight_zero`. -/
theorem pr_sdZeroDistinguisher_weight_zero (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : SDParams) (hw : p.weight = 0) :
    |Pr[sdRealExperiment F p sdZeroDistinguisher] -
        Pr[sdUniformExperiment F p sdZeroDistinguisher]| =
      1 - (Fintype.card F : ℝ)⁻¹ ^ p.rows := by
  have h := congrArg NNReal.toReal (advantage_sdZeroDistinguisher_weight_zero F p hw)
  have hle : (Fintype.card F : ℝ≥0)⁻¹ ^ p.rows ≤ 1 := by
    have h1 : (1 : ℝ≥0) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
    exact pow_le_one₀ zero_le (inv_le_one_of_one_le₀ h1)
  rw [sdRealGame, sdUniformGame, Game.coe_advantage, Game.coe_succProbability,
    Game.coe_succProbability, NNReal.coe_sub hle] at h
  simpa using h

/-- Computable `O(n r)` column-lookup solver for weight-`1` Syndrome Decoding over any field `F`:
if `s = 0`, scan for a zero column `H.col j = 0` and return `Pi.single j 1`; otherwise pick a
nonzero syndrome coordinate `i₀` and scan columns `j` for `c_j = s i₀ * (H i₀ j)⁻¹` matching
`H *ᵥ (Pi.single j c_j) = s`. -/
@[expose] def sdWeightOneFind {F : Type*} [Field F] [DecidableEq F] {r n : ℕ}
    (inst : SDInstance F r n) : Fin n → F :=
  let H := inst.parityCheck
  let s := inst.syndrome
  match (List.finRange r).find? (fun i => decide (s i ≠ 0)) with
  | none =>
      match (List.finRange n).find? (fun j => decide (H.col j = 0)) with
      | some j => Pi.single j 1
      | none => 0
  | some i₀ =>
      match (List.finRange n).find? (fun j =>
        decide (H i₀ j ≠ 0 ∧ Cslib.Code.syndrome H (Pi.single j (s i₀ * (H i₀ j)⁻¹)) = s)) with
      | some j => Pi.single j (s i₀ * (H i₀ j)⁻¹)
      | none => 0

/-- Deterministic column-lookup solver as an `SDSolver`. -/
@[expose] def sdWeightOneSolver {F : Type} [Field F] [DecidableEq F] {r n : ℕ} :
    SDSolver F r n :=
  fun inst => pure (sdWeightOneFind inst)

/-- Algebraic correctness of `sdWeightOneFind`: whenever a weight-`1` witness `e` produces
`inst.syndrome`, `sdWeightOneFind inst` returns an exact weight-`1` solution. -/
theorem sdWeightOneFind_isExactSolution {F : Type*} [Field F] [DecidableEq F] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) F) {e : Fin n → F} (he : hammingWeight e = 1) :
    (SDInstance.mk H (Cslib.Code.syndrome H e) 1).IsExactSolution
      (sdWeightOneFind ⟨H, Cslib.Code.syndrome H e, 1⟩) := by
  obtain ⟨j₀, c₀, hc₀, rfl⟩ := hammingWeight_eq_one_iff.mp he
  set s := Cslib.Code.syndrome H (Pi.single j₀ c₀)
  have hs_entry : ∀ i : Fin r, s i = H i j₀ * c₀ := by
    intro i
    simp [s, Cslib.Code.syndrome_eq, mul_comm]
  dsimp only [sdWeightOneFind]
  cases hfind_s : (List.finRange r).find? (fun i => decide (s i ≠ 0)) with
  | none =>
      have hs0 : s = 0 := funext fun i => by
        have h := List.find?_eq_none.mp hfind_s i (List.mem_finRange i)
        simpa using h
      have hcol0 : H.col j₀ = 0 := funext fun i => by
        have hi : H i j₀ * c₀ = 0 := by simpa [hs0] using (hs_entry i).symm
        exact (mul_eq_zero.mp hi).resolve_right hc₀
      have hex : ∃ j ∈ List.finRange n, decide (H.col j = 0) = true :=
        ⟨j₀, List.mem_finRange j₀, decide_eq_true hcol0⟩
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hj_b := List.find?_some hj
      have hj_prop : H.col j = 0 := of_decide_eq_true hj_b
      rw [hj]
      refine ⟨hammingWeight_single_of_ne_zero j one_ne_zero, ?_⟩
      ext i
      have hcol_i : H i j = 0 := congrFun hj_prop i
      simp [hs0, Cslib.Code.syndrome_eq, Matrix.mulVec, dotProduct, Pi.single_apply, hcol_i]
  | some i₀ =>
      dsimp only
      have hi₀_b := List.find?_some hfind_s
      have hi₀ : s i₀ ≠ 0 := of_decide_eq_true hi₀_b
      have hHij₀ : H i₀ j₀ ≠ 0 := by
        intro h0
        have := hs_entry i₀
        rw [h0, zero_mul] at this
        exact hi₀ this
      have hc₀_eq : s i₀ * (H i₀ j₀)⁻¹ = c₀ := by
        rw [hs_entry i₀, mul_comm (H i₀ j₀) c₀, mul_assoc, mul_inv_cancel₀ hHij₀, mul_one]
      have hex : ∃ j ∈ List.finRange n,
          decide (H i₀ j ≠ 0 ∧ Cslib.Code.syndrome H (Pi.single j (s i₀ * (H i₀ j)⁻¹)) = s) =
            true :=
        ⟨j₀, List.mem_finRange j₀, decide_eq_true ⟨hHij₀, by rw [hc₀_eq]⟩⟩
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hj_b := List.find?_some hj
      obtain ⟨hHij, hsyn⟩ := of_decide_eq_true hj_b
      rw [hj]
      refine ⟨hammingWeight_single_of_ne_zero j (mul_ne_zero hi₀ (inv_ne_zero hHij)), hsyn⟩

/-- **Negative search attack (`w = 1`):** on any weight-`1` SD parameter set, the computable
column-lookup solver `sdWeightOneSolver` achieves `Game.succProbability = 1`. -/
theorem succProbability_sdSearchGame_weightOneSolver (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) (hw : p.weight = 1) :
    Game.succProbability (sdSearchGame F p sdWeightOneSolver) = 1 := by
  have heval : sdSearchGame F p sdWeightOneSolver = PMF.pure true := by
    simp only [sdSearchGame, sdSearchExperiment, sdWeightOneSolver, pmf_norm]
    have hconst : ∀ (H : Matrix (Fin p.rows) (Fin p.cols) F)
        (e : ↥(weightSphere F p.cols p.weight)),
        decide (SDInstance.IsSolution ⟨H, Cslib.Code.syndrome H e.val, p.weight⟩
          (sdWeightOneFind ⟨H, Cslib.Code.syndrome H e.val, p.weight⟩)) = true := by
      intro H e
      have he1 : hammingWeight e.val = 1 := hw ▸ mem_weightSphere.mp e.property
      have hsol := (sdWeightOneFind_isExactSolution H he1).isSolution
      exact decide_eq_true ⟨hsol.1.trans_eq hw.symm, hsol.2⟩
    simp only [hconst, PMF.bind_const]
  simp [heval, Game.succProbability]

/-- Real-valued `Pr[...]` form of `succProbability_sdSearchGame_weightOneSolver`. -/
theorem pr_sdSearchExperiment_weightOneSolver (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) (hw : p.weight = 1) :
    Pr[sdSearchExperiment F p sdWeightOneSolver] = 1 := by
  have h := succProbability_sdSearchGame_weightOneSolver F p hw
  simpa [sdSearchGame, Game.coe_succProbability] using congrArg NNReal.toReal h

/-! ### 5. Non-vacuity witnesses (`succProbability < 1` and `advantage = 0 < 1`) -/

/-- For any fixed nonzero error vector `e : Fin n → F`, evaluating `H ↦ H *ᵥ e` on a uniform
parity-check matrix `H` produces the uniform syndrome distribution on `Fin r → F`. -/
theorem uniform_syndrome_of_ne_zero (F : Type) [Field F] [Fintype F]
    {r n : ℕ} {e : Fin n → F} (he : e ≠ 0) :
    (PMF.uniformOfFintype (Matrix (Fin r) (Fin n) F)).map (fun H => Cslib.Code.syndrome H e) =
      PMF.uniformOfFintype (Fin r → F) := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp he
  let f : Matrix (Fin r) (Fin n) F →+ (Fin r → F) :=
    { toFun := fun H => H *ᵥ e
      map_zero' := Matrix.zero_mulVec e
      map_add' := fun H₁ H₂ => Matrix.add_mulVec H₁ H₂ e }
  have hsurj : Function.Surjective f := fun s =>
    ⟨Matrix.of fun i j => if j = j₀ then s i * (e j₀)⁻¹ else 0, by
      ext i
      simp [f, Matrix.mulVec, dotProduct, mul_assoc, inv_mul_cancel₀ hj₀]⟩
  simpa only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Cslib.Code.syndrome_eq] using
    uniformOfFintype_map_of_surjective_addHom f hsurj

/-- **Non-vacuity of `sdSearchGame`:** for any positive weight `1 ≤ p.weight`, the constant zero
solver `sdZeroSolver` succeeds with exact probability `|F|^{-r}`. -/
theorem succProbability_sdSearchGame_zeroSolver_pos (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) (hw : 1 ≤ p.weight) :
    Game.succProbability (sdSearchGame F p sdZeroSolver) =
      (Fintype.card F : ℝ≥0)⁻¹ ^ p.rows := by
  have hlaw : sdSearchGame F p sdZeroSolver =
      (PMF.uniformOfFintype (Fin p.rows → F)).bind (fun s => PMF.pure (decide (s = 0))) := by
    simp only [sdSearchGame, sdSearchExperiment, sdZeroSolver, pmf_norm, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    have hinner : ∀ e : ↥(weightSphere F p.cols p.weight),
        (PMF.uniformOfFintype (Matrix (Fin p.rows) (Fin p.cols) F)).bind
          (fun H => PMF.pure (decide (SDInstance.IsSolution
            ⟨H, Cslib.Code.syndrome H e.val, p.weight⟩ 0))) =
        (PMF.uniformOfFintype (Fin p.rows → F)).bind (fun s => PMF.pure (decide (s = 0))) := by
      intro e
      have he_ne : e.val ≠ 0 := by
        intro h0
        have hw0 : p.weight = 0 := by simpa [h0] using (mem_weightSphere.mp e.property).symm
        omega
      have hpred : ∀ H : Matrix (Fin p.rows) (Fin p.cols) F,
          decide (SDInstance.IsSolution ⟨H, Cslib.Code.syndrome H e.val, p.weight⟩ 0) =
            decide (Cslib.Code.syndrome H e.val = 0) := by
        intro H
        simp [SDInstance.IsSolution, eq_comm]
      simp_rw [hpred]
      rw [← uniform_syndrome_of_ne_zero F he_ne, PMF.bind_map]
      rfl
    simp only [hinner, PMF.bind_const]
  rw [hlaw, Game.succProbability, Probability.PMF.bind_pure_decide_eq_apply_true',
    PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin]
  ennreal_to_nnreal
  rw [Nat.cast_pow, inv_pow]

/-- **Non-vacuity bound (`< 1`):** on any non-degenerate SD parameter set (`1 ≤ p.rows`,
`1 ≤ p.weight`, `2 ≤ |F|`), `sdZeroSolver` has `Game.succProbability < 1`. -/
theorem succProbability_sdSearchGame_zeroSolver_lt_one (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) (hr : 1 ≤ p.rows) (hw : 1 ≤ p.weight)
    (hF : 2 ≤ Fintype.card F) :
    Game.succProbability (sdSearchGame F p sdZeroSolver) < 1 := by
  rw [succProbability_sdSearchGame_zeroSolver_pos F p hw]
  exact inv_pow_lt_one_nnreal hr hF

/-- Constant-`false` dummy distinguisher for Syndrome Decoding. -/
@[expose] def sdDummyDistinguisher {F : Type} {r n : ℕ} : SDDistinguisher F r n :=
  fun _ => pure false

/-- **Decision non-vacuity (`= 0 < 1`):** `sdDummyDistinguisher` achieves advantage `0`. -/
theorem advantage_sdDummyDistinguisher (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : SDParams) :
    Game.advantage (sdRealGame F p sdDummyDistinguisher)
      (sdUniformGame F p sdDummyDistinguisher) = 0 := by
  have h1 : sdRealGame F p sdDummyDistinguisher = PMF.pure false := by
    simp only [sdRealGame, sdRealExperiment, sdDummyDistinguisher, pmf_norm, ProbComp.eval_uniform]
    rw [PMF.bind_const, PMF.bind_const]
  have h2 : sdUniformGame F p sdDummyDistinguisher = PMF.pure false := by
    simp only [sdUniformGame, sdUniformExperiment, sdDummyDistinguisher, pmf_norm,
      ProbComp.eval_uniform]
    rw [PMF.bind_const, PMF.bind_const]
  rw [h1, h2, Game.advantage_self]

/-! ### 6. Asymptotic refutations on broken parameter schedules -/

/-- `SDSearchHard` fails on any parameter schedule with `weight = 0` whenever `sdZeroSolver` is
admissible. -/
theorem not_sdSearchHard_weight_zero (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → SDParams) (hw : ∀ κ, (P κ).weight = 0)
    (Admissible : (∀ κ, SDSolver (F κ) (P κ).rows (P κ).cols) → Prop)
    (hadm : Admissible (fun _ => sdZeroSolver)) :
    ¬ SDSearchHard F P Admissible := by
  intro hhard
  have hneg := (Game.indistinguishable_pure_false_iff _ _).mp hhard (fun _ => sdZeroSolver) hadm
  refine not_negligible_of_half_le (fun κ => ?_) hneg
  rw [succProbability_sdSearchGame_zeroSolver_weight_zero (F κ) (P κ) (hw κ)]
  norm_num

/-- `SDDecisionHard` fails on any parameter schedule with `weight = 0`, `1 ≤ rows`, and
`2 ≤ |F κ|` whenever `sdZeroDistinguisher` is admissible. -/
theorem not_sdDecisionHard_weight_zero (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → SDParams) (hw : ∀ κ, (P κ).weight = 0)
    (hr : ∀ κ, 1 ≤ (P κ).rows) (hF : ∀ κ, 2 ≤ Fintype.card (F κ))
    (Admissible : (∀ κ, SDDistinguisher (F κ) (P κ).rows (P κ).cols) → Prop)
    (hadm : Admissible (fun _ => sdZeroDistinguisher)) :
    ¬ SDDecisionHard F P Admissible := by
  intro hhard
  have hneg := hhard (fun _ => sdZeroDistinguisher) hadm
  exact not_negligible_of_half_le
    (fun κ => half_le_advantage_sdZeroDistinguisher_weight_zero (F κ) (P κ)
      (hw κ) (hr κ) (hF κ)) hneg

/-- `SDSearchHard` fails on any parameter schedule with `weight = 1` whenever `sdWeightOneSolver`
is admissible. -/
theorem not_sdSearchHard_weight_one (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → SDParams) (hw : ∀ κ, (P κ).weight = 1)
    (Admissible : (∀ κ, SDSolver (F κ) (P κ).rows (P κ).cols) → Prop)
    (hadm : Admissible (fun _ => sdWeightOneSolver)) :
    ¬ SDSearchHard F P Admissible := by
  intro hhard
  have hneg := (Game.indistinguishable_pure_false_iff _ _).mp hhard
    (fun _ => sdWeightOneSolver) hadm
  refine not_negligible_of_half_le (fun κ => ?_) hneg
  rw [succProbability_sdSearchGame_weightOneSolver (F κ) (P κ) (hw κ)]
  norm_num

/-- Concrete binary (`ZMod 2`) non-vacuity witness at `r = 1, n = 2, w = 1`: `sdZeroSolver`
has `Game.succProbability = 1 / 2 < 1` while `sdWeightOneSolver` achieves `1`. -/
private example :
    let p : SDParams := ⟨1, 2, 1, by omega⟩
    Game.succProbability (sdSearchGame (ZMod 2) p sdZeroSolver) < 1 ∧
      Game.succProbability (sdSearchGame (ZMod 2) p sdWeightOneSolver) = 1 ∧
      Game.advantage (sdRealGame (ZMod 2) p sdDummyDistinguisher)
        (sdUniformGame (ZMod 2) p sdDummyDistinguisher) < 1 := by
  dsimp only
  refine ⟨succProbability_sdSearchGame_zeroSolver_lt_one (ZMod 2) ⟨1, 2, 1, by omega⟩
      le_rfl le_rfl (by simp),
    succProbability_sdSearchGame_weightOneSolver (ZMod 2) ⟨1, 2, 1, by omega⟩ rfl, ?_⟩
  rw [advantage_sdDummyDistinguisher]
  norm_num

end SyndromeDecoding

end Cslib.Crypto.PostQuantum
