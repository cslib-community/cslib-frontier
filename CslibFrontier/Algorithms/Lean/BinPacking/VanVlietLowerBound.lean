/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.BinPacking.Basic
public import CslibFrontier.Algorithms.Lean.BinPacking.Online
public import CslibFrontier.Algorithms.Lean.BinPacking.OnlineLowerBound
public import CslibFrontier.DataStructure.Online.Basic
public import CslibFrontier.DataStructure.Online.Randomized
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Interval
import CslibFrontier.Algorithms.Lean.BinPacking.FirstFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Brown–Liang and van Vliet Lower Bounds for Online Bin Packing

Formalizes van Vliet's (1992) prefix-stopping Sylvester-sequence LP-dual lower bound for online
bin packing (`> 1.5401` at `k = 5`, and `> 1.5401474` at `k = 6`, subsuming Brown–Liang `> 1.536`
at `k = 4`; this is van Vliet's Sylvester prefix-stopping bound rather than the later
Balogh–Békési–Galambos 2012 construction). Covers deterministic online packers
(`Cslib.Algorithms.Lean.BinPacking.OnlinePacker`), arbitrary large integer capacities
(`C ≥ k * sylvesterPred k`), the canonical `Cslib.DataStructure.Online.Problem` instance
`binPackingProblem C` with a computable bidirectional fidelity bridge
`OnlinePacker C ↔ DetStrategy (binPackingProblem C)`, a sharp 2-phase `(1, C - 1)` lower bound
for every capacity `C ≥ 3`, and the Yao-minimax lift to randomized strategies against an oblivious
adversary (`Cslib.DataStructure.Online.RandStrategy`).

## Main definitions

- `sylvester`, `sylvesterPred`, `sylvesterCap`, `sylvesterSize`, `sylvesterCapSize`:
  Sylvester sequence `2, 3, 7, 43, 1807, 3263443, ...`, exact minimal capacities, and item sizes.
- `sylvesterIdxWeight`, `sylvesterWeight`, `sylvesterPhaseMult`, `sylvesterNum`, `sylvesterDen`:
  algebraic LP-dual item weights, phase multipliers, and exact rational bound constants.
- `sylvesterPhase`, `sylvesterPrefix`, `sylvesterSuffix`, `sylvesterOptBin`, `sylvesterOptCount`,
  `sylvesterOptPacking`, `sylvesterHasGe`: smallest-first Sylvester streams and optimal packings.
- `binPackingProblem`: canonical `Cslib.DataStructure.Online.Problem` charging `1` per opened bin.
- `OnlinePacker.toDetStrategy`, `findInsertedBin`, `DetStrategy.toOnlinePacker`:
  computable bidirectional equivalence between `OnlinePacker C` and
  `Cslib.DataStructure.Online.DetStrategy (binPackingProblem C)`.

## Main results

- `OnlinePacker.exists_optimal_sylvester_lower_bound` and
  `OnlinePacker.exists_ratio_violation_of_lt_sylvester`: parametric `k`-phase Sylvester lower
  bounds at minimal capacity `sylvesterCap k`.
- `OnlinePacker.exists_optimal_sylvester_of_ge_cap` and
  `OnlinePacker.exists_ratio_violation_sylvester_of_ge_cap`: arbitrary large capacity
  generalization for all `C ≥ k * sylvesterPred k`.
- `OnlinePacker.yao_lower_bound_from_sylvester` (`k = 3`, `3/2`),
  `OnlinePacker.brown_liang_lower_bound` (`k = 4`, `217/141 > 1.536`),
  `OnlinePacker.van_vliet_lower_bound` (`k = 5`, `56029/36379 > 1.5401`),
  `OnlinePacker.van_vliet_six_phase_lower_bound` (`k = 6`, `386569703/250995257 > 1.5401474`),
  and arbitrary-capacity Brown–Liang (`∀ C ≥ 7224`) and van Vliet (`∀ C ≥ 16317210`) corollaries.
- `OnlinePacker.toDetStrategy_cost`, `DetStrategy.toOnlinePacker_run_length`,
  `exists_validSchedule_of_isPacking`, `firstFitPacker_toDetStrategy_isCompetitive_two`,
  `DetStrategy` lower-bound corollaries, and sharp `DetStrategy.not_isCompetitive_one_of_ge_three`
  (`∀ C ≥ 3, ∀ b, ¬ S.IsCompetitive 1 b`).
- `RandStrategy.not_isCompetitive_of_lt_twoPhase`,
  `RandStrategy.not_isCompetitive_one_of_ge_three`,
  `RandStrategy.not_isCompetitive_of_lt_sylvester`,
  `RandStrategy.not_isCompetitive_sylvester_of_ge_cap`, `RandStrategy.not_isCompetitive_gt_1536`,
  `RandStrategy.not_isCompetitive_gt_15401`, `RandStrategy.not_isCompetitive_gt_15401474`, and
  `RandStrategy.not_isCompetitive_gt_15401_of_ge`: randomized Yao-minimax lower bounds against an
  oblivious adversary.

## References

- Donna J. Brown (1979), A Lower Bound for On-Line One-Dimensional Bin Packing Algorithms,
  Technical Report R-864, Coordinated Science Laboratory, University of Illinois.
- Frank M. Liang (1980), A Lower Bound for On-Line Bin Packing,
  Information Processing Letters 10(2):76–79.
- André van Vliet (1992), An Improved Lower Bound for On-Line Bin Packing Algorithms,
  Information Processing Letters 43(5):277–284.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinPacking

public section

open Cslib.DataStructure.Online

/-! ### 1. Sylvester Sequence Arithmetic -/

/-- The Sylvester sequence `t₀ = 2`, `t_{i+1} = (tᵢ - 1) * tᵢ + 1`:
`2, 3, 7, 43, 1807, 3263443, ...`. -/
@[expose] def sylvester : ℕ → ℕ
  | 0 => 2
  | i + 1 => (sylvester i - 1) * sylvester i + 1

/-- Predecessor of the `i`-th Sylvester number (`tᵢ - 1`): `1, 2, 6, 42, 1806, 3263442, ...`. -/
@[expose] def sylvesterPred (i : ℕ) : ℕ :=
  sylvester i - 1

/-- Minimal integer bin capacity for the `k`-phase Sylvester adversary (`sylvesterPred k - 1`):
`5` (`k = 2`), `41` (`k = 3`), `1805` (`k = 4`), `3263441` (`k = 5`),
`10650056950805` (`k = 6`). -/
@[expose] def sylvesterCap (k : ℕ) : ℕ :=
  sylvesterPred k - 1

/-- Exact-division item size for phase index `i < k` at minimal capacity `sylvesterCap k`. -/
@[expose] def sylvesterSize (k i : ℕ) : ℕ :=
  sylvesterPred k / sylvester i

/-- Arbitrary-capacity item size `C / sylvester i + 1` for phase index `i`. -/
@[expose] def sylvesterCapSize (C i : ℕ) : ℕ :=
  C / sylvester i + 1

/-- Every Sylvester number is at least `2`. -/
theorem two_le_sylvester (i : ℕ) : 2 ≤ sylvester i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h1 : 1 ≤ sylvester i - 1 := by omega
    have h2 : 2 ≤ (sylvester i - 1) * sylvester i := by nlinarith
    simp only [sylvester]
    omega

/-- `sylvesterPred i` is strictly positive for every `i`. -/
theorem sylvesterPred_pos (i : ℕ) : 0 < sylvesterPred i := by
  have h := two_le_sylvester i
  unfold sylvesterPred
  omega

/-- `sylvesterPred i + 1 = sylvester i`. -/
theorem sylvesterPred_add_one (i : ℕ) : sylvesterPred i + 1 = sylvester i := by
  have h := two_le_sylvester i
  unfold sylvesterPred
  omega

/-- Recurrence `sylvesterPred (i + 1) = sylvesterPred i * sylvester i`. -/
theorem sylvesterPred_succ (i : ℕ) :
    sylvesterPred (i + 1) = sylvesterPred i * sylvester i := by
  simp [sylvesterPred, sylvester]

/-- `sylvester` is strictly increasing. -/
theorem sylvester_strictMono : StrictMono sylvester := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have h := two_le_sylvester i
  simp only [sylvester]
  have h1 : 1 ≤ sylvester i - 1 := by omega
  have h2 : 1 * sylvester i ≤ (sylvester i - 1) * sylvester i :=
    Nat.mul_le_mul_right (sylvester i) h1
  omega

/-- `sylvesterPred i` divides `sylvesterPred j` whenever `i ≤ j`. -/
theorem sylvesterPred_dvd_sylvesterPred {i j : ℕ} (hij : i ≤ j) :
    sylvesterPred i ∣ sylvesterPred j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ m _ ih =>
    rw [sylvesterPred_succ]
    exact dvd_mul_of_dvd_left ih _

/-- `sylvester i` divides `sylvesterPred k` whenever `i < k`. -/
theorem sylvester_dvd_sylvesterPred {i k : ℕ} (hik : i < k) :
    sylvester i ∣ sylvesterPred k := by
  have h1 : sylvester i ∣ sylvesterPred (i + 1) := by
    rw [sylvesterPred_succ]
    exact dvd_mul_left _ _
  exact dvd_trans h1 (sylvesterPred_dvd_sylvesterPred hik)

/-- Exact product identity `sylvester i * sylvesterSize k i = sylvesterPred k` for `i < k`. -/
theorem sylvester_mul_sylvesterSize {k i : ℕ} (hik : i < k) :
    sylvester i * sylvesterSize k i = sylvesterPred k :=
  Nat.mul_div_cancel' (sylvester_dvd_sylvesterPred hik)

/-- Every phase item size `sylvesterSize k i` (`i < k`) is positive. -/
theorem sylvesterSize_pos {k i : ℕ} (hik : i < k) : 0 < sylvesterSize k i := by
  by_contra h
  have h0 : sylvesterSize k i = 0 := by omega
  have hmul := sylvester_mul_sylvesterSize hik
  rw [h0, mul_zero] at hmul
  exact absurd hmul.symm (Nat.ne_of_gt (sylvesterPred_pos k))

/-- `sylvesterCap k + 1 = sylvesterPred k` for `k ≥ 1`. -/
theorem sylvesterCap_add_one {k : ℕ} (hk : 1 ≤ k) :
    sylvesterCap k + 1 = sylvesterPred k := by
  have hdvd : sylvesterPred 1 ∣ sylvesterPred k := sylvesterPred_dvd_sylvesterPred hk
  have h2 : 2 ≤ sylvesterPred k := by
    have hle := Nat.le_of_dvd (sylvesterPred_pos k) hdvd
    have h1 : sylvesterPred 1 = 2 := by decide
    omega
  unfold sylvesterCap
  omega

/-- Every minimal-capacity item size fits in a bin of capacity `sylvesterCap k` (`k ≥ 1`). -/
theorem sylvesterSize_le_cap {k i : ℕ} (hk : 1 ≤ k) (hik : i < k) :
    sylvesterSize k i ≤ sylvesterCap k := by
  have h2 : 2 ≤ sylvester i := two_le_sylvester i
  have hpos : 0 < sylvesterSize k i := sylvesterSize_pos hik
  have hmul : sylvester i * sylvesterSize k i = sylvesterPred k :=
    sylvester_mul_sylvesterSize hik
  have hcap : sylvesterCap k + 1 = sylvesterPred k := sylvesterCap_add_one hk
  nlinarith

/-- Minimal-capacity item sizes `sylvesterSize k i` strictly decrease with `i < k`. -/
theorem sylvesterSize_strictAnti {k i j : ℕ} (hij : i < j) (hjk : j < k) :
    sylvesterSize k j < sylvesterSize k i := by
  by_contra hle
  have h1 : sylvesterSize k i ≤ sylvesterSize k j := by omega
  have hs : sylvester i < sylvester j := sylvester_strictMono hij
  have hpos : 0 < sylvesterSize k j := sylvesterSize_pos hjk
  have hi := sylvester_mul_sylvesterSize (lt_trans hij hjk)
  have hj := sylvester_mul_sylvesterSize hjk
  nlinarith

/-- Adjacent size ratio inequality: `sylvesterSize k (i + 1) * sylvesterPred i ≤ sylvesterSize k i`.
-/
theorem sylvesterSize_step_le {k i : ℕ} (hi : i + 1 < k) :
    sylvesterSize k (i + 1) * sylvesterPred i ≤ sylvesterSize k i := by
  have hpos : 0 < sylvester i * sylvester (i + 1) :=
    Nat.mul_pos (by linarith [two_le_sylvester i]) (by linarith [two_le_sylvester (i + 1)])
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  have h1 := sylvester_mul_sylvesterSize (lt_trans (Nat.lt_succ_self i) hi)
  have h2 := sylvester_mul_sylvesterSize hi
  have h3 : sylvesterPred (i + 1) = sylvesterPred i * sylvester i := sylvesterPred_succ i
  have h4 : sylvesterPred (i + 1) ≤ sylvester (i + 1) := by
    linarith [sylvesterPred_add_one (i + 1)]
  calc
    sylvester i * sylvester (i + 1) * (sylvesterSize k (i + 1) * sylvesterPred i)
        = (sylvester (i + 1) * sylvesterSize k (i + 1)) * (sylvesterPred i * sylvester i) := by
          ring
    _ = sylvesterPred k * sylvesterPred (i + 1) := by rw [h2, h3]
    _ ≤ sylvesterPred k * sylvester (i + 1) := Nat.mul_le_mul_left _ h4
    _ = (sylvester i * sylvesterSize k i) * sylvester (i + 1) := by rw [h1]
    _ = sylvester i * sylvester (i + 1) * sylvesterSize k i := by ring

/-- Telescoping Sylvester sum: `(∑ i ∈ Ico p k, sylvesterSize k i) + 1 = m_k / m_p`. -/
theorem sum_sylvesterSize_Ico {k p : ℕ} (hp : p ≤ k) :
    (∑ i ∈ Finset.Ico p k, sylvesterSize k i) + 1 = sylvesterPred k / sylvesterPred p := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hp
  induction d generalizing p with
  | zero =>
    have hpk : p = k := by omega
    subst hpk
    simp [Nat.div_self (sylvesterPred_pos p)]
  | succ d ih =>
    have hlt : p < k := by omega
    have hle : p + 1 ≤ k := by omega
    have hsum : ∑ i ∈ Finset.Ico p k, sylvesterSize k i =
        sylvesterSize k p + ∑ i ∈ Finset.Ico (p + 1) k, sylvesterSize k i :=
      Finset.sum_eq_sum_Ico_succ_bot hlt _
    have hih := ih hle (by omega)
    rw [hsum, add_assoc, hih]
    have hpos : 0 < sylvesterPred (p + 1) := sylvesterPred_pos (p + 1)
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    have hdvd1 : sylvesterPred (p + 1) ∣ sylvesterPred k := sylvesterPred_dvd_sylvesterPred hle
    have hdvd0 : sylvesterPred p ∣ sylvesterPred k := sylvesterPred_dvd_sylvesterPred hp
    have hmul : sylvester p * sylvesterSize k p = sylvesterPred k :=
      sylvester_mul_sylvesterSize hlt
    have hsucc : sylvesterPred (p + 1) = sylvesterPred p * sylvester p := sylvesterPred_succ p
    have hadd : sylvesterPred p + 1 = sylvester p := sylvesterPred_add_one p
    calc
      sylvesterPred (p + 1) * (sylvesterSize k p + sylvesterPred k / sylvesterPred (p + 1))
          = sylvesterPred (p + 1) * sylvesterSize k p +
              sylvesterPred (p + 1) * (sylvesterPred k / sylvesterPred (p + 1)) := by ring
      _ = sylvesterPred p * (sylvester p * sylvesterSize k p) + sylvesterPred k := by
            rw [Nat.mul_div_cancel' hdvd1, hsucc]
            ring
      _ = sylvesterPred p * sylvesterPred k + sylvesterPred k := by rw [hmul]
      _ = (sylvesterPred p + 1) * sylvesterPred k := by ring
      _ = sylvester p * (sylvesterPred p * (sylvesterPred k / sylvesterPred p)) := by
            rw [hadd, Nat.mul_div_cancel' hdvd0]
      _ = sylvesterPred (p + 1) * (sylvesterPred k / sylvesterPred p) := by
            rw [hsucc]
            ring

/-- Packing feasibility for the optimal phase-`p` bin at minimal capacity `sylvesterCap k`. -/
theorem sylvesterPred_mul_sum_sylvesterSize_le {k p : ℕ} (hp : p < k) :
    sylvesterPred p * (∑ i ∈ Finset.Ico p k, sylvesterSize k i) ≤ sylvesterCap k := by
  have hk : 1 ≤ k := by omega
  have hsum := sum_sylvesterSize_Ico (Nat.le_of_lt hp)
  have hdvd : sylvesterPred p ∣ sylvesterPred k :=
    sylvesterPred_dvd_sylvesterPred (Nat.le_of_lt hp)
  have hmul : sylvesterPred p * (∑ i ∈ Finset.Ico p k, sylvesterSize k i) + sylvesterPred p =
      sylvesterPred k := by
    calc
      sylvesterPred p * (∑ i ∈ Finset.Ico p k, sylvesterSize k i) + sylvesterPred p
          = sylvesterPred p * ((∑ i ∈ Finset.Ico p k, sylvesterSize k i) + 1) := by ring
      _ = sylvesterPred p * (sylvesterPred k / sylvesterPred p) := by rw [hsum]
      _ = sylvesterPred k := Nat.mul_div_cancel' hdvd
  have hcap := sylvesterCap_add_one hk
  have hpos := sylvesterPred_pos p
  omega

/-- Overflow property for arbitrary-capacity items: `sylvester i` copies exceed `C`. -/
theorem lt_sylvester_mul_sylvesterCapSize (C i : ℕ) :
    C < sylvester i * sylvesterCapSize C i := by
  unfold sylvesterCapSize
  exact Nat.lt_mul_div_succ C (by linarith [two_le_sylvester i])

/-- At minimal capacity `C = sylvesterCap k`, `sylvesterCapSize` coincides with `sylvesterSize`. -/
theorem sylvesterCapSize_sylvesterCap {k i : ℕ} (hk : 1 ≤ k) (hik : i < k) :
    sylvesterCapSize (sylvesterCap k) i = sylvesterSize k i := by
  have hti : 2 ≤ sylvester i := two_le_sylvester i
  have hmul : sylvester i * sylvesterSize k i = sylvesterPred k :=
    sylvester_mul_sylvesterSize hik
  have hcap : sylvesterCap k + 1 = sylvesterPred k := sylvesterCap_add_one hk
  have hpos : 0 < sylvesterSize k i := sylvesterSize_pos hik
  have hdiv : sylvesterCap k / sylvester i = sylvesterSize k i - 1 := by
    apply Nat.div_eq_of_lt_le
    · have h1 : sylvesterSize k i = (sylvesterSize k i - 1) + 1 := by omega
      have h2 : sylvester i * (sylvesterSize k i - 1) + sylvester i = sylvesterPred k := by
        calc
          sylvester i * (sylvesterSize k i - 1) + sylvester i
              = sylvester i * ((sylvesterSize k i - 1) + 1) := by ring
          _ = sylvester i * sylvesterSize k i := by rw [← h1]
          _ = sylvesterPred k := hmul
      rw [Nat.mul_comm]
      omega
    · have h1 : (sylvesterSize k i - 1) + 1 = sylvesterSize k i := by omega
      rw [h1, Nat.mul_comm]
      omega
  unfold sylvesterCapSize
  omega

/-- Adjacent ratio inequality for arbitrary-capacity items when `sylvesterPred k ≤ C`. -/
theorem sylvesterCapSize_step_le {k C i : ℕ} (hC : sylvesterPred k ≤ C) (hi : i + 1 < k) :
    sylvesterCapSize C (i + 1) * sylvesterPred i ≤ sylvesterCapSize C i := by
  have hti : 0 < sylvester i := by linarith [two_le_sylvester i]
  have hti1 : 0 < sylvester (i + 1) := by linarith [two_le_sylvester (i + 1)]
  have hmi : 1 ≤ sylvesterPred i := sylvesterPred_pos i
  have hm2 : sylvesterPred (i + 2) ≤ C :=
    le_trans (Nat.le_of_dvd (sylvesterPred_pos k) (sylvesterPred_dvd_sylvesterPred hi)) hC
  have hsucc2 : sylvesterPred (i + 2) = sylvesterPred (i + 1) * sylvester (i + 1) :=
    sylvesterPred_succ (i + 1)
  have hq_ge : sylvesterPred (i + 1) ≤ C / sylvester (i + 1) :=
    (Nat.le_div_iff_mul_le hti1).mpr (by rw [← hsucc2]; exact hm2)
  have hsucc1 : sylvesterPred (i + 1) = sylvesterPred i * sylvester i := sylvesterPred_succ i
  have hq_mul : (C / sylvester (i + 1)) * sylvester (i + 1) ≤ C :=
    Nat.div_mul_le_self C (sylvester (i + 1))
  have ht_rec : sylvester (i + 1) = sylvesterPred i * sylvester i + 1 := by
    simp [sylvester, sylvesterPred]
  have hrem_le : (sylvesterPred i - 1) * sylvester i ≤ C / sylvester (i + 1) := by
    have hsub : sylvesterPred i - 1 ≤ sylvesterPred i := Nat.sub_le _ _
    exact le_trans (Nat.mul_le_mul_right _ hsub) (by rw [← hsucc1]; exact hq_ge)
  have hprod_le :
      ((C / sylvester (i + 1)) * sylvesterPred i + (sylvesterPred i - 1)) * sylvester i ≤ C := by
    calc
      ((C / sylvester (i + 1)) * sylvesterPred i + (sylvesterPred i - 1)) * sylvester i
          = (C / sylvester (i + 1)) * (sylvesterPred i * sylvester i) +
              (sylvesterPred i - 1) * sylvester i := by ring
      _ ≤ (C / sylvester (i + 1)) * (sylvesterPred i * sylvester i) +
            C / sylvester (i + 1) := Nat.add_le_add_left hrem_le _
      _ = (C / sylvester (i + 1)) * (sylvesterPred i * sylvester i + 1) := by ring
      _ = (C / sylvester (i + 1)) * sylvester (i + 1) := by rw [ht_rec]
      _ ≤ C := hq_mul
  have hdiv_le :
      (C / sylvester (i + 1)) * sylvesterPred i + (sylvesterPred i - 1) ≤ C / sylvester i :=
    (Nat.le_div_iff_mul_le hti).mpr hprod_le
  unfold sylvesterCapSize
  have hexp : (C / sylvester (i + 1) + 1) * sylvesterPred i =
      (C / sylvester (i + 1)) * sylvesterPred i + sylvesterPred i := by ring
  omega

/-- Arbitrary-capacity item sizes `sylvesterCapSize C i` strictly decrease for `i < k`
when `sylvesterPred k ≤ C`. -/
theorem sylvesterCapSize_strictAnti {k C i j : ℕ} (hC : sylvesterPred k ≤ C)
    (hij : i < j) (hjk : j < k) :
    sylvesterCapSize C j < sylvesterCapSize C i := by
  have hstep_lt : ∀ m, m + 1 < k → sylvesterCapSize C (m + 1) < sylvesterCapSize C m := by
    intro m hm
    have hti : 0 < sylvester m := by linarith [two_le_sylvester m]
    have hti1 : 0 < sylvester (m + 1) := by linarith [two_le_sylvester (m + 1)]
    have hm1 : 1 ≤ sylvesterPred m := sylvesterPred_pos m
    have hm2 : sylvesterPred (m + 2) ≤ C :=
      le_trans (Nat.le_of_dvd (sylvesterPred_pos k) (sylvesterPred_dvd_sylvesterPred hm)) hC
    have hsucc2 : sylvesterPred (m + 2) = sylvesterPred (m + 1) * sylvester (m + 1) :=
      sylvesterPred_succ (m + 1)
    have hsucc1 : sylvesterPred (m + 1) = sylvesterPred m * sylvester m := sylvesterPred_succ m
    have hq_ge : sylvester m ≤ C / sylvester (m + 1) := by
      have hle : sylvester m ≤ sylvesterPred (m + 1) := by
        rw [hsucc1]
        exact Nat.le_mul_of_pos_left _ hm1
      exact le_trans hle ((Nat.le_div_iff_mul_le hti1).mpr (by rw [← hsucc2]; exact hm2))
    have ht_ge : sylvester m + 1 ≤ sylvester (m + 1) := by
      have ht_rec : sylvester (m + 1) = sylvesterPred m * sylvester m + 1 := by
        simp [sylvester, sylvesterPred]
      have hmul : sylvester m ≤ sylvesterPred m * sylvester m := Nat.le_mul_of_pos_left _ hm1
      omega
    have hq_mul : (C / sylvester (m + 1)) * sylvester (m + 1) ≤ C :=
      Nat.div_mul_le_self C (sylvester (m + 1))
    have hprod_le : (C / sylvester (m + 1) + 1) * sylvester m ≤ C := by
      calc
        (C / sylvester (m + 1) + 1) * sylvester m
            = (C / sylvester (m + 1)) * sylvester m + sylvester m := by ring
        _ ≤ (C / sylvester (m + 1)) * sylvester m + C / sylvester (m + 1) :=
              Nat.add_le_add_left hq_ge _
        _ = (C / sylvester (m + 1)) * (sylvester m + 1) := by ring
        _ ≤ (C / sylvester (m + 1)) * sylvester (m + 1) := Nat.mul_le_mul_left _ ht_ge
        _ ≤ C := hq_mul
    have hdiv_le : C / sylvester (m + 1) + 1 ≤ C / sylvester m :=
      (Nat.le_div_iff_mul_le hti).mpr hprod_le
    unfold sylvesterCapSize
    omega
  induction j, hij using Nat.le_induction with
  | base => exact hstep_lt i hjk
  | succ m _ ih =>
    exact lt_trans (hstep_lt m hjk) (ih (by omega))

/-- Optimal phase-`p` bin feasibility for arbitrary capacities `C ≥ k * sylvesterPred k`. -/
theorem sylvesterPred_mul_sum_sylvesterCapSize_le {k C p : ℕ}
    (hC : k * sylvesterPred k ≤ C) (hp : p < k) :
    sylvesterPred p * (∑ i ∈ Finset.Ico p k, sylvesterCapSize C i) ≤ C := by
  have hmk_pos : 0 < sylvesterPred k := sylvesterPred_pos k
  refine Nat.le_of_mul_le_mul_left ?_ hmk_pos
  have hsum_split :
      ∑ i ∈ Finset.Ico p k, sylvesterCapSize C i =
        (∑ i ∈ Finset.Ico p k, C / sylvester i) + (k - p) := by
    unfold sylvesterCapSize
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  have hterm_le :
      sylvesterPred k * (∑ i ∈ Finset.Ico p k, C / sylvester i) ≤
        (∑ i ∈ Finset.Ico p k, sylvesterSize k i) * C := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [Finset.mem_Ico] at hi
    have hprod := sylvester_mul_sylvesterSize hi.2
    have hdiv : sylvester i * (C / sylvester i) ≤ C := Nat.mul_div_le C (sylvester i)
    calc
      sylvesterPred k * (C / sylvester i)
          = (sylvester i * sylvesterSize k i) * (C / sylvester i) := by rw [hprod]
      _ = sylvesterSize k i * (sylvester i * (C / sylvester i)) := by ring
      _ ≤ sylvesterSize k i * C := Nat.mul_le_mul_left _ hdiv
  have hdvd : sylvesterPred p ∣ sylvesterPred k :=
    sylvesterPred_dvd_sylvesterPred (Nat.le_of_lt hp)
  have htele :
      sylvesterPred p * (∑ i ∈ Finset.Ico p k, sylvesterSize k i) + sylvesterPred p =
        sylvesterPred k := by
    have hsum := sum_sylvesterSize_Ico (Nat.le_of_lt hp)
    calc
      sylvesterPred p * (∑ i ∈ Finset.Ico p k, sylvesterSize k i) + sylvesterPred p
          = sylvesterPred p * ((∑ i ∈ Finset.Ico p k, sylvesterSize k i) + 1) := by ring
      _ = sylvesterPred p * (sylvesterPred k / sylvesterPred p) := by rw [hsum]
      _ = sylvesterPred k := Nat.mul_div_cancel' hdvd
  have hkp_le : (k - p) * sylvesterPred k ≤ C :=
    le_trans (Nat.mul_le_mul_right _ (Nat.sub_le k p)) hC
  rw [hsum_split]
  calc
    sylvesterPred k * (sylvesterPred p * ((∑ i ∈ Finset.Ico p k, C / sylvester i) + (k - p)))
        = sylvesterPred p * (sylvesterPred k * (∑ i ∈ Finset.Ico p k, C / sylvester i)) +
            sylvesterPred p * ((k - p) * sylvesterPred k) := by ring
    _ ≤ sylvesterPred p * ((∑ i ∈ Finset.Ico p k, sylvesterSize k i) * C) +
          sylvesterPred p * C :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hterm_le) (Nat.mul_le_mul_left _ hkp_le)
    _ = (sylvesterPred p * (∑ i ∈ Finset.Ico p k, sylvesterSize k i) + sylvesterPred p) * C := by
          ring
    _ = sylvesterPred k * C := by rw [htele]

/-- Every arbitrary-capacity phase item `sylvesterCapSize C i` (`i < k`) fits in `C`
whenever `k * sylvesterPred k ≤ C`. -/
theorem sylvesterCapSize_le_cap {k C i : ℕ} (hC : k * sylvesterPred k ≤ C) (hi : i < k) :
    sylvesterCapSize C i ≤ C := by
  have hbin := sylvesterPred_mul_sum_sylvesterCapSize_le hC hi
  have hm : 1 ≤ sylvesterPred i := sylvesterPred_pos i
  have hmem : i ∈ Finset.Ico i k := Finset.left_mem_Ico.mpr hi
  have hle : sylvesterCapSize C i ≤ ∑ j ∈ Finset.Ico i k, sylvesterCapSize C j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  exact le_trans hle (le_trans (Nat.le_mul_of_pos_left _ hm) hbin)

/-! ### 2. Dual Weights, Phase Multipliers, and Generic LP-Dual Engine -/

/-- Dual weight assigned to the `i`-th item size in the `k`-phase Sylvester instance:
`∏ j ∈ Ico i (k - 1), sylvesterPred j`. -/
@[expose] def sylvesterIdxWeight (k i : ℕ) : ℕ :=
  ∏ j ∈ Finset.Ico i (k - 1), sylvesterPred j

/-- Weight function on item sizes `a : ℕ` for the minimal-capacity `k`-phase Sylvester instance. -/
@[expose] def sylvesterWeight (k a : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if a = sylvesterSize k i then sylvesterIdxWeight k i else 0

/-- Dual phase multiplier `λ_k p` on the number of bins after phase `p`. -/
@[expose] def sylvesterPhaseMult (k p : ℕ) : ℕ :=
  match p with
  | 0 => sylvesterIdxWeight k 0
  | p' + 1 => sylvesterIdxWeight k p'

/-- Exact integer numerator of the `k`-phase Sylvester competitive-ratio lower bound. -/
@[expose] def sylvesterNum (k : ℕ) : ℕ :=
  sylvesterPred (k - 1) * ∑ i ∈ Finset.range k, sylvesterIdxWeight k i

/-- Exact integer denominator of the `k`-phase Sylvester competitive-ratio lower bound. -/
@[expose] def sylvesterDen (k : ℕ) : ℕ :=
  ∑ p ∈ Finset.range k, sylvesterPhaseMult k p * (sylvesterPred (k - 1) / sylvesterPred p)

/-- Every dual item weight `sylvesterIdxWeight k i` is strictly positive. -/
theorem sylvesterIdxWeight_pos (k i : ℕ) : 0 < sylvesterIdxWeight k i :=
  Finset.prod_pos fun j _ => sylvesterPred_pos j

/-- Step recurrence `sylvesterIdxWeight k i = sylvesterPred i * sylvesterIdxWeight k (i + 1)`. -/
theorem sylvesterIdxWeight_succ {k i : ℕ} (hi : i + 1 < k) :
    sylvesterIdxWeight k i = sylvesterPred i * sylvesterIdxWeight k (i + 1) := by
  have hlt : i < k - 1 := by omega
  unfold sylvesterIdxWeight
  have hset : Finset.Ico i (k - 1) = insert i (Finset.Ico (i + 1) (k - 1)) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hset, Finset.prod_insert (by simp)]

/-- Smaller-index weights are multiples of larger-index weights. -/
theorem sylvesterIdxWeight_dvd {k j i : ℕ} (hji : j ≤ i) (hik : i < k) :
    sylvesterIdxWeight k i ∣ sylvesterIdxWeight k j := by
  induction i, hji using Nat.le_induction with
  | base => exact dvd_refl _
  | succ m _ ih =>
    have hstep : sylvesterIdxWeight k m = sylvesterPred m * sylvesterIdxWeight k (m + 1) :=
      sylvesterIdxWeight_succ hik
    exact dvd_trans (by rw [hstep]; exact dvd_mul_left _ _) (ih (by omega))

/-- Telescoping identity for the phase multipliers:
`∑ j ∈ range (p + 1), sylvesterPhaseMult k j = sylvesterPred p * sylvesterIdxWeight k p`. -/
theorem sum_sylvesterPhaseMult {k p : ℕ} (hp : p < k) :
    ∑ j ∈ Finset.range (p + 1), sylvesterPhaseMult k j =
      sylvesterPred p * sylvesterIdxWeight k p := by
  induction p with
  | zero =>
    simp [sylvesterPhaseMult, sylvesterPred, sylvester]
  | succ p ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    simp only [sylvesterPhaseMult]
    have hadd := sylvesterPred_add_one p
    have hsucc := sylvesterPred_succ p
    have hw := sylvesterIdxWeight_succ hp
    calc
      sylvesterPred p * sylvesterIdxWeight k p + sylvesterIdxWeight k p
          = (sylvesterPred p + 1) * sylvesterIdxWeight k p := by ring
      _ = sylvester p * (sylvesterPred p * sylvesterIdxWeight k (p + 1)) := by rw [hadd, hw]
      _ = (sylvesterPred p * sylvester p) * sylvesterIdxWeight k (p + 1) := by ring
      _ = sylvesterPred (p + 1) * sylvesterIdxWeight k (p + 1) := by rw [hsucc]

/-- Generic item-size profile for the `k`-phase Sylvester LP-dual engine at capacity `C`. -/
private structure SylvesterProfile (k C : ℕ) (sz : ℕ → ℕ) : Prop where
  cap_lt : ∀ i, i < k → C < sylvester i * sz i
  strictAnti : ∀ i j, i < j → j < k → sz j < sz i
  step_le : ∀ i, i + 1 < k → sz (i + 1) * sylvesterPred i ≤ sz i
  opt_le : ∀ p, p < k → sylvesterPred p * (∑ i ∈ Finset.Ico p k, sz i) ≤ C

private def profileWeight (k : ℕ) (sz : ℕ → ℕ) (a : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if a = sz i then sylvesterIdxWeight k i else 0

private def profilePhase (k : ℕ) (sz : ℕ → ℕ) (r i : ℕ) : List ℕ :=
  List.replicate (sylvesterPred (k - 1) * r) (sz i)

private def profilePrefix (k : ℕ) (sz : ℕ → ℕ) (r p : ℕ) : List ℕ :=
  (List.range (k - p)).flatMap fun t => profilePhase k sz r (k - 1 - t)

private def profileSuffix (k : ℕ) (sz : ℕ → ℕ) (r p : ℕ) : List ℕ :=
  (List.range p).flatMap fun t => profilePhase k sz r (p - 1 - t)

private def profileOptBin (k : ℕ) (sz : ℕ → ℕ) (p : ℕ) : List ℕ :=
  (List.range (k - p)).flatMap fun t =>
    List.replicate (sylvesterPred p) (sz (k - 1 - t))

private def profileHasGe (k : ℕ) (sz : ℕ → ℕ) (p a : ℕ) : Bool :=
  (List.range (k - p)).any fun t => decide (a = sz (p + t))

private theorem profile_sz_pos {k C : ℕ} {sz : ℕ → ℕ} (P : SylvesterProfile k C sz)
    {i : ℕ} (hi : i < k) : 0 < sz i := by
  have hlt := P.cap_lt i hi
  by_contra h
  have h0 : sz i = 0 := by omega
  rw [h0, mul_zero] at hlt
  omega

private theorem profile_sz_le_cap {k C : ℕ} {sz : ℕ → ℕ} (P : SylvesterProfile k C sz)
    {i : ℕ} (hi : i < k) : sz i ≤ C := by
  have hbin := P.opt_le i hi
  have hm : 1 ≤ sylvesterPred i := sylvesterPred_pos i
  have hle : sz i ≤ ∑ j ∈ Finset.Ico i k, sz j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.left_mem_Ico.mpr hi)
  exact le_trans hle (le_trans (Nat.le_mul_of_pos_left _ hm) hbin)

private theorem profile_sz_inj {k C : ℕ} {sz : ℕ → ℕ} (P : SylvesterProfile k C sz)
    {i j : ℕ} (hi : i < k) (hj : j < k) (h : sz i = sz j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_gt (P.strictAnti i j hlt hj))
  · exact heq
  · exact absurd h (Nat.ne_of_lt (P.strictAnti j i hgt hi))

private theorem profile_sz_mul_weight_div_le {k C : ℕ} {sz : ℕ → ℕ} (P : SylvesterProfile k C sz)
    {j i : ℕ} (hji : j ≤ i) (hik : i < k) :
    sz i * (sylvesterIdxWeight k j / sylvesterIdxWeight k i) ≤ sz j := by
  induction i, hji using Nat.le_induction with
  | base =>
    rw [Nat.div_self (sylvesterIdxWeight_pos k j), mul_one]
  | succ m hjm ih =>
    have hmlt : m < k := by omega
    have hih := ih hmlt
    have hstep := sylvesterIdxWeight_succ hik
    have hdvd : sylvesterIdxWeight k m ∣ sylvesterIdxWeight k j :=
      sylvesterIdxWeight_dvd hjm hmlt
    have hdiv : sylvesterIdxWeight k j / sylvesterIdxWeight k (m + 1) =
        (sylvesterIdxWeight k j / sylvesterIdxWeight k m) * sylvesterPred m := by
      have hpos : 0 < sylvesterIdxWeight k (m + 1) := sylvesterIdxWeight_pos k (m + 1)
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      rw [Nat.div_mul_cancel (sylvesterIdxWeight_dvd (Nat.le_succ_of_le hjm) hik)]
      calc
        sylvesterIdxWeight k j
            = (sylvesterIdxWeight k j / sylvesterIdxWeight k m) * sylvesterIdxWeight k m :=
              (Nat.div_mul_cancel hdvd).symm
        _ = (sylvesterIdxWeight k j / sylvesterIdxWeight k m) *
              (sylvesterPred m * sylvesterIdxWeight k (m + 1)) := by rw [hstep]
        _ = (sylvesterIdxWeight k j / sylvesterIdxWeight k m) * sylvesterPred m *
              sylvesterIdxWeight k (m + 1) := by ring
    rw [hdiv]
    calc
      sz (m + 1) * ((sylvesterIdxWeight k j / sylvesterIdxWeight k m) * sylvesterPred m)
          = (sz (m + 1) * sylvesterPred m) *
              (sylvesterIdxWeight k j / sylvesterIdxWeight k m) := by ring
      _ ≤ sz m * (sylvesterIdxWeight k j / sylvesterIdxWeight k m) :=
            Nat.mul_le_mul_right _ (P.step_le m hik)
      _ ≤ sz j := hih

private theorem profileWeight_sz {k C : ℕ} {sz : ℕ → ℕ} (P : SylvesterProfile k C sz)
    {i : ℕ} (hi : i < k) : profileWeight k sz (sz i) = sylvesterIdxWeight k i := by
  unfold profileWeight
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    simp only [Finset.mem_range] at hj
    have hneq : sz i ≠ sz j := fun h => hne (profile_sz_inj P hi hj h).symm
    simp [hneq]
  · intro hi'
    exact absurd (Finset.mem_range.mpr hi) hi'

private theorem profileWeight_dvd_and_mul_le {k C p a : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (hp : p < k) (hno : ∀ j, p < j → j < k → a ≠ sz j) :
    sylvesterIdxWeight k p ∣ profileWeight k sz a ∧
      sz p * (profileWeight k sz a / sylvesterIdxWeight k p) ≤ a := by
  by_cases hex : ∃ j, j < k ∧ a = sz j
  · rcases hex with ⟨j, hjk, rfl⟩
    have hjp : j ≤ p := by
      by_contra hgt
      exact hno j (by omega) hjk rfl
    rw [profileWeight_sz P hjk]
    exact ⟨sylvesterIdxWeight_dvd hjp hp, profile_sz_mul_weight_div_le P hjp hp⟩
  · have hzero : profileWeight k sz a = 0 := by
      unfold profileWeight
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have hne : a ≠ sz j := fun h => hex ⟨j, hj, h⟩
      simp [hne]
    rw [hzero]
    exact ⟨dvd_zero _, by simp⟩

private theorem sum_map_profileWeight_dvd_and_mul_le {k C p : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (hp : p < k) :
    ∀ b : List ℕ, (∀ j, p < j → j < k → sz j ∉ b) →
      sylvesterIdxWeight k p ∣ (b.map (profileWeight k sz)).sum ∧
        sz p * ((b.map (profileWeight k sz)).sum / sylvesterIdxWeight k p) ≤ b.sum
  | [], _ => ⟨dvd_zero _, by simp⟩
  | a :: t, hno => by
    have ha := profileWeight_dvd_and_mul_le (a := a) P hp
      (fun j h1 h2 h => hno j h1 h2 (h ▸ List.mem_cons_self))
    have ht := sum_map_profileWeight_dvd_and_mul_le P hp t
      (fun j h1 h2 h => hno j h1 h2 (List.mem_cons_of_mem a h))
    refine ⟨dvd_add ha.1 ht.1, ?_⟩
    have hdiv : (profileWeight k sz a + (t.map (profileWeight k sz)).sum) /
        sylvesterIdxWeight k p =
        profileWeight k sz a / sylvesterIdxWeight k p +
          (t.map (profileWeight k sz)).sum / sylvesterIdxWeight k p :=
      Nat.add_div_of_dvd_right ha.1
    simp only [List.map_cons, List.sum_cons, hdiv, Nat.mul_add]
    exact Nat.add_le_add ha.2 ht.2

private theorem sum_map_profileWeight_le {k C p : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (hp : p < k) {b : List ℕ} (hb : b.sum ≤ C)
    (hno : ∀ j, p < j → j < k → sz j ∉ b) :
    (b.map (profileWeight k sz)).sum ≤ sylvesterPred p * sylvesterIdxWeight k p := by
  have ⟨hdvd, hmul⟩ := sum_map_profileWeight_dvd_and_mul_le P hp b hno
  have hlt : sz p * ((b.map (profileWeight k sz)).sum / sylvesterIdxWeight k p) <
      sylvester p * sz p := lt_of_le_of_lt (le_trans hmul hb) (P.cap_lt p hp)
  have hq : (b.map (profileWeight k sz)).sum / sylvesterIdxWeight k p < sylvester p := by
    have hpos := profile_sz_pos P hp
    nlinarith
  have hqle : (b.map (profileWeight k sz)).sum / sylvesterIdxWeight k p ≤ sylvesterPred p := by
    have hadd := sylvesterPred_add_one p
    omega
  calc
    (b.map (profileWeight k sz)).sum
        = ((b.map (profileWeight k sz)).sum / sylvesterIdxWeight k p) *
            sylvesterIdxWeight k p := (Nat.div_mul_cancel hdvd).symm
    _ ≤ sylvesterPred p * sylvesterIdxWeight k p := Nat.mul_le_mul_right _ hqle

private theorem profileHasGe_eq_true_iff {k p a : ℕ} {sz : ℕ → ℕ} :
    profileHasGe k sz p a = true ↔ ∃ j, p ≤ j ∧ j < k ∧ a = sz j := by
  simp only [profileHasGe, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨p + t, Nat.le_add_right _ _, by omega, rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩
    exact ⟨j - p, by omega, by congr 1; omega⟩

private theorem profilePrefix_zero_eq_append {k r p : ℕ} {sz : ℕ → ℕ} (hp : p ≤ k) :
    profilePrefix k sz r 0 = profilePrefix k sz r p ++ profileSuffix k sz r p := by
  unfold profilePrefix profileSuffix
  have hsplit : k - 0 = (k - p) + p := by omega
  rw [hsplit, List.range_add, List.flatMap_append]
  congr 1
  rw [List.flatMap_map]
  refine List.flatMap_congr fun t ht => ?_
  simp only [List.mem_range] at ht
  congr 1
  omega

private theorem profileHasGe_eq_false_of_mem_suffix {k C r p a : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (ha : a ∈ profileSuffix k sz r p) :
    profileHasGe k sz p a = false := by
  simp only [profileSuffix, List.mem_flatMap, List.mem_range, profilePhase,
    List.mem_replicate] at ha
  rcases ha with ⟨t, ht, _, rfl⟩
  rw [Bool.eq_false_iff]
  intro htrue
  rcases profileHasGe_eq_true_iff.mp htrue with ⟨j, h1, h2, heq⟩
  have heq' := profile_sz_inj P (by omega) h2 heq
  omega

private theorem le_cap_of_mem_profilePrefix {k C r p a : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (ha : a ∈ profilePrefix k sz r p) : a ≤ C := by
  simp only [profilePrefix, List.mem_flatMap, List.mem_range, profilePhase,
    List.mem_replicate] at ha
  rcases ha with ⟨t, ht, _, rfl⟩
  exact profile_sz_le_cap P (by omega)

private theorem sum_flatMap_nat {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_append, List.sum_cons, ih]

private theorem sum_map_range_nat (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

private theorem sum_map_le_sum_map {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem count_flatMap_replicate (l : List ℕ) (m : ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (l.flatMap fun t => List.replicate m (f t)).count x =
      m * (l.countP fun t => f t == x) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.count_append, List.countP_cons, List.count_replicate, ih]
    by_cases h : f a = x
    · simp [h, Nat.mul_add, Nat.add_comm]
    · simp [h]

private theorem sum_profileOptBin_le {k C p : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (hp : p < k) :
    (profileOptBin k sz p).sum ≤ C := by
  have hsum : (profileOptBin k sz p).sum =
      sylvesterPred p * ∑ i ∈ Finset.Ico p k, sz i := by
    unfold profileOptBin
    rw [sum_flatMap_nat, sum_map_range_nat]
    simp only [List.sum_replicate, smul_eq_mul]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun t _ => k - 1 - t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_range] at ht
      simp only [Finset.mem_Ico]
      omega
    · intro t₁ ht₁ t₂ ht₂ h
      simp only [Finset.mem_range] at ht₁ ht₂
      omega
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      exact ⟨k - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _
      rfl
  rw [hsum]
  exact P.opt_le p hp

/-- Exact optimal bin count for `sylvesterPrefix k r p`: `(m_{k-1} / m_p) * r`. -/
@[expose] def sylvesterOptCount (k r p : ℕ) : ℕ :=
  (sylvesterPred (k - 1) / sylvesterPred p) * r

private theorem isPacking_profileOptPacking {k C r p : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (hp : p < k) :
    IsPacking C (profilePrefix k sz r p)
      (List.replicate (sylvesterOptCount k r p) (profileOptBin k sz p)) := by
  refine ⟨?_, ?_⟩
  · rw [List.perm_iff_count]
    intro x
    unfold sylvesterOptCount profilePrefix profilePhase profileOptBin
    have hflat : (List.replicate ((sylvesterPred (k - 1) / sylvesterPred p) * r)
        ((List.range (k - p)).flatMap fun t =>
          List.replicate (sylvesterPred p) (sz (k - 1 - t)))).flatten.count x =
        ((sylvesterPred (k - 1) / sylvesterPred p) * r) *
          (((List.range (k - p)).flatMap fun t =>
            List.replicate (sylvesterPred p) (sz (k - 1 - t))).count x) := by
      generalize ((sylvesterPred (k - 1) / sylvesterPred p) * r) = c
      generalize ((List.range (k - p)).flatMap fun t =>
        List.replicate (sylvesterPred p) (sz (k - 1 - t))) = bin
      induction c with
      | zero => simp
      | succ c ih =>
        simp only [List.replicate_succ, List.flatten_cons, List.count_append, ih, Nat.succ_mul]
        omega
    rw [hflat, count_flatMap_replicate, count_flatMap_replicate]
    have hdvd : sylvesterPred p ∣ sylvesterPred (k - 1) :=
      sylvesterPred_dvd_sylvesterPred (by omega)
    have hmul : (sylvesterPred (k - 1) / sylvesterPred p) * r * sylvesterPred p =
        sylvesterPred (k - 1) * r := by
      calc
        (sylvesterPred (k - 1) / sylvesterPred p) * r * sylvesterPred p
            = ((sylvesterPred (k - 1) / sylvesterPred p) * sylvesterPred p) * r := by ring
        _ = sylvesterPred (k - 1) * r := by rw [Nat.div_mul_cancel hdvd]
    rw [← Nat.mul_assoc, hmul]
  · intro b hb
    simp only [List.mem_replicate] at hb
    rcases hb with ⟨_, rfl⟩
    exact sum_profileOptBin_le P hp

private theorem profile_optCount_le_length {k C r p : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (hp : p < k) {Q : List (List ℕ)}
    (hQ : IsPacking C (profilePrefix k sz r p) Q) :
    sylvesterOptCount k r p ≤ Q.length := by
  have hcount_bin : ∀ b : List ℕ, b.sum ≤ C → b.count (sz p) ≤ sylvesterPred p := by
    intro b hsum
    have hle : b.count (sz p) * sz p ≤ b.sum := by
      clear hsum hQ
      induction b with
      | nil => simp
      | cons a t ih =>
        simp only [List.count_cons, List.sum_cons, beq_iff_eq]
        split_ifs with h
        · subst h
          linarith
        · linarith
    have hcap := P.cap_lt p hp
    have hadd := sylvesterPred_add_one p
    have hpos := profile_sz_pos P hp
    nlinarith
  have htot := hQ.count_le_mul_length (sz p) hcount_bin
  have hpref : (profilePrefix k sz r p).count (sz p) = sylvesterPred (k - 1) * r := by
    unfold profilePrefix profilePhase
    rw [count_flatMap_replicate]
    have hcp : (List.range (k - p)).countP (fun t => sz (k - 1 - t) == sz p) = 1 := by
      have hlen : k - p = (k - 1 - p) + 1 := by omega
      rw [hlen, List.range_succ, List.countP_append]
      have h0 : (List.range (k - 1 - p)).countP (fun t => sz (k - 1 - t) == sz p) = 0 := by
        rw [List.countP_eq_zero]
        intro t ht
        simp only [List.mem_range] at ht
        simp only [beq_iff_eq]
        intro heq
        have hinj := profile_sz_inj P (by omega) hp heq
        omega
      rw [h0]
      have heq : k - 1 - (k - 1 - p) = p := by omega
      simp [heq]
    rw [hcp, mul_one]
  rw [hpref] at htot
  have hdvd : sylvesterPred p ∣ sylvesterPred (k - 1) :=
    sylvesterPred_dvd_sylvesterPred (by omega)
  have hmul : sylvesterPred p * sylvesterOptCount k r p = sylvesterPred (k - 1) * r := by
    unfold sylvesterOptCount
    calc
      sylvesterPred p * ((sylvesterPred (k - 1) / sylvesterPred p) * r)
          = (sylvesterPred p * (sylvesterPred (k - 1) / sylvesterPred p)) * r := by ring
      _ = sylvesterPred (k - 1) * r := by rw [Nat.mul_div_cancel' hdvd]
  have hpos := sylvesterPred_pos p
  nlinarith

private theorem sum_map_profileWeight_prefix_zero {k C : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (r : ℕ) :
    ((profilePrefix k sz r 0).map (profileWeight k sz)).sum =
      sylvesterPred (k - 1) * r * ∑ i ∈ Finset.range k, sylvesterIdxWeight k i := by
  unfold profilePrefix profilePhase
  rw [List.map_flatMap, sum_flatMap_nat, sum_map_range_nat]
  simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun t _ => k - 1 - t) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_range] at ht
    exact Finset.mem_range.mpr (by omega)
  · intro t₁ ht₁ t₂ ht₂ h
    simp only [Finset.mem_range] at ht₁ ht₂
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact ⟨k - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro t ht
    simp only [Finset.mem_range] at ht
    exact profileWeight_sz P (by omega)

private theorem sum_map_profileWeight_le_indicator {k C : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) {b : List ℕ} (hb : b.sum ≤ C) :
    (b.map (profileWeight k sz)).sum ≤
      sylvesterPhaseMult k 0 +
        ∑ j ∈ Finset.Ico 1 k,
          if b.any (profileHasGe k sz j) then sylvesterPhaseMult k j else 0 := by
  let S : Finset ℕ := (Finset.range k).filter fun j => sz j ∈ b
  by_cases hS : S.Nonempty
  · let p₀ := S.max' hS
    have hp₀_mem : p₀ ∈ S := Finset.max'_mem S hS
    simp only [S, Finset.mem_filter, Finset.mem_range] at hp₀_mem
    have hp₀_lt : p₀ < k := hp₀_mem.1
    have hp₀_in : sz p₀ ∈ b := hp₀_mem.2
    have hno : ∀ j, p₀ < j → j < k → sz j ∉ b := by
      intro j hgt hjk hmem
      have hjS : j ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨hjk, hmem⟩
      have hle : j ≤ p₀ := Finset.le_max' S j hjS
      omega
    have hbin := sum_map_profileWeight_le P hp₀_lt hb hno
    rw [← sum_sylvesterPhaseMult hp₀_lt] at hbin
    have hsplit : ∑ j ∈ Finset.range (p₀ + 1), sylvesterPhaseMult k j =
        sylvesterPhaseMult k 0 + ∑ j ∈ Finset.Ico 1 (p₀ + 1), sylvesterPhaseMult k j := by
      rw [← Nat.Ico_zero_eq_range]
      exact Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p₀) _
    rw [hsplit] at hbin
    refine le_trans hbin (Nat.add_le_add_left ?_ _)
    calc
      ∑ j ∈ Finset.Ico 1 (p₀ + 1), sylvesterPhaseMult k j
          = ∑ j ∈ Finset.Ico 1 (p₀ + 1),
              if b.any (profileHasGe k sz j) then sylvesterPhaseMult k j else 0 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [Finset.mem_Ico] at hj
            have hany : b.any (profileHasGe k sz j) = true := by
              rw [List.any_eq_true]
              exact ⟨sz p₀, hp₀_in, profileHasGe_eq_true_iff.mpr ⟨p₀, by omega, hp₀_lt, rfl⟩⟩
            simp [hany]
      _ ≤ ∑ j ∈ Finset.Ico 1 k,
            if b.any (profileHasGe k sz j) then sylvesterPhaseMult k j else 0 := by
          refine Finset.sum_le_sum_of_subset ?_
          intro j hj
          simp only [Finset.mem_Ico] at hj ⊢
          omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hzero : (b.map (profileWeight k sz)).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro w hw
      rw [List.mem_map] at hw
      rcases hw with ⟨a, ha, rfl⟩
      unfold profileWeight
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have hne : a ≠ sz j := by
        intro heq
        subst heq
        have hjS : j ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          exact ⟨hj, ha⟩
        rw [hS] at hjS
        exact Finset.notMem_empty j hjS
      simp [hne]
    rw [hzero]
    exact Nat.zero_le _

private theorem profile_sum_weight_le_run {k C : ℕ} {sz : ℕ → ℕ}
    (hk : 1 ≤ k) (P : SylvesterProfile k C sz) (A : OnlinePacker C) (r : ℕ) :
    sylvesterPred (k - 1) * r * (∑ i ∈ Finset.range k, sylvesterIdxWeight k i) ≤
      ∑ p ∈ Finset.range k, sylvesterPhaseMult k p * (A.run (profilePrefix k sz r p)).length := by
  have hpack : IsPacking C (profilePrefix k sz r 0) (A.run (profilePrefix k sz r 0)) :=
    A.isPacking_run fun a ha => le_cap_of_mem_profilePrefix P ha
  have hwt : ((A.run (profilePrefix k sz r 0)).map fun b =>
        (b.map (profileWeight k sz)).sum).sum =
      sylvesterPred (k - 1) * r * ∑ i ∈ Finset.range k, sylvesterIdxWeight k i := by
    have hflat_wt : ∀ bins : List (List ℕ),
        (bins.map fun b => (b.map (profileWeight k sz)).sum).sum =
          (bins.flatten.map (profileWeight k sz)).sum := by
      intro bins
      induction bins with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
          List.sum_append, ih]
    rw [hflat_wt, (hpack.perm.map _).sum_eq, sum_map_profileWeight_prefix_zero P]
  rw [← hwt]
  have hstep :
      ((A.run (profilePrefix k sz r 0)).map fun b => (b.map (profileWeight k sz)).sum).sum ≤
        ((A.run (profilePrefix k sz r 0)).map fun b =>
          sylvesterPhaseMult k 0 +
            ∑ j ∈ Finset.Ico 1 k,
              if b.any (profileHasGe k sz j) then sylvesterPhaseMult k j else 0).sum := by
    refine sum_map_le_sum_map _ _ _ fun b hb =>
      sum_map_profileWeight_le_indicator P (hpack.sum_le b hb)
  have hsum_add : ∀ (bins : List (List ℕ)),
      (bins.map fun b => sylvesterPhaseMult k 0 +
        ∑ j ∈ Finset.Ico 1 k,
          if b.any (profileHasGe k sz j) then sylvesterPhaseMult k j else 0).sum =
      sylvesterPhaseMult k 0 * bins.length +
        ∑ j ∈ Finset.Ico 1 k,
          sylvesterPhaseMult k j * bins.countP (fun b => b.any (profileHasGe k sz j)) := by
    intro bins
    induction bins with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons, ih]
      have hcomm :
          ∑ j ∈ Finset.Ico 1 k,
            sylvesterPhaseMult k j *
              (bs.countP (fun b => b.any (profileHasGe k sz j)) +
                if b.any (profileHasGe k sz j) then 1 else 0) =
          (∑ j ∈ Finset.Ico 1 k,
            sylvesterPhaseMult k j * bs.countP (fun b => b.any (profileHasGe k sz j))) +
          ∑ j ∈ Finset.Ico 1 k,
            if b.any (profileHasGe k sz j) then sylvesterPhaseMult k j else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases b.any (profileHasGe k sz j) <;> simp [Nat.mul_add]
      rw [hcomm]
      ring
  refine le_trans hstep ?_
  rw [hsum_add]
  have hsplit_rhs :
      ∑ p ∈ Finset.range k, sylvesterPhaseMult k p * (A.run (profilePrefix k sz r p)).length =
      sylvesterPhaseMult k 0 * (A.run (profilePrefix k sz r 0)).length +
        ∑ j ∈ Finset.Ico 1 k,
          sylvesterPhaseMult k j * (A.run (profilePrefix k sz r j)).length := by
    rw [← Nat.Ico_zero_eq_range]
    exact Finset.sum_eq_sum_Ico_succ_bot hk _
  rw [hsplit_rhs]
  refine Nat.add_le_add_left ?_ _
  refine Finset.sum_le_sum fun j hj => ?_
  simp only [Finset.mem_Ico] at hj
  refine Nat.mul_le_mul_left _ ?_
  rw [profilePrefix_zero_eq_append (Nat.le_of_lt hj.2), A.run_append,
    A.countP_any_runFrom fun a ha =>
      profileHasGe_eq_false_of_mem_suffix P ha]
  exact List.countP_le_length

private theorem profile_exists_phase_lb {k C : ℕ} {sz : ℕ → ℕ}
    (hk : 1 ≤ k) (P : SylvesterProfile k C sz) (A : OnlinePacker C) (r : ℕ) :
    ∃ p < k,
      sylvesterNum k * sylvesterOptCount k r p ≤
        sylvesterDen k * (A.run (profilePrefix k sz r p)).length := by
  by_contra h
  push Not at h
  have hlt :
      ∑ p ∈ Finset.range k,
        sylvesterPhaseMult k p * (sylvesterDen k * (A.run (profilePrefix k sz r p)).length) <
      ∑ p ∈ Finset.range k,
        sylvesterPhaseMult k p * (sylvesterNum k * sylvesterOptCount k r p) := by
    refine Finset.sum_lt_sum (fun p hp => ?_) ⟨0, Finset.mem_range.mpr hk, ?_⟩
    · exact Nat.mul_le_mul_left _ (Nat.le_of_lt (h p (Finset.mem_range.mp hp)))
    · exact Nat.mul_lt_mul_of_pos_left (h 0 hk) (sylvesterIdxWeight_pos k 0)
  have hlhs :
      ∑ p ∈ Finset.range k,
        sylvesterPhaseMult k p * (sylvesterDen k * (A.run (profilePrefix k sz r p)).length) =
      sylvesterDen k *
        ∑ p ∈ Finset.range k, sylvesterPhaseMult k p * (A.run (profilePrefix k sz r p)).length := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hrhs :
      ∑ p ∈ Finset.range k,
        sylvesterPhaseMult k p * (sylvesterNum k * sylvesterOptCount k r p) =
      sylvesterDen k * (sylvesterNum k * r) := by
    unfold sylvesterDen sylvesterOptCount
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hlhs, hrhs] at hlt
  have hmaster : sylvesterNum k * r ≤
      ∑ p ∈ Finset.range k, sylvesterPhaseMult k p * (A.run (profilePrefix k sz r p)).length := by
    have hm := profile_sum_weight_le_run hk P A r
    unfold sylvesterNum
    linarith
  have hge := Nat.mul_le_mul_left (sylvesterDen k) hmaster
  omega

private theorem profile_exists_optimal {k C : ℕ} {sz : ℕ → ℕ}
    (hk : 1 ≤ k) (P : SylvesterProfile k C sz) (A : OnlinePacker C) (r : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      sylvesterNum k * Q.length ≤ sylvesterDen k * (A.run l).length := by
  rcases profile_exists_phase_lb hk P A r with ⟨p, hpk, hratio⟩
  refine ⟨profilePrefix k sz r p,
    List.replicate (sylvesterOptCount k r p) (profileOptBin k sz p),
    isPacking_profileOptPacking P hpk,
    fun x hx => le_cap_of_mem_profilePrefix P hx, ?_, ?_, ?_⟩
  · intro Q' hQ'
    simp only [List.length_replicate]
    exact profile_optCount_le_length P hpk hQ'
  · simp only [List.length_replicate, sylvesterOptCount]
    have hdvd : sylvesterPred p ∣ sylvesterPred (k - 1) :=
      sylvesterPred_dvd_sylvesterPred (by omega)
    have hpos : 0 < sylvesterPred (k - 1) / sylvesterPred p :=
      Nat.div_pos (Nat.le_of_dvd (sylvesterPred_pos (k - 1)) hdvd) (sylvesterPred_pos p)
    nlinarith
  · simp only [List.length_replicate]
    exact hratio

private theorem profile_exists_ratio_violation {k C : ℕ} {sz : ℕ → ℕ}
    (hk : 1 ≤ k) (P : SylvesterProfile k C sz) (A : OnlinePacker C) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) (c : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length := by
  rcases profile_exists_optimal hk P A (sylvesterDen k * c + 1) with
    ⟨l, Q, hQ, hle, hopt, hlen, hratio⟩
  refine ⟨l, Q, hQ, hle, hopt, ?_⟩
  have hdiff : sylvesterDen k * a + 1 ≤ sylvesterNum k * b := hab
  have h1 : sylvesterDen k * (a * Q.length + c) < sylvesterDen k * (b * (A.run l).length) := by
    calc
      sylvesterDen k * (a * Q.length + c)
          = (sylvesterDen k * a) * Q.length + sylvesterDen k * c := by ring
      _ < (sylvesterDen k * a) * Q.length + Q.length := by omega
      _ = (sylvesterDen k * a + 1) * Q.length := by ring
      _ ≤ (sylvesterNum k * b) * Q.length := Nat.mul_le_mul_right _ hdiff
      _ = b * (sylvesterNum k * Q.length) := by ring
      _ ≤ b * (sylvesterDen k * (A.run l).length) := Nat.mul_le_mul_left _ hratio
      _ = sylvesterDen k * (b * (A.run l).length) := by ring
  exact Nat.lt_of_mul_lt_mul_left h1

private theorem minCapProfile {k : ℕ} (hk : 1 ≤ k) :
    SylvesterProfile k (sylvesterCap k) (sylvesterSize k) where
  cap_lt i hi := by
    have hmul := sylvester_mul_sylvesterSize hi
    have hcap := sylvesterCap_add_one hk
    omega
  strictAnti _ _ hij hjk := sylvesterSize_strictAnti hij hjk
  step_le _ hi := sylvesterSize_step_le hi
  opt_le _ hp := sylvesterPred_mul_sum_sylvesterSize_le hp

private theorem largeCapProfile {k C : ℕ} (hk : 1 ≤ k) (hC : k * sylvesterPred k ≤ C) :
    SylvesterProfile k C (sylvesterCapSize C) where
  cap_lt i _ := lt_sylvester_mul_sylvesterCapSize C i
  strictAnti _ _ hij hjk :=
    sylvesterCapSize_strictAnti (le_trans (Nat.le_mul_of_pos_left _ hk) hC) hij hjk
  step_le _ hi :=
    sylvesterCapSize_step_le (le_trans (Nat.le_mul_of_pos_left _ hk) hC) hi
  opt_le _ hp := sylvesterPred_mul_sum_sylvesterCapSize_le hC hp

/-! ### 3. Minimal-Capacity Stream API and General Theorems -/

/-- Phase `i` of the minimal-capacity `k`-phase Sylvester stream:
`sylvesterPred (k - 1) * r` items of size `sylvesterSize k i`. -/
@[expose] def sylvesterPhase (k r i : ℕ) : List ℕ :=
  List.replicate (sylvesterPred (k - 1) * r) (sylvesterSize k i)

/-- Smallest-first prefix of the minimal-capacity `k`-phase Sylvester stream,
from phase `k - 1` down to phase `p` (`p ≤ k`). -/
@[expose] def sylvesterPrefix (k r p : ℕ) : List ℕ :=
  (List.range (k - p)).flatMap fun t => sylvesterPhase k r (k - 1 - t)

/-- Remaining phases strictly larger than phase `p`, arriving after `sylvesterPrefix k r p`. -/
@[expose] def sylvesterSuffix (k r p : ℕ) : List ℕ :=
  (List.range p).flatMap fun t => sylvesterPhase k r (p - 1 - t)

/-- Optimal bin template for `sylvesterPrefix k r p`: `sylvesterPred p` copies of each item size
`sylvesterSize k i` (`p ≤ i < k`). -/
@[expose] def sylvesterOptBin (k p : ℕ) : List ℕ :=
  (List.range (k - p)).flatMap fun t =>
    List.replicate (sylvesterPred p) (sylvesterSize k (k - 1 - t))

/-- Explicit optimal offline packing for `sylvesterPrefix k r p`. -/
@[expose] def sylvesterOptPacking (k r p : ℕ) : List (List ℕ) :=
  List.replicate (sylvesterOptCount k r p) (sylvesterOptBin k p)

/-- Boolean predicate indicating that item `a` belongs to some phase `j` with `p ≤ j < k`. -/
@[expose] def sylvesterHasGe (k p a : ℕ) : Bool :=
  (List.range (k - p)).any fun t => decide (a = sylvesterSize k (p + t))

private theorem sylvesterPrefix_eq_profile (k r p : ℕ) :
    sylvesterPrefix k r p = profilePrefix k (sylvesterSize k) r p := rfl

private theorem sylvesterSuffix_eq_profile (k r p : ℕ) :
    sylvesterSuffix k r p = profileSuffix k (sylvesterSize k) r p := rfl

private theorem sylvesterOptBin_eq_profile (k p : ℕ) :
    sylvesterOptBin k p = profileOptBin k (sylvesterSize k) p := rfl

private theorem sylvesterHasGe_eq_profile (k p a : ℕ) :
    sylvesterHasGe k p a = profileHasGe k (sylvesterSize k) p a := rfl

/-- Per-bin dual weight upper bound: a feasible bin containing no item smaller than phase `p`
has total dual weight at most `sylvesterPred p * sylvesterIdxWeight k p`. -/
theorem sum_map_sylvesterWeight_le {k p : ℕ} (hk : 1 ≤ k) (hp : p < k) {b : List ℕ}
    (hb : b.sum ≤ sylvesterCap k) (hno : ∀ j, p < j → j < k → sylvesterSize k j ∉ b) :
    (b.map (sylvesterWeight k)).sum ≤ sylvesterPred p * sylvesterIdxWeight k p :=
  sum_map_profileWeight_le (minCapProfile hk) hp hb hno

/-- The full stream `sylvesterPrefix k r 0` splits at any phase `p ≤ k` into
`sylvesterPrefix k r p ++ sylvesterSuffix k r p`. -/
theorem sylvesterPrefix_zero_eq_append {k r p : ℕ} (hp : p ≤ k) :
    sylvesterPrefix k r 0 = sylvesterPrefix k r p ++ sylvesterSuffix k r p := by
  rw [sylvesterPrefix_eq_profile, sylvesterPrefix_eq_profile, sylvesterSuffix_eq_profile]
  exact profilePrefix_zero_eq_append hp

/-- Every item in `sylvesterSuffix k r p` fails `sylvesterHasGe k p`. -/
theorem sylvesterHasGe_eq_false_of_mem_suffix {k r p a : ℕ} (hk : 1 ≤ k)
    (ha : a ∈ sylvesterSuffix k r p) : sylvesterHasGe k p a = false := by
  rw [sylvesterHasGe_eq_profile]
  rw [sylvesterSuffix_eq_profile] at ha
  exact profileHasGe_eq_false_of_mem_suffix (minCapProfile hk) ha

/-- Every item in `sylvesterPrefix k r p` fits in `sylvesterCap k`. -/
theorem le_cap_of_mem_sylvesterPrefix {k r p a : ℕ} (hk : 1 ≤ k)
    (ha : a ∈ sylvesterPrefix k r p) : a ≤ sylvesterCap k := by
  rw [sylvesterPrefix_eq_profile] at ha
  exact le_cap_of_mem_profilePrefix (minCapProfile hk) ha

/-- `sylvesterOptPacking k r p` is a valid bin packing of `sylvesterPrefix k r p` with capacity
`sylvesterCap k`. -/
theorem isPacking_sylvesterOptPacking {k r p : ℕ} (hp : p < k) :
    IsPacking (sylvesterCap k) (sylvesterPrefix k r p) (sylvesterOptPacking k r p) := by
  unfold sylvesterOptPacking
  rw [sylvesterPrefix_eq_profile, sylvesterOptBin_eq_profile]
  exact isPacking_profileOptPacking (minCapProfile (by omega)) hp

/-- Exact offline optimality: every valid packing of `sylvesterPrefix k r p` uses at least
`sylvesterOptCount k r p` bins. -/
theorem sylvesterOptCount_le_length {k r p : ℕ} (hp : p < k) {Q : List (List ℕ)}
    (hQ : IsPacking (sylvesterCap k) (sylvesterPrefix k r p) Q) :
    sylvesterOptCount k r p ≤ Q.length := by
  rw [sylvesterPrefix_eq_profile] at hQ
  exact profile_optCount_le_length (minCapProfile (by omega)) hp hQ

/-- Master Sylvester linear inequality for any deterministic online bin packer `A` with capacity
`sylvesterCap k` (`k ≥ 1`). -/
theorem OnlinePacker.sum_sylvesterWeight_le_run {k : ℕ} (hk : 1 ≤ k)
    (A : OnlinePacker (sylvesterCap k)) (r : ℕ) :
    sylvesterPred (k - 1) * r * (∑ i ∈ Finset.range k, sylvesterIdxWeight k i) ≤
      ∑ p ∈ Finset.range k, sylvesterPhaseMult k p * (A.run (sylvesterPrefix k r p)).length := by
  simp only [sylvesterPrefix_eq_profile]
  exact profile_sum_weight_le_run hk (minCapProfile hk) A r

/-- Pigeonhole extraction: for every `k ≥ 1`, every online packer `A` of capacity
`sylvesterCap k`, and every scale `r`, some prefix `p < k` achieves ratio at least
`sylvesterNum k / sylvesterDen k`. -/
theorem OnlinePacker.exists_sylvester_phase_lower_bound {k : ℕ} (hk : 1 ≤ k)
    (A : OnlinePacker (sylvesterCap k)) (r : ℕ) :
    ∃ p < k,
      sylvesterNum k * sylvesterOptCount k r p ≤
        sylvesterDen k * (A.run (sylvesterPrefix k r p)).length := by
  simp only [sylvesterPrefix_eq_profile]
  exact profile_exists_phase_lb hk (minCapProfile hk) A r

/-- General `k`-phase Sylvester lower bound at minimal capacity `sylvesterCap k` with an explicit
optimal offline packing `Q` satisfying `r ≤ Q.length` and `∀ x ∈ l, x ≤ sylvesterCap k`. -/
theorem OnlinePacker.exists_optimal_sylvester_lower_bound {k : ℕ} (hk : 1 ≤ k)
    (A : OnlinePacker (sylvesterCap k)) (r : ℕ) :
    ∃ l Q,
      IsPacking (sylvesterCap k) l Q ∧
      (∀ x ∈ l, x ≤ sylvesterCap k) ∧
      (∀ Q' : List (List ℕ), IsPacking (sylvesterCap k) l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      sylvesterNum k * Q.length ≤ sylvesterDen k * (A.run l).length :=
  profile_exists_optimal hk (minCapProfile hk) A r

/-- General `k`-phase asymptotic ratio violation at minimal capacity `sylvesterCap k`. -/
theorem OnlinePacker.exists_ratio_violation_of_lt_sylvester {k : ℕ} (hk : 1 ≤ k)
    (A : OnlinePacker (sylvesterCap k)) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) (c : ℕ) :
    ∃ l Q,
      IsPacking (sylvesterCap k) l Q ∧
      (∀ x ∈ l, x ≤ sylvesterCap k) ∧
      (∀ Q' : List (List ℕ), IsPacking (sylvesterCap k) l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length :=
  profile_exists_ratio_violation hk (minCapProfile hk) A hab c

/-- General `k`-phase Sylvester lower bound for every integer capacity `C ≥ k * sylvesterPred k`.
-/
theorem OnlinePacker.exists_optimal_sylvester_of_ge_cap {k C : ℕ} (hk : 1 ≤ k)
    (hC : k * sylvesterPred k ≤ C) (A : OnlinePacker C) (r : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      sylvesterNum k * Q.length ≤ sylvesterDen k * (A.run l).length :=
  profile_exists_optimal hk (largeCapProfile hk hC) A r

/-- General `k`-phase asymptotic ratio violation for every integer capacity
`C ≥ k * sylvesterPred k`. -/
theorem OnlinePacker.exists_ratio_violation_sylvester_of_ge_cap {k C : ℕ} (hk : 1 ≤ k)
    (hC : k * sylvesterPred k ≤ C) (A : OnlinePacker C) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) (c : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length :=
  profile_exists_ratio_violation hk (largeCapProfile hk hC) A hab c

/-! ### 4. Exact Numerical Evaluations and Concrete Lower Bounds -/

private theorem sylvesterIdxWeight_last (k : ℕ) : sylvesterIdxWeight (k + 1) k = 1 := by
  rw [sylvesterIdxWeight, Nat.add_sub_cancel, Finset.Ico_self, Finset.prod_empty]

private theorem sylvester_three : sylvester 3 = 43 := by decide
private theorem sylvester_four : sylvester 4 = 1807 := by
  rw [sylvester, sylvester_three]
private theorem sylvester_five : sylvester 5 = 3263443 := by
  rw [sylvester, sylvester_four]

private theorem sylvesterPred_zero : sylvesterPred 0 = 1 := by decide
private theorem sylvesterPred_one : sylvesterPred 1 = 2 := by decide
private theorem sylvesterPred_two : sylvesterPred 2 = 6 := by decide
private theorem sylvesterPred_three : sylvesterPred 3 = 42 := by decide
private theorem sylvesterPred_four : sylvesterPred 4 = 1806 := by
  rw [sylvesterPred, sylvester_four]
private theorem sylvesterPred_five : sylvesterPred 5 = 3263442 := by
  rw [sylvesterPred, sylvester_five]
private theorem sylvesterPred_six : sylvesterPred 6 = 10650056950806 := by
  rw [sylvesterPred_succ, sylvesterPred_five, sylvester_five]

private theorem idxWeight_step {k i a b c : ℕ} (hi : i + 1 < k)
    (hp : sylvesterPred i = a) (hw : sylvesterIdxWeight k (i + 1) = b) (hab : a * b = c) :
    sylvesterIdxWeight k i = c := by
  rw [sylvesterIdxWeight_succ hi, hp, hw, hab]

private theorem w3_2 : sylvesterIdxWeight 3 2 = 1 := sylvesterIdxWeight_last 2
private theorem w3_1 : sylvesterIdxWeight 3 1 = 2 :=
  idxWeight_step (by omega) sylvesterPred_one w3_2 (by norm_num)
private theorem w3_0 : sylvesterIdxWeight 3 0 = 2 :=
  idxWeight_step (by omega) sylvesterPred_zero w3_1 (by norm_num)

private theorem w4_3 : sylvesterIdxWeight 4 3 = 1 := sylvesterIdxWeight_last 3
private theorem w4_2 : sylvesterIdxWeight 4 2 = 6 :=
  idxWeight_step (by omega) sylvesterPred_two w4_3 (by norm_num)
private theorem w4_1 : sylvesterIdxWeight 4 1 = 12 :=
  idxWeight_step (by omega) sylvesterPred_one w4_2 (by norm_num)
private theorem w4_0 : sylvesterIdxWeight 4 0 = 12 :=
  idxWeight_step (by omega) sylvesterPred_zero w4_1 (by norm_num)

private theorem w5_4 : sylvesterIdxWeight 5 4 = 1 := sylvesterIdxWeight_last 4
private theorem w5_3 : sylvesterIdxWeight 5 3 = 42 :=
  idxWeight_step (by omega) sylvesterPred_three w5_4 (by norm_num)
private theorem w5_2 : sylvesterIdxWeight 5 2 = 252 :=
  idxWeight_step (by omega) sylvesterPred_two w5_3 (by norm_num)
private theorem w5_1 : sylvesterIdxWeight 5 1 = 504 :=
  idxWeight_step (by omega) sylvesterPred_one w5_2 (by norm_num)
private theorem w5_0 : sylvesterIdxWeight 5 0 = 504 :=
  idxWeight_step (by omega) sylvesterPred_zero w5_1 (by norm_num)

private theorem w6_5 : sylvesterIdxWeight 6 5 = 1 := sylvesterIdxWeight_last 5
private theorem w6_4 : sylvesterIdxWeight 6 4 = 1806 :=
  idxWeight_step (by omega) sylvesterPred_four w6_5 (by norm_num)
private theorem w6_3 : sylvesterIdxWeight 6 3 = 75852 :=
  idxWeight_step (by omega) sylvesterPred_three w6_4 (by norm_num)
private theorem w6_2 : sylvesterIdxWeight 6 2 = 455112 :=
  idxWeight_step (by omega) sylvesterPred_two w6_3 (by norm_num)
private theorem w6_1 : sylvesterIdxWeight 6 1 = 910224 :=
  idxWeight_step (by omega) sylvesterPred_one w6_2 (by norm_num)
private theorem w6_0 : sylvesterIdxWeight 6 0 = 910224 :=
  idxWeight_step (by omega) sylvesterPred_zero w6_1 (by norm_num)

/-- Exact minimal capacity for `k = 2` (`5`). -/
theorem sylvesterCap_two : sylvesterCap 2 = 5 := by
  rw [sylvesterCap, sylvesterPred_two]

/-- Exact numerator for `k = 2` (`4`). -/
theorem sylvesterNum_two : sylvesterNum 2 = 4 := by
  have hw1 : sylvesterIdxWeight 2 1 = 1 := sylvesterIdxWeight_last 1
  have hw0 : sylvesterIdxWeight 2 0 = 1 :=
    idxWeight_step (by omega) sylvesterPred_zero hw1 (by norm_num)
  unfold sylvesterNum
  rw [show 2 - 1 = 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    hw0, hw1, sylvesterPred_one]
  norm_num

/-- Exact denominator for `k = 2` (`3`). -/
theorem sylvesterDen_two : sylvesterDen 2 = 3 := by
  have hw1 : sylvesterIdxWeight 2 1 = 1 := sylvesterIdxWeight_last 1
  have hw0 : sylvesterIdxWeight 2 0 = 1 :=
    idxWeight_step (by omega) sylvesterPred_zero hw1 (by norm_num)
  unfold sylvesterDen
  rw [show 2 - 1 = 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [sylvesterPhaseMult, hw0, sylvesterPred_zero, sylvesterPred_one]

/-- Exact minimal capacity for `k = 3` (`41`). -/
theorem sylvesterCap_three : sylvesterCap 3 = 41 := by
  rw [sylvesterCap, sylvesterPred_three]

/-- Exact numerator for `k = 3` (`30 = 10 * 3`). -/
theorem sylvesterNum_three : sylvesterNum 3 = 30 := by
  unfold sylvesterNum
  rw [show 3 - 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, w3_0, w3_1, w3_2, sylvesterPred_two]
  norm_num

/-- Exact denominator for `k = 3` (`20 = 10 * 2`). -/
theorem sylvesterDen_three : sylvesterDen 3 = 20 := by
  unfold sylvesterDen
  rw [show 3 - 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  simp only [sylvesterPhaseMult, w3_0, w3_1, sylvesterPred_zero, sylvesterPred_one,
    sylvesterPred_two]

/-- Exact minimal capacity for `k = 4` (`1805`). -/
theorem sylvesterCap_four : sylvesterCap 4 = 1805 := by
  rw [sylvesterCap, sylvesterPred_four]

/-- Exact numerator for `k = 4` (`1302 = 6 * 217`). -/
theorem sylvesterNum_four : sylvesterNum 4 = 1302 := by
  unfold sylvesterNum
  rw [show 4 - 1 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, w4_0, w4_1, w4_2, w4_3, sylvesterPred_three]
  norm_num

/-- Exact denominator for `k = 4` (`846 = 6 * 141`). -/
theorem sylvesterDen_four : sylvesterDen 4 = 846 := by
  unfold sylvesterDen
  rw [show 4 - 1 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [sylvesterPhaseMult, w4_0, w4_1, w4_2, sylvesterPred_zero, sylvesterPred_one,
    sylvesterPred_two, sylvesterPred_three]

/-- Exact minimal capacity for `k = 5` (`3263441`). -/
theorem sylvesterCap_five : sylvesterCap 5 = 3263441 := by
  rw [sylvesterCap, sylvesterPred_five]

/-- Exact numerator for `k = 5` (`2353218 = 42 * 56029`). -/
theorem sylvesterNum_five : sylvesterNum 5 = 2353218 := by
  unfold sylvesterNum
  rw [show 5 - 1 = 4 from rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    w5_0, w5_1, w5_2, w5_3, w5_4, sylvesterPred_four]
  norm_num

/-- Exact denominator for `k = 5` (`1527918 = 42 * 36379`). -/
theorem sylvesterDen_five : sylvesterDen 5 = 1527918 := by
  unfold sylvesterDen
  rw [show 5 - 1 = 4 from rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [sylvesterPhaseMult, w5_0, w5_1, w5_2, w5_3, sylvesterPred_zero, sylvesterPred_one,
    sylvesterPred_two, sylvesterPred_three, sylvesterPred_four]

/-- Exact minimal capacity for `k = 6` (`10650056950805`). -/
theorem sylvesterCap_six : sylvesterCap 6 = 10650056950805 := by
  rw [sylvesterCap, sylvesterPred_six]

/-- Exact numerator for `k = 6` (`7679593719798 = 19866 * 386569703`). -/
theorem sylvesterNum_six : sylvesterNum 6 = 7679593719798 := by
  unfold sylvesterNum
  rw [show 6 - 1 = 5 from rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    w6_0, w6_1, w6_2, w6_3, w6_4, w6_5, sylvesterPred_five]
  norm_num

/-- Exact denominator for `k = 6` (`4986271775562 = 19866 * 250995257`). -/
theorem sylvesterDen_six : sylvesterDen 6 = 4986271775562 := by
  unfold sylvesterDen
  rw [show 6 - 1 = 5 from rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [sylvesterPhaseMult, w6_0, w6_1, w6_2, w6_3, w6_4, sylvesterPred_zero,
    sylvesterPred_one, sylvesterPred_two, sylvesterPred_three, sylvesterPred_four,
    sylvesterPred_five]

private theorem exists_optimal_of_cap_eq {C₁ C₂ : ℕ} (hC : C₁ = C₂)
    {k : ℕ} (hk : 1 ≤ k) (hC₁ : C₁ = sylvesterCap k) (A : OnlinePacker C₂) (r : ℕ) :
    ∃ l Q,
      IsPacking C₂ l Q ∧
      (∀ x ∈ l, x ≤ C₂) ∧
      (∀ Q' : List (List ℕ), IsPacking C₂ l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      sylvesterNum k * Q.length ≤ sylvesterDen k * (A.run l).length := by
  subst hC
  subst hC₁
  exact A.exists_optimal_sylvester_lower_bound hk r

private theorem exists_ratio_violation_of_cap_eq {C₁ C₂ : ℕ} (hC : C₁ = C₂)
    {k : ℕ} (hk : 1 ≤ k) (hC₁ : C₁ = sylvesterCap k) (A : OnlinePacker C₂) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) (c : ℕ) :
    ∃ l Q,
      IsPacking C₂ l Q ∧
      (∀ x ∈ l, x ≤ C₂) ∧
      (∀ Q' : List (List ℕ), IsPacking C₂ l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length := by
  subst hC
  subst hC₁
  exact A.exists_ratio_violation_of_lt_sylvester hk hab c

/-- Yao's `3 / 2` online bin-packing lower bound recovered at `k = 3` (`C = 41`). -/
theorem OnlinePacker.yao_lower_bound_from_sylvester (A : OnlinePacker 41) (r : ℕ) :
    ∃ l Q,
      IsPacking 41 l Q ∧
      (∀ x ∈ l, x ≤ 41) ∧
      (∀ Q' : List (List ℕ), IsPacking 41 l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      3 * Q.length ≤ 2 * (A.run l).length := by
  rcases exists_optimal_of_cap_eq sylvesterCap_three (by decide : 1 ≤ 3) rfl A r with
    ⟨l, Q, hQ, hle, hopt, hlen, hratio⟩
  rw [sylvesterNum_three, sylvesterDen_three] at hratio
  exact ⟨l, Q, hQ, hle, hopt, hlen, by omega⟩

/-- Brown (1979) / Liang (1980) `217 / 141 ≈ 1.539007 > 1.536` online bin-packing lower bound
at minimal integer capacity `C = 1805`. -/
theorem OnlinePacker.brown_liang_lower_bound (A : OnlinePacker 1805) (r : ℕ) :
    ∃ l Q,
      IsPacking 1805 l Q ∧
      (∀ x ∈ l, x ≤ 1805) ∧
      (∀ Q' : List (List ℕ), IsPacking 1805 l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      217 * Q.length ≤ 141 * (A.run l).length := by
  rcases exists_optimal_of_cap_eq sylvesterCap_four (by decide : 1 ≤ 4) rfl A r with
    ⟨l, Q, hQ, hle, hopt, hlen, hratio⟩
  rw [sylvesterNum_four, sylvesterDen_four] at hratio
  exact ⟨l, Q, hQ, hle, hopt, hlen, by omega⟩

/-- No deterministic online bin packer of capacity `1805` achieves competitive ratio
`a / b < 217 / 141`. -/
theorem OnlinePacker.exists_ratio_violation_brown_liang (A : OnlinePacker 1805) {a b : ℕ}
    (hab : 141 * a < 217 * b) (c : ℕ) :
    ∃ l Q,
      IsPacking 1805 l Q ∧
      (∀ x ∈ l, x ≤ 1805) ∧
      (∀ Q' : List (List ℕ), IsPacking 1805 l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length := by
  refine exists_ratio_violation_of_cap_eq sylvesterCap_four (by decide : 1 ≤ 4) rfl A ?_ c
  rw [sylvesterNum_four, sylvesterDen_four]
  omega

/-- No deterministic online bin packer of capacity `1805` achieves competitive ratio `≤ 1.536`. -/
theorem OnlinePacker.exists_ratio_violation_gt_1536 (A : OnlinePacker 1805) {a b : ℕ}
    (hab : 1000 * a ≤ 1536 * b) (hb : 0 < b) (c : ℕ) :
    ∃ l Q,
      IsPacking 1805 l Q ∧
      (∀ x ∈ l, x ≤ 1805) ∧
      (∀ Q' : List (List ℕ), IsPacking 1805 l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length :=
  A.exists_ratio_violation_brown_liang (by omega) c

/-- van Vliet (1992) `56029 / 36379 ≈ 1.54014678 > 1.5401` online bin-packing lower bound at
minimal integer capacity `C = 3263441`. -/
theorem OnlinePacker.van_vliet_lower_bound (A : OnlinePacker 3263441) (r : ℕ) :
    ∃ l Q,
      IsPacking 3263441 l Q ∧
      (∀ x ∈ l, x ≤ 3263441) ∧
      (∀ Q' : List (List ℕ), IsPacking 3263441 l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      56029 * Q.length ≤ 36379 * (A.run l).length := by
  rcases exists_optimal_of_cap_eq sylvesterCap_five (by decide : 1 ≤ 5) rfl A r with
    ⟨l, Q, hQ, hle, hopt, hlen, hratio⟩
  rw [sylvesterNum_five, sylvesterDen_five] at hratio
  exact ⟨l, Q, hQ, hle, hopt, hlen, by omega⟩

/-- No deterministic online bin packer of capacity `3263441` achieves competitive ratio
`a / b < 56029 / 36379`. -/
theorem OnlinePacker.exists_ratio_violation_van_vliet (A : OnlinePacker 3263441) {a b : ℕ}
    (hab : 36379 * a < 56029 * b) (c : ℕ) :
    ∃ l Q,
      IsPacking 3263441 l Q ∧
      (∀ x ∈ l, x ≤ 3263441) ∧
      (∀ Q' : List (List ℕ), IsPacking 3263441 l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length := by
  refine exists_ratio_violation_of_cap_eq sylvesterCap_five (by decide : 1 ≤ 5) rfl A ?_ c
  rw [sylvesterNum_five, sylvesterDen_five]
  omega

/-- No deterministic online bin packer of capacity `3263441` achieves competitive ratio
`a / b ≤ 1.5401`. -/
theorem OnlinePacker.exists_ratio_violation_gt_15401 (A : OnlinePacker 3263441) {a b : ℕ}
    (hab : 10000 * a ≤ 15401 * b) (hb : 0 < b) (c : ℕ) :
    ∃ l Q,
      IsPacking 3263441 l Q ∧
      (∀ x ∈ l, x ≤ 3263441) ∧
      (∀ Q' : List (List ℕ), IsPacking 3263441 l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length :=
  A.exists_ratio_violation_van_vliet (by omega) c

/-- Six-phase van Vliet (1992) `386569703 / 250995257 ≈ 1.5401474419 > 1.5401474` online
bin-packing lower bound at minimal integer capacity `C = 10650056950805`. -/
theorem OnlinePacker.van_vliet_six_phase_lower_bound (A : OnlinePacker 10650056950805) (r : ℕ) :
    ∃ l Q,
      IsPacking 10650056950805 l Q ∧
      (∀ x ∈ l, x ≤ 10650056950805) ∧
      (∀ Q' : List (List ℕ), IsPacking 10650056950805 l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      386569703 * Q.length ≤ 250995257 * (A.run l).length := by
  rcases exists_optimal_of_cap_eq sylvesterCap_six (by decide : 1 ≤ 6) rfl A r with
    ⟨l, Q, hQ, hle, hopt, hlen, hratio⟩
  rw [sylvesterNum_six, sylvesterDen_six] at hratio
  exact ⟨l, Q, hQ, hle, hopt, hlen, by omega⟩

/-- No deterministic online bin packer of capacity `10650056950805` achieves competitive ratio
`a / b < 386569703 / 250995257` (in particular, `a / b ≤ 1.5401474`). -/
theorem OnlinePacker.exists_ratio_violation_van_vliet_six_phase
    (A : OnlinePacker 10650056950805) {a b : ℕ}
    (hab : 250995257 * a < 386569703 * b) (c : ℕ) :
    ∃ l Q,
      IsPacking 10650056950805 l Q ∧
      (∀ x ∈ l, x ≤ 10650056950805) ∧
      (∀ Q' : List (List ℕ), IsPacking 10650056950805 l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length := by
  refine exists_ratio_violation_of_cap_eq sylvesterCap_six (by decide : 1 ≤ 6) rfl A ?_ c
  rw [sylvesterNum_six, sylvesterDen_six]
  omega

/-- No deterministic online bin packer of capacity `10650056950805` achieves competitive ratio
`a / b ≤ 1.5401474` with any additive constant `c`. -/
theorem OnlinePacker.exists_ratio_violation_gt_15401474
    (A : OnlinePacker 10650056950805) {a b : ℕ}
    (hab : 10000000 * a ≤ 15401474 * b) (hb : 0 < b) (c : ℕ) :
    ∃ l Q,
      IsPacking 10650056950805 l Q ∧
      (∀ x ∈ l, x ≤ 10650056950805) ∧
      (∀ Q' : List (List ℕ), IsPacking 10650056950805 l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length :=
  A.exists_ratio_violation_van_vliet_six_phase (by omega) c

/-- Arbitrary-capacity Brown–Liang `217 / 141 > 1.536` lower bound for every `C ≥ 7224`. -/
theorem OnlinePacker.brown_liang_lower_bound_of_ge {C : ℕ} (hC : 7224 ≤ C)
    (A : OnlinePacker C) (r : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      217 * Q.length ≤ 141 * (A.run l).length := by
  have hcap : 4 * sylvesterPred 4 ≤ C := by rw [sylvesterPred_four]; omega
  rcases A.exists_optimal_sylvester_of_ge_cap (by decide : 1 ≤ 4) hcap r with
    ⟨l, Q, hQ, hle, hopt, hlen, hratio⟩
  rw [sylvesterNum_four, sylvesterDen_four] at hratio
  exact ⟨l, Q, hQ, hle, hopt, hlen, by omega⟩

/-- Arbitrary-capacity Brown–Liang ratio violation (`a / b ≤ 1.536`) for every `C ≥ 7224`. -/
theorem OnlinePacker.exists_ratio_violation_gt_1536_of_ge {C : ℕ} (hC : 7224 ≤ C)
    (A : OnlinePacker C) {a b : ℕ} (hab : 1000 * a ≤ 1536 * b) (hb : 0 < b) (c : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length := by
  have hcap : 4 * sylvesterPred 4 ≤ C := by rw [sylvesterPred_four]; omega
  refine A.exists_ratio_violation_sylvester_of_ge_cap (by decide : 1 ≤ 4) hcap ?_ c
  rw [sylvesterNum_four, sylvesterDen_four]
  omega

/-- Arbitrary-capacity van Vliet `56029 / 36379 > 1.5401` lower bound for every
`C ≥ 16317210`. -/
theorem OnlinePacker.van_vliet_lower_bound_of_ge {C : ℕ} (hC : 16317210 ≤ C)
    (A : OnlinePacker C) (r : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      56029 * Q.length ≤ 36379 * (A.run l).length := by
  have hcap : 5 * sylvesterPred 5 ≤ C := by rw [sylvesterPred_five]; omega
  rcases A.exists_optimal_sylvester_of_ge_cap (by decide : 1 ≤ 5) hcap r with
    ⟨l, Q, hQ, hle, hopt, hlen, hratio⟩
  rw [sylvesterNum_five, sylvesterDen_five] at hratio
  exact ⟨l, Q, hQ, hle, hopt, hlen, by omega⟩

/-- Arbitrary-capacity van Vliet ratio violation (`a / b ≤ 1.5401`) for every `C ≥ 16317210`. -/
theorem OnlinePacker.exists_ratio_violation_gt_15401_of_ge {C : ℕ} (hC : 16317210 ≤ C)
    (A : OnlinePacker C) {a b : ℕ} (hab : 10000 * a ≤ 15401 * b) (hb : 0 < b) (c : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length := by
  have hcap : 5 * sylvesterPred 5 ≤ C := by rw [sylvesterPred_five]; omega
  refine A.exists_ratio_violation_sylvester_of_ge_cap (by decide : 1 ≤ 5) hcap ?_ c
  rw [sylvesterNum_five, sylvesterDen_five]
  omega

/-! ### 5. Canonical `Cslib.DataStructure.Online.Problem` Bridge -/

/-- Canonical online bin-packing instance of `Cslib.DataStructure.Online.Problem` with bin
capacity `C`, charging `1` whenever a step opens a new bin and `0` otherwise. -/
@[expose, reducible] def binPackingProblem (C : ℕ) : Problem where
  State := List (List ℕ)
  Req := { a : ℕ // a ≤ C }
  ValidInit bins := bins = []
  ValidStep bins r bins' := ∃ o : Option ℕ, bins' = onlineInsert C r.val o bins
  stepCost bins _ bins' := bins'.length - bins.length

/-- Inserting an item never decreases the number of open bins. -/
theorem length_le_onlineInsert (C a : ℕ) (o : Option ℕ) (bins : List (List ℕ)) :
    bins.length ≤ (onlineInsert C a o bins).length := by
  induction bins generalizing o with
  | nil =>
    cases o <;> simp [onlineInsert]
  | cons b bs ih =>
    cases o with
    | none =>
      simp only [onlineInsert, List.length_cons]
      exact Nat.succ_le_succ (ih none)
    | some n =>
      cases n with
      | zero =>
        simp only [onlineInsert]
        split_ifs
        · simp
        · simp only [List.length_cons]
          exact Nat.succ_le_succ (ih none)
      | succ n =>
        simp only [onlineInsert, List.length_cons]
        exact Nat.succ_le_succ (ih (some n))

/-- Telescoping schedule cost: for any valid schedule of `binPackingProblem C`, total schedule
cost plus initial bin count equals the final bin count. -/
theorem scheduleCost_binPackingProblem {C : ℕ} (bins : List (List ℕ))
    (reqs : List (binPackingProblem C).Req) (states : List (List (List ℕ)))
    (h : (binPackingProblem C).ValidSchedule bins reqs states) :
    (binPackingProblem C).scheduleCost bins reqs states + bins.length =
      ((binPackingProblem C).finalState bins states).length := by
  induction reqs generalizing bins states with
  | nil =>
    cases states with
    | nil =>
      simp [Problem.scheduleCost, Problem.finalState]
    | cons _ _ =>
      simp [Problem.ValidSchedule] at h
  | cons r rs ih =>
    cases states with
    | nil =>
      simp [Problem.ValidSchedule] at h
    | cons s' ss =>
      rw [Problem.validSchedule_cons] at h
      rcases h.1 with ⟨o, rfl⟩
      have hlen := length_le_onlineInsert C r.val o bins
      have hih := ih (onlineInsert C r.val o bins) ss h.2
      rw [Problem.scheduleCost_cons, Problem.finalState_cons]
      simp only [binPackingProblem] at hih ⊢
      omega

/-- Every valid schedule of `binPackingProblem C` starting from `[]` produces a valid packing
whose bin count equals the schedule cost. -/
theorem isPacking_finalState_of_validSchedule {C : ℕ}
    {reqs : List (binPackingProblem C).Req} {states : List (List (List ℕ))}
    (h : (binPackingProblem C).ValidSchedule [] reqs states) :
    IsPacking C (reqs.map Subtype.val) ((binPackingProblem C).finalState [] states) := by
  suffices hgen : ∀ (bins : List (List ℕ)) (reqs : List (binPackingProblem C).Req)
      (states : List (List (List ℕ))),
      (binPackingProblem C).ValidSchedule bins reqs states →
      (∀ b ∈ bins, b.sum ≤ C) →
      ((binPackingProblem C).finalState bins states).flatten.Perm
        (reqs.map Subtype.val ++ bins.flatten) ∧
      ∀ b ∈ (binPackingProblem C).finalState bins states, b.sum ≤ C by
    rcases hgen [] reqs states h (by simp) with ⟨hperm, hsum⟩
    exact ⟨by simpa using hperm, hsum⟩
  intro bins reqs
  induction reqs generalizing bins with
  | nil =>
    intro states h hbins
    cases states with
    | nil =>
      exact ⟨by simp [Problem.finalState], by simpa [Problem.finalState] using hbins⟩
    | cons _ _ =>
      simp [Problem.ValidSchedule] at h
  | cons r rs ih =>
    intro states h hbins
    cases states with
    | nil =>
      simp [Problem.ValidSchedule] at h
    | cons s' ss =>
      rw [Problem.validSchedule_cons] at h
      rcases h.1 with ⟨o, rfl⟩
      have hbins' : ∀ b ∈ onlineInsert C r.val o bins, b.sum ≤ C :=
        sum_le_of_mem_onlineInsert r.property hbins
      rcases ih (onlineInsert C r.val o bins) ss h.2 hbins' with ⟨hperm, hsum⟩
      rw [Problem.finalState_cons]
      refine ⟨?_, hsum⟩
      have hstep : (onlineInsert C r.val o bins).flatten.Perm (r.val :: bins.flatten) :=
        flatten_onlineInsert_perm C r.val o bins
      have h1 : (rs.map Subtype.val ++ (onlineInsert C r.val o bins).flatten).Perm
          (rs.map Subtype.val ++ (r.val :: bins.flatten)) :=
        List.Perm.append_left _ hstep
      have h2 : (rs.map Subtype.val ++ (r.val :: bins.flatten)).Perm
          (r.val :: (rs.map Subtype.val ++ bins.flatten)) :=
        List.perm_middle
      exact hperm.trans (h1.trans h2)

private theorem onlineInsert_none_eq (C a : ℕ) (bins : List (List ℕ)) :
    onlineInsert C a none bins = bins ++ [[a]] := by
  induction bins with
  | nil => rfl
  | cons b bs ih => simp [onlineInsert, ih]

private theorem onlineInsert_some_eq {C a i : ℕ} {bins : List (List ℕ)}
    (hi : i < bins.length) (hfit : bins[i].sum + a ≤ C) :
    onlineInsert C a (some i) bins = bins.set i (bins[i] ++ [a]) := by
  induction bins generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hfit ⊢
      simp [onlineInsert, hfit]
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [List.getElem_cons_succ] at hfit ⊢
      simp [onlineInsert, ih hi hfit]

private theorem flatten_set_erase_perm {l : List (List ℕ)} {i a : ℕ}
    (hi : i < l.length) (ha : a ∈ l[i]) :
    (l.set i (l[i].erase a)).flatten.Perm (l.flatten.erase a) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at ha ⊢
      simp only [List.set_cons_zero, List.flatten_cons]
      have hcons : (b ++ bs.flatten).erase a = b.erase a ++ bs.flatten :=
        List.erase_append_left bs.flatten ha
      rw [hcons]
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [List.getElem_cons_succ] at ha ⊢
      simp only [List.set_cons_succ, List.flatten_cons]
      have h1 : (b ++ (bs.set j (bs[j].erase a)).flatten).Perm (b ++ bs.flatten.erase a) :=
        List.Perm.append_left b (ih hi ha)
      have hmem_bs : a ∈ bs.flatten := List.mem_flatten.mpr ⟨bs[j], List.getElem_mem hi, ha⟩
      have h2 : (a :: (b ++ bs.flatten.erase a)).Perm (b ++ bs.flatten) :=
        List.perm_middle.symm.trans (List.Perm.append_left b (List.perm_cons_erase hmem_bs).symm)
      have hmem_all : a ∈ b ++ bs.flatten := List.mem_append_right b hmem_bs
      exact h1.trans ((List.perm_cons a).mp (h2.trans (List.perm_cons_erase hmem_all)))

private theorem sum_erase_add {b : List ℕ} {a : ℕ} (ha : a ∈ b) :
    (b.erase a).sum + a = b.sum := by
  have hperm := List.perm_cons_erase ha
  have hsum := hperm.sum_eq
  simp only [List.sum_cons] at hsum
  omega

private theorem exists_validSchedule_aux {C : ℕ} :
    ∀ (reqs : List (binPackingProblem C).Req) (s rem unopened : List (List ℕ)),
      (hlen : rem.length = s.length) →
      (∀ i (hi : i < s.length), s[i].sum + (rem[i]'(by omega)).sum ≤ C) →
      (∀ b ∈ unopened, b.sum ≤ C) →
      (rem.flatten ++ unopened.flatten).Perm (reqs.map Subtype.val) →
      ∃ offStates,
        (binPackingProblem C).ValidSchedule s reqs offStates ∧
        (binPackingProblem C).scheduleCost s reqs offStates ≤ unopened.length
  | [], s, _, _, _, _, _, _ => ⟨[], Problem.validSchedule_nil _ _, Nat.zero_le _⟩
  | r :: rs, s, rem, unopened, hlen, hsum, hunop, hperm => by
    have hr_mem : r.val ∈ rem.flatten ++ unopened.flatten :=
      hperm.mem_iff.mpr (by simp)
    rcases List.mem_append.mp hr_mem with hrem | hun
    · rcases List.mem_flatten.mp hrem with ⟨b, hb_mem, hr_b⟩
      rcases List.mem_iff_getElem.mp hb_mem with ⟨i, hi_rem, rfl⟩
      have hi_s : i < s.length := by omega
      have hrb_le : r.val ≤ rem[i].sum := List.le_sum_of_mem hr_b
      have hfit : s[i].sum + r.val ≤ C := by
        have hs := hsum i hi_s
        omega
      let s' := onlineInsert C r.val (some i) s
      have hs'_eq : s' = s.set i (s[i] ++ [r.val]) := onlineInsert_some_eq hi_s hfit
      let rem' := rem.set i (rem[i].erase r.val)
      have hlen' : rem'.length = s'.length := by simp [rem', hs'_eq, hlen]
      have hsum' : ∀ j (hj : j < s'.length), s'[j].sum + (rem'[j]'(by omega)).sum ≤ C := by
        intro j hj
        have hj_s : j < s.length := by simpa [hs'_eq] using hj
        by_cases hji : j = i
        · subst hji
          have hsj : s'[j] = s[j] ++ [r.val] := by simp [hs'_eq]
          have hremj : rem'[j]'(by omega) = rem[j].erase r.val := by simp [rem']
          rw [hsj, hremj, List.sum_append, List.sum_singleton]
          have herase := sum_erase_add hr_b
          have hs := hsum j hi_s
          omega
        · have hsj : s'[j] = s[j] := by simp [hs'_eq, Ne.symm hji]
          have hremj : rem'[j]'(by omega) = rem[j] := by simp [rem', Ne.symm hji]
          rw [hsj, hremj]
          exact hsum j hj_s
      have hperm' : (rem'.flatten ++ unopened.flatten).Perm (rs.map Subtype.val) := by
        have h1 : (rem'.flatten ++ unopened.flatten).Perm
            (rem.flatten.erase r.val ++ unopened.flatten) :=
          List.Perm.append_right _ (flatten_set_erase_perm hi_rem hr_b)
        have h2 : (rem.flatten ++ unopened.flatten).erase r.val =
            rem.flatten.erase r.val ++ unopened.flatten :=
          List.erase_append_left unopened.flatten hrem
        have h3 : ((rem.flatten ++ unopened.flatten).erase r.val).Perm (rs.map Subtype.val) := by
          have h4 := hperm.erase r.val
          simpa [List.erase_cons_head] using h4
        rw [← h2] at h1
        exact h1.trans h3
      rcases exists_validSchedule_aux rs s' rem' unopened hlen' hsum' hunop hperm' with
        ⟨offStates, hvalid, hcost⟩
      refine ⟨s' :: offStates, ?_, ?_⟩
      · rw [Problem.validSchedule_cons]
        exact ⟨⟨some i, rfl⟩, hvalid⟩
      · rw [Problem.scheduleCost_cons]
        have hstep0 : (binPackingProblem C).stepCost s r s' = 0 := by
          simp [hs'_eq]
        rw [hstep0, zero_add]
        exact hcost
    · rcases List.mem_flatten.mp hun with ⟨b, hb_mem, hr_b⟩
      let s' := onlineInsert C r.val none s
      have hs'_eq : s' = s ++ [[r.val]] := onlineInsert_none_eq C r.val s
      let rem' := rem ++ [b.erase r.val]
      let unopened' := unopened.erase b
      have hlen' : rem'.length = s'.length := by simp [rem', hs'_eq, hlen]
      have hsum' : ∀ j (hj : j < s'.length), s'[j].sum + (rem'[j]'(by omega)).sum ≤ C := by
        intro j hj
        have hj_lt : j < s.length + 1 := by simpa [hs'_eq] using hj
        by_cases hjs : j < s.length
        · have hsj : s'[j] = s[j] := by simp [hs'_eq, List.getElem_append_left hjs]
          have hremj : rem'[j]'(by omega) = rem[j]'(by omega) := by
            simp [rem', List.getElem_append_left (show j < rem.length by omega)]
          rw [hsj, hremj]
          exact hsum j hjs
        · have hjeq : j = s.length := by omega
          subst hjeq
          have hsj : s'[s.length] = [r.val] := by simp [hs'_eq]
          have hremj : rem'[s.length]'(by omega) = b.erase r.val := by
            simp [rem', hlen]
          rw [hsj, hremj, List.sum_singleton]
          have herase := sum_erase_add hr_b
          have hb_sum := hunop b hb_mem
          omega
      have hunop' : ∀ b' ∈ unopened', b'.sum ≤ C :=
        fun b' hb' => hunop b' (List.mem_of_mem_erase hb')
      have hperm' : (rem'.flatten ++ unopened'.flatten).Perm (rs.map Subtype.val) := by
        have hun_perm : unopened.Perm (b :: unopened') := List.perm_cons_erase hb_mem
        have hflat_un : unopened.flatten.Perm (b ++ unopened'.flatten) := by
          simpa [List.flatten_cons] using hun_perm.flatten
        have h1 : (r.val :: (rem'.flatten ++ unopened'.flatten)).Perm
            (rem.flatten ++ unopened.flatten) := by
          have hrb : (r.val :: b.erase r.val).Perm b := (List.perm_cons_erase hr_b).symm
          have ha : (rem'.flatten ++ unopened'.flatten).Perm
              (rem.flatten ++ (b.erase r.val ++ unopened'.flatten)) := by
            simp [rem', List.flatten_append, List.append_assoc]
          have hb1 : (r.val :: (rem.flatten ++ (b.erase r.val ++ unopened'.flatten))).Perm
              (rem.flatten ++ (r.val :: (b.erase r.val ++ unopened'.flatten))) :=
            List.perm_middle.symm
          have hb2 : (rem.flatten ++ (r.val :: (b.erase r.val ++ unopened'.flatten))).Perm
              (rem.flatten ++ (b ++ unopened'.flatten)) := by
            refine List.Perm.append_left _ ?_
            simpa [List.cons_append] using List.Perm.append_right unopened'.flatten hrb
          exact ((List.perm_cons r.val).mpr ha).trans
            (hb1.trans (hb2.trans (List.Perm.append_left _ hflat_un.symm)))
        exact (List.perm_cons r.val).mp (h1.trans hperm)
      rcases exists_validSchedule_aux rs s' rem' unopened' hlen' hsum' hunop' hperm' with
        ⟨offStates, hvalid, hcost⟩
      refine ⟨s' :: offStates, ?_, ?_⟩
      · rw [Problem.validSchedule_cons]
        exact ⟨⟨none, rfl⟩, hvalid⟩
      · rw [Problem.scheduleCost_cons]
        have hstep1 : (binPackingProblem C).stepCost s r s' = 1 := by
          simp [hs'_eq]
        have hlen_un : unopened'.length + 1 = unopened.length := by
          have h1 := (List.perm_cons_erase hb_mem).length_eq
          simp only [List.length_cons] at h1
          dsimp only [unopened']
          omega
        rw [hstep1]
        omega

/-- Every offline bin packing `Q` of `reqs.map Subtype.val` realizes a valid schedule of
`binPackingProblem C` starting from `[]` with schedule cost at most `Q.length`. -/
theorem exists_validSchedule_of_isPacking {C : ℕ}
    {reqs : List (binPackingProblem C).Req} {Q : List (List ℕ)}
    (hQ : IsPacking C (reqs.map Subtype.val) Q) :
    ∃ offStates,
      (binPackingProblem C).ValidSchedule [] reqs offStates ∧
      (binPackingProblem C).scheduleCost [] reqs offStates ≤ Q.length :=
  exists_validSchedule_aux reqs [] [] Q rfl (by intro _ hi; simp at hi) hQ.sum_le
    (by simpa using hQ.perm)

/-- Convert an `OnlinePacker C` into a canonical `DetStrategy (binPackingProblem C)`. -/
@[expose] def OnlinePacker.toDetStrategy {C : ℕ} (A : OnlinePacker C) :
    DetStrategy (binPackingProblem C) where
  Mem := List ℕ × List (List ℕ)
  ValidMem _ := True
  project m := m.2
  init bins := ([], bins)
  step m r := (m.1 ++ [r.val], onlineInsert C r.val (A.place m.1 m.2 r.val) m.2)
  valid_init _ := ⟨trivial, rfl⟩
  valid_step {m} r _ := ⟨trivial, ⟨A.place m.1 m.2 r.val, rfl⟩⟩

private theorem toDetStrategy_runMem {C : ℕ} (A : OnlinePacker C)
    (hist : List ℕ) (bins : List (List ℕ)) (reqs : List (binPackingProblem C).Req) :
    (A.toDetStrategy.runMem (hist, bins) reqs).2 =
      A.runFrom hist bins (reqs.map Subtype.val) := by
  induction reqs generalizing hist bins with
  | nil => rfl
  | cons r rs ih =>
    simpa [DetStrategy.runMem, OnlinePacker.toDetStrategy, OnlinePacker.runFrom] using
      ih (hist ++ [r.val]) (onlineInsert C r.val (A.place hist bins r.val) bins)

/-- Exact final-state fidelity of `OnlinePacker.toDetStrategy`. -/
theorem OnlinePacker.toDetStrategy_finalState {C : ℕ} (A : OnlinePacker C)
    (reqs : List (binPackingProblem C).Req) :
    (binPackingProblem C).finalState [] (A.toDetStrategy.states [] reqs) =
      A.run (reqs.map Subtype.val) := by
  have h := A.toDetStrategy.finalState_statesFrom (A.toDetStrategy.init []) reqs
  simpa [DetStrategy.states, OnlinePacker.toDetStrategy, OnlinePacker.run] using
    h.trans (toDetStrategy_runMem A [] [] reqs)

/-- Exact cost fidelity of `OnlinePacker.toDetStrategy`: strategy cost equals the number of bins
opened by `A.run`. -/
theorem OnlinePacker.toDetStrategy_cost {C : ℕ} (A : OnlinePacker C)
    (reqs : List (binPackingProblem C).Req) :
    A.toDetStrategy.cost [] reqs = (A.run (reqs.map Subtype.val)).length := by
  have hvalid : (binPackingProblem C).ValidSchedule [] reqs (A.toDetStrategy.states [] reqs) :=
    A.toDetStrategy.validSchedule_states rfl reqs
  have hcost := scheduleCost_binPackingProblem [] reqs (A.toDetStrategy.states [] reqs) hvalid
  rw [A.toDetStrategy_finalState reqs] at hcost
  simpa [DetStrategy.cost, DetStrategy.states] using hcost

/-- Computably locate the bin index modified by a single `onlineInsert` step (returning `none`
when a new bin is opened). -/
@[expose] def findInsertedBin : List (List ℕ) → List (List ℕ) → Option ℕ
  | [], _ => none
  | _, [] => none
  | b :: bs, b' :: bs' =>
      if b = b' then (findInsertedBin bs bs').map (· + 1) else some 0

private theorem onlineInsert_map_succ (C a : ℕ) (o : Option ℕ) (b : List ℕ)
    (bs : List (List ℕ)) :
    onlineInsert C a (o.map (· + 1)) (b :: bs) = b :: onlineInsert C a o bs := by
  cases o <;> rfl

/-- `findInsertedBin` recovers an exact `onlineInsert` choice for every valid bin-packing step. -/
theorem onlineInsert_findInsertedBin (C a : ℕ) (o : Option ℕ) (bins : List (List ℕ)) :
    onlineInsert C a (findInsertedBin bins (onlineInsert C a o bins)) bins =
      onlineInsert C a o bins := by
  induction bins generalizing o with
  | nil =>
    cases o <;> rfl
  | cons b bs ih =>
    cases o with
    | none =>
      simp only [onlineInsert, findInsertedBin, ↓reduceIte, onlineInsert_map_succ]
      rw [ih none]
    | some n =>
      cases n with
      | zero =>
        simp only [onlineInsert]
        split_ifs with hfit
        · have hne : b ≠ b ++ [a] := by
            intro h
            have hlen := congrArg List.length h
            simp at hlen
          simp [findInsertedBin, hne, onlineInsert, hfit]
        · simp only [findInsertedBin, ↓reduceIte, onlineInsert_map_succ]
          rw [ih none]
      | succ m =>
        simp only [onlineInsert, findInsertedBin, ↓reduceIte, onlineInsert_map_succ]
        rw [ih (some m)]

/-- Computably convert a canonical `DetStrategy (binPackingProblem C)` into an `OnlinePacker C`
with zero choice axioms. -/
@[expose] def DetStrategy.toOnlinePacker {C : ℕ}
    (S : DetStrategy (binPackingProblem C)) : OnlinePacker C where
  place hist bins a :=
    if h : a ≤ C then
      let m := hist.foldl (fun acc x => if hx : x ≤ C then S.step acc ⟨x, hx⟩ else acc) (S.init [])
      findInsertedBin bins (S.project (S.step m ⟨a, h⟩))
    else
      none

private theorem foldl_replay_eq_runMem {C : ℕ} (S : DetStrategy (binPackingProblem C))
    (m : S.Mem) (reqs : List (binPackingProblem C).Req) :
    (reqs.map Subtype.val).foldl
      (fun acc x => if hx : x ≤ C then S.step acc ⟨x, hx⟩ else acc) m =
      S.runMem m reqs := by
  induction reqs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.foldl_cons, DetStrategy.runMem, r.property, ↓reduceDIte]
    exact ih (S.step m r)

private theorem toOnlinePacker_runFrom {C : ℕ} (S : DetStrategy (binPackingProblem C))
    (pref reqs : List (binPackingProblem C).Req)
    (hm : S.ValidMem (S.runMem (S.init []) pref)) :
    (DetStrategy.toOnlinePacker S).runFrom (pref.map Subtype.val)
      (S.project (S.runMem (S.init []) pref)) (reqs.map Subtype.val) =
      (binPackingProblem C).finalState (S.project (S.runMem (S.init []) pref))
        (S.statesFrom (S.runMem (S.init []) pref) reqs) := by
  induction reqs generalizing pref with
  | nil =>
    simp [OnlinePacker.runFrom, DetStrategy.statesFrom, Problem.finalState]
  | cons r rs ih =>
    have hstep := S.valid_step r hm
    rcases hstep.2 with ⟨o, ho⟩
    have hrun_append : S.runMem (S.init []) (pref ++ [r]) =
        S.step (S.runMem (S.init []) pref) r := by
      clear ih hstep o ho hm
      generalize S.init [] = m₀
      induction pref generalizing m₀ with
      | nil => rfl
      | cons p ps ihp => exact ihp (S.step m₀ p)
    have hplace :
        onlineInsert C r.val
          ((DetStrategy.toOnlinePacker S).place (pref.map Subtype.val)
            (S.project (S.runMem (S.init []) pref)) r.val)
          (S.project (S.runMem (S.init []) pref)) =
        S.project (S.step (S.runMem (S.init []) pref) r) := by
      simp only [DetStrategy.toOnlinePacker, r.property, ↓reduceDIte,
        foldl_replay_eq_runMem, ho]
      exact onlineInsert_findInsertedBin C r.val o (S.project (S.runMem (S.init []) pref))
    simp only [List.map_cons, OnlinePacker.runFrom, DetStrategy.statesFrom]
    rw [hplace]
    have hpref_map : pref.map Subtype.val ++ [r.val] = (pref ++ [r]).map Subtype.val := by
      simp
    rw [hpref_map, ← hrun_append]
    exact ih (pref ++ [r]) (by rw [hrun_append]; exact hstep.1)

/-- Exact final-state fidelity of `DetStrategy.toOnlinePacker`. -/
theorem DetStrategy.toOnlinePacker_run {C : ℕ} (S : DetStrategy (binPackingProblem C))
    (reqs : List (binPackingProblem C).Req) :
    (DetStrategy.toOnlinePacker S).run (reqs.map Subtype.val) =
      (binPackingProblem C).finalState [] (S.states [] reqs) := by
  rcases S.valid_init (rfl : (binPackingProblem C).ValidInit []) with ⟨hmem, hproj⟩
  have h := toOnlinePacker_runFrom S [] reqs (by simpa [DetStrategy.runMem] using hmem)
  simpa [OnlinePacker.run, DetStrategy.runMem, DetStrategy.states, hproj] using h

/-- Exact cost fidelity of `DetStrategy.toOnlinePacker`: the packer's bin count equals the
strategy's cost. -/
theorem DetStrategy.toOnlinePacker_run_length {C : ℕ} (S : DetStrategy (binPackingProblem C))
    (reqs : List (binPackingProblem C).Req) :
    ((DetStrategy.toOnlinePacker S).run (reqs.map Subtype.val)).length = S.cost [] reqs := by
  have hvalid : (binPackingProblem C).ValidSchedule [] reqs (S.states [] reqs) :=
    S.validSchedule_states rfl reqs
  have hcost := scheduleCost_binPackingProblem [] reqs (S.states [] reqs) hvalid
  rw [← DetStrategy.toOnlinePacker_run S reqs] at hcost
  simpa [DetStrategy.cost, DetStrategy.states] using hcost.symm

/-- Positive non-vacuity witness: `firstFitPacker C` yields a `2`-competitive deterministic
strategy (with additive constant `0`) for `binPackingProblem C`. -/
theorem firstFitPacker_toDetStrategy_isCompetitive_two (C : ℕ) :
    (firstFitPacker C).toDetStrategy.IsCompetitive 2 0 := by
  intro s₀ hs₀ reqs offStates hvalid
  cases hs₀
  rw [(firstFitPacker C).toDetStrategy_cost reqs, run_firstFitPacker]
  have hpack := isPacking_finalState_of_validSchedule hvalid
  have hcost := scheduleCost_binPackingProblem [] reqs offStates hvalid
  simp only [List.length_nil, add_zero] at hcost
  rw [hcost]
  cases reqs with
  | nil =>
    simp [firstFit]
  | cons r rs =>
    have hlt := length_firstFit_lt hpack (by simp)
    omega

private def liftReqs {C : ℕ} : (l : List ℕ) → (∀ x ∈ l, x ≤ C) → List (binPackingProblem C).Req
  | [], _ => []
  | a :: t, h =>
      ⟨a, h a (by simp)⟩ :: liftReqs t (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem map_val_liftReqs {C : ℕ} (l : List ℕ) (h : ∀ x ∈ l, x ≤ C) :
    (liftReqs l h).map Subtype.val = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [liftReqs, List.map_cons, ih]

private theorem detStrategy_ratio_violation_of_packer {C a b c : ℕ}
    (S : DetStrategy (binPackingProblem C))
    (h : ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * ((DetStrategy.toOnlinePacker S).run l).length) :
    ∃ reqs offStates,
      (binPackingProblem C).ValidSchedule [] reqs offStates ∧
      a * (binPackingProblem C).scheduleCost [] reqs offStates + c < b * S.cost [] reqs := by
  rcases h with ⟨l, Q, hQ, hle, _, hstrict⟩
  let reqs := liftReqs l hle
  have hmap : reqs.map Subtype.val = l := map_val_liftReqs l hle
  have hQ' : IsPacking C (reqs.map Subtype.val) Q := by simpa [hmap] using hQ
  rcases exists_validSchedule_of_isPacking hQ' with ⟨offStates, hvalid, hcost_le⟩
  refine ⟨reqs, offStates, hvalid, ?_⟩
  have hrun : ((DetStrategy.toOnlinePacker S).run l).length = S.cost [] reqs := by
    rw [← hmap]
    exact DetStrategy.toOnlinePacker_run_length S reqs
  rw [hrun] at hstrict
  have hmul : a * (binPackingProblem C).scheduleCost [] reqs offStates ≤ a * Q.length :=
    Nat.mul_le_mul_left a hcost_le
  omega

/-- General `k`-phase Sylvester ratio violation transferred onto `DetStrategy` at minimal
capacity `sylvesterCap k`. -/
theorem DetStrategy.exists_ratio_violation_of_lt_sylvester {k : ℕ} (hk : 1 ≤ k)
    (S : DetStrategy (binPackingProblem (sylvesterCap k))) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) (c : ℕ) :
    ∃ reqs offStates,
      (binPackingProblem (sylvesterCap k)).ValidSchedule [] reqs offStates ∧
      a * (binPackingProblem (sylvesterCap k)).scheduleCost [] reqs offStates + c <
        b * S.cost [] reqs :=
  detStrategy_ratio_violation_of_packer S
    ((DetStrategy.toOnlinePacker S).exists_ratio_violation_of_lt_sylvester hk hab c)

/-- General `k`-phase Sylvester ratio violation transferred onto `DetStrategy` for every integer
capacity `C ≥ k * sylvesterPred k`. -/
theorem DetStrategy.exists_ratio_violation_sylvester_of_ge_cap {k C : ℕ} (hk : 1 ≤ k)
    (hC : k * sylvesterPred k ≤ C) (S : DetStrategy (binPackingProblem C)) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) (c : ℕ) :
    ∃ reqs offStates,
      (binPackingProblem C).ValidSchedule [] reqs offStates ∧
      a * (binPackingProblem C).scheduleCost [] reqs offStates + c < b * S.cost [] reqs :=
  detStrategy_ratio_violation_of_packer S
    ((DetStrategy.toOnlinePacker S).exists_ratio_violation_sylvester_of_ge_cap hk hC hab c)

/-- Brown–Liang (`> 1.536`) ratio violation for any `DetStrategy (binPackingProblem 1805)`. -/
theorem DetStrategy.exists_ratio_violation_gt_1536
    (S : DetStrategy (binPackingProblem 1805)) {a b : ℕ}
    (hab : 1000 * a ≤ 1536 * b) (hb : 0 < b) (c : ℕ) :
    ∃ reqs offStates,
      (binPackingProblem 1805).ValidSchedule [] reqs offStates ∧
      a * (binPackingProblem 1805).scheduleCost [] reqs offStates + c < b * S.cost [] reqs :=
  detStrategy_ratio_violation_of_packer S
    ((DetStrategy.toOnlinePacker S).exists_ratio_violation_gt_1536 hab hb c)

/-- van Vliet (`> 1.5401`) ratio violation for any `DetStrategy (binPackingProblem 3263441)`. -/
theorem DetStrategy.exists_ratio_violation_gt_15401
    (S : DetStrategy (binPackingProblem 3263441)) {a b : ℕ}
    (hab : 10000 * a ≤ 15401 * b) (hb : 0 < b) (c : ℕ) :
    ∃ reqs offStates,
      (binPackingProblem 3263441).ValidSchedule [] reqs offStates ∧
      a * (binPackingProblem 3263441).scheduleCost [] reqs offStates + c < b * S.cost [] reqs :=
  detStrategy_ratio_violation_of_packer S
    ((DetStrategy.toOnlinePacker S).exists_ratio_violation_gt_15401 hab hb c)

/-- Six-phase van Vliet (`> 1.5401474`) ratio violation for any
`DetStrategy (binPackingProblem 10650056950805)`. -/
theorem DetStrategy.exists_ratio_violation_gt_15401474
    (S : DetStrategy (binPackingProblem 10650056950805)) {a b : ℕ}
    (hab : 10000000 * a ≤ 15401474 * b) (hb : 0 < b) (c : ℕ) :
    ∃ reqs offStates,
      (binPackingProblem 10650056950805).ValidSchedule [] reqs offStates ∧
      a * (binPackingProblem 10650056950805).scheduleCost [] reqs offStates + c <
        b * S.cost [] reqs :=
  detStrategy_ratio_violation_of_packer S
    ((DetStrategy.toOnlinePacker S).exists_ratio_violation_gt_15401474 hab hb c)

/-- Arbitrary-capacity van Vliet (`> 1.5401`) ratio violation for any
`DetStrategy (binPackingProblem C)` with `C ≥ 16317210`. -/
theorem DetStrategy.exists_ratio_violation_gt_15401_of_ge {C : ℕ} (hC : 16317210 ≤ C)
    (S : DetStrategy (binPackingProblem C)) {a b : ℕ}
    (hab : 10000 * a ≤ 15401 * b) (hb : 0 < b) (c : ℕ) :
    ∃ reqs offStates,
      (binPackingProblem C).ValidSchedule [] reqs offStates ∧
      a * (binPackingProblem C).scheduleCost [] reqs offStates + c < b * S.cost [] reqs :=
  detStrategy_ratio_violation_of_packer S
    ((DetStrategy.toOnlinePacker S).exists_ratio_violation_gt_15401_of_ge hC hab hb c)

private theorem sum_le_of_all_sub_one {C : ℕ} (hC : 3 ≤ C) {b : List ℕ}
    (hb : b.sum ≤ C) (hall : ∀ x ∈ b, x = 1 ∨ x = C - 1) :
    b.sum ≤ (C - 1) + if b.any (· == 1) then 1 else 0 := by
  by_cases h1 : b.any (· == 1) = true
  · simp only [h1, ↓reduceIte]
    omega
  · have hno1 : ∀ x ∈ b, x = C - 1 := by
      intro x hx
      rcases hall x hx with rfl | hsub
      · exfalso
        apply h1
        rw [List.any_eq_true]
        exact ⟨1, hx, by simp⟩
      · exact hsub
    have hsum_eq : b.sum = b.length * (C - 1) := by
      clear hb h1 hall
      induction b with
      | nil => simp
      | cons a as ih =>
        have ha : a = C - 1 := hno1 a List.mem_cons_self
        have has := ih fun x hx => hno1 x (List.mem_cons_of_mem a hx)
        simp only [List.sum_cons, List.length_cons, ha, has, Nat.succ_mul]
        omega
    have hlen : b.length ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ b.length := by omega
      have hge : 2 * (C - 1) ≤ b.length * (C - 1) := Nat.mul_le_mul_right (C - 1) h2
      omega
    have hfalse : b.any (· == 1) = false := Bool.eq_false_iff.mpr h1
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [hsum_eq]
    have hle : b.length * (C - 1) ≤ 1 * (C - 1) := Nat.mul_le_mul_right (C - 1) hlen
    omega

private theorem sum_bins_le_add_countP {C : ℕ} (hC : 3 ≤ C) (bins : List (List ℕ))
    (hsum : ∀ b ∈ bins, b.sum ≤ C) (hall : ∀ b ∈ bins, ∀ x ∈ b, x = 1 ∨ x = C - 1) :
    (bins.map List.sum).sum ≤
      (C - 1) * bins.length + bins.countP (fun b => b.any (· == 1)) := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
    have hb := sum_le_of_all_sub_one hC (hsum b List.mem_cons_self)
      (hall b List.mem_cons_self)
    have hbs := ih (fun x hx => hsum x (List.mem_cons_of_mem b hx))
      (fun x hx => hall x (List.mem_cons_of_mem b hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons, Nat.mul_succ]
    cases h1 : b.any (· == 1) <;> simp [h1] at hb ⊢ <;> omega

private theorem flatten_replicate_pair_perm (n a b : ℕ) :
    (List.replicate n [a, b]).flatten.Perm (List.replicate n a ++ List.replicate n b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append]
    exact ((ih.cons b).cons a).trans (List.perm_middle.symm.cons a)

private theorem twoPhase_weighted_bound {C : ℕ} (hC : 3 ≤ C) (A : OnlinePacker C) (r : ℕ) :
    C * C * r ≤
      (A.run (List.replicate (C * r) 1)).length +
      (C - 1) * (A.run (List.replicate (C * r) 1 ++ List.replicate (C * r) (C - 1))).length := by
  let l₁ : List ℕ := List.replicate (C * r) 1
  let l₂ : List ℕ := List.replicate (C * r) (C - 1)
  have hl₁₂_le : ∀ a ∈ l₁ ++ l₂, a ≤ C := by
    intro a ha
    rw [List.mem_append] at ha
    rcases ha with h1 | h2
    · simp only [l₁, List.mem_replicate] at h1
      omega
    · simp only [l₂, List.mem_replicate] at h2
      omega
  have hrun_pack : IsPacking C (l₁ ++ l₂) (A.run (l₁ ++ l₂)) := A.isPacking_run hl₁₂_le
  have hall : ∀ bin ∈ A.run (l₁ ++ l₂), ∀ x ∈ bin, x = 1 ∨ x = C - 1 := by
    intro bin hbin x hx
    have hx_flat : x ∈ (A.run (l₁ ++ l₂)).flatten := List.mem_flatten.mpr ⟨bin, hbin, hx⟩
    have hx_l : x ∈ l₁ ++ l₂ := hrun_pack.perm.subset hx_flat
    rw [List.mem_append] at hx_l
    rcases hx_l with h1 | h2
    · left
      exact (List.mem_replicate.mp h1).2
    · right
      exact (List.mem_replicate.mp h2).2
  have htot_sum : (l₁ ++ l₂).sum = C * C * r := by
    simp only [l₁, l₂, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
    have hmul : C * r + C * r * (C - 1) = C * r * (1 + (C - 1)) := by ring
    rw [hmul, show 1 + (C - 1) = C by omega]
    ring
  have hsum_bd := sum_bins_le_add_countP hC (A.run (l₁ ++ l₂)) hrun_pack.sum_le hall
  rw [← hrun_pack.sum_eq, htot_sum] at hsum_bd
  have hcount : (A.run (l₁ ++ l₂)).countP (fun bin => bin.any (· == 1)) ≤ (A.run l₁).length := by
    rw [A.run_append, A.countP_any_runFrom]
    · exact List.countP_le_length
    · intro a ha
      have ha_eq : a = C - 1 := (List.mem_replicate.mp ha).2
      exact beq_false_of_ne (by omega)
  dsimp only [l₁, l₂] at hsum_bd hcount
  omega

private theorem twoPhase_packings {C : ℕ} (hC : 3 ≤ C) (r : ℕ) :
    let l₁ : List ℕ := List.replicate (C * r) 1
    let l₂ : List ℕ := List.replicate (C * r) (C - 1)
    (∀ a ∈ l₁, a ≤ C) ∧
    (∀ a ∈ l₁ ++ l₂, a ≤ C) ∧
    IsPacking C l₁ (List.replicate r (List.replicate C 1)) ∧
    IsPacking C (l₁ ++ l₂) (List.replicate (C * r) [1, C - 1]) := by
  intro l₁ l₂
  have hl₁_le : ∀ a ∈ l₁, a ≤ C := by
    intro a ha
    simp only [l₁, List.mem_replicate] at ha
    omega
  have hl₁₂_le : ∀ a ∈ l₁ ++ l₂, a ≤ C := by
    intro a ha
    rw [List.mem_append] at ha
    rcases ha with h1 | h2
    · exact hl₁_le a h1
    · simp only [l₂, List.mem_replicate] at h2
      omega
  refine ⟨hl₁_le, hl₁₂_le, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simp only [l₁, List.flatten_replicate_replicate, Nat.mul_comm]
      exact List.Perm.refl _
    · intro bin hbin
      simp only [List.mem_replicate] at hbin
      rcases hbin with ⟨_, rfl⟩
      simp
  · refine ⟨flatten_replicate_pair_perm (C * r) 1 (C - 1), ?_⟩
    intro bin hbin
    simp only [List.mem_replicate] at hbin
    rcases hbin with ⟨_, rfl⟩
    simp only [List.sum_cons, List.sum_nil]
    omega

/-- Sharp deterministic non-1-competitiveness: for every bin capacity `C ≥ 3` and every additive
constant `b`, no deterministic online bin-packing strategy `S : DetStrategy (binPackingProblem C)`
is `1`-competitive (sharp because capacities `C ≤ 2` admit exact `1`-competitive online packing). -/
theorem DetStrategy.not_isCompetitive_one_of_ge_three {C : ℕ} (hC : 3 ≤ C)
    (S : DetStrategy (binPackingProblem C)) (b : ℕ) :
    ¬ S.IsCompetitive 1 b := by
  intro hcomp
  let r := C * b + 1
  let l₁ : List ℕ := List.replicate (C * r) 1
  let l₂ : List ℕ := List.replicate (C * r) (C - 1)
  rcases twoPhase_packings hC r with ⟨hl₁_le, hl₁₂_le, hpack₁, hpack₂⟩
  let reqs₁ := liftReqs l₁ hl₁_le
  let reqs₂ := liftReqs (l₁ ++ l₂) hl₁₂_le
  have hmap₁ : reqs₁.map Subtype.val = l₁ := map_val_liftReqs l₁ hl₁_le
  have hmap₂ : reqs₂.map Subtype.val = l₁ ++ l₂ := map_val_liftReqs (l₁ ++ l₂) hl₁₂_le
  rcases exists_validSchedule_of_isPacking
      (by rwa [hmap₁] : IsPacking C (reqs₁.map Subtype.val) _) with ⟨off₁, hval₁, hcost₁⟩
  rcases exists_validSchedule_of_isPacking
      (by rwa [hmap₂] : IsPacking C (reqs₂.map Subtype.val) _) with ⟨off₂, hval₂, hcost₂⟩
  have hS₁ : ((DetStrategy.toOnlinePacker S).run l₁).length ≤ r + b := by
    have hbd := hcomp [] rfl reqs₁ off₁ hval₁
    rw [← DetStrategy.toOnlinePacker_run_length S reqs₁, hmap₁] at hbd
    simp only [List.length_replicate, one_mul] at hcost₁ hbd
    omega
  have hS₂ : ((DetStrategy.toOnlinePacker S).run (l₁ ++ l₂)).length ≤ C * r + b := by
    have hbd := hcomp [] rfl reqs₂ off₂ hval₂
    rw [← DetStrategy.toOnlinePacker_run_length S reqs₂, hmap₂] at hbd
    simp only [List.length_replicate, one_mul] at hcost₂ hbd
    omega
  have hwt := twoPhase_weighted_bound hC (DetStrategy.toOnlinePacker S) r
  have hmul : (C - 1) * ((DetStrategy.toOnlinePacker S).run (l₁ ++ l₂)).length ≤
      (C - 1) * (C * r + b) :=
    Nat.mul_le_mul_left (C - 1) hS₂
  have hsub : (r + b) + (C - 1) * (C * r + b) + (C - 1) * r = C * C * r + C * b := by
    cases C with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  dsimp only [l₁, l₂] at hS₁ hS₂ hmul
  have hcr : (C - 1) * r ≤ C * b := by omega
  have h2r : 2 * r ≤ (C - 1) * r := Nat.mul_le_mul_right r (by omega)
  have hr_eq : r = C * b + 1 := rfl
  omega

/-- Alias for `DetStrategy.not_isCompetitive_one_of_ge_three`. -/
theorem DetStrategy.not_isCompetitive_one {C : ℕ} (hC : 3 ≤ C)
    (S : DetStrategy (binPackingProblem C)) (b : ℕ) :
    ¬ S.IsCompetitive 1 b :=
  DetStrategy.not_isCompetitive_one_of_ge_three hC S b

/-! ### 6. Randomized Online Bin Packing Lower Bounds (Yao Minimax Lift) -/

private theorem profile_rand_not_isCompetitive {k C : ℕ} {sz : ℕ → ℕ}
    (hk : 1 ≤ k) (P : SylvesterProfile k C sz) (μ : RandStrategy (binPackingProblem C))
    {a b : ℕ} (hab : sylvesterDen k * a < sylvesterNum k * b) {c_add : ENNReal}
    (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add := by
  intro hcomp
  have hb_pos : 0 < b := by
    by_contra hb0
    have hb_eq : b = 0 := by omega
    rw [hb_eq, mul_zero] at hab
    omega
  have hb_ne_zero : (b : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb_pos)
  have hb_ne_top : (b : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top b
  let W : ℕ := ∑ p ∈ Finset.range k, sylvesterPhaseMult k p
  have hadd_ne_top : ((b * W : ℕ) : ENNReal) * c_add ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top (b * W)) hc
  obtain ⟨r, hr⟩ := ENNReal.exists_nat_gt hadd_ne_top
  let reqs : ℕ → List (binPackingProblem C).Req := fun p =>
    liftReqs (profilePrefix k sz r p) (fun x hx => le_cap_of_mem_profilePrefix P hx)
  have hmap : ∀ p, (reqs p).map Subtype.val = profilePrefix k sz r p :=
    fun p => map_val_liftReqs _ _
  have hexp_bound :
      ((sylvesterNum k * r : ℕ) : ENNReal) ≤
        ∑ p ∈ Finset.range k, (sylvesterPhaseMult k p : ENNReal) * μ.expectedCost [] (reqs p) := by
    have hdet : ∀ S : DetStrategy (binPackingProblem C),
        μ S * ((sylvesterNum k * r : ℕ) : ENNReal) ≤
          ∑ p ∈ Finset.range k,
            (sylvesterPhaseMult k p : ENNReal) * (μ S * (S.cost [] (reqs p) : ENNReal)) := by
      intro S
      have hlin := profile_sum_weight_le_run hk P (DetStrategy.toOnlinePacker S) r
      have hnum : sylvesterNum k * r ≤
          ∑ p ∈ Finset.range k, sylvesterPhaseMult k p * S.cost [] (reqs p) := by
        have h1 : sylvesterNum k * r =
            sylvesterPred (k - 1) * r * ∑ i ∈ Finset.range k, sylvesterIdxWeight k i := by
          unfold sylvesterNum
          ring
        rw [h1]
        refine le_trans hlin (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
        rw [← hmap p, DetStrategy.toOnlinePacker_run_length S (reqs p)]
      have hcast : ((sylvesterNum k * r : ℕ) : ENNReal) ≤
          ∑ p ∈ Finset.range k,
            (sylvesterPhaseMult k p : ENNReal) * (S.cost [] (reqs p) : ENNReal) := by
        simpa [Nat.cast_sum, Nat.cast_mul] using (Nat.cast_le (α := ENNReal)).mpr hnum
      calc
        μ S * ((sylvesterNum k * r : ℕ) : ENNReal)
            ≤ μ S * ∑ p ∈ Finset.range k,
                (sylvesterPhaseMult k p : ENNReal) * (S.cost [] (reqs p) : ENNReal) :=
              mul_le_mul_right hcast (μ S)
        _ = ∑ p ∈ Finset.range k,
              (sylvesterPhaseMult k p : ENNReal) * (μ S * (S.cost [] (reqs p) : ENNReal)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
    have htsum := tsum_le_tsum hdet
    rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul,
      Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)] at htsum
    refine le_trans htsum (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
    rw [ENNReal.tsum_mul_left]
    rfl
  have hphase_ub : ∀ p ∈ Finset.range k,
      μ.expectedCost [] (reqs p) ≤
        ((a : ENNReal) / (b : ENNReal)) * (sylvesterOptCount k r p : ENNReal) + c_add := by
    intro p hp
    have hpk : p < k := Finset.mem_range.mp hp
    have hpack : IsPacking C ((reqs p).map Subtype.val)
        (List.replicate (sylvesterOptCount k r p) (profileOptBin k sz p)) := by
      rw [hmap p]
      exact isPacking_profileOptPacking P hpk
    rcases exists_validSchedule_of_isPacking hpack with ⟨offStates, hvalid, hcost_le⟩
    have hle := hcomp [] rfl (reqs p) offStates hvalid
    simp only [List.length_replicate] at hcost_le
    refine le_trans hle (add_le_add_left ?_ _)
    exact mul_le_mul_right ((Nat.cast_le (α := ENNReal)).mpr hcost_le) _
  have hsum_ub :
      ∑ p ∈ Finset.range k, (sylvesterPhaseMult k p : ENNReal) * μ.expectedCost [] (reqs p) ≤
        ((a : ENNReal) / (b : ENNReal)) * ((sylvesterDen k * r : ℕ) : ENNReal) +
          (W : ENNReal) * c_add := by
    calc
      ∑ p ∈ Finset.range k, (sylvesterPhaseMult k p : ENNReal) * μ.expectedCost [] (reqs p)
          ≤ ∑ p ∈ Finset.range k, (sylvesterPhaseMult k p : ENNReal) *
              (((a : ENNReal) / (b : ENNReal)) * (sylvesterOptCount k r p : ENNReal) + c_add) :=
            Finset.sum_le_sum fun p hp => mul_le_mul_right (hphase_ub p hp) _
      _ = ((a : ENNReal) / (b : ENNReal)) *
            (∑ p ∈ Finset.range k,
              (sylvesterPhaseMult k p : ENNReal) * (sylvesterOptCount k r p : ENNReal)) +
            (∑ p ∈ Finset.range k, (sylvesterPhaseMult k p : ENNReal)) * c_add := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun p _ => by ring
      _ = ((a : ENNReal) / (b : ENNReal)) * ((sylvesterDen k * r : ℕ) : ENNReal) +
            (W : ENNReal) * c_add := by
          congr 1
          · congr 1
            have hden : ∑ p ∈ Finset.range k, sylvesterPhaseMult k p * sylvesterOptCount k r p =
                sylvesterDen k * r := by
              unfold sylvesterDen sylvesterOptCount
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => by ring
            rw [← hden, Nat.cast_sum]
            refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_mul]
          · simp [W]
  have hcomb : ((sylvesterNum k * r : ℕ) : ENNReal) ≤
      ((a : ENNReal) / (b : ENNReal)) * ((sylvesterDen k * r : ℕ) : ENNReal) +
        (W : ENNReal) * c_add :=
    le_trans hexp_bound hsum_ub
  have hmul_b : (b : ENNReal) * ((sylvesterNum k * r : ℕ) : ENNReal) ≤
      (b : ENNReal) * (((a : ENNReal) / (b : ENNReal)) * ((sylvesterDen k * r : ℕ) : ENNReal) +
        (W : ENNReal) * c_add) :=
    mul_le_mul_right hcomb (b : ENNReal)
  have hcancel : (b : ENNReal) * ((a : ENNReal) / (b : ENNReal)) = (a : ENNReal) :=
    ENNReal.mul_div_cancel hb_ne_zero hb_ne_top
  have hlhs_eq : (b : ENNReal) * ((sylvesterNum k * r : ℕ) : ENNReal) =
      ((sylvesterNum k * b * r : ℕ) : ENNReal) := by
    push_cast
    ring
  have hrhs_eq :
      (b : ENNReal) * (((a : ENNReal) / (b : ENNReal)) * ((sylvesterDen k * r : ℕ) : ENNReal) +
        (W : ENNReal) * c_add) =
      ((sylvesterDen k * a * r : ℕ) : ENNReal) + ((b * W : ℕ) : ENNReal) * c_add := by
    rw [mul_add, ← mul_assoc, hcancel, ← mul_assoc]
    push_cast
    ring
  rw [hlhs_eq, hrhs_eq] at hmul_b
  have hstrict : ((sylvesterDen k * a * r : ℕ) : ENNReal) + ((b * W : ℕ) : ENNReal) * c_add <
      ((sylvesterDen k * a * r + r : ℕ) : ENNReal) := by
    rw [Nat.cast_add]
    exact ENNReal.add_lt_add_left (ENNReal.natCast_ne_top _) hr
  have hlt : ((sylvesterNum k * b * r : ℕ) : ENNReal) <
      ((sylvesterDen k * a * r + r : ℕ) : ENNReal) :=
    lt_of_le_of_lt hmul_b hstrict
  have hnat : sylvesterNum k * b * r < sylvesterDen k * a * r + r :=
    (Nat.cast_lt (α := ENNReal)).mp hlt
  have hge : sylvesterDen k * a * r + r ≤ sylvesterNum k * b * r := by
    have hdiff : sylvesterDen k * a + 1 ≤ sylvesterNum k * b := hab
    have := Nat.mul_le_mul_right r hdiff
    linarith
  omega

/-- Randomized Yao-minimax `k`-phase Sylvester lower bound at minimal capacity `sylvesterCap k`:
no randomized strategy `μ : RandStrategy (binPackingProblem (sylvesterCap k))` is
`(a / b)`-competitive against an oblivious adversary for `a / b < sylvesterNum k / sylvesterDen k`
and finite additive constant `c_add ≠ ⊤`. -/
theorem RandStrategy.not_isCompetitive_of_lt_sylvester {k : ℕ} (hk : 1 ≤ k)
    (μ : RandStrategy (binPackingProblem (sylvesterCap k))) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add :=
  profile_rand_not_isCompetitive hk (minCapProfile hk) μ hab hc

/-- Randomized Yao-minimax `k`-phase Sylvester lower bound for arbitrary large capacity
`C ≥ k * sylvesterPred k`. -/
theorem RandStrategy.not_isCompetitive_sylvester_of_ge_cap {k C : ℕ} (hk : 1 ≤ k)
    (hC : k * sylvesterPred k ≤ C) (μ : RandStrategy (binPackingProblem C)) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add :=
  profile_rand_not_isCompetitive hk (largeCapProfile hk hC) μ hab hc

/-- Randomized 2-phase `(1, C - 1)` Yao-minimax lower bound for every bin capacity `C ≥ 3`:
no randomized strategy `μ : RandStrategy (binPackingProblem C)` is `(a / b)`-competitive against
an oblivious adversary for any `a / b < C² / (C * (C - 1) + 1)` and finite additive constant
`c_add ≠ ⊤`. -/
theorem RandStrategy.not_isCompetitive_of_lt_twoPhase {C : ℕ} (hC : 3 ≤ C)
    (μ : RandStrategy (binPackingProblem C)) {a b : ℕ}
    (hab : (C * (C - 1) + 1) * a < C * C * b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add := by
  intro hcomp
  have hb_pos : 0 < b := by
    by_contra hb0
    have hb_eq : b = 0 := by omega
    rw [hb_eq, mul_zero] at hab
    omega
  have hb_ne_zero : (b : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb_pos)
  have hb_ne_top : (b : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top b
  have hadd_ne_top : ((b * C : ℕ) : ENNReal) * c_add ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top (b * C)) hc
  obtain ⟨r, hr⟩ := ENNReal.exists_nat_gt hadd_ne_top
  let l₁ : List ℕ := List.replicate (C * r) 1
  let l₂ : List ℕ := List.replicate (C * r) (C - 1)
  rcases twoPhase_packings hC r with ⟨hl₁_le, hl₁₂_le, hpack₁, hpack₂⟩
  let reqs₁ := liftReqs l₁ hl₁_le
  let reqs₂ := liftReqs (l₁ ++ l₂) hl₁₂_le
  have hmap₁ : reqs₁.map Subtype.val = l₁ := map_val_liftReqs l₁ hl₁_le
  have hmap₂ : reqs₂.map Subtype.val = l₁ ++ l₂ := map_val_liftReqs (l₁ ++ l₂) hl₁₂_le
  have hexp_bound :
      ((C * C * r : ℕ) : ENNReal) ≤
        μ.expectedCost [] reqs₁ + ((C - 1 : ℕ) : ENNReal) * μ.expectedCost [] reqs₂ := by
    have hdet : ∀ S : DetStrategy (binPackingProblem C),
        μ S * ((C * C * r : ℕ) : ENNReal) ≤
          μ S * (S.cost [] reqs₁ : ENNReal) +
            ((C - 1 : ℕ) : ENNReal) * (μ S * (S.cost [] reqs₂ : ENNReal)) := by
      intro S
      have hwt := twoPhase_weighted_bound hC (DetStrategy.toOnlinePacker S) r
      dsimp only [l₁, l₂] at hmap₁ hmap₂
      rw [← hmap₂, DetStrategy.toOnlinePacker_run_length S reqs₂] at hwt
      rw [← hmap₁, DetStrategy.toOnlinePacker_run_length S reqs₁] at hwt
      have hcast : ((C * C * r : ℕ) : ENNReal) ≤
          (S.cost [] reqs₁ : ENNReal) +
            ((C - 1 : ℕ) : ENNReal) * (S.cost [] reqs₂ : ENNReal) := by
        simpa [Nat.cast_add, Nat.cast_mul] using (Nat.cast_le (α := ENNReal)).mpr hwt
      calc
        μ S * ((C * C * r : ℕ) : ENNReal)
            ≤ μ S * ((S.cost [] reqs₁ : ENNReal) +
                ((C - 1 : ℕ) : ENNReal) * (S.cost [] reqs₂ : ENNReal)) :=
              mul_le_mul_right hcast (μ S)
        _ = μ S * (S.cost [] reqs₁ : ENNReal) +
              ((C - 1 : ℕ) : ENNReal) * (μ S * (S.cost [] reqs₂ : ENNReal)) := by
            ring
    have htsum := tsum_le_tsum hdet
    rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul, tsum_add,
      ENNReal.tsum_mul_left] at htsum
    exact htsum
  rcases exists_validSchedule_of_isPacking
      (by rwa [hmap₁] : IsPacking C (reqs₁.map Subtype.val) _) with ⟨off₁, hval₁, hcost₁⟩
  rcases exists_validSchedule_of_isPacking
      (by rwa [hmap₂] : IsPacking C (reqs₂.map Subtype.val) _) with ⟨off₂, hval₂, hcost₂⟩
  simp only [List.length_replicate] at hcost₁ hcost₂
  have hub₁ : μ.expectedCost [] reqs₁ ≤ ((a : ENNReal) / (b : ENNReal)) * (r : ENNReal) + c_add :=
    le_trans (hcomp [] rfl reqs₁ off₁ hval₁)
      (add_le_add_left (mul_le_mul_right ((Nat.cast_le (α := ENNReal)).mpr hcost₁) _) _)
  have hub₂ : μ.expectedCost [] reqs₂ ≤
      ((a : ENNReal) / (b : ENNReal)) * ((C * r : ℕ) : ENNReal) + c_add :=
    le_trans (hcomp [] rfl reqs₂ off₂ hval₂)
      (add_le_add_left (mul_le_mul_right ((Nat.cast_le (α := ENNReal)).mpr hcost₂) _) _)
  have hcomb : ((C * C * r : ℕ) : ENNReal) ≤
      ((a : ENNReal) / (b : ENNReal)) * (((C * (C - 1) + 1) * r : ℕ) : ENNReal) +
        (C : ENNReal) * c_add := by
    have h1 : μ.expectedCost [] reqs₁ + ((C - 1 : ℕ) : ENNReal) * μ.expectedCost [] reqs₂ ≤
        (((a : ENNReal) / (b : ENNReal)) * (r : ENNReal) + c_add) +
          ((C - 1 : ℕ) : ENNReal) *
            (((a : ENNReal) / (b : ENNReal)) * ((C * r : ℕ) : ENNReal) + c_add) :=
      add_le_add hub₁ (mul_le_mul_right hub₂ _)
    have hC1 : (1 : ENNReal) + ((C - 1 : ℕ) : ENNReal) = (C : ENNReal) := by
      rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (C - 1) = C by omega]
    have heq :
        (((a : ENNReal) / (b : ENNReal)) * (r : ENNReal) + c_add) +
          ((C - 1 : ℕ) : ENNReal) *
            (((a : ENNReal) / (b : ENNReal)) * ((C * r : ℕ) : ENNReal) + c_add) =
        ((a : ENNReal) / (b : ENNReal)) * (((C * (C - 1) + 1) * r : ℕ) : ENNReal) +
          ((1 : ENNReal) + ((C - 1 : ℕ) : ENNReal)) * c_add := by
      push_cast
      ring
    rw [heq, hC1] at h1
    exact le_trans hexp_bound h1
  have hmul_b : (b : ENNReal) * ((C * C * r : ℕ) : ENNReal) ≤
      (b : ENNReal) * (((a : ENNReal) / (b : ENNReal)) * (((C * (C - 1) + 1) * r : ℕ) : ENNReal) +
        (C : ENNReal) * c_add) :=
    mul_le_mul_right hcomb (b : ENNReal)
  have hcancel : (b : ENNReal) * ((a : ENNReal) / (b : ENNReal)) = (a : ENNReal) :=
    ENNReal.mul_div_cancel hb_ne_zero hb_ne_top
  have hlhs_eq : (b : ENNReal) * ((C * C * r : ℕ) : ENNReal) =
      ((C * C * b * r : ℕ) : ENNReal) := by
    push_cast
    ring
  have hrhs_eq :
      (b : ENNReal) * (((a : ENNReal) / (b : ENNReal)) * (((C * (C - 1) + 1) * r : ℕ) : ENNReal) +
        (C : ENNReal) * c_add) =
      (((C * (C - 1) + 1) * a * r : ℕ) : ENNReal) + ((b * C : ℕ) : ENNReal) * c_add := by
    rw [mul_add, ← mul_assoc, hcancel, ← mul_assoc]
    push_cast
    ring
  rw [hlhs_eq, hrhs_eq] at hmul_b
  have hstrict : (((C * (C - 1) + 1) * a * r : ℕ) : ENNReal) + ((b * C : ℕ) : ENNReal) * c_add <
      (((C * (C - 1) + 1) * a * r + r : ℕ) : ENNReal) := by
    rw [Nat.cast_add]
    exact ENNReal.add_lt_add_left (ENNReal.natCast_ne_top _) hr
  have hnat : C * C * b * r < (C * (C - 1) + 1) * a * r + r :=
    (Nat.cast_lt (α := ENNReal)).mp (lt_of_le_of_lt hmul_b hstrict)
  have hge : (C * (C - 1) + 1) * a * r + r ≤ C * C * b * r := by
    have hdiff : (C * (C - 1) + 1) * a + 1 ≤ C * C * b := hab
    have := Nat.mul_le_mul_right r hdiff
    linarith
  omega

/-- Sharp randomized non-1-competitiveness: for every bin capacity `C ≥ 3` and every finite
additive constant `c_add ≠ ⊤`, no randomized strategy `μ : RandStrategy (binPackingProblem C)` is
`1`-competitive against an oblivious adversary. -/
theorem RandStrategy.not_isCompetitive_one_of_ge_three {C : ℕ} (hC : 3 ≤ C)
    (μ : RandStrategy (binPackingProblem C)) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive 1 c_add := by
  have hlt : (C * (C - 1) + 1) * 1 < C * C * 1 := by
    have hmul : C * (C - 1) + C = C * C := by
      cases C with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    omega
  have h := RandStrategy.not_isCompetitive_of_lt_twoPhase hC μ hlt hc
  simpa using h

private theorem rand_not_isCompetitive_of_cap_eq {k C : ℕ} (hC : sylvesterCap k = C)
    (hk : 1 ≤ k) (μ : RandStrategy (binPackingProblem C)) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add := by
  subst hC
  exact RandStrategy.not_isCompetitive_of_lt_sylvester hk μ hab hc

/-- Randomized Brown–Liang (`> 1.536`) lower bound at capacity `1805`: no randomized strategy
achieves competitive ratio `a / b ≤ 1.536` with any finite additive constant. -/
theorem RandStrategy.not_isCompetitive_gt_1536
    (μ : RandStrategy (binPackingProblem 1805)) {a b : ℕ}
    (hab : 1000 * a ≤ 1536 * b) (hb : 0 < b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add := by
  refine rand_not_isCompetitive_of_cap_eq sylvesterCap_four (by decide : 1 ≤ 4) μ ?_ hc
  rw [sylvesterNum_four, sylvesterDen_four]
  omega

/-- Randomized van Vliet (`> 1.5401`) lower bound at capacity `3263441`: no randomized strategy
achieves competitive ratio `a / b ≤ 1.5401` with any finite additive constant. -/
theorem RandStrategy.not_isCompetitive_gt_15401
    (μ : RandStrategy (binPackingProblem 3263441)) {a b : ℕ}
    (hab : 10000 * a ≤ 15401 * b) (hb : 0 < b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add := by
  refine rand_not_isCompetitive_of_cap_eq sylvesterCap_five (by decide : 1 ≤ 5) μ ?_ hc
  rw [sylvesterNum_five, sylvesterDen_five]
  omega

/-- Randomized six-phase van Vliet (`> 1.5401474`) lower bound at capacity `10650056950805`. -/
theorem RandStrategy.not_isCompetitive_gt_15401474
    (μ : RandStrategy (binPackingProblem 10650056950805)) {a b : ℕ}
    (hab : 10000000 * a ≤ 15401474 * b) (hb : 0 < b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add := by
  refine rand_not_isCompetitive_of_cap_eq sylvesterCap_six (by decide : 1 ≤ 6) μ ?_ hc
  rw [sylvesterNum_six, sylvesterDen_six]
  omega

/-- Arbitrary-capacity randomized van Vliet (`> 1.5401`) lower bound for every `C ≥ 16317210`. -/
theorem RandStrategy.not_isCompetitive_gt_15401_of_ge {C : ℕ} (hC : 16317210 ≤ C)
    (μ : RandStrategy (binPackingProblem C)) {a b : ℕ}
    (hab : 10000 * a ≤ 15401 * b) (hb : 0 < b) {c_add : ENNReal} (hc : c_add ≠ ⊤) :
    ¬ μ.IsCompetitive ((a : ENNReal) / (b : ENNReal)) c_add := by
  have hcap : 5 * sylvesterPred 5 ≤ C := by rw [sylvesterPred_five]; omega
  have hlt : sylvesterDen 5 * a < sylvesterNum 5 * b := by
    rw [sylvesterNum_five, sylvesterDen_five]
    omega
  exact RandStrategy.not_isCompetitive_sylvester_of_ge_cap (by decide : 1 ≤ 5) hcap μ hlt hc

end

end Cslib.Algorithms.Lean.BinPacking
