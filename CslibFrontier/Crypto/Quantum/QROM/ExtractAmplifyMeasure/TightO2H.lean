/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.SingleSidedO2H
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Double-Sided Extract-Amplify-Measure (`DSEAM-O2H`) Bounds

This module proves the parametric and tight `O(ε)` Double-Sided Extract-Amplify-Measure
(`DSEAM-O2H`) theorems inspired by Ge, Yang, and Yu ([GeYangYu2026], IACR ePrint 2026/2370;
metadata and abstract verified from `https://eprint.iacr.org/2026/2370`, raw PDF not inspected
locally and no internal theorem numbers or page locators attributed here) over the canonical
`Cslib.Crypto.QROM.QuantumOracleAlg` and `Cslib.Crypto.QROM.GamePlaying` interfaces:

1. **Parametric `R`-round Punctured-EAM O2H (`dseam_o2h_parametric_deterministic`,
   `dseam_o2h_parametric_standard`)**: for any amplification budget `R ≥ 1`, combining
   `sseam_o2h_deterministic_bilinear` with the randomized-round EAM amplitude amplification lower
   bound (`eamMRMProb_lower_bound`) yields
   `|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ max 1 (√q / R) · (2 P_find + 8 ε_EAM,MRM^G + 8 ε_EAM,MRM^H)`.
2. **Tight Constant-Factor `O(ε)` `DSEAM-O2H` (`dseam_o2h_tight_deterministic`,
   `dseam_o2h_tight_standard`, `advantage_dseam_o2h_tight_deterministic`,
   `advantage_dseam_o2h_tight`)**: instantiating `R = eamTightRounds q = Nat.sqrt q + 1` (or any
   `R` with `q ≤ R²`) eliminates both the square-root loss and the `q`-dependent loss completely,
   giving the tight linear bound
   `Game.advantage G_G G_H ≤ 2 P_find + 8 ε_EAM,MRM^G + 8 ε_EAM,MRM^H`
   with zero `q` factor and zero `√·` loss, lifting linearly to arbitrary `μ : PMF Ω`.
3. **Symmetric No-`P_find` Tight EAM-O2H (`dseam_o2h_symmetric_parametric_deterministic`,
   `dseam_o2h_symmetric_tight_deterministic`, `dseam_o2h_symmetric_tight_standard`,
   `advantage_dseam_o2h_symmetric_tight`)**: eliminates both `q` and `√·` directly from the
   coherent forward (`eamO2HProb`) and rewound (`eamMRMProb`) extractors without invoking
   `semiClassicalFindProb`.

## Main definitions

* `Cslib.Crypto.QROM.eamTightRounds`: canonical tight EAM amplification round count
  `Nat.sqrt q + 1`.
* `Cslib.Crypto.QROM.qromEamMRMProb`, `Cslib.Crypto.QROM.qromJointEamMRMProb`,
  `Cslib.Crypto.QROM.qromEamO2HProb`, `Cslib.Crypto.QROM.qromJointEamO2HProb`: `ℝ≥0` wrappers
  for amplified EAM extraction probabilities matching `GamePlaying.lean`.

## Main results

* `Cslib.Crypto.QROM.dseam_o2h_parametric_deterministic`,
  `Cslib.Crypto.QROM.dseam_o2h_tight_deterministic`,
  `Cslib.Crypto.QROM.dseam_o2h_tight_standard`: deterministic and probabilistic tight `O(ε)`
  `DSEAM-O2H` bounds eliminating both `√ε` and `q`-dependent loss.
* `Cslib.Crypto.QROM.dseam_o2h_symmetric_tight_deterministic`,
  `Cslib.Crypto.QROM.dseam_o2h_symmetric_tight_standard`: tight `O(ε)` symmetric EAM-O2H bounds
  without `semiClassicalFindProb`.
* `Cslib.Crypto.QROM.advantage_dseam_o2h_tight_deterministic`,
  `Cslib.Crypto.QROM.advantage_dseam_o2h_tight`,
  `Cslib.Crypto.QROM.advantage_dseam_o2h_symmetric_tight`: `Cslib.Crypto.Game.advantage` bridges
  for downstream QROM CCA reductions.

## References

* [J. Ge, K. Yang, Y. Yu, *Extract-Amplify-Measure: Single-Sided and Tight O2H with Applications
  to CCA Security in the Quantum Random Oracle Model*][GeYangYu2026], IACR ePrint 2026/2370
  (metadata and abstract verified; raw PDF not inspected locally).
* [G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum Amplitude Amplification and
  Estimation*][BrassardHoyerMoscaTapp2002], Contemporary Mathematics 305:53–74, 2002.
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Crypto Cslib.Quantum
open scoped BigOperators NNReal

/-! ### Canonical Tight Amplification Round Budget -/

/-- Canonical EAM amplification round count `Nat.sqrt q + 1`, satisfying `1 ≤ eamTightRounds q`
and `q ≤ (eamTightRounds q)²` for all `q : ℕ`. -/
@[expose] def eamTightRounds (q : ℕ) : ℕ :=
  Nat.sqrt q + 1

/-- `eamTightRounds q` is always at least `1`. -/
@[simp]
theorem one_le_eamTightRounds (q : ℕ) : 1 ≤ eamTightRounds q :=
  Nat.succ_le_succ (Nat.zero_le _)

scoped grind_pattern one_le_eamTightRounds => eamTightRounds q

/-- Every query count `q` satisfies `q ≤ (eamTightRounds q)²`. -/
theorem le_eamTightRounds_sq (q : ℕ) : q ≤ eamTightRounds q ^ 2 := by
  have hlt : q < (Nat.sqrt q + 1) * (Nat.sqrt q + 1) := Nat.lt_succ_sqrt q
  rw [eamTightRounds, sq]
  exact hlt.le

scoped grind_pattern le_eamTightRounds_sq => eamTightRounds q

/-! ### Parametric and Tight `O(ε)` Punctured `DSEAM-O2H` -/

section TightPuncturedDSEAM

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem abs_measureProb_sub_le_norm_sq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (G H : ι → α) (acc : Finset (ι × V × W)) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤ ‖A.init‖ ^ 2 := by
  have hG0 : 0 ≤ measureProb (A.run step G) acc := measureProb_nonneg _ _
  have hH0 : 0 ≤ measureProb (A.run step H) acc := measureProb_nonneg _ _
  have hG1 : measureProb (A.run step G) acc ≤ ‖A.init‖ ^ 2 :=
    (measureProb_le_measureProb_univ _ _).trans_eq (by rw [measureProb_univ, A.norm_run])
  have hH1 : measureProb (A.run step H) acc ≤ ‖A.init‖ ^ 2 :=
    (measureProb_le_measureProb_univ _ _).trans_eq (by rw [measureProb_univ, A.norm_run])
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Parametric `R`-round Punctured `DSEAM-O2H` (deterministic)**:
for any amplification budget `R ≥ 1` and query upper bound `A.queries ≤ q`,
`|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ max 1 (√q / R) · (2 P_find + 8 ε_EAM,MRM^G + 8 ε_EAM,MRM^H)`. -/
theorem dseam_o2h_parametric_deterministic
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (acc : Finset (ι × V × W))
    {q R : ℕ} (hq : A.queries ≤ q) (hR : 1 ≤ R) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      max 1 (Real.sqrt (q : ℝ) / (R : ℝ)) *
        (2 * semiClassicalFindProb step A H S +
          8 * eamMRMProb step A G acc S R + 8 * eamMRMProb step A H acc S R) := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hpf0 : 0 ≤ semiClassicalFindProb step A H S := semiClassicalFindProb_nonneg ..
  have hEG0 : 0 ≤ eamMRMProb step A G acc S R := eamMRMProb_nonneg ..
  have hEH0 : 0 ≤ eamMRMProb step A H acc S R := eamMRMProb_nonneg ..
  have hmax1 : (1 : ℝ) ≤ max 1 (Real.sqrt (q : ℝ) / (R : ℝ)) := le_max_left _ _
  have hmaxq : Real.sqrt (q : ℝ) / (R : ℝ) ≤ max 1 (Real.sqrt (q : ℝ) / (R : ℝ)) := le_max_right _ _
  by_cases hq0 : A.queries = 0
  · simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, hq0, runValue, sub_self, abs_zero]
    exact mul_nonneg (by linarith) (by linarith)
  · have hlbG := eamMRMProb_lower_bound step A hq0 G acc S hR
    have hlbH := eamMRMProb_lower_bound step A hq0 H acc S hR
    have htriv := abs_measureProb_sub_le_norm_sq step A G H acc
    have hsat (hle : |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
        2 * semiClassicalFindProb step A H S +
          8 * eamMRMProb step A G acc S R + 8 * eamMRMProb step A H acc S R) :
        |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
          max 1 (Real.sqrt (q : ℝ) / (R : ℝ)) *
            (2 * semiClassicalFindProb step A H S +
              8 * eamMRMProb step A G acc S R + 8 * eamMRMProb step A H acc S R) := by nlinarith
    by_cases hsatG : ‖A.init‖ ^ 2 ≤ (R : ℝ) ^ 2 * mrmTotalExtractProb step A G acc S
    · rw [min_eq_left hsatG] at hlbG; exact hsat (by linarith)
    · by_cases hsatH : ‖A.init‖ ^ 2 ≤ (R : ℝ) ^ 2 * mrmTotalExtractProb step A H acc S
      · rw [min_eq_left hsatH] at hlbH; exact hsat (by linarith)
      · push Not at hsatG hsatH
        rw [min_eq_right hsatG.le] at hlbG
        rw [min_eq_right hsatH.le] at hlbH
        have hbi := sseam_o2h_deterministic_bilinear step A hagree acc
        have hsqrt_le {x y : ℝ} (hy : 0 ≤ y) (hxy : (1 / 8 : ℝ) * ((R : ℝ) ^ 2 * x) ≤ y) :
            Real.sqrt x ≤ Real.sqrt (8 * y) / (R : ℝ) := by
          have h1 : x ≤ 8 * y / (R : ℝ) ^ 2 := by rw [le_div_iff₀ (pow_pos hRpos 2)]; linarith
          exact (Real.sqrt_le_sqrt h1).trans_eq
            (by rw [Real.sqrt_div (by positivity), Real.sqrt_sq hRpos.le])
        have hmG := hsqrt_le hEG0 hlbG
        have hmH := hsqrt_le hEH0 hlbH
        have ham {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
            2 * (Real.sqrt a * Real.sqrt b) ≤ a + b := by
          have h := two_mul_le_add_sq (Real.sqrt a) (Real.sqrt b)
          rwa [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc] at h
        have hamG := ham hpf0 (by positivity : 0 ≤ 8 * eamMRMProb step A G acc S R)
        have hamH := ham hpf0 (by positivity : 0 ≤ 8 * eamMRMProb step A H acc S R)
        have hqR : Real.sqrt (A.queries : ℝ) ≤ Real.sqrt (q : ℝ) :=
          Real.sqrt_le_sqrt (Nat.cast_le.mpr hq)
        have hstep1 :
            |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
              (Real.sqrt (q : ℝ) / (R : ℝ)) *
                (2 * Real.sqrt (semiClassicalFindProb step A H S) *
                  (Real.sqrt (8 * eamMRMProb step A G acc S R) +
                    Real.sqrt (8 * eamMRMProb step A H acc S R))) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hbi
          have hpf_s : 0 ≤ Real.sqrt (semiClassicalFindProb step A H S) := Real.sqrt_nonneg _
          have hsum_le :
              Real.sqrt (mrmTotalExtractProb step A G acc S) +
                  Real.sqrt (mrmTotalExtractProb step A H acc S) ≤
                (Real.sqrt (8 * eamMRMProb step A G acc S R) +
                  Real.sqrt (8 * eamMRMProb step A H acc S R)) / (R : ℝ) := by
            rw [add_div]; exact add_le_add hmG hmH
          have hprod :
              2 * (Real.sqrt (A.queries : ℝ) * Real.sqrt (semiClassicalFindProb step A H S)) *
                  (Real.sqrt (mrmTotalExtractProb step A G acc S) +
                    Real.sqrt (mrmTotalExtractProb step A H acc S)) ≤
                2 * (Real.sqrt (q : ℝ) * Real.sqrt (semiClassicalFindProb step A H S)) *
                  ((Real.sqrt (8 * eamMRMProb step A G acc S R) +
                    Real.sqrt (8 * eamMRMProb step A H acc S R)) / (R : ℝ)) := by
            gcongr
          calc
            |measureProb (A.run step G) acc - measureProb (A.run step H) acc|
                ≤ 2 * (Real.sqrt (A.queries : ℝ) * Real.sqrt (semiClassicalFindProb step A H S)) *
                    (Real.sqrt (mrmTotalExtractProb step A G acc S) +
                      Real.sqrt (mrmTotalExtractProb step A H acc S)) := by linarith
            _ ≤ 2 * (Real.sqrt (q : ℝ) * Real.sqrt (semiClassicalFindProb step A H S)) *
                  ((Real.sqrt (8 * eamMRMProb step A G acc S R) +
                    Real.sqrt (8 * eamMRMProb step A H acc S R)) / (R : ℝ)) := hprod
            _ = (Real.sqrt (q : ℝ) / (R : ℝ)) *
                  (2 * Real.sqrt (semiClassicalFindProb step A H S) *
                    (Real.sqrt (8 * eamMRMProb step A G acc S R) +
                      Real.sqrt (8 * eamMRMProb step A H acc S R))) := by ring
        have hstep2 :
            2 * Real.sqrt (semiClassicalFindProb step A H S) *
                (Real.sqrt (8 * eamMRMProb step A G acc S R) +
                  Real.sqrt (8 * eamMRMProb step A H acc S R)) ≤
              2 * semiClassicalFindProb step A H S +
                8 * eamMRMProb step A G acc S R + 8 * eamMRMProb step A H acc S R := by linarith
        have hqr_nn : 0 ≤ Real.sqrt (q : ℝ) / (R : ℝ) := by positivity
        exact hstep1.trans ((mul_le_mul_of_nonneg_left hstep2 hqr_nn).trans
          (mul_le_mul_of_nonneg_right hmaxq (by linarith)))

/-- **Tight Deterministic Double-Sided EAM-O2H (`DSEAM-O2H`, `[GeYangYu2026]`)**:
whenever `A.queries ≤ R²` and `1 ≤ R` (in particular for `R = eamTightRounds A.queries`),
`|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ 2 P_find + 8 ε_EAM,MRM^G + 8 ε_EAM,MRM^H`,
removing both the square-root loss and the `q`-dependent loss completely. -/
theorem dseam_o2h_tight_deterministic
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (acc : Finset (ι × V × W))
    {R : ℕ} (hR : 1 ≤ R) (hRsq : A.queries ≤ R ^ 2) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      2 * semiClassicalFindProb step A H S +
        8 * eamMRMProb step A G acc S R + 8 * eamMRMProb step A H acc S R := by
  have h := dseam_o2h_parametric_deterministic step A hagree acc (q := A.queries) le_rfl hR
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hdiv : Real.sqrt (A.queries : ℝ) / (R : ℝ) ≤ 1 := by
    rw [div_le_one hRpos]
    have hcast : (A.queries : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hRsq
    exact (Real.sqrt_le_sqrt hcast).trans_eq (Real.sqrt_sq hRpos.le)
  rwa [max_eq_left hdiv, one_mul] at h

/-- **Tight Probabilistic Double-Sided EAM-O2H (`DSEAM-O2H`, `[GeYangYu2026]`)**:
for any finite joint distribution `μ : PMF Ω` with `(A (z ω)).queries ≤ q` on `μ.support` and any
`R ≥ 1` with `q ≤ R²` (e.g. `R = eamTightRounds q`),
`|E[P_G] - E[P_H]| ≤ 2 E[P_find] + 8 E[ε_EAM,MRM^G] + 8 E[ε_EAM,MRM^H]`. -/
theorem dseam_o2h_tight_standard [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q R : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i)
    (hR : 1 ≤ R) (hRsq : q ≤ R ^ 2) :
    |(∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (G ω)) (acc (z ω))) -
      (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))| ≤
      2 * (∑ ω : Ω, (μ ω).toReal * semiClassicalFindProb step (A (z ω)) (H ω) (S ω)) +
        8 * (∑ ω : Ω, (μ ω).toReal * eamMRMProb step (A (z ω)) (G ω) (acc (z ω)) (S ω) R) +
        8 * (∑ ω : Ω, (μ ω).toReal * eamMRMProb step (A (z ω)) (H ω) (acc (z ω)) (S ω) R) := by
  refine (abs_sum_pmf_sub_le_of_support μ _ _ _ fun ω hmem =>
    dseam_o2h_tight_deterministic step (A (z ω)) (hagree ω hmem) (acc (z ω)) hR
      ((hq ω hmem).trans hRsq)).trans_eq ?_
  simp only [mul_add, sum_add_distrib, mul_left_comm (μ _).toReal, ← mul_sum]

end TightPuncturedDSEAM

/-! ### Symmetric No-`P_find` Tight EAM-O2H -/

section SymmetricDSEAM

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- **Parametric Symmetric `R`-round EAM-O2H (deterministic, without `semiClassicalFindProb`)**:
`|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ max 1 (q / R²) · 8 · (ε_EAM,MRM^H + ε_EAM,O2H^G + ε_EAM,MRM^G +
ε_EAM,O2H^H)`. -/
theorem dseam_o2h_symmetric_parametric_deterministic
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (acc : Finset (ι × V × W))
    {q R : ℕ} (hq : A.queries ≤ q) (hR : 1 ≤ R) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      max 1 ((q : ℝ) / (R : ℝ) ^ 2) *
        (8 * (eamMRMProb step A H acc S R + eamO2HProb step A G S R +
          eamMRMProb step A G acc S R + eamO2HProb step A H S R)) := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hR2pos : (0 : ℝ) < (R : ℝ) ^ 2 := pow_pos hRpos 2
  have hsum_nn : 0 ≤ eamMRMProb step A H acc S R + eamO2HProb step A G S R +
      eamMRMProb step A G acc S R + eamO2HProb step A H S R :=
    add_nonneg (add_nonneg (add_nonneg (eamMRMProb_nonneg ..) (eamO2HProb_nonneg ..))
      (eamMRMProb_nonneg ..)) (eamO2HProb_nonneg ..)
  have hmax1 : (1 : ℝ) ≤ max 1 ((q : ℝ) / (R : ℝ) ^ 2) := le_max_left _ _
  have hmaxq : (q : ℝ) / (R : ℝ) ^ 2 ≤ max 1 ((q : ℝ) / (R : ℝ) ^ 2) := le_max_right _ _
  by_cases hq0 : A.queries = 0
  · simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, hq0, runValue, sub_self, abs_zero]
    exact mul_nonneg (by linarith) (by linarith)
  · have htriv : |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
        ‖A.init‖ ^ 2 := abs_measureProb_sub_le_norm_sq step A G H acc
    have hlb1 := eamMRMProb_lower_bound step A hq0 H acc S hR
    have hlb2 := eamO2HProb_lower_bound step A hq0 G S hR
    have hlb3 := eamMRMProb_lower_bound step A hq0 G acc S hR
    have hlb4 := eamO2HProb_lower_bound step A hq0 H S hR
    have hsat_case
        (hsat : (1 / 8 : ℝ) * ‖A.init‖ ^ 2 ≤ eamMRMProb step A H acc S R + eamO2HProb step A G S R +
          eamMRMProb step A G acc S R + eamO2HProb step A H S R) :
        |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
          max 1 ((q : ℝ) / (R : ℝ) ^ 2) *
            (8 * (eamMRMProb step A H acc S R + eamO2HProb step A G S R +
              eamMRMProb step A G acc S R + eamO2HProb step A H S R)) := by
      have h1 : |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
          8 * (eamMRMProb step A H acc S R + eamO2HProb step A G S R +
            eamMRMProb step A G acc S R + eamO2HProb step A H S R) := by linarith
      nlinarith
    by_cases h1 : ‖A.init‖ ^ 2 ≤ (R : ℝ) ^ 2 * mrmTotalExtractProb step A H acc S
    · rw [min_eq_left h1] at hlb1
      refine hsat_case ?_
      linarith [eamO2HProb_nonneg step A G S R,
        eamMRMProb_nonneg step A G acc S R, eamO2HProb_nonneg step A H S R]
    · by_cases h2 : ‖A.init‖ ^ 2 ≤ (R : ℝ) ^ 2 * extractProb step A G S
      · rw [min_eq_left h2] at hlb2
        refine hsat_case ?_
        linarith [eamMRMProb_nonneg step A H acc S R,
          eamMRMProb_nonneg step A G acc S R, eamO2HProb_nonneg step A H S R]
      · by_cases h3 : ‖A.init‖ ^ 2 ≤ (R : ℝ) ^ 2 * mrmTotalExtractProb step A G acc S
        · rw [min_eq_left h3] at hlb3
          refine hsat_case ?_
          linarith [eamMRMProb_nonneg step A H acc S R,
            eamO2HProb_nonneg step A G S R, eamO2HProb_nonneg step A H S R]
        · by_cases h4 : ‖A.init‖ ^ 2 ≤ (R : ℝ) ^ 2 * extractProb step A H S
          · rw [min_eq_left h4] at hlb4
            refine hsat_case ?_
            linarith [eamMRMProb_nonneg step A H acc S R,
              eamO2HProb_nonneg step A G S R, eamMRMProb_nonneg step A G acc S R]
          · push Not at h1 h2 h3 h4
            rw [min_eq_right h1.le] at hlb1
            rw [min_eq_right h2.le] at hlb2
            rw [min_eq_right h3.le] at hlb3
            rw [min_eq_right h4.le] at hlb4
            have hlin := mrm_o2h_deterministic_linear step A hagree acc
            have hbH := mrmBranchExtractProb_le_total step A H acc S
            have hbG := mrmBranchExtractProb_le_total step A G acc S
            have hqR : (A.queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
            have htot :
                (R : ℝ) ^ 2 * (mrmBranchExtractProb step A H acc S + extractProb step A G S +
                    mrmBranchExtractProb step A G acc S + extractProb step A H S) ≤
                  8 * (eamMRMProb step A H acc S R + eamO2HProb step A G S R +
                    eamMRMProb step A G acc S R + eamO2HProb step A H S R) := by nlinarith
            have hdiv :
                mrmBranchExtractProb step A H acc S + extractProb step A G S +
                    mrmBranchExtractProb step A G acc S + extractProb step A H S ≤
                  8 * (eamMRMProb step A H acc S R + eamO2HProb step A G S R +
                    eamMRMProb step A G acc S R + eamO2HProb step A H S R) / (R : ℝ) ^ 2 := by
              rw [le_div_iff₀ hR2pos]; linarith
            have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
            have hbase :
                |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
                  ((q : ℝ) / (R : ℝ) ^ 2) *
                    (8 * (eamMRMProb step A H acc S R + eamO2HProb step A G S R +
                      eamMRMProb step A G acc S R + eamO2HProb step A H S R)) := by
              have hmul1 : (A.queries : ℝ) *
                    (mrmBranchExtractProb step A H acc S + extractProb step A G S +
                      mrmBranchExtractProb step A G acc S + extractProb step A H S) ≤
                  (q : ℝ) * (8 * (eamMRMProb step A H acc S R + eamO2HProb step A G S R +
                    eamMRMProb step A G acc S R + eamO2HProb step A H S R) / (R : ℝ) ^ 2) := by
                have hnn_b : 0 ≤ mrmBranchExtractProb step A H acc S + extractProb step A G S +
                    mrmBranchExtractProb step A G acc S + extractProb step A H S :=
                  add_nonneg (add_nonneg (add_nonneg (mrmBranchExtractProb_nonneg ..)
                    (extractProb_nonneg ..)) (mrmBranchExtractProb_nonneg ..))
                    (extractProb_nonneg ..)
                exact mul_le_mul hqR hdiv hnn_b hq_nn
              exact hlin.trans (hmul1.trans_eq (by ring))
            exact hbase.trans (mul_le_mul_of_nonneg_right hmaxq (by linarith))

/-- **Tight Symmetric Deterministic EAM-O2H (`O(ε)`, zero `q`-loss, without `P_find`)**:
whenever `1 ≤ R` and `A.queries ≤ R²`,
`|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ 8 * (ε_EAM,MRM^H + ε_EAM,O2H^G + ε_EAM,MRM^G + ε_EAM,O2H^H)`. -/
theorem dseam_o2h_symmetric_tight_deterministic
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (acc : Finset (ι × V × W))
    {R : ℕ} (hR : 1 ≤ R) (hRsq : A.queries ≤ R ^ 2) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      8 * (eamMRMProb step A H acc S R + eamO2HProb step A G S R +
        eamMRMProb step A G acc S R + eamO2HProb step A H S R) := by
  have h := dseam_o2h_symmetric_parametric_deterministic step A hagree acc
    (q := A.queries) le_rfl hR
  have hR2pos : (0 : ℝ) < (R : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hR) 2
  have hdiv : (A.queries : ℝ) / (R : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one hR2pos]
    exact_mod_cast hRsq
  rwa [max_eq_left hdiv, one_mul] at h

/-- **Tight Symmetric Probabilistic EAM-O2H (`O(ε)`, zero `q`-loss, without `P_find`)**:
for any `μ : PMF Ω` with `(A (z ω)).queries ≤ q` and `q ≤ R²`,
`|E[P_G] - E[P_H]| ≤ 8 * (E[ε_EAM,MRM^H] + E[ε_EAM,O2H^G] + E[ε_EAM,MRM^G] + E[ε_EAM,O2H^H])`. -/
theorem dseam_o2h_symmetric_tight_standard [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q R : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i)
    (hR : 1 ≤ R) (hRsq : q ≤ R ^ 2) :
    |(∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (G ω)) (acc (z ω))) -
      (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))| ≤
      8 * ((∑ ω : Ω, (μ ω).toReal * eamMRMProb step (A (z ω)) (H ω) (acc (z ω)) (S ω) R) +
        (∑ ω : Ω, (μ ω).toReal * eamO2HProb step (A (z ω)) (G ω) (S ω) R) +
        (∑ ω : Ω, (μ ω).toReal * eamMRMProb step (A (z ω)) (G ω) (acc (z ω)) (S ω) R) +
        (∑ ω : Ω, (μ ω).toReal * eamO2HProb step (A (z ω)) (H ω) (S ω) R)) := by
  refine (abs_sum_pmf_sub_le_of_support μ _ _ _ fun ω hmem =>
    dseam_o2h_symmetric_tight_deterministic step (A (z ω)) (hagree ω hmem) (acc (z ω)) hR
      ((hq ω hmem).trans hRsq)).trans_eq ?_
  simp only [mul_left_comm (μ _).toReal 8, ← mul_sum, mul_add, sum_add_distrib]

end SymmetricDSEAM

/-! ### `Cslib.Crypto.Game` Game-Playing Bridges (`DSEAM-O2H`) -/

section GamePlayingBridges

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- Nonnegative `R`-round EAM-amplified MRM extraction probability in `ℝ≥0`. -/
noncomputable def qromEamMRMProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W))
    (S : Finset ι) (R : ℕ) : ℝ≥0 :=
  ⟨eamMRMProb step A H acc S R, eamMRMProb_nonneg step A H acc S R⟩

/-- Real coercion of `qromEamMRMProb`. -/
@[simp, scoped grind =]
theorem coe_qromEamMRMProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W))
    (S : Finset ι) (R : ℕ) :
    (qromEamMRMProb step A H acc S R : ℝ) = eamMRMProb step A H acc S R := by
  rfl

/-- For subnormalized `‖A.init‖ ≤ 1`, `qromEamMRMProb ≤ 1`. -/
theorem qromEamMRMProb_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) (R : ℕ) :
    qromEamMRMProb step A H acc S R ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_qromEamMRMProb]
  exact eamMRMProb_le_one step A hinit H acc S R

/-- Nonnegative `R`-round EAM-amplified forward O2H extraction probability in `ℝ≥0`. -/
noncomputable def qromEamO2HProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) (R : ℕ) : ℝ≥0 :=
  ⟨eamO2HProb step A H S R, eamO2HProb_nonneg step A H S R⟩

/-- Real coercion of `qromEamO2HProb`. -/
@[simp, scoped grind =]
theorem coe_qromEamO2HProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) (R : ℕ) :
    (qromEamO2HProb step A H S R : ℝ) = eamO2HProb step A H S R := by
  rfl

/-- Nonnegative expected `R`-round EAM-amplified MRM extraction probability over `μ : PMF Ω`. -/
noncomputable def qromJointEamMRMProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (R : ℕ) : ℝ≥0 :=
  ⟨∑ ω : Ω, (μ ω).toReal * eamMRMProb step (A (z ω)) (H ω) (acc (z ω)) (S ω) R,
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (eamMRMProb_nonneg ..)⟩

/-- Real coercion of `qromJointEamMRMProb`. -/
@[simp, scoped grind =]
theorem coe_qromJointEamMRMProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (R : ℕ) :
    (qromJointEamMRMProb step μ H S z A acc R : ℝ) =
      ∑ ω : Ω, (μ ω).toReal * eamMRMProb step (A (z ω)) (H ω) (acc (z ω)) (S ω) R := by
  rfl

/-- For subnormalized initial states on `μ.support`, `qromJointEamMRMProb ≤ 1`. -/
theorem qromJointEamMRMProb_le_one [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (R : ℕ)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1) :
    qromJointEamMRMProb step μ H S z A acc R ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_qromJointEamMRMProb]
  exact Cslib.Probability.PMF.sum_toReal_mul_le_of_support μ fun ω hmem =>
    eamMRMProb_le_one step (A (z ω)) (hinit ω hmem) (H ω) (acc (z ω)) (S ω) R

/-- Nonnegative expected `R`-round EAM-amplified forward O2H extraction probability over `μ`. -/
noncomputable def qromJointEamO2HProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (R : ℕ) : ℝ≥0 :=
  ⟨∑ ω : Ω, (μ ω).toReal * eamO2HProb step (A (z ω)) (H ω) (S ω) R,
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (eamO2HProb_nonneg ..)⟩

/-- Real coercion of `qromJointEamO2HProb`. -/
@[simp, scoped grind =]
theorem coe_qromJointEamO2HProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (R : ℕ) :
    (qromJointEamO2HProb step μ H S z A R : ℝ) =
      ∑ ω : Ω, (μ ω).toReal * eamO2HProb step (A (z ω)) (H ω) (S ω) R := by
  rfl

/-- **Tight Deterministic `DSEAM-O2H` `Game.advantage` Hop (`O(ε)`, zero `q`-loss)**:
`Game.advantage G_G G_H ≤ 2 * P_find + 8 * ε_EAM,MRM^G + 8 * ε_EAM,MRM^H` in `ℝ≥0` at
`R = eamTightRounds A.queries`. -/
theorem advantage_dseam_o2h_tight_deterministic
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (acc : Finset (ι × V × W)) :
    Game.advantage (fixedOracleGame step A hinit G acc)
      (fixedOracleGame step A hinit H acc) ≤
      2 * qromFindProb step A H S +
        8 * qromEamMRMProb step A G acc S (eamTightRounds A.queries) +
        8 * qromEamMRMProb step A H acc S (eamTightRounds A.queries) := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  simp only [succProbability_stateQromGame, Real.coe_toNNReal _ (measureProb_nonneg _ _),
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, coe_qromFindProb, coe_qromEamMRMProb]
  exact dseam_o2h_tight_deterministic step A hagree acc
    (one_le_eamTightRounds A.queries) (le_eamTightRounds_sq A.queries)

/-- **Tight Probabilistic `DSEAM-O2H` `Game.advantage` Hop (`O(ε)`, zero `q`-loss)**:
for any finite joint distribution `μ : PMF Ω` with `(A (z ω)).queries ≤ q`,
`Game.advantage G_G G_H ≤ 2 * E[P_find] + 8 * E[ε_EAM,MRM^G] + 8 * E[ε_EAM,MRM^H]` in `ℝ≥0` at
`R = eamTightRounds q`, with zero square-root loss and zero `q`-dependent factor. -/
theorem advantage_dseam_o2h_tight [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    Game.advantage (jointQromGame step μ G z A acc hinit)
      (jointQromGame step μ H z A acc hinit) ≤
      2 * qromJointFindProb step μ H S z A +
        8 * qromJointEamMRMProb step μ G S z A acc (eamTightRounds q) +
        8 * qromJointEamMRMProb step μ H S z A acc (eamTightRounds q) := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  simp only [succProbability_jointQromGame,
    Real.coe_toNNReal _
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (measureProb_nonneg _ _)),
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, coe_qromJointFindProb,
    coe_qromJointEamMRMProb]
  exact dseam_o2h_tight_standard step μ G H S z A acc q (eamTightRounds q) hq hagree
    (one_le_eamTightRounds q) (le_eamTightRounds_sq q)

/-- **Tight Symmetric Probabilistic `DSEAM-O2H` `Game.advantage` Hop (`O(ε)`, no `P_find`)**:
`Game.advantage G_G G_H ≤ 8 * (E[ε_EAM,MRM^H] + E[ε_EAM,O2H^G] + E[ε_EAM,MRM^G] + E[ε_EAM,O2H^H])`
in `ℝ≥0` at `R = eamTightRounds q`. -/
theorem advantage_dseam_o2h_symmetric_tight [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    Game.advantage (jointQromGame step μ G z A acc hinit)
      (jointQromGame step μ H z A acc hinit) ≤
      8 * (qromJointEamMRMProb step μ H S z A acc (eamTightRounds q) +
        qromJointEamO2HProb step μ G S z A (eamTightRounds q) +
        qromJointEamMRMProb step μ G S z A acc (eamTightRounds q) +
        qromJointEamO2HProb step μ H S z A (eamTightRounds q)) := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  simp only [succProbability_jointQromGame,
    Real.coe_toNNReal _
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (measureProb_nonneg _ _)),
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, coe_qromJointEamMRMProb,
    coe_qromJointEamO2HProb]
  exact dseam_o2h_symmetric_tight_standard step μ G H S z A acc q (eamTightRounds q) hq hagree
    (one_le_eamTightRounds q) (le_eamTightRounds_sq q)

end GamePlayingBridges

end Cslib.Crypto.QROM
