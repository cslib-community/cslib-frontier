/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.Core
public import CslibFrontier.Crypto.Quantum.QROM.GamePlaying
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Sided MRM-O2H and Extract-Amplify-Measure `O(√q · ε)` O2H Bounds

This module proves deterministic, probabilistic (`μ : PMF Ω`), and `Cslib.Crypto.Game` advantage
versions of the single-sided Measure-Rewind-Measure (MRM-O2H) and Single-Sided Extract-Amplify-
Measure / Semi-Classical Rewound O2H (`SSEAM-O2H`) theorems inspired by Ge, Yang, and Yu
([GeYangYu2026], IACR ePrint 2026/2370; metadata and abstract verified from
`https://eprint.iacr.org/2026/2370`, raw PDF not inspected locally and no internal theorem numbers
or page locators attributed here) over the canonical `Cslib.Crypto.QROM.QuantumOracleAlg` and
`Cslib.Crypto.QROM.GamePlaying` interfaces:

1. **Pure Single-Sided MRM-O2H (`mrm_o2h_deterministic_bilinear`, `mrm_o2h_deterministic_linear`,
   `mrm_o2h_standard_linear`, `advantage_mrm_o2h_standard`)**: eliminates the square-root loss in
   the extraction probability `ε` with query factor `q` using only single-sided extractors
   (`extractProb` and `mrmBranchExtractProb`, each accessing only `G` or only `H`, with no
   membership oracle `O_S`).
2. **Single-Sided `O(√q · ε)` O2H (`sseam_o2h_one_sided_deterministic`,
   `sseam_o2h_deterministic_bilinear`, `sseam_o2h_deterministic_linear`,
   `sseam_o2h_standard_bilinear`, `sseam_o2h_standard_linear`, `advantage_sseam_o2h_deterministic`,
   `advantage_sseam_o2h_standard`)**: pairs the punctured semi-classical find probability
   `semiClassicalFindProb` (`P_find`, accessing only one oracle plus `S`) with the single-sided
   rewound MRM extractors (`mrmTotalExtractProb` against `G` and against `H`, each accessing only
   one oracle) to achieve the tight `O(√q · ε)` bound with zero square-root loss in `ε`:
   `|P_G - P_H| ≤ √q · (2 P_find + ε_MRM^G + ε_MRM^H) - P_find`.

## Main definitions

* `Cslib.Crypto.QROM.qromMRMProb`, `Cslib.Crypto.QROM.qromJointMRMProb`: `ℝ≥0` wrappers for
  single-sided rewound MRM extraction probabilities matching `GamePlaying.lean`.

## Main results

* `Cslib.Crypto.QROM.mrm_o2h_deterministic_bilinear`,
  `Cslib.Crypto.QROM.mrm_o2h_deterministic_linear`,
  `Cslib.Crypto.QROM.mrm_o2h_standard_bilinear`, `Cslib.Crypto.QROM.mrm_o2h_standard_linear`:
  pure single-sided `O(q · ε)` MRM-O2H bounds (no `√ε` loss, no `O_S`).
* `Cslib.Crypto.QROM.sseam_o2h_one_sided_deterministic`,
  `Cslib.Crypto.QROM.sseam_o2h_deterministic_bilinear`,
  `Cslib.Crypto.QROM.sseam_o2h_deterministic_linear`,
  `Cslib.Crypto.QROM.sseam_o2h_standard_bilinear`,
  `Cslib.Crypto.QROM.sseam_o2h_standard_linear`:
  single-sided `O(√q · ε)` O2H bounds (no `√ε` loss, no simultaneous `(G, H)` queries).
* `Cslib.Crypto.QROM.advantage_mrm_o2h_standard`,
  `Cslib.Crypto.QROM.advantage_sseam_o2h_deterministic`,
  `Cslib.Crypto.QROM.advantage_sseam_o2h_standard`:
  `Cslib.Crypto.Game.advantage` game-hop bridges over
  `CslibFrontier.Crypto.Quantum.QROM.GamePlaying`.

## References

* [J. Ge, K. Yang, Y. Yu, *Extract-Amplify-Measure: Single-Sided and Tight O2H with Applications
  to CCA Security in the Quantum Random Oracle Model*][GeYangYu2026], IACR ePrint 2026/2370
  (metadata and abstract verified; raw PDF not inspected locally).
* [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019 (`ePrint 2018/904`, locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Crypto Cslib.Quantum
open scoped BigOperators NNReal

/-! ### Hilbert-Space Quadratic Identities and PMF Cauchy–Schwarz -/

section Helpers

/-- Quadratic norm-difference inequality: `‖u‖² - ‖v‖² ≤ 2 Re ⟪u, u - v⟫`. -/
theorem norm_sq_sub_norm_sq_le_two_re_inner {κ : Type*} [Fintype κ]
    (u v : EuclideanSpace ℂ κ) :
    ‖u‖ ^ 2 - ‖v‖ ^ 2 ≤ 2 * RCLike.re (inner ℂ u (u - v)) := by
  have h1 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * RCLike.re (inner ℂ u v) + ‖v‖ ^ 2 := by
    rw [@norm_sub_sq ℂ]
  have h2 : RCLike.re (inner ℂ u (u - v)) = ‖u‖ ^ 2 - RCLike.re (inner ℂ u v) := by
    rw [inner_sub_right, map_sub, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, RCLike.re_to_complex,
      Complex.ofReal_re]
  linarith [sq_nonneg ‖u - v‖]

/-- Exact symmetric norm-difference identity: `‖u‖² - ‖v‖² = Re ⟪u + v, u - v⟫`. -/
theorem norm_sq_sub_norm_sq_eq_re_inner_add {κ : Type*} [Fintype κ]
    (u v : EuclideanSpace ℂ κ) :
    ‖u‖ ^ 2 - ‖v‖ ^ 2 = RCLike.re (inner ℂ (u + v) (u - v)) := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, map_add, map_sub, map_sub,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  have hsym : RCLike.re (inner ℂ v u) = RCLike.re (inner ℂ u v) := by
    rw [← inner_conj_symm]
    exact Complex.conj_re _
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, RCLike.re_to_complex,
    Complex.ofReal_re, hsym]
  ring

/-- Cauchy–Schwarz over a finite `PMF`:
`∑ ω, μ(ω) * √(f ω * g ω) ≤ √(∑ ω, μ(ω) * f ω) * √(∑ ω, μ(ω) * g ω)`. -/
theorem sum_pmf_mul_sqrt_mul_le {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    (f g : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω) :
    ∑ ω : Ω, (μ ω).toReal * Real.sqrt (f ω * g ω) ≤
      Real.sqrt (∑ ω : Ω, (μ ω).toReal * f ω) * Real.sqrt (∑ ω : Ω, (μ ω).toReal * g ω) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset Ω)
    (fun ω => Real.sqrt ((μ ω).toReal * f ω))
    (fun ω => Real.sqrt ((μ ω).toReal * g ω))
  have hleft :
      ∑ ω : Ω, (μ ω).toReal * Real.sqrt (f ω * g ω) =
        ∑ ω : Ω, Real.sqrt ((μ ω).toReal * f ω) * Real.sqrt ((μ ω).toReal * g ω) := by
    refine sum_congr rfl fun ω _ => ?_
    rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg,
      Real.sqrt_mul (hf ω)]
    have hμ : Real.sqrt (μ ω).toReal * Real.sqrt (μ ω).toReal = (μ ω).toReal :=
      Real.mul_self_sqrt ENNReal.toReal_nonneg
    calc
      (μ ω).toReal * (Real.sqrt (f ω) * Real.sqrt (g ω))
          = (Real.sqrt (μ ω).toReal * Real.sqrt (μ ω).toReal) *
              (Real.sqrt (f ω) * Real.sqrt (g ω)) := by rw [hμ]
      _ = Real.sqrt (μ ω).toReal * Real.sqrt (f ω) *
            (Real.sqrt (μ ω).toReal * Real.sqrt (g ω)) := by ring
  have hsq (h : Ω → ℝ) (hh : ∀ ω, 0 ≤ h ω) :
      ∑ ω : Ω, Real.sqrt ((μ ω).toReal * h ω) ^ 2 = ∑ ω : Ω, (μ ω).toReal * h ω :=
    sum_congr rfl fun ω _ => Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (hh ω))
  rw [hleft]
  exact hcs.trans_eq (by rw [hsq f hf, hsq g hg])

/-- Pointwise expectation difference bound over a finite `PMF`: if `|f ω - g ω| ≤ bound ω` on
`μ.support`, then `|E_μ[f] - E_μ[g]| ≤ E_μ[bound]`. -/
theorem abs_sum_pmf_sub_le_of_support {Ω : Type*} [Fintype Ω]
    (μ : PMF Ω) (f g bound : Ω → ℝ)
    (h : ∀ ω ∈ μ.support, |f ω - g ω| ≤ bound ω) :
    |(∑ ω : Ω, (μ ω).toReal * f ω) - (∑ ω : Ω, (μ ω).toReal * g ω)| ≤
      ∑ ω : Ω, (μ ω).toReal * bound ω := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  by_cases hmem : ω ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (h ω hmem) ENNReal.toReal_nonneg
  · have h0 : μ ω = 0 := by
      rw [PMF.mem_support_iff, not_not] at hmem
      exact hmem
    simp only [h0, ENNReal.toReal_zero, zero_mul, le_rfl]

end Helpers

/-! ### Core Rewound Inner-Product Bounds -/

section InnerBounds

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- **Punctured-difference rewinding bound**: the overlap of a projected final state
`projOutcomes P (A.run step H)` with the punctured discrepancy
`A.run step H - runPunctured step A H S A.queries` is bounded by
`√(A.queries * mrmPredExtractProb ... * semiClassicalFindProb ...)`. -/
theorem re_inner_projOutcomes_sub_runPunctured_le
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α)
    (P : ι × V × W → Prop) [DecidablePred P] (S : Finset ι) :
    RCLike.re (inner ℂ (projOutcomes P (A.run step H))
        (A.run step H - runPunctured step A H S A.queries)) ≤
      Real.sqrt ((A.queries : ℝ) * mrmPredExtractProb step A H P S *
        semiClassicalFindProb step A H S) := by
  by_cases hq : A.queries = 0
  · simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, hq, runValue, runPunctured, sub_self,
      inner_zero_right, map_zero, Nat.cast_zero, zero_mul, Real.sqrt_zero, le_rfl]
  · have hqne : (A.queries : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    rw [QuantumOracleAlg.run, runAt_sub_runPunctured_eq_sum step A H S A.queries, inner_sum,
      map_sum]
    have hterm (t : ℕ) :
        RCLike.re (inner ℂ (projOutcomes P (A.run step H))
            (runFrom step A H (t + 1) (A.queries - (t + 1))
              (A.unitary (t + 1) (valueOracle step H (setQueryProj S
                (runPunctured step A H S t)))))) ≤
          ‖setQueryProj S (rewindAfter step A H t (projOutcomes P (A.run step H)))‖ *
            ‖setQueryProj S (runPunctured step A H S t)‖ := by
      conv_lhs =>
        rw [inner_runFrom_unitary_eq_rewindAfter, ← setQueryProj_idem S (runPunctured step A H S t),
          valueOracle_setQueryProj_comm, inner_setQueryProj_right]
      exact (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
        (by rw [(valueOracle step H).norm_map]))
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (range A.queries)
      (fun t => ‖setQueryProj S (rewindAfter step A H t (projOutcomes P (A.run step H)))‖)
      (fun t => ‖setQueryProj S (runPunctured step A H S t)‖)
    have hmrm :
        ∑ t ∈ range A.queries,
            ‖setQueryProj S (rewindAfter step A H t (projOutcomes P (A.run step H)))‖ ^ 2 =
          (A.queries : ℝ) * mrmPredExtractProb step A H P S := by
      simp only [mrmPredExtractProb, hq, ↓reduceIte, ← mul_assoc, mul_inv_cancel₀ hqne, one_mul]
    calc
      ∑ t ∈ range A.queries,
          RCLike.re (inner ℂ (projOutcomes P (A.run step H))
            (runFrom step A H (t + 1) (A.queries - (t + 1))
              (A.unitary (t + 1) (valueOracle step H (setQueryProj S
                (runPunctured step A H S t))))))
          ≤ ∑ t ∈ range A.queries,
              ‖setQueryProj S (rewindAfter step A H t (projOutcomes P (A.run step H)))‖ *
                ‖setQueryProj S (runPunctured step A H S t)‖ :=
        sum_le_sum fun t _ => hterm t
      _ ≤ Real.sqrt ((A.queries : ℝ) * mrmPredExtractProb step A H P S) *
            Real.sqrt (semiClassicalFindProb step A H S) := by
        simpa only [hmrm, semiClassicalFindProb] using hcs
      _ = Real.sqrt ((A.queries : ℝ) * mrmPredExtractProb step A H P S *
            semiClassicalFindProb step A H S) :=
        (Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (mrmPredExtractProb_nonneg ..)) _).symm

/-- **Oracle-difference rewinding bound**: if `G` and `H` agree outside `S`, then the overlap of
`projOutcomes P (A.run step H)` with `A.run step G - A.run step H` has norm at most
`2 * A.queries * √(mrmPredExtractProb step A H P S * extractProb step A G S)`. -/
theorem norm_inner_projOutcomes_run_sub_run_le
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (P : ι × V × W → Prop) [DecidablePred P] :
    ‖inner ℂ (projOutcomes P (A.run step H)) (A.run step G - A.run step H)‖ ≤
      2 * (A.queries : ℝ) *
        Real.sqrt (mrmPredExtractProb step A H P S * extractProb step A G S) := by
  by_cases hq : A.queries = 0
  · simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, hq, runValue, sub_self,
      inner_zero_right, norm_zero, Nat.cast_zero, mul_zero, zero_mul, le_rfl]
  · have hqne : (A.queries : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    rw [QuantumOracleAlg.run, QuantumOracleAlg.run,
      runAt_sub_runAt_eq_sum step A hagree A.queries, inner_sum]
    have hterm (t : ℕ) :
        ‖inner ℂ (projOutcomes P (A.run step H))
            (runFrom step A H (t + 1) (A.queries - (t + 1))
              (A.unitary (t + 1)
                (valueOracle step G (setQueryProj S (A.runAt step G t)) -
                  valueOracle step H (setQueryProj S (A.runAt step G t)))))‖ ≤
          2 * (‖setQueryProj S (rewindAfter step A H t (projOutcomes P (A.run step H)))‖ *
            ‖setQueryProj S (A.runAt step G t)‖) := by
      conv_lhs =>
        rw [inner_runFrom_unitary_eq_rewindAfter, ← setQueryProj_idem S (A.runAt step G t),
          valueOracle_setQueryProj_comm step G, valueOracle_setQueryProj_comm step H,
          ← map_sub, inner_setQueryProj_right]
      have hdiff :
          ‖valueOracle step G (setQueryProj S (A.runAt step G t)) -
              valueOracle step H (setQueryProj S (A.runAt step G t))‖ ≤
            2 * ‖setQueryProj S (A.runAt step G t)‖ := by
        calc
          ‖valueOracle step G (setQueryProj S (A.runAt step G t)) -
              valueOracle step H (setQueryProj S (A.runAt step G t))‖
              ≤ ‖valueOracle step G (setQueryProj S (A.runAt step G t))‖ +
                ‖valueOracle step H (setQueryProj S (A.runAt step G t))‖ := norm_sub_le _ _
          _ = 2 * ‖setQueryProj S (A.runAt step G t)‖ := by
            rw [(valueOracle step G).norm_map, (valueOracle step H).norm_map, two_mul]
      refine (norm_inner_le_norm _ _).trans ?_
      have hmul := mul_le_mul_of_nonneg_left hdiff
        (norm_nonneg (setQueryProj S (rewindAfter step A H t (projOutcomes P (A.run step H)))))
      linarith
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (range A.queries)
      (fun t => ‖setQueryProj S (rewindAfter step A H t (projOutcomes P (A.run step H)))‖)
      (fun t => ‖setQueryProj S (A.runAt step G t)‖)
    have hmrm :
        ∑ t ∈ range A.queries,
            ‖setQueryProj S (rewindAfter step A H t (projOutcomes P (A.run step H)))‖ ^ 2 =
          (A.queries : ℝ) * mrmPredExtractProb step A H P S := by
      simp only [mrmPredExtractProb, hq, ↓reduceIte, ← mul_assoc, mul_inv_cancel₀ hqne, one_mul]
    have hext :
        ∑ t ∈ range A.queries, ‖setQueryProj S (A.runAt step G t)‖ ^ 2 =
          (A.queries : ℝ) * extractProb step A G S := by
      simp only [extractProb, hq, ↓reduceIte, ← mul_assoc, mul_inv_cancel₀ hqne, one_mul]
    have hprod :
        Real.sqrt ((A.queries : ℝ) * mrmPredExtractProb step A H P S) *
            Real.sqrt ((A.queries : ℝ) * extractProb step A G S) =
          (A.queries : ℝ) *
            Real.sqrt (mrmPredExtractProb step A H P S * extractProb step A G S) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_mul (mrmPredExtractProb_nonneg ..)]
      have hsq : Real.sqrt (A.queries : ℝ) * Real.sqrt (A.queries : ℝ) = (A.queries : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      calc
        Real.sqrt (A.queries : ℝ) * Real.sqrt (mrmPredExtractProb step A H P S) *
            (Real.sqrt (A.queries : ℝ) * Real.sqrt (extractProb step A G S))
            = (Real.sqrt (A.queries : ℝ) * Real.sqrt (A.queries : ℝ)) *
                (Real.sqrt (mrmPredExtractProb step A H P S) *
                  Real.sqrt (extractProb step A G S)) := by ring
        _ = (A.queries : ℝ) * (Real.sqrt (mrmPredExtractProb step A H P S) *
              Real.sqrt (extractProb step A G S)) := by rw [hsq]
    calc
      ‖∑ t ∈ range A.queries,
          inner ℂ (projOutcomes P (A.run step H))
            (runFrom step A H (t + 1) (A.queries - (t + 1))
              (A.unitary (t + 1)
                (valueOracle step G (setQueryProj S (A.runAt step G t)) -
                  valueOracle step H (setQueryProj S (A.runAt step G t)))))‖
          ≤ ∑ t ∈ range A.queries,
              ‖inner ℂ (projOutcomes P (A.run step H))
                (runFrom step A H (t + 1) (A.queries - (t + 1))
                  (A.unitary (t + 1)
                    (valueOracle step G (setQueryProj S (A.runAt step G t)) -
                      valueOracle step H (setQueryProj S (A.runAt step G t)))))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ t ∈ range A.queries,
            2 * (‖setQueryProj S (rewindAfter step A H t (projOutcomes P (A.run step H)))‖ *
              ‖setQueryProj S (A.runAt step G t)‖) := sum_le_sum fun t _ => hterm t
      _ = 2 * ∑ t ∈ range A.queries,
            ‖setQueryProj S (rewindAfter step A H t (projOutcomes P (A.run step H)))‖ *
              ‖setQueryProj S (A.runAt step G t)‖ := (mul_sum _ _ _).symm
      _ ≤ 2 * (Real.sqrt ((A.queries : ℝ) * mrmPredExtractProb step A H P S) *
            Real.sqrt ((A.queries : ℝ) * extractProb step A G S)) := by
        gcongr
        simpa only [hmrm, hext] using hcs
      _ = 2 * (A.queries : ℝ) *
            Real.sqrt (mrmPredExtractProb step A H P S * extractProb step A G S) := by
        rw [hprod]; ring

end InnerBounds

/-! ### Pure Single-Sided MRM-O2H (`O(q · ε)`, Zero Square-Root Loss, No `O_S`) -/

section SingleSidedMRM

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- **Deterministic Single-Sided Bilinear MRM-O2H**:
`|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ 2 * q * (√(ε_MRM^H * ε_O2H^G) + √(ε_MRM^G * ε_O2H^H))`,
avoiding square-root loss in the extraction probabilities using only single-sided extractors
(no membership oracle `O_S` and no simultaneous `(G, H)` access). -/
theorem mrm_o2h_deterministic_bilinear
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (acc : Finset (ι × V × W)) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      2 * (A.queries : ℝ) *
        (Real.sqrt (mrmBranchExtractProb step A H acc S * extractProb step A G S) +
          Real.sqrt (mrmBranchExtractProb step A G acc S * extractProb step A H S)) := by
  classical
  have hagree_symm : ∀ i ∉ S, H i = G i := fun i hi => (hagree i hi).symm
  rw [← norm_projOutcomes_sq_mem acc, ← norm_projOutcomes_sq_mem acc,
    norm_sq_sub_norm_sq_eq_re_inner_add, ← map_sub, inner_add_left, map_add]
  have hP1 : inner ℂ (projOutcomes (· ∈ acc) (A.run step G))
      (projOutcomes (· ∈ acc) (A.run step G - A.run step H)) =
      -inner ℂ (projOutcomes (· ∈ acc) (A.run step G)) (A.run step H - A.run step G) := by
    rw [inner_projOutcomes_right, projOutcomes_projOutcomes]
    have hself : projOutcomes (fun y => y ∈ acc ∧ y ∈ acc) (A.run step G) =
        projOutcomes (· ∈ acc) (A.run step G) := by
      ext y; simp only [projOutcomes_apply, and_self]
    rw [hself, ← neg_sub (A.run step H) (A.run step G), inner_neg_right]
  have hP2 : inner ℂ (projOutcomes (· ∈ acc) (A.run step H))
      (projOutcomes (· ∈ acc) (A.run step G - A.run step H)) =
      inner ℂ (projOutcomes (· ∈ acc) (A.run step H)) (A.run step G - A.run step H) := by
    rw [inner_projOutcomes_right, projOutcomes_projOutcomes]
    have hself : projOutcomes (fun y => y ∈ acc ∧ y ∈ acc) (A.run step H) =
        projOutcomes (· ∈ acc) (A.run step H) := by
      ext y; simp only [projOutcomes_apply, and_self]
    rw [hself]
  rw [hP1, hP2, map_neg]
  have hb1 : |RCLike.re (inner ℂ (projOutcomes (· ∈ acc) (A.run step H))
      (A.run step G - A.run step H))| ≤
      2 * (A.queries : ℝ) *
        Real.sqrt (mrmBranchExtractProb step A H acc S * extractProb step A G S) := by
    rw [mrmBranchExtractProb_eq_pred]
    exact (RCLike.abs_re_le_norm _).trans
      (norm_inner_projOutcomes_run_sub_run_le step A hagree (· ∈ acc))
  have hb2 : |RCLike.re (inner ℂ (projOutcomes (· ∈ acc) (A.run step G))
      (A.run step H - A.run step G))| ≤
      2 * (A.queries : ℝ) *
        Real.sqrt (mrmBranchExtractProb step A G acc S * extractProb step A H S) := by
    rw [mrmBranchExtractProb_eq_pred]
    exact (RCLike.abs_re_le_norm _).trans
      (norm_inner_projOutcomes_run_sub_run_le step A hagree_symm (· ∈ acc))
  calc
    |-RCLike.re (inner ℂ (projOutcomes (· ∈ acc) (A.run step G)) (A.run step H - A.run step G)) +
        RCLike.re (inner ℂ (projOutcomes (· ∈ acc) (A.run step H)) (A.run step G - A.run step H))|
        ≤ |-RCLike.re (inner ℂ (projOutcomes (· ∈ acc) (A.run step G))
            (A.run step H - A.run step G))| +
          |RCLike.re (inner ℂ (projOutcomes (· ∈ acc) (A.run step H))
            (A.run step G - A.run step H))| := abs_add_le _ _
    _ = |RCLike.re (inner ℂ (projOutcomes (· ∈ acc) (A.run step G))
            (A.run step H - A.run step G))| +
          |RCLike.re (inner ℂ (projOutcomes (· ∈ acc) (A.run step H))
            (A.run step G - A.run step H))| := by rw [abs_neg]
    _ ≤ 2 * (A.queries : ℝ) *
          (Real.sqrt (mrmBranchExtractProb step A H acc S * extractProb step A G S) +
            Real.sqrt (mrmBranchExtractProb step A G acc S * extractProb step A H S)) := by
      linarith

private theorem two_mul_sqrt_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) ≤ a + b := by
  have h := two_mul_le_add_sq (Real.sqrt a) (Real.sqrt b)
  rwa [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha] at h

/-- **Deterministic Single-Sided Linear MRM-O2H**:
`|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ q * (ε_MRM^H + ε_O2H^G + ε_MRM^G + ε_O2H^H)`. -/
theorem mrm_o2h_deterministic_linear
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (acc : Finset (ι × V × W)) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      (A.queries : ℝ) *
        (mrmBranchExtractProb step A H acc S + extractProb step A G S +
          mrmBranchExtractProb step A G acc S + extractProb step A H S) := by
  have h1 := mrm_o2h_deterministic_bilinear step A hagree acc
  have ham1 := two_mul_sqrt_mul_le_add
    (mrmBranchExtractProb_nonneg step A H acc S) (extractProb_nonneg step A G S)
  have ham2 := two_mul_sqrt_mul_le_add
    (mrmBranchExtractProb_nonneg step A G acc S) (extractProb_nonneg step A H S)
  have hq0 : (0 : ℝ) ≤ A.queries := Nat.cast_nonneg _
  nlinarith

/-- **Probabilistic Single-Sided Bilinear MRM-O2H** over any finite joint distribution
`μ : PMF Ω`. -/
theorem mrm_o2h_standard_bilinear [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    |(∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (G ω)) (acc (z ω))) -
      (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))| ≤
      2 * (q : ℝ) *
        (Real.sqrt ((∑ ω : Ω, (μ ω).toReal *
            mrmBranchExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω)) *
            (∑ ω : Ω, (μ ω).toReal * extractProb step (A (z ω)) (G ω) (S ω))) +
          Real.sqrt ((∑ ω : Ω, (μ ω).toReal *
            mrmBranchExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω)) *
            (∑ ω : Ω, (μ ω).toReal * extractProb step (A (z ω)) (H ω) (S ω)))) := by
  have hpt : ∀ ω ∈ μ.support,
      |measureProb ((A (z ω)).run step (G ω)) (acc (z ω)) -
        measureProb ((A (z ω)).run step (H ω)) (acc (z ω))| ≤
        2 * (q : ℝ) *
          (Real.sqrt (mrmBranchExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω) *
              extractProb step (A (z ω)) (G ω) (S ω)) +
            Real.sqrt (mrmBranchExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω) *
              extractProb step (A (z ω)) (H ω) (S ω))) := fun ω hmem => by
    have hqR : ((A (z ω)).queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (hq ω hmem)
    exact (mrm_o2h_deterministic_bilinear step (A (z ω)) (hagree ω hmem) (acc (z ω))).trans
      (by gcongr)
  have hcs1 := sum_pmf_mul_sqrt_mul_le μ
    (fun ω => mrmBranchExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω))
    (fun ω => extractProb step (A (z ω)) (G ω) (S ω))
    (fun _ => mrmBranchExtractProb_nonneg ..) (fun _ => extractProb_nonneg ..)
  have hcs2 := sum_pmf_mul_sqrt_mul_le μ
    (fun ω => mrmBranchExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω))
    (fun ω => extractProb step (A (z ω)) (H ω) (S ω))
    (fun _ => mrmBranchExtractProb_nonneg ..) (fun _ => extractProb_nonneg ..)
  have hnn1 : 0 ≤ ∑ ω : Ω, (μ ω).toReal *
      mrmBranchExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω) :=
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (mrmBranchExtractProb_nonneg ..)
  have hnn2 : 0 ≤ ∑ ω : Ω, (μ ω).toReal *
      mrmBranchExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω) :=
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (mrmBranchExtractProb_nonneg ..)
  rw [← Real.sqrt_mul hnn1] at hcs1
  rw [← Real.sqrt_mul hnn2] at hcs2
  refine (abs_sum_pmf_sub_le_of_support μ _ _ _ hpt).trans ?_
  have hrw :
      ∑ ω : Ω, (μ ω).toReal * (2 * (q : ℝ) *
          (Real.sqrt (mrmBranchExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω) *
              extractProb step (A (z ω)) (G ω) (S ω)) +
            Real.sqrt (mrmBranchExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω) *
              extractProb step (A (z ω)) (H ω) (S ω)))) =
        2 * (q : ℝ) *
          ((∑ ω : Ω, (μ ω).toReal * Real.sqrt
              (mrmBranchExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω) *
                extractProb step (A (z ω)) (G ω) (S ω))) +
            (∑ ω : Ω, (μ ω).toReal * Real.sqrt
              (mrmBranchExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω) *
                extractProb step (A (z ω)) (H ω) (S ω)))) := by
    simp only [mul_left_comm (μ _).toReal (2 * (q : ℝ)), ← mul_sum, mul_add, sum_add_distrib]
  rw [hrw]
  exact mul_le_mul_of_nonneg_left (add_le_add hcs1 hcs2) (by positivity)

/-- **Probabilistic Single-Sided Linear MRM-O2H**:
`|E[P_G] - E[P_H]| ≤ q * (E[ε_MRM^H] + E[ε_O2H^G] + E[ε_MRM^G] + E[ε_O2H^H])`. -/
theorem mrm_o2h_standard_linear [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    |(∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (G ω)) (acc (z ω))) -
      (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))| ≤
      (q : ℝ) *
        ((∑ ω : Ω, (μ ω).toReal * mrmBranchExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω)) +
          (∑ ω : Ω, (μ ω).toReal * extractProb step (A (z ω)) (G ω) (S ω)) +
          (∑ ω : Ω, (μ ω).toReal * mrmBranchExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω)) +
          (∑ ω : Ω, (μ ω).toReal * extractProb step (A (z ω)) (H ω) (S ω))) := by
  have h1 := mrm_o2h_standard_bilinear step μ G H S z A acc q hq hagree
  have hnn (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ ∑ ω : Ω, (μ ω).toReal * f ω :=
    sum_nonneg fun ω _ => mul_nonneg ENNReal.toReal_nonneg (hf ω)
  have ham {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * Real.sqrt (a * b) ≤ a + b := by
    have h := two_mul_le_add_sq (Real.sqrt a) (Real.sqrt b)
    rwa [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha] at h
  have ha1 := ham
    (hnn (fun ω => mrmBranchExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω))
      fun _ => mrmBranchExtractProb_nonneg ..)
    (hnn (fun ω => extractProb step (A (z ω)) (G ω) (S ω)) fun _ => extractProb_nonneg ..)
  have ha2 := ham
    (hnn (fun ω => mrmBranchExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω))
      fun _ => mrmBranchExtractProb_nonneg ..)
    (hnn (fun ω => extractProb step (A (z ω)) (H ω) (S ω)) fun _ => extractProb_nonneg ..)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith

end SingleSidedMRM

/-! ### Single-Sided `O(√q · ε)` O2H (`SSEAM-O2H`, `[GeYangYu2026]`) -/

section SingleSidedEAM

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- **Master One-Sided Punctured-Rewind Inequality**:
for any `A` and any oracles `G, H` agreeing outside `S`,
`Pr[A^G ∈ acc] - Pr[A^H ∈ acc] + P_find ≤ 2 √(q · P_find) · (√ε_MRM,acc^G + √ε_MRM,accᶜ^H)`.
Requires no unit-norm hypothesis on `A.init`. -/
theorem sseam_o2h_one_sided_deterministic
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (acc : Finset (ι × V × W)) :
    measureProb (A.run step G) acc - measureProb (A.run step H) acc +
        semiClassicalFindProb step A H S ≤
      2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A H S) *
        (Real.sqrt (mrmBranchExtractProb step A G acc S) +
          Real.sqrt (mrmComplBranchExtractProb step A H acc S)) := by
  classical
  set ψP := runPunctured step A H S A.queries
  have hψP_G : runPunctured step A G S A.queries = ψP :=
    runPunctured_eq_of_agree_compl step A hagree A.queries
  have hpf_G : semiClassicalFindProb step A G S = semiClassicalFindProb step A H S :=
    semiClassicalFindProb_eq_of_agree_compl step A hagree
  -- Step 1: `‖P ψ^G‖² - ‖P ψ_punct‖² ≤ 2 Re ⟪P ψ^G, ψ^G - ψ_punct⟫`.
  have hG_quad :
      ‖projOutcomes (· ∈ acc) (A.run step G)‖ ^ 2 - ‖projOutcomes (· ∈ acc) ψP‖ ^ 2 ≤
        2 * Real.sqrt ((A.queries : ℝ) * mrmBranchExtractProb step A G acc S *
          semiClassicalFindProb step A H S) := by
    have hq1 := norm_sq_sub_norm_sq_le_two_re_inner
      (projOutcomes (· ∈ acc) (A.run step G)) (projOutcomes (· ∈ acc) ψP)
    have hproj :
        inner ℂ (projOutcomes (· ∈ acc) (A.run step G))
            (projOutcomes (· ∈ acc) (A.run step G) - projOutcomes (· ∈ acc) ψP) =
          inner ℂ (projOutcomes (· ∈ acc) (A.run step G)) (A.run step G - ψP) := by
      rw [← map_sub, inner_projOutcomes_right, projOutcomes_projOutcomes]
      have hself : projOutcomes (fun y => y ∈ acc ∧ y ∈ acc) (A.run step G) =
          projOutcomes (· ∈ acc) (A.run step G) := by
        ext y; simp only [projOutcomes_apply, and_self]
      rw [hself]
    rw [hproj] at hq1
    have hre : RCLike.re (inner ℂ (projOutcomes (· ∈ acc) (A.run step G))
        (A.run step G - ψP)) ≤
        Real.sqrt ((A.queries : ℝ) * mrmBranchExtractProb step A G acc S *
          semiClassicalFindProb step A H S) := by
      rw [← hψP_G, ← hpf_G, mrmBranchExtractProb_eq_pred]
      exact re_inner_projOutcomes_sub_runPunctured_le step A G (· ∈ acc) S
    linarith
  -- Step 2: `‖Q ψ^H‖² - ‖Q ψ_punct‖² ≤ 2 Re ⟪Q ψ^H, ψ^H - ψ_punct⟫`.
  have hH_quad :
      ‖projOutcomes (· ∉ acc) (A.run step H)‖ ^ 2 - ‖projOutcomes (· ∉ acc) ψP‖ ^ 2 ≤
        2 * Real.sqrt ((A.queries : ℝ) * mrmComplBranchExtractProb step A H acc S *
          semiClassicalFindProb step A H S) := by
    have hq2 := norm_sq_sub_norm_sq_le_two_re_inner
      (projOutcomes (· ∉ acc) (A.run step H)) (projOutcomes (· ∉ acc) ψP)
    have hproj :
        inner ℂ (projOutcomes (· ∉ acc) (A.run step H))
            (projOutcomes (· ∉ acc) (A.run step H) - projOutcomes (· ∉ acc) ψP) =
          inner ℂ (projOutcomes (· ∉ acc) (A.run step H)) (A.run step H - ψP) := by
      rw [← map_sub, inner_projOutcomes_right, projOutcomes_projOutcomes]
      have hself : projOutcomes (fun y => y ∉ acc ∧ y ∉ acc) (A.run step H) =
          projOutcomes (· ∉ acc) (A.run step H) := by
        ext y; simp only [projOutcomes_apply, and_self]
      rw [hself]
    rw [hproj] at hq2
    have hre : RCLike.re (inner ℂ (projOutcomes (· ∉ acc) (A.run step H))
        (A.run step H - ψP)) ≤
        Real.sqrt ((A.queries : ℝ) * mrmComplBranchExtractProb step A H acc S *
          semiClassicalFindProb step A H S) := by
      rw [mrmComplBranchExtractProb_eq_pred]
      exact re_inner_projOutcomes_sub_runPunctured_le step A H (· ∉ acc) S
    linarith
  -- Step 3: combine via `‖P ψ‖² + ‖Q ψ‖² = ‖ψ‖²` and `‖ψP‖² + P_find = ‖init‖²`.
  have hpyth_H :
      measureProb (A.run step H) acc + ‖projOutcomes (· ∉ acc) (A.run step H)‖ ^ 2 =
        ‖A.init‖ ^ 2 := by
    rw [← norm_projOutcomes_sq_mem acc, norm_projOutcomes_sq, norm_projOutcomes_sq,
      measureProb, measureProb, sum_filter_add_sum_filter_not, ← EuclideanSpace.norm_sq_eq,
      A.norm_run]
  have hpyth_P :
      ‖projOutcomes (· ∈ acc) ψP‖ ^ 2 + ‖projOutcomes (· ∉ acc) ψP‖ ^ 2 =
        ‖A.init‖ ^ 2 - semiClassicalFindProb step A H S := by
    have h1 : ‖projOutcomes (· ∈ acc) ψP‖ ^ 2 + ‖projOutcomes (· ∉ acc) ψP‖ ^ 2 = ‖ψP‖ ^ 2 := by
      rw [norm_projOutcomes_sq, norm_projOutcomes_sq, measureProb, measureProb,
        sum_filter_add_sum_filter_not, ← EuclideanSpace.norm_sq_eq]
    have h2 := norm_sq_runPunctured_add_findProb step A H S A.queries
    change ‖ψP‖ ^ 2 + semiClassicalFindProb step A H S = ‖A.init‖ ^ 2 at h2
    linarith
  have hsqrt_split (x : ℝ) (hx : 0 ≤ x) :
      Real.sqrt ((A.queries : ℝ) * x * semiClassicalFindProb step A H S) =
        Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A H S) * Real.sqrt x := by
    rw [show (A.queries : ℝ) * x * semiClassicalFindProb step A H S =
        ((A.queries : ℝ) * semiClassicalFindProb step A H S) * x by ring,
      Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (semiClassicalFindProb_nonneg ..))]
  rw [norm_projOutcomes_sq_mem acc] at hG_quad
  rw [hsqrt_split _ (mrmBranchExtractProb_nonneg ..)] at hG_quad
  rw [hsqrt_split _ (mrmComplBranchExtractProb_nonneg ..)] at hH_quad
  linarith

/-- **Deterministic Single-Sided Bilinear `O(√q · ε)` O2H (`SSEAM-O2H`)**:
`|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ 2 √(q · P_find) · (√ε_MRM^G + √ε_MRM^H) - P_find`. -/
theorem sseam_o2h_deterministic_bilinear
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (acc : Finset (ι × V × W)) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A H S) *
        (Real.sqrt (mrmTotalExtractProb step A G acc S) +
          Real.sqrt (mrmTotalExtractProb step A H acc S)) -
        semiClassicalFindProb step A H S := by
  have hdir {G' H' : ι → α} (hag : ∀ i ∉ S, G' i = H' i) :
      measureProb (A.run step G') acc - measureProb (A.run step H') acc ≤
        2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A H' S) *
          (Real.sqrt (mrmTotalExtractProb step A G' acc S) +
            Real.sqrt (mrmTotalExtractProb step A H' acc S)) -
          semiClassicalFindProb step A H' S := by
    have h1 := sseam_o2h_one_sided_deterministic step A hag acc
    have hg := Real.sqrt_le_sqrt (mrmBranchExtractProb_le_total step A G' acc S)
    have hh := Real.sqrt_le_sqrt (mrmComplBranchExtractProb_le_total step A H' acc S)
    have hcoeff : 0 ≤ 2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A H' S) := by
      positivity
    nlinarith
  have hdir2 := hdir (fun i hi => (hagree i hi).symm)
  rw [semiClassicalFindProb_eq_of_agree_compl step A hagree] at hdir2
  exact abs_sub_le_iff.mpr ⟨hdir hagree, by linarith⟩

/-- **Deterministic Single-Sided Linear `O(√q · ε)` O2H (`SSEAM-O2H`)**:
`|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ √q · (2 P_find + ε_MRM^G + ε_MRM^H) - P_find`. -/
theorem sseam_o2h_deterministic_linear
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (acc : Finset (ι × V × W)) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      Real.sqrt (A.queries : ℝ) *
        (2 * semiClassicalFindProb step A H S +
          mrmTotalExtractProb step A G acc S + mrmTotalExtractProb step A H acc S) -
        semiClassicalFindProb step A H S := by
  have h1 := sseam_o2h_deterministic_bilinear step A hagree acc
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at h1
  have ham {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * (Real.sqrt a * Real.sqrt b) ≤ a + b := by
    have h := two_mul_le_add_sq (Real.sqrt a) (Real.sqrt b)
    rwa [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc] at h
  have hG := ham (semiClassicalFindProb_nonneg step A H S)
    (mrmTotalExtractProb_nonneg step A G acc S)
  have hH := ham (semiClassicalFindProb_nonneg step A H S)
    (mrmTotalExtractProb_nonneg step A H acc S)
  have hsq : 0 ≤ Real.sqrt (A.queries : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-- **Probabilistic Single-Sided Bilinear `O(√q · ε)` O2H (`SSEAM-O2H`)** over any finite joint
distribution `μ : PMF Ω` with `(A (z ω)).queries ≤ q`. -/
theorem sseam_o2h_standard_bilinear [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    |(∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (G ω)) (acc (z ω))) -
      (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))| ≤
      2 * Real.sqrt ((q : ℝ) *
          ∑ ω : Ω, (μ ω).toReal * semiClassicalFindProb step (A (z ω)) (H ω) (S ω)) *
        (Real.sqrt (∑ ω : Ω, (μ ω).toReal *
            mrmTotalExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω)) +
          Real.sqrt (∑ ω : Ω, (μ ω).toReal *
            mrmTotalExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω))) := by
  have hpt : ∀ ω ∈ μ.support,
      |measureProb ((A (z ω)).run step (G ω)) (acc (z ω)) -
        measureProb ((A (z ω)).run step (H ω)) (acc (z ω))| ≤
        2 * Real.sqrt (q : ℝ) *
          (Real.sqrt (semiClassicalFindProb step (A (z ω)) (H ω) (S ω) *
              mrmTotalExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω)) +
            Real.sqrt (semiClassicalFindProb step (A (z ω)) (H ω) (S ω) *
              mrmTotalExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω))) := fun ω hmem => by
    have hdet := sseam_o2h_deterministic_bilinear step (A (z ω)) (hagree ω hmem) (acc (z ω))
    have hpf0 := semiClassicalFindProb_nonneg step (A (z ω)) (H ω) (S ω)
    have hqR : Real.sqrt ((A (z ω)).queries : ℝ) ≤ Real.sqrt (q : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (hq ω hmem))
    rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hdet
    rw [Real.sqrt_mul hpf0, Real.sqrt_mul hpf0]
    have hsum_nn : 0 ≤ Real.sqrt (semiClassicalFindProb step (A (z ω)) (H ω) (S ω)) *
        (Real.sqrt (mrmTotalExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω)) +
          Real.sqrt (mrmTotalExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω))) := by
      positivity
    nlinarith
  have hcs1 := sum_pmf_mul_sqrt_mul_le μ
    (fun ω => semiClassicalFindProb step (A (z ω)) (H ω) (S ω))
    (fun ω => mrmTotalExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω))
    (fun _ => semiClassicalFindProb_nonneg ..) (fun _ => mrmTotalExtractProb_nonneg ..)
  have hcs2 := sum_pmf_mul_sqrt_mul_le μ
    (fun ω => semiClassicalFindProb step (A (z ω)) (H ω) (S ω))
    (fun ω => mrmTotalExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω))
    (fun _ => semiClassicalFindProb_nonneg ..) (fun _ => mrmTotalExtractProb_nonneg ..)
  rw [Real.sqrt_mul (Nat.cast_nonneg q)]
  refine (abs_sum_pmf_sub_le_of_support μ _ _ _ hpt).trans ?_
  have hrw :
      ∑ ω : Ω, (μ ω).toReal * (2 * Real.sqrt (q : ℝ) *
          (Real.sqrt (semiClassicalFindProb step (A (z ω)) (H ω) (S ω) *
              mrmTotalExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω)) +
            Real.sqrt (semiClassicalFindProb step (A (z ω)) (H ω) (S ω) *
              mrmTotalExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω)))) =
        2 * Real.sqrt (q : ℝ) *
          ((∑ ω : Ω, (μ ω).toReal * Real.sqrt (semiClassicalFindProb step (A (z ω)) (H ω) (S ω) *
              mrmTotalExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω))) +
            (∑ ω : Ω, (μ ω).toReal * Real.sqrt (semiClassicalFindProb step (A (z ω)) (H ω) (S ω) *
              mrmTotalExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω)))) := by
    simp only [mul_left_comm (μ _).toReal (2 * Real.sqrt (q : ℝ)), ← mul_sum, mul_add,
      sum_add_distrib]
  rw [hrw]
  exact (mul_le_mul_of_nonneg_left (add_le_add hcs1 hcs2) (by positivity)).trans_eq (by ring)

/-- **Probabilistic Single-Sided Linear `O(√q · ε)` O2H (`SSEAM-O2H`)** over any finite joint
distribution `μ : PMF Ω` with `(A (z ω)).queries ≤ q`. -/
theorem sseam_o2h_standard_linear [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    |(∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (G ω)) (acc (z ω))) -
      (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))| ≤
      Real.sqrt (q : ℝ) *
        (2 * (∑ ω : Ω, (μ ω).toReal * semiClassicalFindProb step (A (z ω)) (H ω) (S ω)) +
          (∑ ω : Ω, (μ ω).toReal * mrmTotalExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω)) +
          (∑ ω : Ω, (μ ω).toReal *
            mrmTotalExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω))) := by
  have h1 := sseam_o2h_standard_bilinear step μ G H S z A acc q hq hagree
  rw [Real.sqrt_mul (Nat.cast_nonneg q)] at h1
  have hnn (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ ∑ ω : Ω, (μ ω).toReal * f ω :=
    sum_nonneg fun ω _ => mul_nonneg ENNReal.toReal_nonneg (hf ω)
  have ham {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * (Real.sqrt a * Real.sqrt b) ≤ a + b := by
    have h := two_mul_le_add_sq (Real.sqrt a) (Real.sqrt b)
    rwa [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc] at h
  have hG := ham
    (hnn (fun ω => semiClassicalFindProb step (A (z ω)) (H ω) (S ω))
      fun _ => semiClassicalFindProb_nonneg ..)
    (hnn (fun ω => mrmTotalExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω))
      fun _ => mrmTotalExtractProb_nonneg ..)
  have hH := ham
    (hnn (fun ω => semiClassicalFindProb step (A (z ω)) (H ω) (S ω))
      fun _ => semiClassicalFindProb_nonneg ..)
    (hnn (fun ω => mrmTotalExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω))
      fun _ => mrmTotalExtractProb_nonneg ..)
  have hsq : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  nlinarith

end SingleSidedEAM

/-! ### `Cslib.Crypto.Game` Game-Playing Bridges (`Cslib.Crypto.QROM.GamePlaying`) -/

section GamePlayingBridges

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- Nonnegative single-sided total MRM rewound extraction probability in `ℝ≥0`. -/
noncomputable def qromMRMProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) : ℝ≥0 :=
  ⟨mrmTotalExtractProb step A H acc S, mrmTotalExtractProb_nonneg step A H acc S⟩

/-- Real coercion of `qromMRMProb`. -/
@[simp, scoped grind =]
theorem coe_qromMRMProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    (qromMRMProb step A H acc S : ℝ) = mrmTotalExtractProb step A H acc S := by
  rfl

/-- For subnormalized `‖A.init‖ ≤ 1`, `qromMRMProb ≤ 1`. -/
theorem qromMRMProb_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    qromMRMProb step A H acc S ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_qromMRMProb]
  exact mrmTotalExtractProb_le_one step A hinit H acc S

/-- Nonnegative expected single-sided MRM rewound extraction probability over `μ : PMF Ω`. -/
noncomputable def qromJointMRMProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) : ℝ≥0 :=
  ⟨∑ ω : Ω, (μ ω).toReal * mrmTotalExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω),
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (mrmTotalExtractProb_nonneg ..)⟩

/-- Real coercion of `qromJointMRMProb`. -/
@[simp, scoped grind =]
theorem coe_qromJointMRMProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) :
    (qromJointMRMProb step μ H S z A acc : ℝ) =
      ∑ ω : Ω, (μ ω).toReal * mrmTotalExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω) := by
  rfl

/-- For subnormalized initial states on `μ.support`, `qromJointMRMProb ≤ 1`. -/
theorem qromJointMRMProb_le_one [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W))
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1) :
    qromJointMRMProb step μ H S z A acc ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_qromJointMRMProb]
  exact Cslib.Probability.PMF.sum_toReal_mul_le_of_support μ fun ω hmem =>
    NNReal.coe_le_one.mpr (qromMRMProb_le_one step (A (z ω)) (hinit ω hmem) (H ω) (acc (z ω)) (S ω))

/-- **Single-Sided MRM-O2H `Game.advantage` Hop (zero `√ε` loss, no `O_S`)**:
`Game.advantage G_G G_H ≤ q * (ε_MRM^H + ε_O2H^G + ε_MRM^G + ε_O2H^H)` in `ℝ≥0`. -/
theorem advantage_mrm_o2h_standard [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    Game.advantage (jointQromGame step μ G z A acc hinit)
      (jointQromGame step μ H z A acc hinit) ≤
      (q : ℝ≥0) *
        (qromJointMRMProb step μ H S z A acc + qromJointExtractProb step μ G S z A +
          qromJointMRMProb step μ G S z A acc + qromJointExtractProb step μ H S z A) := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  simp only [succProbability_jointQromGame,
    Real.coe_toNNReal _
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (measureProb_nonneg _ _)),
    NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, coe_qromJointMRMProb,
    coe_qromJointExtractProb]
  have hlin := mrm_o2h_standard_linear step μ G H S z A acc q hq hagree
  have hleH :
      ∑ ω : Ω, (μ ω).toReal * mrmBranchExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω) ≤
        ∑ ω : Ω, (μ ω).toReal * mrmTotalExtractProb step (A (z ω)) (H ω) (acc (z ω)) (S ω) :=
    sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (mrmBranchExtractProb_le_total ..) ENNReal.toReal_nonneg
  have hleG :
      ∑ ω : Ω, (μ ω).toReal * mrmBranchExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω) ≤
        ∑ ω : Ω, (μ ω).toReal * mrmTotalExtractProb step (A (z ω)) (G ω) (acc (z ω)) (S ω) :=
    sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (mrmBranchExtractProb_le_total ..) ENNReal.toReal_nonneg
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith

/-- **Deterministic Single-Sided `O(√q · ε)` O2H `Game.advantage` Hop (`SSEAM-O2H`)**:
`Game.advantage G_G G_H ≤ √q * (2 * P_find + ε_MRM^G + ε_MRM^H)` in `ℝ≥0`. -/
theorem advantage_sseam_o2h_deterministic
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (acc : Finset (ι × V × W)) :
    Game.advantage (fixedOracleGame step A hinit G acc)
      (fixedOracleGame step A hinit H acc) ≤
      NNReal.sqrt (A.queries : ℝ≥0) *
        (2 * qromFindProb step A H S +
          qromMRMProb step A G acc S + qromMRMProb step A H acc S) := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  simp only [succProbability_stateQromGame, Real.coe_toNNReal _ (measureProb_nonneg _ _),
    NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat, Real.coe_sqrt, NNReal.coe_natCast,
    coe_qromFindProb, coe_qromMRMProb]
  have h := sseam_o2h_deterministic_linear step A hagree acc
  linarith [semiClassicalFindProb_nonneg step A H S]

/-- **Probabilistic Single-Sided `O(√q · ε)` O2H `Game.advantage` Hop (`SSEAM-O2H`)**:
`Game.advantage G_G G_H ≤ √q * (2 * E[P_find] + E[ε_MRM^G] + E[ε_MRM^H])` in `ℝ≥0`. -/
theorem advantage_sseam_o2h_standard [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    Game.advantage (jointQromGame step μ G z A acc hinit)
      (jointQromGame step μ H z A acc hinit) ≤
      NNReal.sqrt (q : ℝ≥0) *
        (2 * qromJointFindProb step μ H S z A +
          qromJointMRMProb step μ G S z A acc + qromJointMRMProb step μ H S z A acc) := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  simp only [succProbability_jointQromGame,
    Real.coe_toNNReal _
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (measureProb_nonneg _ _)),
    NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat, Real.coe_sqrt, NNReal.coe_natCast,
    coe_qromJointFindProb, coe_qromJointMRMProb]
  exact sseam_o2h_standard_linear step μ G H S z A acc q hq hagree

end GamePlayingBridges

end Cslib.Crypto.QROM
