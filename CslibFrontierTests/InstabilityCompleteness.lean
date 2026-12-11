/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the completeness of the instability certificate)

import CslibFrontier.Algorithms.LinearAlgebra.LyapunovCertificate

/-! # Completeness of the instability certificate, and the boundary `α(A) = 0`

* `exists_cert`: the saddle `A = !![0, 1; 2, -1]`, with eigenvalues `1` and `-2`, has an accepted
  instability certificate with positive rate. No `P` is written by hand: it comes from the
  completeness theorem `InstabilityCert.exists_check_iff_exists_re_pos`.
* `not_exists_cert_LC`: the ideal LC matrix `!![0, 1; -1, 0]`, with eigenvalues `± i`, has
  neither an accepted Lyapunov certificate nor an accepted instability certificate with positive
  rate, by the classification `InstabilityCert.not_exists_check_and_not_exists_check_iff`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.InstabilityCompleteness

open Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

/-- The rows of the saddle `!![0, 1; 2, -1]`, with characteristic polynomial
`μ² + μ - 2 = (μ - 1) (μ + 2)`. -/
def saddle : List (List ℚ) := [[0, 1], [2, -1]]

/-- `1` is an eigenvalue of the saddle: `det (1 - A) = 1 * 2 - 1 * 2 = 0`. -/
theorem one_mem_spectrum_saddle :
    (1 : ℂ) ∈ spectrum ℂ (((ofLists 2 2 saddle).map ((↑) : ℚ → ℝ)).map (algebraMap ℝ ℂ)) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not, det_fin_two]
  simp [saddle, ofLists_apply, ofList_apply]
  norm_num

/-- **An instability certificate from completeness.** Some symmetric `P`, rate `ε > 0`, vector
`x₀` and `LDLᵀ` witness are accepted for the saddle. -/
theorem exists_cert :
    ∃ (P : List (List ℚ)) (c : InstabilityCert), c.check 2 saddle P = true ∧ 0 < c.rate :=
  InstabilityCert.exists_check_iff_exists_re_pos.2
    ⟨by decide +kernel, 1, one_mem_spectrum_saddle, by norm_num⟩

/-- The rows of the ideal LC matrix `!![0, 1; -1, 0]`. -/
def lc : List (List ℚ) := [[0, 1], [-1, 0]]

/-- The eigenvalues of the LC matrix are the roots of `μ² + 1`. -/
theorem mem_spectrum_lc_iff {μ : ℂ} :
    μ ∈ spectrum ℂ (((ofLists 2 2 lc).map ((↑) : ℚ → ℝ)).map (algebraMap ℝ ℂ)) ↔
      μ ^ 2 + 1 = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not, det_fin_two]
  simp [lc, ofLists_apply, ofList_apply]
  ring_nf

/-- **The boundary admits no certificate.** The ideal LC matrix, whose eigenvalues `± i` lie on
the imaginary axis, has neither an accepted Lyapunov certificate nor an accepted instability
certificate with positive rate. -/
theorem not_exists_cert_LC :
    (¬∃ (P : List (List ℚ)) (c : LyapunovCert), c.check 2 lc P = true) ∧
      ¬∃ (P : List (List ℚ)) (c : InstabilityCert), c.check 2 lc P = true ∧ 0 < c.rate := by
  refine (InstabilityCert.not_exists_check_and_not_exists_check_iff (by decide +kernel)).2
    ⟨fun μ hμ => ?_, Complex.I, mem_spectrum_lc_iff.2 (by simp), by simp⟩
  have h := mem_spectrum_lc_iff.1 hμ
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re, Complex.add_im,
    Complex.mul_im, Complex.one_im, Complex.zero_im] at hre him
  rcases mul_eq_zero.1 (show μ.re * μ.im = 0 by linarith) with h0 | h0
  · exact h0.le
  · rw [h0] at hre
    nlinarith [sq_nonneg μ.re]

end CslibFrontierTests.InstabilityCompleteness
