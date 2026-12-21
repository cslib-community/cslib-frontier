/-
Copyright (c) 2026 Karn Seth, Davide Paglieri, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri, Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Quantum.ClassicalShadows

/-!
# Classical shadow sample complexity under randomized Pauli measurements
-/

register_result "huang-kueng-preskill-classical-shadows" where
  title := "Simultaneous classical shadow sample complexity for Pauli and k-local observables"
  topic := "quantum information"
  sources := [
    { paper := HuangKuengPreskill2020, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Quantum.pauliShadow_sampleComplexity,
    Cslib.Quantum.localShadow_sampleComplexity
  ]
  corollaries := [
    Cslib.Quantum.pauliShadow_sampleComplexity_million_witness
  ]
  review := .recorded
  reviewNote := "Citation metadata recorded from ClassicalShadows.lean; primary \
    HuangKuengPreskill2020 theorem/page locator audit not yet performed."
  scope := "Randomized local single-qubit Pauli classical shadow tomography (pauliShadowPOVM, \
    shadowPMF, shadowSnapshot, shadowEstimator, pauliShadowEstimator) on finite-dimensional \
    multi-qubit states IsDensityMatrix ρ over Matrix (ι → Bool) (ι → Bool) ℂ; the global \
    Clifford ensemble is outside this entry. Uses an explicit oblivious median-of-means \
    schedule r = shadowMedianRounds M δ (2 * r median groups with (8 / 9) ^ r failure decay, \
    guarded by max 1) and K = shadowBatchSize _ ε (guarded by max 1), giving total copy budget \
    2 * r * K ≤ 84 * 3 ^ k * log (M / δ) / ε ^ 2 for weight-≤ k Pauli observables (under \
    0 < ε ≤ 1, 0 < δ, 2 * δ ≤ M) and ≤ 84 * (4 ^ k * B ^ 2) * log (M / δ) / ε ^ 2 for \
    k-local Hermitian observables with spectral norm ≤ B (under 0 < ε ≤ B, 0 < δ, 2 * δ ≤ M), \
    independent of state ρ, observable family, and qubit count Fintype.card ι."
