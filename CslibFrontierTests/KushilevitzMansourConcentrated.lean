/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour
import Mathlib.Tactic.Linarith

/-! # Kushilevitz–Mansour boundary and exactness witnesses

* A parity is not `η`-concentrated on `∅` for any `η < 1`.
* With `m = 0` samples, `kmCandidates` makes no queries and agrees on a parity and constant `false`.
* On accurate samples at threshold `1`, `kmCandidates` recovers `{U}` for `parityOn U`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.KushilevitzMansourConcentrated

open Cslib Cslib.MachineLearning Cslib.MachineLearning.UniformLearning Cslib.BitString Finset

/-- A parity is not `η`-concentrated on the empty collection for `η < 1`. -/
example {n : ℕ} (S : Finset (Fin n)) {η : ℝ}
    (hη : η < 1) : parityOn S ∉ concentratedClass (Fin n) 0 η := by
  rintro ⟨F, hF, hsum⟩
  rw [card_eq_zero.1 (Nat.le_zero.1 hF), compl_empty] at hsum
  simp only [fourierCoeff_signVal_parityOn, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sum_ite_eq', mem_univ, ite_true] at hsum
  linarith

/-- With zero samples nothing is queried, so `kmCandidates` cannot distinguish `parityOn U` from
`false`. -/
example {n : ℕ} (U : Finset (Fin n)) (θ : ℝ)
    (ω : Fin 0 → (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :
    kmCandidates (parityOn U) θ ω = kmCandidates (fun _ => false) θ ω := by
  refine kmCandidates_congr θ ω fun x hx => ?_
  have h := length_kmQueries ω
  rw [zero_mul, List.length_eq_zero_iff] at h
  simp [h] at hx

/-- On samples accurate at precision `1 / 4`, `kmCandidates` with threshold `1` recovers `{U}`
for `parityOn U`. -/
example {n m : ℕ} (U : Finset (Fin n))
    (ω : Fin m → (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool))
    (hω : KMAccurate (parityOn U) (1 ^ 2 / 4) ω) : kmCandidates (parityOn U) 1 ω = {U} := by
  refine eq_singleton_iff_unique_mem.2
    ⟨mem_kmCandidates_of_sq_le_sq _ hω (by simp [fourierCoeff_signVal_parityOn]), fun V hV => ?_⟩
  by_contra hVU
  have h' := lt_sq_of_mem_kmCandidates _ hω hV
  simp [fourierCoeff_signVal_parityOn, hVU] at h'
  linarith

end CslibFrontierTests.KushilevitzMansourConcentrated
