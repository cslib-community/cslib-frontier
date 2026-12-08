/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests for decoy-core noise)

import CslibFrontier.Probability.DecoyCores
import Mathlib.Data.ZMod.Basic

/-!
# Decoy cores: an AES-shaped instance

Sixteen bytes per block, each byte `Fin 8 → ZMod 2` (so key addition is XOR), any S-box, the
Hamming weight as the per-byte weight and a single-sample trace scaled by the current `c` per
unit of weight:
* the decoy sum has the law of the total weight of `16 m` uniform bytes times `c`, for every input
  and every S-box;
* with `m` decoys, a floor of variance at least `σ² > 0` and real-core leakage differing by at most
  `16 · 8 · |c|` between two keys, a test on `N` traces has advantage at most
  `√(N (128 c)² / (4 σ²))`, the floor bound without decoys.
-/

set_option linter.privateModule false

namespace Cslib.Probability.DecoyCoresTests

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A byte, with XOR as addition. -/
abbrev Byte := Fin 8 → ZMod 2

/-- The Hamming weight of a byte. -/
noncomputable def hw (b : Byte) : ℝ := ((Finset.univ.filter fun i => b i ≠ 0).card : ℝ)

/-- The decoy sum of the Hamming-weight model on AES blocks does not depend on the input. -/
example (S : Byte ≃ Byte) (c : ℝ) (m : ℕ) (x x' : Fin 16 → Byte) :
    decoyLaw (sboxLeak S hw fun _ : Fin 1 => c) m x =
      decoyLaw (sboxLeak S hw fun _ : Fin 1 => c) m x' := by
  rw [decoyLaw_sboxLeak, decoyLaw_sboxLeak]

/-- The law is that of the total weight of uniform bytes, scaled by `c`. -/
example (S : Byte ≃ Byte) (c : ℝ) (m : ℕ) (x : Fin 16 → Byte) :
    decoyLaw (sboxLeak S hw fun _ : Fin 1 => c) m x =
      (PMF.uniformOfFintype (Fin m → Fin 16 → Byte)).toMeasure.map
        fun U => (∑ j, ∑ i, hw (U j i)) • fun _ : Fin 1 => c :=
  decoyLaw_sboxLeak S hw _ m x

/-- The Hamming weight of a byte is at most `8`. -/
theorem hw_le (b : Byte) : hw b ≤ 8 := by
  unfold hw
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- Two keys of the real core leak at most `16 · 8 · |c|` apart in the single sample. -/
theorem sq_sboxLeak_sub_le (S : Byte ≃ Byte) (c : ℝ) (x k₀ k₁ : Fin 16 → Byte) :
    ∑ i, (sboxLeak S hw (fun _ : Fin 1 => c) x k₀ i -
        sboxLeak S hw (fun _ : Fin 1 => c) x k₁ i) ^ 2 ≤ (128 * c) ^ 2 := by
  have h0 (k : Fin 16 → Byte) : 0 ≤ ∑ i, hw (S (x i + k i)) :=
    Finset.sum_nonneg fun i _ => by unfold hw; positivity
  have h1 (k : Fin 16 → Byte) : ∑ i, hw (S (x i + k i)) ≤ 128 :=
    (Finset.sum_le_sum fun i _ => hw_le _).trans (by simp; norm_num)
  simp only [sboxLeak, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, ← sub_mul, mul_pow]
  gcongr ?_ * _
  exact sq_le_sq' (by linarith [h0 k₀, h1 k₁]) (by linarith [h0 k₁, h1 k₀])

/-- **The floor bound with decoys** on AES blocks under the Hamming-weight model. -/
example (S : Byte ≃ Byte) (c : ℝ) (m N : ℕ) {v : ℝ≥0} {σsq : ℝ} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (x : Fin N → Fin 16 → Byte) (k₀ k₁ : Fin 16 → Byte) {A : Set (Fin N → Fin 1 → ℝ)}
    (hA : MeasurableSet A) :
    |(Measure.pi fun j => decoyTraceLaw (sboxLeak S hw fun _ => c) m v (x j) k₀).real A -
        (Measure.pi fun j => decoyTraceLaw (sboxLeak S hw fun _ => c) m v (x j) k₁).real A| ≤
      √(N * (128 * c) ^ 2 / (4 * σsq)) :=
  abs_measureReal_pi_decoyTraceLaw_sub_le _ m hσ hv (fun j => sq_sboxLeak_sub_le S c (x j) k₀ k₁) hA

/-- A test of advantage `δ` needs `4 δ² σ² ≤ N (128 c)²` traces. -/
example (S : Byte ≃ Byte) (c : ℝ) (m N : ℕ) {v : ℝ≥0} {σsq δ : ℝ} (hσ : 0 < σsq)
    (hv : σsq ≤ v) (x : Fin N → Fin 16 → Byte) (k₀ k₁ : Fin 16 → Byte)
    {A : Set (Fin N → Fin 1 → ℝ)} (hA : MeasurableSet A) (hδ : 0 ≤ δ)
    (hadv : δ ≤
      |(Measure.pi fun j => decoyTraceLaw (sboxLeak S hw fun _ => c) m v (x j) k₀).real A -
        (Measure.pi fun j => decoyTraceLaw (sboxLeak S hw fun _ => c) m v (x j) k₁).real A|) :
    4 * δ ^ 2 * σsq ≤ N * (128 * c) ^ 2 :=
  four_mul_sq_mul_le_of_le_abs_measureReal_pi_decoyTraceLaw_sub _ m hσ hv
    (fun j => sq_sboxLeak_sub_le S c (x j) k₀ k₁) hA hδ hadv

end Cslib.Probability.DecoyCoresTests
