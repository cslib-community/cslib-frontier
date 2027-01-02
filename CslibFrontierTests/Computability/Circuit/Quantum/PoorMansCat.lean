/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.ParityHalvingAC0

/-!
# Tests for `CslibFrontier.Computability.Circuit.Quantum.PoorMansCat`

Strict-`module` client tests exercising binary register encoding, shifted `p`-cat states, the
Round-1 depth-3 poor man's `p`-cat preparation circuit, the Round-2 depth-2 coherent phase-QFT
readout circuit, and the computable verifier subset selector `parityHalvingMonoSubset`.
-/

namespace CslibFrontierTests.Computability.Circuit.Quantum.PoorMansCat

open Cslib.Quantum

/-- Concrete Round-1 out-of-range zero-probability boundary witness on `n = 3, p = 3`. -/
example :
    let wBad : Fin (2 * Nat.clog 2 3) → Bool := encodeRegs 2 (Nat.clog 2 3) ![3, 0]
    measureProb (Circuit.run (poorMansCatCircuit 3 3 (by omega)) (fun _ => false))
      (Finset.univ.filter fun u => u ∘ catBondEmb 3 3 = wBad) = 0 := by
  intro wBad
  refine poorMansCat_bondProb_outOfRange 3 3 (by omega) (by omega) wBad ⟨0, ?_⟩
  have hdec : decodeRegs wBad 0 = 3 :=
    decodeRegs_encodeRegs ![3, 0] (fun i => by fin_cases i <;> decide) 0
  omega

/-- Concrete Round-2 depth-2 phase-QFT parity readout for `p = 2, n = 3` on a weight-2 input:
measuring data parity succeeds with exact probability `1` for `false`. -/
example :
    let φ : Fin 2 → ℂ := fun a => if a = 0 then 1 else -1
    have hφ : ∀ a, ‖φ a‖ = 1 := fun a => by fin_cases a <;> simp [φ]
    let x : Cslib.BitString 3 := ![true, false, true]
    measureProb
      (Circuit.eval (catPhaseQftCircuit 2 3 (by omega) φ hφ)
        (tensorInputState x (shiftedCatState 2 3 (fun _ => 0))))
      (Finset.univ.filter fun u =>
        Cslib.parity 3 (fun i =>
          (u ∘ round2DataEmb 2 3) (regEmb 3 (Nat.clog 2 2) i ⟨0, by rw [clog_two_two]; omega⟩)) =
          false) = 1 := by
  intro φ hφ x
  rw [catPhaseQft_two_measure_parity 3 (by omega) φ hφ (fun _ => 0) 0 x (fun _ _ => rfl) false]
  have hw : Cslib.BitString.weight x = 2 := by decide
  rw [hw]
  have h0 : φ 0 = 1 := rfl
  have h1 : φ 1 = -1 := rfl
  rw [h0, h1]
  norm_num

/-- Positive `n = 3` witness for computable `parityHalvingMonoSubset`: on bond outcome `z = ![1, 0]`
(`prefixSum = ![0, 1, 1]`), color `0` has size `1 < 3/2`, so the selector deterministically picks
the color-`1` fiber `{1, 2}` and accepts even-weight `![false, true, true]` inside
`evenSupported`. -/
example :
    let z : Fin 2 → Fin 2 := ![1, 0]
    let x : Cslib.BitString 3 := ![false, true, true]
    parityHalvingMonoSubset 3 z = {1, 2} ∧
    (0 : Fin 3) ∉ parityHalvingMonoSubset 3 z ∧
    (1 : Fin 3) ∈ parityHalvingMonoSubset 3 z ∧
    (2 : Fin 3) ∈ parityHalvingMonoSubset 3 z ∧
    x ∈ evenSupported (parityHalvingMonoSubset 3 z) := by
  intro z x
  have h0 : prefixSum 2 3 (by omega) z 0 = 0 := prefixSum_zero 2 3 (by omega) (by omega) z
  have h1 : prefixSum 2 3 (by omega) z 1 = 1 :=
    Fin.ext (by simpa [h0, z] using prefixSum_succ 2 3 (by omega) z 0)
  have h2 : prefixSum 2 3 (by omega) z 2 = 1 :=
    Fin.ext (by simpa [h1, z] using prefixSum_succ 2 3 (by omega) z 1)
  have hps : prefixSum 2 3 (by omega) z = ![0, 1, 1] := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hsub : parityHalvingMonoSubset 3 z = {1, 2} := by
    ext i
    rw [mem_parityHalvingMonoSubset_iff, hps]
    fin_cases i <;> decide
  refine ⟨hsub, ?_, ?_, ?_, ?_⟩
  · rw [hsub]
    decide
  · rw [hsub]
    decide
  · rw [hsub]
    decide
  · rw [hsub]
    simp only [evenSupported, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun i hi => by fin_cases i <;> simp [x] at hi ⊢, by decide⟩

/-- Positive `n = 2` tie-breaking witness for computable `parityHalvingMonoSubset`: on `z = ![1]`
(`prefixSum = ![0, 1]`), colors `0` and `1` tie with size `1` each (`2 ≤ 2 * 1`), and ties break
deterministically in favor of color `0`, selecting `{0}`. -/
example :
    let z : Fin 1 → Fin 2 := ![1]
    parityHalvingMonoSubset 2 z = {0} ∧
    (0 : Fin 2) ∈ parityHalvingMonoSubset 2 z ∧
    (1 : Fin 2) ∉ parityHalvingMonoSubset 2 z := by
  intro z
  have h0 : prefixSum 2 2 (by omega) z 0 = 0 := prefixSum_zero 2 2 (by omega) (by omega) z
  have h1 : prefixSum 2 2 (by omega) z 1 = 1 :=
    Fin.ext (by simpa [h0, z] using prefixSum_succ 2 2 (by omega) z 0)
  have hps : prefixSum 2 2 (by omega) z = ![0, 1] := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hsub : parityHalvingMonoSubset 2 z = {0} := by
    ext i
    rw [mem_parityHalvingMonoSubset_iff, hps]
    fin_cases i <;> decide
  refine ⟨hsub, ?_, ?_⟩
  · rw [hsub]
    decide
  · rw [hsub]
    decide

/-- Negative witness for `parityHalvingMonoSubset`: an even-weight input `x = ![true, true, false]`
supported across both prefix-sum colors (`0` at site `0` and `1` at site `1`) for `z = ![1, 0]`
fails both `supportedOn (parityHalvingMonoSubset 3 z) x` and
`x ∈ evenSupported (parityHalvingMonoSubset 3 z)`. -/
example :
    let z : Fin 2 → Fin 2 := ![1, 0]
    let x : Cslib.BitString 3 := ![true, true, false]
    Cslib.parity 3 x = false ∧
    ¬ supportedOn (parityHalvingMonoSubset 3 z) x ∧
    x ∉ evenSupported (parityHalvingMonoSubset 3 z) := by
  intro z x
  have h0 : prefixSum 2 3 (by omega) z 0 = 0 := prefixSum_zero 2 3 (by omega) (by omega) z
  have h1 : prefixSum 2 3 (by omega) z 1 = 1 :=
    Fin.ext (by simpa [h0, z] using prefixSum_succ 2 3 (by omega) z 0)
  have h2 : prefixSum 2 3 (by omega) z 2 = 1 :=
    Fin.ext (by simpa [h1, z] using prefixSum_succ 2 3 (by omega) z 1)
  have hps : prefixSum 2 3 (by omega) z = ![0, 1, 1] := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have h0_not : (0 : Fin 3) ∉ parityHalvingMonoSubset 3 z := by
    rw [mem_parityHalvingMonoSubset_iff, hps]
    decide
  have hnsup : ¬ supportedOn (parityHalvingMonoSubset 3 z) x :=
    fun hsup => h0_not (hsup 0 rfl)
  refine ⟨by decide, hnsup, fun hx => hnsup (Finset.mem_filter.1 hx).2.1⟩

end CslibFrontierTests.Computability.Circuit.Quantum.PoorMansCat
