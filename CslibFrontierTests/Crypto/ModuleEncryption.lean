/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Crypto.Computational.SIS.ModuleEncryption
import CslibFrontier.Crypto.Computational.SIS.ModuleEncryption.Native
import CslibFrontier.Crypto.Computational.SIS.ModuleEncryption.Sampling
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform

/-!
# Tests for Ring-LWE and Module-LWE Encryption, Native Codecs, and Secret Sampling

Concrete boundary and failure witnesses for:
1. Polynomial message encoding, threshold boundary, and RLWE/MLWE encryption round-trips and
   `(k + 1) × k` ciphertext embedding.
2. Certified native key generation and decryption edge dimensions (`k = 0`, `n = 0`, `q = 1`,
   128-bit modulus, strict threshold `7` vs `8`, and malformed `decodeIntBin` fallbacks).
3. Uniform-secret decryption failure rate (`7/16` over `ZMod 16`) vs small-secret CBD support.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ModuleEncryption

open Cslib Cslib.Crypto Cslib.Probability ProbComp Turing.MultiTapeTM
open scoped _root_.Matrix ENNReal NNReal

/-! ### 1. Encoding thresholds, RLWE/MLWE round-trip, and ciphertext embedding -/

-- Over `ZMod 17` (`q / 4 = 4`), error 3 decodes cleanly while error 5 flips `false` to `true`.
example : encodePolyMsg 17 ![false, true, true, false] = (![0, 8, 8, 0] : Fin 4 → ZMod 17) ∧
    decodePolyMsg (encodePolyMsg 17 ![false] + ![5]) = ![true] := by decide

private abbrev mlweA : Matrix (Fin 2) (Fin 2) (Fin 2 → ZMod 41) :=
  !![![13, 4], ![7, 22]; ![5, 19], ![31, 2]]
private abbrev mlweS : Fin 2 → Fin 2 → ZMod 41 := ![![1, -1], ![1, 0]]
private abbrev mlweE : Fin 2 → Fin 2 → ZMod 41 := ![![0, 1], ![-1, 1]]
private abbrev mlweR : Fin 2 → Fin 2 → ZMod 41 := ![![1, 1], ![-1, 0]]
private abbrev mlweE₁ : Fin 2 → Fin 2 → ZMod 41 := ![![1, 0], ![0, -1]]
private abbrev mlweE₂ : Fin 2 → ZMod 41 := ![-1, 1]

example :
    let pk := moduleLWEKeyGen mlweA mlweS mlweE
    moduleLWEDecrypt mlweS (moduleLWEEncrypt pk mlweR mlweE₁ mlweE₂ ![true, false]) =
        ![true, false] ∧
      extendCiphertext (moduleLWEEncrypt pk mlweR mlweE₁ mlweE₂ ![true, false]) =
        ModuleLWE.sample (extendPublicKeyMatrix pk) mlweR (Fin.cons mlweE₂ mlweE₁) +
          Fin.cons (encodePolyMsg 41 ![true, false]) 0 := by decide

/-! ### 2. Native decryption and key-generation edge cases -/

example :
    ∃ run : (((ℕ × ℕ) × ℕ) × List Bool × List Bool) → List Bool,
      ComputableInPolyTime run
        (encProd (encProd (encProd encUnary encUnary) encNat)
          (encProd encBits encBits)) encBits ∧
      run (((0, 2), 29), (ModuleSIS.encodeVec (0 : Fin 0 → Fin 2 → ℤ),
        SIS.encodeMatrix (extendCiphertext ((0, ![7, 8]) : ModuleLWECiphertext 0 2 29)))) =
        [false, true] ∧
      run (((1, 0), 29), (ModuleSIS.encodeVec (0 : Fin 1 → Fin 0 → ℤ),
        SIS.encodeMatrix (extendCiphertext ((0, 0) : ModuleLWECiphertext 1 0 29)))) = [] ∧
      run (((1, 2), 1), (ModuleSIS.encodeVec (![![0, 0]]),
        SIS.encodeMatrix (extendCiphertext ((0, 0) : ModuleLWECiphertext 1 2 1)))) =
        [false, false] := by
  obtain ⟨run, hnative, hrun⟩ := exists_computableInPolyTime_moduleLWEDecrypt
  refine ⟨run, hnative, ?_, ?_, ?_⟩
  · rw [hrun 0 2 29 (by decide)]; decide
  · rw [hrun 1 0 29 (by decide)]; rfl
  · rw [hrun 1 2 1 (by decide)]; decide

example : ∃ run : (((ℕ × ℕ) × ℕ) × List Bool × List Bool × List Bool) → List Bool,
    ComputableInPolyTime run
      (encProd (encProd (encProd encUnary encUnary) encNat)
        (encProd encBits (encProd encBits encBits))) encBits ∧
    run (((2, 2), 6),
      (ModuleSIS.encodeMatrix (!![![1, 2], ![3, 1]; ![2, 1], ![1, 1]] :
        Matrix (Fin 2) (Fin 2) (Fin 2 → ZMod 6)),
        (ModuleSIS.encodeVec (![![-1, 2], ![3, -2]]),
          ModuleSIS.encodeVec (![![1, -1], ![-2, 3]])))) =
      ModuleLWE.encodeSample
        ((!![![1, 2], ![3, 1]; ![2, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) (Fin 2 → ZMod 6)),
          ![![1, 2], ![5, 1]]) ∧
    run (((1, 1), 2 ^ 128 + 1),
      (ModuleSIS.encodeMatrix (0 : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod (2 ^ 128 + 1))),
        (ModuleSIS.encodeVec (![![2 ^ 128]]), ModuleSIS.encodeVec (![![-1]])))) =
      ModuleLWE.encodeSample
        ((0 : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod (2 ^ 128 + 1))), ![![-1]]) := by
  obtain ⟨run, hnative, hrun⟩ := exists_computableInPolyTime_moduleLWEKeyGen
  refine ⟨run, hnative, ?_, ?_⟩
  · rw [hrun 2 2 6 (by decide)]; congr 1; decide
  · rw [hrun 1 1 (2 ^ 128 + 1) (by decide)]; congr 1; decide

example : decodeIntBin [] = 0 ∧ decodeIntBin [true] = 0 ∧
    decodeIntBin [true, false, false] = 0 := by decide

/-! ### 3. Uniform-secret failure rate (`7/16`) vs small-secret CBD support -/

example : (![![1, -1]] : Fin 1 → Fin 2 → ZMod 32) ∈
    (PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 2 => LWE.noiseLaw 5 1).support := by
  rw [PMF.mem_support_pi_iff]; intro j
  rw [PMF.mem_support_pi_iff]; intro i
  fin_cases j; fin_cases i <;> apply (PMF.mem_support_map_iff _ _ _).mpr
  · exact ⟨1, (mem_support_sampleCenteredBinomial_iff 1 1).mpr (by decide), rfl⟩
  · exact ⟨-1, (mem_support_sampleCenteredBinomial_iff 1 (-1)).mpr (by decide), rfl⟩

private def outcome (a s r : ZMod 16) : Bool :=
  moduleLWEDecrypt (![![s]])
    (moduleLWEEncrypt (moduleLWEKeyGen (!![![a]]) (![![s]]) (![![1]]))
      (![![r]]) (![![1]]) (![1]) (![true])) 0

private theorem outcome_eq (a s r : ZMod 16) :
    outcome a s r = decide (4 < (9 + r - s).valMinAbs.natAbs) := by
  have hphase :
      (moduleLWEEncrypt (moduleLWEKeyGen (!![![a]]) (![![s]]) (![![1]]))
        (![![r]]) (![![1]]) (![1]) (![true])).2 -
        innerPoly (moduleLWEEncrypt (moduleLWEKeyGen (!![![a]]) (![![s]]) (![![1]]))
          (![![r]]) (![![1]]) (![1]) (![true])).1 (![![s]]) = ![9 + r - s] := by
    rw [moduleLWEDecrypt_phase_eq]
    ext i; fin_cases i
    simpa [encodePolyMsg, innerPoly, negacyclicMul, rotMatrix, Pi.smul_apply,
      smul_eq_mul, Function.comp_def, Matrix.vecHead] using
      (show (8 : ZMod 16) + (r - s + 1) = 9 + r - s by ring)
  unfold outcome moduleLWEDecrypt
  rw [hphase]
  rfl

-- With uniform secrets and errors 1 over `ZMod 16`, decryption of `true` succeeds only `7/16`.
example (a : ZMod 16) : (do
    let s ← PMF.uniformOfFintype (ZMod 16)
    let r ← PMF.uniformOfFintype (ZMod 16)
    pure (outcome a s r)) true = (7 / 16 : ℝ≥0∞) := by
  have hunif (s : ZMod 16) :
      (PMF.uniformOfFintype (ZMod 16)).map (outcome a s) =
        (PMF.uniformOfFintype (ZMod 16)).map (fun x => decide (4 < x.valMinAbs.natAbs)) := by
    calc
      _ = ((PMF.uniformOfFintype (ZMod 16)).map (· + (9 - s))).map
          (fun x => decide (4 < x.valMinAbs.natAbs)) := by
        rw [PMF.map_comp]
        congr 1 with r : 1
        rw [outcome_eq]; congr 4; change 9 + r - s = r + (9 - s); ring
      _ = _ := by rw [PMF.uniformOfFintype_map_add_right]
  have hlaw : (do
      let s ← PMF.uniformOfFintype (ZMod 16)
      let r ← PMF.uniformOfFintype (ZMod 16)
      pure (outcome a s r)) =
        (PMF.uniformOfFintype (ZMod 16)).map (fun x => decide (4 < x.valMinAbs.natAbs)) := by
    change (PMF.uniformOfFintype (ZMod 16)).bind
      (fun s => (PMF.uniformOfFintype (ZMod 16)).map (outcome a s)) = _
    simp only [hunif, PMF.bind_const]
  rw [hlaw, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  change (PMF.uniformOfFintype (ZMod 16)).toOuterMeasure
    {x | decide (4 < x.valMinAbs.natAbs) = true} = _
  rw [PMF.toOuterMeasure_uniformOfFintype]
  have hcard : (Finset.univ.filter (fun x : ZMod 16 =>
      decide (4 < x.valMinAbs.natAbs) = true)).card = 7 := by decide
  simp only [Set.mem_ofPred_eq] at *
  rw [hcard]
  norm_num [div_eq_mul_inv]

end CslibFrontierTests.Crypto.ModuleEncryption
