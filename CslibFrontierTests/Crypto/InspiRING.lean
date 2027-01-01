/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Concrete
import CslibFrontier.Crypto.Negligible.Basic

/-!
# Concrete Witnesses and Assumption Nonvacuity for InspiRING Ring Packing

External-module computable checks, multi-premise non-vacuity witnesses, and assumption nonvacuity
for `CslibFrontier.Crypto.Computational.RLWE.InspiRING` and `InspiRING.Concrete`:

1. **Direct computable evaluations** (proved by `decide` without theorem rewriting):
   negacyclic reversal inner-product embedding at `d = 4, q = 17` and algebraic phase recovery of
   unfused `preprocessPack` across two distinct online body vectors (algebraic-only check, not a
   multi-query privacy guarantee).
2. **Concrete multi-premise witnesses at `d = 4, q = 17, b = 2, ℓ = 3`** (`witness_d4_q17` and
   fused `preprocessMasks` + `evalPreprocessedMasks` witness): verifies `(2^2 : ZMod 17)⁻¹ = 13`,
   algebraic phase recovery via `pack_phase_encryptLWEQueries` (`432` bound for unfused
   `preprocessPack`) and `fusedPack_phase_encryptLWEQueries` (`kb`-free `preprocessMasks` with
   `4`-fold tighter `108` bound), plus a negative mask-reuse check showing `b₁ - b₂ = msg₁ - msg₂`
   on reused `(s, a)` with zero error.
3. **Key-decoupling nonvacuity & finite-control witnesses**
   (`not_automorphCircularSecure_zeroNoise`, `inspiRINGKeyBundleSlack`, schedule-only existential
   overhead extraction from `clientView_controlWithin_hybrid` across two distinct `kskError` laws
   and a threshold bound `ε_K`, and zero-noise `ControlProfile` refutations): reuses
   `advantage_circularZeroNoise_firstKsk5BodyZeroDist` to prove `¬ AutomorphCircularSecure` at
   `m = 1` (`d = 2`), `Q = 1`, `q = 2`, `b = 1`, `ℓ = 1` with advantage `1 / 2`, and checks the
   `< 1` slack transition and uniform zero-noise breaks.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.InspiRING

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.InspiRING Turing.MultiTapeTM
open scoped Matrix NNReal

/-! ### Concrete Multi-Premise Witness at `d = 4, q = 17, b = 2, ℓ = 3` -/

private def witnessS : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]

private def witnessA : Fin (2 ^ 2) → Fin (2 ^ 2) → ZMod 17 :=
  ![![3, 14, 5, 11], ![7, 2, 9, 1], ![4, 13, 6, 8], ![10, 15, 12, 3]]

private def witnessMsg₁ : Fin (2 ^ 2) → ZMod 17 := ![2, 5, 11, 14]
private def witnessMsg₂ : Fin (2 ^ 2) → ZMod 17 := ![9, 1, 16, 4]

private def witnessKsk5A : Fin 3 → Negacyclic (ZMod 17) (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![2, 3, 5, 7], Negacyclic.ofCoeffs ![11, 1, 4, 6],
    Negacyclic.ofCoeffs ![8, 9, 2, 13]]

private def witnessKskNegA : Fin 3 → Negacyclic (ZMod 17) (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![6, 12, 1, 4], Negacyclic.ofCoeffs ![3, 8, 15, 2],
    Negacyclic.ofCoeffs ![14, 5, 7, 10]]

private def witnessE5 : Fin 3 → Negacyclic ℤ (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![1, 0, -1, 0], Negacyclic.ofCoeffs ![0, -1, 0, 1],
    Negacyclic.ofCoeffs ![1, -1, 1, 0]]

private def witnessENeg : Fin 3 → Negacyclic ℤ (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![0, 1, 0, -1], Negacyclic.ofCoeffs ![-1, 0, 1, 0],
    Negacyclic.ofCoeffs ![0, 1, -1, 1]]

private def witnessKeyBundle (e5 eNeg : Fin 3 → Negacyclic ℤ (2 ^ 2)) :
    KeyBundle (2 ^ 2) 17 3 where
  ksk5 := ⟨fun j => ⟨witnessKsk5A j, witnessKsk5A j * witnessS +
    (2 ^ (j.val * 2) : ZMod 17) • galoisAutomorph 5 odd_five witnessS + castPoly (e5 j)⟩⟩
  kskNeg := ⟨fun j => ⟨witnessKskNegA j, witnessKskNegA j * witnessS +
    (2 ^ (j.val * 2) : ZMod 17) •
      galoisAutomorph (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) witnessS +
      castPoly (eNeg j)⟩⟩

private theorem witnessInv4 : (2 ^ 2 : ZMod 17)⁻¹ = 13 := by
  have hmul : (2 ^ 2 : ZMod 17) * 13 = 1 := by decide
  have hinv : (2 ^ 2 : ZMod 17) * (2 ^ 2 : ZMod 17)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ⟨⟨2 ^ 2, 13, hmul, by decide⟩, rfl⟩
  calc (2 ^ 2 : ZMod 17)⁻¹ = (2 ^ 2 : ZMod 17)⁻¹ * ((2 ^ 2 : ZMod 17) * 13) := by
        rw [hmul, mul_one]
    _ = ((2 ^ 2 : ZMod 17) * (2 ^ 2 : ZMod 17)⁻¹) * 13 := by ring
    _ = 13 := by rw [hinv, one_mul]

/-- Direct computable checks (by `decide`, without theorem rewriting) of `negacyclicRev`
inner-product embedding, `traceChain2KSK` slot isolation, and algebraic phase recovery for unfused
per-slot `preprocessPack` across two distinct online LWE body vectors at
`d = 4, q = 17, b = 2, ℓ = 3` (reusing `(s, a)` here is an algebraic-only check, not a multi-query
privacy guarantee). -/
example :
    let kb₀ := witnessKeyBundle (fun _ => 0) (fun _ => 0)
    let pre₀ := preprocessPack 2 witnessA kb₀
    let qs₁ := encryptLWEQueries witnessS witnessA 0 witnessMsg₁
    let qs₂ := encryptLWEQueries witnessS witnessA 0 witnessMsg₂
    (negacyclicRev (witnessA 0) * witnessS).coeffs ⟨0, by decide⟩ =
        witnessA 0 ⬝ᵥ witnessS.coeffs ∧
      (traceChain2KSK 2 kb₀ ⟨(13 : ZMod 17) • negacyclicRev (witnessA 0), 0⟩).phase witnessS =
        Negacyclic.ofCoeffs ![-(witnessA 0 ⬝ᵥ witnessS.coeffs), 0, 0, 0] ∧
      (pack pre₀ qs₁.bodies).phase witnessS = Negacyclic.ofCoeffs witnessMsg₁ ∧
      (pack pre₀ qs₂.bodies).phase witnessS = Negacyclic.ofCoeffs witnessMsg₂ := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;>
    (simp only [preprocessPack, witnessInv4]; decide)

/-- Concrete multi-premise witness at `d = 4 = 2^2`, odd prime `q = 17` (`4⁻¹ = 13`), `b = 2`,
`ℓ = 3` (`17 ≤ 64`): verifies algebraic phase recovery across two distinct online body vectors via
`pack_phase_encryptLWEQueries` (reusing `(s, a)` is an algebraic-only check, not a multi-query
privacy guarantee) and exercises nonzero KSK errors (`packNoise ≠ 0`) with unfused per-slot
`ℓ_∞` noise bound `‖e_pack‖_∞ ≤ 4 * 3 * 3 * 4 * (2^2 - 1) * 1 = 432`. -/
theorem witness_d4_q17 :
    let kb₀ := witnessKeyBundle (fun _ => 0) (fun _ => 0)
    let kb₁ := witnessKeyBundle witnessE5 witnessENeg
    let pre₀ := preprocessPack 2 witnessA kb₀
    let pre₁ := preprocessPack 2 witnessA kb₁
    let qs₁ := encryptLWEQueries witnessS witnessA 0 witnessMsg₁
    let qs₂ := encryptLWEQueries witnessS witnessA 0 witnessMsg₂
    let e_pack := packNoise 2 witnessA kb₁ witnessE5 witnessENeg
    ((2 ^ 2 : ZMod 17)⁻¹ = 13 ∧ e_pack ≠ 0) ∧
      ((pack pre₀ qs₁.bodies).phase witnessS = Negacyclic.ofCoeffs witnessMsg₁ ∧
        (pack pre₀ qs₂.bodies).phase witnessS = Negacyclic.ofCoeffs witnessMsg₂) ∧
      ((pack pre₁ qs₁.bodies).phase witnessS =
          Negacyclic.ofCoeffs witnessMsg₁ + castPoly e_pack ∧
        ∀ i : Fin (2 ^ 2), |e_pack.coeffs i| ≤ 432) := by
  dsimp only
  have hkb (e5 eNeg : Fin 3 → Negacyclic ℤ (2 ^ 2)) :
      IsKeyBundle 2 witnessS (witnessKeyBundle e5 eNeg) e5 eNeg :=
    ⟨fun j => by simp only [Ciphertext.phase, witnessKeyBundle]; abel,
     fun j => by simp only [Ciphertext.phase, witnessKeyBundle]; abel⟩
  have hzero :
      packNoise 2 witnessA (witnessKeyBundle (fun _ => 0) (fun _ => 0))
        (fun _ => 0) (fun _ => 0) = 0 := by
    have hbd := abs_packNoise_le (m := 2) (q := 17) (ℓ := 3) (B_ksk := 0) (by decide) 2
      witnessA (witnessKeyBundle (fun _ => 0) (fun _ => 0)) (fun _ => 0) (fun _ => 0)
      (fun _ _ => by simp) (fun _ _ => by simp)
    ext i
    simpa only [packNoiseBound, mul_zero, Nat.cast_zero, abs_nonpos_iff,
      Negacyclic.coeffs_zero, Pi.zero_apply] using hbd i
  have hph_clean (msg : Fin (2 ^ 2) → ZMod 17) :
      (pack (preprocessPack 2 witnessA (witnessKeyBundle (fun _ => 0) (fun _ => 0)))
        (encryptLWEQueries witnessS witnessA 0 msg).bodies).phase witnessS =
      Negacyclic.ofCoeffs msg := by
    have h := pack_phase_encryptLWEQueries (m := 2) (q := 17) (ℓ := 3) (by decide) ⟨8, rfl⟩ 2
      (by decide) witnessS (witnessKeyBundle (fun _ => 0) (fun _ => 0)) (fun _ => 0) (fun _ => 0)
      (hkb _ _) witnessA 0 msg
    simpa only [encryptLWEQueries, hzero, map_zero, add_zero, Pi.zero_apply, zero_add] using h
  have he5 : ∀ (j : Fin 3) (i : Fin (2 ^ 2)), |(witnessE5 j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have heNeg : ∀ (j : Fin 3) (i : Fin (2 ^ 2)), |(witnessENeg j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have hnoisy_ph := pack_phase_encryptLWEQueries (m := 2) (q := 17) (ℓ := 3) (by decide)
    ⟨8, rfl⟩ 2 (by decide) witnessS (witnessKeyBundle witnessE5 witnessENeg) witnessE5 witnessENeg
    (hkb _ _) witnessA 0 witnessMsg₁
  have hnoisy_bd := abs_packNoise_le (m := 2) (q := 17) (ℓ := 3) (B_ksk := 1) (by decide) 2
    witnessA (witnessKeyBundle witnessE5 witnessENeg) witnessE5 witnessENeg he5 heNeg
  have hne : packNoise 2 witnessA (witnessKeyBundle witnessE5 witnessENeg) witnessE5 witnessENeg ≠
      0 := by
    simp only [packNoise, witnessInv4]
    decide
  refine ⟨⟨witnessInv4, hne⟩, ⟨hph_clean witnessMsg₁, hph_clean witnessMsg₂⟩,
    ⟨by simpa only [encryptLWEQueries, Pi.zero_apply, zero_add] using hnoisy_ph,
     fun i => (hnoisy_bd i).trans (by decide)⟩⟩

/-- Positive fused-packing witness at `d = 4, q = 17, b = 2, ℓ = 3` and negative mask-reuse check:
`preprocessMasks witnessA` is strictly `kb`-free (shared across `kb₀` and `kb₁`),
`evalPreprocessedMasks` recovers both plaintexts with `4`-fold tighter noise bound `108` vs `432`
(`fusedPackNoiseBound 2 2 3 1 = 108 < 432 = packNoiseBound 2 2 3 1`), and reusing `(s, a)` across
two zero-error `encryptLWEQueries` batches directly leaks `b₁ - b₂ = msg₁ - msg₂`. -/
example :
    let masks := preprocessMasks witnessA
    let kb₀ := witnessKeyBundle (fun _ => 0) (fun _ => 0)
    let kb₁ := witnessKeyBundle witnessE5 witnessENeg
    let qs₁ := encryptLWEQueries witnessS witnessA 0 witnessMsg₁
    let qs₂ := encryptLWEQueries witnessS witnessA 0 witnessMsg₂
    let e_fused := fusedPackNoise 2 kb₁ witnessE5 witnessENeg masks
    (fusedPackNoiseBound 2 2 3 1 = 108 ∧ packNoiseBound 2 2 3 1 = 432) ∧
      ((pack (evalPreprocessedMasks 2 kb₀ masks) qs₁.bodies).phase witnessS =
          Negacyclic.ofCoeffs witnessMsg₁ ∧
        (pack (evalPreprocessedMasks 2 kb₁ masks) qs₁.bodies).phase witnessS =
          Negacyclic.ofCoeffs witnessMsg₁ + castPoly e_fused ∧
        e_fused ≠ 0 ∧ ∀ i : Fin (2 ^ 2), |e_fused.coeffs i| ≤ 108) ∧
      ((∀ i : Fin (2 ^ 2), qs₁.bodies i - qs₂.bodies i = witnessMsg₁ i - witnessMsg₂ i) ∧
        qs₁.bodies 0 - qs₂.bodies 0 ≠ 0) := by
  dsimp only
  have hkb (e5 eNeg : Fin 3 → Negacyclic ℤ (2 ^ 2)) :
      IsKeyBundle 2 witnessS (witnessKeyBundle e5 eNeg) e5 eNeg :=
    ⟨fun j => by
        simp only [Ciphertext.phase, witnessKeyBundle]
        abel,
      fun j => by
        simp only [Ciphertext.phase, witnessKeyBundle]
        abel⟩
  have hzero :
      fusedPackNoise 2 (witnessKeyBundle (fun _ => 0) (fun _ => 0)) (fun _ => 0) (fun _ => 0)
        (preprocessMasks witnessA) = 0 := by
    have hbd := abs_fusedPackNoise_le (m := 2) (q := 17) (ℓ := 3) (B_ksk := 0) (by decide) 2
      (witnessKeyBundle (fun _ => 0) (fun _ => 0)) (fun _ => 0) (fun _ => 0)
      (fun _ _ => by simp) (fun _ _ => by simp) (preprocessMasks witnessA)
    ext i
    simpa only [fusedPackNoiseBound, mul_zero, Nat.cast_zero, abs_nonpos_iff,
      Negacyclic.coeffs_zero, Pi.zero_apply] using hbd i
  have hph0 := fusedPack_phase_encryptLWEQueries (m := 2) (q := 17) (ℓ := 3) (by decide)
    ⟨8, rfl⟩ 2 (by decide) witnessS (witnessKeyBundle (fun _ => 0) (fun _ => 0))
    (fun _ => 0) (fun _ => 0) (hkb _ _) witnessA 0 witnessMsg₁
  have hph1 := fusedPack_phase_encryptLWEQueries (m := 2) (q := 17) (ℓ := 3) (by decide)
    ⟨8, rfl⟩ 2 (by decide) witnessS (witnessKeyBundle witnessE5 witnessENeg)
    witnessE5 witnessENeg (hkb _ _) witnessA 0 witnessMsg₁
  have he5 : ∀ (j : Fin 3) (i : Fin (2 ^ 2)), |(witnessE5 j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have heNeg : ∀ (j : Fin 3) (i : Fin (2 ^ 2)), |(witnessENeg j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have hbd1 := abs_fusedPackNoise_le (m := 2) (q := 17) (ℓ := 3) (B_ksk := 1) (by decide) 2
    (witnessKeyBundle witnessE5 witnessENeg) witnessE5 witnessENeg he5 heNeg
    (preprocessMasks witnessA)
  have hne : fusedPackNoise 2 (witnessKeyBundle witnessE5 witnessENeg) witnessE5 witnessENeg
      (preprocessMasks witnessA) ≠ 0 := by
    simp only [fusedPackNoise, preprocessMasks, witnessInv4]
    decide
  refine ⟨⟨by decide, by decide⟩,
    ⟨by simpa only [encryptLWEQueries, hzero, map_zero, add_zero, Pi.zero_apply, zero_add] using
        hph0,
      by simpa only [encryptLWEQueries, Pi.zero_apply, zero_add] using hph1,
      hne, fun i => (hbd1 i).trans (by decide)⟩,
    ⟨fun i => by
        simp only [encryptLWEQueries, Pi.zero_apply, add_zero]
        ring,
      by decide⟩⟩

/-! ### Nonvacuity of `InspiRING.AutomorphCircularSecure` -/

private noncomputable def zeroSecret : ℕ → PMF (Fin 1 → Fin (2 ^ 1) → ZMod 2) :=
  fun _ => PMF.pure 0

private noncomputable def zeroKskErr : ℕ → PMF (Negacyclic (ZMod 2) (2 ^ 1)) :=
  fun _ => PMF.pure 0

private noncomputable def zeroQueryErr : ℕ → PMF (Fin 1 → Fin (2 ^ 1) → ZMod 2) :=
  fun _ => PMF.pure 0

/-- `InspiRING.AutomorphCircularSecure` fails at `m = 1` (`d = 2`), `Q = 1`, `q = 2`, `b = 1`,
`ℓ = 1` when secret, KSK error, and query error are point-mass zero: inspecting the first body
coefficient of `ksk5` via `firstKsk5BodyZeroDist` achieves constant advantage `1 / 2`. -/
theorem not_automorphCircularSecure_zeroNoise :
    ¬ AutomorphCircularSecure (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
      zeroSecret zeroKskErr zeroQueryErr := by
  intro hcirc
  have hneg := hcirc firstKsk5BodyZeroDist isPPT_firstKsk5BodyZeroDist
  have hadv (κ : ℕ) : Game.advantage
      (distinguishingGame
        (circularRealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
          zeroSecret zeroKskErr zeroQueryErr κ) (firstKsk5BodyZeroDist κ))
      (distinguishingGame
        (circularHybridEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
          zeroSecret zeroQueryErr κ) (firstKsk5BodyZeroDist κ)) = 2⁻¹ := by
    unfold zeroSecret zeroKskErr
    rw [advantage_circularZeroNoise_firstKsk5BodyZeroDist (b := fun _ => 1) (ℓ := fun _ => 1)
      zeroQueryErr (κ := κ) (by decide), ← NNReal.coe_inj, NNReal.coe_sub (by norm_num)]
    norm_num
  exact not_negligible_const (by norm_num) (hneg.congr hadv)

/-! ### Finite-Control Concrete Slack Regime and Zero-Noise Refutations -/

example :
    1 < inspiRINGKeyBundleSlack 2 3 6 ∧ inspiRINGKeyBundleSlack 2 3 7 < 1 := by
  simp only [inspiRINGKeyBundleSlack]
  constructor
  · rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  · rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num

example :
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
        ¬ Game.IndistinguishableWithin
          (fun W n => distinguishingGame
            (circularRealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
              (fun _ => 1) zeroSecret zeroKskErr zeroQueryErr n) (W n))
          (fun W n => distinguishingGame
            (circularHybridEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
              zeroSecret zeroQueryErr n) (W n))
          WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0))) ∧
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
        ¬ Game.IndistinguishableWithin
          (fun W n => distinguishingGame
            (clientViewEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
              (fun _ => 1) zeroSecret zeroKskErr zeroQueryErr (fun _ _ => 0) n) (W n))
          (fun W n => distinguishingGame
            (uniformViewEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) n) (W n))
          WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0))) ∧
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
        ¬ Game.IndistinguishableWithin
          (fun W n => distinguishingGame
            (clientViewEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
              (fun _ => 1) zeroSecret zeroKskErr zeroQueryErr (fun _ _ => 0) n) (W n))
          (fun W n => distinguishingGame
            (clientViewEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
              (fun _ => 1) zeroSecret zeroKskErr zeroQueryErr (fun _ _ => 1) n) (W n))
          WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0))) := by
  obtain ⟨B₁, hB₁, hcirc⟩ := exists_withinDistinguisherControl_circularZeroNoise
  obtain ⟨B₂, hB₂, hview⟩ := exists_withinDistinguisherControl_clientViewZeroNoise
  obtain ⟨B₃, hB₃, hfix⟩ := exists_withinDistinguisherControl_fixedQueries_zeroNoise
  have hlt : (1 / 4 : ℝ≥0) < 1 - ((2 : ℕ) : ℝ≥0)⁻¹ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by norm_num)]
    norm_num
  refine ⟨⟨B₁, hB₁, hcirc zeroQueryErr 0 (by decide) hlt⟩,
    ⟨B₂, hB₂, hview zeroKskErr 0 (by decide) hlt⟩,
    ⟨B₃, hB₃, hfix zeroKskErr 0 (by decide) (by decide) (by norm_num)⟩⟩

/-- Schedule-only existential witness for `clientView_controlWithin_hybrid`: extracts a single
fixed overhead tuple `(kC, sC, cC, dC)` ahead of the distribution and error-bound choices, then
applies that same tuple to two distinct `kskError` laws (`PMF.pure 0` vs `PMF.pure 1`) and a
threshold bound `ε_K` with `K = B₀.tapes + kC + 1 > B₀.tapes + kC`, confirming
`ε_K 0 (prepareControlProfile kC sC cC dC B₀) = 0 < 1` rather than trivializing to `1`. -/
example :
    let m : ℕ → ℕ := fun _ => 1
    let Q : ℕ → ℕ := fun _ => 1
    let q : ℕ → ℕ := fun _ => 2
    let msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ) := fun _ _ => 0
    let kskErr₁ : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)) := fun _ => PMF.pure 0
    let kskErr₂ : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)) := fun _ => PMF.pure 1
    let B₀ : Probability.ControlTime.ControlProfile :=
      { tapes := 3, states := 5, profile := fun _ => 1 }
    kskErr₁ 0 ≠ kskErr₂ 0 ∧
      ∃ kC sC cC dC : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧
        let K := B₀.tapes + kC + 1
        let ε_K : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0 :=
          fun _ B => if B.tapes < K then 0 else 1
        ε_K 0 (Probability.ControlTime.prepareControlProfile kC sC cC dC B₀) = 0 ∧
          Game.IndistinguishableWithin
            (fun W κ => distinguishingGame
              (clientViewEnsemble m Q q (fun _ => 1) (fun _ => 0) zeroSecret kskErr₁ zeroQueryErr
                msg κ) (W κ))
            (fun W κ => distinguishingGame
              (hybridViewEnsemble m Q q (fun _ => 0) zeroSecret zeroQueryErr msg κ) (W κ))
            WithinDistinguisherControl
            (fun κ B => ε_K κ (Probability.ControlTime.prepareControlProfile kC sC cC dC B)) ∧
          Game.IndistinguishableWithin
            (fun W κ => distinguishingGame
              (clientViewEnsemble m Q q (fun _ => 1) (fun _ => 0) zeroSecret kskErr₂ zeroQueryErr
                msg κ) (W κ))
            (fun W κ => distinguishingGame
              (hybridViewEnsemble m Q q (fun _ => 0) zeroSecret zeroQueryErr msg κ) (W κ))
            WithinDistinguisherControl
            (fun κ B => ε_K κ (Probability.ControlTime.prepareControlProfile kC sC cC dC B)) := by
  intro m Q q msg kskErr₁ kskErr₂ B₀
  have hne : kskErr₁ 0 ≠ kskErr₂ 0 := by
    intro h
    have h0 := congrArg (fun p : PMF (Negacyclic (ZMod (q 0)) (2 ^ m 0)) => p 0) h
    have hne0 : (0 : Negacyclic (ZMod (q 0)) (2 ^ m 0)) ≠ 1 := by
      intro heq
      have hc := congrArg (fun p : Negacyclic (ZMod (q 0)) (2 ^ m 0) => p.coeffs 0) heq
      revert hc
      decide
    dsimp only [kskErr₁, kskErr₂] at h0
    rw [PMF.pure_apply, PMF.pure_apply, ite_eq_left rfl, ite_eq_right hne0] at h0
    exact one_ne_zero h0
  have hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary :=
    ComputableInPolyTime.const 2
  have hQ : ComputableInPolyTime Q encUnary encUnary := ComputableInPolyTime.const 1
  have hq : ComputableInPolyTime q encUnary encNat := ComputableInPolyTime.const 2
  have hmsg : ComputableInPolyTime (fun κ => msgCoeffs (msg κ)) encUnary (encList encNat) :=
    ComputableInPolyTime.const [0]
  obtain ⟨kC, sC, cC, dC, hcC, hdC, hlift⟩ :=
    clientView_controlWithin_hybrid (m := m) (Q := Q) (q := q) (msg := msg) hd hQ hq hmsg
  let K := B₀.tapes + kC + 1
  let ε_K : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0 :=
    fun _ B => if B.tapes < K then 0 else 1
  have hzero (err : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ))) :
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (circularRealEnsemble m Q q (fun _ => 1) (fun _ => 0) zeroSecret err zeroQueryErr κ)
          (W κ))
        (fun W κ => distinguishingGame
          (circularHybridEnsemble m Q q (fun _ => 0) zeroSecret zeroQueryErr κ) (W κ))
        WithinDistinguisherControl ε_K := by
    intro κ B W _
    have hkb_sub : Subsingleton (KeyBundle (2 ^ m κ) (q κ) 0) :=
      ⟨fun x y => (keyBundleArrayEquiv _ _ _).injective (Subsingleton.elim _ _)⟩
    let kb0 : KeyBundle (2 ^ m κ) (q κ) 0 := ⟨⟨Fin.elim0⟩, ⟨Fin.elim0⟩⟩
    have hpmf (p : PMF (KeyBundle (2 ^ m κ) (q κ) 0)) : p = PMF.pure kb0 := by
      ext x
      have hx : x = kb0 := Subsingleton.elim x kb0
      subst hx
      have hsum : ∑ y : KeyBundle (2 ^ m κ) (q κ) 0, p y = 1 := by
        simpa only [tsum_fintype] using p.tsum_coe
      have hsingle : ∑ y : KeyBundle (2 ^ m κ) (q κ) 0, p y = p kb0 :=
        Finset.sum_eq_single kb0 (fun y _ hy => absurd (Subsingleton.elim y kb0) hy)
          (fun hmem => absurd (Finset.mem_univ kb0) hmem)
      rw [← hsingle, hsum, PMF.pure_apply_self]
    have heq : circularRealEnsemble m Q q (fun _ => 1) (fun _ => 0) zeroSecret err zeroQueryErr κ =
        circularHybridEnsemble m Q q (fun _ => 0) zeroSecret zeroQueryErr κ := by
      simp only [circularRealEnsemble, circularHybridEnsemble, realBaseLaw, hybridBaseLaw,
        ModuleLWE.sampleLaw, hpmf, Bind.bind, Pure.pure, PMF.pure_bind, PMF.bind_bind]
    dsimp only
    rw [heq, Game.advantage_self]
    exact bot_le
  have hlt : (Probability.ControlTime.prepareControlProfile kC sC cC dC B₀).tapes < K := by
    simp only [Probability.ControlTime.prepareControlProfile, K]
    omega
  refine ⟨hne, kC, sC, cC, dC, hcC, hdC, ite_eq_left hlt,
    hlift (hzero kskErr₁), hlift (hzero kskErr₂)⟩

end CslibFrontierTests.Crypto.InspiRING
