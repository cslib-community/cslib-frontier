/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Falcon.QROM
import Mathlib.Tactic.NormNum

/-!
# FALCON QROM EUF-CMA, NTRU Lattice, and Concrete Parameter Tests

External-module non-vacuity, algebraic, and concrete-parameter checks for
`CslibFrontier.Crypto.Computational.Falcon.QROM` (`FalconEUFCMA` and umbrella `QROM`).
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.FalconQROM

open Cslib Cslib.Crypto Cslib.Crypto.Falcon Cslib.Crypto.Falcon.QROM Cslib.Crypto.QROM
open Cslib.Probability Cslib.Quantum
open scoped BigOperators ENNReal NNReal Matrix Cslib.Probability.PMF

/-! ### 1. Negacyclic `rotMatrix` Invertibility and Concrete NTRU Trapdoor (`n = 1, q = 7`) -/

/-- Toy prime-modulus FALCON parameter set (`n = 1, q = 7, β² = 100`). -/
def toyParams : VerificationParams where
  n := 1
  q := 7
  squaredNormBound := 100
  q_pos := by decide

/-- Constant polynomial `c` in `Negacyclic ℤ 1`. -/
def constInt (c : ℤ) : Negacyclic ℤ toyParams.n :=
  Negacyclic.ofCoeffs (fun _ => c)

/-- Constant polynomial `c` in `Polynomial toyParams`. -/
def constMod (c : ZMod 7) : Polynomial toyParams :=
  Negacyclic.ofCoeffs (fun _ => c)

example : reduceRingHom toyParams (7 : Negacyclic ℤ toyParams.n) = 0 :=
  reduceRingHom_natCast_q toyParams

example :
    ∃ y : Negacyclic ℤ toyParams.n,
      (7 : Negacyclic ℤ toyParams.n) * y = (7 : Negacyclic ℤ toyParams.n) :=
  NTRUTrapdoor.exists_q_mul_of_reduceRingHom_eq_zero (P := toyParams)
    (7 : Negacyclic ℤ toyParams.n) (reduceRingHom_natCast_q toyParams)

private theorem constMod_two_mul_four : constMod 2 * constMod 4 = 1 := by
  ext i
  fin_cases i
  decide

example : rotMatrix (constMod 2).coeffs * rotMatrix (constMod 4).coeffs = 1 :=
  rotMatrix_mul_eq_one_of_mul_eq_one constMod_two_mul_four

example : IsUnit (rotMatrix (constMod 2).coeffs) :=
  isUnit_rotMatrix_of_isUnit (isUnit_iff_exists_inv.mpr ⟨constMod 4, constMod_two_mul_four⟩)

/-- Concrete NTRU trapdoor `(f, g, F, G) = (2, 3, 1, 5)` with `h = 5 mod 7`
(`2 * 5 - 3 * 1 = 7`). -/
def toyNTRU : NTRUTrapdoor toyParams where
  f := constInt 2
  g := constInt 3
  F := constInt 1
  G := constInt 5
  h := constMod 5
  ntruEq := by
    ext i
    fin_cases i
    decide
  pkEq := by
    ext i
    fin_cases i
    decide
  f_unit := by
    have h2 : reduceRingHom toyParams (constInt 2) = constMod 2 := by
      ext i; fin_cases i; decide
    rw [h2]
    exact isUnit_iff_exists_inv.mpr ⟨constMod 4, constMod_two_mul_four⟩

private theorem toy_pair_eq :
    toyNTRU.pairFromCoords (constInt 1) 0 = (fun _ => 3, fun _ => -2) := by
  refine Prod.ext ?_ ?_ <;> (funext i; fin_cases i; decide)

example : SigningRelation toyParams toyNTRU.h 0 (fun _ => 3) (fun _ => -2) :=
  (toyNTRU.signingRelation_zero_iff_exists_coords (fun _ => 3) (fun _ => -2)).mpr
    ⟨constInt 1, 0, toy_pair_eq⟩

example :
    falconVerificationMatrix toyParams toyNTRU.h *ᵥ
      (Int.cast ∘ falconPairVec toyParams (fun _ => 3) (fun _ => -2)) = 0 :=
  (toyNTRU.falconVerificationMatrix_mulVec_eq_zero_iff_exists_coords
    (fun _ => 3) (fun _ => -2)).mpr ⟨constInt 1, 0, toy_pair_eq⟩

example {a b : Negacyclic ℤ toyParams.n}
    (h : toyNTRU.pairFromCoords a b = toyNTRU.pairFromCoords (constInt 1) 0) :
    a = constInt 1 ∧ b = 0 :=
  toyNTRU.coords_unique h

/-! ### 2. Hermite-Form R-ISIS, Verification Equivalence, and ISIS ↔ SIS -/

private theorem toy_risis :
    FalconRISISRelation toyParams toyNTRU.h 0 (fun _ => 3) (fun _ => -2) := by
  refine ⟨(toyNTRU.signingRelation_zero_iff_exists_coords (fun _ => 3) (fun _ => -2)).mpr
    ⟨constInt 1, 0, toy_pair_eq⟩, ?_⟩
  decide

example : verify toyParams toyNTRU.h 0 (fun _ => -2) = true :=
  (verify_eq_true_iff_exists_risis toyParams toyNTRU.h 0 (fun _ => -2)).mpr
    ⟨fun _ => 3, toy_risis⟩

example :
    falconVerificationMatrix toyParams toyNTRU.h *ᵥ
        (Int.cast ∘ falconPairVec toyParams (fun _ => 3) (fun _ => -2)) =
          (0 : Polynomial toyParams).coeffs ∧
      (∑ k : Fin (2 * toyParams.n),
          (falconPairVec toyParams (fun _ => 3) (fun _ => -2) k : ℝ) ^ 2) ≤
        (toyParams.squaredNormBound : ℝ) :=
  (falconRISIS_iff_matrix_eq toyParams toyNTRU.h 0 (fun _ => 3) (fun _ => -2)).mp toy_risis

example :
    falconNTRUAdvantage toyParams (PMF.uniformOfFintype (Polynomial toyParams))
      (fun _ => PMF.pure true) = 0 := by
  simp [falconNTRUAdvantage, Game.advantage]

example :
    Game.succProbability (falconRISISGame toyParams (fun _ _ => PMF.pure (fun _ => 0))) ≤ 1 := by
  simpa using (Game.succProbability_le_one _)

example : (nonzeroInterval 1).card = 2 := card_nonzeroInterval 1

example : (nonzeroInterval 1).Nonempty := nonzeroInterval_nonempty (by decide)

example : IsUnit ((1 : ℤ) : ZMod 5) :=
  isUnit_zmod_of_mem_nonzeroInterval (q := 5) (γ := 1) (by decide) (by decide) (by decide)

/-- Toy shortness predicate checking all coordinates lie in `[-1, 1]`. -/
def isUnitBound {m : ℕ} (x : Fin m → ℤ) : Bool :=
  decide (∀ i : Fin m, -1 ≤ x i ∧ x i ≤ 1)

example (A_isis : Matrix (Fin 1) (Fin 1) (ZMod 5) → (Fin 1 → ZMod 5) → PMF (Fin 1 → ℤ)) :
    Game.succProbability (isisGame 5 1 1 isUnitBound A_isis) ≤
      Game.succProbability (sisGame 5 1 2 isUnitBound (isisToSisSolver A_isis)) :=
  isisGame_le_sisGame 5 1 1 isUnitBound isUnitBound (fun x hx => by
    simp only [isUnitBound, decide_eq_true_eq] at hx ⊢
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using hx j) A_isis

example (B_sis : Matrix (Fin 1) (Fin 2) (ZMod 5) → PMF (Fin 2 → ℤ)) :
    (1 / ((2 * 1 * (1 + 1) : ℕ) : ℝ)) *
        (Game.succProbability (sisGame 5 1 2 isUnitBound B_sis) : ℝ) ≤
      (Game.succProbability
        (isisGame 5 1 1 isUnitBound
          (sisToIsisSolver 5 1 1 1 (by decide) (by decide) (by decide) B_sis)) : ℝ) :=
  sisGame_le_two_gamma_mul_isisGame 5 1 1 1 (by decide) (by decide) (by decide)
    isUnitBound isUnitBound
    (fun x hx i => by
      simp only [isUnitBound, decide_eq_true_eq] at hx
      exact hx i)
    (fun j x hx => by
      simp only [isUnitBound, decide_eq_true_eq] at hx ⊢
      intro i
      exact hx (j.succAbove i))
    B_sis

example (B_sis : Matrix (Fin 1) (Fin 2) (ZMod 5) → PMF (Fin 2 → ℤ)) :
    isisGame 5 1 1 isUnitBound
        (sisToIsisSolver 5 1 1 1 (by decide) (by decide) (by decide) B_sis) =
      (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 2) (ZMod 5))).bind fun M =>
        (B_sis M).bind fun x =>
          (PMF.uniformOfFintype (Fin 2)).bind fun j =>
            (PMF.uniformOfFinset (nonzeroInterval 1) (nonzeroInterval_nonempty (by decide))).map
              fun z => sisToIsisMatch 5 1 1 1 (by decide) (by decide) isUnitBound j z M x :=
  isisGame_sisToIsisSolver_eq 5 1 1 1 (by decide) (by decide) (by decide) isUnitBound B_sis

/-! ### 3. FALCON QROM EUF-CMA, Key Recovery, and sEUF-CMA -/

/-- Zero-query quantum oracle algorithm targeting `Polynomial toyParams`. -/
noncomputable def zeroQueryToyAlg : QuantumOracleAlg Unit (Polynomial toyParams) Unit where
  queries := 0
  init := EuclideanSpace.single ((), (0 : Polynomial toyParams), ()) (1 : ℂ)
  unitary := fun _ => LinearIsometry.id

private theorem norm_zeroQueryToyAlg_init : ‖zeroQueryToyAlg.init‖ ≤ 1 := by
  simp [zeroQueryToyAlg, PiLp.norm_single]

example :
    Game.succProbability
        (mrRealGame addStep zeroQueryToyAlg norm_zeroQueryToyAlg_init
          (fun p => p.1) (fun _ => fun _ => 0) (fun _ c s₂ => verify toyParams toyNTRU.h c s₂)) ≤
      ((2 * 0 + 1 : ℕ) : ℝ≥0) ^ 2 *
          (Game.succProbability
            (trapdoorMRSimGame addStep zeroQueryToyAlg norm_zeroQueryToyAlg_init
              (fun p => p.1) (fun _ => fun _ => 0) (fun _ c s₂ => verify toyParams toyNTRU.h c s₂)
              (PMF.uniformOfFintype (Polynomial toyParams))) + 0) +
        4 * ((0 + 1 : ℕ) : ℝ≥0) * NNReal.sqrt 0 :=
  falcon_qrom_eufcma_unconditional_qrom toyParams toyNTRU.h zeroQueryToyAlg
    norm_zeroQueryToyAlg_init le_rfl (fun p => p.1) (fun _ => fun _ => 0)
    (PMF.uniformOfFintype (Polynomial toyParams)) (CloseTo.refl _)

example :
    Game.succProbability
        ((PMF.uniformOfFintype (Polynomial toyParams)).bind fun h =>
          mrRealGame addStep zeroQueryToyAlg norm_zeroQueryToyAlg_init
            (fun p => p.1) (fun _ => fun _ => 0) (fun _ c s₂ => verify toyParams h c s₂)) ≤
      ((2 * 0 + 1 : ℕ) : ℝ≥0) ^ 2 *
          (Game.succProbability
            ((PMF.uniformOfFintype (Polynomial toyParams)).bind fun h =>
              trapdoorMRSimGame addStep zeroQueryToyAlg norm_zeroQueryToyAlg_init
                (fun p => p.1) (fun _ => fun _ => 0) (fun _ c s₂ => verify toyParams h c s₂)
                (PMF.uniformOfFintype (Polynomial toyParams))) + 0 + 0) +
        4 * ((0 + 1 : ℕ) : ℝ≥0) * NNReal.sqrt 0 :=
  falcon_qrom_eufcma_unconditional_keyAvg_le toyParams
    (PMF.uniformOfFintype (Polynomial toyParams)) (fun _ => zeroQueryToyAlg)
    (fun _ => norm_zeroQueryToyAlg_init) (fun _ => le_rfl)
    (fun _ p => p.1) (fun _ _ => fun _ => 0)
    (fun _ => PMF.uniformOfFintype (Polynomial toyParams)) (fun _ => CloseTo.refl _)
    0 (by simp [Game.advantage])

example (win : (Fin 1 → Bool) → Game) :
    (Game.succProbability ((PMF.iid (PMF.uniformOfFintype Bool) 1).bind win) : ℝ) ≤
      Real.exp (((2 - 1) / (2 : ℝ)) * ((1 : ℕ) * (0 : ℝ))) *
        (Game.succProbability ((PMF.iid (PMF.uniformOfFintype Bool) 1).bind win) : ℝ) ^
          (1 - 1 / (2 : ℝ)) :=
  falcon_qrom_eufcma_renyi_sampler_loss (α := 2) (ε := 0) (by norm_num) le_rfl
    (by simp [PMF.renyiDiv_self]) win le_rfl

example :
    let χ : ℝ := (2 : ℝ) ^ (-(10 : ℤ)) +
      ((1 + (1 / 8 : ℝ)) / (1 - (1 / 8 : ℝ))) * (2 : ℝ) ^ (-(2 * 4 : ℤ))
    (0 : ℝ) ≤
      (4 * (1 : ℝ) + 1) ^ 2 * (1 / 4 : ℝ)⁻¹ * (0 + 0) +
        (1 : ℝ) * ((χ + (2 : ℝ) ^ (-(10 : ℤ))) / (2 - 2 * χ) +
          (4 * (1 : ℝ) + 1) ^ 2 * (64 * (1 : ℝ) * 0 + (2 : ℝ) ^ (-(10 : ℤ)))) := by
  simpa using falcon_qrom_eufcma_bound_jm26 (Q := 1) (n := 4) (lam := 10)
    (ε := 1 / 8) (δ := 0) (p_gs := 1 / 4)
    (g_signPlus := 0) (g_sign := 0) (g_mr := 0) (g_trapfree := 0) (g_risis := 0) (adv_ntru := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (1 / 16 : ℝ) ≤ (4 * (2 : ℝ) + 1) ^ 2 * (1 / 8 : ℝ) :=
  falcon_keyRecovery_le_ntru (Q := 2) (by norm_num) (by norm_num)

example : (1 / 4 : ℝ) ≤ (1 / 8 : ℝ) + (2 : ℝ) * (1 / 8 : ℝ) ∧
    (1 / 4 : ℝ) ≤ (1 / 8 : ℝ) + (4 * (2 : ℝ) + 1) ^ 2 * (1 / 8 : ℝ) :=
  falcon_sEUFCMA_le_eufcma_add_risis (Q := 2) (by norm_num) (by norm_num) (by norm_num)

/-! ### 4. Concrete Parameter Sets and NIST Security-Level Thresholds -/

example : nistQueryBits 0 = 64 ∧ nistQueryBits 1 = 86 ∧
    nistQueryBits 2 = 96 ∧ nistQueryBits 3 = 128 := by
  simp

example : FalconQROMParams.falcon512.verif.n = 512 ∧
    FalconQROMParams.falcon512.verif.q = 12289 ∧
    FalconQROMParams.falcon1024.verif.n = 1024 ∧
    FalconQROMParams.jm26SL1.verif.n = 2048 ∧
    FalconQROMParams.jm26SL1.beta = 70740 ∧
    FalconQROMParams.jm26SL45.verif.n = 4096 ∧
    FalconQROMParams.jm26SL45.verif.q = 40961 ∧
    FalconQROMParams.jm26SL45.beta = 254262 := by
  decide

example : Nat.Prime FalconQROMParams.jm26SL1.verif.q ∧
    Nat.Prime FalconQROMParams.jm26SL45.verif.q :=
  ⟨FalconQROMParams.jm26SL1.hprime, FalconQROMParams.jm26SL45.hprime⟩

example : (2 : ℝ) ^ 64 * ((2 : ℝ) ^ (64 + 2)) ^ 2 * (2 : ℝ) ^ (-(260 : ℤ)) ≤
    (2 : ℝ) ^ (-(64 : ℤ)) :=
  jm26_lambda_threshold (by decide)

example : (2 : ℝ) ^ 128 * ((2 : ℝ) ^ (128 + 2)) ^ 2 * (2 : ℝ) ^ (-(516 : ℤ)) ≤
    (2 : ℝ) ^ (-(128 : ℤ)) :=
  jm26_lambda_threshold (by decide)

example : ((2 : ℝ) ^ (64 + 2)) ^ 2 * (64 * ((2 : ℝ) ^ 64) ^ 2 * (2 : ℝ) ^ (-(330 : ℤ))) ≤
    (2 : ℝ) ^ (-(64 : ℤ)) :=
  jm26_delta_threshold le_rfl

example : ((2 : ℝ) ^ (128 + 2)) ^ 2 * (64 * ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ (-(650 : ℤ))) ≤
    (2 : ℝ) ^ (-(128 : ℤ)) :=
  jm26_delta_threshold le_rfl

example : (1 + (1 / 8 : ℝ)) / (1 - (1 / 8 : ℝ)) = 9 / 7 :=
  jm26_chi_epsilon_one_eighth

example : (2 : ℝ) ^ 64 * (((1 / 4 : ℝ) + (2 : ℝ) ^ (-(260 : ℤ))) / (2 - 2 * (1 / 4 : ℝ))) ≤
    (2 : ℝ) ^ 64 * ((1 / 4 : ℝ) + (2 : ℝ) ^ (-(260 : ℤ))) :=
  jm26_chi_ratio_le (by norm_num) (by norm_num)

example : (4 * (2 : ℝ) ^ 64 + 1) ^ 2 * 4 * (2 : ℝ) ^ (-(199 : ℤ)) ≤ (2 : ℝ) ^ (-(64 : ℤ)) :=
  jm26_computational_threshold (by decide) le_rfl

example : (4 * (2 : ℝ) ^ 128 + 1) ^ 2 * 4 * (2 : ℝ) ^ (-(391 : ℤ)) ≤ (2 : ℝ) ^ (-(128 : ℤ)) :=
  jm26_computational_threshold (by decide) le_rfl

end CslibFrontierTests.Crypto.FalconQROM

end
