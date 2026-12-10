/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.AuthCodes.EntropyBounds
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Authentication Code Entropy and Deception Bounds

Concrete non-vacuity and sharpness witnesses for
`CslibFrontier.Crypto.Primitives.AuthCodes.EntropyBounds`:

* `affineAuthCodeZMod5UniformWitness`: `affineAuthCode (ZMod 5)` under uniform keys and uniform
  source satisfies all entropy, deception, and key-space lower bounds and achieves exact equality
  `P_I = P_S = 1 / 5 = 1 / √25`, `H(K) = 2 log₂ 5`, `H(K | M) = I(M; K) = log₂ 5`.
* `affineAuthCodeZMod5PointSourceWitness`: sharpness and exact entropies also hold under a
  maximally non-uniform (point-mass `PMF.pure 0`) source prior.
* `affineAuthCodeZMod5NonUniformKeyWitness`: non-uniform key distribution (`PMF.pure (0, 0)`)
  witnessing that the product entropy bound holds beyond uniform keys and collapses to
  `P_I = P_S = 1` when `H(K) = 0`.
* `affineAuthCodeZMod4ImpersonationWitness`: non-field ring `ZMod 4` witnessing that
  `affineAuthCode_impersonationProb` requires only `[AddGroup F] [Mul F]`.
* `singletonSourceEntropiesWitness`: singleton source `S = Unit` witnessing that
  `entropies_of_isPairwiseIndependentHash` holds without `[Nontrivial S]`.
-/

public section

namespace CslibFrontierTests.Crypto.AuthCodesEntropyBounds

open Cslib.Crypto.Primitives.AuthCodes
open Cslib.Probability

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete non-vacuity and sharpness witness over `ZMod 5` under uniform keys and uniform
source prior: achieves `P_I = P_S = 1 / 5 = 1 / √25` and `H(K) = 2 log₂ 5`,
`H(K | M) = I(M; K) = log₂ 5`. -/
theorem affineAuthCodeZMod5UniformWitness :
    let c := (affineAuthCode (ZMod 5)).toAuthCode
    let pS := PMF.uniformOfFintype (ZMod 5)
    let pK := PMF.uniformOfFintype (ZMod 5 × ZMod 5)
    impersonationProb c pK = (1 : ℝ) / 5 ∧
      substitutionProb c pS pK = (1 : ℝ) / 5 ∧
      max (impersonationProb c pK) (substitutionProb c pS pK) = (Real.sqrt 25)⁻¹ ∧
      (Real.sqrt 25)⁻¹ = (1 : ℝ) / 5 ∧
      PMF.entropy pK = 2 * Real.logb 2 5 ∧
      PMF.conditionalEntropy (authMsgKeyPMF c pS pK) = Real.logb 2 5 ∧
      PMF.mutualInfo (authMsgKeyPMF c pS pK) = Real.logb 2 5 ∧
      (2 : ℝ) ^ (-PMF.mutualInfo (authMsgKeyPMF c pS pK)) ≤ impersonationProb c pK ∧
      (2 : ℝ) ^ (-PMF.conditionalEntropy (authMsgKeyPMF c pS pK)) ≤
        substitutionProb c pS pK ∧
      (2 : ℝ) ^ (-PMF.entropy pK) ≤ impersonationProb c pK * substitutionProb c pS pK ∧
      (Fintype.card (ZMod 5) : ℝ) / (Fintype.card (ZMod 5 × ZMod 5) : ℝ) ≤
        impersonationProb c pK ∧
      (Real.sqrt (Fintype.card (ZMod 5 × ZMod 5) : ℝ))⁻¹ ≤
        max (impersonationProb c pK) (substitutionProb c pS pK) := by
  have hPI := affineAuthCode_impersonationProb (ZMod 5)
  have hPS := affineAuthCode_substitutionProb (ZMod 5) (PMF.uniformOfFintype (ZMod 5))
  have hmax := max_deceptionProb_of_isPairwiseIndependentHash (affineAuthCode (ZMod 5))
    (isPairwiseIndependentHash_affineAuthCode (ZMod 5)) (by decide)
    (PMF.uniformOfFintype (ZMod 5))
  have hent := entropies_of_isPairwiseIndependentHash (affineAuthCode (ZMod 5))
    (isPairwiseIndependentHash_affineAuthCode (ZMod 5)) (by decide)
    (PMF.uniformOfFintype (ZMod 5))
  have hcard : (Fintype.card (ZMod 5) : ℝ) = 5 := by simp [ZMod.card]
  have hcard2 : (Fintype.card (ZMod 5 × ZMod 5) : ℝ) = 25 := by
    simp [Fintype.card_prod, ZMod.card]
  have hsqrt : (Real.sqrt 25)⁻¹ = (1 : ℝ) / 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, hsqrt, ?_, ?_, ?_,
    impersonationProb_ge_rpow_neg_mutualInfo _ _ _,
    substitutionProb_ge_rpow_neg_conditionalEntropy _ _ _,
    rpow_neg_entropy_le_impersonationProb_mul_substitutionProb _ _ _,
    impersonationProb_ge_card_div _ _,
    inv_sqrt_card_key_le_max_deceptionProb _ _ _⟩
  · simpa [hcard, one_div] using hPI
  · simpa [hcard, one_div] using hPS
  · simpa [hcard2] using hmax
  · simpa [hcard] using hent.1
  · simpa [hcard] using hent.2.1
  · simpa [hcard] using hent.2.2

/-- Non-uniform source prior witness (`pS = PMF.pure 0` over `ZMod 5`): `affineAuthCode (ZMod 5)`
retains exact sharpness `P_I = P_S = 1 / 5` and exact entropies `H(K | M) = I(M; K) = log₂ 5`. -/
theorem affineAuthCodeZMod5PointSourceWitness :
    let c := (affineAuthCode (ZMod 5)).toAuthCode
    let pS : PMF (ZMod 5) := PMF.pure 0
    let pK := PMF.uniformOfFintype (ZMod 5 × ZMod 5)
    substitutionProb c pS pK = (1 : ℝ) / 5 ∧
      PMF.conditionalEntropy (authMsgKeyPMF c pS pK) = Real.logb 2 5 ∧
      PMF.mutualInfo (authMsgKeyPMF c pS pK) = Real.logb 2 5 := by
  have hPS := affineAuthCode_substitutionProb (ZMod 5) (PMF.pure (0 : ZMod 5))
  have hent := entropies_of_isPairwiseIndependentHash (affineAuthCode (ZMod 5))
    (isPairwiseIndependentHash_affineAuthCode (ZMod 5)) (by decide) (PMF.pure (0 : ZMod 5))
  have hcard : (Fintype.card (ZMod 5) : ℝ) = 5 := by simp [ZMod.card]
  exact ⟨by simpa [hcard, one_div] using hPS,
    by simpa [hcard] using hent.2.1,
    by simpa [hcard] using hent.2.2⟩

/-- Non-uniform (deterministic) key strategy `pK = PMF.pure (0, 0)` over `ZMod 5`: the product
entropy bound reduces to `1 = 2 ^ 0 ≤ P_I * P_S`, forcing `P_I = 1` and `P_S = 1`. -/
theorem affineAuthCodeZMod5NonUniformKeyWitness :
    let c := (affineAuthCode (ZMod 5)).toAuthCode
    let pS := PMF.uniformOfFintype (ZMod 5)
    let pK : PMF (ZMod 5 × ZMod 5) := PMF.pure (0, 0)
    PMF.entropy pK = 0 ∧
      impersonationProb c pK = 1 ∧
      substitutionProb c pS pK = 1 := by
  let c := (affineAuthCode (ZMod 5)).toAuthCode
  let pS := PMF.uniformOfFintype (ZMod 5)
  let pK : PMF (ZMod 5 × ZMod 5) := PMF.pure (0, 0)
  have hH : PMF.entropy pK = 0 := PMF.entropy_pure (0, 0)
  have hprod : (1 : ℝ) ≤ impersonationProb c pK * substitutionProb c pS pK := by
    have h := rpow_neg_entropy_le_impersonationProb_mul_substitutionProb c pS pK
    simpa [hH] using h
  have hPI_le : impersonationProb c pK ≤ 1 := impersonationProb_le_one c pK
  have hPS_le : substitutionProb c pS pK ≤ 1 := substitutionProb_le_one c pS pK
  have hPI_nn : 0 ≤ impersonationProb c pK := impersonationProb_nonneg c pK
  have hPS_nn : 0 ≤ substitutionProb c pS pK := substitutionProb_nonneg c pS pK
  have hPI : impersonationProb c pK = 1 := le_antisymm hPI_le (by nlinarith)
  have hPS : substitutionProb c pS pK = 1 := le_antisymm hPS_le (by nlinarith)
  exact ⟨hH, hPI, hPS⟩

/-- Non-field ring witness (`ZMod 4`): `affineAuthCode_impersonationProb` holds under
`[AddGroup F] [Mul F]` without requiring `[Field F]`. -/
theorem affineAuthCodeZMod4ImpersonationWitness :
    impersonationProb (affineAuthCode (ZMod 4)).toAuthCode
      (PMF.uniformOfFintype (ZMod 4 × ZMod 4)) = (1 : ℝ) / 4 := by
  have h := affineAuthCode_impersonationProb (ZMod 4)
  have hcard : (Fintype.card (ZMod 4) : ℝ) = 4 := by simp [ZMod.card]
  simpa [hcard, one_div] using h

/-- Singleton source witness (`S = Unit`): `entropies_of_isPairwiseIndependentHash` holds without
`[Nontrivial S]`. -/
theorem singletonSourceEntropiesWitness :
    let c : CartesianAuthCode Unit (Fin 2) (Fin 2 × Fin 2) := ⟨fun k _ => k.2⟩
    let pS : PMF Unit := PMF.pure ()
    let pK := PMF.uniformOfFintype (Fin 2 × Fin 2)
    PMF.entropy pK = 2 * Real.logb 2 2 ∧
      PMF.conditionalEntropy (authMsgKeyPMF c.toAuthCode pS pK) = Real.logb 2 2 ∧
      PMF.mutualInfo (authMsgKeyPMF c.toAuthCode pS pK) = Real.logb 2 2 := by
  let c : CartesianAuthCode Unit (Fin 2) (Fin 2 × Fin 2) := ⟨fun k _ => k.2⟩
  have hh : IsPairwiseIndependentHash c.tag := by
    refine ⟨fun () y => ?_, fun hx _ _ => (hx (Subsingleton.elim _ _)).elim⟩
    have hc : ({i : Fin 2 × Fin 2 | c.tag i () = y} : Finset (Fin 2 × Fin 2)).card = 2 := by
      fin_cases y <;> decide
    rw [Finset.dens, hc]
    norm_num
  have hent := entropies_of_isPairwiseIndependentHash c hh (by decide) (PMF.pure ())
  simpa [Fintype.card_fin] using hent

end CslibFrontierTests.Crypto.AuthCodesEntropyBounds
