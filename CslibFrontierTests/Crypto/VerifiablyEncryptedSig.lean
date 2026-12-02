/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig

/-!
# Tests for verifiably encrypted BLS signatures (BGLS)

Executable `decide` checks and exact `PMF` instantiations for
`CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig` over `ZMod 7`, `ZMod 11`, and the
non-cyclic cofactor group `Fin 2 → ZMod 7`.
-/

public section

namespace CslibFrontierTests.Crypto.VerifiablyEncryptedSig

open Cslib.Crypto.VerifiablyEncryptedSig Cslib.Probability
open scoped ENNReal

/-- Prime witness for `7`. -/
instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Prime witness for `11`. -/
instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Asymmetric-generator pairing parameters over `ZMod 7` with `g₁ = 2`, `g₂ = 3`. -/
@[expose] def params7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 where
  g₁ := 2
  g₂ := 3
  pair := LinearMap.mul (ZMod 7) (ZMod 7)

/-- Scaled asymmetric-generator pairing parameters over `ZMod 11` with `g₁ = 3`, `g₂ = 5`. -/
@[expose] def params11 : Params (ZMod 11) (ZMod 11) (ZMod 11) 11 where
  g₁ := 3
  g₂ := 5
  pair := (2 : ZMod 11) • LinearMap.mul (ZMod 11) (ZMod 11)

/-- Degenerate zero-pairing parameters over `ZMod 7`. -/
@[expose] def paramsZero7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 where
  g₁ := 2
  g₂ := 3
  pair := 0

/-- First coordinate projection `Fin 2 → ZMod 7` lifted to a bilinear pairing, leaving the second
coordinate as an unauthenticated cofactor subgroup. -/
@[expose] def paramsCofactor7 : Params (Fin 2 → ZMod 7) (ZMod 7) (ZMod 7) 7 where
  g₁ i := if i = 0 then 1 else 0
  g₂ := 1
  pair := (LinearMap.mul (ZMod 7) (ZMod 7)).comp (LinearMap.proj (R := ZMod 7) (0 : Fin 2))

/-- Signer secret keys for 3-party aggregation tests over `ZMod 7`. -/
@[expose] def aggSk7 : Fin 3 → ZMod 7
  | 0 => 2
  | 1 => 5
  | 2 => 4

/-- Signer public keys matching `aggSk7` under `params7.g₂`. -/
@[expose] def aggPk7 (i : Fin 3) : ZMod 7 := aggSk7 i • params7.g₂

/-- Message digests for 3-party aggregation tests over `ZMod 7`. -/
@[expose] def aggMsg7 : Fin 3 → ZMod 7
  | 0 => 3
  | 1 => 6
  | 2 => 1

/-- Blinding scalars for 3-party aggregation tests over `ZMod 7`. -/
@[expose] def aggRand7 : Fin 3 → ZMod 7
  | 0 => 1
  | 1 => 4
  | 2 => 6

/-- Individual VES ciphertexts for 3-party aggregation under `skA = 4` over `ZMod 7`. -/
@[expose] def aggVes7 (i : Fin 3) : VES (ZMod 7) :=
  params7.createVES (aggSk7 i) ((4 : ZMod 7) • params7.g₁) (aggMsg7 i) (aggRand7 i)

/-- Signer secret keys for 2-party aggregation tests over `ZMod 11`. -/
@[expose] def aggSk11 : Fin 2 → ZMod 11
  | 0 => 4
  | 1 => 9

/-- Signer public keys matching `aggSk11` under `params11.g₂`. -/
@[expose] def aggPk11 (i : Fin 2) : ZMod 11 := aggSk11 i • params11.g₂

/-- Message digests for 2-party aggregation tests over `ZMod 11`. -/
@[expose] def aggMsg11 : Fin 2 → ZMod 11
  | 0 => 7
  | 1 => 2

/-- Blinding scalars for 2-party aggregation tests over `ZMod 11`. -/
@[expose] def aggRand11 : Fin 2 → ZMod 11
  | 0 => 5
  | 1 => 8

/-- Individual VES ciphertexts for 2-party aggregation under `skA = 6` over `ZMod 11`. -/
@[expose] def aggVes11 (i : Fin 2) : VES (ZMod 11) :=
  params11.createVES (aggSk11 i) ((6 : ZMod 11) • params11.g₁) (aggMsg11 i) (aggRand11 i)

/-- Sample valid VES over `ZMod 7` with `skS = 3`, `skA = 4`, `h = 5`, `r = 2`. -/
@[expose] def ves7Sample : VES (ZMod 7) :=
  params7.createVES 3 ((4 : ZMod 7) • params7.g₁) 5 2

/-- Invalid VES over `ZMod 7` obtained by tampering with the blinding component `mu`. -/
@[expose] def ves7BadMu : VES (ZMod 7) :=
  ⟨ves7Sample.omega, ves7Sample.mu + 1⟩

/-- Invalid VES over `ZMod 7` obtained by tampering with the masked signature `omega`. -/
@[expose] def ves7BadOmega : VES (ZMod 7) :=
  ⟨ves7Sample.omega + 1, ves7Sample.mu⟩

/-- Sample valid VES over `ZMod 11` with `skS = 7`, `skA = 6`, `h = 4`, `r = 3`. -/
@[expose] def ves11Sample : VES (ZMod 11) :=
  params11.createVES 7 ((6 : ZMod 11) • params11.g₁) 4 3

/-- Message digest in the prime-order subgroup `⟨g₁⟩` of `paramsCofactor7`. -/
@[expose] def msgCofactor7 : Fin 2 → ZMod 7 :=
  fun i => if i = 0 then 4 else 0

/-- Valid VES in `paramsCofactor7` whose blinding component `(0, 1)` lies outside `⟨(1, 0)⟩`. -/
@[expose] def vesCofactorOffSubgroup : VES (Fin 2 → ZMod 7) where
  omega i := if i = 0 then 1 else 3
  mu i := if i = 0 then 0 else 1

/-- Valid VES in `paramsCofactor7` whose blinding component `(5, 0)` lies in `⟨(1, 0)⟩`. -/
@[expose] def vesCofactorOnSubgroup : VES (Fin 2 → ZMod 7) :=
  paramsCofactor7.createVES 2 ((3 : ZMod 7) • paramsCofactor7.g₁) msgCofactor7 5

/-- Exhaustive executable verification, adjudication, rerandomization, aggregation, and negative
boundary checks over `ZMod 7`. -/
theorem ves_zmod7_executable :
    params7.AdjudicatorKeyValid ((4 : ZMod 7) • params7.g₁) ((4 : ZMod 7) • params7.g₂) ∧
    (∀ r : ZMod 7,
      params7.verifyVES ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5
        (params7.createVES 3 ((4 : ZMod 7) • params7.g₁) 5 r)) ∧
    (∀ r : ZMod 7,
      params7.verifyBLS ((3 : ZMod 7) • params7.g₂) 5
        (adjudicate (4 : ZMod 7) (params7.createVES 3 ((4 : ZMod 7) • params7.g₁) 5 r)) ∧
      adjudicate (4 : ZMod 7) (params7.createVES 3 ((4 : ZMod 7) • params7.g₁) 5 r) =
        (3 : ZMod 7) • (5 : ZMod 7)) ∧
    (∀ r' : ZMod 7,
      params7.verifyVES ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5
        (params7.reRand ((4 : ZMod 7) • params7.g₁) r' ves7Sample) ∧
      adjudicate (4 : ZMod 7) (params7.reRand ((4 : ZMod 7) • params7.g₁) r' ves7Sample) =
        adjudicate (4 : ZMod 7) ves7Sample) ∧
    params7.reRand ((4 : ZMod 7) • params7.g₁) 3 ves7Sample =
      params7.createVES 3 ((4 : ZMod 7) • params7.g₁) 5 5 ∧
    params7.reRand ((4 : ZMod 7) • params7.g₁) 3 ves7Sample ≠ ves7Sample ∧
    params7.verifyAggVES Finset.univ aggPk7 ((4 : ZMod 7) • params7.g₂) aggMsg7
      (aggregateVES Finset.univ aggVes7) ∧
    params7.verifyAggBLS Finset.univ aggPk7 aggMsg7
      (adjudicate (4 : ZMod 7) (aggregateVES Finset.univ aggVes7)) ∧
    adjudicate (4 : ZMod 7) (aggregateVES Finset.univ aggVes7) =
      ∑ i : Fin 3, aggSk7 i • aggMsg7 i ∧
    ¬ params7.AdjudicatorKeyValid ((4 : ZMod 7) • params7.g₁) ((5 : ZMod 7) • params7.g₂) ∧
    ¬ params7.verifyVES ((3 : ZMod 7) • params7.g₂) ((5 : ZMod 7) • params7.g₂) 5 ves7Sample ∧
    ¬ params7.verifyVES ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5 ves7BadMu ∧
    ¬ params7.verifyVES ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5 ves7BadOmega ∧
    ¬ params7.verifyBLS ((3 : ZMod 7) • params7.g₂) 5 (adjudicate (5 : ZMod 7) ves7Sample) ∧
    (params7.createVES 3 0 5 2).omega = (3 : ZMod 7) • (5 : ZMod 7) ∧
    params7.verifyVES ((3 : ZMod 7) • params7.g₂) 0 5 ⟨(3 : ZMod 7) • (5 : ZMod 7), 6⟩ := by
  decide

/-- Exhaustive executable verification, adjudication, rerandomization, 2-party aggregation, and
zero-pairing degeneracy checks over `ZMod 11` and `paramsZero7`. -/
theorem ves_zmod11_and_degeneracy_executable :
    (∀ r : ZMod 11,
      params11.verifyVES ((7 : ZMod 11) • params11.g₂) ((6 : ZMod 11) • params11.g₂) 4
        (params11.createVES 7 ((6 : ZMod 11) • params11.g₁) 4 r) ∧
      adjudicate (6 : ZMod 11) (params11.createVES 7 ((6 : ZMod 11) • params11.g₁) 4 r) =
        (7 : ZMod 11) • (4 : ZMod 11)) ∧
    params11.reRand ((6 : ZMod 11) • params11.g₁) 4 ves11Sample =
      params11.createVES 7 ((6 : ZMod 11) • params11.g₁) 4 7 ∧
    params11.verifyAggVES Finset.univ aggPk11 ((6 : ZMod 11) • params11.g₂) aggMsg11
      (aggregateVES Finset.univ aggVes11) ∧
    params11.verifyAggBLS Finset.univ aggPk11 aggMsg11
      (adjudicate (6 : ZMod 11) (aggregateVES Finset.univ aggVes11)) ∧
    ¬ params11.verifyVES ((7 : ZMod 11) • params11.g₂) ((6 : ZMod 11) • params11.g₂) 4
        ⟨ves11Sample.omega, ves11Sample.mu + 1⟩ ∧
    ¬ params11.verifyBLS ((7 : ZMod 11) • params11.g₂) 4 (adjudicate (2 : ZMod 11) ves11Sample) ∧
    paramsZero7.verifyVES ((3 : ZMod 7) • paramsZero7.g₂) ((4 : ZMod 7) • paramsZero7.g₂) 5
      ⟨0, 1⟩ ∧
    adjudicate (4 : ZMod 7) (⟨0, 1⟩ : VES (ZMod 7)) ≠ (3 : ZMod 7) • (5 : ZMod 7) := by
  decide

/-- Direct API instantiation of `leftNondegenerate_of_pair_ne_zero`, rerandomization hiding,
`card_validVESFinset`, `createVESDist_eq_uniform_valid`, exact `(7 : ℝ≥0∞)⁻¹` and `0` point
masses, and `verifyVES_zero_adjudicator_iff` over `ZMod 7`. -/
theorem ves_zmod7_pmf_and_api :
    params7.reRandDist ((4 : ZMod 7) • params7.g₁) ves7Sample =
      params7.createVESDist 3 ((4 : ZMod 7) • params7.g₁) 5 ∧
    (params7.validVESFinset ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5).card = 7 ∧
    params7.createVESDist 3 ((4 : ZMod 7) • params7.g₁) 5 ves7Sample = (7 : ℝ≥0∞)⁻¹ ∧
    params7.reRandDist ((4 : ZMod 7) • params7.g₁) ves7Sample ves7Sample = (7 : ℝ≥0∞)⁻¹ ∧
    params7.createVESDist 3 ((4 : ZMod 7) • params7.g₁) 5 ves7BadMu = 0 ∧
    (params7.verifyVES ((3 : ZMod 7) • params7.g₂) 0 5 ves7BadMu ↔
      params7.verifyBLS ((3 : ZMod 7) • params7.g₂) 5 ves7BadMu.omega) ∧
    adjudicate (4 : ZMod 7) (aggregateVES Finset.univ aggVes7) =
      ∑ i : Fin 3, adjudicate (4 : ZMod 7) (aggVes7 i) ∧
    adjudicate (4 : ZMod 7) (aggregateVES Finset.univ aggVes7) =
      ∑ i : Fin 3, aggSk7 i • aggMsg7 i ∧
    adjudicate (4 : ZMod 7) (params7.reRand ((4 : ZMod 7) • params7.g₁) 5 ves7Sample) =
      adjudicate (4 : ZMod 7) ves7Sample ∧
    params7.verifyVES ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5
      (params7.reRand ((4 : ZMod 7) • params7.g₁) 5 ves7Sample) ∧
    params7.verifyBLS ((3 : ZMod 7) • params7.g₂) 5 (adjudicate (4 : ZMod 7) ves7Sample) := by
  have hnd : params7.LeftNondegenerate :=
    params7.leftNondegenerate_of_pair_ne_zero (ZMod.card 7) (by decide) (by decide)
  have hkey : params7.AdjudicatorKeyValid ((4 : ZMod 7) • params7.g₁)
      ((4 : ZMod 7) • params7.g₂) := params7.adjudicatorKeyValid_of_sk 4
  have hver : params7.verifyVES ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5
      ves7Sample := params7.verifyVES_createVES hkey
  have hrerand := params7.reRandDist_eq_createVESDist (ZMod.card 7) (by decide) hnd 3 4 5 hver
  have hcard := params7.card_validVESFinset (ZMod.card 7) (by decide) hnd 3 4 5
  have hunif := params7.createVESDist_eq_uniform_valid (ZMod.card 7) (by decide) hnd 3 4 5
  have hmem : ves7Sample ∈
      params7.validVESFinset ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5 := by
    simpa only [Params.validVESFinset, Finset.mem_filter, Finset.mem_univ, true_and] using hver
  have hnotmem : ves7BadMu ∉
      params7.validVESFinset ((3 : ZMod 7) • params7.g₂) ((4 : ZMod 7) • params7.g₂) 5 := by
    simp only [Params.validVESFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  have hmass : params7.createVESDist 3 ((4 : ZMod 7) • params7.g₁) 5 ves7Sample =
      (7 : ℝ≥0∞)⁻¹ := by
    simp only [hunif, PMF.uniformOfFinset_apply, hmem, ↓reduceIte, hcard, Nat.cast_ofNat]
  have hzero : params7.createVESDist 3 ((4 : ZMod 7) • params7.g₁) 5 ves7BadMu = 0 := by
    simp only [hunif, PMF.uniformOfFinset_apply, hnotmem, ↓reduceIte]
  have hagg : params7.verifyAggVES Finset.univ aggPk7 ((4 : ZMod 7) • params7.g₂) aggMsg7
      (aggregateVES Finset.univ aggVes7) :=
    params7.verifyAggVES_aggregateVES Finset.univ fun i _ => params7.verifyVES_createVES hkey
  exact ⟨hrerand, hcard, hmass, by rw [hrerand, hmass], hzero,
    params7.verifyVES_zero_adjudicator_iff _ _ _, adjudicate_aggregateVES Finset.univ 4 aggVes7,
    params7.adjudicate_eq_sum_sign_of_verifyAggVES hnd Finset.univ hagg,
    adjudicate_reRand params7 4 5 ves7Sample, params7.verifyVES_reRand hkey hver,
    params7.verifyBLS_adjudicate_of_verifyVES hver⟩

/-- Exact `PMF` uniformity and rerandomization hiding over `ZMod 11`, plus the non-cyclic cofactor
contrast on `Fin 2 → ZMod 7`: an off-subgroup `ves.mu = (0, 1) ∉ ⟨(1, 0)⟩` breaks
`reRandDist = createVESDist` even though it verifies and adjudicates to `skS • h`, while an
in-subgroup `ves.mu = (5, 0)` matches `createVESDist`. -/
theorem ves_zmod11_and_cofactor_pmf :
    params11.reRandDist ((6 : ZMod 11) • params11.g₁) ves11Sample =
      params11.createVESDist 7 ((6 : ZMod 11) • params11.g₁) 4 ∧
    (params11.validVESFinset ((7 : ZMod 11) • params11.g₂) ((6 : ZMod 11) • params11.g₂) 4).card =
      11 ∧
    params11.createVESDist 7 ((6 : ZMod 11) • params11.g₁) 4 ves11Sample = (11 : ℝ≥0∞)⁻¹ ∧
    paramsCofactor7.verifyVES ((2 : ZMod 7) • paramsCofactor7.g₂)
      ((3 : ZMod 7) • paramsCofactor7.g₂) msgCofactor7 vesCofactorOffSubgroup ∧
    adjudicate (3 : ZMod 7) vesCofactorOffSubgroup = (2 : ZMod 7) • msgCofactor7 ∧
    paramsCofactor7.reRandDist ((3 : ZMod 7) • paramsCofactor7.g₁) vesCofactorOffSubgroup ≠
      paramsCofactor7.createVESDist 2 ((3 : ZMod 7) • paramsCofactor7.g₁) msgCofactor7 ∧
    paramsCofactor7.reRandDist ((3 : ZMod 7) • paramsCofactor7.g₁) vesCofactorOnSubgroup =
      paramsCofactor7.createVESDist 2 ((3 : ZMod 7) • paramsCofactor7.g₁) msgCofactor7 := by
  have hnd11 : params11.LeftNondegenerate :=
    params11.leftNondegenerate_of_pair_ne_zero (ZMod.card 11) (by decide) (by decide)
  have hver11 : params11.verifyVES ((7 : ZMod 11) • params11.g₂) ((6 : ZMod 11) • params11.g₂) 4
      ves11Sample := params11.verifyVES_createVES (params11.adjudicatorKeyValid_of_sk 6)
  have hcard11 := params11.card_validVESFinset (ZMod.card 11) (by decide) hnd11 7 6 4
  have hunif11 := params11.createVESDist_eq_uniform_valid (ZMod.card 11) (by decide) hnd11 7 6 4
  have hmem11 : ves11Sample ∈
      params11.validVESFinset ((7 : ZMod 11) • params11.g₂) ((6 : ZMod 11) • params11.g₂) 4 := by
    simpa only [Params.validVESFinset, Finset.mem_filter, Finset.mem_univ, true_and] using hver11
  have hnot : ∀ r : ZMod 7, vesCofactorOffSubgroup.mu ≠ r • paramsCofactor7.g₁ := by
    intro r hr
    have h1 := congrFun hr 1
    simp only [vesCofactorOffSubgroup, paramsCofactor7, Pi.smul_apply, smul_eq_mul,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mul_zero] at h1
    exact absurd h1 (by decide)
  have honAdj : adjudicate (3 : ZMod 7) vesCofactorOnSubgroup = (2 : ZMod 7) • msgCofactor7 := by
    funext i
    fin_cases i <;> decide
  exact ⟨params11.reRandDist_eq_createVESDist (ZMod.card 11) (by decide) hnd11 7 6 4 hver11,
    hcard11, by
      simp only [hunif11, PMF.uniformOfFinset_apply, hmem11, ↓reduceIte, hcard11, Nat.cast_ofNat],
    by decide,
    by funext i; fin_cases i <;> decide,
    paramsCofactor7.reRandDist_ne_createVESDist_of_not_smul 2 _ msgCofactor7 hnot,
    paramsCofactor7.reRandDist_eq_createVESDist_of_eq_smul 2 3 msgCofactor7 honAdj ⟨5, rfl⟩⟩

end CslibFrontierTests.Crypto.VerifiablyEncryptedSig
