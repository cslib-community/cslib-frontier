/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Falcon.NTRUTrapdoorQROM
import CslibFrontier.Crypto.Computational.SIS.MLKEM.QROMINDCCA
import CslibFrontier.Crypto.Primitives.HQC.QROMINDCCA
import CslibFrontier.Crypto.Protocols.McEliece.QROMINDCCA

/-!
# Post-Quantum QROM Depth Tests

Concrete non-vacuity and failure-witness tests for:
1. Tight `FO-notbot` QROM IND-CCA bound (`FujisakiOkamoto.QROMTight`), including both checked
   failure witnesses (constant-key `Game.advantage = 1` and singleton-message `1 - |K|⁻¹`).
2. End-to-end ML-KEM FO-QROM IND-CCA bridge (`MLKEM.QROMINDCCA`) on `mlkemToyParams` and
   `mlkem512`.
3. Falcon NTRU trapdoor algebra (`falconToyTrapdoor`, `verify_trapdoorPreimage`,
   `ntru_babai_exact_identity`), concrete salted QROM forgery-to-`ℓ₂`-SIS instantiation on
   `n = 1, q = 3`, and both parameter-failure witnesses (`Falcon.NTRUTrapdoorQROM`).
4. Classic McEliece `δ = 0` FO-QROM IND-CCA bridge (`McEliece.QROMINDCCA`) on `repetitionCode3`.
5. HQC FO-QROM IND-CCA bridge (`HQC.QROMINDCCA`) on `hqcToyParams` (both general and zero-DFR).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PostQuantumQROMDepth

open Finset Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.QROM Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto Cslib.Crypto.Protocols.FujisakiOkamoto.QROM
open Cslib.Probability
open scoped BigOperators ENNReal NNReal Matrix

private noncomputable def idUnitStep {α : Type*} :
    α → (EuclideanSpace ℂ Unit ≃ₗᵢ[ℂ] EuclideanSpace ℂ Unit) :=
  fun _ => LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Unit)

/-! ### 1. FO-QROM Tight Bound and Failure Witnesses -/

section FOQromTests

private noncomputable def toyIdPKE : ExplicitCoinPKE Unit Unit Bool Unit Bool where
  keyGen := pure ((), ())
  sampleCoins := pure ()
  encDet _ m _ := m
  dec _ c := some c

private noncomputable def toyFOScheme : Scheme Unit Unit Bool Unit Bool Bool where
  pke := toyIdPKE
  sampleMsg := ProbComp.uniform Bool
  sampleKey := ProbComp.uniform Bool

private theorem toyIdPKE_deltaCorrect_zero : toyIdPKE.DeltaCorrect 0 :=
  ExplicitCoinPKE.deltaCorrect_zero_of_perfect toyIdPKE fun _ _ _ _ _ _ => rfl

private noncomputable def zeroQueryFOAdv {PK M CT K : Type} [Fintype M] [Fintype CT]
    [DecidableEq M] [DecidableEq CT] (q₀ : FOQromQuery M CT) :
    FOQromAdversary PK M CT Unit Unit K where
  alg _ := { queries := 0, init := ket (q₀, (), ()), unitary := fun _ => LinearIsometry.id }
  acc _ := ∅
  queryBound := 0
  queries_le _ := le_rfl
  norm_init _ := norm_ket _

/-- Non-vacuous concrete instantiation of `advantage_foQrom_le_semiclassical` on `toyFOScheme`. -/
example :
    let A : FOQromAdversary Unit Bool Bool Unit Unit Bool :=
      zeroQueryFOAdv (FOQromQuery.hashG false)
    (Game.advantage (foQromRealGame toyFOScheme idUnitStep A)
      (foQromIdealGame toyFOScheme idUnitStep A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (Fintype.card Bool) +
        8 * (A.queryBound : ℝ) * Real.sqrt (0 : ℝ) +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb toyFOScheme idUnitStep A) := by
  intro A
  exact advantage_foQrom_le_semiclassical toyFOScheme (by simp [toyFOScheme])
    toyIdPKE_deltaCorrect_zero idUnitStep A

/-- Checked failure witness 1: constant real key `false` vs ideal key `true` gives exact
`Game.advantage = 1` with a `0`-query quantum adversary. -/
example :
    let A := zeroQueryKeyCheckAdversary (PK := Unit) (CT := Bool)
      (FOQromQuery.hashG false) () () false
    Game.advantage
      (foQromBrokenConstGame toyFOScheme idUnitStep A false true false)
      (foQromBrokenConstGame toyFOScheme idUnitStep A false true true) = 1 :=
  advantage_foQromBrokenConst_eq_one toyFOScheme idUnitStep
    (FOQromQuery.hashG false) () () Bool.false_ne_true

private noncomputable def toySingletonFOScheme : Scheme Unit Unit Unit Unit Unit Bool where
  pke :=
    { keyGen := pure ((), ())
      sampleCoins := pure ()
      encDet := fun _ _ _ => ()
      dec := fun _ _ => some () }
  sampleMsg := ProbComp.uniform Unit
  sampleKey := ProbComp.uniform Bool

private def respUnitBoolEquivZMod6 : FOQromResp Unit Bool ≃ ZMod 6 where
  toFun
    | .respG () => 0
    | .respH false => 1
    | .respH true => 2
    | .respDecaps none => 3
    | .respDecaps (some false) => 4
    | .respDecaps (some true) => 5
  invFun
    | ⟨0, _⟩ => .respG ()
    | ⟨1, _⟩ => .respH false
    | ⟨2, _⟩ => .respH true
    | ⟨3, _⟩ => .respDecaps none
    | ⟨4, _⟩ => .respDecaps (some false)
    | ⟨5, _⟩ => .respDecaps (some true)
  left_inv x := by
    cases x with
    | respG u => cases u; rfl
    | respH b => cases b <;> rfl
    | respDecaps o =>
      cases o with
      | none => rfl
      | some b => cases b <;> rfl
  right_inv x := by fin_cases x <;> rfl

local instance : AddGroup (FOQromResp Unit Bool) := Equiv.addGroup respUnitBoolEquivZMod6

/-- Checked failure witness 2: on singleton message space `M = Unit` and `K = Bool`, a `1`-query
quantum adversary using `addStep` achieves exact `Game.advantage = 1 - 1 / 2 = 1 / 2`. -/
example :
    let A : FOQromAdversary Unit Unit Unit (FOQromResp Unit Bool) Unit Bool :=
      { alg := fun ch =>
          { queries := 1
            init := ket (FOQromQuery.hashH () ch.ct, (0 : FOQromResp Unit Bool), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun ch => {(FOQromQuery.hashH () ch.ct, FOQromResp.respH ch.key, ())}
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    (Game.advantage (foQromRealGame toySingletonFOScheme addStep A)
      (foQromIdealGame toySingletonFOScheme addStep A) : ℝ) = 1 / 2 := by
  have h := advantage_foQrom_singletonMsg toySingletonFOScheme (by simp [toySingletonFOScheme])
  simpa using h.trans (by norm_num)

end FOQromTests

/-! ### 2. ML-KEM FO-QROM Bridge Tests -/

section MLKEMTests

open Cslib.Crypto.MLKEM

/-- Arithmetic compression allowance and guards for `mlkemToyParams` and `mlkem512`. -/
example :
    scalarCompressionAllowance mlkemToyParams = 104 ∧
      727 + scalarCompressionAllowance mlkemToyParams ≤ 831 ∧
      4 * 831 + 2 < mlkemToyParams.q ∧
      727 + scalarCompressionAllowance mlkem512 ≤ 831 ∧
      4 * 831 + 2 < mlkem512.q := by
  decide

/-- Concrete non-vacuity instantiation of `mlkemToyParams_foQrom_advantage_le`. -/
example :
    let P := mlkemToyParams
    let A : FOQromAdversary (PublicKey P) (Fin P.n → Bool) (Ciphertext P) Unit Unit Bool :=
      zeroQueryFOAdv (FOQromQuery.hashG (fun _ => false))
    let B_cpa : CpaAdversary P (PublicKey P × (Fin P.n → Bool)) :=
      foQromCpaAdversary 8 (mlkemFOScheme P Bool) idUnitStep A
    (Game.advantage
      (foQromRealGame (mlkemFOScheme P Bool) idUnitStep A)
      (foQromIdealGame (mlkemFOScheme P Bool) idUnitStep A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.n) +
        8 * (A.queryBound : ℝ) * Real.sqrt (coreNoiseFailureProbability P 727) +
        2 * Real.sqrt ((A.queryBound : ℝ) * (
          ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (mlweKeyReduction P B_cpa false) : ℝ) +
            (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂))
              (mlweReduction P B_cpa false) : ℝ)) +
          ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (mlweKeyReduction P B_cpa true) : ℝ) +
            (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂))
              (mlweReduction P B_cpa true) : ℝ)) +
          4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.n) + (2 ^ 8 : ℝ)⁻¹)) :=
  mlkemToyParams_foQrom_advantage_le 8 idUnitStep
    (zeroQueryFOAdv (FOQromQuery.hashG (fun _ => false)))

/-- Concrete non-vacuity instantiation of `mlkem512_foQrom_advantage_le` (FIPS 203). -/
example :
    let P := mlkem512
    let A : FOQromAdversary (PublicKey P) (Fin P.n → Bool) (Ciphertext P) Unit Unit Bool :=
      zeroQueryFOAdv (FOQromQuery.hashG (fun _ => false))
    let B_cpa : CpaAdversary P (PublicKey P × (Fin P.n → Bool)) :=
      foQromCpaAdversary 8 (mlkemFOScheme P Bool) idUnitStep A
    (Game.advantage
      (foQromRealGame (mlkemFOScheme P Bool) idUnitStep A)
      (foQromIdealGame (mlkemFOScheme P Bool) idUnitStep A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.n) +
        8 * (A.queryBound : ℝ) * Real.sqrt (coreNoiseFailureProbability P 727) +
        2 * Real.sqrt ((A.queryBound : ℝ) * (
          ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (mlweKeyReduction P B_cpa false) : ℝ) +
            (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂))
              (mlweReduction P B_cpa false) : ℝ)) +
          ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (mlweKeyReduction P B_cpa true) : ℝ) +
            (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
              (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂))
              (mlweReduction P B_cpa true) : ℝ)) +
          4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.n) + (2 ^ 8 : ℝ)⁻¹)) :=
  mlkem512_foQrom_advantage_le 8 idUnitStep
    (zeroQueryFOAdv (FOQromQuery.hashG (fun _ => false)))

end MLKEMTests

/-! ### 3. Falcon NTRU Trapdoor and Salted QROM Forgery-to-`ℓ₂`-SIS Tests -/

section FalconTests

open Cslib.Crypto.Falcon

/-- Concrete check of `falconToyTrapdoor.publicKey = 4 + 7x mod 17`. -/
example : falconToyTrapdoor.publicKey = Negacyclic.ofCoeffs ![4, 7] := by
  ext i; fin_cases i <;> decide

/-- Concrete check of NTRU lattice kernel membership and exact Babai identity on
`falconToyTrapdoor` (`n = 2, q = 17`). -/
example :
    let cInt : Negacyclic ℤ falconToyParams.n := Negacyclic.ofCoeffs ![3, 1]
    let pre := falconToyTrapdoor.trapdoorPreimage cInt 1 0
    pairSquaredNorm falconToyParams pre.1 pre.2 = 9 ∧
      verify falconToyParams falconToyTrapdoor.publicKey
        (reduceHom falconToyParams cInt) pre.2 = true := by
  refine ⟨by decide, ?_⟩
  exact falconToyTrapdoor.verify_trapdoorPreimage rfl 1 0 (by decide)

/-- Concrete check of `falconVerificationMatrix_mulVec_latticeVec` and `ntru_babai_exact_identity`
on `falconToyTrapdoor`. -/
example :
    let z₁ : Negacyclic ℤ falconToyParams.n := 1
    let z₂ : Negacyclic ℤ falconToyParams.n := -1
    let cInt : Negacyclic ℤ falconToyParams.n := Negacyclic.ofCoeffs ![3, 1]
    falconVerificationMatrix falconToyParams falconToyTrapdoor.publicKey *ᵥ
      (Int.cast ∘ falconPairVec falconToyParams
        (falconToyTrapdoor.latticeVec z₁ z₂).1 (falconToyTrapdoor.latticeVec z₁ z₂).2) = 0 ∧
      ((-cInt * falconToyTrapdoor.F) * falconToyTrapdoor.g +
        (cInt * falconToyTrapdoor.f) * falconToyTrapdoor.G =
          (falconToyParams.q : Negacyclic ℤ falconToyParams.n) * cInt) :=
  ⟨falconToyTrapdoor.falconVerificationMatrix_mulVec_latticeVec 1 (-1),
   (falconToyTrapdoor.ntru_babai_exact_identity (Negacyclic.ofCoeffs ![3, 1])).1⟩

private def falconMiniParams : VerificationParams where
  n := 1
  q := 3
  squaredNormBound := 2
  q_pos := by decide

private def falconMiniIdx0 : Fin falconMiniParams.n := ⟨0, by decide⟩

private def falconMiniCenter (x : ZMod 3) : ℤ :=
  match x.val with
  | 0 => 0
  | 1 => 1
  | _ => -1

private def falconMiniPair (u : ZMod 3 × Bool) :
    IntegerPolynomial falconMiniParams × IntegerPolynomial falconMiniParams :=
  if u.2 then
    (fun _ => falconMiniCenter (u.1 - 1), fun _ => 1)
  else
    (fun _ => falconMiniCenter u.1, fun _ => 0)

private theorem falconMiniPair_short (u : ZMod 3 × Bool) :
    pairSquaredNorm falconMiniParams (falconMiniPair u).1 (falconMiniPair u).2 ≤
      falconMiniParams.squaredNormBound := by
  rcases u with ⟨x, b⟩
  fin_cases x <;> cases b <;> decide

private theorem falconMiniPair_syndrome (u : ZMod 3 × Bool) :
    falconSyndrome falconMiniParams 1 (falconMiniPair u) = Negacyclic.ofCoeffs (fun _ => u.1) := by
  rcases u with ⟨x, b⟩
  ext i; fin_cases i
  fin_cases x <;> cases b <;> decide

private theorem falconMiniPair_syndrome_uniform :
    (Cslib.Probability.PMF.uniformOfFintype (ZMod 3 × Bool)).map
        (falconSyndrome falconMiniParams 1 ∘ falconMiniPair) =
      Cslib.Probability.PMF.uniformOfFintype (Polynomial falconMiniParams) := by
  classical
  ext c
  let c0 : ZMod 3 := c.coeffs falconMiniIdx0
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [Function.comp_apply, falconMiniPair_syndrome,
    Cslib.Probability.PMF.uniformOfFintype_apply]
  have hfilt :
      (univ.filter fun u : ZMod 3 × Bool =>
        c = Negacyclic.ofCoeffs (fun _ : Fin falconMiniParams.n => u.1)) =
        {(c0, false), (c0, true)} := by
    ext ⟨x, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have hx : c0 = x := congrFun (congrArg Negacyclic.coeffs h) falconMiniIdx0
      cases b <;> [exact Or.inl ⟨hx.symm, rfl⟩; exact Or.inr ⟨hx.symm, rfl⟩]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ext i <;> fin_cases i <;> rfl
  rw [← sum_filter, hfilt, sum_const, card_pair (by simp), nsmul_eq_mul]
  have h1 : Fintype.card (ZMod 3 × Bool) = 6 := by decide
  have h2 : Fintype.card (Polynomial falconMiniParams) = 3 := by
    rw [Fintype.card_congr Negacyclic.coeffsEquiv]; decide
  rw [h1, h2]
  norm_cast
  rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
    (Or.inl (by norm_num)), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_mul]

private theorem falconMiniPair_coll (c : Polynomial falconMiniParams)
    (z : IntegerPolynomial falconMiniParams) :
    (∑ u : ZMod 3 × Bool,
        if falconSyndrome falconMiniParams 1 (falconMiniPair u) = c ∧ (falconMiniPair u).2 = z
        then ((Cslib.Probability.PMF.uniformOfFintype (ZMod 3 × Bool)) u).toReal else 0) ≤
      (1 / 2 : ℝ) *
        (((Cslib.Probability.PMF.uniformOfFintype (ZMod 3 × Bool)).map
          (falconSyndrome falconMiniParams 1 ∘ falconMiniPair)) c).toReal := by
  rw [falconMiniPair_syndrome_uniform]
  have hcard3 : Fintype.card (Polynomial falconMiniParams) = 3 := by
    rw [Fintype.card_congr Negacyclic.coeffsEquiv]; decide
  have hcard6 : Fintype.card (ZMod 3 × Bool) = 6 := by decide
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, hcard3, hcard6]
  have hsub :
      (univ.filter fun u : ZMod 3 × Bool =>
        falconSyndrome falconMiniParams 1 (falconMiniPair u) = c ∧
          (falconMiniPair u).2 = z).card ≤ 1 := by
    rw [card_le_one]
    intro ⟨x₁, b₁⟩ h₁ ⟨x₂, b₂⟩ h₂
    simp only [mem_filter, mem_univ, true_and, falconMiniPair_syndrome] at h₁ h₂
    have hx : x₁ = x₂ := by
      have h := h₁.1.trans h₂.1.symm
      exact congrFun (congrArg Negacyclic.coeffs h) falconMiniIdx0
    have hb : b₁ = b₂ := by
      have h := h₁.2.trans h₂.2.symm
      have h0 := congrFun h falconMiniIdx0
      cases b₁ <;> cases b₂ <;> simp [falconMiniPair] at h0 ⊢
    exact Prod.ext hx hb
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hle : ((univ.filter fun u : ZMod 3 × Bool =>
      falconSyndrome falconMiniParams 1 (falconMiniPair u) = c ∧
        (falconMiniPair u).2 = z).card : ℝ) ≤ 1 := by exact_mod_cast hsub
  nlinarith

/-- Concrete non-vacuous instantiation of `falcon_salted_qrom_forgery_to_ell2SIS_le` on
`falconMiniParams` (`n = 1, q = 3, squaredNormBound = 2`) with `ε_syn = 0` and `p_coll = 1 / 2`. -/
example :
    let msgs : Fin 1 ↪ Bool := ⟨fun _ => false, fun i j _ => Subsingleton.elim i j⟩
    let A : (Fin 1 → Polynomial falconMiniParams) → QuantumOracleAlg (Bool × Bool) Unit Unit :=
      fun _ =>
        { queries := 0
          init := ket ((false, true), (), ())
          unitary := fun _ => LinearIsometry.id }
    let preLaw := Cslib.Probability.PMF.uniformOfFintype (ZMod 3 × Bool)
    (Game.advantage
      (falconSaltedQromForgeGame falconMiniParams 1 msgs idUnitStep A
        (fun p => p.1) (fun _ => 0)) (PMF.pure false) : ℝ) ≤
      2 * (0 : ℝ) / Real.sqrt (Fintype.card Bool) +
        ((2 * 0 + 1 : ℕ) : ℝ) ^ 2 *
          ((Game.advantage
              (falconSaltedMrSisGame falconMiniParams 1 preLaw falconMiniPair idUnitStep A
                (fun _ => norm_ket _) (fun p => p.1) (fun _ => 0))
              (PMF.pure false) : ℝ) +
            (1 / 2 : ℝ) + 0) := by
  intro msgs A preLaw
  have h := falcon_salted_qrom_forgery_to_ell2SIS_le falconMiniParams 1 msgs preLaw falconMiniPair
    (fun u _ => falconMiniPair_short u) (ε_syn := 0)
    (by rw [falconMiniPair_syndrome_uniform]; simp) falconMiniPair_coll idUnitStep A 0
    (fun _ => le_rfl) (fun _ => norm_ket _) (fun p => p.1) (fun _ => 0)
  simpa using h

/-- Checked Falcon failure witness 1: when `n * (q / 2)^2 ≤ squaredNormBound`, a `0`-query forger
achieves `Game.advantage = 1`. -/
example :
    let P : VerificationParams :=
      { n := 2, q := 17, squaredNormBound := 128, q_pos := by decide }
    let A : QuantumOracleAlg Bool Unit Unit :=
      { queries := 0, init := ket (false, (), ()), unitary := fun _ => LinearIsometry.id }
    Game.advantage
      (falconQromForgeGame P 1 idUnitStep A (fun _ => false) (fun _ => 0)) (PMF.pure false) = 1 :=
  advantage_falconForge_trivialNorm_eq_one
    { n := 2, q := 17, squaredNormBound := 128, q_pos := by decide }
    (by decide) 1 idUnitStep false () ()

/-- Checked Falcon failure witness 2: when `q^2 ≤ squaredNormBound` (`0 < n`), a `0`-query forger
outputs nonzero `s₂ = q • e₀` and achieves `Game.advantage = 1` on the zero-target game. -/
example :
    let P : VerificationParams :=
      { n := 2, q := 17, squaredNormBound := 289, q_pos := by decide }
    let s₂ : IntegerPolynomial P := fun j => if j = ⟨0, by decide⟩ then (17 : ℤ) else 0
    let A : QuantumOracleAlg Bool Unit Unit :=
      { queries := 0, init := ket (false, (), ()), unitary := fun _ => LinearIsometry.id }
    s₂ ≠ 0 ∧
      Game.advantage
        (quantumRunGame idUnitStep A (fun _ => (0 : Polynomial P))
          (falconForgeAcc P 1 (fun _ => false) (fun _ => s₂) (fun _ => 0)))
        (PMF.pure false) = 1 :=
  advantage_falconForge_qShift_zeroTarget_eq_one
    { n := 2, q := 17, squaredNormBound := 289, q_pos := by decide }
    (by decide) (by decide) 1 idUnitStep false () ()

end FalconTests

/-! ### 4. Classic McEliece `δ = 0` FO-QROM Bridge Tests -/

section McElieceTests

open Cslib.Crypto.Protocols.McEliece

/-- Concrete non-vacuous instantiation of `mcEliece_foQrom_advantage_le_semiclassical` with
`δ = 0` on the `[3, 1, 3]` binary repetition code `repetitionCode3`. -/
example :
    let A : FOQromAdversary (McEliecePK 1 3) (Fin 1 → ZMod 2) (Fin 3 → ZMod 2) Unit Unit Bool :=
      zeroQueryFOAdv (FOQromQuery.hashG 0)
    (Game.advantage
      (foQromRealGame (mcElieceFOScheme repetitionCode3 (by decide) Bool) idUnitStep A)
      (foQromIdealGame (mcElieceFOScheme repetitionCode3 (by decide) Bool) idUnitStep A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ (1 : ℕ)) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb (mcElieceFOScheme repetitionCode3 (by decide) Bool) idUnitStep A) :=
  mcEliece_foQrom_advantage_le_semiclassical repetitionCode3 (by decide)
    idUnitStep (zeroQueryFOAdv (FOQromQuery.hashG 0))

/-- Concrete non-vacuous instantiation of `mcEliece_foQrom_advantage_le_cpa` (`δ = 0`) on
`repetitionCode3`. -/
example :
    let A : FOQromAdversary (McEliecePK 1 3) (Fin 1 → ZMod 2) (Fin 3 → ZMod 2) Unit Unit Bool :=
      zeroQueryFOAdv (FOQromQuery.hashG 0)
    let B_cpa :=
      foQromCpaAdversary 8 (mcElieceFOScheme repetitionCode3 (by decide) Bool) idUnitStep A
    (Game.advantage
      (foQromRealGame (mcElieceFOScheme repetitionCode3 (by decide) Bool) idUnitStep A)
      (foQromIdealGame (mcElieceFOScheme repetitionCode3 (by decide) Bool) idUnitStep A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ (1 : ℕ)) +
        2 * Real.sqrt ((A.queryBound : ℝ) * (
          ((mcEliecePKE repetitionCode3 (by decide)).cpaAdvantage B_cpa : ℝ) +
            4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ (1 : ℕ)) + (2 ^ 8 : ℝ)⁻¹)) :=
  mcEliece_foQrom_advantage_le_cpa repetitionCode3 (by decide) 8
    idUnitStep (zeroQueryFOAdv (FOQromQuery.hashG 0))

end McElieceTests

/-! ### 5. HQC FO-QROM Bridge Tests -/

section HQCTests

open Cslib.Crypto.HQC

/-- Concrete non-vacuous instantiation of the general HQC FO-QROM IND-CCA bridge on
`hqcToyParams` (`n = 7, k = 1, ω = ωᵣ = ωₑ = 1, Δ = 3`). -/
example :
    let P := hqcToyParams
    let A : FOQromAdversary (PKEPublicKey P) (PKEMessage P) (PKECiphertext P) Unit Unit Bool :=
      zeroQueryFOAdv (FOQromQuery.hashG (fun _ => false))
    let B_cpa := foQromCpaAdversary 8 (hqcFOScheme P hqcToyEncode hqcToyDecode Bool) idUnitStep A
    (Game.advantage
      (foQromRealGame (hqcFOScheme P hqcToyEncode hqcToyDecode Bool) idUnitStep A)
      (foQromIdealGame (hqcFOScheme P hqcToyEncode hqcToyDecode Bool) idUnitStep A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.k) +
        8 * (A.queryBound : ℝ) * Real.sqrt (pkeFullNoiseFailureProbability P) +
        2 * Real.sqrt ((A.queryBound : ℝ) * (
          2 * ((twoDQCSDAdvantage P hqcToyEncode B_cpa : ℝ) +
               (threeDQCSDAdvantage P hqcToyEncode B_cpa : ℝ)) +
          4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) + (2 ^ 8 : ℝ)⁻¹)) :=
  hqc_foQrom_advantage_le hqcToyParams hqcToyEncode hqcToyDecode
    decoderCorrects_hqcToy rfl 8 idUnitStep
    (zeroQueryFOAdv (FOQromQuery.hashG (fun _ => false)))

/-- Concrete non-vacuous instantiation of the zero-DFR (`δ = 0`) HQC FO-QROM IND-CCA bridge on
`hqcToyParams`. -/
example :
    let P := hqcToyParams
    let A : FOQromAdversary (PKEPublicKey P) (PKEMessage P) (PKECiphertext P) Unit Unit Bool :=
      zeroQueryFOAdv (FOQromQuery.hashG (fun _ => false))
    let B_cpa := foQromCpaAdversary 8 (hqcFOScheme P hqcToyEncode hqcToyDecode Bool) idUnitStep A
    (Game.advantage
      (foQromRealGame (hqcFOScheme P hqcToyEncode hqcToyDecode Bool) idUnitStep A)
      (foQromIdealGame (hqcFOScheme P hqcToyEncode hqcToyDecode Bool) idUnitStep A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.k) +
        2 * Real.sqrt ((A.queryBound : ℝ) * (
          2 * ((twoDQCSDAdvantage P hqcToyEncode B_cpa : ℝ) +
               (threeDQCSDAdvantage P hqcToyEncode B_cpa : ℝ)) +
          4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) + (2 ^ 8 : ℝ)⁻¹)) :=
  hqc_foQrom_advantage_le_zero_dfr hqcToyParams hqcToyEncode hqcToyDecode
    decoderCorrects_hqcToy rfl (by decide) 8 idUnitStep
    (zeroQueryFOAdv (FOQromQuery.hashG (fun _ => false)))

end HQCTests

end CslibFrontierTests.Crypto.PostQuantumQROMDepth
