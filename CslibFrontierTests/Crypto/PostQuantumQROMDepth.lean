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
1. Tight `FO-notbot` QROM IND-CCA bound (`FujisakiOkamoto.QROMTight`), including a genuine
   `q = 1` `addStep` non-vacuity witness on `Fin 64` with proven `RHS = 3 / 4 < 1` and both
   checked failure witnesses (constant-key `Game.advantage = 1` and singleton-message
   `1 - |K|⁻¹`).
2. Concrete ML-KEM FO-QROM IND-CCA bridge step (`MLKEM.QROMINDCCA`) on `mlkemToyParams` and
   `mlkem512`.
3. Falcon NTRU trapdoor algebra (`falconToyTrapdoor`, `verify_trapdoorPreimage`,
   `ntru_babai_exact_identity`), a genuine `q = 1` `addStep` hidden-salt QROM forgery-to-`ℓ₂`-SIS
   non-vacuity witness on `n = 4, q = 7, squaredNormBound = 20 < 36 = n * (q / 2)²` with
   `Salt = Fin 64` and proven `RHS = 13 / 16 < 1`, and both parameter-failure witnesses
   (`Falcon.NTRUTrapdoorQROM`).
4. Finite McEliece `δ = 0` FO-QROM IND-CCA bridge step (`McEliece.QROMINDCCA`) on
   `repetitionCode3`.
5. Ideal HQC FO-QROM IND-CCA bridge step (`HQC.QROMINDCCA`) on `hqcToyParams` (both general and
   zero-DFR).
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

private noncomputable def zeroQueryFOAdv {PK M CT K : Type} [Fintype M] [Fintype CT]
    [DecidableEq M] [DecidableEq CT] (q₀ : FOQromQuery M CT) :
    FOQromAdversary PK M CT Unit Unit K where
  alg _ := { queries := 0, init := ket (q₀, (), ()), unitary := fun _ => LinearIsometry.id }
  acc _ := ∅
  queryBound := 0
  queries_le _ := le_rfl
  norm_init _ := norm_ket _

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
    | respG u =>
      cases u
      rfl
    | respH b => cases b <;> rfl
    | respDecaps o =>
      cases o with
      | none => rfl
      | some b => cases b <;> rfl
  right_inv x := by fin_cases x <;> rfl

local instance : AddGroup (FOQromResp Unit Bool) := Equiv.addGroup respUnitBoolEquivZMod6

private noncomputable def toyIdPKE64 : ExplicitCoinPKE Unit Unit (Fin 64) Unit (Fin 64) where
  keyGen := pure ((), ())
  sampleCoins := pure ()
  encDet _ m _ := m
  dec _ c := some c

private noncomputable def toyFOScheme64 : Scheme Unit Unit (Fin 64) Unit (Fin 64) Bool where
  pke := toyIdPKE64
  sampleMsg := ProbComp.uniform (Fin 64)
  sampleKey := ProbComp.uniform Bool

private theorem toyIdPKE64_deltaCorrect_zero : toyIdPKE64.DeltaCorrect 0 :=
  ExplicitCoinPKE.deltaCorrect_zero_of_perfect toyIdPKE64 fun _ _ _ _ _ _ => rfl

private noncomputable def oneQueryFOAdv64 :
    FOQromAdversary Unit (Fin 64) (Fin 64) (FOQromResp Unit Bool) Unit Bool where
  alg _ :=
    { queries := 1
      init := ket (FOQromQuery.hashG (0 : Fin 64), (0 : FOQromResp Unit Bool), ())
      unitary := fun _ => LinearIsometry.id }
  acc _ := {(FOQromQuery.hashG (0 : Fin 64), FOQromResp.respG (), ())}
  queryBound := 1
  queries_le _ := le_rfl
  norm_init _ := norm_ket _

private theorem oneQueryFOAdv64_semiClassicalFindProb
    (ch : KEM.Challenge Unit (Fin 64) Bool)
    (O : FOQromQuery (Fin 64) (Fin 64) → FOQromResp Unit Bool) (mTarget : Fin 64) :
    semiClassicalFindProb addStep (oneQueryFOAdv64.alg ch) O (foTargetSet mTarget) =
      if mTarget = 0 then 1 else 0 := by
  simp only [semiClassicalFindProb, oneQueryFOAdv64, Finset.range_one, Finset.sum_singleton,
    runPunctured, LinearIsometry.id_apply, norm_sq_setQueryProj_eq_measureProb]
  simp only [measureProb, Finset.sum_filter]
  rw [Finset.sum_eq_single (FOQromQuery.hashG (0 : Fin 64), (0 : FOQromResp Unit Bool), ())]
  · by_cases hm : mTarget = 0
    · subst hm
      simp [ket_apply]
    · have hnot : (FOQromQuery.hashG (0 : Fin 64) : FOQromQuery (Fin 64) (Fin 64)) ∉
          foTargetSet mTarget := by
        simp [Ne.symm hm]
      simp [hm, hnot]
  · intro p _ hp
    simp [ket_apply, hp]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem oneQueryFOAdv64_findProb :
    foQromFindProb toyFOScheme64 addStep oneQueryFOAdv64 = (64 : ℝ)⁻¹ := by
  have hat (mTarget cStar : Fin 64) :
      foQromKeylessFindProbAt toyFOScheme64 addStep oneQueryFOAdv64 () mTarget cStar =
        if mTarget = 0 then 1 else 0 := by
    unfold foQromKeylessFindProbAt
    simp_rw [oneQueryFOAdv64_semiClassicalFindProb, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
  unfold foQromFindProb
  simp_rw [hat]
  simp only [toyFOScheme64, toyIdPKE64, ProbComp.eval_pure, ProbComp.eval_uniform,
    Fintype.sum_unique, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  rw [Finset.sum_eq_single (0 : Fin 64)]
  · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  · intro m _ hm
    simp [hm]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Genuine `q = 1` `addStep` non-vacuity witness for `advantage_foQrom_le_semiclassical` on
`M = Fin 64`: proves both the FO-QROM bound and that its RHS equals `3 / 4 < 1`. -/
example :
    let rhs :=
      4 * (oneQueryFOAdv64.queryBound : ℝ) / Real.sqrt (Fintype.card (Fin 64)) +
        8 * (oneQueryFOAdv64.queryBound : ℝ) * Real.sqrt (0 : ℝ) +
        2 * Real.sqrt ((oneQueryFOAdv64.queryBound : ℝ) *
          foQromFindProb toyFOScheme64 addStep oneQueryFOAdv64)
    (Game.advantage (foQromRealGame toyFOScheme64 addStep oneQueryFOAdv64)
      (foQromIdealGame toyFOScheme64 addStep oneQueryFOAdv64) : ℝ) ≤ rhs ∧
      rhs = 3 / 4 ∧ rhs < 1 := by
  intro rhs
  have hle :
      (Game.advantage (foQromRealGame toyFOScheme64 addStep oneQueryFOAdv64)
        (foQromIdealGame toyFOScheme64 addStep oneQueryFOAdv64) : ℝ) ≤ rhs :=
    advantage_foQrom_le_semiclassical toyFOScheme64 (by simp [toyFOScheme64])
      toyIdPKE64_deltaCorrect_zero addStep oneQueryFOAdv64
  have hsqrt64 : Real.sqrt (64 : ℝ) = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrtInv : Real.sqrt (64 : ℝ)⁻¹ = (8 : ℝ)⁻¹ := by
    rw [Real.sqrt_inv, hsqrt64]
  have hrhs : rhs = 3 / 4 := by
    dsimp only [rhs]
    rw [oneQueryFOAdv64_findProb]
    simp only [oneQueryFOAdv64, Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul,
      Real.sqrt_zero, mul_zero, add_zero, hsqrt64, hsqrtInv]
    norm_num
  exact ⟨hle, hrhs, by linarith⟩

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
  ext i
  fin_cases i <;> decide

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

private def falconNonTrivParams : VerificationParams where
  n := 4
  q := 7
  squaredNormBound := 20
  q_pos := by decide

private def falcon7Pair (u : ZMod 7 × Bool) : ℤ × ℤ :=
  match u.1.val, u.2 with
  | 0, false => (0, 0)
  | 0, true => (1, -1)
  | 1, false => (1, 0)
  | 1, true => (0, 1)
  | 2, false => (1, 1)
  | 2, true => (2, 0)
  | 3, false => (2, 1)
  | 3, true => (1, 2)
  | 4, false => (-2, -1)
  | 4, true => (-1, -2)
  | 5, false => (-1, -1)
  | 5, true => (-2, 0)
  | _, false => (-1, 0)
  | _, true => (0, -1)

private theorem falcon7Pair_norm (u : ZMod 7 × Bool) :
    (falcon7Pair u).1.natAbs ^ 2 + (falcon7Pair u).2.natAbs ^ 2 ≤ 5 := by
  rcases u with ⟨x, b⟩
  fin_cases x <;> cases b <;> decide

private theorem falcon7Pair_sum (u : ZMod 7 × Bool) :
    ((falcon7Pair u).1 : ZMod 7) + ((falcon7Pair u).2 : ZMod 7) = u.1 := by
  rcases u with ⟨x, b⟩
  fin_cases x <;> cases b <;> decide

private theorem falcon7Pair_snd_ne (x : ZMod 7) :
    (falcon7Pair (x, false)).2 ≠ (falcon7Pair (x, true)).2 := by
  fin_cases x <;> decide

private def falconNonTrivPair (u : Fin 4 → ZMod 7 × Bool) :
    IntegerPolynomial falconNonTrivParams × IntegerPolynomial falconNonTrivParams :=
  (fun i => (falcon7Pair (u i)).1, fun i => (falcon7Pair (u i)).2)

private theorem falconNonTrivPair_short (u : Fin 4 → ZMod 7 × Bool) :
    pairSquaredNorm falconNonTrivParams (falconNonTrivPair u).1 (falconNonTrivPair u).2 ≤
      falconNonTrivParams.squaredNormBound := by
  unfold pairSquaredNorm falconNonTrivPair
  rw [← Finset.sum_add_distrib]
  calc ∑ i : Fin 4, ((falcon7Pair (u i)).1.natAbs ^ 2 + (falcon7Pair (u i)).2.natAbs ^ 2)
      ≤ ∑ _i : Fin 4, 5 := Finset.sum_le_sum fun i _ => falcon7Pair_norm (u i)
    _ = 20 := by decide

private theorem falconNonTrivPair_syndrome (u : Fin 4 → ZMod 7 × Bool) :
    falconSyndrome falconNonTrivParams 1 (falconNonTrivPair u) =
      Negacyclic.ofCoeffs (fun i => (u i).1) := by
  rw [falconSyndrome, mul_one]
  ext i
  simp only [reduce, falconNonTrivPair, Negacyclic.coeffs_add, Pi.add_apply]
  exact falcon7Pair_sum (u i)

private theorem falconNonTrivPair_syndrome_uniform :
    (Cslib.Probability.PMF.uniformOfFintype (Fin 4 → ZMod 7 × Bool)).map
        (falconSyndrome falconNonTrivParams 1 ∘ falconNonTrivPair) =
      Cslib.Probability.PMF.uniformOfFintype (Polynomial falconNonTrivParams) := by
  classical
  ext c
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [Function.comp_apply, falconNonTrivPair_syndrome,
    Cslib.Probability.PMF.uniformOfFintype_apply]
  have hcard_filt :
      (univ.filter fun u : Fin 4 → ZMod 7 × Bool =>
        c = Negacyclic.ofCoeffs (fun i => (u i).1)).card = 16 := by
    have hbij :
        (univ.filter fun u : Fin 4 → ZMod 7 × Bool =>
          c = Negacyclic.ofCoeffs (fun i => (u i).1)).card =
          (univ : Finset (Fin 4 → Bool)).card :=
      Finset.card_bij (fun u _ i => (u i).2)
        (fun _ _ => mem_univ _)
        (fun u₁ h₁ u₂ h₂ heq => by
          funext i
          simp only [mem_filter, mem_univ, true_and] at h₁ h₂
          have hf1 := congrFun (congrArg Negacyclic.coeffs h₁) i
          have hf2 := congrFun (congrArg Negacyclic.coeffs h₂) i
          exact Prod.ext (hf1.symm.trans hf2) (congrFun heq i))
        (fun b _ => ⟨fun i => (c.coeffs i, b i), by
          simp only [mem_filter, mem_univ, true_and]
          ext i
          rfl, rfl⟩)
    rw [hbij, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  rw [← sum_filter, sum_const, hcard_filt, nsmul_eq_mul]
  have h1 : Fintype.card (Fin 4 → ZMod 7 × Bool) = 16 * 7 ^ 4 := by
    simp [Fintype.card_prod]
  have h2 : Fintype.card (Polynomial falconNonTrivParams) = 7 ^ 4 := by
    rw [Fintype.card_congr Negacyclic.coeffsEquiv]
    change Fintype.card (Fin 4 → ZMod 7) = 7 ^ 4
    simp
  have h16 : ((16 * 7 ^ 4 : ℕ) : ℝ≥0∞) = ((16 : ℕ) : ℝ≥0∞) * ((7 ^ 4 : ℕ) : ℝ≥0∞) :=
    Nat.cast_mul 16 (7 ^ 4)
  rw [h1, h2, h16, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem falconNonTrivPair_coll (c : Polynomial falconNonTrivParams)
    (z : IntegerPolynomial falconNonTrivParams) :
    (∑ u : Fin 4 → ZMod 7 × Bool,
        if falconSyndrome falconNonTrivParams 1 (falconNonTrivPair u) = c ∧
            (falconNonTrivPair u).2 = z
        then ((Cslib.Probability.PMF.uniformOfFintype (Fin 4 → ZMod 7 × Bool)) u).toReal
        else 0) ≤
      (1 / 16 : ℝ) *
        (((Cslib.Probability.PMF.uniformOfFintype (Fin 4 → ZMod 7 × Bool)).map
          (falconSyndrome falconNonTrivParams 1 ∘ falconNonTrivPair)) c).toReal := by
  rw [falconNonTrivPair_syndrome_uniform]
  have hcard1 : Fintype.card (Polynomial falconNonTrivParams) = 7 ^ 4 := by
    rw [Fintype.card_congr Negacyclic.coeffsEquiv]
    change Fintype.card (Fin 4 → ZMod 7) = 7 ^ 4
    simp
  have hcard2 : Fintype.card (Fin 4 → ZMod 7 × Bool) = 16 * 7 ^ 4 := by
    simp [Fintype.card_prod]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, hcard1, hcard2]
  have hsub :
      (univ.filter fun u : Fin 4 → ZMod 7 × Bool =>
        falconSyndrome falconNonTrivParams 1 (falconNonTrivPair u) = c ∧
          (falconNonTrivPair u).2 = z).card ≤ 1 := by
    rw [card_le_one]
    intro u₁ h₁ u₂ h₂
    simp only [mem_filter, mem_univ, true_and, falconNonTrivPair_syndrome] at h₁ h₂
    funext i
    have hx : (u₁ i).1 = (u₂ i).1 :=
      congrFun (congrArg Negacyclic.coeffs (h₁.1.trans h₂.1.symm)) i
    have hsnd : (falcon7Pair (u₁ i)).2 = (falcon7Pair (u₂ i)).2 :=
      congrFun (h₁.2.trans h₂.2.symm) i
    have hb : (u₁ i).2 = (u₂ i).2 := by
      rcases h1eq : u₁ i with ⟨x₁, b₁⟩
      rcases h2eq : u₂ i with ⟨x₂, b₂⟩
      rw [h1eq, h2eq] at hx hsnd
      dsimp only at hx ⊢
      subst hx
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd hsnd (falcon7Pair_snd_ne x₁)
      · exact absurd hsnd.symm (falcon7Pair_snd_ne x₁)
      · rfl
    exact Prod.ext hx hb
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hle : ((univ.filter fun u : Fin 4 → ZMod 7 × Bool =>
      falconSyndrome falconNonTrivParams 1 (falconNonTrivPair u) = c ∧
        (falconNonTrivPair u).2 = z).card : ℝ) ≤ (1 : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr hsub
  calc _ ≤ (1 : ℝ) * ((16 * 7 ^ 4 : ℕ) : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 1 / 16 * ((7 ^ 4 : ℕ) : ℝ)⁻¹ := by norm_num

private theorem falconNonTriv_not_isEll2_of_const100
    (u : Fin 4 → ZMod 7 × Bool) (s₁ : IntegerPolynomial falconNonTrivParams) :
    ¬ SIS.IsEll2Solution (falconVerificationMatrix falconNonTrivParams 1)
        (2 * Real.sqrt falconNonTrivParams.squaredNormBound)
        (falconPairVec falconNonTrivParams s₁
          ((fun _ => (100 : ℤ)) - (falconNonTrivPair u).2)) := by
  rintro ⟨_, hnorm, _⟩
  let v : EuclideanSpace ℝ (Fin (2 * falconNonTrivParams.n)) :=
    WithLp.toLp 2 fun k =>
      ((falconPairVec falconNonTrivParams s₁
        ((fun _ => (100 : ℤ)) - (falconNonTrivPair u).2) k : ℤ) : ℝ)
  have hsq : ‖v‖ ^ 2 ≤ 80 := by
    have h1 : ‖v‖ ^ 2 ≤ (2 * Real.sqrt (20 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h2 : (2 * Real.sqrt (20 : ℝ)) ^ 2 = 80 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  rw [EuclideanSpace.norm_sq_eq] at hsq
  let k0 : Fin (2 * falconNonTrivParams.n) :=
    finProdFinEquiv ((1 : Fin 2), (⟨0, by decide⟩ : Fin falconNonTrivParams.n))
  have hterm : ‖v.ofLp k0‖ ^ 2 ≤ 80 :=
    (Finset.single_le_sum (f := fun k => ‖v.ofLp k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ k0)).trans hsq
  have heval : falconPairVec falconNonTrivParams s₁
      ((fun _ => (100 : ℤ)) - (falconNonTrivPair u).2) k0 =
      (100 : ℤ) - (falcon7Pair (u 0)).2 := by
    rw [falconPairVec, flattenPolyVec_apply]
    rfl
  change ‖((falconPairVec falconNonTrivParams s₁
      ((fun _ => (100 : ℤ)) - (falconNonTrivPair u).2) k0 : ℤ) : ℝ)‖ ^ 2 ≤ 80 at hterm
  rw [heval, Real.norm_eq_abs, sq_abs] at hterm
  have hle5 := falcon7Pair_norm (u 0)
  have hbound : (falcon7Pair (u 0)).2 ≤ 2 := by
    have hnat : (falcon7Pair (u 0)).2.natAbs ≤ 2 := by nlinarith
    omega
  have hge98 : (98 : ℝ) ≤ ((100 - (falcon7Pair (u 0)).2 : ℤ) : ℝ) := by
    exact_mod_cast (show (98 : ℤ) ≤ 100 - (falcon7Pair (u 0)).2 by omega)
  nlinarith

/-- Genuine `q = 1` `addStep` non-vacuity witness for `falcon_salted_qrom_forgery_to_ell2SIS_le`
strictly outside the trivial-forgery regime (`squaredNormBound = 20 < 36 = 4 * (7 / 2)²`) with
`Salt = Fin 64`: proves the inequality, `2 * 1 / √64 = 1 / 4 < 1`, and `RHS = 13 / 16 < 1`. -/
example :
    let msgs : Fin 1 ↪ Bool := ⟨fun _ => false, fun i j _ => Subsingleton.elim i j⟩
    let A : (Fin 1 → Polynomial falconNonTrivParams) →
        QuantumOracleAlg (Fin 64 × Bool) (Polynomial falconNonTrivParams) Unit :=
      fun _ =>
        { queries := 1
          init := ket (((0 : Fin 64), true), (0 : Polynomial falconNonTrivParams), ())
          unitary := fun _ => LinearIsometry.id }
    let preLaw := Cslib.Probability.PMF.uniformOfFintype (Fin 4 → ZMod 7 × Bool)
    let outZ : (Fin 64 × Bool) × Polynomial falconNonTrivParams × Unit →
        IntegerPolynomial falconNonTrivParams := fun _ => fun _ => (100 : ℤ)
    let rhs :=
      2 * (1 : ℝ) / Real.sqrt (Fintype.card (Fin 64)) +
        ((2 * 1 + 1 : ℕ) : ℝ) ^ 2 *
          ((Game.advantage
              (falconSaltedMrSisGame falconNonTrivParams 1 preLaw falconNonTrivPair addStep A
                (fun _ => norm_ket _) (fun p => p.1) outZ)
              (PMF.pure false) : ℝ) +
            (1 / 16 : ℝ) + 0)
    falconNonTrivParams.squaredNormBound <
        falconNonTrivParams.n * (falconNonTrivParams.q / 2) ^ 2 ∧
      (Game.advantage
        (falconSaltedQromForgeGame falconNonTrivParams 1 msgs addStep A (fun p => p.1) outZ)
        (PMF.pure false) : ℝ) ≤ rhs ∧
      rhs = 13 / 16 ∧ rhs < 1 := by
  intro msgs A preLaw outZ rhs
  have hsyn : (1 / 2 : ℝ) * ∑ c : Polynomial falconNonTrivParams,
      |((preLaw.map (falconSyndrome falconNonTrivParams 1 ∘ falconNonTrivPair)) c).toReal -
        ((Cslib.Probability.PMF.uniformOfFintype (Polynomial falconNonTrivParams)) c).toReal| ≤
      0 := by
    rw [falconNonTrivPair_syndrome_uniform]
    simp
  have hle := falcon_salted_qrom_forgery_to_ell2SIS_le falconNonTrivParams 1 msgs preLaw
    falconNonTrivPair (fun u _ => falconNonTrivPair_short u) hsyn falconNonTrivPair_coll
    addStep A 1 (fun _ => le_rfl) (fun _ => norm_ket _) (fun p => p.1) outZ
  have hsis0 :
      (Game.advantage
        (falconSaltedMrSisGame falconNonTrivParams 1 preLaw falconNonTrivPair addStep A
          (fun _ => norm_ket _) (fun p => p.1) outZ)
        (PMF.pure false) : ℝ) = 0 := by
    have hprob0 (y : Fin 1 → Polynomial falconNonTrivParams)
        (H : Fin 64 × Bool → Polynomial falconNonTrivParams) (u : Fin 4 → ZMod 7 × Bool) :
        falconMrSisProbAt falconNonTrivParams 1 addStep (A y) (fun p => p.1) outZ H
          (falconNonTrivPair u) = 0 := by
      classical
      unfold falconMrSisProbAt
      refine Finset.sum_eq_zero fun x₀ _ => ?_
      have hacc_empty : ∀ Θ, mrAcc (fun p => p.1) outZ
          (fun _ c' z => decide (SIS.IsEll2Solution (falconVerificationMatrix falconNonTrivParams 1)
            (2 * Real.sqrt falconNonTrivParams.squaredNormBound)
            (falconPairVec falconNonTrivParams
              (reconstructFirst falconNonTrivParams 1 c' z -
                reconstructFirst falconNonTrivParams 1 c' (falconNonTrivPair u).2)
              (z - (falconNonTrivPair u).2))))
          x₀ Θ = ∅ := by
        intro Θ
        ext p
        simp [mrAcc, outZ, falconNonTriv_not_isEll2_of_const100]
      simp [mrSimProb, hacc_empty, measureProb]
    rw [Game.coe_advantage, Game.coe_succProbability (PMF.pure false), PMF.pure_apply]
    simp only [Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, sub_zero,
      Game.coe_succProbability, falconSaltedMrSisGame, falconMrSisGame,
      Cslib.Probability.PMF.bind_apply_toReal, Cslib.Probability.PMF.coin_apply_toReal,
      hprob0, mul_zero, Finset.sum_const_zero, abs_zero]
  have hsqrt64 : Real.sqrt (64 : ℝ) = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrhs : rhs = 13 / 16 := by
    simp only [rhs, hsis0, Fintype.card_fin, Nat.cast_ofNat, hsqrt64]
    norm_num
  exact ⟨by decide, by simpa [rhs] using hle, hrhs, by linarith⟩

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
          (Experiment.advantage
              ((mcEliecePKE repetitionCode3 (by decide)).toPKE.cpaExperiment
                (fun _ _ _ => true) B_cpa false)
              ((mcEliecePKE repetitionCode3 (by decide)).toPKE.cpaExperiment
                (fun _ _ _ => true) B_cpa true) : ℝ) +
            4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ (1 : ℕ)) + (2 ^ 8 : ℝ)⁻¹)) :=
  mcEliece_foQrom_advantage_le_cpa repetitionCode3 (by decide) 8
    idUnitStep (zeroQueryFOAdv (FOQromQuery.hashG 0))

end McElieceTests

/-! ### 5. HQC FO-QROM Bridge Tests -/

section HQCTests

open Cslib.Crypto.HQC
open scoped Cslib.Crypto.HQC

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
          2 * ((Game.advantage (twoRealGame P hqcToyEncode B_cpa)
                 (twoUniformGame P hqcToyEncode B_cpa) : ℝ) +
               (Game.advantage (threeRealGame P hqcToyEncode B_cpa)
                 (threeUniformGame P hqcToyEncode B_cpa) : ℝ)) +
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
          2 * ((Game.advantage (twoRealGame P hqcToyEncode B_cpa)
                 (twoUniformGame P hqcToyEncode B_cpa) : ℝ) +
               (Game.advantage (threeRealGame P hqcToyEncode B_cpa)
                 (threeUniformGame P hqcToyEncode B_cpa) : ℝ)) +
          4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ P.k) + (2 ^ 8 : ℝ)⁻¹)) :=
  hqc_foQrom_advantage_le_zero_dfr hqcToyParams hqcToyEncode hqcToyDecode
    decoderCorrects_hqcToy rfl (by decide) 8 idUnitStep
    (zeroQueryFOAdv (FOQromQuery.hashG (fun _ => false)))

end HQCTests

end CslibFrontierTests.Crypto.PostQuantumQROMDepth
