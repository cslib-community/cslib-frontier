/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Quantum
import CslibFrontier.Crypto.Protocols.Quantum.OneTimePadConcrete
import CslibFrontier.Foundations.Quantum.POVM.Mixture
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.NormNum

/-!
# Concrete Tests for `Protocols.Quantum.OneTimePadConcrete`

Exercises `CslibFrontier.Crypto.Protocols.Quantum.OneTimePadConcrete` on concrete `1`-qubit
(`Fin 1`) and `2`-qubit (`Fin 2`) registers using the projective POVM class `WithinProjective` and
`AdmissibleProjective`:

* Concrete `qotpEncryptChannel` matrix entries for biased, uniform, and deterministic keys.
* Concrete `0`-advantage secrecy (`qotp_indistinguishableWithin`) contrasted with pre-QOTP
  advantage `1`, plus entangled Bell-pair secrecy (`qotpWith_indistinguishableWithin` on `|Φ⁺⟩` vs
  `|Ψ⁺⟩`) contrasted with unencrypted advantage `1`.
* Two-sided `1 / 4`-biased key bounds (`1 / 8 ≤ traceDistance ≤ 1 / 4`, advantage `= 1 / 4`,
  `≤ 1 / 2` vs `1 / 8` refutation) and asymptotic recovery under `AdmissibleProjective`.
* Concrete matrix/effect entries and `Game.IndistinguishableWithin.not_of_lt` separations for
  two-time key reuse (`qotpTwoTimeAvg`, `twoTimeReusePOVM`) and deterministic keys (`PMF.pure`,
  `fixedKeyBasisPOVM`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteQuantumOneTimePad

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.Quantum
open Cslib.Crypto.Protocols.Quantum.OneTimePad
open Cslib.Probability Cslib.Probability.PMF Cslib.Quantum Matrix
open scoped ComplexOrder ENNReal Kronecker MatrixOrder NNReal

private noncomputable def twoQubitKeyZero : (Fin 2 → Bool) × (Fin 2 → Bool) :=
  (fun _ => false, fun _ => false)

private noncomputable def biasedKeyPMF (ε : ℝ≥0) (hε : ε ≤ 1) :
    PMF ((Fin 2 → Bool) × (Fin 2 → Bool)) :=
  (coin ⟨ε, ε.coe_nonneg, hε⟩).bind fun b =>
    if b then PMF.pure twoQubitKeyZero else PMF.uniformOfFintype _

private theorem biasedKeyPMF_apply (ε : ℝ≥0) (hε : ε ≤ 1)
    (k : (Fin 2 → Bool) × (Fin 2 → Bool)) :
    biasedKeyPMF ε hε k =
      (ε : ℝ≥0∞) * (if k = twoQubitKeyZero then 1 else 0) +
        ((1 - ε : ℝ≥0) : ℝ≥0∞) * PMF.uniformOfFintype _ k := by
  rw [biasedKeyPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [coin_apply, ↓reduceIte, Bool.false_eq_true, PMF.pure_apply, ENNReal.ofReal_coe_nnreal]
  rw [show (1 - (ε : ℝ)) = ((1 - ε : ℝ≥0) : ℝ) by rw [NNReal.coe_sub hε, NNReal.coe_one],
    ENNReal.ofReal_coe_nnreal]
  by_cases hk : k = twoQubitKeyZero <;> simp [hk]

private theorem closeTo_biasedKeyPMF (ε : ℝ≥0) (hε : ε ≤ 1) :
    CloseTo (biasedKeyPMF ε hε)
      (PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → Bool))) (ε : ℝ≥0∞) :=
  CloseTo.of_one_sub_mul_le fun k => by
    rw [biasedKeyPMF_apply, ← ENNReal.coe_one, ← ENNReal.coe_sub]
    exact le_add_self

private theorem biasedKeyPMF_toReal (ε : ℝ≥0) (hε : ε ≤ 1)
    (k : (Fin 2 → Bool) × (Fin 2 → Bool)) :
    (biasedKeyPMF ε hε k).toReal =
      (if k = twoQubitKeyZero then (ε : ℝ) else 0) + (1 - (ε : ℝ)) / 16 := by
  have hcard : Fintype.card ((Fin 2 → Bool) × (Fin 2 → Bool)) = 16 := by decide
  rw [biasedKeyPMF_apply, PMF.uniformOfFintype_apply, hcard,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (by split_ifs <;> simp))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, NNReal.coe_sub hε, NNReal.coe_one]
  by_cases hk : k = twoQubitKeyZero <;> simp [hk, div_eq_mul_inv]

private lemma quarterBias_le : (1 / 4 : ℝ≥0) ≤ 1 := by
  rw [div_le_iff₀ (by positivity)]
  norm_num

private noncomputable def expBias (n : ℕ) : ℝ≥0 := (1 / 2 : ℝ≥0) ^ n

private lemma expBias_le (n : ℕ) : expBias n ≤ 1 := by
  refine pow_le_one₀ (by positivity) ?_
  rw [div_le_iff₀ (by positivity)]
  norm_num

private noncomputable def ket2Zero : OneTimePad.Op (Fin 2) :=
  pureState (ket (0 : Fin 2 → Bool))

private theorem isDM_ket2Zero : IsDensityMatrix ket2Zero :=
  isDensityMatrix_pureState (norm_ket (0 : Fin 2 → Bool))

private noncomputable def ket2Bit0 : OneTimePad.Op (Fin 2) :=
  pureState (ket (Pi.single (0 : Fin 2) true : Fin 2 → Bool))

private theorem isDM_ket2Bit0 : IsDensityMatrix ket2Bit0 :=
  isDensityMatrix_pureState (norm_ket (Pi.single (0 : Fin 2) true : Fin 2 → Bool))

private noncomputable def entangledPhiPlus :
    Matrix ((Fin 1 → Bool) × (Fin 1 → Bool)) ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ :=
  pureState (maxEntangled (Fin 1 → Bool))

private noncomputable def entangledPsiPlus :
    Matrix ((Fin 1 → Bool) × (Fin 1 → Bool)) ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ :=
  encryptWith (fun _ => true, fun _ => false) entangledPhiPlus

private theorem isDM_entangledPhiPlus : IsDensityMatrix entangledPhiPlus :=
  isDensityMatrix_pureState norm_maxEntangled

private theorem isDM_entangledPsiPlus : IsDensityMatrix entangledPsiPlus :=
  isDensityMatrix_encryptWith isDM_entangledPhiPlus _

private theorem partialTraceLeft_entangled :
    partialTraceLeft entangledPhiPlus = partialTraceLeft entangledPsiPlus := by
  rw [entangledPsiPlus, encryptWith_def,
    partialTraceLeft_conj_unitary (pauliString_mem_unitaryGroup _ _)]

private theorem entangledPsiPlus_diag {z : (Fin 1 → Bool) × (Fin 1 → Bool)}
    (hz : z.1 0 = z.2 0) : entangledPsiPlus z z = 0 := by
  rw [entangledPsiPlus, encryptWith_def]
  simp only [Matrix.mul_apply, conjTranspose_kronecker, conjTranspose_one, kroneckerMap_apply,
    conjTranspose_pauliString_apply, pauliString_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have hne : z.1 + (fun _ => true) ≠ z.2 := fun h => by
    have := congrFun h 0
    simp [hz] at this
  rw [entangledPhiPlus, pureState_apply, maxEntangled_apply, ite_eq_right hne]
  simp

private def WithinProjective (ι : ℕ → Type*) [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] :
    ℕ → Unit → (∀ n, POVM Bool (ι n)) → Prop :=
  fun _ _ M => ∀ n, (M n).toMeasurement.IsProjective

private def AdmissibleProjective (ι : ℕ → Type*) [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] :
    (∀ n, POVM Bool (ι n)) → Prop :=
  fun M => ∀ n, (M n).toMeasurement.IsProjective

private theorem densityProb_eq_sum_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) (p : ι → Bool)
    (heff : M.effect true = ∑ z : ι with p z = true, Matrix.single z z 1)
    (ρ : Matrix ι ι ℂ) :
    M.densityProb ρ true = ∑ z : ι with p z = true, (ρ z z).re := by
  simp only [POVM.densityProb, heff, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  simp only [Matrix.trace, Matrix.diag]
  refine (Finset.sum_eq_single z (fun i _ hi => ?_) (by simp)).trans ?_
  · simp [Matrix.mul_apply, hi.symm]
  · simp [Matrix.mul_apply, Matrix.single_apply]

private theorem densityProb_fixedKey0_biased (x : Fin 2 → Bool) :
    (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).densityProb
      (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) (pureState (ket x))) true =
      if x 0 = false then 5 / 8 else 3 / 8 := by
  rw [qotpEncryptChannel_def, POVM.densityProb_sum]
  have hterm : ∀ k : (Fin 2 → Bool) × (Fin 2 → Bool),
      (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).densityProb
        ((biasedKeyPMF (1 / 4) quarterBias_le k).toReal • encrypt k (pureState (ket x))) true =
        (biasedKeyPMF (1 / 4) quarterBias_le k).toReal *
          if (x + k.1) 0 = false then 1 else 0 := fun ⟨a, b⟩ => by
    rw [POVM.densityProb_smul, densityProb_eq_sum_filter _ _ (fixedKeyBasisPOVM_effect _ _ true)]
    congr 1
    have h0 : twoQubitKeyZero.1 0 = false := rfl
    simp_rw [Finset.sum_filter, decide_eq_true_eq, h0, encrypt_pureState_ket, pureState_apply,
      ket_apply]
    have hsingle : ∀ z : Fin 2 → Bool,
        (if z 0 = false then ((if z = x + a then (1 : ℂ) else 0) *
          star (if z = x + a then (1 : ℂ) else 0)).re else 0) =
          if z = x + a then (if (x + a) 0 = false then 1 else 0) else 0 := fun z => by
      by_cases hz : z = x + a
      · subst hz; simp
      · simp [hz]
    simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hterm, biasedKeyPMF_toReal]
  have hsum_unif : (∑ k : (Fin 2 → Bool) × (Fin 2 → Bool),
      if (x + k.1) 0 = false then (1 : ℝ) else 0) = 8 := by
    have hcard : (Finset.univ.filter fun k : (Fin 2 → Bool) × (Fin 2 → Bool) =>
        (x + k.1) 0 = false).card = 8 := by
      cases hx : x 0 <;> simp only [Fin.isValue, Pi.add_apply, hx] <;> decide
    simpa [Finset.sum_filter] using congrArg (Nat.cast (R := ℝ)) hcard
  have hcalc : (∑ k : (Fin 2 → Bool) × (Fin 2 → Bool),
      ((if k = twoQubitKeyZero then ((1 / 4 : ℝ≥0) : ℝ) else 0) +
        (1 - ((1 / 4 : ℝ≥0) : ℝ)) / 16) *
        (if (x + k.1) 0 = false then 1 else 0)) =
      (if x 0 = false then 1 / 4 else 0) + ((1 - 1 / 4) / 16) *
        ∑ k : (Fin 2 → Bool) × (Fin 2 → Bool), (if (x + k.1) 0 = false then 1 else 0) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    have h0 : twoQubitKeyZero.1 = (0 : Fin 2 → Bool) := rfl
    rw [Finset.sum_eq_single twoQubitKeyZero (fun k _ hk => by simp [hk]) (by simp)]
    simp [h0]
  rw [hcalc, hsum_unif]
  cases hx : x 0 <;> norm_num

/-! ### 1. Channel concrete matrix entries (`Fin 2`) -/

example :
    (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero) 0 0 = (7 / 16 : ℂ) ∧
    (qotpEncryptChannel (PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → Bool))) ket2Zero)
      0 0 = (1 / 4 : ℂ) ∧
    (qotpEncryptChannel (PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → Bool))) ket2Zero)
      0 (Pi.single 0 true) = 0 ∧
    (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Bit0)
      (Pi.single 0 true) (Pi.single 0 true) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [qotpEncryptChannel_def, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    have hterm : ∀ k : (Fin 2 → Bool) × (Fin 2 → Bool),
        ((biasedKeyPMF (1 / 4) quarterBias_le k).toReal : ℂ) * encrypt k ket2Zero 0 0 =
          ((biasedKeyPMF (1 / 4) quarterBias_le k).toReal : ℂ) *
            if k.1 = 0 then 1 else 0 := fun ⟨a, b⟩ => by
      congr 1
      rw [ket2Zero, encrypt_pureState_ket, pureState_apply, ket_apply, zero_add]
      by_cases ha : a = 0 <;> simp [ha, eq_comm]
    simp_rw [hterm, biasedKeyPMF_toReal]
    have hcard : (Finset.univ.filter fun k : (Fin 2 → Bool) × (Fin 2 → Bool) =>
        k.1 = (0 : Fin 2 → Bool)).card = 4 := by decide
    have hsum : (∑ k : (Fin 2 → Bool) × (Fin 2 → Bool),
        if k.1 = (0 : Fin 2 → Bool) then (1 : ℂ) else 0) = 4 := by
      simpa [Finset.sum_filter] using congrArg (Nat.cast (R := ℂ)) hcard
    have hcalc : (∑ k : (Fin 2 → Bool) × (Fin 2 → Bool),
        (((if k = twoQubitKeyZero then ((1 / 4 : ℝ≥0) : ℝ) else 0) +
          (1 - ((1 / 4 : ℝ≥0) : ℝ)) / 16 : ℝ) : ℂ) * if k.1 = 0 then 1 else 0) =
        (1 / 4 : ℂ) + (((1 - ((1 / 4 : ℝ≥0) : ℝ)) / 16 : ℝ) : ℂ) *
          ∑ k : (Fin 2 → Bool) × (Fin 2 → Bool),
            (if k.1 = (0 : Fin 2 → Bool) then (1 : ℂ) else 0) := by
      simp_rw [Complex.ofReal_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single twoQubitKeyZero (fun k _ hk => by simp [hk]) (by simp)]
      have h0 : twoQubitKeyZero.1 = 0 := rfl
      simp [h0]
    rw [hcalc, hsum]
    norm_num
  · rw [qotpEncryptChannel_uniformOfFintype_eq, averageCiphertext_eq isDM_ket2Zero]
    simp
    norm_num
  · rw [qotpEncryptChannel_uniformOfFintype_eq, averageCiphertext_eq isDM_ket2Zero]
    have hne : (0 : Fin 2 → Bool) ≠ Pi.single 0 true := fun h => by
      have := congrFun h 0
      simp at this
    simp [hne]
  · rw [qotpEncryptChannel_pure, ket2Bit0, encrypt_pureState_ket, pureState_apply, ket_apply,
      show twoQubitKeyZero.1 = 0 from rfl, add_zero]
    simp

/-! ### 2. Concrete secrecy, entangled Bell pair secrecy, and biased-key bounds -/

example :
    Game.IndistinguishableWithin
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity
          (qotpEncryptChannel (PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → Bool))) ket2Zero)
          (isDensityMatrix_qotpEncryptChannel _ isDM_ket2Zero))
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity
          (qotpEncryptChannel (PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → Bool))) ket2Bit0)
          (isDensityMatrix_qotpEncryptChannel _ isDM_ket2Bit0))
      (WithinProjective fun _ => Fin 2 → Bool) (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity ket2Zero isDM_ket2Zero)
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity ket2Bit0 isDM_ket2Bit0)
      (WithinProjective fun _ => Fin 2 → Bool) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, ?_⟩
  · simpa only [qotpEncryptChannel_uniformOfFintype_eq] using
      qotp_indistinguishableWithin (fun _ => ket2Zero) (fun _ => ket2Bit0)
        (fun _ => isDM_ket2Zero) (fun _ => isDM_ket2Bit0) (WithinProjective fun _ => Fin 2 → Bool)
  · refine Game.IndistinguishableWithin.not_of_lt 0 ()
      (fun _ => fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2))
      (fun _ => isProjective_fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)) ?_
    rw [← NNReal.coe_lt_coe, Game.coe_advantage_measureDensity_eq]
    have h0 : (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).densityProb ket2Zero true = 1 := by
      rw [densityProb_eq_sum_filter _ _ (fixedKeyBasisPOVM_effect _ _ true), ket2Zero,
        Finset.sum_filter]
      have hsingle : ∀ z : Fin 2 → Bool,
          (if decide (z 0 = twoQubitKeyZero.1 0) = true then (pureState (ket 0) z z).re
          else 0) = if z = 0 then (1 : ℝ) else 0 := fun z => by
        by_cases hz : z = 0
        · subst hz
          simp [pureState_apply, ket_apply, twoQubitKeyZero, show (0 : Bool) = false from rfl]
        · simp [hz, pureState_apply, ket_apply]
      simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h1 : (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).densityProb ket2Bit0 true = 0 := by
      rw [densityProb_eq_sum_filter _ _ (fixedKeyBasisPOVM_effect _ _ true), ket2Bit0,
        Finset.sum_filter]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z = Pi.single 0 true
      · subst hz; simp [twoQubitKeyZero]
      · simp [hz, pureState_apply, ket_apply]
    rw [h0, h1]
    norm_num

example :
    entangledPhiPlus (0, 0) (fun _ => true, fun _ => true) = (1 / 2 : ℂ) ∧
    entangledPsiPlus (0, 0) (0, 0) = 0 ∧
    Game.IndistinguishableWithin
      (fun (M : ℕ → POVM Bool ((Fin 1 → Bool) × (Fin 1 → Bool))) n =>
        (M n).measureDensity (averageCiphertextWith entangledPhiPlus)
          (isDensityMatrix_averageCiphertextWith isDM_entangledPhiPlus))
      (fun (M : ℕ → POVM Bool ((Fin 1 → Bool) × (Fin 1 → Bool))) n =>
        (M n).measureDensity (averageCiphertextWith entangledPsiPlus)
          (isDensityMatrix_averageCiphertextWith isDM_entangledPsiPlus))
      (WithinProjective fun _ => (Fin 1 → Bool) × (Fin 1 → Bool)) (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
      (fun (M : ℕ → POVM Bool ((Fin 1 → Bool) × (Fin 1 → Bool))) n =>
        (M n).measureDensity entangledPhiPlus isDM_entangledPhiPlus)
      (fun (M : ℕ → POVM Bool ((Fin 1 → Bool) × (Fin 1 → Bool))) n =>
        (M n).measureDensity entangledPsiPlus isDM_entangledPsiPlus)
      (WithinProjective fun _ => (Fin 1 → Bool) × (Fin 1 → Bool)) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hcard : Fintype.card (Fin 1 → Bool) = 2 := by decide
  have hphi : entangledPhiPlus (0, 0) (fun _ => true, fun _ => true) = (1 / 2 : ℂ) := by
    rw [entangledPhiPlus, pureState_apply, maxEntangled_apply_self, maxEntangled_apply_self, hcard]
    simp [Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul]
  have hprobPhi : (twoTimeReusePOVM (0 : Fin 1)).densityProb entangledPhiPlus true = 1 := by
    rw [densityProb_eq_sum_filter _ _ (twoTimeReusePOVM_effect _ true), Finset.sum_filter]
    have hentry : ∀ z : (Fin 1 → Bool) × (Fin 1 → Bool),
        (if decide (z.1 0 = z.2 0) = true then (entangledPhiPlus z z).re else 0) =
          if z.1 = z.2 then (1 / 2 : ℝ) else 0 := fun ⟨z₁, z₂⟩ => by
      rw [entangledPhiPlus, pureState_apply, maxEntangled_apply, hcard]
      by_cases hz : z₁ = z₂
      · subst hz
        simp only [ite_true, decide_true, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Complex.ofReal_re, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      · have hne : z₁ 0 ≠ z₂ 0 := fun h => hz (funext fun i => Fin.eq_zero i ▸ h)
        simp [hz, hne]
    simp_rw [hentry, Finset.sum_ite]
    have hcount : (Finset.univ.filter fun z : (Fin 1 → Bool) × (Fin 1 → Bool) =>
        z.1 = z.2).card = 2 := by decide
    simp [hcount]
  have hprobPsi : (twoTimeReusePOVM (0 : Fin 1)).densityProb entangledPsiPlus true = 0 := by
    rw [densityProb_eq_sum_filter _ _ (twoTimeReusePOVM_effect _ true), Finset.sum_filter]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : z.1 0 = z.2 0 <;> simp [hz, entangledPsiPlus_diag]
  refine ⟨hphi, entangledPsiPlus_diag rfl,
    qotpWith_indistinguishableWithin (fun _ => entangledPhiPlus) (fun _ => entangledPsiPlus)
      (fun _ => isDM_entangledPhiPlus) (fun _ => isDM_entangledPsiPlus)
      (fun _ => partialTraceLeft_entangled)
      (WithinProjective fun _ => (Fin 1 → Bool) × (Fin 1 → Bool)),
    Game.IndistinguishableWithin.not_of_lt 0 ()
      (fun _ => twoTimeReusePOVM (0 : Fin 1))
      (fun _ => isProjective_twoTimeReusePOVM (0 : Fin 1)) ?_⟩
  rw [← NNReal.coe_lt_coe, Game.coe_advantage_measureDensity_eq, hprobPhi, hprobPsi]
  norm_num

example :
    (1 / 8 : ℝ) ≤
        traceDistance (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero)
          (averageCiphertext ket2Zero) ∧
      traceDistance (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero)
        (averageCiphertext ket2Zero) ≤ (1 / 4 : ℝ) := by
  have hup : traceDistance (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero)
      (averageCiphertext ket2Zero) ≤ (1 / 4 : ℝ) := by
    simpa using traceDistance_qotpEncryptChannel_le_of_closeTo
      (closeTo_biasedKeyPMF (1 / 4) quarterBias_le) isDM_ket2Zero
  have hle := Game.advantage_measureDensity_le_traceDistance
    (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2))
    (isDensityMatrix_qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) isDM_ket2Zero)
    (isDensityMatrix_averageCiphertext isDM_ket2Zero)
  have hprobB : (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).densityProb
      (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero) true = 5 / 8 := by
    have h := densityProb_fixedKey0_biased 0
    rw [show ((0 : Fin 2 → Bool) 0) = false from rfl] at h
    exact h
  have hprobU : (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).densityProb
      (averageCiphertext ket2Zero) true = 1 / 2 := by
    rw [averageCiphertext_eq isDM_ket2Zero,
      densityProb_eq_sum_filter _ _ (fixedKeyBasisPOVM_effect _ _ true)]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      show Fintype.card (Fin 2) = 2 from Fintype.card_fin 2]
    have hcard : (Finset.univ.filter fun z : Fin 2 → Bool =>
        decide (z 0 = twoQubitKeyZero.1 0) = true).card = 2 := by decide
    simp only [Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  rw [Game.coe_advantage_measureDensity_eq, hprobB, hprobU] at hle
  norm_num at hle
  exact ⟨hle, hup⟩

example :
    Game.IndistinguishableWithin
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity
          (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero)
          (isDensityMatrix_qotpEncryptChannel _ isDM_ket2Zero))
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity
          (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Bit0)
          (isDensityMatrix_qotpEncryptChannel _ isDM_ket2Bit0))
      (WithinProjective fun _ => Fin 2 → Bool) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    (Game.advantage
      ((fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).measureDensity
        (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero)
        (isDensityMatrix_qotpEncryptChannel _ isDM_ket2Zero))
      ((fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).measureDensity
        (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Bit0)
        (isDensityMatrix_qotpEncryptChannel _ isDM_ket2Bit0)) : ℝ) = 1 / 4 ∧
    ¬ Game.IndistinguishableWithin
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity
          (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero)
          (isDensityMatrix_qotpEncryptChannel _ isDM_ket2Zero))
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity
          (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Bit0)
          (isDensityMatrix_qotpEncryptChannel _ isDM_ket2Bit0))
      (WithinProjective fun _ => Fin 2 → Bool) (fun _ _ => (1 / 8 : ℝ≥0)) := by
  have hup : Game.IndistinguishableWithin
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity
          (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero)
          (isDensityMatrix_qotpEncryptChannel _ isDM_ket2Zero))
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity
          (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Bit0)
          (isDensityMatrix_qotpEncryptChannel _ isDM_ket2Bit0))
      (WithinProjective fun _ => Fin 2 → Bool) (fun _ _ => (1 / 2 : ℝ≥0)) := by
    have h := qotpEncryptChannel_indistinguishableWithin_of_closeTo (ι := fun _ => Fin 2)
      (fun _ => biasedKeyPMF (1 / 4) quarterBias_le) (fun _ => (1 / 4 : ℝ≥0))
      (fun _ => closeTo_biasedKeyPMF (1 / 4) quarterBias_le)
      (fun _ => ket2Zero) (fun _ => ket2Bit0) (fun _ => isDM_ket2Zero) (fun _ => isDM_ket2Bit0)
      (WithinProjective fun _ => Fin 2 → Bool)
    refine h.mono fun _ _ => ?_
    norm_num
  have hp0 : (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).densityProb
      (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero) true = 5 / 8 := by
    have h := densityProb_fixedKey0_biased 0
    rw [show ((0 : Fin 2 → Bool) 0) = false from rfl] at h
    exact h
  have hp1 : (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).densityProb
      (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Bit0) true = 3 / 8 := by
    simpa [ket2Bit0] using densityProb_fixedKey0_biased (Pi.single 0 true)
  have hadv : (Game.advantage
      ((fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).measureDensity
        (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero)
        (isDensityMatrix_qotpEncryptChannel _ isDM_ket2Zero))
      ((fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).measureDensity
        (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Bit0)
        (isDensityMatrix_qotpEncryptChannel _ isDM_ket2Bit0)) : ℝ) = 1 / 4 := by
    rw [Game.coe_advantage_measureDensity_eq, hp0, hp1]
    norm_num
  refine ⟨hup, hadv, Game.IndistinguishableWithin.not_of_lt 0 ()
    (fun _ => fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2))
    (fun _ => isProjective_fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)) ?_⟩
  rw [← NNReal.coe_lt_coe, hadv]
  norm_num

example :
    Game.Indistinguishable
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity
          (qotpEncryptChannel (biasedKeyPMF (expBias n) (expBias_le n)) ket2Zero)
          (isDensityMatrix_qotpEncryptChannel _ isDM_ket2Zero))
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity
          (qotpEncryptChannel (biasedKeyPMF (expBias n) (expBias_le n)) ket2Bit0)
          (isDensityMatrix_qotpEncryptChannel _ isDM_ket2Bit0))
      (AdmissibleProjective fun _ => Fin 2 → Bool) := by
  refine qotpEncryptChannel_indistinguishable_of_negligible (ι := fun _ => Fin 2)
    (fun n => biasedKeyPMF (expBias n) (expBias_le n)) expBias
    (fun n => closeTo_biasedKeyPMF (expBias n) (expBias_le n)) ?_
    (fun _ => ket2Zero) (fun _ => ket2Bit0) (fun _ => isDM_ket2Zero) (fun _ => isDM_ket2Bit0)
    (AdmissibleProjective fun _ => Fin 2 → Bool)
  have hle : ∀ n, expBias n ≤ 1 / 2 ^ n := fun n => by
    change (1 / 2 : ℝ≥0) ^ n ≤ 1 / 2 ^ n
    rw [one_div, inv_pow, one_div]
  negligible using hle

/-! ### 3. Concrete two-time key reuse and deterministic-key separations (`= 1`) -/

example :
    qotpTwoTimeAvg ket2Zero ket2Zero (0, 0) (0, 0) = (1 / 4 : ℂ) ∧
    qotpTwoTimeAvg ket2Zero ket2Bit0 (0, 0) (0, 0) = 0 ∧
    (twoTimeReusePOVM (0 : Fin 2)).effect true (0, 0) (0, 0) = 1 ∧
    ¬ Game.IndistinguishableWithin
      (fun (M : ℕ → POVM Bool ((Fin 2 → Bool) × (Fin 2 → Bool))) n =>
        (M n).measureDensity (qotpTwoTimeAvg ket2Zero ket2Zero)
          (isDensityMatrix_qotpTwoTimeAvg isDM_ket2Zero isDM_ket2Zero))
      (fun (M : ℕ → POVM Bool ((Fin 2 → Bool) × (Fin 2 → Bool))) n =>
        (M n).measureDensity (qotpTwoTimeAvg ket2Zero ket2Bit0)
          (isDensityMatrix_qotpTwoTimeAvg isDM_ket2Zero isDM_ket2Bit0))
      (WithinProjective fun _ => (Fin 2 → Bool) × (Fin 2 → Bool)) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [qotpTwoTimeAvg_def, Matrix.sum_apply]
    have hcard : Fintype.card ((Fin 2 → Bool) × (Fin 2 → Bool)) = 16 := by decide
    have hterm : ∀ k : (Fin 2 → Bool) × (Fin 2 → Bool),
        (((PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → Bool)) k).toReal : ℝ) •
          (encrypt k ket2Zero ⊗ₖ encrypt k ket2Zero)) (0, 0) (0, 0) =
          if k.1 = (0 : Fin 2 → Bool) then (1 / 16 : ℂ) else 0 := fun ⟨a, b⟩ => by
      simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul,
        PMF.uniformOfFintype_apply, hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Complex.ofReal_inv, Complex.ofReal_natCast, ket2Zero, encrypt_pureState_ket,
        pureState_apply, ket_apply, zero_add]
      by_cases ha : a = 0 <;> simp [ha, eq_comm]
    have hcount : (Finset.univ.filter fun k : (Fin 2 → Bool) × (Fin 2 → Bool) =>
        k.1 = (0 : Fin 2 → Bool)).card = 4 := by decide
    simp only [hterm, ← Finset.sum_filter, Finset.sum_const, hcount, nsmul_eq_mul]
    norm_num
  · simp only [qotpTwoTimeAvg_def, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ _ => ?_
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul]
    refine mul_eq_zero_of_right _ ?_
    rw [ket2Zero, ket2Bit0, encrypt_pureState_ket, encrypt_pureState_ket,
      pureState_apply, pureState_apply, ket_apply, ket_apply, zero_add]
    by_cases ha : a = 0
    · subst ha
      have hne : (0 : Fin 2 → Bool) ≠ Pi.single 0 true := fun h => by
        have := congrFun h 0
        simp at this
      simp [hne]
    · simp [ha, eq_comm]
  · rw [twoTimeReusePOVM_effect]
    simp [Matrix.sum_apply, Matrix.single_apply]
  · refine Game.IndistinguishableWithin.not_of_lt 0 ()
      (fun _ => twoTimeReusePOVM (0 : Fin 2))
      (fun _ => isProjective_twoTimeReusePOVM (0 : Fin 2)) ?_
    rw [← NNReal.coe_lt_coe]
    exact lt_of_lt_of_eq (by norm_num) (advantage_qotpTwoTimeAvg_twoTimeReusePOVM (0 : Fin 2)).symm

example :
    (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).effect true 0 0 = 1 ∧
    (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).effect true
      (Pi.single 0 true) (Pi.single 0 true) = 0 ∧
    ¬ Game.IndistinguishableWithin
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Zero)
          (isDensityMatrix_qotpEncryptChannel (PMF.pure twoQubitKeyZero) isDM_ket2Zero))
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Bit0)
          (isDensityMatrix_qotpEncryptChannel (PMF.pure twoQubitKeyZero) isDM_ket2Bit0))
      (WithinProjective fun _ => Fin 2 → Bool) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fixedKeyBasisPOVM_effect]
    simp [Matrix.sum_apply, Matrix.single_apply, twoQubitKeyZero, show (0 : Bool) = false from rfl]
  · rw [fixedKeyBasisPOVM_effect]
    simp [Matrix.sum_apply, Matrix.single_apply, twoQubitKeyZero]
  · refine Game.IndistinguishableWithin.not_of_lt 0 ()
      (fun _ => fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2))
      (fun _ => isProjective_fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)) ?_
    rw [← NNReal.coe_lt_coe]
    exact lt_of_lt_of_eq (by norm_num)
      (advantage_qotpEncryptChannel_pure_fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).symm

end CslibFrontierTests.Crypto.ConcreteQuantumOneTimePad
