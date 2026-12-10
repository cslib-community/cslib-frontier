/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Quantum.Concrete
import CslibFrontier.Crypto.Protocols.Quantum.OneTimePadConcrete
import CslibFrontier.Foundations.Quantum.POVM.Mixture
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.NormNum

/-!
# Concrete Tests for `Protocols.Quantum.OneTimePadConcrete`

Exercises all public definitions and theorems of
`CslibFrontier.Crypto.Protocols.Quantum.OneTimePadConcrete` on concrete `1`-qubit (`Fin 1`) and
`2`-qubit (`Fin 2`) registers using non-vacuous projective / non-constant POVM predicates:

* Non-vacuity of `WithinProjective`, `AdmissibleProjective`, and `WithinNonConstPOVM` (admitting
  `twoTimeReusePOVM`, `fixedKeyBasisPOVM`, and `hadamardBitPOVM` while rejecting `noisyHalfPOVM`
  and `POVM.const true`).
* Concrete `qotpEncryptChannel` matrix entries for biased, uniform, and deterministic keys.
* Concrete `0`-advantage secrecy (`qotp_indistinguishableWithin`) and entangled Bell-pair secrecy
  (`qotpWith_indistinguishableWithin` on `|Φ⁺⟩` vs `|Ψ⁺⟩`, contrasted with pre-QOTP advantage `1`).
* Two-sided biased-key bounds (`1 / 8 ≤ traceDistance ≤ 1 / 4`, advantage `= 1 / 4`, `≤ 1 / 2` vs
  `1 / 8` refutation) and asymptotic recovery under `AdmissibleProjective`.
* Exact `= 1` separations against `X`-only QOTP (`pauliXOnlyAvg`), two-time key reuse
  (`qotpTwoTimeAvg`, `twoTimeReusePOVM`), and deterministic keys (`PMF.pure`, `fixedKeyBasisPOVM`)
  via `Game.IndistinguishableWithin.not_of_lt`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteQuantumOneTimePad

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.Quantum
open Cslib.Crypto.Protocols.Quantum.OneTimePad
open Cslib.Probability Cslib.Probability.PMF Cslib.Quantum Matrix
open scoped ComplexOrder ENNReal Kronecker MatrixOrder NNReal

private noncomputable def twoQubitKeyZero : (Fin 2 → Bool) × (Fin 2 → Bool) :=
  (fun _ => false, fun _ => false)

private noncomputable def biasedKeyFun (ε : ℝ≥0)
    (k : (Fin 2 → Bool) × (Fin 2 → Bool)) : ℝ≥0∞ :=
  (ε : ℝ≥0∞) * (if k = twoQubitKeyZero then 1 else 0) +
    ((1 - ε : ℝ≥0) : ℝ≥0∞) * PMF.uniformOfFintype _ k

private lemma hasSum_biasedKeyFun (ε : ℝ≥0) (hε : ε ≤ 1) :
    HasSum (biasedKeyFun ε) 1 := by
  suffices h : ∑ k : (Fin 2 → Bool) × (Fin 2 → Bool), biasedKeyFun ε k = 1 from
    h ▸ hasSum_fintype _
  have h1 : (∑ k : (Fin 2 → Bool) × (Fin 2 → Bool),
      (ε : ℝ≥0∞) * (if k = twoQubitKeyZero then 1 else 0)) = (ε : ℝ≥0∞) := by
    rw [← Finset.mul_sum]
    simp
  have h2 : ∑ k : (Fin 2 → Bool) × (Fin 2 → Bool),
      PMF.uniformOfFintype _ k = 1 := by
    have hsum := (PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → Bool))).tsum_coe
    rwa [tsum_fintype] at hsum
  calc ∑ k : (Fin 2 → Bool) × (Fin 2 → Bool), biasedKeyFun ε k
      = (∑ k : (Fin 2 → Bool) × (Fin 2 → Bool),
          (ε : ℝ≥0∞) * (if k = twoQubitKeyZero then 1 else 0)) +
          ((1 - ε : ℝ≥0) : ℝ≥0∞) *
            ∑ k : (Fin 2 → Bool) × (Fin 2 → Bool), PMF.uniformOfFintype _ k := by
        simp only [biasedKeyFun, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (ε : ℝ≥0∞) + ((1 - ε : ℝ≥0) : ℝ≥0∞) := by rw [h1, h2, mul_one]
    _ = ((ε + (1 - ε) : ℝ≥0) : ℝ≥0∞) := by norm_cast
    _ = 1 := by rw [add_tsub_cancel_of_le hε]; rfl

private noncomputable def biasedKeyPMF (ε : ℝ≥0) (hε : ε ≤ 1) :
    PMF ((Fin 2 → Bool) × (Fin 2 → Bool)) :=
  ⟨biasedKeyFun ε, hasSum_biasedKeyFun ε hε⟩

private theorem closeTo_biasedKeyPMF (ε : ℝ≥0) (hε : ε ≤ 1) :
    CloseTo (biasedKeyPMF ε hε)
      (PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → Bool))) (ε : ℝ≥0∞) :=
  CloseTo.of_one_sub_mul_le fun k => by
    change (1 - (ε : ℝ≥0∞)) * PMF.uniformOfFintype _ k ≤ biasedKeyFun ε k
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub]
    exact le_add_self

private theorem biasedKeyPMF_toReal (ε : ℝ≥0) (hε : ε ≤ 1)
    (k : (Fin 2 → Bool) × (Fin 2 → Bool)) :
    (biasedKeyPMF ε hε k).toReal =
      (if k = twoQubitKeyZero then (ε : ℝ) else 0) + (1 - (ε : ℝ)) / 16 := by
  change (biasedKeyFun ε k).toReal = _
  have hcard : Fintype.card ((Fin 2 → Bool) × (Fin 2 → Bool)) = 16 := by decide
  rw [biasedKeyFun, PMF.uniformOfFintype_apply, hcard]
  by_cases hk : k = twoQubitKeyZero
  · simp only [hk, ite_true, mul_one]
    rw [ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)),
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, NNReal.coe_sub hε, NNReal.coe_one]
    norm_num
    ring
  · simp only [hk, ite_false, mul_zero, zero_add]
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, NNReal.coe_sub hε, NNReal.coe_one]
    norm_num
    ring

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

private def WithinProjective (ι : ℕ → Type*) [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] :
    ℕ → Unit → (∀ n, POVM Bool (ι n)) → Prop :=
  fun _ _ M => ∀ n, (M n).toMeasurement.IsProjective

private def AdmissibleProjective (ι : ℕ → Type*) [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] :
    (∀ n, POVM Bool (ι n)) → Prop :=
  fun M => ∀ n, (M n).toMeasurement.IsProjective

private noncomputable def noisyHalfPOVM {γ : Type*} [Fintype γ] [DecidableEq γ] :
    POVM Bool γ where
  effect _ := (2⁻¹ : ℝ) • (1 : Matrix γ γ ℂ)
  posSemidef _ := (Matrix.PosSemidef.one : (1 : Matrix γ γ ℂ).PosSemidef).smul (by norm_num)
  sum_effect := by rw [Fintype.sum_bool, ← add_smul]; norm_num

private def WithinNonConstPOVM (ι : ℕ → Type*) [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] :
    ℕ → Unit → (∀ n, POVM Bool (ι n)) → Prop :=
  fun _ _ M => ∀ n, (M n).effect true ≠ 0 ∧ (M n).effect false ≠ 0

private theorem noisyHalf_not_projective {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ] :
    ¬ (noisyHalfPOVM : POVM Bool γ).toMeasurement.IsProjective := by
  intro h
  have hid := h false
  simp only [POVM.toMeasurement_effect, noisyHalfPOVM, smul_mul_smul_comm, mul_one] at hid
  let x : γ := Classical.arbitrary γ
  have hxx := congrArg (fun M : Matrix γ γ ℂ => M x x) hid
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one] at hxx
  norm_num at hxx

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
    rw [POVM.densityProb_smul]
    congr 1
    rw [POVM.densityProb, fixedKeyBasisPOVM_effect, Matrix.sum_mul, Matrix.trace_sum,
      Complex.re_sum]
    have hdiag : ∀ z : Fin 2 → Bool,
        (encrypt (a, b) (pureState (ket x)) z z).re = if z = x + a then 1 else 0 := fun z => by
      rw [encrypt_def, pauliString_mul_mul_conjTranspose_apply, pureState_apply, ket_apply]
      by_cases hz : z = x + a
      · subst hz
        simp only [ite_true, add_assoc, BitString.add_self, add_zero, star_one, mul_one]
        have hs : (signVal (b ⬝ᵥ x) : ℂ) * signVal (b ⬝ᵥ x) = 1 := by
          exact_mod_cast BitString.signVal_mul_self (b ⬝ᵥ x)
        rw [hs, Complex.one_re]
      · have hne : z + a ≠ x := fun h => hz (by rw [← h, add_assoc, BitString.add_self, add_zero])
        simp [hz, hne]
    have h0 : twoQubitKeyZero.1 0 = false := rfl
    simp_rw [Matrix.trace_single_mul, one_smul, hdiag, Finset.sum_filter, decide_eq_true_eq, h0]
    have hsingle : ∀ z : Fin 2 → Bool,
        (if z 0 = false then (if z = x + a then (1 : ℝ) else 0) else 0) =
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

/-! ### 1. Non-vacuity of POVM classes and channel concrete entries (`Fin 2`) -/

example :
    ¬ WithinProjective (fun _ => Fin 2 → Bool) 0 () (fun _ => noisyHalfPOVM) ∧
    ¬ AdmissibleProjective (fun _ => Fin 2 → Bool) (fun _ => noisyHalfPOVM) ∧
    WithinProjective (fun _ => (Fin 2 → Bool) × (Fin 2 → Bool)) 0 ()
      (fun _ => twoTimeReusePOVM (0 : Fin 2)) ∧
    WithinProjective (fun _ => Fin 2 → Bool) 0 ()
      (fun _ => fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)) :=
  ⟨fun h => noisyHalf_not_projective (h 0),
   fun h => noisyHalf_not_projective (h 0),
   fun _ => isProjective_twoTimeReusePOVM (0 : Fin 2),
   fun _ => isProjective_fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)⟩

example :
    (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero).trace = 1 ∧
    (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero) 0 0 = (7 / 16 : ℂ) ∧
    (qotpEncryptChannel (PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → Bool))) ket2Zero)
      0 0 = (1 / 4 : ℂ) ∧
    (qotpEncryptChannel (PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → Bool))) ket2Zero)
      0 (Pi.single 0 true) = 0 ∧
    (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Bit0)
      (Pi.single 0 true) (Pi.single 0 true) = 1 := by
  refine ⟨(isDensityMatrix_qotpEncryptChannel _ isDM_ket2Zero).trace_eq_one, ?_, ?_, ?_, ?_⟩
  · rw [qotpEncryptChannel_apply]
    have hterm : ∀ k : (Fin 2 → Bool) × (Fin 2 → Bool),
        ((biasedKeyPMF (1 / 4) quarterBias_le k).toReal : ℂ) * encrypt k ket2Zero 0 0 =
          ((biasedKeyPMF (1 / 4) quarterBias_le k).toReal : ℂ) *
            if k.1 = 0 then 1 else 0 := fun ⟨a, b⟩ => by
      congr 1
      rw [encrypt_def, pauliString_mul_mul_conjTranspose_apply, ket2Zero, pureState_apply,
        ket_apply]
      by_cases ha : a = 0
      · subst ha
        simp only [add_zero, ite_true, star_one, mul_one]
        exact_mod_cast BitString.signVal_mul_self (b ⬝ᵥ (0 : Fin 2 → Bool))
      · simp [ha]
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
  · rw [qotpEncryptChannel_pure, encrypt_def, pauliString_mul_mul_conjTranspose_apply,
      ket2Bit0, pureState_apply, ket_apply, twoQubitKeyZero,
      show (fun _ : Fin 2 => false) = (0 : Fin 2 → Bool) from rfl, add_zero]
    simp [dotProduct, signVal]

/-! ### 2. Concrete secrecy, entangled Bell pair secrecy, and biased-key bounds -/

example :
    Game.IndistinguishableWithin
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity (averageCiphertext ket2Zero)
          (isDensityMatrix_averageCiphertext isDM_ket2Zero))
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity (averageCiphertext ket2Bit0)
          (isDensityMatrix_averageCiphertext isDM_ket2Bit0))
      (WithinProjective fun _ => Fin 2 → Bool) (fun _ _ => 0) ∧
    (Game.advantage
      ((fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).measureDensity (averageCiphertext ket2Zero)
        (isDensityMatrix_averageCiphertext isDM_ket2Zero))
      ((fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).measureDensity (averageCiphertext ket2Bit0)
        (isDensityMatrix_averageCiphertext isDM_ket2Bit0)) : ℝ) = 0 := by
  have hind := qotp_indistinguishableWithin (fun _ => ket2Zero) (fun _ => ket2Bit0)
    (fun _ => isDM_ket2Zero) (fun _ => isDM_ket2Bit0) (WithinProjective fun _ => Fin 2 → Bool)
  refine ⟨hind, ?_⟩
  have hle := hind 0 () (fun _ => fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2))
    (fun _ => isProjective_fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2))
  exact_mod_cast le_antisymm hle zero_le

example :
    entangledPhiPlus (0, 0) (fun _ => true, fun _ => true) = (1 / 2 : ℂ) ∧
    entangledPsiPlus (0, 0) (0, 0) = 0 ∧
    partialTraceLeft entangledPhiPlus =
      (2 : ℂ)⁻¹ • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) ∧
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
  have hpsi : entangledPsiPlus (0, 0) (0, 0) = 0 := by
    rw [entangledPsiPlus, encryptWith_def]
    simp only [Matrix.mul_apply, conjTranspose_kronecker, conjTranspose_one, kroneckerMap_apply,
      conjTranspose_pauliString_apply, pauliString_apply, Fintype.sum_prod_type, Matrix.one_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have hne : (0 : Fin 1 → Bool) + (fun _ => true) ≠ 0 := fun h => by
      have := congrFun h 0
      simp at this
    rw [entangledPhiPlus, pureState_apply, maxEntangled_apply, ite_eq_right hne]
    simp
  have htr : partialTraceLeft entangledPhiPlus =
      (2 : ℂ)⁻¹ • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    rw [entangledPhiPlus, partialTraceLeft_pureState_maxEntangled, hcard]
    norm_num
  have hsec := qotpWith_indistinguishableWithin (fun _ => entangledPhiPlus)
    (fun _ => entangledPsiPlus) (fun _ => isDM_entangledPhiPlus) (fun _ => isDM_entangledPsiPlus)
    (fun _ => partialTraceLeft_entangled)
    (WithinProjective fun _ => (Fin 1 → Bool) × (Fin 1 → Bool))
  have hprobPhi : (twoTimeReusePOVM (0 : Fin 1)).densityProb entangledPhiPlus true = 1 := by
    rw [POVM.densityProb, twoTimeReusePOVM_effect, Matrix.sum_mul, Matrix.trace_sum,
      Complex.re_sum]
    simp only [Matrix.trace_single_mul, one_smul, Finset.sum_filter, decide_eq_true_eq]
    have hentry : ∀ z : (Fin 1 → Bool) × (Fin 1 → Bool),
        (if z.1 0 = z.2 0 then (entangledPhiPlus z z).re else 0) =
          if z.1 = z.2 then (1 / 2 : ℝ) else 0 := fun ⟨z₁, z₂⟩ => by
      rw [entangledPhiPlus, pureState_apply, maxEntangled_apply, hcard]
      by_cases hz : z₁ = z₂
      · subst hz
        simp only [ite_true, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Complex.ofReal_re, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      · have hne : z₁ 0 ≠ z₂ 0 := fun h => hz (funext fun i => Fin.eq_zero i ▸ h)
        simp [hz, hne]
    simp_rw [hentry, Finset.sum_ite]
    have hcount : (Finset.univ.filter fun z : (Fin 1 → Bool) × (Fin 1 → Bool) =>
        z.1 = z.2).card = 2 := by decide
    simp [hcount]
  have hprobPsi : (twoTimeReusePOVM (0 : Fin 1)).densityProb entangledPsiPlus true = 0 := by
    rw [POVM.densityProb, twoTimeReusePOVM_effect, Matrix.sum_mul, Matrix.trace_sum,
      Complex.re_sum]
    simp only [Matrix.trace_single_mul, one_smul, Finset.sum_filter, decide_eq_true_eq]
    refine Finset.sum_eq_zero fun ⟨z₁, z₂⟩ _ => ?_
    by_cases h0 : z₁ 0 = z₂ 0
    · rw [ite_eq_left h0, entangledPsiPlus, encryptWith_def]
      simp only [Matrix.mul_apply, conjTranspose_kronecker, conjTranspose_one, kroneckerMap_apply,
        conjTranspose_pauliString_apply, pauliString_apply, Fintype.sum_prod_type, Matrix.one_apply,
        ite_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      have hne : z₁ + (fun _ => true) ≠ z₂ := fun h => by
        have := congrFun h 0
        simp [h0] at this
      rw [entangledPhiPlus, pureState_apply, maxEntangled_apply, ite_eq_right hne]
      simp
    · simp [h0]
  have hadv : (Game.advantage
      ((twoTimeReusePOVM (0 : Fin 1)).measureDensity entangledPhiPlus isDM_entangledPhiPlus)
      ((twoTimeReusePOVM (0 : Fin 1)).measureDensity entangledPsiPlus isDM_entangledPsiPlus) :
        ℝ) = 1 := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      POVM.measureDensity_apply, POVM.measureDensity_apply, hprobPhi, hprobPsi]
    simp only [ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal le_rfl, sub_zero, abs_one]
  refine ⟨hphi, hpsi, htr, hsec, ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 0 ()
    (fun _ => twoTimeReusePOVM (0 : Fin 1)) (fun _ => isProjective_twoTimeReusePOVM (0 : Fin 1)) ?_
  rw [← NNReal.coe_lt_coe, hadv]
  norm_num

example :
    (1 / 8 : ℝ) ≤
        traceDistance (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero)
          (averageCiphertext ket2Zero) ∧
      traceDistance (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero)
        (averageCiphertext ket2Zero) ≤ (1 / 4 : ℝ) ∧
      0 < traceDistance (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero)
        (averageCiphertext ket2Zero) := by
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
    rw [averageCiphertext_eq isDM_ket2Zero, POVM.densityProb, fixedKeyBasisPOVM_effect,
      Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    simp only [Matrix.trace_single_mul, one_mul, Matrix.smul_apply, Matrix.one_apply, ite_true,
      smul_eq_mul, mul_one]
    have h2 : (2 ^ Fintype.card (Fin 2) : ℂ) = 4 := by
      rw [Fintype.card_fin]; norm_num
    have hinv : ((4 : ℂ)⁻¹).re = 1 / 4 := by norm_num
    have hcard : (Finset.univ.filter fun z : Fin 2 → Bool =>
        decide (z 0 = twoQubitKeyZero.1 0) = true).card = 2 := by decide
    rw [h2, Finset.sum_const, hcard, nsmul_eq_mul, hinv]
    norm_num
  have hadv : (Game.advantage
      ((fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).measureDensity
        (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero)
        (isDensityMatrix_qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) isDM_ket2Zero))
      ((fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).measureDensity
        (averageCiphertext ket2Zero)
        (isDensityMatrix_averageCiphertext isDM_ket2Zero)) : ℝ) = 1 / 8 := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      POVM.measureDensity_apply, POVM.measureDensity_apply, hprobB, hprobU]
    norm_num [ENNReal.toReal_ofReal]
  have hlo : (1 / 8 : ℝ) ≤
      traceDistance (qotpEncryptChannel (biasedKeyPMF (1 / 4) quarterBias_le) ket2Zero)
        (averageCiphertext ket2Zero) := by
    linarith [hle, hadv]
  exact ⟨hlo, hup, by linarith⟩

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
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      POVM.measureDensity_apply, POVM.measureDensity_apply, hp0, hp1]
    norm_num [ENNReal.toReal_ofReal]
  refine ⟨hup, hadv, ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 0 ()
    (fun _ => fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2))
    (fun _ => isProjective_fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)) ?_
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
      (AdmissibleProjective fun _ => Fin 2 → Bool) ∧
    ¬ AdmissibleProjective (fun _ => Fin 2 → Bool) (fun _ => noisyHalfPOVM) := by
  refine ⟨?_, fun h => noisyHalf_not_projective (h 0)⟩
  refine qotpEncryptChannel_indistinguishable_of_negligible (ι := fun _ => Fin 2)
    (fun n => biasedKeyPMF (expBias n) (expBias_le n)) expBias
    (fun n => closeTo_biasedKeyPMF (expBias n) (expBias_le n)) ?_
    (fun _ => ket2Zero) (fun _ => ket2Bit0) (fun _ => isDM_ket2Zero) (fun _ => isDM_ket2Bit0)
    (AdmissibleProjective fun _ => Fin 2 → Bool)
  have hle : ∀ n, expBias n ≤ 1 / 2 ^ n := fun n => by
    change (1 / 2 : ℝ≥0) ^ n ≤ 1 / 2 ^ n
    rw [one_div, inv_pow, one_div]
  negligible using hle

/-! ### 3. Concrete two-time key reuse, deterministic-key, and `X`-only separations (`= 1`) -/

example :
    (qotpTwoTimeAvg ket2Zero ket2Zero).trace = 1 ∧
    qotpTwoTimeAvg ket2Zero ket2Zero (0, 0) (0, 0) = (1 / 4 : ℂ) ∧
    qotpTwoTimeAvg ket2Zero ket2Bit0 (0, 0) (0, 0) = 0 ∧
    (twoTimeReusePOVM (0 : Fin 2)).effect true (0, 0) (0, 0) = 1 := by
  have hdm := isDensityMatrix_qotpTwoTimeAvg isDM_ket2Zero isDM_ket2Zero
  refine ⟨hdm.trace_eq_one, ?_, ?_, ?_⟩
  · rw [qotpTwoTimeAvg_def, Matrix.smul_apply, Matrix.sum_apply]
    simp only [Matrix.kroneckerMap_apply, smul_eq_mul]
    have hcard : Fintype.card ((Fin 2 → Bool) × (Fin 2 → Bool)) = 16 := by decide
    have hterm : ∀ k : (Fin 2 → Bool) × (Fin 2 → Bool),
        encrypt k ket2Zero 0 0 * encrypt k ket2Zero 0 0 =
          if k.1 = (0 : Fin 2 → Bool) then (1 : ℂ) else 0 := fun ⟨a, b⟩ => by
      rw [encrypt_def, pauliString_mul_mul_conjTranspose_apply, ket2Zero, pureState_apply,
        ket_apply]
      by_cases ha : a = 0
      · subst ha
        simp [add_zero, dotProduct, signVal]
      · simp [ha]
    have hcount : (Finset.univ.filter fun k : (Fin 2 → Bool) × (Fin 2 → Bool) =>
        k.1 = (0 : Fin 2 → Bool)).card = 4 := by decide
    simp_rw [hterm]
    rw [hcard, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      mul_one, hcount]
    norm_num
  · rw [qotpTwoTimeAvg_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ⟨a, b⟩ _ => ?_)
    rw [encrypt_def, pauliString_mul_mul_conjTranspose_apply,
      encrypt_def, pauliString_mul_mul_conjTranspose_apply,
      ket2Zero, ket2Bit0, pureState_apply, pureState_apply, ket_apply, ket_apply]
    by_cases ha : a = 0
    · subst ha
      have hne : (0 : Fin 2 → Bool) ≠ Pi.single 0 true := fun h => by
        have := congrFun h 0
        simp at this
      simp [hne]
    · simp [ha]
  · rw [twoTimeReusePOVM_effect]
    simp [Matrix.sum_apply, Matrix.single_apply]

example :
    (twoTimeReusePOVM (0 : Fin 2)).densityProb (qotpTwoTimeAvg ket2Zero ket2Zero) true = 1 ∧
    (twoTimeReusePOVM (0 : Fin 2)).densityProb (qotpTwoTimeAvg ket2Zero ket2Bit0) true = 0 ∧
    (Game.advantage
      ((twoTimeReusePOVM (0 : Fin 2)).measureDensity (qotpTwoTimeAvg ket2Zero ket2Zero)
        (isDensityMatrix_qotpTwoTimeAvg isDM_ket2Zero isDM_ket2Zero))
      ((twoTimeReusePOVM (0 : Fin 2)).measureDensity (qotpTwoTimeAvg ket2Zero ket2Bit0)
        (isDensityMatrix_qotpTwoTimeAvg isDM_ket2Zero isDM_ket2Bit0)) : ℝ) = 1 ∧
    ¬ Game.IndistinguishableWithin
      (fun (M : ℕ → POVM Bool ((Fin 2 → Bool) × (Fin 2 → Bool))) n =>
        (M n).measureDensity (qotpTwoTimeAvg ket2Zero ket2Zero)
          (isDensityMatrix_qotpTwoTimeAvg isDM_ket2Zero isDM_ket2Zero))
      (fun (M : ℕ → POVM Bool ((Fin 2 → Bool) × (Fin 2 → Bool))) n =>
        (M n).measureDensity (qotpTwoTimeAvg ket2Zero ket2Bit0)
          (isDensityMatrix_qotpTwoTimeAvg isDM_ket2Zero isDM_ket2Bit0))
      (WithinProjective fun _ => (Fin 2 → Bool) × (Fin 2 → Bool)) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hp0 : (twoTimeReusePOVM (0 : Fin 2)).densityProb (qotpTwoTimeAvg ket2Zero ket2Zero) true =
      1 := by
    simpa [ket2Zero] using densityProb_twoTimeReusePOVM_qotpTwoTimeAvg (0 : Fin 2) 0 0
  have hp1 : (twoTimeReusePOVM (0 : Fin 2)).densityProb (qotpTwoTimeAvg ket2Zero ket2Bit0) true =
      0 := by
    simpa [ket2Zero, ket2Bit0] using
      densityProb_twoTimeReusePOVM_qotpTwoTimeAvg (0 : Fin 2) 0 (Pi.single 0 true)
  have hadv := advantage_qotpTwoTimeAvg_twoTimeReusePOVM (0 : Fin 2)
  refine ⟨hp0, hp1, hadv, ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 0 ()
    (fun _ => twoTimeReusePOVM (0 : Fin 2))
    (fun _ => isProjective_twoTimeReusePOVM (0 : Fin 2)) ?_
  change ((1 / 2 : ℝ≥0) : ℝ) <
    (Game.advantage
      ((twoTimeReusePOVM (0 : Fin 2)).measureDensity (qotpTwoTimeAvg ket2Zero ket2Zero) _)
      ((twoTimeReusePOVM (0 : Fin 2)).measureDensity (qotpTwoTimeAvg ket2Zero ket2Bit0) _) : ℝ)
  have hadv' : (Game.advantage
      ((twoTimeReusePOVM (0 : Fin 2)).measureDensity (qotpTwoTimeAvg ket2Zero ket2Zero) _)
      ((twoTimeReusePOVM (0 : Fin 2)).measureDensity
        (qotpTwoTimeAvg ket2Zero ket2Bit0) _) : ℝ) = 1 := hadv
  rw [hadv']
  norm_num

example :
    (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).effect true 0 0 = 1 ∧
    (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).effect true
      (Pi.single 0 true) (Pi.single 0 true) = 0 ∧
    (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).densityProb
      (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Zero) true = 1 ∧
    (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).densityProb
      (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Bit0) true = 0 ∧
    (Game.advantage
      ((fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).measureDensity
        (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Zero)
        (isDensityMatrix_qotpEncryptChannel (PMF.pure twoQubitKeyZero) isDM_ket2Zero))
      ((fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).measureDensity
        (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Bit0)
        (isDensityMatrix_qotpEncryptChannel (PMF.pure twoQubitKeyZero) isDM_ket2Bit0)) : ℝ) =
      1 ∧
    ¬ Game.IndistinguishableWithin
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Zero)
          (isDensityMatrix_qotpEncryptChannel (PMF.pure twoQubitKeyZero) isDM_ket2Zero))
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Bit0)
          (isDensityMatrix_qotpEncryptChannel (PMF.pure twoQubitKeyZero) isDM_ket2Bit0))
      (WithinProjective fun _ => Fin 2 → Bool) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have he0 : (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).effect true 0 0 = 1 := by
    rw [fixedKeyBasisPOVM_effect]
    simp [Matrix.sum_apply, Matrix.single_apply, twoQubitKeyZero, show (0 : Bool) = false from rfl]
  have he1 : (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).effect true
      (Pi.single 0 true) (Pi.single 0 true) = 0 := by
    rw [fixedKeyBasisPOVM_effect]
    simp [Matrix.sum_apply, Matrix.single_apply, twoQubitKeyZero]
  have hp0 : (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).densityProb
      (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Zero) true = 1 :=
    (densityProb_fixedKeyBasisPOVM_qotpEncryptChannel_pure twoQubitKeyZero (0 : Fin 2) 0).trans
      (by simp)
  have hp1 : (fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).densityProb
      (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Bit0) true = 0 := by
    simpa [ket2Bit0] using densityProb_fixedKeyBasisPOVM_qotpEncryptChannel_pure
      twoQubitKeyZero (0 : Fin 2) (Pi.single 0 true)
  have hadv := advantage_qotpEncryptChannel_pure_fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)
  refine ⟨he0, he1, hp0, hp1, hadv, ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 0 ()
    (fun _ => fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2))
    (fun _ => isProjective_fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)) ?_
  change ((1 / 2 : ℝ≥0) : ℝ) <
    (Game.advantage
      ((fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).measureDensity
        (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Zero) _)
      ((fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).measureDensity
        (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Bit0) _) : ℝ)
  have hadv' : (Game.advantage
      ((fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).measureDensity
        (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Zero) _)
      ((fixedKeyBasisPOVM twoQubitKeyZero (0 : Fin 2)).measureDensity
        (qotpEncryptChannel (PMF.pure twoQubitKeyZero) ket2Bit0) _) : ℝ) = 1 := hadv
  rw [hadv']
  norm_num

example :
    ¬ WithinNonConstPOVM (fun _ => Fin 2 → Bool) 0 () (fun _ => POVM.const true) ∧
    ¬ Game.IndistinguishableWithin
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity (pauliXOnlyAvg (pureState (plusAllVec (Fin 2))))
          (isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_plusAllVec (Fin 2)))))
      (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
        (M n).measureDensity (pauliXOnlyAvg (pureState (minusAtVec (0 : Fin 2))))
          (isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_minusAtVec (0 : Fin 2)))))
      (WithinNonConstPOVM fun _ => Fin 2 → Bool) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hnot_const :
      ¬ WithinNonConstPOVM (fun _ => Fin 2 → Bool) 0 () (fun _ => POVM.const true) :=
    fun h => by
      have hf := (h 0).2
      simp [POVM.const] at hf
  have hadv := advantage_pauliXOnlyAvg_hadamardBitPOVM (0 : Fin 2)
  have hnonconst : WithinNonConstPOVM (fun _ => Fin 2 → Bool) 0 ()
      (fun _ => hadamardBitPOVM (0 : Fin 2)) := fun _ => by
    constructor <;> intro heq
    · have h0 : ∀ {ρ : Op (Fin 2)}, (hadamardBitPOVM (0 : Fin 2)).densityProb ρ true = 0 :=
        fun {ρ} => by simp [POVM.densityProb, heq]
      have hz : (Game.advantage
          ((hadamardBitPOVM (0 : Fin 2)).measureDensity
            (pauliXOnlyAvg (pureState (plusAllVec (Fin 2))))
            (isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_plusAllVec (Fin 2)))))
          ((hadamardBitPOVM (0 : Fin 2)).measureDensity
            (pauliXOnlyAvg (pureState (minusAtVec (0 : Fin 2))))
            (isDensityMatrix_pauliXOnlyAvg
              (isDensityMatrix_pureState (norm_minusAtVec (0 : Fin 2))))) :
            ℝ) = 0 := by
        rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
          POVM.measureDensity_apply, POVM.measureDensity_apply, h0, h0]
        simp
      linarith [hadv, hz]
    · have hsum := (hadamardBitPOVM (0 : Fin 2)).sum_effect
      rw [Fintype.sum_bool, heq, add_zero] at hsum
      have h1 : ∀ {ρ : Op (Fin 2)}, IsDensityMatrix ρ →
          (hadamardBitPOVM (0 : Fin 2)).densityProb ρ true = 1 := fun hρ => by
        simp [POVM.densityProb, hsum, hρ.trace_eq_one]
      have hz : (Game.advantage
          ((hadamardBitPOVM (0 : Fin 2)).measureDensity
            (pauliXOnlyAvg (pureState (plusAllVec (Fin 2))))
            (isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_plusAllVec (Fin 2)))))
          ((hadamardBitPOVM (0 : Fin 2)).measureDensity
            (pauliXOnlyAvg (pureState (minusAtVec (0 : Fin 2))))
            (isDensityMatrix_pauliXOnlyAvg
              (isDensityMatrix_pureState (norm_minusAtVec (0 : Fin 2))))) :
            ℝ) = 0 := by
        rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
          POVM.measureDensity_apply, POVM.measureDensity_apply,
          h1 (isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_plusAllVec (Fin 2)))),
          h1 (isDensityMatrix_pauliXOnlyAvg
            (isDensityMatrix_pureState (norm_minusAtVec (0 : Fin 2))))]
        simp
      linarith [hadv, hz]
  refine ⟨hnot_const, Game.IndistinguishableWithin.not_of_lt 0 ()
    (fun _ => hadamardBitPOVM (0 : Fin 2)) hnonconst ?_⟩
  rw [← NNReal.coe_lt_coe, hadv]
  norm_num

end CslibFrontierTests.Crypto.ConcreteQuantumOneTimePad
