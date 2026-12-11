/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.Quantum.OneTimePad
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.Quantum
import CslibFrontier.Foundations.Quantum.POVM.Mixture
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Concrete Security, Perturbation Bounds, and Reuse Separations for the Quantum One-Time Pad

This module equips `Cslib.Crypto.Protocols.Quantum.OneTimePad` with original finite-resource
`Game.IndistinguishableWithin` secrecy, biased-key perturbation bounds, and sharp advantage-`1`
distinguishing attacks for key reuse and deterministic keys (building on the QOTP construction of
[Ambainis, Mosca, Tapp, de Wolf][AmbainisMoscaTappdeWolf2000] and [de Wolf][deWolf2019]):

* **Arbitrary-distribution QOTP channel & concrete secrecy:** `qotpEncryptChannel` averages Pauli
  encryption under any key distribution `p`, coinciding with `averageCiphertext` when
  `p = PMF.uniformOfFintype _`. `qotp_indistinguishableWithin` and
  `qotpWith_indistinguishableWithin` lift `averageCiphertext_eq_averageCiphertext` and
  `averageCiphertextWith_eq_of_partialTraceLeft_eq` to resource-polymorphic `0`-advantage concrete
  secrecy (both standalone and with an entangled reference system) against arbitrary POVM resource
  predicates `Within`.
* **Imperfect-key perturbation bounds:** if `CloseTo p (PMF.uniformOfFintype _) ε`, then
  `traceDistance (qotpEncryptChannel p ρ) (averageCiphertext ρ) ≤ ε`
  (`traceDistance_qotpEncryptChannel_le_of_closeTo`, proved via `helstromPOVM_densityProb_sub_false`
  and `closeTo_iff_tsum_tsub_le`), yielding `2 * ε n` concrete POVM indistinguishability
  (`qotpEncryptChannel_indistinguishableWithin_of_closeTo`) and asymptotic recovery along negligible
  key bias (`qotpEncryptChannel_indistinguishable_of_negligible`).
* **Two-time reuse and deterministic-key separations:**
  * `qotpTwoTimeAvg` (reusing one uniform key `(a, b)` across two `n`-qubit plaintexts) is
    distinguished with exact advantage `1` on `|0⟩⟨0| ⊗ |0⟩⟨0|` vs `|0⟩⟨0| ⊗ |e_{i₀}⟩⟨e_{i₀}|` by
    the projective measurement `twoTimeReusePOVM i₀`
    (`densityProb_twoTimeReusePOVM_qotpTwoTimeAvg`, `advantage_qotpTwoTimeAvg_twoTimeReusePOVM`),
    refuting any `< 1` `Game.IndistinguishableWithin` bound admitting `twoTimeReusePOVM` via
    `Game.IndistinguishableWithin.not_of_lt`.
  * `qotpEncryptChannel (PMF.pure k₀)` (`qotpEncryptChannel_pure`) is distinguished with exact
    advantage `1` on `|0⟩⟨0|` vs `|e_{i₀}⟩⟨e_{i₀}|` by the projective measurement
    `fixedKeyBasisPOVM k₀ i₀` (`densityProb_fixedKeyBasisPOVM_qotpEncryptChannel_pure`,
    `advantage_qotpEncryptChannel_pure_fixedKeyBasisPOVM`), refuting any `< 1`
    `Game.IndistinguishableWithin` bound admitting `fixedKeyBasisPOVM` via
    `Game.IndistinguishableWithin.not_of_lt`.

## Main definitions

* `Cslib.Crypto.Protocols.Quantum.OneTimePad.qotpEncryptChannel`: key-distribution-parameterized
  QOTP channel.
* `Cslib.Crypto.Protocols.Quantum.OneTimePad.qotpTwoTimeAvg`: two-use key-reusing QOTP mixture.
* `Cslib.Crypto.Protocols.Quantum.OneTimePad.twoTimeReusePOVM`,
  `Cslib.Crypto.Protocols.Quantum.OneTimePad.fixedKeyBasisPOVM`: projective postprocessed basis
  POVMs witnessing key reuse and deterministic keys.

## Main results

* `Cslib.Crypto.Protocols.Quantum.OneTimePad.isDensityMatrix_qotpEncryptChannel`,
  `Cslib.Crypto.Protocols.Quantum.OneTimePad.qotpEncryptChannel_uniformOfFintype_eq`: state
  preservation and agreement with `averageCiphertext` on uniform keys.
* `Cslib.Crypto.Protocols.Quantum.OneTimePad.qotp_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.Quantum.OneTimePad.qotpWith_indistinguishableWithin`: `0`-advantage
  concrete secrecy and entangled reference secrecy.
* `Cslib.Crypto.Protocols.Quantum.OneTimePad.traceDistance_qotpEncryptChannel_le_of_closeTo`,
  `Cslib.Crypto.Protocols.Quantum.OneTimePad.qotpEncryptChannel_indistinguishableWithin_of_closeTo`,
  `Cslib.Crypto.Protocols.Quantum.OneTimePad.qotpEncryptChannel_indistinguishable_of_negligible`:
  biased-key perturbation bounds and asymptotic recovery.
* `Cslib.Crypto.Protocols.Quantum.OneTimePad.isDensityMatrix_qotpTwoTimeAvg`,
  `Cslib.Crypto.Protocols.Quantum.OneTimePad.isProjective_twoTimeReusePOVM`,
  `Cslib.Crypto.Protocols.Quantum.OneTimePad.densityProb_twoTimeReusePOVM_qotpTwoTimeAvg`,
  `Cslib.Crypto.Protocols.Quantum.OneTimePad.advantage_qotpTwoTimeAvg_twoTimeReusePOVM`:
  sharp `= 1` two-time key-reuse attack.
* `Cslib.Crypto.Protocols.Quantum.OneTimePad.qotpEncryptChannel_pure`,
  `Cslib.Crypto.Protocols.Quantum.OneTimePad.isProjective_fixedKeyBasisPOVM`,
  `Cslib.Crypto.Protocols.Quantum.OneTimePad.densityProb_fixedKeyBasisPOVM_qotpEncryptChannel_pure`,
  `Cslib.Crypto.Protocols.Quantum.OneTimePad.advantage_qotpEncryptChannel_pure_fixedKeyBasisPOVM`:
  sharp `= 1` deterministic-key attack.

## References

* [A. Ambainis, M. Mosca, A. Tapp, R. de Wolf, *Private Quantum
  Channels*][AmbainisMoscaTappdeWolf2000], Section 4.
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019], Chapter 18, Exercise 5.
-/

public section

namespace Cslib.Crypto.Protocols.Quantum.OneTimePad

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.Quantum Matrix Finset
open scoped ComplexOrder ENNReal Kronecker MatrixOrder NNReal

section GeneralKeyChannelAndBounds

variable {Resource : Type*}

/-- QOTP encryption averaged over an arbitrary `2n`-bit key distribution `p`. -/
noncomputable def qotpEncryptChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF ((ι → Bool) × (ι → Bool))) (ρ : Op ι) : Op ι :=
  ∑ k, (p k).toReal • encrypt k ρ

/-- Sum-over-keys characterization of `qotpEncryptChannel`. -/
theorem qotpEncryptChannel_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF ((ι → Bool) × (ι → Bool))) (ρ : Op ι) :
    qotpEncryptChannel p ρ = ∑ k, (p k).toReal • encrypt k ρ := by
  rfl

/-- `qotpEncryptChannel` preserves density matrices for every key distribution `p`. -/
theorem isDensityMatrix_qotpEncryptChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF ((ι → Bool) × (ι → Bool))) {ρ : Op ι} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (qotpEncryptChannel p ρ) := by
  simpa [qotpEncryptChannel] using
    isDensityMatrix_pmf_sum p (fun k => encrypt k ρ) (fun k => isDensityMatrix_encrypt hρ k)

/-- Under the uniform key distribution, `qotpEncryptChannel` coincides with `averageCiphertext`. -/
theorem qotpEncryptChannel_uniformOfFintype_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Op ι) :
    qotpEncryptChannel (PMF.uniformOfFintype ((ι → Bool) × (ι → Bool))) ρ =
      averageCiphertext ρ := by
  ext y z
  simp only [qotpEncryptChannel, averageCiphertext_def, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- **Concrete `0`-advantage QOTP secrecy:** measuring `averageCiphertext (ρ₀ n)` vs
`averageCiphertext (ρ₁ n)` yields distinguishing advantage `0` for every two-outcome POVM resource
predicate `Within`. -/
theorem qotp_indistinguishableWithin {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] (ρ₀ ρ₁ : ∀ n, Op (ι n))
    (hρ₀ : ∀ n, IsDensityMatrix (ρ₀ n)) (hρ₁ : ∀ n, IsDensityMatrix (ρ₁ n))
    (Within : ℕ → Resource → (∀ n, POVM Bool (ι n → Bool)) → Prop) :
    Game.IndistinguishableWithin
      (fun M n => (M n).measureDensity (averageCiphertext (ρ₀ n))
        (isDensityMatrix_averageCiphertext (hρ₀ n)))
      (fun M n => (M n).measureDensity (averageCiphertext (ρ₁ n))
        (isDensityMatrix_averageCiphertext (hρ₁ n)))
      Within (fun _ _ => 0) := by
  intro n _ M _
  simp_rw [averageCiphertext_eq_averageCiphertext (hρ₀ n) (hρ₁ n)]
  simp

/-- **Concrete `0`-advantage entangled QOTP secrecy:** when plaintexts have identical reduced
reference state `partialTraceLeft (ρ₀ n) = partialTraceLeft (ρ₁ n)`, `averageCiphertextWith` has
advantage `0` against every POVM class `Within`. -/
theorem qotpWith_indistinguishableWithin {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    (ρ₀ ρ₁ : ∀ n, Matrix ((ι n → Bool) × κ n) ((ι n → Bool) × κ n) ℂ)
    (hρ₀ : ∀ n, IsDensityMatrix (ρ₀ n)) (hρ₁ : ∀ n, IsDensityMatrix (ρ₁ n))
    (htr : ∀ n, partialTraceLeft (ρ₀ n) = partialTraceLeft (ρ₁ n))
    (Within : ℕ → Resource → (∀ n, POVM Bool ((ι n → Bool) × κ n)) → Prop) :
    Game.IndistinguishableWithin
      (fun M n => (M n).measureDensity (averageCiphertextWith (ρ₀ n))
        (isDensityMatrix_averageCiphertextWith (hρ₀ n)))
      (fun M n => (M n).measureDensity (averageCiphertextWith (ρ₁ n))
        (isDensityMatrix_averageCiphertextWith (hρ₁ n)))
      Within (fun _ _ => 0) := by
  intro n _ M _
  simp_rw [averageCiphertextWith_eq_of_partialTraceLeft_eq (htr n)]
  simp

/-- **Biased-key trace-distance bound:** if the key distribution `p` is within statistical
distance `ε` of uniform, then `qotpEncryptChannel p ρ` is within trace distance `ε` of
`averageCiphertext ρ`. -/
theorem traceDistance_qotpEncryptChannel_le_of_closeTo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : PMF ((ι → Bool) × (ι → Bool))} {ε : ℝ≥0}
    (hclose : CloseTo p (PMF.uniformOfFintype ((ι → Bool) × (ι → Bool))) (ε : ℝ≥0∞))
    {ρ : Op ι} (hρ : IsDensityMatrix ρ) :
    traceDistance (qotpEncryptChannel p ρ) (averageCiphertext ρ) ≤ ε := by
  let u := PMF.uniformOfFintype ((ι → Bool) × (ι → Bool))
  let σ₀ := qotpEncryptChannel p ρ
  let σ₁ := averageCiphertext ρ
  have hσ₀ : IsDensityMatrix σ₀ := isDensityMatrix_qotpEncryptChannel p hρ
  have hσ₁ : IsDensityMatrix σ₁ := isDensityMatrix_averageCiphertext hρ
  let hΔ := hσ₀.posSemidef.isHermitian.sub hσ₁.posSemidef.isHermitian
  let M := helstromPOVM hΔ
  rw [← helstromPOVM_densityProb_sub_false hΔ (by rw [hσ₀.trace_eq_one, hσ₁.trace_eq_one])]
  have hM0 : M.densityProb σ₀ false =
      ∑ k, M.densityProb ((p k).toReal • encrypt k ρ) false := by
    rw [show σ₀ = qotpEncryptChannel p ρ from rfl, qotpEncryptChannel_def, POVM.densityProb_sum]
  have hM1 : M.densityProb σ₁ false =
      ∑ k, M.densityProb ((u k).toReal • encrypt k ρ) false := by
    rw [show σ₁ = qotpEncryptChannel u ρ from (qotpEncryptChannel_uniformOfFintype_eq ρ).symm,
      qotpEncryptChannel_def, POVM.densityProb_sum]
  rw [hM0, hM1, ← Finset.sum_sub_distrib]
  have hterm : ∀ k,
      M.densityProb ((p k).toReal • encrypt k ρ) false -
        M.densityProb ((u k).toReal • encrypt k ρ) false ≤
        (p k - u k).toReal := fun k => by
    rw [POVM.densityProb_smul, POVM.densityProb_smul, ← sub_mul]
    have hdm := isDensityMatrix_encrypt hρ k
    have hw0 : 0 ≤ M.densityProb (encrypt k ρ) false :=
      M.densityProb_nonneg hdm.posSemidef false
    have hw1 : M.densityProb (encrypt k ρ) false ≤ 1 := by
      have hsum := M.sum_densityProb (encrypt k ρ)
      rw [hdm.trace_eq_one, Complex.one_re, Fintype.sum_bool] at hsum
      linarith [M.densityProb_nonneg hdm.posSemidef true]
    rcases le_or_gt (u k) (p k) with hk | hk
    · have hsub : (p k - u k).toReal = (p k).toReal - (u k).toReal := by
        ennreal_to_real
      rw [← hsub]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg hw1
    · rw [tsub_eq_zero_of_le hk.le, ENNReal.toReal_zero]
      have hle : p k ≤ u k := hk.le
      ennreal_to_real at hle
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hw0
  have hclose' : ∑ k, (p k - u k) ≤ (ε : ℝ≥0∞) := by
    simpa only [tsum_fintype] using closeTo_iff_tsum_tsub_le.mp hclose
  ennreal_to_real at hclose'
  exact (Finset.sum_le_sum fun k _ => hterm k).trans hclose'

/-- **Concrete biased-key secrecy:** if `CloseTo (p n) (PMF.uniformOfFintype _) (ε n)`, then
`qotpEncryptChannel (p n)` has POVM distinguishing advantage at most `2 * ε n` between any
plaintexts `ρ₀ n` and `ρ₁ n` for every `Within`. -/
theorem qotpEncryptChannel_indistinguishableWithin_of_closeTo {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (p : ∀ n, PMF ((ι n → Bool) × (ι n → Bool))) (ε : ℕ → ℝ≥0)
    (hclose : ∀ n, CloseTo (p n) (PMF.uniformOfFintype ((ι n → Bool) × (ι n → Bool))) (ε n))
    (ρ₀ ρ₁ : ∀ n, Op (ι n)) (hρ₀ : ∀ n, IsDensityMatrix (ρ₀ n))
    (hρ₁ : ∀ n, IsDensityMatrix (ρ₁ n))
    (Within : ℕ → Resource → (∀ n, POVM Bool (ι n → Bool)) → Prop) :
    Game.IndistinguishableWithin
      (fun M n => (M n).measureDensity (qotpEncryptChannel (p n) (ρ₀ n))
        (isDensityMatrix_qotpEncryptChannel (p n) (hρ₀ n)))
      (fun M n => (M n).measureDensity (qotpEncryptChannel (p n) (ρ₁ n))
        (isDensityMatrix_qotpEncryptChannel (p n) (hρ₁ n)))
      Within (fun n _ => 2 * ε n) := by
  intro n _ M _
  let hq₀ := isDensityMatrix_qotpEncryptChannel (p n) (hρ₀ n)
  let hq₁ := isDensityMatrix_qotpEncryptChannel (p n) (hρ₁ n)
  have hle := Game.advantage_measureDensity_le_traceDistance (M n) hq₀ hq₁
  have htri := traceDistance_triangle
    (qotpEncryptChannel (p n) (ρ₀ n)) (averageCiphertext (ρ₀ n)) (qotpEncryptChannel (p n) (ρ₁ n))
  have hid : averageCiphertext (ρ₀ n) = averageCiphertext (ρ₁ n) :=
    averageCiphertext_eq_averageCiphertext (hρ₀ n) (hρ₁ n)
  have hd0 := traceDistance_qotpEncryptChannel_le_of_closeTo (hclose n) (hρ₀ n)
  have hd1 := traceDistance_qotpEncryptChannel_le_of_closeTo (hclose n) (hρ₁ n)
  rw [traceDistance_comm] at hd1
  rw [← hid] at hd1
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat]
  linarith

/-- **Asymptotic recovery for biased keys:** whenever `p n` has negligible statistical bias `ε n`
from uniform, `qotpEncryptChannel (p n)` is `Game.Indistinguishable` against any POVM class. -/
theorem qotpEncryptChannel_indistinguishable_of_negligible {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (p : ∀ n, PMF ((ι n → Bool) × (ι n → Bool))) (ε : ℕ → ℝ≥0)
    (hclose : ∀ n, CloseTo (p n) (PMF.uniformOfFintype ((ι n → Bool) × (ι n → Bool))) (ε n))
    (hneg : Negligible ε) (ρ₀ ρ₁ : ∀ n, Op (ι n)) (hρ₀ : ∀ n, IsDensityMatrix (ρ₀ n))
    (hρ₁ : ∀ n, IsDensityMatrix (ρ₁ n))
    (Admissible : (∀ n, POVM Bool (ι n → Bool)) → Prop) :
    Game.Indistinguishable
      (fun M n => (M n).measureDensity (qotpEncryptChannel (p n) (ρ₀ n))
        (isDensityMatrix_qotpEncryptChannel (p n) (hρ₀ n)))
      (fun M n => (M n).measureDensity (qotpEncryptChannel (p n) (ρ₁ n))
        (isDensityMatrix_qotpEncryptChannel (p n) (hρ₁ n)))
      Admissible := by
  refine (qotpEncryptChannel_indistinguishableWithin_of_closeTo p ε hclose ρ₀ ρ₁ hρ₀ hρ₁
    (fun _ (_ : Unit) M => Admissible M)).indistinguishable (fun _ => True)
    (fun M hM => ⟨fun _ => (), trivial, Filter.Eventually.of_forall fun _ => hM⟩) ?_
  intro _ _
  have h2 : (fun n => (2 : ℝ≥0) * ε n) = fun n => ε n + ε n := funext fun n => two_mul (ε n)
  rw [h2]
  exact hneg.add hneg

end GeneralKeyChannelAndBounds

section Separations

/-- Joint ciphertext state from encrypting two `n`-qubit states `ρ₁, ρ₂` under the **same**
uniformly random `2n`-bit Pauli key. -/
noncomputable def qotpTwoTimeAvg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ₁ ρ₂ : Op ι) : Matrix ((ι → Bool) × (ι → Bool)) ((ι → Bool) × (ι → Bool)) ℂ :=
  ∑ k : (ι → Bool) × (ι → Bool),
    (PMF.uniformOfFintype ((ι → Bool) × (ι → Bool)) k).toReal •
      (encrypt k ρ₁ ⊗ₖ encrypt k ρ₂)

/-- Uniform-average sum-over-keys characterization of `qotpTwoTimeAvg`. -/
theorem qotpTwoTimeAvg_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ₁ ρ₂ : Op ι) :
    qotpTwoTimeAvg ρ₁ ρ₂ =
      ∑ k : (ι → Bool) × (ι → Bool),
        (PMF.uniformOfFintype ((ι → Bool) × (ι → Bool)) k).toReal •
          (encrypt k ρ₁ ⊗ₖ encrypt k ρ₂) := by
  rfl

/-- Two-time key-reused ciphertexts remain valid density matrices. -/
theorem isDensityMatrix_qotpTwoTimeAvg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ₁ ρ₂ : Op ι} (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂) :
    IsDensityMatrix (qotpTwoTimeAvg ρ₁ ρ₂) := by
  simpa [qotpTwoTimeAvg] using isDensityMatrix_pmf_sum (PMF.uniformOfFintype _) _ fun k =>
    (isDensityMatrix_encrypt hρ₁ k).kronecker (isDensityMatrix_encrypt hρ₂ k)

/-- Computational-basis equality test on qubit `i₀` across two ciphertext registers. -/
noncomputable def twoTimeReusePOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) : POVM Bool ((ι → Bool) × (ι → Bool)) :=
  POVM.basis.map fun z => decide (z.1 i₀ = z.2 i₀)

/-- Effect operators of `twoTimeReusePOVM i₀` as sums of computational-basis projectors. -/
theorem twoTimeReusePOVM_effect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (b : Bool) :
    (twoTimeReusePOVM i₀).effect b =
      ∑ z : (ι → Bool) × (ι → Bool) with decide (z.1 i₀ = z.2 i₀) = b,
        Matrix.single z z 1 := by
  simp [twoTimeReusePOVM, POVM.map_effect, POVM.basis_effect]

/-- `twoTimeReusePOVM i₀` is a projective two-outcome measurement. -/
theorem isProjective_twoTimeReusePOVM {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    (twoTimeReusePOVM i₀).toMeasurement.IsProjective :=
  POVM.isProjective_map POVM.basis POVM.isProjective_basis _

/-- Exact outcome probability of `twoTimeReusePOVM i₀` on any two-time key-reused basis-state
pair `(|x₁⟩⟨x₁|, |x₂⟩⟨x₂|)`: `1` iff `x₁ i₀ = x₂ i₀`, and `0` otherwise. -/
theorem densityProb_twoTimeReusePOVM_qotpTwoTimeAvg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (x₁ x₂ : ι → Bool) :
    (twoTimeReusePOVM i₀).densityProb
      (qotpTwoTimeAvg (pureState (ket x₁)) (pureState (ket x₂))) true =
      if x₁ i₀ = x₂ i₀ then 1 else 0 := by
  rw [qotpTwoTimeAvg, POVM.densityProb_sum]
  have hterm : ∀ k : (ι → Bool) × (ι → Bool),
      (twoTimeReusePOVM i₀).densityProb
        (((PMF.uniformOfFintype ((ι → Bool) × (ι → Bool)) k).toReal : ℝ) •
          (encrypt k (pureState (ket x₁)) ⊗ₖ encrypt k (pureState (ket x₂)))) true =
        (PMF.uniformOfFintype ((ι → Bool) × (ι → Bool)) k).toReal *
          (if x₁ i₀ = x₂ i₀ then 1 else 0) := fun ⟨a, b⟩ => by
    rw [POVM.densityProb_smul, twoTimeReusePOVM, POVM.densityProb_basis_map]
    congr 1
    rw [Finset.sum_filter]
    have hsingle : ∀ z : (ι → Bool) × (ι → Bool),
        (if decide (z.1 i₀ = z.2 i₀) = true then
          ((encrypt (a, b) (pureState (ket x₁)) ⊗ₖ encrypt (a, b) (pureState (ket x₂))) z z).re
        else 0) =
        if z = (x₁ + a, x₂ + a) then (if x₁ i₀ = x₂ i₀ then 1 else 0) else 0 := fun ⟨z₁, z₂⟩ => by
      simp only [kroneckerMap_apply, encrypt_pureState_ket, pureState_apply, ket_apply,
        decide_eq_true_eq]
      by_cases hz : (z₁, z₂) = (x₁ + a, x₂ + a)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
        simp [Pi.add_apply]
      · have hne : ¬ (z₁ = x₁ + a ∧ z₂ = x₂ + a) := fun ⟨h1, h2⟩ => hz (Prod.ext h1 h2)
        split_ifs <;> simp_all
    simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hterm, ← Finset.sum_mul, PMF.sum_toReal, one_mul]

/-- **Exact advantage-`1` two-time key-reuse attack:** encrypting `|0⟩⟨0| ⊗ |0⟩⟨0|` vs
`|0⟩⟨0| ⊗ |e_{i₀}⟩⟨e_{i₀}|` under the same uniform `2n`-bit Pauli key achieves distinguishing
advantage `1` under `twoTimeReusePOVM i₀`. -/
theorem advantage_qotpTwoTimeAvg_twoTimeReusePOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) :
    (Game.advantage
      ((twoTimeReusePOVM i₀).measureDensity
        (qotpTwoTimeAvg (pureState (ket (0 : ι → Bool))) (pureState (ket (0 : ι → Bool))))
        (isDensityMatrix_qotpTwoTimeAvg
          (isDensityMatrix_pureState (norm_ket (0 : ι → Bool)))
          (isDensityMatrix_pureState (norm_ket (0 : ι → Bool)))))
      ((twoTimeReusePOVM i₀).measureDensity
        (qotpTwoTimeAvg (pureState (ket (0 : ι → Bool)))
          (pureState (ket (Pi.single i₀ true : ι → Bool))))
        (isDensityMatrix_qotpTwoTimeAvg
          (isDensityMatrix_pureState (norm_ket (0 : ι → Bool)))
          (isDensityMatrix_pureState (norm_ket (Pi.single i₀ true : ι → Bool))))) : ℝ) = 1 := by
  rw [Game.coe_advantage_measureDensity_eq]
  simp [densityProb_twoTimeReusePOVM_qotpTwoTimeAvg, show (0 : Bool) = false from rfl]

/-- Deterministic-key QOTP channel `qotpEncryptChannel (PMF.pure k₀)` applies fixed unitary
conjugation `encrypt k₀ ρ`. -/
theorem qotpEncryptChannel_pure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k₀ : (ι → Bool) × (ι → Bool)) (ρ : Op ι) :
    qotpEncryptChannel (PMF.pure k₀) ρ = encrypt k₀ ρ := by
  rw [qotpEncryptChannel, Finset.sum_eq_single k₀]
  · simp
  · intro k _ hk
    simp [PMF.pure_apply, hk]
  · intro hmem
    exact absurd (Finset.mem_univ k₀) hmem

/-- Computational-basis test checking whether qubit `i₀` agrees with the fixed bit-flip `k₀.1 i₀`.
-/
noncomputable def fixedKeyBasisPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k₀ : (ι → Bool) × (ι → Bool)) (i₀ : ι) : POVM Bool (ι → Bool) :=
  POVM.basis.map fun z => decide (z i₀ = k₀.1 i₀)

/-- Effect operators of `fixedKeyBasisPOVM k₀ i₀` as sums of computational-basis projectors. -/
theorem fixedKeyBasisPOVM_effect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k₀ : (ι → Bool) × (ι → Bool)) (i₀ : ι) (b : Bool) :
    (fixedKeyBasisPOVM k₀ i₀).effect b =
      ∑ z : ι → Bool with decide (z i₀ = k₀.1 i₀) = b, Matrix.single z z 1 := by
  simp [fixedKeyBasisPOVM, POVM.map_effect, POVM.basis_effect]

/-- `fixedKeyBasisPOVM k₀ i₀` is a projective two-outcome measurement. -/
theorem isProjective_fixedKeyBasisPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k₀ : (ι → Bool) × (ι → Bool)) (i₀ : ι) :
    (fixedKeyBasisPOVM k₀ i₀).toMeasurement.IsProjective :=
  POVM.isProjective_map POVM.basis POVM.isProjective_basis _

/-- Exact outcome probability of `fixedKeyBasisPOVM k₀ i₀` on any deterministic-key ciphertext
of a computational basis state `|x⟩⟨x|`: `1` iff `x i₀ = false`, and `0` otherwise. -/
theorem densityProb_fixedKeyBasisPOVM_qotpEncryptChannel_pure {ι : Type*} [Fintype ι]
    [DecidableEq ι] (k₀ : (ι → Bool) × (ι → Bool)) (i₀ : ι) (x : ι → Bool) :
    (fixedKeyBasisPOVM k₀ i₀).densityProb
      (qotpEncryptChannel (PMF.pure k₀) (pureState (ket x))) true =
      if x i₀ = false then 1 else 0 := by
  rw [qotpEncryptChannel_pure, fixedKeyBasisPOVM, POVM.densityProb_basis_map, Finset.sum_filter]
  have hsingle : ∀ z : ι → Bool,
      (if decide (z i₀ = k₀.1 i₀) = true then (encrypt k₀ (pureState (ket x)) z z).re
      else 0) =
      if z = x + k₀.1 then (if x i₀ = false then 1 else 0) else 0 := fun z => by
    rcases k₀ with ⟨a, b⟩
    simp only [encrypt_pureState_ket, pureState_apply, ket_apply]
    by_cases hz : z = x + a
    · subst hz; cases hx : x i₀ <;> simp [Pi.add_apply, hx]
    · split_ifs <;> simp_all
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Exact advantage-`1` fixed-key attack:** under deterministic key `PMF.pure k₀`,
`fixedKeyBasisPOVM k₀ i₀` distinguishes `|0⟩⟨0|` from `|e_{i₀}⟩⟨e_{i₀}|` with advantage `1`. -/
theorem advantage_qotpEncryptChannel_pure_fixedKeyBasisPOVM {ι : Type*} [Fintype ι]
    [DecidableEq ι] (k₀ : (ι → Bool) × (ι → Bool)) (i₀ : ι) :
    (Game.advantage
      ((fixedKeyBasisPOVM k₀ i₀).measureDensity
        (qotpEncryptChannel (PMF.pure k₀) (pureState (ket (0 : ι → Bool))))
        (isDensityMatrix_qotpEncryptChannel (PMF.pure k₀)
          (isDensityMatrix_pureState (norm_ket (0 : ι → Bool)))))
      ((fixedKeyBasisPOVM k₀ i₀).measureDensity
        (qotpEncryptChannel (PMF.pure k₀) (pureState (ket (Pi.single i₀ true : ι → Bool))))
        (isDensityMatrix_qotpEncryptChannel (PMF.pure k₀)
          (isDensityMatrix_pureState (norm_ket (Pi.single i₀ true : ι → Bool))))) : ℝ) = 1 := by
  rw [Game.coe_advantage_measureDensity_eq,
    densityProb_fixedKeyBasisPOVM_qotpEncryptChannel_pure,
    densityProb_fixedKeyBasisPOVM_qotpEncryptChannel_pure]
  simp [show (0 : Bool) = false from rfl]

end Separations

end Cslib.Crypto.Protocols.Quantum.OneTimePad
