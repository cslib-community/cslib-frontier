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
  (`traceDistance_qotpEncryptChannel_le_of_closeTo`, proved via
  `helstromPOVM_densityProb_sub_false`, `POVM.measureDensity_pmf_sum`, `CloseTo.bind_left`, and
  `CloseTo.abs_toReal_sub_le`), yielding `2 * ε n` concrete POVM indistinguishability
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
  rw [qotpEncryptChannel]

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
  let hσ₀ := isDensityMatrix_qotpEncryptChannel p hρ
  let hσ₁ := isDensityMatrix_averageCiphertext hρ
  let hΔ := hσ₀.posSemidef.isHermitian.sub hσ₁.posSemidef.isHermitian
  let M := helstromPOVM hΔ
  rw [← helstromPOVM_densityProb_sub_false hΔ (by rw [hσ₀.trace_eq_one, hσ₁.trace_eq_one])]
  have h0 : M.measureDensity (qotpEncryptChannel p ρ) hσ₀ =
      p.bind fun k => M.measureDensity (encrypt k ρ) (isDensityMatrix_encrypt hρ k) := by
    simpa [qotpEncryptChannel] using POVM.measureDensity_pmf_sum M p _ (isDensityMatrix_encrypt hρ)
  have h1 : M.measureDensity (averageCiphertext ρ) hσ₁ =
      (PMF.uniformOfFintype _).bind fun k =>
        M.measureDensity (encrypt k ρ) (isDensityMatrix_encrypt hρ k) := by
    simpa [qotpEncryptChannel, ← qotpEncryptChannel_uniformOfFintype_eq ρ] using
      POVM.measureDensity_pmf_sum M (PMF.uniformOfFintype _) _ (isDensityMatrix_encrypt hρ)
  have hcloseM := ENNReal.ofReal_coe_nnreal ▸ h0 ▸ h1 ▸ hclose.bind_left
    (fun k => M.measureDensity (encrypt k ρ) (isDensityMatrix_encrypt hρ k))
  simpa only [PMF.toOuterMeasure_apply_singleton, POVM.measureDensity_apply,
    ENNReal.toReal_ofReal (M.densityProb_nonneg hσ₀.posSemidef false),
    ENNReal.toReal_ofReal (M.densityProb_nonneg hσ₁.posSemidef false)] using
    (le_abs_self _).trans (hcloseM.abs_toReal_sub_le ε.coe_nonneg {false})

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
  rw [qotpTwoTimeAvg]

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

private example :
    let k₀ : (Fin 2 → Bool) × (Fin 2 → Bool) := (0, 0)
    let p : PMF ((Fin 2 → Bool) × (Fin 2 → Bool)) :=
      (PMF.coin ⟨(1 / 4 : ℝ≥0), by norm_num, by norm_num⟩).bind fun b =>
        if b then PMF.pure k₀ else PMF.uniformOfFintype _
    let ρ₀ : Op (Fin 2) := pureState (ket (0 : Fin 2 → Bool))
    let ρ₁ : Op (Fin 2) := pureState (ket (Pi.single (0 : Fin 2) true : Fin 2 → Bool))
    let hdm₀ : IsDensityMatrix ρ₀ := isDensityMatrix_pureState (norm_ket _)
    let hdm₁ : IsDensityMatrix ρ₁ := isDensityMatrix_pureState (norm_ket _)
    traceDistance (qotpEncryptChannel p ρ₀) (averageCiphertext ρ₀) ≤ 1 / 4 ∧
      Game.IndistinguishableWithin
        (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
          (M n).measureDensity (qotpEncryptChannel p ρ₀)
            (isDensityMatrix_qotpEncryptChannel _ hdm₀))
        (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
          (M n).measureDensity (qotpEncryptChannel p ρ₁)
            (isDensityMatrix_qotpEncryptChannel _ hdm₁))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      (2 : ℝ≥0) * (1 / 4) < 1 ∧
      (Game.advantage
        ((fixedKeyBasisPOVM k₀ (0 : Fin 2)).measureDensity (qotpEncryptChannel p ρ₀)
          (isDensityMatrix_qotpEncryptChannel _ hdm₀))
        ((fixedKeyBasisPOVM k₀ (0 : Fin 2)).measureDensity (qotpEncryptChannel p ρ₁)
          (isDensityMatrix_qotpEncryptChannel _ hdm₁)) : ℝ) = 1 / 4 ∧
      ¬ Game.IndistinguishableWithin
        (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
          (M n).measureDensity (qotpEncryptChannel p ρ₀)
            (isDensityMatrix_qotpEncryptChannel _ hdm₀))
        (fun (M : ℕ → POVM Bool (Fin 2 → Bool)) n =>
          (M n).measureDensity (qotpEncryptChannel p ρ₁)
            (isDensityMatrix_qotpEncryptChannel _ hdm₁))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 8 : ℝ≥0)) := by
  intro k₀ p ρ₀ ρ₁ hdm₀ hdm₁
  have hp_coin : CloseTo (PMF.coin ⟨(1 / 4 : ℝ≥0), by norm_num, by norm_num⟩) (PMF.pure false)
      (1 / 4 : ℝ≥0) := CloseTo.of_one_sub_mul_le fun b => by
    cases b
    · suffices (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - 4⁻¹) + 4⁻¹ by
        simpa [PMF.coin_apply, PMF.pure_apply] using this
      have h14 : (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (4⁻¹ : ℝ) := by
        rw [show (4⁻¹ : ℝ≥0∞) = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) by
            push_cast
            rfl, ← ENNReal.ofReal_coe_nnreal]
        push_cast
        rfl
      rw [h14, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · simp [PMF.coin_apply, PMF.pure_apply]
  have hp : CloseTo p (PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → Bool))) (1 / 4 : ℝ≥0) := by
    simpa [p] using hp_coin.bind_left fun b => if b then PMF.pure k₀ else PMF.uniformOfFintype _
  have hdec (ρ : Op (Fin 2)) : qotpEncryptChannel p ρ =
      (1 / 4 : ℝ) • encrypt k₀ ρ + (3 / 4 : ℝ) • averageCiphertext ρ := by
    have hpr (k) : (p k).toReal = (if k = k₀ then 1 / 4 else 0) +
        (3 / 4 : ℝ) * (PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → Bool)) k).toReal := by
      simp only [p, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.coin_apply, ite_true,
        Bool.false_eq_true, ite_false, PMF.pure_apply, mul_ite, mul_one, mul_zero,
        ENNReal.ofReal_coe_nnreal, show (1 : ℝ) - (1 / 4 : ℝ≥0) = ((3 / 4 : ℝ≥0) : ℝ) by norm_num]
      rw [ENNReal.toReal_add (by split_ifs <;> simp) (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (PMF.apply_ne_top _ _)), ENNReal.toReal_mul]
      by_cases hk : k = k₀ <;> simp [hk]
    simp_rw [qotpEncryptChannel_def, hpr, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← smul_smul, ← Finset.smul_sum,
      ← qotpEncryptChannel_def, qotpEncryptChannel_uniformOfFintype_eq]
  have hsum (y : Fin 2 → Bool) : (fixedKeyBasisPOVM k₀ (0 : Fin 2)).densityProb
      (qotpEncryptChannel p (pureState (ket y))) true = if y 0 = false then 5 / 8 else 3 / 8 := by
    have h1 : (fixedKeyBasisPOVM k₀ (0 : Fin 2)).densityProb (1 : Op (Fin 2)) true = 2 := by
      rw [fixedKeyBasisPOVM, POVM.densityProb_basis_map, Finset.sum_filter]
      simpa [k₀, show (0 : Bool) = false from rfl] using congrArg (Nat.cast (R := ℝ)) (by decide :
        (Finset.univ.filter fun z : Fin 2 → Bool => z 0 = false).card = 2)
    have h4 : (2 ^ Fintype.card (Fin 2) : ℂ)⁻¹ • (1 : Op (Fin 2)) = (1 / 4 : ℝ) • 1 := by
      rw [Fintype.card_fin, ← Complex.coe_smul]
      exact congrArg (· • (1 : Op (Fin 2))) (by norm_num)
    rw [hdec, ← qotpEncryptChannel_pure, POVM.densityProb_add, POVM.densityProb_smul,
      POVM.densityProb_smul, densityProb_fixedKeyBasisPOVM_qotpEncryptChannel_pure,
      averageCiphertext_eq (isDensityMatrix_pureState (norm_ket y)), h4, POVM.densityProb_smul, h1]
    cases hy : y 0 <;> simp <;> norm_num
  have hadv : (Game.advantage ((fixedKeyBasisPOVM k₀ (0 : Fin 2)).measureDensity
      (qotpEncryptChannel p ρ₀) (isDensityMatrix_qotpEncryptChannel _ hdm₀))
      ((fixedKeyBasisPOVM k₀ (0 : Fin 2)).measureDensity (qotpEncryptChannel p ρ₁)
        (isDensityMatrix_qotpEncryptChannel _ hdm₁)) : ℝ) = 1 / 4 := by
    dsimp only [ρ₀, ρ₁]
    rw [Game.coe_advantage_measureDensity_eq, hsum, hsum]
    simp [show (0 : Bool) = false from rfl]
    norm_num
  exact ⟨by simpa using traceDistance_qotpEncryptChannel_le_of_closeTo hp hdm₀,
    (qotpEncryptChannel_indistinguishableWithin_of_closeTo (ι := fun _ => Fin 2) (fun _ => p)
      (fun _ => 1 / 4) (fun _ => hp) (fun _ => ρ₀) (fun _ => ρ₁) (fun _ => hdm₀)
      (fun _ => hdm₁) (fun _ (_ : Unit) _ => True)).mono (fun _ _ => by norm_num),
    by norm_num, hadv, Game.IndistinguishableWithin.not_of_lt 0 ()
      (fun _ => fixedKeyBasisPOVM k₀ 0) trivial (NNReal.coe_lt_coe.mp (by
        rw [hadv]
        norm_num))⟩

private example :
    let Φ : Matrix ((Fin 1 → Bool) × (Fin 1 → Bool)) ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ :=
      pureState (maxEntangled (Fin 1 → Bool))
    let Ψ := encryptWith (fun _ : Fin 1 => true, fun _ => false) Φ
    let hΦ : IsDensityMatrix Φ := isDensityMatrix_pureState norm_maxEntangled
    let hΨ : IsDensityMatrix Ψ := isDensityMatrix_encryptWith hΦ _
    partialTraceLeft Φ = partialTraceLeft Ψ ∧
      Game.IndistinguishableWithin
        (fun (M : ℕ → POVM Bool ((Fin 1 → Bool) × (Fin 1 → Bool))) n =>
          (M n).measureDensity (averageCiphertextWith Φ)
            (isDensityMatrix_averageCiphertextWith hΦ))
        (fun (M : ℕ → POVM Bool ((Fin 1 → Bool) × (Fin 1 → Bool))) n =>
          (M n).measureDensity (averageCiphertextWith Ψ)
            (isDensityMatrix_averageCiphertextWith hΨ))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      ¬ Game.IndistinguishableWithin
        (fun (M : ℕ → POVM Bool ((Fin 1 → Bool) × (Fin 1 → Bool))) n =>
          (M n).measureDensity Φ hΦ)
        (fun (M : ℕ → POVM Bool ((Fin 1 → Bool) × (Fin 1 → Bool))) n =>
          (M n).measureDensity Ψ hΨ)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro Φ Ψ hΦ hΨ
  have htr : partialTraceLeft Φ = partialTraceLeft Ψ := by
    simp only [Ψ, encryptWith_def]
    exact (partialTraceLeft_conj_unitary (pauliString_mem_unitaryGroup _ _) Φ).symm
  have hprobΦ : (twoTimeReusePOVM (0 : Fin 1)).densityProb Φ true = 1 := by
    rw [twoTimeReusePOVM, POVM.densityProb_basis_map, Finset.sum_filter]
    have he (z : (Fin 1 → Bool) × (Fin 1 → Bool)) : (if decide (z.1 0 = z.2 0) = true then
        (Φ z z).re else 0) = if z.1 = z.2 then (1 / 2 : ℝ) else 0 := by
      rw [show Φ = pureState (maxEntangled (Fin 1 → Bool)) from rfl, pureState_apply,
        maxEntangled_apply, show Fintype.card (Fin 1 → Bool) = 2 by decide]
      by_cases hz : z.1 = z.2
      · simp only [hz, ite_true, decide_true, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Complex.ofReal_re, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      · simp [hz]
    simp_rw [he, Finset.sum_ite]
    simp [(by decide :
      (Finset.univ.filter fun z : (Fin 1 → Bool) × (Fin 1 → Bool) => z.1 = z.2).card = 2)]
  have hprobΨ : (twoTimeReusePOVM (0 : Fin 1)).densityProb Ψ true = 0 := by
    rw [twoTimeReusePOVM, POVM.densityProb_basis_map, Finset.sum_filter]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : z.1 0 = z.2 0
    · have hne : z.1 + (fun _ => true) ≠ z.2 := fun h => by have := congrFun h 0; simp [hz] at this
      simp only [Ψ, encryptWith_def, Matrix.mul_apply, conjTranspose_kronecker, conjTranspose_one,
        kroneckerMap_apply, conjTranspose_pauliString_apply, pauliString_apply,
        Fintype.sum_prod_type, Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_zero, mul_one,
        Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        show Φ = pureState (maxEntangled (Fin 1 → Bool)) from rfl, pureState_apply,
        maxEntangled_apply, ite_eq_right fun h => absurd h hne]
      simp
    · simp [hz]
  refine ⟨htr, qotpWith_indistinguishableWithin (fun _ => Φ) (fun _ => Ψ) (fun _ => hΦ)
      (fun _ => hΨ) (fun _ => htr) (fun _ (_ : Unit) _ => True),
    Game.IndistinguishableWithin.not_of_lt 0 () (fun _ => twoTimeReusePOVM (0 : Fin 1)) trivial
      (NNReal.coe_lt_coe.mp (by
        rw [Game.coe_advantage_measureDensity_eq, hprobΦ, hprobΨ]
        norm_num))⟩

end Cslib.Crypto.Protocols.Quantum.OneTimePad
