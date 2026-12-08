/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.AdaptiveSigningSimulation
public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204SigningROM
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.CloseTo

/-!
# Concrete quantitative signing-simulation bounds for ML-DSA

This module packages the ML-DSA classical-ROM and quantum-XOF signing-simulation theorems in the
resource-indexed concrete security interface of `CslibFrontier.Crypto.Game.Concrete`:

* **Adaptive classical-ROM signing simulation (`Cslib.Crypto.Game.IndistinguishableWithin`)**:
  unconditional concrete statistical distance bounds indexed by `(S, H)` signing and direct-hash
  query budgets (`Cslib.Crypto.MLDSA.SigningHashWithin`) for fixed keys, uniform matrices with
  generic expanders, and uniform matrices with FIPS 204 SHAKE256 `sampleInBall` expansion. In all
  three classical-ROM models, signing uses independent ideal masks (`signingMaskLaw`), fixed
  caller-supplied short secrets `(s₁, s₂)`, uncompressed `(A, t)` public keys, and a lazy ROM on
  algebraic `(HighBits(w), msg)`.
* **Adaptive quantum-XOF signing simulation (`Cslib.Crypto.Game.IndistinguishableWithin`)**:
  concrete advantage bound indexed by `(S, qH)` classical signing and coherent XOF query budgets
  (`Cslib.Crypto.MLDSA.FIPS204.QuantumSigningWithin`) comparing the fresh-expansion hybrid
  `freshExpansionGame` (fresh independent Algorithm 34 expansion bytes per signing call/nonce) and
  the public-pair simulator `quantumPublicPairGame`, both scoring `newDigestWin` (fresh-digest
  forgery) only.

## Main definitions

* `Cslib.Crypto.MLDSA.SigningHashWithin`: `(S, H)` signing and direct-hash query predicate.
* `Cslib.Crypto.MLDSA.fixedSigningRealGame`, `Cslib.Crypto.MLDSA.fixedSigningSimGame`: fixed-key
  real and simulated adaptive signing-ROM experiments.
* `Cslib.Crypto.MLDSA.fixedSigningError`: concrete fixed-matrix simulation advantage bound.
* `Cslib.Crypto.MLDSA.FIPS204.uniformSigningRealGame`,
  `Cslib.Crypto.MLDSA.FIPS204.uniformSigningSimGame`: uniform-matrix adaptive signing-ROM
  experiments with generic challenge expansion.
* `Cslib.Crypto.MLDSA.FIPS204.fipsSigningRealGame`,
  `Cslib.Crypto.MLDSA.FIPS204.fipsSigningSimGame`: uniform-matrix, ideal-mask adaptive
  signing-ROM experiments with FIPS 204 SHAKE256 `sampleInBall` expansion.
* `Cslib.Crypto.MLDSA.FIPS204.signingSimError`: concrete square-root commitment-box bound in `ℝ≥0`.
* `Cslib.Crypto.MLDSA.FIPS204.signingSimRationalError`: explicit `noncomputable` rational upper
  bound (with power-of-two denominator) on `signingSimError`.
* `Cslib.Crypto.MLDSA.FIPS204.QuantumSigningWithin`: `(S, qH)` classical-signing and coherent-XOF
  query predicate.
* `Cslib.Crypto.MLDSA.FIPS204.quantumPublicPairGame`: public-pair simulated quantum-XOF game
  scoring `newDigestWin`.

## Main results

* `Cslib.Crypto.MLDSA.fixedSigning_indistinguishableWithin`: concrete fixed-key ROM signing
  simulation bound.
* `Cslib.Crypto.MLDSA.FIPS204.signingSimError_le_rational`: rational upper bound on
  `signingSimError` with power-of-two denominator.
* `Cslib.Crypto.MLDSA.FIPS204.uniformSigning_indistinguishableWithin`: concrete uniform-matrix ROM
  signing simulation bound.
* `Cslib.Crypto.MLDSA.FIPS204.fipsSigning_indistinguishableWithin`: concrete ideal-mask ROM signing
  simulation bound with SHAKE256 `sampleInBall` challenge expansion.
* `Cslib.Crypto.MLDSA.FIPS204.fipsSigning_indistinguishableWithin_rational`: rational relaxation of
  `fipsSigning_indistinguishableWithin`.
* `Cslib.Crypto.MLDSA.FIPS204.quantumSigning_indistinguishableWithin`: concrete adaptive
  quantum-XOF fresh-expansion signing simulation bound on `newDigestWin`.

## References

* [National Institute of Standards and Technology, *Module-Lattice-Based Digital Signature
  Standard*][NISTFIPS204]
* [S. Bai et al., *CRYSTALS-Dilithium: Algorithm Specifications and Supporting
  Documentation*, Version 3.1][BaiEtAl2021Dilithium]
-/

public section

namespace Cslib.Crypto.MLDSA

open Cslib.OracleComp Cslib.Probability Cslib.Crypto.Protocols.ROMSignature
open scoped ENNReal NNReal

/-! ### Query-bounded adaptive classical-ROM signing simulation -/

/-- Query-budget admissibility predicate `(S, H)` for adaptive signing-ROM distinguishers:
at most `r.1` signing oracle calls and `r.2` direct commitment-hash queries for every key. -/
@[expose] def SigningHashWithin (P : Params) (Digest : Type) (_n : ℕ) (r : ℕ × ℕ)
    (forger : PublicKey P → OracleComp (SigningROMSpec P Digest) Bool) : Prop :=
  (∀ pk, IsCostBounded signingCost (forger pk) r.1) ∧
    (∀ pk, IsCostBounded hashCost (forger pk) r.2)

/-- Fixed-key real adaptive signing-ROM experiment returning the forger's Boolean output. -/
@[expose] noncomputable def fixedSigningRealGame (P : Params) (d ω K : ℕ) (hγ : 0 < P.γ₁)
    {Digest : Type} (dist : PMF Digest) (expand : Digest → Fin P.n → ZMod P.q)
    (sk : SecretKey P) (forger : PublicKey P → OracleComp (SigningROMSpec P Digest) Bool)
    (_n : ℕ) : Game :=
  (runBoundedSigningROM P false d ω K hγ dist expand sk (forger sk.publicKey)).map Prod.fst

/-- Fixed-key simulated adaptive signing-ROM experiment using only the public key. -/
@[expose] noncomputable def fixedSigningSimGame (P : Params) (d ω K : ℕ) (hβ : P.β < P.γ₁)
    {Digest : Type} (dist : PMF Digest) (expand : Digest → Fin P.n → ZMod P.q)
    (pk : PublicKey P) (forger : PublicKey P → OracleComp (SigningROMSpec P Digest) Bool)
    (_n : ℕ) : Game :=
  (runAcceptedSigningROM P K dist
    (fun c => simulateFreshSigningAttempt P d ω hβ pk (expand c)) (forger pk)).map Prod.fst

/-- Concrete fixed-matrix adaptive signing-simulation advantage bound in `ℝ≥0`. -/
@[expose] noncomputable def fixedSigningError (P : Params) (hγ : 0 < P.γ₁)
    (A : Matrix (Fin P.k) (Fin P.ℓ) (Fin P.n → ZMod P.q)) (K S H : ℕ) : ℝ≥0 :=
  ((2 * (S * K) * H + (S * K).choose 2 : ℕ) : ℝ≥0) *
    (commitmentGuessProbability P hγ A).toNNReal

private theorem commitmentGuessProbability_ne_top (P : Params) (hγ : 0 < P.γ₁)
    (A : Matrix (Fin P.k) (Fin P.ℓ) (Fin P.n → ZMod P.q)) :
    commitmentGuessProbability P hγ A ≠ ⊤ := by
  have hle : commitmentGuessProbability P hγ A ≤ 1 := by
    unfold commitmentGuessProbability
    exact iSup_le fun w => PMF.coe_le_one _ w
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

/-- **Concrete fixed-key ROM signing simulation.** Within `(S, H)` signing and direct-hash
queries, the real ideal-mask signer and public simulator are `fixedSigningError`-close. -/
theorem fixedSigning_indistinguishableWithin (P : Params) (hP : P.Valid) (hq : 2 * P.γ₁ < P.q)
    (hβ : P.β < P.γ₁) (d ω K : ℕ) {Digest : Type} (dist : PMF Digest)
    (expand : Digest → Fin P.n → ZMod P.q) (sk : SecretKey P)
    (hs₁ : ∀ i j, |(sk.s₁ i j).valMinAbs| ≤ P.η)
    (hs₂ : ∀ i j, |(sk.s₂ i j).valMinAbs| ≤ P.η) (hc : ∀ c, InBall P.τ (expand c)) :
    Game.IndistinguishableWithin
      (fixedSigningRealGame P d ω K (by lia) dist expand sk)
      (fixedSigningSimGame P d ω K hβ dist expand sk.publicKey)
      (SigningHashWithin P Digest)
      (fun _ r => fixedSigningError P (by lia) sk.A K r.1 r.2) := by
  intro _ r forger hw
  rw [← ENNReal.coe_le_coe]
  have hclose := closeTo_runBoundedSigningROM_simulate P hP hq hβ d ω K dist expand sk
    hs₁ hs₂ hc (hw.1 sk.publicKey) (hw.2 sk.publicKey)
  rw [Game.closeTo_iff_coe_advantage_le] at hclose
  refine hclose.trans_eq ?_
  simp only [fixedSigningError, ENNReal.coe_mul, ENNReal.coe_natCast,
    ENNReal.coe_toNNReal (commitmentGuessProbability_ne_top P (by lia) sk.A)]

namespace FIPS204

/-- Uniform-matrix real adaptive signing-ROM game at FIPS parameter level `s`. -/
@[expose] noncomputable def uniformSigningRealGame (s : Level) (d ω K : ℕ) {Digest : Type}
    (dist : PMF Digest) (expand : Digest → Poly)
    (s₁ : Fin s.params.ℓ → Poly) (s₂ : Fin s.params.k → Poly)
    (forger : PublicKey s.params → OracleComp (SigningROMSpec s.params Digest) Bool)
    (_n : ℕ) : Game :=
  (PMF.uniformOfFintype (PublicMatrix s)).bind fun A =>
    let sk : SecretKey s.params := ⟨A, s₁, s₂⟩
    (runBoundedSigningROM s.params false d ω K (by cases s <;> decide)
      dist expand sk (forger sk.publicKey)).map Prod.fst

/-- Uniform-matrix simulated adaptive signing-ROM game at FIPS parameter level `s`. -/
@[expose] noncomputable def uniformSigningSimGame (s : Level) (d ω K : ℕ) {Digest : Type}
    (dist : PMF Digest) (expand : Digest → Poly)
    (s₁ : Fin s.params.ℓ → Poly) (s₂ : Fin s.params.k → Poly)
    (forger : PublicKey s.params → OracleComp (SigningROMSpec s.params Digest) Bool)
    (_n : ℕ) : Game :=
  (PMF.uniformOfFintype (PublicMatrix s)).bind fun A =>
    let pk := (SecretKey.mk A s₁ s₂ : SecretKey s.params).publicKey
    (runAcceptedSigningROM s.params K dist
      (fun c => simulateFreshSigningAttempt s.params d ω (by cases s <;> decide) pk (expand c))
      (forger pk)).map Prod.fst

/-- Real adaptive signing-ROM game with FIPS 204 SHAKE256 `sampleInBall` expansion. -/
@[expose] noncomputable def fipsSigningRealGame (s : Level)
    (s₁ : Fin s.params.ℓ → Poly) (s₂ : Fin s.params.k → Poly)
    (forger : PublicKey s.params →
      OracleComp (SigningROMSpec s.params (FixedBytes (digestBytes s))) Bool)
    (_n : ℕ) : Game :=
  (PMF.uniformOfFintype (PublicMatrix s)).bind fun A =>
    let sk : SecretKey s.params := ⟨A, s₁, s₂⟩
    (runPartialSigningROM s.params 13 (hintLimit s) 814 (by cases s <;> decide)
      (PMF.uniformOfFintype (FixedBytes (digestBytes s)))
      (fun c : FixedBytes (digestBytes s) => sampleInBall s c.toList)
      sk (forger sk.publicKey)).map Prod.fst

/-- Simulated adaptive signing-ROM game matching `fipsSigningRealGame`. -/
@[expose] noncomputable def fipsSigningSimGame (s : Level)
    (s₁ : Fin s.params.ℓ → Poly) (s₂ : Fin s.params.k → Poly)
    (forger : PublicKey s.params →
      OracleComp (SigningROMSpec s.params (FixedBytes (digestBytes s))) Bool)
    (_n : ℕ) : Game :=
  (PMF.uniformOfFintype (PublicMatrix s)).bind fun A =>
    let pk := (SecretKey.mk A s₁ s₂ : SecretKey s.params).publicKey
    (simulatePartialSigningROM s.params 13 (hintLimit s) 814 (by cases s <;> decide)
      (PMF.uniformOfFintype (FixedBytes (digestBytes s)))
      (fun c : FixedBytes (digestBytes s) => sampleInBall s c.toList)
      pk (forger pk)).map Prod.fst

/-- Concrete square-root commitment-box signing-simulation bound in `ℝ≥0`. -/
@[expose] noncomputable def signingSimError (s : Level) (K S H : ℕ) : ℝ≥0 :=
  ((2 * (S * K) * H + (S * K).choose 2 : ℕ) : ℝ≥0) *
    ((11 / 10 : ℝ) / Real.sqrt (2 ^ s.commitmentBoxBits)).toNNReal

/-- Explicit rational upper bound (with power-of-two denominator) on `signingSimError`. -/
@[expose] noncomputable def signingSimRationalError (s : Level) (K S H : ℕ) : ℝ≥0 :=
  ((2 * (S * K) * H + (S * K).choose 2 : ℕ) : ℝ≥0) *
    ((11 / 10 : ℝ≥0) / (2 : ℝ≥0) ^ (s.commitmentBoxBits / 2))

/-- The square-root error is bounded above by the explicit `noncomputable` rational bound
`signingSimRationalError` (with denominator `(2 : ℝ≥0) ^ (s.commitmentBoxBits / 2)`). -/
theorem signingSimError_le_rational (s : Level) (K S H : ℕ) :
    signingSimError s K S H ≤ signingSimRationalError s K S H := by
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [Real.toNNReal_le_iff_le_coe]
  have hsqrt : (2 : ℝ) ^ (s.commitmentBoxBits / 2) ≤ Real.sqrt ((2 : ℝ) ^ s.commitmentBoxBits) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  push_cast
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt

/-- **Concrete uniform-matrix ROM signing simulation.** Within `(S, H)` signing and direct-hash
queries, the real and simulated uniform-matrix signing experiments—using a uniform matrix `A`,
independent ideal masks (`signingMaskLaw`), and fixed caller-supplied short secrets
`(s₁, s₂)`—are `signingSimError`-close. -/
theorem uniformSigning_indistinguishableWithin (s : Level) (d ω K : ℕ) {Digest : Type}
    (dist : PMF Digest) (expand : Digest → Poly)
    (hc : ∀ c, InBall s.params.τ (expand c))
    (s₁ : Fin s.params.ℓ → Poly) (s₂ : Fin s.params.k → Poly)
    (hs₁ : ∀ i j, |(s₁ i j).valMinAbs| ≤ s.params.η)
    (hs₂ : ∀ i j, |(s₂ i j).valMinAbs| ≤ s.params.η) :
    Game.IndistinguishableWithin
      (uniformSigningRealGame s d ω K dist expand s₁ s₂)
      (uniformSigningSimGame s d ω K dist expand s₁ s₂)
      (SigningHashWithin s.params Digest)
      (fun _ r => signingSimError s K r.1 r.2) := by
  intro _ r forger hw
  rw [← ENNReal.coe_le_coe]
  have hclose := closeTo_simulateSigning_uniformMatrix s d ω K dist expand hc s₁ s₂ hs₁ hs₂
    forger hw.1 hw.2
  rw [Game.closeTo_iff_coe_advantage_le] at hclose
  refine hclose.trans_eq ?_
  simp only [signingSimError, ENNReal.coe_mul, ENNReal.coe_natCast]
  rfl

/-- **Concrete FIPS 204 ROM signing simulation.** Within `(S, H)` signing and direct-hash
queries, `fipsSigningRealGame` and `fipsSigningSimGame` are `signingSimError`-close (`814`
attempts). Here `fipsSigningRealGame` uses independent ideal masks (`signingMaskLaw`), a uniform
matrix `A` (not `ExpandA`), fixed caller-supplied short secrets `(s₁, s₂)` (not `ExpandS`),
uncompressed `(A, t)` keys, and a classical lazy ROM on algebraic `(HighBits(w), msg)` where only
challenge expansion uses SHAKE256 `sampleInBall`. -/
theorem fipsSigning_indistinguishableWithin (s : Level)
    (s₁ : Fin s.params.ℓ → Poly) (s₂ : Fin s.params.k → Poly)
    (hs₁ : ∀ i j, |(s₁ i j).valMinAbs| ≤ s.params.η)
    (hs₂ : ∀ i j, |(s₂ i j).valMinAbs| ≤ s.params.η) :
    Game.IndistinguishableWithin
      (fipsSigningRealGame s s₁ s₂)
      (fipsSigningSimGame s s₁ s₂)
      (SigningHashWithin s.params (FixedBytes (digestBytes s)))
      (fun _ r => signingSimError s 814 r.1 r.2) := by
  intro _ r forger hw
  rw [← ENNReal.coe_le_coe]
  have hclose := closeTo_simulateSigning_sampleInBall s s₁ s₂ hs₁ hs₂ forger hw.1 hw.2
  rw [Game.closeTo_iff_coe_advantage_le] at hclose
  refine hclose.trans_eq ?_
  simp only [signingSimError, ENNReal.coe_mul, ENNReal.coe_natCast]
  rfl

/-- Explicit `noncomputable` rational relaxation (with power-of-two denominator) of
`fipsSigning_indistinguishableWithin`. -/
theorem fipsSigning_indistinguishableWithin_rational (s : Level)
    (s₁ : Fin s.params.ℓ → Poly) (s₂ : Fin s.params.k → Poly)
    (hs₁ : ∀ i j, |(s₁ i j).valMinAbs| ≤ s.params.η)
    (hs₂ : ∀ i j, |(s₂ i j).valMinAbs| ≤ s.params.η) :
    Game.IndistinguishableWithin
      (fipsSigningRealGame s s₁ s₂)
      (fipsSigningSimGame s s₁ s₂)
      (SigningHashWithin s.params (FixedBytes (digestBytes s)))
      (fun _ r => signingSimRationalError s 814 r.1 r.2) :=
  (fipsSigning_indistinguishableWithin s s₁ s₂ hs₁ hs₂).mono
    fun _ r => signingSimError_le_rational s 814 r.1 r.2

/-! ### Query-bounded adaptive quantum-XOF signing simulation -/

/-- Query-budget admissibility predicate `(S, qH)` for adaptive quantum-XOF signing forgers. -/
@[expose] def QuantumSigningWithin (_n : ℕ) (r : ℕ × ℕ) (C : QuantumSigningForger) : Prop :=
  C.SigningCallsLe r.1 ∧ C.XofCallsLe r.2

/-- Simulated public-pair quantum-XOF forgery game matching `freshExpansionGame`. -/
@[expose] noncomputable def quantumPublicPairGame (s : Level) (base : Xofs) (a b : ℕ)
    (C : QuantumSigningForger) (_n : ℕ) : Game :=
  (base.uniformPrefixes a b).bind fun H =>
    H.fullPairExperiment s fun rho pair =>
      (C.publicPairSigning s H rho pair).map (·.trial.newDigestWin)

/-- **Concrete adaptive quantum-XOF signing simulation.** Within `(n, qH)` classical signing and
coherent XOF calls, the fresh-expansion hybrid `freshExpansionGame` (sampling fresh independent
Algorithm 34 expansion bytes per signing call/nonce) and the simulated `quantumPublicPairGame`
(both scoring `newDigestWin`, i.e., fresh-digest forgery only) are `adaptiveSigningLoss`-close. -/
theorem quantumSigning_indistinguishableWithin (s : Level) (base : Xofs) {a b : ℕ}
    (ha : s.commitmentInputBits ≤ a) (hb : digestBytes s ≤ b) :
    Game.IndistinguishableWithin
      (fun C _ => C.freshExpansionGame s base a b)
      (quantumPublicPairGame s base a b)
      QuantumSigningWithin
      (fun _ r => (QuantumSigningForger.adaptiveSigningLoss s base a b r.1 r.2).toNNReal) := by
  intro _ r C hw
  have hgap := C.abs_freshExpansionGame_sub_publicPairSigning_le s base ha hb hw.1 hw.2
  have hcoe : (Game.advantage (C.freshExpansionGame s base a b)
      (quantumPublicPairGame s base a b C 0) : ℝ) ≤
      QuantumSigningForger.adaptiveSigningLoss s base a b r.1 r.2 := by
    simpa only [Game.coe_advantage, quantumPublicPairGame] using hgap
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((abs_nonneg _).trans hgap)]
  exact hcoe

end FIPS204

end Cslib.Crypto.MLDSA
