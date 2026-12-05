/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.AdaptiveSigningSimulation
public import CslibFrontier.Crypto.Computational.MLDSA.CompressedKeyOnly
public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204SigningROM
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order

/-!
# Concrete quantitative security bounds for ML-DSA

This module packages the ML-DSA signing-simulation and key-only theorems in the
resource-indexed concrete security interface of `CslibFrontier.Crypto.Game.Concrete`:

* **Adaptive ROM signing simulation (`Cslib.Crypto.Game.IndistinguishableWithin`)**: unconditional
  concrete statistical distance bounds indexed by `(S, H)` signing and direct-hash query budgets
  (`Cslib.Crypto.MLDSA.SigningHashWithin`) for fixed keys
  (`Cslib.Crypto.MLDSA.fixedSigning_indistinguishableWithin`), uniform-matrix generic expanders
  (`Cslib.Crypto.MLDSA.FIPS204.uniformSigning_indistinguishableWithin`), and FIPS 204 SHAKE256
  challenge expansion (`Cslib.Crypto.MLDSA.FIPS204.fipsSigning_indistinguishableWithin`,
  `Cslib.Crypto.MLDSA.FIPS204.fipsSigning_indistinguishableWithin_dyadic`), as well as the
  adaptive quantum-XOF signing hop
  (`Cslib.Crypto.MLDSA.FIPS204.quantumSigning_indistinguishableWithin`).
* **Conditional concrete key-only reductions (`Cslib.Crypto.Game.SuccWithin`)**: reduction step
  helpers transferring concrete Module-LWE and self-target Module-SIS assumptions to uncompressed
  (`Cslib.Crypto.MLDSA.koaGame_succWithin_of_reduction_le`) and compressed
  (`Cslib.Crypto.MLDSA.compressedKoaGame_succWithin_of_reduction_le`) key-only forgery games.

Unlike the unconditional ROM query bounds (which hold against computationally unbounded adversaries
within the query budget `(S, H)`), the key-only `SuccWithin` lemmas are conditional reduction steps
that do not independently certify PPT or time complexity bounds on `forgeryDistinguisher` or
`selfTargetReduction`.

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

/-- Explicit dyadic rational upper bound on `signingSimError`. -/
@[expose] noncomputable def signingSimDyadicError (s : Level) (K S H : ℕ) : ℝ≥0 :=
  ((2 * (S * K) * H + (S * K).choose 2 : ℕ) : ℝ≥0) *
    ((11 / 10 : ℝ≥0) / (2 : ℝ≥0) ^ (s.commitmentBoxBits / 2))

/-- The irrational square-root error is bounded above by the computable dyadic bound. -/
theorem signingSimError_le_dyadic (s : Level) (K S H : ℕ) :
    signingSimError s K S H ≤ signingSimDyadicError s K S H := by
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [Real.toNNReal_le_iff_le_coe]
  have hsqrt : (2 : ℝ) ^ (s.commitmentBoxBits / 2) ≤ Real.sqrt ((2 : ℝ) ^ s.commitmentBoxBits) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  push_cast
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt

/-- **Concrete uniform-matrix ROM signing simulation.** Within `(S, H)` queries, the real and
simulated uniform-matrix signing experiments are `signingSimError`-close. -/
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

/-- **Concrete FIPS 204 ROM signing simulation.** Within `(S, H)` queries, the real SHAKE256
signing experiment (`814` attempts) and its public simulator are `signingSimError`-close. -/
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

/-- Computable dyadic rational relaxation of `fipsSigning_indistinguishableWithin`. -/
theorem fipsSigning_indistinguishableWithin_dyadic (s : Level)
    (s₁ : Fin s.params.ℓ → Poly) (s₂ : Fin s.params.k → Poly)
    (hs₁ : ∀ i j, |(s₁ i j).valMinAbs| ≤ s.params.η)
    (hs₂ : ∀ i j, |(s₂ i j).valMinAbs| ≤ s.params.η) :
    Game.IndistinguishableWithin
      (fipsSigningRealGame s s₁ s₂)
      (fipsSigningSimGame s s₁ s₂)
      (SigningHashWithin s.params (FixedBytes (digestBytes s)))
      (fun _ r => signingSimDyadicError s 814 r.1 r.2) :=
  (fipsSigning_indistinguishableWithin s s₁ s₂ hs₁ hs₂).mono
    fun _ r => signingSimError_le_dyadic s 814 r.1 r.2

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

/-- **Concrete adaptive quantum-XOF signing simulation.** Within `(n, qH)` signing and XOF calls,
the native private-expansion and public-pair games are `adaptiveSigningLoss`-close. -/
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

/-! ### Conditional concrete key-only reduction step helpers -/

/-- **Conditional concrete reduction step helper (uncompressed key-only security).** Given an
assumed concrete Module-LWE bound `εLWE` on `forgeryDistinguisher` and an assumed concrete
self-target Module-SIS bound `εST` on `selfTargetReduction`, transfers their sum to `koaGame`
(per #5285 and #11120). This does not establish PPT or cost bounds on either reduced adversary. -/
theorem koaGame_succWithin_of_reduction_le (P : Params) (hP : P.Valid) [NeZero P.q]
    (secret : PMF (ZMod P.q)) (H : Hash P)
    {Resource MLWEResource SelfTargetResource : Type*}
    {Within : ℕ → Resource → (PublicKey P → ProbComp (List Bool × Signature P)) → Prop}
    {MLWEWithin : ℕ → MLWEResource →
      (Matrix (Fin P.k) (Fin P.ℓ) (Fin P.n → ZMod P.q) →
        (Fin P.k → Fin P.n → ZMod P.q) → ProbComp Bool) → Prop}
    {SelfTargetWithin : ℕ → SelfTargetResource →
      (PublicKey P → ProbComp (SelfTargetCandidate P)) → Prop}
    {εLWE : ℕ → MLWEResource → ℝ≥0} {εST : ℕ → SelfTargetResource → ℝ≥0}
    (mapLWE : ℕ → Resource → MLWEResource) (mapST : ℕ → Resource → SelfTargetResource)
    (hLWE : Game.IndistinguishableWithin
      (fun adv _ => ModuleLWE.realGame
        (PMF.pi fun _ : Fin P.ℓ => PMF.pi fun _ : Fin P.n => secret)
        (PMF.pi fun _ : Fin P.k => PMF.pi fun _ : Fin P.n => secret) adv)
      (fun adv _ => ModuleLWE.randomGame adv) MLWEWithin εLWE)
    (hST : Game.SuccWithin
      (fun B _ => selfTargetGame P (uniformKeyLaw P) (selfTargetHash P H) (max P.γ₁ P.γ₂) B)
      SelfTargetWithin εST)
    (hWithinLWE : ∀ n r adv, Within n r adv →
      MLWEWithin n (mapLWE n r) (forgeryDistinguisher P H adv))
    (hWithinST : ∀ n r adv, Within n r adv →
      SelfTargetWithin n (mapST n r) (selfTargetReduction P adv)) :
    Game.SuccWithin (fun adv _ => koaGame P (keyLaw P secret) H adv) Within
      (fun n r => εLWE n (mapLWE n r) + εST n (mapST n r)) := by
  intro n r adv hw
  have hle := succProbability_koaGame_le hP secret H adv
  have hlwe := hLWE n (mapLWE n r) (forgeryDistinguisher P H adv) (hWithinLWE n r adv hw)
  have hst := hST n (mapST n r) (selfTargetReduction P adv) (hWithinST n r adv hw)
  exact hle.trans (add_le_add hlwe hst)

/-- **Conditional concrete reduction step helper (compressed key-only security).** Given an
assumed concrete Module-LWE bound `εLWE` on `compressedForgeryDistinguisher` and an assumed
concrete self-target Module-SIS bound `εST` on `compressedSelfTargetReduction`, transfers their
sum to `compressedKoaGame` (per #5285 and #11120). This does not certify PPT or cost bounds on
either reduced adversary. -/
theorem compressedKoaGame_succWithin_of_reduction_le (P : Params) (hP : P.Valid)
    (hγq : 4 * P.γ₂ < P.q) [NeZero P.q] {d : ℕ} (hd : 0 < d)
    (secret : PMF (ZMod P.q)) (H : Hash P)
    {Resource MLWEResource SelfTargetResource : Type*}
    {Within : ℕ → Resource → (PublicKey P → ProbComp (List Bool × CompressedSignature P)) → Prop}
    {MLWEWithin : ℕ → MLWEResource →
      (Matrix (Fin P.k) (Fin P.ℓ) (Fin P.n → ZMod P.q) →
        (Fin P.k → Fin P.n → ZMod P.q) → ProbComp Bool) → Prop}
    {SelfTargetWithin : ℕ → SelfTargetResource →
      (PublicKey P → ProbComp (SelfTargetCandidate P)) → Prop}
    {εLWE : ℕ → MLWEResource → ℝ≥0} {εST : ℕ → SelfTargetResource → ℝ≥0}
    (mapLWE : ℕ → Resource → MLWEResource) (mapST : ℕ → Resource → SelfTargetResource)
    (hLWE : Game.IndistinguishableWithin
      (fun adv _ => ModuleLWE.realGame
        (PMF.pi fun _ : Fin P.ℓ => PMF.pi fun _ : Fin P.n => secret)
        (PMF.pi fun _ : Fin P.k => PMF.pi fun _ : Fin P.n => secret) adv)
      (fun adv _ => ModuleLWE.randomGame adv) MLWEWithin εLWE)
    (hST : Game.SuccWithin
      (fun B _ => selfTargetGame P (uniformKeyLaw P) (selfTargetHash P H)
        (compressedSelfTargetRadius P d) B)
      SelfTargetWithin εST)
    (hWithinLWE : ∀ n r adv, Within n r adv →
      MLWEWithin n (mapLWE n r) (compressedForgeryDistinguisher P d H adv))
    (hWithinST : ∀ n r adv, Within n r adv →
      SelfTargetWithin n (mapST n r) (compressedSelfTargetReduction P d adv)) :
    Game.SuccWithin (fun adv _ => compressedKoaGame P d (keyLaw P secret) H adv) Within
      (fun n r => εLWE n (mapLWE n r) + εST n (mapST n r)) := by
  intro n r adv hw
  have hle := succProbability_compressedKoaGame_le hP hγq hd secret H adv
  have hlwe := hLWE n (mapLWE n r) (compressedForgeryDistinguisher P d H adv)
    (hWithinLWE n r adv hw)
  have hst := hST n (mapST n r) (compressedSelfTargetReduction P d adv)
    (hWithinST n r adv hw)
  exact hle.trans (add_le_add hlwe hst)

end Cslib.Crypto.MLDSA
