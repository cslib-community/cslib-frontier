/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.MLDSA.Concrete

/-!
# Concrete quantitative ML-DSA signing-simulation checks

Instantiations of `CslibFrontier.Crypto.Computational.MLDSA.Concrete`:

* Rational power-of-two-denominator upper bounds on `signingSimError` for FIPS 204 signing
  simulation at `mlDSA44`, `mlDSA65`, and `mlDSA87` (`S = 2^20`, `H = 2^60`), plus `0`-error
  simulation under `S = 0` and concrete `H = 2^60`.
* Fixed-key signing-simulation instantiation for `Params.mldsa44`.
* Non-zero `(1, 1)` query witness for `SigningHashWithin` (`oneSignOneHashForger`) and
  uniform-matrix signing-simulation instantiation.
* Non-zero `(1, 1)` witness for `QuantumSigningWithin` (`oneSignOneXofQuantumForger`) and a
  concrete ML-DSA-44 corollary of `quantumSigning_indistinguishableWithin` via
  `adaptiveSigningLoss_le_mean_sqrt` and `mean_sqrt_commitmentGuessProbability_le`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteMLDSA

open Cslib Cslib.Crypto Cslib.Crypto.MLDSA Cslib.Crypto.MLDSA.FIPS204 Cslib.OracleComp
  Cslib.Probability Cslib.Crypto.Protocols.ROMSignature
open scoped NNReal

private theorem rational_bound_of_exp {s : Level} {K S H k m : ℕ}
    (hcoef : (2 * (S * K) * H + (S * K).choose 2) * 11 ≤ 10 * 2 ^ k)
    (hexp : m + k ≤ s.commitmentBoxBits / 2) :
    signingSimRationalError s K S H ≤ (2⁻¹ : ℝ≥0) ^ m := by
  let c := 2 * (S * K) * H + (S * K).choose 2
  have h10 : (c : ℝ≥0) * (11 / 10 : ℝ≥0) ≤ (2 : ℝ≥0) ^ k := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have hq : (c : ℝ) * 11 ≤ 10 * (2 : ℝ) ^ k := by exact_mod_cast hcoef
    linarith
  calc
    signingSimRationalError s K S H =
        ((c : ℝ≥0) * (11 / 10 : ℝ≥0)) / (2 : ℝ≥0) ^ (s.commitmentBoxBits / 2) :=
      (mul_div_assoc _ _ _).symm
    _ ≤ (2 : ℝ≥0) ^ k / (2 : ℝ≥0) ^ (s.commitmentBoxBits / 2) :=
      div_le_div_of_nonneg_right h10 zero_le
    _ ≤ (2 : ℝ≥0) ^ k / (2 : ℝ≥0) ^ (m + k) := by
        refine div_le_div_of_nonneg_left zero_le (by positivity) ?_
        exact pow_le_pow_right₀ (by norm_num) hexp
    _ = (2⁻¹ : ℝ≥0) ^ m := by
        rw [pow_add, mul_comm ((2 : ℝ≥0) ^ m) ((2 : ℝ≥0) ^ k), div_mul_eq_div_div,
          div_self (by positivity), one_div, inv_pow]

private theorem coef_bound_abs {p10 p20 p30 p60 p90 p91 p95 : ℕ}
    (h10 : 814 ≤ p10) (hp30 : p20 * p10 = p30) (hp60 : p30 * p30 = p60)
    (hp90 : p30 * p60 = p90) (hp91 : 2 * p90 = p91) (h60_91 : p60 ≤ p91)
    (hp95 : 16 * p91 = p95) :
    (2 * (p20 * 814) * p60 + (p20 * 814).choose 2) * 11 ≤ 10 * p95 := by
  have h1 : p20 * 814 ≤ p30 := (Nat.mul_le_mul_left p20 h10).trans_eq hp30
  have h2 : (p20 * 814).choose 2 ≤ p60 := by
    calc
      (p20 * 814).choose 2 ≤ (p20 * 814) * (p20 * 814) := by
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
      _ ≤ p30 * p30 := Nat.mul_le_mul h1 h1
      _ = p60 := hp60
  have h3 : 2 * (p20 * 814) * p60 ≤ p91 := by
    calc
      2 * (p20 * 814) * p60 ≤ 2 * p30 * p60 :=
        Nat.mul_le_mul_right p60 (Nat.mul_le_mul_left 2 h1)
      _ = 2 * (p30 * p60) := mul_assoc 2 p30 p60
      _ = p91 := by rw [hp90, hp91]
  have h4 : (2 * (p20 * 814) * p60 + (p20 * 814).choose 2) * 11 ≤ (p91 + p91) * 11 :=
    Nat.mul_le_mul_right 11 (Nat.add_le_add h3 (h2.trans h60_91))
  omega

private theorem sample_coef_bound :
    (2 * ((2 ^ 20) * 814) * (2 ^ 60) + ((2 ^ 20) * 814).choose 2) * 11 ≤ 10 * 2 ^ 95 :=
  coef_bound_abs (p10 := 2 ^ 10) (p20 := 2 ^ 20) (p30 := 2 ^ 30) (p60 := 2 ^ 60)
    (p90 := 2 ^ 90) (p91 := 2 ^ 91) (p95 := 2 ^ 95)
    (by decide) (by rw [← Nat.pow_add]) (by rw [← Nat.pow_add]) (by rw [← Nat.pow_add])
    (by rw [Nat.mul_comm, ← Nat.pow_succ]) (Nat.pow_le_pow_right (by decide) (by decide))
    (by rw [show (16 : ℕ) = 2 ^ 4 by rfl, ← Nat.pow_add])

private theorem mldsa44_rational_bound :
    signingSimRationalError .mlDSA44 814 (2 ^ 20) (2 ^ 60) ≤ (2⁻¹ : ℝ≥0) ^ 135 :=
  rational_bound_of_exp sample_coef_bound (by decide)

private theorem mldsa65_rational_bound :
    signingSimRationalError .mlDSA65 814 (2 ^ 20) (2 ^ 60) ≤ (2⁻¹ : ℝ≥0) ^ 545 :=
  rational_bound_of_exp sample_coef_bound (by decide)

private theorem mldsa87_rational_bound :
    signingSimRationalError .mlDSA87 814 (2 ^ 20) (2 ^ 60) ≤ (2⁻¹ : ℝ≥0) ^ 802 :=
  rational_bound_of_exp sample_coef_bound (by decide)

private theorem fipsSigning_of_rational_le (s : Level) {m : ℕ}
    (hb : signingSimRationalError s 814 (2 ^ 20) (2 ^ 60) ≤ (2⁻¹ : ℝ≥0) ^ m)
    (s₁ : Fin s.params.ℓ → Poly) (s₂ : Fin s.params.k → Poly)
    (hs₁ : ∀ i j, |(s₁ i j).valMinAbs| ≤ s.params.η)
    (hs₂ : ∀ i j, |(s₂ i j).valMinAbs| ≤ s.params.η) :
    Game.IndistinguishableWithin
      (fipsSigningRealGame s s₁ s₂)
      (fipsSigningSimGame s s₁ s₂)
      (fun n (_ : Unit) forger =>
        SigningHashWithin s.params (FixedBytes (digestBytes s)) n (2 ^ 20, 2 ^ 60) forger)
      (fun _ _ => (2⁻¹ : ℝ≥0) ^ m) := by
  have h := (fipsSigning_indistinguishableWithin_rational s s₁ s₂ hs₁ hs₂).of_within
    (TargetWithin := fun n (_ : Unit) forger =>
      SigningHashWithin s.params (FixedBytes (digestBytes s)) n (2 ^ 20, 2 ^ 60) forger)
    (fun _ _ => (2 ^ 20, 2 ^ 60)) (fun _ _ _ hw => hw)
  exact h.mono fun _ _ => hb

private def trivialSparseChallenge (P : Params) : Fin P.n → ZMod P.q :=
  fun i => if i.val < P.τ then 1 else 0

private theorem inBall_trivialSparseChallenge (P : Params) (hq : 1 < P.q) (hτ : P.τ ≤ P.n) :
    InBall P.τ (trivialSparseChallenge P) := by
  have : NeZero P.q := ⟨by lia⟩
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i.val < P.τ
    · have h1 : |(1 : ZMod P.q).valMinAbs| ≤ 1 := by
        simpa using ZMod.abs_valMinAbs_intCast_le (q := P.q) 1
      simpa [trivialSparseChallenge, hi] using h1
    · simp [trivialSparseChallenge, hi]
  · have hfilt : (Finset.univ.filter fun i : Fin P.n => trivialSparseChallenge P i ≠ 0) =
        Finset.univ.filter fun i : Fin P.n => i.val < P.τ := by
      ext i
      by_cases hi : i.val < P.τ
      · have hone : (1 : ZMod P.q) ≠ 0 := by
          intro hzero
          have : Fact (1 < P.q) := ⟨hq⟩
          have hv := congrArg ZMod.val hzero
          rw [ZMod.val_one, ZMod.val_zero] at hv
          exact one_ne_zero hv
        simp [trivialSparseChallenge, hi, hone]
      · simp [trivialSparseChallenge, hi]
    rw [hfilt]
    have hinj : Function.Injective (fun j : Fin P.τ => (⟨j.val, j.isLt.trans_le hτ⟩ : Fin P.n)) :=
      fun _ _ h => Fin.ext (Fin.mk.inj h)
    have himg : Finset.univ.image (fun j : Fin P.τ =>
        (⟨j.val, j.isLt.trans_le hτ⟩ : Fin P.n)) =
        Finset.univ.filter fun i : Fin P.n => i.val < P.τ := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ j.isLt, fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private def oneSignOneHashForger (P : Params) (Digest : Type) :
    PublicKey P → OracleComp (SigningROMSpec P Digest) Bool :=
  fun _ => do
    let _ ← OracleComp.query (spec := SigningROMSpec P Digest) (.inl [])
    let _ ← OracleComp.query (spec := SigningROMSpec P Digest) (.inr (0, []))
    return true

private theorem signingHashWithin_oneSignOneHash (P : Params) (Digest : Type) (n : ℕ) :
    SigningHashWithin P Digest n (1, 1) (oneSignOneHashForger P Digest) := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · exact .liftBind (Sum.inl []) _ 0 fun _ =>
      .liftBind (Sum.inr (0, [])) _ 0 fun _ => .pure true 0
  · exact .liftBind (Sum.inl []) _ 1 fun _ =>
      .liftBind (Sum.inr (0, [])) _ 0 fun _ => .pure true 0

private def oneSignOneXofQuantumForger : QuantumSigningForger where
  addressBits := 0
  responseBytes := 0
  workQubits := 0
  program := fun _ => do
    let _ ← OracleComp.query (.inr (.inl .query))
    let _ ← OracleComp.query (.inr (.inr ⟨[], []⟩))
    return ⟨[], [], []⟩

private theorem quantumSigningWithin_oneSignOneXof (n : ℕ) :
    QuantumSigningWithin n (1, 1) oneSignOneXofQuantumForger := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · exact .liftBind (Sum.inr (Sum.inl Quantum.DeviceRequest.query)) _ 1 fun _ =>
      .liftBind (Sum.inr (Sum.inr (SigningQuery.mk [] []))) _ 0 fun _ => .pure _ 0
  · exact .liftBind (Sum.inr (Sum.inl Quantum.DeviceRequest.query)) _ 0 fun _ =>
      .liftBind (Sum.inr (Sum.inr (SigningQuery.mk [] []))) _ 0 fun _ => .pure _ 0

/-- Concrete FIPS 204 ML-DSA-44 adaptive signing simulation at query budget `(2^20, 2^60)` achieves
rational advantage at most `2^-135` (`commitmentBoxBits = 471`). -/
example (s₁ : Fin Level.mlDSA44.params.ℓ → Poly) (s₂ : Fin Level.mlDSA44.params.k → Poly)
    (hs₁ : ∀ i j, |(s₁ i j).valMinAbs| ≤ Level.mlDSA44.params.η)
    (hs₂ : ∀ i j, |(s₂ i j).valMinAbs| ≤ Level.mlDSA44.params.η) :
    Game.IndistinguishableWithin
      (fipsSigningRealGame .mlDSA44 s₁ s₂)
      (fipsSigningSimGame .mlDSA44 s₁ s₂)
      (fun n (_ : Unit) forger =>
        SigningHashWithin Level.mlDSA44.params (FixedBytes (digestBytes .mlDSA44))
          n (2 ^ 20, 2 ^ 60) forger)
      (fun _ _ => (2⁻¹ : ℝ≥0) ^ 135) :=
  fipsSigning_of_rational_le .mlDSA44 mldsa44_rational_bound s₁ s₂ hs₁ hs₂

/-- Concrete FIPS 204 ML-DSA-65 adaptive signing simulation at `(2^20, 2^60)` achieves rational
advantage at most `2^-545` (`commitmentBoxBits = 1281`). -/
example (s₁ : Fin Level.mlDSA65.params.ℓ → Poly) (s₂ : Fin Level.mlDSA65.params.k → Poly)
    (hs₁ : ∀ i j, |(s₁ i j).valMinAbs| ≤ Level.mlDSA65.params.η)
    (hs₂ : ∀ i j, |(s₂ i j).valMinAbs| ≤ Level.mlDSA65.params.η) :
    Game.IndistinguishableWithin
      (fipsSigningRealGame .mlDSA65 s₁ s₂)
      (fipsSigningSimGame .mlDSA65 s₁ s₂)
      (fun n (_ : Unit) forger =>
        SigningHashWithin Level.mlDSA65.params (FixedBytes (digestBytes .mlDSA65))
          n (2 ^ 20, 2 ^ 60) forger)
      (fun _ _ => (2⁻¹ : ℝ≥0) ^ 545) :=
  fipsSigning_of_rational_le .mlDSA65 mldsa65_rational_bound s₁ s₂ hs₁ hs₂

/-- Concrete FIPS 204 ML-DSA-87 adaptive signing simulation at `(2^20, 2^60)` achieves rational
advantage at most `2^-802` (`commitmentBoxBits = 1794`). -/
example (s₁ : Fin Level.mlDSA87.params.ℓ → Poly) (s₂ : Fin Level.mlDSA87.params.k → Poly)
    (hs₁ : ∀ i j, |(s₁ i j).valMinAbs| ≤ Level.mlDSA87.params.η)
    (hs₂ : ∀ i j, |(s₂ i j).valMinAbs| ≤ Level.mlDSA87.params.η) :
    Game.IndistinguishableWithin
      (fipsSigningRealGame .mlDSA87 s₁ s₂)
      (fipsSigningSimGame .mlDSA87 s₁ s₂)
      (fun n (_ : Unit) forger =>
        SigningHashWithin Level.mlDSA87.params (FixedBytes (digestBytes .mlDSA87))
          n (2 ^ 20, 2 ^ 60) forger)
      (fun _ _ => (2⁻¹ : ℝ≥0) ^ 802) :=
  fipsSigning_of_rational_le .mlDSA87 mldsa87_rational_bound s₁ s₂ hs₁ hs₂

/-- Concrete zero-signing (`S = 0, H = 2^60`) FIPS 204 ML-DSA-65 simulation gives exact `0`
advantage. -/
example (s₁ : Fin Level.mlDSA65.params.ℓ → Poly) (s₂ : Fin Level.mlDSA65.params.k → Poly)
    (hs₁ : ∀ i j, |(s₁ i j).valMinAbs| ≤ Level.mlDSA65.params.η)
    (hs₂ : ∀ i j, |(s₂ i j).valMinAbs| ≤ Level.mlDSA65.params.η) :
    Game.IndistinguishableWithin
      (fipsSigningRealGame .mlDSA65 s₁ s₂)
      (fipsSigningSimGame .mlDSA65 s₁ s₂)
      (fun n (_ : Unit) forger =>
        SigningHashWithin Level.mlDSA65.params (FixedBytes (digestBytes .mlDSA65))
          n (0, 2 ^ 60) forger)
      (fun _ _ => 0) := by
  have h := (fipsSigning_indistinguishableWithin .mlDSA65 s₁ s₂ hs₁ hs₂).of_within
    (TargetWithin := fun n (_ : Unit) forger =>
      SigningHashWithin Level.mlDSA65.params (FixedBytes (digestBytes .mlDSA65))
        n (0, 2 ^ 60) forger)
    (fun _ _ => (0, 2 ^ 60)) (fun _ _ _ hw => hw)
  exact h.mono fun _ _ => by simp [signingSimError]

/-- Fixed-key signing-simulation instantiation for `Params.mldsa44`. -/
example (sk : SecretKey Params.mldsa44) (hs₁ : ∀ i j, |(sk.s₁ i j).valMinAbs| ≤ Params.mldsa44.η)
    (hs₂ : ∀ i j, |(sk.s₂ i j).valMinAbs| ≤ Params.mldsa44.η) :
    Game.IndistinguishableWithin
      (fixedSigningRealGame Params.mldsa44 13 80 814 (by decide)
        (PMF.uniformOfFintype Unit) (fun _ => trivialSparseChallenge Params.mldsa44) sk)
      (fixedSigningSimGame Params.mldsa44 13 80 814 (by decide)
        (PMF.uniformOfFintype Unit) (fun _ => trivialSparseChallenge Params.mldsa44) sk.publicKey)
      (SigningHashWithin Params.mldsa44 Unit)
      (fun _ r => fixedSigningError Params.mldsa44 (by decide) sk.A 814 r.1 r.2) :=
  fixedSigning_indistinguishableWithin Params.mldsa44 Params.valid_mldsa44 (by decide)
    (by decide) 13 80 814 (PMF.uniformOfFintype Unit)
    (fun _ => trivialSparseChallenge Params.mldsa44) sk hs₁ hs₂
    fun _ => inBall_trivialSparseChallenge Params.mldsa44 (by decide) (by decide)

/-- Non-zero `(1, 1)` query witness for `SigningHashWithin` applied to
`uniformSigning_indistinguishableWithin` at `Level.mlDSA44`. -/
example (s₁ : Fin Level.mlDSA44.params.ℓ → Poly) (s₂ : Fin Level.mlDSA44.params.k → Poly)
    (hs₁ : ∀ i j, |(s₁ i j).valMinAbs| ≤ Level.mlDSA44.params.η)
    (hs₂ : ∀ i j, |(s₂ i j).valMinAbs| ≤ Level.mlDSA44.params.η) :
    Game.advantage
      (uniformSigningRealGame .mlDSA44 13 80 814 (PMF.uniformOfFintype Unit)
        (fun _ => trivialSparseChallenge Level.mlDSA44.params) s₁ s₂
        (oneSignOneHashForger Level.mlDSA44.params Unit) 0)
      (uniformSigningSimGame .mlDSA44 13 80 814 (PMF.uniformOfFintype Unit)
        (fun _ => trivialSparseChallenge Level.mlDSA44.params) s₁ s₂
        (oneSignOneHashForger Level.mlDSA44.params Unit) 0) ≤
      signingSimError .mlDSA44 814 1 1 :=
  uniformSigning_indistinguishableWithin .mlDSA44 13 80 814 (PMF.uniformOfFintype Unit)
    (fun _ => trivialSparseChallenge Level.mlDSA44.params)
    (fun _ => inBall_trivialSparseChallenge Level.mlDSA44.params (by decide) (by decide))
    s₁ s₂ hs₁ hs₂ 0 (1, 1) (oneSignOneHashForger Level.mlDSA44.params Unit)
    (signingHashWithin_oneSignOneHash Level.mlDSA44.params Unit 0)

/-- Non-zero `(1, 1)` quantum-XOF signing witness (`oneSignOneXofQuantumForger`) combined with
`quantumSigning_indistinguishableWithin`, `adaptiveSigningLoss_le_mean_sqrt`, and
`mean_sqrt_commitmentGuessProbability_le` for concrete ML-DSA-44 advantage at most `2^-214`. -/
example (base : Xofs) :
    Game.advantage
      (oneSignOneXofQuantumForger.freshExpansionGame .mlDSA44 base
        Level.mlDSA44.commitmentInputBits 894)
      (quantumPublicPairGame .mlDSA44 base
        Level.mlDSA44.commitmentInputBits 894 oneSignOneXofQuantumForger 0) ≤
      (2⁻¹ : ℝ≥0) ^ 214 := by
  have hq := quantumSigning_indistinguishableWithin .mlDSA44 base
    (a := Level.mlDSA44.commitmentInputBits) (b := 894) le_rfl (by decide)
    0 (1, 1) oneSignOneXofQuantumForger (quantumSigningWithin_oneSignOneXof 0)
  have hloss : QuantumSigningForger.adaptiveSigningLoss .mlDSA44 base
      Level.mlDSA44.commitmentInputBits 894 1 1 ≤
      (814 * (1 : ℕ) * (12 * (1 : ℕ) + 816 * (1 : ℕ) + 815) : ℝ) *
        ((11 / 10 : ℝ) / Real.sqrt (2 ^ Level.mlDSA44.commitmentBoxBits)) := by
    have hmean := QuantumSigningForger.adaptiveSigningLoss_le_mean_sqrt .mlDSA44 base 1 1
      (by decide : 272 ≤ Level.mlDSA44.commitmentInputBits) (le_rfl : 894 ≤ 894)
    have hsqrt := mean_sqrt_commitmentGuessProbability_le .mlDSA44
    exact hmean.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  have hrat : (814 * (1 : ℕ) * (12 * (1 : ℕ) + 816 * (1 : ℕ) + 815) : ℝ) *
      ((11 / 10 : ℝ) / Real.sqrt (2 ^ Level.mlDSA44.commitmentBoxBits)) ≤
      (((2⁻¹ : ℝ≥0) ^ 214 : ℝ≥0) : ℝ) := by
    have hbox : (2 : ℝ) ^ (214 + 21) ≤ Real.sqrt ((2 : ℝ) ^ Level.mlDSA44.commitmentBoxBits) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by decide)
    have h10 : ((814 * 1 * (12 * 1 + 816 * 1 + 815) : ℕ) : ℝ) * (11 / 10 : ℝ) ≤ (2 : ℝ) ^ 21 := by
      norm_num1
    calc
      (814 * (1 : ℕ) * (12 * (1 : ℕ) + 816 * (1 : ℕ) + 815) : ℝ) *
          ((11 / 10 : ℝ) / Real.sqrt (2 ^ Level.mlDSA44.commitmentBoxBits))
        = (((814 * 1 * (12 * 1 + 816 * 1 + 815) : ℕ) : ℝ) * (11 / 10 : ℝ)) /
            Real.sqrt ((2 : ℝ) ^ Level.mlDSA44.commitmentBoxBits) := by
          push_cast; ring
      _ ≤ (2 : ℝ) ^ 21 / (2 : ℝ) ^ (214 + 21) :=
          div_le_div₀ (by positivity) h10 (by positivity) hbox
      _ = (((2⁻¹ : ℝ≥0) ^ 214 : ℝ≥0) : ℝ) := by
          rw [pow_add, mul_comm ((2 : ℝ) ^ 214) ((2 : ℝ) ^ 21), div_mul_eq_div_div,
            div_self (by positivity), one_div, inv_pow]
          push_cast
          rfl
  exact hq.trans (Real.toNNReal_le_iff_le_coe.mpr (hloss.trans hrat))

end CslibFrontierTests.Crypto.ConcreteMLDSA
