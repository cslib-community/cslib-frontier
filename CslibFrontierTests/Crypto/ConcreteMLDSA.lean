/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.MLDSA.Concrete
public import CslibFrontier.Probability.RejectionSampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bool

/-!
# Concrete quantitative ML-DSA security checks

Executable and checked instantiations of `CslibFrontier.Crypto.Computational.MLDSA.Concrete`:

* Concrete dyadic advantage bounds for FIPS 204 signing simulation at `mlDSA44`, `mlDSA65`, and
  `mlDSA87` (`S = 2^20`, `H = 2^60`), plus exact `0`-error simulation under `S = 0`.
* Fixed-key signing-simulation instantiation for `Params.mldsa44`.
* Unconditional refutations for constant-hash verification (`verify`, `compressedVerify`),
  over-limit shift rejection sampling (`PMF.boxReject`), and `(0, 0)` query inhabitance.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteMLDSA

open Cslib Cslib.Crypto Cslib.Crypto.MLDSA Cslib.Crypto.MLDSA.FIPS204 Cslib.OracleComp
  Cslib.Probability Cslib.Crypto.Protocols.ROMSignature
open scoped ENNReal NNReal

private theorem dyadic_bound_of_exp {s : Level} {K S H k m : ℕ}
    (hcoef : (2 * (S * K) * H + (S * K).choose 2) * 11 ≤ 10 * 2 ^ k)
    (hexp : m + k ≤ s.commitmentBoxBits / 2) :
    signingSimDyadicError s K S H ≤ (2⁻¹ : ℝ≥0) ^ m := by
  let c := 2 * (S * K) * H + (S * K).choose 2
  have h10 : (c : ℝ≥0) * (11 / 10 : ℝ≥0) ≤ (2 : ℝ≥0) ^ k := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have hq : (c : ℝ) * 11 ≤ 10 * (2 : ℝ) ^ k := by exact_mod_cast hcoef
    linarith
  calc
    signingSimDyadicError s K S H =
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

/-- Numeric dyadic upper bound for ML-DSA-44 with `S = 2^20` signing calls (`K = 814`) and
`H = 2^60` hash queries (`commitmentBoxBits = 471`, so error `≤ 2^-135`). -/
theorem mldsa44_dyadic_bound :
    signingSimDyadicError .mlDSA44 814 (2 ^ 20) (2 ^ 60) ≤ (2⁻¹ : ℝ≥0) ^ 135 :=
  dyadic_bound_of_exp sample_coef_bound (by decide)

/-- Numeric dyadic upper bound for ML-DSA-65 (`commitmentBoxBits = 1281`, error `≤ 2^-545`). -/
theorem mldsa65_dyadic_bound :
    signingSimDyadicError .mlDSA65 814 (2 ^ 20) (2 ^ 60) ≤ (2⁻¹ : ℝ≥0) ^ 545 :=
  dyadic_bound_of_exp sample_coef_bound (by decide)

/-- Numeric dyadic upper bound for ML-DSA-87 (`commitmentBoxBits = 1794`, error `≤ 2^-802`). -/
theorem mldsa87_dyadic_bound :
    signingSimDyadicError .mlDSA87 814 (2 ^ 20) (2 ^ 60) ≤ (2⁻¹ : ℝ≥0) ^ 802 :=
  dyadic_bound_of_exp sample_coef_bound (by decide)

/-- Without any signing oracle calls (`S = 0`), the real and simulated FIPS 204 experiments are
statistically identical regardless of the direct-hash query budget `H`. -/
theorem fipsSigning_zeroSigningQueries_indistinguishableWithin (s : Level)
    (s₁ : Fin s.params.ℓ → Poly) (s₂ : Fin s.params.k → Poly)
    (hs₁ : ∀ i j, |(s₁ i j).valMinAbs| ≤ s.params.η)
    (hs₂ : ∀ i j, |(s₂ i j).valMinAbs| ≤ s.params.η) :
    Game.IndistinguishableWithin
      (fipsSigningRealGame s s₁ s₂)
      (fipsSigningSimGame s s₁ s₂)
      (fun n H forger => SigningHashWithin s.params (FixedBytes (digestBytes s)) n (0, H) forger)
      (fun _ _ => 0) := by
  have h := (fipsSigning_indistinguishableWithin s s₁ s₂ hs₁ hs₂).of_within
    (TargetWithin := fun n H forger =>
      SigningHashWithin s.params (FixedBytes (digestBytes s)) n (0, H) forger)
    (fun _ H => (0, H)) (fun _ _ _ hw => hw)
  refine h.mono fun _ H => ?_
  simp [signingSimError]

/-- Canonical sparse challenge with `1` on coordinates `< P.τ` and `0` elsewhere. -/
@[expose] def trivialSparseChallenge (P : Params) : Fin P.n → ZMod P.q :=
  fun i => if i.val < P.τ then 1 else 0

/-- The canonical indicator polynomial lies in `B_τ` whenever `1 < P.q` and `P.τ ≤ P.n`. -/
theorem inBall_trivialSparseChallenge (P : Params) (hq : 1 < P.q) (hτ : P.τ ≤ P.n) :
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

/-- Under a constant sparse hash, zero response `(0, c₀)` unconditionally verifies under every
public key `pk` whenever `P.β < P.γ₁`, `1 < P.q`, and `P.τ ≤ P.n`. -/
theorem verify_constHash_trivial (P : Params) (hq : 1 < P.q) (hβ : P.β < P.γ₁) (hτ : P.τ ≤ P.n)
    (pk : PublicKey P) :
    verify P (fun _ => trivialSparseChallenge P) pk [] ⟨0, trivialSparseChallenge P⟩ = true := by
  have : NeZero P.q := ⟨by lia⟩
  simp only [MLDSA.verify, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨fun _ _ => ?_, inBall_trivialSparseChallenge P hq hτ⟩, trivial⟩
  simp only [Pi.zero_apply, ZMod.valMinAbs_zero, abs_zero]
  omega

/-- Under a constant sparse hash, compressed zero response `(0, all-false, c₀)` unconditionally
verifies under every public key `pk` and bit drop `d`. -/
theorem compressedVerify_constHash_trivial (P : Params) (d : ℕ) (hq : 1 < P.q) (hβ : P.β < P.γ₁)
    (hτ : P.τ ≤ P.n) (pk : PublicKey P) :
    compressedVerify P d (fun _ => trivialSparseChallenge P) pk []
      ⟨0, fun _ _ => false, trivialSparseChallenge P⟩ = true := by
  have : NeZero P.q := ⟨by lia⟩
  simp only [compressedVerify, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨fun _ _ => ?_, inBall_trivialSparseChallenge P hq hτ⟩, trivial⟩
  simp only [Pi.zero_apply, ZMod.valMinAbs_zero, abs_zero]
  omega

/-- Constant trivial uncompressed forger returning `([], ⟨0, trivialSparseChallenge P⟩)`. -/
@[expose] def trivialKoaForger (P : Params) :
    PublicKey P → ProbComp (List Bool × Signature P) :=
  fun _ => pure ([], ⟨0, trivialSparseChallenge P⟩)

/-- Constant trivial compressed forger returning `([], ⟨0, fun _ _ => false, c₀⟩)`. -/
@[expose] def trivialCompressedKoaForger (P : Params) :
    PublicKey P → ProbComp (List Bool × CompressedSignature P) :=
  fun _ => pure ([], ⟨0, fun _ _ => false, trivialSparseChallenge P⟩)

/-- **Hash-resistance necessity (uncompressed verification).** If the commitment hash is constant
on `B_τ`, no concrete `SuccWithin` bound strictly below `1` can hold for any admissible class
containing `trivialKoaForger`. -/
theorem not_verifyGame_succWithin_of_constHash (P : Params) (hq : 1 < P.q) (hβ : P.β < P.γ₁)
    (hτ : P.τ ≤ P.n) (keys : PMF (PublicKey P))
    {Resource : Type*}
    {Within : ℕ → Resource → (PublicKey P → ProbComp (List Bool × Signature P)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (trivialKoaForger P)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun adv _ => keys.bind fun pk => (adv pk).eval.map fun x =>
        verify P (fun _ => trivialSparseChallenge P) pk x.1 x.2)
      Within ε := by
  intro hsucc
  have hb := hsucc n r (trivialKoaForger P) hw
  have hprob : Game.succProbability (keys.bind fun pk => ((trivialKoaForger P pk).eval).map fun x =>
      verify P (fun _ => trivialSparseChallenge P) pk x.1 x.2) = 1 := by
    have heq : (keys.bind fun pk => ((trivialKoaForger P pk).eval).map fun x =>
        verify P (fun _ => trivialSparseChallenge P) pk x.1 x.2) = PMF.pure true := by
      simp [trivialKoaForger, verify_constHash_trivial P hq hβ hτ]
    rw [heq]
    simp [Game.succProbability]
  rw [hprob] at hb
  exact not_le_of_gt hlt hb

/-- **Hash-resistance necessity (compressed verification).** If the commitment hash is constant on
`B_τ`, no concrete `SuccWithin` bound strictly below `1` can hold for any admissible class
containing `trivialCompressedKoaForger`. -/
theorem not_compressedVerifyGame_succWithin_of_constHash (P : Params) (d : ℕ) (hq : 1 < P.q)
    (hβ : P.β < P.γ₁) (hτ : P.τ ≤ P.n) (keys : PMF (PublicKey P))
    {Resource : Type*}
    {Within : ℕ → Resource →
      (PublicKey P → ProbComp (List Bool × CompressedSignature P)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (trivialCompressedKoaForger P)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun adv _ => keys.bind fun pk => (adv pk).eval.map fun x =>
        compressedVerify P d (fun _ => trivialSparseChallenge P) pk x.1 x.2)
      Within ε := by
  intro hsucc
  have hb := hsucc n r (trivialCompressedKoaForger P) hw
  have hprob : Game.succProbability (keys.bind fun pk =>
      ((trivialCompressedKoaForger P pk).eval).map fun x =>
      compressedVerify P d (fun _ => trivialSparseChallenge P) pk x.1 x.2) = 1 := by
    have heq : (keys.bind fun pk => ((trivialCompressedKoaForger P pk).eval).map fun x =>
        compressedVerify P d (fun _ => trivialSparseChallenge P) pk x.1 x.2) = PMF.pure true := by
      simp [trivialCompressedKoaForger, compressedVerify_constHash_trivial P d hq hβ hτ]
    rw [heq]
    simp [Game.succProbability]
  rw [hprob] at hb
  exact not_le_of_gt hlt hb

/-- **Shift-bound necessity in box rejection sampling.** At `γ = 2, β = 0` on `Fin 1`, the zero
shift accepts with probability `1`, whereas an over-limit shift `3 > β` aborts at `0` with mass at
least `1 / 5`, refuting concrete shift-invariance bounds strictly below `1 / 5`. -/
theorem not_boxReject_indistinguishableWithin_overShift
    {Resource : Type*} {Within : ℕ → Resource → Unit → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r ()) (hlt : ε n r < (1 / 5 : ℝ≥0)) :
    ¬ Game.IndistinguishableWithin
      (fun _ _ => (PMF.boxReject (Fin 1) 2 0 0).map Option.isSome)
      (fun _ _ => (PMF.boxReject (Fin 1) 2 0 (fun _ => 3)).map Option.isSome)
      Within ε := by
  intro hind
  have hb := hind n r () hw
  have hzero : ((PMF.boxReject (Fin 1) 2 0 (0 : Fin 1 → ℤ)).map Option.isSome) false = 0 := by
    have hnone := PMF.boxReject_apply_none (ι := Fin 1) (γ := 2) (β := 0) (v := 0)
      (by decide) (zero_mem_intBox 0)
    have hfalse : ((PMF.boxReject (Fin 1) 2 0 (0 : Fin 1 → ℤ)).map Option.isSome) false =
        PMF.boxReject (Fin 1) 2 0 (0 : Fin 1 → ℤ) none := by
      rw [PMF.map_apply, tsum_eq_single (none : Option (Fin 1 → ℤ))]
      · simp
      · rintro (_ | _) hne <;> simp_all
    have hnum : ((2 * (2 - 0) + 1 : ℕ) : ℝ≥0∞) = 5 := by norm_num
    have hden : (2 * ((2 : ℕ) : ℝ≥0∞) + 1) = 5 := by norm_num
    rw [hfalse, hnone, hnum, hden, Fintype.card_fin, pow_one,
      ENNReal.div_self (by norm_num) (by norm_num), tsub_self]
  have hthree : (1 / 5 : ℝ≥0∞) ≤
      ((PMF.boxReject (Fin 1) 2 0 (fun _ => (3 : ℤ))).map Option.isSome) false := by
    have hfalse : ((PMF.boxReject (Fin 1) 2 0 (fun _ => (3 : ℤ))).map Option.isSome) false =
        PMF.boxReject (Fin 1) 2 0 (fun _ => 3) none := by
      rw [PMF.map_apply, tsum_eq_single (none : Option (Fin 1 → ℤ))]
      · simp
      · rintro (_ | _) hne <;> simp_all
    rw [hfalse, PMF.boxReject, PMF.shiftReject, PMF.map_apply]
    have hcard : (intBox (Fin 1) 2).card = 5 := by
      rw [card_intBox]
      norm_num
    refine le_trans ?_ (le_tsum _ (0 : Fin 1 → ℤ))
    simp [PMF.uniformOfFinset_apply, hcard]
  have hadv : (1 / 5 : ℝ≥0) ≤ Game.advantage
      ((PMF.boxReject (Fin 1) 2 0 0).map Option.isSome)
      ((PMF.boxReject (Fin 1) 2 0 (fun _ => 3)).map Option.isSome) := by
    have hsum0 := Probability.PMF.apply_true_add_apply_false
      ((PMF.boxReject (Fin 1) 2 0 0).map Option.isSome)
    have hsum3 := Probability.PMF.apply_true_add_apply_false
      ((PMF.boxReject (Fin 1) 2 0 (fun _ => 3)).map Option.isSome)
    rw [hzero, add_zero] at hsum0
    have hsub : 1 - ((PMF.boxReject (Fin 1) 2 0 (fun _ => (3 : ℤ))).map Option.isSome) true =
        ((PMF.boxReject (Fin 1) 2 0 (fun _ => (3 : ℤ))).map Option.isSome) false :=
      (ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top _ _) ((add_comm _ _).trans hsum3)).symm
    rw [← ENNReal.coe_le_coe, Game.advantage, NNReal.nndist_eq, ENNReal.coe_max, ENNReal.coe_sub,
      ENNReal.coe_sub, Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal, hsum0]
    refine le_max_of_le_left ?_
    rw [hsub]
    refine le_trans (le_of_eq ?_) hthree
    norm_num
  exact not_le_of_gt hlt (hadv.trans hb)

/-- Zero-cost programs belong to `SigningHashWithin` at `(0, 0)`, witnessing inhabitance. -/
theorem signingHashWithin_pure (P : Params) (Digest : Type) (n : ℕ) (b : Bool) :
    SigningHashWithin P Digest n (0, 0) (fun _ => pure b) :=
  ⟨fun _ => IsCostBounded.pure b 0, fun _ => IsCostBounded.pure b 0⟩

/-- Concrete FIPS 204 ML-DSA-44 adaptive signing simulation at query budget `(2^20, 2^60)` achieves
dyadic advantage at most `2^-135` for any bounded short secrets `(s₁, s₂)`. -/
example (s₁ : Fin Level.mlDSA44.params.ℓ → Poly) (s₂ : Fin Level.mlDSA44.params.k → Poly)
    (hs₁ : ∀ i j, |(s₁ i j).valMinAbs| ≤ Level.mlDSA44.params.η)
    (hs₂ : ∀ i j, |(s₂ i j).valMinAbs| ≤ Level.mlDSA44.params.η) :
    Game.IndistinguishableWithin
      (fipsSigningRealGame .mlDSA44 s₁ s₂)
      (fipsSigningSimGame .mlDSA44 s₁ s₂)
      (fun n (_ : Unit) forger =>
        SigningHashWithin Level.mlDSA44.params (FixedBytes (digestBytes .mlDSA44))
          n (2 ^ 20, 2 ^ 60) forger)
      (fun _ _ => (2⁻¹ : ℝ≥0) ^ 135) := by
  have h := (fipsSigning_indistinguishableWithin_dyadic .mlDSA44 s₁ s₂ hs₁ hs₂).of_within
    (TargetWithin := fun n (_ : Unit) forger =>
      SigningHashWithin Level.mlDSA44.params (FixedBytes (digestBytes .mlDSA44))
        n (2 ^ 20, 2 ^ 60) forger)
    (fun _ _ => (2 ^ 20, 2 ^ 60)) (fun _ _ _ hw => hw)
  exact h.mono fun _ _ => mldsa44_dyadic_bound

/-- With zero signing oracle calls (`S = 0`), ML-DSA-44, ML-DSA-65, and ML-DSA-87 signing
experiments match their public simulators with exact advantage `0` for any `H` and bounded
short secrets `(s₁, s₂)`. -/
example (s : Level) (s₁ : Fin s.params.ℓ → Poly) (s₂ : Fin s.params.k → Poly)
    (hs₁ : ∀ i j, |(s₁ i j).valMinAbs| ≤ s.params.η)
    (hs₂ : ∀ i j, |(s₂ i j).valMinAbs| ≤ s.params.η) :
    Game.IndistinguishableWithin
      (fipsSigningRealGame s s₁ s₂)
      (fipsSigningSimGame s s₁ s₂)
      (fun n H forger =>
        SigningHashWithin s.params (FixedBytes (digestBytes s)) n (0, H) forger)
      (fun _ _ => 0) :=
  fipsSigning_zeroSigningQueries_indistinguishableWithin s s₁ s₂ hs₁ hs₂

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

/-- Concrete unconditional refutation: under a constant sparse hash on `Params.mldsa44`, no
uncompressed `SuccWithin` bound strictly below `1` holds. -/
example :
    ¬ Game.SuccWithin
      (fun (adv : PublicKey Params.mldsa44 → ProbComp (List Bool × Signature Params.mldsa44)) _ =>
        let : NeZero Params.mldsa44.q := ⟨by decide⟩
        (uniformKeyLaw Params.mldsa44).bind fun pk => (adv pk).eval.map fun x =>
          verify Params.mldsa44 (fun _ => trivialSparseChallenge Params.mldsa44) pk x.1 x.2)
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  let : NeZero Params.mldsa44.q := ⟨by decide⟩
  exact not_verifyGame_succWithin_of_constHash Params.mldsa44 (by decide) (by decide) (by decide)
    (uniformKeyLaw Params.mldsa44)
    (Within := fun _ (_ : Unit) _ => True) (ε := fun _ _ => (1 / 2 : ℝ≥0)) (n := 0) (r := ())
    trivial (by norm_num)

/-- Concrete unconditional refutation: under a constant sparse hash on `Params.mldsa44`, no
compressed `SuccWithin` bound strictly below `1` holds. -/
example :
    ¬ Game.SuccWithin
      (fun (adv : PublicKey Params.mldsa44 →
          ProbComp (List Bool × CompressedSignature Params.mldsa44)) _ =>
        let : NeZero Params.mldsa44.q := ⟨by decide⟩
        (uniformKeyLaw Params.mldsa44).bind fun pk => (adv pk).eval.map fun x =>
          compressedVerify Params.mldsa44 13
            (fun _ => trivialSparseChallenge Params.mldsa44) pk x.1 x.2)
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  let : NeZero Params.mldsa44.q := ⟨by decide⟩
  exact not_compressedVerifyGame_succWithin_of_constHash Params.mldsa44 13 (by decide) (by decide)
    (by decide) (uniformKeyLaw Params.mldsa44)
    (Within := fun _ (_ : Unit) _ => True) (ε := fun _ _ => (1 / 2 : ℝ≥0)) (n := 0) (r := ())
    trivial (by norm_num)

/-- Concrete unconditional refutation of shift invariance when `‖v‖_∞ > β` (`v = 3`, `β = 0`). -/
example :
    ¬ Game.IndistinguishableWithin
      (fun (_ : Unit) _ => (PMF.boxReject (Fin 1) 2 0 0).map Option.isSome)
      (fun (_ : Unit) _ => (PMF.boxReject (Fin 1) 2 0 (fun _ => 3)).map Option.isSome)
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (1 / 10 : ℝ≥0)) :=
  not_boxReject_indistinguishableWithin_overShift
    (Within := fun _ (_ : Unit) _ => True) (ε := fun _ _ => (1 / 10 : ℝ≥0)) (n := 0) (r := ())
    trivial (by norm_num)

/-- Non-vacuous inhabitance of `SigningHashWithin` at `(0, 0)` for `Params.mldsa44`. -/
example : SigningHashWithin Params.mldsa44 Unit 0 (0, 0) (fun _ => pure true) :=
  signingHashWithin_pure Params.mldsa44 Unit 0 true

end CslibFrontierTests.Crypto.ConcreteMLDSA
