/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Falcon.ApproxExp
public import CslibFrontier.Crypto.Computational.Falcon.BaseSampler
public import CslibFrontier.Crypto.Computational.Falcon.BerExp
public import CslibFrontier.Crypto.Computational.Falcon.BerExpLazy
public import CslibFrontier.Crypto.Computational.Falcon.Compression
public import CslibFrontier.Crypto.Computational.Falcon.Verification
public import CslibFrontier.Crypto.Computational.Falcon.VerificationFrontend
public import CslibFrontier.Crypto.Computational.SIS.Ell2
public import CslibFrontier.Crypto.Computational.SIS.Ell2.Concrete
public import CslibFrontier.Crypto.Computational.SIS.Module
public import CslibFrontier.Crypto.Computational.SIS.Native
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete verification, sampling, NTRU-SIS, and sharpness bounds for Falcon

Concrete parameter regimes, sampling closeness bounds, finite-control reductions to structured
`[1 | h]` NTRU-SIS (`falconVerificationMatrix`), and certified break witnesses built atop the
verification, compression, frontend, and Gaussian sampler specifications of [Falcon2020] and
[NISTPQC2026].

## Main definitions

* `Cslib.Crypto.Falcon.berExpError`: explicit `ℝ≥0` total-variation error `(k * δ) / 2 ^ 64` for
  `k` bounded-discrepancy Bernoulli exponential threshold draws.
* `Cslib.Crypto.Falcon.approxExpThreshold`: embed the `ApproxExp` 63-bit fixed-point output into
  `BerExpThreshold`.
* `Cslib.Crypto.Falcon.falconVerificationModuleMatrix`,
  `Cslib.Crypto.Falcon.falconVerificationMatrix`, `Cslib.Crypto.Falcon.falconPairVec`: the
  structured `[1 | h]` verification matrix and flattened signature vector `(s₁, s₂)`.
* `Cslib.Crypto.Falcon.FalconFamily`, `Cslib.Crypto.Falcon.FalconFamily.falconVerifyZeroGame`,
  `Cslib.Crypto.Falcon.FalconFamily.falconVerifyCollisionGame`,
  `Cslib.Crypto.Falcon.FalconFamily.falconParityEll2SISGame`: parameterized concrete games and
  finite-control (`WithinControlProfile`) admissibility predicates.
* `Cslib.Crypto.Falcon.FalconFamily.falconZeroToEll2Solver`,
  `Cslib.Crypto.Falcon.FalconFamily.falconCollisionToEll2Solver`: explicit reductions into
  `falconParityEll2SISGame`.
* `Cslib.Crypto.Falcon.falconQBasisZeroSolver`, `Cslib.Crypto.Falcon.falconQBasisEll2Solver`,
  `Cslib.Crypto.Falcon.falconUnitBasisZeroSolver`,
  `Cslib.Crypto.Falcon.falconTrivialCollisionSolver`: concrete sharpness and break witnesses.

## Main results

* `Cslib.Crypto.Falcon.isCentered_of_pairSquaredNorm_le`,
  `Cslib.Crypto.Falcon.verify_of_signingRelation_of_bound`,
  `Cslib.Crypto.Falcon.verify_of_signingRelation_falcon512`,
  `Cslib.Crypto.Falcon.not_isCentered_of_pairSquaredNorm_falcon1024`: exact centering threshold
  `4 * B < q ^ 2` separating Falcon-512 from Falcon-1024.
* `Cslib.Crypto.Falcon.not_referenceCompressible_of_capacity_lt`,
  `Cslib.Crypto.Falcon.verify_zero_eq_true_of_squaredNormBound_ge`: sharp compression byte-budget
  and trivial norm-bound thresholds.
* `Cslib.Crypto.Falcon.berExpError_lt_one`,
  `Cslib.Crypto.Falcon.berExpLazy_threshold_indistinguishableWithin`,
  `Cslib.Crypto.Falcon.eval_berExpLazyCoin_bytesRead_eq_one`,
  `Cslib.Crypto.Falcon.eval_baseSampler_gt`: `< 1` regime criteria, exact equivalence of lazy and
  word-based Bernoulli exponential sampling, and concrete tail bounds.
* `Cslib.Crypto.Falcon.isEll2Solution_falconVerificationMatrix_of_verify_zero`,
  `Cslib.Crypto.Falcon.isEll2Solution_falconVerificationMatrix_of_verify_collision`,
  `Cslib.Crypto.Falcon.FalconFamily.falconVerifyZero_control_of_ell2SIS`,
  `Cslib.Crypto.Falcon.FalconFamily.falconVerifyCollision_control_of_ell2SIS`,
  `Cslib.Crypto.Falcon.FalconFamily.falconVerifyZeroSecure_of_ell2SISControlWithin`,
  `Cslib.Crypto.Falcon.FalconFamily.falconVerifyCollisionSecure_of_ell2SISControlWithin`: concrete
  finite-control reductions and asymptotic uniform-PPT recovery.
* `Cslib.Crypto.Falcon.not_falconVerifyZero_of_q_sq_le_bound`,
  `Cslib.Crypto.Falcon.not_falconVerifyZero_of_normBall_le_bound`,
  `Cslib.Crypto.Falcon.not_falconVerifyZero_of_zeroSetup`: certified breaks showing parameter and
  setup hypotheses are load-bearing.

## References

* [P.-A. Fouque, J. Hoffstein, P. Kirchner, V. Lyubashevsky, T. Pornin, T. Prest,
  T. Ricosset, G. Seiler, W. Whyte, Z. Zhang, *FALCON: Fast-Fourier Lattice-Based Compact
  Signatures over NTRU*][Falcon2020], Algorithms 3, 8, 9, 10, 12, 16, 17.
* [NIST Post-Quantum Cryptography Standardization, *FN-DSA (Falcon) Specification*][NISTPQC2026],
  Sections 2–3.
-/

public section

namespace Cslib.Crypto.Falcon

open Cslib Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Matrix

/-! ### Section 1: Concrete verification, centering, and compression regimes -/

section VerificationRegimes

/-- An integer polynomial whose coordinates satisfy `2 * (s i).natAbs < P.q` is already centered
modulo `P.q`. -/
theorem isCentered_of_two_mul_natAbs_lt {P : VerificationParams} {s : IntegerPolynomial P}
    (hs : ∀ i, 2 * (s i).natAbs < P.q) : IsCentered P s := by
  have : NeZero P.q := ⟨Nat.ne_of_gt P.q_pos⟩
  intro i
  have hcoe : (((s i : ZMod P.q).valMinAbs - s i : ℤ) : ZMod P.q) = 0 := by
    simp [ZMod.coe_valMinAbs]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P.q).mp hcoe
  have hmin : ((s i : ZMod P.q).valMinAbs).natAbs ≤ P.q / 2 := ZMod.natAbs_valMinAbs_le _
  have hsi := hs i
  have hq : 0 < P.q := P.q_pos
  have hdiff : ((s i : ZMod P.q).valMinAbs - s i).natAbs < P.q := by omega
  have hk0 : k = 0 := by
    have hmul : P.q * k.natAbs = ((s i : ZMod P.q).valMinAbs - s i).natAbs := by
      rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    rcases eq_or_ne k 0 with rfl | hkne
    · rfl
    · have : P.q ≤ P.q * k.natAbs := Nat.le_mul_of_pos_right P.q (Int.natAbs_pos.mpr hkne)
      omega
  subst hk0
  omega

/-- Whenever `4 * P.squaredNormBound < P.q ^ 2`, any short signature pair with
`pairSquaredNorm P s₁ s₂ ≤ P.squaredNormBound` automatically has `IsCentered P s₁`. -/
theorem isCentered_of_pairSquaredNorm_le {P : VerificationParams}
    (hq : 4 * P.squaredNormBound < P.q ^ 2) {s₁ s₂ : IntegerPolynomial P}
    (hnorm : pairSquaredNorm P s₁ s₂ ≤ P.squaredNormBound) : IsCentered P s₁ := by
  refine isCentered_of_two_mul_natAbs_lt fun i => ?_
  have hi_le : (s₁ i).natAbs ^ 2 ≤ pairSquaredNorm P s₁ s₂ := by
    have hterm : (s₁ i).natAbs ^ 2 ≤ ∑ j, (s₁ j).natAbs ^ 2 :=
      Finset.single_le_sum (f := fun j => (s₁ j).natAbs ^ 2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact hterm.trans (Nat.le_add_right _ _)
  have hsq : (2 * (s₁ i).natAbs) ^ 2 < P.q ^ 2 := by
    calc (2 * (s₁ i).natAbs) ^ 2 = 4 * (s₁ i).natAbs ^ 2 := by ring
      _ ≤ 4 * P.squaredNormBound := Nat.mul_le_mul_left 4 (hi_le.trans hnorm)
      _ < P.q ^ 2 := hq
  exact (Nat.pow_lt_pow_iff_left (by omega : 2 ≠ 0)).mp hsq

/-- Under `4 * P.squaredNormBound < P.q ^ 2`, `SigningRelation` and the squared-norm bound alone
imply `verify P h c s₂ = true` without separately requiring `IsCentered P s₁`. -/
theorem verify_of_signingRelation_of_bound {P : VerificationParams}
    (hq : 4 * P.squaredNormBound < P.q ^ 2) {h c : Polynomial P} {s₁ s₂ : IntegerPolynomial P}
    (hrel : SigningRelation P h c s₁ s₂)
    (hnorm : pairSquaredNorm P s₁ s₂ ≤ P.squaredNormBound) :
    verify P h c s₂ = true :=
  verify_of_signingRelation P hrel (isCentered_of_pairSquaredNorm_le hq hnorm) hnorm

/-- For Falcon-512 (`4 * 34034726 < 12289 ^ 2`), any signing relation with squared norm within
`34034726` passes `verify` without a separate centering assumption. -/
theorem verify_of_signingRelation_falcon512 {h c : Polynomial .falcon512}
    {s₁ s₂ : IntegerPolynomial .falcon512}
    (hrel : SigningRelation .falcon512 h c s₁ s₂)
    (hnorm : pairSquaredNorm .falcon512 s₁ s₂ ≤ VerificationParams.falcon512.squaredNormBound) :
    verify .falcon512 h c s₂ = true :=
  verify_of_signingRelation_of_bound (by norm_num [VerificationParams.falcon512]) hrel hnorm

/-- Concrete sharpness for Falcon-1024 (`4 * 70265242 > 12289 ^ 2`): the polynomial with
`s₁ 0 = 6145` satisfies `pairSquaredNorm .falcon1024 s₁ 0 ≤ 70265242`, yet `¬ IsCentered` and
reconstruction flips coordinate `0` from `6145` to `-6144`. -/
theorem not_isCentered_of_pairSquaredNorm_falcon1024 (h : Polynomial .falcon1024) :
    let s₁ : IntegerPolynomial .falcon1024 := fun i => if (i : ℕ) = 0 then 6145 else 0
    pairSquaredNorm .falcon1024 s₁ 0 ≤ VerificationParams.falcon1024.squaredNormBound ∧
      ¬ IsCentered .falcon1024 s₁ ∧
      reconstructFirst .falcon1024 h (reduce .falcon1024 s₁) 0 ⟨0, by decide⟩ = -6144 := by
  intro s₁
  have hsum : (∑ i : Fin VerificationParams.falcon1024.n, (s₁ i).natAbs ^ 2) = 6145 ^ 2 := by
    rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin VerificationParams.falcon1024.n)]
    · simp [s₁]
    · intro j _ hj
      have hj0 : (j : ℕ) ≠ 0 := fun h0 => hj (Fin.ext h0)
      simp [s₁, hj0]
    · simp
  have hnorm : pairSquaredNorm .falcon1024 s₁ 0 ≤
      VerificationParams.falcon1024.squaredNormBound := by
    change (∑ i, (s₁ i).natAbs ^ 2) + (∑ i, ((0 : IntegerPolynomial .falcon1024) i).natAbs ^ 2) ≤
      70265242
    have hzero : (∑ i : Fin VerificationParams.falcon1024.n,
        ((0 : IntegerPolynomial .falcon1024) i).natAbs ^ 2) = 0 := by simp
    rw [hsum, hzero]
    norm_num
  have hnot : ¬ IsCentered .falcon1024 s₁ := by
    intro hc
    have h0 := hc ⟨0, by decide⟩
    have hval : ((6145 : ℤ) : ZMod 12289).valMinAbs = -6144 := by decide
    change ((6145 : ℤ) : ZMod 12289).valMinAbs = 6145 at h0
    rw [hval] at h0
    omega
  have hrec : reconstructFirst .falcon1024 h (reduce .falcon1024 s₁) 0 ⟨0, by decide⟩ = -6144 := by
    have reconstructFirst_zero (P : VerificationParams) (h' c' : Polynomial P) (i : Fin P.n) :
        reconstructFirst P h' c' 0 i = (c'.coeffs i).valMinAbs := by
      have hzero : (reduce P (0 : IntegerPolynomial P)).coeffs = 0 :=
        funext fun _ => by simp [reduce]
      have hrec0 : reconstructResidue P h' c' 0 = c' := by
        ext j
        rw [reconstructResidue, Negacyclic.coeffs_sub, Negacyclic.coeffs_mul, hzero,
          zero_negacyclicMul, sub_zero]
      dsimp only [reconstructFirst, SIS.liftCentered]
      rw [hrec0]
    rw [reconstructFirst_zero]
    have hs0 : (reduce .falcon1024 s₁).coeffs ⟨0, by decide⟩ = ((6145 : ℤ) : ZMod 12289) := by
      rw [reduce, Negacyclic.coeffs_ofCoeffs, Function.comp_apply,
        show s₁ ⟨0, by decide⟩ = 6145 from by simp [s₁]]
      rfl
    rw [hs0]
    decide
  exact ⟨hnorm, hnot, hrec⟩

/-- Whenever `4095 ≤ P.q`, every polynomial in `ReferenceCoefficientRange` is centered modulo
`P.q`. -/
theorem isCentered_of_referenceCoefficientRange {P : VerificationParams} (hq : 4095 ≤ P.q)
    {s : IntegerPolynomial P} (hs : ReferenceCoefficientRange P s) : IsCentered P s :=
  isCentered_of_two_mul_natAbs_lt fun i => lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hs i)) (by omega)

/-- Every polynomial of dimension `P.n` uses at least `9 * P.n` compressed bits. -/
theorem compressedBitLength_ge_nine_mul (P : VerificationParams) (s : IntegerPolynomial P) :
    9 * P.n ≤ compressedBitLength P s := by
  calc 9 * P.n = ∑ _i : Fin P.n, 9 := by simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin P.n, (9 + (s i).natAbs / 128) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_right 9 _

/-- Every polynomial in `ReferenceCoefficientRange` uses at most `24 * P.n` compressed bits. -/
theorem compressedBitLength_le_of_referenceCoefficientRange {P : VerificationParams}
    {s : IntegerPolynomial P} (hs : ReferenceCoefficientRange P s) :
    compressedBitLength P s ≤ 24 * P.n := by
  calc compressedBitLength P s = ∑ i : Fin P.n, (9 + (s i).natAbs / 128) := rfl
    _ ≤ ∑ _i : Fin P.n, 24 := Finset.sum_le_sum fun i _ => by
      have hi := hs i
      omega
    _ = 24 * P.n := by simp [Nat.mul_comm]

/-- A reference-compressible polynomial fits within `3 * P.n` bytes. -/
theorem compressedByteLength_le_of_referenceCoefficientRange {P : VerificationParams}
    {s : IntegerPolynomial P} (hs : ReferenceCoefficientRange P s) :
    compressedByteLength P s ≤ 3 * P.n := by
  rw [compressedByteLength]
  have hle := compressedBitLength_le_of_referenceCoefficientRange hs
  omega

/-- Sharp byte-budget impossibility: whenever `8 * capacityBytes < 9 * P.n`, no polynomial can
satisfy `ReferenceCompressible capacityBytes P s`. -/
theorem not_referenceCompressible_of_capacity_lt {P : VerificationParams} {capacityBytes : ℕ}
    (hcap : 8 * capacityBytes < 9 * P.n) (s : IntegerPolynomial P) :
    ¬ ReferenceCompressible capacityBytes P s := by
  intro ⟨_, hbytes⟩
  have hbit : compressedBitLength P s ≤ 8 * capacityBytes := by
    rw [compressedByteLength] at hbytes
    omega
  have hmin := compressedBitLength_ge_nine_mul P s
  omega

/-- Both Falcon-512 (`625` bytes) and Falcon-1024 (`1239` bytes) satisfy the `9 * n ≤ 8 * capacity`
compression threshold strictly, whereas `575` and `1151` bytes are impossible. -/
theorem falcon_compressedPayloadBytes_feasible :
    9 * VerificationParams.falcon512.n ≤ 8 * falcon512CompressedPayloadBytes ∧
      8 * 575 < 9 * VerificationParams.falcon512.n ∧
      9 * VerificationParams.falcon1024.n ≤ 8 * falcon1024CompressedPayloadBytes ∧
      8 * 1151 < 9 * VerificationParams.falcon1024.n := by
  decide

/-- Squared norm of a centered residue polynomial `reconstructFirst P h c 0` is always at most
`P.n * (P.q / 2) ^ 2`. -/
theorem pairSquaredNorm_reconstructFirst_zero_le (P : VerificationParams) (h c : Polynomial P) :
    pairSquaredNorm P (reconstructFirst P h c 0) 0 ≤ P.n * (P.q / 2) ^ 2 := by
  have : NeZero P.q := ⟨Nat.ne_of_gt P.q_pos⟩
  have hsum : (∑ i : Fin P.n, (reconstructFirst P h c 0 i).natAbs ^ 2) ≤ P.n * (P.q / 2) ^ 2 := by
    calc (∑ i : Fin P.n, (reconstructFirst P h c 0 i).natAbs ^ 2)
        ≤ ∑ _i : Fin P.n, (P.q / 2) ^ 2 := Finset.sum_le_sum fun i _ =>
          Nat.pow_le_pow_left (ZMod.natAbs_valMinAbs_le _) 2
      _ = P.n * (P.q / 2) ^ 2 := by simp
  simpa [pairSquaredNorm] using hsum

/-- Norm-bound triviality threshold: whenever `P.n * (P.q / 2) ^ 2 ≤ P.squaredNormBound`, the
zero vector `s₂ = 0` passes `verify` for every public key `h` and every hash point `c`. -/
theorem verify_zero_eq_true_of_squaredNormBound_ge {P : VerificationParams}
    (hb : P.n * (P.q / 2) ^ 2 ≤ P.squaredNormBound) (h c : Polynomial P) :
    verify P h c 0 = true :=
  (verify_eq_true_iff P h c 0).mpr ((pairSquaredNorm_reconstructFirst_zero_le P h c).trans hb)

/-- Every encoded NIST verification acceptance decodes a unique canonical public key `h` and
accepts the underlying `verifyNistWithXof` check (with `decodePublicKey` injective). -/
theorem verifyNistWithEncodedKey_canonical {P : VerificationParams} {xof : ByteString → ByteString}
    {pk₁ pk₂ signed : ByteString} {h₁ h₂ : Polynomial P}
    (hv : verifyNistWithEncodedKey P xof pk₁ signed = true)
    (hd₁ : decodePublicKey P pk₁ = some h₁)
    (hd₂ : decodePublicKey P pk₂ = some h₂) (heq : h₁ = h₂) :
    verifyNistWithXof P xof h₁ signed = true ∧ pk₁ = pk₂ := by
  obtain ⟨h, hd, hx⟩ := (verifyNistWithEncodedKey_eq_true_iff P xof pk₁ signed).mp hv
  rw [hd₁] at hd
  cases hd
  exact ⟨hx, decodePublicKey_injective hd₁ (hd₂.trans (congrArg some heq.symm))⟩

end VerificationRegimes

/-! ### Section 2: Concrete Bernoulli and BaseSampler sampling bounds -/

section SamplingBounds

/-- Concrete statistical-error budget `((k * δ : ℕ) : ℝ≥0) / 2 ^ 64` for `k` calls to a 64-bit
threshold Bernoulli sampler whose thresholds drift by at most `δ` ULPs. -/
@[expose] noncomputable def berExpError (k δ : ℕ) : ℝ≥0 :=
  ((k * δ : ℕ) : ℝ≥0) / 2 ^ 64

/-- Strict `< 1` regime characterization for `berExpError k δ`. -/
theorem berExpError_lt_one (k δ : ℕ) : berExpError k δ < 1 ↔ k * δ < 2 ^ 64 := by
  rw [berExpError, div_lt_one (by norm_num)]
  exact_mod_cast Iff.rfl

/-- Total-variation closeness of two 64-bit threshold coins separated by at most `δ` ULPs. -/
theorem closeTo_berExpThresholdCoin {t₁ t₂ : BerExpThreshold} {δ : ℕ}
    (hδ : Int.natAbs ((t₁.val : ℤ) - t₂.val) ≤ δ) :
    CloseTo (ProbComp.eval (berExpThresholdCoin t₁)) (ProbComp.eval (berExpThresholdCoin t₂))
      (berExpError 1 δ) := by
  rw [Game.closeTo_iff_advantage_le, Game.advantage, NNReal.nnDist_eq, Game.succProbability,
    Game.succProbability]
  have hp1 : ProbComp.eval (berExpThresholdCoin t₁) true = (t₁.val : ℝ≥0∞) / 2 ^ 64 :=
    eval_berExpThresholdCoin_true t₁
  have hp2 : ProbComp.eval (berExpThresholdCoin t₂) true = (t₂.val : ℝ≥0∞) / 2 ^ 64 :=
    eval_berExpThresholdCoin_true t₂
  rw [hp1, hp2]
  ennreal_to_nnreal [berExpError]
  have hsub1 : (t₁.val : ℝ≥0) - t₂.val ≤ δ := by
    rw [tsub_le_iff_right]
    exact_mod_cast (by omega : t₁.val ≤ δ + t₂.val)
  have hsub2 : (t₂.val : ℝ≥0) - t₁.val ≤ δ := by
    rw [tsub_le_iff_right]
    exact_mod_cast (by omega : t₂.val ≤ δ + t₁.val)
  rw [max_le_iff, one_mul, ← tsub_div, ← tsub_div]
  exact ⟨div_le_div_of_nonneg_right hsub1 (by positivity),
    div_le_div_of_nonneg_right hsub2 (by positivity)⟩

/-- Closeness across `k` independent threshold coin tuples when each index `i` drifts by at most
`δ` ULPs. -/
theorem closeTo_berExpLazyTuple (k δ : ℕ) (t₁ t₂ : Fin k → BerExpThreshold)
    (hδ : ∀ i, Int.natAbs (((t₁ i).val : ℤ) - (t₂ i).val) ≤ δ) :
    CloseTo
      (PMF.piFin fun i => (ProbComp.eval (berExpLazyCoin (t₁ i))).map BerExpLazyResult.accepted)
      (PMF.piFin fun i => ProbComp.eval (berExpThresholdCoin (t₂ i)))
      (berExpError k δ) := by
  have hpi := CloseTo.piFin (p := fun i =>
      (ProbComp.eval (berExpLazyCoin (t₁ i))).map BerExpLazyResult.accepted)
    (q := fun i => ProbComp.eval (berExpThresholdCoin (t₂ i)))
    (δ := (berExpError 1 δ : ℝ≥0∞)) fun i => by
      rw [eval_berExpLazyCoin_accepted]
      exact closeTo_berExpThresholdCoin (hδ i)
  have herr : (k : ℝ≥0∞) * (berExpError 1 δ : ℝ≥0∞) = (berExpError k δ : ℝ≥0∞) := by
    ennreal_to_nnreal [berExpError]
    rw [← mul_div_assoc, ← Nat.cast_mul, one_mul]
  simpa only [herr] using hpi

/-- **Concrete `k`-sample Bernoulli distinguishing bound.** Any `k`-sample distinguisher comparing
lazy byte-by-byte rejection sampling (`berExpLazyCoin`) against possibly quantized 64-bit
thresholds `t₂` within `δ` ULPs has advantage at most `berExpError k δ`, with `0` advantage at
matching thresholds (`δ = 0`). -/
theorem berExpLazy_threshold_indistinguishableWithin (k δ : ℕ)
    (t₁ t₂ : ℕ → Fin k → BerExpThreshold)
    (hδ : ∀ κ i, Int.natAbs (((t₁ κ i).val : ℤ) - (t₂ κ i).val) ≤ δ) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → (Fin k → Bool) → Game) κ => (PMF.piFin fun i =>
        (ProbComp.eval (berExpLazyCoin (t₁ κ i))).map BerExpLazyResult.accepted) >>= D κ)
      (fun (D : ℕ → (Fin k → Bool) → Game) κ =>
        (PMF.piFin fun i => ProbComp.eval (berExpThresholdCoin (t₂ κ i))) >>= D κ)
      (fun _ (_ : Unit) _ => True) (fun _ _ => berExpError k δ) :=
  fun κ _ D _ => Game.advantage_bind_le_of_closeTo
    (closeTo_berExpLazyTuple k δ (t₁ κ) (t₂ κ) (hδ κ)) (D κ)

/-- Exact zero distinguishing advantage between `berExpLazyCoin` and `berExpThresholdCoin` on
matching thresholds across any `k` draws. -/
theorem berExpLazy_threshold_exact_indistinguishableWithin (k : ℕ)
    (t : ℕ → Fin k → BerExpThreshold) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → (Fin k → Bool) → Game) κ => (PMF.piFin fun i =>
        (ProbComp.eval (berExpLazyCoin (t κ i))).map BerExpLazyResult.accepted) >>= D κ)
      (fun (D : ℕ → (Fin k → Bool) → Game) κ =>
        (PMF.piFin fun i => ProbComp.eval (berExpThresholdCoin (t κ i))) >>= D κ)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  simpa [berExpError] using
    berExpLazy_threshold_indistinguishableWithin k 0 t t (fun _ _ => by simp)

/-- Embed the 63-bit `ApproxExp` fixed-point scaling value into `BerExpThreshold` (`< 2 ^ 64`). -/
@[expose] def approxExpThreshold (x : ApproxExpExponentInput)
    (ccs : ApproxExpScalingInput) : BerExpThreshold :=
  ⟨approxExpFixedPoint x ccs,
    lt_of_le_of_lt (approxExpFixedPoint_le_scale x ccs) (by norm_num [approxExpScale])⟩

/-- Fixed-point `ApproxExp` approximation closeness: if `approxExpFixedPoint` is within `δ` ULPs
of a target threshold `target`, `berExpLazyCoin (approxExpThreshold x ccs)` is within
`berExpError 1 δ` statistical distance of `berExpThresholdCoin target`. -/
theorem closeTo_berExpLazyCoin_approxExp {x : ApproxExpExponentInput}
    {ccs : ApproxExpScalingInput} {target : BerExpThreshold} {δ : ℕ}
    (hδ : Int.natAbs (((approxExpThreshold x ccs).val : ℤ) - target.val) ≤ δ) :
    CloseTo ((ProbComp.eval (berExpLazyCoin (approxExpThreshold x ccs))).map
        BerExpLazyResult.accepted)
      (ProbComp.eval (berExpThresholdCoin target)) (berExpError 1 δ) := by
  rw [eval_berExpLazyCoin_accepted]
  exact closeTo_berExpThresholdCoin hδ

/-- Concrete endpoint separation of `berExpThresholdCoin`: thresholds `0` and `2 ^ 64 - 1` have
advantage `1 - 1 / 2 ^ 64`. -/
theorem advantage_berExpThresholdCoin_endpoints :
    Game.advantage
        (ProbComp.eval (berExpThresholdCoin ⟨0, by norm_num⟩))
        (ProbComp.eval (berExpThresholdCoin ⟨2 ^ 64 - 1, by norm_num⟩)) =
      1 - 1 / (2 ^ 64 : ℝ≥0) := by
  rw [Game.advantage, NNReal.nnDist_eq, Game.succProbability, Game.succProbability,
    eval_berExpThresholdCoin_true, eval_berExpThresholdCoin_true]
  ennreal_to_nnreal
  rw [eq_comm, tsub_eq_iff_eq_add_of_le (div_le_self zero_le_one (by norm_num))]
  norm_num

/-- Exact first-byte early-stop probability of `berExpLazyCoin`: `255 / 256` of draws finish after
reading a single random byte (`bytesRead = 1`). -/
theorem eval_berExpLazyCoin_bytesRead_eq_one (threshold : BerExpThreshold) :
    ((ProbComp.eval (berExpLazyCoin threshold)).map
        fun r => decide (r.bytesRead = 1)) true = (255 : ENNReal) / 2 ^ 8 := by
  have hdisj : ∀ r ∈ (ProbComp.eval (berExpLazyCoin threshold)).support,
      decide (r.bytesRead = 1) = !decide (1 < r.bytesRead) := by
    intro r hr
    have hge := (mem_support_berExpLazyCoin_bytesRead hr).1
    cases eq_or_lt_of_le hge with
    | inl h => simp [← h]
    | inr h => simp [h, Nat.ne_of_gt h]
  have hmap : (ProbComp.eval (berExpLazyCoin threshold)).map (fun r => decide (r.bytesRead = 1)) =
      ((ProbComp.eval (berExpLazyCoin threshold)).map
        (fun r => decide (1 < r.bytesRead))).map Bool.not := by
    rw [PMF.map_comp]
    ext b
    simp only [PMF.map_apply, Function.comp_apply]
    refine tsum_congr fun r => ?_
    by_cases hr : r ∈ (ProbComp.eval (berExpLazyCoin threshold)).support
    · rw [hdisj r hr]
    · have hr0 : ProbComp.eval (berExpLazyCoin threshold) r = 0 :=
        not_not.mp ((PMF.mem_support_iff _ r).not.mp hr)
      simp [hr0]
  have hsum : ((ProbComp.eval (berExpLazyCoin threshold)).map
        (fun r => decide (1 < r.bytesRead))) true +
      ((ProbComp.eval (berExpLazyCoin threshold)).map
        (fun r => decide (1 < r.bytesRead))) false = 1 :=
    PMF.apply_true_add_apply_false _
  rw [eval_berExpLazyCoin_bytesRead_gt_one] at hsum
  have hfalse : ((ProbComp.eval (berExpLazyCoin threshold)).map
        (fun r => decide (1 < r.bytesRead))) false = (255 : ENNReal) / 2 ^ 8 := by
    ennreal_to_nnreal at hsum ⊢
    have hsub : (((ProbComp.eval (berExpLazyCoin threshold)).map
        (fun r => decide (1 < r.bytesRead))) false).toNNReal = 1 - 1 / (2 ^ 8 : ℝ≥0) :=
      eq_tsub_of_add_eq (by simpa [add_comm] using hsum)
    have hsub2 : (1 : ℝ≥0) - 1 / 2 ^ 8 = 255 / 2 ^ 8 := (eq_tsub_of_add_eq (by norm_num)).symm
    exact hsub.trans hsub2
  simpa [hmap, Bool.not_eq_true'] using hfalse

/-- Exact `BaseSampler` tail probability above any threshold index `i : Fin 18`:
`Pr[i < z] = baseSamplerReverseCumulativeThreshold i / 2 ^ 72`. -/
theorem eval_baseSampler_gt (i : Fin 18) :
    ((ProbComp.eval baseSampler).map fun z => decide (i.val < z.val)) true =
      (baseSamplerReverseCumulativeThreshold i : ENNReal) / 2 ^ 72 := by
  rw [PMF.map_apply, tsum_fintype]
  trans (∑ z : BaseSamplerOutput,
      if i.val < z.val then ProbComp.eval baseSampler z else 0)
  · refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : i.val < z.val <;> simp [hz, eq_comm]
  · rw [← Finset.sum_filter]
    simp_rw [eval_baseSampler, ENNReal.div_eq_inv_mul]
    rw [← Finset.mul_sum, ← Nat.cast_sum, baseSampler_reverseCumulativeThreshold_eq_sum]

end SamplingBounds

/-! ### Section 3: Plain-model `[1 | h]` NTRU-SIS reductions and finite control -/

section NTRUSIS

/-- One-by-two module matrix `[1 | h]` over `ZMod P.q[X]/(X^P.n + 1)` representing Falcon's
linear verification equation `s₁ + s₂ * h = 0`. -/
@[expose] def falconVerificationModuleMatrix (P : VerificationParams) (h : Polynomial P) :
    Matrix (Fin 1) (Fin 2) (Fin P.n → ZMod P.q) :=
  Matrix.of fun _ j => ![(1 : Polynomial P).coeffs, h.coeffs] j

/-- Unstructured `P.n × (2 * P.n)` NTRU-SIS parity-check matrix for `[1 | h]`. -/
@[expose] def falconVerificationMatrix (P : VerificationParams) (h : Polynomial P) :
    Matrix (Fin P.n) (Fin (2 * P.n)) (ZMod P.q) :=
  (expandModuleMatrix (falconVerificationModuleMatrix P h)).submatrix
    (finCongr (Nat.one_mul P.n).symm) id

/-- Concatenated integer vector `(s₁, s₂) ∈ ℤ^(2 * P.n)` corresponding to a Falcon pair. -/
@[expose] def falconPairVec (P : VerificationParams) (s₁ s₂ : IntegerPolynomial P) :
    Fin (2 * P.n) → ℤ :=
  flattenPolyVec ![s₁, s₂]

/-- Multiplying `falconVerificationMatrix P h` by `(s₁, s₂)` modulo `P.q` yields the coefficients
of `reduce P s₁ + reduce P s₂ * h`. -/
theorem falconVerificationMatrix_mulVec_falconPairVec (P : VerificationParams)
    (h : Polynomial P) (s₁ s₂ : IntegerPolynomial P) :
    falconVerificationMatrix P h *ᵥ (Int.cast ∘ falconPairVec P s₁ s₂) =
      (reduce P s₁ + reduce P s₂ * h).coeffs := by
  have hcast : (Int.cast ∘ falconPairVec P s₁ s₂ : Fin (2 * P.n) → ZMod P.q) =
      flattenPolyVec ![(reduce P s₁).coeffs, (reduce P s₂).coeffs] := by
    funext k
    obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective k
    fin_cases j <;> simp [falconPairVec, flattenPolyVec_apply, reduce]
  have hmod : (expandModuleMatrix (falconVerificationModuleMatrix P h)) *ᵥ
        flattenPolyVec ![(reduce P s₁).coeffs, (reduce P s₂).coeffs] =
      flattenPolyVec (fun _ : Fin 1 => (reduce P s₁ + reduce P s₂ * h).coeffs) := by
    rw [expandModuleMatrix_mulVec]
    congr 1
    funext r
    fin_cases r
    dsimp only [moduleSISMap, innerPoly]
    rw [Fin.sum_univ_two]
    simp only [falconVerificationModuleMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Negacyclic.one_negacyclicMul,
      Negacyclic.coeffs_add, Negacyclic.coeffs_mul]
    rw [negacyclicMul_comm h.coeffs (reduce P s₂).coeffs]
  ext i
  have hi : finProdFinEquiv (0, i) = finCongr (Nat.one_mul P.n).symm i := by
    ext
    simp [finProdFinEquiv]
  rw [falconVerificationMatrix, hcast]
  have hsub : ((expandModuleMatrix (falconVerificationModuleMatrix P h)).submatrix
      (finCongr (Nat.one_mul P.n).symm) id *ᵥ
        flattenPolyVec ![(reduce P s₁).coeffs, (reduce P s₂).coeffs]) i =
      (expandModuleMatrix (falconVerificationModuleMatrix P h) *ᵥ
        flattenPolyVec ![(reduce P s₁).coeffs, (reduce P s₂).coeffs])
          (finCongr (Nat.one_mul P.n).symm i) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hsub, hmod, ← hi, flattenPolyVec_apply]

/-- The parity-check equation `falconVerificationMatrix P h *ᵥ (s₁, s₂) = 0` holds modulo `P.q` if
and only if `SigningRelation P h 0 s₁ s₂` holds. -/
theorem falconVerificationMatrix_mulVec_eq_zero_iff (P : VerificationParams) (h : Polynomial P)
    (s₁ s₂ : IntegerPolynomial P) :
    falconVerificationMatrix P h *ᵥ (Int.cast ∘ falconPairVec P s₁ s₂) = 0 ↔
      SigningRelation P h 0 s₁ s₂ := by
  rw [falconVerificationMatrix_mulVec_falconPairVec, SigningRelation]
  constructor
  · intro heq
    exact Negacyclic.ext (funext fun i => congrFun heq i)
  · intro heq
    rw [heq]
    rfl

/-- Sum of squares of `falconPairVec P s₁ s₂` equals `pairSquaredNorm P s₁ s₂`. -/
theorem sum_sq_falconPairVec (P : VerificationParams) (s₁ s₂ : IntegerPolynomial P) :
    (∑ k : Fin (2 * P.n), (falconPairVec P s₁ s₂ k : ℝ) ^ 2) = (pairSquaredNorm P s₁ s₂ : ℝ) := by
  have hsum : (∑ k : Fin (2 * P.n), (falconPairVec P s₁ s₂ k).natAbs ^ 2) =
      pairSquaredNorm P s₁ s₂ := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [falconPairVec, flattenPolyVec_apply, pairSquaredNorm]
  rw [← hsum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (falconPairVec P s₁ s₂ k) ^ 2 = ((falconPairVec P s₁ s₂ k).natAbs : ℤ) ^ 2 :=
    (Int.natAbs_sq (falconPairVec P s₁ s₂ k)).symm
  rw [← Int.cast_pow, hk, Int.cast_pow, Int.cast_natCast]

/-- Nonzero characterization of `falconPairVec`. -/
theorem falconPairVec_ne_zero_iff {P : VerificationParams} {s₁ s₂ : IntegerPolynomial P} :
    falconPairVec P s₁ s₂ ≠ 0 ↔ s₁ ≠ 0 ∨ s₂ ≠ 0 := by
  rw [falconPairVec, ne_eq, ← flattenPolyVec_zero, flattenPolyVec_injective.eq_iff]
  constructor
  · intro hne
    by_contra h
    push Not at h
    exact hne (by ext j i; fin_cases j <;> simp [h])
  · rintro (hs₁ | hs₂) heq
    · exact hs₁ (by simpa using congrFun heq 0)
    · exact hs₂ (by simpa using congrFun heq 1)

private theorem list_ofFn_falconPairVec {P : VerificationParams} (s₁ s₂ : IntegerPolynomial P) :
    List.ofFn (falconPairVec P s₁ s₂) = List.ofFn s₁ ++ List.ofFn s₂ := by
  refine List.ext_getElem (by simp [Nat.two_mul]) fun k hk _ => ?_
  simp only [List.length_ofFn] at hk
  rw [List.getElem_ofFn]
  by_cases hlt : k < P.n
  · have hfin : (⟨k, hk⟩ : Fin (2 * P.n)) = finProdFinEquiv (0, ⟨k, hlt⟩) := by
      ext; simp [finProdFinEquiv]
    rw [hfin, falconPairVec, flattenPolyVec_apply, Matrix.cons_val_zero,
      List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
  · have hge : P.n ≤ k := Nat.le_of_not_lt hlt
    have hsub : k - P.n < P.n := by omega
    have hfin : (⟨k, hk⟩ : Fin (2 * P.n)) = finProdFinEquiv (1, ⟨k - P.n, hsub⟩) := by
      ext; simp [finProdFinEquiv, hge]
    rw [hfin, falconPairVec, flattenPolyVec_apply, Matrix.cons_val_one,
      List.getElem_append_right (by simp [hge])]
    simp

/-- Reconstruction of `s₁ := reconstructFirst P h c s₂` always satisfies `SigningRelation`. -/
theorem signingRelation_reconstructFirst (P : VerificationParams) (h c : Polynomial P)
    (s₂ : IntegerPolynomial P) : SigningRelation P h c (reconstructFirst P h c s₂) s₂ := by
  rw [SigningRelation]
  ext i
  simp [reconstructFirst, reduce, SIS.intCast_comp_liftCentered, reconstructResidue]

/-- **Zero-point verification to `[1 | h]` `ℓ₂`-SIS.** Any nonzero accepted signature `s₂` at
target `0` yields an `ℓ₂`-SIS solution for `falconVerificationMatrix P h` of norm at most
`√P.squaredNormBound`. -/
theorem isEll2Solution_falconVerificationMatrix_of_verify_zero {P : VerificationParams}
    {h : Polynomial P} {s₂ : IntegerPolynomial P} (hs₂ : s₂ ≠ 0)
    (hv : verify P h 0 s₂ = true) :
    SIS.IsEll2Solution (falconVerificationMatrix P h) (Real.sqrt P.squaredNormBound)
      (falconPairVec P (reconstructFirst P h 0 s₂) s₂) := by
  have hnorm : pairSquaredNorm P (reconstructFirst P h 0 s₂) s₂ ≤ P.squaredNormBound :=
    (verify_eq_true_iff P h 0 s₂).mp hv
  refine ⟨falconPairVec_ne_zero_iff.mpr (Or.inr hs₂), ?_, ?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.norm_sq_eq]
    have hnormSq : (∑ i : Fin (2 * P.n),
        ‖(WithLp.toLp 2 fun j => (falconPairVec P (reconstructFirst P h 0 s₂) s₂ j : ℝ)).ofLp i‖ ^
          2) = (pairSquaredNorm P (reconstructFirst P h 0 s₂) s₂ : ℝ) := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        sum_sq_falconPairVec P (reconstructFirst P h 0 s₂) s₂
    rw [hnormSq, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast hnorm
  · exact (falconVerificationMatrix_mulVec_eq_zero_iff P h _ s₂).mpr
      (signingRelation_reconstructFirst P h 0 s₂)

/-- Auxiliary quadratic bound: `(a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2)` summed coordinatewise bounds the
squared Euclidean norm of `u - v`. -/
private theorem sum_sq_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (∑ i, (u i - v i) ^ 2) ≤ 2 * (∑ i, u i ^ 2 + ∑ i, v i ^ 2) := by
  calc (∑ i, (u i - v i) ^ 2)
      ≤ ∑ i, 2 * (u i ^ 2 + v i ^ 2) :=
          Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i + v i)]
    _ = 2 * (∑ i, u i ^ 2 + ∑ i, v i ^ 2) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]

/-- **Shared-point collision to `[1 | h]` `ℓ₂`-SIS.** Two distinct valid signatures `s₂ ≠ s₂'` for
the same target `c` yield a nonzero `ℓ₂`-SIS solution for `falconVerificationMatrix P h` of norm at
most `2 * √P.squaredNormBound`. -/
theorem isEll2Solution_falconVerificationMatrix_of_verify_collision {P : VerificationParams}
    {h c : Polynomial P} {s₂ s₂' : IntegerPolynomial P} (hne : s₂ ≠ s₂')
    (hv : verify P h c s₂ = true) (hv' : verify P h c s₂' = true) :
    SIS.IsEll2Solution (falconVerificationMatrix P h) (2 * Real.sqrt P.squaredNormBound)
      (falconPairVec P (reconstructFirst P h c s₂ - reconstructFirst P h c s₂') (s₂ - s₂')) := by
  set s₁ := reconstructFirst P h c s₂
  set s₁' := reconstructFirst P h c s₂'
  have hrel : SigningRelation P h 0 (s₁ - s₁') (s₂ - s₂') := by
    have h1 := signingRelation_reconstructFirst P h c s₂
    have h2 := signingRelation_reconstructFirst P h c s₂'
    have hred₁ : reduce P (s₁ - s₁') = reduce P s₁ - reduce P s₁' := by ext i; simp [reduce]
    have hred₂ : reduce P (s₂ - s₂') = reduce P s₂ - reduce P s₂' := by ext i; simp [reduce]
    rw [SigningRelation, hred₁, hred₂]
    calc reduce P s₁ - reduce P s₁' + (reduce P s₂ - reduce P s₂') * h
        = (reduce P s₁ + reduce P s₂ * h) - (reduce P s₁' + reduce P s₂' * h) := by ring
      _ = 0 := by rw [h1, h2, sub_self]
  have hnorm₁ : pairSquaredNorm P s₁ s₂ ≤ P.squaredNormBound :=
    (verify_eq_true_iff P h c s₂).mp hv
  have hnorm₂ : pairSquaredNorm P s₁' s₂' ≤ P.squaredNormBound :=
    (verify_eq_true_iff P h c s₂').mp hv'
  have hsum : (∑ k : Fin (2 * P.n), (falconPairVec P (s₁ - s₁') (s₂ - s₂') k : ℝ) ^ 2) ≤
      (2 * Real.sqrt P.squaredNormBound) ^ 2 := by
    have hpt : ∀ k : Fin (2 * P.n), (falconPairVec P (s₁ - s₁') (s₂ - s₂') k : ℝ) =
        (falconPairVec P s₁ s₂ k : ℝ) - (falconPairVec P s₁' s₂' k : ℝ) := by
      intro k
      obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
      fin_cases j <;> simp [falconPairVec, flattenPolyVec_apply]
    have hle := sum_sq_sub_le (fun k => (falconPairVec P s₁ s₂ k : ℝ))
      (fun k => (falconPairVec P s₁' s₂' k : ℝ))
    calc (∑ k, (falconPairVec P (s₁ - s₁') (s₂ - s₂') k : ℝ) ^ 2)
        = ∑ k, ((falconPairVec P s₁ s₂ k : ℝ) - (falconPairVec P s₁' s₂' k : ℝ)) ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [hpt k]
      _ ≤ 2 * (∑ k, (falconPairVec P s₁ s₂ k : ℝ) ^ 2 +
            ∑ k, (falconPairVec P s₁' s₂' k : ℝ) ^ 2) := hle
      _ = 2 * ((pairSquaredNorm P s₁ s₂ : ℝ) + (pairSquaredNorm P s₁' s₂' : ℝ)) := by
          rw [sum_sq_falconPairVec, sum_sq_falconPairVec]
      _ ≤ 2 * ((P.squaredNormBound : ℝ) + (P.squaredNormBound : ℝ)) := by
          gcongr
      _ = (2 * Real.sqrt P.squaredNormBound) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
  refine ⟨falconPairVec_ne_zero_iff.mpr (Or.inr (sub_ne_zero.mpr hne)), ?_, ?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using hsum
  · exact (falconVerificationMatrix_mulVec_eq_zero_iff P h _ _).mpr hrel

/-- Uniform family of Falcon parameter sets indexed by the security parameter `κ`, with positive
ring dimensions and uniform polynomial-time computable dimension, modulus, and norm bound. -/
structure FalconFamily where
  /-- Falcon verification parameters at security parameter `κ`. -/
  params : ℕ → VerificationParams
  /-- Ring dimension is positive at every security parameter. -/
  n_pos : ∀ κ, 0 < (params κ).n
  /-- Dimension `n κ` is computable in unary polynomial time from unary `κ`. -/
  n_poly : ComputableInPolyTime (fun κ => (params κ).n) encUnary encUnary
  /-- Modulus `q κ` is computable in binary polynomial time from unary `κ`. -/
  q_poly : ComputableInPolyTime (fun κ => (params κ).q) encUnary encNat
  /-- Squared-norm bound is computable in binary polynomial time from unary `κ`. -/
  bound_poly : ComputableInPolyTime (fun κ => (params κ).squaredNormBound) encUnary encNat

namespace FalconFamily

attribute [local fun_prop] FalconFamily.n_poly FalconFamily.q_poly FalconFamily.bound_poly

instance (F : FalconFamily) (κ : ℕ) : NeZero (F.params κ).q :=
  ⟨Nat.ne_of_gt (F.params κ).q_pos⟩

/-- Input `(κ, h)` to a zero-point Falcon verification adversary. -/
structure KeyInput (F : FalconFamily) where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Falcon public key polynomial `h`. -/
  key : Polynomial (F.params secParam)

/-- Word representation of `KeyInput F` using canonical modulus residues. -/
@[expose] def KeyInput.words {F : FalconFamily} (x : KeyInput F) : ℕ × List ℕ :=
  (x.secParam, polyResidues x.key.coeffs)

/-- A `KeyInput F` is determined by its word representation. -/
theorem KeyInput.words_injective {F : FalconFamily} :
    Function.Injective (KeyInput.words (F := F)) := by
  rintro ⟨κ, h⟩ ⟨κ', h'⟩ heq
  simp only [KeyInput.words, Prod.mk.injEq] at heq
  obtain ⟨rfl, hh⟩ := heq
  exact congrArg (KeyInput.mk κ) (Negacyclic.ext (funext (congrFun (polyResidues_injective hh))))

/-- Canonical bitstring encoding of `KeyInput F`. -/
@[expose] def encKeyInput (F : FalconFamily) : KeyInput F ↪ List Bool :=
  (⟨KeyInput.words, KeyInput.words_injective⟩ : KeyInput F ↪ _).trans
    (encProd encUnary (encList encNat))

/-- Input `(κ, h, c)` to a shared-point Falcon collision adversary. -/
structure ChallengeInput (F : FalconFamily) where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Falcon public key polynomial `h`. -/
  key : Polynomial (F.params secParam)
  /-- Target polynomial `c`. -/
  target : Polynomial (F.params secParam)

/-- Word representation of `ChallengeInput F`. -/
@[expose] def ChallengeInput.words {F : FalconFamily} (x : ChallengeInput F) :
    ℕ × (List ℕ × List ℕ) :=
  (x.secParam, (polyResidues x.key.coeffs, polyResidues x.target.coeffs))

/-- A `ChallengeInput F` is determined by its word representation. -/
theorem ChallengeInput.words_injective {F : FalconFamily} :
    Function.Injective (ChallengeInput.words (F := F)) := by
  rintro ⟨κ, h, c⟩ ⟨κ', h', c'⟩ heq
  simp only [ChallengeInput.words, Prod.mk.injEq] at heq
  obtain ⟨rfl, hh, hc⟩ := heq
  rw [Negacyclic.ext (funext (congrFun (polyResidues_injective hh))),
    Negacyclic.ext (funext (congrFun (polyResidues_injective hc)))]

/-- Canonical bitstring encoding of `ChallengeInput F`. -/
@[expose] def encChallengeInput (F : FalconFamily) : ChallengeInput F ↪ List Bool :=
  (⟨ChallengeInput.words, ChallengeInput.words_injective⟩ : ChallengeInput F ↪ _).trans
    (encProd encUnary (encProd (encList encNat) (encList encNat)))

/-- Input `(κ, A)` to a parity-check `ℓ₂`-SIS solver over `FalconFamily`. -/
structure SISInput (F : FalconFamily) where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Parity-check matrix `A` of shape `P.n × (2 * P.n)`. -/
  matrix : Matrix (Fin (F.params secParam).n) (Fin (2 * (F.params secParam).n))
    (ZMod (F.params secParam).q)

/-- Word representation `(κ, SIS.encodeMatrix A)` matching `SISParams.encInput`. -/
@[expose] def SISInput.words {F : FalconFamily} (x : SISInput F) : ℕ × List Bool :=
  (x.secParam, SIS.encodeMatrix x.matrix)

/-- A `SISInput F` is determined by its word representation. -/
theorem SISInput.words_injective {F : FalconFamily} :
    Function.Injective (SISInput.words (F := F)) := by
  rintro ⟨κ, A⟩ ⟨κ', A'⟩ heq
  simp only [SISInput.words, Prod.mk.injEq] at heq
  obtain ⟨rfl, hA⟩ := heq
  rw [SIS.encodeMatrix_injective hA]

/-- Canonical bitstring encoding of `SISInput F`. -/
@[expose] def encSISInput (F : FalconFamily) : SISInput F ↪ List Bool :=
  (⟨SISInput.words, SISInput.words_injective⟩ : SISInput F ↪ _).trans
    (encProd encUnary encBits)

/-- Solver family producing candidate nonzero zero-hash signatures `s₂`. -/
abbrev ZeroSolver (F : FalconFamily) : Type :=
  (κ : ℕ) → Polynomial (F.params κ) → ProbComp (IntegerPolynomial (F.params κ))

/-- Solver family producing candidate distinct collisions `(s₂, s₂')`. -/
abbrev CollisionSolver (F : FalconFamily) : Type :=
  (κ : ℕ) → Polynomial (F.params κ) → Polynomial (F.params κ) →
    ProbComp (IntegerPolynomial (F.params κ) × IntegerPolynomial (F.params κ))

/-- Solver family for `[1 | h]` `ℓ₂`-SIS instances over `FalconFamily`. -/
abbrev Ell2SISSolver (F : FalconFamily) : Type :=
  (κ : ℕ) →
    Matrix (Fin (F.params κ).n) (Fin (2 * (F.params κ).n)) (ZMod (F.params κ).q) →
    ProbComp (Fin (2 * (F.params κ).n) → ℤ)

/-- Uniform strict-PPT admissibility for zero-hash Falcon solvers. -/
@[expose] def ZeroSolver.IsPPT {F : FalconFamily} (S : ZeroSolver F) : Prop :=
  IsPPTOn (encKeyInput F) encBits fun x => SIS.encodeVec <$> S x.secParam x.key

/-- Uniform strict-PPT admissibility for shared-point Falcon collision solvers. -/
@[expose] def CollisionSolver.IsPPT {F : FalconFamily} (S : CollisionSolver F) : Prop :=
  IsPPTOn (encChallengeInput F) (encProd encBits encBits) fun x =>
    (fun p => (SIS.encodeVec p.1, SIS.encodeVec p.2)) <$> S x.secParam x.key x.target

/-- Uniform strict-PPT admissibility for `[1 | h]` `ℓ₂`-SIS solvers. -/
@[expose] def Ell2SISSolver.IsPPT {F : FalconFamily} (S : Ell2SISSolver F) : Prop :=
  IsPPTOn (encSISInput F) encBits fun x => SIS.encodeVec <$> S x.secParam x.matrix

/-- Uniform strict-PPT admissibility for a randomized challenge sampler `target`. -/
@[expose] def TargetSampler.IsPPT (F : FalconFamily)
    (target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ))) : Prop :=
  IsPPTOn (encKeyInput F) (encList encNat) fun x =>
    (fun c => polyResidues c.coeffs) <$> target x.secParam x.key

/-- Finite-control admissibility for zero-hash Falcon solvers. -/
abbrev WithinFalconZeroControl (F : FalconFamily) (_n : ℕ) (B : ControlProfile)
    (S : ZeroSolver F) : Prop :=
  WithinControlProfile (encKeyInput F) encBits _n B fun x =>
    SIS.encodeVec <$> S x.secParam x.key

/-- Finite-control admissibility for shared-point Falcon collision solvers. -/
abbrev WithinFalconCollisionControl (F : FalconFamily) (_n : ℕ) (B : ControlProfile)
    (S : CollisionSolver F) : Prop :=
  WithinControlProfile (encChallengeInput F) (encProd encBits encBits) _n B fun x =>
    (fun p => (SIS.encodeVec p.1, SIS.encodeVec p.2)) <$> S x.secParam x.key x.target

/-- Finite-control admissibility for `[1 | h]` `ℓ₂`-SIS solvers. -/
abbrev WithinFalconSISControl (F : FalconFamily) (_n : ℕ) (B : ControlProfile)
    (S : Ell2SISSolver F) : Prop :=
  WithinControlProfile (encSISInput F) encBits _n B fun x =>
    SIS.encodeVec <$> S x.secParam x.matrix

/-- Concrete game for finding a nonzero accepted zero-point signature `s₂` under `setup`. -/
@[expose] noncomputable def falconVerifyZeroGame (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) (S : ZeroSolver F) (κ : ℕ) : Game :=
  (setup κ).bind fun h =>
    (ProbComp.eval (S κ h)).map fun s₂ => decide (s₂ ≠ 0 ∧ verify (F.params κ) h 0 s₂ = true)

/-- Concrete game for finding two distinct accepted signatures `(s₂, s₂')` at shared target `c`
sampled from `target κ h`. -/
@[expose] noncomputable def falconVerifyCollisionGame (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ)))
    (target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ)))
    (S : CollisionSolver F) (κ : ℕ) : Game :=
  (setup κ).bind fun h =>
    ProbComp.eval do
      let c ← target κ h
      let (s₂, s₂') ← S κ h c
      pure (decide (s₂ ≠ s₂' ∧ verify (F.params κ) h c s₂ = true ∧
        verify (F.params κ) h c s₂' = true))

/-- Concrete `[1 | h]` NTRU-SIS game for `falconVerificationMatrix (F.params κ) h` at norm
threshold `β κ`. -/
@[expose] noncomputable def falconParityEll2SISGame (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) (β : ℕ → ℝ)
    (S : Ell2SISSolver F) (κ : ℕ) : Game :=
  open Classical in
  (setup κ).bind fun h =>
    let A := falconVerificationMatrix (F.params κ) h
    (ProbComp.eval (S κ A)).map fun z => decide (SIS.IsEll2Solution A (β κ) z)

/-- Asymptotic security against uniform strict-PPT zero-point Falcon solvers. -/
@[expose] def FalconVerifyZeroSecure (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) : Prop :=
  Game.Indistinguishable (falconVerifyZeroGame F setup) (fun _ _ => PMF.pure false)
    ZeroSolver.IsPPT

/-- Asymptotic security against uniform strict-PPT shared-point Falcon collision solvers. -/
@[expose] def FalconVerifyCollisionSecure (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ)))
    (target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ))) : Prop :=
  Game.Indistinguishable (falconVerifyCollisionGame F setup target) (fun _ _ => PMF.pure false)
    CollisionSolver.IsPPT

/-- Asymptotic `[1 | h]` NTRU-SIS hardness against uniform strict-PPT solvers. -/
@[expose] def FalconParityEll2SISHard (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) (β : ℕ → ℝ) : Prop :=
  Game.Indistinguishable (falconParityEll2SISGame F setup β) (fun _ _ => PMF.pure false)
    Ell2SISSolver.IsPPT

/-- Extract column `P.n` (the first column of the `h` block) from `A` as a polynomial `h`. -/
@[expose] def extractFalconKey {P : VerificationParams} (hn : 0 < P.n)
    (A : Matrix (Fin P.n) (Fin (2 * P.n)) (ZMod P.q)) : Polynomial P :=
  Negacyclic.ofCoeffs fun i => A i ⟨P.n, by omega⟩

/-- On `falconVerificationMatrix P h`, `extractFalconKey` recovers `h` exactly. -/
@[simp] theorem extractFalconKey_falconVerificationMatrix {P : VerificationParams} (hn : 0 < P.n)
    (h : Polynomial P) : extractFalconKey hn (falconVerificationMatrix P h) = h := by
  ext i
  rw [extractFalconKey, Negacyclic.coeffs_ofCoeffs, falconVerificationMatrix,
    Matrix.submatrix_apply, id_eq]
  have hrow : finCongr (Nat.one_mul P.n).symm i = finProdFinEquiv (0, i) := by
    ext
    simp [finProdFinEquiv]
  have hcol : (⟨P.n, by omega⟩ : Fin (2 * P.n)) =
      finProdFinEquiv ((1 : Fin 2), (⟨0, hn⟩ : Fin P.n)) := by
    ext
    simp [finProdFinEquiv]
  rw [hrow, hcol, expandModuleMatrix_apply, falconVerificationModuleMatrix, Matrix.of_apply]
  simp only [Matrix.cons_val_one, rotMatrix]
  exact congrArg h.coeffs (Fin.ext (Nat.sub_zero i.val))

/-- Explicit reduction from zero-point verification to `[1 | h]` `ℓ₂`-SIS. -/
@[expose] noncomputable def falconZeroToEll2Solver (F : FalconFamily) (S : ZeroSolver F) :
    Ell2SISSolver F := fun κ A => do
  let h := extractFalconKey (F.n_pos κ) A
  let s₂ ← S κ h
  pure (falconPairVec (F.params κ) (reconstructFirst (F.params κ) h 0 s₂) s₂)

/-- Explicit reduction from shared-point collision finding (sampling `c ← target κ h`) to
`[1 | h]` `ℓ₂`-SIS. -/
@[expose] noncomputable def falconCollisionToEll2Solver (F : FalconFamily)
    (target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ)))
    (S : CollisionSolver F) : Ell2SISSolver F := fun κ A => do
  let h := extractFalconKey (F.n_pos κ) A
  let c ← target κ h
  let (s₂, s₂') ← S κ h c
  pure (falconPairVec (F.params κ)
    (reconstructFirst (F.params κ) h c s₂ - reconstructFirst (F.params κ) h c s₂') (s₂ - s₂'))

/-- Game-success domination for `falconZeroToEll2Solver`. -/
theorem succProbability_falconVerifyZero_le_ell2SIS (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) (β : ℕ → ℝ) (S : ZeroSolver F) (κ : ℕ)
    (hβ : Real.sqrt (F.params κ).squaredNormBound ≤ β κ) :
    Game.succProbability (falconVerifyZeroGame F setup S κ) ≤
      Game.succProbability (falconParityEll2SISGame F setup β (falconZeroToEll2Solver F S) κ) := by
  classical
  refine Game.succProbability_mono ?_
  rw [falconVerifyZeroGame, falconParityEll2SISGame, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun h => ?_
  gcongr
  simp only [falconZeroToEll2Solver, extractFalconKey_falconVerificationMatrix (F.n_pos κ) h,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  rw [PMF.map_apply, PMF.bind_apply]
  simp only [PMF.pure_apply, mul_ite, mul_one, mul_zero]
  refine tsum_le_tsum fun s₂ => ?_
  by_cases hs : s₂ ≠ 0 ∧ verify (F.params κ) h 0 s₂ = true
  · have h0 := isEll2Solution_falconVerificationMatrix_of_verify_zero hs.1 hs.2
    have hsol : SIS.IsEll2Solution
        (falconVerificationMatrix (F.params κ) h) (β κ)
        (falconPairVec (F.params κ) (reconstructFirst (F.params κ) h 0 s₂) s₂) :=
      ⟨h0.1, le_trans h0.2.1 hβ, h0.2.2⟩
    simp [hs, hsol]
  · simp [hs]

/-- Game-success domination for `falconCollisionToEll2Solver`. -/
theorem succProbability_falconVerifyCollision_le_ell2SIS (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ)))
    (target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ)))
    (β : ℕ → ℝ) (S : CollisionSolver F) (κ : ℕ)
    (hβ : 2 * Real.sqrt (F.params κ).squaredNormBound ≤ β κ) :
    Game.succProbability (falconVerifyCollisionGame F setup target S κ) ≤
      Game.succProbability
        (falconParityEll2SISGame F setup β (falconCollisionToEll2Solver F target S) κ) := by
  classical
  refine Game.succProbability_mono ?_
  rw [falconVerifyCollisionGame, falconParityEll2SISGame, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun h => ?_
  gcongr
  simp only [falconCollisionToEll2Solver,
    extractFalconKey_falconVerificationMatrix (F.n_pos κ) h,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun c => ?_
  gcongr
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun p => ?_
  simp only [PMF.pure_apply, mul_ite, mul_one, mul_zero]
  by_cases hp : p.1 ≠ p.2 ∧ verify (F.params κ) h c p.1 = true ∧
      verify (F.params κ) h c p.2 = true
  · have h0 := isEll2Solution_falconVerificationMatrix_of_verify_collision hp.1 hp.2.1 hp.2.2
    have hsol : SIS.IsEll2Solution
        (falconVerificationMatrix (F.params κ) h) (β κ)
        (falconPairVec (F.params κ)
          (reconstructFirst (F.params κ) h c p.1 - reconstructFirst (F.params κ) h c p.2)
          (p.1 - p.2)) :=
      ⟨h0.1, le_trans h0.2.1 hβ, h0.2.2⟩
    simp [hp, hsol]
  · simp [hp]

/-! #### Finite-control realizations and asymptotic recovery -/

private def falconValMinAbsResidue (m r : ℕ) : ℤ :=
  if m = 0 then (r : ℤ)
  else
    let x := r % m
    if x ≤ m / 2 then (x : ℤ) else (x : ℤ) - (m : ℤ)

private theorem falconValMinAbsResidue_eq {q : ℕ} [NeZero q] (z : ZMod q) :
    falconValMinAbsResidue q z.val = z.valMinAbs := by
  cases q with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ q =>
    have h : falconValMinAbsResidue (q + 1) (z.val : ZMod (q + 1)).val =
        ((z.val : ℤ) : ZMod (q + 1)).valMinAbs := by
      simp only [falconValMinAbsResidue, Nat.succ_ne_zero, ↓reduceIte, Int.cast_natCast,
        ZMod.valMinAbs_def_pos, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt z)]
    simpa [ZMod.natCast_zmod_val] using h

private def extractKeyResidues (n : ℕ) (matBytes : List Bool) : List ℕ :=
  let rows := (Decoder.list (Decoder.list Decoder.nat)).decode matBytes
  (rows.take n).map fun row => row.getD n 0

private def liftReconstructList (n q : ℕ) (hRes cRes : List ℕ) (s₂List : List ℤ) : List ℤ :=
  let s₂Res := s₂List.map fun z => (z % (q : ℤ)).toNat
  let prod := negacyclicMulResidues n q s₂Res hRes
  let diff := subResidues q cRes prod
  diff.map (falconValMinAbsResidue q)

private def zeroPairBytes (n q : ℕ) (hRes : List ℕ) (s₂Bytes : List Bool) : List Bool :=
  let s₂List := (Decoder.list Decoder.intBin).decode s₂Bytes
  encList encIntBin (liftReconstructList n q hRes (List.replicate n 0) s₂List ++ s₂List)

private def collisionPairBytes (n q : ℕ) (hRes cRes : List ℕ)
    (pairBytes : List Bool × List Bool) : List Bool :=
  let s₂List := (Decoder.list Decoder.intBin).decode pairBytes.1
  let s₂'List := (Decoder.list Decoder.intBin).decode pairBytes.2
  let s₁List := liftReconstructList n q hRes cRes s₂List
  let s₁'List := liftReconstructList n q hRes cRes s₂'List
  let diff₁ := (s₁List.zip s₁'List).map fun p => p.1 - p.2
  let diff₂ := (s₂List.zip s₂'List).map fun p => p.1 - p.2
  encList encIntBin (diff₁ ++ diff₂)

private theorem extractKeyResidues_encodeMatrix {P : VerificationParams} (hn : 0 < P.n)
    (A : Matrix (Fin P.n) (Fin (2 * P.n)) (ZMod P.q)) :
    extractKeyResidues P.n (SIS.encodeMatrix A) =
      polyResidues (extractFalconKey hn A).coeffs := by
  rw [extractKeyResidues, SIS.encodeMatrix, Decoder.decode_enc]
  refine List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
  simp only [List.length_map, List.length_take, List.length_ofFn, min_self] at hi
  have hcol : P.n < 2 * P.n := by omega
  simp [polyResidues, extractFalconKey, List.getD_eq_getElem?_getD, hcol]

private theorem liftReconstructList_eq {P : VerificationParams} (h c : Polynomial P)
    (s₂ : IntegerPolynomial P) :
    liftReconstructList P.n P.q (polyResidues h.coeffs) (polyResidues c.coeffs) (List.ofFn s₂) =
      List.ofFn (reconstructFirst P h c s₂) := by
  have : NeZero P.q := ⟨Nat.ne_of_gt P.q_pos⟩
  have hval : ∀ z : ℤ, (z : ZMod P.q).val = (z % (P.q : ℤ)).toNat := fun z => by
    rw [← Int.toNat_natCast ((z : ZMod P.q).val), ZMod.val_intCast]
  have hred : ((List.ofFn s₂).map fun z => (z % (P.q : ℤ)).toNat) =
      polyResidues (reduce P s₂).coeffs := by
    refine List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
    simp only [List.length_map, List.length_ofFn] at hi
    simp only [List.getElem_map, List.getElem_ofFn, polyResidues, reduce,
      Negacyclic.coeffs_ofCoeffs, Function.comp_apply]
    exact (hval _).symm
  have hmul : negacyclicMulResidues P.n P.q (polyResidues (reduce P s₂).coeffs)
      (polyResidues h.coeffs) = polyResidues (reduce P s₂ * h).coeffs :=
    negacyclicMulResidues_ofFn P.q_pos (reduce P s₂).coeffs h.coeffs
  have hsub : subResidues P.q (polyResidues c.coeffs) (polyResidues (reduce P s₂ * h).coeffs) =
      polyResidues (reconstructResidue P h c s₂).coeffs :=
    subResidues_polyResidues c.coeffs (reduce P s₂ * h).coeffs
  dsimp only [liftReconstructList]
  rw [hred, hmul, hsub]
  refine List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
  simp only [List.length_map, polyResidues, List.length_ofFn] at hi
  simp only [List.getElem_map, List.getElem_ofFn, polyResidues, reconstructFirst, SIS.liftCentered]
  exact falconValMinAbsResidue_eq _

private theorem zeroPairBytes_eq {P : VerificationParams} (h : Polynomial P)
    (s₂ : IntegerPolynomial P) :
    zeroPairBytes P.n P.q (polyResidues h.coeffs) (SIS.encodeVec s₂) =
      SIS.encodeVec (falconPairVec P (reconstructFirst P h 0 s₂) s₂) := by
  have hrep : List.replicate P.n 0 = polyResidues (0 : Polynomial P).coeffs := by
    refine List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
    simp [polyResidues]
  dsimp only [zeroPairBytes]
  rw [SIS.encodeVec, Decoder.decode_enc, hrep, liftReconstructList_eq,
    ← list_ofFn_falconPairVec, SIS.encodeVec]

private theorem collisionPairBytes_eq {P : VerificationParams} (h c : Polynomial P)
    (s₂ s₂' : IntegerPolynomial P) :
    collisionPairBytes P.n P.q (polyResidues h.coeffs) (polyResidues c.coeffs)
        (SIS.encodeVec s₂, SIS.encodeVec s₂') =
      SIS.encodeVec (falconPairVec P
        (reconstructFirst P h c s₂ - reconstructFirst P h c s₂') (s₂ - s₂')) := by
  dsimp only [collisionPairBytes]
  rw [SIS.encodeVec, SIS.encodeVec, Decoder.decode_enc, Decoder.decode_enc,
    liftReconstructList_eq, liftReconstructList_eq]
  have hz1 : ((List.ofFn (reconstructFirst P h c s₂)).zip
      (List.ofFn (reconstructFirst P h c s₂'))).map (fun p => p.1 - p.2) =
      List.ofFn (reconstructFirst P h c s₂ - reconstructFirst P h c s₂') := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_zip, List.length_ofFn, min_self] at hi
    simp
  have hz2 : ((List.ofFn s₂).zip (List.ofFn s₂')).map (fun p => p.1 - p.2) =
      List.ofFn (s₂ - s₂') := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_zip, List.length_ofFn, min_self] at hi
    simp
  rw [hz1, hz2, ← list_ofFn_falconPairVec, SIS.encodeVec]

@[local fun_prop]
private theorem cpt_falconValMinAbsResidue {α : Type} {input : α ↪ List Bool}
    {m r : α → ℕ} (hm : ComputableInPolyTime m input encNat)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => falconValMinAbsResidue (m x) (r x)) input encIntBin := by
  realize_ppt [falconValMinAbsResidue]

@[local fun_prop]
private theorem cpt_extractKeyResidues {α : Type} {input : α ↪ List Bool}
    {n : α → ℕ} {matBytes : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hmat : ComputableInPolyTime matBytes input encBits) :
    ComputableInPolyTime (fun x => extractKeyResidues (n x) (matBytes x)) input
      (encList encNat) := by
  have _ : ComputableInPolyTime
      (fun x => (Decoder.list (Decoder.list Decoder.nat)).decode (matBytes x))
      input (encList (encList encNat)) :=
    (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp hmat
  have _ : ComputableInPolyTime (fun x => n x) input encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn
  realize_ppt [extractKeyResidues]

private def zipSubInts (a b : List ℤ) : List ℤ :=
  (a.zip b).map fun p => p.1 - p.2

private def padTakeMod (n q : ℕ) (xs : List ℕ) : List ℕ :=
  ((xs ++ List.replicate n 0).take n).map fun r => r % q

@[local fun_prop]
private theorem cpt_zipSubInts {α : Type} {input : α ↪ List Bool}
    {a b : α → List ℤ} (ha : ComputableInPolyTime a input (encList encIntBin))
    (hb : ComputableInPolyTime b input (encList encIntBin)) :
    ComputableInPolyTime (fun x => zipSubInts (a x) (b x)) input (encList encIntBin) := by
  realize_ppt [zipSubInts]

@[local fun_prop]
private theorem cpt_padTakeMod {α : Type} {input : α ↪ List Bool}
    {n q : α → ℕ} {xs : α → List ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hxs : ComputableInPolyTime xs input (encList encNat)) :
    ComputableInPolyTime (fun x => padTakeMod (n x) (q x) (xs x)) input (encList encNat) := by
  have _ : ComputableInPolyTime n input encNat := ComputableInPolyTime.unary_to_binary.comp hn
  realize_ppt [padTakeMod]

@[local fun_prop]
private theorem cpt_liftReconstructList {α : Type} {input : α ↪ List Bool}
    {n q : α → ℕ} {hRes cRes : α → List ℕ} {s₂List : α → List ℤ}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hh : ComputableInPolyTime hRes input (encList encNat))
    (hc : ComputableInPolyTime cRes input (encList encNat))
    (hs : ComputableInPolyTime s₂List input (encList encIntBin)) :
    ComputableInPolyTime (fun x => liftReconstructList (n x) (q x) (hRes x) (cRes x) (s₂List x))
      input (encList encIntBin) := by
  have _ := Cslib.computableInPolyTime_negacyclicMulResidues
  realize_ppt [liftReconstructList]

@[local fun_prop]
private theorem cpt_zeroPairBytes {α : Type} {input : α ↪ List Bool}
    {n q : α → ℕ} {hRes : α → List ℕ} {s₂Bytes : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hh : ComputableInPolyTime hRes input (encList encNat))
    (hs : ComputableInPolyTime s₂Bytes input encBits) :
    ComputableInPolyTime (fun x => zeroPairBytes (n x) (q x) (hRes x) (s₂Bytes x))
      input encBits := by
  have _ : ComputableInPolyTime (fun x => (Decoder.list Decoder.intBin).decode (s₂Bytes x))
      input (encList encIntBin) :=
    (Decoder.list Decoder.intBin).computableInPolyTime.comp hs
  realize_ppt [zeroPairBytes]

@[local fun_prop]
private theorem cpt_collisionPairBytes {α : Type} {input : α ↪ List Bool}
    {n q : α → ℕ} {hRes cRes : α → List ℕ} {pairBytes : α → List Bool × List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hh : ComputableInPolyTime hRes input (encList encNat))
    (hc : ComputableInPolyTime cRes input (encList encNat))
    (hp : ComputableInPolyTime pairBytes input (encProd encBits encBits)) :
    ComputableInPolyTime (fun x => collisionPairBytes (n x) (q x) (hRes x) (cRes x) (pairBytes x))
      input encBits := by
  have hfst : ComputableInPolyTime (fun x => (pairBytes x).1) input encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp hp
  have hsnd : ComputableInPolyTime (fun x => (pairBytes x).2) input encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp hp
  have hs₁ : ComputableInPolyTime (fun x => (Decoder.list Decoder.intBin).decode (pairBytes x).1)
      input (encList encIntBin) := (Decoder.list Decoder.intBin).computableInPolyTime.comp hfst
  have hs₂ : ComputableInPolyTime (fun x => (Decoder.list Decoder.intBin).decode (pairBytes x).2)
      input (encList encIntBin) := (Decoder.list Decoder.intBin).computableInPolyTime.comp hsnd
  have hdiff₁ : ComputableInPolyTime (fun x =>
      zipSubInts (liftReconstructList (n x) (q x) (hRes x) (cRes x)
          ((Decoder.list Decoder.intBin).decode (pairBytes x).1))
        (liftReconstructList (n x) (q x) (hRes x) (cRes x)
          ((Decoder.list Decoder.intBin).decode (pairBytes x).2)))
      input (encList encIntBin) := by
    refine cpt_zipSubInts (cpt_liftReconstructList hn hq hh hc hs₁)
      (cpt_liftReconstructList hn hq hh hc hs₂)
  have hdiff₂ : ComputableInPolyTime (fun x =>
      zipSubInts ((Decoder.list Decoder.intBin).decode (pairBytes x).1)
        ((Decoder.list Decoder.intBin).decode (pairBytes x).2))
      input (encList encIntBin) := cpt_zipSubInts hs₁ hs₂
  have happ : ComputableInPolyTime (fun x =>
      zipSubInts (liftReconstructList (n x) (q x) (hRes x) (cRes x)
          ((Decoder.list Decoder.intBin).decode (pairBytes x).1))
        (liftReconstructList (n x) (q x) (hRes x) (cRes x)
          ((Decoder.list Decoder.intBin).decode (pairBytes x).2)) ++
        zipSubInts ((Decoder.list Decoder.intBin).decode (pairBytes x).1)
          ((Decoder.list Decoder.intBin).decode (pairBytes x).2))
      input (encList encIntBin) := by
    have _ := hdiff₁
    have _ := hdiff₂
    realize_ppt
  exact happ.encoding_comp.of_enc_eq fun x => by
    simp [collisionPairBytes, zipSubInts]

/-- Composed finite-control profile parameters matching one deterministic pre-processing map
followed by keeping the intermediate input across the target program and a pure post-processing
stage. -/
@[expose] def falconWrapSteps (cKeep dKeep cPrep dPrep cPost dPost : ℕ) (t : ℕ → ℕ) (m : ℕ) : ℕ :=
  let tKeep := fun k => gluePoly cKeep dKeep k + t k
  let tMid := 2 * gluePoly cPrep dPrep m + stepEnvelope tKeep (gluePoly cPrep dPrep m) + 4
  2 * tMid + gluePoly cPost dPost tMid + 4

/-- Composed `ControlProfile` transformer for Falcon-to-SIS reductions. -/
@[expose] noncomputable def falconWrapControlProfile (kKeep sKeep cKeep dKeep kPrep sPrep cPrep
    dPrep kPost sPost cPost dPost : ℕ) (B : ControlProfile) : ControlProfile where
  tapes := kPost + (kKeep + B.tapes + kPrep + 2) + 2
  states := (sPrep + (sKeep + B.states) + compOverheadStates) + sPost +
    compOverheadStates
  profile := falconWrapSteps cKeep dKeep cPrep dPrep cPost dPost B.profile

/-- Preserving polynomial step bounds through `falconWrapControlProfile`. -/
theorem polynomiallyBounded_falconWrapSteps (cKeep dKeep cPrep dPrep cPost dPost : ℕ)
    {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (falconWrapSteps cKeep dKeep cPrep dPrep cPost dPost t) := by
  have hKeep : PolynomiallyBounded (fun k => gluePoly cKeep dKeep k + t k) :=
    (polynomiallyBounded_gluePoly cKeep dKeep).add ht
  have hEnv : PolynomiallyBounded (fun m =>
      stepEnvelope (fun k => gluePoly cKeep dKeep k + t k) (gluePoly cPrep dPrep m)) :=
    (polynomiallyBounded_stepEnvelope hKeep).comp (polynomiallyBounded_gluePoly cPrep dPrep)
  have hMid : PolynomiallyBounded (fun m => 2 * gluePoly cPrep dPrep m +
      stepEnvelope (fun k => gluePoly cKeep dKeep k + t k) (gluePoly cPrep dPrep m) + 4) :=
    (((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly cPrep dPrep)).add hEnv).add
      (.const 4)
  exact (((PolynomiallyBounded.const 2).mul hMid).add
    ((polynomiallyBounded_gluePoly cPost dPost).comp hMid)).add (.const 4)

private theorem exists_withinControlProfile_wrap {α γ β δ : Type}
    {input : α ↪ List Bool} {target : γ ↪ List Bool} {middle : β ↪ List Bool}
    {output : δ ↪ List Bool} {prep : α → γ} {post : γ × β → δ}
    (hprep : ComputableInPolyTime prep input target)
    (hpost : ComputableInPolyTime post (encProd target middle) output) :
    ∃ (kKeep sKeep cKeep dKeep kPrep sPrep cPrep dPrep kPost sPost cPost dPost : ℕ),
      ∀ (n : ℕ) (B : ControlProfile) (prog : γ → ProbComp β),
        WithinControlProfile target middle n B prog →
        WithinControlProfile input output n
          (falconWrapControlProfile kKeep sKeep cKeep dKeep kPrep sPrep cPrep dPrep
            kPost sPost cPost dPost B)
          (fun a => (fun b => post (prep a, b)) <$> prog (prep a)) := by
  obtain ⟨kKeep, sKeep, cKeep, dKeep, _, _, hkeep⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.id' (encIn := target))
  obtain ⟨kPrep, sPrep, cPrep, dPrep, _, _, hprepCT⟩ :=
    exists_prepare_controlTime hprep
  obtain ⟨kPost, sPost, cPost, dPost, _, _, hpure⟩ :=
    exists_pure_controlTime hpost
  refine ⟨kKeep, sKeep, cKeep, dKeep, kPrep, sPrep, cPrep, dPrep, kPost, sPost, cPost, dPost,
    fun n B prog hw => ?_⟩
  have hkeep' : ComputesInControlTimeOn target (encProd target middle) (kKeep + B.tapes)
      (sKeep + B.states) (fun b => (fun m => gluePoly cKeep dKeep m + B.profile m)
        (target b).length) (fun a => (fun b => (a, b)) <$> prog a) := hkeep hw
  have h1 := hprepCT (output := encProd target middle)
    (T := fun m => gluePoly cKeep dKeep m + B.profile m) hkeep'
  have hbound : ∀ (a : α) (p : γ × β),
      p ∈ (ProbComp.eval ((fun b => (prep a, b)) <$> prog (prep a))).support →
      gluePoly cPost dPost (encProd target middle p).length ≤
        gluePoly cPost dPost (2 * gluePoly cPrep dPrep (input a).length +
          stepEnvelope (fun k => gluePoly cKeep dKeep k + B.profile k)
            (gluePoly cPrep dPrep (input a).length) + 4) :=
    fun a p hp => gluePoly_mono_right cPost dPost (h1.length_le a hp)
  have h2 := h1.bind hpure hbound
  refine h2.congr fun a => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
    Function.comp_def]
  rfl

private theorem cpt_extractKeyInput (F : FalconFamily) :
    ComputableInPolyTime
      (fun x : SISInput F =>
        (⟨x.secParam, extractFalconKey (F.n_pos x.secParam) x.matrix⟩ : KeyInput F))
      (encSISInput F) (encKeyInput F) := by
  have hwords : ComputableInPolyTime SISInput.words (encSISInput F)
      (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hsec : ComputableInPolyTime (fun x : SISInput F => x.secParam)
      (encSISInput F) encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp hwords
  have _ : ComputableInPolyTime (fun x : SISInput F => (F.params x.secParam).n)
      (encSISInput F) encUnary := F.n_poly.comp hsec
  have _ : ComputableInPolyTime (fun x : SISInput F => SIS.encodeMatrix x.matrix)
      (encSISInput F) encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp hwords
  have hraw : ComputableInPolyTime
      (fun x : SISInput F =>
        (x.secParam, extractKeyResidues (F.params x.secParam).n (SIS.encodeMatrix x.matrix)))
      (encSISInput F) (encProd encUnary (encList encNat)) := by
    realize_ppt
  refine hraw.of_enc_eq fun x => ?_
  simp [encKeyInput, KeyInput.words, extractKeyResidues_encodeMatrix (F.n_pos x.secParam)]

/-- Fixed constants (independent of adversary profile `B`) transferring `WithinFalconZeroControl`
to `WithinFalconSISControl` for `falconZeroToEll2Solver`. -/
theorem exists_falconZeroToEll2_controlProfile (F : FalconFamily) :
    ∃ wrap : ControlProfile → ControlProfile,
      (∀ B, PolynomiallyBounded B.profile → PolynomiallyBounded (wrap B).profile) ∧
      ∀ (κ : ℕ) (B : ControlProfile) (S : ZeroSolver F),
        WithinFalconZeroControl F κ B S →
        WithinFalconSISControl F κ (wrap B) (falconZeroToEll2Solver F S) := by
  let post : KeyInput F × List Bool → List Bool := fun p =>
    zeroPairBytes (F.params p.1.secParam).n (F.params p.1.secParam).q
      (polyResidues p.1.key.coeffs) p.2
  have hpost : ComputableInPolyTime post (encProd (encKeyInput F) encBits) encBits := by
    have hwords : ComputableInPolyTime (KeyInput.words (F := F)) (encKeyInput F)
        (encProd encUnary (encList encNat)) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have _ : ComputableInPolyTime (fun x : KeyInput F => x.secParam) (encKeyInput F) encUnary :=
      (ComputableInPolyTime.fst _ _).comp hwords
    have _ : ComputableInPolyTime (fun x : KeyInput F => polyResidues x.key.coeffs)
        (encKeyInput F) (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp hwords
    realize_ppt [post]
  obtain ⟨kKeep, sKeep, cKeep, dKeep, kPrep, sPrep, cPrep, dPrep, kPost, sPost, cPost, dPost,
    hwrap⟩ := exists_withinControlProfile_wrap (cpt_extractKeyInput F) hpost
  refine ⟨falconWrapControlProfile kKeep sKeep cKeep dKeep kPrep sPrep cPrep dPrep
      kPost sPost cPost dPost,
    fun B hB => polynomiallyBounded_falconWrapSteps _ _ _ _ _ _ hB,
    fun κ B S hS => ?_⟩
  have hw := hwrap κ B (fun x : KeyInput F => SIS.encodeVec <$> S x.secParam x.key) hS
  refine hw.congr fun x => ?_
  simp [falconZeroToEll2Solver, post, zeroPairBytes_eq, ProbComp.eval_map]

private theorem isPPTOn_of_withinControlProfile {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {B : ControlProfile} {prog : α → ProbComp β}
    (hB : PolynomiallyBounded B.profile) (hw : WithinControlProfile input output 0 B prog) :
    IsPPTOn input output prog := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hB
  exact hw.computesInTimeOn.isPPTOn (PolyBounded.of_forall_le c d fun x => hle (input x).length)

/-- `falconZeroToEll2Solver` is uniform strict PPT whenever `S` is uniform strict PPT. -/
theorem isPPT_falconZeroToEll2Solver (F : FalconFamily) {S : ZeroSolver F} (hS : S.IsPPT) :
    (falconZeroToEll2Solver F S).IsPPT := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hS
  obtain ⟨wrap, hpoly, hwithin⟩ := exists_falconZeroToEll2_controlProfile F
  exact isPPTOn_of_withinControlProfile (hpoly B hB) (hwithin 0 B S (hw 0))

/-- **Concrete finite-control zero-point verification from `[1 | h]` `ℓ₂`-SIS.** Any concrete
`WithinFalconSISControl` upper bound `ε_SIS` transfers to `WithinFalconZeroControl` through a
fixed `B ↦ wrap B` control-profile transformer (with `< 1` regime when `ε_SIS κ (wrap B) < 1`). -/
theorem falconVerifyZero_control_of_ell2SIS (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) (β : ℕ → ℝ)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hSIS : Game.SuccWithin (falconParityEll2SISGame F setup β) (WithinFalconSISControl F) ε)
    (hβ : ∀ κ, Real.sqrt (F.params κ).squaredNormBound ≤ β κ) :
    ∃ wrap : ControlProfile → ControlProfile,
      (∀ B, PolynomiallyBounded B.profile → PolynomiallyBounded (wrap B).profile) ∧
      Game.SuccWithin (falconVerifyZeroGame F setup) (WithinFalconZeroControl F)
        (fun κ B => ε κ (wrap B)) := by
  obtain ⟨wrap, hpoly, hwithin⟩ := exists_falconZeroToEll2_controlProfile F
  refine ⟨wrap, hpoly, fun κ B S hS => ?_⟩
  exact (succProbability_falconVerifyZero_le_ell2SIS F setup β S κ (hβ κ)).trans
    (hSIS κ (wrap B) (falconZeroToEll2Solver F S) (hwithin κ B S hS))

/-- **Asymptotic zero-point Falcon security from finite-control `[1 | h]` `ℓ₂`-SIS.** Recovers
uniform strict-PPT `FalconVerifyZeroSecure` whenever `ε κ B` is negligible along every
polynomially bounded step profile. -/
theorem falconVerifyZeroSecure_of_ell2SISControlWithin (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) (β : ℕ → ℝ)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hSIS : Game.SuccWithin (falconParityEll2SISGame F setup β) (WithinFalconSISControl F) ε)
    (hβ : ∀ κ, Real.sqrt (F.params κ).squaredNormBound ≤ β κ)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    FalconVerifyZeroSecure F setup := by
  obtain ⟨wrap, hpoly, hzero⟩ := falconVerifyZero_control_of_ell2SIS F setup β hSIS hβ
  refine Game.SuccWithin.indistinguishable_pure_false
    (fun r => ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧ r = fun _ => B)
    hzero ?_ ?_
  · intro S hS
    obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hS
    exact ⟨fun _ => B, ⟨B, hB, rfl⟩, hw⟩
  · rintro r ⟨B, hB, rfl⟩
    exact hneg (wrap B) (hpoly B hB)

private theorem cpt_falconCollisionPrep (F : FalconFamily) :
    ComputableInPolyTime
      (fun p : SISInput F × List ℕ =>
        let h := extractFalconKey (F.n_pos p.1.secParam) p.1.matrix
        (⟨p.1.secParam, h,
          Negacyclic.ofCoeffs fun i =>
            (p.2.getD i.val 0 : ZMod (F.params p.1.secParam).q)⟩ : ChallengeInput F))
      (encProd (encSISInput F) (encList encNat)) (encChallengeInput F) := by
  have hwords : ComputableInPolyTime (fun p : SISInput F × List ℕ => p.1.words)
      (encProd (encSISInput F) (encList encNat)) (encProd encUnary encBits) :=
    (ComputableInPolyTime.of_eq (f := SISInput.words) fun _ => rfl).comp
      (ComputableInPolyTime.fst (encSISInput F) (encList encNat))
  have hsec : ComputableInPolyTime (fun p : SISInput F × List ℕ => p.1.secParam)
      (encProd (encSISInput F) (encList encNat)) encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp hwords
  have _ : ComputableInPolyTime (fun p : SISInput F × List ℕ => (F.params p.1.secParam).n)
      (encProd (encSISInput F) (encList encNat)) encUnary := F.n_poly.comp hsec
  have _ : ComputableInPolyTime (fun p : SISInput F × List ℕ => (F.params p.1.secParam).q)
      (encProd (encSISInput F) (encList encNat)) encNat := F.q_poly.comp hsec
  have _ : ComputableInPolyTime (fun p : SISInput F × List ℕ => SIS.encodeMatrix p.1.matrix)
      (encProd (encSISInput F) (encList encNat)) encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp hwords
  have _ : ComputableInPolyTime (fun p : SISInput F × List ℕ => p.2)
      (encProd (encSISInput F) (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.snd (encSISInput F) (encList encNat)
  have hraw : ComputableInPolyTime
      (fun p : SISInput F × List ℕ =>
        (p.1.secParam, (extractKeyResidues (F.params p.1.secParam).n
          (SIS.encodeMatrix p.1.matrix),
          padTakeMod (F.params p.1.secParam).n (F.params p.1.secParam).q p.2)))
      (encProd (encSISInput F) (encList encNat))
      (encProd encUnary (encProd (encList encNat) (encList encNat))) := by
    realize_ppt
  refine hraw.of_enc_eq fun p => ?_
  simp only [encChallengeInput, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
    ChallengeInput.words, extractKeyResidues_encodeMatrix (F.n_pos p.1.secParam)]
  congr 2
  congr 1
  refine List.ext_getElem (by simp [padTakeMod, polyResidues]) fun i hi _ => ?_
  simp only [padTakeMod, polyResidues, List.length_ofFn] at hi ⊢
  rw [List.getElem_ofFn, ZMod.val_natCast, List.getElem_map, List.getElem_take]
  by_cases hlt : i < p.2.length
  · simp [List.getElem_append_left hlt, List.getD_eq_getElem?_getD, hlt]
  · simp [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getD_eq_getElem?_getD, hlt]

private theorem cpt_falconCollisionPost (F : FalconFamily) :
    ComputableInPolyTime
      (fun q : ChallengeInput F × (List Bool × List Bool) =>
        collisionPairBytes (F.params q.1.secParam).n (F.params q.1.secParam).q
          (polyResidues q.1.key.coeffs) (polyResidues q.1.target.coeffs) q.2)
      (encProd (encChallengeInput F) (encProd encBits encBits)) encBits := by
  have hwords : ComputableInPolyTime (ChallengeInput.words (F := F)) (encChallengeInput F)
      (encProd encUnary (encProd (encList encNat) (encList encNat))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun x : ChallengeInput F => x.secParam)
      (encChallengeInput F) encUnary :=
    (ComputableInPolyTime.fst _ _).comp hwords
  have _ : ComputableInPolyTime (fun x : ChallengeInput F => polyResidues x.key.coeffs)
      (encChallengeInput F) (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hwords)
  have _ : ComputableInPolyTime (fun x : ChallengeInput F => polyResidues x.target.coeffs)
      (encChallengeInput F) (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hwords)
  realize_ppt

/-- Fixed constants (independent of adversary profile `B`) transferring
`WithinFalconCollisionControl` to `WithinFalconSISControl` for `falconCollisionToEll2Solver` when
the challenge sampler `target` is uniform strict PPT. -/
theorem exists_falconCollisionToEll2_controlProfile (F : FalconFamily)
    {target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ))}
    (htarget : TargetSampler.IsPPT F target) :
    ∃ wrap : ControlProfile → ControlProfile,
      (∀ B, PolynomiallyBounded B.profile → PolynomiallyBounded (wrap B).profile) ∧
      ∀ (κ : ℕ) (B : ControlProfile) (S : CollisionSolver F),
        WithinFalconCollisionControl F κ B S →
        WithinFalconSISControl F κ (wrap B) (falconCollisionToEll2Solver F target S) := by
  obtain ⟨kKeep, sKeep, cKeep, dKeep, kPrep0, sPrep0, cPrep0, dPrep0, kPost, sPost, cPost, dPost,
    hwrap⟩ := exists_withinControlProfile_wrap
      (ComputableInPolyTime.id' (encIn := encChallengeInput F)) (cpt_falconCollisionPost F)
  obtain ⟨kSP, sSP, cSP, dSP, hcSP, hdSP, hsp⟩ :=
    exists_withinControlProfile_samplePrepare (htarget.preprocess (cpt_extractKeyInput F))
      (cpt_falconCollisionPrep F)
  refine ⟨fun B => samplePrepareControlProfile kSP sSP cSP dSP
      (falconWrapControlProfile kKeep sKeep cKeep dKeep kPrep0 sPrep0 cPrep0 dPrep0
        kPost sPost cPost dPost B),
    fun B hB => polynomiallyBounded_samplePrepareSteps
      (polynomiallyBounded_falconWrapSteps _ _ _ _ _ _ hB),
    fun κ B S hS => ?_⟩
  have h1 := hwrap κ B
    (fun x : ChallengeInput F => (fun p => (SIS.encodeVec p.1, SIS.encodeVec p.2)) <$>
      S x.secParam x.key x.target) hS
  have h2 := hsp κ _ _ h1
  refine h2.congr fun x => ?_
  have hback : ∀ c : Polynomial (F.params x.secParam),
      (Negacyclic.ofCoeffs fun i => ((polyResidues c.coeffs).getD i.val 0 :
        ZMod (F.params x.secParam).q)) = c := by
    intro c
    ext i
    simp [polyResidues, List.getD_eq_getElem?_getD]
  simp only [falconCollisionToEll2Solver, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, PMF.map_bind, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun c _ => ?_
  rw [hback c, PMF.map_comp]
  refine PMF.bind_congr_on_support _ _ _ fun p _ => ?_
  have hc : (fun i : Fin (F.params x.secParam).n =>
      ((polyResidues c.coeffs).getD i.val 0 : ZMod (F.params x.secParam).q)) = c.coeffs :=
    congrArg Negacyclic.coeffs (hback c)
  dsimp only [Function.comp_def]
  rw [PMF.pure_map, hc, collisionPairBytes_eq]

/-- `falconCollisionToEll2Solver` is uniform strict PPT whenever `target` and `S` are uniform
strict PPT. -/
theorem isPPT_falconCollisionToEll2Solver (F : FalconFamily)
    {target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ))}
    (htarget : TargetSampler.IsPPT F target) {S : CollisionSolver F} (hS : S.IsPPT) :
    (falconCollisionToEll2Solver F target S).IsPPT := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hS
  obtain ⟨wrap, hpoly, hwithin⟩ := exists_falconCollisionToEll2_controlProfile F htarget
  exact isPPTOn_of_withinControlProfile (hpoly B hB) (hwithin 0 B S (hw 0))

/-- **Concrete finite-control shared-point collision security from `[1 | h]` `ℓ₂`-SIS.** -/
theorem falconVerifyCollision_control_of_ell2SIS (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ)))
    {target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ))}
    (htarget : TargetSampler.IsPPT F target) (β : ℕ → ℝ)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hSIS : Game.SuccWithin (falconParityEll2SISGame F setup β) (WithinFalconSISControl F) ε)
    (hβ : ∀ κ, 2 * Real.sqrt (F.params κ).squaredNormBound ≤ β κ) :
    ∃ wrap : ControlProfile → ControlProfile,
      (∀ B, PolynomiallyBounded B.profile → PolynomiallyBounded (wrap B).profile) ∧
      Game.SuccWithin (falconVerifyCollisionGame F setup target)
        (WithinFalconCollisionControl F) (fun κ B => ε κ (wrap B)) := by
  obtain ⟨wrap, hpoly, hwithin⟩ := exists_falconCollisionToEll2_controlProfile F htarget
  refine ⟨wrap, hpoly, fun κ B S hS => ?_⟩
  exact (succProbability_falconVerifyCollision_le_ell2SIS F setup target β S κ (hβ κ)).trans
    (hSIS κ (wrap B) (falconCollisionToEll2Solver F target S) (hwithin κ B S hS))

/-- **Asymptotic shared-point Falcon collision security from finite-control `[1 | h]` `ℓ₂`-SIS.**
-/
theorem falconVerifyCollisionSecure_of_ell2SISControlWithin (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ)))
    {target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ))}
    (htarget : TargetSampler.IsPPT F target) (β : ℕ → ℝ)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hSIS : Game.SuccWithin (falconParityEll2SISGame F setup β) (WithinFalconSISControl F) ε)
    (hβ : ∀ κ, 2 * Real.sqrt (F.params κ).squaredNormBound ≤ β κ)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    FalconVerifyCollisionSecure F setup target := by
  obtain ⟨wrap, hpoly, hcol⟩ := falconVerifyCollision_control_of_ell2SIS F setup htarget β hSIS hβ
  refine Game.SuccWithin.indistinguishable_pure_false
    (fun r => ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧ r = fun _ => B)
    hcol ?_ ?_
  · intro S hS
    obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hS
    exact ⟨fun _ => B, ⟨B, hB, rfl⟩, hw⟩
  · rintro r ⟨B, hB, rfl⟩
    exact hneg (wrap B) (hpoly B hB)

end FalconFamily

end NTRUSIS

/-! ### Section 4: Certified concrete sharpness and break witnesses -/

section SharpnessWitnesses

/-- The `q`-multiple basis polynomial `(q, 0, …, 0)`. -/
@[expose] def qBasisPoly (P : VerificationParams) : IntegerPolynomial P :=
  fun i => if (i : ℕ) = 0 then (P.q : ℤ) else 0

/-- The unit basis polynomial `(1, 0, …, 0)`. -/
@[expose] def unitBasisPoly (P : VerificationParams) : IntegerPolynomial P :=
  fun i => if (i : ℕ) = 0 then 1 else 0

theorem qBasisPoly_ne_zero {P : VerificationParams} (hn : 0 < P.n) : qBasisPoly P ≠ 0 := by
  intro heq
  have h0 := congrFun heq ⟨0, hn⟩
  have hq : P.q ≠ 0 := Nat.ne_of_gt P.q_pos
  simp [qBasisPoly] at h0
  omega

theorem unitBasisPoly_ne_zero {P : VerificationParams} (hn : 0 < P.n) : unitBasisPoly P ≠ 0 := by
  intro heq
  have h0 := congrFun heq ⟨0, hn⟩
  simp [unitBasisPoly] at h0

theorem verify_qBasisPoly_eq_true {P : VerificationParams} (hqb : P.q ^ 2 ≤ P.squaredNormBound)
    (h : Polynomial P) : verify P h 0 (qBasisPoly P) = true := by
  have hred : reduce P (qBasisPoly P) = 0 := by
    ext i
    simp [reduce, qBasisPoly]
  have hrel : SigningRelation P h 0 0 (qBasisPoly P) := by
    rw [SigningRelation, hred]
    ext i
    simp [reduce]
  have hcenter : IsCentered P (0 : IntegerPolynomial P) := fun i => by
    have : NeZero P.q := ⟨Nat.ne_of_gt P.q_pos⟩
    simp [ZMod.valMinAbs_zero]
  have hnorm : pairSquaredNorm P 0 (qBasisPoly P) ≤ P.squaredNormBound := by
    by_cases hn : 0 < P.n
    · have hsum : (∑ i : Fin P.n, (qBasisPoly P i).natAbs ^ 2) = P.q ^ 2 := by
        rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin P.n)]
        · simp [qBasisPoly]
        · intro j _ hj
          have hj0 : (j : ℕ) ≠ 0 := fun h0 => hj (Fin.ext h0)
          simp [qBasisPoly, hj0]
        · simp
      simpa [pairSquaredNorm, hsum] using hqb
    · have hempty : P.n = 0 := by omega
      have hzero : pairSquaredNorm P 0 (qBasisPoly P) = 0 := by
        rw [pairSquaredNorm]
        exact Nat.add_eq_zero_iff.mpr
          ⟨Finset.sum_eq_zero fun (i : Fin P.n) _ => absurd i.isLt (by omega),
            Finset.sum_eq_zero fun (i : Fin P.n) _ => absurd i.isLt (by omega)⟩
      rw [hzero]
      exact Nat.zero_le _
  exact verify_of_signingRelation P hrel hcenter hnorm

/-- Whenever `P.n * (P.q / 2) ^ 2 + 1 ≤ P.squaredNormBound`, `unitBasisPoly P` passes `verify` for
every key `h` and hash `c`. -/
theorem verify_unitBasisPoly_eq_true {P : VerificationParams}
    (hb : P.n * (P.q / 2) ^ 2 + 1 ≤ P.squaredNormBound) (h c : Polynomial P) :
    verify P h c (unitBasisPoly P) = true := by
  have hfirst : (∑ i : Fin P.n, (reconstructFirst P h c (unitBasisPoly P) i).natAbs ^ 2) ≤
      P.n * (P.q / 2) ^ 2 := by
    have : NeZero P.q := ⟨Nat.ne_of_gt P.q_pos⟩
    calc (∑ i : Fin P.n, (reconstructFirst P h c (unitBasisPoly P) i).natAbs ^ 2)
        ≤ ∑ _i : Fin P.n, (P.q / 2) ^ 2 := Finset.sum_le_sum fun i _ =>
          Nat.pow_le_pow_left (ZMod.natAbs_valMinAbs_le _) 2
      _ = P.n * (P.q / 2) ^ 2 := by simp
  have hsec : (∑ i : Fin P.n, (unitBasisPoly P i).natAbs ^ 2) ≤ 1 := by
    calc (∑ i : Fin P.n, (unitBasisPoly P i).natAbs ^ 2)
        ≤ ∑ i : Fin P.n, (if (i : ℕ) = 0 then 1 else 0) :=
          Finset.sum_le_sum fun i _ => by simp [unitBasisPoly]; split_ifs <;> norm_num
      _ ≤ 1 := by
          by_cases hn : 0 < P.n
          · rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin P.n)] <;> simp +contextual [Fin.ext_iff]
          · have hempty : P.n = 0 := by omega
            have h0 : (∑ i : Fin P.n, (if (i : ℕ) = 0 then 1 else 0)) = 0 :=
              Finset.sum_eq_zero fun (i : Fin P.n) _ => absurd i.isLt (by omega)
            omega
  rw [verify_eq_true_iff, pairSquaredNorm]
  omega

/-- Uniform strict-PPT solver outputting `(q, 0, …, 0)`. -/
@[expose] def falconQBasisZeroSolver (F : FalconFamily) : F.ZeroSolver :=
  fun κ _ => pure (qBasisPoly (F.params κ))

/-- Uniform strict-PPT `ℓ₂`-SIS solver outputting `(0, qBasisPoly (F.params κ))`. -/
@[expose] def falconQBasisEll2Solver (F : FalconFamily) : F.Ell2SISSolver :=
  fun κ _ => pure (falconPairVec (F.params κ) 0 (qBasisPoly (F.params κ)))

/-- Uniform strict-PPT solver outputting `(1, 0, …, 0)`. -/
@[expose] def falconUnitBasisZeroSolver (F : FalconFamily) : F.ZeroSolver :=
  fun κ _ => pure (unitBasisPoly (F.params κ))

/-- Uniform strict-PPT collision solver outputting `(0, unitBasisPoly (F.params κ))`. -/
@[expose] def falconTrivialCollisionSolver (F : FalconFamily) : F.CollisionSolver :=
  fun κ _ _ => pure (0, unitBasisPoly (F.params κ))

private theorem list_ofFn_basis {n : ℕ} (v : Fin n → ℤ) (c : ℤ)
    (hv : ∀ i : Fin n, v i = if (i : ℕ) = 0 then c else 0) :
    List.ofFn v = (List.range n).map fun i => if i == 0 then c else 0 := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_ofFn] at hi
  simp [hv ⟨i, hi⟩]

private theorem list_ofFn_zero_int (n : ℕ) :
    List.ofFn (0 : Fin n → ℤ) = List.replicate n 0 := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp

private theorem cpt_keyInput_secParam (F : FalconFamily) :
    ComputableInPolyTime (fun x : F.KeyInput => x.secParam) F.encKeyInput encUnary :=
  (ComputableInPolyTime.fst encUnary (encList encNat)).comp
    (ComputableInPolyTime.of_eq (f := FalconFamily.KeyInput.words) fun _ => rfl)

private theorem isPPT_basisZeroSolver (F : FalconFamily) (c : (κ : ℕ) → ℤ)
    (hc : ComputableInPolyTime c encUnary encIntBin) (S : F.ZeroSolver)
    (hS : ∀ κ h, S κ h = pure fun i : Fin (F.params κ).n => if (i : ℕ) = 0 then c κ else 0) :
    S.IsPPT := by
  have hsec := cpt_keyInput_secParam F
  have _ : ComputableInPolyTime (fun x : F.KeyInput => (F.params x.secParam).n)
      F.encKeyInput encUnary := F.n_poly.comp hsec
  have _ : ComputableInPolyTime (fun x : F.KeyInput => c x.secParam)
      F.encKeyInput encIntBin := hc.comp hsec
  have hlist : ComputableInPolyTime
      (fun x : F.KeyInput => (List.range (F.params x.secParam).n).map fun i =>
        if i == 0 then c x.secParam else 0)
      F.encKeyInput (encList encIntBin) := by
    realize_ppt
  have hcomp : ComputableInPolyTime
      (fun x : F.KeyInput =>
        SIS.encodeVec fun i : Fin (F.params x.secParam).n =>
          if (i : ℕ) = 0 then c x.secParam else 0)
      F.encKeyInput encBits :=
    hlist.encoding_comp.of_enc_eq fun x => congrArg (encList encIntBin)
      (list_ofFn_basis _ _ (fun _ => rfl))
  simpa [FalconFamily.ZeroSolver.IsPPT, hS] using hcomp.isPPTOn

theorem isPPT_falconQBasisZeroSolver (F : FalconFamily) :
    (falconQBasisZeroSolver F).IsPPT :=
  isPPT_basisZeroSolver F (fun κ => ((F.params κ).q : ℤ))
    (ComputableInPolyTime.intBin_natCast.comp F.q_poly) _ fun _ _ => rfl

theorem isPPT_falconQBasisEll2Solver (F : FalconFamily) :
    (falconQBasisEll2Solver F).IsPPT := by
  have hsec : ComputableInPolyTime (fun x : F.SISInput => x.secParam) F.encSISInput encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.of_eq (f := FalconFamily.SISInput.words) fun _ => rfl)
  have _ : ComputableInPolyTime (fun x : F.SISInput => (F.params x.secParam).n)
      F.encSISInput encUnary := F.n_poly.comp hsec
  have _ : ComputableInPolyTime (fun x : F.SISInput => ((F.params x.secParam).q : ℤ))
      F.encSISInput encIntBin := ComputableInPolyTime.intBin_natCast.comp (F.q_poly.comp hsec)
  have hlist : ComputableInPolyTime
      (fun x : F.SISInput =>
        List.replicate (F.params x.secParam).n (0 : ℤ) ++
          (List.range (F.params x.secParam).n).map fun i =>
            if i == 0 then ((F.params x.secParam).q : ℤ) else 0)
      F.encSISInput (encList encIntBin) := by
    realize_ppt
  have hcomp : ComputableInPolyTime
      (fun x : F.SISInput => SIS.encodeVec (falconPairVec (F.params x.secParam) 0
        (qBasisPoly (F.params x.secParam))))
      F.encSISInput encBits := by
    refine hlist.encoding_comp.of_enc_eq fun x => congrArg (encList encIntBin) ?_
    rw [list_ofFn_falconPairVec, list_ofFn_zero_int]
    exact congrArg (List.replicate (F.params x.secParam).n 0 ++ ·)
      (list_ofFn_basis (qBasisPoly (F.params x.secParam)) _ (fun _ => rfl))
  simpa [FalconFamily.Ell2SISSolver.IsPPT, falconQBasisEll2Solver] using hcomp.isPPTOn

theorem isPPT_falconUnitBasisZeroSolver (F : FalconFamily) :
    (falconUnitBasisZeroSolver F).IsPPT :=
  isPPT_basisZeroSolver F (fun _ => 1) (by fun_prop) _ fun _ _ => rfl

theorem isPPT_falconTrivialCollisionSolver (F : FalconFamily) :
    (falconTrivialCollisionSolver F).IsPPT := by
  have hsec : ComputableInPolyTime (fun x : F.ChallengeInput => x.secParam)
      F.encChallengeInput encUnary :=
    (ComputableInPolyTime.fst encUnary (encProd (encList encNat) (encList encNat))).comp
      (ComputableInPolyTime.of_eq (f := FalconFamily.ChallengeInput.words) fun _ => rfl)
  have _ : ComputableInPolyTime (fun x : F.ChallengeInput => (F.params x.secParam).n)
      F.encChallengeInput encUnary := F.n_poly.comp hsec
  have h1 : ComputableInPolyTime
      (fun x : F.ChallengeInput => List.replicate (F.params x.secParam).n (0 : ℤ))
      F.encChallengeInput (encList encIntBin) := by
    realize_ppt
  have h2 : ComputableInPolyTime
      (fun x : F.ChallengeInput =>
        (List.range (F.params x.secParam).n).map fun i => if i == 0 then (1 : ℤ) else 0)
      F.encChallengeInput (encList encIntBin) := by
    realize_ppt
  have hcomp : ComputableInPolyTime
      (fun x : F.ChallengeInput =>
        (SIS.encodeVec (0 : IntegerPolynomial (F.params x.secParam)),
          SIS.encodeVec (unitBasisPoly (F.params x.secParam))))
      F.encChallengeInput (encProd encBits encBits) := by
    refine (h1.encoding_comp.prod h2.encoding_comp).of_enc_eq fun x => ?_
    simp [SIS.encodeVec, list_ofFn_zero_int,
      list_ofFn_basis (unitBasisPoly (F.params x.secParam)) 1 (fun _ => rfl)]
  simpa [FalconFamily.CollisionSolver.IsPPT, falconTrivialCollisionSolver] using hcomp.isPPTOn

/-- **Concrete `q ^ 2 ≤ B` verification break:** for every key distribution `setup`, whenever
`q ^ 2 ≤ squaredNormBound`, `falconQBasisZeroSolver` succeeds with probability `1`, refuting any
concrete `SuccWithin` bound `< 1`. -/
theorem not_falconVerifyZero_of_q_sq_le_bound (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) {Resource : Type*}
    {Within : ℕ → Resource → F.ZeroSolver → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource) (hqb : (F.params κ).q ^ 2 ≤ (F.params κ).squaredNormBound)
    (hadmit : Within κ r (falconQBasisZeroSolver F)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (F.falconVerifyZeroGame setup) Within ε := by
  intro hsucc
  have h1 : Game.succProbability
      (F.falconVerifyZeroGame setup (falconQBasisZeroSolver F) κ) = 1 := by
    simp only [FalconFamily.falconVerifyZeroGame, falconQBasisZeroSolver, ProbComp.eval_pure,
      PMF.pure_map]
    exact Game.succProbability_bind_eq_of_support _ fun h _ =>
      Game.succProbability_eq_one_iff.mpr
        (by simp [qBasisPoly_ne_zero (F.n_pos κ), verify_qBasisPoly_eq_true hqb h])
  exact not_lt_of_ge (by simpa [h1] using hsucc κ r (falconQBasisZeroSolver F) hadmit) hlt

/-- **Asymptotic `q ^ 2 ≤ B` converse:** if `(F.params κ).q ^ 2 ≤ (F.params κ).squaredNormBound`
holds infinitely often, `FalconVerifyZeroSecure F setup` fails for every `setup`. -/
theorem not_falconVerifyZeroSecure_of_frequently_q_sq_le_bound (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ)))
    (hfreq : ∃ᶠ κ in Filter.atTop, (F.params κ).q ^ 2 ≤ (F.params κ).squaredNormBound) :
    ¬ F.FalconVerifyZeroSecure setup := by
  intro hsec
  have hev := (hsec (falconQBasisZeroSolver F) (isPPT_falconQBasisZeroSolver F) 0).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))
  obtain ⟨κ, hqb, hlt⟩ := (hfreq.and_eventually hev).exists
  have h1 : Game.succProbability
      (F.falconVerifyZeroGame setup (falconQBasisZeroSolver F) κ) = 1 := by
    simp only [FalconFamily.falconVerifyZeroGame, falconQBasisZeroSolver, ProbComp.eval_pure,
      PMF.pure_map]
    exact Game.succProbability_bind_eq_of_support _ fun h _ =>
      Game.succProbability_eq_one_iff.mpr
        (by simp [qBasisPoly_ne_zero (F.n_pos κ), verify_qBasisPoly_eq_true hqb h])
  dsimp only at hlt
  rw [pow_zero, one_mul, Game.advantage_pure_false, h1] at hlt
  exact lt_irrefl 1 hlt

/-- **Concrete `q ≤ β` `[1 | h]` NTRU-SIS break:** `falconQBasisEll2Solver` succeeds with
probability `1` at any `κ` with `q ≤ β κ`. -/
theorem not_falconParityEll2SIS_of_q_le_beta (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) (β : ℕ → ℝ) {Resource : Type*}
    {Within : ℕ → Resource → F.Ell2SISSolver → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource) (hqβ : ((F.params κ).q : ℝ) ≤ β κ)
    (hadmit : Within κ r (falconQBasisEll2Solver F)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (F.falconParityEll2SISGame setup β) Within ε := by
  classical
  intro hsucc
  have h1 : Game.succProbability
      (F.falconParityEll2SISGame setup β (falconQBasisEll2Solver F) κ) = 1 := by
    simp only [FalconFamily.falconParityEll2SISGame, falconQBasisEll2Solver, ProbComp.eval_pure,
      PMF.pure_map]
    refine Game.succProbability_bind_eq_of_support _ fun h _ =>
      Game.succProbability_eq_one_iff.mpr ?_
    have hsol : SIS.IsEll2Solution (falconVerificationMatrix (F.params κ) h) (β κ)
        (falconPairVec (F.params κ) 0 (qBasisPoly (F.params κ))) := by
      refine ⟨falconPairVec_ne_zero_iff.mpr (Or.inr (qBasisPoly_ne_zero (F.n_pos κ))), ?_, ?_⟩
      · rw [← sq_le_sq₀ (norm_nonneg _) (by
            exact le_trans (Nat.cast_nonneg _) hqβ),
          EuclideanSpace.norm_sq_eq]
        have hnormSq : (∑ i : Fin (2 * (F.params κ).n),
            ‖(WithLp.toLp 2 fun j =>
              (falconPairVec (F.params κ) 0 (qBasisPoly (F.params κ)) j : ℝ)).ofLp i‖ ^ 2) =
            (pairSquaredNorm (F.params κ) 0 (qBasisPoly (F.params κ)) : ℝ) := by
          simpa only [Real.norm_eq_abs, sq_abs] using
            sum_sq_falconPairVec (F.params κ) 0 (qBasisPoly (F.params κ))
        rw [hnormSq]
        have hsum : pairSquaredNorm (F.params κ) 0 (qBasisPoly (F.params κ)) =
            (F.params κ).q ^ 2 := by
          rw [pairSquaredNorm]
          have hz : (∑ i : Fin (F.params κ).n,
              ((0 : IntegerPolynomial (F.params κ)) i).natAbs ^ 2) = 0 := by simp
          have hq : (∑ i : Fin (F.params κ).n, (qBasisPoly (F.params κ) i).natAbs ^ 2) =
              (F.params κ).q ^ 2 := by
            rw [Finset.sum_eq_single (⟨0, F.n_pos κ⟩ : Fin (F.params κ).n)] <;>
              simp +contextual [qBasisPoly, Fin.ext_iff]
          rw [hz, hq, zero_add]
        rw [hsum]
        have hqle : ((F.params κ).q : ℝ) ^ 2 ≤ β κ ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (F.params κ).q]
        exact_mod_cast hqle
      · dsimp only [InKernelLattice]
        rw [falconVerificationMatrix_mulVec_eq_zero_iff, SigningRelation]
        have hzero0 : reduce (F.params κ) (0 : IntegerPolynomial (F.params κ)) = 0 := by
          ext j
          simp [reduce]
        have hzeroQ : reduce (F.params κ) (qBasisPoly (F.params κ)) = 0 := by
          ext j
          simp [reduce, qBasisPoly]
        rw [hzero0, hzeroQ, zero_mul, add_zero]
    simp [hsol]
  exact not_lt_of_ge (by simpa [h1] using hsucc κ r (falconQBasisEll2Solver F) hadmit) hlt

/-- **Concrete norm-ball triviality break (`n * (q / 2) ^ 2 + 1 ≤ B`):** `falconUnitBasisZeroSolver`
wins `falconVerifyZeroGame` with probability `1` for every `setup`. -/
theorem not_falconVerifyZero_of_normBall_le_bound (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) {Resource : Type*}
    {Within : ℕ → Resource → F.ZeroSolver → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource)
    (hb : (F.params κ).n * ((F.params κ).q / 2) ^ 2 + 1 ≤ (F.params κ).squaredNormBound)
    (hadmit : Within κ r (falconUnitBasisZeroSolver F)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (F.falconVerifyZeroGame setup) Within ε := by
  intro hsucc
  have h1 : Game.succProbability
      (F.falconVerifyZeroGame setup (falconUnitBasisZeroSolver F) κ) = 1 := by
    simp only [FalconFamily.falconVerifyZeroGame, falconUnitBasisZeroSolver, ProbComp.eval_pure,
      PMF.pure_map]
    exact Game.succProbability_bind_eq_of_support _ fun h _ =>
      Game.succProbability_eq_one_iff.mpr
        (by simp [unitBasisPoly_ne_zero (F.n_pos κ), verify_unitBasisPoly_eq_true hb h 0])
  exact not_lt_of_ge (by simpa [h1] using hsucc κ r (falconUnitBasisZeroSolver F) hadmit) hlt

/-- **Concrete collision norm-ball triviality break:** `falconTrivialCollisionSolver` outputs
distinct valid signatures `(0, unitBasisPoly)` for every `(h, c)` whenever
`n * (q / 2) ^ 2 + 1 ≤ B`. -/
theorem not_falconVerifyCollision_of_normBall_le_bound (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ)))
    (target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ)))
    {Resource : Type*} {Within : ℕ → Resource → F.CollisionSolver → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hb : (F.params κ).n * ((F.params κ).q / 2) ^ 2 + 1 ≤ (F.params κ).squaredNormBound)
    (hadmit : Within κ r (falconTrivialCollisionSolver F)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (F.falconVerifyCollisionGame setup target) Within ε := by
  intro hsucc
  have h1 : Game.succProbability
      (F.falconVerifyCollisionGame setup target (falconTrivialCollisionSolver F) κ) = 1 := by
    rw [FalconFamily.falconVerifyCollisionGame]
    refine Game.succProbability_bind_eq_of_support _ fun h _ => ?_
    simp only [falconTrivialCollisionSolver, ProbComp.eval_bind, ProbComp.eval_pure]
    exact Game.succProbability_bind_eq_of_support _ fun c _ =>
      Game.succProbability_eq_one_iff.mpr (by
        simp [Ne.symm (unitBasisPoly_ne_zero (F.n_pos κ)),
          verify_zero_eq_true_of_squaredNormBound_ge (by omega) h c,
          verify_unitBasisPoly_eq_true hb h c])
  exact not_lt_of_ge (by simpa [h1] using hsucc κ r (falconTrivialCollisionSolver F) hadmit) hlt

/-- **Degenerate zero-key setup break:** if `setup κ = PMF.pure 0`, then even at
`squaredNormBound = 1` (`1 ≤ squaredNormBound`), `falconUnitBasisZeroSolver` wins
`falconVerifyZeroGame` with probability `1` — proving non-degenerate key generation and
`FalconParityEll2SISHard` are load-bearing. -/
theorem not_falconVerifyZero_of_zeroSetup (F : FalconFamily) {Resource : Type*}
    {Within : ℕ → Resource → F.ZeroSolver → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource) (hb : 1 ≤ (F.params κ).squaredNormBound)
    (hadmit : Within κ r (falconUnitBasisZeroSolver F)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (F.falconVerifyZeroGame (fun _ => PMF.pure 0)) Within ε := by
  intro hsucc
  have h1 : Game.succProbability
      (F.falconVerifyZeroGame (fun _ => PMF.pure 0) (falconUnitBasisZeroSolver F) κ) = 1 := by
    simp only [FalconFamily.falconVerifyZeroGame, falconUnitBasisZeroSolver, PMF.pure_bind,
      ProbComp.eval_pure, PMF.pure_map]
    refine Game.succProbability_eq_one_iff.mpr ?_
    have hv : verify (F.params κ) 0 0 (unitBasisPoly (F.params κ)) = true := by
      have hrel : SigningRelation (F.params κ) 0 0 0 (unitBasisPoly (F.params κ)) := by
        rw [SigningRelation]; ext i; simp [reduce]
      have hcenter : IsCentered (F.params κ) (0 : IntegerPolynomial (F.params κ)) := fun _ => by
        simp [ZMod.valMinAbs_zero]
      have hnorm : pairSquaredNorm (F.params κ) 0 (unitBasisPoly (F.params κ)) ≤
          (F.params κ).squaredNormBound := by
        rw [pairSquaredNorm]
        have hz : (∑ i : Fin (F.params κ).n,
            ((0 : IntegerPolynomial (F.params κ)) i).natAbs ^ 2) = 0 := by simp
        have hsum : (∑ i : Fin (F.params κ).n, (unitBasisPoly (F.params κ) i).natAbs ^ 2) = 1 := by
          rw [Finset.sum_eq_single (⟨0, F.n_pos κ⟩ : Fin (F.params κ).n)] <;>
            simp +contextual [unitBasisPoly, Fin.ext_iff]
        rw [hz, hsum, zero_add]
        exact hb
      exact verify_of_signingRelation _ hrel hcenter hnorm
    simp [unitBasisPoly_ne_zero (F.n_pos κ), hv]
  exact not_lt_of_ge (by simpa [h1] using hsucc κ r (falconUnitBasisZeroSolver F) hadmit) hlt

end SharpnessWitnesses

end Cslib.Crypto.Falcon
