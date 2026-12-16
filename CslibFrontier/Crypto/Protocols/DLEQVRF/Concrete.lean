/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.DLEQVRF
public import CslibFrontier.Crypto.Protocols.DLEQVRF.Security
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Bounds, `< 1` Regimes, and Sharpness Witnesses for `DLEQVRF`

Provides concrete finite-control bounds, query-bounded concrete transfers, `< 1` regime
thresholds, and boundary sharpness/refutation witnesses complementing
`CslibFrontier/Crypto/Protocols/DLEQVRF.lean` and
`CslibFrontier/Crypto/Protocols/DLEQVRF/Security.lean`:

1. **Word-level finite-control DDH bounds and `< 1` regime (`DLEQVRF.Security`):**
   * `dleqVRFConcreteError` and `dleqVRFConcreteError_lt_one_iff`: explicit concrete word-level
     error surface `εDDH + 7 / 2 ^ n`, proving both necessity (`3 ≤ n`) and exact division-free
     sufficiency (`εDDH * 2 ^ n + 7 < 2 ^ n`) for `< 1` non-vacuity.
   * `exists_dleqVRFRealWordGame_concrete_le_ddh` and
     `dleqVRFWord_singleChallenge_pseudorandom_of_ddhControlWithin`: existential finite-control
     `ControlProfile` bound under `PrimeOrderGroupFamily.WithinDDHControl` (extracted after
     `A` and `chalLen` via `isPPT_dleqVRFToDDH` and `exists_withinControlProfile_of_isPPTOn`,
     because `ComputableInPolyTime` / `OracleDistinguisher` does not yet carry a uniform
     finite-control oracle predicate `#5285`) and asymptotic `IsOraclePPT` recovery via
     `PrimeOrderGroupFamily.ddh_of_controlWithin`.
2. **Word-level `0`-query sharpness, group-order barrier, and `dleqVRFVerify` ceiling:**
   * `dleqZeroOutputWordDistinguisher`: explicit `0`-query uniform strict oracle-PPT
     distinguisher testing whether the challenge output encodes `0`. Achieves advantage at least
     `(q - 1) / q ^ 2 - 3 / 2 ^ n` (`advantage_dleqZeroOutputWordDistinguisher_ge`), refutes
     arbitrary `Game.IndistinguishableWithin` bounds below that threshold
     (`not_dleqVRFWord_indistinguishableWithin_of_zeroOutput`), and refutes asymptotic
     single-challenge word pseudorandomness along any polytime group schedule whose order
     frequently hits a constant ceiling (`not_dleqVRFWord_pseudorandom_of_order_le`).
   * `inv_two_pow_le_dleqVRFVerify_wrongOutput` and `dleqVRFVerify_wrongOutput_chalLen_zero`:
     shows the trivial zero proof `(encode d 0, encode d 0, 0)` convinces `dleqVRFVerify` on
     arbitrary wrong outputs `γ` with probability at least `((2 : ℝ≥0) ^ chalLen n)⁻¹` (and `= 1`
     when `chalLen n = 0`), contrasting pseudorandomness which holds even at `chalLen = 0`.
3. **Fixed-group ROM query bounds, `< 1` regime, and exact `Qro`-query wrong-output tightness
   (`DLEQVRF`):**
   * `dleqVRF_zk_withinCalls`, `dleqVRF_honestKey_wrongOutput_soundness_withinQueries`, and
     `dleqVRF_adaptive_honestKey_wrongOutput_soundness_withinCalls`: query-bounded concrete
     `Game.IndistinguishableWithin` and `Game.SuccWithin` packages (no simulator/extractor
     efficiency claim, `#5293`).
   * `dleqVRFAdaptiveSoundnessError_lt_one_iff`: division-free `< 1` regime threshold for the
     adaptive wrong-output soundness bound `nizkAdaptiveSoundnessError Qp Qro |C| q⁻¹`.
   * `dleqWrongOutputTrialProver` and
     `succProbability_fiatShamirNIZKPokGame_dleqWrongOutputTrialProver_eq`: explicit `Qro`-query
     distinct-commitment cheating prover on any wrong output `γ ≠ sk • u` achieving exact win
     probability `1 - (1 - |C|⁻¹) ^ (Qro + 1)` whenever `Qro < q` (`= |C|⁻¹` at `Qro = 0`, and
     `= 1` at `|C| = 1`), refuting sub-threshold `Game.SuccWithin` bounds
     (`not_dleqVRF_honestKey_wrongOutput_succWithin_of_lt`).

## Main definitions

* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFConcreteError`: concrete word-level pseudorandomness
  error `εDDH + 7 / 2 ^ n`.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqZeroOutputWordDistinguisher`: `0`-query oracle-PPT
  zero-output word distinguisher.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqWrongOutputTrialProver`: `Qro`-query distinct-commitment
  wrong-output cheating prover.

## Main results

* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFConcreteError_lt_one_iff`,
  `Cslib.Crypto.Protocols.DLEQVRF.exists_dleqVRFRealWordGame_concrete_le_ddh`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFWord_singleChallenge_pseudorandom_of_ddhControlWithin`:
  word-level concrete `< 1` regime, finite-control transfer, and asymptotic recovery.
* `Cslib.Crypto.Protocols.DLEQVRF.isOraclePPT_dleqZeroOutputWordDistinguisher`,
  `Cslib.Crypto.Protocols.DLEQVRF.isQueryBounded_dleqZeroOutputWordDistinguisher`,
  `Cslib.Crypto.Protocols.DLEQVRF.advantage_dleqZeroOutputWordDistinguisher_ge`,
  `Cslib.Crypto.Protocols.DLEQVRF.not_dleqVRFWord_indistinguishableWithin_of_zeroOutput`,
  `Cslib.Crypto.Protocols.DLEQVRF.not_dleqVRFWord_pseudorandom_of_order_le`,
  `Cslib.Crypto.Protocols.DLEQVRF.inv_two_pow_le_dleqVRFVerify_wrongOutput`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFVerify_wrongOutput_chalLen_zero`: word-level zero-query
  sharpness, order barrier, and verifier challenge-length bounds.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRF_zk_withinCalls`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRF_honestKey_wrongOutput_soundness_withinQueries`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRF_adaptive_honestKey_wrongOutput_soundness_withinCalls`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFAdaptiveSoundnessError_lt_one_iff`,
  `Cslib.Crypto.Protocols.DLEQVRF.isQueryBounded_dleqWrongOutputTrialProver`,
`Cslib.Crypto.Protocols.DLEQVRF.succProbability_fiatShamirNIZKPokGame_dleqWrongOutputTrialProver_eq`
  and `Cslib.Crypto.Protocols.DLEQVRF.not_dleqVRF_honestKey_wrongOutput_succWithin_of_lt`:
  fixed-group query-bounded concrete security, `< 1` regime, and exact wrong-output tightness.
-/

public section

namespace Cslib.Crypto.Protocols.DLEQVRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SigmaProtocol Cslib.Probability
open Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Word-level finite-control DDH bounds, `< 1` regime, and asymptotic recovery -/

section WordConcrete

/-- Concrete single-challenge word-level DLEQ-VRF pseudorandomness error surface
`εDDH + 7 / 2 ^ n`, combining DDH distinguishing error with `sampleExp` approximation loss. -/
@[expose] noncomputable def dleqVRFConcreteError (n : ℕ) (εDDH : ℝ≥0) : ℝ≥0 :=
  εDDH + 7 / (2 : ℝ≥0) ^ n

/-- Exact `< 1` non-vacuity characterization for `dleqVRFConcreteError`: the error is strictly
below `1` if and only if `3 ≤ n` (since `7 / 2 ^ n ≥ 1` for `n ≤ 2`) and
`εDDH * 2 ^ n + 7 < 2 ^ n`. -/
theorem dleqVRFConcreteError_lt_one_iff {n : ℕ} {εDDH : ℝ≥0} :
    dleqVRFConcreteError n εDDH < 1 ↔ 3 ≤ n ∧ εDDH * (2 : ℝ≥0) ^ n + 7 < (2 : ℝ≥0) ^ n := by
  have hpowPos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
  have hmul : dleqVRFConcreteError n εDDH < 1 ↔ εDDH * (2 : ℝ≥0) ^ n + 7 < (2 : ℝ≥0) ^ n := by
    conv_lhs =>
      rw [dleqVRFConcreteError, ← mul_div_cancel_right₀ εDDH hpowPos.ne', ← add_div,
        div_lt_one hpowPos]
  rw [hmul]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  by_contra hlt
  have hle : n ≤ 2 := by omega
  have h2le : (2 : ℝ≥0) ^ n ≤ 4 := by
    have : 2 ^ n ≤ 4 := by
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;> norm_num
    exact_mod_cast this
  have h7lt : (7 : ℝ≥0) < 4 := lt_of_le_of_lt le_add_self (lt_of_lt_of_le h h2le)
  norm_num at h7lt

/-- **Existential finite-control word-level DLEQ-VRF bound under `WithinDDHControl`**: for every
uniform strict oracle-PPT distinguisher `A` and unary-polytime `chalLen`, there exists a
polynomially bounded `ControlProfile` `B` (extracted after `A` and `chalLen`, `#5285`) such that
the single-challenge, random-input, non-adaptive ROM advantage is at most
`dleqVRFConcreteError n (εDDH n B)` at every `n`. -/
theorem exists_dleqVRFRealWordGame_concrete_le_ddh (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {chalLen : ℕ → ℕ} {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧ ∀ n : ℕ,
      Game.advantage (dleqVRFRealWordGame F setup chalLen A n)
        (dleqVRFRandomWordGame F setup chalLen A n) ≤ dleqVRFConcreteError n (εDDH n B) := by
  obtain ⟨B, hBpoly, hBwithin⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_dleqVRFToDDH (F := F) hchal hA)
  refine ⟨B, hBpoly, fun n => ?_⟩
  exact (advantage_dleqVRFRealWordGame_randomWordGame_le F setup chalLen A n).trans
    (add_le_add (hDDH n B (dleqVRFToDDH F chalLen A) (hBwithin n)) le_rfl)

/-- **Asymptotic word-level DLEQ-VRF pseudorandomness from finite-control `WithinDDHControl`**:
recovers `dleqVRFWord_singleChallenge_pseudorandom_of_ddh` whenever concrete `εDDH` is negligible
along every polynomially bounded `ControlProfile`. -/
theorem dleqVRFWord_singleChallenge_pseudorandom_of_ddhControlWithin
    {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} {chalLen : ℕ → ℕ}
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDDH n B)
    (hchal : ComputableInPolyTime chalLen encUnary encUnary) :
    Game.Indistinguishable (dleqVRFRealWordGame F setup chalLen)
      (dleqVRFRandomWordGame F setup chalLen) (IsOraclePPT encBool) :=
  dleqVRFWord_singleChallenge_pseudorandom_of_ddh
    (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg) hchal

end WordConcrete

/-! ### 2. Word-level `0`-query sharpness, order barrier, and `dleqVRFVerify` ceiling -/

section WordSharpness

private noncomputable def chalOutputDecoder :
    Decoder (encProd encBits (encProd encBits (encProd encBits (encProd encBits encBits)))) :=
  Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)))

private lemma decode_encDLEQVRFChallenge_output (F : PrimeOrderGroupFamily)
    (c : DLEQVRFChallenge F) :
    (chalOutputDecoder.decode (encDLEQVRFChallenge F c)).2.2.2.1 = c.output := by
  rw [encDLEQVRFChallenge_apply]
  simp [chalOutputDecoder, Decoder.pair, Decoder.bits, undelimit_delimit_append,
    dropDelimited_delimit_append]

/-- `0`-query word-level distinguisher for `DLEQVRFChallenge F`: decodes the `output` word from
the framed challenge bundle and tests whether it equals `F.encode (d n) 0`. -/
noncomputable def dleqZeroOutputWordDistinguisher (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    OracleDistinguisher := fun n challengeWord =>
  let (_, _, _, outputWord, _) := chalOutputDecoder.decode challengeWord
  pure (outputWord == F.encode (d n) 0)

private lemma dleqZeroOutputWordDistinguisher_apply (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) (challengeWord : List Bool) :
    dleqZeroOutputWordDistinguisher F d n challengeWord =
      pure (chalOutputDecoder.decode challengeWord |>.2.2.2.1 == F.encode (d n) 0) := rfl

/-- `dleqZeroOutputWordDistinguisher F d` is uniform strict oracle-PPT whenever `d` is computable
in polynomial time from unary `n` (automatically satisfied when `d` is constant). -/
theorem isOraclePPT_dleqZeroOutputWordDistinguisher (F : PrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsOraclePPT encBool (dleqZeroOutputWordDistinguisher F d) := by
  have hdec := chalOutputDecoder.computableInPolyTime
  have henc := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
  realize_ppt [dleqZeroOutputWordDistinguisher]

/-- `dleqZeroOutputWordDistinguisher F d` makes zero random-oracle queries on every input. -/
theorem isQueryBounded_dleqZeroOutputWordDistinguisher (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (n : ℕ) (challengeWord : List Bool) :
    (dleqZeroOutputWordDistinguisher F d n challengeWord).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

private lemma dleqVRFRealWordGame_zeroOutput_eq (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (chalLen : ℕ → ℕ) (n : ℕ) :
    dleqVRFRealWordGame F (fun m => PMF.pure (d m)) chalLen
        (dleqZeroOutputWordDistinguisher F d) n =
      (ProbComp.eval (F.sampleExp n (d n))).bind fun sk =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun b =>
          PMF.pure (decide ((sk : ZMod (F.order (d n))) = 0 ∨
            (b : ZMod (F.order (d n))) = 0)) := by
  have hzero (sk b : ZMod (F.order (d n))) :
      (F.encode (d n) ((sk * b) • F.generator (d n)) == F.encode (d n) 0) =
        decide (sk = 0 ∨ b = 0) := by
    have : Fact (F.order (d n)).Prime := ⟨F.prime_order (d n)⟩
    rw [Bool.beq_eq_decide_eq, decide_eq_decide]
    rw [(F.encode_injective (d n)).eq_iff,
      ← zero_smul (ZMod (F.order (d n))) (F.generator (d n)),
      (F.smul_generator_injective (d n)).eq_iff, mul_eq_zero]
  simp only [dleqVRFRealWordGame, Game.withSetup, dleqVRFKeyGen, dleqVRFEval,
    dleqZeroOutputWordDistinguisher_apply, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_map,
    ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift,
    StateT.run_map, StateT.run_pure, F.smul_encode, smul_smul, decode_encDLEQVRFChallenge_output,
    pmf_norm, PMF.bind_const, hzero]

private lemma dleqVRFRandomWordGame_zeroOutput_eq (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (chalLen : ℕ → ℕ) (n : ℕ) :
    dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) chalLen
        (dleqZeroOutputWordDistinguisher F d) n =
      (ProbComp.eval (F.sampleExp n (d n))).bind fun rγ =>
        PMF.pure (decide ((rγ : ZMod (F.order (d n))) = 0)) := by
  have hzero (rγ : ZMod (F.order (d n))) :
      (F.encode (d n) (rγ • F.generator (d n)) == F.encode (d n) 0) = decide (rγ = 0) := by
    rw [Bool.beq_eq_decide_eq, decide_eq_decide]
    rw [(F.encode_injective (d n)).eq_iff,
      ← zero_smul (ZMod (F.order (d n))) (F.generator (d n)),
      (F.smul_generator_injective (d n)).eq_iff]
  simp only [dleqVRFRandomWordGame, Game.withSetup, dleqVRFKeyGen, dleqVRFSimProof,
    dleqZeroOutputWordDistinguisher_apply, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.runState_pure, StateT.run_pure, decode_encDLEQVRFChallenge_output,
    pmf_norm, PMF.bind_const, hzero]

private lemma advantage_idealZeroOutput_eq (F : PrimeOrderGroupFamily) (d : F.Desc) :
    let U := PMF.uniformOfFintype (ZMod (F.order d))
    Game.advantage (U.bind fun sk => U.bind fun b => PMF.pure (decide (sk = 0 ∨ b = 0)))
        (U.bind fun rγ => PMF.pure (decide (rγ = 0))) =
      ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let U := PMF.uniformOfFintype (ZMod q)
  have hreal : (U.bind fun sk => U.bind fun b => PMF.pure (decide (sk = 0 ∨ b = 0))) true =
      (2 * (q : ℝ≥0∞) - 1) / (q : ℝ≥0∞) ^ 2 := by
    simpa only [U, ZMod.card] using
      Probability.PMF.uniformOfFintype_bind_decide_or_eq_apply_true (0 : ZMod q) 0
  have hrand : (U.bind fun rγ => PMF.pure (decide (rγ = 0))) true = (q : ℝ≥0∞)⁻¹ := by
    simpa only [U, ZMod.card] using
      Probability.PMF.bind_pure_decide_eq_apply_true' U (0 : ZMod q) |>.trans
        (by simp [U, PMF.uniformOfFintype_apply, ZMod.card])
  have hqge1 : 1 ≤ q := (F.prime_order d).one_le
  have h2q : 2 * (q : ℝ≥0∞) - 1 = ((2 * q - 1 : ℕ) : ℝ≥0∞) := by
    refine (ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top ?_).symm
    norm_cast
    omega
  have hqR0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  have hdiff : ((q : ℝ≥0∞)⁻¹).toNNReal ≤ (((2 * q - 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 2).toNNReal := by
    ennreal_to_nnreal
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast]
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      le_div_iff₀ (by positivity), sq, ← mul_assoc, inv_mul_cancel₀ hqR0, one_mul]
    cast_linarith
  rw [← NNReal.coe_inj, Game.coe_advantage, Game.succProbability, Game.succProbability, hreal, h2q,
    hrand, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hdiff))]
  ennreal_to_nnreal
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast]
  rw [Nat.cast_sub (by omega), Nat.cast_sub hqge1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  dsimp only [q] at hqR0 ⊢
  field_simp [hqR0]
  ring

/-- **Concrete `0`-query DLEQ-VRF sharpness lower bound**: `dleqZeroOutputWordDistinguisher F d`
distinguishes `dleqVRFRealWordGame` from `dleqVRFRandomWordGame` over `fun m => PMF.pure (d m)`
with advantage at least `(q - 1) / q ^ 2 - 3 / 2 ^ n`, independently of `chalLen`. -/
theorem advantage_dleqZeroOutputWordDistinguisher_ge (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (chalLen : ℕ → ℕ) (n : ℕ) :
    ((F.order (d n) - 1 : ℕ) : ℝ≥0) / (F.order (d n) : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ n ≤
      Game.advantage
        (dleqVRFRealWordGame F (fun m => PMF.pure (d m)) chalLen
          (dleqZeroOutputWordDistinguisher F d) n)
        (dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) chalLen
          (dleqZeroOutputWordDistinguisher F d) n) := by
  let U := PMF.uniformOfFintype (ZMod (F.order (d n)))
  have hrealLoss :
      Game.advantage
        (dleqVRFRealWordGame F (fun m => PMF.pure (d m)) chalLen
          (dleqZeroOutputWordDistinguisher F d) n)
        (U.bind fun sk => U.bind fun b => PMF.pure (decide (sk = 0 ∨ b = 0))) ≤
      2 / (2 : ℝ≥0) ^ n := by
    rw [dleqVRFRealWordGame_zeroOutput_eq]
    exact F.advantage_bind_sampleExp_pair_le n (d n) fun sk b =>
      PMF.pure (decide (sk = 0 ∨ b = 0))
  have hrandLoss :
      Game.advantage
        (U.bind fun rγ => PMF.pure (decide (rγ = 0)))
        (dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) chalLen
          (dleqZeroOutputWordDistinguisher F d) n) ≤
      1 / (2 : ℝ≥0) ^ n := by
    rw [dleqVRFRandomWordGame_zeroOutput_eq, Game.advantage_comm]
    exact F.advantage_bind_sampleExp_le n (d n) fun rγ => PMF.pure (decide (rγ = 0))
  have htri :
      Game.advantage (U.bind fun sk => U.bind fun b => PMF.pure (decide (sk = 0 ∨ b = 0)))
        (U.bind fun rγ => PMF.pure (decide (rγ = 0))) ≤
      Game.advantage
        (dleqVRFRealWordGame F (fun m => PMF.pure (d m)) chalLen
          (dleqZeroOutputWordDistinguisher F d) n)
        (dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) chalLen
          (dleqZeroOutputWordDistinguisher F d) n) + 3 / (2 : ℝ≥0) ^ n := by
    have hmain :
        Game.advantage (U.bind fun sk => U.bind fun b => PMF.pure (decide (sk = 0 ∨ b = 0)))
          (U.bind fun rγ => PMF.pure (decide (rγ = 0))) ≤
          2 / (2 : ℝ≥0) ^ n +
            Game.advantage
              (dleqVRFRealWordGame F (fun m => PMF.pure (d m)) chalLen
                (dleqZeroOutputWordDistinguisher F d) n)
              (dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) chalLen
                (dleqZeroOutputWordDistinguisher F d) n) +
            1 / (2 : ℝ≥0) ^ n := by
      game_trans
        [dleqVRFRealWordGame F (fun m => PMF.pure (d m)) chalLen
           (dleqZeroOutputWordDistinguisher F d) n,
         dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) chalLen
           (dleqZeroOutputWordDistinguisher F d) n]
        using [hrealLoss, le_rfl, hrandLoss]
    refine hmain.trans_eq ?_
    rw [add_right_comm, ← add_div]
    norm_num
    rw [add_comm]
  rw [advantage_idealZeroOutput_eq] at htri
  exact tsub_le_iff_right.mpr htri

/-- Any concrete resource predicate `Within` admitting `dleqZeroOutputWordDistinguisher F d` at
`(n, r)` cannot satisfy `Game.IndistinguishableWithin` below `(q - 1) / q ^ 2 - 3 / 2 ^ n`. -/
theorem not_dleqVRFWord_indistinguishableWithin_of_zeroOutput (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (chalLen : ℕ → ℕ) {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hw : Within n r (dleqZeroOutputWordDistinguisher F d))
    (hlt : ε n r <
      ((F.order (d n) - 1 : ℕ) : ℝ≥0) / (F.order (d n) : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ n) :
    ¬ Game.IndistinguishableWithin
      (dleqVRFRealWordGame F (fun m => PMF.pure (d m)) chalLen)
      (dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) chalLen) Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (dleqZeroOutputWordDistinguisher F d) hw
    (hlt.trans_le (advantage_dleqZeroOutputWordDistinguisher_ge F d chalLen n))

/-- **Asymptotic small-order refutation for word-level DLEQ-VRF**: along any polynomial-time group
schedule `d` whose prime order frequently lies below a constant ceiling `M`, the `0`-query
distinguisher `dleqZeroOutputWordDistinguisher F d` refutes `Game.Indistinguishable` against
`IsOraclePPT encBool`, independently of `chalLen`. -/
theorem not_dleqVRFWord_pseudorandom_of_order_le (F : PrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc)
    (chalLen : ℕ → ℕ) {M : ℕ} (hfreq : ∃ᶠ n in Filter.atTop, F.order (d n) ≤ M) :
    ¬ Game.Indistinguishable
      (dleqVRFRealWordGame F (fun m => PMF.pure (d m)) chalLen)
      (dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) chalLen) (IsOraclePPT encBool) := by
  intro hind
  have hneg := hind (dleqZeroOutputWordDistinguisher F d)
    (isOraclePPT_dleqZeroOutputWordDistinguisher F hd)
  obtain ⟨n₀, hn₀⟩ := hfreq.exists
  have hMge2 : 2 ≤ M := le_trans (F.prime_order (d n₀)).two_le hn₀
  let δ : ℝ≥0 := (1 : ℝ≥0) / (4 * (M : ℝ≥0) ^ 2)
  have hδpos : 0 < δ := by positivity
  have hsmall : ∀ᶠ n in Filter.atTop, (3 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ δ := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((3 : ℝ) / (δ : ℝ))
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    have hn_lt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hN_le : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hN_lt : (3 : ℝ) / (δ : ℝ) < (2 : ℝ) ^ n := hN.trans (hN_le.trans_lt hn_lt)
    refine (div_le_iff₀ (by positivity)).mpr ?_
    rw [mul_comm]
    exact ((div_lt_iff₀ (NNReal.coe_pos.mpr hδpos)).mp hN_lt).le
  refine not_negligible_of_frequently_ge hδpos.ne'
    ((hfreq.and_eventually hsmall).mono fun n ⟨hle, h3⟩ => ?_) hneg
  have hqpos : (0 : ℝ) < F.order (d n) := Nat.cast_pos.mpr (F.prime_order (d n)).pos
  have hqleM : (F.order (d n) : ℝ) ≤ M := by exact_mod_cast hle
  have hq1 : (1 : ℝ) ≤ ((F.order (d n) - 1 : ℕ) : ℝ) := by
    have : 1 ≤ F.order (d n) - 1 := Nat.le_sub_of_add_le (F.prime_order (d n)).two_le
    exact_mod_cast this
  have hgeHalf : 2 * δ ≤ ((F.order (d n) - 1 : ℕ) : ℝ≥0) / (F.order (d n) : ℝ≥0) ^ 2 := by
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_pow,
      NNReal.coe_natCast]
    have hMpos : (0 : ℝ) < M := lt_of_lt_of_le hqpos hqleM
    have hq2le : (F.order (d n) : ℝ) ^ 2 ≤ 2 * (M : ℝ) ^ 2 := by nlinarith
    calc 2 * (δ : ℝ) = 1 / (2 * (M : ℝ) ^ 2) := by
          simp only [δ, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat,
            NNReal.coe_pow, NNReal.coe_natCast]
          ring
      _ ≤ 1 / (F.order (d n) : ℝ) ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hqpos) hq2le
      _ ≤ ((F.order (d n) - 1 : ℕ) : ℝ) / (F.order (d n) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hq1 (by positivity)
  calc δ = 2 * δ - δ := by
        rw [two_mul, add_tsub_cancel_right]
    _ ≤ ((F.order (d n) - 1 : ℕ) : ℝ≥0) / (F.order (d n) : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ n :=
        tsub_le_tsub hgeHalf h3
    _ ≤ _ := advantage_dleqZeroOutputWordDistinguisher_ge F d chalLen n

private lemma run_dleqVRFVerify_zeroProof (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (pk u γ : F.Carrier d) :
    ProbComp.eval (Prod.fst <$>
      ((dleqVRFVerify F chalLen n d (F.encode d pk) (F.encode d u) (F.encode d γ)
        { commitBase := F.encode d 0, commitInput := F.encode d 0, response := 0 }).runState
        (dleqWordRO (chalLen n))).run []) =
      (BitString.uniformList (chalLen n)).map fun w =>
        decide ((ofBits (List.take (chalLen n) w) : ZMod (F.order d)) • pk = 0 ∧
          (ofBits (List.take (chalLen n) w) : ZMod (F.order d)) • γ = 0) := by
  have hcond (w : List Bool) :
      (decide (0 < F.order d) &&
          decide (F.smul (d, 0, F.encode d (F.generator d)) =
            F.add (d, F.encode d 0, F.smul (d, ofBits (List.take (chalLen n) w), F.encode d pk))) &&
          decide (F.smul (d, 0, F.encode d u) =
            F.add (d, F.encode d 0, F.smul (d, ofBits (List.take (chalLen n) w), F.encode d γ)))) =
        decide ((ofBits (List.take (chalLen n) w) : ZMod (F.order d)) • pk = 0 ∧
          (ofBits (List.take (chalLen n) w) : ZMod (F.order d)) • γ = 0) := by
    rw [← Bool.decide_and, ← Bool.decide_and, decide_eq_decide]
    simp only [(F.prime_order d).pos, true_and, F.smul_encode, Nat.cast_zero, zero_smul,
      F.add_encode, zero_add, (F.encode_injective d).eq_iff, @eq_comm _ (0 : F.Carrier d)]
  have hro : ∀ q,
      ProbComp.eval ((dleqWordRO (chalLen n) ((), q)).run []) =
        (BitString.uniformList (chalLen n)).map fun w => (w, [(q, w)]) := fun q => by
    change ProbComp.eval (Cslib.memoize (fun _ => BitString.sampleList (chalLen n)) q []) = _
    simp only [Cslib.memoize_of_none _ _ [] rfl, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure]
    rfl
  simp only [dleqVRFVerify, ProbComp.eval_map, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_map, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_map, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    hro, PMF.map_bind, PMF.bind_map, _root_.PMF.pure_map, Function.comp_def, hcond]
  rfl

/-- **Word-level `dleqVRFVerify` wrong-output soundness ceiling**: starting from the empty
random-oracle cache, the trivial zero proof `(encode d 0, encode d 0, 0)` is accepted for every
`(pk, u, γ)`—including any wrong output `γ ≠ sk • u`—with probability at least
`((2 : ℝ≥0) ^ chalLen n)⁻¹`, demonstrating that `chalLen n` must grow superlogarithmically for
computational wrong-output soundness (contrasting single-challenge pseudorandomness, which holds
even at `chalLen = 0`). -/
theorem inv_two_pow_le_dleqVRFVerify_wrongOutput (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (pk u γ : F.Carrier d) :
    ((2 : ℝ≥0) ^ chalLen n)⁻¹ ≤
      Game.succProbability (ProbComp.eval (Prod.fst <$>
        ((dleqVRFVerify F chalLen n d (F.encode d pk) (F.encode d u) (F.encode d γ)
          { commitBase := F.encode d 0, commitInput := F.encode d 0, response := 0 }).runState
          (dleqWordRO (chalLen n))).run [])) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [run_dleqVRFVerify_zeroProof, PMF.map_apply]
  have hz :
      decide ((ofBits (List.take (chalLen n) (List.replicate (chalLen n) false)) :
          ZMod (F.order d)) • pk = 0 ∧
        (ofBits (List.take (chalLen n) (List.replicate (chalLen n) false)) :
          ZMod (F.order d)) • γ = 0) = true := by
    simp [List.take_replicate, ofBits_replicate_false]
  refine le_trans ?_ (le_tsum _ (List.replicate (chalLen n) false))
  simp only [hz, ↓reduceIte, BitString.uniformList_apply, List.length_replicate,
    ENNReal.coe_inv (pow_ne_zero (chalLen n) two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat,
    le_rfl]

/-- **Total collapse of `dleqVRFVerify` at `chalLen n = 0`**: when the challenge length is zero,
the trivial zero proof `(encode d 0, encode d 0, 0)` convinces `dleqVRFVerify` on any
`(pk, u, γ)` with probability `1`. -/
theorem dleqVRFVerify_wrongOutput_chalLen_zero (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (n : ℕ) (h0 : chalLen n = 0) (d : F.Desc) (pk u γ : F.Carrier d) :
    ProbComp.eval (Prod.fst <$>
      ((dleqVRFVerify F chalLen n d (F.encode d pk) (F.encode d u) (F.encode d γ)
        { commitBase := F.encode d 0, commitInput := F.encode d 0, response := 0 }).runState
        (dleqWordRO (chalLen n))).run []) = PMF.pure true := by
  have hnil : ofBits ([] : List Bool) = 0 := by simpa using ofBits_replicate_false 0
  rw [run_dleqVRFVerify_zeroProof, h0, BitString.uniformList_zero, _root_.PMF.pure_map]
  simp [hnil]

end WordSharpness

/-! ### 3. Fixed-group ROM query bounds, `< 1` regime, and exact wrong-output tightness -/

section FixedGroupConcrete

variable {q : ℕ} {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
  {ι : C ↪ ZMod q} {g : G}

/-- Query-bounded concrete `(Qp, Qro)` adaptive multi-theorem NIZK zero-knowledge step for
Chaum–Pedersen DLEQ-VRF proofs (`Game.IndistinguishableWithin` under `WithinNIZKCalls`,
computationally unbounded distinguishers with no simulator efficiency claim `#5293`). -/
theorem dleqVRF_zk_withinCalls [NeZero q] [Fintype C] [Nonempty C]
    (hg : Function.Injective fun r : ZMod q => r • g) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → OracleComp (NIZKDistinguisherSpec (ZMod q) (G × G × G) (G × G) C (ZMod q))
        Bool) n =>
        fiatShamirNIZKRealGame (chaumPedersen ι g)
          (fun α (u, v, w) => decide (α • g = v ∧ α • u = w)) (D n))
      (fun D n =>
        fiatShamirNIZKSimGame
          (linearSimulate (fun s => (LinearMap.toSpanSingleton (ZMod q) G g).prod
            (LinearMap.toSpanSingleton (ZMod q) G s.fst)) Prod.snd ι)
          (fun α (u, v, w) => decide (α • g = v ∧ α • u = w)) (D n))
      (WithinNIZKCalls (fun _ => ZMod q) (fun _ => G × G × G) (fun _ => G × G)
        (fun _ => C) (fun _ => ZMod q))
      (fun _ r => nizkZKError r.1 r.2 (q : ℝ≥0)⁻¹) :=
  fiatShamirNIZK_zk_withinQueries
    (fun _ => chaumPedersen ι g)
    (fun _ α (u, v, w) => α • g = v ∧ α • u = w)
    (fun _ => linearSimulate (fun s => (LinearMap.toSpanSingleton (ZMod q) G g).prod
      (LinearMap.toSpanSingleton (ZMod q) G s.fst)) Prod.snd ι)
    (fun _ α (u, v, w) => decide (α • g = v ∧ α • u = w))
    (fun _ => (q : ℝ≥0)⁻¹)
    (fun _ _ _ hv => of_decide_eq_true hv)
    (fun _ => chaumPedersen_specialHVZK (ι := ι) (g := g))
    (fun _ => chaumPedersen_unpredictableCommitments (ι := ι) hg)

/-- Query-bounded concrete `Qro` single-statement honest-key wrong-output ROM soundness bound for
Chaum–Pedersen DLEQ-VRF (`Game.SuccWithin` under `WithinNIZKPlainQueries`, no extractor
efficiency claim `#5293`). -/
theorem dleqVRF_honestKey_wrongOutput_soundness_withinQueries [Fact q.Prime] [Fintype C]
    [Nonempty C] (hg : g ≠ 0) (sk : ZMod q) (u γ : G) (hγ : γ ≠ sk • u) :
    Game.SuccWithin
      (fun (A : ℕ → NIZKProver (G × G × G) (G × G) C (ZMod q)) n =>
        fiatShamirNIZKPokGame (chaumPedersen ι g) (A n) (u, sk • g, γ))
      (WithinNIZKPlainQueries (fun _ => G × G × G) (fun _ => G × G) (fun _ => C)
        (fun _ => ZMod q) (fun _ => (u, sk • g, γ)))
      (fun _ Qro => ((Qro + 1 : ℕ) : ℝ≥0) / (Fintype.card C : ℝ≥0)) := by
  rw [← Game.indistinguishableWithin_pure_false_iff]
  refine fiatShamirNIZK_falseStatementSoundness_withinQueries
    (fun _ => chaumPedersen ι g)
    (fun _ α (u', v', w') => α • g = v' ∧ α • u' = w')
    (fun _ => linearExtract ι)
    (fun _ => chaumPedersen_specialSoundness (ι := ι) (g := g))
    (fun _ => (u, sk • g, γ))
    (fun _ α ⟨hpk, hα⟩ =>
      hγ (hα.symm.trans (congrArg (· • u) (smul_left_injective (ZMod q) hg hpk))))

/-- Query-bounded concrete `(Qp, Qro)` adaptive multi-proof honest-key wrong-output ROM soundness
bound for Chaum–Pedersen DLEQ-VRF (`Game.SuccWithin` under `WithinNIZKSimProverCalls`, no
simulator or extractor efficiency claim `#5293`). -/
theorem dleqVRF_adaptive_honestKey_wrongOutput_soundness_withinCalls [Fact q.Prime] [Fintype C]
    [Nonempty C] (hg : g ≠ 0) (sk : ZMod q) :
    Game.SuccWithin
      (fun (A : ℕ → NIZKSimProver (ZMod q) (G × G × G) (G × G) C (ZMod q)) n =>
        fiatShamirNIZKRealExtGameOn
          (fun (u, v, w) => decide (v = sk • g ∧ w ≠ sk • u))
          (chaumPedersen ι g)
          (fun α (u, v, w) => decide (α • g = v ∧ α • u = w)) (A n))
      (WithinNIZKSimProverCalls (fun _ => ZMod q) (fun _ => G × G × G) (fun _ => G × G)
        (fun _ => C) (fun _ => ZMod q))
      (fun _ r => nizkAdaptiveSoundnessError r.1 r.2 (Fintype.card C) (q : ℝ≥0)⁻¹) := by
  rw [← Game.indistinguishableWithin_pure_false_iff]
  refine fiatShamirNIZK_adaptiveFalseStatementSoundness_withinQueries
    (fun _ => chaumPedersen ι g)
    (fun _ α (u, v, w) => α • g = v ∧ α • u = w)
    (fun _ α (u, v, w) => α • g = v ∧ α • u = w)
    (fun _ => linearSimulate (fun s => (LinearMap.toSpanSingleton (ZMod q) G g).prod
      (LinearMap.toSpanSingleton (ZMod q) G s.fst)) Prod.snd ι)
    (fun _ => linearExtract ι)
    (fun _ α (u, v, w) => decide (α • g = v ∧ α • u = w))
    (fun _ => (q : ℝ≥0)⁻¹)
    (fun _ _ _ hv => of_decide_eq_true hv)
    (fun _ => chaumPedersen_specialSoundness (ι := ι) (g := g))
    (fun _ => chaumPedersen_specialHVZK (ι := ι) (g := g))
    (fun _ => chaumPedersen_unpredictableCommitments (ι := ι) (smul_left_injective (ZMod q) hg))
    (fun _ => linearSimCoinSource (fun s : G × G × G =>
      (LinearMap.toSpanSingleton (ZMod q) G g).prod
        (LinearMap.toSpanSingleton (ZMod q) G s.fst)) Prod.snd ι)
    (fun _ (u, v, w) => decide (v = sk • g ∧ w ≠ sk • u))
    (fun _ (u, v, w) hadm α ⟨hpk, hα⟩ => by
      obtain ⟨h1, h2⟩ := of_decide_eq_true hadm
      exact h2 (hα.symm.trans (congrArg (· • u)
        (smul_left_injective (ZMod q) hg (hpk.trans h1)))))

/-- Exact division-free `< 1` regime characterization for `nizkAdaptiveSoundnessError Qp Qro cardC
(q : ℝ≥0)⁻¹`: when `0 < q` and `0 < cardC`, the error is strictly below `1` if and only if
`Qp * (Qp + Qro) * cardC + (Qro + 1) * q < q * cardC`. -/
theorem dleqVRFAdaptiveSoundnessError_lt_one_iff {Qp Qro cardC q : ℕ} (hq : 0 < q)
    (hC : 0 < cardC) :
    nizkAdaptiveSoundnessError Qp Qro cardC (q : ℝ≥0)⁻¹ < 1 ↔
      Qp * (Qp + Qro) * cardC + (Qro + 1) * q < q * cardC := by
  have hqR : (0 : ℝ≥0) < q := Nat.cast_pos.mpr hq
  have hCR : (0 : ℝ≥0) < cardC := Nat.cast_pos.mpr hC
  have hqcPos : (0 : ℝ≥0) < ((q * cardC : ℕ) : ℝ≥0) := by positivity
  have heq :
      nizkAdaptiveSoundnessError Qp Qro cardC (q : ℝ≥0)⁻¹ =
        ((Qp * (Qp + Qro) * cardC + (Qro + 1) * q : ℕ) : ℝ≥0) / ((q * cardC : ℕ) : ℝ≥0) := by
    unfold nizkAdaptiveSoundnessError nizkZKError
    push_cast
    field_simp [hqR.ne', hCR.ne']
  rw [heq, div_lt_one hqcPos, Nat.cast_lt]

private def dleqWrongOutputTrialCommit {q : ℕ} {G C : Type} [AddCommGroup G] [Module (ZMod q) G]
    (ι : C ↪ ZMod q) (g pk u γ : G) (c₀ : C) (j : ℕ) : G × G :=
  ((j : ZMod q) • g - ι c₀ • pk, (j : ZMod q) • u - ι c₀ • γ)

private def dleqWrongOutputTrialLoop {q : ℕ} {G C : Type} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq C] (ι : C ↪ ZMod q) (g pk u γ : G) (c₀ : C) :
    ℕ → ℕ → OracleComp (NIZKHashSpec (G × G × G) (G × G) C) ((G × G) × ZMod q)
  | i, 0 => pure (dleqWrongOutputTrialCommit ι g pk u γ c₀ i, (i : ZMod q))
  | i, k + 1 => do
    let t := dleqWrongOutputTrialCommit ι g pk u γ c₀ i
    let c ← OracleComp.query (spec := NIZKHashSpec (G × G × G) (G × G) C) ((u, pk, γ), t)
    if c = c₀ then pure (t, (i : ZMod q))
    else dleqWrongOutputTrialLoop ι g pk u γ c₀ (i + 1) k

/-- Explicit `Qro`-query distinct-commitment cheating prover against wrong-output Chaum–Pedersen
DLEQ-VRF proofs: tries up to `Qro` distinct commitments `((j • g - ι c₀ • pk), (j • u - ι c₀ • γ))`
against the random oracle looking for target challenge `c₀`, and otherwise outputs the
`(Qro + 1)`-th unqueried commitment with response `Qro`. -/
noncomputable def dleqWrongOutputTrialProver {q : ℕ} {G C : Type} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq C] (ι : C ↪ ZMod q) (g pk u γ : G) (c₀ : C) (Qro : ℕ) :
    NIZKProver (G × G × G) (G × G) C (ZMod q) where
  Coins := Unit
  coins := PMF.pure ()
  prove _ _ := dleqWrongOutputTrialLoop ι g pk u γ c₀ 0 Qro

private lemma isQueryBounded_dleqWrongOutputTrialLoop {q : ℕ} {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq C]
    (ι : C ↪ ZMod q) (g pk u γ : G) (c₀ : C) (i k : ℕ) :
    OracleComp.IsQueryBounded (dleqWrongOutputTrialLoop ι g pk u γ c₀ i k) k := by
  induction k generalizing i with
  | zero => exact .pure _ 0
  | succ k ih =>
    refine .liftBind _ _ k fun c => ?_
    split_ifs
    · exact .pure _ k
    · exact ih (i + 1)

/-- `dleqWrongOutputTrialProver ι g pk u γ c₀ Qro` makes at most `Qro` random-oracle calls for
every coin state and input statement. -/
theorem isQueryBounded_dleqWrongOutputTrialProver {q : ℕ} {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq C]
    (ι : C ↪ ZMod q) (g pk u γ : G) (c₀ : C) (Qro : ℕ) (y : G × G × G)
    (s : (dleqWrongOutputTrialProver ι g pk u γ c₀ Qro).Coins) :
    OracleComp.IsQueryBounded
      ((dleqWrongOutputTrialProver ι g pk u γ c₀ Qro).prove y s) Qro := by
  exact isQueryBounded_dleqWrongOutputTrialLoop ι g pk u γ c₀ 0 Qro

private lemma dleqWrongOutputTrialCommit_inj {q : ℕ} {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [Fact q.Prime] {g : G} (hg : g ≠ 0)
    (ι : C ↪ ZMod q) (pk u γ : G) (c₀ : C) {i j : ℕ} (hi : i < q) (hj : j < q)
    (heq : dleqWrongOutputTrialCommit ι g pk u γ c₀ i =
      dleqWrongOutputTrialCommit ι g pk u γ c₀ j) : i = j := by
  have h1 : (i : ZMod q) • g = (j : ZMod q) • g := sub_left_injective (congrArg Prod.fst heq)
  have hz : (i : ZMod q) = (j : ZMod q) := smul_left_injective (ZMod q) hg h1
  have := congrArg ZMod.val hz
  rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this

private lemma verify_dleqWrongOutputTrialCommit_eq [Fact q.Prime] [DecidableEq C]
    (hg : g ≠ 0) (sk : ZMod q) (u γ : G) (hγ : γ ≠ sk • u) (c₀ : C) (j : ℕ) (c : C) :
    (chaumPedersen ι g).verify (u, sk • g, γ)
        (dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ j) c (j : ZMod q) =
      decide (c = c₀) := by
  by_cases hc : c = c₀
  · subst hc
    simp only [decide_true]
    change (chaumPedersen ι g).Accepts (u, sk • g, γ)
      (dleqWrongOutputTrialCommit ι g (sk • g) u γ c j) c (j : ZMod q)
    simp [chaumPedersen_accepts_iff, dleqWrongOutputTrialCommit]
  · simp only [hc, decide_false]
    refine Bool.eq_false_of_ne_true fun hvis => ?_
    have hacc : (chaumPedersen ι g).Accepts (u, sk • g, γ)
        (dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ j) c (j : ZMod q) := hvis
    have hacc0 : (chaumPedersen ι g).Accepts (u, sk • g, γ)
        (dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ j) c₀ (j : ZMod q) := by
      simp [chaumPedersen_accepts_iff, dleqWrongOutputTrialCommit]
    obtain ⟨hpk, hα⟩ := chaumPedersen_specialSoundness (ι := ι) (g := g) _ _ _ _ _ _ hc
      hacc hacc0
    exact hγ (hα.symm.trans (congrArg (· • u) (smul_left_injective (ZMod q) hg hpk)))

private lemma fiatShamirNIZKVerify_run_some [NeZero q] [Fintype C] [Nonempty C]
    (y : G × G × G) (t : G × G) (z : ZMod q) (cache : List (((G × G × G) × (G × G)) × C))
    (c : C) (hlook : cache.lookup (y, t) = some c) :
    ((OracleComp.interpret (ROMSignature.oracle C)
      (fiatShamirNIZKVerify (chaumPedersen ι g) y (t, z))).run cache) =
      PMF.pure ((chaumPedersen ι g).verify y t c z, cache) := by
  classical
  simp only [fiatShamirNIZKVerify, OracleComp.interpret_map, OracleComp.interpret_query,
    StateT.run_map, ROMSignature.run_oracle_of_lookup_eq_some hlook, PMF.monad_map_eq_map,
    _root_.PMF.pure_map]

private lemma fiatShamirNIZKVerify_run_none [NeZero q] [Fintype C] [Nonempty C]
    (y : G × G × G) (t : G × G) (z : ZMod q) (cache : List (((G × G × G) × (G × G)) × C))
    (hlook : cache.lookup (y, t) = none) :
    ((OracleComp.interpret (ROMSignature.oracle C)
        (fiatShamirNIZKVerify (chaumPedersen ι g) y (t, z))).run cache).map Prod.fst =
      (PMF.uniformOfFintype C).map fun c => (chaumPedersen ι g).verify y t c z := by
  classical
  simp only [fiatShamirNIZKVerify, OracleComp.interpret_map, OracleComp.interpret_query,
    StateT.run_map, ROMSignature.run_oracle_of_lookup_eq_none hlook, PMF.monad_map_eq_map,
    PMF.map_bind, _root_.PMF.pure_map]
  rfl

private lemma card_filter_mul_inv_eq {C : Type} [Fintype C] [Nonempty C]
    (p : C → Prop) [DecidablePred p] (c₀ : C) (hp : ∀ c, p c ↔ c ≠ c₀) :
    ((Finset.univ.filter p).card : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ =
      1 - (Fintype.card C : ℝ≥0∞)⁻¹ := by
  classical
  have hfilt : Finset.univ.filter p = Finset.univ.erase c₀ := by
    ext c
    simp [hp]
  have hc0 : (Fintype.card C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcTop : (Fintype.card C : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hinvTop : (Fintype.card C : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc0
  have hsub : ((Fintype.card C - 1 : ℕ) : ℝ≥0∞) = (Fintype.card C : ℝ≥0∞) - 1 := by
    refine ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top ?_
    exact_mod_cast Nat.sub_add_cancel Fintype.card_pos
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, hsub,
    ENNReal.sub_mul (fun _ _ => hinvTop), one_mul, ENNReal.mul_inv_cancel hc0 hcTop]

private lemma dleqWrongOutputTrialCommit_miss_cons {q : ℕ} {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fact q.Prime]
    (ι : C ↪ ZMod q) {g : G} (hg : g ≠ 0) (sk : ZMod q) (u γ : G) (c₀ c : C)
    {i k : ℕ} (hik : i + (k + 1) < q) (cache : List (((G × G × G) × (G × G)) × C))
    (hmiss : ∀ j, i ≤ j → j ≤ i + (k + 1) →
      cache.lookup ((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ j) = none) :
    ∀ j, i + 1 ≤ j → j ≤ i + 1 + k →
      (((((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ i), c) :: cache).lookup
        ((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ j)) = none := by
  intro j hj1 hj2
  have hne : dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ i ≠
      dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ j := by
    intro hEq
    have hij := dleqWrongOutputTrialCommit_inj hg ι (sk • g) u γ c₀ (by omega) (by omega) hEq
    omega
  have hbeq : (((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ j) ==
      ((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ i)) = false :=
    beq_false_of_ne fun h => hne (congrArg Prod.snd h).symm
  change (match ((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ j) ==
      ((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ i) with
    | true => some c
    | false => cache.lookup ((u, sk • g, γ),
        dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ j)) = none
  rw [hbeq]
  exact hmiss j (by omega) (by omega)

private lemma dleqWrongOutputTrialLoop_false_zero [Fact q.Prime] [Fintype C] [Nonempty C]
    [DecidableEq C] (hg : g ≠ 0) (sk : ZMod q) (u γ : G) (hγ : γ ≠ sk • u) (c₀ : C)
    (i : ℕ) (cache : List (((G × G × G) × (G × G)) × C))
    (hlook : cache.lookup ((u, sk • g, γ),
      dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ i) = none) :
    (do
      let (prf, cache') ← (OracleComp.interpret (ROMSignature.oracle C)
        (dleqWrongOutputTrialLoop ι g (sk • g) u γ c₀ i 0)).run cache
      let (acc, _) ← (OracleComp.interpret (ROMSignature.oracle C)
        (fiatShamirNIZKVerify (chaumPedersen ι g) (u, sk • g, γ) prf)).run cache'
      return acc) false = 1 - (Fintype.card C : ℝ≥0∞)⁻¹ := by
  simp only [dleqWrongOutputTrialLoop, OracleComp.interpret_pure, StateT.run_pure,
    PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.pure_bind]
  have hmap :
      ((OracleComp.interpret (ROMSignature.oracle C)
          (fiatShamirNIZKVerify (chaumPedersen ι g) (u, sk • g, γ)
            (dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ i, (i : ZMod q)))).run
          cache).map Prod.fst =
        (PMF.uniformOfFintype C).map fun c => decide (c = c₀) := by
    rw [fiatShamirNIZKVerify_run_none (ι := ι) (g := g) _ _ _ _ hlook]
    refine congrArg (PMF.map · (PMF.uniformOfFintype C)) (funext fun c => ?_)
    exact verify_dleqWrongOutputTrialCommit_eq (ι := ι) hg sk u γ hγ c₀ i c
  change (((OracleComp.interpret (ROMSignature.oracle C) _).run cache).map Prod.fst) false = _
  rw [hmap, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  exact card_filter_mul_inv_eq _ c₀ fun _ => by simp [eq_comm]

private lemma dleqWrongOutputTrialLoop_false_step [Fact q.Prime] [Fintype C] [Nonempty C]
    [DecidableEq C] (hg : g ≠ 0) (sk : ZMod q) (u γ : G) (hγ : γ ≠ sk • u) (c₀ : C)
    (k i : ℕ) (cache : List (((G × G × G) × (G × G)) × C)) (hik : i + (k + 1) < q)
    (hmiss : ∀ j, i ≤ j → j ≤ i + (k + 1) →
      cache.lookup ((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ j) = none)
    (ih : ∀ i' cache', i' + k < q →
      (∀ j, i' ≤ j → j ≤ i' + k →
        cache'.lookup ((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ j) = none) →
      (do
        let (prf, cache'') ← (OracleComp.interpret (ROMSignature.oracle C)
          (dleqWrongOutputTrialLoop ι g (sk • g) u γ c₀ i' k)).run cache'
        let (acc, _) ← (OracleComp.interpret (ROMSignature.oracle C)
          (fiatShamirNIZKVerify (chaumPedersen ι g) (u, sk • g, γ) prf)).run cache''
        return acc) false = (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (k + 1)) :
    (do
      let (prf, cache') ← (OracleComp.interpret (ROMSignature.oracle C)
        (dleqWrongOutputTrialLoop ι g (sk • g) u γ c₀ i (k + 1))).run cache
      let (acc, _) ← (OracleComp.interpret (ROMSignature.oracle C)
        (fiatShamirNIZKVerify (chaumPedersen ι g) (u, sk • g, γ) prf)).run cache'
      return acc) false = (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (k + 2) := by
  have hlook := hmiss i le_rfl (Nat.le_add_right i (k + 1))
  simp only [dleqWrongOutputTrialLoop, OracleComp.interpret_bind, OracleComp.interpret_query,
    StateT.run_bind, ROMSignature.run_oracle_of_lookup_eq_none hlook, PMF.monad_bind_eq_bind,
    PMF.bind_bind]
  rw [PMF.bind_apply, tsum_fintype]
  trans ∑ c : C, if c = c₀ then (0 : ℝ≥0∞) else
      (Fintype.card C : ℝ≥0∞)⁻¹ * (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (k + 1)
  · refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c = c₀
    · subst hc
      simp only [↓reduceIte, OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
        PMF.pure_bind]
      have hlk' :
          (((((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c i), c) ::
              cache).lookup
            ((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c i)) = some c := by
        simp [List.lookup]
      rw [fiatShamirNIZKVerify_run_some (ι := ι) (g := g) _ _ _ _ c hlk',
        verify_dleqWrongOutputTrialCommit_eq (ι := ι) hg sk u γ hγ c i c, decide_eq_true rfl,
        PMF.pure_bind, PMF.pure_apply]
      simp
    · simp only [PMF.pure_bind, hc, ↓reduceIte, PMF.uniformOfFintype_apply]
      congr 1
      simpa only [PMF.monad_bind_eq_bind] using ih (i + 1)
        ((((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ i), c) :: cache)
        (by omega)
        (dleqWrongOutputTrialCommit_miss_cons ι hg sk u γ c₀ c hik cache hmiss)
  simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  rw [← mul_assoc, card_filter_mul_inv_eq _ c₀ fun _ => Iff.rfl, ← pow_succ']

private lemma dleqWrongOutputTrialLoop_false_apply [Fact q.Prime] [Fintype C] [Nonempty C]
    [DecidableEq C] (hg : g ≠ 0) (sk : ZMod q) (u γ : G) (hγ : γ ≠ sk • u) (c₀ : C) :
    ∀ (k i : ℕ) (cache : List (((G × G × G) × (G × G)) × C)),
      i + k < q →
      (∀ j, i ≤ j → j ≤ i + k →
        cache.lookup ((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ j) = none) →
      (do
        let (prf, cache') ← (OracleComp.interpret (ROMSignature.oracle C)
          (dleqWrongOutputTrialLoop ι g (sk • g) u γ c₀ i k)).run cache
        let (acc, _) ← (OracleComp.interpret (ROMSignature.oracle C)
          (fiatShamirNIZKVerify (chaumPedersen ι g) (u, sk • g, γ) prf)).run cache'
        return acc) false =
        (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro i cache _ hmiss
    simpa only [zero_add, pow_one] using
      dleqWrongOutputTrialLoop_false_zero (ι := ι) hg sk u γ hγ c₀ i cache
        (hmiss i le_rfl (Nat.le_refl i))
  | succ k ih =>
    intro i cache hik hmiss
    exact dleqWrongOutputTrialLoop_false_step (ι := ι) hg sk u γ hγ c₀ k i cache hik hmiss ih

/-- **Exact wrong-output tightness of Chaum–Pedersen DLEQ-VRF**: for any wrong output
`γ ≠ sk • u`, generator `g ≠ 0`, target challenge `c₀ : C`, and query count `Qro < q`,
`dleqWrongOutputTrialProver` succeeds in `fiatShamirNIZKPokGame` with exact probability
`1 - (1 - (Fintype.card C : ℝ≥0)⁻¹) ^ (Qro + 1)` (at `Qro = 0`, exact `(Fintype.card C : ℝ≥0)⁻¹`;
at `Fintype.card C = 1`, exact `1`). -/
theorem succProbability_fiatShamirNIZKPokGame_dleqWrongOutputTrialProver_eq [Fact q.Prime]
    [Fintype C] [Nonempty C] [DecidableEq C] (hg : g ≠ 0) (sk : ZMod q) (u γ : G)
    (hγ : γ ≠ sk • u) (c₀ : C) {Qro : ℕ} (hQ : Qro < q) :
    Game.succProbability
        (fiatShamirNIZKPokGame (chaumPedersen ι g)
          (dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro) (u, sk • g, γ)) =
      1 - (1 - (Fintype.card C : ℝ≥0)⁻¹) ^ (Qro + 1) := by
  have hfalse :
      fiatShamirNIZKPokGame (chaumPedersen ι g)
          (dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro) (u, sk • g, γ) false =
        (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (Qro + 1) := by
    simpa only [fiatShamirNIZKPokGame, dleqWrongOutputTrialProver, PMF.monad_pure_eq_pure,
      PMF.monad_bind_eq_bind, PMF.pure_bind] using
      dleqWrongOutputTrialLoop_false_apply (ι := ι) hg sk u γ hγ c₀ Qro 0 []
        (by simpa only [Nat.zero_add] using hQ) fun _ _ _ => List.lookup_nil
  have hsum :
      fiatShamirNIZKPokGame (chaumPedersen ι g)
          (dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro) (u, sk • g, γ) true +
        fiatShamirNIZKPokGame (chaumPedersen ι g)
          (dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro) (u, sk • g, γ) false = 1 :=
    Cslib.Probability.PMF.apply_true_add_apply_false _
  have hpowTop : (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (Qro + 1) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hcard0 : (Fintype.card C : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcoe :
      ((1 - (1 - (Fintype.card C : ℝ≥0)⁻¹) ^ (Qro + 1) : ℝ≥0) : ℝ≥0∞) =
        1 - (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (Qro + 1) := by
    rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_sub, ENNReal.coe_one,
      ENNReal.coe_inv hcard0, ENNReal.coe_natCast]
  have htrue :
      fiatShamirNIZKPokGame (chaumPedersen ι g)
          (dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro) (u, sk • g, γ) true =
        ((1 - (1 - (Fintype.card C : ℝ≥0)⁻¹) ^ (Qro + 1) : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.eq_sub_of_add_eq hpowTop (hfalse ▸ hsum)).trans hcoe.symm
  rw [Game.succProbability, htrue, ENNReal.toNNReal_coe]

/-- Concrete `Game.SuccWithin` refutation for single-statement honest-key wrong-output soundness
whenever `Within` admits `dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro` at `(n, r)` with
`Qro < q` and `ε n r < 1 - (1 - (Fintype.card C : ℝ≥0)⁻¹) ^ (Qro + 1)`. -/
theorem not_dleqVRF_honestKey_wrongOutput_succWithin_of_lt [Fact q.Prime] [Fintype C]
    [Nonempty C] [DecidableEq C] (hg : g ≠ 0) (sk : ZMod q) (u γ : G) (hγ : γ ≠ sk • u)
    (c₀ : C) {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → NIZKProver (G × G × G) (G × G) C (ZMod q)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n Qro : ℕ} {r : Resource} (hQ : Qro < q)
    (hw : Within n r fun _ => dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro)
    (hlt : ε n r < 1 - (1 - (Fintype.card C : ℝ≥0)⁻¹) ^ (Qro + 1)) :
    ¬ Game.SuccWithin
        (fun (A : ℕ → NIZKProver (G × G × G) (G × G) C (ZMod q)) m =>
          fiatShamirNIZKPokGame (chaumPedersen ι g) (A m) (u, sk • g, γ))
        Within ε :=
  Game.SuccWithin.not_of_lt n r (fun _ => dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro) hw
    (hlt.trans_eq
      (succProbability_fiatShamirNIZKPokGame_dleqWrongOutputTrialProver_eq (ι := ι) hg sk u γ hγ
        c₀ hQ).symm)

end FixedGroupConcrete

end Cslib.Crypto.Protocols.DLEQVRF
