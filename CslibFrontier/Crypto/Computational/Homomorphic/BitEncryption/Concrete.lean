/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.BoundedUniform
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.Homomorphic.BitEncryption.PolyTime
public import CslibFrontier.Crypto.Computational.Homomorphic.BitEncryption.Time
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Computational.Homomorphic.BitEncryption.Size
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Bit-Encryption Hybrid Bounds, Finite-Control Reductions, and Refutations

Builds the concrete resource-indexed security, finite-control (`Encryption.WithinStageControl`)
reduction, saved-tape replay, and necessity-refutation layer atop
`CslibFrontier.Crypto.Computational.Homomorphic.BitEncryption` (`Size`, `PolyTime`, `CoinTape`,
and `Time`):

1. **Concrete real-vs-zero and word-encryption hybrid error surfaces (`bitEncryptZeroError`,
   `bitEncryptWordError`, `< 1` regimes & sharpness):**
   Defines `encryptBitsZeroGameOn` and `encryptBitsHybridGameOn` interpolating between
   `E.encryptBits` on the chosen word and on equal-length zeros, together with concrete non-dyadic
   error bounds `bitEncryptZeroError L t ε₁ = L * ε₁ + (2 ^ t)⁻¹` and
   `bitEncryptWordError L t ε₁ = 2 * bitEncryptZeroError L t ε₁` (using bounded rejection sampling
   `ProbComp.sampleUniformInterval` rather than `dyadicSize` rounding), explicit `< 1` parameter
   regimes (`1 ≤ t` with `L * ε₁ < 1 / 2`, and `2 ≤ t` with `L * ε₁ < 1 / 4`), and threshold
   sharpness (`t ≤ 1` for word bounds, and `1 / 2 ≤ L * ε₁` at `t = 1`).
2. **Concrete finite-control splice reduction (`spliceBitAdversary`, `spliceBitControlProfile`):**
   Constructs `spliceBitAdversary` reducing `encryptBitsZeroGameOn` to single-bit
   `Encryption.game E.keyGen E.encrypt` via `E.spliceEncryptedBit` and
   `ProbComp.sampleUniformInterval`, certifies its uniform strict-PPT admissibility
   (`isPPT_spliceBitAdversary`), and proves fixed adversary-independent finite-control runtime lifts
   (`exists_withinStageControl_spliceBitAdversary`).
3. **Concrete `IndistinguishableWithin` transfers and asymptotic `WordINDCPA` recovery:**
   Transfers finite-control single-bit `Game.IndistinguishableWithin` security to
   `encryptBitsZeroGameOn` (`encryptBitsZero_controlWithin_of_indcpa`) and equal-length
   `Encryption.gameOn valid E.keyGen (Encryption.bitwiseEncrypt E.encrypt)`
   (`indcpaControlWithin_bitwiseEncrypt`), and recovers uniform `Encryption.INDCPAOn` and
   `Encryption.WordINDCPA` directly from finite-control single-bit security.
4. **Fixed-width saved-tape replay time, space, and splice size bounds:**
   Combines `Scheme.FixedWidth` with `BitEncryption.Size` and `BitEncryption.Time`
   (`length_and_mem_spliceEncryptedBit_of_fixedWidth`,
   `exists_encryptBitsCoins_fixedWidth_time_bound`) to bind ciphertext widths and callback clocks.
5. **Concrete refutations and separations:**
   Proves `lengthDiffWordAdversary` achieves exact advantage `1` in unrestricted
   `Encryption.game E.keyGen (Encryption.bitwiseEncrypt E.encrypt)` for *every* `Scheme` (showing
   equal-length admissibility is necessary), `clearBitScheme` achieves advantage `1` in
   `encryptBitsZeroGameOn` and refutes `WordINDCPA`, and `halfLeakBitScheme` exhibits exact
   multi-bit leakage amplification `1 - (2⁻¹) ^ k` across `k`-bit words.

## Main definitions

* `Cslib.Crypto.Homomorphic.Scheme.encBitEncryptInput`: unary/key/bit encryption input encoding.
* `Cslib.Crypto.Homomorphic.Scheme.encryptBitsZeroGameOn`,
  `Cslib.Crypto.Homomorphic.Scheme.encryptBitsHybridGameOn`: real-vs-zero and cut-indexed hybrid
  experiments for `E.encryptBits`.
* `Cslib.Crypto.Homomorphic.Scheme.validWordBound`: unary length-bounded word admissibility.
* `Cslib.Crypto.Homomorphic.Scheme.bitEncryptZeroError`,
  `Cslib.Crypto.Homomorphic.Scheme.bitEncryptWordError`: concrete non-dyadic hybrid error budgets.
* `Cslib.Crypto.Homomorphic.Scheme.spliceBitStageSteps`,
  `Cslib.Crypto.Homomorphic.Scheme.spliceBitControlProfile`,
  `Cslib.Crypto.Homomorphic.Scheme.spliceBitAdversary`: concrete bit-splice reduction and its
  finite-control `StageControlProfile`.
* `Cslib.Crypto.Homomorphic.Scheme.swapWordMessages`,
  `Cslib.Crypto.Homomorphic.Scheme.swapWordControlProfile`: message-swapping wrapper.
* `Cslib.Crypto.Homomorphic.Scheme.lengthDiffWordAdversary`,
  `Cslib.Crypto.Homomorphic.Scheme.clearBitScheme`,
  `Cslib.Crypto.Homomorphic.Scheme.clearBitZeroAdversary`,
  `Cslib.Crypto.Homomorphic.Scheme.halfLeakBitScheme`,
  `Cslib.Crypto.Homomorphic.Scheme.halfLeakAllOnesAdversary`: concrete separation fixtures.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.bitEncryptZeroError_lt_one`,
  `Cslib.Crypto.Homomorphic.Scheme.bitEncryptWordError_lt_one`,
  `Cslib.Crypto.Homomorphic.Scheme.one_le_bitEncryptWordError_of_attempts_le_one`,
  `Cslib.Crypto.Homomorphic.Scheme.one_le_bitEncryptZeroError_of_half_le_one_attempt`: concrete
  `< 1` regimes and threshold sharpness.
* `Cslib.Crypto.Homomorphic.Scheme.exists_withinStageControl_spliceBitAdversary`,
  `Cslib.Crypto.Homomorphic.Scheme.isPPT_spliceBitAdversary`: finite-control and uniform strict-PPT
  reduction lifts.
* `Cslib.Crypto.Homomorphic.Scheme.advantage_encryptBitsZeroGameOn_le`,
  `Cslib.Crypto.Homomorphic.Scheme.encryptBitsZero_controlWithin_of_indcpa`,
  `Cslib.Crypto.Homomorphic.Scheme.indcpaControlWithin_bitwiseEncrypt`,
  `Cslib.Crypto.Homomorphic.Scheme.indcpaOn_bitwiseEncrypt_of_controlWithin`,
  `Cslib.Crypto.Homomorphic.Scheme.wordINDCPA_bitwiseEncrypt_of_controlWithin`: concrete hybrid
  transfers and asymptotic recovery.
* `Cslib.Crypto.Homomorphic.Scheme.length_and_mem_spliceEncryptedBit_of_fixedWidth`,
  `Cslib.Crypto.Homomorphic.Scheme.exists_encryptBitsCoins_fixedWidth_time_bound`: fixed-width
  splice sizes and saved-tape time/space specialization.
* `Cslib.Crypto.Homomorphic.Scheme.advantage_game_bitwiseEncrypt_lengthDiff_eq_one`,
  `Cslib.Crypto.Homomorphic.Scheme.not_wordINDCPA_unrestricted_of_bitwiseEncrypt`,
  `Cslib.Crypto.Homomorphic.Scheme.advantage_encryptBitsZeroGameOn_clearBit_eq_one`,
  `Cslib.Crypto.Homomorphic.Scheme.not_encryptBitsZero_controlWithin_clearBit`,
  `Cslib.Crypto.Homomorphic.Scheme.not_wordINDCPA_clearBit`,
  `Cslib.Crypto.Homomorphic.Scheme.advantage_encryptBitsZero_halfLeak_eq`,
  `Cslib.Crypto.Homomorphic.Scheme.not_wordINDCPA_halfLeak`: concrete refutations and
  multi-bit amplification bounds.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*][Gentry2009], Section 2 (hybrid
  coordinate bit-encryption paradigm; the finite-control `WithinStageControl` and bounded-rejection
  `sampleUniformInterval` concrete transfers are original formalization infrastructure).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.2 (Attack Game 11.1, p. 436).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 12.2.2 (bitwise hybrid argument; locator not verified).
-/

public section

namespace Cslib.Crypto.Homomorphic.Scheme

open Probability Probability.ControlTime Turing.MultiTapeTM Encryption Circuits
open scoped NNReal ENNReal

section GamesAndRegimes

/-- Input encoding `(n, pk, b)` for bit-level homomorphic encryption algorithms. -/
abbrev encBitEncryptInput : (ℕ × List Bool × Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits encBool)

/-- Real-vs-zero bit-encryption hybrid game: `adversary` receives `pk`, chooses `(m₀, m₁)` and
saves a state; when `valid n pk m₀ m₁` holds, it receives `E.encryptBits n pk m₀` (`bit = false`)
or `E.encryptBits n pk (List.replicate m₀.length false)` (`bit = true`), framed via
`encList encBits`. -/
@[expose] def encryptBitsZeroGameOn (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (E : Scheme) (adversary : WordAdversary) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let keys ← E.keyGen n
  let choice ← adversary.choose n keys.1
  if valid n keys.1 choice.msg₀ choice.msg₁ then
    let target := if bit then List.replicate choice.msg₀.length false else choice.msg₀
    let cts ← E.encryptBits n keys.1 target
    adversary.guess n choice.state (encList encBits cts)
  else
    return false

/-- Cut-indexed bitwise encryption hybrid experiment interpolating between `E.encryptBits n pk m₀`
(`cut = 0`) and `E.encryptBits n pk (List.replicate m₀.length false)` (`cut ≥ m₀.length`). -/
@[expose] def encryptBitsHybridGameOn (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (E : Scheme) (adversary : WordAdversary) (cut n : ℕ) : ProbComp Bool := do
  let keys ← E.keyGen n
  let choice ← adversary.choose n keys.1
  if valid n keys.1 choice.msg₀ choice.msg₁ then
    let cts ← E.encryptBitsHybrid n keys.1 choice.msg₀ cut
    adversary.guess n choice.state (encList encBits cts)
  else
    return false

/-- Distributional identity at cut `0` (`encryptBitsZeroGameOn` with `bit = false`). -/
theorem eval_encryptBitsHybridGameOn_zero
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (E : Scheme) (adversary : WordAdversary) (n : ℕ) :
    ProbComp.eval (encryptBitsHybridGameOn valid E adversary 0 n) =
      ProbComp.eval (encryptBitsZeroGameOn valid E adversary false n) := by
  simp only [encryptBitsHybridGameOn, encryptBitsZeroGameOn, encryptBitsHybrid_zero,
    Bool.false_eq_true, ↓reduceIte]

/-- Distributional identity at any cut `cut ≥ L` whenever `valid` caps `m₀.length ≤ L`. -/
theorem eval_encryptBitsHybridGameOn_of_le
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (E : Scheme) (adversary : WordAdversary) {cut L n : ℕ}
    (hlen : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length ≤ L)
    (hcut : L ≤ cut) :
    ProbComp.eval (encryptBitsHybridGameOn valid E adversary cut n) =
      ProbComp.eval (encryptBitsZeroGameOn valid E adversary true n) := by
  simp only [encryptBitsHybridGameOn, encryptBitsZeroGameOn, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  refine congrArg (PMF.bind _) (funext fun choice => ?_)
  by_cases hv : valid n keys.1 choice.msg₀ choice.msg₁ = true
  · have hmin : min cut choice.msg₀.length = choice.msg₀.length :=
      Nat.min_eq_right ((hlen keys hkeys _ _ hv).trans hcut)
    have hdrop : choice.msg₀.drop cut = [] :=
      List.drop_eq_nil_of_le ((hlen keys hkeys _ _ hv).trans hcut)
    simp only [hv, ↓reduceIte, encryptBitsHybrid, hmin, hdrop, List.append_nil]
  · simp [hv]

/-- Unary length-capped admissibility predicate `m₀.length ≤ maxLen n`. -/
@[expose] def validWordBound (maxLen : ℕ → ℕ) (n : ℕ) (_pk m₀ _m₁ : List Bool) : Bool :=
  decide (m₀.length ≤ maxLen n)

/-- `validWordBound maxLen` is computable in polynomial time whenever `maxLen` is unary
polynomial-time computable. -/
theorem computableInPolyTime_validWordBound {maxLen : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxLen encUnary encUnary) :
    ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => validWordBound maxLen n pk m₀ m₁)
      (encChallengePairInput encBits) encBool := by
  realize_ppt [validWordBound]

/-- Concrete non-dyadic bit-hybrid error budget `L * ε₁ + (2 ^ t)⁻¹` for real-vs-zero bit-vector
encryption with bounded rejection sampling (`t` attempts over `[0, L)`). -/
@[expose] noncomputable def bitEncryptZeroError (L t : ℕ) (ε₁ : ℝ≥0) : ℝ≥0 :=
  (L : ℝ≥0) * ε₁ + ((2 : ℝ≥0) ^ t)⁻¹

/-- Concrete non-dyadic two-word hybrid error budget `2 * bitEncryptZeroError L t ε₁`. -/
@[expose] noncomputable def bitEncryptWordError (L t : ℕ) (ε₁ : ℝ≥0) : ℝ≥0 :=
  2 * bitEncryptZeroError L t ε₁

/-- Concrete `< 1` regime for `bitEncryptZeroError`: `1 ≤ t` and `L * ε₁ < 1 / 2` guarantee
`bitEncryptZeroError L t ε₁ < 1`. -/
theorem bitEncryptZeroError_lt_one {L t : ℕ} {ε₁ : ℝ≥0}
    (ht : 1 ≤ t) (hε : (L : ℝ≥0) * ε₁ < 1 / 2) :
    bitEncryptZeroError L t ε₁ < 1 := by
  have hpow : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ t := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) ht
  have hinv : ((2 : ℝ≥0) ^ t)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hpow
  unfold bitEncryptZeroError
  have hsum : (L : ℝ≥0) * ε₁ + ((2 : ℝ≥0) ^ t)⁻¹ < 1 / 2 + 1 / 2 :=
    add_lt_add_of_lt_of_le hε hinv
  exact hsum.trans_eq (by norm_num)

/-- Concrete `< 1` regime for `bitEncryptWordError`: `2 ≤ t` and `L * ε₁ < 1 / 4` guarantee
`bitEncryptWordError L t ε₁ < 1`. -/
theorem bitEncryptWordError_lt_one {L t : ℕ} {ε₁ : ℝ≥0}
    (ht : 2 ≤ t) (hε : (L : ℝ≥0) * ε₁ < 1 / 4) :
    bitEncryptWordError L t ε₁ < 1 := by
  have hpow : (4 : ℝ≥0) ≤ (2 : ℝ≥0) ^ t := by
    calc
      (4 : ℝ≥0) = (2 : ℝ≥0) ^ 2 := by norm_num
      _ ≤ (2 : ℝ≥0) ^ t := pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) ht
  have hinv : ((2 : ℝ≥0) ^ t)⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hpow
  unfold bitEncryptWordError bitEncryptZeroError
  have hhalf : (L : ℝ≥0) * ε₁ + ((2 : ℝ≥0) ^ t)⁻¹ < 1 / 4 + 1 / 4 :=
    add_lt_add_of_lt_of_le hε hinv
  calc
    2 * ((L : ℝ≥0) * ε₁ + ((2 : ℝ≥0) ^ t)⁻¹) < 2 * (1 / 4 + 1 / 4) := by
      exact mul_lt_mul_of_pos_left hhalf (by norm_num)
    _ = 1 := by norm_num

/-- Sharpness of `2 ≤ t` in `bitEncryptWordError_lt_one`: with `t ≤ 1` attempts,
`1 ≤ bitEncryptWordError L t ε₁` unconditionally. -/
theorem one_le_bitEncryptWordError_of_attempts_le_one {t : ℕ} (ht : t ≤ 1) (L : ℕ) (ε₁ : ℝ≥0) :
    1 ≤ bitEncryptWordError L t ε₁ := by
  have hpow : (2 : ℝ≥0) ^ t ≤ 2 := by
    calc
      (2 : ℝ≥0) ^ t ≤ (2 : ℝ≥0) ^ 1 := pow_le_pow_right₀ (by norm_num) ht
      _ = 2 := by norm_num
  have hinv : (2 : ℝ≥0)⁻¹ ≤ ((2 : ℝ≥0) ^ t)⁻¹ := inv_anti₀ (by positivity) hpow
  unfold bitEncryptWordError bitEncryptZeroError
  calc
    (1 : ℝ≥0) = 2 * (2 : ℝ≥0)⁻¹ := by norm_num
    _ ≤ 2 * ((2 : ℝ≥0) ^ t)⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ ≤ 2 * ((L : ℝ≥0) * ε₁ + ((2 : ℝ≥0) ^ t)⁻¹) :=
      mul_le_mul_of_nonneg_left (le_add_self) (by positivity)

/-- Sharpness of `L * ε₁ < 1 / 2` in `bitEncryptZeroError_lt_one` at `t = 1`. -/
theorem one_le_bitEncryptZeroError_of_half_le_one_attempt {L : ℕ} {ε₁ : ℝ≥0}
    (hε : 1 / 2 ≤ (L : ℝ≥0) * ε₁) :
    1 ≤ bitEncryptZeroError L 1 ε₁ := by
  unfold bitEncryptZeroError
  calc
    (1 : ℝ≥0) = 1 / 2 + ((2 : ℝ≥0) ^ 1)⁻¹ := by norm_num
    _ ≤ (L : ℝ≥0) * ε₁ + ((2 : ℝ≥0) ^ 1)⁻¹ := add_le_add hε le_rfl

end GamesAndRegimes

section SpliceReduction

/-- Saved state for `spliceBitAdversary`: active bit, public key, prefix zero count `before`,
plaintext suffix `after`, and saved state word of the target word adversary. -/
private structure SpliceBitState where
  active : Bool
  pk : List Bool
  before : ℕ
  after : List Bool
  stateA : List Bool
  deriving DecidableEq

private dec_structure encSpliceBitState spliceStateDecoder : SpliceBitState where
  active : Decoder.bool,
  pk : Decoder.bits,
  before : Decoder.unary,
  after : Decoder.bits,
  stateA : Decoder.bits

private def activeSpliceState (pk : List Bool) (before : ℕ)
    (after stateA : List Bool) : List Bool :=
  encSpliceBitState ⟨true, pk, before, after, stateA⟩

private def rejectSpliceState : List Bool :=
  encSpliceBitState ⟨false, [], 0, [], []⟩

private def rejectSpliceChoice : ChoiceOut Bool :=
  { msg₀ := false, msg₁ := false, state := rejectSpliceState }

@[simp] private theorem spliceStateDecoder_decode_active (pk : List Bool) (before : ℕ)
    (after stateA : List Bool) :
    spliceStateDecoder.decode (activeSpliceState pk before after stateA) =
      ⟨true, pk, before, after, stateA⟩ :=
  spliceStateDecoder.decode_enc _

@[simp] private theorem spliceStateDecoder_decode_reject :
    spliceStateDecoder.decode rejectSpliceState = ⟨false, [], 0, [], []⟩ :=
  spliceStateDecoder.decode_enc _

/-- Single-bit reduction attacking `encryptBitsZeroGameOn valid E A`: samples a coordinate
`cut? ← ProbComp.sampleUniformInterval (maxLen n) (attempts n)` and challenges the single-bit
scheme on `(m₀[cut], false)`, then splices the returned ciphertext into `E.spliceEncryptedBit`. -/
noncomputable def spliceBitAdversary
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (E : Scheme) (maxLen attempts : ℕ → ℕ) (A : WordAdversary) : Adversary where
  choose n pk := do
    let cut? ← ProbComp.sampleUniformInterval (maxLen n) (attempts n)
    let choice ← A.choose n pk
    match cut? with
    | some cut =>
      if valid n pk choice.msg₀ choice.msg₁ && decide (cut < choice.msg₀.length) then
        pure
          { msg₀ := choice.msg₀.getD cut false
            msg₁ := false
            state := activeSpliceState pk cut (choice.msg₀.drop (cut + 1)) choice.state }
      else
        pure rejectSpliceChoice
    | none => pure rejectSpliceChoice
  guess n st challenge := do
    let d := spliceStateDecoder.decode st
    if d.active then
      let cts ← E.spliceEncryptedBit n d.pk d.before d.after challenge
      A.guess n d.stateA (encList encBits cts)
    else
      pure false

/-- Step schedule achieved by each stage of `spliceBitAdversary` (`sample-keep -> stage -> pure`).
-/
@[expose] def spliceBitStageSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (seqTime (fun m => 2 * gluePoly c d m) (twoStageStep1 c d t)) (gluePoly c d)

/-- Finite-control `StageControlProfile` lifted across `spliceBitAdversary`. -/
@[expose] def spliceBitControlProfile (kC sC cC dC kG sG cG dG : ℕ)
    (B : StageControlProfile) : StageControlProfile where
  choose := ⟨B.choose.tapes + kC, B.choose.states + sC,
    spliceBitStageSteps cC dC B.choose.profile⟩
  guess := ⟨B.guess.tapes + kG, B.guess.states + sG,
    spliceBitStageSteps cG dG B.guess.profile⟩

/-- Polynomial closure of `spliceBitStageSteps`. -/
theorem polynomiallyBounded_spliceBitStageSteps {c d : ℕ} {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (spliceBitStageSteps c d t) :=
  let hg := polynomiallyBounded_gluePoly c d
  polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime ((PolynomiallyBounded.const 2).mul hg)
      (polynomiallyBounded_twoStageStep1 ht))
    hg

-- Shared finite-control composition helper for both `choose` and `guess` stages of
-- `spliceBitAdversary`: `samp -> keep_prep(stage) -> pure(post)`.
private theorem exists_withinControlProfile_sampleKeepStage
    {X M I C Out : Type} {encX : X ↪ List Bool} {encM : M ↪ List Bool}
    {encI : I ↪ List Bool} {encC : C ↪ List Bool} {encOut : Out ↪ List Bool}
    {samp : X → ProbComp M} {prep : X × M → I} {post : (X × M) × C → Out}
    (hsamp : IsPPTOn encX encM samp)
    (hprep : ComputableInPolyTime prep (encProd encX encM) encI)
    (hpost : ComputableInPolyTime post (encProd (encProd encX encM) encC) encOut) :
    ∃ k s c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (B : ControlProfile) (stage : I → ProbComp C),
      WithinControlProfile encI encC n B stage →
      WithinControlProfile encX encOut n
        ⟨B.tapes + k, B.states + s, spliceBitStageSteps c d B.profile⟩
        (fun x => do
          let m ← samp x
          let res ← stage (prep (x, m))
          pure (post ((x, m), res))) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_keep_ppt_controlTime hsamp
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_keep_prep_controlTime hprep
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_pure_controlTime hpost
  let c := c₁ + c₂ + c₃
  let d := d₁ + d₂ + d₃
  have hc₁c : c₁ ≤ c := Nat.le_add_right c₁ c₂ |>.trans (Nat.le_add_right _ _)
  have hd₁d : d₁ ≤ d := Nat.le_add_right d₁ d₂ |>.trans (Nat.le_add_right _ _)
  have hc₂c : c₂ ≤ c := Nat.le_add_left c₂ c₁ |>.trans (Nat.le_add_right _ _)
  have hd₂d : d₂ ≤ d := Nat.le_add_left d₂ d₁ |>.trans (Nat.le_add_right _ _)
  have hc₃c : c₃ ≤ c := Nat.le_add_left c₃ _
  have hd₃d : d₃ ≤ d := Nat.le_add_left d₃ _
  refine ⟨t₁ + t₂ + t₃ + 4, s₁ + s₂ + s₃ + compOverheadStates + compOverheadStates,
    c, d, by omega, by omega, fun n B stage hstage => ?_⟩
  have hs1 := h1.mono le_rfl le_rfl fun _ =>
    Nat.mul_le_mul_left 2 (gluePoly_mono hc₁c hd₁d le_rfl)
  have hs2 := (h2 (T := B.profile) hstage).mono le_rfl le_rfl fun _ =>
    twoStageStep1_le hc₂c hd₂d (fun _ => le_rfl) _
  have hs12 := ComputesInControlTimeOn.bind_seqTime (t₁ := fun m => 2 * gluePoly c d m)
    (twoStageStep1_mono c d B.profile) hs1 hs2
  have hs3 := h3.mono le_rfl le_rfl fun _ => gluePoly_mono hc₃c hd₃d le_rfl
  have hcomb := ComputesInControlTimeOn.bind_seqTime
    (t₁ := seqTime (fun m => 2 * gluePoly c d m) (twoStageStep1 c d B.profile))
    (gluePoly_mono_right c d) hs12 hs3
  refine (hcomb.mono (by dsimp only; omega) (by dsimp only; omega) fun _ => le_rfl).congr
    fun x => ?_
  simp only [pmf_norm, Function.comp_def]

/-- **Finite-control reduction lift for `spliceBitAdversary`:** fixed constants independent of
`A` and `n` lift any `WithinStageControl encBits n B A` to
`WithinStageControl encBool n (spliceBitControlProfile ... B) (spliceBitAdversary ...)`. -/
theorem exists_withinStageControl_spliceBitAdversary
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {E : Scheme}
    {maxLen attempts : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn encBitEncryptInput encBits
      (fun p => E.encrypt p.1 p.2.1 p.2.2))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hattempts : ComputableInPolyTime attempts encUnary encUnary) :
    ∃ kC sC cC dC kG sG cG dG : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
      ∀ (n : ℕ) (A : WordAdversary) (B : StageControlProfile),
        WithinStageControl encBits n B A →
        WithinStageControl encBool n (spliceBitControlProfile kC sC cC dC kG sG cG dG B)
          (spliceBitAdversary valid E maxLen attempts A) := by
  have hsampC : IsPPTOn (encProd encUnary encBits) (encSilentOption encUnary)
      (fun x => ProbComp.sampleUniformInterval (maxLen x.1) (attempts x.1)) :=
    isPPTOn_sampleUniformInterval (hmax.comp (by fun_prop)) (hattempts.comp (by fun_prop))
  have hpostC : ComputableInPolyTime
      (fun z : ((ℕ × List Bool) × Option ℕ) × ChoiceOut (List Bool) =>
        match z.1.2 with
        | some cut =>
          if valid z.1.1.1 z.1.1.2 z.2.msg₀ z.2.msg₁ && decide (cut < z.2.msg₀.length) then
            { msg₀ := z.2.msg₀.getD cut false, msg₁ := false,
              state := activeSpliceState z.1.1.2 cut (z.2.msg₀.drop (cut + 1)) z.2.state }
          else rejectSpliceChoice
        | none => rejectSpliceChoice)
      (encProd (encProd (encProd encUnary encBits) (encSilentOption encUnary))
        (encChoiceOut encBits))
      (encChoiceOut encBool) := by
    have _ := hvalid
    realize_ppt [activeSpliceState, rejectSpliceChoice, rejectSpliceState, encSpliceBitState]
  obtain ⟨kC, sC, cC, dC, hcC, hdC, hC⟩ :=
    exists_withinControlProfile_sampleKeepStage hsampC
      (by fun_prop : ComputableInPolyTime (fun z : (ℕ × List Bool) × Option ℕ => z.1) _ _)
      hpostC
  have hsampG : IsPPTOn encGuessInput (encList encBits)
      (fun x : ℕ × List Bool × List Bool =>
        let d := spliceStateDecoder.decode x.2.1
        E.spliceEncryptedBit x.1 d.pk d.before d.after x.2.2) := by
    have _ := hencrypt
    realize_ppt [spliceEncryptedBit, spliceStateDecoder]
  have hprepG : ComputableInPolyTime
      (fun z : (ℕ × List Bool × List Bool) × List (List Bool) =>
        (z.1.1, (spliceStateDecoder.decode z.1.2.1).stateA, encList encBits z.2))
      (encProd encGuessInput (encList encBits)) encGuessInput := by
    realize_ppt [spliceStateDecoder]
  have hpostG : ComputableInPolyTime
      (fun w : ((ℕ × List Bool × List Bool) × List (List Bool)) × Bool =>
        if (spliceStateDecoder.decode w.1.1.2.1).active then w.2 else false)
      (encProd (encProd encGuessInput (encList encBits)) encBool) encBool := by
    realize_ppt [spliceStateDecoder]
  obtain ⟨kG, sG, cG, dG, hcG, hdG, hG⟩ :=
    exists_withinControlProfile_sampleKeepStage hsampG hprepG hpostG
  refine ⟨kC, sC, cC, dC, kG, sG, cG, dG, hcC, hdC, hcG, hdG,
    fun n A B ⟨hchoose, hguess⟩ => ?_⟩
  refine ⟨(hC n B.choose _ hchoose).congr fun ⟨k, pk⟩ => ?_, ?_⟩
  · simp only [spliceBitAdversary, ProbComp.eval_bind, ProbComp.eval_pure]
    refine congrArg (PMF.bind _) (funext fun cut? => ?_)
    cases cut? with
    | none => simp
    | some cut =>
      refine congrArg (PMF.bind _) (funext fun a => ?_)
      dsimp only
      split_ifs <;> simp
  refine (hG n B.guess _ hguess).congr fun ⟨k, st, challenge⟩ => ?_
  dsimp only [spliceBitAdversary]
  by_cases hact : (spliceStateDecoder.decode st).active = true
  · simp [hact, ProbComp.eval_bind]
  · have hfalse : (spliceStateDecoder.decode st).active = false := Bool.eq_false_iff.mpr hact
    simp [hfalse, ProbComp.eval_bind, PMF.map, Function.comp_def, PMF.bind_const]

/-- Uniform strict-PPT admissibility for `spliceBitAdversary`. -/
theorem isPPT_spliceBitAdversary
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {E : Scheme}
    {maxLen attempts : ℕ → ℕ} {A : WordAdversary}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn encBitEncryptInput encBits
      (fun p => E.encrypt p.1 p.2.1 p.2.2))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hattempts : ComputableInPolyTime attempts encUnary encUnary)
    (hA : A.IsPPT) :
    (spliceBitAdversary valid E maxLen attempts A).IsPPT where
  choose := by
    have _ := hvalid
    have _ := hA.choose.on
    have _ := isPPTOn_sampleUniformInterval hmax hattempts
    realize_ppt [spliceBitAdversary, activeSpliceState, rejectSpliceChoice, rejectSpliceState,
      encSpliceBitState]
  guess := by
    have _ := hencrypt
    have _ := hA.guess
    realize_ppt [spliceBitAdversary, spliceEncryptedBit, spliceStateDecoder]

end SpliceReduction

section ConcreteHybridTransfers

private theorem eval_spliceBitAdversary_eq_interval_bind
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (E : Scheme) (maxLen attempts : ℕ → ℕ) (A : WordAdversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (spliceBitAdversary valid E maxLen attempts A) bit n) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (maxLen n) (attempts n))).bind
        fun cut? => cut?.elim (PMF.pure false) fun cut =>
          (ProbComp.eval (E.keyGen n)).bind fun keys =>
            (ProbComp.eval (A.choose n keys.1)).bind fun choice =>
              if valid n keys.1 choice.msg₀ choice.msg₁ && decide (cut < choice.msg₀.length) then
                ProbComp.eval (E.encryptBitsHybrid n keys.1 choice.msg₀
                    (cut + if bit then 1 else 0) >>= fun cts =>
                  A.guess n choice.state (encList encBits cts))
              else PMF.pure false := by
  simp only [Encryption.game, Encryption.gameOn, ↓reduceIte, spliceBitAdversary, ProbComp.eval_bind,
    PMF.bind_bind]
  pmf_swap
  rename_i cut?
  cases cut? with
  | none =>
    simp only [Option.elim_none, rejectSpliceChoice, spliceStateDecoder_decode_reject,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]
  | some cut =>
    simp only [Option.elim_some]
    refine congrArg (PMF.bind _) (funext fun keys => ?_)
    refine congrArg (PMF.bind _) (funext fun choice => ?_)
    by_cases hc : valid n keys.1 choice.msg₀ choice.msg₁ && decide (cut < choice.msg₀.length)
    · have hcut : cut < choice.msg₀.length := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.2
      simp only [hc, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
        spliceStateDecoder_decode_active, ProbComp.eval_bind]
      rw [← PMF.bind_bind]
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [← ProbComp.eval_bind, E.eval_spliceEncryptedBit_original n keys.1 choice.msg₀ cut hcut]
      · simp only [↓reduceIte]
        rw [← ProbComp.eval_bind, E.eval_spliceEncryptedBit_zero n keys.1 choice.msg₀ cut hcut]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, rejectSpliceChoice,
        spliceStateDecoder_decode_reject, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]

private theorem advantage_spliceBitAdversary_eq
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (E : Scheme) (maxLen attempts : ℕ → ℕ) (A : WordAdversary) (n : ℕ) :
    Encryption.advantage (Encryption.game E.keyGen E.encrypt
      (spliceBitAdversary valid E maxLen attempts A)) n =
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleUniformInterval (maxLen n) (attempts n))).bind
        fun cut? => cut?.elim (PMF.pure false) fun cut =>
          ProbComp.eval (encryptBitsHybridGameOn valid E A cut n))
      ((ProbComp.eval (ProbComp.sampleUniformInterval (maxLen n) (attempts n))).bind
        fun cut? => cut?.elim (PMF.pure false) fun cut =>
          ProbComp.eval (encryptBitsHybridGameOn valid E A (cut + 1) n)) := by
  unfold Encryption.advantage
  simpa only [one_mul] using Game.advantage_eq_mul_of_sub_eq (c := 1) (by
    rw [NNReal.coe_one, eval_spliceBitAdversary_eq_interval_bind,
      eval_spliceBitAdversary_eq_interval_bind]
    refine Game.succProbability_bind_gap _ _ _ _ _ 1 fun cut? _ => ?_
    cases cut? with
    | none => simp
    | some cut =>
      simp only [Option.elim_some, encryptBitsHybridGameOn, ProbComp.eval_bind]
      refine Game.succProbability_bind_gap _ _ _ _ _ 1 fun keys _ => ?_
      refine Game.succProbability_bind_gap _ _ _ _ _ 1 fun choice _ => ?_
      rw [one_mul]
      by_cases hv : valid n keys.1 choice.msg₀ choice.msg₁ = true
      · by_cases hlt : cut < choice.msg₀.length
        · simp [hv, hlt, ProbComp.eval_bind]
        · have hle : choice.msg₀.length ≤ cut := Nat.le_of_not_lt hlt
          have heq : E.encryptBitsHybrid n keys.1 choice.msg₀ cut =
              E.encryptBitsHybrid n keys.1 choice.msg₀ (cut + 1) := by
            simp only [encryptBitsHybrid, Nat.min_eq_right hle,
              Nat.min_eq_right (hle.trans (Nat.le_succ _)),
              List.drop_eq_nil_of_le hle, List.drop_eq_nil_of_le (hle.trans (Nat.le_succ _))]
          simp [hv, hlt, heq]
      · simp [hv])

/-- **Concrete non-dyadic real-vs-zero hybrid bound** for `encryptBitsZeroGameOn` via
`spliceBitAdversary`, avoiding `dyadicSize` rounding via `ProbComp.sampleUniformInterval`. -/
theorem advantage_encryptBitsZeroGameOn_le
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (E : Scheme) (maxLen attempts : ℕ → ℕ) (A : WordAdversary) (n : ℕ)
    (hlen : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length ≤ maxLen n) :
    Encryption.advantage (encryptBitsZeroGameOn valid E A) n ≤
      bitEncryptZeroError (maxLen n) (attempts n)
        (Encryption.advantage (Encryption.game E.keyGen E.encrypt
          (spliceBitAdversary valid E maxLen attempts A)) n) := by
  have hhyb := Game.advantage_hybrid_interval_le (maxLen n) (attempts n)
    (fun cut => ProbComp.eval (encryptBitsHybridGameOn valid E A cut n))
  rw [eval_encryptBitsHybridGameOn_zero,
    eval_encryptBitsHybridGameOn_of_le valid E A hlen le_rfl,
    ← advantage_spliceBitAdversary_eq valid E maxLen attempts A n] at hhyb
  exact hhyb

/-- **Finite-control concrete transfer for real-vs-zero bitwise encryption:** lifts single-bit
finite-control IND-CPA (`WithinStageControl encBool`) to `encryptBitsZeroGameOn` with loss
`bitEncryptZeroError (maxLen n) (attempts n) (ε₁ n (spliceBitControlProfile ... B))`. -/
theorem encryptBitsZero_controlWithin_of_indcpa
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {E : Scheme}
    {maxLen attempts : ℕ → ℕ} {ε₁ : ℕ → StageControlProfile → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (Encryption.game E.keyGen E.encrypt D false n))
      (fun D n => ProbComp.eval (Encryption.game E.keyGen E.encrypt D true n))
      (WithinStageControl encBool) ε₁)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn encBitEncryptInput encBits
      (fun p => E.encrypt p.1 p.2.1 p.2.2))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hattempts : ComputableInPolyTime attempts encUnary encUnary)
    (hlen : ∀ n, ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length ≤ maxLen n) :
    ∃ kC sC cC dC kG sG cG dG : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
      Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (encryptBitsZeroGameOn valid E A false n))
        (fun A n => ProbComp.eval (encryptBitsZeroGameOn valid E A true n))
        (WithinStageControl encBits)
        fun n B => bitEncryptZeroError (maxLen n) (attempts n)
          (ε₁ n (spliceBitControlProfile kC sC cC dC kG sG cG dG B)) := by
  obtain ⟨kC, sC, cC, dC, kG, sG, cG, dG, hcC, hdC, hcG, hdG, hlift⟩ :=
    exists_withinStageControl_spliceBitAdversary (E := E) hvalid hencrypt hmax hattempts
  refine ⟨kC, sC, cC, dC, kG, sG, cG, dG, hcC, hdC, hcG, hdG, fun n B A hA => ?_⟩
  refine (advantage_encryptBitsZeroGameOn_le valid E maxLen attempts A n (hlen n)).trans ?_
  unfold bitEncryptZeroError
  exact add_le_add (mul_le_mul_of_nonneg_left (hCPA n _ _ (hlift n A B hA)) (by positivity)) le_rfl

/-- Swap `msg₀` and `msg₁` in a `WordAdversary` while keeping its saved state and guesser. -/
@[expose] def swapWordMessages (A : WordAdversary) : WordAdversary where
  choose n pk := do
    let choice ← A.choose n pk
    pure { msg₀ := choice.msg₁, msg₁ := choice.msg₀, state := choice.state }
  guess := A.guess

/-- Finite-control `StageControlProfile` lifted across `swapWordMessages`. -/
@[expose] def swapWordControlProfile (k s c d : ℕ)
    (B : StageControlProfile) : StageControlProfile where
  choose := ⟨B.choose.tapes + k, B.choose.states + s, seqTime B.choose.profile (gluePoly c d)⟩
  guess := B.guess

/-- Finite-control lift for `swapWordMessages`. -/
theorem exists_withinStageControl_swapWordMessages :
    ∃ k s c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (A : WordAdversary) (B : StageControlProfile),
      WithinStageControl encBits n B A →
      WithinStageControl encBits n (swapWordControlProfile k s c d B) (swapWordMessages A) := by
  have hpost : ComputableInPolyTime
      (fun choice : ChoiceOut (List Bool) =>
        ({ msg₀ := choice.msg₁, msg₁ := choice.msg₀, state := choice.state } :
          ChoiceOut (List Bool)))
      (encChoiceOut encBits) (encChoiceOut encBits) := by
    realize_ppt
  obtain ⟨t, s, c, d, hc, hd, hpure⟩ := exists_pure_controlTime hpost
  refine ⟨t + 2, s + compOverheadStates, c, d, hc, hd, fun n A B ⟨hchoose, hguess⟩ => ?_⟩
  have hcomb := hchoose.bind_seqTime (gluePoly_mono_right c d) hpure
  refine ⟨(hcomb.mono (by dsimp only [swapWordControlProfile]; omega)
    (by dsimp only [swapWordControlProfile]; omega) fun _ => le_rfl).congr fun _ => ?_, hguess⟩
  simp [swapWordMessages]

private def swapValid (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (pk m₀ m₁ : List Bool) : Bool :=
  valid n pk m₁ m₀

private theorem advantage_bitwiseEncrypt_le_zero_pair
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (E : Scheme) (A : WordAdversary) (n : ℕ)
    (heqLen : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length = m₁.length) :
    Encryption.advantage (Encryption.gameOn valid E.keyGen (bitwiseEncrypt E.encrypt) A) n ≤
      Encryption.advantage (encryptBitsZeroGameOn valid E A) n +
        Encryption.advantage
          (encryptBitsZeroGameOn (swapValid valid) E (swapWordMessages A)) n := by
  have h0 : ProbComp.eval
      (Encryption.gameOn valid E.keyGen (bitwiseEncrypt E.encrypt) A false n) =
      ProbComp.eval (encryptBitsZeroGameOn valid E A false n) := by
    simp only [Encryption.gameOn, encryptBitsZeroGameOn, bitwiseEncrypt, encryptBits,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun keys => congrArg (PMF.bind _) (funext fun ch => ?_))
    split_ifs
    · simp
    · rfl
  have h1 : ProbComp.eval
      (Encryption.gameOn valid E.keyGen (bitwiseEncrypt E.encrypt) A true n) =
      ProbComp.eval
        (encryptBitsZeroGameOn (swapValid valid) E (swapWordMessages A) false n) := by
    simp only [Encryption.gameOn, encryptBitsZeroGameOn, swapValid, swapWordMessages,
      bitwiseEncrypt, encryptBits, ↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun keys => congrArg (PMF.bind _) (funext fun ch => ?_))
    split_ifs
    · simp
    · rfl
  have hmid : ProbComp.eval (encryptBitsZeroGameOn valid E A true n) =
      ProbComp.eval (encryptBitsZeroGameOn (swapValid valid) E (swapWordMessages A) true n) := by
    simp only [encryptBitsZeroGameOn, swapValid, swapWordMessages, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    refine congrArg (PMF.bind _) (funext fun choice => ?_)
    by_cases hv : valid n keys.1 choice.msg₀ choice.msg₁ = true
    · have hl := heqLen keys hkeys _ _ hv
      simp [hv, hl]
    · simp [hv]
  unfold Encryption.advantage
  rw [h0, h1]
  calc Game.advantage (ProbComp.eval (encryptBitsZeroGameOn valid E A false n))
          (ProbComp.eval (encryptBitsZeroGameOn (swapValid valid) E (swapWordMessages A) false n))
      ≤ Game.advantage (ProbComp.eval (encryptBitsZeroGameOn valid E A false n))
          (ProbComp.eval (encryptBitsZeroGameOn valid E A true n)) +
        Game.advantage (ProbComp.eval (encryptBitsZeroGameOn valid E A true n))
          (ProbComp.eval
            (encryptBitsZeroGameOn (swapValid valid) E (swapWordMessages A) false n)) :=
      Game.advantage_triangle _ _ _
    _ = Game.advantage (ProbComp.eval (encryptBitsZeroGameOn valid E A false n))
          (ProbComp.eval (encryptBitsZeroGameOn valid E A true n)) +
        Game.advantage
          (ProbComp.eval (encryptBitsZeroGameOn (swapValid valid) E (swapWordMessages A) false n))
          (ProbComp.eval
            (encryptBitsZeroGameOn (swapValid valid) E (swapWordMessages A) true n)) := by
      rw [hmid, Game.advantage_comm (ProbComp.eval
        (encryptBitsZeroGameOn (swapValid valid) E (swapWordMessages A) true n))]

private theorem withinStageControl_spliceBit_mono {n : ℕ} {D : Adversary} {B : StageControlProfile}
    {k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₁' s₁' c₁' d₁' k₂' s₂' c₂' d₂' : ℕ}
    (hk₁ : k₁ ≤ k₁') (hs₁ : s₁ ≤ s₁') (hc₁ : c₁ ≤ c₁') (hd₁ : d₁ ≤ d₁')
    (hk₂ : k₂ ≤ k₂') (hs₂ : s₂ ≤ s₂') (hc₂ : c₂ ≤ c₂') (hd₂ : d₂ ≤ d₂')
    (hD : WithinStageControl encBool n (spliceBitControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B) D) :
    WithinStageControl encBool n (spliceBitControlProfile k₁' s₁' c₁' d₁' k₂' s₂' c₂' d₂' B) D :=
  let hst {c d c' d' : ℕ} (hc : c ≤ c') (hd : d ≤ d') (t : ℕ → ℕ) (m : ℕ) :
      spliceBitStageSteps c d t m ≤ spliceBitStageSteps c' d' t m :=
    seqTime_le
      (fun r => seqTime_le (fun _ => Nat.mul_le_mul_left 2 (gluePoly_mono hc hd le_rfl))
        (fun _ => twoStageStep1_le hc hd (fun _ => le_rfl) _) (twoStageStep1_mono c' d' t) r)
      (fun _ => gluePoly_mono hc hd le_rfl) (gluePoly_mono_right c' d') m
  ⟨hD.1.mono (Nat.add_le_add_left hk₁ _) (Nat.add_le_add_left hs₁ _) (fun _ => hst hc₁ hd₁ _ _),
   hD.2.mono (Nat.add_le_add_left hk₂ _) (Nat.add_le_add_left hs₂ _) (fun _ => hst hc₂ hd₂ _ _)⟩

/-- **Finite-control concrete two-word IND-CPA transfer for `Encryption.bitwiseEncrypt E.encrypt`**
without `dyadicSize` rounding: lifts single-bit finite-control security into the sum of two
`bitEncryptZeroError (maxLen n) (attempts n)` bounds evaluated at `spliceBitControlProfile ... B`
and `spliceBitControlProfile ... (swapWordControlProfile ... B)` against bounded equal-length
challenges. -/
theorem indcpaControlWithin_bitwiseEncrypt
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {E : Scheme}
    {maxLen attempts : ℕ → ℕ} {ε₁ : ℕ → StageControlProfile → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (Encryption.game E.keyGen E.encrypt D false n))
      (fun D n => ProbComp.eval (Encryption.game E.keyGen E.encrypt D true n))
      (WithinStageControl encBool) ε₁)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn encBitEncryptInput encBits
      (fun p => E.encrypt p.1 p.2.1 p.2.2))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hattempts : ComputableInPolyTime attempts encUnary encUnary)
    (hlen : ∀ n, ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length = m₁.length ∧ m₀.length ≤ maxLen n) :
    ∃ (kC sC cC dC kG sG cG dG kS sS cS dS : ℕ),
      1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧ 1 ≤ cS ∧ 1 ≤ dS ∧
      Game.IndistinguishableWithin
        (fun A n =>
          ProbComp.eval (Encryption.gameOn valid E.keyGen (bitwiseEncrypt E.encrypt) A false n))
        (fun A n =>
          ProbComp.eval (Encryption.gameOn valid E.keyGen (bitwiseEncrypt E.encrypt) A true n))
        (WithinStageControl encBits)
        fun n B =>
          bitEncryptZeroError (maxLen n) (attempts n)
            (ε₁ n (spliceBitControlProfile kC sC cC dC kG sG cG dG B)) +
          bitEncryptZeroError (maxLen n) (attempts n)
            (ε₁ n (spliceBitControlProfile kC sC cC dC kG sG cG dG
              (swapWordControlProfile kS sS cS dS B))) := by
  have hvalidSwap : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => swapValid valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool := by
    have _ := hvalid; realize_ppt [swapValid]
  obtain ⟨kS, sS, cS, dS, hcS, hdS, hswap⟩ := exists_withinStageControl_swapWordMessages
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hlift₁⟩ :=
    exists_withinStageControl_spliceBitAdversary (valid := valid) (E := E) hvalid hencrypt
      hmax hattempts
  obtain ⟨k₃, s₃, c₃, d₃, k₄, s₄, c₄, d₄, hc₃, hd₃, hc₄, hd₄, hlift₂⟩ :=
    exists_withinStageControl_spliceBitAdversary (valid := swapValid valid) (E := E)
      hvalidSwap hencrypt hmax hattempts
  refine ⟨max k₁ k₃, max s₁ s₃, max c₁ c₃, max d₁ d₃,
    max k₂ k₄, max s₂ s₄, max c₂ c₄, max d₂ d₄, kS, sS, cS, dS,
    le_trans hc₁ (le_max_left _ _), le_trans hd₁ (le_max_left _ _),
    le_trans hc₂ (le_max_left _ _), le_trans hd₂ (le_max_left _ _), hcS, hdS,
    fun n B A hA => ?_⟩
  have h0 := advantage_encryptBitsZeroGameOn_le valid E maxLen attempts A n
    (fun keys hkeys m₀ m₁ hv => (hlen n keys hkeys m₀ m₁ hv).2)
  have h1 := advantage_encryptBitsZeroGameOn_le (swapValid valid) E maxLen attempts
    (swapWordMessages A) n (fun keys hkeys m₀ m₁ hv =>
      (hlen n keys hkeys m₁ m₀ hv).1 ▸ (hlen n keys hkeys m₁ m₀ hv).2)
  have hA1 := withinStageControl_spliceBit_mono (le_max_left k₁ k₃) (le_max_left s₁ s₃)
    (le_max_left c₁ c₃) (le_max_left d₁ d₃) (le_max_left k₂ k₄) (le_max_left s₂ s₄)
    (le_max_left c₂ c₄) (le_max_left d₂ d₄) (hlift₁ n A B hA)
  have hA2 := withinStageControl_spliceBit_mono (le_max_right k₁ k₃) (le_max_right s₁ s₃)
    (le_max_right c₁ c₃) (le_max_right d₁ d₃) (le_max_right k₂ k₄) (le_max_right s₂ s₄)
    (le_max_right c₂ c₄) (le_max_right d₂ d₄)
    (hlift₂ n (swapWordMessages A) (swapWordControlProfile kS sS cS dS B) (hswap n A B hA))
  refine (advantage_bitwiseEncrypt_le_zero_pair valid E A n
    (fun keys hkeys m₀ m₁ hv => (hlen n keys hkeys m₀ m₁ hv).1)).trans (add_le_add ?_ ?_)
  · refine h0.trans ?_
    unfold bitEncryptZeroError
    exact add_le_add (mul_le_mul_of_nonneg_left (hCPA n _ _ hA1) (by positivity)) le_rfl
  · refine h1.trans ?_
    unfold bitEncryptZeroError
    exact add_le_add (mul_le_mul_of_nonneg_left (hCPA n _ _ hA2) (by positivity)) le_rfl

/-- Recover bounded-word `Encryption.INDCPAOn valid E.keyGen (bitwiseEncrypt E.encrypt)` directly
from finite-control single-bit IND-CPA (`WithinStageControl encBool`), using bounded rejection
sampling `attempts n := n` without `dyadicSize` rounding. -/
theorem indcpaOn_bitwiseEncrypt_of_controlWithin
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {E : Scheme}
    {maxLen : ℕ → ℕ} {ε₁ : ℕ → StageControlProfile → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (Encryption.game E.keyGen E.encrypt D false n))
      (fun D n => ProbComp.eval (Encryption.game E.keyGen E.encrypt D true n))
      (WithinStageControl encBool) ε₁)
    (hneg : ∀ b : StageControlProfile,
      PolynomiallyBounded b.choose.profile → PolynomiallyBounded b.guess.profile →
        Negligible fun n => ε₁ n b)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn encBitEncryptInput encBits
      (fun p => E.encrypt p.1 p.2.1 p.2.2))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hlen : ∀ n, ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length = m₁.length ∧ m₀.length ≤ maxLen n) :
    INDCPAOn valid encBits E.keyGen (bitwiseEncrypt E.encrypt) := by
  obtain ⟨kC, sC, cC, dC, kG, sG, cG, dG, kS, sS, cS, dS, _, _, _, _, _, _, hconc⟩ :=
    indcpaControlWithin_bitwiseEncrypt (attempts := fun n => n) hCPA hvalid hencrypt hmax
      (ComputableInPolyTime.id' (encIn := encUnary)) hlen
  intro A hA
  obtain ⟨B, hBc, hBg, hwB⟩ := hA.exists_withinStageControl
  let B₁ := spliceBitControlProfile kC sC cC dC kG sG cG dG B
  let B₂ := spliceBitControlProfile kC sC cC dC kG sG cG dG
    (swapWordControlProfile kS sS cS dS B)
  have hneg₁ := hneg B₁ (polynomiallyBounded_spliceBitStageSteps hBc)
    (polynomiallyBounded_spliceBitStageSteps hBg)
  have hneg₂ := hneg B₂ (polynomiallyBounded_spliceBitStageSteps
    (polynomiallyBounded_seqTime hBc (polynomiallyBounded_gluePoly cS dS)))
    (polynomiallyBounded_spliceBitStageSteps hBg)
  have hmaxPoly : PolynomiallyBounded maxLen := hmax.polynomiallyBounded
  have hpow : Negligible fun n : ℕ => ((2 : ℝ≥0) ^ n)⁻¹ := by
    negligible
  negligible [bitEncryptZeroError] using fun n => hconc n B A (hwB n)

/-- Recover full equal-length `Encryption.WordINDCPA E.keyGen (bitwiseEncrypt E.encrypt)` from
finite-control single-bit IND-CPA (`WithinStageControl encBool`) when `E.keyGen` produces public
keys of polynomially bounded length. -/
theorem wordINDCPA_bitwiseEncrypt_of_controlWithin
    {E : Scheme} {pkBound : ℕ → ℕ} {ε₁ : ℕ → StageControlProfile → ℝ≥0}
    (hpkBound : PolynomiallyBounded pkBound)
    (hpkLen : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.1.length ≤ pkBound n)
    (hCPA : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (Encryption.game E.keyGen E.encrypt D false n))
      (fun D n => ProbComp.eval (Encryption.game E.keyGen E.encrypt D true n))
      (WithinStageControl encBool) ε₁)
    (hneg : ∀ b : StageControlProfile,
      PolynomiallyBounded b.choose.profile → PolynomiallyBounded b.guess.profile →
        Negligible fun n => ε₁ n b)
    (hencrypt : IsPPTOn encBitEncryptInput encBits
      (fun p => E.encrypt p.1 p.2.1 p.2.2)) :
    WordINDCPA E.keyGen (bitwiseEncrypt E.encrypt) := by
  refine wordINDCPA_of_indcpaOn_validBoundedWords hpkBound hpkLen fun maxLen hmax => ?_
  exact indcpaOn_bitwiseEncrypt_of_controlWithin hCPA hneg
    (computableInPolyTime_validBoundedWords hmax) hencrypt hmax
    fun _ _ _ _ _ hv => by
      simpa only [validBoundedWords, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using hv

end ConcreteHybridTransfers

section FixedWidthSizeAndTime

/-- Under `E.FixedWidth secretWidth ciphertextWidth`, every supported ciphertext list emitted by
`E.spliceEncryptedBit` has exact length `before + 1 + after.length` and every component ciphertext
has exact width `ciphertextWidth n`. -/
theorem length_and_mem_spliceEncryptedBit_of_fixedWidth {E : Scheme}
    {secretWidth ciphertextWidth : ℕ → ℕ}
    (hw : E.FixedWidth secretWidth ciphertextWidth) {n before : ℕ}
    {keys : List Bool × List Bool} {after challenge : List Bool} {cts : List (List Bool)}
    (hkeys : keys ∈ (ProbComp.eval (E.keyGen n)).support)
    (hchal : challenge.length = ciphertextWidth n)
    (hcts : cts ∈ (ProbComp.eval (E.spliceEncryptedBit n keys.1 before after challenge)).support) :
    cts.length = before + 1 + after.length ∧ ∀ ct ∈ cts, ct.length = ciphertextWidth n := by
  rcases length_and_mem_of_mem_support_spliceEncryptedBit
      (fun bit ct hct => (hw.encrypt_length n keys hkeys bit ct hct).le) hchal.le hcts with
    ⟨hlen, _⟩
  refine ⟨hlen, ?_⟩
  simp only [spliceEncryptedBit] at hcts
  supp_cases hcts with ⟨front, hfront, back, hback, rfl⟩
  rw [mem_support_encryptBits_iff] at hfront hback
  intro ct hct
  rcases List.mem_append.mp hct with h | h
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
    have hf := List.forall₂_iff_get.mp hfront
    exact hw.encrypt_length n keys hkeys _ _ (hf.2 i.val (i.isLt.trans_eq hf.1.symm) i.isLt)
  · rcases List.mem_cons.mp h with rfl | hback_mem
    · exact hchal
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hback_mem
      have hb := List.forall₂_iff_get.mp hback
      exact hw.encrypt_length n keys hkeys _ _ (hb.2 i.val (i.isLt.trans_eq hb.1.symm) i.isLt)

/-- **Fixed-width saved-tape time and workspace bound:** specializes
`exists_encryptBitsCoins_time_bound` (`BitEncryption.Time`) to any `E.FixedWidth` scheme with
supported public keys `pk a`, automatically discharging component ciphertext widths via
`ciphertextWidth (n a)`. -/
theorem exists_encryptBitsCoins_fixedWidth_time_bound
    {α : Type} {input : α ↪ List Bool} {n encCoins : α → ℕ} {pk bits tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hcoins : ComputableInPolyTime encCoins input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hbits : ComputableInPolyTime bits input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧
      ∀ (E : Scheme) (secretWidth ciphertextWidth : ℕ → ℕ),
      E.FixedWidth secretWidth ciphertextWidth →
      (∀ a, ∃ sk, (pk a, sk) ∈ (ProbComp.eval (E.keyGen (n a))).support) →
      ∀ (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (T S : (ℕ × List Bool × Bool) × List Bool → ℕ),
      ComputableInO (fun p => evaluate p.1 p.2)
        (encProd encBitEncryptInput encBits) encBits T S →
      (∀ a, ∀ bit ∈ bits a, ProbComp.eval (E.encrypt (n a) (pk a) bit) =
        (BitString.uniformList (encCoins a)).map (evaluate (n a, pk a, bit))) →
      ∀ R Q : α → ℕ,
      (∀ a, ∀ row ∈ (bits a).zip (BitString.listRows (bits a).length (encCoins a) (tape a)),
        T ((n a, pk a, row.1), row.2) ≤ R a) →
      (∀ a, ∀ row ∈ (bits a).zip (BitString.listRows (bits a).length (encCoins a) (tape a)),
        S ((n a, pk a, row.1), row.2) ≤ Q a) →
      ComputableInO (fun a => encryptBitsCoins evaluate (n a) (encCoins a)
        (pk a) (bits a) (tape a)) input (encList encBits)
        (fun a => P (input a).length + ((bits a).length + 1) *
          (R a + (bits a).length * (ciphertextWidth (n a) + 1)))
        (fun a => P (input a).length + Q a + (bits a).length * (ciphertextWidth (n a) + 1)) := by
  obtain ⟨P, hP, hbase⟩ := exists_encryptBitsCoins_time_bound hn hcoins hpk hbits htape
  refine ⟨P, hP, fun E secretWidth ciphertextWidth hw hpkSupp evaluate T S heval hlaw R Q hT
      hS => ?_⟩
  refine hbase E evaluate T S heval hlaw R Q (fun a => ciphertextWidth (n a)) hT hS
    fun a _ _ ct hct => ?_
  obtain ⟨sk, hsk⟩ := hpkSupp a
  exact (hw.encrypt_length (n a) (pk a, sk) hsk _ ct hct).le

end FixedWidthSizeAndTime

section Refutations

/-- Two-stage word adversary submitting `([], [false])` and checking `(frames ct).length == 0`,
refuting unrestricted (`WordAdversary`) indistinguishability for `bitwiseEncrypt E.encrypt` on
*every* `Scheme` regardless of encryption hiding. -/
@[expose] def lengthDiffWordAdversary : WordAdversary where
  choose _ _ := pure { msg₀ := [], msg₁ := [false], state := [] }
  guess _ _ ct := pure ((frames ct).length == 0)

/-- Uniform strict-PPT admissibility of `lengthDiffWordAdversary`. -/
theorem isPPT_lengthDiffWordAdversary : lengthDiffWordAdversary.IsPPT where
  choose := by realize_ppt [lengthDiffWordAdversary]
  guess := by
    have _ := computableInPolyTime_frames
    realize_ppt [lengthDiffWordAdversary, encGuessInput]

/-- Exact advantage `1` of `lengthDiffWordAdversary` against unrestricted
`Encryption.game E.keyGen (bitwiseEncrypt E.encrypt)` for *every* `Scheme` `E`. -/
theorem advantage_game_bitwiseEncrypt_lengthDiff_eq_one (E : Scheme) (n : ℕ) :
    Encryption.advantage (Encryption.game E.keyGen (bitwiseEncrypt E.encrypt)
      lengthDiffWordAdversary) n = 1 := by
  have h0 : ProbComp.eval (Encryption.game E.keyGen (bitwiseEncrypt E.encrypt)
      lengthDiffWordAdversary false n) = PMF.pure true := by
    simp [Encryption.game, Encryption.gameOn, lengthDiffWordAdversary, bitwiseEncrypt,
      ProbComp.eval_map, frames_encList, PMF.map, Function.comp_def, PMF.bind_const]
  have h1 : ProbComp.eval (Encryption.game E.keyGen (bitwiseEncrypt E.encrypt)
      lengthDiffWordAdversary true n) = PMF.pure false := by
    simp [Encryption.game, Encryption.gameOn, lengthDiffWordAdversary, bitwiseEncrypt,
      ProbComp.eval_map, frames_encList, PMF.map, Function.comp_def, PMF.bind_const]
  unfold Encryption.advantage
  rw [h0, h1, Game.advantage_pure_of_ne (by decide)]

/-- Equal-length admissibility is necessary: unrestricted `INDCPAOf encBits` fails for
`bitwiseEncrypt E.encrypt` on every `Scheme`. -/
theorem not_wordINDCPA_unrestricted_of_bitwiseEncrypt (E : Scheme) :
    ¬ INDCPAOf encBits E.keyGen (bitwiseEncrypt E.encrypt) := by
  intro h
  have hneg := h lengthDiffWordAdversary isPPT_lengthDiffWordAdversary
  simp_rw [advantage_game_bitwiseEncrypt_lengthDiff_eq_one E] at hneg
  exact not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0) hneg

/-- Correct, fixed-width (`0`, `1`) scheme encrypting every bit `b` deterministically as `[b]`. -/
@[expose] noncomputable def clearBitScheme : Scheme where
  keyGen _ := pure ([], [])
  encrypt _ _ b := pure [b]
  decrypt _ _ c := c.headD false
  evaluate _ _ C inputs := pure
    [C.2.eval Boolean.interpretation (BitString.ofList C.1 (inputs.map (·.headD false))) 0]
  permitted _ _ := True

/-- `clearBitScheme` satisfies `Scheme.Correct`. -/
theorem clearBitScheme_correct : clearBitScheme.Correct where
  decrypt_encrypt n keys _ b c hc := by
    have : c = [b] := by simpa [clearBitScheme] using hc
    subst this; rfl
  decrypt_evaluate n keys _ C _ bits inputs hlen hfresh c hc := by
    have : c = [C.2.eval Boolean.interpretation
        (BitString.ofList C.1 (inputs.map (·.headD false))) 0] := by
      simpa [clearBitScheme] using hc
    subst this
    have hmap : inputs.map (·.headD false) = bits := by
      clear hlen hc
      induction hfresh with
      | nil => rfl
      | @cons b' c' _ _ hhead _ ih =>
        have hcb : c' = [b'] := by simpa [clearBitScheme] using hhead
        subst hcb
        simp only [List.map_cons, List.headD_cons]
        exact congrArg (b' :: ·) ih
    simp only [clearBitScheme, hmap, List.headD_cons]

/-- `clearBitScheme` satisfies `Scheme.FixedWidth (fun _ => 0) (fun _ => 1)`. -/
theorem clearBitScheme_fixedWidth : clearBitScheme.FixedWidth (fun _ => 0) (fun _ => 1) where
  secret_length n keys hk := by
    have : keys = ([], []) := by simpa [clearBitScheme] using hk
    subst this; rfl
  encrypt_length n keys _ b c hc := by
    have : c = [b] := by simpa [clearBitScheme] using hc
    subst this; rfl
  evaluate_length n keys _ C _ bits inputs _ _ c hc := by
    have : c = [C.2.eval Boolean.interpretation
        (BitString.ofList C.1 (inputs.map (·.headD false))) 0] := by
      simpa [clearBitScheme] using hc
    subst this; rfl

/-- Constant-time word adversary distinguishing `[true]` from `[false]` in `clearBitScheme`. -/
@[expose] def clearBitZeroAdversary : WordAdversary where
  choose _ _ := pure { msg₀ := [true], msg₁ := [false], state := [] }
  guess _ _ ct := pure ((frames ct).headD [] == [true])

/-- Uniform strict-PPT admissibility of `clearBitZeroAdversary`. -/
theorem isPPT_clearBitZeroAdversary : clearBitZeroAdversary.IsPPT where
  choose := by realize_ppt [clearBitZeroAdversary]
  guess := by
    have _ := computableInPolyTime_frames
    realize_ppt [clearBitZeroAdversary, encGuessInput]

/-- Exact advantage `1` of `clearBitZeroAdversary` against `clearBitScheme` in
`encryptBitsZeroGameOn`. -/
theorem advantage_encryptBitsZeroGameOn_clearBit_eq_one
    (valid : ℕ → List Bool → List Bool → List Bool → Bool) (n : ℕ)
    (hv : valid n [] [true] [false] = true) :
    Encryption.advantage (encryptBitsZeroGameOn valid clearBitScheme clearBitZeroAdversary) n =
      1 := by
  have h0 : ProbComp.eval (encryptBitsZeroGameOn valid clearBitScheme clearBitZeroAdversary
      false n) = PMF.pure true := by
    simp [encryptBitsZeroGameOn, clearBitScheme, clearBitZeroAdversary, hv, encryptBits,
      frames_encList]
  have h1 : ProbComp.eval (encryptBitsZeroGameOn valid clearBitScheme clearBitZeroAdversary
      true n) = PMF.pure false := by
    simp [encryptBitsZeroGameOn, clearBitScheme, clearBitZeroAdversary, encryptBits,
      frames_encList]
  unfold Encryption.advantage
  rw [h0, h1, Game.advantage_pure_of_ne (by decide)]

/-- Refutes concrete `Game.IndistinguishableWithin` below `1` for `encryptBitsZeroGameOn` on
`clearBitScheme`. -/
theorem not_encryptBitsZero_controlWithin_clearBit
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {ε : ℕ → StageControlProfile → ℝ≥0} {n : ℕ} {B : StageControlProfile}
    (hv : valid n [] [true] [false] = true)
    (hw : WithinStageControl encBits n B clearBitZeroAdversary) (hε : ε n B < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (encryptBitsZeroGameOn valid clearBitScheme A false k))
      (fun A k => ProbComp.eval (encryptBitsZeroGameOn valid clearBitScheme A true k))
      (WithinStageControl encBits) ε :=
  Game.IndistinguishableWithin.not_of_lt n B clearBitZeroAdversary hw
    (by simpa only [← advantage_encryptBitsZeroGameOn_clearBit_eq_one valid n hv] using hε)

/-- Refutes equal-length `WordINDCPA` for `bitwiseEncrypt clearBitScheme.encrypt`. -/
theorem not_wordINDCPA_clearBit :
    ¬ WordINDCPA clearBitScheme.keyGen (bitwiseEncrypt clearBitScheme.encrypt) := by
  intro h
  have hneg := h clearBitZeroAdversary isPPT_clearBitZeroAdversary
  have hadv (n : ℕ) : Encryption.advantage (Encryption.gameOn
      (fun _ _ m₀ m₁ => m₀.length == m₁.length)
      clearBitScheme.keyGen (bitwiseEncrypt clearBitScheme.encrypt) clearBitZeroAdversary) n =
      1 := by
    have h0 : ProbComp.eval (Encryption.gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        clearBitScheme.keyGen (bitwiseEncrypt clearBitScheme.encrypt)
        clearBitZeroAdversary false n) = PMF.pure true := by
      simp [Encryption.gameOn, clearBitScheme, clearBitZeroAdversary, bitwiseEncrypt,
        frames_encList]
    have h1 : ProbComp.eval (Encryption.gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        clearBitScheme.keyGen (bitwiseEncrypt clearBitScheme.encrypt)
        clearBitZeroAdversary true n) = PMF.pure false := by
      simp [Encryption.gameOn, clearBitScheme, clearBitZeroAdversary, bitwiseEncrypt,
        frames_encList]
    unfold Encryption.advantage
    rw [h0, h1, Game.advantage_pure_of_ne (by decide)]
  simp_rw [hadv] at hneg
  exact not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0) hneg

/-- Probabilistic bit-leakage fixture: flips a fair coin and outputs `[b]` on `true` or `[false]`
on `false`, illustrating multi-bit leakage amplification across `E.encryptBits`. -/
@[expose] noncomputable def halfLeakBitScheme : Scheme where
  keyGen _ := pure ([], [])
  encrypt _ _ b := do
    let r ← ProbComp.uniform Bool
    pure [if r then b else false]
  decrypt _ _ c := c.headD false
  evaluate _ _ _ _ := pure []
  permitted _ _ := False

/-- Word adversary submitting `(replicate (k n) true, replicate (k n) false)` and checking whether
any decrypted ciphertext bit is `true`. -/
@[expose] def halfLeakAllOnesAdversary (k : ℕ → ℕ) : WordAdversary where
  choose n _ := pure
    { msg₀ := List.replicate (k n) true, msg₁ := List.replicate (k n) false, state := [] }
  guess _ _ ct := pure ((frames ct).any (·.headD false))

private theorem prob_any_headD_replicate_true (m : ℕ) :
    Game.succProbability (ProbComp.eval (do
      let cts ← halfLeakBitScheme.encryptBits 0 [] (List.replicate m true)
      pure (cts.any (·.headD false)))) = 1 - ((2 : ℝ≥0)⁻¹) ^ m := by
  induction m with
  | zero => simp [halfLeakBitScheme, Scheme.encryptBits, Game.succProbability]
  | succ m ih =>
    have hstep : ProbComp.eval (do
        let cts ← halfLeakBitScheme.encryptBits 0 [] (List.replicate (m + 1) true)
        pure (cts.any (·.headD false))) =
        (PMF.uniformOfFintype Bool).bind fun r =>
          if r then PMF.pure true else ProbComp.eval (do
            let cts ← halfLeakBitScheme.encryptBits 0 [] (List.replicate m true)
            pure (cts.any (·.headD false))) := by
      simp only [halfLeakBitScheme, Scheme.encryptBits, List.replicate_succ, List.mapM_cons,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, bind_assoc, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      cases r <;> simp [PMF.bind_const]
    have hsucc : (Game.succProbability ((PMF.uniformOfFintype Bool).bind fun r =>
        if r then PMF.pure true else ProbComp.eval (do
          let cts ← halfLeakBitScheme.encryptBits 0 [] (List.replicate m true)
          pure (cts.any (·.headD false)))) : ℝ) =
        (2 : ℝ)⁻¹ * 1 + (2 : ℝ)⁻¹ *
          ((1 - ((2 : ℝ≥0)⁻¹) ^ m : ℝ≥0) : ℝ) := by
      simp only [Game.coe_succProbability, PMF.bind_apply, tsum_bool, PMF.uniformOfFintype_apply,
        Fintype.card_bool, Nat.cast_ofNat, Bool.false_eq_true, ↓reduceIte, PMF.pure_apply]
      ennreal_to_real
      rw [add_comm, ← Game.coe_succProbability, ih]
    apply NNReal.eq
    rw [hstep, hsucc,
      NNReal.coe_sub (pow_le_one₀ (by positivity) (by norm_num) : ((2 : ℝ≥0)⁻¹) ^ m ≤ 1),
      NNReal.coe_sub (pow_le_one₀ (by positivity) (by norm_num) : ((2 : ℝ≥0)⁻¹) ^ (m + 1) ≤ 1)]
    simp only [NNReal.coe_one, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
    ring

/-- Exact multi-bit leakage amplification for `halfLeakBitScheme` on `k n`-bit words:
advantage equals `1 - (2⁻¹) ^ (k n)`. -/
theorem advantage_encryptBitsZero_halfLeak_eq (k : ℕ → ℕ) (n : ℕ) :
    Encryption.advantage (encryptBitsZeroGameOn (fun _ _ _ _ => true)
      halfLeakBitScheme (halfLeakAllOnesAdversary k)) n = 1 - ((2 : ℝ≥0)⁻¹) ^ (k n) := by
  have h0 : ProbComp.eval (encryptBitsZeroGameOn (fun _ _ _ _ => true)
      halfLeakBitScheme (halfLeakAllOnesAdversary k) false n) =
      ProbComp.eval (do
        let cts ← halfLeakBitScheme.encryptBits 0 [] (List.replicate (k n) true)
        pure (cts.any (·.headD false))) := by
    simp [encryptBitsZeroGameOn, halfLeakBitScheme, halfLeakAllOnesAdversary, frames_encList,
      Scheme.encryptBits]
  have h1 : ProbComp.eval (encryptBitsZeroGameOn (fun _ _ _ _ => true)
      halfLeakBitScheme (halfLeakAllOnesAdversary k) true n) = PMF.pure false := by
    have hzero (m : ℕ) : ProbComp.eval (do
        let cts ← halfLeakBitScheme.encryptBits 0 [] (List.replicate m false)
        pure (cts.any (·.headD false))) = PMF.pure false := by
      induction m with
      | zero => simp [halfLeakBitScheme, Scheme.encryptBits]
      | succ m ihm =>
        simp only [halfLeakBitScheme, Scheme.encryptBits, List.replicate_succ, List.mapM_cons,
          ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, bind_assoc,
          PMF.pure_bind] at ihm ⊢
        simpa [PMF.bind_const] using ihm
    simpa [encryptBitsZeroGameOn, halfLeakBitScheme, halfLeakAllOnesAdversary, frames_encList,
      Scheme.encryptBits] using hzero (k n)
  unfold Encryption.advantage
  rw [h0, h1, Game.advantage_pure_false, prob_any_headD_replicate_true]

/-- Uniform strict-PPT admissibility of `halfLeakAllOnesAdversary k` for polynomial-time `k`. -/
theorem isPPT_halfLeakAllOnesAdversary {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) :
    (halfLeakAllOnesAdversary k).IsPPT where
  choose := by
    have _ := hk
    realize_ppt [halfLeakAllOnesAdversary]
  guess := by
    have _ := computableInPolyTime_frames
    realize_ppt [halfLeakAllOnesAdversary, encGuessInput]

/-- Multi-bit leakage refutes `WordINDCPA` for `bitwiseEncrypt halfLeakBitScheme.encrypt`
(using constant length `k := 1`, where advantage is `1 / 2`). -/
theorem not_wordINDCPA_halfLeak :
    ¬ WordINDCPA halfLeakBitScheme.keyGen (bitwiseEncrypt halfLeakBitScheme.encrypt) := by
  intro h
  have hneg := h (halfLeakAllOnesAdversary (fun _ => 1))
    (isPPT_halfLeakAllOnesAdversary (ComputableInPolyTime.const 1))
  have hadv (n : ℕ) : Encryption.advantage (Encryption.gameOn
      (fun _ _ m₀ m₁ => m₀.length == m₁.length)
      halfLeakBitScheme.keyGen (bitwiseEncrypt halfLeakBitScheme.encrypt)
      (halfLeakAllOnesAdversary (fun _ => 1))) n = 1 / 2 := by
    have h0 : ProbComp.eval (Encryption.gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        halfLeakBitScheme.keyGen (bitwiseEncrypt halfLeakBitScheme.encrypt)
        (halfLeakAllOnesAdversary (fun _ => 1)) false n) =
        ProbComp.eval (encryptBitsZeroGameOn (fun _ _ _ _ => true)
          halfLeakBitScheme (halfLeakAllOnesAdversary (fun _ => 1)) false n) := by
      simp only [Encryption.gameOn, encryptBitsZeroGameOn, halfLeakAllOnesAdversary,
        bitwiseEncrypt, Scheme.encryptBits, List.replicate_one, List.length_singleton,
        beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_bind,
        PMF.bind_map, Function.comp_def, frames_encList]
    have h1 : ProbComp.eval (Encryption.gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        halfLeakBitScheme.keyGen (bitwiseEncrypt halfLeakBitScheme.encrypt)
        (halfLeakAllOnesAdversary (fun _ => 1)) true n) =
        ProbComp.eval (encryptBitsZeroGameOn (fun _ _ _ _ => true)
          halfLeakBitScheme (halfLeakAllOnesAdversary (fun _ => 1)) true n) := by
      simp only [Encryption.gameOn, encryptBitsZeroGameOn, halfLeakAllOnesAdversary,
        bitwiseEncrypt, Scheme.encryptBits, List.replicate_one, List.length_singleton,
        beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
        PMF.pure_bind, PMF.bind_map, Function.comp_def, frames_encList]
    unfold Encryption.advantage
    rw [h0, h1]
    have heq := advantage_encryptBitsZero_halfLeak_eq (fun _ => 1) n
    unfold Encryption.advantage at heq
    rw [heq]
    exact NNReal.eq (by norm_num)
  simp_rw [hadv] at hneg
  exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) hneg

end Refutations

end Cslib.Crypto.Homomorphic.Scheme
