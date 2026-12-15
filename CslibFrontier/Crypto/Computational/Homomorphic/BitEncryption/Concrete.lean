/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Bitwise.Concrete
public import CslibFrontier.Crypto.Computational.Homomorphic.BitEncryption
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Crypto.Computational.Homomorphic.BitEncryption.PolyTime
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Real-vs-Zero Bit-Encryption Bounds and Separation for Homomorphic Schemes

Original library infrastructure equipping `Cslib.Crypto.Homomorphic.Scheme.encryptBits` and
`Cslib.Crypto.Homomorphic.Scheme.spliceEncryptedBit`
(`CslibFrontier/Crypto/Computational/Homomorphic/BitEncryption.lean`) with finite-control
real-vs-zero concrete security transfers and a closed `Correct ∧ FixedWidth` separation (`#4088`).

General equal-length two-word `Encryption.bitwiseEncrypt` transfers (both exact `dyadicSize` and
direct `m₀ → m₁` bounded-rejection hybrids), asymptotic `INDCPAOn`/`WordINDCPA` recovery, and the
equal-length necessity refutation over arbitrary `(keyGen, encrypt)` live in
`CslibFrontier/Crypto/Computational/Encryption/Bitwise/Concrete.lean`. This module provides the
homomorphic `Scheme`-level real-vs-zero specialization (`m₀` vs `0^|m₀|` via `E.encryptBits`,
`E.encryptBitsHybrid`, and `E.spliceEncryptedBit`), where `valid` need only cap
`m₀.length ≤ maxLen n` without enforcing `m₀.length = m₁.length`:

1. **Concrete real-vs-zero hybrid bound (`encryptBitsZeroGameOn`, `bitEncryptZeroError`,
   `spliceBitAdversary`, `advantage_encryptBitsZeroGameOn_le`):**
   Uses `E.spliceEncryptedBit` with `ProbComp.sampleUniformInterval (maxLen n) (attempts n)` to
   bound `encryptBitsZeroGameOn` by `bitEncryptZeroError (maxLen n) (attempts n) adv =
   maxLen n * adv + (2 ^ attempts n)⁻¹`, beating `dyadicSize (maxLen n) * adv` whenever
   `(2 ^ attempts n)⁻¹ < (dyadicSize (maxLen n) - maxLen n) * adv`.
2. **Finite-control and uniform strict-PPT lifts (`exists_withinStageControl_spliceBitAdversary`,
   `isPPT_spliceBitAdversary`, `encryptBitsZero_controlWithin_of_indcpa`):**
   Composes directly via `Encryption.exists_withinControlProfile_sampleKeepPrepPost`
   (`ControlTime.samplePrepareControlProfile ∘ keepPrepPostControlProfile`) to obtain fixed
   `adversary`-, `n`-, and `ε₁`-independent `Encryption.BitwiseStageOverhead` constants.
3. **Closed real-vs-zero separation (`clearBitScheme`, `clearBitZeroAdversary`,
   `not_encryptBitsZero_controlWithin_clearBit`):**
   Exhibits a `Correct ∧ FixedWidth (fun _ => 0) (fun _ => 1)` deterministic scheme achieving
   advantage `1` in `encryptBitsZeroGameOn` and refuting every concrete finite-control bound
   dropping below `1` at some `n` on polynomially bounded stage profiles (with the adversary's
   `StageControlProfile` discharged internally via `AdversaryOf.IsPPT.exists_withinStageControl`).

## Main definitions

* `Cslib.Crypto.Homomorphic.Scheme.encryptBitsZeroGameOn`: real-vs-zero bit-vector encryption
  experiment for `E.encryptBits`.
* `Cslib.Crypto.Homomorphic.Scheme.bitEncryptZeroError`: concrete non-dyadic hybrid error budget
  `L * ε₁ + (2 ^ t)⁻¹`.
* `Cslib.Crypto.Homomorphic.Scheme.spliceBitAdversary`: single-bit splice reduction attacking
  `encryptBitsZeroGameOn` via `E.spliceEncryptedBit` and `ProbComp.sampleUniformInterval`.
* `Cslib.Crypto.Homomorphic.Scheme.clearBitScheme`,
  `Cslib.Crypto.Homomorphic.Scheme.clearBitZeroAdversary`: deterministic `Correct ∧ FixedWidth`
  scheme and polynomial-time word adversary witnessing exact advantage `1`.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.exists_withinStageControl_spliceBitAdversary`,
  `Cslib.Crypto.Homomorphic.Scheme.isPPT_spliceBitAdversary`: finite-control and uniform strict-PPT
  certificates for `spliceBitAdversary`.
* `Cslib.Crypto.Homomorphic.Scheme.advantage_encryptBitsZeroGameOn_le`,
  `Cslib.Crypto.Homomorphic.Scheme.encryptBitsZero_controlWithin_of_indcpa`: non-dyadic concrete
  advantage bound and `WithinStageControl` transfer for `encryptBitsZeroGameOn`.
* `Cslib.Crypto.Homomorphic.Scheme.clearBitScheme_correct`,
  `Cslib.Crypto.Homomorphic.Scheme.clearBitScheme_fixedWidth`,
  `Cslib.Crypto.Homomorphic.Scheme.isPPT_clearBitZeroAdversary`,
  `Cslib.Crypto.Homomorphic.Scheme.advantage_encryptBitsZeroGameOn_clearBit_eq_one`,
  `Cslib.Crypto.Homomorphic.Scheme.not_encryptBitsZero_controlWithin_clearBit`: closed separation
  for `encryptBitsZeroGameOn`.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*][Gentry2009], Section 2 (hybrid
  coordinate bit-encryption paradigm; the finite-control `WithinStageControl` and bounded-rejection
  `sampleUniformInterval` concrete transfers are original formalization infrastructure).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.2 (Attack Game 11.1, p. 436).
-/

public section

namespace Cslib.Crypto.Homomorphic.Scheme

open Probability Probability.ControlTime Turing.MultiTapeTM Encryption Circuits
open scoped NNReal

section RealVsZeroHybrid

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

private def encryptBitsHybridGameOn (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (E : Scheme) (adversary : WordAdversary) (cut n : ℕ) : ProbComp Bool := do
  let keys ← E.keyGen n
  let choice ← adversary.choose n keys.1
  if valid n keys.1 choice.msg₀ choice.msg₁ then
    let cts ← E.encryptBitsHybrid n keys.1 choice.msg₀ cut
    adversary.guess n choice.state (encList encBits cts)
  else
    return false

private theorem eval_encryptBitsHybridGameOn_zero
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (E : Scheme) (adversary : WordAdversary) (n : ℕ) :
    ProbComp.eval (encryptBitsHybridGameOn valid E adversary 0 n) =
      ProbComp.eval (encryptBitsZeroGameOn valid E adversary false n) := by
  simp only [encryptBitsHybridGameOn, encryptBitsZeroGameOn, encryptBitsHybrid_zero,
    Bool.false_eq_true, ↓reduceIte]

private theorem eval_encryptBitsHybridGameOn_of_le
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (E : Scheme) (adversary : WordAdversary) {cut n : ℕ}
    (hlen : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length ≤ cut) :
    ProbComp.eval (encryptBitsHybridGameOn valid E adversary cut n) =
      ProbComp.eval (encryptBitsZeroGameOn valid E adversary true n) := by
  simp only [encryptBitsHybridGameOn, encryptBitsZeroGameOn, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  refine congrArg (PMF.bind _) (funext fun choice => ?_)
  by_cases hv : valid n keys.1 choice.msg₀ choice.msg₁ = true
  · have hle := hlen keys hkeys _ _ hv
    simp only [hv, ↓reduceIte, encryptBitsHybrid, Nat.min_eq_right hle,
      List.drop_eq_nil_of_le hle, List.append_nil]
  · simp [hv]

/-- Concrete non-dyadic bit-hybrid error budget `L * ε₁ + (2 ^ t)⁻¹` for real-vs-zero bit-vector
encryption with bounded rejection sampling (`t` attempts over `[0, L)`). -/
@[expose] noncomputable def bitEncryptZeroError (L t : ℕ) (ε₁ : ℝ≥0) : ℝ≥0 :=
  (L : ℝ≥0) * ε₁ + ((2 : ℝ≥0) ^ t)⁻¹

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

/-- **Finite-control reduction lift for `spliceBitAdversary`:** fixed overheads independent of
`A`, `n`, and `ε₁` lift `WithinStageControl encBits` to `WithinStageControl encBool`. -/
theorem exists_withinStageControl_spliceBitAdversary
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {E : Scheme}
    {maxLen attempts : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun ⟨n, pk, b⟩ => E.encrypt n pk b))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hattempts : ComputableInPolyTime attempts encUnary encUnary) :
    ∃ ov : BitwiseStageOverhead,
      ∀ (n : ℕ) (A : WordAdversary) (B : StageControlProfile),
        WithinStageControl encBits n B A →
        WithinStageControl encBool n (ov.controlProfile B)
          (spliceBitAdversary valid E maxLen attempts A) := by
  have hsampC : IsPPTOn (encProd encUnary encBits) (encSilentOption encUnary)
      (fun ⟨n, _⟩ => ProbComp.sampleUniformInterval (maxLen n) (attempts n)) :=
    isPPTOn_sampleUniformInterval (hmax.comp (by fun_prop)) (hattempts.comp (by fun_prop))
  have hpostC : ComputableInPolyTime
      (fun ⟨⟨⟨n, pk⟩, cut?⟩, choice⟩ =>
        match cut? with
        | some cut =>
          if valid n pk choice.msg₀ choice.msg₁ && decide (cut < choice.msg₀.length) then
            { msg₀ := choice.msg₀.getD cut false, msg₁ := false,
              state := activeSpliceState pk cut (choice.msg₀.drop (cut + 1)) choice.state }
          else rejectSpliceChoice
        | none => rejectSpliceChoice)
      (encProd (encProd (encProd encUnary encBits) (encSilentOption encUnary))
        (encChoiceOut encBits))
      (encChoiceOut encBool) := by
    have _ := hvalid
    realize_ppt [activeSpliceState, rejectSpliceChoice, rejectSpliceState, encSpliceBitState]
  obtain ⟨ovC, hC⟩ := exists_withinControlProfile_sampleKeepPrepPost hsampC
    (by fun_prop : ComputableInPolyTime (fun z : (ℕ × List Bool) × Option ℕ => z.1) _ _) hpostC
  have hsampG : IsPPTOn encGuessInput (encList encBits)
      (fun ⟨n, st, challenge⟩ =>
        let d := spliceStateDecoder.decode st
        E.spliceEncryptedBit n d.pk d.before d.after challenge) :=
    isPPTOn_spliceEncryptedBit (E := E) hencrypt (by realize_ppt)
      (by realize_ppt [spliceStateDecoder]) (by realize_ppt [spliceStateDecoder])
      (by realize_ppt [spliceStateDecoder]) (by realize_ppt)
  have hprepG : ComputableInPolyTime
      (fun ⟨⟨n, st, _⟩, cts⟩ =>
        (n, (spliceStateDecoder.decode st).stateA, encList encBits cts))
      (encProd encGuessInput (encList encBits)) encGuessInput := by
    realize_ppt [spliceStateDecoder]
  have hpostG : ComputableInPolyTime
      (fun ⟨⟨⟨_, st, _⟩, _⟩, b⟩ => if (spliceStateDecoder.decode st).active then b else false)
      (encProd (encProd encGuessInput (encList encBits)) encBool) encBool := by
    realize_ppt [spliceStateDecoder]
  obtain ⟨ovG, hG⟩ := exists_withinControlProfile_sampleKeepPrepPost hsampG hprepG hpostG
  refine ⟨⟨ovC, ovG⟩, fun n A B ⟨hchoose, hguess⟩ => ⟨?_, ?_⟩⟩
  · refine (hC n B.choose (fun x => A.choose x.1 x.2) hchoose).congr fun ⟨k, pk⟩ => ?_
    dsimp only [spliceBitAdversary]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    refine congrArg (PMF.bind _) (funext fun cut? => ?_)
    cases cut? with
    | none => simp
    | some cut =>
      refine congrArg (PMF.bind _) (funext fun a => ?_)
      dsimp only
      split_ifs <;> simp
  · refine (hG n B.guess (fun ⟨k, st, ct⟩ => A.guess k st ct) hguess).congr
      fun ⟨k, st, challenge⟩ => ?_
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
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun ⟨n, pk, b⟩ => E.encrypt n pk b))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hattempts : ComputableInPolyTime attempts encUnary encUnary)
    (hA : A.IsPPT) :
    (spliceBitAdversary valid E maxLen attempts A).IsPPT := by
  obtain ⟨ov, hlift⟩ :=
    exists_withinStageControl_spliceBitAdversary (E := E) hvalid hencrypt hmax hattempts
  obtain ⟨B, hBc, hBg, hwB⟩ := hA.exists_withinStageControl
  have ⟨hc, hg⟩ := hlift 0 A B (hwB 0)
  exact ⟨isPPTOn_of_withinControlProfile (ov.polynomiallyBounded_choose hBc) hc,
    isPPTOn_of_withinControlProfile (ov.polynomiallyBounded_guess hBg) hg⟩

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
  dsimp only [Encryption.game, Encryption.gameOn, spliceBitAdversary]
  simp only [↓reduceIte, ProbComp.eval_bind, PMF.bind_bind]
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
  rw [eval_encryptBitsHybridGameOn_zero, eval_encryptBitsHybridGameOn_of_le valid E A hlen,
    ← advantage_spliceBitAdversary_eq valid E maxLen attempts A n] at hhyb
  exact hhyb

/-- **Finite-control concrete transfer for real-vs-zero bitwise encryption:** lifts any single-bit
finite-control IND-CPA bound `ε₁` (`WithinStageControl encBool`) to `encryptBitsZeroGameOn` with
loss `bitEncryptZeroError (maxLen n) (attempts n) (ε₁ n (ov.controlProfile B))` and fixed
`ε₁`-independent overheads `ov`. -/
theorem encryptBitsZero_controlWithin_of_indcpa
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {E : Scheme}
    {maxLen attempts : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun ⟨n, pk, b⟩ => E.encrypt n pk b))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hattempts : ComputableInPolyTime attempts encUnary encUnary)
    (hlen : ∀ n, ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length ≤ maxLen n) :
    ∃ ov : BitwiseStageOverhead, ∀ {ε₁ : ℕ → StageControlProfile → ℝ≥0},
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (Encryption.game E.keyGen E.encrypt D false n))
        (fun D n => ProbComp.eval (Encryption.game E.keyGen E.encrypt D true n))
        (WithinStageControl encBool) ε₁ →
      Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (encryptBitsZeroGameOn valid E A false n))
        (fun A n => ProbComp.eval (encryptBitsZeroGameOn valid E A true n))
        (WithinStageControl encBits)
        fun n B => bitEncryptZeroError (maxLen n) (attempts n) (ε₁ n (ov.controlProfile B)) := by
  obtain ⟨ov, hlift⟩ :=
    exists_withinStageControl_spliceBitAdversary (E := E) hvalid hencrypt hmax hattempts
  refine ⟨ov, fun {ε₁} hCPA => Game.IndistinguishableWithin.of_reduction hCPA
    (spliceBitAdversary valid E maxLen attempts) (fun _ B => ov.controlProfile B)
    (fun n _ => (maxLen n : ℝ≥0)) (fun n _ => ((2 : ℝ≥0) ^ attempts n)⁻¹)
    (fun n B A hA => hlift n A B hA)
    (fun n _ A _ => advantage_encryptBitsZeroGameOn_le valid E maxLen attempts A n (hlen n))⟩

end RealVsZeroHybrid

section Separation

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
  decrypt_encrypt _ _ _ _ _ hc := by
    supp_cases hc [clearBitScheme]
    rfl
  decrypt_evaluate _ _ _ C _ bits inputs hlen hfresh _ hc := by
    supp_cases hc [clearBitScheme]
    have hmap : inputs.map (·.headD false) = bits := by
      clear hlen
      induction hfresh with
      | nil => rfl
      | @cons b' c' _ _ hhead _ ih =>
        supp_cases hhead [clearBitScheme]
        simp only [List.map_cons, List.headD_cons, ih]
    simp only [clearBitScheme, hmap, List.headD_cons]

/-- `clearBitScheme` satisfies `Scheme.FixedWidth (fun _ => 0) (fun _ => 1)`. -/
theorem clearBitScheme_fixedWidth : clearBitScheme.FixedWidth (fun _ => 0) (fun _ => 1) where
  secret_length _ _ hk := by
    supp_cases hk [clearBitScheme]
    rfl
  encrypt_length _ _ _ _ _ hc := by
    supp_cases hc [clearBitScheme]
    rfl
  evaluate_length _ _ _ _ _ _ _ _ _ _ hc := by
    supp_cases hc [clearBitScheme]
    rfl

/-- Polynomial-time word adversary submitting `([true], [false])` and checking
`(frames ct).headD [] == [true]` to distinguish `clearBitScheme` in `encryptBitsZeroGameOn`. -/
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

/-- Closed finite-control refutation for `encryptBitsZeroGameOn` on `clearBitScheme`: discharges
the `StageControlProfile` of `clearBitZeroAdversary` internally via `isPPT_clearBitZeroAdversary`,
refuting every `Game.IndistinguishableWithin` bound dropping below `1` at some `n` on polynomially
bounded stage profiles. -/
theorem not_encryptBitsZero_controlWithin_clearBit
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {ε : ℕ → StageControlProfile → ℝ≥0}
    (hv : ∀ n, valid n [] [true] [false] = true)
    (hε : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      ∃ n, ε n B < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (encryptBitsZeroGameOn valid clearBitScheme A false k))
      (fun A k => ProbComp.eval (encryptBitsZeroGameOn valid clearBitScheme A true k))
      (WithinStageControl encBits) ε := by
  obtain ⟨B, hBc, hBg, hwB⟩ := isPPT_clearBitZeroAdversary.exists_withinStageControl
  obtain ⟨n, hn⟩ := hε B hBc hBg
  exact Game.IndistinguishableWithin.not_of_lt n B clearBitZeroAdversary (hwB n)
    (by simpa only [← advantage_encryptBitsZeroGameOn_clearBit_eq_one valid n (hv n)] using hn)

end Separation

end Cslib.Crypto.Homomorphic.Scheme
