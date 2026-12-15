/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Threshold.AccountablePrivate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Languages.Probabilistic.Oracle.Codec
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Certified word-level accountable threshold signatures and victim-guessing reduction

This module provides the word-level uniform strict-PPT layer paired with the typed reduction
`Cslib.Crypto.Protocols.Threshold.Signature.toVictimFraming`
(`CslibFrontier/Crypto/Protocols/Threshold/AccountablePrivate.lean`).

## Scope

* Models word-level accountable threshold signature families (`WordAccountableScheme`), static
  unforgeability (`WordAccountableScheme.ThresholdStaticEUFCMA`, [BonehShoup2023], Version 0.6,
  Section 22.6.1, Attack Game 22.9 and Definition 22.25, printed pp. 988–989), and single-victim
  framing security (`WordAccountableScheme.VictimFramingSecure`, Section 22.2.5, Attack Game 22.3
  and Definition 22.9, printed p. 940 / PDF p. 954), documenting the following deviations matching
  `manual/programs-crypto-and-probability/assumptions.md`:
  * Both predicates fix `(WordAccountableScheme.numParties n, WordAccountableScheme.threshold n)`
    schedules in place of adversary-chosen `(N, t)` and use bitstring key, message, share, and
    signature encodings against uniform strict-PPT adversaries (`WordStaticForger.IsPPT`,
    `WordVictimFramingAdversary.IsPPT`).
  * Neither `WordAccountableScheme.ThresholdStaticEUFCMA` nor
    `WordAccountableScheme.VictimFramingSecure` bundles efficiency of `numParties`, `keyGen`, or
    `signShare`, `TraceSound`, or `0 < numParties n` into the predicate itself; those hypotheses
    are taken explicitly by `WordAccountableScheme.VictimFramingSecure.thresholdStaticEUFCMA`.
  * `isPPT_wordToVictimFraming` assumes a deterministic polynomial-time share reply-length cap
    `replyCap : ℕ → ℕ → ℕ`, whereas `succProbability_wordVictimFraming_eq_mul_toVictimFraming` and
    `succProbability_wordThresholdEufCma_le_dyadic_mul` assume only the pointwise support bound
    `hcap`; `WordAccountableScheme.VictimFramingSecure.thresholdStaticEUFCMA` derives both from
    `IsPPTOn` on `keyGen` and `signShare` via `IsPPTOn.length_le` and bounds
    `dyadicSize (S.numParties n)` via `ComputableInPolyTime.polyBounded_length`.

## Main definitions

* `encCorruptAndState`, `encStaticForgeInput`, `encVictimState`, `decStaticForgeInput`,
  `decVictimState`, `shareQueryDecoder`, `thresholdShareCodec`: prefix-free word codecs.
* `WordAccountableScheme`, `WordAccountableScheme.toAccountableScheme`: word-level scheme family
  and typed lifting.
* `WordStaticForger`, `WordStaticForger.IsPPT`, `WordStaticForger.toTyped`,
  `WordAccountableScheme.wordThresholdEufCmaGame`, `WordAccountableScheme.ThresholdStaticEUFCMA`:
  word-level static-corruption Attack Game 22.9.
* `WordVictimFramingAdversary`, `WordVictimFramingAdversary.IsPPT`,
  `WordAccountableScheme.wordVictimFramingGame`, `WordAccountableScheme.VictimFramingSecure`:
  word-level single-victim Attack Game 22.3.
* `wordToVictimFraming`: uniform strict-PPT randomized victim-guessing simulator using
  `ProbComp.sampleDyadicIndex (S.numParties n)` and stateless open oracle substitution.

## Main results

* `isPPT_wordToVictimFraming`: uniform strict-PPT efficiency certificate via
  `IsOraclePPTOn.isOraclePPTOn_simulate` with reply length cap `replyCap n q.length`.
* `eval_wordThresholdEufCmaGame_eq`: exact probability equality between `wordThresholdEufCmaGame`
  and `thresholdEufCmaExperiment`.
* `succProbability_wordVictimFraming_eq_mul_toVictimFraming`: exact success-probability identity
  equating `dyadicSize (S.numParties n)` times `wordVictimFramingGame` of `wordToVictimFraming`
  with `S.numParties n` times `victimFramingExperiment` of `toVictimFraming` via
  `ProbComp.eval_bind_sampleDyadicIndex_guard` when supported share replies fit within `replyCap`.
* `succProbability_wordThresholdEufCma_le_dyadic_mul`: concrete `dyadicSize (S.numParties n)`-loss
  unforgeability bound from single-victim framing security under `TraceSound`.
* `WordAccountableScheme.VictimFramingSecure.thresholdStaticEUFCMA`: asymptotic Attack Game 22.9
  unforgeability from Attack Game 22.3 victim-framing security, `TraceSound`, `0 < numParties n`,
  and uniform strict-PPT efficiency of `numParties`, `keyGen`, and `signShare`.

## References

* [BonehShoup2023]
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.Signature

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section Encodings

/-- Encoded Stage-1 static-forger output `(corrupt, st)` with unary party indices. -/
abbrev encCorruptAndState : List ℕ × List Bool ↪ List Bool :=
  encProd (encList encUnary) encBits

/-- Encoded Stage-2 public input `(st, vk, pkc, otherKeys)` shared by `WordStaticForger` and
`WordVictimFramingAdversary`. -/
abbrev encStaticForgeInput :
    List Bool × List Bool × List Bool × List (Option (List Bool)) ↪ List Bool :=
  encProd encBits (encProd encBits (encProd encBits (encList (encSilentOption encBits))))

/-- Encoded internal reduction state `(corrupt, st, v)` carried from `choose` to `forge`. -/
abbrev encVictimState : List ℕ × List Bool × ℕ ↪ List Bool :=
  encProd (encList encUnary) (encProd encBits encUnary)

/-- Strict partial decoder for `encStaticForgeInput`. -/
@[expose] def decStaticForgeInput : PartialDecoder encStaticForgeInput :=
  PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
    (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
      (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
        (PartialDecoder.list (PartialDecoder.ofDecoder (Decoder.option Decoder.bits)))))

/-- Strict partial decoder for `encVictimState`. -/
@[expose] def decVictimState : PartialDecoder encVictimState :=
  PartialDecoder.pair (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.unary))
    (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
      (PartialDecoder.ofDecoder Decoder.unary))

/-- Strict partial decoder for per-party signing-share queries `(i, m)`. -/
@[expose] def shareQueryDecoder : PartialDecoder (encProd encUnary encBits) :=
  PartialDecoder.pair
    (PartialDecoder.ofDecoder Decoder.unary) (PartialDecoder.ofDecoder Decoder.bits)

/-- Oracle codec embedding typed `(Fin N × List Bool) → Option (List Bool)` signing-share queries
on the single word channel `Unit`. -/
@[expose] def thresholdShareCodec (N : ℕ) :
    OracleCodec Unit (Fin N × List Bool) (fun _ => Option (List Bool)) where
  encodeQuery q := ((), encProd encUnary encBits (q.1.val, q.2))
  decodeQuery req :=
    match shareQueryDecoder.decode req.2 with
    | some (i, m) => if hi : i < N then some (⟨i, hi⟩, m) else none
    | none => none
  decodeQuery_eq_some_iff req q := by
    rcases req with ⟨⟨⟩, w⟩
    rcases q with ⟨⟨i, hi⟩, m⟩
    constructor
    · intro h
      cases hd : shareQueryDecoder.decode w with
      | none => simp [hd] at h
      | some p =>
        rcases p with ⟨i', m'⟩
        simp only [hd] at h
        split_ifs at h with hi'
        · simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact congrArg ((), ·) ((shareQueryDecoder.decode_eq_some_iff w _).mp hd)
    · intro h
      have hw : encProd encUnary encBits (i, m) = w := by simpa using h
      simp [(shareQueryDecoder.decode_eq_some_iff w (i, m)).mpr hw, hi]
  encodeReply _ := encSilentOption encBits

end Encodings

section WordModel

/-- Word-level accountable threshold signature family indexed by security parameter `n`. -/
structure WordAccountableScheme where
  /-- Number of parties `N n`. -/
  numParties : ℕ → ℕ
  /-- Signing threshold `t n`. -/
  threshold : ℕ → ℕ
  /-- Probabilistic key generation outputting `(vk, pkc, [sk_0, ..., sk_{N-1}])`. -/
  keyGen : ℕ → ProbComp (List Bool × List Bool × List (List Bool))
  /-- Probabilistic partial signing share algorithm `(n, sk_i, m) ↦ share`. -/
  signShare : ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- Deterministic signature verification `(n, vk, m, sig) ↦ Bool`. -/
  verify : ℕ → List Bool → List Bool → List Bool → Bool
  /-- Deterministic share combiner `(n, pkc, m, shares) ↦ CombineResult`. -/
  combine : ℕ → List Bool → List Bool → List (Option (List Bool)) → CombineResult ℕ (List Bool)
  /-- Deterministic culpability tracing algorithm `(n, vk, m, sig) ↦ Option tracedIndices`. -/
  trace : ℕ → List Bool → List Bool → List Bool → Option (List ℕ)

/-- Word-level static-corruption Attack Game 22.9 adversary. -/
structure WordStaticForger where
  /-- Stage 1: statically choose corrupted party indices and internal state. -/
  choose : ℕ → ProbComp (List ℕ × List Bool)
  /-- Stage 2: given `(n, encStaticForgeInput (st, vk, pkc, corruptKeys))`, query signing
  shares via `thresholdShareCodec` and output `(m, sig)`. -/
  forge : ℕ → List Bool → FunctionOracleComp Unit (List Bool × List Bool)

/-- Uniform strict PPT admissibility for `WordStaticForger`. -/
structure WordStaticForger.IsPPT (A : WordStaticForger) : Prop where
  /-- Stage 1 runs in uniform strict PPT. -/
  choose : IsPPTOn encUnary encCorruptAndState A.choose
  /-- Stage 2 runs as a uniform strict oracle-PPT machine. -/
  forge : IsOraclePPT (encProd encBits encBits) A.forge

/-- Word-level single-victim Attack Game 22.3 framing adversary. -/
structure WordVictimFramingAdversary where
  /-- Stage 1: select target victim index `v` and internal state. -/
  choose : ℕ → ProbComp (ℕ × List Bool)
  /-- Stage 2: given `(n, encStaticForgeInput (st, vk, pkc, otherKeys))`, query the victim's
  signing-share oracle and output `(m, sig)`. -/
  forge : ℕ → List Bool → FunctionOracleComp Unit (List Bool × List Bool)

/-- Uniform strict PPT admissibility for `WordVictimFramingAdversary`. -/
structure WordVictimFramingAdversary.IsPPT (B : WordVictimFramingAdversary) : Prop where
  /-- Stage 1 runs in uniform strict PPT with unary victim index output. -/
  choose : IsPPTOn encUnary (encProd encUnary encBits) B.choose
  /-- Stage 2 runs as a uniform strict oracle-PPT machine. -/
  forge : IsOraclePPT (encProd encBits encBits) B.forge

/-- Canonical finset of in-range corrupted parties `< N` from a list of party indices. -/
@[expose] def wordCorruptFinset (N : ℕ) (corrupt : List ℕ) : Finset (Fin N) :=
  (corrupt.filterMap fun i => if hi : i < N then some ⟨i, hi⟩ else none).toFinset

@[simp] theorem mem_wordCorruptFinset {N : ℕ} {corrupt : List ℕ} (i : Fin N) :
    i ∈ wordCorruptFinset N corrupt ↔ i.val ∈ corrupt := by
  simp only [wordCorruptFinset, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨j, hj, h⟩
    split_ifs at h with hlt
    · obtain rfl := Option.some.inj h
      exact hj
  · intro hi
    exact ⟨i.val, hi, by simp [i.isLt]⟩

/-- Lift `WordAccountableScheme` at security parameter `n` to the typed `AccountableScheme`. -/
@[expose] noncomputable def WordAccountableScheme.toAccountableScheme
    (S : WordAccountableScheme) (n : ℕ) :
    AccountableScheme (Fin (S.numParties n))
      (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  threshold := S.threshold n
  keyGen :=
    (fun (vk, pkc, skList) =>
      (vk, pkc, fun i : Fin (S.numParties n) => skList.getD i.val [])) <$> S.keyGen n
  signShare sk m := S.signShare n sk m
  verify vk m sig := S.verify n vk m sig
  combine pkc m shares :=
    match S.combine n pkc m (List.ofFn shares) with
    | .signature sig => .signature sig
    | .blame culprits =>
      .blame (Finset.univ.filter fun i : Fin (S.numParties n) => i.val ∈ culprits)
  trace vk m sig :=
    (S.trace n vk m sig).map fun traced =>
      Finset.univ.filter fun i : Fin (S.numParties n) => i.val ∈ traced

/-- Lift `WordStaticForger` at `(S, n)` to a typed `StaticForger` via `thresholdShareCodec`. -/
@[expose] noncomputable def WordStaticForger.toTyped (A : WordStaticForger)
    (S : WordAccountableScheme) (n : ℕ) :
    StaticForger (Fin (S.numParties n))
      (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  choose :=
    (fun (corrupt, st) => (wordCorruptFinset (S.numParties n) corrupt, st)) <$> A.choose n
  forge st vk pkc otherKeys :=
    (thresholdShareCodec (S.numParties n)).adapt
      (A.forge n (encStaticForgeInput (st, vk, pkc, List.ofFn otherKeys)))

/-- Word-level signing-share oracle for Attack Game 22.9, matching `signingSharePolicy` through
`thresholdShareCodec (S.numParties n)`. -/
@[expose] noncomputable def wordThresholdSigningOracle (S : WordAccountableScheme) (n : ℕ)
    (corrupt : List ℕ) (skList : List (List Bool)) (req : Unit × List Bool) :
    StateT (List (ℕ × List Bool)) ProbComp (List Bool) :=
  fun log =>
    match shareQueryDecoder.decode req.2 with
    | none => pure ([], log)
    | some (i, m) =>
      if i < S.numParties n ∧ !corrupt.contains i then do
        (fun σ => (encSilentOption encBits (some σ), log ++ [(i, m)])) <$>
          S.signShare n (skList.getD i []) m
      else
        pure ([], log)

/-- Honest party indices queried on `m` in the word Attack Game 22.9 log. -/
@[expose] def wordQueriedHonestFinset (N : ℕ) (corrupt : List ℕ) (m : List Bool)
    (log : List (ℕ × List Bool)) : Finset (Fin N) :=
  (log.filterMap fun (i, qm) =>
    if hi : i < N then if i ∉ corrupt ∧ qm = m then some ⟨i, hi⟩ else none else none).toFinset

/-- Word-level Attack Game 22.9 threshold unforgeability experiment. -/
@[expose] noncomputable def WordAccountableScheme.wordThresholdEufCmaGame
    (S : WordAccountableScheme) (A : WordStaticForger) (n : ℕ) : Experiment := do
  let (corrupt, st) ← A.choose n
  let (vk, pkc, skList) ← S.keyGen n
  let corruptKeys := (List.range (S.numParties n)).map fun i =>
    if corrupt.contains i then some (skList.getD i []) else none
  let ((m, sig), log) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (wordThresholdSigningOracle S n corrupt skList))
    (A.forge n (encStaticForgeInput (st, vk, pkc, corruptKeys)))).run []
  let fresh :=
    (wordCorruptFinset (S.numParties n) corrupt).card +
      (wordQueriedHonestFinset (S.numParties n) corrupt m log).card < S.threshold n
  return decide fresh && S.verify n vk m sig

/-- Asymptotic gap-secure threshold unforgeability (`ThresholdStaticEUFCMA`, [BonehShoup2023],
Version 0.6, Section 22.6.1, Attack Game 22.9 and Definition 22.25, printed pp. 988–989) for a
word-level scheme against uniform strict-PPT `WordStaticForger` adversaries. -/
@[expose] def WordAccountableScheme.ThresholdStaticEUFCMA (S : WordAccountableScheme) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (S.wordThresholdEufCmaGame A n))
    (fun _ _ => PMF.pure false)
    WordStaticForger.IsPPT

/-- Word-level victim signing-share oracle for Attack Game 22.3: signs `(skList.getD v [])` on
`q.2`, logs `q.2`, and returns `encSilentOption encBits (some σ)`. -/
@[expose] noncomputable def wordVictimFramingOracle (S : WordAccountableScheme) (n : ℕ)
    (skV : List Bool) (q : Unit × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) :=
  fun log =>
    (fun σ => (encSilentOption encBits (some σ), log ++ [q.2])) <$> S.signShare n skV q.2

/-- Word-level Attack Game 22.3 victim-framing experiment (rejecting out-of-range victim indices
`S.numParties n ≤ v`). -/
@[expose] noncomputable def WordAccountableScheme.wordVictimFramingGame
    (S : WordAccountableScheme) (B : WordVictimFramingAdversary) (n : ℕ) : Experiment := do
  let (v, st) ← B.choose n
  if v < S.numParties n then
    let (vk, pkc, skList) ← S.keyGen n
    let otherKeys := (List.range (S.numParties n)).map fun i =>
      if i = v then none else some (skList.getD i [])
    let ((m, sig), log) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (wordVictimFramingOracle S n (skList.getD v [])))
      (B.forge n (encStaticForgeInput (st, vk, pkc, otherKeys)))).run []
    let tracedWin := match S.trace n vk m sig with
      | some traced => traced.contains v
      | none => false
    return !log.contains m && S.verify n vk m sig && tracedWin
  else
    return false

/-- Asymptotic single-victim framing security (`VictimFramingSecure`, [BonehShoup2023], Version 0.6,
Section 22.2.5, Attack Game 22.3 and Definition 22.9, printed p. 940 / PDF p. 954) for a
word-level scheme against uniform strict-PPT `WordVictimFramingAdversary` adversaries. -/
@[expose] def WordAccountableScheme.VictimFramingSecure (S : WordAccountableScheme) : Prop :=
  Game.Indistinguishable
    (fun B n => ProbComp.eval (S.wordVictimFramingGame B n))
    (fun _ _ => PMF.pure false)
    WordVictimFramingAdversary.IsPPT

end WordModel

section WordReduction

/-- Decoded-query branch of `wordToVictimFramingHandler`, reading at most `replyCap n m.length`
bits from the external victim-signing oracle. -/
@[expose] noncomputable def wordToVictimFramingQueryBranch (S : WordAccountableScheme)
    (replyCap : ℕ → ℕ → ℕ) (n : ℕ) (corrupt : List ℕ) (v : ℕ)
    (otherKeys : List (Option (List Bool))) (i : ℕ) (m : List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  if i < S.numParties n then
    if corrupt.contains i then pure (encSilentOption encBits none)
    else if i = v then List.take (replyCap n m.length) <$> ProbOracleComp.query ((), m)
    else match otherKeys.getD i none with
      | some ski =>
        (fun σ => encSilentOption encBits (some σ)) <$>
          ProbOracleComp.sample (S.signShare n ski m)
      | none => pure (encSilentOption encBits none)
  else pure []

/-- Stateless open oracle handler used by `wordToVictimFramingForge` to simulate
`WordStaticForger` queries from `(n, corrupt, v, otherKeys)`. -/
@[expose] noncomputable def wordToVictimFramingHandler (S : WordAccountableScheme)
    (replyCap : ℕ → ℕ → ℕ) (n : ℕ) (corrupt : List ℕ) (v : ℕ)
    (otherKeys : List (Option (List Bool))) (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  match shareQueryDecoder.decode req.2 with
  | none => pure []
  | some (i, m) => wordToVictimFramingQueryBranch S replyCap n corrupt v otherKeys i m

/-- Unpacked Stage-2 simulation helper for `wordToVictimFramingForge`. -/
@[expose] noncomputable def wordToVictimFramingSimulate (S : WordAccountableScheme)
    (replyCap : ℕ → ℕ → ℕ) (A : WordStaticForger) (n : ℕ) (corrupt : List ℕ) (v : ℕ)
    (st vk pkc : List Bool) (otherKeys : List (Option (List Bool))) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  ProbOracleComp.simulate (wordToVictimFramingHandler S replyCap n corrupt v otherKeys)
    (A.forge n (encStaticForgeInput (st, vk, pkc,
      otherKeys.zipIdx.map fun (opt, i) => if corrupt.contains i then opt else none)))

/-- Stage 2 of the certified word-level victim-guessing reduction `wordToVictimFraming`. -/
@[expose] noncomputable def wordToVictimFramingForge (S : WordAccountableScheme)
    (replyCap : ℕ → ℕ → ℕ) (A : WordStaticForger) (n : ℕ) (rawInput : List Bool) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  match decStaticForgeInput.decode rawInput with
  | none => pure ([], [])
  | some (st', vk, pkc, otherKeys) =>
    match decVictimState.decode st' with
    | none => pure ([], [])
    | some (corrupt, st, v) =>
      wordToVictimFramingSimulate S replyCap A n corrupt v st vk pkc otherKeys

/-- Certified uniform strict-PPT word-level randomized victim-guessing reduction pairing
`Cslib.Crypto.Protocols.Threshold.Signature.toVictimFraming` (`sampleDyadicIndex (S.numParties n)`
in Stage 1 and stateless open simulation via `wordToVictimFramingHandler` with reply cap
`replyCap` in Stage 2). -/
@[expose] noncomputable def wordToVictimFraming (S : WordAccountableScheme)
    (replyCap : ℕ → ℕ → ℕ) (A : WordStaticForger) : WordVictimFramingAdversary where
  choose n := do
    let (corrupt, st) ← A.choose n
    let v ← ProbComp.sampleDyadicIndex (S.numParties n)
    return (v, encVictimState (corrupt, st, v))
  forge := wordToVictimFramingForge S replyCap A

private abbrev WordHandlerCtx :=
  ℕ × List ℕ × ℕ × List (Option (List Bool))

private abbrev encWordHandlerCtx : WordHandlerCtx ↪ List Bool :=
  encProd encUnary (encProd (encList encUnary)
    (encProd encUnary (encList (encSilentOption encBits))))

private theorem isOraclePPTOn_wordToVictimFramingQueryBranch {S : WordAccountableScheme}
    {replyCap : ℕ → ℕ → ℕ} (hN : ComputableInPolyTime S.numParties encUnary encUnary)
    (hcap : ComputableInPolyTime (fun p : ℕ × ℕ => replyCap p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hsign : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      fun p => S.signShare p.1 p.2.1 p.2.2) :
    IsOraclePPTOn (encProd encWordHandlerCtx (encProd encUnary encBits)) encBits
      fun p => wordToVictimFramingQueryBranch S replyCap p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
        p.2.1 p.2.2 := by
  have _ := hN
  have _ := hcap
  have _ := hsign
  have hq : IsOraclePPTOn (encProd encWordHandlerCtx (encProd encUnary encBits)) encBits
      fun p => List.take (replyCap p.1.1 p.2.2.length) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), p.2.2) :=
    IsOraclePPTOn.query_take () (by realize_ppt [encWordHandlerCtx])
      (by realize_ppt [encWordHandlerCtx])
  dsimp only [wordToVictimFramingQueryBranch]
  option_match_to_elim
  realize_ppt [encWordHandlerCtx]

private theorem isOraclePPTOn_wordToVictimFramingHandler {S : WordAccountableScheme}
    {replyCap : ℕ → ℕ → ℕ} (hN : ComputableInPolyTime S.numParties encUnary encUnary)
    (hcap : ComputableInPolyTime (fun p : ℕ × ℕ => replyCap p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hsign : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      fun p => S.signShare p.1 p.2.1 p.2.2) :
    IsOraclePPTOn (encStatelessHandlerCall encWordHandlerCtx (encFinEnum Unit)) encBits
      fun pair => wordToVictimFramingHandler S replyCap pair.1.1 pair.1.2.1 pair.1.2.2.1
        pair.1.2.2.2 pair.2 := by
  have _ := shareQueryDecoder.computable
  have _ := isOraclePPTOn_wordToVictimFramingQueryBranch hN hcap hsign
  dsimp only [wordToVictimFramingHandler]
  option_match_to_elim
  realize_ppt [encStatelessHandlerCall, encWordHandlerCtx]

private abbrev VictimSimArgs :=
  WordHandlerCtx × (List Bool × List Bool × List Bool)

private abbrev encVictimSimArgs : VictimSimArgs ↪ List Bool :=
  encProd encWordHandlerCtx (encProd encBits (encProd encBits encBits))

private def wordSimPrepare (p : VictimSimArgs) : ℕ × List Bool :=
  (p.1.1, encStaticForgeInput (p.2.1, p.2.2.1, p.2.2.2,
    p.1.2.2.2.zipIdx.map fun (opt, i) => if p.1.2.1.contains i then opt else none))

private theorem computable_wordSimPrepare :
    ComputableInPolyTime wordSimPrepare encVictimSimArgs (encProd encUnary encBits) := by
  rw [show wordSimPrepare = fun p : VictimSimArgs =>
    (p.1.1, encStaticForgeInput (p.2.1, p.2.2.1, p.2.2.2,
      p.1.2.2.2.zipIdx.map fun (opt, i) => if p.1.2.1.contains i then opt else none)) from rfl]
  realize_ppt

private theorem isOraclePPTOn_wordToVictimFramingSimHandler {S : WordAccountableScheme}
    {replyCap : ℕ → ℕ → ℕ} (hN : ComputableInPolyTime S.numParties encUnary encUnary)
    (hcap : ComputableInPolyTime (fun p : ℕ × ℕ => replyCap p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hsign : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      fun p => S.signShare p.1 p.2.1 p.2.2) :
    IsOraclePPTOn (encStatelessHandlerCall encVictimSimArgs (encFinEnum Unit)) encBits
      fun pair => wordToVictimFramingHandler S replyCap pair.1.1.1 pair.1.1.2.1 pair.1.1.2.2.1
        pair.1.1.2.2.2 pair.2 :=
  IsOraclePPTOn.preprocess
    (prepare := fun pair : VictimSimArgs × (Unit × List Bool) => (pair.1.1, pair.2))
    (isOraclePPTOn_wordToVictimFramingHandler hN hcap hsign)
    (by realize_ppt [encStatelessHandlerCall, encWordHandlerCtx])

private theorem isOraclePPTOn_wordToVictimFramingSimulate {S : WordAccountableScheme}
    {replyCap : ℕ → ℕ → ℕ} (hN : ComputableInPolyTime S.numParties encUnary encUnary)
    (hcap : ComputableInPolyTime (fun p : ℕ × ℕ => replyCap p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hsign : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      fun p => S.signShare p.1 p.2.1 p.2.2)
    {A : WordStaticForger} (hA : A.IsPPT) :
    IsOraclePPTOn encVictimSimArgs (encProd encBits encBits)
      fun p => wordToVictimFramingSimulate S replyCap A p.1.1 p.1.2.1 p.1.2.2.1
        p.2.1 p.2.2.1 p.2.2.2 p.1.2.2.2 := by
  exact IsOraclePPTOn.isOraclePPTOn_simulate
    (source := encProd encUnary encBits)
    (input := encVictimSimArgs)
    (output := encProd encBits encBits)
    (operationEncoding := encFinEnum Unit)
    (program := fun q : ℕ × List Bool => A.forge q.1 q.2)
    (handler := fun p : VictimSimArgs =>
      wordToVictimFramingHandler S replyCap p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2)
    (prepare := wordSimPrepare)
    hA.forge.on computable_wordSimPrepare
    (isOraclePPTOn_wordToVictimFramingSimHandler hN hcap hsign)

/-- `wordToVictimFraming` is uniform strict PPT (`WordVictimFramingAdversary.IsPPT`) whenever
`S.numParties` is unary polynomial time, `replyCap` is polynomial time in `(n, mLen)`,
`S.signShare` is uniform strict PPT, and `A` is uniform strict PPT. -/
theorem isPPT_wordToVictimFraming {S : WordAccountableScheme} {replyCap : ℕ → ℕ → ℕ}
    (hN : ComputableInPolyTime S.numParties encUnary encUnary)
    (hcap : ComputableInPolyTime (fun p : ℕ × ℕ => replyCap p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hsign : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      fun p => S.signShare p.1 p.2.1 p.2.2)
    {A : WordStaticForger} (hA : A.IsPPT) :
    (wordToVictimFraming S replyCap A).IsPPT := by
  constructor
  · have _ := hA.choose
    have _ := isPPTOn_sampleDyadicIndex hN
    realize_ppt [wordToVictimFraming]
  · have _ := decStaticForgeInput.computable
    have _ := decVictimState.computable
    have _ := isOraclePPTOn_wordToVictimFramingSimulate hN hcap hsign hA
    change IsOraclePPT (encProd encBits encBits) (wordToVictimFramingForge S replyCap A)
    dsimp only [IsOraclePPT, wordToVictimFramingForge]
    option_match_to_elim
    realize_ppt

end WordReduction

section SoundnessBridge

private theorem stateT_pmf_pure {α S : Type} (a : α) (s : S) :
    (pure a : StateT S PMF α) s = PMF.pure (a, s) :=
  rfl

private theorem stateT_pmf_map {α β S : Type} (f : α → β) (m : StateT S PMF α) (s : S) :
    (f <$> m) s = (m s).map (fun x => (f x.1, x.2)) :=
  PMF.bind_pure_comp _ (m s)

private theorem list_ofFn_corruptKeys_eq {N : ℕ} (corrupt : List ℕ)
    (skList : List (List Bool)) :
    (List.range N).map (fun i => if corrupt.contains i then some (skList.getD i []) else none) =
      List.ofFn (fun i : Fin N =>
        corruptKeys (wordCorruptFinset N corrupt) (fun j : Fin N => skList.getD j.val []) i) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, corruptKeys,
    mem_wordCorruptFinset, List.contains_eq_mem, decide_eq_true_eq]

private theorem list_ofFn_victimOtherKeys_eq {N : ℕ} (v : Fin N) (corrupt : List ℕ)
    (skList : List (List Bool)) :
    ((List.range N).map fun i => if i = v.val then none else some (skList.getD i [])).zipIdx.map
        (fun (opt, i) => if corrupt.contains i then opt else none) =
      List.ofFn (fun i : Fin N =>
        if i ∈ wordCorruptFinset N corrupt then
          (if i ≠ v then some (skList.getD i.val []) else none)
        else none) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_map, List.length_zipIdx, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, List.getElem_ofFn,
    Nat.zero_add, mem_wordCorruptFinset, List.contains_eq_mem, decide_eq_true_eq, ne_eq,
    Fin.ext_iff]
  by_cases hc : i ∈ corrupt <;> by_cases hv : i = v.val <;> simp [hc, hv]

private theorem wordThresholdRun_map_state_eq (S : WordAccountableScheme) (n : ℕ)
    (corrupt : List ℕ) (skList : List (List Bool))
    (prog : FunctionOracleComp Unit (List Bool × List Bool)) :
    let N := S.numParties n
    let corruptF := wordCorruptFinset N corrupt
    let skF : Fin N → List Bool := fun j => skList.getD j.val []
    let wOracle : Unit × List Bool → StateT (List (ℕ × List Bool)) PMF (List Bool) :=
      fun req log => ProbComp.eval (wordThresholdSigningOracle S n corrupt skList req log)
    let tOracle : Unit × List Bool →
        StateT (List ((Fin N × List Bool) × Option (List Bool))) PMF (List Bool) :=
      (thresholdShareCodec N).functionOracle fun q log =>
        ProbComp.eval ((ProbOracleComp.logOracle
          (signingSharePolicy (S.toAccountableScheme n).toScheme corruptF skF) q).run log)
    let mapLog (log : List ((Fin N × List Bool) × Option (List Bool))) : List (ℕ × List Bool) :=
      log.filterMap fun ((i, qm), _) => if i.val ∉ corrupt then some (i.val, qm) else none
    ProbOracleComp.runWith wOracle prog [] =
      (ProbOracleComp.runWith tOracle prog []).map (Prod.map id mapLog) := by
  intro N corruptF skF wOracle tOracle mapLog
  refine (ProbOracleComp.runWith_map_state tOracle wOracle mapLog ?_ prog []).symm
  intro ⟨⟨⟩, req⟩ log
  dsimp only [tOracle, wOracle, OracleCodec.functionOracle, wordThresholdSigningOracle]
  cases hd : shareQueryDecoder.decode req with
  | none =>
    simp only [thresholdShareCodec, hd, stateT_pmf_pure, ProbComp.eval_pure, PMF.pure_map]
  | some p =>
    rcases p with ⟨i, qm⟩
    by_cases hlt : i < N
    · simp only [thresholdShareCodec, hd, hlt, ↓reduceDIte]
      by_cases hc : i ∈ corrupt
      · have hmem : ⟨i, hlt⟩ ∈ corruptF := by simpa [corruptF] using hc
        simp only [hlt, hc, List.contains_eq_mem, decide_true, Bool.not_true, ↓reduceIte,
          show S.numParties n = N from rfl, ProbOracleComp.logOracle_run, signingSharePolicy, hmem,
          not_true_eq_false, stateT_pmf_map, ProbComp.eval_pure, PMF.pure_map]
        rfl
      · have hmem : ⟨i, hlt⟩ ∉ corruptF := by simpa [corruptF] using hc
        simp only [hlt, hc, List.contains_eq_mem, decide_false, Bool.not_false, and_self,
          ↓reduceIte, show S.numParties n = N from rfl, ProbOracleComp.logOracle_run,
          signingSharePolicy, hmem, not_false_eq_true, WordAccountableScheme.toAccountableScheme,
          stateT_pmf_map, ProbComp.eval_map, PMF.map_comp, Function.comp_def, skF, mapLog,
          List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    · simp only [thresholdShareCodec, hd, hlt, ↓reduceDIte, show S.numParties n = N from rfl,
        false_and, ↓reduceIte, stateT_pmf_pure, ProbComp.eval_pure, PMF.pure_map]

private theorem eval_wordThresholdRun_eq (S : WordAccountableScheme) (A : WordStaticForger)
    (n : ℕ) (corrupt : List ℕ) (st vk pkc : List Bool) (skList : List (List Bool)) :
    (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (wordThresholdSigningOracle S n corrupt skList))
        (A.forge n (encStaticForgeInput (st, vk, pkc,
          (List.range (S.numParties n)).map fun i =>
            if corrupt.contains i then some (skList.getD i []) else none)))).run [])).map
        (fun (res, log) => (res, wordQueriedHonestFinset (S.numParties n) corrupt res.1 log)) =
      (ProbComp.eval (((A.toTyped S n).forge st vk pkc
        (corruptKeys (wordCorruptFinset (S.numParties n) corrupt)
          (fun j : Fin (S.numParties n) => skList.getD j.val []))).runLogWith
        (signingSharePolicy (S.toAccountableScheme n).toScheme
          (wordCorruptFinset (S.numParties n) corrupt)
          (fun j : Fin (S.numParties n) => skList.getD j.val [])))).map
        (fun (res, log) =>
          (res, queriedHonestParties (wordCorruptFinset (S.numParties n) corrupt) res.1 log)) := by
  let N := S.numParties n
  let corruptF := wordCorruptFinset N corrupt
  let skF : Fin N → List Bool := fun j => skList.getD j.val []
  let prog := A.forge n (encStaticForgeInput (st, vk, pkc,
    List.ofFn (fun i : Fin N => corruptKeys corruptF skF i)))
  let tTypedOracle : Fin N × List Bool → StateT (List ((Fin N × List Bool) × Option (List Bool)))
      PMF (Option (List Bool)) :=
    fun q log => ProbComp.eval ((ProbOracleComp.logOracle
      (signingSharePolicy (S.toAccountableScheme n).toScheme corruptF skF) q).run log)
  have hstep := wordThresholdRun_map_state_eq S n corrupt skList prog
  have hleft : ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (wordThresholdSigningOracle S n corrupt skList)) prog).run []) =
      ProbOracleComp.runWith
        (fun req log => ProbComp.eval (wordThresholdSigningOracle S n corrupt skList req log))
        prog [] :=
    ProbOracleComp.eval_runState prog (wordThresholdSigningOracle S n corrupt skList) []
  have hright :
      ProbComp.eval (((A.toTyped S n).forge st vk pkc (corruptKeys corruptF skF)).runLogWith
        (signingSharePolicy (S.toAccountableScheme n).toScheme corruptF skF)) =
      ProbOracleComp.runWith ((thresholdShareCodec N).functionOracle tTypedOracle) prog [] := by
    rw [ProbOracleComp.runLogWith, ProbOracleComp.eval_runState]
    exact (thresholdShareCodec N).runWith_adapt tTypedOracle prog []
  rw [list_ofFn_corruptKeys_eq, hleft, hright, hstep, PMF.map_comp]
  refine congrArg (PMF.map · (ProbOracleComp.runWith _ prog [])) ?_
  funext ⟨res, log⟩
  simp only [Function.comp_def, Prod.map_apply, id_eq]
  congr 1
  ext j
  simp only [wordQueriedHonestFinset, queriedHonestParties, List.mem_toFinset,
    List.mem_filterMap]
  constructor
  · rintro ⟨⟨i, qm⟩, hx, hh⟩
    rcases hx with ⟨⟨⟨i', qm'⟩, r⟩, hmem, hmap⟩
    split_ifs at hmap with hni
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hmap)
      split_ifs at hh with hlt hq
      · obtain rfl := Option.some.inj hh
        exact ⟨((i', qm'), r), hmem, by simpa [hni] using hq.2⟩
  · rintro ⟨⟨⟨i, qm⟩, r⟩, hmem, hh⟩
    split_ifs at hh with hc
    · obtain rfl := Option.some.inj hh
      dsimp only at hc
      have hni : i.val ∉ corrupt := by simpa [mem_wordCorruptFinset] using hc.1
      refine ⟨(i.val, qm), ⟨((i, qm), r), hmem, ?_⟩, ?_⟩
      · simp [hni]
      · simp only [i.isLt, hni, not_false_eq_true, true_and, hc.2, ↓reduceDIte, ↓reduceIte,
          Fin.eta]

/-- Exact law equivalence between the word-level `wordThresholdEufCmaGame` and the typed
`thresholdEufCmaExperiment` of `S.toAccountableScheme n` and `A.toTyped S n`. -/
theorem eval_wordThresholdEufCmaGame_eq (S : WordAccountableScheme)
    (A : WordStaticForger) (n : ℕ) :
    ProbComp.eval (S.wordThresholdEufCmaGame A n) =
      ProbComp.eval
        (thresholdEufCmaExperiment (S.toAccountableScheme n).toScheme (A.toTyped S n)) := by
  have hkey : (S.toAccountableScheme n).toScheme.keyGen =
      (fun (vk, pkc, skList) =>
        (vk, pkc, fun i : Fin (S.numParties n) => skList.getD i.val [])) <$> S.keyGen n := rfl
  simp only [WordAccountableScheme.wordThresholdEufCmaGame, thresholdEufCmaExperiment,
    unforgeableExperimentOn, WordStaticForger.toTyped, hkey, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.bind_map, Function.comp_def]
  peel_binds cst keys
  rcases cst with ⟨corrupt, st⟩
  rcases keys with ⟨vk, pkc, skList⟩
  have hrun := congrArg (PMF.bind · fun (res, hq) =>
      PMF.pure (decide ((wordCorruptFinset (S.numParties n) corrupt).card + hq.card <
        S.threshold n) && S.verify n vk res.1 res.2))
    (eval_wordThresholdRun_eq S A n corrupt st vk pkc skList)
  simp only [PMF.bind_map, Function.comp_def, ProbComp.eval_pure] at hrun ⊢
  rw [hrun]
  congr 1; funext ⟨⟨m, sig⟩, log⟩
  congr 1
  dsimp only [WordAccountableScheme.toAccountableScheme, AccountableScheme.toScheme,
    freshThresholdMsg]
  have hlt : (wordCorruptFinset (S.numParties n) corrupt).card +
      (queriedHonestParties (wordCorruptFinset (S.numParties n) corrupt) m log).card <
        S.threshold n →
      (wordCorruptFinset (S.numParties n) corrupt).card < S.threshold n := by omega
  by_cases h : (wordCorruptFinset (S.numParties n) corrupt).card +
      (queriedHonestParties (wordCorruptFinset (S.numParties n) corrupt) m log).card <
        S.threshold n
  · simp [h, hlt h]
  · simp [h]

private noncomputable def victimAtGame (S : WordAccountableScheme) (replyCap : ℕ → ℕ → ℕ)
    (A : WordStaticForger) (n : ℕ) (corrupt : List ℕ) (st : List Bool) (v : ℕ) : ProbComp Bool := do
  let (vk, pkc, skList) ← S.keyGen n
  let otherKeys := (List.range (S.numParties n)).map fun i =>
    if i = v then none else some (skList.getD i [])
  let ((m, sig), log) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (wordVictimFramingOracle S n (skList.getD v [])))
    (wordToVictimFramingForge S replyCap A n
      (encStaticForgeInput (encVictimState (corrupt, st, v), vk, pkc, otherKeys)))).run []
  let tracedWin := match S.trace n vk m sig with
    | some traced => traced.contains v
    | none => false
  return !log.contains m && S.verify n vk m sig && tracedWin

private theorem victimAtStep_map_state_eq (S : WordAccountableScheme) (replyCap : ℕ → ℕ → ℕ)
    (n : ℕ) (corrupt : List ℕ) (v : Fin (S.numParties n)) (skList : List (List Bool))
    (hcap : ∀ m σ, σ ∈ (ProbComp.eval (S.signShare n (skList.getD v.val []) m)).support →
      (encSilentOption encBits (some σ)).length ≤ replyCap n m.length)
    (prog : FunctionOracleComp Unit (List Bool × List Bool)) :
    let N := S.numParties n
    let corruptF := wordCorruptFinset N corrupt
    let skF : Fin N → List Bool := fun j => skList.getD j.val []
    let otherKeysL := (List.range N).map fun i =>
      if i = v.val then none else some (skList.getD i [])
    let wOracle : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) :=
      fun req log => ProbComp.eval (wordVictimFramingOracle S n (skList.getD v.val []) req log)
    let tTypedOracle : List Bool → StateT (List (List Bool × List Bool)) PMF
        (Option (List Bool)) :=
      fun m log => PMF.map (fun σ => (some σ, log ++ [(m, σ)]))
        (ProbComp.eval (S.signShare n (skF v) m))
    let innerT : Fin N × List Bool → StateT (List (List Bool × List Bool)) PMF
        (Option (List Bool)) :=
      fun (i, m) log =>
        if i ∈ corruptF then PMF.pure (none, log)
        else if i = v then tTypedOracle m log
        else if i ≠ v then PMF.map (fun σ => (some σ, log))
          (ProbComp.eval (S.signShare n (skF i) m))
        else PMF.pure (none, log)
    let tWordOracle := (thresholdShareCodec N).functionOracle innerT
    ProbOracleComp.runWith wOracle
        (ProbOracleComp.simulate (wordToVictimFramingHandler S replyCap n corrupt v.val otherKeysL)
          prog) [] =
      (ProbOracleComp.runWith tWordOracle prog []).map (Prod.map id (List.map Prod.fst)) := by
  intro N corruptF skF otherKeysL wOracle tTypedOracle innerT tWordOracle
  rw [ProbOracleComp.runWith_simulate]
  refine (ProbOracleComp.runWith_map_state tWordOracle _ (List.map Prod.fst) ?_ prog []).symm
  intro ⟨⟨⟩, req⟩ log
  dsimp only [tWordOracle, OracleCodec.functionOracle, wordToVictimFramingHandler]
  cases hd : shareQueryDecoder.decode req with
  | none =>
    simp only [thresholdShareCodec, hd, ProbOracleComp.runWith_pure, stateT_pmf_pure, PMF.pure_map]
  | some p =>
    rcases p with ⟨i, qm⟩
    by_cases hlt : i < N
    · simp only [thresholdShareCodec, wordToVictimFramingQueryBranch, hd, hlt, ↓reduceDIte,
        show S.numParties n = N from rfl, ↓reduceIte, innerT]
      by_cases hc : i ∈ corrupt
      · have hmem : ⟨i, hlt⟩ ∈ corruptF := by simpa [corruptF] using hc
        simp only [hc, List.contains_eq_mem, decide_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          hmem, stateT_pmf_map, PMF.pure_map]
      · have hmem : ⟨i, hlt⟩ ∉ corruptF := by simpa [corruptF] using hc
        by_cases hv : i = v.val
        · have hvFin : (⟨i, hlt⟩ : Fin N) = v := Fin.ext hv
          have hvc : v.val ∉ corrupt := hv ▸ hc
          have hvf : v ∉ corruptF := hvFin ▸ hmem
          rw [hvFin]
          simp only [hv, hvc, hvf, List.contains_eq_mem, decide_false, Bool.false_eq_true,
            ↓reduceIte, runWith_norm, pmf_norm, wOracle, tTypedOracle, wordVictimFramingOracle,
            skF, stateT_pmf_map, PMF.map_comp, Function.comp_def]
          refine PMF.map_congr_on_support _ _ _ fun σ hσ => ?_
          simp only [List.take_of_length_le (hcap qm σ hσ), List.map_append, List.map_cons,
            List.map_nil]
        · have hvFin : (⟨i, hlt⟩ : Fin N) ≠ v := fun h => hv (congrArg Fin.val h)
          have hget : otherKeysL.getD i none = some (skList.getD i []) := by
            simp only [otherKeysL, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hlt, hv, ↓reduceIte, Option.map_some, Option.getD_some]
          simp only [hc, hmem, hv, hvFin, List.contains_eq_mem, decide_false, Bool.false_eq_true,
            ↓reduceIte, hget, runWith_norm, pmf_norm, ne_eq, not_false_eq_true, skF, stateT_pmf_map,
            PMF.map_comp, Function.comp_def]
    · simp only [thresholdShareCodec, wordToVictimFramingQueryBranch, hd, hlt, ↓reduceDIte,
        show S.numParties n = N from rfl, ↓reduceIte, ProbOracleComp.runWith_pure, stateT_pmf_pure,
        PMF.pure_map]

private theorem eval_toVictimFramingForge_runLog (S : WordAccountableScheme) (A : WordStaticForger)
    (n : ℕ) [hnon : Nonempty (Fin (S.numParties n))] (corrupt : List ℕ) (st : List Bool)
    (v : Fin (S.numParties n)) (vk pkc : List Bool) (skList : List (List Bool)) :
    let N := S.numParties n
    let corruptF := wordCorruptFinset N corrupt
    let skF : Fin N → List Bool := fun j => skList.getD j.val []
    let prog := A.forge n (encStaticForgeInput (st, vk, pkc,
      List.ofFn (fun i : Fin N =>
        if i ∈ corruptF then corruptKeys (Finset.univ.erase v) skF i else none)))
    let tTypedOracle : List Bool → StateT (List (List Bool × List Bool)) PMF
        (Option (List Bool)) :=
      fun m log => PMF.map (fun σ => (some σ, log ++ [(m, σ)]))
        (ProbComp.eval (S.signShare n (skF v) m))
    let innerT : Fin N × List Bool → StateT (List (List Bool × List Bool)) PMF
        (Option (List Bool)) :=
      fun (i, m) log =>
        if i ∈ corruptF then PMF.pure (none, log)
        else if i = v then tTypedOracle m log
        else if i ≠ v then PMF.map (fun σ => (some σ, log))
          (ProbComp.eval (S.signShare n (skF i) m))
        else PMF.pure (none, log)
    ProbComp.eval (((toVictimFraming (S.toAccountableScheme n).toScheme
        (A.toTyped S n)).forge (corruptF, st, v) vk pkc
        (corruptKeys (Finset.univ.erase v) skF)).runLog
        ((S.toAccountableScheme n).signShare (skF v))) =
      ProbOracleComp.runWith ((thresholdShareCodec N).functionOracle innerT) prog [] := by
  intro N corruptF skF prog tTypedOracle innerT
  unfold ProbOracleComp.runLog
  rw [ProbOracleComp.eval_runState]
  dsimp only [toVictimFraming, WordStaticForger.toTyped]
  rw [ProbOracleComp.runWith_simulate, (thresholdShareCodec N).runWith_adapt]
  congr 1; funext q stLog
  rcases q with ⟨⟨⟩, req⟩
  dsimp only [OracleCodec.functionOracle]
  cases (thresholdShareCodec N).decodeQuery ((), req) with
  | none =>
    simp only [stateT_pmf_pure]
  | some p =>
    rcases p with ⟨i, qm⟩
    by_cases hc : i ∈ corruptF
    · simp only [innerT, hc, ↓reduceIte, ProbOracleComp.runWith_pure, stateT_pmf_map, PMF.pure_map]
    · by_cases hv : i = v
      · have hvc : v ∉ corruptF := hv ▸ hc
        simp only [innerT, tTypedOracle, hvc, hv, ↓reduceIte, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, WordAccountableScheme.toAccountableScheme, stateT_pmf_map,
          ProbComp.eval_map, Prod.map_apply, id_eq, PMF.map_comp, Function.comp_def]
      · simp only [innerT, hc, hv, ↓reduceIte, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_sample, corruptKeys, Finset.mem_erase, ne_eq, not_false_eq_true,
          Finset.mem_univ, and_self, WordAccountableScheme.toAccountableScheme, stateT_pmf_map,
          PMF.map_comp, Function.comp_def]
        rfl

private theorem eval_wordVictimFramingAt_eq_typed (S : WordAccountableScheme)
    (replyCap : ℕ → ℕ → ℕ) (A : WordStaticForger) (n : ℕ)
    [hnon : Nonempty (Fin (S.numParties n))]
    (hcap : ∀ vk pkc skList, (vk, pkc, skList) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ v : Fin (S.numParties n), ∀ m σ,
        σ ∈ (ProbComp.eval (S.signShare n (skList.getD v.val []) m)).support →
        (encSilentOption encBits (some σ)).length ≤ replyCap n m.length)
    (corrupt : List ℕ) (st : List Bool) (v : Fin (S.numParties n)) :
    ProbComp.eval (victimAtGame S replyCap A n corrupt st v.val) =
      ProbComp.eval (do
        let (vk, pkc, sk) ← (S.toAccountableScheme n).keyGen
        let ((m, sig), log) ← ((toVictimFraming (S.toAccountableScheme n).toScheme
          (A.toTyped S n)).forge (wordCorruptFinset (S.numParties n) corrupt, st, v) vk pkc
          (corruptKeys (Finset.univ.erase v) sk)).runLog
          ((S.toAccountableScheme n).signShare (sk v))
        return victimFramingWin (S.toAccountableScheme n) v vk m sig log) := by
  let N := S.numParties n
  let corruptF := wordCorruptFinset N corrupt
  have hkey : (S.toAccountableScheme n).keyGen =
      (fun (vk, pkc, skList) =>
        (vk, pkc, fun i : Fin (S.numParties n) => skList.getD i.val [])) <$> S.keyGen n := rfl
  simp only [victimAtGame, hkey, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨vk, pkc, skList⟩ hkeys => ?_
  let skF : Fin N → List Bool := fun j => skList.getD j.val []
  let otherKeysL := (List.range N).map fun i => if i = v.val then none else some (skList.getD i [])
  let prog := A.forge n (encStaticForgeInput (st, vk, pkc,
    List.ofFn (fun i : Fin N =>
      if i ∈ corruptF then corruptKeys (Finset.univ.erase v) skF i else none)))
  have hstep := victimAtStep_map_state_eq S replyCap n corrupt v skList
    (hcap vk pkc skList hkeys v) prog
  have hleft : ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (wordVictimFramingOracle S n (skList.getD v.val [])))
      (wordToVictimFramingForge S replyCap A n
        (encStaticForgeInput (encVictimState (corrupt, st, v.val), vk, pkc, otherKeysL)))).run []) =
      ProbOracleComp.runWith
        (fun req log => ProbComp.eval (wordVictimFramingOracle S n (skList.getD v.val []) req log))
        (ProbOracleComp.simulate (wordToVictimFramingHandler S replyCap n corrupt v.val otherKeysL)
          prog) [] := by
    rw [wordToVictimFramingForge, decStaticForgeInput.decode_enc]
    dsimp only
    rw [decVictimState.decode_enc]
    dsimp only [wordToVictimFramingSimulate]
    have hcor : (fun i : Fin N => if i ∈ corruptF then (if i ≠ v then some (skF i) else none)
        else none) = fun i : Fin N =>
        if i ∈ corruptF then corruptKeys (Finset.univ.erase v) skF i else none := by
      funext i; simp [corruptKeys]
    rw [list_ofFn_victimOtherKeys_eq, hcor]
    exact ProbOracleComp.eval_runState _ _ []
  have hright := eval_toVictimFramingForge_runLog S A n corrupt st v vk pkc skList
  rw [hleft, hright, hstep, PMF.bind_map]
  simp only [ProbComp.eval_pure]
  congr 1; funext ⟨⟨m, sig⟩, log⟩
  simp only [Function.comp_def, Prod.map_apply, id_eq, victimFramingWin,
    WordAccountableScheme.toAccountableScheme, List.contains_eq_mem]
  have hlog : (m ∈ log.map Prod.fst) ↔ ∃ a ∈ log, a.1 = m := by simp only [List.mem_map]
  cases S.trace n vk m sig with
  | none => simp [hlog]
  | some traced => simp [hlog, Bool.and_comm, Bool.and_assoc]

private theorem eval_wordVictimFramingGame_wordToVictimFraming (S : WordAccountableScheme)
    (replyCap : ℕ → ℕ → ℕ) (A : WordStaticForger) (n : ℕ) :
    let gameAt (k : ℕ) : Game :=
      if k < S.numParties n then
        (ProbComp.eval (A.choose n)).bind fun (corrupt, st) =>
          ProbComp.eval (victimAtGame S replyCap A n corrupt st k)
      else PMF.pure false
    ProbComp.eval (S.wordVictimFramingGame (wordToVictimFraming S replyCap A) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (S.numParties n)))).bind fun k => gameAt k.val := by
  intro gameAt
  have hguard := ProbComp.eval_bind_sampleDyadicIndex_guard (A.choose n) (S.numParties n)
    (fun k (corrupt, st) => victimAtGame S replyCap A n corrupt st k) false
  have hL : ProbComp.eval (S.wordVictimFramingGame (wordToVictimFraming S replyCap A) n) =
      ProbComp.eval (do
        let (corrupt, st) ← A.choose n
        let v ← ProbComp.sampleDyadicIndex (S.numParties n)
        if v < S.numParties n then victimAtGame S replyCap A n corrupt st v else pure false) := by
    simp [WordAccountableScheme.wordVictimFramingGame, wordToVictimFraming, victimAtGame,
      bind_assoc]
  rw [hL, hguard]
  congr 1; funext k
  by_cases hk : k.val < S.numParties n <;> simp [gameAt, hk]

/-- Exact concrete identity linking the certified word reduction `wordToVictimFraming` (`dyadicSize`
padded uniform sampling and `replyCap` victim-oracle truncation) to the typed reduction
`toVictimFraming` (exact `Fintype.card Party` uniform sampling) whenever supported encoded signing
shares fit within `replyCap n m.length`. -/
theorem succProbability_wordVictimFraming_eq_mul_toVictimFraming
    (S : WordAccountableScheme) (replyCap : ℕ → ℕ → ℕ) (A : WordStaticForger) (n : ℕ)
    [hnon : Nonempty (Fin (S.numParties n))]
    (hcap : ∀ vk pkc skList, (vk, pkc, skList) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ v : Fin (S.numParties n), ∀ m σ,
        σ ∈ (ProbComp.eval (S.signShare n (skList.getD v.val []) m)).support →
        (encSilentOption encBits (some σ)).length ≤ replyCap n m.length) :
    (dyadicSize (S.numParties n) : ℝ) *
      (S.wordVictimFramingGame (wordToVictimFraming S replyCap A) n).succProbability =
    (S.numParties n : ℝ) *
      (victimFramingExperiment (S.toAccountableScheme n)
        (toVictimFraming (S.toAccountableScheme n).toScheme (A.toTyped S n))).succProbability := by
  have hpos : 0 < S.numParties n := Fin.pos_iff_nonempty.mpr hnon
  let N := S.numParties n
  have hne : NeZero N := ⟨hpos.ne'⟩
  let gameAt (k : ℕ) : Game :=
    if k < N then
      (ProbComp.eval (A.choose n)).bind fun (corrupt, st) =>
        ProbComp.eval (victimAtGame S replyCap A n corrupt st k)
    else PMF.pure false
  have htyped : ProbComp.eval (victimFramingExperiment (S.toAccountableScheme n)
      (toVictimFraming (S.toAccountableScheme n).toScheme (A.toTyped S n))) =
      (PMF.uniformOfFintype (Fin N)).bind fun k => gameAt k.val := by
    simp only [victimFramingExperiment, toVictimFraming, WordStaticForger.toTyped,
      ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def,
      ProbComp.eval_uniform, bind_assoc]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin N))) (funext fun v => ?_)
    have hvlt : v.val < N := v.isLt
    simp only [gameAt, hvlt, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
    congr 1; funext ⟨corrupt, st⟩
    dsimp only
    simpa only [ProbComp.eval_bind, ProbComp.eval_pure, toVictimFraming,
      WordStaticForger.toTyped] using
      (eval_wordVictimFramingAt_eq_typed S replyCap A n hcap corrupt st v).symm
  have hsum (d : ℕ) [NeZero d] (hle : N ≤ d) :
      (d : ℝ) * Game.succProbability ((PMF.uniformOfFintype (Fin d)).bind fun k => gameAt k.val) =
        ∑ k ∈ Finset.range N, (Game.succProbability (gameAt k) : ℝ) := by
    rw [Game.succProbability_uniform]
    simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin]
    rw [mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne d : (d : ℝ) ≠ 0),
      Fin.sum_univ_eq_sum_range (fun k => (Game.succProbability (gameAt k) : ℝ)),
      ← Finset.sum_range_add_sum_Ico _ hle,
      Finset.sum_eq_zero (s := Finset.Ico N d) fun k hk => by
        simp [gameAt, Nat.not_lt.mpr (Finset.mem_Ico.mp hk).1, Game.succProbability],
      add_zero]
  simp only [Experiment.succProbability]
  rw [eval_wordVictimFramingGame_wordToVictimFraming, htyped,
    hsum (dyadicSize N) (lt_dyadicSize N).le, hsum N le_rfl]

/-- Concrete threshold unforgeability bound for the certified word reduction
`wordToVictimFraming`. -/
theorem succProbability_wordThresholdEufCma_le_dyadic_mul (S : WordAccountableScheme)
    {replyCap : ℕ → ℕ → ℕ} {n : ℕ} (hpos : 0 < S.numParties n)
    (hsound : (S.toAccountableScheme n).TraceSound)
    (hcap : ∀ vk pkc skList, (vk, pkc, skList) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ v : Fin (S.numParties n), ∀ m σ,
        σ ∈ (ProbComp.eval (S.signShare n (skList.getD v.val []) m)).support →
        (encSilentOption encBits (some σ)).length ≤ replyCap n m.length)
    (A : WordStaticForger) :
    (S.wordThresholdEufCmaGame A n).succProbability ≤
      (dyadicSize (S.numParties n) : ℝ≥0) *
        (S.wordVictimFramingGame (wordToVictimFraming S replyCap A) n).succProbability := by
  have : Nonempty (Fin (S.numParties n)) := Fin.pos_iff_nonempty.mp hpos
  have heq : (S.wordThresholdEufCmaGame A n).succProbability =
      (thresholdEufCmaExperiment (S.toAccountableScheme n).toScheme
        (A.toTyped S n)).succProbability := by
    simp [Experiment.succProbability, Game.succProbability, eval_wordThresholdEufCmaGame_eq]
  have hle := succProbability_thresholdEufCma_le_card_mul (S.toAccountableScheme n) hsound
    (A.toTyped S n)
  have hscale := succProbability_wordVictimFraming_eq_mul_toVictimFraming S replyCap A n hcap
  have hreal : ((S.wordThresholdEufCmaGame A n).succProbability : ℝ) ≤
      (dyadicSize (S.numParties n) : ℝ) *
        ((S.wordVictimFramingGame (wordToVictimFraming S replyCap A) n).succProbability : ℝ) := by
    calc ((S.wordThresholdEufCmaGame A n).succProbability : ℝ)
        = ((thresholdEufCmaExperiment (S.toAccountableScheme n).toScheme
            (A.toTyped S n)).succProbability : ℝ) := by exact_mod_cast heq
      _ ≤ (S.numParties n : ℝ) * ((victimFramingExperiment (S.toAccountableScheme n)
            (toVictimFraming (S.toAccountableScheme n).toScheme
              (A.toTyped S n))).succProbability : ℝ) := by
          simpa [Fintype.card_fin] using (NNReal.coe_le_coe.mpr hle)
      _ = (dyadicSize (S.numParties n) : ℝ) *
            ((S.wordVictimFramingGame (wordToVictimFraming S replyCap A) n).succProbability : ℝ) :=
          hscale.symm
  exact_mod_cast hreal

private theorem exists_signShare_replyCap {S : WordAccountableScheme}
    (hkey : IsPPTOn encUnary (encProd encBits (encProd encBits (encList encBits))) S.keyGen)
    (hsign : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      fun p => S.signShare p.1 p.2.1 p.2.2) :
    ∃ replyCap : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => replyCap p.1 p.2)
        (encProd encUnary encUnary) encUnary ∧
      ∀ n vk pkc skList, (vk, pkc, skList) ∈ (ProbComp.eval (S.keyGen n)).support →
        ∀ i m σ, σ ∈ (ProbComp.eval (S.signShare n (skList.getD i []) m)).support →
          (encSilentOption encBits (some σ)).length ≤ replyCap n m.length := by
  obtain ⟨ck, dk, hklen⟩ := hkey.length_le
  obtain ⟨cs, ds, hslen⟩ := hsign.length_le
  let replyCap : ℕ → ℕ → ℕ :=
    fun n mLen => cs * (2 * n + 2 * (ck * (n + 1) ^ dk) + mLen + 6) ^ ds + 1
  refine ⟨replyCap, by realize_ppt [replyCap], fun n vk pkc skList hkeys i m σ hσ => ?_⟩
  have hk := hklen n (vk, pkc, skList) hkeys
  rw [encUnary_apply, List.length_replicate] at hk
  have hk' : (encList encBits skList).length ≤ ck * (n + 1) ^ dk := by
    have hsub : (encList encBits skList).length ≤
        (encProd encBits (encProd encBits (encList encBits)) (vk, pkc, skList)).length := by
      enc_len
    exact hsub.trans hk
  have hsk : (skList.getD i []).length ≤ ck * (n + 1) ^ dk := by
    have hel : (skList.getD i []).length ≤ (encList encBits skList).length := by
      rcases lt_or_ge i skList.length with hi | hi
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact length_le_encList_of_mem encBits (List.getElem_mem hi)
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
    exact hel.trans hk'
  have hs := hslen (n, skList.getD i [], m) σ hσ
  have hlen : (encProd encUnary (encProd encBits encBits) (n, skList.getD i [], m)).length + 1 ≤
      2 * n + 2 * (ck * (n + 1) ^ dk) + m.length + 6 := by
    enc_len
  have hbound := Nat.mul_le_mul_left cs (Nat.pow_le_pow_left hlen ds)
  simp only [encSilentOption_some, List.length_cons, encBits_apply]
  exact Nat.succ_le_succ (hs.trans hbound)

/-- **Asymptotic Attack Game 22.3 → Attack Game 22.9 threshold unforgeability** for a word-level
accountable threshold signature family: if `S` satisfies `TraceSound` at every parameter,
`S.numParties` is unary polynomial time with `0 < S.numParties n`, `S.keyGen` and `S.signShare`
are uniform strict PPT, and `S` is `WordAccountableScheme.VictimFramingSecure` against uniform
strict-PPT victim-framing adversaries, then `S` satisfies
`WordAccountableScheme.ThresholdStaticEUFCMA`. -/
theorem WordAccountableScheme.VictimFramingSecure.thresholdStaticEUFCMA
    {S : WordAccountableScheme} (hpos : ∀ n, 0 < S.numParties n)
    (hN : ComputableInPolyTime S.numParties encUnary encUnary)
    (hkey : IsPPTOn encUnary (encProd encBits (encProd encBits (encList encBits))) S.keyGen)
    (hsign : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      fun p => S.signShare p.1 p.2.1 p.2.2)
    (hsound : ∀ n, (S.toAccountableScheme n).TraceSound)
    (hsec : S.VictimFramingSecure) :
    S.ThresholdStaticEUFCMA := by
  obtain ⟨replyCap, hcapPoly, hcapLe⟩ := exists_signShare_replyCap hkey hsign
  intro A hA
  have hB := hsec (wordToVictimFraming S replyCap A)
    (isPPT_wordToVictimFraming hN hcapPoly hsign hA)
  obtain ⟨c, d, hNbnd⟩ := hN.polyBounded_length.exists_le
  have hpoly : PolynomiallyBounded (fun n => dyadicSize (S.numParties n)) := by
    rw [polynomiallyBounded_iff_le]
    refine ⟨2 * c + 2, d, fun n => ?_⟩
    have hlen : S.numParties n ≤ c * (n + 1) ^ d := by
      simpa only [encUnary_apply, List.length_replicate] using hNbnd n
    have hpow : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    have hdy := dyadicSize_le (S.numParties n)
    calc dyadicSize (S.numParties n) ≤ 2 * (S.numParties n + 1) := hdy
      _ ≤ 2 * (c * (n + 1) ^ d + 1) := by gcongr
      _ ≤ (2 * c + 2) * (n + 1) ^ d := by
          rw [mul_add]
          nlinarith
  have hmul : Negligible (fun n => (dyadicSize (S.numParties n) : ℝ≥0) *
      Game.advantage
        (ProbComp.eval (S.wordVictimFramingGame (wordToVictimFraming S replyCap A) n))
        (PMF.pure false)) :=
    hB.polynomiallyBounded_mul hpoly
  refine negligible_of_le hmul fun n => ?_
  simpa only [Game.advantage_pure_false, Experiment.succProbability] using
    succProbability_wordThresholdEufCma_le_dyadic_mul S (hpos n) (hsound n)
      (fun vk pkc skList hkeys v m σ hσ => hcapLe n vk pkc skList hkeys v.val m σ hσ) A

end SoundnessBridge

end Cslib.Crypto.Protocols.Threshold.Signature
