/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.FROST.Equivocation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Native two-pass forking discrete-logarithm adversary for word-level FROST

This module constructs the explicit strict-PPT two-pass forking discrete-logarithm adversary
(`frostDiscreteLogAdversary`) for the single-round, non-concurrent, trusted-dealer word-level FROST
EUF-CMA reduction (`CslibFrontier.Crypto.Computational.FROST.Security`).

All pass records (`FROSTForkTag`, `FROSTSimBundle`, `FROSTForkBanks`, `FROSTForkState`,
`FROSTForkStatic`, `FROSTBindAcc`, `FROSTForkResult`, `FROSTForkCaller`) are defined as structures
with `enc_structure` encodings, mirroring
`CslibFrontier/Crypto/Computational/SchnorrSignature/ForkPass.lean`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.FROSTForkTag`, `FROSTForkEntry`, `FROSTSimBundle`,
  `FROSTForkBanks`, `FROSTForkState`, `FROSTForkStatic`, `FROSTBindAcc`, `FROSTForkResult`,
  `FROSTForkCaller`, `FROSTBindPar`: native forking pass records and `enc_structure` encodings.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostSampleSimBundle`, `frostROLookupWord`, `frostROStep`,
  `frostBindStep`, `frostBindFold`, `frostForkSignCore`, `frostForkStep`, `frostForkRun`,
  `frostForkFinal`, `frostForkPass`, `frostForkOutput`: native pass operations.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostDiscreteLogAdversary`: native two-pass forking
  discrete-logarithm adversary built from a `FROSTForger`'s saved-coin replay machine.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_frostDiscreteLogAdversary`: strict uniform PPT
  certificate for `frostDiscreteLogAdversary`.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostForkOutput_cast_eq_of_encodeSchnorrVerify`: discrete
  logarithm extraction correctness from two forked verifying passes.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.FROST
open scoped ENNReal NNReal

/-! ### 1. Native forking pass structures and encodings -/

/-- Tag recording whether a random-oracle table entry came from the fresh answer bank (`isAnswer =
true`) or a simulated signing bundle (`isAnswer = false`), together with its bank index. -/
structure FROSTForkTag where
  /-- `true` for a fresh random-oracle answer bank entry, `false` for a simulated signing entry. -/
  isAnswer : Bool
  /-- Index into `banks.answers` (when `isAnswer = true`) or `banks.simBundles` (`false`). -/
  index : ℕ
  deriving DecidableEq

/-- Framing encoding of `FROSTForkTag`. -/
enc_structure encFROSTForkTag : FROSTForkTag where
  isAnswer : encBool, index : encUnary

/-- Entry `(queryWord, tag)` of the native random-oracle table. -/
abbrev FROSTForkEntry := List Bool × FROSTForkTag

/-- Framing encoding of `FROSTForkEntry`. -/
abbrev encFROSTForkEntry : FROSTForkEntry ↪ List Bool :=
  encProd encBits encFROSTForkTag

/-- Presampled simulated signing bundle `(challenge, nonces)`. -/
structure FROSTSimBundle where
  /-- Presampled `width`-bit signature challenge word `c`. -/
  challenge : List Bool
  /-- Presampled `(u_i, e_i)` nonce pairs for honest signers in the session. -/
  nonces : List (ℕ × ℕ)

/-- Framing encoding of `FROSTSimBundle`. -/
enc_structure encFROSTSimBundle : FROSTSimBundle where
  challenge : encBits, nonces : (encList (encProd encNat encNat))

/-- Presampled random-oracle answer bank and simulated signing bundles for one forking pass. -/
structure FROSTForkBanks where
  /-- Fresh random-oracle answer words consumed on cache misses. -/
  answers : List (List Bool)
  /-- Presampled simulated signing bundles consumed on valid signing calls. -/
  simBundles : List FROSTSimBundle

/-- Framing encoding of `FROSTForkBanks`. -/
enc_structure encFROSTForkBanks : FROSTForkBanks where
  answers : (encList encBits), simBundles : (encList encFROSTSimBundle)

/-- Mutable state of one native FROST forking pass. -/
structure FROSTForkState where
  /-- Random-oracle table mapping query words to bank tags, newest entry first. -/
  roCache : List FROSTForkEntry
  /-- Messages passed to valid signing calls, newest first. -/
  signedMsgs : List (List Bool)
  /-- Next unused index in `banks.answers`. -/
  nextIdx : ℕ
  /-- Next unused index in `banks.simBundles`. -/
  simIdx : ℕ

/-- Framing encoding of `FROSTForkState`. -/
enc_structure encFROSTForkState : FROSTForkState where
  roCache : (encList encFROSTForkEntry), signedMsgs : (encList encBits),
  nextIdx : encUnary, simIdx : encUnary

/-- Static group, key, and static-corruption parameters fixed across a native forking pass. -/
structure FROSTForkStatic (F : PrimeOrderGroupFamily) where
  /-- Group description `d`. -/
  desc : F.Desc
  /-- Number of parties. -/
  parties : ℕ
  /-- Minimum signing quorum threshold. -/
  threshold : ℕ
  /-- Random-oracle output width in bits. -/
  width : ℕ
  /-- Encoded group public key `pk`. -/
  pk : List Bool
  /-- Encoded verification shares `[vk_0, …, vk_{parties - 1}]`. -/
  vks : List (List Bool)
  /-- Statically corrupted party indices. -/
  corrupt : List ℕ

/-- Framing encoding of `FROSTForkStatic`. -/
enc_structure encFROSTForkStatic (F : PrimeOrderGroupFamily) : FROSTForkStatic F where
  desc : F.encDesc, parties : encUnary, threshold : encUnary, width : encUnary,
  pk : encBits, vks : (encList encBits), corrupt : (encList encNat)

/-- Accumulator returned by `frostBindFold` when answering all `H_bind` queries for a quorum. -/
structure FROSTBindAcc where
  /-- Binding-factor words (reversed during the fold, in quorum order on return). -/
  rhos : List (List Bool)
  /-- New random-oracle table entries added during the bind queries, newest first. -/
  added : List FROSTForkEntry
  /-- Updated next unused index in `banks.answers`. -/
  nextIdx : ℕ

/-- Framing encoding of `FROSTBindAcc`. -/
enc_structure encFROSTBindAcc : FROSTBindAcc where
  rhos : (encList encBits), added : (encList encFROSTForkEntry), nextIdx : encUnary

/-- Output of one native FROST forking pass: 1-based fork index (`0` on failure), challenge word,
and Schnorr response word. -/
structure FROSTForkResult where
  /-- `0` on failure, or `j + 1` for a forgery whose challenge came from answer bank index `j`. -/
  forkIndex : ℕ
  /-- Challenge word `c` from the forgery verification. -/
  challenge : List Bool
  /-- Schnorr response word `z` from the forgery. -/
  response : List Bool

/-- Framing encoding of `FROSTForkResult`. -/
enc_structure encFROSTForkResult : FROSTForkResult where
  forkIndex : encUnary, challenge : encBits, response : encBits

/-- Full input handed to one native FROST forking replay pass (`frostForkRun`). -/
structure FROSTForkCaller (F : PrimeOrderGroupFamily) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Encoded Stage-2 input `encFROSTForgeInput ...`. -/
  forgeIn : List Bool
  /-- Presampled random coin tape for the replay machine. -/
  coins : List Bool
  /-- Static group, key, and corruption parameters. -/
  static : FROSTForkStatic F
  /-- Presampled random-oracle answer bank and simulated signing bundles. -/
  banks : FROSTForkBanks

/-- Framing encoding of `FROSTForkCaller`. -/
enc_structure encFROSTForkCaller (F : PrimeOrderGroupFamily) : FROSTForkCaller F where
  secParam : encUnary, forgeIn : encBits, coins : encBits,
  static : (encFROSTForkStatic F), banks : encFROSTForkBanks

/-- Parameters fixed across a single `frostBindFold` pass. -/
structure FROSTBindPar (F : PrimeOrderGroupFamily) where
  /-- Group description `d`. -/
  desc : F.Desc
  /-- Encoded group public key `pk`. -/
  pk : List Bool
  /-- Message word to sign. -/
  msg : List Bool
  /-- Round-1 commitment list `B`. -/
  commitsB : List (ℕ × FROSTCommitWord)
  /-- Presampled random-oracle answer bank and simulated signing bundles. -/
  banks : FROSTForkBanks
  /-- Existing random-oracle cache before this fold. -/
  roCache : List FROSTForkEntry
  /-- Maximum number of binding factors to collect (`quorum.length`). -/
  maxRhos : ℕ

/-- Framing encoding of `FROSTBindPar`. -/
enc_structure encFROSTBindPar (F : PrimeOrderGroupFamily) : FROSTBindPar F where
  desc : F.encDesc, pk : encBits, msg : encBits, commitsB : encFROSTCommitMap,
  banks : encFROSTForkBanks, roCache : (encList encFROSTForkEntry), maxRhos : encUnary

/-- Context for one native signing-oracle step. -/
private structure FROSTForkSignCtx (F : PrimeOrderGroupFamily) where
  static : FROSTForkStatic F
  banks : FROSTForkBanks
  reqWord : List Bool
  state : FROSTForkState

private enc_structure encFROSTForkSignCtx (F : PrimeOrderGroupFamily) : FROSTForkSignCtx F where
  static : (encFROSTForkStatic F), banks : encFROSTForkBanks, reqWord : encBits,
  state : encFROSTForkState

/-- Input for the polynomial length bound on binding query payloads. -/
private structure FROSTPtsPolyInput (F : PrimeOrderGroupFamily) where
  static : FROSTForkStatic F
  reqWord : List Bool
  bundle : FROSTSimBundle

private enc_structure encFROSTPtsPolyInput (F : PrimeOrderGroupFamily) :
    FROSTPtsPolyInput F where
  static : (encFROSTForkStatic F), reqWord : encBits, bundle : encFROSTSimBundle

/-- Input for the polynomial length bound on signature query payloads. -/
private structure FROSTSigPolyInput (F : PrimeOrderGroupFamily) where
  pts : FROSTPtsPolyInput F
  rhoBits : List (List Bool)

private enc_structure encFROSTSigPolyInput (F : PrimeOrderGroupFamily) :
    FROSTSigPolyInput F where
  pts : (encFROSTPtsPolyInput F), rhoBits : (encList encBits)

/-- Input for `frostForkFinal`. -/
private structure FROSTForkFinalInput (F : PrimeOrderGroupFamily) where
  desc : F.Desc
  pk : List Bool
  banks : FROSTForkBanks
  outWord : List Bool
  state : FROSTForkState

private enc_structure encFROSTForkFinalInput (F : PrimeOrderGroupFamily) :
    FROSTForkFinalInput F where
  desc : F.encDesc, pk : encBits, banks : encFROSTForkBanks, outWord : encBits,
  state : encFROSTForkState

/-- Input for `frostForkOutput`. -/
private structure FROSTForkOutInput (F : PrimeOrderGroupFamily) where
  desc : F.Desc
  answers : List (List Bool)
  answers' : List (List Bool)
  res₁ : FROSTForkResult
  res₂ : FROSTForkResult

private enc_structure encFROSTForkOutInput (F : PrimeOrderGroupFamily) :
    FROSTForkOutInput F where
  desc : F.encDesc, answers : (encList encBits), answers' : (encList encBits),
  res₁ : encFROSTForkResult, res₂ : encFROSTForkResult

/-- Stage-1 state passed into the valid-corruption branch of `frostDiscreteLogAdversary`. -/
private structure FROSTDLStage1 (F : PrimeOrderGroupFamily) where
  secParam : ℕ
  desc : F.Desc
  pk : List Bool
  corrupt : List ℕ
  st1 : List Bool

private enc_structure encFROSTDLStage1 (F : PrimeOrderGroupFamily) : FROSTDLStage1 F where
  secParam : encUnary, desc : F.encDesc, pk : encBits, corrupt : (encList encNat), st1 : encBits

/-- Presampled values held across the simulated bundle draw and both forking passes. -/
private structure FROSTDLPassSetup (F : PrimeOrderGroupFamily) where
  stage1 : FROSTDLStage1 F
  rawShares : List ℕ
  coins : List Bool
  answers : List (List Bool)
  answers' : List (List Bool)

private enc_structure encFROSTDLPassSetup (F : PrimeOrderGroupFamily) :
    FROSTDLPassSetup F where
  stage1 : (encFROSTDLStage1 F), rawShares : (encList encNat), coins : encBits,
  answers : (encList encBits), answers' : (encList encBits)

/-! ### 2. Native bundle sampling, random-oracle table, and binding fold -/

variable (F : PrimeOrderGroupFamily)

/-- Sample one simulated signing bundle `(cBits, pairs)` with `width` challenge bits and `parties`
pairs of exponents modulo `F.order d`. -/
@[expose] noncomputable def frostSampleSimBundle (n : ℕ) (d : F.Desc)
    (parties width : ℕ) : ProbComp FROSTSimBundle := do
  let cBits ← BitString.sampleList width
  let pairs ← OracleComp.replicate parties do
    let uN ← F.sampleExp n d
    let eN ← F.sampleExp n d
    return (uN % F.order d, eN % F.order d)
  return ⟨cBits, pairs⟩

private theorem isPPTOn_frostSampleSimBundle :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary)))
      encFROSTSimBundle
      (fun x : ℕ × F.Desc × ℕ × ℕ =>
        F.frostSampleSimBundle x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let E := encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))
  have hc : IsPPTOn E encBits fun x : ℕ × F.Desc × ℕ × ℕ => BitString.sampleList x.2.2.2 :=
    ComputableInPolyTime.sampleList (by fun_prop)
  have hpair : IsPPTOn E (encProd encNat encNat) fun x : ℕ × F.Desc × ℕ × ℕ => do
      let uN ← F.sampleExp x.1 x.2.1
      let eN ← F.sampleExp x.1 x.2.1
      return (uN % F.order x.2.1, eN % F.order x.2.1) := by
    have hse₁ : IsPPTOn E encNat fun x : ℕ × F.Desc × ℕ × ℕ => F.sampleExp x.1 x.2.1 :=
      F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
    have hse₂ : IsPPTOn (encProd E encNat) encNat
        fun y : (ℕ × F.Desc × ℕ × ℕ) × ℕ => F.sampleExp y.1.1 y.1.2.1 :=
      F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
    have hq : ComputableInPolyTime
        (fun y : ((ℕ × F.Desc × ℕ × ℕ) × ℕ) × ℕ => F.order y.1.1.2.1)
        (encProd (encProd E encNat) encNat) encNat :=
      F.computableInPolyTime_order.comp (by fun_prop)
    have hm₁ : ComputableInPolyTime
        (fun y : ((ℕ × F.Desc × ℕ × ℕ) × ℕ) × ℕ => y.1.2 % F.order y.1.1.2.1)
        (encProd (encProd E encNat) encNat) encNat :=
      ComputableInPolyTime.binary_mod' (by fun_prop) hq
    have hm₂ : ComputableInPolyTime
        (fun y : ((ℕ × F.Desc × ℕ × ℕ) × ℕ) × ℕ => y.2 % F.order y.1.1.2.1)
        (encProd (encProd E encNat) encNat) encNat :=
      ComputableInPolyTime.binary_mod' (by fun_prop) hq
    realize_ppt
  have hpairs : IsPPTOn (encProd E encBits) (encList (encProd encNat encNat))
      (fun y : (ℕ × F.Desc × ℕ × ℕ) × List Bool =>
        OracleComp.replicate y.1.2.2.1 do
          let uN ← F.sampleExp y.1.1 y.1.2.1
          let eN ← F.sampleExp y.1.1 y.1.2.1
          return (uN % F.order y.1.2.1, eN % F.order y.1.2.1)) :=
    (IsPPTOn.replicate hpair (show ComputableInPolyTime
      (fun x : ℕ × F.Desc × ℕ × ℕ => x.2.2.1) E encUnary by fun_prop)).preprocess
      (show ComputableInPolyTime (fun y : (ℕ × F.Desc × ℕ × ℕ) × List Bool => y.1)
        (encProd E encBits) E by fun_prop)
  unfold frostSampleSimBundle
  refine hc.bind_with (hpairs.bind_with ?_)
  exact (show ComputableInPolyTime
      (fun z : ((ℕ × F.Desc × ℕ × ℕ) × List Bool) × List (ℕ × ℕ) =>
        FROSTSimBundle.mk z.1.2 z.2)
      (encProd (encProd E encBits) (encList (encProd encNat encNat)))
      encFROSTSimBundle by fun_prop).isPPTOn

/-- Look up the random-oracle word indexed by `tag` in `banks`. -/
@[expose] def frostROLookupWord (banks : FROSTForkBanks) (tag : FROSTForkTag) : List Bool :=
  if tag.isAnswer then banks.answers.getD tag.index []
  else (banks.simBundles.getD tag.index ⟨[], []⟩).challenge

@[fun_prop]
private theorem computableInPolyTime_frostROLookupWord :
    ComputableInPolyTime (fun x : FROSTForkBanks × FROSTForkTag => frostROLookupWord x.1 x.2)
      (encProd encFROSTForkBanks encFROSTForkTag) encBits := by
  have ha : ComputableInPolyTime
      (fun x : FROSTForkBanks × FROSTForkTag => x.1.answers.getD x.2.index [])
      (encProd encFROSTForkBanks encFROSTForkTag) encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
  have hb : ComputableInPolyTime
      (fun x : FROSTForkBanks × FROSTForkTag =>
        (x.1.simBundles.getD x.2.index ⟨[], []⟩).challenge)
      (encProd encFROSTForkBanks encFROSTForkTag) encBits := by
    have hget : ComputableInPolyTime
        (fun x : FROSTForkBanks × FROSTForkTag => x.1.simBundles.getD x.2.index ⟨[], []⟩)
        (encProd encFROSTForkBanks encFROSTForkTag) encFROSTSimBundle :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) (FROSTSimBundle.mk [] [])
    polytime
  exact ComputableInPolyTime.ite' (by fun_prop) ha hb

/-- Answer one random-oracle query against `banks`, updating `roCache` and `nextIdx` on misses. -/
@[expose] def frostROStep (banks : FROSTForkBanks) (word : List Bool)
    (roCache : List FROSTForkEntry) (nextIdx : ℕ) :
    List Bool × List FROSTForkEntry × ℕ :=
  match roCache.lookup word with
  | some tag => (frostROLookupWord banks tag, roCache, nextIdx)
  | none =>
    match banks.answers[nextIdx]? with
    | some ans => (ans, (word, ⟨true, nextIdx⟩) :: roCache, nextIdx + 1)
    | none => ([], roCache, nextIdx)

private theorem computableInPolyTime_frostROStep :
    ComputableInPolyTime
      (fun x : FROSTForkBanks × List Bool × List FROSTForkEntry × ℕ =>
        frostROStep x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd encFROSTForkBanks (encProd encBits (encProd (encList encFROSTForkEntry) encUnary)))
      (encProd encBits (encProd (encList encFROSTForkEntry) encUnary)) := by
  let E := encProd encFROSTForkBanks
    (encProd encBits (encProd (encList encFROSTForkEntry) encUnary))
  let R := encProd encBits (encProd (encList encFROSTForkEntry) encUnary)
  have hlook : ComputableInPolyTime
      (fun x : FROSTForkBanks × List Bool × List FROSTForkEntry × ℕ => x.2.2.1.lookup x.2.1)
      E (encSilentOption encFROSTForkTag) :=
    ComputableInPolyTime.listLookup_with (by fun_prop) (by fun_prop)
  have hhit : ComputableInPolyTime
      (fun p : (FROSTForkBanks × List Bool × List FROSTForkEntry × ℕ) × FROSTForkTag =>
        (frostROLookupWord p.1.1 p.2, p.1.2.2.1, p.1.2.2.2))
      (encProd E encFROSTForkTag) R := by
    have hlu : ComputableInPolyTime
        (fun p : (FROSTForkBanks × List Bool × List FROSTForkEntry × ℕ) × FROSTForkTag =>
          frostROLookupWord p.1.1 p.2) (encProd E encFROSTForkTag) encBits :=
      computableInPolyTime_frostROLookupWord.comp (show ComputableInPolyTime
        (fun p : (FROSTForkBanks × List Bool × List FROSTForkEntry × ℕ) × FROSTForkTag =>
          (p.1.1, p.2)) (encProd E encFROSTForkTag) (encProd encFROSTForkBanks encFROSTForkTag)
        by fun_prop)
    polytime
  have hget : ComputableInPolyTime
      (fun x : FROSTForkBanks × List Bool × List FROSTForkEntry × ℕ => x.1.answers[x.2.2.2]?)
      E (encOption encBits) :=
    ComputableInPolyTime.getElem? (by fun_prop) (by fun_prop)
  have hnone : ComputableInPolyTime
      (fun x : FROSTForkBanks × List Bool × List FROSTForkEntry × ℕ =>
        (([] : List Bool), x.2.2.1, x.2.2.2)) E R := by fun_prop
  have hsome : ComputableInPolyTime
      (fun p : (FROSTForkBanks × List Bool × List FROSTForkEntry × ℕ) × List Bool =>
        (p.2, (p.1.2.1, FROSTForkTag.mk true p.1.2.2.2) :: p.1.2.2.1, p.1.2.2.2 + 1))
      (encProd E encBits) R := by fun_prop
  have hmiss := ComputableInPolyTime.optionElimWithInput
    (body := fun x ans => (ans, (x.2.1, FROSTForkTag.mk true x.2.2.2) :: x.2.2.1, x.2.2.2 + 1))
    hget hnone hsome
  exact (ComputableInPolyTime.optionElimWithInput
    (body := fun x tag => (frostROLookupWord x.1 tag, x.2.2.1, x.2.2.2))
    hlook hmiss hhit).of_enc_eq fun ⟨banks, word, roCache, nextIdx⟩ => by
    dsimp only [frostROStep]
    cases roCache.lookup word with
    | some tag => rfl
    | none => cases banks.answers[nextIdx]? <;> rfl

/-- One step of answering `H_bind` queries over a quorum during a simulated signing call. -/
@[expose] def frostBindStep (par : FROSTBindPar F) (acc : FROSTBindAcc) (i : ℕ) : FROSTBindAcc :=
  if acc.rhos.length < par.maxRhos then
    let pt := F.frostBindPayload par.desc par.pk i par.msg par.commitsB
    match (acc.added ++ par.roCache).lookup pt with
    | some tag => ⟨frostROLookupWord par.banks tag :: acc.rhos, acc.added, acc.nextIdx⟩
    | none =>
      match par.banks.answers[acc.nextIdx]? with
      | some ans =>
        ⟨ans :: acc.rhos, (pt, ⟨true, acc.nextIdx⟩) :: acc.added, acc.nextIdx + 1⟩
      | none => ⟨[] :: acc.rhos, acc.added, acc.nextIdx⟩
  else acc

/-- Fold `frostBindStep` across `quorum`, returning binding factors in quorum order along with the
newly cached random-oracle entries and updated `nextIdx`. -/
@[expose] def frostBindFold (d : F.Desc) (pk msg : List Bool)
    (commitsB : List (ℕ × FROSTCommitWord)) (banks : FROSTForkBanks)
    (roCache : List FROSTForkEntry) (nextIdx : ℕ) (quorum : List ℕ) : FROSTBindAcc :=
  let res := quorum.foldl
    (F.frostBindStep ⟨d, pk, msg, commitsB, banks, roCache, quorum.length⟩) ⟨[], [], nextIdx⟩
  ⟨res.rhos.reverse, res.added, res.nextIdx⟩

private theorem computableInPolyTime_frostBindStep_miss :
    ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ =>
        (p.1.1.banks.answers[p.1.2.nextIdx]?).elim
          (FROSTBindAcc.mk ([] :: p.1.2.rhos) p.1.2.added p.1.2.nextIdx)
          fun w =>
            FROSTBindAcc.mk (w :: p.1.2.rhos)
              ((F.frostBindPayload p.1.1.desc p.1.1.pk p.2 p.1.1.msg p.1.1.commitsB,
                ⟨true, p.1.2.nextIdx⟩) :: p.1.2.added)
              (p.1.2.nextIdx + 1))
      (encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat) encFROSTBindAcc := by
  let E := encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat
  have hpt : ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ =>
        F.frostBindPayload p.1.1.desc p.1.1.pk p.2 p.1.1.msg p.1.1.commitsB) E encBits :=
    F.computableInPolyTime_frostBindPayload (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)
  have hget : ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ => p.1.1.banks.answers[p.1.2.nextIdx]?)
      E (encOption encBits) :=
    ComputableInPolyTime.getElem? (by fun_prop) (by fun_prop)
  have hnone : ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ =>
        FROSTBindAcc.mk ([] :: p.1.2.rhos) p.1.2.added p.1.2.nextIdx) E encFROSTBindAcc := by
    polytime
  have hsome : ComputableInPolyTime
      (fun q : ((FROSTBindPar F × FROSTBindAcc) × ℕ) × List Bool =>
        FROSTBindAcc.mk (q.2 :: q.1.1.2.rhos)
          ((F.frostBindPayload q.1.1.1.desc q.1.1.1.pk q.1.2 q.1.1.1.msg q.1.1.1.commitsB,
            ⟨true, q.1.1.2.nextIdx⟩) :: q.1.1.2.added)
          (q.1.1.2.nextIdx + 1))
      (encProd E encBits) encFROSTBindAcc := by
    have hptq : ComputableInPolyTime
        (fun q : ((FROSTBindPar F × FROSTBindAcc) × ℕ) × List Bool =>
          F.frostBindPayload q.1.1.1.desc q.1.1.1.pk q.1.2 q.1.1.1.msg q.1.1.1.commitsB)
        (encProd E encBits) encBits := hpt.comp (by fun_prop)
    have htag : ComputableInPolyTime
        (fun q : ((FROSTBindPar F × FROSTBindAcc) × ℕ) × List Bool =>
          FROSTForkTag.mk true q.1.1.2.nextIdx)
        (encProd E encBits) encFROSTForkTag := by fun_prop
    have hadded : ComputableInPolyTime
        (fun q : ((FROSTBindPar F × FROSTBindAcc) × ℕ) × List Bool =>
          (F.frostBindPayload q.1.1.1.desc q.1.1.1.pk q.1.2 q.1.1.1.msg q.1.1.1.commitsB,
            FROSTForkTag.mk true q.1.1.2.nextIdx) :: q.1.1.2.added)
        (encProd E encBits) (encList encFROSTForkEntry) :=
      ComputableInPolyTime.cons' (hptq.prod htag) (by fun_prop)
    exact encFROSTBindAcc_mk_polyTime (by fun_prop) hadded (by fun_prop)
  exact ComputableInPolyTime.optionElimWithInput hget hnone hsome

private theorem computableInPolyTime_frostBindStep :
    ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ => F.frostBindStep p.1.1 p.1.2 p.2)
      (encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat) encFROSTBindAcc := by
  let E := encProd (encProd (encFROSTBindPar F) encFROSTBindAcc) encNat
  have hpt : ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ =>
        F.frostBindPayload p.1.1.desc p.1.1.pk p.2 p.1.1.msg p.1.1.commitsB) E encBits :=
    F.computableInPolyTime_frostBindPayload (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)
  have htab : ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ => p.1.2.added ++ p.1.1.roCache)
      E (encList encFROSTForkEntry) := by fun_prop
  have hlook := ComputableInPolyTime.listLookup_with htab hpt
  have hhit : ComputableInPolyTime
      (fun q : ((FROSTBindPar F × FROSTBindAcc) × ℕ) × FROSTForkTag =>
        FROSTBindAcc.mk (frostROLookupWord q.1.1.1.banks q.2 :: q.1.1.2.rhos)
          q.1.1.2.added q.1.1.2.nextIdx)
      (encProd E encFROSTForkTag) encFROSTBindAcc := by
    have hlu : ComputableInPolyTime
        (fun q : ((FROSTBindPar F × FROSTBindAcc) × ℕ) × FROSTForkTag =>
          frostROLookupWord q.1.1.1.banks q.2)
        (encProd E encFROSTForkTag) encBits :=
      computableInPolyTime_frostROLookupWord.comp (show ComputableInPolyTime
        (fun q : ((FROSTBindPar F × FROSTBindAcc) × ℕ) × FROSTForkTag =>
          (q.1.1.1.banks, q.2)) (encProd E encFROSTForkTag)
        (encProd encFROSTForkBanks encFROSTForkTag) by fun_prop)
    exact encFROSTBindAcc_mk_polyTime
      (ComputableInPolyTime.cons' hlu (by fun_prop)) (by fun_prop) (by fun_prop)
  have hbody := ComputableInPolyTime.optionElimWithInput
    (body := fun q tag =>
      FROSTBindAcc.mk (frostROLookupWord q.1.1.banks tag :: q.1.2.rhos)
        q.1.2.added q.1.2.nextIdx)
    hlook F.computableInPolyTime_frostBindStep_miss hhit
  have hlt : ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ =>
        decide (p.1.2.rhos.length < p.1.1.maxRhos)) E encBool := by fun_prop
  have hid : ComputableInPolyTime
      (fun p : (FROSTBindPar F × FROSTBindAcc) × ℕ => p.1.2) E encFROSTBindAcc := by fun_prop
  exact (ComputableInPolyTime.ite' hlt hbody hid).of_enc_eq fun p => by
    obtain ⟨⟨par, acc⟩, i⟩ := p
    dsimp only [frostBindStep]
    by_cases hlt' : acc.rhos.length < par.maxRhos
    · simp only [hlt', decide_true, ↓reduceIte]
      cases (acc.added ++ par.roCache).lookup
        (F.frostBindPayload par.desc par.pk i par.msg par.commitsB) with
      | some tag => rfl
      | none => cases par.banks.answers[acc.nextIdx]? <;> rfl
    · simp only [hlt', decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem length_encList_append {α : Type*} (enc : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList enc (l₁ ++ l₂)).length = (encList enc l₁).length + (encList enc l₂).length := by
  simp only [length_encList, List.map_append, List.sum_append]

private def frostBindInv {γ : Type} (d : γ → F.Desc) (pk msg : γ → List Bool)
    (commitsB : γ → List (ℕ × FROSTCommitWord)) (banks : γ → FROSTForkBanks)
    (nextIdx : γ → ℕ) (quorum : γ → List ℕ) (x : γ) (acc : FROSTBindAcc) : Prop :=
  acc.rhos.length ≤ (quorum x).length ∧
    acc.added.length ≤ acc.rhos.length ∧
    acc.nextIdx ≤ max (nextIdx x) (banks x).answers.length ∧
    (∀ w ∈ acc.rhos, w.length ≤ (encFROSTForkBanks (banks x)).length) ∧
    (∀ e ∈ acc.added, e.2.isAnswer = true ∧ e.2.index < (banks x).answers.length ∧
      ∃ i ∈ quorum x, e.1 = F.frostBindPayload (d x) (pk x) i (msg x) (commitsB x))

private theorem frostROLookupWord_length_le (banks : FROSTForkBanks) (tag : FROSTForkTag) :
    (frostROLookupWord banks tag).length ≤ (encFROSTForkBanks banks).length := by
  have h1 := encFROSTForkBanks_answers_length_le banks
  have h2 := encFROSTForkBanks_simBundles_length_le banks
  unfold frostROLookupWord
  split_ifs
  · rw [List.getD_eq_getElem?_getD]
    cases hg : banks.answers[tag.index]? with
    | none => simp
    | some w' =>
      have hw := length_le_encList_of_mem encBits (List.mem_of_getElem? hg)
      simp only [Option.getD_some, encBits_apply] at hw ⊢
      omega
  · rw [List.getD_eq_getElem?_getD]
    cases hg : banks.simBundles[tag.index]? with
    | none => simp
    | some b' =>
      have hb' := length_le_encList_of_mem encFROSTSimBundle (List.mem_of_getElem? hg)
      have hc' := encFROSTSimBundle_challenge_length_le b'
      simp only [Option.getD_some, encBits_apply] at hc' ⊢
      omega

private theorem frostBindStep_inv {γ : Type} (d : γ → F.Desc) (pk msg : γ → List Bool)
    (commitsB : γ → List (ℕ × FROSTCommitWord)) (banks : γ → FROSTForkBanks)
    (roCache : γ → List FROSTForkEntry) (nextIdx : γ → ℕ) (quorum : γ → List ℕ)
    (x : γ) (acc : FROSTBindAcc) {a : ℕ} (ha : a ∈ quorum x)
    (hacc : F.frostBindInv d pk msg commitsB banks nextIdx quorum x acc) :
    F.frostBindInv d pk msg commitsB banks nextIdx quorum x
      (F.frostBindStep ⟨d x, pk x, msg x, commitsB x, banks x, roCache x, (quorum x).length⟩
        acc a) := by
  rcases hacc with ⟨h1, h2, h3, h4, h5⟩
  dsimp only [frostBindStep]
  split_ifs with hlt
  · cases hlook : (acc.added ++ roCache x).lookup
        (F.frostBindPayload (d x) (pk x) a (msg x) (commitsB x)) with
    | some tag =>
      refine ⟨by simpa using hlt, by simpa using h2.trans (Nat.le_succ _), h3, ?_, h5⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact frostROLookupWord_length_le (banks x) tag
      · exact h4 w hw
    | none =>
      cases hget : (banks x).answers[acc.nextIdx]? with
      | none =>
        refine ⟨by simpa using hlt, by simpa using h2.trans (Nat.le_succ _), h3, ?_, h5⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · simp
        · exact h4 w hw
      | some ans =>
        have hltBank : acc.nextIdx < (banks x).answers.length :=
          (List.getElem?_eq_some_iff.mp hget).1
        refine ⟨by simpa using hlt, by simpa using h2, le_trans hltBank (le_max_right _ _), ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · have ha' := length_le_encList_of_mem encBits (List.mem_of_getElem? hget)
            have hbk := encFROSTForkBanks_answers_length_le (banks x)
            simp only [encBits_apply] at ha'
            omega
          · exact h4 w hw
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨rfl, hltBank, a, ha, rfl⟩
          · exact h5 e he
  · exact ⟨h1, h2, h3, h4, h5⟩

private theorem frostBindAcc_length_le {γ : Type} (d : γ → F.Desc) (pk msg : γ → List Bool)
    (commitsB : γ → List (ℕ × FROSTCommitWord)) (banks : γ → FROSTForkBanks)
    (nextIdx : γ → ℕ) (quorum : γ → List ℕ) (x : γ) (acc : FROSTBindAcc)
    (hacc : F.frostBindInv d pk msg commitsB banks nextIdx quorum x acc) :
    (encFROSTBindAcc acc).length ≤
      2 * ((quorum x).length * (2 * (encFROSTForkBanks (banks x)).length + 1)) + 1 +
        (2 * ((quorum x).length * (2 * (2 * (encList encBits ((quorum x).map fun i =>
          F.frostBindPayload (d x) (pk x) i (msg x) (commitsB x))).length + 1 +
            (2 * 1 + 1 + (encFROSTForkBanks (banks x)).length)) + 1)) + 1 +
          (nextIdx x + (encFROSTForkBanks (banks x)).length)) := by
  rcases hacc with ⟨h1, h2, h3, h4, h5⟩
  set pts := (quorum x).map fun i => F.frostBindPayload (d x) (pk x) i (msg x) (commitsB x)
  have hbLen : (banks x).answers.length ≤ (encFROSTForkBanks (banks x)).length :=
    (length_le_length_encList encBits (banks x).answers).trans
      (encFROSTForkBanks_answers_length_le (banks x))
  have hwSum : (encList encBits acc.rhos).length ≤
      (quorum x).length * (2 * (encFROSTForkBanks (banks x)).length + 1) := by
    rw [length_encList]
    have hm : (acc.rhos.map fun a => 2 * (encBits a).length + 1).sum ≤
        acc.rhos.length * (2 * (encFROSTForkBanks (banks x)).length + 1) :=
      Cslib.Tactic.CircuitBound.sum_map_le_length_mul fun w hw =>
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h4 w hw)) 1
    exact hm.trans (Nat.mul_le_mul_right _ h1)
  have heSum : (encList encFROSTForkEntry acc.added).length ≤
      (quorum x).length * (2 * (2 * (encList encBits pts).length + 1 +
        (2 * 1 + 1 + (encFROSTForkBanks (banks x)).length)) + 1) := by
    rw [length_encList]
    refine le_trans (Cslib.Tactic.CircuitBound.sum_map_le_length_mul (B := 2 * (2 *
      (encList encBits pts).length + 1 + (2 * 1 + 1 + (encFROSTForkBanks (banks x)).length)) + 1)
      fun e he => ?_) (Nat.mul_le_mul_right _ (h2.trans h1))
    rcases h5 e he with ⟨_, hidx, i, hi, heq⟩
    have hpt : e.1.length ≤ (encList encBits pts).length := by
      have hmem : e.1 ∈ pts := heq ▸ List.mem_map_of_mem hi
      simpa [encBits_apply] using length_le_encList_of_mem encBits hmem
    have hidx' : e.2.index ≤ (encFROSTForkBanks (banks x)).length := le_trans hidx.le hbLen
    have hb1 : (encBool e.2.isAnswer).length ≤ 1 := by simp [encBool]
    enc_len [encFROSTForkEntry, encFROSTForkTag_apply, encFROSTForkTagFields]
  have hnLe : acc.nextIdx ≤ nextIdx x + (encFROSTForkBanks (banks x)).length :=
    h3.trans (max_le (Nat.le_add_right _ _) (hbLen.trans (Nat.le_add_left _ _)))
  enc_len [encFROSTBindAcc_apply, encFROSTBindAccFields]

private theorem computableInPolyTime_frostBindFold {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {pk msg : γ → List Bool}
    {commitsB : γ → List (ℕ × FROSTCommitWord)} {banks : γ → FROSTForkBanks}
    {roCache : γ → List FROSTForkEntry} {nextIdx : γ → ℕ} {quorum : γ → List ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits)
    (hcom : ComputableInPolyTime commitsB encIn encFROSTCommitMap)
    (hbanks : ComputableInPolyTime banks encIn encFROSTForkBanks)
    (hro : ComputableInPolyTime roCache encIn (encList encFROSTForkEntry))
    (hnext : ComputableInPolyTime nextIdx encIn encUnary)
    (hq : ComputableInPolyTime quorum encIn (encList encNat)) :
    ComputableInPolyTime
      (fun x => F.frostBindFold (d x) (pk x) (msg x) (commitsB x) (banks x)
        (roCache x) (nextIdx x) (quorum x))
      encIn encFROSTBindAcc := by
  have hpar : ComputableInPolyTime
      (fun x : γ =>
        FROSTBindPar.mk (d x) (pk x) (msg x) (commitsB x) (banks x) (roCache x) (quorum x).length)
      encIn (encFROSTBindPar F) := by fun_prop
  have hpts : ComputableInPolyTime
      (fun x => (quorum x).map fun i => F.frostBindPayload (d x) (pk x) i (msg x) (commitsB x))
      encIn (encList encBits) :=
    ComputableInPolyTime.mapWithInput hq
      (F.computableInPolyTime_frostBindPayload (hd.comp (by fun_prop)) (hpk.comp (by fun_prop))
        (by fun_prop) (hmsg.comp (by fun_prop)) (hcom.comp (by fun_prop)))
  have hb_q := (ComputableInPolyTime.length_list' hq).polyBounded_length
  have hb_bk := hbanks.polyBounded_length
  have hb_pts := hpts.polyBounded_length
  have hb_next := hnext.polyBounded_length
  have hsize : PolyBounded (fun x => (encIn x).length) fun x =>
      2 * ((quorum x).length * (2 * (encFROSTForkBanks (banks x)).length + 1)) + 1 +
        (2 * ((quorum x).length * (2 * (2 * (encList encBits ((quorum x).map fun i =>
          F.frostBindPayload (d x) (pk x) i (msg x) (commitsB x))).length + 1 +
            (2 * 1 + 1 + (encFROSTForkBanks (banks x)).length)) + 1)) + 1 +
          (nextIdx x + (encFROSTForkBanks (banks x)).length)) := by
    simp only [encUnary_apply, List.length_replicate] at hb_q hb_next
    exact ((PolyBounded.const 2 |>.mul (hb_q.mul ((PolyBounded.const 2 |>.mul hb_bk).add
      (PolyBounded.const 1)))).add (PolyBounded.const 1)).add
      (((PolyBounded.const 2 |>.mul (hb_q.mul ((PolyBounded.const 2 |>.mul
        (((PolyBounded.const 2 |>.mul hb_pts).add (PolyBounded.const 1)).add
          ((PolyBounded.const 3).add hb_bk))).add (PolyBounded.const 1)))).add
        (PolyBounded.const 1)).add (hb_next.add hb_bk))
  have hinit : ComputableInPolyTime (fun x : γ => FROSTBindAcc.mk [] [] (nextIdx x))
      encIn encFROSTBindAcc := by fun_prop
  have hfold := ComputableInPolyTime.foldlWith_inv (encIn := encIn) (encA := encNat)
    (encB := encFROSTBindAcc) (encL := encList encNat) (encP := encFROSTBindPar F)
    hpar hq hinit F.computableInPolyTime_frostBindStep
    (F.frostBindInv d pk msg commitsB banks nextIdx quorum)
    (fun x => ⟨by simp, by simp, le_max_left _ _, by simp, by simp⟩)
    (fun x acc a ha hacc =>
      F.frostBindStep_inv d pk msg commitsB banks roCache nextIdx quorum x acc ha hacc)
    hsize
    (fun x acc hacc => F.frostBindAcc_length_le d pk msg commitsB banks nextIdx quorum x acc hacc)
  have hpost : ComputableInPolyTime
      (fun acc : FROSTBindAcc => FROSTBindAcc.mk acc.rhos.reverse acc.added acc.nextIdx)
      encFROSTBindAcc encFROSTBindAcc :=
    encFROSTBindAcc_mk_polyTime ((ComputableInPolyTime.listReverse encBits).comp (by fun_prop))
      (by fun_prop) (by fun_prop)
  exact (hpost.comp hfold).of_enc_eq fun _ => rfl

/-! ### 3. Polynomial-time simulated commitments, replies, and signing step -/

private theorem computableInPolyTime_frostSimCommitsB {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {quorum corrupt : α → List ℕ} {vks : α → List (List Bool)}
    {cc : α → List (ℕ × FROSTCommitWord)} {hn : α → List (ℕ × ℕ × ℕ)} {cNat : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hvks : ComputableInPolyTime vks enc (encList encBits))
    (hcc : ComputableInPolyTime cc enc encFROSTCommitMap)
    (hhn : ComputableInPolyTime hn enc (encList (encProd encNat (encProd encNat encNat))))
    (hc : ComputableInPolyTime cNat enc encNat) :
    ComputableInPolyTime
      (fun a => F.frostSimCommitsB (d a) (quorum a) (corrupt a) (vks a) (cc a) (hn a) (cNat a))
      enc encFROSTCommitMap := by
  unfold frostSimCommitsB
  refine ComputableInPolyTime.mapWithInput hq ?_
  let E := encProd enc encNat
  let E' := encProd E (encProd encNat encNat)
  have hlook : ComputableInPolyTime (fun x : α × ℕ => (hn x.1).lookup x.2)
      E (encSilentOption (encProd encNat encNat)) :=
    ComputableInPolyTime.listLookup_with (hhn.comp (by fun_prop)) (by fun_prop)
  have hmem : ComputableInPolyTime (fun x : α × ℕ => (corrupt x.1).contains x.2) E encBool :=
    ComputableInPolyTime.contains (hcorr.comp (by fun_prop)) (by fun_prop)
  have hp1 : ComputableInPolyTime (fun x : (α × ℕ) × (ℕ × ℕ) => x.1.1) E' enc := by fun_prop
  have hp2 : ComputableInPolyTime (fun x : (α × ℕ) × (ℕ × ℕ) => x.1.2) E' encNat := by fun_prop
  have hvk : ComputableInPolyTime (fun x : (α × ℕ) × (ℕ × ℕ) => (vks x.1.1).getD x.1.2 [])
      E' encBits :=
    ((ComputableInPolyTime.optionGetD encBits).comp
      ((ComputableInPolyTime.listGetElem?_binary_with (hvks.comp hp1) hp2).prod
        (ComputableInPolyTime.const []))).of_enc_eq fun x =>
      congrArg encBits List.getD_eq_getElem?_getD
  have hlam : ComputableInPolyTime
      (fun x : (α × ℕ) × (ℕ × ℕ) => frostLagrangeWeight (F.order (d x.1.1)) (quorum x.1.1) x.1.2)
      E' encNat :=
    F.computableInPolyTime_frostLagrangeWeight (hd.comp hp1) (hq.comp hp1) hp2
  have hfallback : ComputableInPolyTime
      (fun x : α × ℕ => (x.2, FROSTCommitWord.mk [] [])) E (encProd encNat encFROSTCommitWord) := by
    polytime
  have hbody : ComputableInPolyTime
      (fun x : (α × ℕ) × (ℕ × ℕ) =>
        (x.1.2, F.frostSimCommitPair (d x.1.1) ((vks x.1.1).getD x.1.2 []) x.2.1 x.2.2
          (frostLagrangeWeight (F.order (d x.1.1)) (quorum x.1.1) x.1.2) (cNat x.1.1)))
      E' (encProd encNat encFROSTCommitWord) :=
    hp2.prod (F.computableInPolyTime_frostSimCommitPair (hd.comp hp1) hvk
      (by fun_prop) (by fun_prop) hlam (hc.comp hp1))
  have hm := ComputableInPolyTime.optionElimWithInput
    (fallback := fun x : α × ℕ => (x.2, FROSTCommitWord.mk [] []))
    (body := fun x de => (x.2, F.frostSimCommitPair (d x.1) ((vks x.1).getD x.2 []) de.1 de.2
      (frostLagrangeWeight (F.order (d x.1)) (quorum x.1) x.2) (cNat x.1)))
    hlook hfallback hbody
  have hcorCase : ComputableInPolyTime
      (fun x : α × ℕ => (x.2, frostLookupCommit (cc x.1) x.2))
      E (encProd encNat encFROSTCommitWord) := by
    have _ := hcc.comp (show ComputableInPolyTime (fun x : α × ℕ => x.1) E enc by fun_prop)
    polytime
  exact ComputableInPolyTime.ite hmem hcorCase hm

private theorem computableInPolyTime_frostSimReplies {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {corrupt : α → List ℕ}
    {commitsB : α → List (ℕ × FROSTCommitWord)} {hn : α → List (ℕ × ℕ × ℕ)}
    {rhoNats : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hcom : ComputableInPolyTime commitsB enc encFROSTCommitMap)
    (hhn : ComputableInPolyTime hn enc (encList (encProd encNat (encProd encNat encNat))))
    (hrho : ComputableInPolyTime rhoNats enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => F.frostSimReplies (d a) (corrupt a) (commitsB a) (hn a) (rhoNats a))
      enc (encList encFROSTShareReply) := by
  unfold frostSimReplies
  let E := encProd enc (encProd (encProd encNat encFROSTCommitWord) encNat)
  let E' := encProd E (encProd encNat encNat)
  have hfilt := computableInPolyTime_frostFilterCommits hcorr hcom hrho
  have hlook : ComputableInPolyTime
      (fun x : α × (ℕ × FROSTCommitWord) × ℕ => (hn x.1).lookup x.2.1.1)
      E (encSilentOption (encProd encNat encNat)) :=
    ComputableInPolyTime.listLookup_with (hhn.comp (by fun_prop)) (by fun_prop)
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hq : ComputableInPolyTime
      (fun x : (α × (ℕ × FROSTCommitWord) × ℕ) × (ℕ × ℕ) => F.order (d x.1.1)) E' encNat :=
    F.computableInPolyTime_order.comp (hd.comp (by fun_prop))
  have hmul : ComputableInPolyTime
      (fun x : (α × (ℕ × FROSTCommitWord) × ℕ) × (ℕ × ℕ) =>
        (x.2.1 + x.2.2 * x.1.2.2) % F.order (d x.1.1)) E' encNat :=
    ComputableInPolyTime.binary_mod' (by fun_prop) hq
  have hz : ComputableInPolyTime
      (fun x : (α × (ℕ × FROSTCommitWord) × ℕ) × (ℕ × ℕ) =>
        ((x.2.1 + x.2.2 * x.1.2.2) % F.order (d x.1.1)).bits) E' encBits :=
    ComputableInPolyTime.natBits.comp hmul
  have hfallback : ComputableInPolyTime
      (fun x : α × (ℕ × FROSTCommitWord) × ℕ => FROSTShareReply.mk x.2.1.1 x.2.1.2 [])
      E encFROSTShareReply := by fun_prop
  have hbody : ComputableInPolyTime
      (fun x : (α × (ℕ × FROSTCommitWord) × ℕ) × (ℕ × ℕ) =>
        FROSTShareReply.mk x.1.2.1.1 x.1.2.1.2
          ((x.2.1 + x.2.2 * x.1.2.2) % F.order (d x.1.1)).bits)
      E' encFROSTShareReply :=
    encFROSTShareReply_mk_polyTime (by fun_prop) (by fun_prop) hz
  exact ComputableInPolyTime.optionElimWithInput hlook
    (fallback := fun x : α × (ℕ × FROSTCommitWord) × ℕ => FROSTShareReply.mk x.2.1.1 x.2.1.2 [])
    (body := fun x de =>
      FROSTShareReply.mk x.2.1.1 x.2.1.2 ((de.1 + de.2 * x.2.2) % F.order (d x.1)).bits)
    hfallback hbody

/-- Native signing-oracle step inside one forking pass. -/
@[expose] def frostForkSignCore (isElem : F.Desc × List Bool → Bool) (static : FROSTForkStatic F)
    (banks : FROSTForkBanks) (reqWord : List Bool) (state : FROSTForkState) :
    List Bool × FROSTForkState :=
  let req := decFROSTSignReq.decode reqWord
  if frostQuorumValid static.parties static.threshold req.quorum &&
      F.frostCorruptCommitsValid isElem static.desc static.corrupt req.quorum
        req.corruptCommits then
    match banks.simBundles[state.simIdx]? with
    | none => (encSilentOption (encList encFROSTShareReply) none, state)
    | some bundle =>
      let cNat := ofBits bundle.challenge
      let honest := req.quorum.filter fun i => !static.corrupt.contains i
      let honestNonces := honest.zip bundle.nonces
      let commitsB := F.frostSimCommitsB static.desc req.quorum static.corrupt static.vks
        req.corruptCommits honestNonces cNat
      let bindRes := F.frostBindFold static.desc static.pk req.msg commitsB banks state.roCache
        state.nextIdx req.quorum
      let rhoNats := bindRes.rhos.map ofBits
      let R := F.frostGroupCommitWord isElem static.desc ((commitsB.map Prod.snd).zip rhoNats)
      let roCache' := bindRes.added ++ state.roCache
      let sigPt := F.frostSigPayload static.desc R static.pk req.msg
      let roCache'' := if (roCache'.lookup sigPt).isSome then roCache'
        else (sigPt, ⟨false, state.simIdx⟩) :: roCache'
      let replies := F.frostSimReplies static.desc static.corrupt commitsB honestNonces rhoNats
      (encSilentOption (encList encFROSTShareReply) (some replies),
        ⟨roCache'', req.msg :: state.signedMsgs, bindRes.nextIdx, state.simIdx + 1⟩)
  else (encSilentOption (encList encFROSTShareReply) none, state)

private def frostForkSignSome (isElem : F.Desc × List Bool → Bool)
    (p : FROSTForkSignCtx F × FROSTSimBundle) : List Bool × FROSTForkState :=
  let s := p.1.static
  let req := decFROSTSignReq.decode p.1.reqWord
  let honestNonces := (req.quorum.filter fun i => !s.corrupt.contains i).zip p.2.nonces
  let commitsB := F.frostSimCommitsB s.desc req.quorum s.corrupt s.vks req.corruptCommits
    honestNonces (ofBits p.2.challenge)
  let bindRes := F.frostBindFold s.desc s.pk req.msg commitsB p.1.banks p.1.state.roCache
    p.1.state.nextIdx req.quorum
  let rhoNats := bindRes.rhos.map ofBits
  let R := F.frostGroupCommitWord isElem s.desc ((commitsB.map Prod.snd).zip rhoNats)
  let roCache' := bindRes.added ++ p.1.state.roCache
  let sigPt := F.frostSigPayload s.desc R s.pk req.msg
  let roCache'' := (roCache'.lookup sigPt).elim
    ((sigPt, ⟨false, p.1.state.simIdx⟩) :: roCache') (fun _ => roCache')
  let replies := F.frostSimReplies s.desc s.corrupt commitsB honestNonces rhoNats
  (encSilentOption (encList encFROSTShareReply) (some replies),
    ⟨roCache'', req.msg :: p.1.state.signedMsgs, bindRes.nextIdx, p.1.state.simIdx + 1⟩)

private theorem computableInPolyTime_frostForkReqHonest {α : Type} {enc : α ↪ List Bool}
    {reqWord : α → List Bool} {corrupt : α → List ℕ} {nonces : α → List (ℕ × ℕ)}
    (hreq : ComputableInPolyTime reqWord enc encBits)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hnon : ComputableInPolyTime nonces enc (encList (encProd encNat encNat))) :
    ComputableInPolyTime
      (fun a => ((decFROSTSignReq.decode (reqWord a)).quorum.filter
        fun j => !(corrupt a).contains j).zip (nonces a))
      enc (encList (encProd encNat (encProd encNat encNat))) := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hquor : ComputableInPolyTime (fun a => (decFROSTSignReq.decode (reqWord a)).quorum)
      enc (encList encNat) := by fun_prop
  have hm : ComputableInPolyTime (fun p : α × ℕ => !(corrupt p.1).contains p.2)
      (encProd enc encNat) encBool := by
    have _ := hcorr.comp (show ComputableInPolyTime (fun p : α × ℕ => p.1) (encProd enc encNat) enc
      by fun_prop)
    polytime
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun a j => !(corrupt a).contains j) hquor hm
  polytime

private theorem computableInPolyTime_frostForkReqCommitsB {α : Type} {enc : α ↪ List Bool}
    {static : α → FROSTForkStatic F} {reqWord : α → List Bool} {bundle : α → FROSTSimBundle}
    (hs : ComputableInPolyTime static enc (encFROSTForkStatic F))
    (hreq : ComputableInPolyTime reqWord enc encBits)
    (hb : ComputableInPolyTime bundle enc encFROSTSimBundle) :
    ComputableInPolyTime
      (fun a =>
        let s := static a
        let req := decFROSTSignReq.decode (reqWord a)
        F.frostSimCommitsB s.desc req.quorum s.corrupt s.vks req.corruptCommits
          ((req.quorum.filter fun j => !s.corrupt.contains j).zip (bundle a).nonces)
          (ofBits (bundle a).challenge))
      enc encFROSTCommitMap := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hd : ComputableInPolyTime (fun a => (static a).desc) enc F.encDesc := by fun_prop
  have hcorr : ComputableInPolyTime (fun a => (static a).corrupt) enc (encList encNat) := by
    fun_prop
  have hvks : ComputableInPolyTime (fun a => (static a).vks) enc (encList encBits) := by fun_prop
  have hnon : ComputableInPolyTime (fun a => (bundle a).nonces) enc
      (encList (encProd encNat encNat)) := by fun_prop
  have hchal : ComputableInPolyTime (fun a => (bundle a).challenge) enc encBits := by fun_prop
  have hquor : ComputableInPolyTime (fun a => (decFROSTSignReq.decode (reqWord a)).quorum) enc
      (encList encNat) := by fun_prop
  have hcc : ComputableInPolyTime (fun a => (decFROSTSignReq.decode (reqWord a)).corruptCommits)
      enc encFROSTCommitMap := by fun_prop
  have hhon := computableInPolyTime_frostForkReqHonest hreq hcorr hnon
  exact F.computableInPolyTime_frostSimCommitsB hd hquor hcorr hvks hcc hhon
    (ComputableInPolyTime.bitsToNat.comp hchal)

private theorem computableInPolyTime_frostForkSignBind :
    ComputableInPolyTime
      (fun p : FROSTForkSignCtx F × FROSTSimBundle =>
        let s := p.1.static
        let req := decFROSTSignReq.decode p.1.reqWord
        let commitsB := F.frostSimCommitsB s.desc req.quorum s.corrupt s.vks req.corruptCommits
          ((req.quorum.filter fun j => !s.corrupt.contains j).zip p.2.nonces)
          (ofBits p.2.challenge)
        F.frostBindFold s.desc s.pk req.msg commitsB p.1.banks p.1.state.roCache
          p.1.state.nextIdx req.quorum)
      (encProd (encFROSTForkSignCtx F) encFROSTSimBundle) encFROSTBindAcc := by
  let E := encProd (encFROSTForkSignCtx F) encFROSTSimBundle
  have hdec := decFROSTSignReq.computableInPolyTime
  have hcom := F.computableInPolyTime_frostForkReqCommitsB
    (enc := E) (static := fun p : FROSTForkSignCtx F × FROSTSimBundle => p.1.static)
    (reqWord := fun p => p.1.reqWord) (bundle := fun p => p.2)
    (by fun_prop) (by fun_prop) (by fun_prop)
  exact F.computableInPolyTime_frostBindFold
    (encIn := E) (d := fun p : FROSTForkSignCtx F × FROSTSimBundle => p.1.static.desc)
    (pk := fun p => p.1.static.pk) (msg := fun p => (decFROSTSignReq.decode p.1.reqWord).msg)
    (banks := fun p => p.1.banks) (roCache := fun p => p.1.state.roCache)
    (nextIdx := fun p => p.1.state.nextIdx)
    (quorum := fun p => (decFROSTSignReq.decode p.1.reqWord).quorum)
    (hd := by fun_prop) (hpk := by fun_prop) (hmsg := by fun_prop)
    hcom (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_frostForkSignSome
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d)) :
    ComputableInPolyTime (F.frostForkSignSome isElem)
      (encProd (encFROSTForkSignCtx F) encFROSTSimBundle)
      (encProd encBits encFROSTForkState) := by
  let E := encProd (encFROSTForkSignCtx F) encFROSTSimBundle
  have hdec := decFROSTSignReq.computableInPolyTime
  have hhon := computableInPolyTime_frostForkReqHonest
    (enc := E) (reqWord := fun p : FROSTForkSignCtx F × FROSTSimBundle => p.1.reqWord)
    (corrupt := fun p => p.1.static.corrupt) (nonces := fun p => p.2.nonces)
    (by fun_prop) (by fun_prop) (by fun_prop)
  have hcom := F.computableInPolyTime_frostForkReqCommitsB
    (enc := E) (static := fun p : FROSTForkSignCtx F × FROSTSimBundle => p.1.static)
    (reqWord := fun p => p.1.reqWord) (bundle := fun p => p.2)
    (by fun_prop) (by fun_prop) (by fun_prop)
  have hbind := F.computableInPolyTime_frostForkSignBind
  have hrho := ComputableInPolyTime.mapWithInput (f := fun _ b => ofBits b)
    (encFROSTBindAcc_rhos_polyTime hbind)
    (ComputableInPolyTime.bitsToNat.comp (by fun_prop))
  have hcsnd := ComputableInPolyTime.mapWithInput (f := fun _ q => q.2) hcom (by fun_prop)
  have hd : ComputableInPolyTime (fun p : FROSTForkSignCtx F × FROSTSimBundle => p.1.static.desc)
      E F.encDesc := by fun_prop
  have hpk : ComputableInPolyTime (fun p : FROSTForkSignCtx F × FROSTSimBundle => p.1.static.pk)
      E encBits := by fun_prop
  have hcorr : ComputableInPolyTime
      (fun p : FROSTForkSignCtx F × FROSTSimBundle => p.1.static.corrupt) E (encList encNat) := by
    fun_prop
  have hmsg : ComputableInPolyTime
      (fun p : FROSTForkSignCtx F × FROSTSimBundle => (decFROSTSignReq.decode p.1.reqWord).msg)
      E encBits := by fun_prop
  have hR := F.computableInPolyTime_frostGroupCommitWord hisElem hmem hd
    ((ComputableInPolyTime.zip encFROSTCommitWord encNat).comp (hcsnd.prod hrho))
  let ro'Fn : FROSTForkSignCtx F × FROSTSimBundle → List FROSTForkEntry := fun p =>
    let s := p.1.static
    let req := decFROSTSignReq.decode p.1.reqWord
    let commitsB := F.frostSimCommitsB s.desc req.quorum s.corrupt s.vks req.corruptCommits
      ((req.quorum.filter fun j => !s.corrupt.contains j).zip p.2.nonces)
      (ofBits p.2.challenge)
    (F.frostBindFold s.desc s.pk req.msg commitsB p.1.banks p.1.state.roCache
      p.1.state.nextIdx req.quorum).added ++ p.1.state.roCache
  have hro' : ComputableInPolyTime ro'Fn E (encList encFROSTForkEntry) :=
    (ComputableInPolyTime.listAppend encFROSTForkEntry).comp
      ((encFROSTBindAcc_added_polyTime hbind).prod (by fun_prop))
  have hsigPt := F.computableInPolyTime_frostSigPayload hd hR hpk hmsg
  have hro'' := ComputableInPolyTime.optionElimWithInput
    (body := fun p (_ : FROSTForkTag) => ro'Fn p)
    (ComputableInPolyTime.listLookup_with hro' hsigPt)
    (ComputableInPolyTime.cons'
      (hsigPt.prod (show ComputableInPolyTime
        (fun p : FROSTForkSignCtx F × FROSTSimBundle =>
          FROSTForkTag.mk false p.1.state.simIdx) E encFROSTForkTag by fun_prop))
      hro')
    (hro'.comp (show ComputableInPolyTime
      (fun q : (FROSTForkSignCtx F × FROSTSimBundle) × FROSTForkTag => q.1)
      (encProd E encFROSTForkTag) E by fun_prop))
  have hrep := F.computableInPolyTime_frostSimReplies hd hcorr hcom hhon hrho
  have hout := ComputableInPolyTime.encoding_comp
    ((ComputableInPolyTime.optionSome (encList encFROSTShareReply)).comp hrep)
  have hst : ComputableInPolyTime
      (fun p : FROSTForkSignCtx F × FROSTSimBundle => (F.frostForkSignSome isElem p).2)
      E encFROSTForkState :=
    encFROSTForkState_mk_polyTime hro'' (by fun_prop)
      (encFROSTBindAcc_nextIdx_polyTime hbind) (by fun_prop)
  exact (hout.prod hst).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_frostForkSignCore
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d)) :
    ComputableInPolyTime
      (fun x : FROSTForkSignCtx F =>
        F.frostForkSignCore isElem x.static x.banks x.reqWord x.state)
      (encFROSTForkSignCtx F) (encProd encBits encFROSTForkState) := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hvalid : ComputableInPolyTime
      (fun x : FROSTForkSignCtx F =>
        frostQuorumValid x.static.parties x.static.threshold
          (decFROSTSignReq.decode x.reqWord).quorum &&
          F.frostCorruptCommitsValid isElem x.static.desc x.static.corrupt
            (decFROSTSignReq.decode x.reqWord).quorum
            (decFROSTSignReq.decode x.reqWord).corruptCommits)
      (encFROSTForkSignCtx F) encBool := by
    have _ := F.computableInPolyTime_frostCorruptCommitsValid hisElem
      (enc := encFROSTForkSignCtx F) (d := fun x : FROSTForkSignCtx F => x.static.desc)
      (corrupt := fun x => x.static.corrupt)
      (quorum := fun x => (decFROSTSignReq.decode x.reqWord).quorum)
      (cc := fun x => (decFROSTSignReq.decode x.reqWord).corruptCommits)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    polytime
  have hget : ComputableInPolyTime
      (fun x : FROSTForkSignCtx F => x.banks.simBundles[x.state.simIdx]?)
      (encFROSTForkSignCtx F) (encOption encFROSTSimBundle) :=
    ComputableInPolyTime.getElem? (by fun_prop) (by fun_prop)
  have hnone : ComputableInPolyTime
      (fun x : FROSTForkSignCtx F =>
        (encSilentOption (encList encFROSTShareReply) none, x.state))
      (encFROSTForkSignCtx F) (encProd encBits encFROSTForkState) := by fun_prop
  have hmatch := ComputableInPolyTime.optionElimWithInput hget hnone
    (body := fun x b => F.frostForkSignSome isElem (x, b))
    (F.computableInPolyTime_frostForkSignSome hisElem hmem)
  exact (ComputableInPolyTime.ite' hvalid hmatch hnone).of_enc_eq fun x => by
    dsimp only [frostForkSignCore, frostForkSignSome]
    by_cases hv : (frostQuorumValid x.static.parties x.static.threshold
        (decFROSTSignReq.decode x.reqWord).quorum &&
        F.frostCorruptCommitsValid isElem x.static.desc x.static.corrupt
          (decFROSTSignReq.decode x.reqWord).quorum
          (decFROSTSignReq.decode x.reqWord).corruptCommits) = true
    · simp only [hv, ↓reduceIte]
      cases x.banks.simBundles[x.state.simIdx]? with
      | none => rfl
      | some b =>
        dsimp only [Option.elim]
        cases ((F.frostBindFold _ _ _ _ _ _ _ _).added ++ x.state.roCache).lookup _ <;> rfl
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- One combined oracle step of a native FROST forking pass: channel `true` answers the random
oracle via `frostROStep`; channel `false` answers signing requests via `frostForkSignCore`. -/
@[expose] def frostForkStep (isElem : F.Desc × List Bool → Bool) (static : FROSTForkStatic F)
    (banks : FROSTForkBanks) (req : Bool × List Bool) (state : FROSTForkState) :
    List Bool × FROSTForkState :=
  if req.1 then
    let (ans, ro', next') := frostROStep banks req.2 state.roCache state.nextIdx
    (ans, ⟨ro', state.signedMsgs, next', state.simIdx⟩)
  else
    F.frostForkSignCore isElem static banks req.2 state

private theorem computableInPolyTime_frostForkStep
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d)) :
    ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × (Bool × List Bool) × FROSTForkState =>
        F.frostForkStep isElem x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd (encFROSTForkStatic F) (encProd encFROSTForkBanks
        (encProd (encProd encBool encBits) encFROSTForkState)))
      (encProd encBits encFROSTForkState) := by
  let E := encProd (encFROSTForkStatic F) (encProd encFROSTForkBanks
    (encProd (encProd encBool encBits) encFROSTForkState))
  have hro := computableInPolyTime_frostROStep.comp
    (show ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × (Bool × List Bool) × FROSTForkState =>
        (x.2.1, x.2.2.1.2, x.2.2.2.roCache, x.2.2.2.nextIdx)) E
      (encProd encFROSTForkBanks (encProd encBits (encProd (encList encFROSTForkEntry) encUnary)))
      by fun_prop)
  have htrue : ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × (Bool × List Bool) × FROSTForkState =>
        let res := frostROStep x.2.1 x.2.2.1.2 x.2.2.2.roCache x.2.2.2.nextIdx
        (res.1, FROSTForkState.mk res.2.1 x.2.2.2.signedMsgs res.2.2 x.2.2.2.simIdx))
      E (encProd encBits encFROSTForkState) := by fun_prop
  have hfalse := (F.computableInPolyTime_frostForkSignCore hisElem hmem).comp
    (show ComputableInPolyTime
      (fun x : FROSTForkStatic F × FROSTForkBanks × (Bool × List Bool) × FROSTForkState =>
        FROSTForkSignCtx.mk x.1 x.2.1 x.2.2.1.2 x.2.2.2) E (encFROSTForkSignCtx F) by fun_prop)
  exact ComputableInPolyTime.ite' (by fun_prop) htrue hfalse

/-! ### 4. State growth bounds and strict-PPT pass certificate -/

private def FROSTForkInvariant (banks : FROSTForkBanks) (state : FROSTForkState) : Prop :=
  state.nextIdx ≤ banks.answers.length ∧ state.simIdx ≤ banks.simBundles.length

private theorem length_frostForkState_add (newEntries : List FROSTForkEntry)
    (newMsgs : List (List Bool)) (roCache : List FROSTForkEntry) (msgs : List (List Bool))
    (nextIdx simIdx nextIdx' simIdx' bound1 : ℕ) (h1 : nextIdx' ≤ nextIdx + bound1)
    (h2 : simIdx' ≤ simIdx + 1) :
    (encFROSTForkState ⟨newEntries ++ roCache, newMsgs ++ msgs, nextIdx', simIdx'⟩).length ≤
      (encFROSTForkState ⟨roCache, msgs, nextIdx, simIdx⟩).length +
        (2 * (encList encFROSTForkEntry newEntries).length +
          2 * (encList encBits newMsgs).length + 2 * bound1 + 3) := by
  enc_len [encFROSTForkState_apply, encFROSTForkStateFields, length_encList_append]

private theorem frostBindFold_inv (d : F.Desc) (pk msg : List Bool)
    (commitsB : List (ℕ × FROSTCommitWord)) (banks : FROSTForkBanks)
    (roCache : List FROSTForkEntry) {nextIdx : ℕ} (quorum : List ℕ)
    (hnext : nextIdx ≤ banks.answers.length) :
    let res := F.frostBindFold d pk msg commitsB banks roCache nextIdx quorum
    res.rhos.length ≤ quorum.length ∧
      res.added.length ≤ quorum.length ∧
      res.nextIdx ≤ banks.answers.length ∧
      (∀ w ∈ res.rhos, w.length ≤ (encFROSTForkBanks banks).length) ∧
      (∀ e ∈ res.added, e.2.isAnswer = true ∧ e.2.index < banks.answers.length ∧
        ∃ i ∈ quorum, e.1 = F.frostBindPayload d pk i msg commitsB) := by
  let par : FROSTBindPar F := ⟨d, pk, msg, commitsB, banks, roCache, quorum.length⟩
  have hfold : ∀ l : List ℕ, (∀ a ∈ l, a ∈ quorum) →
      F.frostBindInv (fun _ : Unit => d) (fun _ => pk) (fun _ => msg) (fun _ => commitsB)
        (fun _ => banks) (fun _ => nextIdx) (fun _ => quorum) ()
        (l.foldl (F.frostBindStep par) ⟨[], [], nextIdx⟩) := by
    intro l hl
    have hinit : F.frostBindInv (fun _ : Unit => d) (fun _ => pk) (fun _ => msg)
        (fun _ => commitsB) (fun _ => banks) (fun _ => nextIdx) (fun _ => quorum) ()
        ⟨[], [], nextIdx⟩ :=
      ⟨by simp, by simp, le_max_left _ _, by simp, by simp⟩
    induction l using List.reverseRecOn with
    | nil => exact hinit
    | append_singleton t a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact F.frostBindStep_inv (fun _ : Unit => d) (fun _ => pk) (fun _ => msg)
        (fun _ => commitsB) (fun _ => banks) (fun _ => roCache) (fun _ => nextIdx)
        (fun _ => quorum) () _ (hl a (by simp)) (ih fun b hb => hl b (by simp [hb]))
  rcases hfold quorum (fun _ h => h) with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨by simpa [frostBindFold] using h1, by simpa [frostBindFold] using h2.trans h1,
    by simpa [frostBindFold, max_eq_right hnext] using h3, ?_, h5⟩
  intro w hw
  exact h4 w (by simpa [frostBindFold] using hw)

private theorem frostForkStep_ro_growth (caller : FROSTForkCaller F) (word : List Bool)
    (state : FROSTForkState) (isElem : F.Desc × List Bool → Bool)
    (hinv : FROSTForkInvariant caller.banks state) :
    FROSTForkInvariant caller.banks
        (F.frostForkStep isElem caller.static caller.banks (true, word) state).2 ∧
    (encFROSTForkState
        (F.frostForkStep isElem caller.static caller.banks (true, word) state).2).length ≤
      (encFROSTForkState state).length +
        100 * ((encProd (encFROSTForkCaller F) encBits (caller, word)).length + 1) := by
  rcases hinv with ⟨hs1, hs2⟩
  set N := (encProd (encFROSTForkCaller F) encBits (caller, word)).length
  have hBanksN : (encFROSTForkBanks caller.banks).length ≤ N := by
    have h1 := encFROSTForkCaller_banks_length_le F caller
    enc_len [N]
  have hReqN : word.length ≤ N := by enc_len [N]
  simp only [frostForkStep, ite_true, frostROStep]
  cases state.roCache.lookup word with
  | some _ => exact ⟨⟨hs1, hs2⟩, Nat.le_add_right _ _⟩
  | none =>
    cases hg : caller.banks.answers[state.nextIdx]? with
    | none => exact ⟨⟨hs1, hs2⟩, Nat.le_add_right _ _⟩
    | some _ =>
      have hlt : state.nextIdx < caller.banks.answers.length :=
        (List.getElem?_eq_some_iff.mp hg).1
      refine ⟨⟨hlt, hs2⟩, ?_⟩
      have h1e := length_frostForkState_add [(word, ⟨true, state.nextIdx⟩)] []
        state.roCache state.signedMsgs state.nextIdx state.simIdx (state.nextIdx + 1)
        state.simIdx 1 (by omega) (by omega)
      have hidxN : state.nextIdx ≤ N :=
        hlt.le.trans ((length_le_length_encList encBits _).trans
          ((encFROSTForkBanks_answers_length_le caller.banks).trans hBanksN))
      have hE : (encFROSTForkEntry (word, ⟨true, state.nextIdx⟩)).length ≤ 4 * N + 10 := by
        enc_len [encFROSTForkEntry, encFROSTForkTag_apply, encFROSTForkTagFields]
      have hLE : (encList encFROSTForkEntry [(word, ⟨true, state.nextIdx⟩)]).length =
          2 * (encFROSTForkEntry (word, ⟨true, state.nextIdx⟩)).length + 1 := by
        simp only [length_encList, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
          add_zero]
      have hnil : (encList encBits ([] : List (List Bool))).length = 0 := by
        simp only [length_encList, List.map_nil, List.sum_nil]
      have hEq1 : (encFROSTForkState ⟨(word, ⟨true, state.nextIdx⟩) :: state.roCache,
          state.signedMsgs, state.nextIdx + 1, state.simIdx⟩).length =
          (encFROSTForkState ⟨[(word, ⟨true, state.nextIdx⟩)] ++ state.roCache,
            [] ++ state.signedMsgs, state.nextIdx + 1, state.simIdx⟩).length := rfl
      have hEq2 : (encFROSTForkState state).length =
          (encFROSTForkState ⟨state.roCache, state.signedMsgs, state.nextIdx,
            state.simIdx⟩).length := rfl
      dsimp only
      omega

private theorem frostForkSignSome_pts_poly :
    ∃ c1 d1, ∀ q : FROSTPtsPolyInput F,
      (encList encBits ((decFROSTSignReq.decode q.reqWord).quorum.map fun i =>
        F.frostBindPayload q.static.desc q.static.pk i (decFROSTSignReq.decode q.reqWord).msg
          (F.frostSimCommitsB q.static.desc (decFROSTSignReq.decode q.reqWord).quorum
            q.static.corrupt q.static.vks (decFROSTSignReq.decode q.reqWord).corruptCommits
            (((decFROSTSignReq.decode q.reqWord).quorum.filter fun j =>
              !q.static.corrupt.contains j).zip q.bundle.nonces)
            (ofBits q.bundle.challenge)))).length ≤
        c1 * ((encFROSTPtsPolyInput F q).length + 1) ^ d1 := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hcom := F.computableInPolyTime_frostForkReqCommitsB
    (enc := encFROSTPtsPolyInput F) (static := FROSTPtsPolyInput.static)
    (reqWord := FROSTPtsPolyInput.reqWord) (bundle := FROSTPtsPolyInput.bundle)
    (by fun_prop) (by fun_prop) (by fun_prop)
  have hptsStep : ComputableInPolyTime
      (fun q : FROSTPtsPolyInput F × ℕ =>
        let req := decFROSTSignReq.decode q.1.reqWord
        let commitsB := F.frostSimCommitsB q.1.static.desc req.quorum q.1.static.corrupt
          q.1.static.vks req.corruptCommits
          ((req.quorum.filter fun j => !q.1.static.corrupt.contains j).zip q.1.bundle.nonces)
          (ofBits q.1.bundle.challenge)
        F.frostBindPayload q.1.static.desc q.1.static.pk q.2 req.msg commitsB)
      (encProd (encFROSTPtsPolyInput F) encNat) encBits :=
    (F.computableInPolyTime_frostBindPayload (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (hcom.comp (by fun_prop))).of_enc_eq fun _ => rfl
  have hpts : ComputableInPolyTime
      (fun q : FROSTPtsPolyInput F => (decFROSTSignReq.decode q.reqWord).quorum.map fun i =>
        F.frostBindPayload q.static.desc q.static.pk i (decFROSTSignReq.decode q.reqWord).msg
          (F.frostSimCommitsB q.static.desc (decFROSTSignReq.decode q.reqWord).quorum
            q.static.corrupt q.static.vks (decFROSTSignReq.decode q.reqWord).corruptCommits
            (((decFROSTSignReq.decode q.reqWord).quorum.filter fun j =>
              !q.static.corrupt.contains j).zip q.bundle.nonces)
            (ofBits q.bundle.challenge)))
      (encFROSTPtsPolyInput F) (encList encBits) :=
    ComputableInPolyTime.mapWithInput
      (show ComputableInPolyTime (fun q : FROSTPtsPolyInput F =>
        (decFROSTSignReq.decode q.reqWord).quorum)
        (encFROSTPtsPolyInput F) (encList encNat) by fun_prop) hptsStep
  obtain ⟨B, hBp, hBl⟩ := hpts.polyBounded_length
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hBp
  exact ⟨c, d, fun q => (hBl q).trans (hcd _)⟩

private theorem frostForkSignSome_sig_poly
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d)) :
    ∃ c2 d2, ∀ p : FROSTSigPolyInput F,
      (F.frostSigPayload p.pts.static.desc
        (F.frostGroupCommitWord isElem p.pts.static.desc
          (((F.frostSimCommitsB p.pts.static.desc
            (decFROSTSignReq.decode p.pts.reqWord).quorum p.pts.static.corrupt
            p.pts.static.vks (decFROSTSignReq.decode p.pts.reqWord).corruptCommits
            (((decFROSTSignReq.decode p.pts.reqWord).quorum.filter fun j =>
              !p.pts.static.corrupt.contains j).zip p.pts.bundle.nonces)
            (ofBits p.pts.bundle.challenge)).map Prod.snd).zip (p.rhoBits.map ofBits)))
        p.pts.static.pk (decFROSTSignReq.decode p.pts.reqWord).msg).length ≤
        c2 * ((encFROSTSigPolyInput F p).length + 1) ^ d2 := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hcom := F.computableInPolyTime_frostForkReqCommitsB
    (enc := encFROSTSigPolyInput F) (static := fun p : FROSTSigPolyInput F => p.pts.static)
    (reqWord := fun p => p.pts.reqWord) (bundle := fun p => p.pts.bundle)
    (by fun_prop) (by fun_prop) (by fun_prop)
  have hcsnd : ComputableInPolyTime
      (fun p : FROSTSigPolyInput F =>
        let req := decFROSTSignReq.decode p.pts.reqWord
        (F.frostSimCommitsB p.pts.static.desc req.quorum p.pts.static.corrupt p.pts.static.vks
          req.corruptCommits
          ((req.quorum.filter fun j => !p.pts.static.corrupt.contains j).zip p.pts.bundle.nonces)
          (ofBits p.pts.bundle.challenge)).map Prod.snd)
      (encFROSTSigPolyInput F) (encList encFROSTCommitWord) :=
    ComputableInPolyTime.mapWithInput hcom (by fun_prop)
  have hrho : ComputableInPolyTime (fun p : FROSTSigPolyInput F => p.rhoBits.map ofBits)
      (encFROSTSigPolyInput F) (encList encNat) :=
    ComputableInPolyTime.mapWithInput (by fun_prop)
      (ComputableInPolyTime.bitsToNat.comp (by fun_prop))
  have hd : ComputableInPolyTime (fun p : FROSTSigPolyInput F => p.pts.static.desc)
      (encFROSTSigPolyInput F) F.encDesc := by fun_prop
  have hR := F.computableInPolyTime_frostGroupCommitWord hisElem hmem hd
    ((ComputableInPolyTime.zip encFROSTCommitWord encNat).comp (hcsnd.prod hrho))
  have hsig := F.computableInPolyTime_frostSigPayload hd hR
    (show ComputableInPolyTime (fun p : FROSTSigPolyInput F => p.pts.static.pk)
      (encFROSTSigPolyInput F) encBits by fun_prop)
    (show ComputableInPolyTime
      (fun p : FROSTSigPolyInput F => (decFROSTSignReq.decode p.pts.reqWord).msg)
      (encFROSTSigPolyInput F) encBits by fun_prop)
  obtain ⟨B, hBp, hBl⟩ := hsig.polyBounded_length
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hBp
  exact ⟨c, d, fun p => by
    simpa only [encBits_apply, Function.comp_apply] using (hBl p).trans (hcd _)⟩

private theorem frostForkSignCore_add_entries_bound {N c0 d0 c1 d1 c2 d2 : ℕ}
    {req : FROSTSignReq} {banks : FROSTForkBanks} {bindRes : FROSTBindAcc}
    {d : F.Desc} {pk : List Bool} {commitsB : List (ℕ × FROSTCommitWord)} {sigPt : List Bool}
    (hBanksN : (encFROSTForkBanks banks).length ≤ N)
    (hqLen : req.quorum.length ≤ c0 * (N + 1) ^ d0)
    (hptsB : (encList encBits (req.quorum.map fun i => F.frostBindPayload d pk i req.msg
        commitsB)).length ≤ c1 * 7 ^ d1 * (N + 1) ^ d1)
    (hsigB : sigPt.length ≤ c2 * (20 + 2 * c0) ^ d2 * (N + 1) ^ ((d0 + 1) * d2))
    (hbi : bindRes.added.length ≤ req.quorum.length ∧
      ∀ e ∈ bindRes.added, e.2.isAnswer = true ∧ e.2.index < banks.answers.length ∧
        ∃ i ∈ req.quorum, e.1 = F.frostBindPayload d pk i req.msg commitsB)
    {roCache : List FROSTForkEntry} {simIdx : ℕ} (hsim : simIdx ≤ banks.simBundles.length) :
    let roCache' := bindRes.added ++ roCache
    let roCache'' := if (roCache'.lookup sigPt).isSome then roCache'
      else (sigPt, ⟨false, simIdx⟩) :: roCache'
    ∃ extra : List FROSTForkEntry,
      roCache'' = extra ++ roCache ∧
      (encList encFROSTForkEntry extra).length ≤
        (c0 * (N + 1) ^ d0) * (2 * (2 * (c1 * 7 ^ d1 * (N + 1) ^ d1) + 1 + (3 + N)) + 1) +
          (2 * (2 * (c2 * (20 + 2 * c0) ^ d2 * (N + 1) ^ ((d0 + 1) * d2)) + 1 + (3 + N)) + 1) := by
  have hBindE : (encList encFROSTForkEntry bindRes.added).length ≤
      c0 * (N + 1) ^ d0 * (2 * (2 * (c1 * 7 ^ d1 * (N + 1) ^ d1) + 1 + (3 + N)) + 1) := by
    rw [length_encList]
    refine le_trans (Cslib.Tactic.CircuitBound.sum_map_le_length_mul
      (B := 2 * (2 * (c1 * 7 ^ d1 * (N + 1) ^ d1) + 1 + (3 + N)) + 1) fun e he => ?_)
      (Nat.mul_le_mul_right _ (hbi.1.trans hqLen))
    rcases hbi.2 e he with ⟨_, hidx, i, hi, heq⟩
    have hpt : e.1.length ≤ c1 * 7 ^ d1 * (N + 1) ^ d1 := by
      have hmem : e.1 ∈ req.quorum.map fun j => F.frostBindPayload d pk j req.msg commitsB :=
        heq ▸ List.mem_map_of_mem hi
      exact (length_le_encList_of_mem encBits hmem |>.trans (by simp [encBits_apply])).trans hptsB
    have hidxN : e.2.index ≤ N :=
      hidx.le.trans ((length_le_length_encList encBits _).trans
        ((encFROSTForkBanks_answers_length_le banks).trans hBanksN))
    have hb1 : (encBool e.2.isAnswer).length ≤ 1 := by simp [encBool]
    enc_len [encFROSTForkEntry, encFROSTForkTag_apply, encFROSTForkTagFields]
  dsimp only
  split_ifs
  · exact ⟨bindRes.added, rfl, hBindE.trans (Nat.le_add_right _ _)⟩
  · refine ⟨(sigPt, ⟨false, simIdx⟩) :: bindRes.added, rfl, ?_⟩
    have hsimN : simIdx ≤ N :=
      hsim.trans ((length_le_length_encList encFROSTSimBundle _).trans
        ((encFROSTForkBanks_simBundles_length_le banks).trans hBanksN))
    have hE : (encFROSTForkEntry (sigPt, ⟨false, simIdx⟩)).length ≤
        2 * (c2 * (20 + 2 * c0) ^ d2 * (N + 1) ^ ((d0 + 1) * d2)) + 1 + (3 + N) := by
      enc_len [encFROSTForkEntry, encFROSTForkTag_apply, encFROSTForkTagFields]
    rw [length_encList, List.map_cons, List.sum_cons, ← length_encList]
    omega

private theorem frostForkSignSome_arith_left {N c0 d0 c1 d1 c2 d2 : ℕ} :
    let P := N + 1
    let D := (d0 + 2) * (d2 + 1) + d1 + 4
    let M := (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) * P ^ D
    c0 * P ^ d0 * (2 * (2 * (c1 * 7 ^ d1 * P ^ d1) + 1 + (3 + N)) + 1) ≤ 13 * M := by
  intro P D M
  have hPpos : 1 ≤ P := Nat.succ_pos N
  set X := (c1 + 1) * 8 ^ (d1 + 1) * P ^ (d1 + 1)
  have hX1 : c1 * 7 ^ d1 * P ^ d1 ≤ X := by
    have h7 : 7 ^ d1 ≤ 8 ^ (d1 + 1) :=
      (Nat.pow_le_pow_left (by omega : 7 ≤ 8) d1).trans (Nat.pow_le_pow_right (by omega)
        (Nat.le_succ d1))
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ c1) h7)
      (Nat.pow_le_pow_right hPpos (Nat.le_succ d1))
  have hX2 : P ≤ X := by
    have h1 : 1 ≤ (c1 + 1) * 8 ^ (d1 + 1) :=
      Nat.mul_pos (Nat.succ_pos c1) (Nat.pow_pos (by omega))
    calc P = 1 * P ^ 1 := by simp
      _ ≤ (c1 + 1) * 8 ^ (d1 + 1) * P ^ (d1 + 1) :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_right hPpos (Nat.le_add_left 1 d1))
  have hA1 : 2 * (2 * (c1 * 7 ^ d1 * P ^ d1) + 1 + (3 + N)) + 1 ≤ 13 * X := by
    have hP3 : 3 + N = P + 2 := by omega
    have h1_le_P : 1 ≤ P := hPpos
    omega
  have hXM : (c0 + 1) * P ^ d0 * X ≤ M := by
    have hpow : P ^ d0 * P ^ (d1 + 1) ≤ P ^ D := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right hPpos (by dsimp only [D]; nlinarith)
    have h20 : 1 ≤ (c2 + 1) * (20 + 2 * c0) ^ (d2 + 1) :=
      Nat.mul_pos (Nat.succ_pos c2) (Nat.pow_pos (by omega))
    calc (c0 + 1) * P ^ d0 * X
        = ((c0 + 1) * (c1 + 1) * 8 ^ (d1 + 1)) * (1 * (P ^ d0 * P ^ (d1 + 1))) := by ring
      _ ≤ ((c0 + 1) * (c1 + 1) * 8 ^ (d1 + 1)) *
            (((c2 + 1) * (20 + 2 * c0) ^ (d2 + 1)) * P ^ D) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h20 hpow)
      _ = M := by dsimp only [M]; ring
  calc c0 * P ^ d0 * (2 * (2 * (c1 * 7 ^ d1 * P ^ d1) + 1 + (3 + N)) + 1)
      ≤ (c0 + 1) * P ^ d0 * (13 * X) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ c0)) hA1
    _ = 13 * ((c0 + 1) * P ^ d0 * X) := by ring
    _ ≤ 13 * M := Nat.mul_le_mul_left 13 hXM

private theorem frostForkSignSome_arith_right {N c0 d0 c1 d1 c2 d2 : ℕ} :
    let P := N + 1
    let D := (d0 + 2) * (d2 + 1) + d1 + 4
    let M := (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) * P ^ D
    2 * (2 * (c2 * (20 + 2 * c0) ^ d2 * P ^ ((d0 + 1) * d2)) + 1 + (3 + N)) + 1 ≤ 13 * M := by
  intro P D M
  have hPpos : 1 ≤ P := Nat.succ_pos N
  have hpowD : ∀ k ≤ D, P ^ k ≤ P ^ D := fun _ hk => Nat.pow_le_pow_right hPpos hk
  have hD2 : (d0 + 1) * d2 + 1 ≤ D := by dsimp only [D]; nlinarith
  have hc2 : c2 * (20 + 2 * c0) ^ d2 * P ^ ((d0 + 1) * d2) ≤ M := by
    have h1 : 1 ≤ (c0 + 1) * (c1 + 1) := Nat.mul_pos (Nat.succ_pos c0) (Nat.succ_pos c1)
    have h8 : 1 ≤ 8 ^ (d1 + 1) := Nat.pow_pos (by omega)
    have h20 : (20 + 2 * c0) ^ d2 ≤ (20 + 2 * c0) ^ (d2 + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ d2)
    have hpre : c2 * (20 + 2 * c0) ^ d2 ≤
        (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) := by
      calc c2 * (20 + 2 * c0) ^ d2 = 1 * (c2 * 1 * (20 + 2 * c0) ^ d2) := by ring
        _ ≤ ((c0 + 1) * (c1 + 1)) * ((c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ c2) h8) h20)
        _ = (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) := by ring
    exact Nat.mul_le_mul hpre (hpowD _ (by omega))
  have hP_M : P ≤ M := by
    have hpre : 1 ≤ (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos c0) (Nat.succ_pos c1))
        (Nat.succ_pos c2)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
    calc P = 1 * P ^ 1 := by simp
      _ ≤ M := Nat.mul_le_mul hpre (hpowD 1 (by omega))
  omega

private theorem frostForkSignSome_arith {N c0 d0 c1 d1 c2 d2 eLen mLen : ℕ}
    (hmLen : mLen ≤ 2 * (c0 * (N + 1) ^ d0) + 1)
    (hexEnc : eLen ≤ c0 * (N + 1) ^ d0 *
        (2 * (2 * (c1 * 7 ^ d1 * (N + 1) ^ d1) + 1 + (3 + N)) + 1) +
        (2 * (2 * (c2 * (20 + 2 * c0) ^ d2 * (N + 1) ^ ((d0 + 1) * d2)) + 1 + (3 + N)) + 1)) :
    2 * eLen + 2 * mLen + 2 * N + 3 ≤
      (100 * (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) + 100) *
        (N + 1) ^ ((d0 + 2) * (d2 + 1) + d1 + 4) := by
  set P := N + 1
  set D := (d0 + 2) * (d2 + 1) + d1 + 4
  set M := (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) * P ^ D
  have hPpos : 1 ≤ P := Nat.succ_pos N
  have hpre : 1 ≤ (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos c0) (Nat.succ_pos c1))
      (Nat.succ_pos c2)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hpowD : ∀ k ≤ D, P ^ k ≤ P ^ D := fun _ hk => Nat.pow_le_pow_right hPpos hk
  have hA := frostForkSignSome_arith_left (N := N) (c0 := c0) (d0 := d0) (c1 := c1) (d1 := d1)
    (c2 := c2) (d2 := d2)
  have hB := frostForkSignSome_arith_right (N := N) (c0 := c0) (d0 := d0) (c1 := c1) (d1 := d1)
    (c2 := c2) (d2 := d2)
  have hc0M : c0 * P ^ d0 ≤ M := by
    have h1 : 1 ≤ (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos c1) (Nat.succ_pos c2))
        (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
    calc c0 * P ^ d0 ≤ (c0 + 1) * 1 * P ^ D :=
        Nat.mul_le_mul (by omega) (hpowD d0 (by dsimp only [D]; nlinarith))
      _ ≤ (c0 + 1) * ((c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1)) * P ^ D :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
      _ = M := by dsimp only [M]; ring
  have hP_M : P ≤ M := by
    calc P = 1 * P ^ 1 := by simp
      _ ≤ M := Nat.mul_le_mul hpre (hpowD 1 (by omega))
  have he : eLen ≤ 13 * M + 13 * M := hexEnc.trans (add_le_add hA hB)
  have hm : mLen ≤ 2 * M + 1 :=
    hmLen.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc0M) 1)
  have hN : N ≤ M := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hP_M)
  have h1M : 1 ≤ M := hPpos.trans hP_M
  have hfin : 2 * eLen + 2 * mLen + 2 * N + 3 ≤ 100 * M := by omega
  calc 2 * eLen + 2 * mLen + 2 * N + 3 ≤ 100 * M := hfin
    _ ≤ (100 * (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) + 100) *
          P ^ D := by
        rw [Nat.add_mul]
        exact le_trans (le_of_eq (by dsimp only [M]; ring)) (Nat.le_add_right _ _)

private theorem frostForkSignSome_sig_bound {c0 d0 c1 d1 c2 d2 : ℕ}
    (h1 : ∀ q : FROSTPtsPolyInput F,
      (encList encBits ((decFROSTSignReq.decode q.reqWord).quorum.map fun i =>
        F.frostBindPayload q.static.desc q.static.pk i (decFROSTSignReq.decode q.reqWord).msg
          (F.frostSimCommitsB q.static.desc (decFROSTSignReq.decode q.reqWord).quorum
            q.static.corrupt q.static.vks (decFROSTSignReq.decode q.reqWord).corruptCommits
            (((decFROSTSignReq.decode q.reqWord).quorum.filter fun j =>
              !q.static.corrupt.contains j).zip q.bundle.nonces)
            (ofBits q.bundle.challenge)))).length ≤
        c1 * ((encFROSTPtsPolyInput F q).length + 1) ^ d1)
    {isElem : F.Desc × List Bool → Bool}
    (h2 : ∀ p : FROSTSigPolyInput F,
      (F.frostSigPayload p.pts.static.desc
        (F.frostGroupCommitWord isElem p.pts.static.desc
          (((F.frostSimCommitsB p.pts.static.desc
            (decFROSTSignReq.decode p.pts.reqWord).quorum p.pts.static.corrupt
            p.pts.static.vks (decFROSTSignReq.decode p.pts.reqWord).corruptCommits
            (((decFROSTSignReq.decode p.pts.reqWord).quorum.filter fun j =>
              !p.pts.static.corrupt.contains j).zip p.pts.bundle.nonces)
            (ofBits p.pts.bundle.challenge)).map Prod.snd).zip (p.rhoBits.map ofBits)))
        p.pts.static.pk (decFROSTSignReq.decode p.pts.reqWord).msg).length ≤
        c2 * ((encFROSTSigPolyInput F p).length + 1) ^ d2)
    {static : FROSTForkStatic F} {reqWord : List Bool}
    {bundle : FROSTSimBundle} {N : ℕ} {rhoBits : List (List Bool)}
    (hStaticN : (encFROSTForkStatic F static).length ≤ N) (hReqN : reqWord.length ≤ N)
    (hbundle : (encFROSTSimBundle bundle).length ≤ N)
    (hrhoLen : (encList encBits rhoBits).length ≤ c0 * (N + 1) ^ d0 * (2 * N + 1)) :
    (encList encBits ((decFROSTSignReq.decode reqWord).quorum.map fun i =>
      F.frostBindPayload static.desc static.pk i (decFROSTSignReq.decode reqWord).msg
        (F.frostSimCommitsB static.desc (decFROSTSignReq.decode reqWord).quorum static.corrupt
          static.vks (decFROSTSignReq.decode reqWord).corruptCommits
          (((decFROSTSignReq.decode reqWord).quorum.filter fun j =>
            !static.corrupt.contains j).zip bundle.nonces) (ofBits bundle.challenge)))).length ≤
        c1 * 7 ^ d1 * (N + 1) ^ d1 ∧
      (F.frostSigPayload static.desc
        (F.frostGroupCommitWord isElem static.desc
          (((F.frostSimCommitsB static.desc (decFROSTSignReq.decode reqWord).quorum static.corrupt
            static.vks (decFROSTSignReq.decode reqWord).corruptCommits
            (((decFROSTSignReq.decode reqWord).quorum.filter fun j =>
              !static.corrupt.contains j).zip bundle.nonces)
            (ofBits bundle.challenge)).map Prod.snd).zip (rhoBits.map ofBits)))
        static.pk (decFROSTSignReq.decode reqWord).msg).length ≤
        c2 * (20 + 2 * c0) ^ d2 * (N + 1) ^ ((d0 + 1) * d2) := by
  have hqIn : (encFROSTPtsPolyInput F ⟨static, reqWord, bundle⟩).length ≤ 6 * N + 6 := by
    enc_len [encFROSTPtsPolyInput_apply, encFROSTPtsPolyInputFields]
  have hptsB := (h1 ⟨static, reqWord, bundle⟩).trans (by
    calc c1 * ((encFROSTPtsPolyInput F ⟨static, reqWord, bundle⟩).length + 1) ^ d1 ≤
        c1 * (7 * (N + 1)) ^ d1 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d1)
      _ = c1 * 7 ^ d1 * (N + 1) ^ d1 := by rw [Nat.mul_pow, Nat.mul_assoc])
  have hsigIn : (encFROSTSigPolyInput F ⟨⟨static, reqWord, bundle⟩, rhoBits⟩).length + 1 ≤
      (15 + 2 * c0) * (N + 1) ^ (d0 + 1) := by
    set B := (N + 1) ^ d0 * (N + 1)
    have h1pow : 6 * N + 7 ≤ 7 * B := by
      have := Nat.le_self_pow (Nat.succ_ne_zero d0) (N + 1)
      rw [Nat.pow_succ] at this
      omega
    have h2n : 2 * N + 1 ≤ 2 * (N + 1) := by omega
    have hmul : c0 * (N + 1) ^ d0 * (2 * N + 1) ≤ 2 * c0 * B :=
      (Nat.mul_le_mul_left (c0 * (N + 1) ^ d0) h2n).trans_eq (by dsimp only [B]; ring)
    have hd_eq : (15 + 2 * c0) * B = 15 * B + 2 * c0 * B := by ring
    have hsigLen : (encFROSTSigPolyInput F ⟨⟨static, reqWord, bundle⟩, rhoBits⟩).length ≤
        2 * (6 * N + 6) + 1 + c0 * (N + 1) ^ d0 * (2 * N + 1) := by
      enc_len [encFROSTSigPolyInput_apply, encFROSTSigPolyInputFields]
    rw [Nat.pow_succ]
    dsimp only [B] at hd_eq hmul h1pow ⊢
    omega
  have hsigB := (h2 ⟨⟨static, reqWord, bundle⟩, rhoBits⟩).trans (by
    calc c2 * ((encFROSTSigPolyInput F ⟨⟨static, reqWord, bundle⟩, rhoBits⟩).length + 1) ^ d2 ≤
        c2 * ((15 + 2 * c0) * (N + 1) ^ (d0 + 1)) ^ d2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsigIn d2)
      _ ≤ c2 * (20 + 2 * c0) ^ d2 * (N + 1) ^ ((d0 + 1) * d2) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left (by omega) d2)))
  exact ⟨hptsB, hsigB⟩

private theorem frostForkSign_req_bounds {req : FROSTSignReq} {B : ℕ}
    (hdecB : (encFROSTSignReq req).length ≤ B) :
    req.quorum.length ≤ B ∧ (encList encBits [req.msg]).length ≤ 2 * B + 1 := by
  have hqLen : req.quorum.length ≤ B :=
    (length_le_length_encList encNat req.quorum).trans
      ((encFROSTSignReq_quorum_length_le req).trans hdecB)
  have hmsgLen : req.msg.length ≤ B := by
    have h := encFROSTSignReq_msg_length_le req
    simp only [encBits_apply] at h
    omega
  have hmLen : (encList encBits [req.msg]).length ≤ 2 * B + 1 := by
    enc_len
  exact ⟨hqLen, hmLen⟩

private theorem frostForkSign_rhoLen_bound {ws : List (List Bool)} {B N : ℕ}
    (hlen : ws.length ≤ B) (hw : ∀ w ∈ ws, w.length ≤ N) :
    (encList encBits ws).length ≤ B * (2 * N + 1) := by
  rw [length_encList]
  have hm : (ws.map fun a => 2 * (encBits a).length + 1).sum ≤ ws.length * (2 * N + 1) :=
    Cslib.Tactic.CircuitBound.sum_map_le_length_mul fun w hwMem =>
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hw w hwMem)) 1
  exact hm.trans (Nat.mul_le_mul_right _ hlen)

private theorem frostForkSignSome_growth_bound
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d)) :
    ∃ (cS dS : ℕ),
      ∀ (caller : FROSTForkCaller F) (reqWord : List Bool) (state : FROSTForkState),
        FROSTForkInvariant caller.banks state →
        FROSTForkInvariant caller.banks
            (F.frostForkStep isElem caller.static caller.banks (false, reqWord) state).2 ∧
        (encFROSTForkState
            (F.frostForkStep isElem caller.static caller.banks (false, reqWord) state).2).length ≤
          (encFROSTForkState state).length +
            cS * ((encProd (encFROSTForkCaller F) encBits (caller, reqWord)).length + 1) ^ dS := by
  obtain ⟨B0, hB0, h0l⟩ := decFROSTSignReq.computableInPolyTime.polyBounded_length
  obtain ⟨c0, d0, h0⟩ := polynomiallyBounded_iff_le.mp hB0
  obtain ⟨c1, d1, h1⟩ := F.frostForkSignSome_pts_poly
  obtain ⟨c2, d2, h2⟩ := F.frostForkSignSome_sig_poly hisElem hmem
  let dA := (d0 + 2) * (d2 + 1) + d1 + 4
  let cA := 100 * (c0 + 1) * (c1 + 1) * (c2 + 1) * 8 ^ (d1 + 1) * (20 + 2 * c0) ^ (d2 + 1) + 100
  refine ⟨cA, dA, fun caller reqWord state ⟨hs1, hs2⟩ => ?_⟩
  set N := (encProd (encFROSTForkCaller F) encBits (caller, reqWord)).length
  have hStaticN : (encFROSTForkStatic F caller.static).length ≤ N := by
    have h := encFROSTForkCaller_static_length_le F caller
    enc_len [N]
  have hBanksN : (encFROSTForkBanks caller.banks).length ≤ N := by
    have h := encFROSTForkCaller_banks_length_le F caller
    enc_len [N]
  have hReqN : reqWord.length ≤ N := by enc_len [N]
  simp only [frostForkStep, Bool.false_eq_true, ite_false, frostForkSignCore]
  split_ifs with hval
  · cases hg : caller.banks.simBundles[state.simIdx]? with
    | none => exact ⟨⟨hs1, hs2⟩, Nat.le_add_right _ _⟩
    | some bundle =>
      set req := decFROSTSignReq.decode reqWord
      set commitsB := F.frostSimCommitsB caller.static.desc req.quorum caller.static.corrupt
        caller.static.vks req.corruptCommits
        ((req.quorum.filter fun i => !caller.static.corrupt.contains i).zip bundle.nonces)
        (ofBits bundle.challenge)
      set bindRes := F.frostBindFold caller.static.desc caller.static.pk req.msg commitsB
        caller.banks state.roCache state.nextIdx req.quorum
      have hbi := F.frostBindFold_inv caller.static.desc caller.static.pk req.msg commitsB
        caller.banks state.roCache req.quorum hs1
      have hsim : state.simIdx < caller.banks.simBundles.length :=
        (List.getElem?_eq_some_iff.mp hg).1
      refine ⟨⟨by dsimp only; exact hbi.2.2.1, hsim⟩, ?_⟩
      have hbundle : (encFROSTSimBundle bundle).length ≤ N :=
        (length_le_encList_of_mem encFROSTSimBundle (List.mem_of_getElem? hg)).trans
          ((encFROSTForkBanks_simBundles_length_le caller.banks).trans hBanksN)
      have hdecB : (encFROSTSignReq req).length ≤ c0 * (N + 1) ^ d0 :=
        (h0l reqWord).trans ((h0 reqWord.length).trans
          (Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left (Nat.add_le_add_right hReqN 1) d0)))
      obtain ⟨hqLen, hmLen⟩ := frostForkSign_req_bounds hdecB
      have hrhoLen : (encList encBits bindRes.rhos).length ≤ c0 * (N + 1) ^ d0 * (2 * N + 1) :=
        frostForkSign_rhoLen_bound (hbi.1.trans hqLen) fun w hw =>
          (hbi.2.2.2.1 w hw).trans hBanksN
      obtain ⟨hptsB, hsigB⟩ := F.frostForkSignSome_sig_bound h1 h2 hStaticN hReqN hbundle hrhoLen
      rcases F.frostForkSignCore_add_entries_bound hBanksN hqLen hptsB hsigB
        ⟨hbi.2.1, hbi.2.2.2.2⟩ hsim.le (roCache := state.roCache) with ⟨extra, hroEq, hexEnc⟩
      have hnextN : bindRes.nextIdx ≤ state.nextIdx + N := by
        have h1b : caller.banks.answers.length ≤ N :=
          (length_le_length_encList encBits _).trans
            ((encFROSTForkBanks_answers_length_le caller.banks).trans hBanksN)
        exact hbi.2.2.1.trans (h1b.trans (Nat.le_add_left _ _))
      have hlenSt := length_frostForkState_add extra [req.msg] state.roCache state.signedMsgs
        state.nextIdx state.simIdx bindRes.nextIdx (state.simIdx + 1) N hnextN (by omega)
      dsimp only at hroEq ⊢
      rw [hroEq, show req.msg :: state.signedMsgs = [req.msg] ++ state.signedMsgs from rfl]
      exact hlenSt.trans (Nat.add_le_add_left (frostForkSignSome_arith hmLen hexEnc) _)
  · exact ⟨⟨hs1, hs2⟩, Nat.le_add_right _ _⟩

/-- Guarded saved-coin replay run of a forger machine against `frostForkStep`. -/
@[expose] noncomputable def frostForkRun (isElem : F.Desc × List Bool → Bool)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg : ℕ) (caller : FROSTForkCaller F) :
    ProbComp (List Bool × FROSTForkState) :=
  let inp := (encProd encUnary encBits) (caller.secParam, caller.forgeIn)
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (fun req state => pure (F.frostForkStep isElem caller.static caller.banks req state)))
    (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
      (List.take (c * (inp.length + 1) ^ deg) caller.coins) inp)).run
    ⟨[], [], 0, 0⟩

private theorem computableInPolyTime_frostForkPrep (c deg : ℕ) :
    ComputableInPolyTime
      (fun caller : FROSTForkCaller F =>
        let inp := (encProd encUnary encBits) (caller.secParam, caller.forgeIn)
        (List.take (c * (inp.length + 1) ^ deg) caller.coins, inp))
      (encFROSTForkCaller F) (encProd encBits encBits) := by
  have hinp : ComputableInPolyTime
      (fun caller : FROSTForkCaller F =>
        (encProd encUnary encBits) (caller.secParam, caller.forgeIn))
      (encFROSTForkCaller F) encBits :=
    ComputableInPolyTime.encoding_comp (by fun_prop)
  have hlen : ComputableInPolyTime
      (fun caller : FROSTForkCaller F =>
        c * (((encProd encUnary encBits) (caller.secParam, caller.forgeIn)).length + 1) ^ deg)
      (encFROSTForkCaller F) encUnary := by
    have _ := ComputableInPolyTime.length_bits.comp hinp
    polytime
  have htake := ComputableInPolyTime.bitsTake.comp
    ((show ComputableInPolyTime (fun caller : FROSTForkCaller F => caller.coins)
      (encFROSTForkCaller F) encBits by fun_prop).prod hlen)
  exact htake.prod hinp

private theorem isPPTOn_frostForkRun
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg : ℕ)
    (hmachine : IsOraclePPTOn (encProd encBits encBits) encBits fun p =>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2) :
    IsPPTOn (encFROSTForkCaller F) (encProd encBits encFROSTForkState)
      (F.frostForkRun isElem machine c deg) := by
  have hhandler : IsPPTOn
      (encHandlerCall (encFROSTForkCaller F) encBool encFROSTForkState)
      (encProd encBits encFROSTForkState)
      (fun x : FROSTForkCaller F × (Bool × List Bool) × FROSTForkState =>
        (pure (F.frostForkStep isElem x.1.static x.1.banks x.2.1 x.2.2) :
          ProbComp (List Bool × FROSTForkState))) :=
    ((F.computableInPolyTime_frostForkStep hisElem hmem).comp (show ComputableInPolyTime
      (fun x : FROSTForkCaller F × (Bool × List Bool) × FROSTForkState =>
        (x.1.static, x.1.banks, x.2.1, x.2.2))
      (encHandlerCall (encFROSTForkCaller F) encBool encFROSTForkState)
      (encProd (encFROSTForkStatic F) (encProd encFROSTForkBanks
        (encProd (encProd encBool encBits) encFROSTForkState))) by fun_prop)).isPPTOn
  obtain ⟨cS, dS, hS⟩ := F.frostForkSignSome_growth_bound hisElem hmem
  let cG := 100 + cS
  let dG := max 1 dS
  refine hmachine.run_interpret_preprocess_of_bounded_growth
    (F.computableInPolyTime_frostForkPrep c deg) hhandler (ComputableInPolyTime.const _)
    (fun caller state => FROSTForkInvariant caller.banks state)
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (growth := fun caller w =>
      cG * ((encProd (encFROSTForkCaller F) encBits (caller, w)).length + 1) ^ dG)
    ⟨fun m => cG * (m + 1) ^ dG, by fun_prop, fun _ => le_rfl⟩ ?_
  intro caller req state hinv res hres
  supp_cases hres
  rcases req with ⟨b, w⟩
  set N := (encProd (encFROSTForkCaller F) encBits (caller, w)).length
  cases b with
  | true =>
    rcases F.frostForkStep_ro_growth caller w state isElem hinv with ⟨h1, h2⟩
    refine ⟨h1, h2.trans (Nat.add_le_add_left ?_ _)⟩
    have h1n : N + 1 ≤ (N + 1) ^ dG := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ N + 1) (le_max_left 1 dS)
    exact Nat.mul_le_mul (Nat.le_add_right 100 cS) h1n
  | false =>
    rcases hS caller w state hinv with ⟨h1, h2⟩
    refine ⟨h1, h2.trans (Nat.add_le_add_left ?_ _)⟩
    exact Nat.mul_le_mul (Nat.le_add_left _ _)
      (Nat.pow_le_pow_right (by omega : 1 ≤ N + 1) (le_max_right 1 dS))

/-! ### 5. Final check, two-pass forking adversary, and extraction -/

/-- Final check of one native FROST forking pass: rejects previously signed messages, looks up the
forgery challenge in `state.roCache` or the next fresh bank slot, verifies the Schnorr signature,
and returns a `FROSTForkResult`. -/
@[expose] def frostForkFinal (d : F.Desc) (pk : List Bool) (banks : FROSTForkBanks)
    (out : List Bool × FROSTForkState) : FROSTForkResult :=
  let resWord := (Decoder.bits.pair Decoder.bits).decode out.1
  let msg := resWord.1
  let tz := (Decoder.bits.pair Decoder.bits).decode resWord.2
  let state := out.2
  if state.signedMsgs.contains msg then ⟨0, [], []⟩
  else
    let sigPt := F.frostSigPayload d tz.1 pk msg
    let ch : ℕ × List Bool :=
      (state.roCache.lookup sigPt).elim
        (state.nextIdx, banks.answers.getD state.nextIdx [])
        fun tag => if tag.isAnswer then (tag.index, frostROLookupWord banks tag)
          else (banks.answers.length, [])
    if ch.1 < banks.answers.length && F.encodeSchnorrVerify d pk tz.1 ch.2 tz.2 then
      ⟨ch.1 + 1, ch.2, tz.2⟩
    else ⟨0, [], []⟩

private theorem computableInPolyTime_frostForkFinalCh :
    ComputableInPolyTime
      (fun x : FROSTForkFinalInput F =>
        let resWord := (Decoder.bits.pair Decoder.bits).decode x.outWord
        let tz := (Decoder.bits.pair Decoder.bits).decode resWord.2
        (x.state.roCache.lookup (F.frostSigPayload x.desc tz.1 x.pk resWord.1)).elim
          (x.state.nextIdx, x.banks.answers.getD x.state.nextIdx [])
          fun tag => if tag.isAnswer then (tag.index, frostROLookupWord x.banks tag)
            else (x.banks.answers.length, []))
      (encFROSTForkFinalInput F) (encProd encUnary encBits) := by
  let E := encFROSTForkFinalInput F
  have hdec := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hmsg : ComputableInPolyTime
      (fun x : FROSTForkFinalInput F => ((Decoder.bits.pair Decoder.bits).decode x.outWord).1)
      E encBits := by fun_prop
  have htz1 : ComputableInPolyTime
      (fun x : FROSTForkFinalInput F =>
        ((Decoder.bits.pair Decoder.bits).decode
          ((Decoder.bits.pair Decoder.bits).decode x.outWord).2).1) E encBits := by fun_prop
  have hsigPt := F.computableInPolyTime_frostSigPayload
    (show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.desc) E F.encDesc by fun_prop)
    htz1
    (show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.pk) E encBits by fun_prop) hmsg
  have hlook := ComputableInPolyTime.listLookup_with
    (show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.state.roCache) E
      (encList encFROSTForkEntry) by fun_prop) hsigPt
  have hnone : ComputableInPolyTime
      (fun x : FROSTForkFinalInput F => (x.state.nextIdx, x.banks.answers.getD x.state.nextIdx []))
      E (encProd encUnary encBits) :=
    (show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.state.nextIdx) E encUnary by
      polytime).prod
      (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) [])
  have htag : ComputableInPolyTime
      (fun q : FROSTForkFinalInput F × FROSTForkTag =>
        if q.2.isAnswer then (q.2.index, frostROLookupWord q.1.banks q.2)
        else (q.1.banks.answers.length, ([] : List Bool)))
      (encProd E encFROSTForkTag) (encProd encUnary encBits) := by
    have hlu : ComputableInPolyTime
        (fun q : FROSTForkFinalInput F × FROSTForkTag => frostROLookupWord q.1.banks q.2)
        (encProd E encFROSTForkTag) encBits :=
      computableInPolyTime_frostROLookupWord.comp (show ComputableInPolyTime
        (fun q : FROSTForkFinalInput F × FROSTForkTag => (q.1.banks, q.2))
        (encProd E encFROSTForkTag) (encProd encFROSTForkBanks encFROSTForkTag) by fun_prop)
    have hcond : ComputableInPolyTime
        (fun q : FROSTForkFinalInput F × FROSTForkTag => q.2.isAnswer)
        (encProd E encFROSTForkTag) encBool := by fun_prop
    have hidx : ComputableInPolyTime
        (fun q : FROSTForkFinalInput F × FROSTForkTag => q.2.index)
        (encProd E encFROSTForkTag) encUnary := by fun_prop
    have helse : ComputableInPolyTime
        (fun q : FROSTForkFinalInput F × FROSTForkTag =>
          (q.1.banks.answers.length, ([] : List Bool)))
        (encProd E encFROSTForkTag) (encProd encUnary encBits) := by fun_prop
    exact ComputableInPolyTime.ite' hcond (hidx.prod hlu) helse
  exact ComputableInPolyTime.optionElimWithInput hlook hnone htag

private theorem computableInPolyTime_frostForkFinal :
    ComputableInPolyTime
      (fun x : FROSTForkFinalInput F => F.frostForkFinal x.desc x.pk x.banks (x.outWord, x.state))
      (encFROSTForkFinalInput F) encFROSTForkResult := by
  let E := encFROSTForkFinalInput F
  have hdec := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hmsg : ComputableInPolyTime
      (fun x : FROSTForkFinalInput F => ((Decoder.bits.pair Decoder.bits).decode x.outWord).1)
      E encBits := by fun_prop
  have htz : ComputableInPolyTime
      (fun x : FROSTForkFinalInput F =>
        (Decoder.bits.pair Decoder.bits).decode
          ((Decoder.bits.pair Decoder.bits).decode x.outWord).2)
      E (encProd encBits encBits) := by fun_prop
  have hch := F.computableInPolyTime_frostForkFinalCh
  have hve := F.computableInPolyTime_encodeSchnorrVerify.comp
    ((show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.desc) E F.encDesc by
      polytime).prod
      ((show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.pk) E encBits by
        polytime).prod
        (((ComputableInPolyTime.fst encBits encBits).comp htz).prod
          (((ComputableInPolyTime.snd encUnary encBits).comp hch).prod
            ((ComputableInPolyTime.snd encBits encBits).comp htz)))))
  have hch1 := (ComputableInPolyTime.fst encUnary encBits).comp hch
  have hch2 := (ComputableInPolyTime.snd encUnary encBits).comp hch
  have htz2 := (ComputableInPolyTime.snd encBits encBits).comp htz
  have hlt := ComputableInPolyTime.unary_lt' hch1
    (ComputableInPolyTime.length_list'
      (show ComputableInPolyTime (fun x : FROSTForkFinalInput F => x.banks.answers) E
        (encList encBits) by fun_prop))
  have hchk := ComputableInPolyTime.bool_and.comp (hlt.prod hve)
  have hsucc := encFROSTForkResult_mk_polyTime
    (ComputableInPolyTime.unary_add' hch1 (ComputableInPolyTime.const 1)) hch2 htz2
  have hmem : ComputableInPolyTime
      (fun x : FROSTForkFinalInput F =>
        x.state.signedMsgs.contains ((Decoder.bits.pair Decoder.bits).decode x.outWord).1)
      E encBool := ComputableInPolyTime.contains (by fun_prop) hmsg
  have hzero : ComputableInPolyTime (fun _ : FROSTForkFinalInput F => FROSTForkResult.mk 0 [] [])
      E encFROSTForkResult := by fun_prop
  exact ComputableInPolyTime.ite' hmem hzero (ComputableInPolyTime.ite' hchk hsucc hzero)

/-- One complete native FROST forking pass (replay run followed by `frostForkFinal`). -/
@[expose] noncomputable def frostForkPass (isElem : F.Desc × List Bool → Bool)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg : ℕ) (static : FROSTForkStatic F) (n : ℕ) (forgeIn coins : List Bool)
    (banks : FROSTForkBanks) : ProbComp FROSTForkResult :=
  F.frostForkFinal static.desc static.pk banks <$>
    F.frostForkRun isElem machine c deg ⟨n, forgeIn, coins, static, banks⟩

private theorem isPPTOn_frostForkPass
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg : ℕ)
    (hmachine : IsOraclePPTOn (encProd encBits encBits) encBits fun p =>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2) :
    IsPPTOn (encFROSTForkCaller F) encFROSTForkResult
      (fun caller => F.frostForkPass isElem machine c deg caller.static caller.secParam
        caller.forgeIn caller.coins caller.banks) := by
  have hrun := F.isPPTOn_frostForkRun hisElem hmem machine c deg hmachine
  have hpost : ComputableInPolyTime
      (fun p : FROSTForkCaller F × (List Bool × FROSTForkState) =>
        F.frostForkFinal p.1.static.desc p.1.static.pk p.1.banks p.2)
      (encProd (encFROSTForkCaller F) (encProd encBits encFROSTForkState))
      encFROSTForkResult :=
    F.computableInPolyTime_frostForkFinal.comp
      (show ComputableInPolyTime
        (fun p : FROSTForkCaller F × (List Bool × FROSTForkState) =>
          FROSTForkFinalInput.mk p.1.static.desc p.1.static.pk p.1.banks p.2.1 p.2.2)
        (encProd (encFROSTForkCaller F) (encProd encBits encFROSTForkState))
        (encFROSTForkFinalInput F) by fun_prop)
  unfold frostForkPass
  exact IsPPTOn.map_with hrun hpost

/-- Extract the discrete logarithm word from two forked native pass results `r₁`, `r₂`. -/
def frostForkOutput (d : F.Desc) (answers answers' : List (List Bool))
    (r₁ r₂ : FROSTForkResult) : List Bool :=
  if !(r₁.forkIndex == 0) && (r₂.forkIndex == r₁.forkIndex) &&
      !(answers.getD (r₁.forkIndex - 1) [] == answers'.getD (r₁.forkIndex - 1) []) then
    (extractNat (F.order d) (ofBits r₁.challenge) (ofBits r₁.response)
      (ofBits r₂.challenge) (ofBits r₂.response)).bits
  else []

/-- Extraction correctness for `frostForkOutput`: when both passes succeed at the same non-zero
fork index with distinct answers, distinct challenges modulo `F.order d`, and valid Schnorr
equations against `x • g`, `frostForkOutput` decodes to `x`. -/
theorem frostForkOutput_cast_eq_of_encodeSchnorrVerify (d : F.Desc) (x : ZMod (F.order d))
    (answers answers' : List (List Bool)) (r₁ r₂ : FROSTForkResult) {R : List Bool}
    (hidx : r₁.forkIndex ≠ 0) (heq : r₂.forkIndex = r₁.forkIndex)
    (hneAns : answers.getD (r₁.forkIndex - 1) [] ≠ answers'.getD (r₁.forkIndex - 1) [])
    (hv₁ : F.encodeSchnorrVerify d (F.encode d (x • F.generator d)) R
      r₁.challenge r₁.response = true)
    (hv₂ : F.encodeSchnorrVerify d (F.encode d (x • F.generator d)) R
      r₂.challenge r₂.response = true)
    (hc : (ofBits r₁.challenge : ZMod (F.order d)) ≠ (ofBits r₂.challenge : ZMod (F.order d))) :
    (ofBits (F.frostForkOutput d answers answers' r₁ r₂) : ZMod (F.order d)) = x := by
  have hbool : (!(r₁.forkIndex == 0) && (r₂.forkIndex == r₁.forkIndex) &&
      !(answers.getD (r₁.forkIndex - 1) [] == answers'.getD (r₁.forkIndex - 1) [])) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
    exact ⟨⟨hidx, heq⟩, hneAns⟩
  simp only [frostForkOutput, hbool, ↓reduceIte, ofBits_bits]
  have h1 := (F.encodeSchnorrVerify_eq_true_iff d (x • F.generator d) R r₁.challenge
    r₁.response).mp hv₁
  have h2 := (F.encodeSchnorrVerify_eq_true_iff d (x • F.generator d) R r₂.challenge
    r₂.response).mp hv₂
  have hgrp := F.encode_injective d (h1.symm.trans h2)
  have hlin : ((ofBits r₁.response : ZMod (F.order d)) -
      (ofBits r₁.challenge : ZMod (F.order d)) * x) • F.generator d =
    ((ofBits r₂.response : ZMod (F.order d)) -
      (ofBits r₂.challenge : ZMod (F.order d)) * x) • F.generator d := by
    simpa [sub_smul, mul_smul] using hgrp
  have hscalar := F.smul_generator_injective d hlin
  have hmul : ((ofBits r₁.challenge : ZMod (F.order d)) -
      (ofBits r₂.challenge : ZMod (F.order d))) * x =
      (ofBits r₁.response : ZMod (F.order d)) - (ofBits r₂.response : ZMod (F.order d)) := by
    linear_combination -hscalar
  have hx : x = ((ofBits r₁.challenge : ZMod (F.order d)) -
      (ofBits r₂.challenge : ZMod (F.order d)))⁻¹ *
      ((ofBits r₁.response : ZMod (F.order d)) - (ofBits r₂.response : ZMod (F.order d))) := by
    calc x = ((ofBits r₁.challenge : ZMod (F.order d)) -
          (ofBits r₂.challenge : ZMod (F.order d)))⁻¹ *
          (((ofBits r₁.challenge : ZMod (F.order d)) -
            (ofBits r₂.challenge : ZMod (F.order d))) * x) := by
            rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hc), one_mul]
      _ = _ := by rw [hmul]
  rw [extractNat_cast (q := F.order d) hc, hx]

private theorem computableInPolyTime_frostForkOutput :
    ComputableInPolyTime
      (fun x : FROSTForkOutInput F =>
        F.frostForkOutput x.desc x.answers x.answers' x.res₁ x.res₂)
      (encFROSTForkOutInput F) encBits := by
  let E := encFROSTForkOutInput F
  have hi : ComputableInPolyTime (fun x : FROSTForkOutInput F => x.res₁.forkIndex - 1)
      E encUnary := by fun_prop
  have hg₁ := ComputableInPolyTime.listGetDWithInput
    (show ComputableInPolyTime (fun x : FROSTForkOutInput F => x.answers) E (encList encBits) by
      fun_prop) hi []
  have hg₂ := ComputableInPolyTime.listGetDWithInput
    (show ComputableInPolyTime (fun x : FROSTForkOutInput F => x.answers') E (encList encBits) by
      fun_prop) hi []
  have hex := computableInPolyTime_extractNat
    (show ComputableInPolyTime (fun x : FROSTForkOutInput F => x.desc) E F.encDesc by fun_prop)
    (ComputableInPolyTime.bitsToNat.comp (show ComputableInPolyTime
      (fun x : FROSTForkOutInput F => x.res₁.challenge) E encBits by fun_prop))
    (ComputableInPolyTime.bitsToNat.comp (show ComputableInPolyTime
      (fun x : FROSTForkOutInput F => x.res₁.response) E encBits by fun_prop))
    (ComputableInPolyTime.bitsToNat.comp (show ComputableInPolyTime
      (fun x : FROSTForkOutInput F => x.res₂.challenge) E encBits by fun_prop))
    (ComputableInPolyTime.bitsToNat.comp (show ComputableInPolyTime
      (fun x : FROSTForkOutInput F => x.res₂.response) E encBits by fun_prop))
  have hbits := ComputableInPolyTime.natBits.comp hex
  have hcond : ComputableInPolyTime
      (fun x : FROSTForkOutInput F =>
        !(x.res₁.forkIndex == 0) && (x.res₂.forkIndex == x.res₁.forkIndex) &&
          !(x.answers.getD (x.res₁.forkIndex - 1) [] ==
            x.answers'.getD (x.res₁.forkIndex - 1) [])) E encBool := by
    have _ := hg₁.beq hg₂
    polytime
  exact ComputableInPolyTime.ite' hcond hbits (by fun_prop)

private theorem computableInPolyTime_frostCorruptValid {α : Type} {enc : α ↪ List Bool}
    {parties threshold : α → ℕ} {corrupt : α → List ℕ}
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hc : ComputableInPolyTime corrupt enc (encList encNat)) :
    ComputableInPolyTime (fun a => frostCorruptValid (parties a) (threshold a) (corrupt a))
      enc encBool := by
  unfold frostCorruptValid
  have _ := computableInPolyTime_nodupBoundList hp hc
  polytime

/-- Native two-pass forking discrete-logarithm adversary built from a `FROSTForger`'s saved-coin
replay machine. -/
@[expose] noncomputable def frostDiscreteLogAdversary (isElem : F.Desc × List Bool → Bool)
    (parties threshold width : ℕ → ℕ) (A : F.FROSTForger)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg keyC keyD : ℕ) (n : ℕ) (dpk : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (corrupt, st1) ← A.chooseCorrupt n dpk.1
  if frostCorruptValid (parties n) (threshold n) corrupt = true then
    let rawShares ← OracleComp.replicate (threshold n - 1) (F.sampleExp n dpk.1)
    let budget := savedCoinBudget c deg keyC keyD n
    let qCount := budget * (parties n + 1) + 1
    let coins ← BitString.sampleList budget
    let answers ← OracleComp.replicate qCount (BitString.sampleList (width n))
    let answers' ← OracleComp.replicate qCount (BitString.sampleList (width n))
    let shareVals := rawShares.map fun x => x % F.order dpk.1
    let augSet := padCorruptIndices (parties n) (threshold n) corrupt
    let vks := (List.range (parties n)).map fun i =>
      F.frostInterpVK dpk.1 dpk.2 augSet shareVals i
    let corruptShares := corrupt.zip (shareVals.take corrupt.length)
    let forgeIn := encFROSTForgeInput ⟨dpk.2, vks, corruptShares, st1⟩
    let simBundles ← OracleComp.replicate budget
      (F.frostSampleSimBundle n dpk.1 (parties n) (width n))
    let static : FROSTForkStatic F :=
      ⟨dpk.1, parties n, threshold n, width n, dpk.2, vks, corrupt⟩
    let r₁ ← F.frostForkPass isElem machine c deg static n forgeIn coins ⟨answers, simBundles⟩
    let answers₂ := answers.take (r₁.forkIndex - 1) ++ answers'.drop (r₁.forkIndex - 1)
    let r₂ ← F.frostForkPass isElem machine c deg static n forgeIn coins ⟨answers₂, simBundles⟩
    return F.frostForkOutput dpk.1 answers answers' r₁ r₂
  else
    return []

private theorem computableInPolyTime_dlVks
    {parties threshold : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (hthresh : ComputableInPolyTime threshold encUnary encUnary) :
    ComputableInPolyTime
      (fun s : FROSTDLPassSetup F =>
        let shareVals := s.rawShares.map fun x => x % F.order s.stage1.desc
        let augSet :=
          padCorruptIndices (parties s.stage1.secParam) (threshold s.stage1.secParam)
            s.stage1.corrupt
        (List.range (parties s.stage1.secParam)).map fun i =>
          F.frostInterpVK s.stage1.desc s.stage1.pk augSet shareVals i)
      (encFROSTDLPassSetup F) (encList encBits) := by
  let E := encFROSTDLPassSetup F
  have hq : ComputableInPolyTime (fun s : FROSTDLPassSetup F => F.order s.stage1.desc) E encNat :=
    F.computableInPolyTime_order.comp (by fun_prop)
  have hsh : ComputableInPolyTime
      (fun s : FROSTDLPassSetup F => s.rawShares.map fun x => x % F.order s.stage1.desc)
      E (encList encNat) :=
    ComputableInPolyTime.mapWithInput (by fun_prop)
      (ComputableInPolyTime.binary_mod' (by fun_prop) (hq.comp (by fun_prop)))
  have haug := computableInPolyTime_padCorruptIndices
    (hparties.comp (show ComputableInPolyTime (fun s : FROSTDLPassSetup F => s.stage1.secParam)
      E encUnary by fun_prop))
    (hthresh.comp (show ComputableInPolyTime (fun s : FROSTDLPassSetup F => s.stage1.secParam)
      E encUnary by fun_prop))
    (show ComputableInPolyTime (fun s : FROSTDLPassSetup F => s.stage1.corrupt)
      E (encList encNat) by fun_prop)
  have hrng : ComputableInPolyTime
      (fun s : FROSTDLPassSetup F => List.range (parties s.stage1.secParam))
      E (encList encNat) :=
    ComputableInPolyTime.range_binary.comp (hparties.comp (by fun_prop))
  have hp1 : ComputableInPolyTime (fun p : FROSTDLPassSetup F × ℕ => p.1)
      (encProd E encNat) E := by fun_prop
  exact ComputableInPolyTime.mapWithInput hrng
    (F.computableInPolyTime_frostInterpVK (by fun_prop) (by fun_prop)
      (haug.comp hp1) (hsh.comp hp1) (by fun_prop))

private theorem computableInPolyTime_dlCaller
    {parties threshold width : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (hthresh : ComputableInPolyTime threshold encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {α : Type} {enc : α ↪ List Bool}
    {setup : α → FROSTDLPassSetup F} {answers : α → List (List Bool)}
    {simBundles : α → List FROSTSimBundle}
    (hsetup : ComputableInPolyTime setup enc (encFROSTDLPassSetup F))
    (hans : ComputableInPolyTime answers enc (encList encBits))
    (hsim : ComputableInPolyTime simBundles enc (encList encFROSTSimBundle)) :
    ComputableInPolyTime
      (fun a =>
        let s := setup a
        let shareVals := s.rawShares.map fun v => v % F.order s.stage1.desc
        let augSet := padCorruptIndices (parties s.stage1.secParam)
          (threshold s.stage1.secParam) s.stage1.corrupt
        let vks := (List.range (parties s.stage1.secParam)).map fun i =>
          F.frostInterpVK s.stage1.desc s.stage1.pk augSet shareVals i
        let forgeIn := encFROSTForgeInput
          ⟨s.stage1.pk, vks, s.stage1.corrupt.zip (shareVals.take s.stage1.corrupt.length),
            s.stage1.st1⟩
        FROSTForkCaller.mk s.stage1.secParam forgeIn s.coins
          ⟨s.stage1.desc, parties s.stage1.secParam, threshold s.stage1.secParam,
            width s.stage1.secParam, s.stage1.pk, vks, s.stage1.corrupt⟩
          ⟨answers a, simBundles a⟩)
      enc (encFROSTForkCaller F) := by
  have hvks := (F.computableInPolyTime_dlVks hparties hthresh).comp hsetup
  have hq : ComputableInPolyTime (fun a => F.order (setup a).stage1.desc) enc encNat :=
    F.computableInPolyTime_order.comp (by fun_prop)
  have hsh : ComputableInPolyTime
      (fun a => (setup a).rawShares.map fun v => v % F.order (setup a).stage1.desc)
      enc (encList encNat) :=
    ComputableInPolyTime.mapWithInput (by fun_prop)
      (ComputableInPolyTime.binary_mod' (by fun_prop) (hq.comp (by fun_prop)))
  have hcs : ComputableInPolyTime
      (fun a => (setup a).stage1.corrupt.zip
        (((setup a).rawShares.map fun v => v % F.order (setup a).stage1.desc).take
          (setup a).stage1.corrupt.length))
      enc (encList (encProd encNat encNat)) := by fun_prop
  have hfin : ComputableInPolyTime
      (fun a =>
        let s := setup a
        let shareVals := s.rawShares.map fun v => v % F.order s.stage1.desc
        let augSet := padCorruptIndices (parties s.stage1.secParam)
          (threshold s.stage1.secParam) s.stage1.corrupt
        let vks := (List.range (parties s.stage1.secParam)).map fun i =>
          F.frostInterpVK s.stage1.desc s.stage1.pk augSet shareVals i
        encFROSTForgeInput
          ⟨s.stage1.pk, vks, s.stage1.corrupt.zip (shareVals.take s.stage1.corrupt.length),
            s.stage1.st1⟩) enc encBits :=
    ComputableInPolyTime.encoding_comp
      (encFROSTForgeInput_mk_polyTime (by fun_prop) hvks hcs (by fun_prop))
  have hn : ComputableInPolyTime (fun a => (setup a).stage1.secParam) enc encUnary := by fun_prop
  have hst : ComputableInPolyTime
      (fun a =>
        let s := setup a
        let shareVals := s.rawShares.map fun v => v % F.order s.stage1.desc
        let augSet := padCorruptIndices (parties s.stage1.secParam)
          (threshold s.stage1.secParam) s.stage1.corrupt
        let vks := (List.range (parties s.stage1.secParam)).map fun i =>
          F.frostInterpVK s.stage1.desc s.stage1.pk augSet shareVals i
        FROSTForkStatic.mk s.stage1.desc (parties s.stage1.secParam)
          (threshold s.stage1.secParam) (width s.stage1.secParam) s.stage1.pk vks
          s.stage1.corrupt)
      enc (encFROSTForkStatic F) :=
    encFROSTForkStatic_mk_polyTime F (by fun_prop) (hparties.comp hn)
      (hthresh.comp hn) (hwidth.comp hn) (by fun_prop) hvks (by fun_prop)
  exact encFROSTForkCaller_mk_polyTime F hn hfin (by fun_prop) hst
    (encFROSTForkBanks_mk_polyTime hans hsim)

private noncomputable def frostDLTail (isElem : F.Desc × List Bool → Bool)
    (parties threshold width : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg keyC keyD : ℕ) (s : FROSTDLPassSetup F) : ProbComp (List Bool) := do
  let x := s.stage1
  let shareVals := s.rawShares.map fun v => v % F.order x.desc
  let augSet := padCorruptIndices (parties x.secParam) (threshold x.secParam) x.corrupt
  let vks := (List.range (parties x.secParam)).map fun i =>
    F.frostInterpVK x.desc x.pk augSet shareVals i
  let corruptShares := x.corrupt.zip (shareVals.take x.corrupt.length)
  let forgeIn := encFROSTForgeInput ⟨x.pk, vks, corruptShares, x.st1⟩
  let budget := savedCoinBudget c deg keyC keyD x.secParam
  let simBundles ← OracleComp.replicate budget
    (F.frostSampleSimBundle x.secParam x.desc (parties x.secParam) (width x.secParam))
  let static : FROSTForkStatic F :=
    ⟨x.desc, parties x.secParam, threshold x.secParam, width x.secParam, x.pk, vks, x.corrupt⟩
  let r₁ ← F.frostForkPass isElem machine c deg static x.secParam forgeIn s.coins
    ⟨s.answers, simBundles⟩
  let answers₂ := s.answers.take (r₁.forkIndex - 1) ++ s.answers'.drop (r₁.forkIndex - 1)
  let r₂ ← F.frostForkPass isElem machine c deg static x.secParam forgeIn s.coins
    ⟨answers₂, simBundles⟩
  return F.frostForkOutput x.desc s.answers s.answers' r₁ r₂

private noncomputable def frostDLBranch (isElem : F.Desc × List Bool → Bool)
    (parties threshold width : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c deg keyC keyD : ℕ) (x : FROSTDLStage1 F) : ProbComp (List Bool) := do
  let rawShares ← OracleComp.replicate (threshold x.secParam - 1) (F.sampleExp x.secParam x.desc)
  let budget := savedCoinBudget c deg keyC keyD x.secParam
  let qCount := budget * (parties x.secParam + 1) + 1
  let coins ← BitString.sampleList budget
  let answers ← OracleComp.replicate qCount (BitString.sampleList (width x.secParam))
  let answers' ← OracleComp.replicate qCount (BitString.sampleList (width x.secParam))
  F.frostDLTail isElem parties threshold width machine c deg keyC keyD
    ⟨x, rawShares, coins, answers, answers'⟩

private theorem isPPTOn_frostDL_tail
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {parties threshold width : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (hthresh : ComputableInPolyTime threshold encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg keyC keyD : ℕ)
    (hmachine : IsOraclePPTOn (encProd encBits encBits) encBits fun p =>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2) :
    IsPPTOn (encFROSTDLPassSetup F) encBits
      (F.frostDLTail isElem parties threshold width machine c deg keyC keyD) := by
  let E0 := encFROSTDLPassSetup F
  have hbudget : ComputableInPolyTime
      (fun s : FROSTDLPassSetup F => savedCoinBudget c deg keyC keyD s.stage1.secParam)
      E0 encUnary := by unfold savedCoinBudget; fun_prop
  have hsimArg : ComputableInPolyTime
      (fun s : FROSTDLPassSetup F =>
        (s.stage1.secParam, s.stage1.desc, parties s.stage1.secParam, width s.stage1.secParam))
      E0 (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))) := by
    have _ := hparties.comp (show ComputableInPolyTime (fun s : FROSTDLPassSetup F =>
      s.stage1.secParam) E0 encUnary by fun_prop)
    have _ := hwidth.comp (show ComputableInPolyTime (fun s : FROSTDLPassSetup F =>
      s.stage1.secParam) E0 encUnary by fun_prop)
    polytime
  have hsimStep : IsPPTOn E0 encFROSTSimBundle
      (fun s => F.frostSampleSimBundle s.stage1.secParam s.stage1.desc
        (parties s.stage1.secParam) (width s.stage1.secParam)) :=
    IsPPTOn.preprocess F.isPPTOn_frostSampleSimBundle hsimArg
  refine (IsPPTOn.replicate hsimStep hbudget).bind_with ?_
  have hpass := F.isPPTOn_frostForkPass hisElem hmem machine c deg hmachine
  have hc1 := F.computableInPolyTime_dlCaller hparties hthresh hwidth
    (enc := encProd E0 (encList encFROSTSimBundle))
    (setup := fun p : FROSTDLPassSetup F × List FROSTSimBundle => p.1)
    (answers := fun p => p.1.answers) (simBundles := fun p => p.2)
    (by fun_prop) (by fun_prop) (by fun_prop)
  refine (IsPPTOn.preprocess hpass hc1).bind_with ?_
  let E2 := encProd (encProd E0 (encList encFROSTSimBundle)) encFROSTForkResult
  have hspl : ComputableInPolyTime
      (fun p : (FROSTDLPassSetup F × List FROSTSimBundle) × FROSTForkResult =>
        p.1.1.answers.take (p.2.forkIndex - 1) ++ p.1.1.answers'.drop (p.2.forkIndex - 1))
      E2 (encList encBits) := by fun_prop
  have hc2 := F.computableInPolyTime_dlCaller hparties hthresh hwidth (enc := E2)
    (setup := fun p : (FROSTDLPassSetup F × List FROSTSimBundle) × FROSTForkResult => p.1.1)
    (answers := fun p => p.1.1.answers.take (p.2.forkIndex - 1) ++
      p.1.1.answers'.drop (p.2.forkIndex - 1))
    (simBundles := fun p => p.1.2) (by fun_prop) hspl (by fun_prop)
  refine (IsPPTOn.preprocess hpass hc2).bind_with ?_
  exact (F.computableInPolyTime_frostForkOutput.comp (show ComputableInPolyTime
    (fun p : ((FROSTDLPassSetup F × List FROSTSimBundle) × FROSTForkResult) × FROSTForkResult =>
      FROSTForkOutInput.mk p.1.1.1.stage1.desc p.1.1.1.answers p.1.1.1.answers' p.1.2 p.2)
    (encProd E2 encFROSTForkResult) (encFROSTForkOutInput F) by fun_prop)).isPPTOn

private theorem isPPTOn_frostDiscreteLogAdversary_branch
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {parties threshold width : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (hthresh : ComputableInPolyTime threshold encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg keyC keyD : ℕ)
    (hmachine : IsOraclePPTOn (encProd encBits encBits) encBits fun p =>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2) :
    IsPPTOn (encFROSTDLStage1 F) encBits
      (F.frostDLBranch isElem parties threshold width machine c deg keyC keyD) := by
  let E0 := encFROSTDLStage1 F
  have hn0 : ComputableInPolyTime (fun x : FROSTDLStage1 F => x.secParam) E0 encUnary := by
    fun_prop
  have hraw : IsPPTOn E0 (encList encNat)
      (fun x : FROSTDLStage1 F =>
        OracleComp.replicate (threshold x.secParam - 1) (F.sampleExp x.secParam x.desc)) :=
    IsPPTOn.replicate (F.isPPTOn_sampleExp hn0 (by fun_prop))
      (ComputableInPolyTime.unary_sub' (hthresh.comp hn0) (ComputableInPolyTime.const 1))
  refine hraw.bind_with ?_
  let E1 := encProd E0 (encList encNat)
  have hbudget : ComputableInPolyTime
      (fun y : FROSTDLStage1 F × List ℕ => savedCoinBudget c deg keyC keyD y.1.secParam)
      E1 encUnary := by unfold savedCoinBudget; fun_prop
  have hqCount : ComputableInPolyTime
      (fun y : FROSTDLStage1 F × List ℕ =>
        savedCoinBudget c deg keyC keyD y.1.secParam * (parties y.1.secParam + 1) + 1)
      E1 encUnary := by
    have _ := hparties.comp (show ComputableInPolyTime (fun y : FROSTDLStage1 F × List ℕ =>
      y.1.secParam) E1 encUnary by fun_prop)
    polytime
  refine (ComputableInPolyTime.sampleList hbudget).bind_with ?_
  let E2 := encProd E1 encBits
  have hq2 := hqCount.comp (show ComputableInPolyTime
    (fun p : (FROSTDLStage1 F × List ℕ) × List Bool => p.1) E2 E1 by fun_prop)
  have hw2 : ComputableInPolyTime
      (fun p : (FROSTDLStage1 F × List ℕ) × List Bool => width p.1.1.secParam) E2 encUnary :=
    hwidth.comp (by fun_prop)
  refine (IsPPTOn.replicate (ComputableInPolyTime.sampleList hw2) hq2).bind_with ?_
  have hp2 : ComputableInPolyTime
      (fun p : ((FROSTDLStage1 F × List ℕ) × List Bool) × List (List Bool) => p.1)
      (encProd E2 (encList encBits)) E2 := by fun_prop
  refine (IsPPTOn.replicate (ComputableInPolyTime.sampleList (hw2.comp hp2))
    (hq2.comp hp2)).bind_with ?_
  exact (F.isPPTOn_frostDL_tail hisElem hmem hparties hthresh hwidth machine c deg keyC keyD
    hmachine).preprocess (show ComputableInPolyTime
      (fun p : (((FROSTDLStage1 F × List ℕ) × List Bool) × List (List Bool)) ×
          List (List Bool) =>
        FROSTDLPassSetup.mk p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd E2 (encList encBits)) (encList encBits))
      (encFROSTDLPassSetup F) by fun_prop)

/-- **Strict uniform PPT certificate** for `frostDiscreteLogAdversary`. -/
theorem isPPTOn_frostDiscreteLogAdversary
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {parties threshold width : ℕ → ℕ}
    (hparties : ComputableInPolyTime parties encUnary encUnary)
    (hthresh : ComputableInPolyTime threshold encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {A : F.FROSTForger} (hA : A.IsPPT)
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c deg keyC keyD : ℕ)
    (hmachine : IsOraclePPTOn (encProd encBits encBits) encBits fun p =>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.frostDiscreteLogAdversary isElem parties threshold width A
        machine c deg keyC keyD input.1 input.2) := by
  have hEq :
      (fun input : ℕ × F.Desc × List Bool =>
        F.frostDiscreteLogAdversary isElem parties threshold width A
          machine c deg keyC keyD input.1 input.2) =
      (fun input : ℕ × F.Desc × List Bool => do
        let p ← A.chooseCorrupt input.1 input.2.1
        if frostCorruptValid (parties input.1) (threshold input.1) p.1 = true then
          F.frostDLBranch isElem parties threshold width machine c deg keyC keyD
            ⟨input.1, input.2.1, input.2.2, p.1, p.2⟩
        else
          return []) := by
    funext ⟨n, d, pk⟩
    dsimp only [frostDiscreteLogAdversary]
    congr 1
  rw [hEq]
  have hch : IsPPTOn (encProd encUnary (encProd F.encDesc encBits))
      (encProd (encList encNat) encBits)
      (fun input : ℕ × F.Desc × List Bool => A.chooseCorrupt input.1 input.2.1) :=
    IsPPTOn.preprocess hA.1 (show ComputableInPolyTime
      (fun input : ℕ × F.Desc × List Bool => (input.1, input.2.1))
      (encProd encUnary (encProd F.encDesc encBits)) (encProd encUnary F.encDesc) by fun_prop)
  refine hch.bind_with ?_
  let E := encProd (encProd encUnary (encProd F.encDesc encBits)) (encProd (encList encNat) encBits)
  have hstage1 : ComputableInPolyTime
      (fun x : (ℕ × F.Desc × List Bool) × (List ℕ × List Bool) =>
        FROSTDLStage1.mk x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) E (encFROSTDLStage1 F) := by fun_prop
  have hval : ComputableInPolyTime
      (fun x : (ℕ × F.Desc × List Bool) × (List ℕ × List Bool) =>
        decide (frostCorruptValid (parties x.1.1) (threshold x.1.1) x.2.1 = true)) E encBool := by
    have hn : ComputableInPolyTime
        (fun x : (ℕ × F.Desc × List Bool) × (List ℕ × List Bool) => x.1.1) E encUnary := by
      fun_prop
    have hc := computableInPolyTime_frostCorruptValid
      (hparties.comp hn) (hthresh.comp hn)
      (show ComputableInPolyTime
        (fun x : (ℕ × F.Desc × List Bool) × (List ℕ × List Bool) => x.2.1)
        E (encList encNat) by fun_prop)
    exact hc.of_enc_eq fun _ => by simp [Bool.decide_eq_true]
  exact IsPPTOn.ite hval
    ((F.isPPTOn_frostDiscreteLogAdversary_branch hisElem hmem hparties hthresh hwidth
      machine c deg keyC keyD hmachine).preprocess hstage1)
    ((ComputableInPolyTime.const ([] : List Bool)).isPPTOn)

end Cslib.Crypto.PrimeOrderGroupFamily
