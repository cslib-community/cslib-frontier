/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ChouOrlandiOT.Scheme
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap

/-!
# Computational sender privacy for Chou–Orlandi oblivious transfer in the ROM

This module proves computational sender privacy of the word-level 1-out-of-2 Chou–Orlandi
oblivious transfer protocol (`ChouOrlandiOT.Scheme`) in the random-oracle model under the
computational Diffie–Hellman (`CDH`) and decisional Diffie–Hellman (`DDH`) assumptions of the
underlying `DecodablePrimeOrderGroupFamily`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coIdealOTHandler`: single-query ideal 1-out-of-2 OT
  oracle returning `if c then m₁ else m₀` on its first call.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coSenderRealGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coSenderIdealGame`: real-world (shared lazy ROM) and
  ideal-world (single-query `IdealOT`) sender-privacy experiments against uniform oracle-PPT
  malicious receivers.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.COSenderPrivacy`: simulation-based ROM sender
  privacy against every uniform strict-PPT message-pair sampler and every uniform oracle-PPT
  malicious receiver.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coSim`: universal uniform strict oracle-PPT
  simulator programming the lazy RO lazily at the first queried key `K_c` via a single `IdealOT`
  query.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coToSqDH`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.sqDHToCDH`: certified uniform strict-PPT reductions
  from an extraction event (`K₀` and `K₁` both queried) to Square-DH and via two bilinear queries
  directly to `WordCDH` / `CDH`.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isOraclePPTOn_coSim`: uniform strict oracle-PPT
  certificate for `coSim`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.CDH.coSenderPrivacy`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.CDH.coSenderPrivacy_pure`: computational ROM
  sender privacy under `F.CDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.coSenderPrivacy`: corollary under `F.DDH`
  when `1 / order` is negligibly bounded.

## References

* [ChouOrlandi2015] T. Chou and C. Orlandi, *The Simplest Protocol for Oblivious Transfer*,
  LATINCRYPT 2015.
-/

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols.BellareMicaliOT PrimeOrderGroupFamily
open scoped NNReal ENNReal

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

@[expose] public section

/-! ### Real-world and ideal-world ROM sender privacy games -/

/-- Encoding of a Chou–Orlandi lazy random-oracle cache mapping bit-string queries to digests. -/
abbrev encCOROCache : List (List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits encBits)

/-- State of the real-world ROM sender-privacy challenger: shared lazy random-oracle cache and a
flag recording whether the single OT ciphertext query has already been answered. -/
structure CORealState where
  /-- Cached random-oracle entries `(query, digest)`. -/
  roCache : List (List Bool × List Bool)
  /-- Whether the single OT encryption call has already occurred. -/
  otUsed : Bool

/-- Encoding of `CORealState`. -/
enc_structure encCORealState : CORealState where
  roCache : encCOROCache, otUsed : encBool

/-- Single-query ideal 1-out-of-2 OT oracle: answers the first query `[true]` with `m₁` (and any
other word with `m₀`), then returns `[]` on all subsequent calls. -/
noncomputable def coIdealOTHandler (m0 m1 : List Bool) (req : Unit × List Bool)
    (used : Bool) : ProbComp (List Bool × Bool) :=
  -- Treat only the canonical encoding `[true]` as choice 1.
  if used then pure ([], true)
  else pure (if req.2 == [true] then m1 else m0, true)

/-- Ideal-world ROM sender-privacy game: message pair `(m₀, m₁) ← gen n d` is placed behind the
single-query ideal OT oracle `coIdealOTHandler`, and simulator `sim n d` interacts only with it. -/
noncomputable def coSenderIdealGame {Desc : Type} (setup : ℕ → PMF Desc)
    (gen : ℕ → Desc → ProbComp (List Bool × List Bool))
    (sim : ℕ → Desc → WordOracleComp Unit Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let msgs ← gen n d
    let res ← (ProbOracleComp.runState (sim n d)
      (coIdealOTHandler msgs.1 msgs.2)).run false
    return res.1

/-- Real-world oracle handler for a malicious receiver with channel `false` (OT message `B`) and
channel `true` (lazy random oracle `H`). -/
noncomputable def coRealHandler (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (req : Bool × List Bool) (state : CORealState) :
    ProbComp (List Bool × CORealState) :=
  if req.1 then do
    let res ← coLazyROHandler msgLen ((), req.2) state.roCache
    return (res.1, ⟨res.2, state.otUsed⟩)
  else if state.otUsed then
    return ([], state)
  else do
    let otRes ← (ProbOracleComp.runState
      (F.coSenderEncOracle msgLen d keys m0 m1 req.2) (coLazyROHandler msgLen)).run state.roCache
    return (encSilentOption encCOCiphertextPair otRes.1, ⟨otRes.2, true⟩)

/-- Real-world ROM sender-privacy game for group setup `setup`, message length `msgLen`,
message-pair sampler `gen`, and malicious oracle receiver `R`. -/
noncomputable def coSenderRealGame (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → WordOracleComp Bool Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let msgs ← gen n d
    let keys ← F.coSetupProb n d
    let res ← (ProbOracleComp.runState
      (R n (encProd F.encDesc encBits (d, keys.publicKey)))
      (F.coRealHandler (msgLen n) d keys msgs.1 msgs.2)).run ⟨[], false⟩
    return res.1

/-- **Computational ROM sender privacy** for Chou–Orlandi OT: for every uniform strict-PPT
message-pair sampler `gen` returning `msgLen n`-bit pairs and every uniform oracle-PPT malicious
receiver `R`, there exists a uniform oracle-PPT simulator `sim` making only `Unit`-indexed ideal
OT queries whose ideal game is computationally indistinguishable from `coSenderRealGame`. -/
def COSenderPrivacy (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) : Prop :=
  ∀ (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool)),
    IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits) (fun p => gen p.1 p.2) →
    (∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n) →
    ∀ (R : ℕ → List Bool → WordOracleComp Bool Bool),
      IsOraclePPT encBool R →
      ∃ sim : ℕ → F.Desc → WordOracleComp Unit Bool,
        IsOraclePPTOn (encProd encUnary F.encDesc) encBool (fun p => sim p.1 p.2) ∧
        Negligible fun n =>
          Game.advantage (F.coSenderRealGame setup msgLen gen R n)
            (coSenderIdealGame setup gen sim n)

end

public section

/-! ### Universal oracle-PPT simulator `coSim` -/

private structure COSimState where
  roCache : List (List Bool × List Bool)
  otUsed : Bool
  pend0 : Option (List Bool × List Bool)
  pend1 : Option (List Bool × List Bool)
  otQueried : Bool

private enc_structure encCOSimState : COSimState where
  roCache : encCOROCache,
  otUsed : encBool,
  pend0 : (encSilentOption (encProd encBits encBits)),
  pend1 : (encSilentOption (encProd encBits encBits)),
  otQueried : encBool

private def coLookup (cache : List (List Bool × List Bool)) (w : List Bool) :
    Option (List Bool) :=
  (cache.find? (fun entry => entry.1 == w)).map Prod.snd

@[fun_prop]
private theorem computableInPolyTime_coLookup {α : Type} {enc : α ↪ List Bool}
    {cache : α → List (List Bool × List Bool)} {w : α → List Bool}
    (hc : ComputableInPolyTime cache enc encCOROCache)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => coLookup (cache a) (w a)) enc (encOption encBits) := by
  unfold coLookup
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun a (entry : List Bool × List Bool) => entry.1 == w a) hc (by fun_prop)
  fun_prop

private def simQueryOT (msgLen : ℕ) (c : Bool) : WordOracleComp Unit (List Bool) :=
  List.take msgLen <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), if c then [true] else [])

private theorem isOraclePPTOn_simQueryOT {α : Type} {enc : α ↪ List Bool}
    {msgLen : α → ℕ} {c : α → Bool}
    (hlen : ComputableInPolyTime msgLen enc encUnary)
    (hc : ComputableInPolyTime c enc encBool) :
    IsOraclePPTOn enc encBits (fun a => simQueryOT (msgLen a) (c a)) := by
  unfold simQueryOT
  exact IsOraclePPTOn.query_take ()
    (hc.ite (ComputableInPolyTime.const [true]) (ComputableInPolyTime.const [])) hlen

private noncomputable def liftSampleBits (w : ℕ) : WordOracleComp Unit (List Bool) :=
  ProbOracleComp.sample (Cslib.BitString.sampleList w)

private theorem isOraclePPTOn_liftSampleBits {α : Type} {enc : α ↪ List Bool} {w : α → ℕ}
    (hw : ComputableInPolyTime w enc encUnary) :
    IsOraclePPTOn enc encBits (fun a => liftSampleBits (w a)) :=
  (ComputableInPolyTime.sampleList hw).isOraclePPTOn (Operation := Unit)

private noncomputable def coSimROFresh (msgLen : ℕ) (w : List Bool) (state : COSimState) :
    WordOracleComp Unit (List Bool × COSimState) := do
  let ans ← liftSampleBits msgLen
  return (ans, ⟨(w, ans) :: state.roCache, state.otUsed, state.pend0, state.pend1,
    state.otQueried⟩)

private noncomputable def coSimROQueryPend (msgLen : ℕ) (w : List Bool) (state : COSimState)
    (c : Bool) (ct : List Bool) (p0 p1 : Option (List Bool × List Bool)) :
    WordOracleComp Unit (List Bool × COSimState) := do
  let mc ← simQueryOT msgLen c
  let ans := Cslib.BitString.listXor msgLen [ct, mc]
  return (ans, ⟨(w, ans) :: state.roCache, state.otUsed, p0, p1, true⟩)

private noncomputable def coSimROStep (msgLen : ℕ) (w : List Bool) (state : COSimState) :
    WordOracleComp Unit (List Bool × COSimState) :=
  (coLookup state.roCache w).elim
    (if state.otUsed && !state.otQueried then
      state.pend0.elim
        (state.pend1.elim (coSimROFresh msgLen w state)
          (fun p1 => if w == p1.1 then
            coSimROQueryPend msgLen w state true p1.2 none none
          else coSimROFresh msgLen w state))
        (fun p0 => if w == p0.1 then
          coSimROQueryPend msgLen w state false p0.2 none state.pend1
        else
          state.pend1.elim (coSimROFresh msgLen w state)
            (fun p1 => if w == p1.1 then
              coSimROQueryPend msgLen w state true p1.2 state.pend0 none
            else coSimROFresh msgLen w state))
    else coSimROFresh msgLen w state)
    (fun ans => pure (ans, state))

private def coSimEncCt (ct0 ct1 : List Bool) : List Bool :=
  encSilentOption encCOCiphertextPair (some ⟨ct0, ct1⟩)

@[fun_prop]
private theorem computableInPolyTime_coSimEncCt {α : Type} {enc : α ↪ List Bool}
    {ct0 ct1 : α → List Bool}
    (h0 : ComputableInPolyTime ct0 enc encBits)
    (h1 : ComputableInPolyTime ct1 enc encBits) :
    ComputableInPolyTime (fun a => coSimEncCt (ct0 a) (ct1 a)) enc encBits := by
  unfold coSimEncCt
  exact (ComputableInPolyTime.optionSome encCOCiphertextPair |>.comp (by fun_prop)).encoding_comp

private noncomputable def coSimOTFresh (msgLen : ℕ) (k0 k1 : List Bool) (state : COSimState) :
    WordOracleComp Unit (List Bool × COSimState) := do
  let ct0 ← liftSampleBits msgLen
  let ct1 ← liftSampleBits msgLen
  return (coSimEncCt ct0 ct1,
    ⟨state.roCache, true, some (k0, ct0), some (k1, ct1), false⟩)

private noncomputable def coSimOTPend (choose1 : Bool) (msgLen : ℕ) (kFresh eKnown : List Bool)
    (state : COSimState) : WordOracleComp Unit (List Bool × COSimState) := do
  let m ← simQueryOT msgLen choose1
  let ctFresh ← liftSampleBits msgLen
  let ctKnown := Cslib.BitString.listXor msgLen [eKnown, m]
  return (coSimEncCt (if choose1 then ctFresh else ctKnown) (if choose1 then ctKnown else ctFresh),
    ⟨state.roCache, true, if choose1 then some (kFresh, ctFresh) else none,
      if choose1 then none else some (kFresh, ctFresh), true⟩)

private noncomputable def coSimOTBothCached (msgLen : ℕ) (e0 e1 : List Bool) (state : COSimState) :
    WordOracleComp Unit (List Bool × COSimState) := do
  let m0 ← simQueryOT msgLen false
  let ct0 := Cslib.BitString.listXor msgLen [e0, m0]
  let ct1 := Cslib.BitString.listXor msgLen [e1, []]
  return (coSimEncCt ct0 ct1, ⟨state.roCache, true, none, none, true⟩)

private noncomputable def coSimOTStep (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (msgWord : List Bool) (state : COSimState) :
    WordOracleComp Unit (List Bool × COSimState) :=
  if state.otUsed then
    pure ([], state)
  else if F.isElem (d, msgWord) then
    let a := ofBits keys.secretKey
    let k0 := F.smul (d, a, msgWord)
    let k1 := F.smul (d, a, F.coSubWord d msgWord keys.publicKey)
    (coLookup state.roCache k0).elim
      ((coLookup state.roCache k1).elim
        (coSimOTFresh msgLen k0 k1 state)
        (fun e1 => coSimOTPend true msgLen k0 e1 state))
      (fun e0 =>
        (coLookup state.roCache k1).elim
          (coSimOTPend false msgLen k1 e0 state)
          (fun e1 => coSimOTBothCached msgLen e0 e1 state))
  else
    pure ([], ⟨state.roCache, true, none, none, state.otQueried⟩)

private noncomputable def coSimStep (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (req : Bool × List Bool) (state : COSimState) :
    WordOracleComp Unit (List Bool × COSimState) :=
  if req.1 then coSimROStep msgLen req.2 state
  else F.coSimOTStep msgLen d keys req.2 state

/-- Universal ROM simulator for malicious Chou–Orlandi receivers `R`. -/
noncomputable def coSim (msgLen : ℕ → ℕ)
    (R : ℕ → List Bool → WordOracleComp Bool Bool) (n : ℕ) (d : F.Desc) :
    WordOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample (F.coSetupProb n d)
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (F.coSimStep (msgLen n) d keys))
    (R n (encProd F.encDesc encBits (d, keys.publicKey)))).run ⟨[], false, none, none, false⟩
  return res.1

private abbrev SimCaller (F : DecodablePrimeOrderGroupFamily) := (ℕ × F.Desc) × COKeyPair

private abbrev encSimCaller (F : DecodablePrimeOrderGroupFamily) :
    SimCaller F ↪ List Bool :=
  encProd (encProd encUnary F.encDesc) encCOKeyPair

private theorem isOraclePPTOn_coSimROFresh {α : Type} {enc : α ↪ List Bool}
    {msgLen : α → ℕ} {w : α → List Bool} {state : α → COSimState}
    (hlen : ComputableInPolyTime msgLen enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hs : ComputableInPolyTime state enc encCOSimState) :
    IsOraclePPTOn enc (encProd encBits encCOSimState)
      (fun a => coSimROFresh (msgLen a) (w a) (state a)) := by
  unfold coSimROFresh
  exact (isOraclePPTOn_liftSampleBits hlen).bind_with (by fun_prop)

private theorem isOraclePPTOn_coSimROQueryPend {α : Type} {enc : α ↪ List Bool}
    {msgLen : α → ℕ} {w : α → List Bool} {state : α → COSimState}
    {c : α → Bool} {ct : α → List Bool} {p0 p1 : α → Option (List Bool × List Bool)}
    (hlen : ComputableInPolyTime msgLen enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hs : ComputableInPolyTime state enc encCOSimState)
    (hc : ComputableInPolyTime c enc encBool)
    (hct : ComputableInPolyTime ct enc encBits)
    (hp0 : ComputableInPolyTime p0 enc (encOption (encProd encBits encBits)))
    (hp1 : ComputableInPolyTime p1 enc (encOption (encProd encBits encBits))) :
    IsOraclePPTOn enc (encProd encBits encCOSimState)
      (fun a => coSimROQueryPend (msgLen a) (w a) (state a) (c a) (ct a) (p0 a) (p1 a)) := by
  unfold coSimROQueryPend
  refine (isOraclePPTOn_simQueryOT hlen hc).bind_with ?_
  have hans : ComputableInPolyTime
      (fun p : α × List Bool => Cslib.BitString.listXor (msgLen p.1) [ct p.1, p.2])
      (encProd enc encBits) encBits := by
    have hwords : ComputableInPolyTime (fun p : α × List Bool => [ct p.1, p.2])
        (encProd enc encBits) (encList encBits) := by fun_prop
    exact ComputableInPolyTime.bitsXorWithInput (hlen.comp (by fun_prop)) hwords
  exact (hans.prod (by fun_prop)).isOraclePPTOn

private theorem isOraclePPTOn_coSimROStep {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    IsOraclePPTOn (encHandlerCall (encSimCaller F) encBool encCOSimState)
      (encProd encBits encCOSimState)
      (fun ⟨caller, req, state⟩ => coSimROStep (msgLen caller.1.1) req.2 state) := by
  unfold coSimROStep
  refine IsOraclePPTOn.optionElim (by fun_prop) ?_ (by fun_prop)
  refine IsOraclePPTOn.cond (by fun_prop) ?_
    (isOraclePPTOn_coSimROFresh (by fun_prop) (by fun_prop) (by fun_prop))
  refine IsOraclePPTOn.optionElim (by fun_prop) ?_ ?_
  · refine IsOraclePPTOn.optionElim (by fun_prop)
      (isOraclePPTOn_coSimROFresh (by fun_prop) (by fun_prop) (by fun_prop)) ?_
    refine IsOraclePPTOn.cond (by fun_prop)
      (isOraclePPTOn_coSimROQueryPend (by fun_prop) (by fun_prop) (by fun_prop)
        (ComputableInPolyTime.const true) (by fun_prop) (ComputableInPolyTime.const none)
        (ComputableInPolyTime.const none))
      (isOraclePPTOn_coSimROFresh (by fun_prop) (by fun_prop) (by fun_prop))
  · refine IsOraclePPTOn.cond (by fun_prop)
      (isOraclePPTOn_coSimROQueryPend (by fun_prop) (by fun_prop) (by fun_prop)
        (ComputableInPolyTime.const false) (by fun_prop) (ComputableInPolyTime.const none)
        (by fun_prop)) ?_
    refine IsOraclePPTOn.optionElim (by fun_prop)
      (isOraclePPTOn_coSimROFresh (by fun_prop) (by fun_prop) (by fun_prop)) ?_
    refine IsOraclePPTOn.cond (by fun_prop)
      (isOraclePPTOn_coSimROQueryPend (by fun_prop) (by fun_prop) (by fun_prop)
        (ComputableInPolyTime.const true) (by fun_prop) (by fun_prop)
        (ComputableInPolyTime.const none))
      (isOraclePPTOn_coSimROFresh (by fun_prop) (by fun_prop) (by fun_prop))

private theorem isOraclePPTOn_coSimOTFresh {α : Type} {enc : α ↪ List Bool}
    {msgLen : α → ℕ} {k0 k1 : α → List Bool} {state : α → COSimState}
    (hlen : ComputableInPolyTime msgLen enc encUnary)
    (hk0 : ComputableInPolyTime k0 enc encBits)
    (hk1 : ComputableInPolyTime k1 enc encBits)
    (hs : ComputableInPolyTime state enc encCOSimState) :
    IsOraclePPTOn enc (encProd encBits encCOSimState)
      (fun a => coSimOTFresh (msgLen a) (k0 a) (k1 a) (state a)) := by
  unfold coSimOTFresh
  refine (isOraclePPTOn_liftSampleBits hlen).bind_with ?_
  refine (isOraclePPTOn_liftSampleBits (hlen.comp (by fun_prop))).bind_with ?_
  fun_prop

private theorem isOraclePPTOn_coSimOTPend {α : Type} {enc : α ↪ List Bool}
    (choose1 : Bool) {msgLen : α → ℕ} {kFresh eKnown : α → List Bool} {state : α → COSimState}
    (hlen : ComputableInPolyTime msgLen enc encUnary)
    (hkFresh : ComputableInPolyTime kFresh enc encBits)
    (heKnown : ComputableInPolyTime eKnown enc encBits)
    (hs : ComputableInPolyTime state enc encCOSimState) :
    IsOraclePPTOn enc (encProd encBits encCOSimState)
      (fun a => coSimOTPend choose1 (msgLen a) (kFresh a) (eKnown a) (state a)) := by
  unfold coSimOTPend
  refine (isOraclePPTOn_simQueryOT hlen (ComputableInPolyTime.const choose1)).bind_with ?_
  refine (isOraclePPTOn_liftSampleBits (hlen.comp (by fun_prop))).bind_with ?_
  have hwords : ComputableInPolyTime
      (fun p : (α × List Bool) × List Bool => [eKnown p.1.1, p.1.2])
      (encProd (encProd enc encBits) encBits) (encList encBits) := by fun_prop
  have hctKnown : ComputableInPolyTime
      (fun p : (α × List Bool) × List Bool =>
        Cslib.BitString.listXor (msgLen p.1.1) [eKnown p.1.1, p.1.2])
      (encProd (encProd enc encBits) encBits) encBits :=
    ComputableInPolyTime.bitsXorWithInput (hlen.comp (by fun_prop)) hwords
  cases choose1
  · exact ((computableInPolyTime_coSimEncCt hctKnown (by fun_prop)).prod
      (by fun_prop)).isOraclePPTOn
  · exact ((computableInPolyTime_coSimEncCt (by fun_prop) hctKnown).prod
      (by fun_prop)).isOraclePPTOn

private theorem isOraclePPTOn_coSimOTBothCached {α : Type} {enc : α ↪ List Bool}
    {msgLen : α → ℕ} {e0 e1 : α → List Bool} {state : α → COSimState}
    (hlen : ComputableInPolyTime msgLen enc encUnary)
    (he0 : ComputableInPolyTime e0 enc encBits)
    (he1 : ComputableInPolyTime e1 enc encBits)
    (hs : ComputableInPolyTime state enc encCOSimState) :
    IsOraclePPTOn enc (encProd encBits encCOSimState)
      (fun a => coSimOTBothCached (msgLen a) (e0 a) (e1 a) (state a)) := by
  unfold coSimOTBothCached
  refine (isOraclePPTOn_simQueryOT hlen (ComputableInPolyTime.const false)).bind_with ?_
  dsimp only
  have hw0 : ComputableInPolyTime (fun p : α × List Bool => [e0 p.1, p.2])
      (encProd enc encBits) (encList encBits) := by fun_prop
  have hw1 : ComputableInPolyTime (fun p : α × List Bool => [e1 p.1, ([] : List Bool)])
      (encProd enc encBits) (encList encBits) := by fun_prop
  have hlen_p := hlen.comp (ComputableInPolyTime.fst enc encBits)
  have hct0 := ComputableInPolyTime.bitsXorWithInput hlen_p hw0
  have hct1 := ComputableInPolyTime.bitsXorWithInput hlen_p hw1
  exact ((computableInPolyTime_coSimEncCt hct0 hct1).prod (by fun_prop)).isOraclePPTOn

private theorem isOraclePPTOn_coSimOTStep {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    IsOraclePPTOn (encHandlerCall (encSimCaller F) encBool encCOSimState)
      (encProd encBits encCOSimState)
      (fun ⟨caller, req, state⟩ =>
        F.coSimOTStep (msgLen caller.1.1) caller.1.2 caller.2 req.2 state) := by
  unfold coSimOTStep
  refine IsOraclePPTOn.cond (by fun_prop) (by fun_prop) ?_
  refine IsOraclePPTOn.cond (by fun_prop) ?_ (by fun_prop)
  refine IsOraclePPTOn.optionElim (by fun_prop) ?_ ?_
  · refine IsOraclePPTOn.optionElim (by fun_prop) ?_ ?_
    · exact isOraclePPTOn_coSimOTFresh (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    · exact isOraclePPTOn_coSimOTPend true (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · refine IsOraclePPTOn.optionElim (by fun_prop) ?_ ?_
    · exact isOraclePPTOn_coSimOTPend false (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    · exact isOraclePPTOn_coSimOTBothCached (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

private theorem isOraclePPTOn_coSimStep {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    IsOraclePPTOn (encHandlerCall (encSimCaller F) encBool encCOSimState)
      (encProd encBits encCOSimState)
      (fun ⟨caller, req, state⟩ =>
        F.coSimStep (msgLen caller.1.1) caller.1.2 caller.2 req state) := by
  unfold coSimStep
  exact IsOraclePPTOn.cond (by fun_prop)
    (F.isOraclePPTOn_coSimROStep hlen) (F.isOraclePPTOn_coSimOTStep hlen)

private theorem encCOSimState_length_eq (s : COSimState) :
    (encCOSimState s).length =
      2 * (encList (encProd encBits encBits) s.roCache).length +
        2 * (encSilentOption (encProd encBits encBits) s.pend0).length +
        2 * (encSilentOption (encProd encBits encBits) s.pend1).length + 7 := by
  rcases s with ⟨c, u, p0, p1, q⟩
  enc_len [encCOSimState_apply, encCOROCache]

private theorem length_mem_support_liftSampleBits {w : ℕ} {ans : List Bool}
    (h : ans ∈ OracleComp.support (liftSampleBits w)) : ans.length = w := by
  obtain ⟨_, _, _, hpmf⟩ := ProbOracleComp.mem_support_iff_exists.mp h
  simp only [liftSampleBits, ProbOracleComp.run_interpret_sample,
    BitString.eval_sampleList, _root_.PMF.mem_support_map_iff] at hpmf
  rcases hpmf with ⟨_, y, hy, heq⟩
  obtain rfl := congrArg Prod.fst heq
  exact BitString.length_of_mem_support_uniformList hy

private theorem encSimStateGrowth_ro (msgLen : ℕ) (w ans : List Bool) (state : COSimState)
    (hans : ans.length = msgLen) {p0 p1 : Option (List Bool × List Bool)}
    (hp0 : p0 = state.pend0 ∨ p0 = none) (hp1 : p1 = state.pend1 ∨ p1 = none)
    (u q : Bool) :
    (encCOSimState ⟨(w, ans) :: state.roCache, u, p0, p1, q⟩).length ≤
      (encCOSimState state).length + 2 * (2 * (2 * w.length + 2 + msgLen) + 2) := by
  have hlen0 : (encSilentOption (encProd encBits encBits) p0).length ≤
      (encSilentOption (encProd encBits encBits) state.pend0).length := by
    rcases hp0 with rfl | rfl
    · exact le_rfl
    · simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
  have hlen1 : (encSilentOption (encProd encBits encBits) p1).length ≤
      (encSilentOption (encProd encBits encBits) state.pend1).length := by
    rcases hp1 with rfl | rfl
    · exact le_rfl
    · simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
  rw [encCOSimState_length_eq, encCOSimState_length_eq]
  dsimp only
  have hcache : (encList (encProd encBits encBits) ((w, ans) :: state.roCache)).length =
      (encList (encProd encBits encBits) state.roCache).length +
        2 * (2 * w.length + 1 + ans.length) + 1 := by
    enc_len [encList_cons, encProd_apply]
  omega

private theorem encSimStateGrowth_ot (msgLen : ℕ) (k0 k1 : List Bool) (state : COSimState)
    (p0 p1 : Option (List Bool × List Bool))
    (hp0 : p0 = none ∨ ∃ ct0, ct0.length = msgLen ∧ p0 = some (k0, ct0))
    (hp1 : p1 = none ∨ ∃ ct1, ct1.length = msgLen ∧ p1 = some (k1, ct1))
    (u q : Bool) :
    (encCOSimState ⟨state.roCache, u, p0, p1, q⟩).length ≤
      (encCOSimState state).length +
        2 * (2 * k0.length + 2 + msgLen + 1) + 2 * (2 * k1.length + 2 + msgLen + 1) := by
  have hlen0 : (encSilentOption (encProd encBits encBits) p0).length ≤
      2 * k0.length + 2 + msgLen + 1 := by
    rcases hp0 with rfl | ⟨ct0, hc0, rfl⟩
    · simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
    · rw [encSilentOption_some]; enc_len [encProd_apply]
  have hlen1 : (encSilentOption (encProd encBits encBits) p1).length ≤
      2 * k1.length + 2 + msgLen + 1 := by
    rcases hp1 with rfl | ⟨ct1, hc1, rfl⟩
    · simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
    · rw [encSilentOption_some]; enc_len [encProd_apply]
  rw [encCOSimState_length_eq, encCOSimState_length_eq]
  dsimp only
  omega

private theorem coSimROFresh_preserve (msgLen : ℕ) (w : List Bool) (state : COSimState)
    (result : List Bool × COSimState)
    (hres : result ∈ OracleComp.support (coSimROFresh msgLen w state)) :
    (encCOSimState result.2).length ≤
      (encCOSimState state).length + 2 * (2 * (2 * w.length + 2 + msgLen) + 2) := by
  unfold coSimROFresh at hres
  obtain ⟨_, hmem, hpure⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpure
  exact encSimStateGrowth_ro msgLen w _ state
    (length_mem_support_liftSampleBits hmem) (Or.inl rfl) (Or.inl rfl) _ _

private theorem coSimROQueryPend_preserve (msgLen : ℕ) (w : List Bool) (state : COSimState)
    (c : Bool) (ct : List Bool) {p0 p1 : Option (List Bool × List Bool)}
    (hp0 : p0 = state.pend0 ∨ p0 = none) (hp1 : p1 = state.pend1 ∨ p1 = none)
    (result : List Bool × COSimState)
    (hres : result ∈ OracleComp.support (coSimROQueryPend msgLen w state c ct p0 p1)) :
    (encCOSimState result.2).length ≤
      (encCOSimState state).length + 2 * (2 * (2 * w.length + 2 + msgLen) + 2) := by
  unfold coSimROQueryPend at hres
  obtain ⟨_, _, hpure⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpure
  exact encSimStateGrowth_ro msgLen w _ state (BitString.length_listXor _ _) hp0 hp1 _ _

private theorem coSimROStep_preserve (msgLen : ℕ) (w : List Bool) (state : COSimState)
    (result : List Bool × COSimState)
    (hres : result ∈ OracleComp.support (coSimROStep msgLen w state)) :
    (encCOSimState result.2).length ≤
      (encCOSimState state).length + 2 * (2 * (2 * w.length + 2 + msgLen) + 2) := by
  unfold coSimROStep at hres
  rcases hlook : coLookup state.roCache w with _ | ans
  · simp only [hlook, Option.elim_none] at hres
    split_ifs at hres
    · rcases hp0 : state.pend0 with _ | p0
      · simp only [hp0, Option.elim_none] at hres
        rcases hp1 : state.pend1 with _ | p1
        · simp only [hp1, Option.elim_none] at hres
          exact coSimROFresh_preserve msgLen w state result hres
        · simp only [hp1, Option.elim_some] at hres
          split_ifs at hres
          · exact coSimROQueryPend_preserve msgLen w state _ _ (Or.inr rfl) (Or.inr rfl) result hres
          · exact coSimROFresh_preserve msgLen w state result hres
      · simp only [hp0, Option.elim_some] at hres
        split_ifs at hres
        · exact coSimROQueryPend_preserve msgLen w state _ _ (Or.inr rfl) (Or.inl rfl) result hres
        · rcases hp1 : state.pend1 with _ | p1
          · simp only [hp1, Option.elim_none] at hres
            exact coSimROFresh_preserve msgLen w state result hres
          · simp only [hp1, Option.elim_some] at hres
            split_ifs at hres
            · exact coSimROQueryPend_preserve msgLen w state _ _ (Or.inl hp0.symm) (Or.inr rfl)
                result hres
            · exact coSimROFresh_preserve msgLen w state result hres
    · exact coSimROFresh_preserve msgLen w state result hres
  · simp only [hlook, Option.elim_some] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    dsimp only; omega

private theorem coSimOTStep_preserve (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (w : List Bool) (state : COSimState) (result : List Bool × COSimState)
    (hres : result ∈ OracleComp.support (F.coSimOTStep msgLen d keys w state)) :
    let k0 := F.smul (d, ofBits keys.secretKey, w)
    let k1 := F.smul (d, ofBits keys.secretKey, F.coSubWord d w keys.publicKey)
    (encCOSimState result.2).length ≤ (encCOSimState state).length +
      2 * (2 * k0.length + 2 + msgLen + 1) + 2 * (2 * k1.length + 2 + msgLen + 1) := by
  unfold coSimOTStep at hres
  dsimp only at hres ⊢
  set k0 := F.smul (d, ofBits keys.secretKey, w)
  set k1 := F.smul (d, ofBits keys.secretKey, F.coSubWord d w keys.publicKey)
  split_ifs at hres
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    dsimp only; omega
  · cases hl0 : coLookup state.roCache k0 <;>
      simp only [hl0, Option.elim_none, Option.elim_some] at hres
    · cases hl1 : coLookup state.roCache k1 <;>
        simp only [hl1, Option.elim_none, Option.elim_some] at hres
      · unfold coSimOTFresh at hres
        obtain ⟨_, hmem0, hbind⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
        obtain ⟨_, hmem1, hpure⟩ := OracleComp.mem_supportWith_bind_iff.mp hbind
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpure
        exact encSimStateGrowth_ot msgLen k0 k1 state _ _
          (Or.inr ⟨_, length_mem_support_liftSampleBits hmem0, rfl⟩)
          (Or.inr ⟨_, length_mem_support_liftSampleBits hmem1, rfl⟩) _ _
      · unfold coSimOTPend at hres
        simp only [ite_true] at hres
        obtain ⟨_, _, hbind⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
        obtain ⟨_, hmem0, hpure⟩ := OracleComp.mem_supportWith_bind_iff.mp hbind
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpure
        exact encSimStateGrowth_ot msgLen k0 k1 state _ _
          (Or.inr ⟨_, length_mem_support_liftSampleBits hmem0, rfl⟩) (Or.inl rfl) _ _
    · cases hl1 : coLookup state.roCache k1 <;>
        simp only [hl1, Option.elim_none, Option.elim_some] at hres
      · unfold coSimOTPend at hres
        simp only [Bool.false_eq_true, ite_false] at hres
        obtain ⟨_, _, hbind⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
        obtain ⟨_, hmem1, hpure⟩ := OracleComp.mem_supportWith_bind_iff.mp hbind
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpure
        exact encSimStateGrowth_ot msgLen k0 k1 state _ _
          (Or.inl rfl) (Or.inr ⟨_, length_mem_support_liftSampleBits hmem1, rfl⟩) _ _
      · unfold coSimOTBothCached at hres
        obtain ⟨_, _, hpure⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpure
        exact encSimStateGrowth_ot msgLen k0 k1 state _ _ (Or.inl rfl) (Or.inl rfl) _ _
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    rw [encCOSimState_length_eq, encCOSimState_length_eq]
    dsimp only
    simp only [encSilentOption_none, List.length_nil]
    omega

private noncomputable def coSimGrowth (msgLen : ℕ → ℕ) (caller : SimCaller F) (w : List Bool) : ℕ :=
  let k0 := F.smul (caller.1.2, ofBits caller.2.secretKey, w)
  let k1 := F.smul (caller.1.2, ofBits caller.2.secretKey,
    F.coSubWord caller.1.2 w caller.2.publicKey)
  2 * (2 * (2 * w.length + 2 + msgLen caller.1.1) + 2) +
    2 * (2 * k0.length + 2 + msgLen caller.1.1 + 1) +
    2 * (2 * k1.length + 2 + msgLen caller.1.1 + 1)

private theorem coSimGrowth_polyBounded {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    PolyBounded (fun p : SimCaller F × List Bool => (encProd (encSimCaller F) encBits p).length)
      (fun p => F.coSimGrowth msgLen p.1 p.2) := by
  have hp : ComputableInPolyTime (fun p : SimCaller F × List Bool => F.coSimGrowth msgLen p.1 p.2)
      (encProd (encSimCaller F) encBits) encUnary := by
    unfold coSimGrowth
    have hlen_c : ComputableInPolyTime (fun p : SimCaller F × List Bool => msgLen p.1.1.1)
        (encProd (encSimCaller F) encBits) encUnary := hlen.comp (by fun_prop)
    have hk0 : ComputableInPolyTime
        (fun p : SimCaller F × List Bool =>
          (F.smul (p.1.1.2, ofBits p.1.2.secretKey, p.2)).length)
        (encProd (encSimCaller F) encBits) encUnary :=
      ComputableInPolyTime.length_bits_comp (by fun_prop)
    have hk1 : ComputableInPolyTime
        (fun p : SimCaller F × List Bool =>
          (F.smul (p.1.1.2, ofBits p.1.2.secretKey,
            F.coSubWord p.1.1.2 p.2 p.1.2.publicKey)).length)
        (encProd (encSimCaller F) encBits) encUnary :=
      ComputableInPolyTime.length_bits_comp (by fun_prop)
    fun_prop
  simpa only [encUnary_apply, List.length_replicate] using hp.polyBounded_length

/-- The universal simulator `coSim` is uniformly strict oracle PPT whenever `msgLen` is
computable in unary polynomial time and `R` is uniform oracle PPT. -/
theorem isOraclePPTOn_coSim {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary)
    {R : ℕ → List Bool → WordOracleComp Bool Bool} (hR : IsOraclePPT encBool R) :
    IsOraclePPTOn (encProd encUnary F.encDesc) encBool (fun p => F.coSim msgLen R p.1 p.2) := by
  let initState : COSimState :=
    { roCache := [], otUsed := false, pend0 := none, pend1 := none, otQueried := false }
  have hrun := hR.run_interpret_preprocess_open_of_bounded_growth
    (External := Unit) (Caller := SimCaller F) (State := COSimState)
    (input := encSimCaller F) (operationEncoding := encBool) (stateEncoding := encCOSimState)
    (handler := fun caller => F.coSimStep (msgLen caller.1.1) caller.1.2 caller.2)
    (prepare := fun caller =>
      (caller.1.1, encProd F.encDesc encBits (caller.1.2, caller.2.publicKey)))
    (initial := fun _ => initState) (growth := F.coSimGrowth msgLen)
    (by fun_prop) (F.isOraclePPTOn_coSimStep hlen) (.const initState)
    (fun _ _ => True) (fun _ => trivial) (F.coSimGrowth_polyBounded hlen) ?_
  · have hsetup : IsOraclePPTOn (encProd encUnary F.encDesc) encCOKeyPair
        (fun p : ℕ × F.Desc => ProbOracleComp.sample (F.coSetupProb p.1 p.2)) :=
      F.isPPTOn_coSetupProb.isOraclePPTOn (Operation := Unit)
    have hfst : ComputableInPolyTime
        (fun p : SimCaller F × (Bool × COSimState) => p.2.1)
        (encProd (encSimCaller F) (encProd encBool encCOSimState)) encBool := by fun_prop
    exact (hsetup.bind_with (hrun.bind_with hfst.isOraclePPTOn)).of_eq fun _ => rfl
  · intro caller req state _ result hres
    refine ⟨trivial, ?_⟩
    unfold coSimStep at hres
    dsimp only [coSimGrowth]
    split_ifs at hres with hro
    · have h := coSimROStep_preserve (msgLen caller.1.1) req.2 state result hres; omega
    · have h := F.coSimOTStep_preserve (msgLen caller.1.1) caller.1.2 caller.2 req.2 state
        result hres
      dsimp only at h; omega

/-! ### Game equivalence up to `BothQueried` -/

private noncomputable def coKeysOfExp (d : F.Desc) (a : ZMod (F.order d)) : COKeyPair :=
  ⟨F.encode d (a • F.generator d), encNat a.val⟩

private theorem smul_ofBits_encNat_eq (d : F.Desc) {k₁ k₂ : ℕ}
    (hk : (k₁ : ZMod (F.order d)) = (k₂ : ZMod (F.order d))) {w : List Bool}
    (hw : F.isElem (d, w) = true) :
    F.smul (d, ofBits (encNat k₁), w) = F.smul (d, ofBits (encNat k₂), w) := by
  rcases F.exists_decode_eq_some_of_isElem hw with ⟨B, _, hB⟩
  rw [← hB]
  simp only [encNat_apply, ofBits_bits, F.smul_encode, hk]

private theorem coSubWord_of_isElem (d : F.Desc) (A : F.Carrier d) {w : List Bool}
    (hw : F.isElem (d, w) = true) :
    F.isElem (d, F.coSubWord d w (F.encode d A)) = true := by
  rcases F.exists_decode_eq_some_of_isElem hw with ⟨B, _, hB⟩
  rw [← hB, F.coSubWord_encode]
  exact F.isElem_encode d _

private theorem coSenderKey_ne_of_ne_zero (d : F.Desc) {a : ZMod (F.order d)} (ha : a ≠ 0)
    {w : List Bool} (hw : F.isElem (d, w) = true) :
    F.smul (d, a.val, w) ≠
      F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d))) := by
  rcases F.exists_decode_eq_some_of_isElem hw with ⟨B, _, hB⟩
  rw [← hB, F.coSubWord_encode, F.smul_encode, F.smul_encode, ZMod.natCast_zmod_val]
  intro heq
  have hgrp : a • B = a • (B - a • F.generator d) := F.encode_injective d heq
  have hzero : a • (a • F.generator d) = 0 := by
    rw [smul_sub] at hgrp
    have h1 := congrArg (a • B - ·) hgrp
    simpa [sub_sub_cancel, sub_self] using h1.symm
  have hsub : (a * a) • F.generator d = (0 : ZMod (F.order d)) • F.generator d := by
    rw [mul_smul, zero_smul, hzero]
  have ha2 : a * a = 0 := F.smul_generator_injective d hsub
  have hdvd : F.order d ∣ a.val * a.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using ha2
  have ha0 : a = 0 := by
    rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
    exact ((Nat.Prime.dvd_mul (F.prime_order d)).mp hdvd).elim id id
  exact ha ha0

private theorem coLookup_cons (w ans : List Bool) (cache : List (List Bool × List Bool)) :
    coLookup ((w, ans) :: cache) = Function.update (coLookup cache) w (some ans) := by
  funext x
  unfold coLookup
  by_cases hx : x = w
  · subst hx; simp
  · have hne : (w == x) = false := beq_false_of_ne (Ne.symm hx)
    simp [List.find?, hne, Function.update, hx]

private abbrev COFnState := (List Bool → Option (List Bool)) × Bool

private noncomputable def coFnLazyStep (msgLen : ℕ) (w : List Bool)
    (tbl : List Bool → Option (List Bool)) :
    PMF (List Bool × (List Bool → Option (List Bool))) :=
  match tbl w with
  | some ans => PMF.pure (ans, tbl)
  | none => (Cslib.BitString.uniformList msgLen).map fun ans =>
      (ans, Function.update tbl w (some ans))

private theorem run_coLazyROHandler_map (msgLen : ℕ) (w : List Bool)
    (cache : List (List Bool × List Bool)) :
    (ProbComp.eval (coLazyROHandler msgLen ((), w) cache)).map
        (fun (a, c') => (a, coLookup c')) =
      coFnLazyStep msgLen w (coLookup cache) := by
  unfold coLazyROHandler coFnLazyStep
  cases h : cache.find? (fun entry => entry.1 == w) with
  | none =>
    simp only [coLookup, h, Option.map_none, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rw [PMF.map]
    refine congrArg ((BitString.uniformList msgLen).bind ·) (funext fun ans => ?_)
    exact congrArg PMF.pure (Prod.ext rfl (coLookup_cons w ans cache))
  | some entry =>
    simp [coLookup, h, ProbComp.eval_pure]

private noncomputable def coFnRealHandler (msgLen : ℕ) (d : F.Desc) (a : ZMod (F.order d))
    (m0 m1 : List Bool) (req : Bool × List Bool) (st : COFnState) :
    PMF (List Bool × COFnState) :=
  if req.1 then
    (coFnLazyStep msgLen req.2 st.1).map fun p => (p.1, (p.2, st.2))
  else if st.2 then
    PMF.pure ([], st)
  else if F.isElem (d, req.2) then
    let k0 := F.smul (d, a.val, req.2)
    let k1 := F.smul (d, a.val, F.coSubWord d req.2 (F.encode d (a • F.generator d)))
    (coFnLazyStep msgLen k0 st.1).bind fun (pad0, t1) =>
      (coFnLazyStep msgLen k1 t1).bind fun (pad1, t2) =>
        PMF.pure (coSimEncCt (Cslib.BitString.listXor msgLen [pad0, m0])
          (Cslib.BitString.listXor msgLen [pad1, m1]), (t2, true))
  else
    PMF.pure ([], (st.1, true))

private noncomputable def coRealUniformGame (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → WordOracleComp Bool Bool) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (gen n d)).bind fun msgs =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (ProbOracleComp.runWith (F.coFnRealHandler (msgLen n) d a msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
          (fun _ => none, false)).map Prod.fst

private theorem coLazyROHandler_len (msgLen : ℕ) (u : Unit × List Bool)
    (c : List (List Bool × List Bool)) (hc : ∀ e ∈ c, e.2.length = msgLen)
    {x : List Bool × List (List Bool × List Bool)}
    (hx : x ∈ (ProbComp.eval (coLazyROHandler msgLen u c)).support) :
    x.1.length = msgLen ∧ ∀ e ∈ x.2, e.2.length = msgLen := by
  unfold coLazyROHandler at hx
  cases hf : c.find? (fun entry => entry.1 == u.2) with
  | none =>
    simp only [hf, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
    rcases hx with ⟨y, hy, rfl⟩
    refine ⟨BitString.length_of_mem_support_uniformList hy, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he'
    · exact BitString.length_of_mem_support_uniformList hy
    · exact hc e he'
  | some entry =>
    simp only [hf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
    rcases hx with rfl
    exact ⟨hc entry (List.mem_of_find?_eq_some hf), hc⟩

private theorem coRealHandler_roLenInv (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (q : Bool × List Bool) (s : CORealState)
    (hs : ∀ e ∈ s.roCache, e.2.length = msgLen)
    (ans : List Bool) (s' : CORealState)
    (hmem : (ans, s') ∈ (ProbComp.eval (F.coRealHandler msgLen d keys m0 m1 q s)).support) :
    ∀ e ∈ s'.roCache, e.2.length = msgLen := by
  unfold coRealHandler at hmem
  split_ifs at hmem with h1 h2
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hmem
    rcases hmem with ⟨r, hr, h⟩
    cases h
    exact (coLazyROHandler_len msgLen ((), q.2) s.roCache hs hr).2
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
    cases hmem
    exact hs
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hmem
    rcases hmem with ⟨otRes, hot, h⟩
    cases h
    rw [ProbOracleComp.eval_runState, ProbOracleComp.runWith_eq_run_interpret] at hot
    exact ProbOracleComp.run_interpret_invariant _ _
      (fun u c hc a s' hx => (coLazyROHandler_len msgLen u c hc hx).2) _ _ hs otRes.1 otRes.2 hot

private theorem coRealHandler_sim_fn (msgLen : ℕ) (d : F.Desc) (aNat : ℕ) (m0 m1 : List Bool)
    (prog : WordOracleComp Bool Bool) :
    let keys : COKeyPair := ⟨F.smul (d, aNat, F.encode d (F.generator d)), encNat aNat⟩
    let a : ZMod (F.order d) := aNat
    (ProbOracleComp.runWith (fun q s => ProbComp.eval (F.coRealHandler msgLen d keys m0 m1 q s))
        prog ⟨[], false⟩).map Prod.fst =
      (ProbOracleComp.runWith (F.coFnRealHandler msgLen d a m0 m1) prog
        (fun _ => none, false)).map Prod.fst := by
  intro keys a
  let inv (s : CORealState) : Prop := ∀ e ∈ s.roCache, e.2.length = msgLen
  let proj (s : CORealState) : COFnState := (coLookup s.roCache, s.otUsed)
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _ proj inv
    (F.coRealHandler_roLenInv msgLen d keys m0 m1) ?_ prog ⟨[], false⟩ fun _ h => by simp at h
  intro q s hs
  unfold coRealHandler coFnRealHandler
  split_ifs with h1 h2 h3
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    have hsub := run_coLazyROHandler_map msgLen q.2 s.roCache
    have h2 := congrArg (PMF.map fun p : List Bool × (List Bool → Option (List Bool)) =>
      (p.1, (p.2, s.otUsed))) hsub
    simpa only [PMF.map_comp, PMF.map, PMF.bind_bind, PMF.pure_bind, proj,
      Function.comp_def] using h2
  · simp [proj, ProbComp.eval_pure]
  · simp only [coSenderEncOracle, h3, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_bind, PMF.pure_bind]
    have hk0 : F.smul (d, ofBits keys.secretKey, q.2) = F.smul (d, a.val, q.2) := by
      simpa only [keys, encNat_apply, ofBits_bits] using
        F.smul_ofBits_encNat_eq d (ZMod.natCast_zmod_val a).symm h3
    have hk1 : F.smul (d, ofBits keys.secretKey, F.coSubWord d q.2 keys.publicKey) =
        F.smul (d, a.val, F.coSubWord d q.2 (F.encode d (a • F.generator d))) := by
      have hpk : keys.publicKey = F.encode d (a • F.generator d) := by
        simp [keys, a, F.smul_encode]
      rw [hpk]
      simpa only [keys, encNat_apply, ofBits_bits] using F.smul_ofBits_encNat_eq d
        (ZMod.natCast_zmod_val a).symm (F.coSubWord_of_isElem d (a • F.generator d) h3)
    rw [hk0, hk1]
    set k0 := F.smul (d, a.val, q.2)
    set k1 := F.smul (d, a.val, F.coSubWord d q.2 (F.encode d (a • F.generator d)))
    rw [← run_coLazyROHandler_map msgLen k0 s.roCache]
    simp only [PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun x0 hx0 => ?_
    have hx0' := coLazyROHandler_len msgLen ((), k0) s.roCache hs hx0
    simp only [Function.comp_def, Prod.map, id_eq]
    rw [← run_coLazyROHandler_map msgLen k1 x0.2, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun x1 hx1 => ?_
    have hx1' := coLazyROHandler_len msgLen ((), k1) x0.2 hx0'.2 hx1
    simp [proj, coSimEncCt, List.take_of_length_le hx0'.1.le,
      List.take_of_length_le hx1'.1.le]
  · simp [proj, coSenderEncOracle, h3]

private theorem advantage_coSenderRealGame_coRealUniformGame_le (setup : ℕ → PMF F.Desc)
    (msgLen : ℕ → ℕ) (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → WordOracleComp Bool Bool) (n : ℕ) :
    Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (F.coRealUniformGame setup msgLen gen R n) ≤ 1 / 2 ^ n := by
  unfold coSenderRealGame coRealUniformGame coSetupProb Game.withSetup
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_runState,
    PMF.bind_bind, PMF.pure_bind]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  refine Game.advantage_bind_le_nnreal (ProbComp.eval (gen n d)) _ _ fun msgs => ?_
  have hrew : (ProbComp.eval (F.sampleExp n d)).bind (fun a =>
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (F.coRealHandler (msgLen n) d
          ⟨F.smul (d, a, F.encode d (F.generator d)), encNat a⟩ msgs.1 msgs.2 q s))
        (R n (encProd F.encDesc encBits (d, F.smul (d, a, F.encode d (F.generator d)))))
        ⟨[], false⟩).bind fun res => PMF.pure res.1) =
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        (ProbOracleComp.runWith (F.coFnRealHandler (msgLen n) d (a : ZMod (F.order d))
          msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits (d, F.encode d ((a : ZMod (F.order d)) • F.generator d))))
          (fun _ => none, false)).map Prod.fst := by
    refine PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    have hsim := F.coRealHandler_sim_fn (msgLen n) d a msgs.1 msgs.2
      (R n (encProd F.encDesc encBits (d, F.smul (d, a, F.encode d (F.generator d)))))
    simpa only [F.smul_encode, PMF.map, Function.comp_def] using hsim
  rw [hrew]
  exact F.advantage_bind_sampleExp_le n d fun a =>
    (ProbOracleComp.runWith (F.coFnRealHandler (msgLen n) d a msgs.1 msgs.2)
      (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
      (fun _ => none, false)).map Prod.fst

/-! ### Simulator equivalence up to `coBad` (`BothQueried`) -/

private noncomputable def coSimJointHandler (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (req : Bool × List Bool) (st : COSimState × Bool) :
    PMF (List Bool × COSimState × Bool) :=
  (ProbOracleComp.runWith (fun q b => ProbComp.eval (coIdealOTHandler m0 m1 q b))
      (F.coSimStep msgLen d keys req st.1) st.2).map
    fun ⟨⟨r, s'⟩, b'⟩ => (r, (s', b'))

private noncomputable def coSimJointUniformGame (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → WordOracleComp Bool Bool) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (gen n d)).bind fun msgs =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (ProbOracleComp.runWith
          (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
          (⟨[], false, none, none, false⟩, false)).map Prod.fst

private theorem coSimStep_eq_coKeysOfExp (msgLen : ℕ) (d : F.Desc) (a : ℕ) :
    F.coSimStep msgLen d ⟨F.smul (d, a, F.encode d (F.generator d)), encNat a⟩ =
      F.coSimStep msgLen d (F.coKeysOfExp d (a : ZMod (F.order d))) := by
  funext q st
  rcases q with ⟨b, w⟩
  cases b
  · simp only [coSimStep, coSimOTStep, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : st.otUsed
    · simp [hu]
    · by_cases his : F.isElem (d, w)
      · have hk0 : F.smul (d, ofBits (encNat a), w) =
            F.smul (d, ofBits (encNat (a : ZMod (F.order d)).val), w) :=
          F.smul_ofBits_encNat_eq d (ZMod.natCast_zmod_val _).symm his
        have hpk : F.smul (d, a, F.encode d (F.generator d)) =
            (F.coKeysOfExp d (a : ZMod (F.order d))).publicKey := by
          simp [coKeysOfExp, F.smul_encode]
        have hk1 : F.smul (d, ofBits (encNat a),
              F.coSubWord d w (F.smul (d, a, F.encode d (F.generator d)))) =
            F.smul (d, ofBits (encNat (a : ZMod (F.order d)).val),
              F.coSubWord d w (F.coKeysOfExp d (a : ZMod (F.order d))).publicKey) := by
          rw [hpk]
          exact F.smul_ofBits_encNat_eq d (ZMod.natCast_zmod_val _).symm
            (F.coSubWord_of_isElem d _ his)
        simp only [hu, Bool.false_eq_true, ↓reduceIte, his]
        dsimp only [coKeysOfExp] at hk1 ⊢
        rw [hk0, hk1]
      · simp [hu, his]
  · simp [coSimStep]

private theorem advantage_coSimJointUniform_coSenderIdeal_le (setup : ℕ → PMF F.Desc)
    (msgLen : ℕ → ℕ) (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → WordOracleComp Bool Bool) (n : ℕ) :
    Game.advantage (coSenderIdealGame setup gen (F.coSim msgLen R) n)
      (F.coSimJointUniformGame setup msgLen gen R n) ≤ 1 / 2 ^ n := by
  unfold coSenderIdealGame coSimJointUniformGame coSim coSetupProb Game.withSetup
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  refine Game.advantage_bind_le_nnreal (ProbComp.eval (gen n d)) _ _ fun msgs => ?_
  simp only [ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_run_interpret, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
  have hrew : (ProbComp.eval (F.sampleExp n d)).bind (fun a =>
      (ProbOracleComp.runWith
        (fun q state =>
          (ProbOracleComp.runWith
            (fun q_1 b => ProbComp.eval (coIdealOTHandler msgs.1 msgs.2 q_1 b))
            (F.coSimStep (msgLen n) d ⟨F.smul (d, a, F.encode d (F.generator d)), encNat a⟩
              q state.1) state.2).map
            fun x => (x.1.1, x.1.2, x.2))
        (R n (encProd F.encDesc encBits (d, F.smul (d, a, F.encode d (F.generator d)))))
        (⟨[], false, none, none, false⟩, false)).bind fun x => PMF.pure x.1) =
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        (ProbOracleComp.runWith
          (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d (a : ZMod (F.order d)))
            msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits
            (d, F.encode d ((a : ZMod (F.order d)) • F.generator d))))
          (⟨[], false, none, none, false⟩, false)).map Prod.fst := by
    refine PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    rw [F.coSimStep_eq_coKeysOfExp (msgLen n) d a, F.smul_encode, PMF.map]
    rfl
  dsimp only [StateT.run] at hrew ⊢
  rw [show (ProbComp.eval (F.sampleExp n d)).bind _ = _ from hrew]
  exact F.advantage_bind_sampleExp_le n d fun a =>
    (ProbOracleComp.runWith
      (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
      (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
      (⟨[], false, none, none, false⟩, false)).map Prod.fst

private def coBad (s : COSimState) : Prop :=
  s.otUsed = true ∧
    ((s.pend0 = none ∧ s.pend1 = none ∧ s.otQueried = true) ∨
     (∃ p, s.pend0 = some p ∧ (coLookup s.roCache p.1).isSome = true) ∨
     (∃ p, s.pend1 = some p ∧ (coLookup s.roCache p.1).isSome = true))

private def coBadBool (s : COSimState) : Bool :=
  s.otUsed && ((s.pend0.isNone && s.pend1.isNone && s.otQueried) ||
    (s.pend0.elim false fun p => (coLookup s.roCache p.1).isSome) ||
    (s.pend1.elim false fun p => (coLookup s.roCache p.1).isSome))

private theorem coBad_iff_coBadBool (s : COSimState) : coBad s ↔ coBadBool s = true := by
  unfold coBad coBadBool
  cases s.pend0 <;> cases s.pend1 <;> simp [Bool.and_eq_true, Bool.or_eq_true]

private noncomputable def coMatchedSimHandler (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (req : Bool × List Bool) (st : COSimState × Bool) :
    PMF (List Bool × COSimState × Bool) :=
  let s := st.1
  if req.1 then
    match coLookup s.roCache req.2 with
    | some ans => PMF.pure (ans, st)
    | none =>
      if s.otUsed && s.otQueried then
        match s.pend0 with
        | some p0 =>
          if req.2 == p0.1 then
            let ans := Cslib.BitString.listXor msgLen [p0.2, m0]
            PMF.pure (ans, (⟨(req.2, ans) :: s.roCache, s.otUsed, s.pend0, s.pend1, s.otQueried⟩,
              st.2))
          else
            match s.pend1 with
            | some p1 =>
              if req.2 == p1.1 then
                let ans := Cslib.BitString.listXor msgLen [p1.2, m1]
                PMF.pure (ans,
                  (⟨(req.2, ans) :: s.roCache, s.otUsed, s.pend0, s.pend1, s.otQueried⟩, st.2))
              else F.coSimJointHandler msgLen d keys m0 m1 req st
            | none => F.coSimJointHandler msgLen d keys m0 m1 req st
        | none =>
          match s.pend1 with
          | some p1 =>
            if req.2 == p1.1 then
              let ans := Cslib.BitString.listXor msgLen [p1.2, m1]
              PMF.pure (ans, (⟨(req.2, ans) :: s.roCache, s.otUsed, s.pend0, s.pend1, s.otQueried⟩,
                st.2))
            else F.coSimJointHandler msgLen d keys m0 m1 req st
          | none => F.coSimJointHandler msgLen d keys m0 m1 req st
      else F.coSimJointHandler msgLen d keys m0 m1 req st
  else if !s.otUsed ∧ F.isElem (d, req.2) then
    let a := ofBits keys.secretKey
    let k0 := F.smul (d, a, req.2)
    let k1 := F.smul (d, a, F.coSubWord d req.2 keys.publicKey)
    match coLookup s.roCache k0, coLookup s.roCache k1 with
    | some e0, some e1 =>
      PMF.pure (coSimEncCt (Cslib.BitString.listXor msgLen [e0, m0])
        (Cslib.BitString.listXor msgLen [e1, m1]), (⟨s.roCache, true, none, none, true⟩, true))
    | _, _ => F.coSimJointHandler msgLen d keys m0 m1 req st
  else F.coSimJointHandler msgLen d keys m0 m1 req st

private def coSimInv (msgLen : ℕ) (st : COSimState × Bool) : Prop :=
  (∀ e ∈ st.1.roCache, e.2.length = msgLen) ∧
  (∀ p, st.1.pend0 = some p → p.2.length = msgLen) ∧
  (∀ p, st.1.pend1 = some p → p.2.length = msgLen) ∧
  (∀ p0 p1, st.1.pend0 = some p0 → st.1.pend1 = some p1 → p0.1 ≠ p1.1) ∧
  (st.1.otUsed = false → st.1.pend0 = none ∧ st.1.pend1 = none ∧ st.1.otQueried = false) ∧
  (st.1.otQueried = st.2)

private theorem coSimROFresh_otUsed_eq {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROFresh msgLen w s) b).support) :
    s'.otUsed = s.otUsed := by
  simp only [coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
    PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hrun
  rcases hrun with ⟨_, _, he⟩; cases he; rfl

private theorem coSimROQueryPend_otUsed_eq {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {c : Bool} {ct : List Bool} {p0 p1 : Option (List Bool × List Bool)}
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROQueryPend msgLen w s c ct p0 p1) b).support) :
    s'.otUsed = s.otUsed := by
  cases b <;>
    simp only [coSimROQueryPend, simQueryOT, coIdealOTHandler, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
      PMF.support_pure, Set.mem_singleton_iff] at hrun <;>
    cases hrun <;> rfl

private theorem coSimROStep_otUsed_eq {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROStep msgLen w s) b).support) :
    s'.otUsed = s.otUsed := by
  unfold coSimROStep at hrun
  cases hl : coLookup s.roCache w with
  | some ans =>
    simp only [hl, Option.elim_some, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hrun
    cases hrun; rfl
  | none =>
    rw [hl, Option.elim_none] at hrun
    split_ifs at hrun
    · cases hp0 : s.pend0 <;> simp only [hp0, Option.elim_none, Option.elim_some] at hrun
      · cases hp1 : s.pend1 <;> simp only [hp1, Option.elim_none, Option.elim_some] at hrun
        · exact coSimROFresh_otUsed_eq hrun
        · split_ifs at hrun
          · exact coSimROQueryPend_otUsed_eq hrun
          · exact coSimROFresh_otUsed_eq hrun
      · split_ifs at hrun
        · exact coSimROQueryPend_otUsed_eq hrun
        · cases hp1 : s.pend1 <;> simp only [hp1, Option.elim_none, Option.elim_some] at hrun
          · exact coSimROFresh_otUsed_eq hrun
          · split_ifs at hrun
            · exact coSimROQueryPend_otUsed_eq hrun
            · exact coSimROFresh_otUsed_eq hrun
    · exact coSimROFresh_otUsed_eq hrun

private theorem coSimROFresh_pend_pres (isZero : Bool) {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    {p : List Bool × List Bool}
    (hp : (if isZero then s.pend0 else s.pend1) = some p) (hne : w ≠ p.1)
    (hsome : (coLookup s.roCache p.1).isSome = true)
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROFresh msgLen w s) b).support) :
    ∃ p, (if isZero then s'.pend0 else s'.pend1) = some p ∧
      (coLookup s'.roCache p.1).isSome = true := by
  simp only [coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
    PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hrun
  rcases hrun with ⟨_, _, he⟩; cases he
  exact ⟨p, hp, by simpa [coLookup_cons, hne.symm] using hsome⟩

private theorem coSimROStep_pend_pres (isZero : Bool) {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    (hp : ∃ p, (if isZero then s.pend0 else s.pend1) = some p ∧
      (coLookup s.roCache p.1).isSome = true)
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROStep msgLen w s) b).support) :
    ∃ p, (if isZero then s'.pend0 else s'.pend1) = some p ∧
      (coLookup s'.roCache p.1).isSome = true := by
  rcases hp with ⟨p, hp0, hsome⟩
  unfold coSimROStep at hrun
  cases hl : coLookup s.roCache w with
  | some ans =>
    simp only [hl, Option.elim_some, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hrun
    cases hrun; exact ⟨p, hp0, hsome⟩
  | none =>
    have hne : w ≠ p.1 := by intro heq; subst heq; simp [hl] at hsome
    rw [hl, Option.elim_none] at hrun
    split_ifs at hrun
    · cases h0 : s.pend0 with
      | none =>
        have h1 : s.pend1 = some p := by cases isZero <;> simp_all
        simp only [h0, h1, Option.elim_none, Option.elim_some, beq_false_of_ne hne,
          Bool.false_eq_true, ↓reduceIte] at hrun
        exact coSimROFresh_pend_pres isZero hp0 hne hsome hrun
      | some p0 =>
        simp only [h0, Option.elim_some] at hrun
        split_ifs at hrun with heq0
        · cases b <;>
            simp only [coSimROQueryPend, simQueryOT, coIdealOTHandler, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
              Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
              PMF.support_pure, Set.mem_singleton_iff] at hrun <;>
            cases hrun <;>
            · cases isZero
              · exact ⟨p, hp0, by simpa [coLookup_cons, hne.symm] using hsome⟩
              · rw [h0] at hp0; cases hp0; exact absurd (beq_iff_eq.mp heq0) hne
        · cases hp1 : s.pend1 <;> simp only [hp1, Option.elim_none, Option.elim_some] at hrun
          · exact coSimROFresh_pend_pres isZero hp0 hne hsome hrun
          · split_ifs at hrun with heq1
            · cases b <;>
                simp only [coSimROQueryPend, simQueryOT, coIdealOTHandler,
                  ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
                  ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, Bool.false_eq_true,
                  ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.support_pure,
                  Set.mem_singleton_iff] at hrun <;>
                cases hrun <;>
                · cases isZero
                  · rw [hp1] at hp0; cases hp0; exact absurd (beq_iff_eq.mp heq1) hne
                  · exact ⟨p, by simpa [h0] using hp0,
                      by simpa [coLookup_cons, hne.symm] using hsome⟩
            · exact coSimROFresh_pend_pres isZero hp0 hne hsome hrun
    · exact coSimROFresh_pend_pres isZero hp0 hne hsome hrun

private theorem coSimJointHandler_bad_absorb (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (q : Bool × List Bool) (st : COSimState × Bool) (hb : coBad st.1)
    {x : List Bool × COSimState × Bool}
    (hx : x ∈ (F.coSimJointHandler msgLen d keys m0 m1 q st).support) :
    coBad x.2.1 := by
  rcases hb with ⟨hu, hdisj⟩
  unfold coSimJointHandler coSimStep at hx
  simp only [PMF.mem_support_map_iff] at hx
  rcases hx with ⟨⟨⟨r, s'⟩, b'⟩, hrun, heq⟩
  cases heq
  by_cases hq : q.1 = true
  · simp only [hq, ↓reduceIte] at hrun
    have hu' : s'.otUsed = true := (coSimROStep_otUsed_eq hrun).trans hu
    rcases hdisj with ⟨hp0, hp1, hoq⟩ | hp0 | hp1
    · unfold coSimROStep at hrun
      cases hl : coLookup st.1.roCache q.2 with
      | some ans =>
        simp only [hl, Option.elim_some, ProbOracleComp.runWith_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hrun
        cases hrun; exact ⟨hu, Or.inl ⟨hp0, hp1, hoq⟩⟩
      | none =>
        have hcond : (st.1.otUsed && !st.1.otQueried) = false := by simp [hu, hoq]
        simp only [hl, Option.elim_none, hcond, Bool.false_eq_true, ↓reduceIte, coSimROFresh,
          liftSampleBits, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          BitString.eval_sampleList, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hrun
        rcases hrun with ⟨_, _, he⟩; cases he
        exact ⟨hu', Or.inl ⟨hp0, hp1, hoq⟩⟩
    · exact ⟨hu', Or.inr (Or.inl (coSimROStep_pend_pres true hp0 hrun))⟩
    · exact ⟨hu', Or.inr (Or.inr (coSimROStep_pend_pres false hp1 hrun))⟩
  · simp only [hq, Bool.false_eq_true, ↓reduceIte, coSimOTStep, hu, ↓reduceIte,
      ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff] at hrun
    cases hrun; exact ⟨hu, hdisj⟩

private def coMatchedInv (msgLen : ℕ) (m0 m1 : List Bool) (st : COSimState × Bool) : Prop :=
  coSimInv msgLen st ∧
  (∀ p v, st.1.pend0 = some p → coLookup st.1.roCache p.1 = some v →
    v = Cslib.BitString.listXor msgLen [p.2, m0]) ∧
  (∀ p v, st.1.pend1 = some p → coLookup st.1.roCache p.1 = some v →
    v = Cslib.BitString.listXor msgLen [p.2, m1])

private theorem coSimROFresh_inv {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    (hs : coSimInv msgLen (s, b))
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROFresh msgLen w s) b).support) :
    coSimInv msgLen (s', b') := by
  rcases hs with ⟨hrc, hp0, hp1, hne, hot, hoq⟩
  simp only [coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
    PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hrun
  rcases hrun with ⟨ans, hans, he⟩; cases he
  refine ⟨fun e he => ?_, hp0, hp1, hne, hot, hoq⟩
  rcases List.mem_cons.mp he with rfl | he'
  · exact BitString.length_of_mem_support_uniformList hans
  · exact hrc e he'

private theorem coSimROQueryPend_inv {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {c : Bool} {ct : List Bool} (p0 p1 : Option (List Bool × List Bool))
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    (hrc : ∀ e ∈ s.roCache, e.2.length = msgLen)
    (hp0 : ∀ p, p0 = some p → p.2.length = msgLen)
    (hp1 : ∀ p, p1 = some p → p.2.length = msgLen)
    (hne : ∀ q0 q1, p0 = some q0 → p1 = some q1 → q0.1 ≠ q1.1)
    (hu : s.otUsed = true)
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROQueryPend msgLen w s c ct p0 p1) b).support) :
    coSimInv msgLen (s', b') := by
  cases b <;>
    simp only [coSimROQueryPend, simQueryOT, coIdealOTHandler, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
      PMF.support_pure, Set.mem_singleton_iff] at hrun <;>
    cases hrun <;>
    refine ⟨fun e he => ?_, hp0, hp1, hne, fun h => absurd h (by simp [hu]), rfl⟩ <;>
    (rcases List.mem_cons.mp he with rfl | he'
     · exact BitString.length_listXor _ _
     · exact hrc e he')

private theorem coSimROStep_inv {msgLen : ℕ} {w : List Bool} {s : COSimState}
    {m0 m1 : List Bool} {b : Bool} {r : List Bool} {s' : COSimState} {b' : Bool}
    (hs : coSimInv msgLen (s, b))
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROStep msgLen w s) b).support) :
    coSimInv msgLen (s', b') := by
  rcases hs with ⟨hrc, hp0, hp1, hne, hot, hoq⟩
  unfold coSimROStep at hrun
  cases hl : coLookup s.roCache w with
  | some ans =>
    simp only [hl, Option.elim_some, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hrun
    cases hrun; exact ⟨hrc, hp0, hp1, hne, hot, hoq⟩
  | none =>
    rw [hl, Option.elim_none] at hrun
    split_ifs at hrun with hcond
    · have hu1 : s.otUsed = true := ((Bool.and_eq_true _ _).mp hcond).1
      cases h0 : s.pend0 with
      | none =>
        simp only [h0, Option.elim_none] at hrun
        cases h1 : s.pend1 with
        | none =>
          simp only [h1, Option.elim_none] at hrun
          exact coSimROFresh_inv ⟨hrc, hp0, hp1, hne, hot, hoq⟩ hrun
        | some p1 =>
          simp only [h1, Option.elim_some] at hrun
          split_ifs at hrun
          · exact coSimROQueryPend_inv none none hrc (by simp) (by simp) (by simp) hu1 hrun
          · exact coSimROFresh_inv ⟨hrc, hp0, hp1, hne, hot, hoq⟩ hrun
      | some p0 =>
        simp only [h0, Option.elim_some] at hrun
        split_ifs at hrun
        · exact coSimROQueryPend_inv none s.pend1 hrc (by simp) hp1 (by simp) hu1 hrun
        · cases h1 : s.pend1 with
          | none =>
            simp only [h1, Option.elim_none] at hrun
            exact coSimROFresh_inv ⟨hrc, hp0, hp1, hne, hot, hoq⟩ hrun
          | some p1 =>
            simp only [h1, Option.elim_some] at hrun
            split_ifs at hrun
            · exact coSimROQueryPend_inv (some p0) none hrc
                (fun p h => hp0 p (h0 ▸ h)) (by simp) (by simp) hu1 hrun
            · exact coSimROFresh_inv ⟨hrc, hp0, hp1, hne, hot, hoq⟩ hrun
    · exact coSimROFresh_inv ⟨hrc, hp0, hp1, hne, hot, hoq⟩ hrun

private theorem coSimOTStep_inv {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)} (ha : a ≠ 0)
    {w : List Bool} {s : COSimState} {m0 m1 : List Bool} {b : Bool}
    {r : List Bool} {s' : COSimState} {b' : Bool} (hs : coSimInv msgLen (s, b))
    (hrun : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (F.coSimOTStep msgLen d (F.coKeysOfExp d a) w s) b).support) :
    coSimInv msgLen (s', b') := by
  rcases hs with ⟨hrc, hp0, hp1, hne, hot, hoq⟩
  unfold coSimOTStep at hrun
  split_ifs at hrun with hu his
  · simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff] at hrun
    cases hrun; exact ⟨hrc, hp0, hp1, hne, hot, hoq⟩
  · have huf : s.otUsed = false := Bool.eq_false_iff.mpr hu
    have hk_ne : F.smul (d, ofBits (F.coKeysOfExp d a).secretKey, w) ≠
        F.smul (d, ofBits (F.coKeysOfExp d a).secretKey,
          F.coSubWord d w (F.coKeysOfExp d a).publicKey) := by
      simpa only [coKeysOfExp, encNat_apply, ofBits_bits] using
        F.coSenderKey_ne_of_ne_zero d ha his
    cases hl0 : coLookup s.roCache (F.smul (d, ofBits (F.coKeysOfExp d a).secretKey, w)) <;>
      cases hl1 : coLookup s.roCache (F.smul (d, ofBits (F.coKeysOfExp d a).secretKey,
        F.coSubWord d w (F.coKeysOfExp d a).publicKey)) <;>
      simp only [hl0, hl1, Option.elim_none, Option.elim_some] at hrun
    · simp only [coSimOTFresh, liftSampleBits, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
        PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hrun
      rcases hrun with ⟨_, h0, _, h1, he⟩; cases he
      refine ⟨hrc, fun p hp => ?_, fun p hp => ?_, fun p0 p1 h0 h1 => ?_,
        fun h => absurd h (by simp), hoq.symm.trans (hot huf).2.2 |>.symm⟩
      · cases hp; exact BitString.length_of_mem_support_uniformList h0
      · cases hp; exact BitString.length_of_mem_support_uniformList h1
      · cases h0; cases h1; exact hk_ne
    · cases b <;>
        simp only [coSimOTPend, simQueryOT, coIdealOTHandler, liftSampleBits,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
          Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
          PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hrun <;>
        · rcases hrun with ⟨_, h0, he⟩; cases he
          refine ⟨hrc, fun p hp => ?_, by simp, by simp, fun h => absurd h (by simp), rfl⟩
          cases hp; exact BitString.length_of_mem_support_uniformList h0
    · cases b <;>
        simp only [coSimOTPend, simQueryOT, coIdealOTHandler, liftSampleBits,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
          Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
          PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hrun <;>
        · rcases hrun with ⟨_, h1, he⟩; cases he
          refine ⟨hrc, by simp, fun p hp => ?_, by simp, fun h => absurd h (by simp), rfl⟩
          cases hp; exact BitString.length_of_mem_support_uniformList h1
    · cases b <;>
        simp only [coSimOTBothCached, simQueryOT, coIdealOTHandler, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
          PMF.support_pure, Set.mem_singleton_iff] at hrun <;>
        · cases hrun
          exact ⟨hrc, by simp, by simp, by simp, fun h => absurd h (by simp), rfl⟩
  · simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff] at hrun
    cases hrun
    exact ⟨hrc, by simp, by simp, by simp, fun h => absurd h (by simp), hoq⟩

private theorem coSimJointHandler_inv_preserve {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 : List Bool}
    (q : Bool × List Bool) (st : COSimState × Bool) (hst : coSimInv msgLen st)
    (ans : List Bool) (st' : COSimState × Bool)
    (hmem : (ans, st') ∈ (F.coSimJointHandler msgLen d (F.coKeysOfExp d a) m0 m1 q st).support) :
    coSimInv msgLen st' := by
  unfold coSimJointHandler coSimStep at hmem
  simp only [PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨⟨r, s'⟩, b'⟩, hrun, heq⟩
  cases heq
  by_cases hq : q.1 = true
  · simp only [hq, ↓reduceIte] at hrun
    exact coSimROStep_inv hst hrun
  · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hrun
    exact F.coSimOTStep_inv ha hst hrun

private theorem coSimJoint_fresh_pend_bad (isZero : Bool) {msgLen : ℕ} {d : F.Desc}
    {keys : COKeyPair} {m0 m1 : List Bool} {q : Bool × List Bool} {st : COSimState × Bool}
    (hq : q.1 = true) (hl : coLookup st.1.roCache q.2 = none)
    (hot : (st.1.otUsed && st.1.otQueried) = true) {p : List Bool × List Bool}
    (hp : (if isZero then st.1.pend0 else st.1.pend1) = some p) (heq : (q.2 == p.1) = true)
    {ans : List Bool} {st' : COSimState × Bool} (hb' : ¬coBad st'.1) :
    F.coSimJointHandler msgLen d keys m0 m1 q st (ans, st') = 0 := by
  refine (PMF.apply_eq_zero_iff _ _).mpr fun hmem => hb' ?_
  have hu : st.1.otUsed = true := ((Bool.and_eq_true _ _).mp hot).1
  have hoq : st.1.otQueried = true := ((Bool.and_eq_true _ _).mp hot).2
  have hcond : (st.1.otUsed && !st.1.otQueried) = false := by simp [hu, hoq]
  unfold coSimJointHandler coSimStep at hmem
  simp only [hq, ↓reduceIte, coSimROStep, hl, Option.elim_none, hcond, Bool.false_eq_true,
    ↓reduceIte, coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
    PMF.mem_support_map_iff, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
  rcases hmem with ⟨⟨⟨r, s'⟩, b'⟩, ⟨y, _, hy⟩, he⟩; cases hy; cases he
  have hqp : p.1 = q.2 := (beq_iff_eq.mp heq).symm
  cases isZero
  · exact ⟨hu, Or.inr (Or.inr ⟨p, hp, by simp [coLookup_cons, hqp]⟩)⟩
  · exact ⟨hu, Or.inr (Or.inl ⟨p, hp, by simp [coLookup_cons, hqp]⟩)⟩

private theorem coSimJointHandler_agree_matched_ro {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} (w : List Bool) (st : COSimState × Bool)
    (ans : List Bool) (st' : COSimState × Bool) (hb' : ¬coBad st'.1) :
    F.coSimJointHandler msgLen d keys m0 m1 (true, w) st (ans, st') =
      F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st (ans, st') := by
  unfold coMatchedSimHandler
  simp only [↓reduceIte]
  cases hl : coLookup st.1.roCache w with
  | some v =>
    simp only [coSimJointHandler, coSimStep, ↓reduceIte, coSimROStep, hl, Option.elim_some,
      ProbOracleComp.runWith_pure, PMF.pure_map]
  | none =>
    by_cases hot : st.1.otUsed && st.1.otQueried
    · have hu : st.1.otUsed = true := ((Bool.and_eq_true _ _).mp hot).1
      simp only [hot, ↓reduceIte]
      have hpend1 (p0Opt : Option (List Bool × List Bool)) (hp0Eq : st.1.pend0 = p0Opt) :
          F.coSimJointHandler msgLen d keys m0 m1 (true, w) st (ans, st') =
            (match st.1.pend1 with
              | some p1 => if w == p1.1 then
                  PMF.pure (BitString.listXor msgLen [p1.2, m1],
                    (({ roCache := (w, BitString.listXor msgLen [p1.2, m1]) :: st.1.roCache,
                        otUsed := st.1.otUsed, pend0 := p0Opt, pend1 := st.1.pend1,
                        otQueried := st.1.otQueried } : COSimState), st.2))
                else F.coSimJointHandler msgLen d keys m0 m1 (true, w) st
              | none => F.coSimJointHandler msgLen d keys m0 m1 (true, w) st) (ans, st') := by
        cases h1 : st.1.pend1 with
        | none => rfl
        | some p1 =>
          by_cases heq1 : w == p1.1
          · rw [F.coSimJoint_fresh_pend_bad false rfl hl hot h1 heq1 hb', ← hp0Eq]
            simp only [heq1, ↓reduceIte]
            refine Eq.symm ((PMF.apply_eq_zero_iff _ _).mpr fun hmem => hb' ?_)
            simp only [PMF.mem_support_pure_iff] at hmem; cases hmem
            exact ⟨hu, Or.inr (Or.inr ⟨p1, rfl,
              by simp [coLookup_cons, (beq_iff_eq.mp heq1).symm]⟩)⟩
          · simp [heq1]
      cases h0 : st.1.pend0 with
      | some p0 =>
        by_cases heq0 : w == p0.1
        · rw [F.coSimJoint_fresh_pend_bad true rfl hl hot h0 heq0 hb']
          simp only [heq0, ↓reduceIte]
          refine Eq.symm ((PMF.apply_eq_zero_iff _ _).mpr fun hmem => hb' ?_)
          simp only [PMF.mem_support_pure_iff] at hmem; cases hmem
          exact ⟨hu, Or.inr (Or.inl ⟨p0, rfl,
            by simp [coLookup_cons, (beq_iff_eq.mp heq0).symm]⟩)⟩
        · simpa only [heq0, Bool.false_eq_true, ↓reduceIte] using hpend1 (some p0) h0
      | none =>
        dsimp only
        exact hpend1 none h0
    · simp [hot]

private theorem coSimJointHandler_agree_matched_ot {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} (w : List Bool) (st : COSimState × Bool)
    (ans : List Bool) (st' : COSimState × Bool) (hb' : ¬coBad st'.1) :
    F.coSimJointHandler msgLen d keys m0 m1 (false, w) st (ans, st') =
      F.coMatchedSimHandler msgLen d keys m0 m1 (false, w) st (ans, st') := by
  unfold coMatchedSimHandler
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hu : st.1.otUsed = false
  · by_cases his : F.isElem (d, w) = true
    · simp only [hu, his, Bool.not_false, and_self, ↓reduceIte]
      cases hl0 : coLookup st.1.roCache (F.smul (d, ofBits keys.secretKey, w)) with
      | none => rfl
      | some e0 =>
        cases hl1 : coLookup st.1.roCache
            (F.smul (d, ofBits keys.secretKey, F.coSubWord d w keys.publicKey)) with
        | none => rfl
        | some e1 =>
          have hbad : coBad (⟨st.1.roCache, true, none, none, true⟩ : COSimState) :=
            ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          have h1 : F.coSimJointHandler msgLen d keys m0 m1 (false, w) st (ans, st') = 0 := by
            refine (PMF.apply_eq_zero_iff _ _).mpr fun hmem => hb' ?_
            unfold coSimJointHandler coSimStep coSimOTStep at hmem
            cases hb : st.2 <;>
              simp only [Bool.false_eq_true, ite_true, ite_false, hu, his, coSimOTBothCached,
                simQueryOT, coIdealOTHandler, hl0, hl1, Option.elim_some, hb,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbComp.eval_pure,
                PMF.pure_map, PMF.pure_bind, PMF.support_pure, Set.mem_singleton_iff] at hmem <;>
              · cases hmem; exact hbad
          have h2 : PMF.pure (coSimEncCt (BitString.listXor msgLen [e0, m0])
              (BitString.listXor msgLen [e1, m1]),
              (⟨st.1.roCache, true, none, none, true⟩, true)) (ans, st') = 0 := by
            refine (PMF.apply_eq_zero_iff _ _).mpr fun hmem => hb' ?_
            simp only [PMF.mem_support_pure_iff] at hmem; cases hmem; exact hbad
          rw [h1, h2]
    · have hisf : F.isElem (d, w) = false := Bool.eq_false_iff.mpr his
      simp [hu, hisf]
  · simp [hu]

private theorem coSimJointHandler_agree_matched {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} (q : Bool × List Bool) (st : COSimState × Bool)
    (ans : List Bool) (st' : COSimState × Bool) (hb' : ¬coBad st'.1) :
    F.coSimJointHandler msgLen d keys m0 m1 q st (ans, st') =
      F.coMatchedSimHandler msgLen d keys m0 m1 q st (ans, st') := by
  rcases q with ⟨b, w⟩
  cases b
  · exact F.coSimJointHandler_agree_matched_ot w st ans st' hb'
  · exact F.coSimJointHandler_agree_matched_ro w st ans st' hb'

private theorem closeTo_coSimJoint_coMatchedSim (msgLen : ℕ) (d : F.Desc)
    {a : ZMod (F.order d)} (ha : a ≠ 0) (m0 m1 : List Bool) (prog : WordOracleComp Bool Bool) :
    CloseTo
      (ProbOracleComp.runWith (F.coSimJointHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog (⟨[], false, none, none, false⟩, false))
      (ProbOracleComp.runWith (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog (⟨[], false, none, none, false⟩, false))
      ((ProbOracleComp.runWith (F.coSimJointHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog (⟨[], false, none, none, false⟩, false)).toOuterMeasure {x | coBad x.2.1}) := by
  refine ProbOracleComp.closeTo_runWith_of_untilBad_inv
    (F.coSimJointHandler msgLen d (F.coKeysOfExp d a) m0 m1)
    (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1)
    (coSimInv msgLen) (fun st => coBad st.1) ?_ ?_ ?_ prog ?_ ?_
  · intro q st hst _ ans st' hmem _
    exact F.coSimJointHandler_inv_preserve ha q st hst ans st' hmem
  · intro q st hb x hx
    exact F.coSimJointHandler_bad_absorb msgLen d (F.coKeysOfExp d a) m0 m1 q st hb hx
  · intro q st _ _ ans st' hb'
    exact F.coSimJointHandler_agree_matched q st ans st' hb'
  · exact ⟨by simp, by simp, by simp, by simp, by simp, rfl⟩
  · simp [coBad]

private noncomputable def coSimTable (msgLen : ℕ) (m0 m1 : List Bool) (s : COSimState) :
    List Bool → Option (List Bool) :=
  let t0 := s.pend0.elim (coLookup s.roCache) fun p =>
    Function.update (coLookup s.roCache) p.1 (some (Cslib.BitString.listXor msgLen [p.2, m0]))
  s.pend1.elim t0 fun p =>
    Function.update t0 p.1 (some (Cslib.BitString.listXor msgLen [p.2, m1]))

private theorem coSimTable_of_mem_roCache {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    (hm0 : ∀ p v, s.pend0 = some p → coLookup s.roCache p.1 = some v →
      v = Cslib.BitString.listXor msgLen [p.2, m0])
    (hm1 : ∀ p v, s.pend1 = some p → coLookup s.roCache p.1 = some v →
      v = Cslib.BitString.listXor msgLen [p.2, m1])
    {w ans : List Bool} (hl : coLookup s.roCache w = some ans) :
    coSimTable msgLen m0 m1 s w = some ans := by
  unfold coSimTable
  cases h0 : s.pend0 <;> cases h1 : s.pend1 <;> simp only [Option.elim_none, Option.elim_some]
  · exact hl
  · rename_i p1
    by_cases hw : w = p1.1
    · subst hw; rw [Function.update_self, ← hm1 p1 ans h1 hl]
    · rw [Function.update_of_ne hw, hl]
  · rename_i p0
    by_cases hw : w = p0.1
    · subst hw; rw [Function.update_self, ← hm0 p0 ans h0 hl]
    · rw [Function.update_of_ne hw, hl]
  · rename_i p0 p1
    by_cases hw1 : w = p1.1
    · subst hw1; rw [Function.update_self, ← hm1 p1 ans h1 hl]
    · rw [Function.update_of_ne hw1]
      by_cases hw0 : w = p0.1
      · subst hw0; rw [Function.update_self, ← hm0 p0 ans h0 hl]
      · rw [Function.update_of_ne hw0, hl]

private theorem coSimTable_cons_pend0 {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {p0 : List Bool × List Bool} (h0 : s.pend0 = some p0)
    (hne : ∀ p1, s.pend1 = some p1 → p0.1 ≠ p1.1) {w : List Bool} (heq : w = p0.1) :
    coSimTable msgLen m0 m1 s w = some (Cslib.BitString.listXor msgLen [p0.2, m0]) := by
  subst heq
  unfold coSimTable
  rw [h0, Option.elim_some]
  cases h1 : s.pend1 with
  | none => simp
  | some p1 => simp [hne p1 h1]

private theorem coSimTable_cons_pend1 {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {p1 : List Bool × List Bool} (h1 : s.pend1 = some p1) {w : List Bool} (heq : w = p1.1) :
    coSimTable msgLen m0 m1 s w = some (Cslib.BitString.listXor msgLen [p1.2, m1]) := by
  subst heq
  unfold coSimTable
  rw [h1, Option.elim_some]
  simp

private theorem coSimTable_cons_none {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {w : List Bool} (hl : coLookup s.roCache w = none)
    (h0 : ∀ p0, s.pend0 = some p0 → w ≠ p0.1) (h1 : ∀ p1, s.pend1 = some p1 → w ≠ p1.1) :
    coSimTable msgLen m0 m1 s w = none := by
  unfold coSimTable
  cases hp0 : s.pend0 <;> cases hp1 : s.pend1 <;> simp only [Option.elim_none, Option.elim_some]
  · exact hl
  · rw [Function.update_of_ne (h1 _ hp1), hl]
  · rw [Function.update_of_ne (h0 _ hp0), hl]
  · rw [Function.update_of_ne (h1 _ hp1), Function.update_of_ne (h0 _ hp0), hl]

private theorem coSimTable_cons_update {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {w ans : List Bool} (u : Bool)
    (h0 : ∀ p0, s.pend0 = some p0 → w ≠ p0.1) (h1 : ∀ p1, s.pend1 = some p1 → w ≠ p1.1) :
    coSimTable msgLen m0 m1 ⟨(w, ans) :: s.roCache, u, s.pend0, s.pend1, s.otQueried⟩ =
      Function.update (coSimTable msgLen m0 m1 s) w (some ans) := by
  unfold coSimTable
  dsimp only
  rw [coLookup_cons]
  cases hp0 : s.pend0 <;> cases hp1 : s.pend1 <;> simp only [Option.elim_none, Option.elim_some]
  · exact Function.update_comm (h1 _ hp1) _ _ _
  · exact Function.update_comm (h0 _ hp0) _ _ _
  · rw [Function.update_comm (h0 _ hp0), Function.update_comm (h1 _ hp1)]

private theorem coSimTable_clear_pend0 {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {p0 : List Bool × List Bool} (h0 : s.pend0 = some p0)
    (_hne : ∀ p1, s.pend1 = some p1 → p0.1 ≠ p1.1) (u q' : Bool) :
    coSimTable msgLen m0 m1
        ⟨(p0.1, Cslib.BitString.listXor msgLen [p0.2, m0]) :: s.roCache, u, none, s.pend1, q'⟩ =
      coSimTable msgLen m0 m1 s := by
  unfold coSimTable
  dsimp only [Option.elim_none]
  rw [h0, Option.elim_some, coLookup_cons]

private theorem coSimTable_clear_pend1 {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {p1 : List Bool × List Bool} (h1 : s.pend1 = some p1)
    (hne : ∀ p0, s.pend0 = some p0 → p0.1 ≠ p1.1) (u q' : Bool) :
    coSimTable msgLen m0 m1
        ⟨(p1.1, Cslib.BitString.listXor msgLen [p1.2, m1]) :: s.roCache, u, s.pend0, none, q'⟩ =
      coSimTable msgLen m0 m1 s := by
  unfold coSimTable
  dsimp only [Option.elim_none]
  rw [h1, Option.elim_some, coLookup_cons]
  cases hp0 : s.pend0 with
  | none => rfl
  | some p0 => simp [Function.update_comm (hne p0 hp0)]

private theorem coSimTable_eq_of_eq_roCache {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {p0 : List Bool × List Bool} (h0 : s.pend0 = some p0)
    (_hne : ∀ p1, s.pend1 = some p1 → p0.1 ≠ p1.1) (u q' : Bool) :
    coSimTable msgLen m0 m1
        ⟨(p0.1, Cslib.BitString.listXor msgLen [p0.2, m0]) :: s.roCache,
          u, s.pend0, s.pend1, q'⟩ =
      coSimTable msgLen m0 m1 s := by
  unfold coSimTable
  dsimp only
  rw [h0, Option.elim_some, coLookup_cons, Function.update_idem]
  cases hp1 : s.pend1 with
  | none => rfl
  | some p1 => simp

private theorem coSimTable_eq_of_eq_roCache1 {msgLen : ℕ} {m0 m1 : List Bool} {s : COSimState}
    {p1 : List Bool × List Bool} (h1 : s.pend1 = some p1)
    (hne : ∀ p0, s.pend0 = some p0 → p0.1 ≠ p1.1) (u q' : Bool) :
    coSimTable msgLen m0 m1
        ⟨(p1.1, Cslib.BitString.listXor msgLen [p1.2, m1]) :: s.roCache,
          u, s.pend0, s.pend1, q'⟩ =
      coSimTable msgLen m0 m1 s := by
  unfold coSimTable
  dsimp only
  rw [h1, Option.elim_some, coLookup_cons]
  cases hp0 : s.pend0 with
  | none => simp [Function.update_idem]
  | some p0 => simp [Function.update_comm (hne p0 hp0), Function.update_idem]

private theorem coMatchedInv_cons_roFresh {msgLen : ℕ} {m0 m1 w ans : List Bool}
    {s : COSimState} {b : Bool} (hst : coMatchedInv msgLen m0 m1 (s, b))
    (hans : ans.length = msgLen)
    (hne0 : ∀ p0, s.pend0 = some p0 → w ≠ p0.1)
    (hne1 : ∀ p1, s.pend1 = some p1 → w ≠ p1.1) :
    coMatchedInv msgLen m0 m1
      (⟨(w, ans) :: s.roCache, s.otUsed, s.pend0, s.pend1, s.otQueried⟩, b) := by
  rcases hst with ⟨⟨hrc, hp0, hp1, hne, hot, hoq⟩, hm0, hm1⟩
  refine ⟨⟨fun e he => ?_, hp0, hp1, hne, hot, hoq⟩, ?_, ?_⟩
  · rcases List.mem_cons.mp he with rfl | he'
    · exact hans
    · exact hrc e he'
  · intro p v hp hv
    rw [coLookup_cons, Function.update_of_ne (hne0 p hp).symm] at hv
    exact hm0 p v hp hv
  · intro p v hp hv
    rw [coLookup_cons, Function.update_of_ne (hne1 p hp).symm] at hv
    exact hm1 p v hp hv

private theorem coSimJointHandler_roFresh_mem {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 w : List Bool} {s : COSimState} {b : Bool}
    (hl : coLookup s.roCache w = none)
    (hnot : (s.otUsed && !s.otQueried) = false ∨
      ((∀ p0, s.pend0 = some p0 → w ≠ p0.1) ∧ (∀ p1, s.pend1 = some p1 → w ≠ p1.1)))
    {ans : List Bool} {st' : COSimState × Bool}
    (hmem : (ans, st') ∈ (F.coSimJointHandler msgLen d keys m0 m1 (true, w) (s, b)).support) :
    st' = (⟨(w, ans) :: s.roCache, s.otUsed, s.pend0, s.pend1, s.otQueried⟩, b) ∧
      ans.length = msgLen := by
  unfold coSimJointHandler coSimStep coSimROStep at hmem
  simp only [↓reduceIte, hl, Option.elim_none, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨⟨r, s'⟩, b'⟩, hr, he⟩; cases he
  have hfresh : ((r, s'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROFresh msgLen w s) b).support := by
    rcases hnot with hfalse | ⟨hne0, hne1⟩
    · simpa [hfalse] using hr
    · by_cases hcond : s.otUsed && !s.otQueried
      · simp only [hcond, ↓reduceIte] at hr
        cases h0 : s.pend0 <;> cases h1 : s.pend1 <;>
          simp only [h0, h1, Option.elim_none, Option.elim_some] at hr
        · exact hr
        · simpa [beq_false_of_ne (hne1 _ h1)] using hr
        · simpa [beq_false_of_ne (hne0 _ h0)] using hr
        · simpa [beq_false_of_ne (hne0 _ h0), beq_false_of_ne (hne1 _ h1)] using hr
      · simpa [hcond] using hr
  simp only [coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
    PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hfresh
  rcases hfresh with ⟨y, hy, hy'⟩; cases hy'
  exact ⟨rfl, BitString.length_of_mem_support_uniformList hy⟩

private theorem coMatchedSimHandler_inv_preserve_ro_queried {msgLen : ℕ} {d : F.Desc}
    {keys : COKeyPair} {m0 m1 w : List Bool} {st : COSimState × Bool}
    (hst : coMatchedInv msgLen m0 m1 st) (hl : coLookup st.1.roCache w = none)
    (hcond : (st.1.otUsed && st.1.otQueried) = true)
    {ans : List Bool} {st' : COSimState × Bool}
    (hmem : (ans, st') ∈ (F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st).support) :
    coMatchedInv msgLen m0 m1 st' := by
  rcases hst with ⟨⟨hrc, hp0, hp1, hne, hot, hoq⟩, hm0, hm1⟩
  have hu : st.1.otUsed = true := ((Bool.and_eq_true _ _).mp hcond).1
  have hoq1 : st.1.otQueried = true := ((Bool.and_eq_true _ _).mp hcond).2
  have hnot : (st.1.otUsed && !st.1.otQueried) = false := by simp [hu, hoq1]
  unfold coMatchedSimHandler at hmem
  simp only [↓reduceIte, hl, hcond] at hmem
  by_cases hhit0 : ∃ p0, st.1.pend0 = some p0 ∧ (w == p0.1) = true
  · rcases hhit0 with ⟨p0, h0, heq0⟩
    simp only [h0, heq0, ↓reduceIte, PMF.mem_support_pure_iff] at hmem; cases hmem
    refine ⟨⟨fun e he => ?_, fun p hp => hp0 p (h0.symm ▸ hp), fun p hp => hp1 p hp,
      fun q0 q1 h0' h1' => hne q0 q1 (h0.symm ▸ h0') h1', fun h => absurd h (by simp [hu]), hoq⟩,
      ?_, ?_⟩
    · rcases List.mem_cons.mp he with rfl | he'
      · exact BitString.length_listXor _ _
      · exact hrc e he'
    · intro p v hp hv; cases hp
      rw [coLookup_cons, ← beq_iff_eq.mp heq0, Function.update_self] at hv; cases hv; rfl
    · intro p v hp hv
      have hne' : p.1 ≠ w := (beq_iff_eq.mp heq0) ▸ (hne p0 p h0 hp).symm
      rw [coLookup_cons, Function.update_of_ne hne'] at hv
      exact hm1 p v hp hv
  · have hne0 : ∀ p0, st.1.pend0 = some p0 → w ≠ p0.1 := fun p0 h0 hw =>
      hhit0 ⟨p0, h0, beq_iff_eq.mpr hw⟩
    have hmem1 : (ans, st') ∈ (match st.1.pend1 with
        | some p1 => if w == p1.1 then PMF.pure (BitString.listXor msgLen [p1.2, m1],
            ((⟨(w, BitString.listXor msgLen [p1.2, m1]) :: st.1.roCache,
              st.1.otUsed, st.1.pend0, st.1.pend1, st.1.otQueried⟩ : COSimState), st.2))
          else F.coSimJointHandler msgLen d keys m0 m1 (true, w) st
        | none => F.coSimJointHandler msgLen d keys m0 m1 (true, w) st).support := by
      cases h0 : st.1.pend0 <;> simp only [h0] at hmem
      · exact hmem
      · have hbf : (w == _) = false := beq_false_of_ne (hne0 _ h0)
        simpa [hbf] using hmem
    by_cases hhit1 : ∃ p1, st.1.pend1 = some p1 ∧ (w == p1.1) = true
    · rcases hhit1 with ⟨p1, h1, heq1⟩
      simp only [h1, heq1, ↓reduceIte, PMF.mem_support_pure_iff] at hmem1; cases hmem1
      refine ⟨⟨fun e he => ?_, fun p hp => hp0 p hp, fun p hp => hp1 p (h1.symm ▸ hp),
        fun q0 q1 h0' h1' => hne q0 q1 h0' (h1.symm ▸ h1'), fun h => absurd h (by simp [hu]), hoq⟩,
        ?_, ?_⟩
      · rcases List.mem_cons.mp he with rfl | he'
        · exact BitString.length_listXor _ _
        · exact hrc e he'
      · intro p v hp hv
        have hne' : p.1 ≠ w := (beq_iff_eq.mp heq1) ▸ (hne p p1 hp h1)
        rw [coLookup_cons, Function.update_of_ne hne'] at hv
        exact hm0 p v hp hv
      · intro p v hp hv; cases hp
        rw [coLookup_cons, ← beq_iff_eq.mp heq1, Function.update_self] at hv; cases hv; rfl
    · have hne1 : ∀ p1, st.1.pend1 = some p1 → w ≠ p1.1 := fun p1 h1 hw =>
        hhit1 ⟨p1, h1, beq_iff_eq.mpr hw⟩
      have hmem2 : (ans, st') ∈
          (F.coSimJointHandler msgLen d keys m0 m1 (true, w) st).support := by
        cases h1 : st.1.pend1 <;> simp only [h1] at hmem1
        · exact hmem1
        · simpa [beq_false_of_ne (hne1 _ h1)] using hmem1
      rcases st with ⟨s, b⟩
      rcases F.coSimJointHandler_roFresh_mem hl (Or.inl hnot) hmem2 with ⟨rfl, hans⟩
      exact coMatchedInv_cons_roFresh ⟨⟨hrc, hp0, hp1, hne, hot, hoq⟩, hm0, hm1⟩ hans hne0 hne1

private theorem coMatchedSimHandler_inv_ro_pend1 {msgLen : ℕ} {d : F.Desc}
    {keys : COKeyPair} {m0 m1 : List Bool} {s : COSimState} {b : Bool} {p1 : List Bool × List Bool}
    (hst : coMatchedInv msgLen m0 m1 (s, b)) (hl : coLookup s.roCache p1.1 = none)
    (hcond : (s.otUsed && s.otQueried) = false) (h1 : s.pend1 = some p1)
    (hne0 : ∀ p0, s.pend0 = some p0 → p1.1 ≠ p0.1)
    {ans : List Bool} {st' : COSimState × Bool}
    (hmem' : (ans, st') ∈
      (F.coSimJointHandler msgLen d keys m0 m1 (true, p1.1) (s, b)).support) :
    coMatchedInv msgLen m0 m1 st' := by
  rcases hst with ⟨⟨hrc, hp0, hp1, hne, hot, hoq⟩, hm0, hm1⟩
  have hsinv : coSimInv msgLen st' := by
    unfold coSimJointHandler coSimStep at hmem'
    simp only [↓reduceIte, PMF.mem_support_map_iff] at hmem'
    rcases hmem' with ⟨⟨⟨_, _⟩, _⟩, hr, he⟩; cases he
    exact coSimROStep_inv ⟨hrc, hp0, hp1, hne, hot, hoq⟩ hr
  have hu : s.otUsed = true := by
    by_contra hnu
    obtain ⟨_, hn1, _⟩ := hot (Bool.eq_false_iff.mpr hnu)
    rw [hn1] at h1; cases h1
  have hoq0 : s.otQueried = false := by simpa [hu] using hcond
  have hb : b = false := hoq.symm.trans hoq0
  subst hb
  unfold coSimJointHandler coSimStep coSimROStep at hmem'
  simp only [ite_true, hl, Option.elim_none, hu, hoq0, Bool.not_false,
    Bool.and_self, h1, Option.elim_some, beq_self_eq_true] at hmem'
  have hev : st'.1 =
      ⟨(p1.1, BitString.listXor msgLen [p1.2, List.take msgLen m1]) :: s.roCache,
        s.otUsed, s.pend0, none, true⟩ := by
    cases h0 : s.pend0 with
    | none =>
      simp only [h0, Option.elim_none, coSimROQueryPend, simQueryOT, coIdealOTHandler,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, Bool.false_eq_true, ite_true, ite_false,
        ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq, PMF.support_pure,
        Set.mem_singleton_iff] at hmem'
      cases hmem'; simp
    | some p0 =>
      simp only [h0, Option.elim_some, beq_false_of_ne (hne0 _ h0), Bool.false_eq_true,
        ↓reduceIte, coSimROQueryPend, simQueryOT, coIdealOTHandler,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map,
        PMF.pure_bind, Prod.map, id_eq, PMF.support_pure, Set.mem_singleton_iff] at hmem'
      cases hmem'; simp
  refine ⟨hsinv, fun p v hp hv => ?_, by simp [hev]⟩
  rw [hev] at hv hp; dsimp only at hv hp
  rw [coLookup_cons, Function.update_of_ne (hne p p1 hp h1)] at hv
  exact hm0 p v hp hv

private theorem coMatchedSimHandler_inv_preserve_ro_unqueried {msgLen : ℕ} {d : F.Desc}
    {keys : COKeyPair} {m0 m1 w : List Bool} {st : COSimState × Bool}
    (hst : coMatchedInv msgLen m0 m1 st) (hl : coLookup st.1.roCache w = none)
    (hcond : (st.1.otUsed && st.1.otQueried) = false)
    {ans : List Bool} {st' : COSimState × Bool}
    (hmem : (ans, st') ∈ (F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st).support) :
    coMatchedInv msgLen m0 m1 st' := by
  have hmem' : (ans, st') ∈ (F.coSimJointHandler msgLen d keys m0 m1 (true, w) st).support := by
    unfold coMatchedSimHandler at hmem; simpa [hl, hcond] using hmem
  rcases st with ⟨s, b⟩
  rcases hst with ⟨⟨hrc, hp0, hp1, hne, hot, hoq⟩, hm0, hm1⟩
  have hsinv : coSimInv msgLen st' := by
    unfold coSimJointHandler coSimStep at hmem'
    simp only [↓reduceIte, PMF.mem_support_map_iff] at hmem'
    rcases hmem' with ⟨⟨⟨_, _⟩, _⟩, hr, he⟩; cases he
    exact coSimROStep_inv ⟨hrc, hp0, hp1, hne, hot, hoq⟩ hr
  by_cases hhit0 : ∃ p0, s.pend0 = some p0 ∧ w = p0.1
  · rcases hhit0 with ⟨p0, h0, rfl⟩
    have hu : s.otUsed = true := by
      by_contra hnu; obtain ⟨hn0, _⟩ := hot (Bool.eq_false_iff.mpr hnu); rw [hn0] at h0; cases h0
    have hoq0 : s.otQueried = false := by simpa [hu] using hcond
    unfold coSimJointHandler coSimStep coSimROStep at hmem'
    cases b <;>
      simp only [ite_true, ite_false, hl, Option.elim_none, hu, hoq0, Bool.not_false,
        Bool.and_self, h0, Option.elim_some, beq_self_eq_true, coSimROQueryPend, simQueryOT,
        coIdealOTHandler, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, Bool.false_eq_true,
        ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq,
        PMF.support_pure, Set.mem_singleton_iff] at hmem' <;>
      · cases hmem'
        refine ⟨hsinv, by simp, fun p v hp hv => ?_⟩
        rw [coLookup_cons, Function.update_of_ne (hne p0 p h0 hp).symm] at hv
        exact hm1 p v hp hv
  · have hne0 : ∀ p0, s.pend0 = some p0 → w ≠ p0.1 := fun p0 h0 hw => hhit0 ⟨p0, h0, hw⟩
    by_cases hhit1 : ∃ p1, s.pend1 = some p1 ∧ w = p1.1
    · rcases hhit1 with ⟨p1, h1, rfl⟩
      exact F.coMatchedSimHandler_inv_ro_pend1 ⟨⟨hrc, hp0, hp1, hne, hot, hoq⟩, hm0, hm1⟩
        hl hcond h1 hne0 hmem'
    · have hne1 : ∀ p1, s.pend1 = some p1 → w ≠ p1.1 := fun p1 h1 hw => hhit1 ⟨p1, h1, hw⟩
      rcases F.coSimJointHandler_roFresh_mem hl (Or.inr ⟨hne0, hne1⟩) hmem' with ⟨rfl, hans⟩
      exact coMatchedInv_cons_roFresh ⟨⟨hrc, hp0, hp1, hne, hot, hoq⟩, hm0, hm1⟩ hans hne0 hne1

private theorem coMatchedSimHandler_inv_preserve_ro {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} {w : List Bool} {st : COSimState × Bool}
    (hst : coMatchedInv msgLen m0 m1 st) {ans : List Bool} {st' : COSimState × Bool}
    (hmem : (ans, st') ∈ (F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st).support) :
    coMatchedInv msgLen m0 m1 st' := by
  cases hl : coLookup st.1.roCache w with
  | some v =>
    unfold coMatchedSimHandler at hmem
    simp only [↓reduceIte, hl, PMF.mem_support_pure_iff] at hmem
    cases hmem; exact hst
  | none =>
    by_cases hcond : st.1.otUsed && st.1.otQueried
    · exact F.coMatchedSimHandler_inv_preserve_ro_queried hst hl hcond hmem
    · exact F.coMatchedSimHandler_inv_preserve_ro_unqueried hst hl
        (Bool.eq_false_iff.mpr hcond) hmem

private theorem coMatchedSimHandler_inv_preserve_ot_active {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w : List Bool} {s : COSimState} {b : Bool}
    (hst : coMatchedInv msgLen m0 m1 (s, b)) (hu : s.otUsed = false) (his : F.isElem (d, w) = true)
    {ans : List Bool} {st' : COSimState × Bool}
    (hmem : (ans, st') ∈
      (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) (s, b)).support) :
    coMatchedInv msgLen m0 m1 st' := by
  rcases hst with ⟨hinv, _, _⟩
  have hcond : (!s.otUsed ∧ F.isElem (d, w)) := ⟨by simp [hu], his⟩
  unfold coMatchedSimHandler at hmem
  simp only [Bool.false_eq_true, ↓reduceIte, hcond, and_self] at hmem
  cases hl0 : coLookup s.roCache (F.smul (d, ofBits (F.coKeysOfExp d a).secretKey, w)) <;>
    cases hl1 : coLookup s.roCache (F.smul (d, ofBits (F.coKeysOfExp d a).secretKey,
      F.coSubWord d w (F.coKeysOfExp d a).publicKey)) <;>
    simp only [hl0, hl1] at hmem
  · have hinv' := F.coSimJointHandler_inv_preserve ha (false, w) (s, b) hinv ans st' hmem
    unfold coSimJointHandler coSimStep coSimOTStep at hmem
    simp only [Bool.false_eq_true, ↓reduceIte, hu, his, hl0, hl1, Option.elim_none,
      coSimOTFresh, liftSampleBits, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      BitString.eval_sampleList, ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def,
      PMF.mem_support_map_iff, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
    rcases hmem with ⟨⟨⟨_, _⟩, _⟩, ⟨_, _, _, _, hr'⟩, he⟩; cases hr'; cases he
    exact ⟨hinv', fun p v hp hv => by cases hp; simp_all, fun p v hp hv => by cases hp; simp_all⟩
  · have hinv' := F.coSimJointHandler_inv_preserve ha (false, w) (s, b) hinv ans st' hmem
    have hpend : st'.1.pend1 = none ∧
        ∀ p, st'.1.pend0 = some p → coLookup st'.1.roCache p.1 = none := by
      unfold coSimJointHandler coSimStep coSimOTStep at hmem
      cases b <;>
        simp only [Bool.false_eq_true, ite_true, ite_false, hu, his, hl0, hl1, Option.elim_none,
          Option.elim_some, coSimOTPend, simQueryOT, coIdealOTHandler, liftSampleBits,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
          ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.bind_map, Function.comp_def,
          PMF.mem_support_map_iff, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem <;>
        · rcases hmem with ⟨⟨⟨_, _⟩, _⟩, ⟨_, _, hr'⟩, he⟩; cases hr'; cases he
          exact ⟨rfl, fun p hp => by cases hp; simp_all⟩
    exact ⟨hinv', fun p v hp hv => by simpa [hv] using hpend.2 p hp,
      fun p _ hp => by simp [hpend.1] at hp⟩
  · have hinv' := F.coSimJointHandler_inv_preserve ha (false, w) (s, b) hinv ans st' hmem
    have hpend : st'.1.pend0 = none ∧
        ∀ p, st'.1.pend1 = some p → coLookup st'.1.roCache p.1 = none := by
      unfold coSimJointHandler coSimStep coSimOTStep at hmem
      cases b <;>
        simp only [Bool.false_eq_true, ite_true, ite_false, hu, his, hl0, hl1, Option.elim_none,
          Option.elim_some, coSimOTPend, simQueryOT, coIdealOTHandler, liftSampleBits,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
          ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.bind_map, Function.comp_def,
          PMF.mem_support_map_iff, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem <;>
        · rcases hmem with ⟨⟨⟨_, _⟩, _⟩, ⟨_, _, hr'⟩, he⟩; cases hr'; cases he
          exact ⟨rfl, fun p hp => by cases hp; simp_all⟩
    exact ⟨hinv', fun p _ hp => by simp [hpend.1] at hp,
      fun p v hp hv => by simpa [hv] using hpend.2 p hp⟩
  · simp only [PMF.mem_support_pure_iff] at hmem; cases hmem
    exact ⟨⟨hinv.1, by simp, by simp, by simp, fun h => absurd h (by simp), rfl⟩,
      by simp, by simp⟩

private theorem coMatchedSimHandler_inv_preserve_ot {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w : List Bool} {st : COSimState × Bool}
    (hst : coMatchedInv msgLen m0 m1 st) {ans : List Bool} {st' : COSimState × Bool}
    (hmem : (ans, st') ∈
      (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st).support) :
    coMatchedInv msgLen m0 m1 st' := by
  by_cases hu : st.1.otUsed
  · have hcond : ¬(!st.1.otUsed ∧ F.isElem (d, w)) := by simp [hu]
    unfold coMatchedSimHandler at hmem
    simp only [Bool.false_eq_true, Bool.not_true, false_and, ite_false, coSimJointHandler,
      coSimStep, coSimOTStep, hu, ite_true, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.mem_support_pure_iff] at hmem
    cases hmem; exact hst
  · have huf : st.1.otUsed = false := Bool.eq_false_iff.mpr hu
    by_cases his : F.isElem (d, w) = true
    · rcases st with ⟨s, b⟩
      exact F.coMatchedSimHandler_inv_preserve_ot_active ha hst huf his hmem
    · have hisf : F.isElem (d, w) = false := Bool.eq_false_iff.mpr his
      unfold coMatchedSimHandler at hmem
      simp only [Bool.false_eq_true, huf, hisf, Bool.not_false, and_false, ite_false,
        coSimJointHandler, coSimStep, coSimOTStep, ProbOracleComp.runWith_pure, PMF.pure_map,
        PMF.mem_support_pure_iff] at hmem
      cases hmem
      let hs' : COSimState := ⟨st.1.roCache, true, none, none, st.1.otQueried⟩
      exact ⟨F.coSimJointHandler_inv_preserve (m0 := m0) (m1 := m1) ha (false, w) st hst.1 []
        (hs', st.2) (by
          unfold coSimJointHandler coSimStep coSimOTStep
          simp [hs', huf, hisf, PMF.pure_map]), by simp, by simp⟩

private noncomputable def coCollapse (msgLen : ℕ) (m0 m1 : List Bool) (st : COSimState × Bool) :
    COFnState :=
  (coSimTable msgLen m0 m1 st.1, st.1.otUsed)

private theorem coSimJointHandler_roFresh_collapse {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 w : List Bool} {st : COSimState × Bool}
    (hl : coLookup st.1.roCache w = none)
    (hne0 : ∀ p0, st.1.pend0 = some p0 → w ≠ p0.1)
    (hne1 : ∀ p1, st.1.pend1 = some p1 → w ≠ p1.1) :
    (F.coSimJointHandler msgLen d keys m0 m1 (true, w) st).map
        (fun (r, s') => (r, coCollapse msgLen m0 m1 s')) =
      (coFnLazyStep msgLen w (coSimTable msgLen m0 m1 st.1)).map
        fun p => (p.1, (p.2, st.1.otUsed)) := by
  rw [coFnLazyStep, coSimTable_cons_none hl hne0 hne1]
  unfold coSimJointHandler coSimStep coSimROStep coCollapse
  simp only [↓reduceIte, hl, Option.elim_none]
  by_cases hcond : st.1.otUsed && !st.1.otQueried
  · simp only [hcond, ↓reduceIte]
    cases h0 : st.1.pend0 <;> cases h1 : st.1.pend1 <;>
      simp only [Option.elim_none, Option.elim_some]
    · simp only [coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
        PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def]
      refine congrArg ((BitString.uniformList msgLen).bind ·) (funext fun ans => ?_)
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext (coSimTable_cons_update _ hne0 hne1) rfl))
    · simp only [beq_false_of_ne (hne1 _ h1), Bool.false_eq_true, ↓reduceIte, coSimROFresh,
        liftSampleBits, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        BitString.eval_sampleList, ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_bind,
        PMF.pure_map, PMF.map_comp, Function.comp_def]
      refine congrArg ((BitString.uniformList msgLen).bind ·) (funext fun ans => ?_)
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext (coSimTable_cons_update _ hne0 hne1) rfl))
    · simp only [beq_false_of_ne (hne0 _ h0), Bool.false_eq_true, ↓reduceIte, coSimROFresh,
        liftSampleBits, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        BitString.eval_sampleList, ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_bind,
        PMF.pure_map, PMF.map_comp, Function.comp_def]
      refine congrArg ((BitString.uniformList msgLen).bind ·) (funext fun ans => ?_)
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext (coSimTable_cons_update _ hne0 hne1) rfl))
    · simp only [beq_false_of_ne (hne0 _ h0), beq_false_of_ne (hne1 _ h1), Bool.false_eq_true,
        ↓reduceIte, coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
        PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def]
      refine congrArg ((BitString.uniformList msgLen).bind ·) (funext fun ans => ?_)
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext (coSimTable_cons_update _ hne0 hne1) rfl))
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, coSimROFresh, liftSampleBits,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
      ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.map_comp,
      Function.comp_def]
    refine congrArg ((BitString.uniformList msgLen).bind ·) (funext fun ans => ?_)
    exact congrArg PMF.pure (Prod.ext rfl (Prod.ext (coSimTable_cons_update _ hne0 hne1) rfl))

private theorem coMatchedSimHandler_step_ro_queried {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 w : List Bool} {st : COSimState × Bool} (hst : coMatchedInv msgLen m0 m1 st)
    (hl : coLookup st.1.roCache w = none) (hcond : (st.1.otUsed && st.1.otQueried) = true) :
    (F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st).map
        (fun (r, s') => (r, coCollapse msgLen m0 m1 s')) =
      (coFnLazyStep msgLen w (coSimTable msgLen m0 m1 st.1)).map
        fun p => (p.1, (p.2, st.1.otUsed)) := by
  rcases hst with ⟨⟨_, _, _, hne, _, _⟩, _, _⟩
  unfold coMatchedSimHandler; simp only [↓reduceIte, hl, hcond]
  by_cases hhit0 : ∃ p0, st.1.pend0 = some p0 ∧ w = p0.1
  · rcases hhit0 with ⟨p0, h0, rfl⟩
    have ht : coSimTable msgLen m0 m1
        ⟨(p0.1, BitString.listXor msgLen [p0.2, m0]) :: st.1.roCache,
          st.1.otUsed, some p0, st.1.pend1, st.1.otQueried⟩ =
        coSimTable msgLen m0 m1 st.1 := by
      simpa [h0] using coSimTable_eq_of_eq_roCache h0 (fun p1 h1 => hne p0 p1 h0 h1)
        st.1.otUsed st.1.otQueried
    simp only [h0, beq_self_eq_true, ↓reduceIte, PMF.pure_map, coFnLazyStep, coCollapse,
      coSimTable_cons_pend0 h0 (fun p1 h1 => hne p0 p1 h0 h1) rfl]
    exact congrArg PMF.pure (Prod.ext rfl (Prod.ext ht rfl))
  · have hne0 : ∀ p0, st.1.pend0 = some p0 → w ≠ p0.1 := fun p0 h0 hw => hhit0 ⟨p0, h0, hw⟩
    let p1b := match st.1.pend1 with
      | some p1 => if w == p1.1 then PMF.pure (BitString.listXor msgLen [p1.2, m1],
          ((⟨(w, BitString.listXor msgLen [p1.2, m1]) :: st.1.roCache,
            st.1.otUsed, st.1.pend0, st.1.pend1, st.1.otQueried⟩ : COSimState), st.2))
        else F.coSimJointHandler msgLen d keys m0 m1 (true, w) st
      | none => F.coSimJointHandler msgLen d keys m0 m1 (true, w) st
    have hrw0 : (match st.1.pend0 with
        | some p0 => if w == p0.1 then PMF.pure (BitString.listXor msgLen [p0.2, m0],
            ((⟨(w, BitString.listXor msgLen [p0.2, m0]) :: st.1.roCache,
              st.1.otUsed, st.1.pend0, st.1.pend1, st.1.otQueried⟩ : COSimState), st.2))
          else p1b
        | none => p1b) = p1b := by
      cases h0 : st.1.pend0 with
      | none => rfl
      | some p0 => simp [beq_false_of_ne (hne0 p0 h0)]
    rw [hrw0]
    by_cases hhit1 : ∃ p1, st.1.pend1 = some p1 ∧ w = p1.1
    · rcases hhit1 with ⟨p1, h1, rfl⟩
      have ht : coSimTable msgLen m0 m1
          ⟨(p1.1, BitString.listXor msgLen [p1.2, m1]) :: st.1.roCache,
            st.1.otUsed, st.1.pend0, some p1, st.1.otQueried⟩ =
          coSimTable msgLen m0 m1 st.1 := by
        simpa [h1] using coSimTable_eq_of_eq_roCache1 h1 (fun q0 h => hne q0 p1 h h1)
          st.1.otUsed st.1.otQueried
      simp only [p1b, h1, beq_self_eq_true, ↓reduceIte, PMF.pure_map, coFnLazyStep, coCollapse,
        coSimTable_cons_pend1 h1 rfl]
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext ht rfl))
    · have hne1 : ∀ p1, st.1.pend1 = some p1 → w ≠ p1.1 := fun p1 h1 hw => hhit1 ⟨p1, h1, hw⟩
      have hrw1 : p1b = F.coSimJointHandler msgLen d keys m0 m1 (true, w) st := by
        cases h1 : st.1.pend1 with
        | none => dsimp only [p1b]; rw [h1]
        | some p1 => simp [p1b, h1, beq_false_of_ne (hne1 p1 h1)]
      rw [hrw1]
      exact F.coSimJointHandler_roFresh_collapse hl hne0 hne1

private theorem coMatchedSimHandler_step_ro_unqueried {msgLen : ℕ} {d : F.Desc}
    {keys : COKeyPair} {m0 m1 : List Bool} (hm0Len : m0.length = msgLen)
    (hm1Len : m1.length = msgLen) (w : List Bool) (st : COSimState × Bool)
    (hst : coMatchedInv msgLen m0 m1 st) (hl : coLookup st.1.roCache w = none)
    (hcond : (st.1.otUsed && st.1.otQueried) = false) :
    (F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st).map
        (fun (r, s') => (r, coCollapse msgLen m0 m1 s')) =
      (coFnLazyStep msgLen w (coSimTable msgLen m0 m1 st.1)).map
        fun p => (p.1, (p.2, st.1.otUsed)) := by
  rcases hst with ⟨⟨_, _, _, hne, hot, hoq⟩, _, _⟩
  have hrw : F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st =
      F.coSimJointHandler msgLen d keys m0 m1 (true, w) st := by
    unfold coMatchedSimHandler; simp [hl, hcond]
  rw [hrw]
  by_cases hhit0 : ∃ p0, st.1.pend0 = some p0 ∧ w = p0.1
  · rcases hhit0 with ⟨p0, h0, rfl⟩
    have hu : st.1.otUsed = true := by
      by_contra hnu; obtain ⟨hn0, _⟩ := hot (Bool.eq_false_iff.mpr hnu); rw [hn0] at h0; cases h0
    have hoq0 : st.1.otQueried = false := by simpa [hu] using hcond
    have hbeq0 : (([] : List Bool) == [true]) = false := rfl
    rw [coFnLazyStep, coSimTable_cons_pend0 h0 (fun p1 h1 => hne p0 p1 h0 h1) rfl]
    unfold coSimJointHandler coSimStep coSimROStep coCollapse
    simp only [↓reduceIte, hl, Option.elim_none, hu, hoq0, Bool.not_false, Bool.and_self, h0,
      Option.elim_some, beq_self_eq_true, coSimROQueryPend, simQueryOT, coIdealOTHandler,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, hoq.symm.trans hoq0, Bool.false_eq_true, ProbComp.eval_pure,
      PMF.pure_bind, PMF.pure_map, Prod.map, id_eq, hbeq0, List.take_of_length_le hm0Len.le]
    exact congrArg PMF.pure (Prod.ext rfl (Prod.ext
      (coSimTable_clear_pend0 h0 (fun p1 h1 => hne p0 p1 h0 h1) true true) rfl))
  · have hne0 : ∀ p0, st.1.pend0 = some p0 → w ≠ p0.1 := fun p0 h0 hw => hhit0 ⟨p0, h0, hw⟩
    by_cases hhit1 : ∃ p1, st.1.pend1 = some p1 ∧ w = p1.1
    · rcases hhit1 with ⟨p1, h1, rfl⟩
      have hu : st.1.otUsed = true := by
        by_contra hnu; obtain ⟨_, hn1, _⟩ := hot (Bool.eq_false_iff.mpr hnu); simp [hn1] at h1
      have hoq0 : st.1.otQueried = false := by simpa [hu] using hcond
      have hbeq1 : ([true] == [true]) = true := rfl
      rw [coFnLazyStep, coSimTable_cons_pend1 h1 rfl]
      unfold coSimJointHandler coSimStep coSimROStep coCollapse
      simp only [↓reduceIte, hl, Option.elim_none, hu, hoq0, Bool.not_false, Bool.and_self,
        h1, Option.elim_some, beq_self_eq_true]
      cases h0 : st.1.pend0 with
      | none =>
        simp only [Option.elim_none, coSimROQueryPend, simQueryOT, coIdealOTHandler,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, hoq.symm.trans hoq0, Bool.false_eq_true, ite_false,
          ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map, id_eq, hbeq1, ite_true,
          List.take_of_length_le hm1Len.le]
        have ht : coSimTable msgLen m0 m1
            ⟨(p1.1, BitString.listXor msgLen [p1.2, m1]) :: st.1.roCache,
              st.1.otUsed, none, none, true⟩ = coSimTable msgLen m0 m1 st.1 := by
          simpa [h0] using coSimTable_clear_pend1 h1 (fun q0 h => hne q0 p1 h h1) st.1.otUsed true
        exact congrArg PMF.pure (Prod.ext rfl (Prod.ext ht hu))
      | some p0 =>
        simp only [Option.elim_some, beq_false_of_ne (hne0 _ h0), Bool.false_eq_true, ↓reduceIte,
          coSimROQueryPend, simQueryOT, coIdealOTHandler, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          hoq.symm.trans hoq0, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map,
          Prod.map, id_eq, hbeq1, List.take_of_length_le hm1Len.le]
        have ht : coSimTable msgLen m0 m1
            ⟨(p1.1, BitString.listXor msgLen [p1.2, m1]) :: st.1.roCache,
              st.1.otUsed, some p0, none, true⟩ = coSimTable msgLen m0 m1 st.1 := by
          simpa [h0] using coSimTable_clear_pend1 h1 (fun q0 h => hne q0 p1 h h1) st.1.otUsed true
        exact congrArg PMF.pure (Prod.ext rfl (Prod.ext ht hu))
    · have hne1 : ∀ p1, st.1.pend1 = some p1 → w ≠ p1.1 := fun p1 h1 hw => hhit1 ⟨p1, h1, hw⟩
      exact F.coSimJointHandler_roFresh_collapse hl hne0 hne1

private theorem coMatchedSimHandler_step_ro {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} (hm0Len : m0.length = msgLen) (hm1Len : m1.length = msgLen)
    (w : List Bool) (st : COSimState × Bool) (hst : coMatchedInv msgLen m0 m1 st) :
    (F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st).map
        (fun (r, s') => (r, coCollapse msgLen m0 m1 s')) =
      (coFnLazyStep msgLen w (coSimTable msgLen m0 m1 st.1)).map
        fun p => (p.1, (p.2, st.1.otUsed)) := by
  cases hl : coLookup st.1.roCache w with
  | some ans =>
    rcases hst with ⟨_, hm0, hm1⟩
    unfold coMatchedSimHandler coFnLazyStep coCollapse
    rw [coSimTable_of_mem_roCache hm0 hm1 hl]
    simp [hl, PMF.pure_map]
  | none =>
    by_cases hcond : st.1.otUsed && st.1.otQueried
    · exact F.coMatchedSimHandler_step_ro_queried hst hl hcond
    · exact F.coMatchedSimHandler_step_ro_unqueried hm0Len hm1Len w st hst hl
        (Bool.eq_false_iff.mpr hcond)

private theorem listXor_cancel_right (msgLen : ℕ) {p m : List Bool}
    (hp : p.length = msgLen) :
    BitString.listXor msgLen [BitString.listXor msgLen [p, m], m] = p := by
  rw [BitString.listXor_pair_comm msgLen p m, BitString.listXor_pair_comm msgLen _ m,
    BitString.listXor_pair_self_left_of_length m hp]

private theorem coMatchedSimHandler_step_ot_active {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 : List Bool} (hm0Len : m0.length = msgLen)
    (hm1Len : m1.length = msgLen) (w : List Bool) (st : COSimState × Bool)
    (huf : st.1.otUsed = false) (h0 : st.1.pend0 = none) (h1 : st.1.pend1 = none)
    (hoq : st.2 = false) (his : F.isElem (d, w) = true) :
    (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st).map
        (fun (r, s') => (r, coCollapse msgLen m0 m1 s')) =
      F.coFnRealHandler msgLen d a m0 m1 (false, w) (coCollapse msgLen m0 m1 st) := by
  have hk_ne : F.smul (d, a.val, w) ≠
      F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d))) :=
    F.coSenderKey_ne_of_ne_zero d ha his
  have htbl : coSimTable msgLen m0 m1 st.1 = coLookup st.1.roCache := by simp [coSimTable, h0, h1]
  unfold coMatchedSimHandler coFnRealHandler; dsimp only [coCollapse]
  simp only [Bool.false_eq_true, ↓reduceIte, huf, Bool.not_false, his, and_self, htbl,
    coKeysOfExp, encNat_apply, ofBits_bits]
  cases hl0 : coLookup st.1.roCache (F.smul (d, a.val, w)) <;>
    cases hl1 : coLookup st.1.roCache
      (F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d)))) <;>
    simp only [hl0, coFnLazyStep]
  · simp only [hl0, hl1, ofBits_bits, Option.elim_none, coSimJointHandler, coSimStep,
      Bool.false_eq_true, ↓reduceIte, coSimOTStep, huf, his, coSimOTFresh, liftSampleBits,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
      ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
    conv_lhs => lhs; rw [← BitString.uniformList_map_listXor msgLen m0]
    conv_lhs => rw [PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun p0 hp0 => ?_
    rw [Function.update_of_ne hk_ne.symm, hl1, PMF.bind_map]
    dsimp only [Function.comp_def]
    conv_lhs => lhs; rw [← BitString.uniformList_map_listXor msgLen m1]
    conv_lhs => rw [PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun p1 hp1 => ?_
    simp only [coSimTable, Option.elim_some, Function.comp_def,
      listXor_cancel_right msgLen (BitString.length_of_mem_support_uniformList hp0),
      listXor_cancel_right msgLen (BitString.length_of_mem_support_uniformList hp1)]
  · have hbeq1 : ([true] == [true]) = true := rfl
    simp only [hl0, hl1, ofBits_bits, coSimJointHandler, coSimStep, Bool.false_eq_true, ↓reduceIte,
      coSimOTStep, huf, his, Option.elim_none, Option.elim_some, coSimOTPend, simQueryOT,
      coIdealOTHandler, liftSampleBits, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
      ProbOracleComp.runWith_pure, hoq, ProbComp.eval_pure, PMF.map_bind, PMF.pure_bind,
      PMF.pure_map, PMF.bind_map, Prod.map, id_eq, hbeq1, List.take_of_length_le hm1Len.le,
      Function.comp_def]
    conv_lhs => lhs; rw [← BitString.uniformList_map_listXor msgLen m0]
    conv_lhs => rw [PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun p0 hp0 => ?_
    simp [hl1, coSimTable, Function.update_of_ne hk_ne.symm, PMF.pure_bind,
      listXor_cancel_right msgLen (BitString.length_of_mem_support_uniformList hp0)]
  · have hbeq0 : (([] : List Bool) == [true]) = false := rfl
    simp only [hl0, hl1, ofBits_bits, coSimJointHandler, coSimStep, Bool.false_eq_true, ↓reduceIte,
      coSimOTStep, huf, his, Option.elim_none, Option.elim_some, coSimOTPend, simQueryOT,
      coIdealOTHandler, liftSampleBits, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
      ProbOracleComp.runWith_pure, hoq, Bool.false_eq_true, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_bind, PMF.pure_map, PMF.bind_map, Prod.map, id_eq, hbeq0,
      List.take_of_length_le hm0Len.le, Function.comp_def]
    conv_lhs => lhs; rw [← BitString.uniformList_map_listXor msgLen m1]
    conv_lhs => rw [PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun p1 hp1 => ?_
    simp [coSimTable, listXor_cancel_right msgLen (BitString.length_of_mem_support_uniformList hp1)]
  · simp [hl1, PMF.pure_map, PMF.pure_bind, coSimTable]

private theorem coMatchedSimHandler_step_ot {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} (hm0Len : m0.length = msgLen)
    (hm1Len : m1.length = msgLen) (w : List Bool) (st : COSimState × Bool)
    (hst : coMatchedInv msgLen m0 m1 st) :
    (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st).map
        (fun (r, s') => (r, coCollapse msgLen m0 m1 s')) =
      F.coFnRealHandler msgLen d a m0 m1 (false, w) (coCollapse msgLen m0 m1 st) := by
  rcases hst with ⟨⟨_, _, _, _, hot, hoq⟩, _, _⟩
  by_cases hu : st.1.otUsed = true
  · unfold coMatchedSimHandler coFnRealHandler; dsimp only [coCollapse]
    simp [hu, coSimJointHandler, coSimStep, coSimOTStep, PMF.pure_map]
  · have huf : st.1.otUsed = false := Bool.eq_false_iff.mpr hu
    obtain ⟨h0, h1, hoq0⟩ := hot huf
    by_cases his : F.isElem (d, w) = true
    · exact F.coMatchedSimHandler_step_ot_active ha hm0Len hm1Len w st huf h0 h1
        (hoq.symm.trans hoq0) his
    · have hisf : F.isElem (d, w) = false := Bool.eq_false_iff.mpr his
      unfold coMatchedSimHandler coFnRealHandler; dsimp only [coCollapse]
      simp [huf, hisf, h0, h1, coSimJointHandler, coSimStep, coSimOTStep, PMF.pure_map, coSimTable,
        Option.elim_none]

private theorem runWith_coMatchedSim_eq_coFnReal {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 : List Bool}
    (hm0Len : m0.length = msgLen) (hm1Len : m1.length = msgLen)
    (prog : WordOracleComp Bool Bool) :
    (ProbOracleComp.runWith (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog (⟨[], false, none, none, false⟩, false)).map Prod.fst =
      (ProbOracleComp.runWith (F.coFnRealHandler msgLen d a m0 m1) prog
        (fun _ => none, false)).map Prod.fst := by
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _ (coCollapse msgLen m0 m1)
    (coMatchedInv msgLen m0 m1) ?_ ?_ prog _ ⟨⟨by simp, by simp, by simp, by simp, by simp, rfl⟩,
      by simp, by simp⟩
  · intro q st hst ans st' hmem
    rcases q with ⟨b, w⟩; cases b
    · exact F.coMatchedSimHandler_inv_preserve_ot ha hst hmem
    · exact F.coMatchedSimHandler_inv_preserve_ro hst hmem
  · intro q st hst
    rcases q with ⟨b, w⟩; cases b
    · exact F.coMatchedSimHandler_step_ot ha hm0Len hm1Len w st hst
    · rw [coFnRealHandler, ite_eq_left (by simp)]
      exact F.coMatchedSimHandler_step_ro hm0Len hm1Len w st hst

private noncomputable def coSimBadOrZeroGame (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → WordOracleComp Bool Bool) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (gen n d)).bind fun msgs =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        if a = 0 then PMF.pure true
        else
          (ProbOracleComp.runWith
            (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
            (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
            (⟨[], false, none, none, false⟩, false)).map fun x => coBadBool x.2.1

private theorem co_bind_apply_le_add_on_support {β : Type*} (μ : PMF β)
    (game1 game2 err : β → Game)
    (h : ∀ x ∈ μ.support, game1 x true ≤ game2 x true + err x true ∧
      game2 x true ≤ game1 x true + err x true) :
    (μ.bind game1) true ≤ (μ.bind game2) true + (μ.bind err) true ∧
      (μ.bind game2) true ≤ (μ.bind game1) true + (μ.bind err) true := by
  have hle (g1 g2 : β → Game) (hg : ∀ x ∈ μ.support, g1 x true ≤ g2 x true + err x true) :
      (μ.bind g1) true ≤ (μ.bind g2) true + (μ.bind err) true := by
    simp only [PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ μ.support
    · rw [← mul_add]; exact mul_le_mul_right (hg x hx) _
    · have hz : μ x = 0 := by simpa [PMF.mem_support_iff] using hx
      simp [hz]
  exact ⟨hle game1 game2 fun x hx => (h x hx).1, hle game2 game1 fun x hx => (h x hx).2⟩

private theorem advantage_coRealUniform_coSimJointUniform_le (setup : ℕ → PMF F.Desc)
    (msgLen : ℕ → ℕ) (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n)
    (R : ℕ → List Bool → WordOracleComp Bool Bool) (n : ℕ) :
    Game.advantage (F.coRealUniformGame setup msgLen gen R n)
      (F.coSimJointUniformGame setup msgLen gen R n) ≤
      Game.succProbability (F.coSimBadOrZeroGame setup msgLen gen R n) := by
  unfold coRealUniformGame coSimJointUniformGame coSimBadOrZeroGame
  refine Game.advantage_bind_le_succProbability_bind (setup n) _ _ _ fun d => ?_
  refine co_bind_apply_le_add_on_support (ProbComp.eval (gen n d)) _ _ _ fun msgs hmsgs => ?_
  have ⟨hm0, hm1⟩ := hgenLen n d msgs hmsgs
  refine co_bind_apply_le_add_on_support (PMF.uniformOfFintype (ZMod (F.order d))) _ _ _
    fun a _ => ?_
  by_cases ha : a = 0
  · subst ha
    simp only [↓reduceIte, PMF.pure_apply]
    exact ⟨(PMF.coe_le_one _ true).trans (by simp), (PMF.coe_le_one _ true).trans (by simp)⟩
  · simp only [ha, ↓reduceIte]
    have hclose := ((F.closeTo_coSimJoint_coMatchedSim (msgLen n) d ha msgs.1 msgs.2
      (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))).map Prod.fst)
    rw [F.runWith_coMatchedSim_eq_coFnReal ha hm0 hm1] at hclose
    have hset : {x : Bool × COSimState × Bool | coBad x.2.1} =
        {x : Bool × COSimState × Bool | coBadBool x.2.1 = true} := by
      ext x; exact coBad_iff_coBadBool x.2.1
    have hbad : (ProbOracleComp.runWith
        (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
        (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
        (⟨[], false, none, none, false⟩, false)).toOuterMeasure {x | coBad x.2.1} =
        ((ProbOracleComp.runWith
          (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
          (⟨[], false, none, none, false⟩, false)).map fun x => coBadBool x.2.1) true := by
      rw [hset, PMF.toOuterMeasure_apply, PMF.map_apply]
      refine tsum_congr fun x => by cases hcb : coBadBool x.2.1 <;> simp [Set.indicator, hcb]
    have hbad' : (ProbOracleComp.runWith
        (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
        (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
        (⟨[], false, none, none, false⟩, false)).toOuterMeasure {x | coBad x.2.1} =
        ↑(((ProbOracleComp.runWith
          (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
          (⟨[], false, none, none, false⟩, false)).map
          fun x => coBadBool x.2.1) true).toNNReal := by
      rw [hbad, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)]
    rw [hbad'] at hclose
    have ⟨h1, h2⟩ := Game.apply_true_le_of_advantage_le (Game.closeTo_iff_advantage_le.mp hclose)
    have h1' : _ ≤ _ := h2
    have h2' : _ ≤ _ := h1
    rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)] at h1' h2'
    exact ⟨h1', h2'⟩

/-! ### Square-DH reduction (`coToSqDH`) and `coBad` extraction -/

private structure COCutState where
  step : ℕ
  roCache : List (List Bool × List Bool)
  otUsed : Bool
  ct0 : Option (List Bool)
  ct1 : Option (List Bool)
  otQueried : Bool
  ans0 : Option (List Bool)
  ans1 : Option (List Bool)
  cap0 : Option (List Bool)
  cap1 : Option (List Bool)

private def COCutState.init : COCutState :=
  ⟨0, [], false, none, none, false, none, none, none, none⟩

private enc_structure encCOCutState : COCutState where
  step : encUnary,
  roCache : (encList (encProd encBits encBits)),
  otUsed : encBool,
  ct0 : (encSilentOption encBits),
  ct1 : (encSilentOption encBits),
  otQueried : encBool,
  ans0 : (encSilentOption encBits),
  ans1 : (encSilentOption encBits),
  cap0 : (encSilentOption encBits),
  cap1 : (encSilentOption encBits)

private theorem isPPTOn_cond {α β : Type} {enc : α ↪ List Bool} {out : β ↪ List Bool}
    {c : α → Bool} {t f : α → ProbComp β}
    (hc : ComputableInPolyTime c enc encBool)
    (ht : IsPPTOn enc out t) (hf : IsPPTOn enc out f) :
    IsPPTOn enc out (fun a => if c a then t a else f a) :=
  ((IsOraclePPTOn.cond (Operation := Empty) hc ht.isOraclePPTOn hf.isOraclePPTOn).of_eq fun a =>
    by by_cases h : c a <;> simp [h]).isPPTOn

private theorem isPPTOn_optionElim {α β γ : Type} {enc : α ↪ List Bool} {payload : β ↪ List Bool}
    {out : γ ↪ List Bool} {opt : α → Option β} {n : α → ProbComp γ}
    {s : α → β → ProbComp γ} (hopt : ComputableInPolyTime opt enc (encOption payload))
    (ho : IsPPTOn enc out n) (hs : IsPPTOn (encProd enc payload) out fun p => s p.1 p.2) :
    IsPPTOn enc out (fun a => (opt a).elim (n a) (s a)) :=
  ((IsOraclePPTOn.optionElim (Op := Empty) hopt ho.isOraclePPTOn hs.isOraclePPTOn).of_eq
    fun a => by cases opt a <;> rfl).isPPTOn

private noncomputable def coCutROAt (msgLen : ℕ) (m w : List Bool) (st : COCutState)
    (ctPrev : Option (List Bool)) (isZero : Bool) : ProbComp (List Bool × COCutState) :=
  if st.otUsed && !st.otQueried then
    ctPrev.elim
      (do
        let ans ← Cslib.BitString.sampleList msgLen
        return (ans, ⟨st.step + 1, (w, ans) :: st.roCache, st.otUsed, st.ct0, st.ct1,
          st.otQueried, st.ans0, st.ans1,
          if isZero then some w else st.cap0, if isZero then st.cap1 else some w⟩))
      (fun c =>
        let ans := Cslib.BitString.listXor msgLen [c, m]
        pure (ans, ⟨st.step + 1, (w, ans) :: st.roCache, st.otUsed, st.ct0, st.ct1,
          true, st.ans0, st.ans1,
          if isZero then some w else st.cap0, if isZero then st.cap1 else some w⟩))
  else do
    let ans ← Cslib.BitString.sampleList msgLen
    return (ans, ⟨st.step + 1, (w, ans) :: st.roCache, st.otUsed, st.ct0, st.ct1,
      st.otQueried,
      if isZero && !st.otUsed then some ans else st.ans0,
      if !isZero && !st.otUsed then some ans else st.ans1,
      if isZero then some w else st.cap0, if isZero then st.cap1 else some w⟩)

private noncomputable def coCutROStep (msgLen idx0 idx1 : ℕ) (m0 m1 w : List Bool)
    (st : COCutState) : ProbComp (List Bool × COCutState) :=
  (coLookup st.roCache w).elim
    (if st.step == idx0 then coCutROAt msgLen m0 w st st.ct0 true
     else if st.step == idx1 then coCutROAt msgLen m1 w st st.ct1 false
     else do
       let ans ← Cslib.BitString.sampleList msgLen
       return (ans, ⟨st.step + 1, (w, ans) :: st.roCache, st.otUsed, st.ct0, st.ct1,
         st.otQueried, st.ans0, st.ans1, st.cap0, st.cap1⟩))
    (fun ans => pure (ans, ⟨st.step + 1, st.roCache, st.otUsed, st.ct0, st.ct1,
      st.otQueried, st.ans0, st.ans1, st.cap0, st.cap1⟩))

private noncomputable def coCutOTStep (msgLen : ℕ) (d : F.Desc) (m0 m1 w : List Bool)
    (st : COCutState) : ProbComp (List Bool × COCutState) :=
  if st.otUsed then
    pure ([], ⟨st.step + 1, st.roCache, st.otUsed, st.ct0, st.ct1,
      st.otQueried, st.ans0, st.ans1, st.cap0, st.cap1⟩)
  else if F.isElem (d, w) then
    st.ans0.elim
      (st.ans1.elim
        (do
          let ct0 ← Cslib.BitString.sampleList msgLen
          let ct1 ← Cslib.BitString.sampleList msgLen
          return (coSimEncCt ct0 ct1, ⟨st.step + 1, st.roCache, true, some ct0, some ct1,
            false, st.ans0, st.ans1, st.cap0, st.cap1⟩))
        (fun e1 => do
          let ct0 ← Cslib.BitString.sampleList msgLen
          let ct1 := Cslib.BitString.listXor msgLen [e1, m1]
          return (coSimEncCt ct0 ct1, ⟨st.step + 1, st.roCache, true, some ct0, st.ct1,
            true, st.ans0, st.ans1, st.cap0, st.cap1⟩)))
      (fun e0 =>
        let ct0 := Cslib.BitString.listXor msgLen [e0, m0]
        st.ans1.elim
          (do
            let ct1 ← Cslib.BitString.sampleList msgLen
            return (coSimEncCt ct0 ct1, ⟨st.step + 1, st.roCache, true, st.ct0, some ct1,
              true, st.ans0, st.ans1, st.cap0, st.cap1⟩))
          (fun e1 =>
            let ct1 := Cslib.BitString.listXor msgLen [e1, []]
            pure (coSimEncCt ct0 ct1, ⟨st.step + 1, st.roCache, true, st.ct0, st.ct1,
              true, st.ans0, st.ans1, st.cap0, st.cap1⟩)))
  else
    pure ([], ⟨st.step + 1, st.roCache, true, st.ct0, st.ct1,
      st.otQueried, st.ans0, st.ans1, st.cap0, st.cap1⟩)

private noncomputable def coCutStep (msgLen : ℕ) (d : F.Desc) (idx0 idx1 : ℕ)
    (m0 m1 : List Bool) (req : Bool × List Bool) (st : COCutState) :
    ProbComp (List Bool × COCutState) :=
  if req.1 then coCutROStep msgLen idx0 idx1 m0 m1 req.2 st
  else F.coCutOTStep msgLen d m0 m1 req.2 st

private theorem isPPTOn_coCutROAt {α : Type} {enc : α ↪ List Bool} {msgLen : α → ℕ}
    {m w : α → List Bool} {st : α → COCutState} {ctPrev : α → Option (List Bool)}
    {isZero : α → Bool} (hlen : ComputableInPolyTime msgLen enc encUnary)
    (hm : ComputableInPolyTime m enc encBits) (hw : ComputableInPolyTime w enc encBits)
    (hst : ComputableInPolyTime st enc encCOCutState)
    (hct : ComputableInPolyTime ctPrev enc (encOption encBits))
    (hz : ComputableInPolyTime isZero enc encBool) :
    IsPPTOn enc (encProd encBits encCOCutState)
      (fun a => coCutROAt (msgLen a) (m a) (w a) (st a) (ctPrev a) (isZero a)) := by
  unfold coCutROAt
  refine isPPTOn_cond (by fun_prop) (isPPTOn_optionElim hct ?_ ?_) ?_
  · exact (ComputableInPolyTime.sampleList hlen).bind_with (by fun_prop)
  · have hfst : ComputableInPolyTime (fun p : α × List Bool => p.1) (encProd enc encBits) enc :=
      ComputableInPolyTime.fst enc encBits
    have hwords : ComputableInPolyTime (fun p : α × List Bool => [p.2, m p.1])
        (encProd enc encBits) (encList encBits) := by fun_prop
    have hans := ComputableInPolyTime.bitsXorWithInput (hlen.comp hfst) hwords
    have hst' : ComputableInPolyTime
        (fun p : α × List Bool =>
          COCutState.mk ((st p.1).step + 1)
            ((w p.1, Cslib.BitString.listXor (msgLen p.1) [p.2, m p.1]) :: (st p.1).roCache)
            (st p.1).otUsed (st p.1).ct0 (st p.1).ct1 true (st p.1).ans0 (st p.1).ans1
            (if isZero p.1 then some (w p.1) else (st p.1).cap0)
            (if isZero p.1 then (st p.1).cap1 else some (w p.1)))
        (encProd enc encBits) encCOCutState := by
      have hfstS := hst.comp hfst
      have hw' := hw.comp hfst
      have hz' := hz.comp hfst
      fun_prop
    exact (hans.prod hst').isPPTOn
  · exact (ComputableInPolyTime.sampleList hlen).bind_with (by fun_prop)

private theorem isPPTOn_coCutROStep {α : Type} {enc : α ↪ List Bool}
    {msgLen idx0 idx1 : α → ℕ} {m0 m1 w : α → List Bool} {st : α → COCutState}
    (hlen : ComputableInPolyTime msgLen enc encUnary)
    (hi0 : ComputableInPolyTime idx0 enc encUnary)
    (hi1 : ComputableInPolyTime idx1 enc encUnary)
    (hm0 : ComputableInPolyTime m0 enc encBits) (hm1 : ComputableInPolyTime m1 enc encBits)
    (hw : ComputableInPolyTime w enc encBits)
    (hst : ComputableInPolyTime st enc encCOCutState) :
    IsPPTOn enc (encProd encBits encCOCutState) (fun a =>
      coCutROStep (msgLen a) (idx0 a) (idx1 a) (m0 a) (m1 a) (w a) (st a)) := by
  unfold coCutROStep
  refine isPPTOn_optionElim (by fun_prop) ?_ (by fun_prop)
  refine isPPTOn_cond (by fun_prop)
    (isPPTOn_coCutROAt hlen hm0 hw hst (by fun_prop) (.const true)) ?_
  refine isPPTOn_cond (by fun_prop)
    (isPPTOn_coCutROAt hlen hm1 hw hst (by fun_prop) (.const false)) ?_
  exact (ComputableInPolyTime.sampleList hlen).bind_with (by fun_prop)

private theorem isPPTOn_coCutOTStep_cached0 {α : Type} {enc : α ↪ List Bool}
    {msgLen : α → ℕ} {m0 : α → List Bool} {st : α → COCutState}
    (hlen : ComputableInPolyTime msgLen enc encUnary)
    (hm0 : ComputableInPolyTime m0 enc encBits)
    (hst : ComputableInPolyTime st enc encCOCutState) :
    IsPPTOn (encProd enc encBits) (encProd encBits encCOCutState) (fun p =>
      let ct0 := BitString.listXor (msgLen p.1) [p.2, m0 p.1]
      (st p.1).ans1.elim
        (do
          let ct1 ← BitString.sampleList (msgLen p.1)
          return (coSimEncCt ct0 ct1, ⟨(st p.1).step + 1, (st p.1).roCache, true, (st p.1).ct0,
            some ct1, true, (st p.1).ans0, (st p.1).ans1, (st p.1).cap0, (st p.1).cap1⟩))
        (fun e1 =>
          let ct1 := BitString.listXor (msgLen p.1) [e1, []]
          pure (coSimEncCt ct0 ct1, ⟨(st p.1).step + 1, (st p.1).roCache, true, (st p.1).ct0,
            (st p.1).ct1, true, (st p.1).ans0, (st p.1).ans1, (st p.1).cap0,
            (st p.1).cap1⟩))) := by
  have hfst0 : ComputableInPolyTime (fun p : α × List Bool => p.1) (encProd enc encBits) enc :=
    ComputableInPolyTime.fst enc encBits
  have hct0Words : ComputableInPolyTime (fun p : α × List Bool => [p.2, m0 p.1])
      (encProd enc encBits) (encList encBits) := by fun_prop
  have hct0 := ComputableInPolyTime.bitsXorWithInput (hlen.comp hfst0) hct0Words
  refine isPPTOn_optionElim (by fun_prop) ?_ ?_
  · refine (ComputableInPolyTime.sampleList (hlen.comp hfst0)).bind_with ?_
    have hfst : ComputableInPolyTime (fun p : (α × List Bool) × List Bool => p.1.1)
        (encProd (encProd enc encBits) encBits) enc :=
      hfst0.comp (ComputableInPolyTime.fst (encProd enc encBits) encBits)
    have hst2 : ComputableInPolyTime
        (fun p : (α × List Bool) × List Bool =>
          COCutState.mk ((st p.1.1).step + 1) (st p.1.1).roCache true (st p.1.1).ct0
            (some p.2) true (st p.1.1).ans0 (st p.1.1).ans1 (st p.1.1).cap0 (st p.1.1).cap1)
        (encProd (encProd enc encBits) encBits) encCOCutState := by
      have hfstS := hst.comp hfst
      fun_prop
    exact ((computableInPolyTime_coSimEncCt
      (hct0.comp (ComputableInPolyTime.fst (encProd enc encBits) encBits))
      (by fun_prop)).prod hst2).isPPTOn
  · have hfst : ComputableInPolyTime (fun p : (α × List Bool) × List Bool => p.1.1)
        (encProd (encProd enc encBits) encBits) enc :=
      hfst0.comp (ComputableInPolyTime.fst (encProd enc encBits) encBits)
    have hct1Words : ComputableInPolyTime
        (fun p : (α × List Bool) × List Bool => [p.2, []])
        (encProd (encProd enc encBits) encBits) (encList encBits) := by fun_prop
    have hct1 := ComputableInPolyTime.bitsXorWithInput (hlen.comp hfst) hct1Words
    have hst3 : ComputableInPolyTime
        (fun p : (α × List Bool) × List Bool =>
          COCutState.mk ((st p.1.1).step + 1) (st p.1.1).roCache true (st p.1.1).ct0
            (st p.1.1).ct1 true (st p.1.1).ans0 (st p.1.1).ans1 (st p.1.1).cap0 (st p.1.1).cap1)
        (encProd (encProd enc encBits) encBits) encCOCutState := by
      have hfstS := hst.comp hfst
      fun_prop
    exact ((computableInPolyTime_coSimEncCt
      (hct0.comp (ComputableInPolyTime.fst (encProd enc encBits) encBits)) hct1).prod
      hst3).isPPTOn

private theorem isPPTOn_coCutOTStep {α : Type} {enc : α ↪ List Bool} {msgLen : α → ℕ}
    {d : α → F.Desc} {m0 m1 w : α → List Bool} {st : α → COCutState}
    (hlen : ComputableInPolyTime msgLen enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hm0 : ComputableInPolyTime m0 enc encBits) (hm1 : ComputableInPolyTime m1 enc encBits)
    (hw : ComputableInPolyTime w enc encBits)
    (hst : ComputableInPolyTime st enc encCOCutState) :
    IsPPTOn enc (encProd encBits encCOCutState)
      (fun a => F.coCutOTStep (msgLen a) (d a) (m0 a) (m1 a) (w a) (st a)) := by
  unfold coCutOTStep
  refine isPPTOn_cond (by fun_prop) (by fun_prop) (isPPTOn_cond (by fun_prop) ?_ (by fun_prop))
  refine isPPTOn_optionElim (by fun_prop) (isPPTOn_optionElim (by fun_prop) ?_ ?_)
    (isPPTOn_coCutOTStep_cached0 hlen hm0 hst)
  · refine (ComputableInPolyTime.sampleList hlen).bind_with ?_
    exact (ComputableInPolyTime.sampleList (hlen.comp (by fun_prop))).bind_with (by fun_prop)
  · refine (ComputableInPolyTime.sampleList
      (hlen.comp (ComputableInPolyTime.fst enc encBits))).bind_with ?_
    have hfst : ComputableInPolyTime (fun p : (α × List Bool) × List Bool => p.1.1)
        (encProd (encProd enc encBits) encBits) enc :=
      (ComputableInPolyTime.fst enc encBits).comp
        (ComputableInPolyTime.fst (encProd enc encBits) encBits)
    have hwords : ComputableInPolyTime
        (fun p : (α × List Bool) × List Bool => [p.1.2, m1 p.1.1])
        (encProd (encProd enc encBits) encBits) (encList encBits) := by fun_prop
    have hct1 := ComputableInPolyTime.bitsXorWithInput (hlen.comp hfst) hwords
    have hst1 : ComputableInPolyTime
        (fun p : (α × List Bool) × List Bool =>
          COCutState.mk ((st p.1.1).step + 1) (st p.1.1).roCache true (some p.2)
            (st p.1.1).ct1 true (st p.1.1).ans0 (st p.1.1).ans1 (st p.1.1).cap0
            (st p.1.1).cap1)
        (encProd (encProd enc encBits) encBits) encCOCutState := by
      have hfstS := hst.comp hfst
      fun_prop
    exact ((computableInPolyTime_coSimEncCt
      (ComputableInPolyTime.snd (encProd enc encBits) encBits) hct1).prod hst1).isPPTOn

private theorem encCOCutState_length_eq (s : COCutState) :
    (encCOCutState s).length =
      2 * (encUnary s.step).length +
        2 * (encList (encProd encBits encBits) s.roCache).length +
        2 * (encSilentOption encBits s.ct0).length +
        2 * (encSilentOption encBits s.ct1).length +
        2 * (encSilentOption encBits s.ans0).length +
        2 * (encSilentOption encBits s.ans1).length +
        2 * (encSilentOption encBits s.cap0).length +
        (encSilentOption encBits s.cap1).length + 13 := by
  rcases s with ⟨step, rc, u, c0, c1, q, a0, a1, p0, p1⟩
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  simp only [encCOCutState_apply, length_encProd, hb]
  omega

private theorem encSilentOption_bits_grow_le (old new : Option (List Bool)) (B : ℕ)
    (h : new = old ∨ ∃ x, new = some x ∧ x.length ≤ B) :
    (encSilentOption encBits new).length ≤ (encSilentOption encBits old).length + (2 * B + 3) := by
  rcases h with rfl | ⟨x, rfl, hx⟩
  · omega
  · rw [encSilentOption_some]; enc_len

private theorem encCutStateGrowth_step {msgLen : ℕ} {w : List Bool} {s s' : COCutState}
    (hst : s'.step = s.step + 1)
    (hrc : s'.roCache = s.roCache ∨ ∃ ans, ans.length = msgLen ∧ s'.roCache = (w, ans) :: s.roCache)
    (hc0 : s'.ct0 = s.ct0 ∨ ∃ x, s'.ct0 = some x ∧ x.length ≤ msgLen)
    (hc1 : s'.ct1 = s.ct1 ∨ ∃ x, s'.ct1 = some x ∧ x.length ≤ msgLen)
    (ha0 : s'.ans0 = s.ans0 ∨ ∃ x, s'.ans0 = some x ∧ x.length ≤ msgLen)
    (ha1 : s'.ans1 = s.ans1 ∨ ∃ x, s'.ans1 = some x ∧ x.length ≤ msgLen)
    (hp0 : s'.cap0 = s.cap0 ∨ ∃ x, s'.cap0 = some x ∧ x.length ≤ w.length)
    (hp1 : s'.cap1 = s.cap1 ∨ ∃ x, s'.cap1 = some x ∧ x.length ≤ w.length) :
    (encCOCutState s').length ≤
      (encCOCutState s).length + 16 * w.length + 20 * msgLen + 64 := by
  have hs0 : (encUnary s'.step).length = (encUnary s.step).length + 1 := by
    simp [hst, encUnary_apply]
  have hcache : (encList (encProd encBits encBits) s'.roCache).length ≤
      (encList (encProd encBits encBits) s.roCache).length + 4 * w.length + 2 * msgLen + 4 := by
    rcases hrc with heq | ⟨ans, hans, heq⟩
    · rw [heq]; omega
    · rw [heq]; enc_len [encList_cons, encProd_apply]
  have g0 := encSilentOption_bits_grow_le s.ct0 s'.ct0 msgLen hc0
  have g1 := encSilentOption_bits_grow_le s.ct1 s'.ct1 msgLen hc1
  have g2 := encSilentOption_bits_grow_le s.ans0 s'.ans0 msgLen ha0
  have g3 := encSilentOption_bits_grow_le s.ans1 s'.ans1 msgLen ha1
  have g4 := encSilentOption_bits_grow_le s.cap0 s'.cap0 w.length hp0
  have g5 := encSilentOption_bits_grow_le s.cap1 s'.cap1 w.length hp1
  rw [encCOCutState_length_eq, encCOCutState_length_eq]
  omega

private theorem coCutROAt_preserve {msgLen : ℕ} {m w : List Bool} {st : COCutState}
    {ctPrev : Option (List Bool)} {isZero : Bool} {res : List Bool × COCutState}
    (h : res ∈ (ProbComp.eval (coCutROAt msgLen m w st ctPrev isZero)).support) :
    (encCOCutState res.2).length ≤
      (encCOCutState st).length + 16 * w.length + 20 * msgLen + 64 := by
  unfold coCutROAt at h
  by_cases hcond : st.otUsed && !st.otQueried
  · simp only [hcond, ↓reduceIte] at h
    cases hct : ctPrev <;>
      simp only [hct, Option.elim_none, Option.elim_some, ProbComp.eval_bind, ProbComp.eval_pure,
        BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    · rcases h with ⟨ans, hans, heq⟩; cases heq
      exact encCutStateGrowth_step rfl
        (Or.inr ⟨ans, BitString.length_of_mem_support_uniformList hans, rfl⟩)
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        (by dsimp only; split_ifs <;> simp) (by dsimp only; split_ifs <;> simp)
    · cases h
      exact encCutStateGrowth_step rfl (Or.inr ⟨_, BitString.length_listXor _ _, rfl⟩)
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        (by dsimp only; split_ifs <;> simp) (by dsimp only; split_ifs <;> simp)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    rcases h with ⟨ans, hans, heq⟩; cases heq
    have hlen := BitString.length_of_mem_support_uniformList hans
    exact encCutStateGrowth_step rfl (Or.inr ⟨ans, hlen, rfl⟩)
      (Or.inl rfl) (Or.inl rfl) (by dsimp only; split_ifs <;> simp [hlen])
      (by dsimp only; split_ifs <;> simp [hlen])
      (by dsimp only; split_ifs <;> simp) (by dsimp only; split_ifs <;> simp)

private theorem coCutStep_preserve {msgLen : ℕ} {d : F.Desc} {idx0 idx1 : ℕ}
    {m0 m1 : List Bool} {req : Bool × List Bool} {st : COCutState} {res : List Bool × COCutState}
    (h : res ∈ (ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req st)).support) :
    (encCOCutState res.2).length ≤
      (encCOCutState st).length + 16 * req.2.length + 20 * msgLen + 64 := by
  unfold coCutStep at h
  by_cases hb : req.1
  · simp only [hb, ↓reduceIte, coCutROStep] at h
    cases hl : coLookup st.roCache req.2 with
    | some ans =>
      simp only [hl, Option.elim_some, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
      cases h
      exact encCutStateGrowth_step rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    | none =>
      simp only [hl, Option.elim_none] at h
      by_cases h0 : st.step == idx0
      · simp only [h0, ↓reduceIte] at h; exact coCutROAt_preserve h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1 : st.step == idx1
        · simp only [h1, ↓reduceIte] at h; exact coCutROAt_preserve h
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
          rcases h with ⟨ans, hans, heq⟩; cases heq
          exact encCutStateGrowth_step rfl
            (Or.inr ⟨ans, BitString.length_of_mem_support_uniformList hans, rfl⟩)
            (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, coCutOTStep] at h
    by_cases hu : st.otUsed
    · simp only [hu, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h; cases h
      exact encCutStateGrowth_step rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
      by_cases his : F.isElem (d, req.2)
      · simp only [his, ↓reduceIte] at h
        cases ha0 : st.ans0 <;> cases ha1 : st.ans1 <;>
          simp only [ha0, ha1, Option.elim_none, Option.elim_some, ProbComp.eval_bind,
            ProbComp.eval_pure, BitString.eval_sampleList, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at h
        · rcases h with ⟨c0, hc0, c1, hc1, heq⟩; cases heq
          exact encCutStateGrowth_step rfl (Or.inl rfl)
            (Or.inr ⟨c0, rfl, (BitString.length_of_mem_support_uniformList hc0).le⟩)
            (Or.inr ⟨c1, rfl, (BitString.length_of_mem_support_uniformList hc1).le⟩)
            (Or.inl (by simp [ha0])) (Or.inl (by simp [ha1])) (Or.inl rfl) (Or.inl rfl)
        · rcases h with ⟨c0, hc0, heq⟩; cases heq
          exact encCutStateGrowth_step rfl (Or.inl rfl)
            (Or.inr ⟨c0, rfl, (BitString.length_of_mem_support_uniformList hc0).le⟩)
            (Or.inl rfl) (Or.inl (by simp [ha0])) (Or.inl (by simp [ha1]))
            (Or.inl rfl) (Or.inl rfl)
        · rcases h with ⟨c1, hc1, heq⟩; cases heq
          exact encCutStateGrowth_step rfl (Or.inl rfl) (Or.inl rfl)
            (Or.inr ⟨c1, rfl, (BitString.length_of_mem_support_uniformList hc1).le⟩)
            (Or.inl (by simp [ha0])) (Or.inl (by simp [ha1])) (Or.inl rfl) (Or.inl rfl)
        · cases h
          exact encCutStateGrowth_step rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            (Or.inl (by simp [ha0])) (Or.inl (by simp [ha1])) (Or.inl rfl) (Or.inl rfl)
      · simp only [his, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at h
        cases h
        exact encCutStateGrowth_step rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)

private noncomputable def coSqDHGame (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → F.Desc → List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let a ← $ᵗ ZMod (F.order d)
    let guess ← adversary n d (F.encode d (a • F.generator d))
    return decide (guess = F.encode d ((a * a) • F.generator d))

/-- Explicit uniform strict-PPT reduction from `coSimBadOrZeroGame` to Square Diffie–Hellman:
guesses the query indices `(i₀, i₁)` of `(K₀, K₁)`, runs `R` under `coCutStep`, and outputs
`K₀ - K₁ = a^2 • g` via `F.coSubWord`. -/
noncomputable def coToSqDH
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → WordOracleComp Bool Bool) (c deg n : ℕ) (d : F.Desc)
    (pkWord : List Bool) : ProbComp (List Bool) := do
  let input := encProd F.encDesc encBits (d, pkWord)
  let Q := c * (n + input.length + 2) ^ deg
  let msgs ← gen n d
  let i0 ← ProbComp.sampleDyadicIndex Q
  let i1 ← ProbComp.sampleDyadicIndex Q
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (F.coCutStep msgs.1.length d i0 i1 msgs.1 msgs.2))
    (R n input)).run COCutState.init
  return out.2.cap0.elim (F.encode d 0) fun k0 =>
    out.2.cap1.elim (F.encode d 0) fun k1 =>
      if F.isElem (d, k0) && F.isElem (d, k1) then F.coSubWord d k0 k1 else F.encode d 0

private abbrev COCutCaller (F : DecodablePrimeOrderGroupFamily) :=
  (ℕ × F.Desc × List Bool) × (List Bool × List Bool) × (ℕ × ℕ)

private abbrev encCOCutCaller (F : DecodablePrimeOrderGroupFamily) :
    COCutCaller F ↪ List Bool :=
  encProd (encProd encUnary (encProd F.encDesc encBits))
    (encProd (encProd encBits encBits) (encProd encUnary encUnary))

private theorem isPPTOn_coCutStep :
    IsPPTOn (encHandlerCall (encCOCutCaller F) encBool encCOCutState)
      (encProd encBits encCOCutState)
      fun ⟨caller, req, st⟩ =>
        F.coCutStep caller.2.1.1.length caller.1.2.1 caller.2.2.1 caller.2.2.2
          caller.2.1.1 caller.2.1.2 req st := by
  unfold coCutStep
  exact isPPTOn_cond (by fun_prop)
    (isPPTOn_coCutROStep (ComputableInPolyTime.length_bits_comp (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    (F.isPPTOn_coCutOTStep (ComputableInPolyTime.length_bits_comp (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

private theorem isPPTOn_coCutRun {R : ℕ → List Bool → WordOracleComp Bool Bool}
    (hR : IsOraclePPT encBool R) :
    IsPPTOn (encCOCutCaller F) (encProd encBool encCOCutState) fun caller =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (F.coCutStep caller.2.1.1.length caller.1.2.1 caller.2.2.1 caller.2.2.2
            caller.2.1.1 caller.2.1.2))
        (R caller.1.1 (encProd F.encDesc encBits (caller.1.2.1, caller.1.2.2)))).run
        COCutState.init := by
  let growth (caller : COCutCaller F) (w : List Bool) : ℕ :=
    16 * w.length + 20 * caller.2.1.1.length + 64
  have hgrowth_ppt : ComputableInPolyTime (fun p : COCutCaller F × List Bool => growth p.1 p.2)
      (encProd (encCOCutCaller F) encBits) encUnary := by
    dsimp only [growth]
    have hw : ComputableInPolyTime (fun p : COCutCaller F × List Bool => p.2.length)
        (encProd (encCOCutCaller F) encBits) encUnary :=
      ComputableInPolyTime.length_bits_comp (by fun_prop)
    have hm : ComputableInPolyTime (fun p : COCutCaller F × List Bool => p.1.2.1.1.length)
        (encProd (encCOCutCaller F) encBits) encUnary :=
      ComputableInPolyTime.length_bits_comp (by fun_prop)
    fun_prop
  have hgrowth : PolyBounded (fun p => (encProd (encCOCutCaller F) encBits p).length)
      (fun p => growth p.1 p.2) := by
    simpa only [encUnary_apply, List.length_replicate] using hgrowth_ppt.polyBounded_length
  exact hR.run_interpret_preprocess_of_bounded_growth
    (Caller := COCutCaller F) (State := COCutState)
    (input := encCOCutCaller F) (operationEncoding := encBool) (stateEncoding := encCOCutState)
    (handler := fun caller req st =>
      F.coCutStep caller.2.1.1.length caller.1.2.1 caller.2.2.1 caller.2.2.2
        caller.2.1.1 caller.2.1.2 req st)
    (prepare := fun caller => (caller.1.1, encProd F.encDesc encBits (caller.1.2.1, caller.1.2.2)))
    (initial := fun _ => COCutState.init) (growth := growth)
    (by fun_prop) F.isPPTOn_coCutStep (.const COCutState.init) (fun _ _ => True)
    (fun _ => trivial) hgrowth
    (fun caller req st _ _ hx => ⟨trivial, (F.coCutStep_preserve hx).trans (by
      dsimp only [growth]; omega)⟩)

private noncomputable def coCutRunOut (R : ℕ → List Bool → WordOracleComp Bool Bool)
    (caller : COCutCaller F) : ProbComp (List Bool) := do
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (F.coCutStep caller.2.1.1.length caller.1.2.1 caller.2.2.1 caller.2.2.2
        caller.2.1.1 caller.2.1.2))
    (R caller.1.1 (encProd F.encDesc encBits (caller.1.2.1, caller.1.2.2)))).run
      COCutState.init
  return out.2.cap0.elim (F.encode caller.1.2.1 0) fun k0 =>
    out.2.cap1.elim (F.encode caller.1.2.1 0) fun k1 =>
      if F.isElem (caller.1.2.1, k0) && F.isElem (caller.1.2.1, k1) then
        F.coSubWord caller.1.2.1 k0 k1
      else F.encode caller.1.2.1 0

private theorem isPPTOn_coCutRunOut {R : ℕ → List Bool → WordOracleComp Bool Bool}
    (hR : IsOraclePPT encBool R) :
    IsPPTOn (encCOCutCaller F) encBits (F.coCutRunOut R) := by
  unfold coCutRunOut
  exact (F.isPPTOn_coCutRun hR).map_pair (right := encBits)
    (second := fun p => p.2.2.cap0.elim (F.encode p.1.1.2.1 0) fun k0 =>
      p.2.2.cap1.elim (F.encode p.1.1.2.1 0) fun k1 =>
        if F.isElem (p.1.1.2.1, k0) && F.isElem (p.1.1.2.1, k1) then
          F.coSubWord p.1.1.2.1 k0 k1
        else F.encode p.1.1.2.1 0)
    (by fun_prop)

private theorem isPPTOn_coSamplePair
    (QFn : ℕ × F.Desc × List Bool → ℕ)
    (hQ : ComputableInPolyTime QFn (encProd encUnary (encProd F.encDesc encBits)) encUnary) :
    IsPPTOn (encProd (encProd encUnary (encProd F.encDesc encBits)) (encProd encBits encBits))
      (encProd encUnary encUnary)
      (fun q => do
        let i0 ← ProbComp.sampleDyadicIndex (QFn q.1)
        let i1 ← ProbComp.sampleDyadicIndex (QFn q.1)
        pure (i0, i1)) := by
  have hQ0 : ComputableInPolyTime (fun q : (ℕ × F.Desc × List Bool) × (List Bool × List Bool) =>
      QFn q.1)
      (encProd (encProd encUnary (encProd F.encDesc encBits)) (encProd encBits encBits)) encUnary :=
    hQ.comp (ComputableInPolyTime.fst _ _)
  have hQ1 : ComputableInPolyTime (fun p :
      ((ℕ × F.Desc × List Bool) × (List Bool × List Bool)) × ℕ => QFn p.1.1)
      (encProd (encProd (encProd encUnary (encProd F.encDesc encBits)) (encProd encBits encBits))
        encUnary) encUnary :=
    hQ0.comp (ComputableInPolyTime.fst _ _)
  have hi1 := (Probability.isPPTOn_sampleDyadicIndex hQ1).map_pair
    (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))
  exact (Probability.isPPTOn_sampleDyadicIndex hQ0).bind_pair hi1

/-- `coToSqDH` is uniformly strict PPT whenever `gen` and `R` are uniform strict (oracle-)PPT. -/
theorem isPPTOn_coToSqDH
    {gen : ℕ → F.Desc → ProbComp (List Bool × List Bool)}
    (hgen : IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
      fun p => gen p.1 p.2)
    {R : ℕ → List Bool → WordOracleComp Bool Bool} (hR : IsOraclePPT encBool R)
    (c deg : ℕ) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      fun p => F.coToSqDH gen R c deg p.1 p.2.1 p.2.2 := by
  let QFn (p : ℕ × F.Desc × List Bool) : ℕ :=
    c * (p.1 + (encProd F.encDesc encBits (p.2.1, p.2.2)).length + 2) ^ deg
  have hQ : ComputableInPolyTime QFn (encProd encUnary (encProd F.encDesc encBits)) encUnary := by
    have hlen : ComputableInPolyTime
        (fun p : ℕ × F.Desc × List Bool => (encProd F.encDesc encBits (p.2.1, p.2.2)).length)
        (encProd encUnary (encProd F.encDesc encBits)) encUnary :=
      (ComputableInPolyTime.encoding_length (encProd F.encDesc encBits)).comp
        (ComputableInPolyTime.snd _ _)
    dsimp only [QFn]; fun_prop
  have hgen' : IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) (encProd encBits encBits)
      fun p => gen p.1 p.2.1 :=
    hgen.preprocess ((ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
  have hprep : ComputableInPolyTime
      (fun pair : ((ℕ × F.Desc × List Bool) × (List Bool × List Bool)) × (ℕ × ℕ) =>
        ((pair.1.1, (pair.1.2, pair.2)) : COCutCaller F))
      (encProd (encProd (encProd encUnary (encProd F.encDesc encBits)) (encProd encBits encBits))
        (encProd encUnary encUnary))
      (encCOCutCaller F) :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  have hcore := (F.isPPTOn_coCutRunOut hR).preprocess hprep
  have h1 := (F.isPPTOn_coSamplePair QFn hQ).bind_pair hcore
  refine (hgen'.bind_pair h1).congr fun p => congrArg ProbComp.eval ?_
  dsimp only [coToSqDH, coCutRunOut, QFn]
  refine congrArg (gen p.1 p.2.1 >>= ·) (funext fun msgs => ?_)
  rw [bind_assoc]
  refine congrArg (ProbComp.sampleDyadicIndex _ >>= ·) (funext fun i0 => ?_)
  rw [bind_assoc]
  refine congrArg (ProbComp.sampleDyadicIndex _ >>= ·) (funext fun i1 => ?_)
  rw [pure_bind]

private structure COTrackedState where
  sim : COSimState
  step : ℕ
  roSteps : List (List Bool × ℕ)
  otTarget : Option (List Bool × List Bool)

private def coTrackedInit : COTrackedState :=
  ⟨⟨[], false, none, none, false⟩, 0, [], none⟩

private noncomputable def coTrackedHandler (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (req : Bool × List Bool) (st : COTrackedState × Bool) :
    PMF (List Bool × COTrackedState × Bool) :=
  (F.coSimJointHandler msgLen d keys m0 m1 req (st.1.sim, st.2)).map fun (r, sim', b') =>
    if req.1 then
      let rs' := if (coLookup st.1.sim.roCache req.2).isNone then
        (req.2, st.1.step) :: st.1.roSteps else st.1.roSteps
      (r, (⟨sim', st.1.step + 1, rs', st.1.otTarget⟩, b'))
    else
      let ot' := if !st.1.sim.otUsed && F.isElem (d, req.2) then
        some (F.smul (d, ofBits keys.secretKey, req.2),
          F.smul (d, ofBits keys.secretKey, F.coSubWord d req.2 keys.publicKey))
      else st.1.otTarget
      (r, (⟨sim', st.1.step + 1, st.1.roSteps, ot'⟩, b'))

private theorem runWith_query_bind_inl {σ α : Type}
    (h : Bool × List Bool → σ → PMF (List Bool × σ)) (m : ℕ)
    (k : (probOracleSpec (fun _ : Bool × List Bool => List Bool) (Sum.inl m)) →
      WordOracleComp Bool α)
    (st : σ) :
    ProbOracleComp.runWith h (OracleComp.query (Sum.inl m) >>= k) st =
      (ProbComp.eval (ProbComp.unifFin m)).bind fun x =>
        ProbOracleComp.runWith h (k x) st := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.run_interpret_query, OracleComp.sumHandler_inl]
  simp only [StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind]
  rw [ProbComp.eval_unifFin]
  rfl

private theorem runWith_query_bind_inr {σ α : Type}
    (h : Bool × List Bool → σ → PMF (List Bool × σ)) (req : Bool × List Bool)
    (k : (probOracleSpec (fun _ : Bool × List Bool => List Bool) (Sum.inr req)) →
      WordOracleComp Bool α)
    (st : σ) :
    ProbOracleComp.runWith h (OracleComp.query (Sum.inr req) >>= k) st =
      (h req st).bind fun x => ProbOracleComp.runWith h (k x.1) x.2 := by
  rw [ProbOracleComp.runWith_bind,
    show OracleComp.query (Sum.inr req) = ProbOracleComp.query req from rfl,
    ProbOracleComp.runWith_query]

private theorem runWith_coTrackedHandler_map {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} {α : Type} (prog : WordOracleComp Bool α) (st : COTrackedState × Bool) :
    (ProbOracleComp.runWith (F.coTrackedHandler msgLen d keys m0 m1) prog st).map
        (fun (r, s') => (r, (s'.1.sim, s'.2))) =
      ProbOracleComp.runWith (F.coSimJointHandler msgLen d keys m0 m1) prog
        (st.1.sim, st.2) := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    simp [ProbOracleComp.runWith_pure, PMF.pure_map]
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl m =>
      rw [runWith_query_bind_inl (k := k), runWith_query_bind_inl (k := k), PMF.map_bind]
      exact PMF.bind_congr_on_support _ _ _ fun x _ => ih x st
    | inr req =>
      rw [runWith_query_bind_inr, runWith_query_bind_inr, PMF.map_bind]
      simp only [coTrackedHandler, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
      by_cases hq : req.1 <;> simpa [hq] using ih x.1 (⟨x.2.1, _, _, _⟩, x.2.2)

private theorem coLookup_isSome_iff_mem_map_fst (cache : List (List Bool × List Bool))
    (w : List Bool) : (coLookup cache w).isSome = true ↔ w ∈ cache.map Prod.fst := by
  induction cache with
  | nil => simp [coLookup]
  | cons hd tl ih =>
    by_cases heq : hd.1 = w
    · simp [coLookup, heq]
    · simp [coLookup, beq_false_of_ne heq, Ne.symm heq]

private theorem coLookup_none_iff_not_mem_map_fst (cache : List (List Bool × List Bool))
    (w : List Bool) : coLookup cache w = none ↔ w ∉ cache.map Prod.fst := by
  rw [← Option.not_isSome_iff_eq_none, Bool.not_eq_true, ← Bool.not_eq_true,
    coLookup_isSome_iff_mem_map_fst]

private def coTrackedInv (msgLen : ℕ) (d : F.Desc) (a : ZMod (F.order d))
    (st : COTrackedState × Bool) : Prop :=
  coSimInv msgLen (st.1.sim, st.2) ∧
  (∀ e ∈ st.1.roSteps, e.2 < st.1.step) ∧
  st.1.roSteps.map Prod.fst = st.1.sim.roCache.map Prod.fst ∧
  (st.1.roSteps.map Prod.fst).Nodup ∧
  (∀ e1 ∈ st.1.roSteps, ∀ e2 ∈ st.1.roSteps, e1.2 = e2.2 → e1 = e2) ∧
  (st.1.sim.otUsed = false → st.1.otTarget = none) ∧
  (st.1.sim.otQueried = true → st.1.sim.pend0 = none ∨ st.1.sim.pend1 = none) ∧
  (∀ k0 k1, st.1.otTarget = some (k0, k1) →
    st.1.sim.otUsed = true ∧ k0 ≠ k1 ∧ F.isElem (d, k0) = true ∧ F.isElem (d, k1) = true ∧
    F.coSubWord d k0 k1 = F.encode d ((a * a) • F.generator d) ∧
    (∀ p, st.1.sim.pend0 = some p → p.1 = k0) ∧
    (∀ p, st.1.sim.pend1 = some p → p.1 = k1) ∧
    (st.1.sim.pend0 = none → (coLookup st.1.sim.roCache k0).isSome = true) ∧
    (st.1.sim.pend1 = none → (coLookup st.1.sim.roCache k1).isSome = true)) ∧
  (st.1.sim.otUsed = true → st.1.otTarget = none →
    st.1.sim.pend0 = none ∧ st.1.sim.pend1 = none ∧ st.1.sim.otQueried = false) ∧
  (st.1.sim.otQueried = false →
    (∀ p, st.1.sim.pend0 = some p → coLookup st.1.sim.roCache p.1 = none) ∧
    (∀ p, st.1.sim.pend1 = some p → coLookup st.1.sim.roCache p.1 = none))

private theorem coTrackedInv_init (msgLen : ℕ) (d : F.Desc) (a : ZMod (F.order d)) :
    F.coTrackedInv msgLen d a (coTrackedInit, false) := by
  refine ⟨⟨by simp [coTrackedInit], by simp [coTrackedInit], by simp [coTrackedInit],
    by simp [coTrackedInit], by simp [coTrackedInit], rfl⟩, ?_⟩
  simp [coTrackedInit]

private theorem coSubWord_coSenderKey_eq {d : F.Desc} {a : ZMod (F.order d)} (ha : a ≠ 0)
    {w : List Bool} (his : F.isElem (d, w) = true) :
    let k0 := F.smul (d, a.val, w)
    let k1 := F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d)))
    k0 ≠ k1 ∧ F.isElem (d, k0) = true ∧ F.isElem (d, k1) = true ∧
      F.coSubWord d k0 k1 = F.encode d ((a * a) • F.generator d) := by
  obtain ⟨B, _, hB⟩ := F.exists_decode_eq_some_of_isElem his
  subst hB
  have hk0 : F.smul (d, a.val, F.encode d B) = F.encode d (a • B) := by
    simp [F.smul_encode]
  have hk1 : F.smul (d, a.val, F.coSubWord d (F.encode d B) (F.encode d (a • F.generator d))) =
      F.encode d (a • (B - a • F.generator d)) := by
    simp [F.coSubWord_encode, F.smul_encode]
  refine ⟨F.coSenderKey_ne_of_ne_zero d ha his, ?_, ?_, ?_⟩
  · simp [hk0, F.isElem_encode]
  · simp [hk1, F.isElem_encode]
  · rw [hk0, hk1, F.coSubWord_encode]
    simp only [smul_sub, sub_sub_cancel, mul_smul]

private theorem coSimROStep_none_cases {msgLen : ℕ} {m0 m1 w : List Bool} {s : COSimState}
    {b : Bool} (hl : coLookup s.roCache w = none) {r : List Bool} {sim' : COSimState}
    {b' : Bool}
    (hr : ((r, sim'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROStep msgLen w s) b).support) :
    (sim' = ⟨(w, r) :: s.roCache, s.otUsed, s.pend0, s.pend1, s.otQueried⟩ ∧
        ((s.otUsed && !s.otQueried) = false ∨
          ((∀ p0, s.pend0 = some p0 → w ≠ p0.1) ∧
            (∀ p1, s.pend1 = some p1 → w ≠ p1.1)))) ∨
      (∃ p0, s.pend0 = some p0 ∧ w = p0.1 ∧ s.otUsed = true ∧
        sim' = ⟨(w, r) :: s.roCache, true, none, s.pend1, true⟩) ∨
      (∃ p1, s.pend1 = some p1 ∧ w = p1.1 ∧ s.otUsed = true ∧
        sim' = ⟨(w, r) :: s.roCache, true, s.pend0, none, true⟩) := by
  have hfresh (hm : ((r, sim'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (coSimROFresh msgLen w s) b).support) :
      sim' = ⟨(w, r) :: s.roCache, s.otUsed, s.pend0, s.pend1, s.otQueried⟩ := by
    simp only [coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
      PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hm
    rcases hm with ⟨ans, _, hae⟩; cases hae; rfl
  have hpend (c : Bool) (ct : List Bool) (p0 p1 : Option (List Bool × List Bool))
      (hm : ((r, sim'), b') ∈
        (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
          (coSimROQueryPend msgLen w s c ct p0 p1) b).support) :
      sim' = ⟨(w, r) :: s.roCache, s.otUsed, p0, p1, true⟩ := by
    cases b <;>
      simp only [coSimROQueryPend, simQueryOT, coIdealOTHandler, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
        PMF.support_pure, Set.mem_singleton_iff] at hm <;> cases hm <;> rfl
  have hp0 : s.pend0 = none ∨ ∃ p0, s.pend0 = some p0 := by cases s.pend0 <;> simp
  have hp1 : s.pend1 = none ∨ ∃ p1, s.pend1 = some p1 := by cases s.pend1 <;> simp
  unfold coSimROStep at hr; simp only [hl, Option.elim_none] at hr
  by_cases hcond : s.otUsed && !s.otQueried
  · simp only [hcond, ↓reduceIte] at hr
    have hu : s.otUsed = true := ((Bool.and_eq_true _ _).mp hcond).1
    rcases hp0 with h0 | ⟨p0, h0⟩ <;> simp only [h0, Option.elim_none, Option.elim_some] at hr
    · rcases hp1 with h1 | ⟨p1, h1⟩ <;> simp only [h1, Option.elim_none, Option.elim_some] at hr
      · exact Or.inl ⟨hfresh hr, Or.inr ⟨fun _ h => by simp [h0] at h,
          fun _ h => by simp [h1] at h⟩⟩
      · split_ifs at hr with hw
        · exact Or.inr (Or.inr ⟨p1, h1, beq_iff_eq.mp hw, hu, by
            simpa [hu, h0] using hpend true p1.2 none none hr⟩)
        · exact Or.inl ⟨hfresh hr, Or.inr ⟨fun _ h => by simp [h0] at h,
            fun q hq => by
              rw [h1, Option.some.injEq] at hq; subst hq
              intro heq; simp [heq] at hw⟩⟩
    · split_ifs at hr with hw
      · exact Or.inr (Or.inl ⟨p0, h0, beq_iff_eq.mp hw, hu, by
          simpa [hu] using hpend false p0.2 none s.pend1 hr⟩)
      · rcases hp1 with h1 | ⟨p1, h1⟩ <;> simp only [h1, Option.elim_none, Option.elim_some] at hr
        · exact Or.inl ⟨hfresh hr, Or.inr ⟨fun q hq => by
              rw [h0, Option.some.injEq] at hq; subst hq; intro heq; simp [heq] at hw,
            fun _ h => by simp [h1] at h⟩⟩
        · split_ifs at hr with hw1
          · exact Or.inr (Or.inr ⟨p1, h1, beq_iff_eq.mp hw1, hu, by
              simpa [hu, h0] using hpend true p1.2 (some p0) none hr⟩)
          · exact Or.inl ⟨hfresh hr, Or.inr ⟨fun q hq => by
                rw [h0, Option.some.injEq] at hq; subst hq; intro heq; simp [heq] at hw,
              fun q hq => by
                rw [h1, Option.some.injEq] at hq; subst hq; intro heq; simp [heq] at hw1⟩⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hr
    exact Or.inl ⟨hfresh hr, Or.inl (Bool.eq_false_iff.mpr hcond)⟩

private theorem coTrackedHandler_inv_ro_none_pend {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} {m0 m1 w : List Bool} {st : COTrackedState × Bool}
    (hst : F.coTrackedInv msgLen d a st) (hl : coLookup st.1.sim.roCache w = none)
    {r : List Bool} {sim' : COSimState} {b' : Bool}
    (hmem : (r, sim', b') ∈
      (F.coSimJointHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w)
        (st.1.sim, st.2)).support) :
    sim'.roCache.map Prod.fst = w :: st.1.sim.roCache.map Prod.fst ∧
      (sim'.otQueried = true → sim'.pend0 = none ∨ sim'.pend1 = none) ∧
      (∀ k0 k1, st.1.otTarget = some (k0, k1) →
        sim'.otUsed = true ∧ (∀ p, sim'.pend0 = some p → p.1 = k0) ∧
        (∀ p, sim'.pend1 = some p → p.1 = k1) ∧
        (sim'.pend0 = none → (coLookup sim'.roCache k0).isSome = true) ∧
        (sim'.pend1 = none → (coLookup sim'.roCache k1).isSome = true)) ∧
      (sim'.otUsed = true → st.1.otTarget = none →
        sim'.pend0 = none ∧ sim'.pend1 = none ∧ sim'.otQueried = false) ∧
      (sim'.otQueried = false →
        (∀ p, sim'.pend0 = some p → coLookup sim'.roCache p.1 = none) ∧
        (∀ p, sim'.pend1 = some p → coLookup sim'.roCache p.1 = none)) := by
  rcases hst with ⟨hsim, _, _, _, _, _, hoq, htar, hnone, hpn⟩
  unfold coSimJointHandler coSimStep at hmem
  simp only [↓reduceIte, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨⟨_, _⟩, _⟩, hr, he⟩; cases he
  rcases coSimROStep_none_cases hl hr with
      ⟨rfl, hfr⟩ | ⟨p0, hp0, rfl, hu, rfl⟩ | ⟨p1, hp1, rfl, hu, rfl⟩
  · refine ⟨rfl, hoq, fun k0 k1 ht => ?_, fun hu => hnone hu, fun hqf => ?_⟩
    · obtain ⟨hu', _, _, _, _, fp0, fp1, fc0, fc1⟩ := htar k0 k1 ht
      refine ⟨hu', fp0, fp1, fun hn0 => ?_, fun hn1 => ?_⟩
      · have := fc0 hn0; simp only [coLookup_isSome_iff_mem_map_fst] at this ⊢; simp [this]
      · have := fc1 hn1; simp only [coLookup_isSome_iff_mem_map_fst] at this ⊢; simp [this]
    · rcases hfr with hcond | ⟨hne0, hne1⟩
      · have huf : st.1.sim.otUsed = false := by cases h' : st.1.sim.otUsed <;> simp_all
        exact ⟨fun p hp => False.elim (by rw [(hsim.2.2.2.2.1 huf).1] at hp; cases hp),
          fun p hp => False.elim (by rw [(hsim.2.2.2.2.1 huf).2.1] at hp; cases hp)⟩
      · refine ⟨fun p hp => ?_, fun p hp => ?_⟩
        · rw [coLookup_cons, Function.update_of_ne (hne0 p hp).symm]
          exact (hpn hqf).1 p hp
        · rw [coLookup_cons, Function.update_of_ne (hne1 p hp).symm]
          exact (hpn hqf).2 p hp
  · refine ⟨rfl, fun _ => Or.inl rfl, fun k0 k1 ht => ?_, (fun _ hnt => by
      have ⟨hn0, _⟩ := hnone hu hnt; rw [hn0] at hp0; cases hp0), by simp⟩
    obtain ⟨hu', _, _, _, _, fp0, fp1, fc0, fc1⟩ := htar k0 k1 ht
    have hk0 : p0.1 = k0 := fp0 _ hp0
    refine ⟨rfl, by simp, fp1, fun _ => by
      simp [coLookup_isSome_iff_mem_map_fst, hk0], fun hn1 => ?_⟩
    have := fc1 hn1; simp only [coLookup_isSome_iff_mem_map_fst] at this ⊢; simp [this]
  · refine ⟨rfl, fun _ => Or.inr rfl, fun k0 k1 ht => ?_, (fun _ hnt => by
      have ⟨_, hn1, _⟩ := hnone hu hnt; rw [hn1] at hp1; cases hp1), by simp⟩
    obtain ⟨hu', _, _, _, _, fp0, fp1, fc0, fc1⟩ := htar k0 k1 ht
    have hk1 : p1.1 = k1 := fp1 _ hp1
    refine ⟨rfl, fp0, by simp, fun hn0 => ?_, fun _ => by
      simp [coLookup_isSome_iff_mem_map_fst, hk1]⟩
    have := fc0 hn0; simp only [coLookup_isSome_iff_mem_map_fst] at this ⊢; simp [this]

private theorem coTrackedHandler_inv_ro {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 w : List Bool} {st : COTrackedState × Bool}
    (hst : F.coTrackedInv msgLen d a st) {r : List Bool} {st' : COTrackedState × Bool}
    (hmem : (r, st') ∈
      (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st).support) :
    F.coTrackedInv msgLen d a st' := by
  simp only [coTrackedHandler, ↓reduceIte, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨r0, sim', b'⟩, hjoin, he⟩; cases he
  have hsim' := F.coSimJointHandler_inv_preserve ha (true, w) (st.1.sim, st.2) hst.1
    r0 (sim', b') hjoin
  rcases hst with ⟨hsim, hlt, hmap, hnd, huniq, hot, hoq, htar, hnone, hpn⟩
  cases hl : coLookup st.1.sim.roCache w with
  | some ans =>
    unfold coSimJointHandler coSimStep coSimROStep at hjoin
    simp only [↓reduceIte, hl, Option.elim_some, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.mem_support_pure_iff] at hjoin
    cases hjoin
    refine ⟨hsim', fun e he => Nat.lt_succ_of_lt (hlt e he), by simpa [hl] using hmap,
      by simpa [hl] using hnd, by simpa [hl] using huniq, hot, hoq, htar, hnone, hpn⟩
  | none =>
    have hnotin : w ∉ st.1.roSteps.map Prod.fst := by
      rw [hmap]; exact (coLookup_none_iff_not_mem_map_fst _ _).mp hl
    have hinv_ro := F.coTrackedHandler_inv_ro_none_pend
      ⟨hsim, hlt, hmap, hnd, huniq, hot, hoq, htar, hnone, hpn⟩ hl hjoin
    rcases hinv_ro with ⟨hmap', hoq', htar', hnone', hpn'⟩
    have hu' : sim'.otUsed = st.1.sim.otUsed := by
      unfold coSimJointHandler coSimStep at hjoin
      simp only [↓reduceIte, PMF.mem_support_map_iff] at hjoin
      rcases hjoin with ⟨⟨⟨_, _⟩, _⟩, hr, he⟩; cases he
      exact coSimROStep_otUsed_eq hr
    refine ⟨hsim', fun e he => ?_, by simpa [hmap] using hmap'.symm,
      by simp [hnotin, hnd], fun e1 he1 e2 he2 heq => ?_, fun h => hot (hu'.symm.trans h),
      hoq', fun k0 k1 ht => ?_, hnone', hpn'⟩
    · simp only [Option.isNone_none, ↓reduceIte, List.mem_cons] at he
      rcases he with rfl | he'
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hlt e he')
    · simp only [Option.isNone_none, ↓reduceIte, List.mem_cons] at he1 he2
      rcases he1 with rfl | he1' <;> rcases he2 with rfl | he2'
      · rfl
      · exact absurd heq (hlt e2 he2').ne'
      · exact absurd heq (hlt e1 he1').ne
      · exact huniq e1 he1' e2 he2' heq
    · obtain ⟨_, hne, he0, he1, hsub, _⟩ := htar k0 k1 ht
      obtain ⟨hu0, fp0, fp1, fc0, fc1⟩ := htar' k0 k1 ht
      exact ⟨hu0, hne, he0, he1, hsub, fp0, fp1, fc0, fc1⟩

private theorem coSimOTStep_active_pend {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    {m0 m1 w : List Bool} {s : COSimState} (huf : s.otUsed = false)
    (his : F.isElem (d, w) = true) {r : List Bool} {sim' : COSimState} {b' : Bool}
    (hr : ((r, sim'), b') ∈
      (ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (F.coSimOTStep msgLen d (F.coKeysOfExp d a) w s) false).support) :
    let k0 := F.smul (d, a.val, w)
    let k1 := F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d)))
    sim'.roCache = s.roCache ∧ sim'.otUsed = true ∧
      (sim'.otQueried = true → sim'.pend0 = none ∨ sim'.pend1 = none) ∧
      (∀ p, sim'.pend0 = some p → p.1 = k0) ∧ (∀ p, sim'.pend1 = some p → p.1 = k1) ∧
      (sim'.pend0 = none → (coLookup sim'.roCache k0).isSome = true) ∧
      (sim'.pend1 = none → (coLookup sim'.roCache k1).isSome = true) ∧
      (sim'.otQueried = false →
        (∀ p, sim'.pend0 = some p → coLookup sim'.roCache p.1 = none) ∧
        (∀ p, sim'.pend1 = some p → coLookup sim'.roCache p.1 = none)) := by
  have hk0_eq : F.smul (d, ofBits (F.coKeysOfExp d a).secretKey, w) = F.smul (d, a.val, w) := by
    simp [coKeysOfExp, encNat_apply, ofBits_bits]
  have hk1_eq : F.smul (d, ofBits (F.coKeysOfExp d a).secretKey,
      F.coSubWord d w (F.coKeysOfExp d a).publicKey) =
      F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d))) := by
    simp [coKeysOfExp, encNat_apply, ofBits_bits]
  unfold coSimOTStep at hr
  simp only [huf, Bool.false_eq_true, ↓reduceIte, his, hk0_eq, hk1_eq] at hr
  cases hl0 : coLookup s.roCache (F.smul (d, a.val, w)) <;>
    cases hl1 : coLookup s.roCache
      (F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d)))) <;>
    simp only [hl0, hl1, Option.elim_none, Option.elim_some] at hr
  · simp only [coSimOTFresh, liftSampleBits, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
      PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hr
    rcases hr with ⟨_, _, _, _, hr'⟩; cases hr'
    exact ⟨rfl, rfl, by simp, by simp, by simp, by simp, by simp,
      fun _ => ⟨fun p hp => by simp only [Option.some.injEq] at hp; subst hp; exact hl0,
        fun p hp => by simp only [Option.some.injEq] at hp; subst hp; exact hl1⟩⟩
  · simp only [coSimOTPend, simQueryOT, coIdealOTHandler, liftSampleBits,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
      PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hr
    rcases hr with ⟨_, _, hr'⟩; cases hr'
    exact ⟨rfl, rfl, fun _ => Or.inr rfl, by simp, by simp, by simp, fun _ => by simp [hl1],
      by simp⟩
  · simp only [coSimOTPend, simQueryOT, coIdealOTHandler, liftSampleBits,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
      PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hr
    rcases hr with ⟨_, _, hr'⟩; cases hr'
    exact ⟨rfl, rfl, fun _ => Or.inl rfl, by simp, by simp, fun _ => by simp [hl0], by simp,
      by simp⟩
  · simp only [coSimOTBothCached, simQueryOT, coIdealOTHandler, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
      PMF.mem_support_pure_iff] at hr
    cases hr
    exact ⟨rfl, rfl, fun _ => Or.inl rfl, by simp, by simp,
      fun _ => by simp [hl0], fun _ => by simp [hl1], by simp⟩

private theorem coTrackedHandler_inv_ot {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 w : List Bool} {st : COTrackedState × Bool}
    (hst : F.coTrackedInv msgLen d a st) {r : List Bool} {st' : COTrackedState × Bool}
    (hmem : (r, st') ∈
      (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st).support) :
    F.coTrackedInv msgLen d a st' := by
  simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨r0, sim', b'⟩, hjoin, he⟩; cases he
  have hsim' := F.coSimJointHandler_inv_preserve ha (false, w) (st.1.sim, st.2) hst.1
    r0 (sim', b') hjoin
  rcases hst with ⟨⟨_, _, _, _, hotSim, hoqSt⟩, hlt, hmap, hnd, huniq, hot, hoq, htar, hnone, hpn⟩
  by_cases hu : st.1.sim.otUsed = true
  · unfold coSimJointHandler coSimStep coSimOTStep at hjoin
    simp only [Bool.false_eq_true, ↓reduceIte, hu, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.mem_support_pure_iff] at hjoin
    cases hjoin
    refine ⟨hsim', fun e he => Nat.lt_succ_of_lt (hlt e he), by simpa [hu] using hmap,
      by simpa [hu] using hnd, by simpa [hu] using huniq, fun h => by simp [hu] at h,
      hoq, by simpa [hu] using htar, by simpa [hu] using hnone, by simpa [hu] using hpn⟩
  · have huf : st.1.sim.otUsed = false := Bool.eq_false_iff.mpr hu
    have hoq0 : st.2 = false := hoqSt.symm.trans (hotSim huf).2.2
    by_cases his : F.isElem (d, w) = true
    · obtain ⟨hne, he0, he1, hsub⟩ := F.coSubWord_coSenderKey_eq ha his
      unfold coSimJointHandler coSimStep at hjoin
      rw [hoq0] at hjoin
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hjoin
      rcases hjoin with ⟨⟨⟨_, _⟩, _⟩, hr, he⟩; cases he
      obtain ⟨hrc, hu', hoq', fp0, fp1, fc0, fc1, hpn'⟩ := F.coSimOTStep_active_pend huf his hr
      refine ⟨hsim', fun e he => Nat.lt_succ_of_lt (hlt e he), by simpa [hrc] using hmap,
        hnd, huniq, by simp [huf, his, hu'],
        hoq', fun k0 k1 ht => ?_, by simp [huf, his], hpn'⟩
      simp only [huf, Bool.not_false, his, Bool.and_self, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩
      simp only [coKeysOfExp, encNat_apply, ofBits_bits] at fp0 fp1 fc0 fc1 ⊢
      exact ⟨hu', hne, he0, he1, hsub, fp0, fp1, fc0, fc1⟩
    · have hisf : F.isElem (d, w) = false := Bool.eq_false_iff.mpr his
      unfold coSimJointHandler coSimStep coSimOTStep at hjoin
      simp only [Bool.false_eq_true, ↓reduceIte, huf, hisf, ProbOracleComp.runWith_pure,
        PMF.pure_map, PMF.mem_support_pure_iff] at hjoin
      cases hjoin
      refine ⟨hsim', fun e he => Nat.lt_succ_of_lt (hlt e he), hmap,
        hnd, huniq, by simp, by simp, fun _ _ ht => by simp [huf, hisf, hot huf] at ht,
        fun _ _ => ⟨rfl, rfl, (hotSim huf).2.2⟩,
        fun _ => ⟨fun _ hp => False.elim (by cases hp), fun _ hp => False.elim (by cases hp)⟩⟩

private theorem coTrackedHandler_inv_preserve {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} (q : Bool × List Bool) {st : COTrackedState × Bool}
    (hst : F.coTrackedInv msgLen d a st) {r : List Bool} {st' : COTrackedState × Bool}
    (hmem : (r, st') ∈
      (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 q st).support) :
    F.coTrackedInv msgLen d a st' := by
  rcases q with ⟨b, w⟩; cases b
  · exact F.coTrackedHandler_inv_ot ha hst hmem
  · exact F.coTrackedHandler_inv_ro ha hst hmem

private theorem roSteps_fst_inj {l : List (List Bool × ℕ)} (hnd : (l.map Prod.fst).Nodup)
    {e1 e2 : List Bool × ℕ} (h1 : e1 ∈ l) (h2 : e2 ∈ l) (heq : e1.1 = e2.1) :
    e1 = e2 := by
  induction l with
  | nil => cases h1
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;>
      rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd ⟨e2, h2', heq.symm⟩ hnd.1
    · exact absurd ⟨e1, h1', heq⟩ hnd.1
    · exact ih hnd.2 h1' h2'

private def coPairOk (idx0 idx1 : ℕ) (t : COTrackedState) : Prop :=
  idx0 ≠ idx1 ∧
  ∀ k0 k1, t.otTarget = some (k0, k1) →
    (∀ e ∈ t.roSteps, e.2 = idx0 → e.1 = k0) ∧
    (∀ e ∈ t.roSteps, e.2 = idx1 → e.1 = k1) ∧
    (∀ e ∈ t.roSteps, e.1 = k0 → e.2 = idx0) ∧
    (∀ e ∈ t.roSteps, e.1 = k1 → e.2 = idx1)

private theorem coTrackedHandler_antiMono {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    {m0 m1 : List Bool} {idx0 idx1 : ℕ} (q : Bool × List Bool) {st : COTrackedState × Bool}
    (hst : F.coTrackedInv msgLen d a st) {r : List Bool} {st' : COTrackedState × Bool}
    (hmem : (r, st') ∈
      (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 q st).support)
    (hok : coPairOk idx0 idx1 st'.1) : coPairOk idx0 idx1 st.1 := by
  rcases hok with ⟨hne, hok'⟩
  refine ⟨hne, fun k0 k1 ht => ?_⟩
  rcases q with ⟨b, w⟩; cases b
  · simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨_, sim', _⟩, _, he⟩; cases he
    have hu : st.1.sim.otUsed = true := by
      by_contra huf; rw [hst.2.2.2.2.2.1 (Bool.eq_false_iff.mpr huf)] at ht; cases ht
    have ht' : (if !st.1.sim.otUsed && F.isElem (d, w) then
        some (F.smul (d, ofBits (F.coKeysOfExp d a).secretKey, w),
          F.smul (d, ofBits (F.coKeysOfExp d a).secretKey,
            F.coSubWord d w (F.coKeysOfExp d a).publicKey)) else st.1.otTarget) =
        some (k0, k1) := by simpa [hu] using ht
    simpa using hok' k0 k1 ht'
  · simp only [coTrackedHandler, ↓reduceIte, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨_, _, _⟩, _, he⟩; cases he
    obtain ⟨f0, f1, f2, f3⟩ := hok' k0 k1 ht
    have hsub : ∀ e ∈ st.1.roSteps,
        e ∈ if (coLookup st.1.sim.roCache w).isNone then (w, st.1.step) :: st.1.roSteps
          else st.1.roSteps := fun e he => by split_ifs <;> simp [he]
    exact ⟨fun e he => f0 e (hsub e he), fun e he => f1 e (hsub e he),
      fun e he => f2 e (hsub e he), fun e he => f3 e (hsub e he)⟩

private theorem runWith_coTracked_inv_and_antiMono {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 : List Bool} {idx0 idx1 : ℕ}
    {α : Type} (prog : WordOracleComp Bool α) {st : COTrackedState × Bool}
    (hst : F.coTrackedInv msgLen d a st) {r : α} {st' : COTrackedState × Bool}
    (hmem : (r, st') ∈
      (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog st).support) :
    F.coTrackedInv msgLen d a st' ∧
      (coPairOk idx0 idx1 st'.1 → coPairOk idx0 idx1 st.1) := by
  induction prog using OracleComp.induction generalizing st with
  | pure x =>
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hmem
    cases hmem; exact ⟨hst, id⟩
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hmem
    cases q with
    | inl m =>
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_eq_run_interpret,
        OracleComp.run_interpret_query, OracleComp.sumHandler_inl] at hmem
      simp only [StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨x, _, hx⟩
      exact ih x hst hx
    | inr req =>
      rw [ProbOracleComp.runWith_bind,
        show OracleComp.query (Sum.inr req) = ProbOracleComp.query req from rfl,
        ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨r0, st0⟩, hr0, hrest⟩
      obtain ⟨hinv', hanti⟩ := ih r0 (F.coTrackedHandler_inv_preserve ha req hst hr0) hrest
      exact ⟨hinv', fun hok => F.coTrackedHandler_antiMono req hst hr0 (hanti hok)⟩

private theorem coBad_exists_pair {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    {st : COTrackedState × Bool} (hst : F.coTrackedInv msgLen d a st)
    (hbad : coBad st.1.sim) :
    ∃ k0 k1 idx0 idx1, idx0 < st.1.step ∧ idx1 < st.1.step ∧
      st.1.otTarget = some (k0, k1) ∧
      F.isElem (d, k0) = true ∧ F.isElem (d, k1) = true ∧
      F.coSubWord d k0 k1 = F.encode d ((a * a) • F.generator d) ∧
      (k0, idx0) ∈ st.1.roSteps ∧ (k1, idx1) ∈ st.1.roSteps ∧
      coPairOk idx0 idx1 st.1 := by
  rcases hst with ⟨_, hlt, hmap, hnd, huniq, _, hoq, htar, hnone, hpn⟩
  rcases hbad with ⟨hu, hdisj⟩
  obtain ⟨k0, k1, ht⟩ : ∃ k0 k1, st.1.otTarget = some (k0, k1) := by
    cases ht : st.1.otTarget with
    | some p => exact ⟨p.1, p.2, rfl⟩
    | none =>
      have ⟨hn0, hn1, hqf⟩ := hnone hu ht
      rcases hdisj with ⟨_, _, hqt⟩ | ⟨p0, hp0, _⟩ | ⟨p1, hp1, _⟩ <;> simp_all
  obtain ⟨_, hne, he0, he1, hsub, fp0, fp1, fc0, fc1⟩ := htar k0 k1 ht
  have ⟨hc0, hc1⟩ : (coLookup st.1.sim.roCache k0).isSome = true ∧
      (coLookup st.1.sim.roCache k1).isSome = true := by
    rcases hdisj with ⟨hp0, hp1, _⟩ | ⟨p0, hp0, hmem0⟩ | ⟨p1, hp1, hmem1⟩
    · exact ⟨fc0 hp0, fc1 hp1⟩
    · have hqt : st.1.sim.otQueried = true := Bool.eq_true_of_not_eq_false fun hqf => by
        rw [(hpn hqf).1 p0 hp0] at hmem0; cases hmem0
      have hp1n : st.1.sim.pend1 = none := (hoq hqt).resolve_left (by simp [hp0])
      exact ⟨by simpa [fp0 p0 hp0] using hmem0, fc1 hp1n⟩
    · have hqt : st.1.sim.otQueried = true := Bool.eq_true_of_not_eq_false fun hqf => by
        rw [(hpn hqf).2 p1 hp1] at hmem1; cases hmem1
      have hp0n : st.1.sim.pend0 = none := (hoq hqt).resolve_right (by simp [hp1])
      exact ⟨fc0 hp0n, by simpa [fp1 p1 hp1] using hmem1⟩
  rw [coLookup_isSome_iff_mem_map_fst, ← hmap, List.mem_map] at hc0 hc1
  rcases hc0 with ⟨e0, he0m, hk0e⟩; rcases hc1 with ⟨e1, he1m, hk1e⟩
  have hneIdx : e0.2 ≠ e1.2 := fun heq => hne (hk0e.symm.trans (congrArg Prod.fst
    (huniq e0 he0m e1 he1m heq) |>.trans hk1e))
  refine ⟨k0, k1, e0.2, e1.2, hlt e0 he0m, hlt e1 he1m, ht, he0, he1, hsub,
    by cases e0; simpa using hk0e ▸ he0m, by cases e1; simpa using hk1e ▸ he1m, hneIdx,
    fun k0' k1' ht' => ?_⟩
  rw [ht, Option.some.injEq, Prod.mk.injEq] at ht'; rcases ht' with ⟨rfl, rfl⟩
  exact ⟨fun e he h => hk0e ▸ congrArg Prod.fst (huniq e he e0 he0m h),
    fun e he h => hk1e ▸ congrArg Prod.fst (huniq e he e1 he1m h),
    fun e he h => congrArg Prod.snd (roSteps_fst_inj hnd he he0m (h.trans hk0e.symm)),
    fun e he h => congrArg Prod.snd (roSteps_fst_inj hnd he he1m (h.trans hk1e.symm))⟩

private theorem coTracked_step_le {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} {α : Type} {prog : WordOracleComp Bool α} {Q : ℕ}
    (hQ : prog.IsQueryBounded Q) {st : COTrackedState × Bool} {r : α}
    {st' : COTrackedState × Bool}
    (hmem : (r, st') ∈
      (ProbOracleComp.runWith (F.coTrackedHandler msgLen d keys m0 m1) prog st).support) :
    st'.1.step ≤ st.1.step + Q := by
  induction hQ generalizing st r st' with
  | pure a n =>
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hmem
    cases hmem; exact Nat.le_add_right _ _
  | liftBind q cont n hq ih =>
    cases q with
    | inl m =>
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_eq_run_interpret,
        OracleComp.run_interpret_query, OracleComp.sumHandler_inl] at hmem
      simp only [StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨x, _, hx⟩
      exact (ih x hx).trans (by simp)
    | inr req =>
      rw [ProbOracleComp.runWith_bind,
        show OracleComp.query (Sum.inr req) = ProbOracleComp.query req from rfl,
        ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨r0, st0⟩, hr0, hrest⟩
      have hstep0 : st0.1.step = st.1.step + 1 := by
        rcases req with ⟨b, w⟩; cases b
        · simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte,
            PMF.mem_support_map_iff] at hr0
          rcases hr0 with ⟨⟨_, _, _⟩, _, he⟩; cases he; rfl
        · simp only [coTrackedHandler, ↓reduceIte, PMF.mem_support_map_iff] at hr0
          rcases hr0 with ⟨⟨_, _, _⟩, _, he⟩; cases he; rfl
      have hle := ih r0 hrest
      simp only [Sum.elim_inr] at hq hle ⊢
      omega

private def coCutMatch (idx0 idx1 : ℕ) (t : COTrackedState × Bool) (c : COCutState) : Prop :=
  c.step = t.1.step ∧
  c.roCache = t.1.sim.roCache ∧
  c.otUsed = t.1.sim.otUsed ∧
  c.otQueried = t.1.sim.otQueried ∧
  (t.1.sim.otQueried = false →
    c.ct0 = t.1.sim.pend0.map Prod.snd ∧ c.ct1 = t.1.sim.pend1.map Prod.snd) ∧
  (∀ w0, (w0, idx0) ∈ t.1.roSteps → c.cap0 = some w0) ∧
  (∀ w1, (w1, idx1) ∈ t.1.roSteps → c.cap1 = some w1) ∧
  (t.1.sim.otUsed = false →
    (∀ w0, (w0, idx0) ∈ t.1.roSteps → c.ans0 = coLookup t.1.sim.roCache w0) ∧
    ((∀ e ∈ t.1.roSteps, e.2 ≠ idx0) → c.ans0 = none) ∧
    (∀ w1, (w1, idx1) ∈ t.1.roSteps → c.ans1 = coLookup t.1.sim.roCache w1) ∧
    ((∀ e ∈ t.1.roSteps, e.2 ≠ idx1) → c.ans1 = none))

private theorem coCutMatch_init (idx0 idx1 : ℕ) :
    coCutMatch idx0 idx1 (coTrackedInit, false) COCutState.init := by
  simp [coCutMatch, coTrackedInit, COCutState.init]

private theorem tsum_map_le_map {α β γ : Type*} (μ : PMF α) (ft : α → β) (fc : α → γ)
    (f : β → ENNReal) (g : γ → ENNReal)
    (h : ∀ x ∈ μ.support, f (ft x) ≤ g (fc x)) :
    (∑' b, (μ.map ft) b * f b) ≤ (∑' c, (μ.map fc) c * g c) := by
  have h1 : (∑' b, (μ.map ft) b * f b) = ∑' a, μ a * f (ft a) := by
    simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]; exact tsum_congr fun a => by simp [ite_mul]
  have h2 : (∑' c, (μ.map fc) c * g c) = ∑' a, μ a * g (fc a) := by
    simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]; exact tsum_congr fun a => by simp [ite_mul]
  rw [h1, h2]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · exact mul_le_mul_right (h a ha) _
  · have hz : μ a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [hz]

private theorem coCutMatch_roFresh {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    {w ans : List Bool} {idx0 idx1 : ℕ} {t : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a t) (hm : coCutMatch idx0 idx1 t c)
    (hl : coLookup t.1.sim.roCache w = none) (hneIdx : idx0 ≠ idx1)
    {sim' : COSimState} {b' : Bool}
    (hsim' : sim' = ⟨(w, ans) :: t.1.sim.roCache, t.1.sim.otUsed, t.1.sim.pend0,
      t.1.sim.pend1, t.1.sim.otQueried⟩) :
    let t' : COTrackedState × Bool :=
      (⟨sim', t.1.step + 1, (w, t.1.step) :: t.1.roSteps, t.1.otTarget⟩, b')
    let c' : COCutState := ⟨c.step + 1, (w, ans) :: c.roCache, c.otUsed, c.ct0, c.ct1,
      c.otQueried,
      if (c.step == idx0) && !c.otUsed then some ans else c.ans0,
      if !(c.step == idx0) && (c.step == idx1) && !c.otUsed then some ans else c.ans1,
      if c.step == idx0 then some w else c.cap0,
      if !(c.step == idx0) && (c.step == idx1) then some w else c.cap1⟩
    coCutMatch idx0 idx1 t' c' := by
  subst hsim'
  rcases hst with ⟨_, hlt, hmap, _, _, _, _, _, _, _⟩
  rcases hm with ⟨hstep, hrc, hu, hq, hct, hcap0, hcap1, hans⟩
  have hnotin : w ∉ t.1.roSteps.map Prod.fst := by
    rw [hmap]; exact (coLookup_none_iff_not_mem_map_fst _ _).mp hl
  have hcol_ne (w0 : List Bool) (hw0 : w0 ∈ t.1.roSteps.map Prod.fst) :
      coLookup ((w, ans) :: t.1.sim.roCache) w0 = coLookup t.1.sim.roCache w0 := by
    have hne : w0 ≠ w := fun h => hnotin (h ▸ hw0)
    rw [coLookup_cons, Function.update_of_ne hne]
  refine ⟨by simp [hstep], by simp [hrc], hu, hq, hct, fun w0 hw0 => ?_, fun w1 hw1 => ?_,
    fun huf => ?_⟩
  · rcases List.mem_cons.mp hw0 with heq | he'
    · cases heq; simp [hstep]
    · simp [hstep, beq_false_of_ne (hlt _ he').ne', hcap0 w0 he']
  · rcases List.mem_cons.mp hw1 with heq | he'
    · cases heq; simp [hstep, hneIdx.symm]
    · simp [hstep, beq_false_of_ne (hlt _ he').ne', hcap1 w1 he']
  · have hufc : c.otUsed = false := hu.trans huf
    refine ⟨fun w0 hw0 => ?_, fun hall => ?_, fun w1 hw1 => ?_, fun hall => ?_⟩
    · rcases List.mem_cons.mp hw0 with heq | he'
      · cases heq; simp [hstep, hufc, coLookup_cons]
      · simp [hstep, beq_false_of_ne (hlt _ he').ne', (hans huf).1 w0 he',
          (hcol_ne w0 (List.mem_map_of_mem he')).symm]
    · have hb0 : (c.step == idx0) = false :=
        hstep ▸ beq_false_of_ne (hall (w, t.1.step) (List.mem_cons_self ..))
      simp [hb0, (hans huf).2.1 fun e he => hall e (List.mem_cons_of_mem _ he)]
    · rcases List.mem_cons.mp hw1 with heq | he'
      · cases heq; simp [hstep, hneIdx.symm, hufc, coLookup_cons]
      · simp [hstep, beq_false_of_ne (hlt _ he').ne', (hans huf).2.2.1 w1 he',
          (hcol_ne w1 (List.mem_map_of_mem he')).symm]
    · have hb1 : (c.step == idx1) = false :=
        hstep ▸ beq_false_of_ne (hall (w, t.1.step) (List.mem_cons_self ..))
      simp [hb1, (hans huf).2.2.2 fun e he => hall e (List.mem_cons_of_mem _ he)]

private theorem coTrackedHandler_ro_eq_map_fresh {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} {m0 m1 w : List Bool} {st : COTrackedState × Bool}
    (hl : coLookup st.1.sim.roCache w = none)
    (hnot : (st.1.sim.otUsed && !st.1.sim.otQueried) = false ∨
      ((∀ p0, st.1.sim.pend0 = some p0 → w ≠ p0.1) ∧
        (∀ p1, st.1.sim.pend1 = some p1 → w ≠ p1.1))) :
    F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st =
      (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map fun ans =>
        (ans, ⟨⟨(w, ans) :: st.1.sim.roCache, st.1.sim.otUsed, st.1.sim.pend0, st.1.sim.pend1,
          st.1.sim.otQueried⟩, st.1.step + 1, (w, st.1.step) :: st.1.roSteps, st.1.otTarget⟩,
          st.2) := by
  have hstep_eq : coSimROStep msgLen w st.1.sim = coSimROFresh msgLen w st.1.sim := by
    unfold coSimROStep; rw [hl]; simp only [Option.elim_none]
    rcases hnot with hf | ⟨hne0, hne1⟩
    · simp [hf]
    · by_cases hc : st.1.sim.otUsed && !st.1.sim.otQueried
      · simp only [hc, ↓reduceIte]
        cases h0 : st.1.sim.pend0 <;> cases h1 : st.1.sim.pend1 <;>
          simp only [Option.elim_none, Option.elim_some]
        · simp [beq_false_of_ne (hne1 _ h1)]
        · simp [beq_false_of_ne (hne0 _ h0)]
        · simp [beq_false_of_ne (hne0 _ h0), beq_false_of_ne (hne1 _ h1)]
      · simp [hc]
  simp only [coTrackedHandler, ↓reduceIte, hl, Option.isNone_none, coSimJointHandler, coSimStep]
  rw [hstep_eq]
  simp only [coSimROFresh, liftSampleBits, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
    PMF.pure_map, PMF.bind_map, Function.comp_def, PMF.map_bind]
  rfl

private theorem coCutStep_ro_eq_map_fresh {msgLen : ℕ} {d : F.Desc} {idx0 idx1 : ℕ}
    {m0 m1 w : List Bool} {c : COCutState} (hl : coLookup c.roCache w = none)
    (hc : (c.otUsed && !c.otQueried) = false ∨ (c.step ≠ idx0 ∧ c.step ≠ idx1) ∨
      (c.ct0 = none ∧ c.ct1 = none)) :
    ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (true, w) c) =
      (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map fun ans =>
        (ans, ⟨c.step + 1, (w, ans) :: c.roCache, c.otUsed, c.ct0, c.ct1, c.otQueried,
          if (c.step == idx0) && !c.otUsed then some ans else c.ans0,
          if !(c.step == idx0) && (c.step == idx1) && !c.otUsed then some ans else c.ans1,
          if c.step == idx0 then some w else c.cap0,
          if !(c.step == idx0) && (c.step == idx1) then some w else c.cap1⟩) := by
  simp only [coCutStep, ↓reduceIte, coCutROStep, hl, Option.elim_none]
  rcases hc with hcond | ⟨hn0, hn1⟩ | ⟨hct0, hct1⟩
  · by_cases h0 : c.step == idx0
    · simp only [h0, ↓reduceIte, coCutROAt, hcond, Bool.false_eq_true, ProbComp.eval_bind,
        BitString.eval_sampleList, ProbComp.eval_pure]
      refine congrArg _ (funext fun ans => ?_); simp
    · by_cases h1 : c.step == idx1
      · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, coCutROAt, hcond, ProbComp.eval_bind,
          BitString.eval_sampleList, ProbComp.eval_pure]
        refine congrArg _ (funext fun ans => ?_); simp
      · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
          BitString.eval_sampleList, ProbComp.eval_pure]
        refine congrArg _ (funext fun ans => ?_); simp
  · have hb0 : (c.step == idx0) = false := beq_false_of_ne hn0
    have hb1 : (c.step == idx1) = false := beq_false_of_ne hn1
    simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false,
      Bool.true_and, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
    rfl
  · by_cases hcond : c.otUsed && !c.otQueried
    · have hu : c.otUsed = true := ((Bool.and_eq_true _ _).mp hcond).1
      by_cases h0 : c.step == idx0
      · simp [coCutROAt, hct0, h0, hu]
      · by_cases h1 : c.step == idx1
        · simp [coCutROAt, hct1, h0, h1, hu]
        · simp [h0, h1]
    · have hf : (c.otUsed && !c.otQueried) = false := Bool.eq_false_iff.mpr hcond
      by_cases h0 : c.step == idx0 <;> by_cases h1 : c.step == idx1 <;>
        simp [coCutROAt, hf, h0, h1]

private theorem coTracked_coCut_zero_of_notOk {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    {m0 m1 : List Bool} {idx0 idx1 : ℕ} [DecidablePred (coPairOk idx0 idx1)]
    {st : COTrackedState × Bool} {req : Bool × List Bool}
    (f : List Bool × COTrackedState × Bool → ENNReal) (rhs : ENNReal)
    (hnot : ∀ p ∈
      (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st).support,
      ¬ coPairOk idx0 idx1 p.2.1) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤ rhs := by
  classical
  refine le_trans (le_of_eq (tsum_eq_zero_iff.mpr fun p => ?_)) bot_le
  by_cases hp : p ∈ (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st).support
  · simp [hnot p hp]
  · have hz : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st p = 0 := by
      simpa [PMF.mem_support_iff] using hp
    simp [hz]

private theorem coTracked_coCut_step_ro_active_k0 {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 k0 k1 : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)]
    (hneIdx : idx0 ≠ idx1) (hm0 : m0.length = msgLen) {st : COTrackedState × Bool}
    {c : COCutState} (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (hl : coLookup st.1.sim.roCache k0 = none)
    (hcond : (st.1.sim.otUsed && !st.1.sim.otQueried) = true)
    (ht : st.1.otTarget = some (k0, k1)) (hs0 : st.1.step = idx0)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, k0) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (true, k0) c) q * g q) := by
  classical
  have hu : st.1.sim.otUsed = true := ((Bool.and_eq_true _ _).mp hcond).1
  have hqf : st.1.sim.otQueried = false := by simpa using ((Bool.and_eq_true _ _).mp hcond).2
  have hst' := hst
  rcases hst with ⟨hsim, hlt, _, _, _, _, _, htar, _, _⟩
  rcases hm with ⟨hcstep, hcrc, hcu, hcq, hct, _, hcap1, _⟩
  obtain ⟨_, _, _, _, _, fp0, _, fc0, _⟩ := htar k0 k1 ht
  obtain ⟨ct0, hp0⟩ : ∃ ct0, st.1.sim.pend0 = some (k0, ct0) := by
    cases h0 : st.1.sim.pend0 with
    | none => have := fc0 h0; rw [hl] at this; cases this
    | some p0 => exact ⟨p0.2, congrArg some (Prod.ext (fp0 p0 h0) rfl)⟩
  have hct0 : c.ct0 = some ct0 := (hct hqf).1.trans (by simp [hp0])
  have hhoq : st.2 = false := hsim.2.2.2.2.2.symm.trans hqf
  have htr_pure : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, k0) st =
      PMF.pure (Cslib.BitString.listXor msgLen [ct0, m0],
        (⟨⟨(k0, Cslib.BitString.listXor msgLen [ct0, m0]) :: st.1.sim.roCache, true, none,
          st.1.sim.pend1, true⟩, st.1.step + 1, (k0, st.1.step) :: st.1.roSteps,
          st.1.otTarget⟩, true)) := by
    simp only [coTrackedHandler, ↓reduceIte, hl, Option.isNone_none, coSimJointHandler,
      coSimStep, coSimROStep, Option.elim_none, hu, hqf, Bool.not_false, Bool.and_self, hp0,
      Option.elim_some, beq_self_eq_true, coSimROQueryPend, simQueryOT, coIdealOTHandler, hhoq,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, show (([] : List Bool) == [true]) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Prod.map_apply, id_eq, List.take_of_length_le hm0.le,
      ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
  have hcut_pure : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (true, k0) c) =
      PMF.pure (Cslib.BitString.listXor msgLen [ct0, m0],
        ⟨c.step + 1, (k0, Cslib.BitString.listXor msgLen [ct0, m0]) :: c.roCache, true, c.ct0,
          c.ct1, true, c.ans0, c.ans1, some k0, c.cap1⟩) := by
    simp only [coCutStep, ↓reduceIte, coCutROStep, hcrc ▸ hl, Option.elim_none,
      show (c.step == idx0) = true from beq_iff_eq.mpr (hcstep.trans hs0), coCutROAt, hcu, hcq,
      hu, hqf, Bool.not_false, Bool.and_self, hct0, Option.elim_some, ProbComp.eval_pure]
  rw [htr_pure, hcut_pure]
  simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
  split_ifs with hok
  · refine hstep _ _ _ (F.coTrackedHandler_inv_ro ha hst'
      (htr_pure ▸ (PMF.mem_support_pure_iff _ _).mpr rfl)) hok ?_
    refine ⟨by simp [hcstep], by simp [hcrc], by simp, rfl, fun h => by simp at h,
      fun w0 hw0 => ?_, fun w1 hw1 => ?_, fun h => by simp at h⟩
    · rcases List.mem_cons.mp hw0 with heq | he'
      · cases heq; rfl
      · exact absurd hs0 (hlt (w0, idx0) he').ne'
    · rcases List.mem_cons.mp hw1 with heq | he'
      · cases heq; exact absurd hs0.symm hneIdx
      · exact hcap1 w1 he'
  · exact bot_le

private theorem coTracked_coCut_step_ro_active_k1 {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 k0 k1 : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)]
    (hneIdx : idx0 ≠ idx1) (hm1 : m1.length = msgLen) {st : COTrackedState × Bool}
    {c : COCutState} (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (hl : coLookup st.1.sim.roCache k1 = none)
    (hcond : (st.1.sim.otUsed && !st.1.sim.otQueried) = true)
    (ht : st.1.otTarget = some (k0, k1)) (hs1 : st.1.step = idx1)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, k1) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (true, k1) c) q * g q) := by
  classical
  have hu : st.1.sim.otUsed = true := ((Bool.and_eq_true _ _).mp hcond).1
  have hqf : st.1.sim.otQueried = false := by simpa using ((Bool.and_eq_true _ _).mp hcond).2
  have hst' := hst
  rcases hst with ⟨hsim, hlt, _, _, _, _, _, htar, _, _⟩
  rcases hm with ⟨hcstep, hcrc, hcu, hcq, hct, hcap0, _, _⟩
  obtain ⟨_, hne, _, _, _, fp0, fp1, _, fc1⟩ := htar k0 k1 ht
  obtain ⟨ct1, hp1⟩ : ∃ ct1, st.1.sim.pend1 = some (k1, ct1) := by
    cases h1 : st.1.sim.pend1 with
    | none => have := fc1 h1; rw [hl] at this; cases this
    | some p1 => exact ⟨p1.2, congrArg some (Prod.ext (fp1 p1 h1) rfl)⟩
  have hct1 : c.ct1 = some ct1 := (hct hqf).2.trans (by simp [hp1])
  have hhoq : st.2 = false := hsim.2.2.2.2.2.symm.trans hqf
  have htr_pure : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, k1) st =
      PMF.pure (Cslib.BitString.listXor msgLen [ct1, m1],
        (⟨⟨(k1, Cslib.BitString.listXor msgLen [ct1, m1]) :: st.1.sim.roCache, true,
          st.1.sim.pend0, none, true⟩, st.1.step + 1, (k1, st.1.step) :: st.1.roSteps,
          st.1.otTarget⟩, true)) := by
    cases h0 : st.1.sim.pend0
    · simp only [coTrackedHandler, ↓reduceIte, hl, Option.isNone_none, coSimJointHandler,
        coSimStep, coSimROStep, Option.elim_none, hu, hqf, Bool.not_false, Bool.and_self, h0, hp1,
        Option.elim_some, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, coSimROQueryPend,
        simQueryOT, coIdealOTHandler, hhoq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, Prod.map_apply, id_eq,
        List.take_of_length_le hm1.le, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    · rename_i p0
      simp only [coTrackedHandler, ↓reduceIte, hl, Option.isNone_none, coSimJointHandler,
        coSimStep, coSimROStep, Option.elim_none, hu, hqf, Bool.not_false, Bool.and_self, h0, hp1,
        Option.elim_some, beq_false_of_ne (fun h => hne (h.trans (fp0 p0 h0)).symm),
        beq_self_eq_true, Bool.false_eq_true, coSimROQueryPend, simQueryOT, coIdealOTHandler, hhoq,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, ↓reduceIte, Prod.map_apply, id_eq,
        List.take_of_length_le hm1.le, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
  have hcut_pure : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (true, k1) c) =
      PMF.pure (Cslib.BitString.listXor msgLen [ct1, m1],
        ⟨c.step + 1, (k1, Cslib.BitString.listXor msgLen [ct1, m1]) :: c.roCache, true, c.ct0,
          c.ct1, true, c.ans0, c.ans1, c.cap0, some k1⟩) := by
    simp only [coCutStep, ↓reduceIte, coCutROStep, hcrc ▸ hl, Option.elim_none,
      beq_false_of_ne (by omega : c.step ≠ idx0),
      show (c.step == idx1) = true from beq_iff_eq.mpr (hcstep.trans hs1),
      Bool.false_eq_true, coCutROAt, hcu, hcq, hu, hqf, Bool.not_false, Bool.and_self, hct1,
      Option.elim_some, ProbComp.eval_pure]
  rw [htr_pure, hcut_pure]
  simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
  split_ifs with hok
  · refine hstep _ _ _ (F.coTrackedHandler_inv_ro ha hst'
      (htr_pure ▸ (PMF.mem_support_pure_iff _ _).mpr rfl)) hok ?_
    refine ⟨by simp [hcstep], by simp [hcrc], by simp, rfl, fun h => by simp at h,
      fun w0 hw0 => ?_, fun w1 hw1 => ?_, fun h => by simp at h⟩
    · rcases List.mem_cons.mp hw0 with heq | he'
      · cases heq; exact absurd hs1 hneIdx
      · exact hcap0 w0 he'
    · rcases List.mem_cons.mp hw1 with heq | he'
      · cases heq; rfl
      · exact absurd hs1 (hlt (w1, idx1) he').ne'
  · exact bot_le

private theorem coTracked_coCut_roFresh_map_le {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)] (hneIdx : idx0 ≠ idx1)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (hl : coLookup st.1.sim.roCache w = none)
    (hnot : (st.1.sim.otUsed && !st.1.sim.otQueried) = false ∨
      ((∀ p0, st.1.sim.pend0 = some p0 → w ≠ p0.1) ∧
       (∀ p1, st.1.sim.pend1 = some p1 → w ≠ p1.1)))
    (hc : (c.otUsed && !c.otQueried) = false ∨ (c.step ≠ idx0 ∧ c.step ≠ idx1) ∨
      (c.ct0 = none ∧ c.ct1 = none))
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (true, w) c) q * g q) := by
  classical
  have htr := F.coTrackedHandler_ro_eq_map_fresh (msgLen := msgLen) (a := a) (m0 := m0)
    (m1 := m1) hl hnot
  rw [htr, F.coCutStep_ro_eq_map_fresh (hm.2.1 ▸ hl) hc]
  refine tsum_map_le_map _ _ _ _ _ fun ans hans => ?_
  by_cases hok : coPairOk idx0 idx1 ⟨⟨(w, ans) :: st.1.sim.roCache, st.1.sim.otUsed,
      st.1.sim.pend0, st.1.sim.pend1, st.1.sim.otQueried⟩, st.1.step + 1,
      (w, st.1.step) :: st.1.roSteps, st.1.otTarget⟩
  · simp only [eq_true hok, ↓reduceIte]
    exact hstep ans _ _ (F.coTrackedHandler_inv_ro (m0 := m0) (m1 := m1) ha hst (by
      rw [htr, PMF.mem_support_map_iff]; exact ⟨ans, hans, rfl⟩)) hok
      (F.coCutMatch_roFresh hst hm hl hneIdx rfl)
  · simp only [eq_false hok, ↓reduceIte]; exact bot_le

private theorem coTracked_coCut_step_ro_active_le {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)]
    (hneIdx : idx0 ≠ idx1) (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (hl : coLookup st.1.sim.roCache w = none)
    (hcond : (st.1.sim.otUsed && !st.1.sim.otQueried) = true)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (true, w) c) q * g q) := by
  classical
  have hu : st.1.sim.otUsed = true := ((Bool.and_eq_true _ _).mp hcond).1
  cases ht0 : st.1.otTarget with
  | none =>
    have ⟨hn0, hn1, hqf⟩ := hst.2.2.2.2.2.2.2.2.1 hu ht0
    have ⟨hct0, hct1⟩ := hm.2.2.2.2.1 hqf
    rw [hn0] at hct0; rw [hn1] at hct1
    have hne : (∀ p0, st.1.sim.pend0 = some p0 → w ≠ p0.1) ∧
        (∀ p1, st.1.sim.pend1 = some p1 → w ≠ p1.1) :=
      ⟨fun _ h => by simp [hn0] at h, fun _ h => by simp [hn1] at h⟩
    exact F.coTracked_coCut_roFresh_map_le ha hneIdx hst hm hl (Or.inr hne)
      (Or.inr (Or.inr ⟨hct0, hct1⟩)) f g hstep
  | some pk =>
    rcases pk with ⟨k0, k1⟩
    have ht : st.1.otTarget = some (k0, k1) := ht0
    have hmem_ro : ∀ p ∈
        (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st).support,
        (w, st.1.step) ∈ p.2.1.roSteps ∧ p.2.1.otTarget = some (k0, k1) := fun p hp => by
      simp only [coTrackedHandler, ↓reduceIte, hl, Option.isNone_none,
        PMF.mem_support_map_iff] at hp
      rcases hp with ⟨⟨_, _, _⟩, _, he⟩; cases he; exact ⟨List.mem_cons_self .., ht⟩
    by_cases hwk0 : w = k0
    · subst hwk0; by_cases hs0 : st.1.step = idx0
      · exact F.coTracked_coCut_step_ro_active_k0 ha hneIdx hm0 hst hm hl hcond ht hs0 f g hstep
      · exact F.coTracked_coCut_zero_of_notOk f _ fun p hp ⟨_, hok⟩ =>
          hs0 ((hok w k1 (hmem_ro p hp).2).2.2.1 _ (hmem_ro p hp).1 rfl)
    · by_cases hwk1 : w = k1
      · subst hwk1; by_cases hs1 : st.1.step = idx1
        · exact F.coTracked_coCut_step_ro_active_k1 ha hneIdx hm1 hst hm hl hcond ht hs1 f g hstep
        · exact F.coTracked_coCut_zero_of_notOk f _ fun p hp ⟨_, hok⟩ =>
            hs1 ((hok k0 w (hmem_ro p hp).2).2.2.2 _ (hmem_ro p hp).1 rfl)
      · by_cases hs0 : st.1.step = idx0
        · exact F.coTracked_coCut_zero_of_notOk f _ fun p hp ⟨_, hok⟩ =>
            hwk0 ((hok k0 k1 (hmem_ro p hp).2).1 _ (hmem_ro p hp).1 hs0)
        · by_cases hs1 : st.1.step = idx1
          · exact F.coTracked_coCut_zero_of_notOk f _ fun p hp ⟨_, hok⟩ =>
              hwk1 ((hok k0 k1 (hmem_ro p hp).2).2.1 _ (hmem_ro p hp).1 hs1)
          · have ⟨_, _, _, _, _, fp0, fp1, _, _⟩ := hst.2.2.2.2.2.2.2.1 k0 k1 ht
            have hne : (∀ p0, st.1.sim.pend0 = some p0 → w ≠ p0.1) ∧
                (∀ p1, st.1.sim.pend1 = some p1 → w ≠ p1.1) :=
              ⟨fun p0 h0 => by simpa [fp0 p0 h0] using hwk0,
                fun p1 h1 => by simpa [fp1 p1 h1] using hwk1⟩
            exact F.coTracked_coCut_roFresh_map_le ha hneIdx hst hm hl (Or.inr hne)
              (Or.inr (Or.inl ⟨by rw [hm.1]; exact hs0, by rw [hm.1]; exact hs1⟩)) f g hstep

private theorem coTracked_coCut_step_ro_le {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 w : List Bool} {idx0 idx1 : ℕ} [DecidablePred (coPairOk idx0 idx1)]
    (hneIdx : idx0 ≠ idx1) (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (true, w) c) q * g q) := by
  classical
  cases hl : coLookup st.1.sim.roCache w with
  | some ans =>
    have htr_pure : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st =
        PMF.pure (ans, (⟨st.1.sim, st.1.step + 1, st.1.roSteps, st.1.otTarget⟩, st.2)) := by
      simp only [coTrackedHandler, ↓reduceIte, hl, Option.isNone_some, coSimJointHandler,
        coSimStep, coSimROStep, Option.elim_some, ProbOracleComp.runWith_pure, PMF.pure_map]
      rfl
    have hcut_pure : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (true, w) c) =
        PMF.pure (ans, ⟨c.step + 1, c.roCache, c.otUsed, c.ct0, c.ct1, c.otQueried, c.ans0,
          c.ans1, c.cap0, c.cap1⟩) := by
      simp only [coCutStep, ↓reduceIte, coCutROStep, hm.2.1 ▸ hl, Option.elim_some,
        ProbComp.eval_pure]
    rw [htr_pure, hcut_pure]
    simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
    split_ifs with hok
    · exact hstep _ _ _ (F.coTrackedHandler_inv_ro ha hst
        (htr_pure ▸ (PMF.mem_support_pure_iff _ _).mpr rfl)) hok
        ⟨by simp [hm.1], hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
          hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩
    · exact bot_le
  | none =>
    by_cases hcond : st.1.sim.otUsed && !st.1.sim.otQueried
    · exact F.coTracked_coCut_step_ro_active_le ha hneIdx hm0 hm1 hst hm hl hcond f g hstep
    · have hcf : (st.1.sim.otUsed && !st.1.sim.otQueried) = false := Bool.eq_false_iff.mpr hcond
      have hccf : (c.otUsed && !c.otQueried) = false := by
        simpa [hm.2.2.1, hm.2.2.2.1] using hcf
      rw [F.coTrackedHandler_ro_eq_map_fresh hl (Or.inl hcf),
        F.coCutStep_ro_eq_map_fresh (hm.2.1 ▸ hl) (Or.inl hccf)]
      refine tsum_map_le_map _ _ _ _ _ fun ans hans => ?_
      by_cases hok : coPairOk idx0 idx1 ⟨⟨(w, ans) :: st.1.sim.roCache, st.1.sim.otUsed,
          st.1.sim.pend0, st.1.sim.pend1, st.1.sim.otQueried⟩, st.1.step + 1,
          (w, st.1.step) :: st.1.roSteps, st.1.otTarget⟩
      · simp only [eq_true hok, ↓reduceIte]
        exact hstep ans _ _ (F.coTrackedHandler_inv_ro (m0 := m0) (m1 := m1) ha hst (by
          rw [F.coTrackedHandler_ro_eq_map_fresh hl (Or.inl hcf), PMF.mem_support_map_iff]
          exact ⟨ans, hans, rfl⟩)) hok (F.coCutMatch_roFresh hst hm hl hneIdx rfl)
      · simp only [eq_false hok, ↓reduceIte]; exact bot_le

private theorem coCut_ans_eq_coLookup {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    {idx0 idx1 : ℕ} {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (huf : st.1.sim.otUsed = false) {k0 k1 : List Bool}
    (hok : coPairOk idx0 idx1 ⟨st.1.sim, st.1.step + 1, st.1.roSteps, some (k0, k1)⟩) :
    c.ans0 = coLookup st.1.sim.roCache k0 ∧ c.ans1 = coLookup st.1.sim.roCache k1 := by
  rcases hst with ⟨_, hlt, hmap, _, _, _, _, _, _, _⟩
  have ⟨h0, h1, h2, h3⟩ := hok.2 k0 k1 rfl
  have ⟨ha0, hna0, ha1, hna1⟩ := hm.2.2.2.2.2.2.2 huf
  have key (idx : ℕ) (k : List Bool) (ans : Option (List Bool))
      (he : ∀ e ∈ st.1.roSteps, e.2 = idx → e.1 = k)
      (hk : ∀ e ∈ st.1.roSteps, e.1 = k → e.2 = idx)
      (hsome : ∀ w, (w, idx) ∈ st.1.roSteps → ans = coLookup st.1.sim.roCache w)
      (hnone : (∀ e ∈ st.1.roSteps, e.2 ≠ idx) → ans = none) :
      ans = coLookup st.1.sim.roCache k := by
    cases hcol : coLookup st.1.sim.roCache k with
    | none =>
      have hnotin : k ∉ st.1.roSteps.map Prod.fst := by
        rw [hmap]; exact (coLookup_none_iff_not_mem_map_fst _ _).mp hcol
      exact hnone fun e hem heidx => hnotin (he e hem heidx ▸ List.mem_map_of_mem hem)
    | some v =>
      have hmem : k ∈ st.1.roSteps.map Prod.fst := by
        rw [hmap, ← coLookup_isSome_iff_mem_map_fst, hcol]; rfl
      rcases List.mem_map.mp hmem with ⟨e, hem, rfl⟩
      have heq : e.2 = idx := hk e hem rfl
      rw [hsome e.1 (heq ▸ hem), hcol]
  exact ⟨key idx0 k0 c.ans0 h0 h2 ha0 hna0, key idx1 k1 c.ans1 h1 h3 ha1 hna1⟩

private theorem coTracked_coCut_step_ot_active_nn {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)] {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (huf : st.1.sim.otUsed = false) (his : F.isElem (d, w) = true)
    (hl0 : coLookup st.1.sim.roCache (F.smul (d, a.val, w)) = none)
    (hl1 : coLookup st.1.sim.roCache
      (F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d)))) = none)
    (hokp : coPairOk idx0 idx1 ⟨st.1.sim, st.1.step + 1, st.1.roSteps,
      some (F.smul (d, a.val, w),
        F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d))))⟩)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) q * g q) := by
  classical
  have ⟨hans0, hans1⟩ := F.coCut_ans_eq_coLookup hst hm huf hokp
  have hoq0 : st.2 = false := hst.1.2.2.2.2.2.symm.trans (hst.1.2.2.2.2.1 huf).2.2
  rcases hm with ⟨hcstep, hcrc, hcu, hcq, _, hcap0, hcap1, _⟩
  let μ := (ProbComp.eval (Cslib.BitString.sampleList msgLen)).bind fun c0 =>
    (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map fun c1 => (c0, c1)
  have htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st =
      μ.map fun p => (coSimEncCt p.1 p.2,
        (⟨⟨st.1.sim.roCache, true, some (F.smul (d, a.val, w), p.1),
          some (F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d))), p.2),
          false⟩, st.1.step + 1, st.1.roSteps,
          some (F.smul (d, a.val, w),
            F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d))))⟩, false)) := by
    simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, coSimJointHandler, coSimStep,
      coSimOTStep, huf, his, coKeysOfExp, encNat_apply, ofBits_bits, hl0, hl1, Option.elim_none,
      Bool.not_false, Bool.and_self, coSimOTFresh, liftSampleBits, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, BitString.eval_sampleList, ProbOracleComp.runWith_pure,
      PMF.pure_map, PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.map_comp, hoq0, μ]
    rfl
  have hcu0 : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) =
      μ.map fun p => (coSimEncCt p.1 p.2,
        ⟨c.step + 1, c.roCache, true, some p.1, some p.2, false,
          c.ans0, c.ans1, c.cap0, c.cap1⟩) := by
    simp only [coCutStep, Bool.false_eq_true, ↓reduceIte, coCutOTStep, hcu ▸ huf, his,
      hans0 ▸ hl0, hans1 ▸ hl1, Option.elim_none, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, Function.comp_def, PMF.map_bind, PMF.map_comp, μ]
    rfl
  rw [htr, hcu0]
  refine tsum_map_le_map _ _ _ _ _ fun p hp => ?_
  split_ifs with hok
  · have hmem := htr ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨p, hp, rfl⟩
    exact hstep _ _ _ (F.coTrackedHandler_inv_ot ha hst hmem) hok
      ⟨by simp [hcstep], hcrc, rfl, rfl, by simp, hcap0, hcap1, fun h => by simp at h⟩
  · exact bot_le

private theorem coTracked_coCut_ot_active_map_le {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)]
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st)
    {trMap : List Bool → List Bool × COTrackedState × Bool}
    {cuMap : List Bool → List Bool × COCutState}
    (htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st =
      (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map trMap)
    (hcu0 : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) =
      (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map cuMap)
    (hm : ∀ x, coPairOk idx0 idx1 (trMap x).2.1 →
      (cuMap x).1 = (trMap x).1 ∧ coCutMatch idx0 idx1 (trMap x).2 (cuMap x).2)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) q * g q) := by
  classical
  rw [htr, hcu0]
  refine tsum_map_le_map _ _ _ _ _ fun x hx => ?_
  split_ifs with hok
  · have hmem := htr ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
    rcases hm x hok with ⟨h1, h2⟩
    have hs := hstep (trMap x).1 (trMap x).2 (cuMap x).2
      (F.coTrackedHandler_inv_ot ha hst hmem) hok h2
    rw [Prod.mk.eta] at hs
    rw [← h1, Prod.mk.eta] at hs
    exact hs
  · exact bot_le

private theorem coTracked_coCut_step_ot_active_ns {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w e1 : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)] (hm1 : m1.length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (huf : st.1.sim.otUsed = false) (his : F.isElem (d, w) = true)
    (hl0 : coLookup st.1.sim.roCache (F.smul (d, a.val, w)) = none)
    (hl1 : coLookup st.1.sim.roCache
      (F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d)))) = some e1)
    (hokp : coPairOk idx0 idx1 ⟨st.1.sim, st.1.step + 1, st.1.roSteps,
      some (F.smul (d, a.val, w),
        F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d))))⟩)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) q * g q) := by
  have ⟨hans0, hans1⟩ := F.coCut_ans_eq_coLookup hst hm huf hokp
  have hoq0 : st.2 = false := hst.1.2.2.2.2.2.symm.trans (hst.1.2.2.2.2.1 huf).2.2
  rcases hm with ⟨hcstep, hcrc, hcu, hcq, _, hcap0, hcap1, _⟩
  have htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st =
      (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map fun c0 =>
        (coSimEncCt c0 (Cslib.BitString.listXor msgLen [e1, m1]),
          (⟨⟨st.1.sim.roCache, true, some (F.smul (d, a.val, w), c0), none, true⟩,
            st.1.step + 1, st.1.roSteps, some (F.smul (d, a.val, w),
              F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d))))⟩, true)) := by
    simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, coSimJointHandler, coSimStep,
      coSimOTStep, huf, his, coKeysOfExp, encNat_apply, ofBits_bits, hl0, hl1, Option.elim_none,
      Option.elim_some, Bool.not_false, Bool.and_self, coSimOTPend, liftSampleBits, simQueryOT,
      coIdealOTHandler, hoq0, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      BitString.eval_sampleList, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, show ([true] == [true]) = true from rfl,
      Bool.false_eq_true, ↓reduceIte, Prod.map_apply, id_eq, List.take_of_length_le hm1.le,
      ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.bind_map, Function.comp_def,
      PMF.map_bind]
    rfl
  have hcu0 : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) =
      (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map fun c0 =>
        (coSimEncCt c0 (Cslib.BitString.listXor msgLen [e1, m1]),
          ⟨c.step + 1, c.roCache, true, some c0, c.ct1, true, c.ans0, c.ans1, c.cap0, c.cap1⟩) := by
    simp only [coCutStep, Bool.false_eq_true, ↓reduceIte, coCutOTStep, hcu ▸ huf, his,
      hans0 ▸ hl0, hans1 ▸ hl1, Option.elim_none, Option.elim_some, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbComp.eval_pure]
    rfl
  exact F.coTracked_coCut_ot_active_map_le ha hst htr hcu0
    (fun _ _ => ⟨rfl, ⟨by simp [hcstep], hcrc, rfl, rfl, fun h => by simp at h,
      hcap0, hcap1, fun h => by simp at h⟩⟩)
    f g hstep

private theorem coTracked_coCut_step_ot_active_sn {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w e0 : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)] (hm0 : m0.length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (huf : st.1.sim.otUsed = false) (his : F.isElem (d, w) = true)
    (hl0 : coLookup st.1.sim.roCache (F.smul (d, a.val, w)) = some e0)
    (hl1 : coLookup st.1.sim.roCache
      (F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d)))) = none)
    (hokp : coPairOk idx0 idx1 ⟨st.1.sim, st.1.step + 1, st.1.roSteps,
      some (F.smul (d, a.val, w),
        F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d))))⟩)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) q * g q) := by
  have ⟨hans0, hans1⟩ := F.coCut_ans_eq_coLookup hst hm huf hokp
  have hoq0 : st.2 = false := hst.1.2.2.2.2.2.symm.trans (hst.1.2.2.2.2.1 huf).2.2
  rcases hm with ⟨hcstep, hcrc, hcu, hcq, _, hcap0, hcap1, _⟩
  have htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st =
      (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map fun c1 =>
        (coSimEncCt (Cslib.BitString.listXor msgLen [e0, m0]) c1,
          (⟨⟨st.1.sim.roCache, true, none,
            some (F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d))), c1),
            true⟩, st.1.step + 1, st.1.roSteps,
            some (F.smul (d, a.val, w),
              F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d))))⟩, true)) := by
    simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, coSimJointHandler, coSimStep,
      coSimOTStep, huf, his, coKeysOfExp, encNat_apply, ofBits_bits, hl0, hl1, Option.elim_none,
      Option.elim_some, Bool.not_false, Bool.and_self, coSimOTPend, liftSampleBits, simQueryOT,
      coIdealOTHandler, hoq0, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      BitString.eval_sampleList, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, show (([] : List Bool) == [true]) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Prod.map_apply, id_eq, List.take_of_length_le hm0.le,
      ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, PMF.bind_map, Function.comp_def,
      PMF.map_bind]
    rfl
  have hcu0 : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) =
      (ProbComp.eval (Cslib.BitString.sampleList msgLen)).map fun c1 =>
        (coSimEncCt (Cslib.BitString.listXor msgLen [e0, m0]) c1,
          ⟨c.step + 1, c.roCache, true, c.ct0, some c1, true, c.ans0, c.ans1, c.cap0, c.cap1⟩) := by
    simp only [coCutStep, Bool.false_eq_true, ↓reduceIte, coCutOTStep, hcu ▸ huf, his,
      hans0 ▸ hl0, hans1 ▸ hl1, Option.elim_none, Option.elim_some, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbComp.eval_pure]
    rfl
  exact F.coTracked_coCut_ot_active_map_le ha hst htr hcu0
    (fun _ _ => ⟨rfl, ⟨by simp [hcstep], hcrc, rfl, rfl, fun h => by simp at h,
      hcap0, hcap1, fun h => by simp at h⟩⟩)
    f g hstep

private theorem coTracked_coCut_step_ot_active_ss {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w e0 e1 : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)] (hm0 : m0.length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (huf : st.1.sim.otUsed = false) (his : F.isElem (d, w) = true)
    (hl0 : coLookup st.1.sim.roCache (F.smul (d, a.val, w)) = some e0)
    (hl1 : coLookup st.1.sim.roCache
      (F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d)))) = some e1)
    (hokp : coPairOk idx0 idx1 ⟨st.1.sim, st.1.step + 1, st.1.roSteps,
      some (F.smul (d, a.val, w),
        F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d))))⟩)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) q * g q) := by
  classical
  have ⟨hans0, hans1⟩ := F.coCut_ans_eq_coLookup hst hm huf hokp
  have hoq0 : st.2 = false := hst.1.2.2.2.2.2.symm.trans (hst.1.2.2.2.2.1 huf).2.2
  rcases hm with ⟨hcstep, hcrc, hcu, hcq, _, hcap0, hcap1, _⟩
  have htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st =
      PMF.pure (coSimEncCt (Cslib.BitString.listXor msgLen [e0, m0])
          (Cslib.BitString.listXor msgLen [e1, []]),
        (⟨⟨st.1.sim.roCache, true, none, none, true⟩, st.1.step + 1, st.1.roSteps,
          some (F.smul (d, a.val, w),
            F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d))))⟩, true)) := by
    simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, coSimJointHandler, coSimStep,
      coSimOTStep, huf, his, coKeysOfExp, encNat_apply, ofBits_bits, hl0, hl1, Option.elim_some,
      Bool.not_false, Bool.and_self, coSimOTBothCached, simQueryOT, coIdealOTHandler, hoq0,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, show (([] : List Bool) == [true]) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Prod.map_apply, id_eq, List.take_of_length_le hm0.le,
      ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
  have hcu0 : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) =
      PMF.pure (coSimEncCt (Cslib.BitString.listXor msgLen [e0, m0])
          (Cslib.BitString.listXor msgLen [e1, []]),
        ⟨c.step + 1, c.roCache, true, c.ct0, c.ct1, true, c.ans0, c.ans1, c.cap0, c.cap1⟩) := by
    simp only [coCutStep, Bool.false_eq_true, ↓reduceIte, coCutOTStep, hcu ▸ huf, his,
      hans0 ▸ hl0, hans1 ▸ hl1, Option.elim_some, ProbComp.eval_pure]
  rw [htr, hcu0]
  simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
  split_ifs with hok
  · exact hstep _ _ _ (F.coTrackedHandler_inv_ot ha hst
      (htr ▸ (PMF.mem_support_pure_iff _ _).mpr rfl))
      hok ⟨by simp [hcstep], hcrc, rfl, rfl, fun h => by simp at h, hcap0, hcap1,
        fun h => by simp at h⟩
  · exact bot_le

private theorem coTracked_coCut_step_ot_active_le {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 w : List Bool} {idx0 idx1 : ℕ}
    [DecidablePred (coPairOk idx0 idx1)] (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (huf : st.1.sim.otUsed = false) (his : F.isElem (d, w) = true)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) q * g q) := by
  let k0 := F.smul (d, a.val, w)
  let k1 := F.smul (d, a.val, F.coSubWord d w (F.encode d (a • F.generator d)))
  by_cases hokp : coPairOk idx0 idx1 ⟨st.1.sim, st.1.step + 1, st.1.roSteps, some (k0, k1)⟩
  · cases hl0 : coLookup st.1.sim.roCache k0 <;> cases hl1 : coLookup st.1.sim.roCache k1
    · exact F.coTracked_coCut_step_ot_active_nn ha hst hm huf his hl0 hl1 hokp f g hstep
    · exact F.coTracked_coCut_step_ot_active_ns ha hm1 hst hm huf his hl0 hl1 hokp f g hstep
    · exact F.coTracked_coCut_step_ot_active_sn ha hm0 hst hm huf his hl0 hl1 hokp f g hstep
    · exact F.coTracked_coCut_step_ot_active_ss ha hm0 hst hm huf his hl0 hl1 hokp f g hstep
  · refine F.coTracked_coCut_zero_of_notOk f _ fun p hp hok => hokp ?_
    simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, coSimJointHandler, coSimStep,
      PMF.mem_support_map_iff] at hp
    rcases hp with ⟨⟨_, sim', _⟩, _, he⟩; cases he
    have htar' : (if !st.1.sim.otUsed && F.isElem (d, w) then
        some (F.smul (d, ofBits (F.coKeysOfExp d a).secretKey, w),
          F.smul (d, ofBits (F.coKeysOfExp d a).secretKey,
            F.coSubWord d w (F.coKeysOfExp d a).publicKey)) else st.1.otTarget) =
        some (k0, k1) := by simp [huf, his, k0, k1, coKeysOfExp, encNat_apply, ofBits_bits]
    exact ⟨hok.1, fun k0' k1' heq => hok.2 k0' k1' (htar'.trans heq)⟩

private theorem coTracked_coCut_step_ot_le {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 w : List Bool} {idx0 idx1 : ℕ} [DecidablePred (coPairOk idx0 idx1)]
    (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) q * g q) := by
  classical
  by_cases hu : st.1.sim.otUsed = true
  · have htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st =
        PMF.pure ([], (⟨st.1.sim, st.1.step + 1, st.1.roSteps, st.1.otTarget⟩, st.2)) := by
      simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, hu, Bool.not_true,
        Bool.false_and, coSimJointHandler, coSimStep, coSimOTStep, ProbOracleComp.runWith_pure,
        PMF.pure_map]
    have hcu : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) =
        PMF.pure ([], ⟨c.step + 1, c.roCache, c.otUsed, c.ct0, c.ct1, c.otQueried, c.ans0,
          c.ans1, c.cap0, c.cap1⟩) := by
      simp only [coCutStep, Bool.false_eq_true, ↓reduceIte, coCutOTStep, hm.2.2.1 ▸ hu,
        ProbComp.eval_pure]
    rw [htr, hcu]
    simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
    split_ifs with hok
    · exact hstep _ _ _ (F.coTrackedHandler_inv_ot ha hst
        (htr ▸ (PMF.mem_support_pure_iff _ _).mpr rfl))
        hok ⟨by simp [hm.1], hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
          hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩
    · exact bot_le
  · have huf : st.1.sim.otUsed = false := Bool.eq_false_iff.mpr hu
    by_cases his : F.isElem (d, w) = true
    · exact F.coTracked_coCut_step_ot_active_le ha hm0 hm1 hst hm huf his f g hstep
    · have hisf : F.isElem (d, w) = false := Bool.eq_false_iff.mpr his
      have htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st =
          PMF.pure ([], (⟨⟨st.1.sim.roCache, true, none, none, st.1.sim.otQueried⟩,
            st.1.step + 1, st.1.roSteps, st.1.otTarget⟩, st.2)) := by
        simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, huf, hisf, Bool.not_false,
          Bool.true_and, coSimJointHandler, coSimStep, coSimOTStep, ProbOracleComp.runWith_pure,
          PMF.pure_map]
      have hcu : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 (false, w) c) =
          PMF.pure ([], ⟨c.step + 1, c.roCache, true, c.ct0, c.ct1, c.otQueried, c.ans0,
            c.ans1, c.cap0, c.cap1⟩) := by
        simp only [coCutStep, Bool.false_eq_true, ↓reduceIte, coCutOTStep, hm.2.2.1 ▸ huf, hisf,
          ProbComp.eval_pure]
      rw [htr, hcu]
      simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
      split_ifs with hok
      · have hqf := (hst.1.2.2.2.2.1 huf)
        exact hstep _ _ _ (F.coTrackedHandler_inv_ot ha hst
          (htr ▸ (PMF.mem_support_pure_iff _ _).mpr rfl))
          hok ⟨by simp [hm.1], hm.2.1, rfl, hm.2.2.2.1, fun hq => by
            have hct := hm.2.2.2.2.1 hq; exact ⟨hct.1.trans (congrArg _ hqf.1),
              hct.2.trans (congrArg _ hqf.2.1)⟩,
            hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, fun h => by cases h⟩
      · exact bot_le

private theorem coTracked_coCut_step_le {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} {idx0 idx1 : ℕ} [DecidablePred (coPairOk idx0 idx1)]
    (hneIdx : idx0 ≠ idx1) (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (req : Bool × List Bool)
    (f : List Bool × COTrackedState × Bool → ENNReal) (g : List Bool × COCutState → ENNReal)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st p *
        (if coPairOk idx0 idx1 p.2.1 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req c) q * g q) := by
  rcases req with ⟨b, w⟩; cases b
  · exact F.coTracked_coCut_step_ot_le ha hm0 hm1 hst hm f g hstep
  · exact F.coTracked_coCut_step_ro_le ha hneIdx hm0 hm1 hst hm f g hstep

private theorem toOuterMeasure_bind_eq {α β : Type*} (μ : PMF α) (K : α → PMF β) (S : Set β) :
    (μ.bind K).toOuterMeasure S = ∑' a, μ a * (K a).toOuterMeasure S := by
  classical
  simp only [PMF.toOuterMeasure_apply, PMF.bind_apply, Set.indicator]
  have hswap : (∑' y, if y ∈ S then ∑' a, μ a * K a y else 0) =
      ∑' y, ∑' a, μ a * (if y ∈ S then K a y else 0) :=
    tsum_congr fun y => by split_ifs <;> simp
  rw [hswap, tsum_comm]
  exact tsum_congr fun a => ENNReal.tsum_mul_left

private theorem runWith_coTracked_step_le_coCut {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 : List Bool} {idx0 idx1 : ℕ}
    (hneIdx : idx0 ≠ idx1) (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {α : Type} (k : List Bool → WordOracleComp Bool α)
    (P : α × COTrackedState × Bool → Prop) (Q : α × COCutState → Prop)
    (req : Bool × List Bool) {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c)
    (hstep : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' →
      (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        (k r) t').toOuterMeasure {x | P x ∧ coPairOk idx0 idx1 x.2.1} ≤
      (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req st)) (k r) c').toOuterMeasure
        {y | Q y}) :
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st p *
        (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
          (k p.1) p.2).toOuterMeasure {x | P x ∧ coPairOk idx0 idx1 x.2.1}) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req c) q *
        (ProbOracleComp.runWith (fun req st =>
          ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req st)) (k q.1) q.2).toOuterMeasure
          {y | Q y}) := by
  classical
  have hzero : ∀ p ∈ (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st).support,
      (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        (k p.1) p.2).toOuterMeasure {x | P x ∧ coPairOk idx0 idx1 x.2.1} ≤
        if coPairOk idx0 idx1 p.2.1 then
          (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
            (k p.1) p.2).toOuterMeasure {x | P x ∧ coPairOk idx0 idx1 x.2.1}
        else 0 := fun p hp => by
    by_cases hok : coPairOk idx0 idx1 p.2.1
    · simp [hok]
    · simp only [hok, ↓reduceIte, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply, Set.indicator]
      rw [tsum_eq_zero_iff]
      intro x
      by_cases hxS : P x ∧ coPairOk idx0 idx1 x.2.1
      · by_cases hxmem : x ∈ (ProbOracleComp.runWith
            (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1) (k p.1) p.2).support
        · exact False.elim (hok ((F.runWith_coTracked_inv_and_antiMono ha (k p.1)
            (F.coTrackedHandler_inv_preserve ha req hst hp) hxmem).2 hxS.2))
        · have hz : ProbOracleComp.runWith
              (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1) (k p.1) p.2 x = 0 := by
            simpa [PMF.mem_support_iff] using hxmem
          simp [hxS, hz]
      · simp [hxS]
  refine le_trans (tsum_le_tsum fun p => ?_)
    (F.coTracked_coCut_step_le ha hneIdx hm0 hm1 hst hm req
      (fun p => (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        (k p.1) p.2).toOuterMeasure {x | P x ∧ coPairOk idx0 idx1 x.2.1})
      (fun q => (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req st)) (k q.1) q.2).toOuterMeasure
        {y | Q y})
      hstep)
  by_cases hp : p ∈ (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st).support
  · exact mul_le_mul_right (hzero p hp) _
  · have hz : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st p = 0 := by
      simpa [PMF.mem_support_iff] using hp
    simp [hz]

private theorem runWith_coTracked_le_coCut {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} {idx0 idx1 : ℕ}
    (hneIdx : idx0 ≠ idx1) (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {α : Type} (prog : WordOracleComp Bool α)
    (P : α × COTrackedState × Bool → Prop) (Q : α × COCutState → Prop)
    (hPQ : ∀ r t' c', F.coTrackedInv msgLen d a t' → coPairOk idx0 idx1 t'.1 →
      coCutMatch idx0 idx1 t' c' → P (r, t') → Q (r, c'))
    {st : COTrackedState × Bool} {c : COCutState}
    (hst : F.coTrackedInv msgLen d a st) (hm : coCutMatch idx0 idx1 st c) :
    (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog st).toOuterMeasure {x | P x ∧ coPairOk idx0 idx1 x.2.1} ≤
      (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req st)) prog c).toOuterMeasure
        {y | Q y} := by
  classical
  induction prog using OracleComp.induction generalizing st c with
  | pure x =>
    rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure, PMF.toOuterMeasure_apply,
      PMF.toOuterMeasure_apply]
    have hsum {γ : Type} (R : γ → Prop) [DecidablePred R] (u : γ) :
        (∑' z, Set.indicator {y | R y} (PMF.pure u) z) = if R u then 1 else 0 := by
      rw [tsum_eq_single u (fun z hz => by simp [Set.indicator, PMF.pure_apply, hz])]
      simp [Set.indicator]
    rw [hsum _ (x, st), hsum _ (x, c)]
    by_cases h1 : P (x, st) ∧ coPairOk idx0 idx1 st.1
    · simp only [eq_true h1, ↓reduceIte, eq_true (hPQ x st c hst h1.2 hm h1.1)]
      exact le_rfl
    · simp only [eq_false h1, ↓reduceIte]; exact bot_le
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl m =>
      rw [runWith_query_bind_inl (k := k), runWith_query_bind_inl (k := k)]
      simp only [toOuterMeasure_bind_eq]
      exact tsum_le_tsum fun x => mul_le_mul_right (ih x hst hm) _
    | inr req =>
      rw [runWith_query_bind_inr, runWith_query_bind_inr]
      simp only [toOuterMeasure_bind_eq]
      exact F.runWith_coTracked_step_le_coCut ha hneIdx hm0 hm1 k P Q req hst hm
        fun r t' c' hinv' hok' hm' => ih r hinv' hm'

private noncomputable def coCutTarget (d : F.Desc) (st : COCutState) : List Bool :=
  st.cap0.elim (F.encode d 0) fun k0 =>
    st.cap1.elim (F.encode d 0) fun k1 =>
      if F.isElem (d, k0) && F.isElem (d, k1) then F.coSubWord d k0 k1 else F.encode d 0

private theorem coTracked_toOuterMeasure_bad_le_sum {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 : List Bool} {prog : WordOracleComp Bool Bool}
    {Q : ℕ} (hQ : prog.IsQueryBounded Q) :
    let μ := ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
      prog (coTrackedInit, false)
    μ.toOuterMeasure {x | coBad x.2.1.sim} ≤
      ∑ i0 : Fin (Probability.dyadicSize Q), ∑ i1 : Fin (Probability.dyadicSize Q),
        μ.toOuterMeasure {x | coBad x.2.1.sim ∧ coPairOk i0.val i1.val x.2.1} := by
  classical
  intro μ
  have h1 : μ.toOuterMeasure {x | coBad x.2.1.sim} ≤
      ∑' x, ∑' j0 : Fin (Probability.dyadicSize Q), ∑' j1 : Fin (Probability.dyadicSize Q),
        Set.indicator {x | coBad x.2.1.sim ∧ coPairOk j0.val j1.val x.2.1} μ x := by
    simp only [PMF.toOuterMeasure_apply, tsum_fintype]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ μ.support
    · by_cases hbad : coBad x.2.1.sim
      · obtain ⟨_, _, i0, i1, hi0, hi1, _, _, _, _, _, _, hok⟩ := F.coBad_exists_pair
          (F.runWith_coTracked_inv_and_antiMono (idx0 := 0) (idx1 := 1) ha prog
            (F.coTrackedInv_init msgLen d a) hx).1 hbad
        have hstep : x.2.1.step ≤ Q := by simpa [coTrackedInit] using F.coTracked_step_le hQ hx
        have hi0' : i0 < Probability.dyadicSize Q :=
          lt_of_lt_of_le (lt_of_lt_of_le hi0 hstep) (Probability.lt_dyadicSize Q).le
        have hi1' : i1 < Probability.dyadicSize Q :=
          lt_of_lt_of_le (lt_of_lt_of_le hi1 hstep) (Probability.lt_dyadicSize Q).le
        rw [Set.indicator_of_mem (hbad : x ∈ {x | coBad x.2.1.sim})]
        refine Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => bot_le)
          (Finset.mem_univ ⟨i0, hi0'⟩) |>.trans' ?_
        have hx01 : x ∈ {x | coBad x.2.1.sim ∧
            coPairOk (⟨i0, hi0'⟩ : Fin (Probability.dyadicSize Q)).val
              (⟨i1, hi1'⟩ : Fin (Probability.dyadicSize Q)).val x.2.1} := ⟨hbad, hok⟩
        exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ ⟨i1, hi1'⟩) |>.trans'
          (by simp [Set.indicator_of_mem hx01])
      · simp [Set.indicator_of_notMem (show x ∉ {x | coBad x.2.1.sim} from hbad)]
    · have hz : μ x = 0 := by simpa [PMF.mem_support_iff] using hx
      simp [Set.indicator, hz]
  refine h1.trans_eq ?_
  rw [tsum_comm]
  refine (tsum_congr fun _ => tsum_comm).trans ?_
  simp only [tsum_fintype, PMF.toOuterMeasure_apply]

private theorem eval_sampleDyadicPair_eq {Q : ℕ} (g : ℕ → ℕ → ProbComp Bool) :
    ((Probability.dyadicSize Q : ENNReal) ^ 2) *
      ProbComp.eval (do
        let i0 ← ProbComp.sampleDyadicIndex Q
        let i1 ← ProbComp.sampleDyadicIndex Q
        g i0 i1) true =
      ∑ i0 : Fin (Probability.dyadicSize Q), ∑ i1 : Fin (Probability.dyadicSize Q),
        ProbComp.eval (g i0.val i1.val) true := by
  simp only [ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex, PMF.bind_map,
    PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype,
    Function.comp_def]
  have hne0 : (Probability.dyadicSize Q : ENNReal) ≠ 0 := by
    exact_mod_cast (Probability.dyadicSize_pos Q).ne'
  have hnetop : (Probability.dyadicSize Q : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i0 _ => ?_
  rw [sq, ← mul_assoc, mul_assoc _ _ (Probability.dyadicSize Q : ENNReal)⁻¹,
    ENNReal.mul_inv_cancel hne0 hnetop, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i1 _ => ?_
  rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

private theorem eval_run_interpret_decide_eq {α State : Type}
    (h : Bool × List Bool → State → ProbComp (List Bool × State))
    (prog : WordOracleComp Bool α) (s : State) (P : α × State → Prop) [DecidablePred P] :
    ProbComp.eval (do
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) h) prog).run s
      pure (decide (P out))) true =
    (ProbOracleComp.runWith (fun req x => ProbComp.eval (h req x)) prog s).toOuterMeasure
      {y | P y} := by
  classical
  rw [ProbComp.eval_bind, ProbOracleComp.eval_run_interpret_eq_runWith,
    PMF.toOuterMeasure_apply, PMF.bind_apply]
  refine tsum_congr fun y => ?_
  by_cases hy : P y <;> simp [Set.indicator, hy]

private theorem prob_coTracked_win_le_coCut {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {prog : WordOracleComp Bool Bool} {Q : ℕ} (hQ : prog.IsQueryBounded Q) :
    ((ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog (coTrackedInit, false)).map fun x => coBadBool x.2.1.sim) true ≤
      ((Probability.dyadicSize Q : ENNReal) ^ 2) *
        ProbComp.eval (do
          let i0 ← ProbComp.sampleDyadicIndex Q
          let i1 ← ProbComp.sampleDyadicIndex Q
          let out ← (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (F.coCutStep msgLen d i0 i1 m0 m1)) prog).run COCutState.init
          pure (decide (F.coCutTarget d out.2 = F.encode d ((a * a) • F.generator d)))) true := by
  classical
  let μ := ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
    prog (coTrackedInit, false)
  have hlhs : (μ.map fun x => coBadBool x.2.1.sim) true =
      μ.toOuterMeasure {x | coBad x.2.1.sim} := by
    rw [PMF.toOuterMeasure_apply, PMF.map_apply]
    refine tsum_congr fun x => ?_
    by_cases hb : coBadBool x.2.1.sim <;> simp [Set.indicator, hb, coBad_iff_coBadBool]
  rw [hlhs, eval_sampleDyadicPair_eq]
  refine (F.coTracked_toOuterMeasure_bad_le_sum ha hQ).trans ?_
  refine Finset.sum_le_sum fun i0 _ => Finset.sum_le_sum fun i1 _ => ?_
  rw [eval_run_interpret_decide_eq]
  by_cases hne : i0.val = i1.val
  · have h0 : μ.toOuterMeasure {x | coBad x.2.1.sim ∧ coPairOk i0.val i1.val x.2.1} = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
      intro x
      by_cases hx : coBad x.2.1.sim ∧ coPairOk i0.val i1.val x.2.1
      · exact False.elim (hx.2.1 hne)
      · simp [Set.indicator, hx]
    rw [h0]; exact bot_le
  · refine F.runWith_coTracked_le_coCut ha hne hm0 hm1 prog (fun x => coBad x.2.1.sim)
      (fun y => F.coCutTarget d y.2 = F.encode d ((a * a) • F.generator d))
      (fun r t' c' hinv' hok' hm' hbad' => ?_) (F.coTrackedInv_init msgLen d a)
      (coCutMatch_init i0.val i1.val)
    obtain ⟨k0, k1, _, _, _, _, ht', he0, he1, hsub, hmem0, hmem1, _⟩ :=
      F.coBad_exists_pair hinv' hbad'
    have ⟨_, _, hk0, hk1⟩ := hok'.2 k0 k1 ht'
    have hcap0 : c'.cap0 = some k0 := hm'.2.2.2.2.2.1 k0 ((hk0 _ hmem0 rfl) ▸ hmem0)
    have hcap1 : c'.cap1 = some k1 := hm'.2.2.2.2.2.2.1 k1 ((hk1 _ hmem1 rfl) ▸ hmem1)
    simp [coCutTarget, hcap0, hcap1, he0, he1, hsub]

private noncomputable def coZeroEventGame (setup : ℕ → PMF F.Desc) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a => PMF.pure (decide (a = 0))

private theorem bind_apply_le_add_mul {α β : Type} (μ : PMF α)
    (G H₁ H₂ : α → PMF β) (c : ENNReal) (y : β)
    (hpt : ∀ a ∈ μ.support, G a y ≤ H₁ a y + c * H₂ a y) :
    (μ.bind G) y ≤ (μ.bind H₁) y + c * (μ.bind H₂) y := by
  rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  rw [show (∑' a, c * (μ a * H₂ a y)) = ∑' a, μ a * (c * H₂ a y) from
    tsum_congr fun a => mul_left_comm c (μ a) (H₂ a y)]
  rw [← tsum_add (α := ENNReal)]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [← mul_add]
    exact mul_le_mul_right (hpt a ha) _
  · have hz : μ a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [hz]

private theorem coSimBadOrZero_inner_le {msgLen : ℕ}
    (gen : F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ d m, m ∈ (ProbComp.eval (gen d)).support →
      m.1.length = msgLen ∧ m.2.length = msgLen)
    (R : List Bool → WordOracleComp Bool Bool) {c deg QMax : ℕ} (n : ℕ) (d : F.Desc)
    (hQb : ∀ a : ZMod (F.order d), a ≠ 0 →
      let inp := encProd F.encDesc encBits (d, F.encode d (a • F.generator d))
      let Q := c * (n + inp.length + 2) ^ deg
      (R inp).IsQueryBounded Q ∧ Q ≤ QMax) :
    ((ProbComp.eval (gen d)).bind fun msgs =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        if a = 0 then PMF.pure true
        else (ProbOracleComp.runWith
          (F.coSimJointHandler msgLen d (F.coKeysOfExp d a) msgs.1 msgs.2)
          (R (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
          (⟨[], false, none, none, false⟩, false)).map fun x => coBadBool x.2.1) true ≤
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a => PMF.pure (decide (a = 0))) true +
      (((2 * (QMax + 1)) ^ 2 : ℕ) : ENNReal) *
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (ProbComp.eval (F.coToSqDH (fun _ => gen) (fun _ => R) c deg n d
            (F.encode d (a • F.generator d)))).bind fun guess =>
              PMF.pure (decide (guess = F.encode d ((a * a) • F.generator d)))) true := by
  have hzero : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      PMF.pure (decide (a = 0))) true =
      ((ProbComp.eval (gen d)).bind fun _ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a => PMF.pure (decide (a = 0)))
        true := by rw [PMF.bind_const]
  have hsq : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (ProbComp.eval (F.coToSqDH (fun _ => gen) (fun _ => R) c deg n d
        (F.encode d (a • F.generator d)))).bind fun guess =>
          PMF.pure (decide (guess = F.encode d ((a * a) • F.generator d)))) =
      (ProbComp.eval (gen d)).bind fun msgs =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a => ProbComp.eval (do
          let Q := c * (n + (encProd F.encDesc encBits
            (d, F.encode d (a • F.generator d))).length + 2) ^ deg
          let i0 ← ProbComp.sampleDyadicIndex Q
          let i1 ← ProbComp.sampleDyadicIndex Q
          let out ← (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (F.coCutStep msgs.1.length d i0 i1 msgs.1 msgs.2))
            (R (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))).run
              COCutState.init
          pure (decide (F.coCutTarget d out.2 = F.encode d ((a * a) • F.generator d)))) := by
    dsimp only [coToSqDH]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]; rfl
  rw [hzero, hsq]
  refine bind_apply_le_add_mul _ _ _ _ _ true fun msgs hms => ?_
  refine bind_apply_le_add_mul _ _ _ _ _ true fun a _ => ?_
  by_cases ha : a = 0
  · subst ha; simp
  · simp only [ha, ↓reduceIte, decide_false, PMF.pure_apply,
      show (true = false) ↔ False by decide, zero_add]
    rw [show ((⟨[], false, none, none, false⟩, false) : COSimState × Bool) =
        ((coTrackedInit, false).1.sim, (coTrackedInit, false).2) from rfl,
      ← F.runWith_coTrackedHandler_map (st := (coTrackedInit, false)), PMF.map_comp,
      Function.comp_def]
    have ⟨hQb1, hQle⟩ := hQb a ha
    have ⟨hm0, hm1⟩ := hgenLen d msgs hms
    have hwin := F.prob_coTracked_win_le_coCut ha hm0 hm1 hQb1
    rw [hm0]
    refine hwin.trans (mul_le_mul_left ?_ _)
    have hdy : Probability.dyadicSize (c * (n + (encProd F.encDesc encBits
        (d, F.encode d (a • F.generator d))).length + 2) ^ deg) ≤ 2 * (QMax + 1) :=
      (Probability.dyadicSize_le _).trans (by omega)
    exact_mod_cast Nat.pow_le_pow_left hdy 2

private theorem succProbability_coSimBadOrZeroGame_le
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n)
    (R : ℕ → List Bool → WordOracleComp Bool Bool) {n c deg QMax : ℕ}
    (hQb : ∀ d ∈ (setup n).support, ∀ a : ZMod (F.order d), a ≠ 0 →
      let inp := encProd F.encDesc encBits (d, F.encode d (a • F.generator d))
      let Q := c * (n + inp.length + 2) ^ deg
      (R n inp).IsQueryBounded Q ∧ Q ≤ QMax) :
    (Game.succProbability (F.coSimBadOrZeroGame setup msgLen gen R n) : ℝ) ≤
      Game.succProbability (F.coZeroEventGame setup n) +
        ((2 * (QMax + 1) : ℕ) : ℝ) ^ 2 *
          Game.succProbability (F.coSqDHGame setup (F.coToSqDH gen R c deg) n) := by
  let M : ℕ := (2 * (QMax + 1)) ^ 2
  have hENN : (F.coSimBadOrZeroGame setup msgLen gen R n) true ≤
      (F.coZeroEventGame setup n) true +
        (M : ENNReal) * (F.coSqDHGame setup (F.coToSqDH gen R c deg) n) true := by
    unfold coSimBadOrZeroGame coZeroEventGame coSqDHGame Game.withSetup
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    conv_rhs => arg 2; arg 1; ext d; rw [mul_left_comm]
    rw [← tsum_add (α := ENNReal)]
    refine tsum_le_tsum fun d => ?_
    by_cases hd : d ∈ (setup n).support
    · rw [← mul_add]
      have hco : ∀ pk, F.coToSqDH (fun _ => gen n) (fun _ => R n) c deg n d pk =
          F.coToSqDH gen R c deg n d pk := fun _ => rfl
      dsimp only [M]
      exact mul_le_mul_right (by simpa only [hco, ProbComp.eval_uniform] using
        F.coSimBadOrZero_inner_le (gen n) (hgenLen n) (R n) n d (hQb d hd)) _
    · have hz : setup n d = 0 := by simpa [PMF.mem_support_iff] using hd
      simp [hz]
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ true,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) (PMF.apply_ne_top _ true)⟩) hENN
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ true)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) (PMF.apply_ne_top _ true)),
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, M, Nat.cast_pow] using hreal

/-! ### Reduction from Square-DH to CDH and final privacy theorems -/

private noncomputable def coTrivialZeroCDH :
    ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool) :=
  fun _ p => pure (F.encode p.1 0)

private theorem isPPTOn_coTrivialZeroCDH :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      fun x => F.coTrivialZeroCDH x.1 x.2 := by
  have hd : ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool × List Bool => x.2.1)
      F.toPrimeOrderGroupFamily.encWordCDHInput F.encDesc := by fun_prop
  exact (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd).isPPTOn

private theorem succProbability_coZeroEventGame_le_cdhWordGame (setup : ℕ → PMF F.Desc)
    (n : ℕ) :
    Game.succProbability (F.coZeroEventGame setup n) ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup F.coTrivialZeroCDH n) := by
  refine Game.succProbability_mono ?_
  unfold coZeroEventGame PrimeOrderGroupFamily.cdhWordGame Game.withSetup coTrivialZeroCDH
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun d _ =>
    PMF.bind_apply_mono_on_support _ _ fun a _ => ?_
  by_cases ha : a = 0
  · subst ha; simp [PMF.bind_const]
  · simp [ha]

/-- Word-level Square-DH to CDH reduction: solves exact group order `2` directly, and for odd
prime order `q` queries `sqAdv` on `u + v` and `u - v` and computes `4⁻¹ • (z₁ - z₂)`. -/
noncomputable def sqDHToCDH
    (sqAdv : ℕ → F.Desc → List Bool → ProbComp (List Bool))
    (n : ℕ) (p : F.Desc × List Bool × List Bool) : ProbComp (List Bool) :=
  let (d, u, v) := p
  let gWord := F.encode d (F.generator d)
  if decide (F.order d < 3) then
    pure (if u == gWord && v == gWord then gWord else F.encode d 0)
  else do
    let z1 ← sqAdv n d (F.add (d, u, v))
    let z2 ← sqAdv n d (F.add (d, u, F.smul (d, F.order d - 1, v)))
    let inv2 := (F.order d + 1) / 2
    pure (F.smul (d, inv2 * inv2, F.add (d, z1, F.smul (d, F.order d - 1, z2))))

/-- `sqDHToCDH` preserves uniform strict PPT whenever `sqAdv` is uniform strict PPT. -/
theorem isPPTOn_sqDHToCDH
    {sqAdv : ℕ → F.Desc → List Bool → ProbComp (List Bool)}
    (hSq : IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      fun p => sqAdv p.1 p.2.1 p.2.2) :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      fun x => F.sqDHToCDH sqAdv x.1 x.2 := by
  have hcongr : IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x =>
        let gWord := F.encode x.2.1 (F.generator x.2.1)
        if decide (F.order x.2.1 < 3) then
          pure (if x.2.2.1 == gWord && x.2.2.2 == gWord then gWord else F.encode x.2.1 0)
        else do
          let z1 ← sqAdv x.1 x.2.1 (F.add (x.2.1, x.2.2.1, x.2.2.2))
          let z2 ← sqAdv x.1 x.2.1
            (F.add (x.2.1, x.2.2.1, F.smul (x.2.1, F.order x.2.1 - 1, x.2.2.2)))
          let inv2 := (F.order x.2.1 + 1) / 2
          pure (F.smul (x.2.1, inv2 * inv2,
            F.add (x.2.1, z1, F.smul (x.2.1, F.order x.2.1 - 1, z2))))) := by
    have hc : ComputableInPolyTime
        (fun x : ℕ × F.Desc × List Bool × List Bool => decide (F.order x.2.1 < 3))
        F.toPrimeOrderGroupFamily.encWordCDHInput encBool := by fun_prop
    refine isPPTOn_cond hc ?_ ?_
    · have hd : ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool × List Bool => x.2.1)
          F.toPrimeOrderGroupFamily.encWordCDHInput F.encDesc := by fun_prop
      have hu : ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool × List Bool => x.2.2.1)
          F.toPrimeOrderGroupFamily.encWordCDHInput encBits := by fun_prop
      have hv : ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool × List Bool => x.2.2.2)
          F.toPrimeOrderGroupFamily.encWordCDHInput encBits := by fun_prop
      have hg := F.computableInPolyTime_generator.comp hd
      have hz := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
      exact (ComputableInPolyTime.ite' ((hu.beq hg).bool_and' (hv.beq hg)) hg hz).isPPTOn
    · have hd : ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool × List Bool => x.2.1)
          F.toPrimeOrderGroupFamily.encWordCDHInput F.encDesc := by fun_prop
      have hadd1 : ComputableInPolyTime
          (fun x : ℕ × F.Desc × List Bool × List Bool => F.add (x.2.1, x.2.2.1, x.2.2.2))
          F.toPrimeOrderGroupFamily.encWordCDHInput encBits := by fun_prop
      have hsub1 : ComputableInPolyTime
          (fun x : ℕ × F.Desc × List Bool × List Bool =>
            F.add (x.2.1, x.2.2.1, F.smul (x.2.1, F.order x.2.1 - 1, x.2.2.2)))
          F.toPrimeOrderGroupFamily.encWordCDHInput encBits := by fun_prop
      have hs1 : IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits fun x =>
          sqAdv x.1 x.2.1 (F.add (x.2.1, x.2.2.1, x.2.2.2)) :=
        hSq.preprocess (prepare := fun x : ℕ × F.Desc × List Bool × List Bool =>
          (x.1, x.2.1, F.add (x.2.1, x.2.2.1, x.2.2.2))) (by fun_prop)
      have hs2 : IsPPTOn (encProd F.toPrimeOrderGroupFamily.encWordCDHInput encBits) encBits
          fun p => sqAdv p.1.1 p.1.2.1
            (F.add (p.1.2.1, p.1.2.2.1, F.smul (p.1.2.1, F.order p.1.2.1 - 1, p.1.2.2.2))) :=
        hSq.preprocess (prepare := fun p : (ℕ × F.Desc × List Bool × List Bool) × List Bool =>
          (p.1.1, p.1.2.1,
            F.add (p.1.2.1, p.1.2.2.1, F.smul (p.1.2.1, F.order p.1.2.1 - 1, p.1.2.2.2))))
          (by fun_prop)
      have hfin : IsPPTOn (encProd (encProd F.toPrimeOrderGroupFamily.encWordCDHInput encBits)
            encBits) encBits
          (fun q =>
            let inv2 := (F.order q.1.1.2.1 + 1) / 2
            pure (F.smul (q.1.1.2.1, inv2 * inv2,
              F.add (q.1.1.2.1, q.1.2, F.smul (q.1.1.2.1, F.order q.1.1.2.1 - 1, q.2))))) :=
        (show ComputableInPolyTime
          (fun q : ((ℕ × F.Desc × List Bool × List Bool) × List Bool) × List Bool =>
            let inv2 := (F.order q.1.1.2.1 + 1) / 2
            F.smul (q.1.1.2.1, inv2 * inv2,
              F.add (q.1.1.2.1, q.1.2, F.smul (q.1.1.2.1, F.order q.1.1.2.1 - 1, q.2))))
          (encProd (encProd F.toPrimeOrderGroupFamily.encWordCDHInput encBits) encBits)
          encBits by fun_prop).isPPTOn
      exact hs1.bind_pair (hs2.bind_pair hfin)
  exact hcongr.congr fun ⟨_, _, _, _⟩ => rfl

private theorem sqDHToCDH_orderTwo_succ (n : ℕ) (d : F.Desc) (h2 : F.order d = 2)
    (sqAdv : ℕ → F.Desc → List Bool → ProbComp (List Bool)) :
    (F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d) (F.sqDHToCDH sqAdv) n) true =
      1 := by
  have hlt : F.order d < 3 := by omega
  unfold PrimeOrderGroupFamily.cdhWordGame Game.withSetup sqDHToCDH
  simp only [hlt, decide_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  have h1 : ∀ a b : ZMod (F.order d),
      (decide ((if (F.encode d (a • F.generator d) == F.encode d (F.generator d) &&
            F.encode d (b • F.generator d) == F.encode d (F.generator d)) = true then
          F.encode d (F.generator d)
        else F.encode d 0) = F.encode d ((a * b) • F.generator d))) = true := by
    intro a b
    have hlt_a : a.val < 2 := h2 ▸ a.val_lt
    have hlt_b : b.val < 2 := h2 ▸ b.val_lt
    have hgen0 : F.encode d (F.generator d) ≠ F.encode d 0 :=
      fun h => F.generator_ne_zero d (F.encode_injective d h)
    have h0g : (F.encode d 0 == F.encode d (F.generator d)) = false :=
      beq_false_of_ne hgen0.symm
    have h1z : (1 : ZMod (F.order d)) • F.generator d = F.generator d := one_smul _ _
    have h0z : (0 : ZMod (F.order d)) • F.generator d = 0 := zero_smul _ _
    have ha01 : a.val = 0 ∨ a.val = 1 := by omega
    have hb01 : b.val = 0 ∨ b.val = 1 := by omega
    rcases ha01 with ha | ha <;> rcases hb01 with hb | hb
    · have ha' : a = 0 := by rw [← ZMod.natCast_zmod_val a, ha, Nat.cast_zero]
      have hb' : b = 0 := by rw [← ZMod.natCast_zmod_val b, hb, Nat.cast_zero]
      simp [ha', hb', h0z, h0g]
    · have ha' : a = 0 := by rw [← ZMod.natCast_zmod_val a, ha, Nat.cast_zero]
      have hb' : b = 1 := by rw [← ZMod.natCast_zmod_val b, hb, Nat.cast_one]
      simp [ha', hb', h0z, h0g]
    · have ha' : a = 1 := by rw [← ZMod.natCast_zmod_val a, ha, Nat.cast_one]
      have hb' : b = 0 := by rw [← ZMod.natCast_zmod_val b, hb, Nat.cast_zero]
      simp [ha', hb', h0z, h1z, h0g]
    · have ha' : a = 1 := by rw [← ZMod.natCast_zmod_val a, ha, Nat.cast_one]
      have hb' : b = 1 := by rw [← ZMod.natCast_zmod_val b, hb, Nat.cast_one]
      simp [ha', hb', h1z]
  simp_rw [h1]
  simp [PMF.bind_const]

private theorem zmod_two_mul_half_add_one (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) :
    (2 : ZMod q) * (((q + 1) / 2 : ℕ) : ZMod q) = 1 := by
  rcases hq.odd_of_ne_two h2 with ⟨k, hk⟩
  have hdiv : 2 * ((q + 1) / 2) = q + 1 := by omega
  rw [← Nat.cast_two, ← Nat.cast_mul, hdiv, Nat.cast_add, ZMod.natCast_self, zero_add,
    Nat.cast_one]

private def coPolarEquiv (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) :
    ZMod q × ZMod q ≃ ZMod q × ZMod q where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun p :=
    let inv2 : ZMod q := (((q + 1) / 2 : ℕ) : ZMod q)
    (inv2 * (p.1 + p.2), inv2 * (p.1 - p.2))
  left_inv p := by
    have h2m := zmod_two_mul_half_add_one q hq h2
    ext <;> dsimp
    · linear_combination p.1 * h2m
    · linear_combination p.2 * h2m
  right_inv p := by
    have h2m := zmod_two_mul_half_add_one q hq h2
    ext <;> dsimp
    · linear_combination p.1 * h2m
    · linear_combination p.2 * h2m

private theorem sqDHToCDH_odd_pt (n : ℕ) (d : F.Desc) (hn2 : ¬ F.order d < 3)
    (sqAdv : ℕ → F.Desc → List Bool → ProbComp (List Bool)) (a b : ZMod (F.order d)) :
    let q := F.order d
    let inv2 := (q + 1) / 2
    ProbComp.eval (sqAdv n d (F.encode d ((a + b) • F.generator d)))
        (F.encode d (((a + b) * (a + b)) • F.generator d)) *
      ProbComp.eval (sqAdv n d (F.encode d ((a - b) • F.generator d)))
        (F.encode d (((a - b) * (a - b)) • F.generator d)) ≤
      ((ProbComp.eval (sqAdv n d (F.add (d, F.encode d (a • F.generator d),
        F.encode d (b • F.generator d))))).bind fun z1 =>
        (ProbComp.eval (sqAdv n d (F.add (d, F.encode d (a • F.generator d),
          F.smul (d, q - 1, F.encode d (b • F.generator d)))))).bind fun z2 =>
          PMF.pure (decide (F.smul (d, inv2 * inv2,
            F.add (d, z1, F.smul (d, q - 1, z2))) = F.encode d ((a * b) • F.generator d))))
        true := by
  dsimp only
  have h2 : F.order d ≠ 2 := by have := (F.prime_order d).two_le; omega
  have h2m := zmod_two_mul_half_add_one (F.order d) (F.prime_order d) h2
  have hsub1 : ((F.order d - 1 : ℕ) : ZMod (F.order d)) = -1 := by
    rw [Nat.cast_sub (F.prime_order d).pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hpk1 : F.add (d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)) =
      F.encode d ((a + b) • F.generator d) := by rw [F.add_encode, add_smul]
  have hpk2 : F.add (d, F.encode d (a • F.generator d),
        F.smul (d, F.order d - 1, F.encode d (b • F.generator d))) =
      F.encode d ((a - b) • F.generator d) := by
    rw [F.smul_encode, hsub1, neg_one_smul, F.add_encode, ← sub_eq_add_neg, sub_smul]
  have hex : F.smul (d, ((F.order d + 1) / 2) * ((F.order d + 1) / 2),
        F.add (d, F.encode d (((a + b) * (a + b)) • F.generator d),
          F.smul (d, F.order d - 1, F.encode d (((a - b) * (a - b)) • F.generator d)))) =
      F.encode d ((a * b) • F.generator d) := by
    rw [F.smul_encode, hsub1, neg_one_smul, F.add_encode, ← sub_eq_add_neg,
      F.smul_encode, ← sub_smul, smul_smul]
    refine congrArg (fun k : ZMod (F.order d) => F.encode d (k • F.generator d)) ?_
    rw [Nat.cast_mul]
    linear_combination (2 * (((F.order d + 1) / 2 : ℕ) : ZMod (F.order d)) + 1) * (a * b) * h2m
  rw [hpk1, hpk2, PMF.bind_apply]
  refine (le_tsum (f := fun z1 => ProbComp.eval _ z1 * _)
    (F.encode d (((a + b) * (a + b)) • F.generator d))).trans' ?_
  refine mul_le_mul_right ?_ _
  rw [PMF.bind_apply]
  refine (le_tsum (f := fun z2 => ProbComp.eval _ z2 * _)
    (F.encode d (((a - b) * (a - b)) • F.generator d))).trans' ?_
  simp [hex]

private theorem sqDHToCDH_odd_succ_ge (n : ℕ) (d : F.Desc) (hn2 : ¬ F.order d < 3)
    (sqAdv : ℕ → F.Desc → List Bool → ProbComp (List Bool)) :
    ((F.coSqDHGame (fun _ => PMF.pure d) sqAdv n) true) ^ 2 ≤
      (F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (F.sqDHToCDH sqAdv) n) true := by
  have h2 : F.order d ≠ 2 := by have := (F.prime_order d).two_le; omega
  let q := F.order d
  let pSucc (s : ZMod q) : ENNReal :=
    ProbComp.eval (sqAdv n d (F.encode d (s • F.generator d)))
      (F.encode d ((s * s) • F.generator d))
  have hG : (F.coSqDHGame (fun _ => PMF.pure d) sqAdv n) true =
      ∑ s : ZMod q, (q : ENNReal)⁻¹ * pSucc s := by
    unfold coSqDHGame Game.withSetup
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype]
    refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
    simp [pSucc, PMF.pure_apply]
  have hsq : (∑ s : ZMod q, (q : ENNReal)⁻¹ * pSucc s) ^ 2 =
      ∑ p : ZMod q × ZMod q, (q : ENNReal)⁻¹ * ((q : ENNReal)⁻¹ * (pSucc p.1 * pSucc p.2)) := by
    rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ => by ring
  rw [hG, hsq, ← (coPolarEquiv q (F.prime_order d) h2).sum_comp, Fintype.sum_prod_type]
  unfold PrimeOrderGroupFamily.cdhWordGame Game.withSetup sqDHToCDH
  simp only [hn2, decide_false, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  rw [PMF.bind_apply]
  simp only [PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  rw [PMF.bind_apply]
  simp only [PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype]
  exact Finset.sum_le_sum fun b _ => mul_le_mul_right (F.sqDHToCDH_odd_pt n d hn2 sqAdv a b) _

private theorem sqDH_to_cdh_bound (setup : ℕ → PMF F.Desc)
    (sqAdv : ℕ → F.Desc → List Bool → ProbComp (List Bool)) (n : ℕ) :
    (Game.succProbability (F.coSqDHGame setup sqAdv n) : ℝ) ^ 2 ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup (F.sqDHToCDH sqAdv) n) := by
  let G (d : F.Desc) := F.coSqDHGame (fun _ => PMF.pure d) sqAdv n
  let H (d : F.Desc) :=
    F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d) (F.sqDHToCDH sqAdv) n
  have hbind := Game.sq_sub_mul_le_bind (κ := 0) (setup n) G H fun d _ => ?_
  · have hG : (setup n).bind G = F.coSqDHGame setup sqAdv n := by
      simp [G, coSqDHGame, Game.withSetup, ProbComp.eval_bind]
    have hH : (setup n).bind H =
        F.toPrimeOrderGroupFamily.cdhWordGame setup (F.sqDHToCDH sqAdv) n := by
      simp [H, PrimeOrderGroupFamily.cdhWordGame, Game.withSetup, ProbComp.eval_bind]
    simpa only [hG, hH, zero_mul, sub_zero] using hbind
  · by_cases hlt : F.order d < 3
    · have h2 : F.order d = 2 := by have := (F.prime_order d).two_le; omega
      have hs1 : Game.succProbability (H d) = 1 := by
        dsimp only [H]
        rw [Game.succProbability, F.sqDHToCDH_orderTwo_succ n d h2 sqAdv, ENNReal.toNNReal_one]
      have hs0 : (Game.succProbability (G d) : ℝ) ≤ 1 := by
        simpa [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using
          Probability.PMF.toReal_apply_le_one (G d) true
      rw [hs1, NNReal.coe_one, zero_mul, sub_zero]
      exact pow_le_one₀ (NNReal.coe_nonneg _) hs0
    · have hENN := F.sqDHToCDH_odd_succ_ge n d hlt sqAdv
      have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ true) hENN
      rw [ENNReal.toReal_pow] at hreal
      simpa [G, H, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, sub_zero] using hreal

private theorem exists_coPkWord_length_polyBound
    {descBound : ℕ → ℕ} (hdesc : PolynomiallyBounded descBound) :
    ∃ pkBound : ℕ → ℕ, PolynomiallyBounded pkBound ∧
      ∀ n d (a : ZMod (F.order d)), (F.encDesc d).length ≤ descBound n →
        (F.encode d (a • F.generator d)).length ≤ pkBound n := by
  have hsmul : ComputableInPolyTime
      (fun p : F.Desc × ℕ => F.smul (p.1, p.2, F.encode p.1 (F.generator p.1)))
      (encProd F.encDesc encNat) encBits := by fun_prop
  obtain ⟨cs, ds, hs⟩ := hsmul.polyBounded_length.exists_le
  obtain ⟨co, do_, ho⟩ := F.computableInPolyTime_order.polyBounded_length.exists_le
  let pkBound (n : ℕ) : ℕ :=
    cs * (2 * descBound n + 2 * (co * (descBound n + 1) ^ do_) + 4) ^ ds
  refine ⟨pkBound, ?_, fun n d a hd => ?_⟩
  · dsimp only [pkBound]; fun_prop
  · have ha_len : (encNat a.val).length ≤ co * (descBound n + 1) ^ do_ := by
      have h1 : (encNat a.val).length ≤ (encNat (F.order d)).length := by
        simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.size_le_size a.val_lt.le
      exact h1.trans ((ho d).trans (Nat.mul_le_mul_left co (Nat.pow_le_pow_left (by omega) do_)))
    have hinp : (encProd F.encDesc encNat (d, a.val)).length + 1 ≤
        2 * descBound n + 2 * (co * (descBound n + 1) ^ do_) + 4 := by
      have : (encProd F.encDesc encNat (d, a.val)).length ≤
          2 * (F.encDesc d).length + 2 * (encNat a.val).length + 3 := by enc_len
      omega
    have hsm := (hs (d, a.val)).trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left hinp ds))
    simpa only [F.smul_encode, ZMod.natCast_zmod_val, encBits_apply] using hsm

private theorem coSenderPrivacy_adv_bound (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n)
    (R : ℕ → List Bool → WordOracleComp Bool Bool) {descBound pkBound : ℕ → ℕ}
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n)
    (hpk : ∀ n d (a : ZMod (F.order d)),
      (F.encDesc d).length ≤ descBound n → (F.encode d (a • F.generator d)).length ≤ pkBound n)
    {c deg : ℕ} (hQuery : ∀ n input, (R n input).IsQueryBounded (c * (n + input.length + 2) ^ deg))
    (n : ℕ) :
    let QMax := c * (n + (2 * descBound n + 2 * pkBound n + 3) + 2) ^ deg
    (Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (coSenderIdealGame setup gen (F.coSim msgLen R) n) : ℝ) ≤
      ((1 / 2 ^ n : ℝ≥0) : ℝ) + ((1 / 2 ^ n : ℝ≥0) : ℝ) +
        Game.succProbability (F.coZeroEventGame setup n) +
        ((2 * (QMax + 1) : ℕ) : ℝ) ^ 2 * NNReal.sqrt (Game.succProbability
          (F.toPrimeOrderGroupFamily.cdhWordGame setup
            (F.sqDHToCDH (F.coToSqDH gen R c deg)) n)) := by
  intro QMax
  have hQb : ∀ d ∈ (setup n).support, ∀ a : ZMod (F.order d), a ≠ 0 →
      let inp := encProd F.encDesc encBits (d, F.encode d (a • F.generator d))
      let Q := c * (n + inp.length + 2) ^ deg
      (R n inp).IsQueryBounded Q ∧ Q ≤ QMax := by
    intro d hd a _ inp Q
    refine ⟨hQuery n inp, Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ deg)⟩
    have hlenInp : inp.length ≤ 2 * descBound n + 2 * pkBound n + 3 := by
      have hlen0 : inp.length ≤
          2 * (F.encDesc d).length + 2 * (F.encode d (a • F.generator d)).length + 3 := by
        dsimp only [inp]; enc_len
      have h1 := hsetup n d hd
      have h2 := hpk n d a h1
      omega
    omega
  have h1 := F.advantage_coSenderRealGame_coRealUniformGame_le setup msgLen gen R n
  have h2 := F.advantage_coRealUniform_coSimJointUniform_le setup msgLen gen hgenLen R n
  have h3 := (Game.advantage_comm _ _).le.trans
    (F.advantage_coSimJointUniform_coSenderIdeal_le setup msgLen gen R n)
  have htri : Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (coSenderIdealGame setup gen (F.coSim msgLen R) n) ≤
      (1 / 2 ^ n : ℝ≥0) +
        Game.succProbability (F.coSimBadOrZeroGame setup msgLen gen R n) +
        (1 / 2 ^ n : ℝ≥0) := by
    calc Game.advantage (F.coSenderRealGame setup msgLen gen R n)
          (coSenderIdealGame setup gen (F.coSim msgLen R) n)
        ≤ Game.advantage (F.coSenderRealGame setup msgLen gen R n)
            (F.coRealUniformGame setup msgLen gen R n) +
          Game.advantage (F.coRealUniformGame setup msgLen gen R n)
            (coSenderIdealGame setup gen (F.coSim msgLen R) n) :=
          Game.advantage_triangle _ _ _
      _ ≤ (1 / 2 ^ n : ℝ≥0) +
            (Game.advantage (F.coRealUniformGame setup msgLen gen R n)
              (F.coSimJointUniformGame setup msgLen gen R n) +
            Game.advantage (F.coSimJointUniformGame setup msgLen gen R n)
              (coSenderIdealGame setup gen (F.coSim msgLen R) n)) :=
          add_le_add h1 (Game.advantage_triangle _ _ _)
      _ ≤ (1 / 2 ^ n : ℝ≥0) +
            (Game.succProbability (F.coSimBadOrZeroGame setup msgLen gen R n) +
            (1 / 2 ^ n : ℝ≥0)) := add_le_add le_rfl (add_le_add h2 h3)
      _ = _ := by ring
  have h4 := F.succProbability_coSimBadOrZeroGame_le setup msgLen gen hgenLen R hQb
  have h5 : (Game.succProbability (F.coSqDHGame setup (F.coToSqDH gen R c deg) n) : ℝ) ≤
      NNReal.sqrt (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
        (F.sqDHToCDH (F.coToSqDH gen R c deg)) n)) := by
    rw [Real.coe_sqrt]
    exact Real.le_sqrt_of_sq_le (F.sqDH_to_cdh_bound setup (F.coToSqDH gen R c deg) n)
  have h4' := h4.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h5 (by positivity)))
  have htriR := NNReal.coe_le_coe.mpr htri
  simp only [NNReal.coe_add] at htriR
  linarith

/-- **Computational ROM sender privacy for Chou–Orlandi OT under `CDH`**. -/
theorem CDH.coSenderPrivacy {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    {descBound : ℕ → ℕ} (hdesc : PolynomiallyBounded descBound)
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n)
    {msgLen : ℕ → ℕ} (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    F.COSenderPrivacy setup msgLen := by
  intro gen hgen hgenLen R hR
  refine ⟨F.coSim msgLen R, F.isOraclePPTOn_coSim hlen hR, ?_⟩
  obtain ⟨c, deg, hQuery⟩ := hR.query_bounds
  obtain ⟨pkBound, hpkPoly, hpk⟩ := F.exists_coPkWord_length_polyBound hdesc
  let QMax (n : ℕ) : ℕ := c * (n + (2 * descBound n + 2 * pkBound n + 3) + 2) ^ deg
  have hQMaxPoly : PolynomiallyBounded QMax := by dsimp only [QMax]; fun_prop
  have hWCDH := (F.cdh_iff_encoded setup).mp hCDH
  have hZero := negligible_of_le (hWCDH _ F.isPPTOn_coTrivialZeroCDH)
    (F.succProbability_coZeroEventGame_le_cdhWordGame setup)
  have hSq := (hWCDH _ (F.isPPTOn_sqDHToCDH (F.isPPTOn_coToSqDH hgen hR c deg))).sqrt
  have hBound : ∀ n, (Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (coSenderIdealGame setup gen (F.coSim msgLen R) n) : ℝ) ≤
      ((1 / 2 ^ n : ℝ≥0) : ℝ) + ((1 / 2 ^ n : ℝ≥0) : ℝ) +
        Game.succProbability (F.coZeroEventGame setup n) +
        ((2 * (QMax n + 1) : ℕ) : ℝ) ^ 2 * NNReal.sqrt (Game.succProbability
          (F.toPrimeOrderGroupFamily.cdhWordGame setup
            (F.sqDHToCDH (F.coToSqDH gen R c deg)) n)) := fun n =>
    F.coSenderPrivacy_adv_bound setup msgLen gen hgenLen R hsetup hpk
      (fun m inp => (hQuery m inp).1) n
  negligible using hBound

/-- **Computational ROM sender privacy for deterministic group setups (`CDH`)**. -/
theorem CDH.coSenderPrivacy_pure {F : DecodablePrimeOrderGroupFamily}
    {description : ℕ → F.Desc}
    (hCDH : F.toPrimeOrderGroupFamily.CDH fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {msgLen : ℕ → ℕ} (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    F.COSenderPrivacy (fun n => PMF.pure (description n)) msgLen :=
  CDH.coSenderPrivacy hCDH hdescription
    (fun _ d hd => by rw [PMF.mem_support_pure_iff] at hd; rw [hd]) hlen

/-- **Computational ROM sender privacy under `DDH`** when `1 / order` is negligibly bounded. -/
theorem DDH.coSenderPrivacy {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    {descBound : ℕ → ℕ} (hdesc : PolynomiallyBounded descBound)
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0))
    {msgLen : ℕ → ℕ} (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    F.COSenderPrivacy setup msgLen :=
  CDH.coSenderPrivacy (hDDH.cdh hm0 hm hinv) hdesc hsetup hlen

end

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
