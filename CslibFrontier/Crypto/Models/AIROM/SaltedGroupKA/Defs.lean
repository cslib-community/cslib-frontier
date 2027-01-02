/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.Trace
import Mathlib.Tactic.Ring

/-!
# Salted Random-Oracle Group Key Agreement: Adaptive Games, BD-CDH, and Query Bounds

Defines the adaptive multi-session real-vs-random (`saltedGroupKARealExperiment` /
`saltedGroupKARandExperiment`) and left-vs-right (`saltedGroupKALRExperiment`) session-key
indistinguishability experiments and `AI-ROM` games for salted Burmester-Desmedt group key
agreement, allowing up to `q` adaptive honest `.execute` queries on `sid != testSid` both before
and after the single `.test` query.

Also defines the standalone trapdoor-free BD-CDH game (`saltedBDCDHExperiment` /
`saltedBDCDHGame`), the blind query-hitting and query-extraction BD-CDH experiments
(`saltedGroupKAHitExperiment`, `saltedGroupKAExtractCDHExperiment`,
`saltedGroupKALRExtractCDHExperiment`), and their query bounds.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedGroupKA.saltedGroupKAPostLoop`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.saltedGroupKAPreLoop`: adaptive post-test and pre-test
  multi-session loops.
* `Cslib.Crypto.AIROM.SaltedGroupKA.saltedGroupKARealExperiment`,
  `saltedGroupKARandExperiment`, `saltedGroupKALRExperiment`,
  `saltedGroupKARealGame`, `saltedGroupKARandGame`, `saltedGroupKALRGame`: adaptive session-key
  indistinguishability experiments and `AI-ROM` games.
* `Cslib.Crypto.AIROM.SaltedGroupKA.saltedBDCDHExperiment`, `saltedBDCDHGame`,
  `bdTraceEmit`, `saltedGroupKAHitExperiment`, `saltedGroupKAExtractCDHExperiment`,
  `saltedGroupKALRExtractCDHExperiment`: trapdoor-free BD-CDH and query-hitting/extraction
  experiments.

## Main results

* `Cslib.Crypto.AIROM.SaltedGroupKA.isQueryBounded_saltedGroupKARealExperiment`,
  `isQueryBounded_saltedGroupKARandExperiment`, `isQueryBounded_saltedGroupKALRExperiment`,
  `isQueryBounded_saltedBDCDHExperiment`, `isQueryBounded_saltedGroupKAHitExperiment`,
  `isQueryBounded_saltedGroupKAExtractCDHExperiment`,
  `isQueryBounded_saltedGroupKALRExtractCDHExperiment`: experiment query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedGroupKA

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Adaptive Multi-Session Loops -/

section Loops

variable {G Salt Sid Key State : Type} {m kLen : ℕ}
  [AddCommGroup G] [NeZero m]

/-- Post-test adaptive loop after `.test` has already delivered `(trStar, kStar)`: answers up to
`rem` honest `.execute` queries with `sid != testSid` and rejects duplicate `.test` queries. -/
@[expose] public noncomputable def saltedGroupKAPostLoop (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq Sid]
    (g : G) (a : Salt) (testSid : Sid) (trStar : GroupKATranscript Sid m G) (kStar : Key)
    (B : SaltedGroupKAOnline Salt Sid m kLen G Key State) :
    ℕ → Option State → Option (SessionOutput Sid m kLen G) →
      ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Bool
  | rem, st, lastExec => do
    match ← B ⟨a, testSid, some ⟨trStar, kStar⟩, st, lastExec⟩ with
    | .guess b => return b
    | .test _ => return false
    | .execute sid st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        if sid = testSid then return false
        else
          let r ← ProbOracleComp.sample ($ᵗ (ZMod m → F))
          let tr : GroupKATranscript Sid m G := ⟨sid, bdTranscript g r⟩
          let k ← ProbOracleComp.query ⟨a, tr, bdSharedSecret g r⟩
          saltedGroupKAPostLoop F g a testSid trStar kStar B rem' (some st') (some ⟨tr, k⟩)

/-- Pre-test adaptive loop before `.test` has been called: answers up to `rem` honest `.execute`
queries with `sid != testSid`, and on `.test` invokes `getKey` once and transitions to
`saltedGroupKAPostLoop` with the remaining `.execute` budget `rem`. -/
@[expose] public noncomputable def saltedGroupKAPreLoop (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq Sid]
    (g : G) (a : Salt) (testSid : Sid) (trStar : GroupKATranscript Sid m G)
    (getKey : ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Key)
    (B : SaltedGroupKAOnline Salt Sid m kLen G Key State) :
    ℕ → Option State → Option (SessionOutput Sid m kLen G) →
      ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Bool
  | rem, st, lastExec => do
    match ← B ⟨a, testSid, none, st, lastExec⟩ with
    | .guess b => return b
    | .test st' =>
      let kStar ← getKey
      saltedGroupKAPostLoop F g a testSid trStar kStar B rem (some st') none
    | .execute sid st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        if sid = testSid then return false
        else
          let r ← ProbOracleComp.sample ($ᵗ (ZMod m → F))
          let tr : GroupKATranscript Sid m G := ⟨sid, bdTranscript g r⟩
          let k ← ProbOracleComp.query ⟨a, tr, bdSharedSecret g r⟩
          saltedGroupKAPreLoop F g a testSid trStar getKey B rem' (some st') (some ⟨tr, k⟩)

private theorem isQueryBounded_saltedGroupKAPostLoop (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq Sid] {T : ℕ}
    (g : G) (a : Salt) (testSid : Sid) (trStar : GroupKATranscript Sid m G) (kStar : Key)
    {B : SaltedGroupKAOnline Salt Sid m kLen G Key State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option State) (lastExec : Option (SessionOutput Sid m kLen G)),
      (saltedGroupKAPostLoop F g a testSid trStar kStar B rem st lastExec).IsQueryBounded
        ((rem + 1) * T + rem)
  | 0, st, lastExec => by
    unfold saltedGroupKAPostLoop
    refine ((hB _).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp <;> exact .pure _ 0
  | rem' + 1, st, lastExec => by
    unfold saltedGroupKAPostLoop
    have hsum : T + (1 + ((rem' + 1) * T + rem')) = (rem' + 2) * T + (rem' + 1) := by ring
    refine ((hB _).bind fun resp => ?_).mono hsum.le
    cases resp with
    | guess b => exact .pure b _
    | test _ => exact .pure false _
    | execute sid st' =>
      by_cases hsid : sid = testSid
      · simp only [hsid, ↓reduceIte]
        exact .pure false _
      · simp only [hsid, ↓reduceIte]
        refine ((IsQueryBounded.sample ($ᵗ (ZMod m → F))).bind fun r =>
          (IsQueryBounded.query
            (⟨a, ⟨sid, bdTranscript g r⟩, bdSharedSecret g r⟩ :
              SaltedGroupKADomain Salt Sid m G)).bind fun k =>
            isQueryBounded_saltedGroupKAPostLoop F g a testSid trStar kStar hB rem' (some st')
              (some ⟨⟨sid, bdTranscript g r⟩, k⟩)).mono (Nat.zero_add _).le

private theorem isQueryBounded_saltedGroupKAPreLoop (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq Sid] {T kQ : ℕ}
    (g : G) (a : Salt) (testSid : Sid) (trStar : GroupKATranscript Sid m G)
    {getKey : ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Key}
    (hKey : getKey.IsQueryBounded kQ)
    {B : SaltedGroupKAOnline Salt Sid m kLen G Key State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option State) (lastExec : Option (SessionOutput Sid m kLen G)),
      (saltedGroupKAPreLoop F g a testSid trStar getKey B rem st lastExec).IsQueryBounded
        ((rem + 2) * T + rem + kQ)
  | 0, st, lastExec => by
    unfold saltedGroupKAPreLoop
    have hsum : T + (kQ + T) = 2 * T + 0 + kQ := by ring
    refine ((hB _).bind fun resp => ?_).mono hsum.le
    cases resp with
    | guess b => exact .pure b _
    | execute _ _ => exact .pure false _
    | test st' =>
      exact hKey.bind fun kStar =>
        (isQueryBounded_saltedGroupKAPostLoop F g a testSid trStar kStar hB 0 (some st') none).mono
          (by omega)
  | rem' + 1, st, lastExec => by
    unfold saltedGroupKAPreLoop
    have hsum : T + max (kQ + ((rem' + 2) * T + (rem' + 1)))
        (1 + ((rem' + 2) * T + rem' + kQ)) = (rem' + 3) * T + (rem' + 1) + kQ := by
      have : kQ + ((rem' + 2) * T + (rem' + 1)) = 1 + ((rem' + 2) * T + rem' + kQ) := by ring
      rw [this, max_self]
      ring
    refine ((hB _).bind fun resp => ?_).mono hsum.le
    cases resp with
    | guess b => exact .pure b _
    | test st' =>
      exact (hKey.bind fun kStar =>
        isQueryBounded_saltedGroupKAPostLoop F g a testSid trStar kStar hB (rem' + 1) (some st')
          none).mono (le_max_left _ _)
    | execute sid st' =>
      by_cases hsid : sid = testSid
      · simp only [hsid, ↓reduceIte]
        exact .pure false _
      · simp only [hsid, ↓reduceIte]
        refine (((IsQueryBounded.sample ($ᵗ (ZMod m → F))).bind fun r =>
          (IsQueryBounded.query
            (⟨a, ⟨sid, bdTranscript g r⟩, bdSharedSecret g r⟩ :
              SaltedGroupKADomain Salt Sid m G)).bind fun k =>
            isQueryBounded_saltedGroupKAPreLoop F g a testSid trStar hKey hB rem' (some st')
              (some ⟨⟨sid, bdTranscript g r⟩, k⟩)).mono (Nat.zero_add _).le).mono (le_max_right _ _)

end Loops

/-! ### Adaptive Indistinguishability, BD-CDH, and Extraction Experiments -/

section TraceHelper

/-- Filtered trace emitter logging `d.shared` iff `d.salt = a` and `d.transcript = trStar`. -/
@[expose] public def bdTraceEmit {Salt Sid G : Type} {m kLen : ℕ} [NeZero m]
    [DecidableEq Salt] [DecidableEq Sid] [DecidableEq G]
    (a : Salt) (trStar : GroupKATranscript Sid m G)
    (d : SaltedGroupKADomain Salt Sid m G) (_ : BitString kLen) : List G :=
  if d.salt = a ∧ d.transcript = trStar then [d.shared] else []

private theorem isQueryBounded_bdTraceHandler {Salt Sid G : Type} {m kLen : ℕ} [NeZero m]
    [DecidableEq Salt] [DecidableEq Sid] [DecidableEq G]
    (a : Salt) (trStar : GroupKATranscript Sid m G)
    (d : SaltedGroupKADomain Salt Sid m G) (l : List G) :
    (OracleComp.traceHandler
      (ProbOracleComp.query (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
      (bdTraceEmit a trStar) d l).IsQueryBounded 1 := by
  simp only [OracleComp.traceHandler_apply, map_eq_pure_bind]
  exact (IsQueryBounded.query d).bind fun _ => .pure _ 0

end TraceHelper

section Experiments

variable {G Salt Sid State : Type} {m kLen : ℕ}
  [AddCommGroup G] [NeZero m] [Fintype Salt] [Nonempty Salt]

/-- Adaptive real session-key indistinguishability experiment: delivers the real derived group
session key `H(a, trStar, bdSharedSecret g rStar)` on `.test` and allows up to `q` adaptive honest
`.execute` queries on `sid != testSid`. -/
@[expose] public noncomputable def saltedGroupKARealExperiment (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq Sid] (g : G) (testSid : Sid) (q : ℕ)
    (B : SaltedGroupKAOnline Salt Sid m kLen G (BitString kLen) State) :
    ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let rStar ← ProbOracleComp.sample ($ᵗ (ZMod m → F))
  let trStar : GroupKATranscript Sid m G := ⟨testSid, bdTranscript g rStar⟩
  saltedGroupKAPreLoop F g a testSid trStar
    (ProbOracleComp.query ⟨a, trStar, bdSharedSecret g rStar⟩) B q none none

/-- Adaptive random session-key indistinguishability experiment: delivers an independent uniform
key `u <- BitString kLen` on `.test` and allows up to `q` adaptive honest `.execute` queries. -/
@[expose] public noncomputable def saltedGroupKARandExperiment (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq Sid] (g : G) (testSid : Sid) (q : ℕ)
    (B : SaltedGroupKAOnline Salt Sid m kLen G (BitString kLen) State) :
    ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let rStar ← ProbOracleComp.sample ($ᵗ (ZMod m → F))
  let trStar : GroupKATranscript Sid m G := ⟨testSid, bdTranscript g rStar⟩
  saltedGroupKAPreLoop F g a testSid trStar
    (ProbOracleComp.sample ($ᵗ BitString kLen)) B q none none

/-- Adaptive left-vs-right session-key indistinguishability experiment: on `.test`, delivers
`(kReal, kRand)` when `side = false` and `(kRand, kReal)` when `side = true`, allowing up to `q`
adaptive honest `.execute` queries on `sid != testSid`. -/
@[expose] public noncomputable def saltedGroupKALRExperiment (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq Sid] (g : G) (testSid : Sid) (q : ℕ) (side : Bool)
    (B : SaltedGroupKAOnline Salt Sid m kLen G (SessionKeyPair kLen) State) :
    ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let rStar ← ProbOracleComp.sample ($ᵗ (ZMod m → F))
  let trStar : GroupKATranscript Sid m G := ⟨testSid, bdTranscript g rStar⟩
  let getKey : ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen)
      (SessionKeyPair kLen) := do
    let kReal ← ProbOracleComp.query ⟨a, trStar, bdSharedSecret g rStar⟩
    let kRand ← ProbOracleComp.sample ($ᵗ BitString kLen)
    return if side then ⟨kRand, kReal⟩ else ⟨kReal, kRand⟩
  saltedGroupKAPreLoop F g a testSid trStar getKey B q none none

/-- Standalone trapdoor-free salted BD-CDH experiment: samples uniform salt `a` and secret vector
`rStar`, gives the solver `C` ONLY `(a, (testSid, bdTranscript g rStar))` (never `rStar` or the
shared secret), and accepts iff `C` outputs `bdSharedSecret g rStar`. -/
@[expose] public noncomputable def saltedBDCDHExperiment (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq G] (g : G) (testSid : Sid)
    (C : BDCDHOnline Salt Sid m kLen G) :
    ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let rStar ← ProbOracleComp.sample ($ᵗ (ZMod m → F))
  let trStar : GroupKATranscript Sid m G := ⟨testSid, bdTranscript g rStar⟩
  let w ← C ⟨a, trStar⟩
  return decide (w = bdSharedSecret g rStar)

/-- Blind query-hitting experiment for real-vs-random adversaries: runs `saltedGroupKAPreLoop`
with an independent uniform challenge key `u <- BitString kLen` under `bdTraceEmit` and accepts
iff some random-oracle query matches `(a, trStar, bdSharedSecret g rStar)`. -/
@[expose] public noncomputable def saltedGroupKAHitExperiment (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq Salt] [DecidableEq Sid] [DecidableEq G]
    (g : G) (testSid : Sid) (q : ℕ)
    (B : SaltedGroupKAOnline Salt Sid m kLen G (BitString kLen) State) :
    ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let rStar ← ProbOracleComp.sample ($ᵗ (ZMod m → F))
  let trStar : GroupKATranscript Sid m G := ⟨testSid, bdTranscript g rStar⟩
  let u ← ProbOracleComp.sample ($ᵗ BitString kLen)
  let trace := OracleComp.traceHandler
    (ProbOracleComp.query (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
    (bdTraceEmit a trStar)
  let (_, cands) ← (ProbOracleComp.simulateState trace
    (saltedGroupKAPreLoop F g a testSid trStar (pure u) B q none none)).run []
  return decide (bdSharedSecret g rStar ∈ cands)

/-- Trapdoor-free query-extraction BD-CDH experiment for real-vs-random adversaries: runs
`saltedBDCDHExperiment` on the blind extractor that feeds a uniform challenge key `u`, simulates
all `.execute` queries honestly with fresh scalars, traces queries matching `(a, trStar)`, and
returns a uniformly chosen candidate from the first `(q + 2) * T` entries (or `0` when `T = 0`). -/
@[expose] public noncomputable def saltedGroupKAExtractCDHExperiment (F : Type) [CommRing F]
    [Fintype F] [Module F G] [DecidableEq Salt] [DecidableEq Sid] [DecidableEq G]
    (g : G) (testSid : Sid) (q T : ℕ)
    (B : SaltedGroupKAOnline Salt Sid m kLen G (BitString kLen) State) :
    ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Bool :=
  saltedBDCDHExperiment F g testSid fun inst =>
    if hT : 0 < T then
      haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (by omega) hT⟩⟩
      let trace := OracleComp.traceHandler
        (ProbOracleComp.query (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
        (bdTraceEmit inst.salt inst.transcript)
      do
        let u ← ProbOracleComp.sample ($ᵗ BitString kLen)
        let (_, cands) ← (ProbOracleComp.simulateState trace
          (saltedGroupKAPreLoop F g inst.salt inst.transcript.sid inst.transcript (pure u)
            B q none none)).run []
        let i ← ProbOracleComp.sample ($ᵗ Fin ((q + 2) * T))
        return cands.getD i.val 0
    else pure 0

/-- Trapdoor-free query-extraction BD-CDH experiment for left-vs-right adversaries: feeds a uniform
`SessionKeyPair kLen`, simulates all `.execute` queries honestly, traces queries matching
`(a, trStar)`, and returns a uniformly chosen candidate from the first `(q + 2) * T` entries. -/
@[expose] public noncomputable def saltedGroupKALRExtractCDHExperiment (F : Type) [CommRing F]
    [Fintype F] [Module F G] [DecidableEq Salt] [DecidableEq Sid] [DecidableEq G]
    (g : G) (testSid : Sid) (q T : ℕ)
    (B : SaltedGroupKAOnline Salt Sid m kLen G (SessionKeyPair kLen) State) :
    ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Bool :=
  saltedBDCDHExperiment F g testSid fun inst =>
    if hT : 0 < T then
      haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (by omega) hT⟩⟩
      let trace := OracleComp.traceHandler
        (ProbOracleComp.query (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
        (bdTraceEmit inst.salt inst.transcript)
      do
        let u ← ProbOracleComp.sample ($ᵗ SessionKeyPair kLen)
        let (_, cands) ← (ProbOracleComp.simulateState trace
          (saltedGroupKAPreLoop F g inst.salt inst.transcript.sid inst.transcript (pure u)
            B q none none)).run []
        let i ← ProbOracleComp.sample ($ᵗ Fin ((q + 2) * T))
        return cands.getD i.val 0
    else pure 0

section Games

variable [DecidableEq Salt] [Fintype Sid] [DecidableEq Sid] [Fintype G] [DecidableEq G]

/-- The `AI-ROM` real adaptive session-key indistinguishability game. -/
@[expose] public noncomputable def saltedGroupKARealGame (F : Type) [CommRing F] [Fintype F]
    [Module F G] {S : ℕ} (g : G) (testSid : Sid) (q : ℕ)
    (A : SaltedGroupKAAdversary Salt Sid m kLen G (BitString kLen) State S) : Game :=
  airomGame (saltedGroupKARealExperiment F g testSid q) A

/-- The `AI-ROM` random adaptive session-key indistinguishability game. -/
@[expose] public noncomputable def saltedGroupKARandGame (F : Type) [CommRing F] [Fintype F]
    [Module F G] {S : ℕ} (g : G) (testSid : Sid) (q : ℕ)
    (A : SaltedGroupKAAdversary Salt Sid m kLen G (BitString kLen) State S) : Game :=
  airomGame (saltedGroupKARandExperiment F g testSid q) A

/-- The `AI-ROM` left-vs-right adaptive session-key indistinguishability game. -/
@[expose] public noncomputable def saltedGroupKALRGame (F : Type) [CommRing F] [Fintype F]
    [Module F G] {S : ℕ} (g : G) (testSid : Sid) (q : ℕ) (side : Bool)
    (A : SaltedGroupKAAdversary Salt Sid m kLen G (SessionKeyPair kLen) State S) : Game :=
  airomGame (saltedGroupKALRExperiment F g testSid q side) A

/-- The `AI-ROM` standalone trapdoor-free BD-CDH game. -/
@[expose] public noncomputable def saltedBDCDHGame (F : Type) [CommRing F] [Fintype F]
    [Module F G] {S : ℕ} (g : G) (testSid : Sid)
    (A : BDCDHAdversary Salt Sid m kLen G S) : Game :=
  airomGame (saltedBDCDHExperiment F g testSid) A

end Games

/-! ### Query Bounds -/

/-- `saltedGroupKARealExperiment` lifts a per-round `T`-query adversary to a
`((q + 2) * T + q + 1)`-query experiment. -/
public theorem isQueryBounded_saltedGroupKARealExperiment (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq Sid] {q T : ℕ} (g : G) (testSid : Sid)
    {B : SaltedGroupKAOnline Salt Sid m kLen G (BitString kLen) State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGroupKARealExperiment F g testSid q B).IsQueryBounded ((q + 2) * T + q + 1) := by
  unfold saltedGroupKARealExperiment
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (ZMod m → F))).bind fun rStar =>
      isQueryBounded_saltedGroupKAPreLoop F g a testSid ⟨testSid, bdTranscript g rStar⟩
        (IsQueryBounded.query _) hB q none none

/-- `saltedGroupKARandExperiment` lifts a per-round `T`-query adversary to a
`((q + 2) * T + q)`-query experiment. -/
public theorem isQueryBounded_saltedGroupKARandExperiment (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq Sid] {q T : ℕ} (g : G) (testSid : Sid)
    {B : SaltedGroupKAOnline Salt Sid m kLen G (BitString kLen) State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGroupKARandExperiment F g testSid q B).IsQueryBounded ((q + 2) * T + q) := by
  unfold saltedGroupKARandExperiment
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (ZMod m → F))).bind fun rStar =>
      isQueryBounded_saltedGroupKAPreLoop F g a testSid ⟨testSid, bdTranscript g rStar⟩
        (IsQueryBounded.sample ($ᵗ BitString kLen)) hB q none none

/-- `saltedGroupKALRExperiment` lifts a per-round `T`-query adversary to a
`((q + 2) * T + q + 1)`-query experiment. -/
public theorem isQueryBounded_saltedGroupKALRExperiment (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq Sid] {q T : ℕ} (g : G) (testSid : Sid) (side : Bool)
    {B : SaltedGroupKAOnline Salt Sid m kLen G (SessionKeyPair kLen) State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGroupKALRExperiment F g testSid q side B).IsQueryBounded ((q + 2) * T + q + 1) := by
  unfold saltedGroupKALRExperiment
  have hget (a : Salt) (rStar : ZMod m → F) :
      ((do
        let kReal ← ProbOracleComp.query
          (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen)
          ⟨a, ⟨testSid, bdTranscript g rStar⟩, bdSharedSecret g rStar⟩
        let kRand ← ProbOracleComp.sample ($ᵗ BitString kLen)
        return if side then (⟨kRand, kReal⟩ : SessionKeyPair kLen) else ⟨kReal, kRand⟩) :
        ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen)
          (SessionKeyPair kLen)).IsQueryBounded 1 := by
    refine ((IsQueryBounded.query
        (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen)
        ⟨a, ⟨testSid, bdTranscript g rStar⟩, bdSharedSecret g rStar⟩).bind fun kReal =>
      (IsQueryBounded.sample ($ᵗ BitString kLen)).bind fun kRand =>
        .pure (if side then (⟨kRand, kReal⟩ : SessionKeyPair kLen) else ⟨kReal, kRand⟩) 0).mono ?_
    simp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (ZMod m → F))).bind fun rStar =>
      isQueryBounded_saltedGroupKAPreLoop F g a testSid ⟨testSid, bdTranscript g rStar⟩
        (hget a rStar) hB q none none

/-- `saltedBDCDHExperiment` preserves any query budget `Q` on the BD-CDH solver. -/
public theorem isQueryBounded_saltedBDCDHExperiment (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq G] {Q : ℕ} (g : G) (testSid : Sid)
    {C : BDCDHOnline Salt Sid m kLen G} (hC : ∀ inst, (C inst).IsQueryBounded Q) :
    (saltedBDCDHExperiment F g testSid C).IsQueryBounded Q := by
  unfold saltedBDCDHExperiment
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (ZMod m → F))).bind fun rStar =>
      (hC ⟨a, ⟨testSid, bdTranscript g rStar⟩⟩).bind fun w => .pure _ 0

/-- `saltedGroupKAHitExperiment` lifts a per-round `T`-query adversary to a
`((q + 2) * T + q)`-query experiment. -/
public theorem isQueryBounded_saltedGroupKAHitExperiment (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq Salt] [DecidableEq Sid] [DecidableEq G] {q T : ℕ}
    (g : G) (testSid : Sid)
    {B : SaltedGroupKAOnline Salt Sid m kLen G (BitString kLen) State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGroupKAHitExperiment F g testSid q B).IsQueryBounded ((q + 2) * T + q) := by
  unfold saltedGroupKAHitExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (ZMod m → F))).bind fun rStar =>
      (IsQueryBounded.sample ($ᵗ BitString kLen)).bind fun u =>
        (simulateState_isQueryBounded _ (isQueryBounded_bdTraceHandler a _)
          (isQueryBounded_saltedGroupKAPreLoop F g a testSid ⟨testSid, bdTranscript g rStar⟩
            (.pure u 0) hB q none none) []).bind fun _ => .pure _ 0).mono (by omega)

private theorem isQueryBounded_saltedGroupKAExtractCDH_aux (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq Salt] [DecidableEq Sid] [DecidableEq G]
    {Key : Type} [Fintype Key] [Nonempty Key] {q T : ℕ}
    (g : G) (testSid : Sid)
    {B : SaltedGroupKAOnline Salt Sid m kLen G Key State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedBDCDHExperiment F g testSid fun inst =>
      if hT : 0 < T then
        haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (by omega) hT⟩⟩
        do
          let u ← ProbOracleComp.sample ($ᵗ Key)
          let (_, cands) ← (ProbOracleComp.simulateState
            (OracleComp.traceHandler
              (ProbOracleComp.query
                (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
              (bdTraceEmit inst.salt inst.transcript))
            (saltedGroupKAPreLoop F g inst.salt inst.transcript.sid inst.transcript
              (pure u) B q none none)).run []
          let i ← ProbOracleComp.sample ($ᵗ Fin ((q + 2) * T))
          return cands.getD i.val 0
      else pure 0).IsQueryBounded ((q + 2) * T + q) := by
  refine isQueryBounded_saltedBDCDHExperiment F g testSid fun inst => ?_
  by_cases hT : 0 < T
  · simp only [hT, ↓reduceDIte]
    have : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (by omega) hT⟩⟩
    refine ((IsQueryBounded.sample ($ᵗ Key)).bind fun u =>
      (simulateState_isQueryBounded _ (isQueryBounded_bdTraceHandler inst.salt inst.transcript)
        (isQueryBounded_saltedGroupKAPreLoop F g inst.salt inst.transcript.sid
          inst.transcript (.pure u 0) hB q none none) []).bind fun (_, cands) =>
        (IsQueryBounded.sample ($ᵗ Fin ((q + 2) * T))).bind fun i =>
          .pure (cands.getD i.val 0) 0).mono (by simp)
  · simp only [hT, ↓reduceDIte]
    exact .pure 0 _

/-- `saltedGroupKAExtractCDHExperiment` lifts a per-round `T`-query adversary to a
`((q + 2) * T + q)`-query BD-CDH extraction experiment. -/
public theorem isQueryBounded_saltedGroupKAExtractCDHExperiment (F : Type) [CommRing F] [Fintype F]
    [Module F G] [DecidableEq Salt] [DecidableEq Sid] [DecidableEq G] {q T : ℕ}
    (g : G) (testSid : Sid)
    {B : SaltedGroupKAOnline Salt Sid m kLen G (BitString kLen) State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGroupKAExtractCDHExperiment F g testSid q T B).IsQueryBounded ((q + 2) * T + q) :=
  isQueryBounded_saltedGroupKAExtractCDH_aux F g testSid hB

/-- `saltedGroupKALRExtractCDHExperiment` lifts a per-round `T`-query left-vs-right adversary to a
`((q + 2) * T + q)`-query BD-CDH extraction experiment. -/
public theorem isQueryBounded_saltedGroupKALRExtractCDHExperiment (F : Type) [CommRing F]
    [Fintype F] [Module F G] [DecidableEq Salt] [DecidableEq Sid] [DecidableEq G] {q T : ℕ}
    (g : G) (testSid : Sid)
    {B : SaltedGroupKAOnline Salt Sid m kLen G (SessionKeyPair kLen) State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGroupKALRExtractCDHExperiment F g testSid q T B).IsQueryBounded ((q + 2) * T + q) :=
  isQueryBounded_saltedGroupKAExtractCDH_aux F g testSid hB

end Experiments

end Cslib.Crypto.AIROM.SaltedGroupKA
