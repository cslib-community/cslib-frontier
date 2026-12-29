/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ObservableRO
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.AcceptCount
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Sampling.Dyadic
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Crypto.Protocols.UC.PPT.StateEquiv
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped Emulation (`Profile.execCut`) for the Observable Random Oracle

`ObservableRO.obsResource` answers hash queries like a lazy random oracle and additionally appends
the queries selected by a logging policy to an observation log. Closing one session of it in the
word-port model gives a protocol whose network port shows the adversary that log, the
*transcript*. The transcript is unbounded, so neither a global reply bound nor a finite-state
certificate is available. This file provides:

* the transcript protocol `obsROTranscriptProto` closing `obsResource`, the ideal transcript
  functionality `obsROTranscriptFunc`, and their exact execution equality for every logging policy;
* a characterization of strict PPT: both are strict PPT if and only if the input domain is finite
  and the digest range has power-of-two cardinality;
* `Computational.ProtocolCap` from a bound on the *logged-query cost* of the absorbed environment
  alone, hence unconditionally when no party is logged;
* zero-error concrete and asymptotic `Computational.Profile.execCut` emulation,
  `Computational.BoundedEmulation`, and closed strict-PPT laws of both executions.

`CslibFrontier/Crypto/Protocols/UC/Constructions/UCGlobalSetup/ObservableROExecCutSeparation.lean`
shows that the cost hypothesis is needed and that the logging policy matters.

## Model and scope

* Original library infrastructure for `#10521` and `#6043`; no cited theorem is formalized. The
  model is this library's static-corruption, pull-based, uniform strict-PPT word-port UC model, with
  a fixed number `n` of parties, one session (`Sid = Unit`), and no hardness assumption. No
  equivalence with interactive-Turing-machine UC [Canetti2020] or generalized UC
  [CanettiDPW2007] is claimed.
* The oracle is *local* to the protocol: the environment reaches it only through party calls. The
  authenticated global-setup execution of `obsResource` is not treated here.
* Strict-PPT certificates are for fixed `n`, `X`, and `Val` (`#5285`), uniform in the security
  parameter, the reply bound, the corruption set, the requests, and the length of the transcript.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ObservableRO.ObsROTranscriptState`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROTranscriptFunc`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROTranscriptProto`: the transcript functionality, its
  state, and the protocol closing `obsResource`.
* `Cslib.Crypto.Protocols.UC.ObservableRO.obsROPartyPort`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROLogPort`: their word ports.
* `Cslib.Crypto.Protocols.UC.ObservableRO.obsROLogCost`: cost charging only logged queries.
* `Cslib.Crypto.Protocols.UC.ObservableRO.obsROExecCutSource`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROExecCutTarget`: matched `Profile.execCut` profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.ObservableRO.eval_exec_obsROTranscriptProto`: exact execution law.
* `Cslib.Crypto.Protocols.UC.ObservableRO.eval_obsROTranscriptFunc_onInput_empty`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.mem_support_obsROTranscriptFunc_onInput`: the first query
  is answered by a uniform digest, and every answer is logged exactly for logged parties.
* `Cslib.Crypto.Protocols.UC.ObservableRO.obsROTranscriptFunc_isPPT_iff`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROTranscriptProto_isPPT_iff`: strict PPT holds exactly
  for finite domains and dyadic ranges.
* `Cslib.Crypto.Protocols.UC.ObservableRO.protocolCap_obsROTranscriptFunc_of_logCost`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.protocolCap_obsROTranscriptProto_iff`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.protocolCap_obsROTranscriptProto_of_unlogged`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.execCap_obsROTranscriptProto_of_cost`: reachable reply
  caps without steadiness, `[Finite X]`, or dyadic `Val` hypotheses.
* `Cslib.Crypto.Protocols.UC.ObservableRO.obsROTranscriptProto_execCut_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROTranscriptProto_execCut_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROTranscriptProto_boundedEmulation`: zero-error
  emulation between matched execution-capped profiles.
* `Cslib.Crypto.Protocols.UC.ObservableRO.isPPT_exec_obsROTranscriptProto`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.isPPT_exec_obsROTranscriptFunc`: closed strict-PPT output
  laws of the real and ideal executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020] and [R. Canetti, Y. Dodis, R. Pass,
  S. Walfish, *Universally Composable Security with Global Setup*][CanettiDPW2007]: motivation
  only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ObservableRO

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-! ### Transcript protocol, transcript functionality, and word ports -/

section Definitions

variable (n : ℕ) (X Val : Type) [DecidableEq X] [Fintype Val] [Nonempty Val]

/-- State of the transcript functionality: the lazily sampled oracle table and the transcript of
logged queries. -/
structure ObsROTranscriptState (X Val : Type) where
  /-- Lazily sampled oracle answers, shared with `ProgrammableRO`. -/
  table : ProgrammableRO.State (X := X) Unit (fun _ => Val)
  /-- Logged `(input, digest)` pairs, newest first. -/
  transcript : List (X × Val)

/-- Ideal random oracle with an adversarial transcript: party `i` lazily samples `x ↦ v`, the pair
`(x, v)` is appended to the transcript when `logged i = true`, and the backdoor reads the transcript
(newest entry first). -/
@[expose] noncomputable def obsROTranscriptFunc (logged : Fin n → Bool) :
    IdealFunctionality n X Val Unit (List (X × Val)) where
  State := ObsROTranscriptState X Val
  init := fun _ _ => pure ⟨ProgrammableRO.empty, []⟩
  onInput := fun i x s =>
    (fun r => (some r.1, ⟨r.2, if logged i then (x, r.1) :: s.transcript else s.transcript⟩)) <$>
      ProgrammableRO.read (X := X) (V := fun _ => Val) () x s.table
  onBackdoor := fun _ s => pure (s.transcript, s)

/-- Single-session plain-UC protocol closing `obsResource n Unit (fun _ => Val) shouldLog`: party
`i` hashes from its own stamped position `⟨(), some i⟩`, and the backdoor returns what the session
functionality position `⟨(), none⟩` reads through `.observe`. -/
@[expose] noncomputable def obsROTranscriptProto
    (shouldLog : Caller (Position Unit n) → Unit → Bool) :
    Protocol n X Val Unit (List (X × Val)) :=
  HybridFunctionality.close
    { State := Unit
      init := fun _ _ => pure ()
      onInput := fun i x => StateT.lift (some <$> ProbOracleComp.query
        (spec := Stamped (Position Unit n) (ObsReply Unit (fun _ : X => Val)))
        (.component ⟨(), some i⟩, .hash () x))
      onBackdoor := fun _ => StateT.lift
        ((fun log? : Option (List (Sigma fun _ : X => Val)) =>
            (log?.getD []).map fun e => (e.1, e.2)) <$> ProbOracleComp.query
          (spec := Stamped (Position Unit n) (ObsReply Unit (fun _ : X => Val)))
          (.component ⟨(), none⟩, .observe)) }
    (fun κ _ => obsResource n Unit (fun _ : X => Val) shouldLog κ)

end Definitions

section Ports

variable {n : ℕ} [NeZero n] {X Val : Type} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}

/-- Party word port of the transcript protocol and functionality. -/
abbrev obsROPartyPort (n : ℕ) [NeZero n] (decX : Decoder encX) (decVal : Decoder encVal) :
    WordPort (Fin n × X) (Option Val) :=
  WordPort.party (WordPort.ofDecoder decX decVal)

/-- Backdoor word port of the transcript protocol and functionality: a unit request returns the
whole transcript as an encoded list of `(input, digest)` pairs. -/
abbrev obsROLogPort (decX : Decoder encX) (decVal : Decoder encVal) :
    WordPort Unit (List (X × Val)) :=
  WordPort.ofDecoder Decoder.unit (decX.pair decVal).list

end Ports

/-! ### State correspondence and exact execution equality -/

section Correspondence

variable {n : ℕ} {X Val : Type} [DecidableEq X] [Fintype Val] [Nonempty Val]

private def transcriptStateEquiv (X Val : Type) :
    Unit × ObsState (X := X) Unit (fun _ => Val) ≃
      ObsROTranscriptState X Val where
  toFun s := ⟨s.2.ro, (s.2.obsLog ()).map fun e => (e.1, e.2)⟩
  invFun t := ((), ⟨t.table, fun _ => t.transcript.map fun p => ⟨p.1, p.2⟩⟩)
  left_inv := fun ⟨⟨⟩, ⟨_, _⟩⟩ => by simp [Function.comp_def]
  right_inv := fun ⟨_, _⟩ => by simp [Function.comp_def]

private theorem transcriptProto_handle
    (shouldLog : Caller (Position Unit n) → Unit → Bool) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × X) ⊕ Unit) (s : Unit × ObsState (X := X) Unit (fun _ => Val)) :
    Prod.map _root_.id (transcriptStateEquiv X Val) <$>
        ((obsROTranscriptProto n X Val shouldLog κ C).handle q).run s =
      (((obsROTranscriptFunc n X Val fun i =>
        shouldLog (.component ⟨(), some i⟩) ()).toProtocol κ C).handle q).run
          (transcriptStateEquiv X Val s) := by
  rcases s with ⟨⟨⟩, ro, log⟩
  rcases q with ⟨i, x⟩ | ⟨⟩
  · let G := obsResource n Unit (fun _ : X => Val) shouldLog κ
    let sG : G.State := ⟨ro, log⟩
    change Prod.map _root_.id (transcriptStateEquiv X Val) <$>
        (Equiv.prodAssoc (Option Val) Unit G.State <$> G.runFrom ((some <$> ProbOracleComp.query
          (spec := Stamped (Position Unit n) (ObsReply Unit (fun _ : X => Val)))
          (.component ⟨(), some i⟩, .hash () x)) >>= fun a => pure (a, ())) sG) =
      ProbOracleComp.sample (_ <$> ProgrammableRO.read (X := X) (V := fun _ => Val) () x ro)
    rw [bind_pure_comp, Functor.map_map, Machine.runFrom_map, Machine.runFrom_query,
      obsResource_handle_hash, obsQuery]
    simp only [ProbOracleComp.sample_map]
    refine ((congrArg _ ((congrArg _ (Functor.map_map _ _ _)).trans
      (Functor.map_map _ _ _))).trans (Functor.map_map _ _ _)).trans
        (congrArg (fun f => f <$> _) (funext fun r => ?_))
    have hlist : ∀ b : Bool, ((if b then Function.update log () (⟨x, r.1⟩ :: log ()) else log)
        ()).map (fun e => (e.1, e.2)) = if b then (x, r.1) :: (log ()).map fun e => (e.1, e.2)
          else (log ()).map fun e => (e.1, e.2) := by rintro (_ | _) <;> simp
    exact Prod.ext rfl (congrArg (ObsROTranscriptState.mk r.2) (hlist _))
  · rfl

private theorem transcriptProto_init
    (shouldLog : Caller (Position Unit n) → Unit → Bool) (κ : ℕ) (C : Finset (Fin n)) :
    transcriptStateEquiv X Val <$> (obsROTranscriptProto n X Val shouldLog κ C).init =
      ((obsROTranscriptFunc n X Val fun i =>
        shouldLog (.component ⟨(), some i⟩) ()).toProtocol κ C).init := by
  rfl

/-- Closing `obsResource` under any logging policy `shouldLog` has exactly the execution law of the
transcript functionality that logs the parties selected by `shouldLog`, for every adversary,
corruption set, environment, security parameter, and auxiliary input. -/
theorem eval_exec_obsROTranscriptProto (shouldLog : Caller (Position Unit n) → Unit → Bool)
    {AdvQ AdvR : Type} (A : ExecAdversary n X Val Unit (List (X × Val)) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n X Val AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (obsROTranscriptProto n X Val shouldLog) A C Z κ z).eval =
      (exec (obsROTranscriptFunc n X Val fun i =>
        shouldLog (.component ⟨(), some i⟩) ()).toProtocol A C Z κ z).eval :=
  eval_exec_eq_of_protocol_represent _ _ A C Z κ z (transcriptStateEquiv X Val)
    ((ProbComp.eval_map _ _).symm.trans (congrArg ProbComp.eval (transcriptProto_init _ κ C)))
    fun q s => (Machine.closeEval_map _ _).symm.trans
      (congrArg Machine.closeEval (transcriptProto_handle _ κ C q s))

/-- Every supported answer of the transcript functionality is a digest, logged with its input
exactly when the calling party is logged. -/
theorem mem_support_obsROTranscriptFunc_onInput {logged : Fin n → Bool} {i : Fin n} {x : X}
    {s : ObsROTranscriptState X Val}
    {y : Option Val × ObsROTranscriptState X Val}
    (hy : y ∈ (ProbComp.eval (((obsROTranscriptFunc n X Val logged).onInput i x).run s)).support) :
    ∃ v, y.1 = some v ∧
      y.2.transcript = if logged i then (x, v) :: s.transcript else s.transcript := by
  have hy' : y ∈ ((ProbComp.eval (ProgrammableRO.read (X := X) (V := fun _ => Val) () x
      s.table)).map fun r => ((some r.1, ⟨r.2, if logged i then (x, r.1) :: s.transcript
        else s.transcript⟩) : Option Val × ObsROTranscriptState X Val)).support := by
    rw [← ProbComp.eval_map]
    exact hy
  obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy'
  exact ⟨r.1, rfl, rfl⟩

/-- The first query of the transcript functionality answers a uniform digest and logs it exactly
when the calling party is logged. -/
theorem eval_obsROTranscriptFunc_onInput_empty (logged : Fin n → Bool) (i : Fin n) (x : X) :
    ProbComp.eval (((obsROTranscriptFunc n X Val logged).onInput i x).run
        ⟨ProgrammableRO.empty, []⟩) =
      (PMF.uniformOfFintype Val).map fun v => ((some v, ⟨ProgrammableRO.commit () [⟨x, v⟩]
        ProgrammableRO.empty, if logged i then [(x, v)] else []⟩) :
          Option Val × ObsROTranscriptState X Val) := by
  have hread : ProbComp.eval (ProgrammableRO.read (X := X) (V := fun _ => Val) () x
      ProgrammableRO.empty) = (PMF.uniformOfFintype Val).map fun v : Val =>
        ((v, ProgrammableRO.commit () [⟨x, v⟩] ProgrammableRO.empty) :
          Val × ProgrammableRO.State (X := X) Unit fun _ => Val) := by
    rw [ProgrammableRO.read_miss () x _ rfl, ProbComp.eval_map, ProbComp.eval_uniform]
  exact (ProbComp.eval_map _ _).trans ((congrArg _ hread).trans (PMF.map_comp _ _ _))

end Correspondence

/-! ### Strict PPT exactly for finite domains and dyadic ranges -/

section StrictPPT

variable {n : ℕ} [NeZero n] {X Val : Type} [DecidableEq X] [Fintype Val] [Nonempty Val]
  {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}

private def transcriptStateProd (X Val : Type) : ObsROTranscriptState X Val ≃
    ProgrammableRO.State (X := X) Unit (fun _ => Val) × List (X × Val) :=
  ⟨fun s => (s.table, s.transcript), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

private theorem finite_roState (X Val : Type) [Finite X] [Finite Val] :
    Finite (ProgrammableRO.State (X := X) Unit (fun _ => Val)) :=
  Finite.of_injective (fun s : ProgrammableRO.State (X := X) Unit (fun _ => Val) => s.cells)
    fun ⟨_⟩ ⟨_⟩ h => congrArg ProgrammableRO.State.mk h

private theorem isPPTOn_transcriptFunc_onInput [Finite X] (decX : Decoder encX)
    (decVal : Decoder encVal) (hdyad : ∃ k, Fintype.card Val = 2 ^ k) (logged : Fin n → Bool)
    {encS : ProgrammableRO.State (X := X) Unit (fun _ => Val) ↪ List Bool} (decS : Decoder encS) :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep (obsROPartyPort n decX decVal)
        (WordCodec.ofDecoder
          ((decS.pair (decX.pair decVal).list).mapEquiv (transcriptStateProd X Val)))
        fun q => (obsROTranscriptFunc n X Val logged).onInput q.1 q.2) := by
  let _ := finite_roState X Val
  let party := obsROPartyPort n decX decVal
  let decT := decS.pair (decX.pair decVal).list
  have hq : ComputableInPolyTime (fun p : List Bool × List Bool => party.queryDecoder.decode p.1)
      (encProd encBits encBits) party.query :=
    party.queryDecoder.computableInPolyTime.comp (.fst _ _)
  have ht : ComputableInPolyTime (fun p : List Bool × List Bool => decT.decode p.2)
      (encProd encBits encBits) (encProd encS (encList (encProd encX encVal))) :=
    decT.computableInPolyTime.comp (.snd _ _)
  have hsamp : IsPPTOn (encProd encBits encBits) (encProd encVal encS)
      (fun p : List Bool × List Bool => ProgrammableRO.read (X := X) (V := fun _ => Val) ()
        (party.queryDecoder.decode p.1).2 (decT.decode p.2).1) := by
    refine IsPPTOn.finite_cases (hq.prod ((ComputableInPolyTime.fst _ _).comp ht))
      (branch := fun t _ => ProgrammableRO.read (X := X) (V := fun _ => Val) () t.1.2 t.2)
      fun ⟨⟨_, x⟩, s⟩ => isPPTOn_fixedDyadic _ _ _ ?_
    cases h : s.cells () x with
    | some v =>
      rw [ProgrammableRO.read_hit () x s v h]
      exact .pure _
    | none =>
      obtain ⟨k, hk⟩ := hdyad
      rw [ProgrammableRO.read_miss () x s h, OracleComp.queriesSatisfy_map_iff]
      exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
        (OracleComp.QueriesSatisfy.query ⟨k, (Nat.sub_add_cancel Fintype.card_pos).trans hk⟩)
  refine (hsamp.map_with (f := fun p r => (party.reply (some r.1), encProd encS
    (encList (encProd encX encVal)) (r.2, if logged (party.queryDecoder.decode p.1).1 then
      ((party.queryDecoder.decode p.1).2, r.1) :: (decT.decode p.2).2 else (decT.decode p.2).2)))
    ?_).congr fun p => ?_
  · have hlogged : ComputableInPolyTime logged (encFinEnum (Fin n)) encBool := .of_finite logged
    have hreply : ComputableInPolyTime (fun v : Val => party.reply (some v)) encVal encBits := by
      change ComputableInPolyTime (fun v => encSilentOption encVal (some v)) encVal encBits
      realize_ppt
    realize_ppt
  · dsimp only [IdealFunctionality.wordStep, obsROTranscriptFunc, StateT.run]
    rw [Functor.map_map]
    rfl

private theorem length_encTranscriptState_le {S P : Type} {encS : S ↪ List Bool}
    {encP : P ↪ List Bool} {s s' : S × List P} {p : P} {b : Bool} {c B : ℕ}
    (hlog : s'.2 = if b then p :: s.2 else s.2) (hs : (encS s'.1).length ≤ c)
    (hp : (encList encP [p]).length ≤ B) :
    (encProd encS (encList encP) s').length ≤ (encProd encS (encList encP) s).length +
      (2 * c + B) := by
  rcases s' with ⟨t, l⟩
  subst hlog
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> enc_len at hs hp ⊢

private theorem transcriptFunc_isPPT [Finite X] (decX : Decoder encX) (decVal : Decoder encVal)
    (hdyad : ∃ k, Fintype.card Val = 2 ^ k) (logged : Fin n → Bool) :
    (obsROTranscriptFunc n X Val logged).IsPPT (obsROPartyPort n decX decVal)
      (obsROLogPort decX decVal) := by
  let _ := finite_roState X Val
  let _ : Nonempty (ProgrammableRO.State (X := X) Unit (fun _ => Val)) := ⟨ProgrammableRO.empty⟩
  let decS := Decoder.finite (ProgrammableRO.State (X := X) Unit (fun _ => Val))
  let decT := decS.pair (decX.pair decVal).list
  obtain ⟨B, hB⟩ := (Set.finite_range fun p : X × Val =>
    (encList (encProd encX encVal) [p]).length).bddAbove
  exact ⟨{
    stateCodec := WordCodec.ofDecoder (decT.mapEquiv (transcriptStateProd X Val))
    init := (ComputableInPolyTime.const (encProd _ _ (ProgrammableRO.empty, []))).isPPTOn.congr
      fun _ => rfl
    onInput := isPPTOn_transcriptFunc_onInput decX decVal hdyad logged decS
    onBackdoor := IdealFunctionality.wordStep_isPPTOn decT (fun p => (p.2.2, p.2)) _
      (fun _ _ => rfl) (((ComputableInPolyTime.snd _ _).comp (.snd _ _)).prod (.snd _ _))
    normalize := decT.computableInPolyTime.encoding_comp
    growth := fun _ => 2 * Nat.card (ProgrammableRO.State (X := X) Unit (fun _ => Val)) + B
    growth_poly := .const _
    preserve_onInput := fun req s res hres => by
      obtain ⟨v, -, hlog⟩ := mem_support_obsROTranscriptFunc_onInput hres
      have hs := length_encFinite_lt res.2.table
      have hv := hB ⟨(((obsROPartyPort n decX decVal).queryDecoder.decode req).2, v), rfl⟩
      exact length_encTranscriptState_le (s := transcriptStateProd X Val s)
        (s' := transcriptStateProd X Val res.2) hlog hs.le hv
    preserve_onBackdoor := fun _ s res hres => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hres
      exact Nat.le_add_right _ _ }⟩

private theorem finite_of_injective_state_listBool {X Val : Type} [Nonempty Val]
    (enc : ProgrammableRO.State (X := X) Unit (fun _ => Val) → List Bool)
    (hinj : Function.Injective enc) : Finite X := by
  classical
  by_contra hX
  let _ : Infinite X := not_finite_iff_infinite.mp hX
  let emb := Infinite.natEmbedding X
  let toState : Set ℕ → ProgrammableRO.State (X := X) Unit (fun _ => Val) := fun S =>
    ⟨fun _ x => if ∃ m ∈ S, emb m = x then some (Classical.arbitrary Val) else none⟩
  have hto : Function.Injective toState := fun S T hST => Set.ext fun m => by
    have h := congrArg (fun s => (s.cells () (emb m)).isSome) hST
    simpa [toState, apply_ite Option.isSome] using h
  obtain ⟨g, hg⟩ := exists_injective_nat (List Bool)
  exact Function.cantor_injective _ (hg.comp (hinj.comp hto))

private theorem finite_and_dyadic_of_isPPT (decX : Decoder encX) (decVal : Decoder encVal)
    {logged : Fin n → Bool} (h : (obsROTranscriptFunc n X Val logged).toProtocol.IsPPT
      (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)) :
    Finite X ∧ ∃ k, Fintype.card Val = 2 ^ k := by
  obtain ⟨cert⟩ := h
  let codec := cert.codec 0 ∅
  refine ⟨finite_of_injective_state_listBool (fun s => codec.enc ⟨s, []⟩)
    fun _ _ h => congrArg ObsROTranscriptState.table (codec.enc.injective h), ?_⟩
  refine (Nat.eq_two_pow_or_exists_odd_prime_and_dvd _).imp_right (fun h => ?_) |>.resolve_right id
  obtain ⟨p, hp, hpm, hodd⟩ := h
  let party := obsROPartyPort n decX decVal
  let iE := WordInterface.protocol party (obsROLogPort decX decVal)
  let q₀ := party.queryDecoder.decode []
  let s₀ : ObsROTranscriptState X Val := ⟨ProgrammableRO.empty, []⟩
  let out : Val → List Bool × List Bool := fun v => (party.reply (some v), codec.enc
    ⟨ProgrammableRO.commit () [⟨q₀.2, v⟩] ProgrammableRO.empty,
      if logged q₀.1 then [(q₀.2, v)] else []⟩)
  have hout : Function.Injective out := fun v w h =>
    Option.some.inj (party.reply.injective (Prod.mk.inj h).1)
  have heval : ((wordHandle (obsROTranscriptFunc n X Val logged).toProtocol WordInterface.empty iE
      cert.codec ⟨0, 0, ∅⟩ (iE.channel (.inl q₀), iE.request (.inl q₀)) (codec.enc s₀)).run
        fun _ => pure []).eval = (PMF.uniformOfFintype Val).map out := by
    refine (congrArg (fun m => ProbComp.eval (ProbOracleComp.run m fun _ => pure []))
      ((wordHandle_canonical _ _ iE cert.codec ⟨0, 0, ∅⟩ (.inl q₀) s₀).trans
        (congrArg _ (ProbOracleComp.lowerWith_sample _ _ _)))).trans ?_
    refine (congrArg ProbComp.eval ((ProbOracleComp.run_map _ _ _).trans
      (congrArg _ (ProbOracleComp.run_sample _ _)))).trans ((ProbComp.eval_map _ _).trans ?_)
    exact (congrArg _ (eval_obsROTranscriptFunc_onInput_empty logged q₀.1 q₀.2)).trans
      (PMF.map_comp _ _ _)
  obtain ⟨_, _, _, machine, _, _, hrun⟩ :=
    cert.handle.isPPTOn_runEmptyOracle.exists_halting_polyClock
  have hmass := congrArg (· (encProd encBits encBits (out (Classical.arbitrary Val))))
    (hrun (⟨0, 0, ∅⟩, (iE.channel (.inl q₀), iE.request (.inl q₀)), codec.enc s₀)).1
  rw [heval, PMF.map_apply_of_injective _ (encProd encBits encBits).injective,
    PMF.map_apply_of_injective _ hout, PMF.uniformOfFintype_apply] at hmass
  exact machine.eval_runClosed_apply_ne_inv _ _ _ hp (fun h => by
    rw [h] at hodd
    exact absurd hodd (by decide)) hpm hmass.symm

/-- The transcript functionality is strict PPT exactly when its input domain is finite and its
digest range has power-of-two cardinality, for every choice of logged parties. The transcript itself
is unbounded; only its per-activation growth is bounded. The certificate is for a fixed instance
(`#5285`): it is not uniform in `Nat.card X` or `Fintype.card Val`. -/
theorem obsROTranscriptFunc_isPPT_iff (decX : Decoder encX) (decVal : Decoder encVal)
    (logged : Fin n → Bool) :
    (obsROTranscriptFunc n X Val logged).IsPPT (obsROPartyPort n decX decVal)
      (obsROLogPort decX decVal) ↔ Finite X ∧ ∃ k, Fintype.card Val = 2 ^ k :=
  ⟨fun h => finite_and_dyadic_of_isPPT decX decVal h.toProtocol,
    fun ⟨_, hdyad⟩ => transcriptFunc_isPPT decX decVal hdyad logged⟩

/-- The transcript protocol closing `obsResource` is strict PPT exactly when its input domain is
finite and its digest range has power-of-two cardinality, for every logging policy. -/
theorem obsROTranscriptProto_isPPT_iff (decX : Decoder encX) (decVal : Decoder encVal)
    (shouldLog : Caller (Position Unit n) → Unit → Bool) :
    (obsROTranscriptProto n X Val shouldLog).IsPPT (obsROPartyPort n decX decVal)
      (obsROLogPort decX decVal) ↔ Finite X ∧ ∃ k, Fintype.card Val = 2 ^ k := by
  let F := obsROTranscriptFunc n X Val fun i => shouldLog (.component ⟨(), some i⟩) ()
  let e : ∀ κ C, (obsROTranscriptProto n X Val shouldLog κ C).State ≃ (F.toProtocol κ C).State :=
    fun _ _ => transcriptStateEquiv X Val
  refine ⟨fun h => finite_and_dyadic_of_isPPT decX decVal (Machine.IsPPTFamily.of_stateEquiv
    (M := F.toProtocol) (fun κ C => (e κ C).symm) (fun _ _ => rfl) (fun κ C q s => ?_) h),
    fun ⟨_, hdyad⟩ => Machine.IsPPTFamily.of_stateEquiv e (transcriptProto_init shouldLog)
      (transcriptProto_handle shouldLog) (transcriptFunc_isPPT decX decVal hdyad _).toProtocol⟩
  have hs := transcriptProto_handle shouldLog κ C q ((e κ C).symm s)
  refine (congrArg (Prod.map _root_.id (e κ C).symm <$> ·) (hs.trans
    (congrArg _ ((e κ C).apply_symm_apply s))).symm).trans ((Functor.map_map _ _ _).trans
      ((congrArg (fun f => f <$> _) (funext fun a => ?_)).trans (id_map _)))
  exact Prod.ext rfl ((e κ C).symm_apply_apply a.2)

end StrictPPT

/-! ### Reachable reply caps from the logged-query cost -/

section Caps

variable {n : ℕ} {X Val : Type} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}

/-- Cost charging `|query| + 1` for every party query that targets a party whose hashes are logged,
whether issued on the party port or on the routed network port, and `0` for every other call
(private coins, unlogged parties, and transcript reads). -/
@[expose] def obsROLogCost (party : WordPort (Fin n × X) (Option Val)) (logged : Fin n → Bool) :
    ℕ ⊕ ((Fin n × X) ⊕ RoutedNetQ n X Unit) → ℕ
  | .inr (.inl q) | .inr (.inr (.inl q)) => if logged q.1 then (party.query q).length + 1 else 0
  | _ => 0

private abbrev encTranscript (encX : X ↪ List Bool) (encVal : Val ↪ List Bool) :
    List (X × Val) ↪ List Bool := encList (encProd encX encVal)

variable [NeZero n]

private theorem length_encTranscript_step_le (decX : Decoder encX) (decVal : Decoder encVal)
    (logged : Fin n → Bool) {V : ℕ} {i : Fin n} {x : X} {v : Val} (hv : (encVal v).length ≤ V)
    (l : List (X × Val)) :
    (encTranscript encX encVal (if logged i then (x, v) :: l else l)).length ≤
      (encTranscript encX encVal l).length +
        (2 * V + 12) * obsROLogCost (obsROPartyPort n decX decVal) logged (.inr (.inl (i, x))) := by
  dsimp only [obsROLogCost]
  split_ifs
  · have hx : (encX x).length ≤ ((obsROPartyPort n decX decVal).query (i, x)).length := by
      change _ ≤ (encProd (encFinEnum (Fin n)) encX (i, x)).length
      enc_len
    have hmul : 2 * V ≤ 2 * V * (((obsROPartyPort n decX decVal).query (i, x)).length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [Nat.add_mul]
    enc_len [encTranscript]
  · exact Nat.le_add_right _ _

variable [DecidableEq X] [Fintype Val] [Nonempty Val]

private theorem transcriptFunc_router_step (decX : Decoder encX) (decVal : Decoder encVal)
    {logged : Fin n → Bool} {V κ : ℕ} (hV : ∀ v, (encVal v).length ≤ V) {C : Finset (Fin n)}
    (q : (Fin n × X) ⊕ RoutedNetQ n X Unit) (s : ObsROTranscriptState X Val)
    (y : protocolSpec n X Val (RoutedNetQ n X Unit) (RoutedNetR Val (List (X × Val))) q ×
      ObsROTranscriptState X Val)
    (hy : y ∈ (Machine.closeEval (((corruptRouter C
      ((obsROTranscriptFunc n X Val logged).toProtocol κ C)).handle q).run s)).support) :
    ((WordInterface.exec (obsROPartyPort n decX decVal) (WordPort.sum (obsROPartyPort n decX decVal)
        (obsROLogPort decX decVal))).reply q y.1).length ≤
        (encTranscript encX encVal s.transcript).length + V + 2 ∧
      (encTranscript encX encVal y.2.transcript).length ≤
        (encTranscript encX encVal s.transcript).length +
          (2 * V + 12) * obsROLogCost (obsROPartyPort n decX decVal) logged (.inr q) := by
  let P := (obsROTranscriptFunc n X Val logged).toProtocol κ C
  have hnone : (encSilentOption encVal none).length = 0 := by enc_len
  have hinput : ∀ i x (y : Option Val × ObsROTranscriptState X Val), y ∈ (Machine.closeEval
      ((P.handle (.inl (i, x))).run s)).support →
      (encSilentOption encVal y.1).length ≤ V + 1 ∧ _ := fun i x y hy => by
    obtain ⟨v, h₁, h₂⟩ := mem_support_obsROTranscriptFunc_onInput
      ((Machine.closeEval_sample _).symm ▸ hy)
    have hv := hV v
    exact ⟨h₁ ▸ (by enc_len), h₂ ▸ length_encTranscript_step_le decX decVal logged hv s.transcript⟩
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | ⟨⟩ <;> try by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inl_of_mem C _ hi] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact ⟨hnone.trans_le (Nat.zero_le _), Nat.le_add_right _ _⟩
  · rw [corruptRouter_handle_inl_of_notMem C _ hi] at hy
    exact ⟨(hinput i x y hy).1.trans (by omega), (hinput i x y hy).2⟩
  · obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ((congrArg (y ∈ PMF.support ·)
      (closeEval_corruptRouter_inr_inl_mem C P hi x s)).mp hy)
    exact ⟨(Nat.succ_le_succ (hinput i x y' hy').1).trans (by omega), (hinput i x y' hy').2⟩
  · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact ⟨(Nat.succ_le_succ hnone.le).trans (by omega), Nat.le_add_right _ _⟩
  · obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ((congrArg (y ∈ PMF.support ·)
      (closeEval_corruptRouter_inr_inr C P () s)).mp hy)
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy'
    exact ⟨Nat.succ_le_succ (Nat.le_add_right _ (V + 1)), Nat.le_add_right _ _⟩

/-- `Computational.ProtocolCap` for the transcript functionality from a polynomial-time computable
bound on the logged-query cost of the absorbed environment alone: no strict-PPT, request-cost, or
steadiness hypothesis on `A` or `Z`, no finiteness hypothesis on `X`, and no dyadic hypothesis on
`Val` (apart from the ambient `[Fintype Val]` of the RO, which bounds encoded output lengths). -/
theorem protocolCap_obsROTranscriptFunc_of_logCost (decX : Decoder encX) (decVal : Decoder encVal)
    (logged : Fin n → Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary n X Val Unit (List (X × Val)) AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n X Val AdvQ AdvR) {B : ℕ × List Bool → ℕ}
    (hB : ComputableInPolyTime B (encProd encUnary encBits) encUnary)
    (hcost : ∀ κ z, OracleComp.IsCostBounded (obsROLogCost (obsROPartyPort n decX decVal) logged)
      (absorbAdversary C A Z κ z) (B (κ, z))) :
    Computational.ProtocolCap (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)
      (obsROTranscriptFunc n X Val logged).toProtocol A C Z := by
  obtain ⟨V, hV⟩ := (Set.finite_range fun v : Val => (encVal v).length).bddAbove
  refine ⟨fun e => (2 * V + 12) * B (e.secParam, e.aux) + V + 2, by realize_ppt,
    fun e State o sO s0 hs0 => ?_⟩
  obtain rfl : s0 = (⟨ProgrammableRO.empty, []⟩ : ObsROTranscriptState X Val) :=
    (PMF.mem_support_pure_iff _ _).mp hs0
  suffices hrec : ∀ {α : Type} {prog : ProbOracleComp (execSpec n X Val (RoutedNetQ n X Unit)
      (RoutedNetR Val (List (X × Val)))) α} {k : ℕ},
      OracleComp.IsCostBounded (obsROLogCost (obsROPartyPort n decX decVal) logged) prog k →
      ∀ (s : ObsROTranscriptState X Val) (sO : State),
        (encTranscript encX encVal s.transcript).length + (2 * V + 12) * k ≤
          (2 * V + 12) * B (e.secParam, e.aux) →
        RepliesFitOn
          (corruptRouter C ((obsROTranscriptFunc n X Val logged).toProtocol e.secParam C))
          WordInterface.empty (WordInterface.exec (obsROPartyPort n decX decVal)
            (WordPort.sum (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)))
          e.replyBound ((2 * V + 12) * B (e.secParam, e.aux) + V + 2) o prog s sO from
    hrec (hcost e.secParam e.aux) _ sO (by simp)
  intro α prog k h
  induction h with
  | pure a _ => exact fun s sO _ => .pure a _ _
  | liftBind op cont k _ ih =>
    intro s sO hs
    cases op with
    | inl _ => exact .coin fun a => ih a s sO hs
    | inr q =>
      rw [Nat.mul_add] at hs
      have hstep := fun x hx => transcriptFunc_router_step decX decVal (logged := logged)
        (fun v => hV ⟨v, rfl⟩) q s x (κ := e.secParam) (C := C)
          (mem_closeEval_of_mem_lowerWith_empty (b := e.replyBound) hx)
      exact .query (fun x hx => (hstep x.1 (ProbOracleComp.mem_support_of_mem o hx)).1.trans
        (by omega)) fun x hx => ih x.1.1 x.1.2 x.2 (by
          have := (hstep x.1 (ProbOracleComp.mem_support_of_mem o hx)).2
          omega)

/-- `Computational.ProtocolCap` transfers between the transcript protocol and its functionality for
every logging policy, adversary, corruption set, and environment. -/
theorem protocolCap_obsROTranscriptProto_iff (decX : Decoder encX) (decVal : Decoder encVal)
    (shouldLog : Caller (Position Unit n) → Unit → Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary n X Val Unit (List (X × Val)) AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n X Val AdvQ AdvR) :
    Computational.ProtocolCap (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)
        (obsROTranscriptProto n X Val shouldLog) A C Z ↔
      Computational.ProtocolCap (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)
        (obsROTranscriptFunc n X Val fun i =>
          shouldLog (.component ⟨(), some i⟩) ()).toProtocol A C Z := by
  have heval : ∀ (κ : ℕ) (p : ProbOracleComp (execSpec n X Val _ _) Bool), _ := fun κ p =>
    eval_exec_obsROTranscriptProto shouldLog (dummyAdversary n _ _) C (fun _ _ => p) κ []
  simp only [exec_dummyAdversary] at heval
  constructor <;> rintro ⟨cap, hcap, hreach⟩ <;> refine ⟨cap, hcap, fun e _ o sO s0 hs0 => ?_⟩
  · exact .of_eval_run_eq (fun p => (heval e.secParam p).symm) hs0
      fun s hs => hreach e _ o sO s hs
  · exact .of_eval_run_eq (heval e.secParam) hs0 fun s hs => hreach e _ o sO s hs

/-- When no party is logged (in particular under `crossSessionLog`), `ProtocolCap` holds for every
adversary, corruption set, and environment. -/
theorem protocolCap_obsROTranscriptProto_of_unlogged (decX : Decoder encX) (decVal : Decoder encVal)
    {shouldLog : Caller (Position Unit n) → Unit → Bool}
    (hlog : ∀ i, shouldLog (.component ⟨(), some i⟩) () = false) {AdvQ AdvR : Type}
    (A : ExecAdversary n X Val Unit (List (X × Val)) AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n X Val AdvQ AdvR) :
    Computational.ProtocolCap (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)
      (obsROTranscriptProto n X Val shouldLog) A C Z :=
  (protocolCap_obsROTranscriptProto_iff decX decVal shouldLog A C Z).mpr <|
    protocolCap_obsROTranscriptFunc_of_logCost decX decVal _ A C Z (B := fun _ => 0) (.const 0)
      fun κ z => .of_forall_cost_eq_zero (fun q => by
        rcases q with _ | _ | _ | _ <;> simp [obsROLogCost, hlog]) _

/-- Steadiness-free `Computational.ExecCap` for the transcript protocol under every logging policy.
The request-cost hypothesis on `Z` cannot be weakened to strict PPT, even for the dummy adversary:
see `not_protocolCap_obsROLogDoubling`. -/
theorem execCap_obsROTranscriptProto_of_cost (decX : Decoder encX) (decVal : Decoder encVal)
    (shouldLog : Caller (Position Unit n) → Unit → Bool) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) {A : ExecAdversary n X Val Unit (List (X × Val)) AdvQ AdvR}
    (hA : A.IsPPT (WordPort.sum (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)) control)
    (hAcost : AdversaryRequestCostBounded
      (WordPort.sum (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)) control A)
    (C : Finset (Fin n)) {Z : Environment n X Val AdvQ AdvR}
    (hZ : HasPolyRequestCost (obsROPartyPort n decX decVal) control Z) :
    Computational.ExecCap (obsROPartyPort n decX decVal) (obsROLogPort decX decVal) control
      (obsROTranscriptProto n X Val shouldLog) A C Z := by
  refine ⟨(hA.liftAdversary (party := obsROPartyPort n decX decVal)).replyCapOn_of_cost C Z hZ, ?_⟩
  obtain ⟨B, hB, hcost⟩ := hasPolyRequestCost_absorbAdversary _ _ control hAcost C Z hZ
  refine (protocolCap_obsROTranscriptProto_iff decX decVal shouldLog A C Z).mpr <|
    protocolCap_obsROTranscriptFunc_of_logCost decX decVal _ A C Z hB fun κ z =>
      (hcost κ z).of_le fun q => ?_
  rcases q with _ | q | q | _
  · exact Nat.zero_le _
  · dsimp only [obsROLogCost]
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  · dsimp only [obsROLogCost]
    split_ifs
    · exact Nat.succ_le_succ (Nat.le_succ _)
    · exact Nat.zero_le _
  · exact Nat.zero_le _

end Caps

/-! ### `Profile.execCut` profiles and zero-error emulation -/

section Emulation

variable {n : ℕ} [NeZero n] {X Val : Type} [DecidableEq X] [Fintype Val] [Nonempty Val]
  {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
  (decX : Decoder encX) (decVal : Decoder encVal)

/-- `Profile.execCut`-hardened source profile for the transcript protocol under `shouldLog`. -/
@[expose] noncomputable def obsROExecCutSource
    (shouldLog : Caller (Position Unit n) → Unit → Bool) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.Profile n X Val Unit (List (X × Val)) AdvQ AdvR :=
  Computational.Profile.execCut (obsROPartyPort n decX decVal) (obsROLogPort decX decVal) control
    (obsROTranscriptProto n X Val shouldLog)

/-- `Profile.execCut`-hardened ideal target profile for the transcript functionality logging the
parties selected by `logged`. -/
@[expose] noncomputable def obsROExecCutTarget (logged : Fin n → Bool) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.Profile n X Val Unit (List (X × Val)) AdvQ AdvR :=
  Computational.Profile.execCut (obsROPartyPort n decX decVal) (obsROLogPort decX decVal) control
    (obsROTranscriptFunc n X Val logged).toProtocol

/-- Zero-error `RuntimeBudget` emulation of the transcript functionality by the transcript protocol
between their matched `Profile.execCut` profiles, with the adversary itself as simulator and the
same budget. No extra hypothesis (`[Finite X]`, dyadic `Val`, or restriction on `shouldLog`) is
needed. -/
theorem obsROTranscriptProto_execCut_concreteEmulates
    (shouldLog : Caller (Position Unit n) → Unit → Bool) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) (minCap : ℕ → ℕ) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime (obsROPartyPort n decX decVal) control
        (obsROExecCutSource decX decVal shouldLog control) minCap)
      (Computational.ConcreteProfile.ofRuntime (obsROPartyPort n decX decVal) control
        (obsROExecCutTarget decX decVal (fun i => shouldLog (.component ⟨(), some i⟩) ()) control)
        minCap)
      (obsROTranscriptProto n X Val shouldLog)
      (obsROTranscriptFunc n X Val fun i => shouldLog (.component ⟨(), some i⟩) ()).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun A hA => ⟨A, Computational.ConcreteWitness.of_eval_eq hA
    (fun _ _ C Z _ ⟨⟨hAdv, hProto⟩, hRt⟩ =>
      ⟨⟨hAdv, (protocolCap_obsROTranscriptProto_iff decX decVal shouldLog A C Z).mp hProto⟩, hRt⟩)
    (eval_exec_obsROTranscriptProto shouldLog A)⟩

/-- Asymptotic `Computational.EmulatesOn` of the transcript functionality by the transcript protocol
between their matched `Profile.execCut` profiles, for every logging policy. -/
theorem obsROTranscriptProto_execCut_emulatesOn
    (shouldLog : Caller (Position Unit n) → Unit → Bool) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (obsROPartyPort n decX decVal) control
      (obsROExecCutSource decX decVal shouldLog control)
      (obsROExecCutTarget decX decVal (fun i => shouldLog (.component ⟨(), some i⟩) ()) control)
      (obsROTranscriptProto n X Val shouldLog)
      (obsROTranscriptFunc n X Val fun i => shouldLog (.component ⟨(), some i⟩) ()).toProtocol :=
  fun A hA => ⟨A, hA,
    fun C Z ⟨hZ, hAdv, hProto⟩ =>
      ⟨hZ, hAdv, (protocolCap_obsROTranscriptProto_iff decX decVal shouldLog A C Z).mp hProto⟩,
    fun C Z _ => Computational.Close.of_eval_eq (eval_exec_obsROTranscriptProto shouldLog A C Z)⟩

/-- `Computational.BoundedEmulation` for the transcript protocol over a finite domain and a dyadic
range; by `obsROTranscriptProto_isPPT_iff` neither hypothesis can be dropped. -/
theorem obsROTranscriptProto_boundedEmulation [Finite X] (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    (shouldLog : Caller (Position Unit n) → Unit → Bool) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.BoundedEmulation (obsROPartyPort n decX decVal) control
      (obsROLogPort decX decVal) (obsROLogPort decX decVal) (obsROTranscriptProto n X Val shouldLog)
      (obsROTranscriptFunc n X Val fun i =>
        shouldLog (.component ⟨(), some i⟩) ()).toProtocol where
  routing := WordPort.computable_partyIndex _
  real := (obsROTranscriptProto_isPPT_iff decX decVal shouldLog).mpr ⟨‹_›, hdyad⟩
  ideal := ((obsROTranscriptFunc_isPPT_iff decX decVal _).mpr ⟨‹_›, hdyad⟩).toProtocol
  emulates := obsROTranscriptProto_execCut_emulatesOn decX decVal shouldLog control

/-- Closed untruncated strict-PPT output law of the real execution on every test admitted by the
`Profile.execCut` source profile. -/
theorem isPPT_exec_obsROTranscriptProto [Finite X] (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    {shouldLog : Caller (Position Unit n) → Unit → Bool} {AdvQ AdvR : Type}
    {control : WordPort AdvQ AdvR} {A : ExecAdversary n X Val Unit (List (X × Val)) AdvQ AdvR}
    (hA : (obsROExecCutSource decX decVal shouldLog control).Eligible control A)
    {C : Finset (Fin n)} {Z : Environment n X Val AdvQ AdvR}
    (hZ : (obsROExecCutSource decX decVal shouldLog control).Tests (obsROPartyPort n decX decVal)
      control A C Z) :
    IsPPT encBool fun κ z => exec (obsROTranscriptProto n X Val shouldLog) A C Z κ z :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex _)
    ((obsROTranscriptProto_isPPT_iff decX decVal shouldLog).mpr ⟨‹_›, hdyad⟩) hA.1 hZ.1 C hZ.2.1
    hZ.2.2

/-- Closed untruncated strict-PPT output law of the ideal execution on every test admitted by the
`Profile.execCut` target profile. -/
theorem isPPT_exec_obsROTranscriptFunc [Finite X] (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    {logged : Fin n → Bool} {AdvQ AdvR : Type}
    {control : WordPort AdvQ AdvR} {S : ExecAdversary n X Val Unit (List (X × Val)) AdvQ AdvR}
    (hS : (obsROExecCutTarget decX decVal logged control).Eligible control S)
    {C : Finset (Fin n)} {Z : Environment n X Val AdvQ AdvR}
    (hZ : (obsROExecCutTarget decX decVal logged control).Tests (obsROPartyPort n decX decVal)
      control S C Z) :
    IsPPT encBool fun κ z => exec (obsROTranscriptFunc n X Val logged).toProtocol S C Z κ z :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex _)
    ((obsROTranscriptFunc_isPPT_iff decX decVal logged).mpr ⟨‹_›, hdyad⟩).toProtocol hS.1 hZ.1 C
    hZ.2.1 hZ.2.2

end Emulation

end Cslib.Crypto.Protocols.UC.ObservableRO
