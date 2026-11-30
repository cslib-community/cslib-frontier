/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Codec
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Growth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Tactic.PPT

/-!
# Strict polynomial-time certificate of the joint-state signature simulator

The simulator `jucSigSim m` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Defs.lean`
translates the network of the joint-state signature protocol into the backdoors of the
multi-session signature functionality, after [CanettiRabin2003]. It is strict polynomial time in
the word model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean`, between the ports
`jucIdealNetPort` and `jucRealNetPort`, for every number `m ≥ 1` of sessions, with no assumption.

An activation makes at most two calls to the multi-session functionality and applies one
transition of the shared copy of `fsig`. The certificate presents the state with
`jucSigSimCodec` and bounds the growth of the state word by the request word and a polynomial of
the parameter. Replies to network queries repeat stored words, so they are bounded relative to
the state word only; `jucSigSim_activation_le` records this for compositions. The model is that
of the library: a fixed number of sessions, static corruption and pulled messages (#8377), and
polynomial time on word interfaces (#5293), not on the machines of [Canetti2020], Section 3.2.

## Main definitions

* `Cslib.Crypto.Protocols.UC.jucSigSimCertificate`: the certificate.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_jucSigSim`: the simulator is strict polynomial time.
* `Cslib.Crypto.Protocols.UC.jucSigSim_activation_le`: what an activation returns and stores
  exceeds the state word by at most a polynomial of the parameter times the request length.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

variable {α : Type} {encIn : α ↪ List Bool}

/-! ### Replies of the multi-session functionality -/

private abbrev encTriple : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encPair encBits (encPair encBits encBits)

private abbrev encBackRSum :
    (Bool ⊕ Option (List Bool) ⊕ Option (List Bool × List Bool × List Bool) ⊕ Unit) ↪ List Bool :=
  encSum encBool (encSum (encOption encBits) (encSum (encOption encTriple) encUnit))

private theorem computable_sigBackREquiv :
    ComputableInPolyTime (sigBackREquiv : SigBackR → _) sigBackPort.reply encBackRSum :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Whether a reply reports that key generation is requested. -/
private def reportsKeyGen : RoutedNetR SigOutput SigBackR → Bool
  | .inr (.keyGenPending pending) => pending
  | _ => false

private theorem reportsKeyGen_eq (r : RoutedNetR SigOutput SigBackR) :
    reportsKeyGen r = decide (r = .inr (.keyGenPending true)) := by
  rcases r with _ | (b | _ | _ | _) <;> simp [reportsKeyGen]

/-- The message that a reply reports as waiting for a signature. -/
private def reportedSign : RoutedNetR SigOutput SigBackR → Option (List Bool)
  | .inr (.signPending msg) => msg
  | _ => none

/-- The verification request that a reply reports as unanswered. -/
private def reportedVerify :
    RoutedNetR SigOutput SigBackR → Option (List Bool × List Bool × List Bool)
  | .inr (.verifyPending req) => req
  | _ => none

/-- The output in a reply to an input of a corrupted party. -/
private def partyReply : RoutedNetR SigOutput SigBackR → Option SigOutput :=
  Sum.elim id fun _ => none

private theorem computable_reportsKeyGen_aux :
    ComputableInPolyTime reportsKeyGen sigIdealNetPort.reply encBool :=
  ComputableInPolyTime.of_enc_eq
    (ComputableInPolyTime.sumElim
      (ComputableInPolyTime.const (encIn := sigPartyPort.reply) (encOut := encBool) false)
      ((ComputableInPolyTime.sumElim ComputableInPolyTime.id'
        (ComputableInPolyTime.const false)).comp computable_sigBackREquiv))
    fun r => by rcases r with _ | (_ | _ | _ | _) <;> rfl

private theorem computable_reportedSign_aux :
    ComputableInPolyTime reportedSign sigIdealNetPort.reply (encOption encBits) :=
  ComputableInPolyTime.of_enc_eq
    (ComputableInPolyTime.sumElim
      (ComputableInPolyTime.const (encIn := sigPartyPort.reply) (encOut := encOption encBits) none)
      ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
        (ComputableInPolyTime.sumElim ComputableInPolyTime.id'
          (ComputableInPolyTime.const none))).comp computable_sigBackREquiv))
    fun r => by rcases r with _ | (_ | _ | _ | _) <;> rfl

private theorem computable_reportedVerify_aux :
    ComputableInPolyTime reportedVerify sigIdealNetPort.reply (encOption encTriple) :=
  ComputableInPolyTime.of_enc_eq
    (ComputableInPolyTime.sumElim
      (ComputableInPolyTime.const (encIn := sigPartyPort.reply) (encOut := encOption encTriple)
        none)
      ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
        (ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
          (ComputableInPolyTime.sumElim ComputableInPolyTime.id'
            (ComputableInPolyTime.const none)))).comp computable_sigBackREquiv))
    fun r => by rcases r with _ | (_ | _ | _ | _) <;> rfl

private theorem computable_partyReply_aux :
    ComputableInPolyTime partyReply sigIdealNetPort.reply (encOption sigIOPort.reply) :=
  ComputableInPolyTime.of_enc_eq
    (ComputableInPolyTime.sumElim ComputableInPolyTime.id'
      (ComputableInPolyTime.const (encIn := sigBackPort.reply) none))
    fun r => by rcases r with _ | _ <;> rfl

@[local fun_prop]
private theorem computable_reportsKeyGen {r : α → RoutedNetR SigOutput SigBackR}
    (hr : ComputableInPolyTime r encIn sigIdealNetPort.reply) :
    ComputableInPolyTime (fun a => reportsKeyGen (r a)) encIn encBool :=
  computable_reportsKeyGen_aux.comp hr

@[local fun_prop]
private theorem computable_reportedSign {r : α → RoutedNetR SigOutput SigBackR}
    (hr : ComputableInPolyTime r encIn sigIdealNetPort.reply) :
    ComputableInPolyTime (fun a => reportedSign (r a)) encIn (encOption encBits) :=
  computable_reportedSign_aux.comp hr

@[local fun_prop]
private theorem computable_reportedVerify {r : α → RoutedNetR SigOutput SigBackR}
    (hr : ComputableInPolyTime r encIn sigIdealNetPort.reply) :
    ComputableInPolyTime (fun a => reportedVerify (r a)) encIn (encOption encTriple) :=
  computable_reportedVerify_aux.comp hr

/-! ### Inputs and queries as words -/

private theorem computable_sigInputEquiv_symm :
    ComputableInPolyTime (sigInputEquiv.symm : _ → SigInput)
      (encSum encUnit (encSum encUnit (encSum encBits (encSum encUnit
        (encSum encTriple encUnit)))))
      sigIOPort.query :=
  ComputableInPolyTime.of_eq fun a => by simp [sigIOPort]

@[local fun_prop]
private theorem computable_inputSign {w : α → List Bool}
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => SigInput.sign (w a)) encIn sigIOPort.query :=
  computable_sigInputEquiv_symm.comp
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.sumInl _ _).comp hw)))

@[local fun_prop]
private theorem computable_inputVerify {pk msg sig : α → List Bool}
    (hpk : ComputableInPolyTime pk encIn encBits) (hmsg : ComputableInPolyTime msg encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encBits) :
    ComputableInPolyTime (fun a => SigInput.verify (pk a) (msg a) (sig a)) encIn
      sigIOPort.query :=
  computable_sigInputEquiv_symm.comp
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
        ((ComputableInPolyTime.sumInl _ _).comp (hpk.prod (hmsg.prod hsig)))))))

@[local fun_prop]
private theorem computable_tagSession {m : ℕ} (j : Fin m) {w : α → List Bool}
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => tagSession j (w a)) encIn encBits := by
  have h : ComputableInPolyTime (fun a => List.replicate j.val true ++ ([false] ++ w a)) encIn
      encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const _)
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const _) hw)
  exact h

@[local fun_prop]
private theorem computable_routedCall (C : Finset (Fin 2)) (i : Fin 2) {x : α → SigInput}
    {e : α → SigState} (hx : ComputableInPolyTime x encIn sigIOPort.query)
    (he : ComputableInPolyTime e encIn jucSigSimCodec.enc) :
    ComputableInPolyTime (fun a => sigRoutedCall C i (x a) (e a)) encIn
      (encPair (encOption sigIOPort.reply) jucSigSimCodec.enc) :=
  (computable_sigRoutedCall C i).comp (he.prod hx)

private theorem computable_sigBackQEquiv_symm :
    ComputableInPolyTime (sigBackQEquiv.symm : _ → SigBackQ)
      (encSum encUnit (encSum encBits (encSum encUnit (encSum encBits (encSum encUnit encBool)))))
      sigBackPort.query :=
  ComputableInPolyTime.of_eq fun a => by simp [sigBackPort]

private theorem computable_deliverKeyGenQ {f : α → List Bool}
    (hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime (fun a => SigBackQ.deliverKeyGen (f a)) encIn sigBackPort.query :=
  computable_sigBackQEquiv_symm.comp
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInl _ _).comp hf))

private theorem computable_idealBack {m : ℕ} [NeZero m] (j : Fin m) {b : α → SigBackQ}
    (hb : ComputableInPolyTime b encIn sigBackPort.query) :
    ComputableInPolyTime (fun a => (Sum.inr ⟨j, b a⟩ : JucIdealQ m)) encIn
      (jucIdealNetPort m).query := by
  have h : ComputableInPolyTime (fun a => (⟨j, b a⟩ : SubSessionBackdoor (Fin m) SigBackQ)) encIn
      (jucBackPort m).query :=
    ((ComputableInPolyTime.const (encOut := encFinEnum (Fin m)) j).prod hb).of_enc_eq
      fun _ => rfl
  exact (ComputableInPolyTime.sumInr (jucPartyPort m).query (jucBackPort m).query).comp h

/-! ### The parts of a request -/

/-- The input of a corrupted party in a request, or a fixed input. -/
private def partyPart (m : ℕ) [NeZero m] :
    JucRoutedQ m → Fin 2 × SubSessionInput (Fin m) SigInput :=
  Sum.elim id fun _ => (0, ⟨0, .keyGen⟩)

/-- The network query to the shared copy in a request, or a fixed query. -/
private def netPart (m : ℕ) : JucRoutedQ m → RoutedNetQ 2 SigInput SigBackQ :=
  Sum.elim (fun _ => Sum.inr .pollKeyGen) (Sum.elim (fun _ => Sum.inr .pollKeyGen) id)

/-- The kind of a request: an input of a corrupted party, a scheduling query, or a network query
to the shared copy. -/
private abbrev SimTag (m : ℕ) : Type := Unit ⊕ JucNetQ m ⊕ Unit

private def simTag (m : ℕ) : JucRoutedQ m → SimTag m :=
  Sum.elim (fun _ => Sum.inl ())
    (Sum.elim (fun t => Sum.inr (Sum.inl t)) fun _ => Sum.inr (Sum.inr ()))

/-- The request of a given kind with the parts of `q`. -/
private def simRequest (m : ℕ) [NeZero m] : SimTag m → JucRoutedQ m → JucRoutedQ m
  | .inl _, q => Sum.inl (partyPart m q)
  | .inr (.inl t), _ => Sum.inr (Sum.inl t)
  | .inr (.inr _), q => Sum.inr (Sum.inr (netPart m q))

private theorem simRequest_simTag (m : ℕ) [NeZero m] (q : JucRoutedQ m) :
    simRequest m (simTag m q) q = q := by
  rcases q with p | (t | q) <;> rfl

private theorem computable_partyPart (m : ℕ) [NeZero m] :
    ComputableInPolyTime (partyPart m) (jucRealNetPort m).query (jucPartyPort m).query :=
  ComputableInPolyTime.sumElim ComputableInPolyTime.id' (ComputableInPolyTime.const _)

private theorem computable_netPart (m : ℕ) [NeZero m] :
    ComputableInPolyTime (netPart m) (jucRealNetPort m).query sigIdealNetPort.query :=
  ComputableInPolyTime.sumElim (ComputableInPolyTime.const _)
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.const _) ComputableInPolyTime.id')

private theorem computable_simTag (m : ℕ) [NeZero m] :
    ComputableInPolyTime (simTag m) (jucRealNetPort m).query
      (encSum encUnit (encSum (jucTickPort m).query encUnit)) :=
  ComputableInPolyTime.sumElim (ComputableInPolyTime.const _)
    (ComputableInPolyTime.sumElim
      ((ComputableInPolyTime.sumInr encUnit (encSum (jucTickPort m).query encUnit)).comp
        (ComputableInPolyTime.sumInl (jucTickPort m).query encUnit))
      (ComputableInPolyTime.const _))

/-! ### The state after a scheduling query -/

/-- The state of the simulator after it registered the request for a key. -/
private def keyState (C : Finset (Fin 2)) (e : SigState) : SigState :=
  (sigRoutedCall C 0 .keyGen e).2

/-- The key that the shared copy reports once the request for a key is registered. -/
private def keyOf (C : Finset (Fin 2)) (e : SigState) : Option (List Bool) :=
  sigKeyOf (sigRoutedCall C 0 .pollKey (keyState C e)).1

private theorem computable_keyState (C : Finset (Fin 2)) :
    ComputableInPolyTime (keyState C) jucSigSimCodec.enc jucSigSimCodec.enc := by
  have h : ComputableInPolyTime (fun e : SigState => (sigRoutedCall C 0 SigInput.keyGen e).2)
      jucSigSimCodec.enc jucSigSimCodec.enc := by fun_prop
  exact h

private theorem computable_keyOf (C : Finset (Fin 2)) :
    ComputableInPolyTime (keyOf C) jucSigSimCodec.enc (encOption encBits) :=
  computable_jucSimKey C

/-- The state of the simulator after the poll for the request of party `i` in session `j`
returned `r`. -/
private def submitState {m : ℕ} (C : Finset (Fin 2)) (i : Fin 2) (j : Fin m) (e : SigState)
    (r : RoutedNetR SigOutput SigBackR) : SigState :=
  ((jucReported r).map (tagInput j)).elim e fun x => (sigRoutedCall C i x e).2

private theorem submitState_eq {m : ℕ} (C : Finset (Fin 2)) (i : Fin 2) (j : Fin m)
    (e : SigState) (r : RoutedNetR SigOutput SigBackR) :
    submitState C i j e r =
      if (reportedSign r).isSome then
        (sigRoutedCall C i (.sign (tagSession j ((reportedSign r).getD []))) e).2
      else if (reportedVerify r).isSome then
        (sigRoutedCall C i (.verify ((reportedVerify r).getD ([], [], [])).1
          (tagSession j ((reportedVerify r).getD ([], [], [])).2.1)
          ((reportedVerify r).getD ([], [], [])).2.2) e).2
      else e := by
  rcases r with _ | (_ | (_ | msg) | (_ | ⟨pk, msg, sig⟩) | _) <;> rfl

private theorem computable_submitState {m : ℕ} (C : Finset (Fin 2)) (i : Fin 2) (j : Fin m) :
    ComputableInPolyTime
      (fun p : SigState × RoutedNetR SigOutput SigBackR => submitState C i j p.1 p.2)
      (encPair jucSigSimCodec.enc sigIdealNetPort.reply) jucSigSimCodec.enc := by
  simp only [submitState_eq]
  fun_prop

/-! ### An activation of the simulator at the word level -/

/-- One call to the multi-session functionality, lowered to words with the reply cut at `limit`
bits. -/
private abbrev idealCall (m : ℕ) [NeZero m] (limit : ℕ) (q : JucIdealQ m) :
    WordOracleComp Unit (RoutedNetR SigOutput SigBackR) :=
  (WordInterface.net (jucIdealNetPort m)).lowerQuery limit q

/-- An activation of `jucSigSim m` for the corrupted parties `C` in the state `e`, at the word
level, with replies cut at `limit` bits: the reply and the next state. -/
private def simWord (m : ℕ) [NeZero m] (C : Finset (Fin 2)) (limit : ℕ) (e : SigState) :
    JucRoutedQ m → WordOracleComp Unit (JucRoutedR × SigState)
  | .inl p => (fun r => (Sum.inl (partyReply r), e)) <$> idealCall m limit (Sum.inl p)
  | .inr (.inl (.key j)) => do
    let r ← idealCall m limit (Sum.inr ⟨j, .pollKeyGen⟩)
    if reportsKeyGen r && (keyOf C e).isSome then
      (fun _ => (Sum.inr (Sum.inl ()), keyState C e)) <$>
        idealCall m limit (Sum.inr ⟨j, .deliverKeyGen ((keyOf C e).getD [])⟩)
    else pure (Sum.inr (Sum.inl ()), if reportsKeyGen r then keyState C e else e)
  | .inr (.inl (.submit i j)) =>
    if (e.unanswered i).isSome then pure (Sum.inr (Sum.inl ()), e)
    else (fun r => (Sum.inr (Sum.inl ()), submitState C i j e r)) <$>
      idealCall m limit (Sum.inr ⟨j, sigBackPoll i⟩)
  | .inr (.inr q) =>
    if (jucForward (m := m) C e q).isSome then
      (fun _ => (Sum.inr (Sum.inr (sigRoutedNet C q e).1), (sigRoutedNet C q e).2)) <$>
        idealCall m limit (Sum.inr ((jucForward (m := m) C e q).getD ⟨0, .pollKeyGen⟩))
    else pure (Sum.inr (Sum.inr (sigRoutedNet C q e).1), (sigRoutedNet C q e).2)

/-- An activation of `jucSigSim m`, lowered to words, is its word-level activation. -/
private theorem lowerWith_jucSigSim_handle (m : ℕ) [NeZero m] (κ : ℕ) (C : Finset (Fin 2))
    (limit : ℕ) (q : JucRoutedQ m) (e : SigState) :
    ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) limit
        (((jucSigSim m κ C).handle q).run e) = simWord m C limit e q := by
  rcases q with p | ((j | ⟨i, j⟩) | q)
  · simp only [jucSigSim, simWord, partyReply, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
      map_eq_bind_pure_comp, Function.comp_def]
    rfl
  · cases hk : sigKeyOf
        (sigRoutedCall C 0 SigInput.pollKey (sigRoutedCall C 0 SigInput.keyGen e).2).1 with
    | none =>
      simp only [jucSigSim, simWord, keyOf, keyState, hk, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, Option.isSome_none,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      refine bind_congr fun r => ?_
      by_cases hr : r = Sum.inr (SigBackR.keyGenPending true)
      · subst hr
        simp only [↓reduceIte, Fin.isValue, bind_pure_comp, map_pure,
          ProbOracleComp.simulate_pure, reportsKeyGen]
        rfl
      · have h1 : reportsKeyGen r = false := by rw [reportsKeyGen_eq]; exact decide_eq_false hr
        simp only [hr, ↓reduceIte, ProbOracleComp.simulate_pure, h1, Bool.false_eq_true]
        rfl
    | some pk =>
      simp only [jucSigSim, simWord, keyOf, keyState, hk, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, Option.isSome_some,
        Bool.and_true, Option.getD_some]
      refine bind_congr fun r => ?_
      by_cases hr : r = Sum.inr (SigBackR.keyGenPending true)
      · subst hr
        simp only [↓reduceIte, bind_pure_comp, map_eq_bind_pure_comp, Fin.isValue, bind_assoc,
          Function.comp_apply, pure_bind, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, reportsKeyGen]
        rfl
      · have h1 : reportsKeyGen r = false := by rw [reportsKeyGen_eq]; exact decide_eq_false hr
        simp only [hr, ↓reduceIte, ProbOracleComp.simulate_pure, h1, Bool.false_eq_true]
        rfl
  · by_cases hu : (e.unanswered i).isSome = true
    · simp only [jucSigSim, Fin.isValue, ProbOracleComp.lowerWith, StateT.run, hu, ↓reduceIte,
        ProbOracleComp.simulate_pure, simWord]
      rfl
    · simp only [jucSigSim, Fin.isValue, ProbOracleComp.lowerWith, StateT.run, hu,
        Bool.false_eq_true, ↓reduceIte, Option.elim_map, bind_pure_comp, map_eq_bind_pure_comp,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, Function.comp_apply,
        ProbOracleComp.simulate_pure, simWord, submitState]
      rfl
  · cases hf : jucForward (m := m) C e q with
    | none =>
      simp only [jucSigSim, Fin.isValue, ProbOracleComp.lowerWith, StateT.run, hf, bind_pure_comp,
        map_eq_bind_pure_comp, pure_bind, Function.comp_apply, ProbOracleComp.simulate_pure,
        simWord, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rfl
    | some _ =>
      simp only [jucSigSim, Fin.isValue, ProbOracleComp.lowerWith, StateT.run, hf, bind_pure_comp,
        map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure, simWord, Option.isSome_some, ↓reduceIte, Option.getD_some]
      rfl

/-! ### The word-level activation is strict oracle polynomial time -/

/-- The argument of a word activation: the parameter, the request and the state word. -/
private abbrev CallArg : Type := PPTParam 2 × (Unit × List Bool) × List Bool

private noncomputable abbrev encCall : CallArg ↪ List Bool :=
  encHandlerCall (encPPTParam 2) (encFinite Unit) encBits

/-- The request of a word activation. -/
private abbrev callReq (m : ℕ) [NeZero m] (x : CallArg) : JucRoutedQ m :=
  (jucRealNetPort m).queryDecoder.decode x.2.1.2

/-- The state of a word activation. -/
private abbrev callState (x : CallArg) : SigState := jucSigSimCodec.decode x.2.2

private abbrev encSimOut (m : ℕ) [NeZero m] : (JucRoutedR × SigState) ↪ List Bool :=
  encPair (jucRealNetPort m).reply jucSigSimCodec.enc

private theorem computable_callReq (m : ℕ) [NeZero m] :
    ComputableInPolyTime (callReq m) encCall (jucRealNetPort m).query :=
  (jucRealNetPort m).queryDecoder.computableInPolyTime.comp
    (by unfold encCall encHandlerCall; fun_prop)

private theorem computable_callState :
    ComputableInPolyTime callState encCall jucSigSimCodec.enc :=
  computable_jucSigSimCodec_decode.comp (by unfold encCall encHandlerCall; fun_prop)

private theorem computable_callLimit :
    ComputableInPolyTime (fun x : CallArg => x.1.replyBound) encCall encUnary := by
  unfold encCall encHandlerCall; fun_prop

private theorem computable_callState' :
    ComputableInPolyTime (fun a : CallArg × RoutedNetR SigOutput SigBackR => callState a.1)
      (encPair encCall sigIdealNetPort.reply) jucSigSimCodec.enc :=
  computable_callState.comp (ComputableInPolyTime.fst encCall sigIdealNetPort.reply)

private theorem computable_callLimit' :
    ComputableInPolyTime (fun a : CallArg × RoutedNetR SigOutput SigBackR => a.1.1.replyBound)
      (encPair encCall sigIdealNetPort.reply) encUnary :=
  computable_callLimit.comp (ComputableInPolyTime.fst encCall sigIdealNetPort.reply)

/-- One lowered call to the multi-session functionality is strict oracle polynomial time when its
query and its reply limit are computed in polynomial time. -/
private theorem isOraclePPTOn_idealCall (m : ℕ) [NeZero m] {β : Type} {input : β ↪ List Bool}
    {q : β → JucIdealQ m} {limit : β → ℕ}
    (hq : ComputableInPolyTime q input (jucIdealNetPort m).query)
    (hlimit : ComputableInPolyTime limit input encUnary) :
    IsOraclePPTOn input sigIdealNetPort.reply (fun a => idealCall m (limit a) (q a)) :=
  (IsOraclePPTOn.query_take () hq.encoding_comp hlimit).map
    (jucIdealNetPort m).replyDecoder.computableInPolyTime

private theorem isOraclePPTOn_simParty (m : ℕ) [NeZero m] (C : Finset (Fin 2)) :
    IsOraclePPTOn encCall (encSimOut m) (fun x : CallArg =>
      simWord m C x.1.replyBound (callState x) (Sum.inl (partyPart m (callReq m x)))) := by
  have hq : ComputableInPolyTime
      (fun x : CallArg => (Sum.inl (partyPart m (callReq m x)) : JucIdealQ m)) encCall
      (jucIdealNetPort m).query :=
    (ComputableInPolyTime.sumInl (jucPartyPort m).query (jucBackPort m).query).comp
      ((computable_partyPart m).comp (computable_callReq m))
  have hf : ComputableInPolyTime
      (fun a : CallArg × RoutedNetR SigOutput SigBackR =>
        ((Sum.inl (partyReply a.2) : JucRoutedR), callState a.1))
      (encPair encCall sigIdealNetPort.reply) (encSimOut m) :=
    ((ComputableInPolyTime.sumInl (jucPartyPort m).reply
      (encSum encUnit sigIdealNetPort.reply)).comp
      (computable_partyReply_aux.comp
        (ComputableInPolyTime.snd encCall sigIdealNetPort.reply))).prod computable_callState'
  simp only [simWord]
  exact (isOraclePPTOn_idealCall m hq computable_callLimit).map_with
    (f := fun x r => ((Sum.inl (partyReply r) : JucRoutedR), callState x)) hf

/-- The reply and the state after a poll for key generation that delivers no key. -/
private theorem computable_keyStay (m : ℕ) [NeZero m] (C : Finset (Fin 2)) :
    ComputableInPolyTime
      (fun a : CallArg × RoutedNetR SigOutput SigBackR =>
        ((Sum.inr (Sum.inl ()) : JucRoutedR),
          if reportsKeyGen a.2 then keyState C (callState a.1) else callState a.1))
      (encPair encCall sigIdealNetPort.reply) (encSimOut m) := by
  have hrep : ComputableInPolyTime
      (fun a : CallArg × RoutedNetR SigOutput SigBackR => reportsKeyGen a.2)
      (encPair encCall sigIdealNetPort.reply) encBool :=
    computable_reportsKeyGen_aux.comp (ComputableInPolyTime.snd encCall sigIdealNetPort.reply)
  have hst := computable_callState'
  have hks : ComputableInPolyTime
      (fun a : CallArg × RoutedNetR SigOutput SigBackR => keyState C (callState a.1))
      (encPair encCall sigIdealNetPort.reply) jucSigSimCodec.enc :=
    (computable_keyState C).comp computable_callState'
  have hstate : ComputableInPolyTime
      (fun a : CallArg × RoutedNetR SigOutput SigBackR =>
        if reportsKeyGen a.2 then keyState C (callState a.1) else callState a.1)
      (encPair encCall sigIdealNetPort.reply) jucSigSimCodec.enc := by
    fun_prop
  exact (ComputableInPolyTime.const (Sum.inr (Sum.inl ()))).prod hstate

/-- Delivering the verification key to the functionality of session `j`. -/
private theorem isOraclePPTOn_keyDeliver (m : ℕ) [NeZero m] (C : Finset (Fin 2)) (j : Fin m) :
    IsOraclePPTOn (encPair encCall sigIdealNetPort.reply) (encSimOut m)
      (fun a : CallArg × RoutedNetR SigOutput SigBackR =>
        (fun _ : RoutedNetR SigOutput SigBackR =>
          ((Sum.inr (Sum.inl ()) : JucRoutedR), keyState C (callState a.1))) <$>
          idealCall m a.1.1.replyBound
            (Sum.inr ⟨j, .deliverKeyGen ((keyOf C (callState a.1)).getD [])⟩)) := by
  have hks : ComputableInPolyTime
      (fun a : CallArg × RoutedNetR SigOutput SigBackR => keyState C (callState a.1))
      (encPair encCall sigIdealNetPort.reply) jucSigSimCodec.enc :=
    (computable_keyState C).comp computable_callState'
  have hko : ComputableInPolyTime
      (fun a : CallArg × RoutedNetR SigOutput SigBackR => keyOf C (callState a.1))
      (encPair encCall sigIdealNetPort.reply) (encOption encBits) :=
    (computable_keyOf C).comp computable_callState'
  have hq : ComputableInPolyTime
      (fun a : CallArg × RoutedNetR SigOutput SigBackR =>
        (Sum.inr ⟨j, .deliverKeyGen ((keyOf C (callState a.1)).getD [])⟩ : JucIdealQ m))
      (encPair encCall sigIdealNetPort.reply) (jucIdealNetPort m).query :=
    computable_idealBack j (computable_deliverKeyGenQ
      ((ComputableInPolyTime.optionGetD encBits).comp
        (hko.prod (ComputableInPolyTime.const []))))
  have hf : ComputableInPolyTime
      (fun p : (CallArg × RoutedNetR SigOutput SigBackR) × RoutedNetR SigOutput SigBackR =>
        ((Sum.inr (Sum.inl ()) : JucRoutedR), keyState C (callState p.1.1)))
      (encPair (encPair encCall sigIdealNetPort.reply) sigIdealNetPort.reply) (encSimOut m) :=
    (ComputableInPolyTime.const (Sum.inr (Sum.inl ()))).prod
      (hks.comp (ComputableInPolyTime.fst (encPair encCall sigIdealNetPort.reply)
        sigIdealNetPort.reply))
  have hcall : IsOraclePPTOn (encPair encCall sigIdealNetPort.reply) sigIdealNetPort.reply
      (fun a : CallArg × RoutedNetR SigOutput SigBackR => idealCall m a.1.1.replyBound
        (Sum.inr ⟨j, .deliverKeyGen ((keyOf C (callState a.1)).getD [])⟩)) :=
    isOraclePPTOn_idealCall m hq computable_callLimit'
  exact IsOraclePPTOn.map_with
    (f := fun (a : CallArg × RoutedNetR SigOutput SigBackR) (_ : RoutedNetR SigOutput SigBackR) =>
      ((Sum.inr (Sum.inl ()) : JucRoutedR), keyState C (callState a.1))) hcall hf

private theorem isOraclePPTOn_simKey (m : ℕ) [NeZero m] (C : Finset (Fin 2)) (j : Fin m) :
    IsOraclePPTOn encCall (encSimOut m) (fun x : CallArg =>
      simWord m C x.1.replyBound (callState x) (Sum.inr (Sum.inl (JucNetQ.key j)))) := by
  have hrep : ComputableInPolyTime
      (fun a : CallArg × RoutedNetR SigOutput SigBackR => reportsKeyGen a.2)
      (encPair encCall sigIdealNetPort.reply) encBool :=
    computable_reportsKeyGen_aux.comp (ComputableInPolyTime.snd encCall sigIdealNetPort.reply)
  have hko : ComputableInPolyTime
      (fun a : CallArg × RoutedNetR SigOutput SigBackR => keyOf C (callState a.1))
      (encPair encCall sigIdealNetPort.reply) (encOption encBits) :=
    (computable_keyOf C).comp computable_callState'
  have hc : ComputableInPolyTime
      (fun a : CallArg × RoutedNetR SigOutput SigBackR =>
        reportsKeyGen a.2 && (keyOf C (callState a.1)).isSome)
      (encPair encCall sigIdealNetPort.reply) encBool := by
    fun_prop
  have hq : ComputableInPolyTime
      (fun _ : CallArg => (Sum.inr ⟨j, .pollKeyGen⟩ : JucIdealQ m)) encCall
      (jucIdealNetPort m).query := ComputableInPolyTime.const _
  have hfirst : IsOraclePPTOn encCall sigIdealNetPort.reply
      (fun x : CallArg => idealCall m x.1.replyBound (Sum.inr ⟨j, .pollKeyGen⟩)) :=
    isOraclePPTOn_idealCall m hq computable_callLimit
  have hsecond := IsOraclePPTOn.cond hc (isOraclePPTOn_keyDeliver m C j)
    (computable_keyStay m C).isOraclePPTOn
  simp only [simWord]
  exact IsOraclePPTOn.bind_with hfirst hsecond

/-- Polling the functionality of session `j` for the unanswered request of party `i`. -/
private theorem isOraclePPTOn_submitPoll (m : ℕ) [NeZero m] (C : Finset (Fin 2)) (i : Fin 2)
    (j : Fin m) :
    IsOraclePPTOn encCall (encSimOut m) (fun x : CallArg =>
      (fun r : RoutedNetR SigOutput SigBackR =>
        ((Sum.inr (Sum.inl ()) : JucRoutedR), submitState C i j (callState x) r)) <$>
        idealCall m x.1.replyBound (Sum.inr ⟨j, sigBackPoll i⟩)) := by
  have hf : ComputableInPolyTime
      (fun a : CallArg × RoutedNetR SigOutput SigBackR =>
        ((Sum.inr (Sum.inl ()) : JucRoutedR), submitState C i j (callState a.1) a.2))
      (encPair encCall sigIdealNetPort.reply) (encSimOut m) :=
    (ComputableInPolyTime.const (Sum.inr (Sum.inl ()))).prod
      ((computable_submitState C i j).comp
        (computable_callState'.prod (ComputableInPolyTime.snd encCall sigIdealNetPort.reply)))
  have hq : ComputableInPolyTime
      (fun _ : CallArg => (Sum.inr ⟨j, sigBackPoll i⟩ : JucIdealQ m)) encCall
      (jucIdealNetPort m).query := ComputableInPolyTime.const _
  have hcall : IsOraclePPTOn encCall sigIdealNetPort.reply
      (fun x : CallArg => idealCall m x.1.replyBound (Sum.inr ⟨j, sigBackPoll i⟩)) :=
    isOraclePPTOn_idealCall m hq computable_callLimit
  exact IsOraclePPTOn.map_with
    (f := fun (x : CallArg) (r : RoutedNetR SigOutput SigBackR) =>
      ((Sum.inr (Sum.inl ()) : JucRoutedR), submitState C i j (callState x) r)) hcall hf

private theorem isOraclePPTOn_simSubmit (m : ℕ) [NeZero m] (C : Finset (Fin 2)) (i : Fin 2)
    (j : Fin m) :
    IsOraclePPTOn encCall (encSimOut m) (fun x : CallArg =>
      simWord m C x.1.replyBound (callState x) (Sum.inr (Sum.inl (JucNetQ.submit i j)))) := by
  have hun : ComputableInPolyTime (fun x : CallArg => ((callState x).unanswered i).isSome)
      encCall encBool :=
    (computable_unanswered_isSome i).comp computable_callState
  have h0 : ComputableInPolyTime
      (fun x : CallArg => ((Sum.inr (Sum.inl ()) : JucRoutedR), callState x)) encCall
      (encSimOut m) :=
    (ComputableInPolyTime.const (Sum.inr (Sum.inl ()))).prod computable_callState
  simp only [simWord]
  exact IsOraclePPTOn.cond hun h0.isOraclePPTOn (isOraclePPTOn_submitPoll m C i j)

private theorem isOraclePPTOn_simNet (m : ℕ) [NeZero m] (C : Finset (Fin 2)) :
    IsOraclePPTOn encCall (encSimOut m) (fun x : CallArg =>
      simWord m C x.1.replyBound (callState x)
        (Sum.inr (Sum.inr (netPart m (callReq m x))))) := by
  have hnq : ComputableInPolyTime (fun x : CallArg => netPart m (callReq m x)) encCall
      sigIdealNetPort.query :=
    (computable_netPart m).comp (computable_callReq m)
  have hres : ComputableInPolyTime
      (fun x : CallArg => sigRoutedNet C (netPart m (callReq m x)) (callState x)) encCall
      (encPair sigIdealNetPort.reply jucSigSimCodec.enc) :=
    (computable_sigRoutedNet C).comp (computable_callState.prod hnq)
  have hfw : ComputableInPolyTime
      (fun x : CallArg => jucForward (m := m) C (callState x) (netPart m (callReq m x)))
      encCall (encOption (jucBackPort m).query) :=
    (computable_jucForward m C).comp (computable_callState.prod hnq)
  have hout : ComputableInPolyTime
      (fun x : CallArg =>
        ((Sum.inr (Sum.inr (sigRoutedNet C (netPart m (callReq m x)) (callState x)).1) :
          JucRoutedR), (sigRoutedNet C (netPart m (callReq m x)) (callState x)).2))
      encCall (encSimOut m) :=
    ((ComputableInPolyTime.sumInr (jucPartyPort m).reply
      (encSum encUnit sigIdealNetPort.reply)).comp
      ((ComputableInPolyTime.sumInr encUnit sigIdealNetPort.reply).comp
        ((ComputableInPolyTime.fst sigIdealNetPort.reply jucSigSimCodec.enc).comp hres))).prod
      ((ComputableInPolyTime.snd sigIdealNetPort.reply jucSigSimCodec.enc).comp hres)
  have hd : ComputableInPolyTime
      (fun x : CallArg =>
        (jucForward (m := m) C (callState x) (netPart m (callReq m x))).getD
          ⟨0, .pollKeyGen⟩) encCall (jucBackPort m).query :=
    (ComputableInPolyTime.optionGetD (jucBackPort m).query).comp
      (hfw.prod (ComputableInPolyTime.const
        (⟨0, .pollKeyGen⟩ : SubSessionBackdoor (Fin m) SigBackQ)))
  have hq : ComputableInPolyTime
      (fun x : CallArg =>
        (Sum.inr ((jucForward (m := m) C (callState x) (netPart m (callReq m x))).getD
          ⟨0, .pollKeyGen⟩) : JucIdealQ m)) encCall (jucIdealNetPort m).query :=
    (ComputableInPolyTime.sumInr (jucPartyPort m).query (jucBackPort m).query).comp hd
  have hout' : ComputableInPolyTime
      (fun a : CallArg × RoutedNetR SigOutput SigBackR =>
        ((Sum.inr (Sum.inr (sigRoutedNet C (netPart m (callReq m a.1)) (callState a.1)).1) :
          JucRoutedR), (sigRoutedNet C (netPart m (callReq m a.1)) (callState a.1)).2))
      (encPair encCall sigIdealNetPort.reply) (encSimOut m) :=
    hout.comp (ComputableInPolyTime.fst encCall sigIdealNetPort.reply)
  simp only [simWord]
  exact IsOraclePPTOn.cond hfw.optionIsSome
    ((isOraclePPTOn_idealCall m hq computable_callLimit).map_with
      (f := fun x _ =>
        ((Sum.inr (Sum.inr (sigRoutedNet C (netPart m (callReq m x)) (callState x)).1) :
          JucRoutedR), (sigRoutedNet C (netPart m (callReq m x)) (callState x)).2)) hout')
    hout.isOraclePPTOn

private theorem isOraclePPTOn_simWord_of (m : ℕ) [NeZero m] (C : Finset (Fin 2)) :
    IsOraclePPTOn encCall (encSimOut m)
      (fun x : CallArg => simWord m C x.1.replyBound (callState x) (callReq m x)) := by
  have : Finite (JucNetQ m) := Finite.of_equiv _ (jucNetQEquiv m).symm
  have branches : ∀ tag : SimTag m, IsOraclePPTOn encCall (encSimOut m) (fun x : CallArg =>
      simWord m C x.1.replyBound (callState x) (simRequest m tag (callReq m x))) := by
    rintro (_ | t | _)
    · exact isOraclePPTOn_simParty m C
    · cases t with
      | key j => exact isOraclePPTOn_simKey m C j
      | submit i j => exact isOraclePPTOn_simSubmit m C i j
    · exact isOraclePPTOn_simNet m C
  have impl := IsOraclePPTOn.finite_cases
    (branch := fun tag (x : CallArg) =>
      simWord m C x.1.replyBound (callState x) (simRequest m tag (callReq m x)))
    ((computable_simTag m).comp (computable_callReq m)) branches
  refine impl.congr fun x σ o t => ?_
  apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
  change simWord m C x.1.replyBound (callState x)
    (simRequest m (simTag m (callReq m x)) (callReq m x)) = _
  rw [simRequest_simTag]

/-- The word-level activation of `jucSigSim m`, with the reply and the state re-encoded, is strict
oracle polynomial time in the parameter, the request word and the state word. -/
private theorem isOraclePPTOn_simWord (m : ℕ) [NeZero m] :
    IsOraclePPTOn encCall (encPair encBits encBits)
      (fun x : CallArg =>
        (fun y : JucRoutedR × SigState =>
          ((jucRealNetPort m).reply y.1, jucSigSimCodec.enc y.2)) <$>
          simWord m x.1.corrupted x.1.replyBound (callState x) (callReq m x)) := by
  have hC : ComputableInPolyTime (fun x : CallArg => x.1.corrupted) encCall
      (encFinite (Finset (Fin 2))) := by
    unfold encCall encHandlerCall; fun_prop
  have hout : ComputableInPolyTime
      (fun y : JucRoutedR × SigState => ((jucRealNetPort m).reply y.1, jucSigSimCodec.enc y.2))
      (encSimOut m) (encPair encBits encBits) :=
    (ComputableInPolyTime.fst (jucRealNetPort m).reply jucSigSimCodec.enc).encoding_comp.prod
      (ComputableInPolyTime.snd (jucRealNetPort m).reply jucSigSimCodec.enc).encoding_comp
  exact IsOraclePPTOn.finite_cases
    (branch := fun C (x : CallArg) =>
      (fun y : JucRoutedR × SigState =>
        ((jucRealNetPort m).reply y.1, jucSigSimCodec.enc y.2)) <$>
        simWord m C x.1.replyBound (callState x) (callReq m x))
    hC fun C => (isOraclePPTOn_simWord_of m C).map hout

/-- A word activation of `jucSigSim m` under `jucSigSimCodec` is its word-level activation, with
the reply and the state re-encoded. -/
private theorem wordHandle_jucSigSim (m : ℕ) [NeZero m] (p : PPTParam 2)
    (request : Unit × List Bool) (state : List Bool) :
    wordHandle (jucSigSim m) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucRealNetPort m)) (fun _ _ => jucSigSimCodec) p request state =
      (fun y : JucRoutedR × SigState =>
        ((jucRealNetPort m).reply y.1, jucSigSimCodec.enc y.2)) <$>
        simWord m p.corrupted p.replyBound (jucSigSimCodec.decode state)
          ((jucRealNetPort m).queryDecoder.decode request.2) :=
  congrArg (Functor.map fun y : JucRoutedR × SigState =>
      ((jucRealNetPort m).reply y.1, jucSigSimCodec.enc y.2))
    (lowerWith_jucSigSim_handle m p.secParam p.corrupted p.replyBound
      ((jucRealNetPort m).queryDecoder.decode request.2) (jucSigSimCodec.decode state))

/-! ### Lengths in an activation -/

private theorem length_realReply_tick (m : ℕ) [NeZero m] :
    ((jucRealNetPort m).reply (Sum.inr (Sum.inl ()))).length = 2 := rfl

/-! ### The certificate -/

private theorem exists_replyCap (m : ℕ) [NeZero m] :
    ∃ L : PPTParam 2 → ℕ, ComputableInPolyTime L (encPPTParam 2) encUnary ∧
      ∀ (p : PPTParam 2) (w : List Bool),
        (sigIdealNetPort.reply
          ((jucIdealNetPort m).replyDecoder.decode (List.take p.replyBound w))).length ≤ L p := by
  obtain ⟨bound, poly, fits⟩ :=
    WordInterface.exists_polyBounded_reply_take (n := 2) (WordInterface.net (jucIdealNetPort m))
  obtain ⟨c, k, majorizes⟩ := poly.exists_le
  refine ⟨fun p => c * ((encPPTParam 2 p).length + 1) ^ k, ?_,
    fun p w => (fits p (Sum.inr ⟨0, .pollKeyGen⟩) w).trans (majorizes p)⟩
  have clock : ComputableInPolyTime (fun l : ℕ => c * (l + 1) ^ k) encUnary encUnary := by
    fun_prop
  exact clock.comp (ComputableInPolyTime.encoding_length (encPPTParam 2))

/-- A polynomial-time bound on the replies of the multi-session functionality, re-encoded after
the cut at `p.replyBound` bits. -/
private noncomputable def replyCap (m : ℕ) [NeZero m] : PPTParam 2 → ℕ :=
  Classical.choose (exists_replyCap m)

private theorem computable_replyCap (m : ℕ) [NeZero m] :
    ComputableInPolyTime (replyCap m) (encPPTParam 2) encUnary :=
  (Classical.choose_spec (exists_replyCap m)).1

private theorem length_reply_idealCall_le (m : ℕ) [NeZero m] (p : PPTParam 2) (q : JucIdealQ m)
    {r : RoutedNetR SigOutput SigBackR}
    (hr : r ∈ OracleComp.support (idealCall m p.replyBound q)) :
    (sigIdealNetPort.reply r).length ≤ replyCap m p := by
  obtain ⟨_, hw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw
  exact (Classical.choose_spec (exists_replyCap m)).2 p w

/-- Every supported word-level activation: the reply is not longer than the state word plus the
bound on the replies read, and the state word grows by at most twelve times the request word,
eight times the bound on the replies read, and eight times the number of sessions. -/
private theorem simWord_bounds (m : ℕ) [NeZero m] (p : PPTParam 2) (q : JucRoutedQ m)
    (s : SigState) {y : JucRoutedR × SigState}
    (hy : y ∈ OracleComp.support (simWord m p.corrupted p.replyBound s q)) :
    ((jucRealNetPort m).reply y.1).length ≤ (jucSigSimCodec.enc s).length + replyCap m p + 3 ∧
      (jucSigSimCodec.enc y.2).length ≤ (jucSigSimCodec.enc s).length +
        12 * ((jucRealNetPort m).query q).length + 8 * replyCap m p + 8 * m + 12 := by
  rcases q with pq | ((j | ⟨i, j⟩) | nq)
  · simp only [simWord] at hy
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    have h := length_reply_idealCall_le m p _ hr
    have h2 := length_reply_jucParty_le m r
    refine ⟨?_, ?_⟩
    · change ((jucRealNetPort m).reply (Sum.inl (Sum.elim id (fun _ => none) r))).length ≤ _
      omega
    · change (jucSigSimCodec.enc s).length ≤ _
      omega
  · have hks := length_enc_sigRoutedCall_keyGen_le p.corrupted s
    have ht := length_realReply_tick m
    simp only [simWord] at hy
    obtain ⟨r, -, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    split_ifs at hy with hc hrep
    · obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      refine ⟨?_, ?_⟩
      · change ((jucRealNetPort m).reply (Sum.inr (Sum.inl ()))).length ≤ _
        omega
      · change (jucSigSimCodec.enc (sigRoutedCall p.corrupted 0 SigInput.keyGen s).2).length ≤ _
        omega
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      refine ⟨?_, ?_⟩
      · change ((jucRealNetPort m).reply (Sum.inr (Sum.inl ()))).length ≤ _
        omega
      · change (jucSigSimCodec.enc (sigRoutedCall p.corrupted 0 SigInput.keyGen s).2).length ≤ _
        omega
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      refine ⟨?_, ?_⟩
      · change ((jucRealNetPort m).reply (Sum.inr (Sum.inl ()))).length ≤ _
        omega
      · change (jucSigSimCodec.enc s).length ≤ _
        omega
  · have ht := length_realReply_tick m
    simp only [simWord] at hy
    split_ifs at hy with hu
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      refine ⟨?_, ?_⟩
      · change ((jucRealNetPort m).reply (Sum.inr (Sum.inl ()))).length ≤ _
        omega
      · change (jucSigSimCodec.enc s).length ≤ _
        omega
    · obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      have h := length_reply_idealCall_le m p _ hr
      have h2 : (jucSigSimCodec.enc (submitState p.corrupted i j s r)).length ≤
          (jucSigSimCodec.enc s).length + 8 * (sigIdealNetPort.reply r).length + 8 * m + 12 := by
        unfold submitState
        cases hx : jucReported r with
        | none =>
          change (jucSigSimCodec.enc s).length ≤ _
          omega
        | some x => exact length_enc_sigRoutedCall_tagInput_le p.corrupted i j s r x hx
      refine ⟨?_, ?_⟩
      · change ((jucRealNetPort m).reply (Sum.inr (Sum.inl ()))).length ≤ _
        omega
      · change (jucSigSimCodec.enc (submitState p.corrupted i j s r)).length ≤ _
        omega
  · obtain ⟨h1, h2⟩ := length_sigRoutedNet_le m p.corrupted nq s
    have hy' : y = (Sum.inr (Sum.inr (sigRoutedNet p.corrupted nq s).1),
        (sigRoutedNet p.corrupted nq s).2) := by
      simp only [simWord] at hy
      split_ifs at hy
      · obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
        rfl
      · exact OracleComp.eq_of_mem_supportWith_pure hy
    subst hy'
    refine ⟨?_, ?_⟩
    · change ((jucRealNetPort m).reply
        (Sum.inr (Sum.inr (sigRoutedNet p.corrupted nq s).1))).length ≤ _
      omega
    · change (jucSigSimCodec.enc (sigRoutedNet p.corrupted nq s).2).length ≤ _
      omega

/-- Library construction (no cited definition): the strict polynomial-time certificate of the
simulator `jucSigSim m`, importing the network port of the multi-session signature functionality
behind static-corruption routing (`jucIdealNetPort`) and exporting that of `jucSigProtocol m`
(`jucRealNetPort`). The state is the state of the shared copy of `fsig` under `jucSigSimCodec`.
An activation lengthens the state word by at most twelve times the request word plus a term that
is polynomial in the parameter: what a poll reads from the multi-session functionality, cut at
the reply bound, and a session tag. -/
noncomputable def jucSigSimCertificate (m : ℕ) [NeZero m] :
    PPTCertificate (jucSigSim m) (WordInterface.net (jucIdealNetPort m))
      (WordInterface.net (jucRealNetPort m)) where
  codec _ _ := jucSigSimCodec
  init := by
    have h : ComputableInPolyTime
        (fun p : PPTParam 2 =>
          jucSigSimCodec.enc { signerCorrupt := decide ((0 : Fin 2) ∈ p.corrupted) })
        (encPPTParam 2) encBits :=
      ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Finset (Fin 2)))
        (tag := fun p : PPTParam 2 => p.corrupted)
        (branch := fun C _ => jucSigSimCodec.enc { signerCorrupt := decide ((0 : Fin 2) ∈ C) })
        (by fun_prop) fun C => ComputableInPolyTime.const _
    change IsPPTOn (encPPTParam 2) encBits (fun p =>
      pure (jucSigSimCodec.enc { signerCorrupt := decide ((0 : Fin 2) ∈ p.corrupted) }))
    exact h.isPPTOn
  handle := (isOraclePPTOn_simWord m).congr fun x _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t)
      (wordHandle_jucSigSim m x.1 x.2.1 x.2.2).symm
  normalize := computable_jucSigSimCodec_decode.encoding_comp.comp
    (ComputableInPolyTime.snd (encPPTParam 2) encBits)
  growth p w :=
    12 * ((jucRealNetPort m).query ((jucRealNetPort m).queryDecoder.decode w)).length +
      8 * replyCap m p + 8 * m + 12
  growth_poly := by
    have hq : ComputableInPolyTime
        (fun pair : PPTParam 2 × List Bool =>
          ((jucRealNetPort m).query ((jucRealNetPort m).queryDecoder.decode pair.2)).length)
        (encPair (encPPTParam 2) encBits) encUnary :=
      (ComputableInPolyTime.length_bits).comp
        ((jucRealNetPort m).queryDecoder.computableInPolyTime.encoding_comp.comp
          (ComputableInPolyTime.snd (encPPTParam 2) encBits))
    have hcap : ComputableInPolyTime (fun pair : PPTParam 2 × List Bool => replyCap m pair.1)
        (encPair (encPPTParam 2) encBits) encUnary :=
      (computable_replyCap m).comp (ComputableInPolyTime.fst (encPPTParam 2) encBits)
    have h : ComputableInPolyTime
        (fun pair : PPTParam 2 × List Bool =>
          12 * ((jucRealNetPort m).query
            ((jucRealNetPort m).queryDecoder.decode pair.2)).length +
            8 * replyCap m pair.1 + 8 * m + 12)
        (encPair (encPPTParam 2) encBits) encUnary := by
      fun_prop
    simpa only [encUnary_apply, List.length_replicate] using h.polyBounded_length
  preserve := fun p request s result hresult => by
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    have h1 : y ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (jucIdealNetPort m)) p.replyBound
        (((jucSigSim m p.secParam p.corrupted).handle
          ((jucRealNetPort m).queryDecoder.decode request.2)).run s)) :=
      (congrArg (fun st => y ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (jucIdealNetPort m)) p.replyBound
        (((jucSigSim m p.secParam p.corrupted).handle
          ((jucRealNetPort m).queryDecoder.decode request.2)).run st)))
        (jucSigSimCodec.decode_enc s)).mp hy
    have h2 : (jucSigSimCodec.enc y.2).length ≤ (jucSigSimCodec.enc s).length +
        12 * ((jucRealNetPort m).query
          ((jucRealNetPort m).queryDecoder.decode request.2)).length +
        8 * replyCap m p + 8 * m + 12 :=
      (simWord_bounds m p ((jucRealNetPort m).queryDecoder.decode request.2) s
        ((congrArg (fun prog => y ∈ OracleComp.support prog)
          (lowerWith_jucSigSim_handle m p.secParam p.corrupted p.replyBound
            ((jucRealNetPort m).queryDecoder.decode request.2) s)).mp h1)).2
    change (jucSigSimCodec.enc y.2).length ≤ (jucSigSimCodec.enc s).length +
      (12 * ((jucRealNetPort m).query
        ((jucRealNetPort m).queryDecoder.decode request.2)).length +
        8 * replyCap m p + 8 * m + 12)
    omega

/-- Library infrastructure (no cited result): the simulator `jucSigSim m` of the joint-state
signature protocol is strict polynomial time in the word model of this library, for every number
`m ≥ 1` of sessions and with no assumption. -/
theorem isPPT_jucSigSim (m : ℕ) [NeZero m] :
    (jucSigSim m).IsPPT (jucIdealNetPort m) (jucRealNetPort m) :=
  ⟨jucSigSimCertificate m⟩

/-- Library infrastructure (no cited result): what one activation of `jucSigSim m` returns and
stores. For a polynomial-time `K` of the parameter alone, every reply is at most
`K p * (request length + 1)` bits longer than the state word, and so is the next state word. The
reply bound is not uniform in the state, because a network query to the shared copy of `fsig`
returns stored words; this is the form in which a composition with a calling machine uses it. -/
theorem jucSigSim_activation_le (m : ℕ) [NeZero m] :
    ∃ K : PPTParam 2 → ℕ, ComputableInPolyTime K (encPPTParam 2) encUnary ∧
      ∀ (p : PPTParam 2) (q : JucRoutedQ m) (s : SigState) (y : JucRoutedR × SigState),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
          p.replyBound (((jucSigSim m p.secParam p.corrupted).handle q).run s)) →
        ((jucRealNetPort m).reply y.1).length ≤
            (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc s).length +
              K p * (((jucRealNetPort m).query q).length + 1) ∧
          (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc y.2).length ≤
            (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc s).length +
              K p * (((jucRealNetPort m).query q).length + 1) := by
  refine ⟨fun p => 8 * replyCap m p + 8 * m + 12, ?_, fun p q s y hy => ?_⟩
  · have h := computable_replyCap m
    fun_prop
  · obtain ⟨h1, h2⟩ := simWord_bounds m p q s ((congrArg (fun prog => y ∈ OracleComp.support prog)
      (lowerWith_jucSigSim_handle m p.secParam p.corrupted p.replyBound q s)).mp hy)
    have hmul : 12 * ((jucRealNetPort m).query q).length ≤
        (8 * replyCap m p + 8 * m + 12) * ((jucRealNetPort m).query q).length :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp := Nat.mul_add_one (8 * replyCap m p + 8 * m + 12)
      ((jucRealNetPort m).query q).length
    change ((jucRealNetPort m).reply y.1).length ≤ (jucSigSimCodec.enc s).length +
        (8 * replyCap m p + 8 * m + 12) * (((jucRealNetPort m).query q).length + 1) ∧
      (jucSigSimCodec.enc y.2).length ≤ (jucSigSimCodec.enc s).length +
        (8 * replyCap m p + 8 * m + 12) * (((jucRealNetPort m).query q).length + 1)
    exact ⟨by omega, by omega⟩

end Cslib.Crypto.Protocols.UC
