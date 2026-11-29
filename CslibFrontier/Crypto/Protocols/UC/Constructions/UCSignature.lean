/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Signature
public import CslibFrontier.Crypto.Protocols.UC.HybridFunctionality
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind

/-!
# Realizing the signature functionality from an unforgeable signature scheme

This module defines the signature protocol `sigProtocol S` of a signature scheme
`S : Cslib.Crypto.WordSignatureScheme` and compares it with the ideal signature functionality
`fsig` of `CslibFrontier/Crypto/Protocols/UC/Functionality/Signature.lean`, following Canetti
(*Universally Composable Signature, Certification, and Authentication*, 2004, Cryptology ePrint
Archive, Report 2003/239, Section 3): the protocol realizes the functionality exactly as far as
the scheme is existentially unforgeable under chosen-message attacks.

The protocol is the scheduling machine `sigHybrid`, which keeps the request and result slots of
`fsig`, over the private resource `sigResource S`, which holds a key pair of `S`. As in `fsig`,
every operation is requested by a party, carried out when the adversary schedules it
(`SigNetQ`), and then polled by the party. The simulator `sigSim S` samples its own key pair,
registers the public key, signs the requested messages itself, and proposes the verdict of the
scheme for every verification request.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigResSpec`, `Cslib.Crypto.Protocols.UC.sigResource`: the interface
  of the private resource and the resource of a scheme.
* `Cslib.Crypto.Protocols.UC.sigHybrid`, `Cslib.Crypto.Protocols.UC.sigProtocol`: the scheduling
  machine and the signature protocol.
* `Cslib.Crypto.Protocols.UC.sigSim`: the simulator for the dummy adversary.
* `Cslib.Crypto.Protocols.UC.sigForgeMachine`, `Cslib.Crypto.Protocols.UC.ucForger`: the forger
  extracted from an environment.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_sigProtocol_of_mem`: with a corrupted signer, the protocol
  with any adversary and the functionality with the black-box simulator give every environment
  the same output distribution.
* `Cslib.Crypto.Protocols.UC.advantage_sigProtocol_le_eufCma`: with an honest signer, the
  distinguishing advantage of every environment and adversary is at most the success probability
  of `ucForger` in the chosen-message forgery experiment of `S`.

Both results hold for arbitrary adversaries and environments. Polynomial-time certificates for
the simulator and the forger, and with them the statement that the protocol emulates `fsig`
whenever `S` is unforgeable, are not part of this module.

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239), Section 3: the equivalence between realizing the
  signature functionality and unforgeability under chosen-message attacks.
* [S. Goldwasser, S. Micali, R. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: existential unforgeability.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### The protocol -/

/-- Network queries of the signature protocol: the adversary schedules key registration, the
requested signature, or the requested verification. -/
inductive SigNetQ : Type
  | tickKeyGen
  | tickSign
  | tickVerify
  deriving DecidableEq, Repr

/-- Calls of the signature protocol to its private resource: read the registered key, register
the key, sign `msg`, or verify `sig` on `msg` under `pk`. -/
inductive SigResQ : Type
  | getKey
  | register
  | sign (msg : List Bool)
  | verify (pk msg sig : List Bool)
  deriving DecidableEq, Repr

/-- Replies of the private resource: the registered key, if any; whether this call registered the
key; the signature, if the resource signs; and the verdict. -/
abbrev sigResSpec : SigResQ → Type
  | .getKey => Option (List Bool)
  | .register => Bool
  | .sign _ => Option (List Bool)
  | .verify .. => Bool

/-- The scheduling machine of the signature protocol. Party inputs update the slots of `fsig`
(`SigSlots.onInput`) with the key read from the resource. When the adversary schedules an
exchange with an unanswered request, the machine calls the resource and stores the result. -/
def sigHybrid : HybridFunctionality 2 SigInput SigOutput SigNetQ Unit sigResSpec where
  State := SigSlots
  init _ _ := pure {}
  onInput i x := fun p => do
    let vk : Option (List Bool) ← ProbOracleComp.query (spec := sigResSpec) .getKey
    return p.onInput vk i x
  onBackdoor
    | .tickKeyGen => fun p =>
      if p.keyGenPending then do
        let ok : Bool ← ProbOracleComp.query (spec := sigResSpec) .register
        return ((), if ok then { p with keyGenPending := false } else p)
      else pure ((), p)
    | .tickSign => fun p =>
      match p.pendingSign with
      | some msg => do
        let r : Option (List Bool) ← ProbOracleComp.query (spec := sigResSpec) (.sign msg)
        return ((), match r with
          | some sig => { p with pendingSign := none, sigOut := some sig }
          | none => p)
      | none => pure ((), p)
    | .tickVerify => fun p =>
      match p.pendingVerify with
      | some (pk, msg, sig) => do
        let ok : Bool ← ProbOracleComp.query (spec := sigResSpec) (.verify pk msg sig)
        return ((), { p with pendingVerify := none, verifyOut := some ok })
      | none => pure ((), p)

/-- The private resource of the signature protocol at security parameter `κ`. It samples a key
pair of `S` when it starts; its state is the key pair and whether the key is registered. It
releases the verification key and signs only once the key is registered, and it verifies with
`S`. -/
def sigResource (S : WordSignatureScheme) (κ : ℕ) : Machine OracleSpec.empty sigResSpec where
  State := (List Bool × List Bool) × Bool
  init := do
    let keys ← S.keyGen κ
    return (keys, false)
  handle
    | .getKey => fun ((pk, sk), reg) => pure (if reg then some pk else none, ((pk, sk), reg))
    | .register => fun (keys, reg) => pure (!reg, (keys, true))
    | .sign msg => fun ((pk, sk), reg) =>
      if reg then do
        let sig ← ProbOracleComp.sample (S.sign sk msg)
        return (some sig, ((pk, sk), reg))
      else pure (none, ((pk, sk), reg))
    | .verify pk msg sig => fun st => pure (S.verify pk msg sig, st)

/-- The signature protocol of the scheme `S`: the scheduling machine `sigHybrid` over the private
resource `sigResource S`. -/
def sigProtocol (S : WordSignatureScheme) : Protocol 2 SigInput SigOutput SigNetQ Unit :=
  sigHybrid.close fun κ _ => sigResource S κ

/-! ### The simulator -/

/-- The simulator for the dummy adversary. It samples a key pair of `S` when it starts. An input
to a corrupted party is forwarded to `fsig`. When the environment schedules an exchange, the
simulator delivers its public key, signs the requested message with its secret key and delivers
the signature, or proposes the verdict of `S` on the verification request. -/
def sigSim (S : WordSignatureScheme) :
    ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit) := fun κ _ =>
  { State := List Bool × List Bool
    init := S.keyGen κ
    handle
      | .inl p => fun keys => do
        let r ← queryNet (.inl p)
        return (match r with
          | .inl out => .inl out
          | .inr _ => .inl none, keys)
      | .inr .tickKeyGen => fun (pk, sk) => do
        let _ ← queryNet (.inr (.deliverKeyGen pk))
        return (.inr (), (pk, sk))
      | .inr .tickSign => fun (pk, sk) => do
        let r ← queryNet (.inr .pollSign)
        match r with
        | .inr (.signPending (some msg)) =>
          let sig ← ProbOracleComp.sample (S.sign sk msg)
          let _ ← queryNet (.inr (.deliverSign sig))
          return (.inr (), (pk, sk))
        | _ => return (.inr (), (pk, sk))
      | .inr .tickVerify => fun keys => do
        let r ← queryNet (.inr .pollVerify)
        match r with
        | .inr (.verifyPending (some (pk, msg, sig))) =>
          let _ ← queryNet (.inr (.deliverVerify (S.verify pk msg sig)))
          return (.inr (), keys)
        | _ => return (.inr (), keys) }

/-! ### The forger -/

/-- A default reply of the resource interface: no key, not registered, no signature, reject. -/
def sigResDefault : (q : SigResQ) → sigResSpec q
  | .getKey => none
  | .register => false
  | .sign _ => none
  | .verify .. => false

/-- The bookkeeping of the forger. -/
structure ForgeState : Type where
  /-- Whether the verification key is registered. -/
  reg : Bool := false
  /-- The messages sent to the signing oracle, newest first. -/
  signed : List (List Bool) := []
  /-- The first accepted verification `(msg, sig)` under the challenge key of a message that was
  not sent to the signing oracle. -/
  latch : Option (List Bool × List Bool) := none

/-- The forger's machine. It answers the calls of the signature protocol as `sigResource` does,
with the challenge key `pk` and with the signing oracle in place of the secret key, until a
verification call accepts under `pk` a message that was not sent to the signing oracle. It
records that message and signature and from then on answers with `sigResDefault`. -/
def sigForgeMachine (S : WordSignatureScheme) (pk : List Bool) :
    Machine (fun _ : Unit × List Bool => List Bool) sigResSpec where
  State := ForgeState
  init := pure {}
  handle q := fun f =>
    if f.latch.isSome then pure (sigResDefault q, f) else
    match q with
    | .getKey => pure (if f.reg then some pk else none, f)
    | .register => pure (!f.reg, { f with reg := true })
    | .sign msg =>
      if f.reg then do
        let sig ← ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), msg)
        return (some sig, { f with signed := msg :: f.signed })
      else pure (none, f)
    | .verify pk' msg sig =>
      pure (S.verify pk' msg sig,
        if pk' == pk && S.verify pk' msg sig && !f.signed.contains msg then
          { f with latch := some (msg, sig) } else f)

/-- The forger extracted from a corruption set `C`, an environment `Z` for the dummy adversary
and a sampler `draw` of auxiliary inputs. Given the challenge key, it samples the auxiliary input,
runs the environment and the scheduling machine of the protocol against `sigForgeMachine`, and
outputs the recorded message and signature. -/
def ucForger (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (draw : Computational.Sampler) : Forger := fun κ pk => do
  let z ← ProbOracleComp.sample (draw κ)
  let out ← (sigForgeMachine S pk).runFrom
    ((routeCorrupt C (sigHybrid.toMachine κ C)).link (Z κ z)) ({} : ForgeState)
  return out.2.latch.getD ([], [])


/-! ### The joint run of the two resources -/

section Proofs

open OracleComp (sumHandler)

/-- The output distribution of a program run against a closed machine: sample the initial state,
then run the program against the activations of the machine, read as distributions. -/
private theorem eval_run_eq_runWith {ιE : Type} {E : ιE → Type} {α : Type}
    (N : Machine OracleSpec.empty E) (program : ProbOracleComp E α) :
    (N.run program).eval = N.init.eval.bind fun s =>
      (ProbOracleComp.runWith (fun q s => Machine.closeEval ((N.handle q).run s)) program s).map
        Prod.fst := by
  rw [SSP.eval_run]
  refine congrArg N.init.eval.bind (funext fun s => ?_)
  rw [ProbOracleComp.runWith_eq_run_interpret]
  refine congrArg (fun h => ((OracleComp.interpret (m := StateT N.State PMF) h program).run s).map
    Prod.fst) (funext fun q => funext fun state => ?_)
  rcases q with n | q
  · simp only [Machine.handler, sumHandler, StateT.lift, Machine.closeProgram_bind,
      Machine.closeProgram_sample, Machine.closeProgram_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_unifFin]
    rfl
  · rfl

/-- The joint state of the comparison: the bookkeeping of the forger, which contains the
registration flag of `sigResource`, and a state of `fsig`, of which the slots are not used. -/
private structure Joint extends ForgeState where
  /-- The state of `fsig`. -/
  led : SigState

/-- The initial joint state, for the corruption status `c` of the signer. -/
private def jointInit (c : Bool) : Joint := { led := { signerCorrupt := c } }

/-- One call to the private resource in both worlds at once, for the key pair `(pk, sk)`: the
reply of `sigResource S`, the reply that the rules of `fsig` dictate when `sigSim S` answers, and
the next joint state. -/
private def sigJoint (S : WordSignatureScheme) (pk sk : List Bool) :
    (q : SigResQ) → Joint → ProbComp ((sigResSpec q × sigResSpec q) × Joint)
  | .getKey, ω => pure ((if ω.reg then some pk else none, ω.led.vk), ω)
  | .register, ω =>
    pure ((!ω.reg, ω.led.acceptsKey pk),
      { ω with
        reg := true
        led := if ω.led.acceptsKey pk then { ω.led with vk := some pk } else ω.led })
  | .sign msg, ω => do
    let sig ← S.sign sk msg
    return ((if ω.reg then some sig else none,
        if ω.led.acceptsSig msg sig then some sig else none),
      { ω with
        signed := if ω.reg then msg :: ω.signed else ω.signed
        led := if ω.led.acceptsSig msg sig then
          { ω.led with signedPairs := (sig, msg) :: ω.led.signedPairs } else ω.led })
  | .verify pk' msg sig, ω =>
    pure ((S.verify pk' msg sig, (ω.led.verdict pk' msg sig (S.verify pk' msg sig)).1),
      { ω with
        led := { ω.led with
          verifyTable := (ω.led.verdict pk' msg sig (S.verify pk' msg sig)).2 }
        latch := if ω.latch.isNone && pk' == pk && S.verify pk' msg sig &&
          !ω.signed.contains msg then some (msg, sig) else ω.latch })

/-- The bookkeeping resource: it answers every call as the rules of `fsig` dictate when the
simulator answers. Its state is a key pair and the joint state. -/
private def sigLedger (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty sigResSpec where
  State := (List Bool × List Bool) × Joint
  init := do
    let keys ← S.keyGen κ
    return (keys, jointInit (decide ((0 : Fin 2) ∈ C)))
  handle q := fun ((pk, sk), ω) =>
    ProbOracleComp.sample ((fun ((_, a), ω') => (a, ((pk, sk), ω'))) <$> sigJoint S pk sk q ω)

/-- The joint run with the replies of `sigResource`. -/
private noncomputable def realStep (S : WordSignatureScheme) (pk sk : List Bool) (q : SigResQ)
    (ω : Joint) : PMF (sigResSpec q × Joint) :=
  (sigJoint S pk sk q ω).eval.map fun ((a, _), ω') => (a, ω')

/-- The joint run with the replies of the bookkeeping resource. -/
private noncomputable def idealStep (S : WordSignatureScheme) (pk sk : List Bool) (q : SigResQ)
    (ω : Joint) : PMF (sigResSpec q × Joint) :=
  (sigJoint S pk sk q ω).eval.map fun ((_, a), ω') => (a, ω')

/-- A run against the bookkeeping resource is the joint run with its replies. -/
private theorem eval_run_sigLedger (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    {α : Type} (P : ProbOracleComp sigResSpec α) :
    ((sigLedger S κ C).run P).eval = (S.keyGen κ).eval.bind fun keys =>
      (ProbOracleComp.runWith (idealStep S keys.1 keys.2) P
        (jointInit (decide ((0 : Fin 2) ∈ C)))).map Prod.fst := by
  rw [eval_run_eq_runWith]
  simp only [sigLedger, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun ⟨pk, sk⟩ => ?_)
  have step : ∀ q ω, (idealStep S pk sk q ω).map (fun (a, ω') => (a, ((pk, sk), ω'))) =
      Machine.closeEval (((sigLedger S κ C).handle q).run ((pk, sk), ω)) := fun q ω =>
    (PMF.map_comp _ _ _).trans
      ((Machine.closeEval_sample _).trans (ProbComp.eval_map _ _)).symm
  exact (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state (idealStep S pk sk)
    (fun q s => Machine.closeEval (((sigLedger S κ C).handle q).run s))
    (fun ω : Joint => ((pk, sk), ω)) step P _).symm).trans (PMF.map_comp _ _ _)

/-- A run against `sigResource` is the joint run with its replies. -/
private theorem eval_run_sigResource (S : WordSignatureScheme) (κ : ℕ) (c : Bool)
    {α : Type} (P : ProbOracleComp sigResSpec α) :
    ((sigResource S κ).run P).eval = (S.keyGen κ).eval.bind fun keys =>
      (ProbOracleComp.runWith (realStep S keys.1 keys.2) P (jointInit c)).map Prod.fst := by
  rw [eval_run_eq_runWith]
  simp only [sigResource, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun ⟨pk, sk⟩ => ?_)
  have step : ∀ q ω, (realStep S pk sk q ω).map (fun (a, ω') => (a, ((pk, sk), ω'.reg))) =
      Machine.closeEval (((sigResource S κ).handle q).run ((pk, sk), ω.reg)) := fun q ω => by
    rcases q with _ | _ | msg | ⟨pk', msg, sig⟩
    · simp only [realStep, sigJoint, ProbComp.eval_pure, PMF.pure_map]
      rfl
    · simp only [realStep, sigJoint, ProbComp.eval_pure, PMF.pure_map]
      rfl
    · rcases hreg : ω.reg with _ | _ <;>
        simp only [realStep, sigJoint, sigResource, hreg, StateT.run, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Machine.closeEval_bind,
          Machine.closeEval_sample, Machine.closeEval_pure, PMF.bind_const, ↓reduceIte,
          Bool.false_eq_true]
    · simp only [realStep, sigJoint, ProbComp.eval_pure, PMF.pure_map]
      rfl
  exact (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state (realStep S pk sk)
    (fun q s => Machine.closeEval (((sigResource S κ).handle q).run s))
    (fun ω : Joint => ((pk, sk), ω.reg)) step P (jointInit c)).symm).trans (PMF.map_comp _ _ _)

end Proofs

/-! ### The functionality with the simulator -/

section Simulator

private theorem stateT_pure_apply {σ α : Type} {m : Type → Type} [Monad m] (a : α) (s : σ) :
    (pure a : StateT σ m α) s = pure (a, s) := rfl

private theorem stateT_map_apply {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → β) (x : StateT σ m α) (s : σ) : (f <$> x) s = (fun p => (f p.1, p.2)) <$> x s :=
  StateT.run_map f x s

private theorem stateT_lift_apply {σ α : Type} {m : Type → Type} [Monad m] (y : m α) (s : σ) :
    (StateT.lift y : StateT σ m α) s = y >>= fun a => pure (a, s) := rfl

/-- Unfold one activation of the machines compared in `eval_exec_fsig_sigSim`. -/
local macro "sig_step" : tactic => `(tactic|
  simp only [Machine.comp, routeCorrupt, corruptRouter, liftAdversary, liftNet, Machine.liftRight,
    execMachine,
    HybridFunctionality.toMachine, IdealFunctionality.toProtocol, sigHybrid, sigSim, sigLedger,
    fsig, StateT.run, stateT_pure_apply, stateT_map_apply, stateT_lift_apply,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, Machine.runFrom_sample,
    Machine.runFrom_map, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    Machine.liftRightProgram_pure, Machine.liftRightProgram_sample, Machine.closeProgram_bind,
    Machine.closeProgram_pure, Machine.closeProgram_sample, Machine.closeProgram_map,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, ProbOracleComp.sample_pure,
    map_pure, map_bind, pure_bind, bind_assoc, PMF.map_bind, PMF.pure_map, PMF.pure_bind,
    PMF.bind_bind, PMF.bind_map, Function.comp_def, sigJoint, fsigOnBackdoor, fsigOnInput,
    SigState.acceptsKey, SigState.acceptsSig, Bool.false_eq_true, Bool.true_and, Bool.false_and,
    ↓reduceIte, *])

/-- The functionality with the simulator is the scheduling machine over the bookkeeping
resource: both give every environment the same output distribution. -/
private theorem eval_exec_fsig_sigSim (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) (κ : ℕ) (z : List Bool) :
    (exec fsig.toProtocol (sigSim S) C Z κ z).eval =
      ((sigLedger S κ C).run ((routeCorrupt C (sigHybrid.toMachine κ C)).link (Z κ z))).eval := by
  rw [← Machine.run_comp]
  symm
  refine SSP.eval_run_eq_of_represent
    ((routeCorrupt C (sigHybrid.toMachine κ C)).comp (sigLedger S κ C))
    (execMachine fsig.toProtocol (sigSim S) κ C)
    (fun st => (st.2.1, { st.2.2.led with toSigSlots := st.1 })) ?_ ?_ (Z κ z)
  · simp only [Machine.comp, routeCorrupt, HybridFunctionality.toMachine, sigHybrid, sigLedger,
      execMachine, corruptRouter, IdealFunctionality.toProtocol, fsig, sigSim,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind]
    rfl
  · rintro (⟨i, x⟩ | ⟨i, x⟩ | t) ⟨⟨kp, ps, so, pv, vo⟩, ⟨pk, sk⟩, ω⟩
    · by_cases hi : i ∈ C <;> sig_step <;> rfl
    · by_cases hi : i ∈ C <;> sig_step <;> rfl
    · rcases t with _ | _ | _
      · cases kp
        · sig_step
          rfl
        · sig_step
          split_ifs with h <;> simp only [h, ↓reduceIte] <;> rfl
      · cases ps
        · sig_step
          rfl
        · sig_step
          refine congrArg (PMF.bind _) (funext fun sig => ?_)
          split_ifs with h <;> simp only [h, ↓reduceIte] <;> rfl
      · rcases pv with _ | ⟨pk', msg, sig⟩ <;> sig_step <;> rfl

end Simulator

/-! ### Agreement of the two resources -/

section Invariant

private theorem mem_of_lookupVerify {tbl : List (Bool × List Bool × List Bool × List Bool)}
    {pk msg sig : List Bool} {ok : Bool} (h : lookupVerify tbl pk msg sig = some ok) :
    (ok, pk, msg, sig) ∈ tbl := by
  induction tbl with
  | nil => cases h
  | cons e tbl ih =>
    obtain ⟨ok₀, pk₀, msg₀, sig₀⟩ := e
    by_cases he : pk₀ = pk ∧ msg₀ = msg ∧ sig₀ = sig
    · obtain ⟨rfl, rfl, rfl⟩ := he
      simp only [lookupVerify, and_self, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ List.mem_cons_self
    · simp only [lookupVerify, he, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem exists_mem_of_hasAcceptedPk {tbl : List (Bool × List Bool × List Bool × List Bool)}
    {pk : List Bool} (h : hasAcceptedPk tbl pk = true) : ∃ msg sig, (true, pk, msg, sig) ∈ tbl := by
  obtain ⟨⟨ok, pk₀, msg, sig⟩, hmem, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨msg, sig, hmem⟩

private theorem mem_of_hasSignedPair {pairs : List (List Bool × List Bool)} {msg sig : List Bool}
    (h : hasSignedPair pairs msg sig = true) : (sig, msg) ∈ pairs := by
  obtain ⟨⟨sig₀, msg₀⟩, hmem, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact hmem

/-- The four verification rules, one case each. -/
private theorem verdict_cases (s : SigState) (pk msg sig : List Bool) (ok : Bool) :
    (s.vk = some pk ∧ hasSignedPair s.signedPairs msg sig = true ∧
        s.verdict pk msg sig ok = (true, s.verifyTable)) ∨
      (s.vk = some pk ∧ s.signerCorrupt = false ∧ hasSignedMsg s.signedPairs msg = false ∧
        s.verdict pk msg sig ok = (false, (false, pk, msg, sig) :: s.verifyTable)) ∨
      (∃ r, lookupVerify s.verifyTable pk msg sig = some r ∧
        s.verdict pk msg sig ok = (r, s.verifyTable)) ∨
      s.verdict pk msg sig ok = (ok, (ok, pk, msg, sig) :: s.verifyTable) := by
  unfold SigState.verdict
  split_ifs with h1 h2
  · exact Or.inl ⟨h1.1, h1.2, rfl⟩
  · exact Or.inr (Or.inl ⟨h2.1, h2.2.1, h2.2.2, rfl⟩)
  · rcases hl : lookupVerify s.verifyTable pk msg sig with _ | r
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl ⟨r, rfl, rfl⟩))

/-- Consistency of a joint state with the scheme, for the public key `pk`: the registered key is
`pk` exactly when the resource released it; delivered signatures verify; every message sent to
the signing oracle has a delivered signature; nothing is signed before registration; recorded
verdicts are the verdicts of the scheme; and, as long as no forgery is recorded, every accepted
verification under `pk` is of a signed message. -/
private structure Good (S : WordSignatureScheme) (pk : List Bool) (ω : Joint) : Prop where
  vk : ω.led.vk = if ω.reg then some pk else none
  pairs : ∀ sig msg, (sig, msg) ∈ ω.led.signedPairs → S.verify pk msg sig = true
  logged : ∀ msg ∈ ω.signed, hasSignedMsg ω.led.signedPairs msg = true
  fresh : ω.reg = false → ω.signed = []
  table : ∀ ok pk' msg sig, (ok, pk', msg, sig) ∈ ω.led.verifyTable → ok = S.verify pk' msg sig
  latched : ω.latch = none →
    ∀ msg sig, (true, pk, msg, sig) ∈ ω.led.verifyTable → msg ∈ ω.signed

/-- The invariant of the joint run, for the corruption status `c` of the signer: the state is
consistent, or the signer is honest and a forgery is recorded. -/
private def JInv (S : WordSignatureScheme) (pk : List Bool) (c : Bool) (ω : Joint) : Prop :=
  ω.led.signerCorrupt = c ∧ (Good S pk ω ∨ (c = false ∧ ω.latch.isSome))

private theorem jInv_jointInit (S : WordSignatureScheme) (pk : List Bool) (c : Bool) :
    JInv S pk c (jointInit c) :=
  ⟨rfl, Or.inl ⟨rfl, fun _ _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun _ => rfl, fun _ _ _ _ h => (List.not_mem_nil h).elim,
    fun _ _ _ h => (List.not_mem_nil h).elim⟩⟩

/-- No call changes the corruption status of the signer or removes a recorded forgery. -/
private theorem sigJoint_mono (S : WordSignatureScheme) (pk sk : List Bool) (q : SigResQ)
    (ω : Joint) : ∀ x ∈ (sigJoint S pk sk q ω).eval.support,
      x.2.led.signerCorrupt = ω.led.signerCorrupt ∧ (ω.latch.isSome → x.2.latch.isSome) := by
  rcases q with _ | _ | msg | ⟨pk', msg, sig⟩ <;>
    simp only [sigJoint, ProbComp.eval_pure, ProbComp.eval_bind, PMF.mem_support_pure_iff,
      PMF.mem_support_bind_iff]
  · rintro x rfl
    exact ⟨rfl, id⟩
  · rintro x rfl
    exact ⟨by dsimp only; split_ifs <;> rfl, id⟩
  · rintro x ⟨σ, -, rfl⟩
    exact ⟨by dsimp only; split_ifs <;> rfl, id⟩
  · rintro x rfl
    refine ⟨rfl, fun h => ?_⟩
    dsimp only
    split_ifs
    · rfl
    · exact h

private theorem hasSignedMsg_cons_of {pairs : List (List Bool × List Bool)} {msg₀ msg : List Bool}
    (sig : List Bool) (h : msg = msg₀ ∨ hasSignedMsg pairs msg = true) :
    hasSignedMsg ((sig, msg₀) :: pairs) msg = true := by
  change (msg₀ == msg || hasSignedMsg pairs msg) = true
  rcases h with rfl | h
  · rw [beq_self_eq_true, Bool.true_or]
  · rw [h, Bool.or_true]

/-- Every call preserves the invariant, and its two replies agree unless the signer is honest and
a forgery is recorded. -/
private theorem sigJoint_inv (S : WordSignatureScheme) {κ : ℕ} {pk sk : List Bool}
    (hk : (pk, sk) ∈ (S.keyGen κ).eval.support) (c : Bool) (q : SigResQ) (ω : Joint)
    (hω : JInv S pk c ω) : ∀ x ∈ (sigJoint S pk sk q ω).eval.support,
      JInv S pk c x.2 ∧ (x.1.1 = x.1.2 ∨ (c = false ∧ x.2.latch.isSome)) := by
  intro x hx
  have htf : ¬(true = false) := by decide
  obtain ⟨hmc, hml⟩ := sigJoint_mono S pk sk q ω x hx
  obtain ⟨hc, hω⟩ := hω
  by_cases hbad : c = false ∧ ω.latch.isSome
  · exact ⟨⟨hmc.trans hc, Or.inr ⟨hbad.1, hml hbad.2⟩⟩, Or.inr ⟨hbad.1, hml hbad.2⟩⟩
  have hgood : Good S pk ω := hω.resolve_right hbad
  have hnl : c = false → ω.latch = none := fun h =>
    Option.not_isSome_iff_eq_none.mp fun hl => hbad ⟨h, hl⟩
  rcases q with _ | _ | msg | ⟨pk', msg, sig⟩
  · simp only [sigJoint, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
    subst hx
    exact ⟨⟨hc, Or.inl hgood⟩, Or.inl hgood.vk.symm⟩
  · simp only [sigJoint, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
    subst hx
    rcases Bool.eq_false_or_eq_true ω.reg with hreg | hreg
    · have hvk : ω.led.vk = some pk := hgood.vk.trans (by simp only [hreg, ↓reduceIte])
      have ha : ω.led.acceptsKey pk = false := by
        simp only [SigState.acceptsKey, hvk, Option.isNone_some, Bool.false_and]
      refine ⟨⟨hmc.trans hc, Or.inl ?_⟩, Or.inl (by simp only [ha, hreg, Bool.not_true])⟩
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hvk, hgood.pairs, hgood.logged, fun h => absurd h htf,
        hgood.table, hgood.latched⟩
    · have hvk : ω.led.vk = none :=
        hgood.vk.trans (by simp only [hreg, Bool.false_eq_true, ↓reduceIte])
      have hfresh : (ω.led.signerCorrupt || !hasAcceptedPk ω.led.verifyTable pk) = true := by
        rcases Bool.eq_false_or_eq_true c with hct | hcf
        · simp only [hc, hct, Bool.true_or]
        · rcases Bool.eq_false_or_eq_true (hasAcceptedPk ω.led.verifyTable pk) with hacc | hacc
          · obtain ⟨m, s, hmem⟩ := exists_mem_of_hasAcceptedPk hacc
            have hs := hgood.latched (hnl hcf) m s hmem
            rw [hgood.fresh hreg] at hs
            exact (List.not_mem_nil hs).elim
          · simp only [hacc, Bool.not_false, Bool.or_true]
      have ha : ω.led.acceptsKey pk = true := by
        simp only [SigState.acceptsKey, hvk, Option.isNone_none, hfresh, Bool.and_self]
      refine ⟨⟨hmc.trans hc, Or.inl ?_⟩, Or.inl (by simp only [ha, hreg, Bool.not_false])⟩
      simp only [ha, ↓reduceIte]
      exact ⟨rfl, hgood.pairs, hgood.logged, fun h => absurd h htf,
        hgood.table, hgood.latched⟩
  · simp only [sigJoint, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hx
    obtain ⟨σ, hσ, rfl⟩ := hx
    have hver : S.verify pk msg σ = true := S.verify_sign κ pk sk hk msg σ hσ
    rcases Bool.eq_false_or_eq_true ω.reg with hreg | hreg
    · have hvk : ω.led.vk = some pk := hgood.vk.trans (by simp only [hreg, ↓reduceIte])
      have hne : lookupVerify ω.led.verifyTable pk msg σ ≠ some false := fun hl => by
        have ht := hgood.table _ _ _ _ (mem_of_lookupVerify hl)
        rw [hver] at ht
        exact absurd ht (by decide)
      have hacc : ω.led.acceptsSig msg σ = true := by
        simp only [SigState.acceptsSig, hvk]
        exact bne_iff_ne.mpr hne
      refine ⟨⟨hmc.trans hc, Or.inl ?_⟩, Or.inl (by simp only [hacc, hreg])⟩
      simp only [hacc, hreg, ↓reduceIte]
      exact ⟨hvk, fun s m h => (List.mem_cons.mp h).elim
          (fun he => by rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2]; exact hver) (hgood.pairs s m),
        fun m h => hasSignedMsg_cons_of σ ((List.mem_cons.mp h).imp_right (hgood.logged m)),
        fun h => absurd h htf, hgood.table,
        fun hl m s h => List.mem_cons_of_mem _ (hgood.latched hl m s h)⟩
    · have hvk : ω.led.vk = none :=
        hgood.vk.trans (by simp only [hreg, Bool.false_eq_true, ↓reduceIte])
      have hacc : ω.led.acceptsSig msg σ = false := by simp only [SigState.acceptsSig, hvk]
      refine ⟨⟨hmc.trans hc, Or.inl ?_⟩, Or.inl (by simp only [hacc, hreg])⟩
      simp only [hacc, hreg, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hvk, hgood.pairs, hgood.logged, fun _ => hgood.fresh hreg, hgood.table,
        hgood.latched⟩
  · simp only [sigJoint, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
    subst hx
    generalize hL : (if ω.latch.isNone && pk' == pk && S.verify pk' msg sig &&
      !ω.signed.contains msg then some (msg, sig) else ω.latch) = L
    have hL0 : L = none → ω.latch = none ∧
        (pk' = pk → S.verify pk' msg sig = true → msg ∈ ω.signed) := by
      intro hLn
      rw [← hL] at hLn
      by_cases hcond : (ω.latch.isNone && pk' == pk && S.verify pk' msg sig &&
        !ω.signed.contains msg) = true
      · simp only [hcond, ↓reduceIte, reduceCtorEq] at hLn
      · simp only [hcond] at hLn
        refine ⟨hLn, fun hpk hv => ?_⟩
        rcases Bool.eq_false_or_eq_true (ω.signed.contains msg) with h | h
        · exact List.contains_iff_mem.mp h
        · exact absurd (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
            ⟨Bool.and_eq_true_iff.mpr ⟨Option.isNone_iff_eq_none.mpr hLn, beq_iff_eq.mpr hpk⟩,
              hv⟩, by simp only [h, Bool.not_false]⟩) hcond
    have hvk : ∀ pk₀, ω.led.vk = some pk₀ → pk₀ = pk := fun pk₀ h => by
      have h' := hgood.vk.symm.trans h
      by_cases hreg : ω.reg = true
      · simp only [hreg, ↓reduceIte, Option.some.injEq] at h'
        exact h'.symm
      · simp only [hreg, ↓reduceIte, reduceCtorEq] at h'
    have key : ∀ (a : Bool) (T : List (Bool × List Bool × List Bool × List Bool)),
        (S.verify pk' msg sig = a ∧ (∀ ok pk₁ m s, (ok, pk₁, m, s) ∈ T → ok = S.verify pk₁ m s) ∧
          (L = none → ∀ m s, (true, pk, m, s) ∈ T → m ∈ ω.signed)) ∨ (c = false ∧ L.isSome) →
        JInv S pk c { ω with led := { ω.led with verifyTable := T }, latch := L } ∧
          (S.verify pk' msg sig = a ∨ (c = false ∧ L.isSome)) := by
      rintro a T (⟨ha, hT, hl⟩ | hb)
      · exact ⟨⟨hc, Or.inl ⟨hgood.vk, hgood.pairs, hgood.logged, hgood.fresh, hT, hl⟩⟩, Or.inl ha⟩
      · exact ⟨⟨hc, Or.inr hb⟩, Or.inr hb⟩
    have tcons : ∀ a : Bool, a = S.verify pk' msg sig → ∀ ok pk₁ m s,
        (ok, pk₁, m, s) ∈ (a, pk', msg, sig) :: ω.led.verifyTable → ok = S.verify pk₁ m s := by
      intro a ha ok pk₁ m s h
      rcases List.mem_cons.mp h with he | h'
      · simp only [Prod.mk.injEq] at he
        rw [he.1, he.2.1, he.2.2.1, he.2.2.2]
        exact ha
      · exact hgood.table ok pk₁ m s h'
    have lcons : ∀ a : Bool, L = none → (a = true → pk' = pk → msg ∈ ω.signed) → ∀ m s,
        (true, pk, m, s) ∈ (a, pk', msg, sig) :: ω.led.verifyTable → m ∈ ω.signed := by
      intro a hLn ha m s h
      rcases List.mem_cons.mp h with he | h'
      · simp only [Prod.mk.injEq] at he
        rw [he.2.2.1]
        exact ha he.1.symm he.2.1.symm
      · exact hgood.latched (hL0 hLn).1 m s h'
    rcases verdict_cases ω.led pk' msg sig (S.verify pk' msg sig) with
      ⟨h1, h2, e⟩ | ⟨h1, h2, h3, e⟩ | ⟨r, h1, e⟩ | e <;> rw [e]
    · have hv : S.verify pk' msg sig = true := by
        rw [hvk pk' h1]
        exact hgood.pairs sig msg (mem_of_hasSignedPair h2)
      exact key true _ (Or.inl ⟨hv, hgood.table, fun hLn => hgood.latched (hL0 hLn).1⟩)
    · have hpk := hvk pk' h1
      rcases Bool.eq_false_or_eq_true (S.verify pk' msg sig) with hv | hv
      · refine key false _ (Or.inr ⟨hc.symm.trans h2, Option.isSome_iff_ne_none.mpr fun hLn => ?_⟩)
        have hs := hgood.logged msg ((hL0 hLn).2 hpk hv)
        rw [h3] at hs
        exact absurd hs (by decide)
      · exact key false _ (Or.inl ⟨hv, tcons false hv.symm,
          fun hLn => lcons false hLn fun h _ => absurd h (by decide)⟩)
    · exact key r _ (Or.inl ⟨(hgood.table _ _ _ _ (mem_of_lookupVerify h1)).symm, hgood.table,
        fun hLn => hgood.latched (hL0 hLn).1⟩)
    · exact key (S.verify pk' msg sig) _ (Or.inl ⟨rfl, tcons _ rfl,
        fun hLn => lcons _ hLn fun hv hpk => (hL0 hLn).2 hpk hv⟩)

end Invariant

/-! ### Corrupted signer -/

section Corrupted

/-- With a corrupted signer, `sigResource` and the bookkeeping resource give every program the
same output distribution. -/
private theorem eval_run_sigResource_eq_sigLedger (S : WordSignatureScheme) (κ : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) {α : Type} (P : ProbOracleComp sigResSpec α) :
    ((sigResource S κ).run P).eval = ((sigLedger S κ C).run P).eval := by
  rw [eval_run_sigResource S κ true, eval_run_sigLedger, decide_eq_true h0]
  refine Probability.PMF.bind_congr_on_support _ _ _ ?_
  rintro ⟨pk, sk⟩ hk
  have preserve : ∀ q ω, JInv S pk true ω → ∀ a ω',
      (a, ω') ∈ (realStep S pk sk q ω).support → JInv S pk true ω' := by
    intro q ω hω a ω' hmem
    obtain ⟨⟨⟨aR, aI⟩, ω''⟩, hx, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    rw [← (Prod.mk.inj he).2]
    exact (sigJoint_inv S hk true q ω hω _ hx).1
  have step : ∀ q ω, JInv S pk true ω →
      (realStep S pk sk q ω).map (fun (a, ω') => (a, id ω')) = idealStep S pk sk q (id ω) := by
    intro q ω hω
    rw [realStep, idealStep, PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_congr_on_support _ _ _ ?_
    rintro ⟨⟨aR, aI⟩, ω'⟩ hx
    rcases (sigJoint_inv S hk true q ω hω _ hx).2 with h | ⟨⟨⟩, -⟩
    exact congrArg (fun a => PMF.pure (a, ω')) h
  exact ((congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state_of_invariant
    (realStep S pk sk) (idealStep S pk sk) id (JInv S pk true) preserve step P (jointInit true)
    (jInv_jointInit S pk true)).symm).trans (PMF.map_comp _ _ _)).symm

/-- **Corrupted signer.** With a corrupted signer, the signature protocol with any adversary and
`fsig` with the black-box simulator give every environment the same output distribution, for
every signature scheme. -/
theorem eval_exec_sigProtocol_of_mem (S : WordSignatureScheme) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit AdvQ AdvR) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (Z : Environment 2 SigInput SigOutput AdvQ AdvR) (κ : ℕ)
    (z : List Bool) :
    (exec (sigProtocol S) A C Z κ z).eval =
      (exec fsig.toProtocol (compSim (sigSim S) A) C Z κ z).eval := by
  rw [exec_compSim, eval_exec_fsig_sigSim, sigProtocol, HybridFunctionality.exec_close]
  exact eval_run_sigResource_eq_sigLedger S κ h0 _

end Corrupted
end Cslib.Crypto.Protocols.UC
