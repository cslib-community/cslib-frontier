/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Replay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Tactic.PolyTime

/-!
# UC Public-Key Encryption: Core Single-Step Handler and PPT Certificate

Internal proof plumbing under `Cslib.Crypto.Protocols.UC.UCPKEInternal` defining the executable
single-step handler `coreExecStep` shared by both phases of the saved-coin 1CCA hybrid reduction in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Adversary`, together with its trigger
detector `coreTriggerNoSplit`, challenge injector `coreInject`, and uniform strict oracle-PPT
certificate `isOraclePPTOn_coreExecStep`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1 and Definition 12.2, pp. 467–468).
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCPKEInternal

open Cslib.Probability Turing.MultiTapeTM

/-! ### Named encodings -/

/-- Binary encoding of the two-channel execution wire tag `Unit ⊕ Unit`. -/
abbrev encPKEChan : pkeExecWire.Channel ↪ List Bool := encSum encUnit encUnit

/-- Framed pair encoding of a channel-tagged word request `(channel, word)`. -/
abbrev encPKEReq : pkeExecWire.Channel × List Bool ↪ List Bool := encProd encPKEChan encBits

/-- Framed tuple encoding of the trigger input `(pk, req, state)`. -/
abbrev encCoreTrigIn :
    List Bool × (pkeExecWire.Channel × List Bool) × CorePKEState ↪ List Bool :=
  encProd encBits (encProd encPKEReq encCorePKEState)

/-- Call record passed to the executable single-step handler `coreExecStep`. -/
structure CoreStepCall : Type where
  /-- Security parameter encoded in unary. -/
  κ : ℕ
  /-- Challenge public key word. -/
  pk : List Bool
  /-- Whether honest-key encryptions substitute `E.dummy κ m`. -/
  useDummy : Bool
  /-- Lowered execution channel and request word. -/
  req : pkeExecWire.Channel × List Bool
  /-- Current secret-key-free core hybrid state. -/
  state : CorePKEState

/-- Nested pair encoding of `CoreStepCall`: unary `κ` (`encUnary`), bitstring `pk`, 1-bit
`useDummy`, lowered channel-request `req`, and `encCorePKEState` state. -/
enc_structure encCoreStepCall : CoreStepCall where
  κ : encUnary,
  pk : encBits,
  useDummy : encBool,
  req : encPKEReq,
  state : encCorePKEState

/-! ### Trigger predicates, challenge injection, and shared executable handler -/

/-- Encoded network acknowledgement reply `Sum.inr ()`. -/
@[expose] def pkeAckWord : List Bool := pkeRealNetPort.reply (.inr ())

/-- Encoded empty party reply `none`. -/
@[expose] def pkeEmptyPartyWord : List Bool := pkePartyPort.reply none

/-- Encoded empty routed-party reply `Sum.inl none`. -/
@[expose] def pkeEmptyNetPartyWord : List Bool := pkeRealNetPort.reply (.inl none)

/-- Test whether `req` is the network delivery request coded by `b` (`false` for `deliver0`,
`true` for `deliver1`). -/
@[expose] def isDeliverReq (b : Bool) (req : pkeExecWire.Channel × List Bool) : Bool :=
  match req.1 with
  | .inl () => false
  | .inr () => match pkeRealNetPort.queryDecoder.decode req.2 with
    | .inr nq => pkeNetQEquiv nq == b
    | .inl _ => false

/-- Trigger predicate ignoring `encCount`: fires on `deliver1` when an honest-key encryption of `m`
is pending. -/
def coreTriggerNoSplit (pk : List Bool) (req : pkeExecWire.Channel × List Bool)
    (s : CorePKEState) : Option (List Bool) :=
  if isDeliverReq true req then
    match s.pending1 with
    | some (pk', m) => if s.keyInstalled && (pk == pk') then some m else none
    | none => none
  else none

/-- Split-gated trigger predicate firing on the `split`-th honest-key encryption delivery. -/
@[expose] def coreTrigger (pk : List Bool) (split : ℕ) (req : pkeExecWire.Channel × List Bool)
    (s : CorePKEState) : Option (List Bool) :=
  if s.encCount == split then coreTriggerNoSplit pk req s else none

/-- Inject the challenge ciphertext `ct` for message `m` into `CorePKEState` on `deliver1`. -/
@[expose] def coreInject (_req : pkeExecWire.Channel × List Bool) (s : CorePKEState)
    (m ct : List Bool) : List Bool × CorePKEState :=
  (pkeRealNetPort.reply (.inr ()), { s with
    pending1 := none, ready1 := some (.ciphertext ct)
    table := insertTableIfAbsent s.table ct m, encCount := s.encCount + 1 })

/-- Executable word-level transition for non-delivery (party and routed-party) requests. -/
@[expose] def corePartyWordStep (E : WordPKEScheme) (C : Finset (Fin 2)) (κ : ℕ)
    (req : pkeExecWire.Channel × List Bool) (s : CorePKEState) : List Bool × CorePKEState :=
  match req.1 with
  | .inl () =>
    let q := pkePartyPort.queryDecoder.decode req.2
    if q.1 ∈ C then (pkeEmptyPartyWord, s)
    else let res := corePartyStep (E.validMsg κ) q.1 q.2 s; (pkePartyPort.reply res.1, res.2)
  | .inr () => match pkeRealNetPort.queryDecoder.decode req.2 with
    | .inl q =>
      if q.1 ∈ C then
        let res := corePartyStep (E.validMsg κ) q.1 q.2 s
        (pkeRealNetPort.reply (.inl res.1), res.2)
      else (pkeEmptyNetPartyWord, s)
    | .inr _ => (pkeAckWord, s)

/-- Executable word-level `deliver0` handler delegating unrecorded decryption misses to the 1CCA
decryption oracle, truncated to `decBound κ c` bits. -/
@[expose] noncomputable def coreDeliver0 (decBound : ℕ → List Bool → ℕ) (κ : ℕ) (pk : List Bool)
    (s : CorePKEState) : WordOracleComp Unit (List Bool × CorePKEState) :=
  match s.pending0 with
  | none => pure (pkeAckWord, s)
  | some .keyGen => pure (pkeAckWord,
      { s with keyInstalled := true, pending0 := none, ready0 := some (.publicKey pk) })
  | some (.decrypt c) =>
    if (s.table.lookup c).isSome then
      pure (pkeAckWord, { s with pending0 := none, ready0 := some (.decryptTable c) })
    else if s.keyInstalled then
      (fun w => (pkeAckWord, { s with
        pending0 := none
        ready0 := some (.plaintext ((Decoder.option Decoder.bits).decode w)) })) <$>
        (List.take (decBound κ c) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), c))
    else pure (pkeAckWord, { s with pending0 := none, ready0 := some (.plaintext none) })

/-- Executable word-level `deliver1` handler encrypting `E.dummy κ m` when `useDummy = true` on
honest-key deliveries. -/
@[expose] noncomputable def coreDeliver1 (E : WordPKEScheme) (κ : ℕ) (pk : List Bool)
    (useDummy : Bool) (s : CorePKEState) : WordOracleComp Unit (List Bool × CorePKEState) :=
  match s.pending1 with
  | none => pure (pkeAckWord, s)
  | some (pk', m) =>
    if s.keyInstalled && (pk == pk') then
      (fun c => (pkeAckWord, { s with
        pending1 := none, ready1 := some (.ciphertext c)
        table := insertTableIfAbsent s.table c m, encCount := s.encCount + 1 })) <$>
        ProbOracleComp.sample (E.encrypt κ pk' (if useDummy then E.dummy κ m else m))
    else
      (fun c => (pkeAckWord, { s with pending1 := none, ready1 := some (.ciphertext c) })) <$>
        ProbOracleComp.sample (E.encrypt κ pk' m)

/-- Executable single-step handler dispatching `deliver0`, `deliver1`, and party requests. -/
@[expose] noncomputable def coreExecStep (E : WordPKEScheme) (C : Finset (Fin 2))
    (decBound : ℕ → List Bool → ℕ) (κ : ℕ) (pk : List Bool) (useDummy : Bool)
    (req : pkeExecWire.Channel × List Bool) (s : CorePKEState) :
    WordOracleComp Unit (List Bool × CorePKEState) :=
  if isDeliverReq false req then coreDeliver0 decBound κ pk s
  else if isDeliverReq true req then coreDeliver1 E κ pk useDummy s
  else pure (corePartyWordStep E C κ req s)

/-- When `coreTriggerNoSplit` fires with `some m`, `(pk, m)` is pending and the key is installed. -/
theorem pending1_of_coreTriggerNoSplit_eq_some {pk : List Bool}
    {req : pkeExecWire.Channel × List Bool} {s : CorePKEState} {m : List Bool}
    (h : coreTriggerNoSplit pk req s = some m) :
    s.pending1 = some (pk, m) ∧ s.keyInstalled = true := by
  unfold coreTriggerNoSplit at h; split_ifs at h
  rcases hp : s.pending1 with _ | ⟨pk', m'⟩
  · simp [hp] at h
  · rw [hp] at h; dsimp only at h; split_ifs at h with hhon
    cases h; obtain ⟨hki, hpk⟩ := Bool.and_eq_true_iff.mp hhon
    exact ⟨by rw [eq_of_beq hpk], hki⟩

/-- Channel-expanded characterization of `coreTriggerNoSplit`. -/
theorem coreTriggerNoSplit_eq_of_channel (pk : List Bool) (ch : pkeExecWire.Channel)
    (w : List Bool) (s : CorePKEState) :
    coreTriggerNoSplit pk (ch, w) s =
      match (ch : Unit ⊕ Unit) with
      | .inl () => none
      | .inr () => match pkeRealNetPort.queryDecoder.decode w with
        | .inr .deliver1 => match s.pending1 with
          | some (pk', m) => if s.keyInstalled && (pk == pk') then some m else none
          | none => none
        | _ => none := by
  rcases ch with ⟨⟩ | ⟨⟩
  · unfold coreTriggerNoSplit isDeliverReq; rfl
  · unfold coreTriggerNoSplit isDeliverReq
    cases pkeRealNetPort.queryDecoder.decode w with
    | inl _ => rfl
    | inr nq => cases nq <;> rfl

/-! ### Polynomial-time certificates -/

private abbrev encPKEInSum :
    Unit ⊕ (List Bool × List Bool) ⊕ List Bool ⊕ Unit ↪ List Bool :=
  encSum encUnit (encSum (encProd encBits encBits) (encSum encBits encUnit))
private abbrev encPKEOutSum : List Bool ⊕ List Bool ⊕ Option (List Bool) ↪ List Bool :=
  encSum encBits (encSum encBits (encSilentOption encBits))

private def pkeInToSum : PKEInput → Unit ⊕ (List Bool × List Bool) ⊕ List Bool ⊕ Unit
  | .keyGen => .inl () | .encrypt pk m => .inr (.inl (pk, m))
  | .decrypt c => .inr (.inr (.inl c)) | .poll => .inr (.inr (.inr ()))

private def pkeOutOfSum : List Bool ⊕ List Bool ⊕ Option (List Bool) → PKEOutput
  | .inl pk => .publicKey pk | .inr (.inl c) => .ciphertext c | .inr (.inr m?) => .plaintext m?

@[local fun_prop]
private theorem computable_pkeInToSum :
    ComputableInPolyTime pkeInToSum pkeInputPort.query encPKEInSum :=
  .of_eq fun x => by cases x <;> rfl

@[local fun_prop]
private theorem computable_pkeOutOfSum :
    ComputableInPolyTime pkeOutOfSum encPKEOutSum pkeInputPort.reply :=
  .of_eq fun x => by rcases x with _ | _ | _ <;> rfl

@[local fun_prop]
private theorem computable_pkePending0To :
    ComputableInPolyTime pkePending0Equiv encPKEPending0 (encSum encUnit encBits) :=
  .of_eq fun _ => rfl

@[local fun_prop]
private theorem computable_pkePending0Of :
    ComputableInPolyTime pkePending0Equiv.symm (encSum encUnit encBits) encPKEPending0 :=
  .of_eq fun _ => by simp [encPKEPending0]

@[local fun_prop]
private theorem computable_pkeReady0To :
    ComputableInPolyTime pkeReady0Equiv encPKEReady0 encPKEOutSum :=
  .of_eq fun _ => rfl

@[local fun_prop]
private theorem computable_pkeReady0Of :
    ComputableInPolyTime pkeReady0Equiv.symm encPKEOutSum encPKEReady0 :=
  .of_eq fun _ => by simp [encPKEReady0]

/-- `PKEOutput.ciphertext` is computable in polynomial time under `pkeInputPort.reply`. -/
@[local fun_prop]
theorem computable_pkeCiphertext :
    ComputableInPolyTime PKEOutput.ciphertext encBits pkeInputPort.reply := by
  change ComputableInPolyTime (fun c => pkeOutOfSum (.inr (.inl c))) encBits pkeInputPort.reply
  polytime

/-- First-write-wins table insertion preserves polynomial-time computability. -/
@[local fun_prop]
theorem computable_insertTable {γ : Type} {enc : γ ↪ List Bool}
    {tbl : γ → List (List Bool × List Bool)} {k v : γ → List Bool}
    (ht : ComputableInPolyTime tbl enc encPKETable)
    (hk : ComputableInPolyTime k enc encBits) (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a => insertTableIfAbsent (tbl a) (k a) (v a)) enc encPKETable :=
  have hlu : ComputableInPolyTime (fun a => (tbl a).lookup (k a)) enc (encSilentOption encBits) :=
    (ComputableInPolyTime.listLookup encBits encBits).comp (hk.prod ht)
  by unfold insertTableIfAbsent; polytime

private theorem computable_pkeInputCases {γ β : Type} {enc : γ ↪ List Bool}
    {encOut : β ↪ List Bool} {inp : γ → PKEInput}
    (hinp : ComputableInPolyTime inp enc pkeInputPort.query)
    {fKG : γ → β} {fEnc : γ → List Bool × List Bool → β}
    {fDec : γ → List Bool → β} {fPoll : γ → β}
    (hKG : ComputableInPolyTime fKG enc encOut)
    (hEnc : ComputableInPolyTime (fun p : γ × List Bool × List Bool => fEnc p.1 p.2)
      (encProd enc (encProd encBits encBits)) encOut)
    (hDec : ComputableInPolyTime (fun p : γ × List Bool => fDec p.1 p.2)
      (encProd enc encBits) encOut)
    (hPoll : ComputableInPolyTime fPoll enc encOut) :
    ComputableInPolyTime (fun a => match inp a with
      | .keyGen => fKG a | .encrypt pk m => fEnc a (pk, m)
      | .decrypt c => fDec a c | .poll => fPoll a) enc encOut := by
  let eB := encSum (encProd encBits encBits) (encSum encBits encUnit)
  let eC := encSum encBits encUnit
  have hsubC := ComputableInPolyTime.sumElimWithInput
    (left := fun (p : (γ × _) × (List Bool ⊕ Unit)) c => fDec p.1.1 c)
    (right := fun (p : (γ × _) × (List Bool ⊕ Unit)) (_ : Unit) => fPoll p.1.1)
    (.snd (encProd enc eB) eC) (by polytime) (by polytime)
  have hsubB := ComputableInPolyTime.sumElimWithInput
    (left := fun (p : γ × ((List Bool × List Bool) ⊕ (List Bool ⊕ Unit))) pm => fEnc p.1 pm)
    (right := fun p c => Sum.elim (fDec p.1) (fun _ => fPoll p.1) c)
    (.snd enc eB) (by polytime) hsubC
  have hsub := ComputableInPolyTime.sumElimWithInput
    (left := fun (a : γ) (_ : Unit) => fKG a)
    (right := fun a b => Sum.elim (fEnc a) (Sum.elim (fDec a) (fun _ => fPoll a)) b)
    (by polytime : ComputableInPolyTime (fun a => pkeInToSum (inp a)) enc encPKEInSum)
    (by polytime) hsubB
  exact hsub.of_enc_eq fun a => by cases inp a <;> simp [pkeInToSum]

/-- Exhaustive two-branch case split for `pkeExecWire.Channel`. -/
theorem pkeChan_eq (ch : pkeExecWire.Channel) : ch = Sum.inl () ∨ ch = Sum.inr () := by
  rcases ch with ⟨⟩ | ⟨⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

@[local fun_prop]
private theorem computable_isDeliverReq (b : Bool) :
    ComputableInPolyTime (isDeliverReq b) encPKEReq encBool := by
  have hnet : ComputableInPolyTime (pkeNetQEquiv : PKENetQ → Bool) pkeNetPort.query encBool :=
    .of_eq fun _ => rfl
  have htest : ComputableInPolyTime (fun q : RoutedNetQ 2 PKEInput PKENetQ =>
      Sum.elim (fun _ => false) (fun nq => pkeNetQEquiv nq == b) q)
      pkeRealNetPort.query encBool :=
    ComputableInPolyTime.sumElim (.const false) (by polytime)
  have hdec := pkeRealNetPort.queryDecoder.computableInPolyTime
  refine (ComputableInPolyTime.finite_cases (tagEncoding := encPKEChan)
    (tag := fun req : pkeExecWire.Channel × List Bool => req.1)
    (branch := fun ch (req : pkeExecWire.Channel × List Bool) => isDeliverReq b (ch, req.2))
    (by polytime) fun ch => ?_).of_enc_eq fun ⟨_, _⟩ => rfl
  rcases ch with ⟨⟩ | ⟨⟩
  · exact .const false
  · exact (by polytime : ComputableInPolyTime
      (fun req : pkeExecWire.Channel × List Bool =>
        Sum.elim (fun _ => false) (fun nq => pkeNetQEquiv nq == b)
          (pkeRealNetPort.queryDecoder.decode req.2)) encPKEReq encBool).of_enc_eq fun ⟨_, w⟩ => by
      dsimp only [isDeliverReq]; cases pkeRealNetPort.queryDecoder.decode w <;> rfl

/-- `coreTriggerNoSplit` is computable in polynomial time under `encCoreTrigIn`. -/
theorem computable_coreTriggerNoSplit :
    ComputableInPolyTime (fun p => coreTriggerNoSplit p.1 p.2.1 p.2.2)
      encCoreTrigIn (encSilentOption encBits) := by
  have hbranch : ComputableInPolyTime
      (fun p : List Bool × (pkeExecWire.Channel × List Bool) × CorePKEState =>
        p.2.2.pending1.elim none fun pm =>
          if p.2.2.keyInstalled && (p.1 == pm.1) then some pm.2 else none)
      encCoreTrigIn (encSilentOption encBits) :=
    ComputableInPolyTime.optionElimWithInput
      (by polytime : ComputableInPolyTime
        (fun p : List Bool × (pkeExecWire.Channel × List Bool) × CorePKEState => p.2.2.pending1)
        encCoreTrigIn (encSilentOption (encProd encBits encBits)))
      (.const none) (by polytime)
  exact (ComputableInPolyTime.ite' (by polytime : ComputableInPolyTime
      (fun p : List Bool × (pkeExecWire.Channel × List Bool) × CorePKEState =>
        isDeliverReq true p.2.1) encCoreTrigIn encBool)
    hbranch (.const none)).of_enc_eq fun ⟨pk, req, s⟩ => by
      unfold coreTriggerNoSplit
      cases isDeliverReq true req with
      | false => simp
      | true => rcases s.pending1 with _ | pm <;> simp

private def corePoll0 (s : CorePKEState) : Option PKEOutput :=
  s.ready0.elim none fun r => Sum.elim (fun pk => some (pkeOutOfSum (.inl pk)))
    (Sum.elim (fun c => some (pkeOutOfSum (.inr (.inr (s.table.lookup c)))))
      (fun m? => some (pkeOutOfSum (.inr (.inr m?))))) (pkeReady0Equiv r)

private theorem computable_corePoll0 :
    ComputableInPolyTime corePoll0 encCorePKEState pkePartyPort.reply := by
  have hlu := ComputableInPolyTime.listLookup encBits encBits
  have hR := ComputableInPolyTime.sumElimWithInput
    (left := fun (x : (CorePKEState × PKEReady0) × (List Bool ⊕ Option (List Bool))) c =>
      some (pkeOutOfSum (.inr (.inr (x.1.1.table.lookup c)))))
    (right := fun _ m? => some (pkeOutOfSum (.inr (.inr m?))))
    (.snd (encProd encCorePKEState encPKEReady0) (encSum encBits (encSilentOption encBits)))
    (by polytime) (by polytime)
  have hbody := ComputableInPolyTime.sumElimWithInput
    (left := fun (_ : CorePKEState × PKEReady0) pk => some (pkeOutOfSum (.inl pk)))
    (right := fun sr u => Sum.elim
      (fun c => some (pkeOutOfSum (.inr (.inr (sr.1.table.lookup c)))))
      (fun m? => some (pkeOutOfSum (.inr (.inr m?)))) u)
    (by polytime : ComputableInPolyTime
      (fun sr : CorePKEState × PKEReady0 => pkeReady0Equiv sr.2) _ encPKEOutSum)
    (by polytime) hR
  exact ComputableInPolyTime.optionElimWithInput (by polytime) (.const none) hbody

private theorem computable_corePartyStep {E : WordPKEScheme} (hLeak : E.LeakagePPT) :
    ComputableInPolyTime
      (fun p : (ℕ × Fin 2 × PKEInput) × CorePKEState =>
        corePartyStep (E.validMsg p.1.1) p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encUnary pkePartyPort.query) encCorePKEState)
      (encProd pkePartyPort.reply encCorePKEState) := by
  let encA := encProd (encProd encUnary pkePartyPort.query) encCorePKEState
  let eOut := encProd pkePartyPort.reply encCorePKEState
  have hPoll0 := computable_corePoll0
  have hParty0 : ComputableInPolyTime (fun p : (ℕ × Fin 2 × PKEInput) × CorePKEState =>
      corePartyStep (E.validMsg p.1.1) 0 p.1.2.2 p.2) encA eOut := by
    refine (computable_pkeInputCases (enc := encA) (encOut := eOut) (inp := fun p => p.1.2.2)
      (fKG := fun p => (none, { p.2 with
        pending0 := if !p.2.keyInstalled && !p.2.pending0.isSome
          then some PKEPending0.keyGen else p.2.pending0 }))
      (fEnc := fun p _ => (none, p.2))
      (fDec := fun p c => (none, { p.2 with
        pending0 := if p.2.keyInstalled && !p.2.pending0.isSome
          then some (pkePending0Equiv.symm (.inr c)) else p.2.pending0 }))
      (fPoll := fun p => (corePoll0 p.2, p.2))
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)).of_enc_eq
      fun ⟨⟨_, _, x⟩, s⟩ => by
        cases x with
        | keyGen | decrypt _ => rcases s with ⟨ki, p0, _, _, _, _, _⟩; cases ki <;> cases p0 <;> rfl
        | encrypt _ _ => simp only [corePartyStep, ↓reduceIte]
        | poll => rcases hr : s.ready0 with _ | (_ | _ | _) <;>
            simp [corePartyStep, corePoll0, hr, pkeReady0Equiv, pkeOutOfSum]
  have hParty1 : ComputableInPolyTime (fun p : (ℕ × Fin 2 × PKEInput) × CorePKEState =>
      corePartyStep (E.validMsg p.1.1) 1 p.1.2.2 p.2) encA eOut := by
    have hval := hLeak.validMsg
    refine (computable_pkeInputCases (enc := encA) (encOut := eOut) (inp := fun p => p.1.2.2)
      (fKG := fun p => (none, p.2))
      (fEnc := fun p pm => (none, { p.2 with
        pending1 := if !p.2.pending1.isSome && E.validMsg p.1.1 pm.2
          then some pm else p.2.pending1 }))
      (fDec := fun p _ => (none, p.2))
      (fPoll := fun p => (p.2.ready1, p.2))
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)).of_enc_eq
      fun ⟨⟨κ, _, x⟩, s⟩ => by
        cases x with
        | encrypt _ m =>
          rcases s with ⟨_, _, _, p1, _, _, _⟩
          cases p1 <;> cases hvm : E.validMsg κ m <;> simp [corePartyStep, hvm]
        | keyGen | decrypt _ | poll => simp only [corePartyStep, one_ne_zero, ↓reduceIte]
  exact ComputableInPolyTime.finite_cases (tagEncoding := encFinEnum (Fin 2))
    (branch := fun j (p : (ℕ × Fin 2 × PKEInput) × CorePKEState) =>
      corePartyStep (E.validMsg p.1.1) j p.1.2.2 p.2) (by polytime) fun j => by
    fin_cases j
    · exact hParty0
    · exact hParty1

private theorem computable_corePartyWordStep {E : WordPKEScheme} (hLeak : E.LeakagePPT)
    (C : Finset (Fin 2)) :
    ComputableInPolyTime
      (fun p : ℕ × (pkeExecWire.Channel × List Bool) × CorePKEState =>
        corePartyWordStep E C p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encPKEReq encCorePKEState))
      (encProd encBits encCorePKEState) := by
  let P := ℕ × (pkeExecWire.Channel × List Bool) × CorePKEState
  let encA := encProd encUnary (encProd encPKEReq encCorePKEState)
  have hstep := computable_corePartyStep hLeak
  have : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2)) encBool :=
    .of_finite _
  have := pkePartyPort.queryDecoder.computableInPolyTime
  have := pkeRealNetPort.queryDecoder.computableInPolyTime
  have : ComputableInPolyTime pkePartyPort.reply pkePartyPort.reply encBits := .of_eq fun _ => rfl
  have : ComputableInPolyTime pkeRealNetPort.reply pkeRealNetPort.reply encBits :=
    .of_eq fun _ => rfl
  refine (ComputableInPolyTime.finite_cases (tagEncoding := encPKEChan) (tag := fun p : P =>
    p.2.1.1) (branch := fun ch (p : P) => corePartyWordStep E C p.1 (ch, p.2.1.2) p.2.2)
    (by polytime) fun ch => ?_).of_enc_eq fun ⟨_, ⟨_, _⟩, _⟩ => rfl
  rcases pkeChan_eq ch with rfl | rfl
  · refine (show ComputableInPolyTime (fun p : P =>
      let q := pkePartyPort.queryDecoder.decode p.2.1.2
      if decide (q.1 ∈ C) then (pkeEmptyPartyWord, p.2.2)
      else let r := corePartyStep (E.validMsg p.1) q.1 q.2 p.2.2; (pkePartyPort.reply r.1, r.2))
      encA (encProd encBits encCorePKEState) from .ite' (by polytime) (by polytime)
        (by polytime)).of_enc_eq fun _ => by simp only [corePartyWordStep, decide_eq_true_eq]
  · have : ComputableInPolyTime (fun a : P × (Fin 2 × PKEInput) => corePartyStep (E.validMsg a.1.1)
        a.2.1 a.2.2 a.1.2.2) (encProd encA pkePartyPort.query) _ := hstep.comp (by polytime :
      ComputableInPolyTime (fun a : P × (Fin 2 × PKEInput) => ((a.1.1, a.2), a.1.2.2)) _ _)
    refine (show ComputableInPolyTime (fun p : P => Sum.elim (fun q : Fin 2 × PKEInput =>
      if decide (q.1 ∈ C) then let r := corePartyStep (E.validMsg p.1) q.1 q.2 p.2.2
        (pkeRealNetPort.reply (.inl r.1), r.2) else (pkeEmptyNetPartyWord, p.2.2))
      (fun _ : PKENetQ => (pkeAckWord, p.2.2)) (pkeRealNetPort.queryDecoder.decode p.2.1.2)) encA
      (encProd encBits encCorePKEState) from .sumElimWithInput (by polytime)
        (.ite' (by polytime) (by polytime) (by polytime)) (by polytime)).of_enc_eq
      fun ⟨_, ⟨_, w⟩, _⟩ => by
        dsimp only [corePartyWordStep]; cases pkeRealNetPort.queryDecoder.decode w <;>
          simp only [Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq]

private theorem isOraclePPTOn_coreDeliver0 {decBound : ℕ → List Bool → ℕ}
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary) :
    IsOraclePPTOn encCoreStepCall (encProd encBits encCorePKEState)
      (fun c => coreDeliver0 decBound c.κ c.pk c.state) := by
  let eOut := encProd encBits encCorePKEState
  have := ComputableInPolyTime.listLookup encBits encBits
  have := (Decoder.option Decoder.bits).computableInPolyTime
  have hAck : ComputableInPolyTime (fun c : CoreStepCall => (pkeAckWord, c.state))
      encCoreStepCall eOut := by polytime
  let isKG (c : CoreStepCall) := c.state.pending0.elim false fun b =>
    Sum.elim (fun _ => true) (fun _ => false) (pkePending0Equiv b)
  let getC (c : CoreStepCall) := c.state.pending0.elim [] fun b =>
    Sum.elim (fun _ => []) id (pkePending0Equiv b)
  have hP0 : ComputableInPolyTime (fun c : CoreStepCall => c.state.pending0) encCoreStepCall
      (encSilentOption encPKEPending0) := by polytime
  have hIsKG : ComputableInPolyTime isKG encCoreStepCall encBool :=
    .optionElimWithInput hP0 (.const false) ((ComputableInPolyTime.sumElim (.const true)
      (.const false) : ComputableInPolyTime _ (encSum encUnit encBits) encBool).comp (by polytime))
  have hGetC : ComputableInPolyTime getC encCoreStepCall encBits :=
    .optionElimWithInput hP0 (.const []) ((ComputableInPolyTime.sumElim (.const []) .id' :
      ComputableInPolyTime _ (encSum encUnit encBits) encBits).comp (by polytime))
  have hDecQ : IsOraclePPTOn encCoreStepCall eOut (fun c =>
      (List.take (decBound c.κ (getC c)) <$> ProbOracleComp.query
        (spec := fun _ : Unit × List Bool => List Bool) ((), getC c)).map fun w => (pkeAckWord,
          { c.state with pending0 := none, ready0 := some (pkeReady0Equiv.symm
            (.inr (.inr ((Decoder.option Decoder.bits).decode w)))) })) :=
    (IsOraclePPTOn.query_take () hGetC (by polytime)).map_with (output := eOut) (by polytime)
  have hK : ComputableInPolyTime (fun c : CoreStepCall => (pkeAckWord, { c.state with
      keyInstalled := true, pending0 := none, ready0 := some (pkeReady0Equiv.symm (.inl c.pk)) }))
      encCoreStepCall eOut := by polytime
  have hHit : ComputableInPolyTime (fun c : CoreStepCall => (pkeAckWord, { c.state with
      pending0 := none, ready0 := some (pkeReady0Equiv.symm (.inr (.inl (getC c)))) }))
      encCoreStepCall eOut := by polytime
  exact (IsOraclePPTOn.cond hIsKG hK.isOraclePPTOn (IsOraclePPTOn.cond (by polytime :
      ComputableInPolyTime (fun c : CoreStepCall => c.state.pending0.isSome && !isKG c) _ encBool)
    (IsOraclePPTOn.cond (by polytime : ComputableInPolyTime
        (fun c : CoreStepCall => (c.state.table.lookup (getC c)).isSome) _ encBool)
      hHit.isOraclePPTOn (IsOraclePPTOn.cond (by polytime : ComputableInPolyTime
        (fun c : CoreStepCall => c.state.keyInstalled) _ encBool) hDecQ (by polytime :
        ComputableInPolyTime (fun c : CoreStepCall => (pkeAckWord, { c.state with
          pending0 := none, ready0 := some (PKEReady0.plaintext none) })) _ eOut).isOraclePPTOn))
    hAck.isOraclePPTOn)).congr fun ⟨_, _, _, _, s⟩ _ _ _ => by
      rcases hp : s.pending0 with _ | (_ | _)
      · simp [coreDeliver0, hp, isKG]
      · simp [coreDeliver0, hp, isKG, pkePending0Equiv, pkeReady0Equiv]
      · simp only [coreDeliver0, hp, isKG, getC, Option.isSome_some, Option.elim_some,
          pkePending0Equiv, Equiv.coe_fn_mk, Sum.elim_inr, Bool.not_false, Bool.and_self,
          Bool.false_eq_true, ↓reduceIte, id_eq, pkeReady0Equiv, Equiv.coe_fn_symm_mk]
        split_ifs <;> simp [ProbOracleComp.runWith_map]

private theorem isOraclePPTOn_coreDeliver1 {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) :
    IsOraclePPTOn encCoreStepCall (encProd encBits encCorePKEState)
      (fun c => coreDeliver1 E c.κ c.pk c.useDummy c.state) := by
  let eOut := encProd encBits encCorePKEState
  have hAck : ComputableInPolyTime (fun c : CoreStepCall => (pkeAckWord, c.state))
      encCoreStepCall eOut := by polytime
  have := hLeak.dummy; have hE := IsPPTOn.isOraclePPTOn (Operation := Unit) hPPT.encrypt
  let getP (c : CoreStepCall) := c.state.pending1.getD ([], [])
  have : ComputableInPolyTime getP encCoreStepCall (encProd encBits encBits) :=
    .optionGetDWithInput (by polytime) (.const ([], []))
  have hEncH := (hE.preprocess (by polytime : ComputableInPolyTime (fun c : CoreStepCall =>
      (c.κ, (getP c).1, if c.useDummy then E.dummy c.κ (getP c).2 else (getP c).2))
      encCoreStepCall (encKeyedInput encBits))).map_with (output := eOut)
    (f := fun c ct => (pkeAckWord, { c.state with
      pending1 := none, ready1 := some (.ciphertext ct)
      table := insertTableIfAbsent c.state.table ct (getP c).2
      encCount := c.state.encCount + 1 })) (by polytime)
  have hEncO := (hE.preprocess (by polytime : ComputableInPolyTime (fun c : CoreStepCall =>
      (c.κ, (getP c).1, (getP c).2)) encCoreStepCall (encKeyedInput encBits))).map_with
    (output := eOut) (f := fun c ct => (pkeAckWord, { c.state with
      pending1 := none, ready1 := some (.ciphertext ct) })) (by polytime)
  exact (IsOraclePPTOn.cond (by polytime : ComputableInPolyTime
      (fun c : CoreStepCall => c.state.pending1.isSome) _ encBool)
    (IsOraclePPTOn.cond (by polytime : ComputableInPolyTime
      (fun c : CoreStepCall => c.state.keyInstalled && (c.pk == (getP c).1)) _ encBool)
      hEncH hEncO) hAck.isOraclePPTOn).congr fun ⟨_, _, _, _, s⟩ _ _ _ => by
    rcases hp : s.pending1 with _ | ⟨_, _⟩ <;> simp [coreDeliver1, getP, hp]

/-- Uniform strict oracle-PPT certificate for `coreExecStep`. -/
theorem isOraclePPTOn_coreExecStep {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (C : Finset (Fin 2)) {decBound : ℕ → List Bool → ℕ}
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary) :
    IsOraclePPTOn encCoreStepCall (encProd encBits encCorePKEState)
      (fun c => coreExecStep E C decBound c.κ c.pk c.useDummy c.req c.state) :=
  IsOraclePPTOn.cond (by polytime) (isOraclePPTOn_coreDeliver0 hdecB)
    (IsOraclePPTOn.cond (by polytime) (isOraclePPTOn_coreDeliver1 hPPT hLeak)
      ((computable_corePartyWordStep hLeak C).comp (by polytime : ComputableInPolyTime
        (fun c : CoreStepCall => (c.κ, c.req, c.state)) encCoreStepCall _)).isOraclePPTOn)

end Cslib.Crypto.Protocols.UC.UCPKEInternal
