/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Defs
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.PKE
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Plain-Model Unauthenticated PKE Protocol Wrapper

Defines the two-party plain-model UC protocol wrapper `PlainUnauthPKE.toProtocol` over an
unauthenticated network (`UnauthPKENetQ` / `UnauthPKENetR`) sharing the party interface of `fpke`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.PKE`), together with its call budgets and the
honest-relay correctness environment `honestDecryptEnv`.

Modeling fidelity:
* `deliver0` delivers party `0`'s own generated public key to `ready0` (honest party `0`'s local
  `0.poll` output is never overwritten by the adversary).
* `deliverKey pk` sets only party `1`'s network-received public key `netPK`. Party `1` encrypts
  under `netPK`, ignoring the `pk'` parameter in `PKEInput.encrypt pk' m`.
* `UCPKE.Realize` is unaffected because there `Z` supplies the authentic `pk` directly to party
  `1`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.UnauthPKENetQ`, `Cslib.Crypto.Protocols.UC.UnauthPKENetR`,
  `Cslib.Crypto.Protocols.UC.UnauthPending0`, `Cslib.Crypto.Protocols.UC.UnauthReady0`,
  `Cslib.Crypto.Protocols.UC.UnauthPKEState`.
* `Cslib.Crypto.Protocols.UC.PlainUnauthPKE`,
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.ofWordPKEScheme`,
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.decryptGame`,
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.decryptProb`,
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.PerfectlyCorrect`,
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.toProtocol`,
  `Cslib.Crypto.Protocols.UC.UnauthPKESim`,
  `Cslib.Crypto.Protocols.UC.honestDecryptEnv`.

## Main results

* `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.toProtocol_isBounded`,
  `Cslib.Crypto.Protocols.UC.PlainUnauthPKE.toProtocol_polyBounded`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open scoped NNReal

/-! ### Unauthenticated network interface and plain-model PKE protocol -/

/-- Network queries for plain-model two-party PKE over an unauthenticated network. -/
inductive UnauthPKENetQ : Type
  /-- Read party `0`'s generated public key from the unauthenticated network. -/
  | readKey
  /-- Deliver an unauthenticated public key `pk` to party `1`. -/
  | deliverKey (pk : List Bool)
  /-- Deliver party `0`'s pending `keyGen` output. -/
  | deliver0
  /-- Read party `1`'s pending ciphertext from the unauthenticated network. -/
  | readCiphertext
  /-- Deliver party `1`'s pending ciphertext output. -/
  | deliver1
  /-- Deliver party `0`'s pending `decrypt` output. -/
  | deliverDecrypt
  deriving DecidableEq, Repr

/-- Network replies for `UnauthPKENetQ`. -/
inductive UnauthPKENetR : Type
  /-- Reply to `readKey`. -/
  | key (pk? : Option (List Bool))
  /-- Reply to `readCiphertext`. -/
  | ciphertext (c? : Option (List Bool))
  /-- Acknowledgement for delivery queries. -/
  | ack
  deriving DecidableEq, Repr

/-- Pending request held by decryptor `0` in `PlainUnauthPKE.toProtocol`. -/
inductive UnauthPending0 (SK : Type) : Type
  /-- Generated key pair `(pk, sk)` awaiting `deliver0`. -/
  | keyGen (pk : List Bool) (sk : SK)
  /-- Decryption request for ciphertext `c` awaiting `deliverDecrypt`. -/
  | decrypt (c : List Bool)
  deriving DecidableEq, Repr

/-- Ready output held by decryptor `0` in `PlainUnauthPKE.toProtocol`. -/
inductive UnauthReady0 : Type
  /-- Delivered public key of party `0`. -/
  | publicKey (pk : List Bool)
  /-- Delivered decryption result of party `0`. -/
  | plaintext (m? : Option (List Bool))
  deriving DecidableEq, Repr

/-- State of `PlainUnauthPKE.toProtocol`. -/
structure UnauthPKEState (SK : Type) : Type where
  /-- Generated key pair of party `0`, once `deliver0` runs. -/
  keys : Option (List Bool × SK) := none
  /-- Pending request of party `0`. -/
  pending0 : Option (UnauthPending0 SK) := none
  /-- Latest delivered output ready for party `0` to poll. -/
  ready0 : Option UnauthReady0 := none
  /-- Unauthenticated public key delivered to party `1` via `deliverKey`. -/
  netPK : Option (List Bool) := none
  /-- Pending ciphertext of party `1` awaiting `deliver1`. -/
  pending1 : Option (List Bool) := none
  /-- Latest delivered output ready for party `1` to poll. -/
  ready1 : Option PKEOutput := none
  deriving DecidableEq, Repr

/-- Plain-model asymptotic PKE scheme with binary word public keys and ciphertexts, arbitrary
secret-key type `SK`, and possibly randomized decryption. -/
structure PlainUnauthPKE (SK : Type) : Type where
  /-- Probabilistic key generation `(pk, sk) <- keyGen kappa`. -/
  keyGen : ℕ → ProbComp (List Bool × SK)
  /-- Probabilistic encryption `c <- encrypt kappa pk m`. -/
  encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- Possibly probabilistic decryption `m? <- decrypt kappa sk c`. -/
  decrypt : ℕ → SK → List Bool → ProbComp (Option (List Bool))
  /-- Message-validity predicate matching `fpke`. -/
  validMsg : ℕ → List Bool → Bool := fun _ _ => true
  /-- Leakage representative matching `fpke`. -/
  dummy : ℕ → List Bool → List Bool := fun _ m => List.replicate m.length false

/-- Embed any `WordPKEScheme` into `PlainUnauthPKE (List Bool)`. -/
@[expose] def PlainUnauthPKE.ofWordPKEScheme (E : WordPKEScheme) : PlainUnauthPKE (List Bool) where
  keyGen := E.keyGen
  encrypt := E.encrypt
  decrypt κ sk c := pure (E.decrypt κ sk c)
  validMsg := E.validMsg
  dummy := E.dummy

/-- Honest key-generation, encryption, and decryption correctness experiment for message `m`. -/
@[expose] def PlainUnauthPKE.decryptGame {SK : Type} (P : PlainUnauthPKE SK)
    (κ : ℕ) (m : List Bool) : ProbComp Bool := do
  let ⟨pk, sk⟩ ← P.keyGen κ
  let c ← P.encrypt κ pk m
  let m? ← P.decrypt κ sk c
  return decide (m? = some m)

/-- Probability that `P` correctly decrypts message `m` at security parameter `kappa`. -/
@[expose] noncomputable def PlainUnauthPKE.decryptProb {SK : Type} (P : PlainUnauthPKE SK)
    (κ : ℕ) (m : List Bool) : ℝ≥0 :=
  Game.succProbability (P.decryptGame κ m).eval

/-- Perfect decryption correctness on every valid message. -/
@[expose] def PlainUnauthPKE.PerfectlyCorrect {SK : Type} (P : PlainUnauthPKE SK) : Prop :=
  ∀ κ m, P.validMsg κ m = true → P.decryptProb κ m = 1

/-- Convert `UnauthReady0` to `PKEOutput`. -/
@[expose] def UnauthReady0.toOutput : UnauthReady0 → PKEOutput
  | .publicKey pk => .publicKey pk
  | .plaintext m? => .plaintext m?

/-- Party-input handler for `PlainUnauthPKE.toProtocol`. Party `1` encrypts using `s.netPK`
(received over the unauthenticated network), ignoring the `pk'` parameter in
`PKEInput.encrypt pk' m`. -/
@[expose] def PlainUnauthPKE.handleInput {SK : Type} (P : PlainUnauthPKE SK) (κ : ℕ)
    (i : Fin 2) (x : PKEInput) (s : UnauthPKEState SK) :
    ProbComp (Option PKEOutput × UnauthPKEState SK) :=
  if i = 0 then
    match x with
    | .keyGen =>
      if s.keys.isNone && s.pending0.isNone then
        P.keyGen κ >>= fun ⟨pk, sk⟩ =>
          pure (none, { s with pending0 := some (.keyGen pk sk) })
      else pure (none, s)
    | .decrypt c =>
      if s.keys.isSome && s.pending0.isNone then
        pure (none, { s with pending0 := some (.decrypt c) })
      else pure (none, s)
    | .poll => pure (s.ready0.map UnauthReady0.toOutput, s)
    | .encrypt _ _ => pure (none, s)
  else
    match x with
    | .encrypt _ m =>
      match s.netPK with
      | some pkNet =>
        if s.pending1.isNone && P.validMsg κ m then
          P.encrypt κ pkNet m >>= fun c => pure (none, { s with pending1 := some c })
        else pure (none, s)
      | none => pure (none, s)
    | .poll => pure (s.ready1, s)
    | _ => pure (none, s)

/-- Network handler for `PlainUnauthPKE.toProtocol`. -/
@[expose] def PlainUnauthPKE.handleNet {SK : Type} (P : PlainUnauthPKE SK) (κ : ℕ)
    (q : UnauthPKENetQ) (s : UnauthPKEState SK) :
    ProbComp (UnauthPKENetR × UnauthPKEState SK) :=
  match q with
  | .readKey =>
    let pk? := match s.pending0, s.keys with
      | some (.keyGen pk _), _ => some pk
      | _, some ⟨pk, _⟩ => some pk
      | _, _ => none
    pure (.key pk?, s)
  | .deliverKey pk => pure (.ack, { s with netPK := some pk })
  | .deliver0 =>
    match s.pending0 with
    | some (.keyGen pk sk) =>
      pure (.ack, { s with keys := some (pk, sk), pending0 := none,
                           ready0 := some (.publicKey pk) })
    | _ => pure (.ack, s)
  | .readCiphertext => pure (.ciphertext s.pending1, s)
  | .deliver1 =>
    match s.pending1 with
    | some c => pure (.ack, { s with pending1 := none, ready1 := some (.ciphertext c) })
    | none => pure (.ack, s)
  | .deliverDecrypt =>
    match s.pending0, s.keys with
    | some (.decrypt c), some ⟨_, sk⟩ =>
      P.decrypt κ sk c >>= fun m? =>
        pure (.ack, { s with pending0 := none, ready0 := some (.plaintext m?) })
    | _, _ => pure (.ack, s)

/-- Two-party UC protocol running `P` over `UnauthPKENetQ`. Shares `fpke`'s party port
`(PKEInput, PKEOutput)` and ignores the static corruption set `C`. -/
@[expose] def PlainUnauthPKE.toProtocol {SK : Type} (P : PlainUnauthPKE SK) :
    Protocol 2 PKEInput PKEOutput UnauthPKENetQ UnauthPKENetR := fun κ _ =>
  { State := UnauthPKEState SK
    init := pure {}
    handle := fun q s =>
      match q with
      | .inl ⟨i, x⟩ => ProbOracleComp.sample (P.handleInput κ i x s)
      | .inr nq => ProbOracleComp.sample (P.handleNet κ nq s) }

/-- Dummy-adversary simulator type for `PlainUnauthPKE.toProtocol` against `fpke`. -/
abbrev UnauthPKESim :=
  Adversary 2 (RoutedNetQ 2 PKEInput UnauthPKENetQ) (RoutedNetR PKEOutput UnauthPKENetR)
    (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)

/-! ### Protocol call budgets -/

/-- Pointwise call budget for `P.toProtocol kappa C`. -/
theorem PlainUnauthPKE.toProtocol_isBounded {SK : Type} (P : PlainUnauthPKE SK)
    {κ tK tE tD : ℕ}
    (hK : (P.keyGen κ).IsQueryBounded tK)
    (hE : ∀ pk m, P.validMsg κ m = true → (P.encrypt κ pk m).IsQueryBounded tE)
    (hD : ∀ sk c, (P.decrypt κ sk c).IsQueryBounded tD)
    (C : Finset (Fin 2)) :
    (P.toProtocol κ C).IsBounded (max tK (max tE tD)) := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | nq
  · dsimp only [PlainUnauthPKE.toProtocol, PlainUnauthPKE.handleInput, StateT.run]
    by_cases hi : i = 0
    · rcases x with _ | ⟨_, _⟩ | _ | _ <;> simp only [hi, ↓reduceIte]
      · split_ifs
        · exact (Machine.isQueryBounded_sample hK.bind_pure).mono (le_max_left _ _)
        · exact .pure _ _
      · exact .pure _ _
      · split_ifs <;> exact .pure _ _
      · exact .pure _ _
    · rcases x with _ | ⟨_, m⟩ | _ | _ <;> simp only [hi, ↓reduceIte] <;> try exact .pure _ _
      rcases s.netPK with _ | pkNet
      · exact .pure _ _
      · split_ifs with hc
        · exact (Machine.isQueryBounded_sample
            (hE pkNet m (Bool.and_eq_true_iff.mp hc).2).bind_pure).mono
            ((le_max_left _ _).trans (le_max_right _ _))
        · exact .pure _ _
  · dsimp only [PlainUnauthPKE.toProtocol, PlainUnauthPKE.handleNet, StateT.run]
    rcases nq with _ | _ | _ | _ | _ | _ <;> try exact .pure _ _
    · rcases s.pending0 with _ | ⟨_, _⟩ | _ <;> exact .pure _ _
    · rcases s.pending1 with _ | _ <;> exact .pure _ _
    · rcases s.pending0 with _ | ⟨_, _⟩ | c <;> try exact .pure _ _
      rcases s.keys with _ | ⟨_, sk⟩
      · exact .pure _ _
      · exact (Machine.isQueryBounded_sample (hD sk c).bind_pure).mono
          ((le_max_right _ _).trans (le_max_right _ _))

/-- Polynomial call budget for `P.toProtocol`. -/
theorem PlainUnauthPKE.toProtocol_polyBounded {SK : Type} (P : PlainUnauthPKE SK)
    {pK pE pD : Polynomial ℕ}
    (hK : ∀ κ, (P.keyGen κ).IsQueryBounded (pK.eval κ))
    (hE : ∀ κ pk m, P.validMsg κ m = true → (P.encrypt κ pk m).IsQueryBounded (pE.eval κ))
    (hD : ∀ κ sk c, (P.decrypt κ sk c).IsQueryBounded (pD.eval κ)) :
    P.toProtocol.PolyBounded (pK + pE + pD) := fun κ C =>
  (P.toProtocol_isBounded (hK κ) (hE κ) (hD κ) C).mono (by simp only [Polynomial.eval_add]; omega)

/-! ### Honest-relay correctness environment -/

/-- Honest-relay environment at `C = empty`: party `0` generates `pk0`, the network delivers `pk0`
honestly to party `1`, party `1` encrypts `m`, the network relays `c` to party `0`, and party `0`
outputs whether the decrypted plaintext equals `some m`. -/
@[expose] def honestDecryptEnv (m : List Bool) :
    Environment 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput UnauthPKENetQ)
      (RoutedNetR PKEOutput UnauthPKENetR) := fun _ _ => do
  let _ ← queryParty 0 .keyGen
  let _ ← queryAdv (.inr .deliver0)
  let rpk ← queryParty 0 .poll
  match rpk with
  | some (.publicKey pk0) =>
    let _ ← queryAdv (.inr (.deliverKey pk0))
    let _ ← queryParty 1 (.encrypt pk0 m)
    let rc ← queryAdv (.inr .readCiphertext)
    match rc with
    | .inr (.ciphertext (some c)) =>
      let _ ← queryParty 0 (.decrypt c)
      let _ ← queryAdv (.inr .deliverDecrypt)
      let rm ← queryParty 0 .poll
      match rm with
      | some (.plaintext m?) => return decide (m? = some m)
      | _ => return false
    | _ => return false
  | _ => return false

end Cslib.Crypto.Protocols.UC
