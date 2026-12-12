/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthenticatedEncryption

/-!
# Definitions and Helpers for UC Symmetric Authenticated Encryption

This module defines the pre-shared-key two-party symmetric authenticated encryption protocol
`aeProtocol E` and its designated ideal simulator `aeSimOf E` / `aeSim E` with canonical
key-length guard `keyLenBound E`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.RealAEState`, `Cslib.Crypto.Protocols.UC.RealAEState.partyStep`,
  `Cslib.Crypto.Protocols.UC.RealAEState.netStep`, `Cslib.Crypto.Protocols.UC.aeProtocol`: real
  pre-shared-key symmetric authenticated encryption protocol and its typed transitions.
* `Cslib.Crypto.Protocols.UC.keyLenBound`, `Cslib.Crypto.Protocols.UC.aeSimOf`,
  `Cslib.Crypto.Protocols.UC.aeSim`: ideal simulator for `faeFixedLen`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Turing.MultiTapeTM

/-! ### Protocol and simulator definitions -/

/-- Private state of `aeProtocol E`. -/
structure RealAEState : Type where
  /-- Pre-shared symmetric key sampled at `init κ C`. -/
  key : List Bool
  /-- Sender `0`'s single pending unencrypted message slot, if any. -/
  pending0 : Option (List Bool) := none
  /-- Receiver `1`'s single overwritable candidate ciphertext slot, if any. -/
  ready1 : Option (List Bool) := none
  deriving DecidableEq, Repr

/-- Typed party-port transition of `aeProtocol E` at security parameter `κ`. -/
def RealAEState.partyStep (E : SymmetricCipher) (κ : ℕ) (i : Fin 2) (inp : AEInput)
    (s : RealAEState) : Option AEOutput × RealAEState :=
  if i = 0 then match inp with
    | .send m =>
      if s.pending0.isNone && (m.length == κ) then (none, { s with pending0 := some m })
      else (none, s)
    | .poll => (none, s)
  else match inp with
    | .poll => match s.ready1 with
      | none => (none, s)
      | some c => (some (.received (E.decryptChecked κ s.key c)), { s with ready1 := none })
    | .send _ => (none, s)

/-- Typed network-port transition of `aeProtocol E` at `(κ, C)`. -/
def RealAEState.netStep (E : SymmetricCipher) (κ : ℕ) (C : Finset (Fin 2)) (q : AENetQ)
    (s : RealAEState) : ProbComp (AENetR × RealAEState) :=
  match q with
  | .deliverSend => match s.pending0 with
    | none => pure (none, s)
    | some m => (fun c => (some c, { s with pending0 := none })) <$> E.encrypt κ s.key m
  | .deliverRecv c => pure (none, { s with ready1 := some c })
  | .getKey => pure (if C.Nonempty then some s.key else none, s)

/-- Pre-shared-key, single-session, pull-based symmetric authenticated encryption protocol for `E`.
Models the post-key-exchange steady state: `init κ C` draws `k ← E.keyGen κ`, and `AENetQ.getKey`
reveals `some k` iff `C.Nonempty`. -/
def aeProtocol (E : SymmetricCipher) : Protocol 2 AEInput AEOutput AENetQ AENetR :=
  fun κ C => {
    State := RealAEState
    init := do
      let k ← E.keyGen κ
      return { key := k }
    handle
      | .inl (i, inp) => fun s => pure (RealAEState.partyStep E κ i inp s)
      | .inr q => fun s => ProbOracleComp.sample (RealAEState.netStep E κ C q s)
  }

/-- Ideal simulator parameterized by an explicit key-length guard `keyBound` so that the simulator
stays reply-bounded even on unreachable state words. When `C.Nonempty`, `deliverRecv` filters the
injected plaintext via `SymmetricCipher.decryptChecked`. -/
def aeSimOf (E : SymmetricCipher) (keyBound : ℕ → ℕ) :
    ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR
      (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  fun κ C => {
    State := List Bool
    init := E.keyGen κ
    handle
      | .inl (i, inp) => fun k => do
        match ← ProbOracleComp.query (spec := netSpec _ _) (.inl (i, inp)) with
        | .inl out => pure (.inl out, k) | .inr _ => pure (.inl none, k)
      | .inr .deliverSend => fun k => do
        match ← ProbOracleComp.query (spec := netSpec _ _) (.inr .readPendingSend) with
        | .inr (.pendingSend (some p)) =>
          let mOpt : Option (List Bool) := match p with
            | .leakage len => if len == κ then some (List.replicate κ false) else none
            | .plaintext m => if m.length == κ then some m else none
          match mOpt with
          | some m =>
            if k.length ≤ keyBound κ then do
              let c ← ProbOracleComp.sample (E.encrypt κ k m)
              let _ ← ProbOracleComp.query (spec := netSpec _ _) (.inr (.deliverSend c))
              pure (.inr (some c), k)
            else pure (.inr none, k)
          | none => pure (.inr none, k)
        | _ => pure (.inr none, k)
      | .inr (.deliverRecv c) => fun k => do
        let m? := if C.Nonempty then E.decryptChecked κ k c else none
        let _ ← ProbOracleComp.query (spec := netSpec _ _) (.inr (.deliverRecv c m?))
        pure (.inr none, k)
      | .inr .getKey => fun k =>
        pure (.inr (if C.Nonempty && k.length ≤ keyBound κ then some k else none), k)
  }

/-- Canonical polynomial key-length bound extracted from `E.keyGen_ppt.length_le`. -/
noncomputable def keyLenBound (E : SymmetricCipher) : ℕ → ℕ :=
  let h := E.keyGen_ppt.length_le
  fun κ => Classical.choose h * (κ + 1) ^ Classical.choose (Classical.choose_spec h)

/-- Every key supported by `E.keyGen κ` has bit length at most `keyLenBound E κ`. -/
theorem keyLenBound_ge (E : SymmetricCipher) (κ : ℕ) (k : List Bool)
    (hk : k ∈ (E.keyGen κ).eval.support) : k.length ≤ keyLenBound E κ := by
  have h := Classical.choose_spec (Classical.choose_spec E.keyGen_ppt.length_le) κ k hk
  simpa only [keyLenBound, encUnary_apply, List.length_replicate, encBits_apply] using h

/-- Canonical ideal simulator for `aeProtocol E` against `faeFixedLen`. -/
noncomputable def aeSim (E : SymmetricCipher) :
    ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR
      (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  aeSimOf E (keyLenBound E)

end Cslib.Crypto.Protocols.UC
