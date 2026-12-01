/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthenticatedEncryption
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime

/-!
# Definitions and Helpers for UC Symmetric Authenticated Encryption

This module defines the pre-shared-key two-party symmetric authenticated encryption protocol
`aeProtocol E`, its designated ideal simulator `aeSimOf E` / `aeSim E` with canonical key-length
guard `keyLenBound E`, and the polynomial-time and bit-length helpers consumed by
`UCSymmetricAE.ProtocolPPT` and `UCSymmetricAE`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.decryptChecked`: length-checked decryption accepting only `κ`-bit
  plaintexts.
* `Cslib.Crypto.Protocols.UC.RealAEState`, `Cslib.Crypto.Protocols.UC.RealAEState.partyStep`,
  `Cslib.Crypto.Protocols.UC.RealAEState.netStep`, `Cslib.Crypto.Protocols.UC.aeProtocol`: real
  pre-shared-key symmetric authenticated encryption protocol and its typed transitions.
* `Cslib.Crypto.Protocols.UC.keyLenBound`, `Cslib.Crypto.Protocols.UC.aeSimOf`,
  `Cslib.Crypto.Protocols.UC.aeSim`: ideal simulator for `faeFixedLen`.
* `Cslib.Crypto.Protocols.UC.encAETable`: framed list encoding of `(ciphertext, plaintext)` tables.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Turing.MultiTapeTM

/-! ### Protocol and simulator definitions -/

/-- Decrypt `c` under `(κ, k)` and accept only plaintexts of exact bit length `κ`. -/
def decryptChecked (E : SymmetricCipher) (κ : ℕ) (k c : List Bool) : Option (List Bool) :=
  (E.decrypt κ k c).filter (fun m => m.length == κ)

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
      | some c => (some (.received (decryptChecked E κ s.key c)), { s with ready1 := none })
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
injected plaintext via `decryptChecked`. -/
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
        let m? := if C.Nonempty then decryptChecked E κ k c else none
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

/-! ### Shared length-cancellation and polytime helpers -/

/-- Wire encoding of the associative ciphertext-to-plaintext table `List (List Bool × List Bool)`
as a framed list of `(ciphertext, plaintext)` bit-string pairs. -/
abbrev encAETable : List (List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits encBits)

/-- Exact `2 * |m|` bit-length cancellation when `m` moves from a framed `Option (List Bool)`
slot (`pending0`) into an unframed `List (List Bool × List Bool)` table via
`insertTableIfAbsent`. -/
theorem length_move_pending_to_table (table : List (List Bool × List Bool))
    (c m : List Bool) (rLen : ℕ) :
    (delimit (encOption encBits none)).length + (rLen + (encAETable
      (insertTableIfAbsent table c m)).length) ≤
    (delimit (encOption encBits (some m))).length + (rLen + (encAETable table).length) +
      (4 * c.length + 1) := by
  unfold insertTableIfAbsent
  split_ifs
  · simp only [encAETable, encOption_none, encOption_some, encBits_apply, length_delimit,
      List.length_nil, List.length_cons]; omega
  · simp only [encAETable, encOption_none, encOption_some, encBits_apply, encList_cons,
      List.length_append, length_delimit, length_encProd, List.length_nil, List.length_cons]; omega

/-- A decoded `.send m` payload on `aePartyPort` is no longer than the raw request word. -/
theorem length_aePartyPort_send (req m : List Bool)
    (hm : (aePartyPort.queryDecoder.decode req).2 = .send m) : m.length ≤ req.length := by
  dsimp only [aePartyPort, WordPort.party, aeInputPort, Decoder.mapEquiv, Decoder.map,
    Decoder.pair, Decoder.sum, Decoder.bits] at hm
  rw [Equiv.symm_apply_eq] at hm; split_ifs at hm with h
  · cases hm
  · simp only [aeInputEquiv, Equiv.coe_fn_mk, Sum.inl.injEq, id_eq] at hm
    subst hm; have h1 := length_dropDelimited_le req; simp only [List.length_tail]; omega

/-- A decoded `.deliverSend c` payload on `aeBackPort` is no longer than the raw request word. -/
theorem length_aeBackPort_deliverSend (req c : List Bool)
    (hc : aeBackPort.queryDecoder.decode req = .deliverSend c) : c.length ≤ req.length := by
  dsimp only [aeBackPort, Decoder.mapEquiv, Decoder.map, Decoder.sum, Decoder.bits] at hc
  rw [Equiv.symm_apply_eq] at hc; split_ifs at hc with h1 h2
  · cases hc
  · simp only [aeBackQEquiv, Equiv.coe_fn_mk, Sum.inr.injEq, Sum.inl.injEq, id_eq] at hc
    subst hc; simp only [List.length_tail]; omega
  · cases hc

/-- Decoded `.deliverRecv c m?` payloads on `aeBackPort` are bounded by the raw request length. -/
theorem length_aeBackPort_deliverRecv (req c : List Bool) (m? : Option (List Bool))
    (hc : aeBackPort.queryDecoder.decode req = .deliverRecv c m?) :
    (match m? with | none => 1 | some m => m.length + 2) ≤ req.length + 1 ∧
      c.length ≤ req.length := by
  dsimp only [aeBackPort, Decoder.mapEquiv, Decoder.map, Decoder.sum, Decoder.pair, Decoder.bits,
    Decoder.option] at hc
  rw [Equiv.symm_apply_eq] at hc
  split_ifs at hc with h1 h2 h3
  · simp only [aeBackQEquiv, Equiv.coe_fn_mk, Sum.inr.injEq, Prod.mk.injEq, id_eq] at hc
    rcases hc with ⟨rfl, rfl⟩
    have hu := length_undelimit_le req.tail.tail; simp only [List.length_tail] at hu
    exact ⟨by dsimp only; omega, by omega⟩
  · simp only [aeBackQEquiv, Equiv.coe_fn_mk, Sum.inr.injEq, Prod.mk.injEq, id_eq] at hc
    rcases hc with ⟨rfl, rfl⟩; dsimp only
    have hu := length_undelimit_le req.tail.tail
    have hd := length_dropDelimited_le req.tail.tail
    simp only [List.length_tail] at hu hd
    cases htail : dropDelimited req.tail.tail with
    | nil => simp [htail] at h3
    | cons _ _ =>
      rw [htail, List.length_cons] at hd; simp only [List.tail_cons]; exact ⟨by omega, by omega⟩
  · cases hc
  · cases hc

/-- A decoded `.deliverRecv c` payload on `aeNetPort` is no longer than the raw request word. -/
theorem length_aeNetPort_deliverRecv (req c : List Bool)
    (hc : aeNetPort.queryDecoder.decode req = .deliverRecv c) : c.length ≤ req.length := by
  dsimp only [aeNetPort, Decoder.mapEquiv, Decoder.map, Decoder.sum, Decoder.bits] at hc
  rw [Equiv.symm_apply_eq] at hc; split_ifs at hc with h1 h2
  · cases hc
  · simp only [aeNetQEquiv, Equiv.coe_fn_mk, Sum.inr.injEq, Sum.inl.injEq, id_eq] at hc
    subst hc; simp only [List.length_tail]; omega
  · cases hc

/-- Length-checked decryption `decryptChecked E` is computable in polynomial time. -/
theorem computable_decryptChecked (E : SymmetricCipher) :
    ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => decryptChecked E x.1 x.2.1 x.2.2)
      (encProd encUnary (encProd encBits encBits)) (encOption encBits) := by
  have hbody : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × List Bool =>
        if p.2.length == p.1.1 then some p.2 else none)
      (encProd (encProd encUnary (encProd encBits encBits)) encBits) (encOption encBits) :=
    ComputableInPolyTime.ite (by polytime)
      ((ComputableInPolyTime.optionSome encBits).comp (by fun_prop))
      (ComputableInPolyTime.const none)
  exact (ComputableInPolyTime.optionElimWithInput
    (body := fun (x : ℕ × List Bool × List Bool) (m : List Bool) =>
      if m.length == x.1 then some m else none)
    E.decrypt_polyTime (ComputableInPolyTime.const (none : Option (List Bool))) hbody).of_enc_eq
    fun ⟨κ, k, c⟩ => by
      unfold decryptChecked; cases h : E.decrypt κ k c <;> simp [h, Option.filter_some]

/-- Associative table lookup over bit strings is computable in polynomial time. -/
theorem computable_lookup_bits :
    ComputableInPolyTime (fun p : List (List Bool × List Bool) × List Bool => p.1.lookup p.2)
      (encProd encAETable encBits) (encOption encBits) :=
  (ComputableInPolyTime.listLookup encBits encBits).comp
    ((ComputableInPolyTime.snd encAETable encBits).prod
      (ComputableInPolyTime.fst encAETable encBits))

/-- First-write-wins table insertion `insertTableIfAbsent` is computable in polynomial time. -/
theorem computable_insertTableIfAbsent :
    ComputableInPolyTime
      (fun p : List (List Bool × List Bool) × (List Bool × List Bool) =>
        insertTableIfAbsent p.1 p.2.1 p.2.2)
      (encProd encAETable (encProd encBits encBits)) encAETable := by
  have hpair : ComputableInPolyTime
      (fun p : List (List Bool × List Bool) × (List Bool × List Bool) => (p.1, p.2.1))
      (encProd encAETable (encProd encBits encBits)) (encProd encAETable encBits) := by polytime
  exact ComputableInPolyTime.ite
    (ComputableInPolyTime.optionIsSome (computable_lookup_bits.comp hpair))
    (by fun_prop) (by polytime)

end Cslib.Crypto.Protocols.UC
