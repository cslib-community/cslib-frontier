/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRecordAddresses

/-!
# Refresh records in a composed prepared contraction

A port records which keys read its original prepared words. The decoder must
skip a later port's own keys and recover an earlier port's keys at the correct
intermediate owner. Both operations preserve the actual prepared values.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PartyTensor PortRefresh RotationMap

variable {K D : Type} [CommSemiring K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}
  (term : (plan L N).PortTerm (G := ports) (K := K))
  (v : Fin (n * 2 ^ p) × BitString r)

variable (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
  (bits : (e : Arc (n * 2 ^ p) d₀ r) → BitString ((termNetwork L N hn nl slots term).width e))

variable {V E W F : Type} [Finite V] {src dst : E → V} {src' dst' : F → W}
  {original : WidthNetwork src dst K} {terminal : WidthNetwork src' dst' K}
  {place : V → W} {Address : W → Type}
  (eval : PreparedContraction original terminal place Address) (host : W)
  (choice : eval.Hidden host) (external : (e : F) → BitString (terminal.width e))

/-- A refresh port is read from the actual lifted record keys of the same selected history. -/
structure TapePort where
  /-- The inclusion of this port's records in the complete prepared history. -/
  key : Records (ports := ports) (pad := pad) v → Address host
  /-- Each lifted key reads this port's actual prepared value. -/
  prepare : ∀ a, eval.prepare host choice external (key a) = prepareWord term v h bits a

/-- The immediate numbered refresh evaluator keeps its own record addresses. -/
def TapePort.localPort : TapePort term v h bits
    (preparedTerm (hn := hn) (nl := nl) (slots := slots) term) v h bits :=
  ⟨id, fun _ => rfl⟩

variable (port : TapePort term v h bits eval host choice external)

/-- A decodable renaming of the record family preserves the port's literal reads. -/
def TapePort.rekey {NewAddress : W → Type} (key : ∀ w, Address w → NewAddress w)
    (decode : ∀ w, NewAddress w → Option (Address w))
    (inverse : ∀ a, decode host (key host a) = some a) :
    TapePort term v h bits (eval.rekey key decode) host choice external where
  key := key host ∘ port.key
  prepare a := by
    change (decode host (key host (port.key a))).bind (eval.prepare host choice external) = _
    rw [inverse]
    exact port.prepare a

/-- A later refresh keeps its same values when earlier owned records are added beside it. -/
def TapePort.appendLater {U J : Type} [Finite U] {src₀ dst₀ : J → U}
    {older : WidthNetwork src₀ dst₀ K} {previous : U → V} {OldAddress : V → Type}
    (first : PreparedContraction older original previous OldAddress)
    (earlierKey : ∀ w (mid : {u : V // place u = w}), OldAddress mid.val → Address w)
    (decode : ∀ w, Address w → Option ((mid : {u : V // place u = w}) × OldAddress mid.val))
    (firstChoice : (mid : {u : V // place u = host}) → first.Hidden mid.val)
    (stay : ∀ a, decode host (port.key a) = none) :
    TapePort term v h bits (first.append eval earlierKey decode) host
      (choice, firstChoice) external where
  key := port.key
  prepare a := by
    simpa only [PreparedContraction.append, stay] using port.prepare a

/-- Preserve a refresh read through the exact record transfer used by an iterated block. -/
def TapePort.appendTransfer [Finite W] {Z J : Type} {src₀ dst₀ : J → Z}
    {newer : WidthNetwork src₀ dst₀ K} {next : W → Z} {result : RecordFamily Z}
    (later : PreparedContraction terminal newer next result.Address)
    (endpoint : Z) (mid : {u : W // next u = endpoint})
    (laterChoice : later.Hidden endpoint) (newExternal : (e : J) → BitString (newer.width e))
    (firstChoice : (u : {w : W // next w = endpoint}) → eval.Hidden u.val)
    (finite : ∀ w, Finite (Address w)) (transfer : RecordTransfer ⟨Address, finite⟩ result next)
    (atMid : TapePort term v h bits eval mid.val (firstChoice mid)
      (later.oldAssignment endpoint laterChoice newExternal mid)) :
    TapePort term v h bits (eval.append later transfer.embedAt transfer.recover) endpoint
      (laterChoice, firstChoice) newExternal where
  key a := transfer.embedAt endpoint mid (atMid.key a)
  prepare a := by
    simpa only [PreparedContraction.append, transfer.recover_embedAt] using atMid.prepare a

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
