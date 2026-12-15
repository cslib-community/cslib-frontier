/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentExecutionRouter
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Predicates
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.PolyTime

/-!
# Static corruption routing for fixed quantum ports

The network port uses one bit to distinguish a request to a corrupted party from an
ordinary network request. The four word operations required by
`DepQPTCertificate.routeCorrupt` follow from the port decoders and efficient extraction
of the party index.

## Main results

* `DepRoute.Encoding.fixed` certifies the word operations for the fixed interface.
* `QProtocol.IsQPT.routeCorrupt` preserves strict QPT under static corruption routing.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Turing.MultiTapeTM DepWordInterface

namespace DepRoute

/-- The party index is the only part of the decoded request that the router inspects. -/
theorem Encoding.fixed {n : ℕ} {In Out NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) :
    Encoding (In := fun _ => In) (Out := fun _ => Out) (NQ := fun _ => NQ) (NR := fun _ => NR)
      (DepWordInterface.const (WordInterface.protocol party (WordPort.sum party net)))
      (DepWordInterface.const (WordInterface.protocol party net)) := by
  let X := PPTParam n × ((Unit ⊕ Unit) × List Bool)
  let enc := encRouteCall n (Unit ⊕ Unit)
  constructor
  · have hp := party.queryDecoder.computableInPolyTime
    have hn := net.queryDecoder.computableInPolyTime
    let f : X → (Unit ⊕ Unit) × List Bool := fun x =>
      if x.2.1 = Sum.inl () then (.inl (), party.query (party.queryDecoder.decode x.2.2))
      else if x.2.2.headD false then (.inr (), net.query (net.queryDecoder.decode x.2.2.tail))
      else (.inl (), party.query (party.queryDecoder.decode x.2.2.tail))
    have hf : ComputableInPolyTime f enc (encProd (encFinite _) encBits) := by
      unfold f enc X encRouteCall
      polytime
    convert! hf using 1
    apply funext
    rintro ⟨p, (_ | _), _ | ⟨_ | _, w⟩⟩ <;> rfl
  · let f : X → Bool := fun x =>
      if x.2.1 = Sum.inl () then decide ((party.queryDecoder.decode x.2.2).1 ∉ x.1.corrupted)
      else if x.2.2.headD false then true
      else decide ((party.queryDecoder.decode x.2.2.tail).1 ∈ x.1.corrupted)
    have hf : ComputableInPolyTime f enc encBool := by
      unfold f enc X encRouteCall
      realize_ppt
    convert! hf using 1
    apply funext
    rintro ⟨p, (_ | _), _ | ⟨_ | _, w⟩⟩ <;> rfl
  · have hp := party.replyDecoder.computableInPolyTime
    have hn := net.replyDecoder.computableInPolyTime
    let f : X × List Bool → List Bool := fun x =>
      if x.1.2.1 = Sum.inl () then party.reply (party.replyDecoder.decode x.2)
      else if x.1.2.2.headD false then true :: net.reply (net.replyDecoder.decode x.2)
      else false :: party.reply (party.replyDecoder.decode x.2)
    have hf : ComputableInPolyTime f (encProd enc encBits) encBits := by
      unfold f enc X encRouteCall
      polytime
    convert! hf using 1
    apply funext
    rintro ⟨⟨p, (_ | _), _ | ⟨_ | _, w⟩⟩, r⟩ <;> rfl
  · let f : X → List Bool := fun x =>
      if x.2.1 = Sum.inl () then party.reply none
      else if x.2.2.headD false then [] else false :: party.reply none
    have hf : ComputableInPolyTime f enc encBits := by
      unfold f enc X encRouteCall
      polytime
    convert! hf using 1
    apply funext
    rintro ⟨p, (_ | _), _ | ⟨_ | _, w⟩⟩ <;> rfl

-- Exactly one of the party and adversary routes may forward a given word.
-- This also covers words outside the image of the request encoder.
private example {n : ℕ} {In Out NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR)
    (p : PPTParam n) (w : List Bool) :
    let I := DepWordInterface.const (WordInterface.protocol party (WordPort.sum party net))
    permitted (In := fun _ => In) (NQ := fun _ => NQ) p.corrupted
        (decode I (p, .inl (), w)) =
      !permitted (In := fun _ => In) (NQ := fun _ => NQ) p.corrupted
        (decode I (p, .inr (), false :: w)) := by
  change decide ((party.queryDecoder.decode w).1 ∉ p.corrupted) =
    !decide ((party.queryDecoder.decode w).1 ∈ p.corrupted)
  simp

end DepRoute

section Machine

variable {n : ℕ} {O : ℕ → Type} {ιI : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
    {In Out NetQ NetR : Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {M : (κ : ℕ) → Finset (Fin n) →
      QMachine (O κ) (LI κ) I (Sum.elim (LP κ) (LN κ)) (protocolSpec n In Out NetQ NetR)}
    {iI : WordInterface I}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    {cardI : ℕ → ιI → ℕ} {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}

/-- The fixed-port certificate uses the same lending order for an honest party request
and for the corresponding request from the adversary. -/
def QPTCertificate.routeCorrupt
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (cert : QPTCertificate M iI (WordInterface.protocol party netPort) lendI
      (lendSum lendP lendN)) :
    QPTCertificate (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LP κ) (LN κ)))
      (fun κ C => (M κ C).routeCorrupt C)
      iI (WordInterface.protocol party (WordPort.sum party netPort)) lendI
      (lendSum lendP (lendSum lendP lendN)) :=
  DepQPTCertificate.routeCorrupt _ cert (DepRoute.Encoding.fixed party netPort hparty)

/-- Static corruption routing (`QMachine.routeCorrupt`)
preserves `QMachine.IsQPTFamily` whenever the party port exposes the decoded party index in
polynomial time, as `Machine.IsPPTFamily.routeCorrupt`. -/
theorem QMachine.IsQPTFamily.routeCorrupt
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (h : QMachine.IsQPTFamily M iI (WordInterface.protocol party netPort) lendI
      (lendSum lendP lendN)) :
    QMachine.IsQPTFamily (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LP κ) (LN κ)))
      (fun κ C => (M κ C).routeCorrupt C)
      iI (WordInterface.protocol party (WordPort.sum party netPort)) lendI
      (lendSum lendP (lendSum lendP lendN)) :=
  let ⟨cert⟩ := h
  ⟨cert.routeCorrupt hparty⟩

end Machine

/-- Static corruption routing preserves
`QProtocol.IsQPT` whenever the party port exposes the decoded party index in polynomial time, as
`Protocol.IsPPT.corruptRouter`. The routed protocol is `QMachine.routeCorrupt` with no imports (the
quantum layer has no separate `corruptRouter`; `qExecMachine` uses `routeCorrupt`). Its routed
network port lends as the party port and the network port do. -/
theorem QProtocol.IsQPT.routeCorrupt {n : ℕ} {In Out NetQ NetR : Type} {O : ℕ → Type}
    {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {π : QProtocol n In Out NetQ NetR O LP LN}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (h : π.IsQPT party netPort lendP lendN) :
    QProtocol.IsQPT (LN := fun κ => Sum.elim (LP κ) (LN κ))
      (fun κ C => (π κ C).routeCorrupt C) party (WordPort.sum party netPort) lendP
      (lendSum lendP lendN) :=
  QMachine.IsQPTFamily.routeCorrupt hparty h

/-- A protocol certificate computes the number of wires lent on the party port in unary. -/
theorem QProtocol.IsQPT.lendCard_party {n : ℕ} {In Out NetQ NetR : Type} {O : ℕ → Type}
    {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {π : QProtocol n In Out NetQ NetR O LP LN}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    (h : π.IsQPT party netPort lendP lendN) :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool => cardP x.1.secParam (party.queryDecoder.decode x.2))
      (encProd (encPPTParam n) encBits) encUnary := by
  obtain ⟨cert⟩ := h
  have hprep : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => (x.1, ((Sum.inl () : Unit ⊕ Unit), x.2)))
      (encProd (encPPTParam n) encBits)
      (encProd (encPPTParam n) (encProd (encFinite (Unit ⊕ Unit)) encBits)) := by
    realize_ppt
  exact cert.lendCard.comp hprep

end Cslib.Crypto.Protocols.UC.Quantum
end
