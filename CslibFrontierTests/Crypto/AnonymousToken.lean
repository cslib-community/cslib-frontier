/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Crypto.Protocols.AnonymousToken.Basic
import CslibFrontier.Crypto.Protocols.AnonymousToken.Credit

/-!
# Clients of extracted anonymous-token certification and credit accounting

The client composes the existing signature interface with a commitment target. The deliberately
nonbinding target `message + opening` admits a semantic forgery by changing both summands; the
executable reduction must return its two openings. The credit client spends a refund-bearing
state and checks that a repeated nullifier is rejected.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousToken

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken

private def certification : Signature.Scheme Unit Unit Nat Nat where
  keyGen := pure ((), ())
  sign _ target := pure target
  verify _ target signature := decide (target = signature)

private def target (message opening : Nat) : Nat := message + opening

example :
    extractedAccept certification target
      ⟨(), ⟨⟨1, 0⟩, 1⟩, [(⟨0, 1⟩, (1 : Nat))]⟩ = true := by decide

example :
    findBindingWitness target (⟨1, 0⟩ : Payload Nat Nat) [(⟨0, 1⟩, (1 : Nat))] =
      some ⟨⟨1, 0⟩, ⟨0, 1⟩⟩ := by decide

example : checkBindingWitness target (⟨⟨1, 0⟩, ⟨0, 1⟩⟩ : BindingWitness Nat Nat) = true :=
  by decide

-- The same signature interface supports a hidden selected issuer.
example (anchors : Fin 3 → Unit) (issuer : Fin 3) :
    selectedIssuerRelation certification target anchors 1 ⟨issuer, 0, 1⟩ = true := by
  simp [selectedIssuerRelation, certification, target]

private def initialNote : Credit.Note Nat Unit := ⟨7, (), 10, 2⟩

private def funded : Credit.Ledger Nat Unit := Credit.Ledger.empty.fund initialNote

private def afterSpend : Credit.Ledger Nat Unit :=
  { available := [⟨8, (), 7, 3⟩]
    spent := [7]
    granted := 15
    paid := 5 }

example : (Credit.Ledger.empty : Credit.Ledger Nat Unit).Conserves := by simp

example : funded.spend initialNote 8 5 3 = some afterSpend := by decide

example : afterSpend.Conserves := by decide

example : afterSpend.spend initialNote 9 1 0 = none := by decide

-- Even an explicitly funded state with a spent nullifier cannot be spent again.
example : (afterSpend.fund initialNote).spend initialNote 9 1 0 = none := by decide

end CslibFrontierTests.Crypto.AnonymousToken
