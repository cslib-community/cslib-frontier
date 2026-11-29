/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature

/-! # Tests for the signature functionality `fsig` and its comparison with `sigProtocol` -/

@[expose] public section

open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-- The key generation exchange registers the delivered key and returns it to the signer. -/
example : (fsigOnInput 0 .pollKey (fsigOnBackdoor (.deliverKeyGen [true])
    (fsigOnInput 0 .keyGen { signerCorrupt := false }).2).2).1 = some (.key [true]) := by decide

/-- A key under which a verification was accepted is registered only for a corrupted signer. -/
example : ∀ c, (fsigOnBackdoor (.deliverKeyGen [true])
    { signerCorrupt := c, keyGenPending := true, verifyTable := [(true, [true], [], [])] }).2.vk =
      if c then some [true] else none := by decide

/-- The ledger overrides the proposed verdict: completeness accepts, unforgeability rejects. -/
example : ∀ b, (fsigOnBackdoor (.deliverVerify (!b))
    { signerCorrupt := false, vk := some [true], pendingVerify := some ([true], [false], []),
      signedPairs := if b then [([], [false])] else [] }).2.verifyOut = some b := by decide

/-- The comparison theorems apply at the corruption sets `{0}` (corrupted signer) and `∅`. -/
example (S : WordSignatureScheme) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit AdvQ AdvR)
    (Z : Environment 2 SigInput SigOutput AdvQ AdvR) (draw : Computational.Sampler) (κ : ℕ)
    (z : List Bool) :=
  And.intro (eval_exec_sigProtocol_of_mem S A (Finset.mem_singleton_self (0 : Fin 2)) Z κ z)
    (advantage_sigProtocol_le_eufCma S A (Finset.notMem_empty (0 : Fin 2)) Z draw κ)
