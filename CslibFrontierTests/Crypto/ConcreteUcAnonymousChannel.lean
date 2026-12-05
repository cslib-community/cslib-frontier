/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannelConcrete

/-!
# Concrete UC tests for anonymous channels

Sanity checks instantiating `fanon_senderAnonymity_indistinguishableWithin`,
`fanon_honestClientSwap_indistinguishableWithin`, `fanon_unauthReply_succWithin`,
`fanon_replyIntegrity_succWithin`, and `not_leakyAnon_senderSwap_indistinguishableWithin_lt`.
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.UC.Tests

open Cslib.Crypto.Game
open scoped NNReal

private def testDom : ℕ → List Bool → Bool := fun _ _ => true

private theorem test_honestClientSwap :
    IndistinguishableWithin
      (anonPermutedExecGame (fanon 2 testDom testDom) (Equiv.swap (1 : Fin 3) 2) ({0} : Finset _))
      (anonExecGame (fanon 2 testDom testDom) ({0} : Finset _) (AdvQ := Unit) (AdvR := Bool))
      (fun _ (_ : ℕ) _ => True) (fun _ _ => 0) :=
  fanon_honestClientSwap_indistinguishableWithin testDom testDom ({0} : Finset _)
    (by decide) (by decide) (by decide) (by decide) _

private theorem test_unauthReply :
    SuccWithin
      (anonUnauthReplyGame (fanon 2 testDom testDom) ({1} : Finset _) (AdvQ := Unit) (AdvR := Bool))
      (fun κ (_ : ℕ) (_, Z, z) =>
        OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) AnonNoSendReply) (Z κ z))
      (fun _ _ => 0) :=
  fanon_unauthReply_succWithin testDom testDom ({1} : Finset _) (by decide) _ (fun _ _ _ _ _ h => h)

private theorem test_replyIntegrity :
    SuccWithin
      (anonReplyIntegrityGame (fanon 2 testDom testDom) ({1} : Finset _) 0 [true]
        (AdvQ := Unit) (AdvR := Bool))
      (fun κ (_ : ℕ) (_, Z, z) =>
        OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (AnonOnlyReplyAt 0 [true]))
          (Z κ z))
      (fun _ _ => 0) :=
  fanon_replyIntegrity_succWithin testDom testDom ({1} : Finset _) (by decide) 0 [true] _
    (fun _ _ _ _ _ h => h)

private theorem test_leakyAnon_break :
    ¬ IndistinguishableWithin
        (anonPermutedExecGame (leakyAnon 2 testDom testDom) (Equiv.swap (1 : Fin 3) 2) ∅
          (AdvQ := Unit) (AdvR := Bool))
        (anonExecGame (leakyAnon 2 testDom testDom) ∅)
        (fun _ (_ : ℕ) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_leakyAnon_senderSwap_indistinguishableWithin_lt testDom testDom 0 [] rfl (by norm_num)

end Cslib.Crypto.Protocols.UC.Tests
