/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Functionality.DuplexChannelConcrete

set_option linter.privateModule false

/-!
# Concrete UC duplex channel security theorem tests

Non-trivial concrete witnesses and instantiations checking
`CslibFrontier/Crypto/Protocols/UC/Functionality/DuplexChannelConcrete.lean`.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcDuplexChannel

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.UC

private def evenWordDom : ℕ → List Bool → Bool :=
  fun _ w => decide (w.length % 2 = 0)

example :
    Game.SuccWithin
      (duplexIntegrityGame (fauthDuplex evenWordDom).toProtocol 0 [true, false] ∅ [])
      (fun _ (_ : Unit) (_ : DuplexInteract Unit Unit) => True) (fun _ _ => 0) :=
  fauthDuplex_integrity_succWithin evenWordDom 0 [true, false] ∅ []
    (Within := fun _ (_ : Unit) (_ : DuplexInteract Unit Unit) => True)
    (by simp) (by decide) (fun _ => rfl)

example :
    Game.SuccWithin (duplexUnauthForgeGame (fauthDuplex evenWordDom).toProtocol 1 ∅ [])
      (fun κ (_ : Unit) (D : DuplexInteract Unit Unit) => DuplexBodyNoSend 1 [] κ D.body)
      (fun _ _ => 0) :=
  fauthDuplex_unauthForge_succWithin evenWordDom 1 ∅ [] (by simp) (by decide)

example :
    Game.IndistinguishableWithin
      (duplexIntegrityGame (fauthDuplex evenWordDom).toProtocol 0 [true, false] ∅ [])
      (duplexIntegrityGame (singleDirDuplex evenWordDom 0).toProtocol 0 [true, false] ∅ [])
      (fun κ (_ : Unit) (D : DuplexInteract Unit Unit) => WithinDuplexDir 0 [] ∅ κ () D)
      (fun _ _ => 0) :=
  fauthDuplex_dirIndep_indistinguishableWithin evenWordDom 0 [true, false] ∅ []

example :
    Game.succProbability (duplexIntegrityGame
      (malleableDuplex evenWordDom tamperFlip).toProtocol 0 [true, false] ∅ []
      (duplexTamperWitness 0) 0) = 1 :=
  succProbability_duplexIntegrityGame_malleable_eq_one evenWordDom 0 [true, false] ∅ [] 0
    (by simp) (by decide) (by decide)

example :
    ¬ Game.SuccWithin
        (duplexIntegrityGame (malleableDuplex evenWordDom tamperFlip).toProtocol 0 [true, false]
          ∅ [])
        (fun _ (_ : Unit)
          (_ : DuplexInteract Unit (RoutedNetR (List Bool) (Option (List Bool)))) => True)
        (fun _ _ => 1 / 2) :=
  not_malleableDuplex_integrity_succWithin_lt evenWordDom 0 [true, false] ∅ [] 0 ()
    (by simp) (by decide) (by decide) trivial (by norm_num)

end CslibFrontierTests.Crypto.ConcreteUcDuplexChannel
