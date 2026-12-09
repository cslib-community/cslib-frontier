/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Communication.NIH.MultiPartyProtocol

set_option linter.privateModule false

/-!
# Tests for Multiparty Number-in-Hand Protocols

Exercises protocol definitions and helpers on concrete instances.
-/

namespace Cslib.Communication.NIH.Tests

def sampleProtocol : Protocol (fun (_ : Fin 2) => Bool) Bool :=
  Protocol.speak 0 (fun b => b) (Protocol.output false) (Protocol.output true)

example : sampleProtocol.run (fun _ => true) = true := rfl

example : sampleProtocol.depth = 1 := rfl

end Cslib.Communication.NIH.Tests
