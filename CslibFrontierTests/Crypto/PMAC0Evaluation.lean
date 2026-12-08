/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Primitives.PRF.PMAC0.Evaluation

set_option linter.privateModule false

/-!
# Tests for the deterministic PMAC0 evaluator

The first block receives one copy of the mask key. The valid example also caps the
outer reply to the scheduled width. The invalid example rejects a partial block.
-/

namespace Cslib.Crypto.PRF.Tests

example :
    pmac0WordEval (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 1) (fun _ => 1)
      (fun _ word => [word.headD false]) (fun _ digest => digest ++ [false])
      ⟨0, [true], [], [], [false, true, true]⟩ = [true] := by decide

example :
    pmac0WordEval (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 1) (fun _ => 1)
      (fun _ _ => [true]) (fun _ digest => digest)
      ⟨0, [true], [], [], [true]⟩ = [] := by decide

end Cslib.Crypto.PRF.Tests
