/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the framed right-nested `encProd` layouts of the purely
-- private `enc_structure` encodings `encGreedyRoundIn` and
-- `PolyTimeChoiceGreedyInput.encScanStepIn` (on private structures `GreedyRoundIn` and
-- `PolyTimeChoiceGreedyInput.ScanStepIn`) in `PolyTime.PessimisticEstimator`.
import all CslibFrontier.Computability.PolyTime.PessimisticEstimator

/-!
# Encoding layout tests for `PolyTime.PessimisticEstimator`

Checked equalities verifying the framed right-nested `encProd` layouts of the purely private
`enc_structure` encodings `encGreedyRoundIn` and `PolyTimeChoiceGreedyInput.encScanStepIn` (for
`GreedyRoundIn` and `PolyTimeChoiceGreedyInput.ScanStepIn`), flattened from left-nested private
helper tuples without changing any public encoded words.
-/

namespace Cslib.Computability

open Turing.MultiTapeTM

example {I R S : Type} (encI : I ↪ List Bool) (encS : S ↪ List Bool) (encR : R ↪ List Bool)
    (x : I) (s : S) (r : R) :
    encGreedyRoundIn I R S encI encS encR ⟨x, s, r⟩ =
      encProd encI (encProd encS encR) (x, (s, r)) := rfl

example {I R A S M : Type} (encI : I ↪ List Bool) (encS : S ↪ List Bool) (encR : R ↪ List Bool)
    (encA : A ↪ List Bool) (encM : M ↪ List Bool) (p : GreedyRoundIn I R S)
    (best : Option (A × M)) (cand : A) :
    PolyTimeChoiceGreedyInput.encScanStepIn I R A S M encI encS encR encA encM ⟨p, best, cand⟩ =
      encProd (encGreedyRoundIn I R S encI encS encR)
        (encProd (encSilentOption (encProd encA encM)) encA) (p, (best, cand)) := rfl

end Cslib.Computability
