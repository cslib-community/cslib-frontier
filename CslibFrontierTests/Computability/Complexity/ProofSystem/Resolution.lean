/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.ProofSystem.Resolution

/-!
# Tests for the canonical Cook–Reckhow Resolution proof system

Executable witnesses exercising `ResRule`, `ResLine`, `ProofCert`, `checkCert`, `evalCert`, and
`proofSystem` (both accepted certificates and `[[]]` fallback on invalid inputs).
-/

namespace CslibFrontierTests.ProofSystemResolution

open Cslib.Logic.PL Cslib.Logic.PL.Resolution

example :
    checkCert
      ⟨[[(0, true)], [(0, false)]],
        [⟨[(0, true)], none⟩, ⟨[(0, false)], none⟩, ⟨[], some ⟨0, 1, 0⟩⟩]⟩ = true := by
  decide

example :
    checkCert ⟨[[(0, true)], [(0, false)]], [⟨[(0, true)], none⟩, ⟨[(0, false)], none⟩]⟩ = false ∧
    checkCert ⟨[[(0, true)], [(0, false)]], [⟨[], some ⟨0, 0, 0⟩⟩]⟩ = false ∧
    checkCert ⟨[[(0, true)]], [⟨[], none⟩]⟩ = false := by
  decide

example :
    let validCert : ProofCert :=
      ⟨[[(0, true)], [(0, false)]],
        [⟨[(0, true)], none⟩, ⟨[(0, false)], none⟩, ⟨[], some ⟨0, 1, 0⟩⟩]⟩
    let badCert : ProofCert :=
      ⟨[[(0, true)], [(0, false)]], [⟨[], some ⟨0, 0, 0⟩⟩]⟩
    proofSystem (encProofCert validCert) = [[(0, true)], [(0, false)]] ∧
    proofSystem (encProofCert badCert) = [[]] := by
  intro validCert badCert
  have hv : checkCert validCert = true := by decide
  have hf : checkCert badCert = false := by decide
  simp only [proofSystem_apply, proofCertDecoder.decode_enc, evalCert, hv, hf, ↓reduceIte,
    Bool.false_eq_true, and_true]
  rfl

end CslibFrontierTests.ProofSystemResolution
