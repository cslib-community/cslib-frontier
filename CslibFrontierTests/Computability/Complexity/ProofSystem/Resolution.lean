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

Exercises `ResLine`, `ProofCert`, `checkCert`, `evalCert`, `proofSystem`,
`isProof_of_checkCert`, `exists_checkCert_of_isProof`, `proofSystem_hasPolyTimeInterpolation`,
`proofSystem_hasFeasibleInterpolation`, and `proofSystem_hasPolyTimeRestriction`.
-/

namespace CslibFrontierTests.ProofSystemResolution

open Cslib.Logic.PL Cslib.Logic.PL.Resolution

example :
    checkCert
      ⟨[[(0, true)], [(0, false)]],
        [⟨[(0, true)], none⟩, ⟨[(0, false)], none⟩, ⟨[], some ((0, 1), 0)⟩]⟩ = true := by
  decide

example :
    checkCert ⟨[[(0, true)], [(0, false)]], [⟨[(0, true)], none⟩, ⟨[(0, false)], none⟩]⟩ = false ∧
    checkCert ⟨[[(0, true)], [(0, false)]], [⟨[], some ((0, 0), 0)⟩]⟩ = false ∧
    checkCert ⟨[[(0, true)]], [⟨[], none⟩]⟩ = false := by
  decide

example :
    let validCert : ProofCert :=
      ⟨[[(0, true)], [(0, false)]],
        [⟨[(0, true)], none⟩, ⟨[(0, false)], none⟩, ⟨[], some ((0, 1), 0)⟩]⟩
    let badCert : ProofCert :=
      ⟨[[(0, true)], [(0, false)]], [⟨[], some ((0, 0), 0)⟩]⟩
    proofSystem (encProofCert validCert) = [[(0, true)], [(0, false)]] ∧
    proofSystem (encProofCert badCert) = [[]] := by
  intro validCert badCert
  have hv : checkCert validCert = true := by decide
  have hf : checkCert badCert = false := by decide
  simp only [proofSystem_apply, proofCertDecoder.decode_enc, evalCert, hv, hf, ↓reduceIte,
    Bool.false_eq_true, and_true]
  rfl

example :
    let cert : ProofCert :=
      ⟨[[(0, true)], [(0, false)]],
        [⟨[(0, true)], none⟩, ⟨[(0, false)], none⟩, ⟨[], some ((0, 1), 0)⟩]⟩
    cert.formula.IsProof (cert.lines.map ResLine.clause).reverse ∧
    [] ∈ (cert.lines.map ResLine.clause).reverse := by
  intro cert
  exact isProof_of_checkCert (cert := cert) (by decide)

example :
    let φ : CNF ℕ := [[(0, true)], [(0, false)]]
    ∃ lines : List ResLine,
      lines.map ResLine.clause = ([[], [(0, false)], [(0, true)]] : List (Clause ℕ)).reverse ∧
      checkCert ⟨φ, lines⟩ = true := by
  intro φ
  have h1 : φ.IsProof [[(0, true)]] :=
    CNF.IsProof.nil.mem (by simp [φ])
  have h2 : φ.IsProof [[(0, false)], [(0, true)]] :=
    h1.mem (by simp [φ])
  have h3 : φ.IsProof [[], [(0, false)], [(0, true)]] := by
    have hres := h2.resolvent (c₁ := [(0, true)]) (c₂ := [(0, false)]) 0
      (by simp) (by simp) (by simp) (by simp)
    simpa [Clause.resolvent] using hres
  exact exists_checkCert_of_isProof h3 (by simp)

example :
    proofSystem.HasPolyTimeInterpolation ∧
    proofSystem.HasFeasibleInterpolation ∧
    proofSystem.HasPolyTimeRestriction :=
  ⟨proofSystem_hasPolyTimeInterpolation,
   proofSystem_hasFeasibleInterpolation,
   proofSystem_hasPolyTimeRestriction⟩

end CslibFrontierTests.ProofSystemResolution
