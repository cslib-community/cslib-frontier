/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.Assurance

/-! Witnesses for the assurances of Egidy, Glaßer and Pleyer at the initial triple `(0^7, ∅, ∅)`:
with `ϱ = ∅` no codeword is required, so every word depends only on itself, and the assurance of
the empty word is the oracle defined only there, answering *no*. -/

public section

namespace CslibFrontierTests.EgidyGlasserPleyerAssurance

open Cslib.Complexity Cslib.Complexity.EgidyGlasserPleyer

theorem not_mem_requiredCodewords_initialTriple (u : List Bool) :
    u ∉ requiredCodewords initialTriple.rho := fun ⟨_, _, _, _, h, _⟩ => Part.notMem_none _ h

/-- At the initial triple every word reaches only itself (Claim 45). -/
example (p : PathSelector initialOracle initialTriple.rho) (u : List Bool) : p.reach u = {u} :=
  p.reach_eq_singleton (not_mem_requiredCodewords_initialTriple u)

/-- The assurance of the empty word at the initial triple is the oracle defined only on the empty
word, answering *no*. -/
example : (fun v => if v = [] then some false else none : PartialOracle) ∈
    assurances initialTriple [] := by
  have hu : [] ∈ initialTriple.oracle.dom := by simp [initialTriple, initialOracle]
  rw [assurances, ite_eq_left hu]
  obtain ⟨p⟩ := valid_initialTriple.nonempty_pathSelector
  refine ⟨p, ?_, fun v hv => ?_⟩
  · rw [p.reach_eq_singleton (not_mem_requiredCodewords_initialTriple [])]
    ext v
    by_cases hv : v = [] <;> simp [hv]
  · have : v = [] := by by_contra h; simp [h] at hv
    subst this
    decide

end CslibFrontierTests.EgidyGlasserPleyerAssurance
