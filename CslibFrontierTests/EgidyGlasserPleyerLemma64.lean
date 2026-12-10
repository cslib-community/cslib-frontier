/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.Lemma64

/-! Witnesses for Lemma 64 of Egidy, Glaßer and Pleyer: its hypotheses hold at the initial triple
`(0^7, ∅, ∅)`, which is safe (Claim 31) and has `dom Δ = ∅`, so the first transducer can be
diagonalized against; and two partial oracles defined on disjoint words do not conflict. -/

public section

namespace CslibFrontierTests.EgidyGlasserPleyerLemma64

open Cslib.Complexity Cslib.Complexity.EgidyGlasserPleyer

/-- Lemma 64 applies to the initial triple and `j = 1`. -/
example : ∃ (w' : PartialOracle) (d : ℕ), initialTriple.oracle.Extends w' ∧
    ({ oracle := w', rho := initialTriple.rho,
       delta := Function.update initialTriple.delta 1 (Part.some d) } : Triple).Safe :=
  safe_initialTriple.exists_safe_update_delta le_rfl (by simp [initialTriple])

/-- Partial oracles defined on different words do not conflict; ones answering the same word
differently do. -/
example : ¬Lemma64.conflictGraph.Adj (fun v => if v = [] then some true else none)
      (fun v => if v = [true] then some false else none) ∧
    Lemma64.conflictGraph.Adj (fun v => if v = [] then some true else none)
      (fun v => if v = [] then some false else none) := by
  refine ⟨fun h => Lemma64.conflictGraph_adj.1 h fun v hv => ?_,
    Lemma64.conflictGraph_adj.2 fun h => ?_⟩
  · simp only [Set.mem_inter_iff, PartialOracle.mem_dom] at hv
    by_cases h₁ : v = [] <;> by_cases h₂ : v = [true] <;> simp_all
  · simpa using h (show [] ∈ _ by simp)

end CslibFrontierTests.EgidyGlasserPleyerLemma64
