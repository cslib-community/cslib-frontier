/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Problems.MinCC.Reduction

/-!
# Tests for MinCC reduction construction and dimension bounds

Concrete YES and NO witnesses for `reducedMatrix` and `ecomplexityFun_reducedMatrix_le_iff`.
-/

namespace CslibFrontierTests.Computability.Complexity.Problems.MinCC.Reduction

open Cslib.Communication Cslib.Complexity.MinCC

/-- Concrete YES and NO witnesses for the single-edge graph `K₂` (`n = 2`, `E = [(0, 1)]`):
vertex cover budget `k = 1` gives `ecomplexityFun (reducedMatrix 2 [(0, 1)] 1) ≤ reducedDepth 2 1`,
whereas `k = 0` strictly exceeds `reducedDepth 2 1`. -/
example :
    reducedMatrix 1 [] 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = true ∧
    Protocol.ecomplexityFun (reducedMatrix 2 [(0, 1)] 1) ≤ reducedDepth 2 1 ∧
    ¬ Protocol.ecomplexityFun (reducedMatrix 2 [(0, 1)] 0) ≤ reducedDepth 2 1 := by
  have hE : ValidEdgeList 2 [(0, 1)] := ⟨by decide, fun e he => by
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨by decide, by decide⟩⟩
  refine ⟨rfl, ?_, ?_⟩
  · exact (ecomplexityFun_reducedMatrix_le_iff (by decide) (by decide) hE).2
      ⟨{0}, fun v hv => by simp at hv; omega, by decide, fun e he => by simp at he; simp [he]⟩
  · intro hle
    obtain ⟨C, _, hcard, hcov⟩ :=
      (ecomplexityFun_reducedMatrix_le_iff (by decide) (by decide) hE).1 hle
    have hCe : C = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    have h := hcov (0, 1) (by simp)
    simp [hCe] at h

end CslibFrontierTests.Computability.Complexity.Problems.MinCC.Reduction
