/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.AaronsonKuperberg

/-!
# Tests for `AaronsonKuperberg`

Concrete checks for the Aaronson-Kuperberg two-sided unitary-oracle relativization barrier.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.AaronsonKuperberg

open Cslib.Quantum
open Cslib.Complexity
open Turing.MultiTapeTM

/-- The two sides of the Aaronson–Kuperberg barrier witness strictly distinct unitary oracles:
one collapsing `QMA^U₁ = BQP^U₁ = PSPACE` (containing `encQBF '' TQBF`) and another supporting a
language in `QMA^U₂ \ QCMA^U₂`. -/
example :
    ∃ (U₁ U₂ : UnitaryOracle) (L : Set (List Bool)),
      U₁ ≠ U₂ ∧
      encQBF '' TQBF ∈ QMAWithUnitaryOracle U₁ encBits ∧
      encQBF '' TQBF ∈ BQPWithUnitaryOracle U₁ encBits ∧
      L ∈ QMAWithUnitaryOracle U₂ encBits ∧
      L ∉ QCMAWithUnitaryOracle U₂ encBits := by
  obtain ⟨⟨U₁, hQeq, hCeq, hBeq⟩, ⟨U₂, hsub, hnot⟩⟩ := aaronson_kuperberg_unitary_oracle_barrier
  have hne : U₁ ≠ U₂ := by
    rintro rfl
    exact hnot hQeq.subset
  have hL : ∃ L, L ∈ QMAWithUnitaryOracle U₂ encBits ∧ L ∉ QCMAWithUnitaryOracle U₂ encBits := by
    by_contra hall
    push Not at hall
    exact hnot hall
  obtain ⟨L, hLq, hLc⟩ := hL
  refine ⟨U₁, U₂, L, hne, ?_, ?_, hLq, hLc⟩
  · rw [hQeq, hCeq, hBeq]
    exact image_TQBF_mem_PSPACE
  · rw [hBeq]
    exact image_TQBF_mem_PSPACE

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.AaronsonKuperberg
