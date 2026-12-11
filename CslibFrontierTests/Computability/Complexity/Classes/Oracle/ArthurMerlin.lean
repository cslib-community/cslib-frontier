/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.ArthurMerlin
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.Oracle.ArthurMerlin`

Strict-`module` concrete witnesses exercising `AMWithOracle`: an explicit input-reading language
in `AMWithOracle A` and an oracle-dependent `NP^A` language (`unaryLengthLanguage A`) in
`AMWithOracle A`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.ArthurMerlin

open Cslib.Complexity _root_.Turing.MultiTapeTM

/-- Concrete input-reading language `{x | x.getD 0 false = true}` lies in `AMWithOracle A`
for every oracle `A` via `P ⊆ P^A ⊆ BPP^A ⊆ AM^A`, and `unaryLengthLanguage A` (which reads the
oracle) lies in `AMWithOracle A` via `NP^A ⊆ AM^A`. -/
example (A : Set (List Bool)) :
    let L : Set (List Bool) := {x | x.getD 0 false = true}
    L ∈ AMWithOracle A encBits ∧
    unaryLengthLanguage A ∈ AMWithOracle A encBits := by
  intro L
  have hP : L ∈ P encBits := ⟨fun x => x.getD 0 false, by polytime, fun _ => Iff.rfl⟩
  exact ⟨BPPWithOracle_subset_AMWithOracle A encBits
      (PWithOracle_subset_BPPWithOracle A encBits (P_subset_PWithOracle A encBits hP)),
    NPWithOracle_subset_AMWithOracle A encBits (unaryLengthLanguage_mem_NPWithOracle A)⟩

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.ArthurMerlin
