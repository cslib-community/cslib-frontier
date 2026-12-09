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

Strict `module` concrete witnesses exercising `AMWithOracle`: an explicit input-reading language
in `AMWithOracle A`, an oracle-dependent `NP^A` language (`unaryLengthLanguage A`) in
`AMWithOracle A`, empty-oracle recovery on that language, and a witness oracle separating
`coNPWithOracle` from `AMWithOracle`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.ArthurMerlin

open Cslib.Complexity _root_.Turing.MultiTapeTM

/-- Concrete input-reading language `{x | x.getD 0 false = true}` lies in `AMWithOracle A`
for every oracle `A` via both `NP^A ⊆ AM^A` and `BPP^A ⊆ AM^A`, and `unaryLengthLanguage A`
(which reads the oracle) lies in `AMWithOracle A`. -/
example (A : Set (List Bool)) :
    let L : Set (List Bool) := {x | x.getD 0 false = true}
    L ∈ AMWithOracle A encBits ∧
    unaryLengthLanguage A ∈ AMWithOracle A encBits := by
  intro L
  have hP : L ∈ P encBits := ⟨fun x => x.getD 0 false, by polytime, fun _ => Iff.rfl⟩
  exact ⟨BPPWithOracle_subset_AMWithOracle A encBits
      (PWithOracle_subset_BPPWithOracle A encBits (P_subset_PWithOracle A encBits hP)),
    NPWithOracle_subset_AMWithOracle A encBits (unaryLengthLanguage_mem_NPWithOracle A)⟩

/-- Concrete oracle-separation witness: `(unaryLengthLanguage A)ᶜ` belongs to `coNP^A` and
does not belong to `AM^A`, certifying `AMWithOracle A` is non-trivially bounded away from
`coNPWithOracle A` while `AMWithOracle ∅ = AM` recovers `L ∈ AM`. -/
example :
    (∀ L : Set (List Bool), L ∈ AMWithOracle ∅ encBits → L ∈ AM encBits) ∧
    ∃ A : Set (List Bool),
      (unaryLengthLanguage A)ᶜ ∈ coNPWithOracle A encBits ∧
      (unaryLengthLanguage A)ᶜ ∉ AMWithOracle A encBits := by
  obtain ⟨A, hA⟩ := exists_compl_unaryLengthLanguage_notMem_AMWithOracle
  exact ⟨fun L hL => by rwa [AMWithOracle_empty] at hL,
    A, compl_mem_coNPWithOracle.mpr (unaryLengthLanguage_mem_NPWithOracle A), hA⟩

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.ArthurMerlin
