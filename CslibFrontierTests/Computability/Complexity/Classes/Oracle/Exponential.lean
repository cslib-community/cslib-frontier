/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential

/-!
# Tests for `EXPWithOracle` and `NEXPWithOracle`

Non-trivial input-reading, oracle-querying witnesses and class inclusions for `EXP^A` and `NEXP^A`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.Exponential

open Cslib.Complexity _root_.Turing.MultiTapeTM

/-- Concrete input-reading, oracle-querying witness: every oracle language `A` belongs to
`EXPWithOracle A encBits`. -/
example (A : Set (List Bool)) : A ∈ EXPWithOracle A encBits :=
  EWithOracle_subset_EXPWithOracle A encBits
    (PWithOracle_subset_EWithOracle A encBits (mem_PWithOracle_self A))

/-- Concrete input-reading, oracle-querying witness: every oracle language `A` belongs to
`NEXPWithOracle A encBits`. -/
example (A : Set (List Bool)) : A ∈ NEXPWithOracle A encBits :=
  EXPWithOracle_subset_NEXPWithOracle A encBits
    (EWithOracle_subset_EXPWithOracle A encBits
      (PWithOracle_subset_EWithOracle A encBits (mem_PWithOracle_self A)))

/-- `E^A ⊆ EXP^A ⊆ NEXP^A` composes cleanly on arbitrary encodings. -/
example {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) :
    EWithOracle A enc ⊆ NEXPWithOracle A enc :=
  (EWithOracle_subset_EXPWithOracle A enc).trans (EXPWithOracle_subset_NEXPWithOracle A enc)

/-- `NP^A ⊆ NEXP^A` lifts every oracle `A` via `mem_NPWithOracle_self` / `P_subset_NP`. -/
example (A : Set (List Bool)) : A ∈ NEXPWithOracle A encBits :=
  NPWithOracle_subset_NEXPWithOracle A encBits
    (PWithOracle_subset_NPWithOracle A encBits (mem_PWithOracle_self A))

/-- Unrelativized `EXP` and `NEXP` embed into `EXP^A` and `NEXP^A` for every oracle `A`. -/
example {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) {L : Set α} (hL : L ∈ EXP enc) :
    L ∈ NEXPWithOracle A enc :=
  EXPWithOracle_subset_NEXPWithOracle A enc (EXP_subset_EXPWithOracle A enc hL)

/-- Oracle substitution for `NEXPWithOracle`: if `O₁ ∈ P^{O₂}`, then `NEXP^{O₁} ⊆ NEXP^{O₂}`. -/
example {α : Type} {O₁ O₂ : Set (List Bool)} (hO₁ : O₁ ∈ PWithOracle O₂ encBits)
    (enc : α ↪ List Bool) : NEXPWithOracle O₁ enc ⊆ NEXPWithOracle O₂ enc :=
  NEXPWithOracle_subset_of_mem_PWithOracle hO₁ enc

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.Exponential
