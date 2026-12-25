/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable
import CslibFrontier.Computability.Complexity.Classes.Immune.Construction
import CslibFrontier.Computability.Complexity.Classes.Immune.CoreDensity
import CslibFrontier.Computability.Complexity.Classes.Immune.PolySpaceCore
import CslibFrontier.Computability.Complexity.Classes.Immune.RecursiveCore
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Tests for `PSPACE` complexity cores and core density (`APT`)

Concrete positive, negative, and boundary witnesses covering:

* `PSPACE`-cores: problems in `P` and `TQBF ∈ PSPACE` have only finite `PSPACE`-cores, while
  `EXPSPACE \ PSPACE` contains a problem with an infinite decidable proper `PSPACE`-core.
* Orponen–Schöning core density (`APT`): `evenLength ∈ P ⊆ APT` has maximal core `∅`;
  `P ⊊ APT` via a tally witness in `EXP ∩ TALLY ∩ APT \ P` which has an infinite decidable
  `P`-core yet every `P`-core of it is sparse; `TQBF` is paddable (round-tripping concrete
  payloads through `TQBF.pad` / `TQBF.unpad`) and is not `P`-immune; and `BiImmune.language`
  has maximal `P`-core `Set.univ`.
-/

set_option linter.privateModule false

open Cslib Cslib.Complexity Cslib.Logic.PL Turing Turing.MultiTapeTM

namespace CslibFrontierTests.Computability.Complexity.Classes.ImmuneCores

private def evenLength : Set (List Bool) := {w | w.length % 2 = 0}

private theorem evenLength_mem_P : evenLength ∈ P encBits :=
  ⟨fun w => decide (w.length % 2 = 0), by fun_prop, fun _ => by simp [evenLength]⟩

/-- Negative/boundary witnesses for `P` and `PSPACE`: `evenLength ∈ P ⊆ PSPACE` has only finite
polynomial-space cores and maximal `P`-core `∅`, and `TQBF ∈ PSPACE` likewise has only finite
polynomial-space cores. -/
example (X : Set (List Bool)) (hX : IsPolySpaceCore encBits evenLength X)
    (Y : Set (QBF ℕ)) (hY : IsPolySpaceCore encQBF TQBF Y) :
    X.Finite ∧ Y.Finite ∧ evenLength ∈ APT encBits ∧
      IsMaximalCore (P encBits) evenLength ∅ :=
  ⟨hX.finite_of_mem_PSPACE (P_subset_PSPACE evenLength_mem_P),
   hY.finite_of_mem_PSPACE TQBF_pspaceComplete.1,
   P_subset_APT evenLength_mem_P,
   isMaximalCore_empty_of_mem_P evenLength_mem_P⟩

/-- Unconditional positive witness for `PSPACE`-cores: `EXPSPACE \ PSPACE` contains a problem with
an infinite decidable proper `PSPACE`-complexity core, which is also a `P`-complexity core. -/
example : ∃ A ∈ EXPSPACE encBits, ∃ X ⊆ A, X.Infinite ∧ IsDecidable X encBits ∧
    IsPolySpaceCore encBits A X ∧ IsPolyTimeCore encBits A X := by
  obtain ⟨A, hA, X, hXA, hinf, hdec, hcore⟩ :=
    exists_mem_EXPSPACE_infinite_isDecidable_isPolySpaceCore
  exact ⟨A, hA, X, hXA, hinf, hdec, hcore, hcore.isPolyTimeCore (isDecidable_of_mem_EXPSPACE hA)⟩

/-- Separation witness `P ⊊ APT`: there is a decidable tally language in `EXP ∩ APT \ P` that
admits an infinite decidable proper `P`-core, yet every `P`-core of it is sparse. -/
example : ∃ A ∈ EXP encBits, A ∈ APT encBits ∧ A ∉ P encBits ∧
    (∃ X ⊆ A, X.Infinite ∧ IsDecidable X encBits ∧ IsPolyTimeCore encBits A X) ∧
    (∀ X, IsPolyTimeCore encBits A X → X ∈ SPARSE encBits) := by
  obtain ⟨A, hEXP, -, hAPT, hnotP⟩ := exists_mem_APT_notMem_P
  have hdec := isDecidable_of_mem_EXP hEXP
  exact ⟨A, hEXP, hAPT, hnotP,
    exists_infinite_isDecidable_isPolyTimeCore hdec hnotP,
    (mem_APT_iff_forall_isPolyTimeCore_mem_SPARSE hdec).mp hAPT⟩

/-- Concrete boundary checks for `TQBF` paddability and non-immunity: padding preserves membership
in `TQBF`, `TQBF.unpad` recovers arbitrary payloads (including empty and mixed bit strings), and
`TQBF` is not `P`-immune. -/
example :
    TQBF.unpad (TQBF.pad QBF.top []) = [] ∧
    TQBF.unpad (TQBF.pad QBF.bot [true, false, true]) = [true, false, true] ∧
    TQBF.pad QBF.top [false, true] ∈ TQBF ∧
    TQBF.pad QBF.bot [false, true] ∉ TQBF ∧
    ¬ IsImmune (P encQBF) TQBF :=
  ⟨TQBF.unpad_pad QBF.top [],
   TQBF.unpad_pad QBF.bot [true, false, true],
   (TQBF.pad_mem_TQBF_iff QBF.top [false, true]).mpr top_mem_TQBF,
   mt (TQBF.pad_mem_TQBF_iff QBF.bot [false, true]).mp bot_notMem_TQBF,
   TQBF_paddable.not_isImmune_P ⟨QBF.top, top_mem_TQBF⟩⟩

/-- Concrete maximal-core witness: `BiImmune.language` has maximal `P`-core `Set.univ`, and
`evenLengthᶜ` lies in `APT`. -/
example : IsMaximalCore (P encBits) BiImmune.language Set.univ ∧ evenLengthᶜ ∈ APT encBits :=
  ⟨BiImmune.isBiImmune_language.isMaximalCore_univ, compl_mem_APT (P_subset_APT evenLength_mem_P)⟩

end CslibFrontierTests.Computability.Complexity.Classes.ImmuneCores
