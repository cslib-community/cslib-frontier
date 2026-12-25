/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Reduction.Mitoticity.Splitting

/-!
# Tests for polynomial-time many-one mitoticity and NP-complete splitting

Exercises both passing witnesses and sharp boundary obstructions for
`CslibFrontier.Computability.Complexity.Reduction.Mitoticity` and
`CslibFrontier.Computability.Complexity.Reduction.Mitoticity.Splitting`:

* Concrete non-degenerate `P` language `headTrueSet` illustrating the equivalence
  `PolyTimeManyOneAutoreducible ↔ PolyTimeManyOneMitotic`.
* Boundary obstructions: `Set.univ` is many-one autoreducible over `List Bool` yet not mitotic
  (witnessing sharpness of `Aᶜ.Nonempty`), and `{[]}` is neither autoreducible nor mitotic.
* Concrete unconditional splitting of `SAT` and `ThreeSAT` via `P`-separators.
-/

public section

namespace CslibFrontierTests.Mitoticity

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Concrete language of bit strings starting with `true`. -/
def headTrueSet : Set (List Bool) :=
  {w : List Bool | w.headD false = true}

private theorem headTrueSet_mem_P : headTrueSet ∈ P encBits :=
  ⟨fun w => w.headD false, by fun_prop, fun _ => Iff.rfl⟩

/-- Concrete non-degenerate language in `P` satisfying the `m`-autoreducible `↔` `m`-mitotic
equivalence. -/
theorem headTrueSet_autoreducible_and_mitotic :
    PolyTimeManyOneAutoreducible encBits headTrueSet ∧
    PolyTimeManyOneMitotic encBits headTrueSet := by
  have hauto : PolyTimeManyOneAutoreducible encBits headTrueSet :=
    PolyTimeManyOneAutoreducible.of_two_mem_two_notMem headTrueSet_mem_P
      (y₀ := [true]) (y₁ := [true, false]) rfl rfl (by decide)
      (n₀ := []) (n₁ := [false]) (fun h => by cases h) (fun h => by cases h) (by decide)
  exact ⟨hauto, (polyTimeManyOneAutoreducible_iff_polyTimeManyOneMitotic
    (n₀ := []) (n₁ := [false]) (fun h => by cases h) (fun h => by cases h) (by decide)).mp hauto⟩

/-- Boundary witness 1: `Set.univ` over `List Bool` is polynomial-time many-one autoreducible
yet strictly not polynomial-time many-one mitotic, witnessing sharpness of `Aᶜ.Nonempty`. -/
theorem univ_autoreducible_not_mitotic :
    PolyTimeManyOneAutoreducible encBits (Set.univ : Set (List Bool)) ∧
    ¬ PolyTimeManyOneMitotic encBits (Set.univ : Set (List Bool)) := by
  refine ⟨⟨fun w => false :: w, ⟨by fun_prop, fun w h => ?_⟩, fun _ => Iff.rfl⟩,
    not_polyTimeManyOneMitotic_univ⟩
  have := congrArg List.length h
  simp at this

/-- Boundary witness 2: the singleton `{[]}` is neither autoreducible nor mitotic. -/
theorem singleton_not_autoreducible_not_mitotic :
    ¬ PolyTimeManyOneAutoreducible encBits ({[]} : Set (List Bool)) ∧
    ¬ PolyTimeManyOneMitotic encBits ({[]} : Set (List Bool)) :=
  ⟨not_polyTimeManyOneAutoreducible_singleton [], not_polyTimeManyOneMitotic_singleton []⟩

/-- Concrete unconditional autoreducibility, mitoticity, and `P`-separable splitting of `SAT` and
`ThreeSAT`. -/
theorem SAT_and_ThreeSAT_split :
    PolyTimeManyOneAutoreducible encCNF SAT ∧
    PolyTimeManyOneMitotic encCNF SAT ∧
    (∃ S ∈ P encCNF, NPComplete encCNF (SAT ∩ S) ∧ NPComplete encCNF (SAT \ S)) ∧
    (∃ S ∈ P encCNF, NPComplete encCNF (ThreeSAT ∩ S) ∧ NPComplete encCNF (ThreeSAT \ S)) :=
  ⟨SAT_polyTimeManyOneAutoreducible, SAT_polyTimeManyOneMitotic,
    SAT_exists_split_NPComplete, ThreeSAT_exists_split_NPComplete⟩

end CslibFrontierTests.Mitoticity
