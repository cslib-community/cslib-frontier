/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.BPP.TargetedHSGRefutation

/-!
# Tests for `Classes.BPP.TargetedHSGRefutation`

Strict `module` client checks exercising the Chen–Tell–Williams three-way equivalence,
concrete targeted-HSG / witness-refuter witnesses and non-witnesses on non-trivial random-bit
predicates, and infinitely-often targeted-HSG derandomization.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.TargetedHSGRefutation

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Concrete targeted-HSG, witness-refuter, and non-witness checks -/

/-- On a 1-random-bit predicate accepting iff the first random bit is `true` (exact `1 / 2`
acceptance density on every input), `[[true]]` is a targeted HSG (and hence frequently targeted),
while `[[false]]` is not. -/
example :
    let V : List Bool × List Bool → Bool := fun p => p.2.headD false
    IsTargetedHSG (Polynomial.C 1) V (fun _ => [[true]]) ∧
      IsFrequentlyTargetedHSG (Polynomial.C 1) V (fun _ => [[true]]) ∧
      ¬ IsTargetedHSG (Polynomial.C 1) V (fun _ => [[false]]) := by
  intro V
  have hhit : IsTargetedHSG (Polynomial.C 1) V (fun _ => [[true]]) :=
    ⟨ComputableInPolyTime.const [[true]], fun _ r hr => by simp_all,
      fun _ _ => ⟨[true], by simp, rfl⟩⟩
  refine ⟨hhit, hhit.isFrequentlyTargetedHSG, ?_⟩
  rintro ⟨_, _, h⟩
  have hacc : acceptCount V [] 1 = 1 := by decide
  obtain ⟨r, hr, hV⟩ := h [] (by simp [hacc])
  simp only [List.mem_singleton] at hr
  subst hr
  simp [V] at hV

/-- On the same 1-random-bit predicate, outputting `[true]` is a valid witness refuter, whereas
outputting `[false]` fails to refute. -/
example :
    let V : List Bool × List Bool → Bool := fun p => p.2.headD false
    IsWitnessRefuter (Polynomial.C 1) V (fun _ => [true]) ∧
      ¬ IsWitnessRefuter (Polynomial.C 1) V (fun _ => [false]) := by
  intro V
  refine ⟨⟨ComputableInPolyTime.const [true], fun _ _ => ⟨by simp, rfl⟩⟩, ?_⟩
  rintro ⟨_, href⟩
  have hacc : acceptCount V [] 1 = 1 := by decide
  obtain ⟨_, hV⟩ := href [] (by simp [hacc])
  simp [V] at hV

/-! ### Main equivalence and infinitely-often endpoints -/

example (h : PromiseBPP encBits ⊆ PromiseP encBits) :
    SingleWitnessRefuterExists ∧ TargetedHSGExists ∧ BPP encBits = P encBits ∧
      PromiseRP encBits ⊆ PromiseP encBits := by
  have hRef := singleWitnessRefuterExists_of_PromiseBPP_subset_PromiseP h
  have hHSG := targetedHSGExists_of_singleWitnessRefuterExists hRef
  exact ⟨hRef, hHSG, BPP_eq_P_of_targetedHSGExists hHSG,
    PromiseRP_subset_PromiseP_of_targetedHSGExists hHSG⟩

example : (PromiseBPP encBits ⊆ PromiseP encBits ↔ TargetedHSGExists) ∧
    (TargetedHSGExists ↔ SingleWitnessRefuterExists) :=
  PromiseBPP_subset_PromiseP_iff_targetedHSG_iff_refutation

example (h : FrequentlyTargetedHSGExists) :
    (∅ : Set (List Bool)) ∈ InfinitelyOften encBits (P encBits) := by
  have hempty : (∅ : Set (List Bool)) ∈ RP encBits :=
    ⟨0, fun _ => false, ComputableInPolyTime.const false, fun _ => by simp⟩
  exact RP_subset_InfinitelyOften_P_of_isFrequentlyTargetedHSG h hempty

end CslibFrontierTests.Computability.Complexity.Classes.BPP.TargetedHSGRefutation
