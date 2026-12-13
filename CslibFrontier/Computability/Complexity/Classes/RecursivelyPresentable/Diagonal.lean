/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair

/-!
# Undelayed diagonalization out of recursively presentable classes

A recursively presentable class (`Cslib.Complexity.RecursivelyPresentable`) on bit words omits a
decidable set (`Turing.MultiTapeTM.IsDecidable`) that disagrees with every member of the class on
arbitrarily long words, by ordinary undelayed diagonalization with an extra parameter: `w` is
placed in `D` iff the `w.length.unpair.1`-th language rejects `w`. Every member of a recursively
presentable class is decidable, so every such class is a strict subclass of `R` (the class of
decidable bit-string languages), and `R` is itself not recursively presentable.

Combined with `Cslib.Complexity.recursivelyPresentable_polyTimeReducible_le`, this yields: for
every decidable `B` there is a decidable `D` with `¬ D ≤ₘᵖ B`, so `R` has no `≤ₘᵖ`-complete
bit-string language (and likewise for any reduction at least as restrictive, such as logspace or
first-order reductions in `CslibFrontier.Computability.Complexity.Reduction.FirstOrderString`).
In contrast, every decidable set mapping-reduces to every nontrivial set
(`Turing.MultiTapeTM.IsDecidable.mappingReducible_of_mem_notMem`): diagonalization succeeds for
`≤ₘᵖ` because bounded-resource or clocked reductions admit a uniformly total effective
enumeration (`Ladner.transducerIndexed`), whereas arbitrary total computable reductions do not.

This standard folklore argument is strictly simpler than Schöning's delayed diagonalization
(`CslibFrontier.Computability.Complexity.Classes.UniformDiagonalization`), which keeps the
constructed diagonal set inside `B`'s lower cone or `NP`. Here `D` is only required to be
decidable and typically has higher (unbounded, `B`-dependent) time complexity than `B`.

## Main results

* `Cslib.Complexity.RecursivelyPresentable.isDecidable_of_mem`: members are decidable.
* `Cslib.Complexity.RecursivelyPresentable.exists_isDecidable_forall_exists_not_iff`,
  `Cslib.Complexity.RecursivelyPresentable.exists_isDecidable_notMem`: cofinal and standard
  diagonalization out of a presented bit-word class.
* `Cslib.Complexity.not_recursivelyPresentable_isDecidable`: `R` is not recursively presentable.
* `Cslib.Complexity.exists_isDecidable_not_polyTimeReducible`: lower `≤ₘᵖ`-cones of decidable
  bit-string problems omit some decidable problem.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Every member of a recursively presentable class is decidable, by hardwiring the index. -/
theorem RecursivelyPresentable.isDecidable_of_mem {α : Type} {enc : α ↪ List Bool}
    {C : Set (Set α)} (hC : RecursivelyPresentable enc C) {L : Set α} (hL : L ∈ C) :
    IsDecidable L enc := by
  obtain ⟨F, hF, rfl⟩ := hC
  obtain ⟨i, rfl⟩ := hL
  have hp : IsComputable (fun a : α => (i, a)) enc (encProd encUnary enc) :=
    (ComputableInPolyTime.const (encIn := enc) (encOut := encUnary) i).isComputable.prod
      (isComputable_id enc)
  exact isDecidable_iff.mpr ⟨fun a => F (i, a), hF.comp hp, fun _ => Iff.rfl⟩

/-- **Cofinal diagonalization out of a presented bit-word class.** `{w | F (|w|.unpair.1, w) =
false}` is decidable and disagrees with slice `i` at length `Nat.pair i n₀ ≥ n₀`. This is useful
when `C` is not closed under finite variations but eventual disagreement is needed. -/
theorem RecursivelyPresentable.exists_isDecidable_forall_exists_not_iff
    {C : Set (Set (List Bool))} (hC : RecursivelyPresentable encBits C) :
    ∃ D : Set (List Bool), IsDecidable D encBits ∧
      ∀ L ∈ C, ∀ n₀ : ℕ, ∃ w : List Bool, n₀ ≤ w.length ∧ ¬(w ∈ D ↔ w ∈ L) := by
  obtain ⟨F, hF, rfl⟩ := hC
  have hp : ComputableInPolyTime (fun w : List Bool => (w.length.unpair.1, w))
      encBits (encProd encUnary encBits) :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.unary_unpair.comp .length_bits)).prod ComputableInPolyTime.id'
  refine ⟨{w | F (w.length.unpair.1, w) = false},
    isDecidable_iff.mpr ⟨fun w => !F (w.length.unpair.1, w),
      (IsComputable.of_finite (encIn := encBool) (encMid := encBool) Bool.not).comp
        (hF.comp hp.isComputable), fun w => by simp⟩, ?_⟩
  rintro _ ⟨i, rfl⟩ n₀
  exact ⟨List.replicate (Nat.pair i n₀) false,
    List.length_replicate.symm ▸ Nat.right_le_pair i n₀, by simp [Nat.unpair_pair]⟩

/-- **Every recursively presentable class on bit words omits a decidable language.** -/
theorem RecursivelyPresentable.exists_isDecidable_notMem {C : Set (Set (List Bool))}
    (hC : RecursivelyPresentable encBits C) :
    ∃ D : Set (List Bool), IsDecidable D encBits ∧ D ∉ C := by
  obtain ⟨D, hD, hcof⟩ := hC.exists_isDecidable_forall_exists_not_iff
  exact ⟨D, hD, fun hDC => let ⟨_, _, hne⟩ := hcof D hDC 0
    hne Iff.rfl⟩

/-- The class `R` of all decidable bit-string languages is not recursively presentable. -/
theorem not_recursivelyPresentable_isDecidable :
    ¬RecursivelyPresentable encBits {L : Set (List Bool) | IsDecidable L encBits} :=
  fun h => let ⟨_, hd, hnd⟩ := h.exists_isDecidable_notMem
    hnd hd

/-- **No decidable bit-string language is `≤ₘᵖ`-hard for `R`**: for every decidable `B` there is a
decidable `D` that does not `≤ₘᵖ`-reduce to `B`. -/
theorem exists_isDecidable_not_polyTimeReducible {B : Set (List Bool)}
    (hB : IsDecidable B encBits) :
    ∃ D : Set (List Bool), IsDecidable D encBits ∧
      ¬PolyTimeReducible encBits encBits D B :=
  (recursivelyPresentable_polyTimeReducible_le hB).exists_isDecidable_notMem

end Cslib.Complexity
