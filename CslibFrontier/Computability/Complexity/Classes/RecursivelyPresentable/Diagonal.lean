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
import CslibFrontier.Tactic.PolyTime

/-!
# Undelayed diagonalization out of recursively presentable classes

A recursively presentable class (`Cslib.Complexity.RecursivelyPresentable`) over any type with a
computable surjective unary projection omits a decidable set (`Turing.MultiTapeTM.IsDecidable`),
by ordinary undelayed diagonalization: `a` is placed in `D` iff the `idx a`-th language rejects
`a`. For bit words `idx := List.length` applies. As every member of a recursively presentable
class is decidable, `R` (the class of decidable bit-string languages) is itself not recursively
presentable.

Combined with `Cslib.Complexity.recursivelyPresentable_polyTimeReducible_le`, this yields: for
every decidable `B` there is a decidable `D` with `¬ D ≤ₘᵖ B`, so `R` has no `≤ₘᵖ`-complete
bit-string language (and likewise for any reduction at least as restrictive, such as logspace or
first-order reductions in `CslibFrontier.Computability.Complexity.Reduction.FirstOrderString`).
In contrast, every decidable set mapping-reduces to every nontrivial set
(`Turing.MultiTapeTM.IsDecidable.mappingReducible_of_notMem_mem`): diagonalization succeeds for
`≤ₘᵖ` because bounded-resource or clocked reductions admit a uniformly total effective
enumeration (`Ladner.transducerIndexed`), whereas arbitrary total computable reductions do not.

This standard folklore argument is strictly simpler than Schöning's delayed diagonalization
(`CslibFrontier.Computability.Complexity.Classes.UniformDiagonalization`), which keeps the
constructed diagonal set inside `B`'s lower cone or `NP`. Here `D` is only required to be
decidable and typically has higher (unbounded, `B`-dependent) time complexity than `B`.

## Main results

* `Cslib.Complexity.RecursivelyPresentable.isDecidable_of_mem`: members are decidable.
* `Cslib.Complexity.RecursivelyPresentable.exists_isDecidable_notMem_of_surjective`,
  `Cslib.Complexity.RecursivelyPresentable.exists_isDecidable_notMem`: diagonalization out of a
  presented class, specialized to `encBits`.
* `Cslib.Complexity.not_recursivelyPresentable_isDecidable`: `R` is not recursively presentable.
* `Cslib.Complexity.exists_isDecidable_not_polyTimeReducible`: lower `≤ₘᵖ`-cones of decidable
  bit-string problems omit some decidable problem.
* `Turing.MultiTapeTM.IsDecidable.mappingReducible_of_notMem_mem`: decidable sets `≤ₘ`-reduce to
  any nontrivial target.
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

/-- **Diagonalization out of a recursively presentable class.** Given a computable surjection
`idx : α → ℕ`, `{a | F (idx a, a) = false}` is decidable and disagrees with slice `i` at a
preimage of `i`. -/
theorem RecursivelyPresentable.exists_isDecidable_notMem_of_surjective {α : Type}
    {enc : α ↪ List Bool} {C : Set (Set α)} (hC : RecursivelyPresentable enc C)
    {idx : α → ℕ} (hidx : IsComputable idx enc encUnary) (hs : Function.Surjective idx) :
    ∃ D : Set α, IsDecidable D enc ∧ D ∉ C := by
  obtain ⟨F, hF, rfl⟩ := hC
  have hp : IsComputable (fun a : α => (idx a, a)) enc (encProd encUnary enc) :=
    hidx.prod (isComputable_id enc)
  refine ⟨{a | F (idx a, a) = false}, isDecidable_iff.mpr ⟨fun a => !F (idx a, a),
    (IsComputable.of_finite (encIn := encBool) (encMid := encBool) Bool.not).comp (hF.comp hp),
    fun a => by simp⟩, ?_⟩
  rintro ⟨i, hi⟩
  obtain ⟨a, rfl⟩ := hs i
  have := Set.ext_iff.mp hi a
  simp at this

/-- **Every recursively presentable class on bit words omits a decidable language**,
diagonalizing on `List.length`. -/
theorem RecursivelyPresentable.exists_isDecidable_notMem {C : Set (Set (List Bool))}
    (hC : RecursivelyPresentable encBits C) :
    ∃ D : Set (List Bool), IsDecidable D encBits ∧ D ∉ C :=
  hC.exists_isDecidable_notMem_of_surjective
    (show ComputableInPolyTime List.length encBits encUnary by fun_prop).isComputable
    fun i => ⟨List.replicate i false, List.length_replicate⟩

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

namespace Turing.MultiTapeTM

/-- **Every nontrivial target is hard for decidable sets under computable mapping reductions**:
run the decider for `A` and output `b₁ ∈ B` on acceptance and `b₀ ∉ B` on rejection. This fails
for `≤ₘᵖ` or `≤_fo` because `A`'s decider has no polynomial or first-order bound depending only
on `B`. -/
theorem IsDecidable.mappingReducible_of_notMem_mem {α β : Type*} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} (hA : IsDecidable A encA) {B : Set β}
    {b₀ b₁ : β} (hb₀ : b₀ ∉ B) (hb₁ : b₁ ∈ B) :
    MappingReducible encA encB A B := by
  obtain ⟨f, hf, hAf⟩ := hA.exists_isComputable
  refine ⟨fun a => if f a then b₁ else b₀,
    (IsComputable.of_finite (encIn := encBool) (encMid := encB)
      fun b : Bool => if b then b₁ else b₀).comp hf, fun a => (hAf a).trans ?_⟩
  cases hfa : f a with
  | false => simp [hfa, hb₀]
  | true => simp [hfa, hb₁]

end Turing.MultiTapeTM
