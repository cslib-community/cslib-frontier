/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction

/-!
# Reductions from easy instances to nontrivial problems

Every problem in `P` polynomial-time reduces to every problem with a member and a nonmember:
decide membership, then output the member or the nonmember. So `P` lies below every nontrivial
problem in the polynomial-time many-one order, and under `P = NP` every nontrivial problem is
`NP`-hard. Likewise every decidable problem computable-mapping-reduces to every nontrivial
problem, so every nontrivial decidable language is `R`-complete under `≤ₘ`.

## Main results

* `Cslib.Complexity.polyTimeReducible_of_mem_P`: every problem in `P` reduces to every problem
  with a member and a nonmember.
* `Turing.MultiTapeTM.IsDecidable.mappingReducible_of_mem_notMem`: every decidable problem
  `≤ₘ`-reduces to every problem with a member and a nonmember.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Every problem in `P` reduces to every problem with a member `b₁` and a nonmember `b₀`:
decide membership and output `b₁` or `b₀`. -/
theorem polyTimeReducible_of_mem_P {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hA : A ∈ P encA) {b₁ b₀ : β} (h₁ : b₁ ∈ B) (h₀ : b₀ ∉ B) :
    PolyTimeReducible encA encB A B := by
  obtain ⟨f, hf, hfA⟩ := hA
  refine ⟨fun a => if f a then b₁ else b₀, hf.ite (.const b₁) (.const b₀), fun a => ?_⟩
  rw [hfA a]
  cases hfa : f a
  · simp only [hfa, Bool.false_eq_true, ↓reduceIte, h₀]
  · simp only [hfa, ↓reduceIte, h₁]

end Cslib.Complexity

namespace Turing.MultiTapeTM

/-- **Every nontrivial target is hard for decidable sets under computable mapping reductions**:
run the decider for `A` and output `b₁ ∈ B` on acceptance and `b₀ ∉ B` on rejection. This has no
`≤ₘᵖ` or `≤_fo` analogue for general decidable `A` since `A`'s decider has unbounded overhead. -/
theorem IsDecidable.mappingReducible_of_mem_notMem {α β : Type*} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} (hA : IsDecidable A encA) {B : Set β}
    {b₁ b₀ : β} (h₁ : b₁ ∈ B) (h₀ : b₀ ∉ B) :
    MappingReducible encA encB A B := by
  obtain ⟨f, hf, hAf⟩ := hA.exists_isComputable
  refine ⟨fun a => if f a then b₁ else b₀,
    (IsComputable.of_finite (encIn := encBool) (encMid := encB)
      fun b : Bool => if b then b₁ else b₀).comp hf, fun a => (hAf a).trans ?_⟩
  cases hfa : f a with
  | false => simp [hfa, h₀]
  | true => simp [hfa, h₁]

end Turing.MultiTapeTM
