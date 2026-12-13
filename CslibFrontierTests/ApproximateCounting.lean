/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.AWPP
import CslibFrontier.Computability.Complexity.Classes.AWPP.WPP
import CslibFrontier.Computability.Complexity.Classes.BPPpath
import CslibFrontier.Computability.Complexity.Classes.SBP
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! Concrete approximate-counting and `BPPpath` witnesses, including boundary and padding cases. -/

namespace CslibFrontierTests.ApproximateCounting

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Ratios 3/4 and 1/4 exercise both approximate cases, not only exact characteristic gaps. -/
example : {w : List Bool | w.headD false = true} ∈ AWPP encBits := by
  have hf : ComputableInPolyTime
      (fun w : List Bool => if w.headD false then (3 : ℤ) else 1) encBits encIntBin := by
    fun_prop
  refine ⟨_, mem_GapP_of_polyTime hf, 2, fun w => ?_⟩
  simp only [Set.mem_ofPred_eq]
  cases w.headD false <;> norm_num

/-- A length-dependent, exponentially large numerator and denominator. -/
example : {w : List Bool | w.headD false = true} ∈ AWPP encBits := by
  have hf : ComputableInPolyTime
      (fun w : List Bool => if w.headD false then (2 : ℤ) ^ w.length else 0)
      encBits encIntBin := by fun_prop
  refine ⟨_, mem_GapP_of_polyTime hf, Polynomial.X, fun w => ?_⟩
  have hp : 0 ≤ (2 : ℤ) ^ w.length := by positivity
  cases h : w.headD false <;> simp only [encBits_apply, Polynomial.eval_X, h,
    Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
  all_goals constructor <;> simp_all

/-- Zero thresholds are allowed on members, even with a zero accepting count. -/
example : (Set.univ : Set (List Bool)) ∈ SBP encBits :=
  ⟨0, SharpP.zero_mem, fun _ => 0, .const 0, fun _ => by simp⟩

/-- A nonmember may have a positive count: one is strictly less than 3/2. -/
example : (∅ : Set (List Bool)) ∈ SBP encBits :=
  ⟨1, SharpP.one_mem, fun _ => 3, .const 3, fun _ => by simp⟩

/-- A negative, non-dyadic target tests the WPP normalization away from powers of two. -/
example : {w : List Bool | w.headD false = true} ∈ WPP encBits := by
  let f (w : List Bool) : ℤ := -(3 * 2 ^ w.length)
  have hf : ComputableInPolyTime f encBits encIntBin := by dsimp [f]; fun_prop
  have hg : ComputableInPolyTime
      (fun w : List Bool => if w.headD false then f w else 0) encBits encIntBin := by fun_prop
  have hn (w : List Bool) : f w ≠ 0 := by simp [f]
  refine ⟨_, mem_GapP_of_polyTime hg, f, hf, hn, fun w => ?_, fun w => ?_⟩
  · cases w.headD false <;> simp
  · simp only [Set.mem_ofPred_eq]
    cases w.headD false <;> simp [(hn w).symm]

section BPPpath

/-- The empty language: one rejecting path and no accepting path on every input. -/
example {α : Type} {enc : α ↪ List Bool} : (∅ : Set α) ∈ BPPpath enc :=
  ⟨0, SharpP.zero_mem, 1, SharpP.one_mem, fun _ => by simp⟩

/-- A language decided by a polynomial-time predicate `p`: a single path, accepting exactly when
`p` holds. The ratio conditions hold with one path against none. -/
example {α : Type} {enc : α ↪ List Bool} (p : α → Bool)
    (hp : ComputableInPolyTime p enc encBool) :
    {a | p a = true} ∈ BPPpath enc := by
  refine ⟨fun a => if p a then 1 else 0, SharpP.ite_mem hp SharpP.one_mem SharpP.zero_mem,
    fun a => if p a then 0 else 1, SharpP.ite_mem hp SharpP.zero_mem SharpP.one_mem,
    fun a => ?_⟩
  cases h : p a <;> simp [h]

end BPPpath

end CslibFrontierTests.ApproximateCounting
