/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Certificate
public import CslibFrontier.Computability.QueryComplexity.OneSided
import Mathlib.Data.Fintype.Lattice

/-!
# Query complexity of monotone functions

For a monotone Boolean function, certificate complexity, block sensitivity and sensitivity
coincide: `C(f) = bs(f) = s(f)` [Nisan1991]. Fix an input `x` of value `b`. Choose an input `y`
of the same value with as few `b` bits as possible, using only positions that are `b` in `x`.
Flipping one such bit of `y` shrinks this set, so every `b` bit of `y` is sensitive. Any input
agreeing with `x` there lies above `y` for `b = 1` or below it for `b = 0`; monotonicity fixes its
value to `b`. Thus these positions certify `x`, giving `C(f, x) ≤ s_b(f)`. With
`D(f) ≤ C₀(f) C₁(f)` this gives `D(f) ≤ s₀(f) s₁(f) ≤ s(f)²`.

## Main results

* `Cslib.QueryComplexity.certificateComplexityFor_le_sensitivityFor_of_monotone`:
  `C_b(f) ≤ s_b(f)` for monotone `f`.
* `Cslib.QueryComplexity.certificateComplexity_eq_sensitivity_of_monotone`,
  `Cslib.QueryComplexity.blockSensitivity_eq_sensitivity_of_monotone`: `C(f) = s(f)` and
  `bs(f) = s(f)` for monotone `f`.
* `Cslib.DecisionTree.complexity_le_sensitivityFor_mul_sensitivityFor_of_monotone`,
  `Cslib.DecisionTree.complexity_le_sensitivity_sq_of_monotone`: `D(f) ≤ s₀(f) s₁(f) ≤ s(f)²` for
  monotone `f`.

## References

* [N. Nisan, *CREW PRAMs and decision trees*][Nisan1991]
* [H. Buhrman, R. de Wolf, *Complexity measures and decision tree complexity:
  a survey*][BuhrmanDeWolf2002]
-/

public section

namespace Cslib

open Finset BitString

variable {n : ℕ}

namespace QueryComplexity

variable {f : BooleanFunction n}

/-- For a monotone function, `C(f, x) ≤ s_{f(x)}(f)`. -/
theorem certificateComplexityAt_le_sensitivityFor_of_monotone (hf : Monotone f)
    (x : BitString n) : certificateComplexityAt f x ≤ sensitivityFor f (f x) := by
  let b := f x
  let bits (z : BitString n) := univ.filter fun i => z i = b
  let A := {z : BitString n // bits z ⊆ bits x ∧ f z = b}
  have : Nonempty A := ⟨⟨x, Subset.rfl, rfl⟩⟩
  obtain ⟨⟨y, hyx, hfy⟩, hmin⟩ := Finite.exists_min (fun z : A => (bits z.val).card)
  have hsens : ∀ i ∈ bits y, IsSensitiveCoord f y i := by
    intro i hi
    have hyi : y i = b := (mem_filter.1 hi).2
    rw [IsSensitiveCoord, hyi]
    intro hflip
    have hssub : bits (Function.update y i (!b)) ⊂ bits y := by
      have herase : bits (Function.update y i (!b)) = (bits y).erase i := by
        ext j
        by_cases h : j = i <;> simp [bits, h]
      rw [herase]
      exact erase_ssubset hi
    exact (not_le_of_gt (card_lt_card hssub))
      (hmin ⟨_, hssub.subset.trans hyx, hflip.trans hfy⟩)
  refine (certificateComplexityAt_le (S := bits y) fun z hz => ?_).trans
    ((card_le_sensitivityAt hsens).trans (sensitivityAt_le_sensitivityFor hfy))
  have hagree (i) (hi : y i = b) : z i = b := by
    have hm : i ∈ bits y := mem_filter.2 ⟨mem_univ _, hi⟩
    exact (hz i hm).trans (mem_filter.1 (hyx hm)).2
  change f z = b
  cases hb : b with
  | false =>
    have hzy : z ≤ y := fun i => by
      cases hi : y i
      · exact le_of_eq ((hagree i (hi.trans hb.symm)).trans hb)
      · exact Bool.le_true _
    exact le_antisymm (hb ▸ hfy ▸ hf hzy) (Bool.false_le _)
  | true =>
    have hyz : y ≤ z := fun i => by
      cases hi : y i
      · exact Bool.false_le _
      · exact le_of_eq ((hagree i (hi.trans hb.symm)).trans hb).symm
    exact le_antisymm (Bool.le_true _) (hb ▸ hfy ▸ hf hyz)

/-- For a monotone function, `C_b(f) ≤ s_b(f)`. -/
theorem certificateComplexityFor_le_sensitivityFor_of_monotone (hf : Monotone f) (b : Bool) :
    certificateComplexityFor f b ≤ sensitivityFor f b :=
  Finset.sup_le fun x hx => (mem_filter.1 hx).2 ▸
    certificateComplexityAt_le_sensitivityFor_of_monotone hf x

/-- **Certificate complexity of monotone functions** [Nisan1991]: `C(f) = s(f)`. -/
theorem certificateComplexity_eq_sensitivity_of_monotone (hf : Monotone f) :
    certificateComplexity f = sensitivity f :=
  le_antisymm (Finset.sup_le fun x _ =>
      (certificateComplexityAt_le_sensitivityFor_of_monotone hf x).trans
        (sensitivityFor_le_sensitivity f _))
    ((sensitivity_le_blockSensitivity f).trans (blockSensitivity_le_certificateComplexity f))

/-- **Block sensitivity of monotone functions** [Nisan1991]: `bs(f) = s(f)`. -/
theorem blockSensitivity_eq_sensitivity_of_monotone (hf : Monotone f) :
    blockSensitivity f = sensitivity f :=
  le_antisymm ((blockSensitivity_le_certificateComplexity f).trans_eq
    (certificateComplexity_eq_sensitivity_of_monotone hf)) (sensitivity_le_blockSensitivity f)

end QueryComplexity

namespace DecisionTree

open QueryComplexity

variable {f : BooleanFunction n}

/-- For a monotone function, `D(f) ≤ s₀(f) s₁(f)`. -/
theorem complexity_le_sensitivityFor_mul_sensitivityFor_of_monotone (hf : Monotone f) :
    complexity f ≤ sensitivityFor f false * sensitivityFor f true :=
  (complexity_le_certificateComplexityFor_mul f).trans
    (Nat.mul_le_mul (certificateComplexityFor_le_sensitivityFor_of_monotone hf false)
      (certificateComplexityFor_le_sensitivityFor_of_monotone hf true))

/-- For a monotone function, `D(f) ≤ s(f)²`. -/
theorem complexity_le_sensitivity_sq_of_monotone (hf : Monotone f) :
    complexity f ≤ sensitivity f ^ 2 :=
  (complexity_le_sensitivityFor_mul_sensitivityFor_of_monotone hf).trans (by
    rw [sq]
    exact Nat.mul_le_mul (sensitivityFor_le_sensitivity f _) (sensitivityFor_le_sensitivity f _))

end DecisionTree

end Cslib
