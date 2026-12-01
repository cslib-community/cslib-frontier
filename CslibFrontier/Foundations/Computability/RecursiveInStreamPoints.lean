/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, viniciusdepadua
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Computability.RecursiveInStream
public import CslibFrontier.Foundations.Computability.TuringJoin

/-!
# Turing degrees of the outputs of type-2 computable maps

A map on Baire space computable relative to an oracle `p` cannot produce an output of higher
Turing degree than the join of `p` with its input: the code that computes the map reads the output
entry by entry as an oracle computation relative to `p ⊕ x`. Specializing the input and the oracle
characterizes the computable points and the constant maps.

## Main results

* `Nat.RecursiveIn.StreamComputableIn.turingReducible_of_mem`: if `F` is computable relative to
  `p` and `y ∈ F x`, then `y ≤ᵀ p ⊕ x`. No totality of the oracle is needed.
* `Nat.RecursiveIn.StreamComputableIn.turingReducible_of_mem_of_le`: if moreover `x ≤ᵀ p`, then
  `y ≤ᵀ p`.
* `Nat.RecursiveIn.StreamComputable.computable_of_mem`: computable maps send computable points to
  computable points.
* `Nat.RecursiveIn.streamComputableIn_const_iff`: the constant map with value `y` is computable
  relative to `p` exactly when `y ≤ᵀ p`, so computable points are the computable constant maps.

## Implementation notes

Points of Baire space are viewed as total oracles `ℕ →. ℕ` through the coercion, as in
`Nat.RecursiveIn.Code.ComputesStream`. The proofs use only the join lemmas of `TuringJoin` and
oracle substitution through `Nat.RecursiveIn.Code.joinLeft`; none of them needs the oracle to be
total.
-/

public section

open scoped Partrec Computability

namespace Nat.RecursiveIn

/-- **Computable maps do not raise the Turing degree beyond the join of oracle and input.** If `F`
is computable relative to `p` and `y ∈ F x`, then `y` is Turing reducible to `p ⊕ x`. -/
theorem StreamComputableIn.turingReducible_of_mem {p : ℕ →. ℕ} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : StreamComputableIn p F) {x y : ℕ → ℕ} (hy : y ∈ F x) :
    (y : ℕ →. ℕ) ≤ᵀ (p ⊕ (x : ℕ →. ℕ)) := by
  obtain ⟨c, hc⟩ := hF
  exact Code.turingReducible_iff_exists_code.2 ⟨c, hc x y hy⟩

/-- If `F` is computable relative to `p`, the input `x` is Turing reducible to `p` and
`y ∈ F x`, then `y` is Turing reducible to `p`. -/
theorem StreamComputableIn.turingReducible_of_mem_of_le {p : ℕ →. ℕ}
    {F : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : StreamComputableIn p F) {x y : ℕ → ℕ}
    (hx : (x : ℕ →. ℕ) ≤ᵀ p) (hy : y ∈ F x) : (y : ℕ →. ℕ) ≤ᵀ p :=
  (hF.turingReducible_of_mem hy).trans (join_le p x p .rfl hx)

/-- **Computable maps send computable points to computable points.** -/
theorem StreamComputable.computable_of_mem {F : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : StreamComputable F)
    {x y : ℕ → ℕ} (hx : Computable x) (hy : y ∈ F x) : Computable y :=
  TuringReducible.partrec_of_const
    (hF.turingReducible_of_mem_of_le (Partrec.turingReducible hx) hy)

/-- **Computable points are the computable constant maps.** The constant map with value `y` is
computable relative to `p` exactly when `y` is Turing reducible to `p`. For `p` constantly `0` this
says that `y` is computable if and only if the constant map with value `y` is
(`StreamComputable`). No totality of `p` is needed. -/
theorem streamComputableIn_const_iff {p : ℕ →. ℕ} {y : ℕ → ℕ} :
    StreamComputableIn p (fun _ => Part.some y) ↔ (y : ℕ →. ℕ) ≤ᵀ p := by
  refine ⟨fun hF => hF.turingReducible_of_mem_of_le (x := fun _ => 0)
    (Partrec.turingReducible (Computable.const 0)) (Part.mem_some y), fun h => ?_⟩
  obtain ⟨a, ha⟩ := Code.turingReducible_iff_exists_code.1 h
  refine ⟨a.subst Code.joinLeft, fun x z hz => ?_⟩
  rw [Code.eval_subst, Code.eval_joinLeft, ha, Part.mem_some_iff.1 hz]

end Nat.RecursiveIn
