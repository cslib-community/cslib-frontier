/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame

/-!
# Padded languages

The polynomially padded language of `A` with exponent `k`, `Cslib.Complexity.polynomialPadded A k`,
consists of the bit words `x` carrying a word `y = undelimit x` of `A` framed at their start, with
`(y.length + 1) ^ k ≤ x.length`. It is the same language for every machine model: the padding
theorems for nondeterministic time
(`CslibFrontier.Computability.Complexity.Classes.Padding.NondeterministicPolynomial`) and for
deterministic space (`CslibFrontier.Computability.Complexity.Classes.Padding.Space`) state their
bounds for it.

The exponentially padded language of `A` with exponent `d`, `Cslib.Complexity.expPadded A d`,
similarly requires `2 ^ (y.length ^ d) ≤ x.length`; it is shared by space padding
(`CslibFrontier.Computability.Complexity.Classes.Space.PolyLogSeparation`) and probabilistic
exponential unpadding (`CslibFrontier.Computability.Complexity.Classes.BPP.Exp`).

## Main definitions

* `Cslib.Complexity.polynomialPadded`: the polynomially padded language.
* `Cslib.Complexity.expPadded`: the exponentially padded language.

## Main results

* `Cslib.Complexity.mem_polynomialPadded_iff`: membership of an arbitrary word in
  `polynomialPadded`.
* `Cslib.Complexity.delimit_append_replicate_mem_polynomialPadded_iff`: a word padded with at least
  `(|y| + 1) ^ k` ones is in the polynomially padded language exactly when `y ∈ A`.
* `Cslib.Complexity.mem_expPadded_iff`: membership of an arbitrary word in `expPadded`.
* `Cslib.Complexity.delimit_append_replicate_mem_expPadded_iff`: a word padded with at least
  `2 ^ (|y| ^ d)` ones is in the exponentially padded language exactly when `y ∈ A`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- The language `A` padded with exponent `k`: the words `x` carrying a word `y = undelimit x` of
`A` framed at their start, of length at least `(y.length + 1) ^ k`. -/
def polynomialPadded (A : Set (List Bool)) (k : ℕ) : Set (List Bool) :=
  {x | ((undelimit x).length + 1) ^ k ≤ x.length ∧ undelimit x ∈ A}

/-- A word is in the padded language when its framed word is in `A` and it is long enough. -/
@[simp]
theorem mem_polynomialPadded_iff {A : Set (List Bool)} {k : ℕ} {x : List Bool} :
    x ∈ polynomialPadded A k ↔ ((undelimit x).length + 1) ^ k ≤ x.length ∧ undelimit x ∈ A :=
  Iff.rfl

/-- A word `delimit y ++ 1^L` with `L ≥ (|y| + 1) ^ k` is in the padded language exactly when
`y ∈ A`. -/
theorem delimit_append_replicate_mem_polynomialPadded_iff {A : Set (List Bool)} {k L : ℕ}
    {y : List Bool} (hL : (y.length + 1) ^ k ≤ L) :
    delimit y ++ List.replicate L true ∈ polynomialPadded A k ↔ y ∈ A := by
  rw [mem_polynomialPadded_iff, undelimit_delimit_append, List.length_append, length_delimit,
    List.length_replicate]
  exact and_iff_right (by omega)

/-- The language `A` exponentially padded with exponent `d`: the words `x` carrying a word
`y = undelimit x` of `A` framed at their start, of length at least `2 ^ (y.length ^ d)`. -/
def expPadded (A : Set (List Bool)) (d : ℕ) : Set (List Bool) :=
  {x | 2 ^ ((undelimit x).length ^ d) ≤ x.length ∧ undelimit x ∈ A}

/-- A word is in the exponentially padded language when its framed word is in `A` and it is long
enough. -/
@[simp]
theorem mem_expPadded_iff {A : Set (List Bool)} {d : ℕ} {x : List Bool} :
    x ∈ expPadded A d ↔ 2 ^ ((undelimit x).length ^ d) ≤ x.length ∧ undelimit x ∈ A :=
  Iff.rfl

/-- A word `delimit y ++ 1^L` with `L ≥ 2 ^ (|y| ^ d)` is in the exponentially padded language
exactly when `y ∈ A`. -/
theorem delimit_append_replicate_mem_expPadded_iff {A : Set (List Bool)} {d L : ℕ}
    {y : List Bool} (hL : 2 ^ (y.length ^ d) ≤ L) :
    delimit y ++ List.replicate L true ∈ expPadded A d ↔ y ∈ A := by
  rw [mem_expPadded_iff, undelimit_delimit_append, List.length_append, length_delimit,
    List.length_replicate]
  exact and_iff_right (by omega)

end Cslib.Complexity
