/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Computability.Language
import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction

/-!
# Formula-XOR circuits under a GapAND gate

Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam write `Formula-XOR[s]` for De Morgan
formulas with at most `s` leaves, each leaf a parity of any number of input bits
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 1.1, frontier (B)], and count constant
leaves too [ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 2.1]. `FormulaXor` is such a
formula, with `FormulaXor.size` its leaves, constants included (`Cslib.Circuits.Formula.leafCount`).

`GapAND_q-Formula-XOR[S]` puts a GapAND gate of fan-in `q` over such formulas with at most `S`
leaves each. GapAND answers `1` when all its inputs are `1` and `0` when at most a tenth of them
are [ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 1.1, frontier (D)].
`GapAndFormulaXorClass q S Yes No` says that the promise problem `(Yes, No)` has such circuits at
every input length `N`. It is the class of the magnification theorem for `MCSP`
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Theorem 25], with no oracle gates; the local classes
with oracle gates are in `Cslib.Circuits.Boolean.LocalGapAndXorClass`.

## Main definitions

* `Cslib.Circuits.Boolean.FormulaXor`: a De Morgan formula over parity leaves, with
  `FormulaXor.eval` and `FormulaXor.size`.
* `Cslib.Circuits.Boolean.GapAndFormulaXorClass`: promise problems with GapAND circuits over
  Formula-XORs.

## Main results

* `Cslib.Circuits.Boolean.FormulaXor.exists_eval_eq_size_le`: a De Morgan formula over parity
  leaves becomes a Formula-XOR whose size, constants included, is at most its leaf size, or one.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset

/-- A **Formula-XOR**: a De Morgan formula whose leaf `.input j` is the parity of the input bits in
`support j`. -/
structure FormulaXor (n : ℕ) where
  /-- The number of parity leaves. -/
  parities : ℕ
  /-- The input bits read by each parity leaf. -/
  support : Fin parities → Finset (Fin n)
  /-- The formula over the parity leaves. -/
  formula : Formula signature parities

namespace FormulaXor

variable {n : ℕ}

/-- The output on an input: the formula applied to the parities of the input. -/
@[expose] def eval (E : FormulaXor n) (x : BitString n) : Bool :=
  E.formula.eval interpretation fun j => parityOn (E.support j) x

/-- The size: the leaves of the formula, constants included
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 2.1]. -/
@[expose] def size (E : FormulaXor n) : ℕ :=
  E.formula.leafCount

/-- A De Morgan formula over the parities on `support` is a Formula-XOR with the same output and at
most `max L 1` leaves, constants included, where `L` is its leaf size: fold its constants
(`Cslib.Circuits.Formula.exists_eval_eq_leafCount_le`). -/
theorem exists_eval_eq_size_le {t : ℕ} (support : Fin t → Finset (Fin n))
    (F : Formula signature t) :
    ∃ E : FormulaXor n, E.size ≤ max F.leafSize 1 ∧
      ∀ x, E.eval x = F.eval interpretation fun j => parityOn (support j) x := by
  obtain ⟨G, hG, hsize⟩ := Formula.exists_eval_eq_leafCount_le F
  exact ⟨⟨t, support, G⟩, hsize, fun x => hG _⟩

end FormulaXor

/-- **GapAND-Formula-XOR classes**, for promise problems: at every input length `N` a GapAND gate
of fan-in `q N` over Formula-XORs with at most `S N` leaves each, constants included, accepts the
yes-instances and rejects the no-instances: every formula answers `1` on a yes-instance, and at most
a tenth of them do on a no-instance. The fan-in `q N` is positive: with no inputs the two halves of
the promise would hold together. -/
@[expose] def GapAndFormulaXorClass (q S : ℕ → ℕ) (Yes No : Language Bool) : Prop :=
  ∀ N, 0 < q N ∧ ∃ E : Fin (q N) → FormulaXor N, (∀ r, (E r).size ≤ S N) ∧
    (∀ x : BitString N, List.ofFn x ∈ Yes → ∀ r, (E r).eval x = true) ∧
      ∀ x : BitString N, List.ofFn x ∈ No → 10 * #{r | (E r).eval x = true} ≤ q N

/-- The classes grow with the size bound. -/
theorem GapAndFormulaXorClass.mono {q S S' : ℕ → ℕ} {Yes No : Language Bool}
    (h : GapAndFormulaXorClass q S Yes No) (hS : ∀ N, S N ≤ S' N) :
    GapAndFormulaXorClass q S' Yes No := fun N =>
  (h N).imp id fun ⟨E, hE, hYes, hNo⟩ => ⟨E, fun r => (hE r).trans (hS N), hYes, hNo⟩

end Cslib.Circuits.Boolean
