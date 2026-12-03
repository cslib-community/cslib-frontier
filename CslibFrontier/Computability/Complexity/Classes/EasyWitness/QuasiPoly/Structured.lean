/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

/-!
# Structured `PSPACE`-hard languages

A language `K` of bit words is *structured* when it has the properties of the language of
[MurrayWilliams2018], Theorem 2.2, that their Theorem 3.1 uses. It contains the empty word and is
closed under prepending `true`, in place of paddability. It is downward self-reducible from
circuits: a polynomial-time `F` decides `K` at length `ℓ + 1` from the code of any circuit for `K`
at length `ℓ`. It has a probabilistic checker for circuits: on a member and the code of a circuit
for `K` at its length the checker accepts on every coin string, and on a non-member it accepts any
word in place of the circuit on at most a third of the coin strings. It is `PSPACE`-hard under
polynomial-time many-one reductions (`Cslib.Complexity.PSPACEHard`). Such languages come from the
arithmetization of `TQBF` and the self-correction of low-degree polynomials, as in [Santhanam2009]
and [TrevisanVadhan2007].

Theorem 2.2 differs as follows. Its language is `PSPACE`-complete; membership in `PSPACE` is not
required here, since Theorem 3.1 does not use it. Its downward self-reduction and its checker are
oracle machines that query `K` itself; here they read instead the code (`evalPrefix`) of a De
Morgan circuit (`Cslib.Circuits.Boolean.signature`) for `K` at the relevant length, which is what
Merlin sends in Theorem 3.1. As there, soundness is claimed only on non-members.

This file only states the property.

## Main definitions

* `Cslib.Complexity.EasyWitness.QuasiPoly.Structured`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorem 2.2
* [R. Santhanam, *Circuit lower bounds for Merlin–Arthur classes*][Santhanam2009]
* [L. Trevisan, S. Vadhan, *Pseudorandomness and average-case complexity via uniform
  reductions*][TrevisanVadhan2007]
-/

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Finset

public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

/-- **A structured `PSPACE`-hard language**: the properties of the language of
[MurrayWilliams2018], Theorem 2.2, that their Theorem 3.1 uses, with the downward self-reduction and
the checker reading De Morgan circuits for `K` instead of querying `K` (see the module
documentation for the differences). -/
structure Structured (K : Language Bool) : Prop where
  /-- The empty word is in `K`. -/
  nil_mem : [] ∈ K
  /-- Prepending `true` does not change membership. -/
  cons_true : ∀ y, true :: y ∈ K ↔ y ∈ K
  /-- Downward self-reducibility: one polynomial-time `F` decides `K` at length `ℓ + 1` from the
  code of any circuit for `K` at length `ℓ`. -/
  dsr : ∃ F : List Bool × List Bool → Bool,
    ComputableInPolyTime F (encProd encBits encBits) encBool ∧
    ∀ (y : List Bool) (_ : 0 < y.length) (D : Circuit signature (y.length - 1) 1),
      D.Computes interpretation (single (K.slice (y.length - 1))) →
      (F (evalPrefix D, y) = true ↔ y ∈ K)
  /-- A checker with perfect completeness, sound against every word in place of the circuit: on a
  member `y` and the code of a circuit for `K` at length `|y|` the checker accepts on every coin
  string, and on a non-member `y` it accepts any word `w` on at most a third of the coin
  strings. -/
  check : ∃ (q : Polynomial ℕ) (chk : List Bool × List Bool × List Bool → Bool),
    ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool ∧
    (∀ (y : List Bool) (C : Circuit signature y.length 1),
      C.Computes interpretation (single (K.slice y.length)) → y ∈ K →
      ∀ ρ : BitString (q.eval y.length), chk (y, evalPrefix C, List.ofFn ρ) = true) ∧
    (∀ y, y ∉ K → ∀ w : List Bool,
      3 * #{ρ : BitString (q.eval y.length) | chk (y, w, List.ofFn ρ) = true} ≤
        2 ^ q.eval y.length)
  /-- `K` is `PSPACE`-hard under polynomial-time many-one reductions. -/
  hard : PSPACEHard encBits K

end Cslib.Complexity.EasyWitness.QuasiPoly
