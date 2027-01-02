/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Irreducible
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Defs

/-!
# Cover Algebras, Active-Linkedness, and Hyperplane Predicates

This module defines the five core exposed soundness predicates and constructions for multi-sorted
finite-domain CSPs (`MultiSortedCSP`). Placing these definitions upstream of the induction and
step modules allows both linear steps and the public `Soundness` entry point to share a single
exact definition without import cycles or duplicated aliases.

## Main definitions

* `Cslib.Complexity.FinCSP.MultiConstraint.scopeAlg`: domain `wnuSig m`-algebras along a
  constraint's scope.
* `Cslib.Complexity.FinCSP.MultiConstraint.uniqueCover`: intersection of all strict `w`-invariant
  subalgebra covers of `c.domRelSet d I`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.allCoversSolutionSet`: domain-valid assignments
  simultaneously satisfying `c.uniqueCover` for every constraint of `I`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.IsActiveLinked`: active-connectedness and active-variable
  linkedness of `I`.
* `Cslib.Complexity.FinCSP.IsEmptyFullOrCodimOne`: empty, universal, or single-prime codimension-1
  affine hyperplane predicate on `∀ r : Fin k, ZMod (q r)`.

## Main results

Definitions only; the associated soundness, projection-preservation, weakening-monotonicity, and
affine-frame-recovery theorems live in
`CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness`.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.Polymorphism

public section

/-- Domain `wnuSig m`-algebras along the scope positions of constraint `c`. -/
@[expose] def MultiConstraint.scopeAlg {m : ℕ} [NeZero m] (d : ℕ) (I : MultiSortedCSP)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w) (c : MultiConstraint)
    (hc : ∀ x ∈ c.scope, x < I.numVars) :
    ∀ i : Fin c.scope.length,
      IdemAlg (IdemAlg.wnuSig m) (I.domSet d c.scope[i.val]) :=
  fun i => I.domWNUAlg d w hw_idem hpoly ⟨c.scope[i.val], hc _ (List.getElem_mem i.isLt)⟩

/-- Intersection of all `w`-invariant subalgebras of `c`'s domain product strictly containing
`c.domRelSet d I` (the unique least strict cover when `c.domRelSet d I` is meet-irreducible). -/
@[expose] def MultiConstraint.uniqueCover {m : ℕ} [NeZero m] (d : ℕ) (I : MultiSortedCSP)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w) (c : MultiConstraint)
    (hc : ∀ x ∈ c.scope, x < I.numVars) :
    Set (∀ i : Fin c.scope.length, I.domSet d c.scope[i.val]) :=
  ⋂₀ {R' | (IdemAlg.pi (c.scopeAlg d I w hw_idem hpoly hc)).IsSubalg R' ∧
            c.domRelSet d I ⊂ R'}

/-- Domain-valid assignments simultaneously satisfying `c.uniqueCover` for every constraint `c`
of `I`. -/
@[expose] def MultiSortedCSP.allCoversSolutionSet {m : ℕ} [NeZero m] (d : ℕ) (I : MultiSortedCSP)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w) : Set (Fin I.numVars → Fin d) :=
  {σ | ∃ hdom : (∀ x : Fin I.numVars, σ x ∈ I.domSet d x.val),
        ∀ k : Fin I.constraints.length,
          let c := I.constraints[k]
          let hc := (hwf.2.2 c (List.getElem_mem k.isLt)).1
          (fun i : Fin c.scope.length =>
            ⟨σ ⟨c.scope[i.val], hc _ (List.getElem_mem i.isLt)⟩, hdom _⟩) ∈
            c.uniqueCover d I w hw_idem hpoly hc}

/-- `I` is active-linked when every pair of active variables is connected by a valid constraint
path and every active variable's domain forms a single `I.linkedRel d` equivalence class. -/
@[expose] def MultiSortedCSP.IsActiveLinked (d : ℕ) (I : MultiSortedCSP) : Prop :=
  (∀ c₁ ∈ I.constraints, ∀ x ∈ c₁.scope, ∀ c₂ ∈ I.constraints, ∀ y ∈ c₂.scope,
    ∃ p : List PathStep, I.IsPath x y p) ∧
  (∀ c ∈ I.constraints, ∀ x ∈ c.scope,
    ∀ a₁ ∈ I.domSet d x, ∀ a₂ ∈ I.domSet d x, (a₁, a₂) ∈ I.linkedRel d x)

/-- `S` is empty, universal, or a single-prime codimension-1 affine hyperplane in
`∀ r : Fin k, ZMod (q r)`. -/
@[expose] def IsEmptyFullOrCodimOne {k : ℕ} {q : Fin k → ℕ}
    (S : Set (∀ r : Fin k, ZMod (q r))) : Prop :=
  S = ∅ ∨ S = Set.univ ∨
  ∃ (p : ℕ) (_ : p.Prime)
    (c : ∀ r : Fin k, q r = p → ZMod p) (b : ZMod p),
    (∃ (r : Fin k) (hr : q r = p), c r hr ≠ 0) ∧
    ∀ a : ∀ r : Fin k, ZMod (q r),
      a ∈ S ↔ (∑ r : Fin k, if hr : q r = p then c r hr * (hr ▸ a r) else 0) = b

end

end Cslib.Complexity.FinCSP
