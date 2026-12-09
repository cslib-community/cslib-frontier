/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.AlgebraicGeometry.Semialgebraic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.MetricSpace.PiNat

/-!
# First-order real-definable sets and functions

A subset `A ⊆ (α → ℝ)` is **real-definable** (`Cslib.IsRealDefinable A`) if it is defined by a
first-order formula (`Cslib.RealFormula α`) over the ordered field `(ℝ, +, ×, <)` with arbitrary
real parameters: polynomial sign atoms `0 < p(x)` and `p(x) = 0`, Boolean connectives, and
existential quantification over real coordinates.

By construction, `Cslib.IsRealDefinable` is closed under Boolean operations, polynomial preimages,
and existential/universal projections over any finite coordinate block — property `(S1)` of
semialgebraic geometry ([BochnakCosteRoy1998], Chapter 2; [Coste2002], §2.2). Every quantifier-free
semialgebraic set (`Cslib.IsSemialgebraic`) is real-definable (`IsSemialgebraic.isRealDefinable`);
the converse is the Tarski–Seidenberg quantifier-elimination theorem (not proved here).

We also establish unconditional first-order definability of topological operations (`closure`,
`interior`, `frontier`), metric balls and squared Euclidean distance (`sqDist`), slice suprema and
infima (`sSup`, `sInf`), right-hand limits at `0⁺`, continuity loci, partial derivatives, Fréchet
derivatives (`fderiv`), and critical-value sets.

## Main definitions

* `Cslib.RealFormula α`: syntax of first-order formulas over `(ℝ, +, ×, <)` with real parameters
  and free variables indexed by `α`.
* `Cslib.RealFormula.Eval`: satisfaction of a `RealFormula` at `x : α → ℝ`.
* `Cslib.IsRealDefinable A`: `A ⊆ (α → ℝ)` is defined by a `RealFormula α`.
* `Cslib.IsRealDefinableFunOn D g`: `g : (α → ℝ) → (β → ℝ)` has real-definable domain `D` and
  graph `{(x, g x) | x ∈ D} ⊆ (α ⊕ β → ℝ)`.
* `Cslib.IsRealDefinableOn D g`: scalar specialization for `g : (α → ℝ) → ℝ` with graph in
  `Option α → ℝ`.
* `Cslib.sqDist x y`: squared Euclidean distance `∑ i, (x i - y i) ^ 2` on `α → ℝ`.

## Main results

* `Cslib.IsSemialgebraic.isRealDefinable`: bridge from quantifier-free `IsSemialgebraic`.
* `Cslib.IsRealDefinable.exists_sum`, `Cslib.IsRealDefinable.forall_sum`: unconditional closure
  under finite-block existential and universal quantification `(S1)`.
* `Cslib.IsRealDefinable.closure`, `Cslib.IsRealDefinable.interior`,
  `Cslib.IsRealDefinable.frontier`: closure under topological operations.
* `Cslib.IsRealDefinable.sSup_option`, `Cslib.IsRealDefinable.sInf_option`: definability of slice
  suprema and infima.
* `Cslib.IsRealDefinableFunOn.setOf_continuousWithinAt`,
  `Cslib.IsRealDefinableFunOn.setOf_differentiableAt`,
  `Cslib.IsRealDefinableFunOn.criticalValues`: unconditional definability of continuity,
  differentiability, and critical-value loci.

## References

* [J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*][BochnakCosteRoy1998]
* [M. Coste, *An Introduction to Semialgebraic Geometry*][Coste2002]
-/

public section

namespace Cslib

open MvPolynomial Filter Topology

universe u v w

private theorem option_elim'_comp_some {α : Type u} {γ : Type*} (y : γ) (x : α → γ) :
    Option.elim' y x ∘ some = x := rfl

/-! ### First-order formulas over `(ℝ, +, ×, <)` with real parameters -/

/-- A first-order formula over `(ℝ, +, ×, <)` with arbitrary real parameters and free variables
indexed by `α`. -/
inductive RealFormula : Type u → Type (u + 1)
  /-- Strict positivity atom `0 < p(x)`. -/
  | pos {α : Type u} (p : MvPolynomial α ℝ) : RealFormula α
  /-- Vanishing atom `p(x) = 0`. -/
  | zero {α : Type u} (p : MvPolynomial α ℝ) : RealFormula α
  /-- Logical negation. -/
  | not {α : Type u} (φ : RealFormula α) : RealFormula α
  /-- Logical conjunction. -/
  | and {α : Type u} (φ ψ : RealFormula α) : RealFormula α
  /-- Existential quantification over one fresh real coordinate (`Option.none`). -/
  | ex {α : Type u} (φ : RealFormula (Option α)) : RealFormula α

namespace RealFormula

/-- Semantics of a `RealFormula` at an assignment `x : α → ℝ`. -/
def Eval : {α : Type u} → RealFormula α → (α → ℝ) → Prop
  | _, .pos p, x => 0 < MvPolynomial.eval x p
  | _, .zero p, x => MvPolynomial.eval x p = 0
  | _, .not φ, x => ¬ φ.Eval x
  | _, .and φ ψ, x => φ.Eval x ∧ ψ.Eval x
  | _, .ex φ, x => ∃ y : ℝ, φ.Eval (Option.elim' y x)

@[simp] theorem eval_pos {α : Type u} (p : MvPolynomial α ℝ) (x : α → ℝ) :
    (RealFormula.pos p).Eval x ↔ 0 < MvPolynomial.eval x p := Iff.rfl

@[simp] theorem eval_zero {α : Type u} (p : MvPolynomial α ℝ) (x : α → ℝ) :
    (RealFormula.zero p).Eval x ↔ MvPolynomial.eval x p = 0 := Iff.rfl

@[simp] theorem eval_not {α : Type u} (φ : RealFormula α) (x : α → ℝ) :
    (RealFormula.not φ).Eval x ↔ ¬ φ.Eval x := Iff.rfl

@[simp] theorem eval_and {α : Type u} (φ ψ : RealFormula α) (x : α → ℝ) :
    (RealFormula.and φ ψ).Eval x ↔ φ.Eval x ∧ ψ.Eval x := Iff.rfl

@[simp] theorem eval_ex {α : Type u} (φ : RealFormula (Option α)) (x : α → ℝ) :
    (RealFormula.ex φ).Eval x ↔ ∃ y : ℝ, φ.Eval (Option.elim' y x) := Iff.rfl

/-- Substitute multivariate polynomials `σ : β → MvPolynomial α ℝ` for the free variables of `φ`. -/
noncomputable def bind {β : Type v} :
    RealFormula β → ∀ {α : Type u}, (β → MvPolynomial α ℝ) → RealFormula α
  | .pos p, _, σ => .pos (MvPolynomial.aeval σ p)
  | .zero p, _, σ => .zero (MvPolynomial.aeval σ p)
  | .not φ, _, σ => .not (φ.bind σ)
  | .and φ ψ, _, σ => .and (φ.bind σ) (ψ.bind σ)
  | .ex φ, _, σ =>
    .ex (φ.bind (Option.elim' (MvPolynomial.X none)
      fun b => MvPolynomial.rename Option.some (σ b)))

@[simp] theorem eval_bind {β : Type v} (φ : RealFormula β) {α : Type u}
    (σ : β → MvPolynomial α ℝ) (x : α → ℝ) :
    (φ.bind σ).Eval x ↔ φ.Eval (fun b => MvPolynomial.eval x (σ b)) := by
  induction φ generalizing α with
  | pos p =>
    simp only [bind, eval_pos]
    have h := MvPolynomial.map_aeval σ (MvPolynomial.eval x) p
    have hcomp : (MvPolynomial.eval x).comp (algebraMap ℝ (MvPolynomial α ℝ)) = RingHom.id ℝ :=
      RingHom.ext fun r => MvPolynomial.eval_C r
    rw [hcomp] at h
    rw [h]; rfl
  | zero p =>
    simp only [bind, eval_zero]
    have h := MvPolynomial.map_aeval σ (MvPolynomial.eval x) p
    have hcomp : (MvPolynomial.eval x).comp (algebraMap ℝ (MvPolynomial α ℝ)) = RingHom.id ℝ :=
      RingHom.ext fun r => MvPolynomial.eval_C r
    rw [hcomp] at h
    rw [h]; rfl
  | not φ ih =>
    simp only [bind, eval_not, ih]
  | and φ ψ ihφ ihψ =>
    simp only [bind, eval_and, ihφ, ihψ]
  | ex φ ih =>
    simp only [bind, eval_ex]
    refine exists_congr fun y => ?_
    rw [ih]
    have hfun : (fun b => MvPolynomial.eval (Option.elim' y x)
        (Option.elim' (MvPolynomial.X none)
          (fun b => MvPolynomial.rename Option.some (σ b)) b)) =
        Option.elim' y (fun b => MvPolynomial.eval x (σ b)) := by
      funext b
      cases b with
      | none => simp only [Option.elim'_none, MvPolynomial.eval_X]
      | some b =>
        simp only [Option.elim'_some, MvPolynomial.eval_rename]
        rfl
    rw [hfun]

/-- Rename the free variables of a formula along `f : β → α`. -/
noncomputable def rename {β : Type v} {α : Type u} (f : β → α) (φ : RealFormula β) :
    RealFormula α :=
  φ.bind fun b => MvPolynomial.X (f b)

@[simp] theorem eval_rename {β : Type v} {α : Type u} (f : β → α) (φ : RealFormula β)
    (x : α → ℝ) :
    (φ.rename f).Eval x ↔ φ.Eval (x ∘ f) := by
  simp only [rename, eval_bind, MvPolynomial.eval_X, Function.comp_def]

end RealFormula

/-! ### First-order real-definable sets -/

/-- A subset `A ⊆ (α → ℝ)` is **real-definable** if it is the truth set of a first-order formula
over `(ℝ, +, ×, <)` with real parameters ([BochnakCosteRoy1998], §2.2; [Coste2002], §2.2). -/
def IsRealDefinable {α : Type u} (A : Set (α → ℝ)) : Prop :=
  ∃ φ : RealFormula α, ∀ x, x ∈ A ↔ φ.Eval x

theorem isRealDefinable_iff {α : Type u} {A : Set (α → ℝ)} :
    IsRealDefinable A ↔ ∃ φ : RealFormula α, ∀ x, x ∈ A ↔ φ.Eval x := Iff.rfl

theorem RealFormula.isRealDefinable {α : Type u} (φ : RealFormula α) :
    IsRealDefinable {x : α → ℝ | φ.Eval x} :=
  ⟨φ, fun _ => Iff.rfl⟩

namespace IsRealDefinable

variable {α : Type u} {β : Type v} {γ : Type w}

theorem congr {A B : Set (α → ℝ)} (hA : IsRealDefinable A) (h : ∀ x, x ∈ A ↔ x ∈ B) :
    IsRealDefinable B :=
  Set.ext h ▸ hA

/-- The strict positivity set `{x | 0 < p(x)}` of a real polynomial is real-definable. -/
theorem setOf_pos (p : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | 0 < MvPolynomial.eval x p} :=
  ⟨.pos p, fun _ => Iff.rfl⟩

/-- The zero locus `{x | p(x) = 0}` of a real polynomial is real-definable. -/
theorem setOf_eq_zero (p : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | MvPolynomial.eval x p = 0} :=
  ⟨.zero p, fun _ => Iff.rfl⟩

/-- The complement of a real-definable set is real-definable. -/
theorem compl {A : Set (α → ℝ)} (hA : IsRealDefinable A) : IsRealDefinable Aᶜ := by
  rcases hA with ⟨φ, hφ⟩
  exact ⟨.not φ, fun x => by simp only [Set.mem_compl_iff, RealFormula.eval_not, hφ]⟩

theorem compl_iff {A : Set (α → ℝ)} : IsRealDefinable Aᶜ ↔ IsRealDefinable A :=
  ⟨fun h => by simpa only [compl_compl] using h.compl, compl⟩

/-- The intersection of two real-definable sets is real-definable. -/
theorem inter {A B : Set (α → ℝ)} (hA : IsRealDefinable A) (hB : IsRealDefinable B) :
    IsRealDefinable (A ∩ B) := by
  rcases hA with ⟨φ, hφ⟩
  rcases hB with ⟨ψ, hψ⟩
  exact ⟨.and φ ψ, fun x => by simp only [Set.mem_inter_iff, RealFormula.eval_and, hφ, hψ]⟩

/-- The union of two real-definable sets is real-definable. -/
theorem union {A B : Set (α → ℝ)} (hA : IsRealDefinable A) (hB : IsRealDefinable B) :
    IsRealDefinable (A ∪ B) := by
  have h := (hA.compl.inter hB.compl).compl
  exact h.congr fun x => by simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]; tauto

/-- The set difference of two real-definable sets is real-definable. -/
theorem diff {A B : Set (α → ℝ)} (hA : IsRealDefinable A) (hB : IsRealDefinable B) :
    IsRealDefinable (A \ B) :=
  hA.inter hB.compl

/-- The empty set is real-definable. -/
theorem empty : IsRealDefinable (∅ : Set (α → ℝ)) :=
  (setOf_pos (0 : MvPolynomial α ℝ)).congr fun x => by
    simp only [Set.mem_ofPred_eq, map_zero, lt_self_iff_false, Set.mem_empty_iff_false]

/-- The whole space `α → ℝ` is real-definable. -/
theorem univ : IsRealDefinable (Set.univ : Set (α → ℝ)) :=
  (empty (α := α)).compl.congr fun x => by simp only [Set.compl_empty]

/-- Any constant proposition defines a real-definable set (either `univ` or `∅`). -/
theorem const (P : Prop) : IsRealDefinable { _x : α → ℝ | P } := by
  by_cases hP : P
  · exact (univ (α := α)).congr fun _ => by simp only [Set.mem_univ, Set.mem_ofPred_eq, hP]
  · exact (empty (α := α)).congr fun _ => by
      simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, hP]

/-- Implication between two real-definable predicates is real-definable. -/
theorem imp {A B : Set (α → ℝ)} (hA : IsRealDefinable A) (hB : IsRealDefinable B) :
    IsRealDefinable {x : α → ℝ | x ∈ A → x ∈ B} :=
  (hA.compl.union hB).congr fun x => by
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, imp_iff_not_or]

/-- Bi-implication between two real-definable predicates is real-definable. -/
theorem iff {A B : Set (α → ℝ)} (hA : IsRealDefinable A) (hB : IsRealDefinable B) :
    IsRealDefinable {x : α → ℝ | x ∈ A ↔ x ∈ B} :=
  ((hA.imp hB).inter (hB.imp hA)).congr fun x => by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, iff_iff_implies_and_implies]

/-- Finite indexed unions of real-definable sets are real-definable. -/
theorem biUnion {ι : Type*} {I : Finset ι} {s : ι → Set (α → ℝ)}
    (h : ∀ i ∈ I, IsRealDefinable (s i)) : IsRealDefinable (⋃ i ∈ I, s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] using empty
  | insert i I hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self i I)).union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Finite indexed intersections of real-definable sets are real-definable. -/
theorem biInter {ι : Type*} {I : Finset ι} {s : ι → Set (α → ℝ)}
    (h : ∀ i ∈ I, IsRealDefinable (s i)) : IsRealDefinable (⋂ i ∈ I, s i) := by
  rw [← compl_iff, Set.compl_iInter₂]
  exact biUnion fun i hi => (h i hi).compl

/-- Unions over a `Finite` index type preserve real-definability. -/
theorem iUnion {ι : Type*} [Finite ι] {s : ι → Set (α → ℝ)}
    (h : ∀ i, IsRealDefinable (s i)) : IsRealDefinable (⋃ i, s i) := by
  have := Fintype.ofFinite ι
  simpa only [Finset.mem_univ, Set.iUnion_true] using biUnion (I := Finset.univ) fun i _ => h i

/-- Intersections over a `Finite` index type preserve real-definability. -/
theorem iInter {ι : Type*} [Finite ι] {s : ι → Set (α → ℝ)}
    (h : ∀ i, IsRealDefinable (s i)) : IsRealDefinable (⋂ i, s i) := by
  have := Fintype.ofFinite ι
  simpa only [Finset.mem_univ, Set.iInter_true] using biInter (I := Finset.univ) fun i _ => h i

theorem setOf_nonneg (p : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | 0 ≤ MvPolynomial.eval x p} :=
  (setOf_pos (-p)).compl.congr fun x => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, map_neg, neg_pos, not_lt]

theorem setOf_nonpos (p : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | MvPolynomial.eval x p ≤ 0} :=
  (setOf_pos p).compl.congr fun x => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]

theorem setOf_lt (p q : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | MvPolynomial.eval x p < MvPolynomial.eval x q} :=
  (setOf_pos (q - p)).congr fun x => by
    simp only [Set.mem_ofPred_eq, map_sub, sub_pos]

theorem setOf_le (p q : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | MvPolynomial.eval x p ≤ MvPolynomial.eval x q} :=
  (setOf_nonneg (q - p)).congr fun x => by
    simp only [Set.mem_ofPred_eq, map_sub, sub_nonneg]

theorem setOf_eq (p q : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | MvPolynomial.eval x p = MvPolynomial.eval x q} :=
  (setOf_eq_zero (p - q)).congr fun x => by
    simp only [Set.mem_ofPred_eq, map_sub, sub_eq_zero]

theorem setOf_ne (p q : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | MvPolynomial.eval x p ≠ MvPolynomial.eval x q} :=
  (setOf_eq p q).compl.congr fun x => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]

/-- Preimage of a real-definable set under a polynomial map `x ↦ (eval x (σ b))_b`. -/
theorem preimage_eval {A : Set (β → ℝ)} (hA : IsRealDefinable A)
    (σ : β → MvPolynomial α ℝ) :
    IsRealDefinable ((fun x b => MvPolynomial.eval x (σ b)) ⁻¹' A) := by
  rcases hA with ⟨φ, hφ⟩
  exact ⟨φ.bind σ, fun x => by simp only [Set.mem_preimage, RealFormula.eval_bind, hφ]⟩

/-- Preimage of a real-definable set under coordinate reindexing `x ↦ x ∘ f`. -/
theorem preimage_comp {A : Set (β → ℝ)} (hA : IsRealDefinable A) (f : β → α) :
    IsRealDefinable ((fun x : α → ℝ => x ∘ f) ⁻¹' A) := by
  rcases hA with ⟨φ, hφ⟩
  exact ⟨φ.rename f, fun x => by simp only [Set.mem_preimage, RealFormula.eval_rename, hφ]⟩

/-- Real-definability is invariant under coordinate equivalences `β ≃ α`. -/
theorem comp_equiv_iff {A : Set (β → ℝ)} (e : β ≃ α) :
    IsRealDefinable ((fun x : α → ℝ => x ∘ e) ⁻¹' A) ↔ IsRealDefinable A := by
  constructor
  · intro h
    refine (h.preimage_comp e.symm).congr fun x => ?_
    simp only [Set.mem_preimage]
    have hcomp : (x ∘ e.symm) ∘ e = x := by
      funext b
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hcomp]
  · exact fun h => h.preimage_comp e

/-- Cartesian product (on `α ⊕ β → ℝ`) of two real-definable sets. -/
theorem prod_sum {A : Set (α → ℝ)} {B : Set (β → ℝ)}
    (hA : IsRealDefinable A) (hB : IsRealDefinable B) :
    IsRealDefinable {z : α ⊕ β → ℝ | z ∘ Sum.inl ∈ A ∧ z ∘ Sum.inr ∈ B} :=
  (hA.preimage_comp Sum.inl).inter (hB.preimage_comp Sum.inr)

/-- Fixing the `β`-coordinates in a real-definable set on `α ⊕ β → ℝ`. -/
theorem slice_right {E : Set (α ⊕ β → ℝ)} (hE : IsRealDefinable E) (y : β → ℝ) :
    IsRealDefinable {x : α → ℝ | Sum.elim x y ∈ E} := by
  refine (hE.preimage_eval (Sum.elim MvPolynomial.X (fun b => MvPolynomial.C (y b)))).congr
    fun x => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have heq : (fun ab => MvPolynomial.eval x
      (Sum.elim MvPolynomial.X (fun b => MvPolynomial.C (y b)) ab)) = Sum.elim x y := by
    funext ab
    cases ab with
    | inl a => simp only [Sum.elim_inl, MvPolynomial.eval_X]
    | inr b => simp only [Sum.elim_inr, MvPolynomial.eval_C]
  rw [heq]

/-- Fixing the `α`-coordinates in a real-definable set on `α ⊕ β → ℝ`. -/
theorem slice_left {E : Set (α ⊕ β → ℝ)} (hE : IsRealDefinable E) (x : α → ℝ) :
    IsRealDefinable {y : β → ℝ | Sum.elim x y ∈ E} := by
  refine (hE.preimage_eval (Sum.elim (fun a => MvPolynomial.C (x a)) MvPolynomial.X)).congr
    fun y => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have heq : (fun ab => MvPolynomial.eval y
      (Sum.elim (fun a => MvPolynomial.C (x a)) MvPolynomial.X ab)) = Sum.elim x y := by
    funext ab
    cases ab with
    | inl a => simp only [Sum.elim_inl, MvPolynomial.eval_C]
    | inr b => simp only [Sum.elim_inr, MvPolynomial.eval_X]
  rw [heq]

/-- Fixing the `none` coordinate in a real-definable set on `Option α → ℝ`. -/
theorem slice_option {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) (y : ℝ) :
    IsRealDefinable {x : α → ℝ | Option.elim' y x ∈ E} := by
  refine (hE.preimage_eval (Option.elim' (MvPolynomial.C y) MvPolynomial.X)).congr fun x => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have heq : (fun o => MvPolynomial.eval x
      (Option.elim' (MvPolynomial.C y) MvPolynomial.X o)) = Option.elim' y x := by
    funext o
    cases o with
    | none => simp only [Option.elim'_none, MvPolynomial.eval_C]
    | some a => simp only [Option.elim'_some, MvPolynomial.eval_X]
  rw [heq]

/-- Fixing the `some` coordinates in a real-definable set on `Option α → ℝ`. -/
theorem fiber_option {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) (x : α → ℝ) :
    IsRealDefinable {y : Unit → ℝ | Option.elim' (y ()) x ∈ E} := by
  refine (hE.preimage_eval
    (Option.elim' (MvPolynomial.X ()) (fun a => MvPolynomial.C (x a)))).congr fun y => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have heq : (fun o => MvPolynomial.eval y
      (Option.elim' (MvPolynomial.X ()) (fun a => MvPolynomial.C (x a)) o)) =
      Option.elim' (y ()) x := by
    funext o
    cases o with
    | none => simp only [Option.elim'_none, MvPolynomial.eval_X]
    | some a => simp only [Option.elim'_some, MvPolynomial.eval_C]
  rw [heq]

/-! ### Quantifier closure `(S1)` -/

/-- Existential projection of one real coordinate (`Option.none`). -/
theorem exists_option {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) :
    IsRealDefinable {x : α → ℝ | ∃ y : ℝ, Option.elim' y x ∈ E} := by
  rcases hE with ⟨φ, hφ⟩
  exact ⟨.ex φ, fun x => by simp only [Set.mem_ofPred_eq, RealFormula.eval_ex, hφ]⟩

/-- Universal projection of one real coordinate (`Option.none`). -/
theorem forall_option {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) :
    IsRealDefinable {x : α → ℝ | ∀ y : ℝ, Option.elim' y x ∈ E} :=
  (exists_option hE.compl).compl.congr fun x => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_not]

/-- Existential projection of any finite coordinate block `β` — property `(S1)` unconditionally. -/
theorem exists_sum {E : Set (α ⊕ β → ℝ)} [Finite β] (hE : IsRealDefinable E) :
    IsRealDefinable {x : α → ℝ | ∃ y : β → ℝ, Sum.elim x y ∈ E} := by
  have : Fintype β := Fintype.ofFinite β
  refine @Fintype.induction_empty_option
    (fun β => ∀ {α : Type u} {E : Set (α ⊕ β → ℝ)},
      IsRealDefinable E → IsRealDefinable {x : α → ℝ | ∃ y : β → ℝ, Sum.elim x y ∈ E})
    ?_ ?_ ?_ β this α E hE
  · intro β₁ β₂ _ e ih α' E' hE'
    have hE'' : IsRealDefinable ((fun z : α' ⊕ β₁ → ℝ => z ∘ Sum.map id e.symm) ⁻¹' E') :=
      hE'.preimage_comp (Sum.map id e.symm)
    refine (ih hE'').congr fun x => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y ∘ e.symm, ?_⟩
      convert hy using 1
      funext ab
      cases ab with
      | inl a => simp only [Function.comp_apply, Sum.map_inl, id_eq, Sum.elim_inl]
      | inr b => simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
    · rintro ⟨y, hy⟩
      refine ⟨y ∘ e, ?_⟩
      convert hy using 1
      funext ab
      cases ab with
      | inl a => simp only [Function.comp_apply, Sum.map_inl, id_eq, Sum.elim_inl]
      | inr b =>
        simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, Equiv.apply_symm_apply]
  · intro α' E' hE'
    refine (hE'.slice_right PEmpty.elim).congr fun x => ?_
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨PEmpty.elim, hx⟩
    · rintro ⟨y, hy⟩
      have hy_eq : y = PEmpty.elim := funext fun b => b.elim
      exact hy_eq ▸ hy
  · intro β' _ ih α' E' hE'
    let f : α' ⊕ Option β' → Option α' ⊕ β' :=
      Sum.elim (fun a => Sum.inl (some a)) (Option.elim' (Sum.inl none) Sum.inr)
    have hE'' : IsRealDefinable ((fun z : Option α' ⊕ β' → ℝ => z ∘ f) ⁻¹' E') :=
      hE'.preimage_comp f
    have hstep : IsRealDefinable {z : Option α' → ℝ | ∃ y' : β' → ℝ, (Sum.elim z y') ∘ f ∈ E'} :=
      ih hE''
    refine (exists_option hstep).congr fun x => ?_
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y₀, y', hy⟩
      refine ⟨Option.elim' y₀ y', ?_⟩
      convert hy using 1
      funext ab
      cases ab with
      | inl a => simp only [f, Function.comp_apply, Sum.elim_inl, Option.elim'_some]
      | inr o =>
        cases o with
        | none =>
          simp only [f, Function.comp_apply, Sum.elim_inr, Option.elim'_none, Sum.elim_inl]
        | some b => simp only [f, Function.comp_apply, Sum.elim_inr, Option.elim'_some]
    · rintro ⟨y, hy⟩
      refine ⟨y none, fun b => y (some b), ?_⟩
      convert hy using 1
      funext ab
      cases ab with
      | inl a => simp only [f, Function.comp_apply, Sum.elim_inl, Option.elim'_some]
      | inr o =>
        cases o with
        | none =>
          simp only [f, Function.comp_apply, Sum.elim_inr, Option.elim'_none, Sum.elim_inl]
        | some b => simp only [f, Function.comp_apply, Sum.elim_inr, Option.elim'_some]

/-- Universal projection of any finite coordinate block `β`. -/
theorem forall_sum {E : Set (α ⊕ β → ℝ)} [Finite β] (hE : IsRealDefinable E) :
    IsRealDefinable {x : α → ℝ | ∀ y : β → ℝ, Sum.elim x y ∈ E} :=
  (exists_sum hE.compl).compl.congr fun x => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_not]

/-- Image of a real-definable set under a polynomial map between finite-dimensional spaces. -/
theorem image_eval [Finite α] [Finite β] {A : Set (α → ℝ)} (hA : IsRealDefinable A)
    (σ : β → MvPolynomial α ℝ) :
    IsRealDefinable ((fun x b => MvPolynomial.eval x (σ b)) '' A) := by
  have h1 : IsRealDefinable {z : β ⊕ α → ℝ | z ∘ Sum.inr ∈ A} :=
    hA.preimage_comp Sum.inr
  have h2 : IsRealDefinable {z : β ⊕ α → ℝ |
      ∀ b : β, MvPolynomial.eval (z ∘ Sum.inr) (σ b) = z (Sum.inl b)} := by
    have := iInter fun b : β =>
      setOf_eq (MvPolynomial.rename Sum.inr (σ b)) (MvPolynomial.X (Sum.inl b))
    refine this.congr fun z => ?_
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, MvPolynomial.eval_rename, MvPolynomial.eval_X]
  refine (exists_sum (h1.inter h2)).congr fun y => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image, Sum.elim_comp_inr, Sum.elim_inl]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  exact ⟨fun h => funext h, fun h b => congrFun h b⟩

/-- Image of a real-definable set under coordinate projection `x ↦ x ∘ f`. -/
theorem image_comp [Finite α] [Finite β] {A : Set (α → ℝ)} (hA : IsRealDefinable A) (f : β → α) :
    IsRealDefinable ((fun x : α → ℝ => x ∘ f) '' A) := by
  simpa only [MvPolynomial.eval_X, Function.comp_def] using
    hA.image_eval (fun b => MvPolynomial.X (f b))

end IsRealDefinable

/-- Bridge from `Cslib.IsSemialgebraic`: every quantifier-free semialgebraic subset of `α → ℝ` is
first-order real-definable. (The converse for finite `α` is Tarski–Seidenberg.) -/
theorem IsSemialgebraic.isRealDefinable {α : Type u} {A : Set (α → ℝ)}
    (h : IsSemialgebraic A) : IsRealDefinable A := by
  induction h with
  | setOf_pos f => exact IsRealDefinable.setOf_pos f
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | compl _ ih => exact ih.compl

/-! ### First-order real-definable functions -/

/-- A function `g : (α → ℝ) → (β → ℝ)` is **real-definable on `D`** if its domain `D` and graph
`{(x, g x) | x ∈ D} ⊆ (α ⊕ β → ℝ)` are real-definable. -/
def IsRealDefinableFunOn {α : Type u} {β : Type v}
    (D : Set (α → ℝ)) (g : (α → ℝ) → (β → ℝ)) : Prop :=
  IsRealDefinable D ∧
    IsRealDefinable {z : α ⊕ β → ℝ | z ∘ Sum.inl ∈ D ∧ g (z ∘ Sum.inl) = z ∘ Sum.inr}

/-- A scalar function `g : (α → ℝ) → ℝ` is **real-definable on `D`** if its domain `D` and graph
`{(x, g x) | x ∈ D} ⊆ (Option α → ℝ)` are real-definable. -/
def IsRealDefinableOn {α : Type u} (D : Set (α → ℝ)) (g : (α → ℝ) → ℝ) : Prop :=
  IsRealDefinable D ∧
    IsRealDefinable {z : Option α → ℝ | z ∘ some ∈ D ∧ g (z ∘ some) = z none}

theorem isRealDefinableFunOn_iff {α : Type u} {β : Type v}
    {D : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)} :
    IsRealDefinableFunOn D g ↔
      IsRealDefinable D ∧
        IsRealDefinable {z : α ⊕ β → ℝ | z ∘ Sum.inl ∈ D ∧ g (z ∘ Sum.inl) = z ∘ Sum.inr} :=
  Iff.rfl

theorem isRealDefinableOn_iff {α : Type u} {D : Set (α → ℝ)} {g : (α → ℝ) → ℝ} :
    IsRealDefinableOn D g ↔
      IsRealDefinable D ∧
        IsRealDefinable {z : Option α → ℝ | z ∘ some ∈ D ∧ g (z ∘ some) = z none} :=
  Iff.rfl

/-- Scalar real-definability is equivalent to vector-valued real-definability into `Unit → ℝ`. -/
theorem isRealDefinableOn_iff_funOn {α : Type u} {D : Set (α → ℝ)} {g : (α → ℝ) → ℝ} :
    IsRealDefinableOn D g ↔ IsRealDefinableFunOn D (fun x (_ : Unit) => g x) := by
  let e : Option α ≃ α ⊕ Unit :=
    { toFun := Option.elim' (Sum.inr ()) Sum.inl
      invFun := Sum.elim some (fun _ => none)
      left_inv := fun o => by cases o <;> rfl
      right_inv := fun s => by cases s with | inl a => rfl | inr u => cases u; rfl }
  refine and_congr_right fun _ => ?_
  rw [← IsRealDefinable.comp_equiv_iff e]
  constructor <;> intro h <;> refine h.congr fun z => ?_
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have h1 : (z ∘ e) ∘ some = z ∘ Sum.inl := rfl
    have h2 : (z ∘ e) none = z (Sum.inr ()) := rfl
    rw [h1, h2]
    exact and_congr_right fun _ =>
      ⟨fun h => funext fun u => by cases u; exact h, fun h => congrFun h ()⟩
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have h1 : (z ∘ e) ∘ some = z ∘ Sum.inl := rfl
    have h2 : (z ∘ e) none = z (Sum.inr ()) := rfl
    rw [h1, h2]
    exact and_congr_right fun _ =>
      ⟨fun h => congrFun h (), fun h => funext fun u => by cases u; exact h⟩

namespace IsRealDefinableFunOn

variable {α : Type u} {β : Type v} {γ : Type w}

theorem dom {D : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)} (hg : IsRealDefinableFunOn D g) :
    IsRealDefinable D := hg.1

theorem graph {D : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)} (hg : IsRealDefinableFunOn D g) :
    IsRealDefinable {z : α ⊕ β → ℝ | z ∘ Sum.inl ∈ D ∧ g (z ∘ Sum.inl) = z ∘ Sum.inr} := hg.2

theorem mono {D D' : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)}
    (hg : IsRealDefinableFunOn D g) (hD' : IsRealDefinable D') (hsub : D' ⊆ D) :
    IsRealDefinableFunOn D' g :=
  ⟨hD', ((hD'.preimage_comp Sum.inl).inter hg.2).congr fun z => by
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hsub h1, h3⟩⟩⟩

theorem congr {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → (β → ℝ)}
    (hg : IsRealDefinableFunOn D g₁) (heq : ∀ x ∈ D, g₁ x = g₂ x) :
    IsRealDefinableFunOn D g₂ :=
  ⟨hg.1, hg.2.congr fun z => by
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hz => by rw [heq _ hz]⟩

/-- Vector-valued real-definability into a finite coordinate type `β` is equivalent to
coordinatewise scalar real-definability. -/
theorem iff_forall_coord [Finite β] {D : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)} :
    IsRealDefinableFunOn D g ↔
      IsRealDefinable D ∧ ∀ b : β, IsRealDefinableOn D (fun x => g x b) := by
  constructor
  · intro hg
    refine ⟨hg.1, fun b => ⟨hg.1, ?_⟩⟩
    have hE : IsRealDefinable {z : Option α ⊕ β → ℝ |
        (z ∘ Sum.inl) ∘ some ∈ D ∧ g ((z ∘ Sum.inl) ∘ some) = z ∘ Sum.inr ∧
        z (Sum.inr b) = z (Sum.inl none)} := by
      let f : α ⊕ β → Option α ⊕ β := Sum.map some id
      have h1 : IsRealDefinable ((fun z : Option α ⊕ β → ℝ => z ∘ f) ⁻¹'
          {w : α ⊕ β → ℝ | w ∘ Sum.inl ∈ D ∧ g (w ∘ Sum.inl) = w ∘ Sum.inr}) :=
        hg.2.preimage_comp f
      have h2 := IsRealDefinable.setOf_eq (α := Option α ⊕ β)
        (MvPolynomial.X (Sum.inr b)) (MvPolynomial.X (Sum.inl none))
      refine (h1.inter h2).congr fun z => ?_
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, MvPolynomial.eval_X]
      have hfl : (z ∘ f) ∘ Sum.inl = (z ∘ Sum.inl) ∘ some := rfl
      have hfr : (z ∘ f) ∘ Sum.inr = z ∘ Sum.inr := rfl
      rw [hfl, hfr, and_assoc]
    refine (IsRealDefinable.exists_sum hE).congr fun w => ?_
    simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Sum.elim_inl]
    constructor
    · rintro ⟨y, hw, hy, hby⟩
      exact ⟨hw, by rw [hy, hby]⟩
    · rintro ⟨hw, hgb⟩
      exact ⟨g (w ∘ some), hw, rfl, hgb⟩
  · rintro ⟨hD, hcoords⟩
    refine ⟨hD, ?_⟩
    have h_all : IsRealDefinable (⋂ b : β,
        {z : α ⊕ β → ℝ | z ∘ Sum.inl ∈ D ∧ g (z ∘ Sum.inl) b = z (Sum.inr b)}) := by
      refine IsRealDefinable.iInter fun b => ?_
      let f : Option α → α ⊕ β := Option.elim' (Sum.inr b) Sum.inl
      refine ((hcoords b).2.preimage_comp f).congr fun z => ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have h1 : (z ∘ f) ∘ some = z ∘ Sum.inl := rfl
      have h2 : (z ∘ f) none = z (Sum.inr b) := rfl
      rw [h1, h2]
    refine ((hD.preimage_comp Sum.inl).inter h_all).congr fun z => ?_
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hall⟩
      exact ⟨hz, funext fun b => (hall b).2⟩
    · rintro ⟨hz, hfun⟩
      exact ⟨hz, fun b => ⟨hz, congrFun hfun b⟩⟩

/-- Image of a real-definable subset under a real-definable map. -/
theorem image [Finite α] {D A : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)}
    (hg : IsRealDefinableFunOn D g) (hA : IsRealDefinable A) (hsub : A ⊆ D) :
    IsRealDefinable (g '' A) := by
  have hE : IsRealDefinable {z : β ⊕ α → ℝ |
      z ∘ Sum.inr ∈ A ∧ g (z ∘ Sum.inr) = z ∘ Sum.inl} := by
    have h1 := hA.preimage_comp (Sum.inr : α → β ⊕ α)
    have h2 := hg.2.preimage_comp (Sum.swap : α ⊕ β → β ⊕ α)
    refine (h1.inter h2).congr fun z => ?_
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    have hl : (z ∘ Sum.swap) ∘ Sum.inl = z ∘ Sum.inr := rfl
    have hr : (z ∘ Sum.swap) ∘ Sum.inr = z ∘ Sum.inl := rfl
    rw [hl, hr]
    exact ⟨fun ⟨ha, _, heq⟩ => ⟨ha, heq⟩, fun ⟨ha, heq⟩ => ⟨ha, hsub ha, heq⟩⟩
  refine (IsRealDefinable.exists_sum hE).congr fun y => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_image, Sum.elim_comp_inr, Sum.elim_comp_inl]

/-- Preimage of a real-definable set (intersected with `D`) under a real-definable map. -/
theorem preimage [Finite β] {D : Set (α → ℝ)} {B : Set (β → ℝ)} {g : (α → ℝ) → (β → ℝ)}
    (hg : IsRealDefinableFunOn D g) (hB : IsRealDefinable B) :
    IsRealDefinable {x : α → ℝ | x ∈ D ∧ g x ∈ B} := by
  have hE := hg.2.inter (hB.preimage_comp Sum.inr)
  refine (IsRealDefinable.exists_sum hE).congr fun x => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  constructor
  · rintro ⟨y, ⟨hx, hgx⟩, hy⟩
    exact ⟨hx, hgx ▸ hy⟩
  · rintro ⟨hx, hgx⟩
    exact ⟨g x, ⟨hx, rfl⟩, hgx⟩

/-- Composition of two real-definable functions. -/
theorem comp [Finite β] {D : Set (α → ℝ)} {E : Set (β → ℝ)}
    {g : (α → ℝ) → (β → ℝ)} {h : (β → ℝ) → (γ → ℝ)}
    (hh : IsRealDefinableFunOn E h) (hg : IsRealDefinableFunOn D g)
    (hmaps : ∀ x ∈ D, g x ∈ E) :
    IsRealDefinableFunOn D (h ∘ g) := by
  refine ⟨hg.1, ?_⟩
  have h1 : IsRealDefinable {z : (α ⊕ γ) ⊕ β → ℝ |
      (z ∘ Sum.inl) ∘ Sum.inl ∈ D ∧ g ((z ∘ Sum.inl) ∘ Sum.inl) = z ∘ Sum.inr} := by
    let f : α ⊕ β → (α ⊕ γ) ⊕ β := Sum.map Sum.inl id
    refine (hg.2.preimage_comp f).congr fun z => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rfl
  have h2 : IsRealDefinable {z : (α ⊕ γ) ⊕ β → ℝ |
      z ∘ Sum.inr ∈ E ∧ h (z ∘ Sum.inr) = (z ∘ Sum.inl) ∘ Sum.inr} := by
    let f : β ⊕ γ → (α ⊕ γ) ⊕ β := Sum.elim Sum.inr (fun c => Sum.inl (Sum.inr c))
    refine (hh.2.preimage_comp f).congr fun z => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rfl
  refine (IsRealDefinable.exists_sum (h1.inter h2)).congr fun w => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Function.comp_apply]
  constructor
  · rintro ⟨y, ⟨hw, hgw⟩, _, hhy⟩
    exact ⟨hw, hgw.symm ▸ hhy⟩
  · rintro ⟨hw, hhgw⟩
    exact ⟨g (w ∘ Sum.inl), ⟨hw, rfl⟩, hmaps _ hw, hhgw⟩

/-- The identity map on a real-definable domain `D` is real-definable. -/
theorem id [Finite α] {D : Set (α → ℝ)} (hD : IsRealDefinable D) :
    IsRealDefinableFunOn D _root_.id := by
  refine ⟨hD, ?_⟩
  have h1 := hD.preimage_comp (Sum.inl : α → α ⊕ α)
  have h2 : IsRealDefinable {z : α ⊕ α → ℝ | z ∘ Sum.inl = z ∘ Sum.inr} := by
    refine (IsRealDefinable.iInter fun a : α =>
      IsRealDefinable.setOf_eq (α := α ⊕ α)
        (MvPolynomial.X (Sum.inl a)) (MvPolynomial.X (Sum.inr a))).congr fun z => ?_
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, MvPolynomial.eval_X]
    exact ⟨fun h => funext h, fun h a => congrFun h a⟩
  exact h1.inter h2

/-- A constant map on a real-definable domain is real-definable. -/
theorem const [Finite β] {D : Set (α → ℝ)} (hD : IsRealDefinable D) (c : β → ℝ) :
    IsRealDefinableFunOn D (fun _ => c) := by
  refine ⟨hD, ?_⟩
  have h1 := hD.preimage_comp (Sum.inl : α → α ⊕ β)
  have h2 : IsRealDefinable {z : α ⊕ β → ℝ | c = z ∘ Sum.inr} := by
    refine (IsRealDefinable.iInter fun b : β =>
      IsRealDefinable.setOf_eq (α := α ⊕ β)
        (MvPolynomial.C (c b)) (MvPolynomial.X (Sum.inr b))).congr fun z => ?_
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact ⟨fun h => funext h, fun h b => congrFun h b⟩
  exact h1.inter h2

/-- A polynomial map `x ↦ (eval x (σ b))_b` is real-definable on any real-definable domain `D`. -/
theorem eval_mvPolynomial [Finite β] {D : Set (α → ℝ)} (hD : IsRealDefinable D)
    (σ : β → MvPolynomial α ℝ) :
    IsRealDefinableFunOn D (fun x b => MvPolynomial.eval x (σ b)) := by
  refine ⟨hD, ?_⟩
  have h1 := hD.preimage_comp (Sum.inl : α → α ⊕ β)
  have h2 : IsRealDefinable {z : α ⊕ β → ℝ |
      (fun b => MvPolynomial.eval (z ∘ Sum.inl) (σ b)) = z ∘ Sum.inr} := by
    refine (IsRealDefinable.iInter fun b : β =>
      IsRealDefinable.setOf_eq (α := α ⊕ β)
        (MvPolynomial.rename Sum.inl (σ b)) (MvPolynomial.X (Sum.inr b))).congr fun z => ?_
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, MvPolynomial.eval_rename, MvPolynomial.eval_X]
    exact ⟨fun h => funext h, fun h b => congrFun h b⟩
  exact h1.inter h2

/-- If `g` is real-definable and injective on `D`, then its inverse on `g '' D` is
real-definable. -/
theorem exists_inv_of_injOn [Finite α] {D : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)}
    (hg : IsRealDefinableFunOn D g) (hinj : Set.InjOn g D) :
    ∃ h : (β → ℝ) → (α → ℝ),
      IsRealDefinableFunOn (g '' D) h ∧
      (∀ x ∈ D, h (g x) = x) ∧
      (∀ y ∈ g '' D, h y ∈ D ∧ g (h y) = y) := by
  classical
  let h : (β → ℝ) → (α → ℝ) := fun y => if hy : y ∈ g '' D then hy.choose else 0
  have hh_spec : ∀ y (hy : y ∈ g '' D), h y ∈ D ∧ g (h y) = y := fun y hy => by
    simp only [h, hy, ↓reduceDIte]
    exact hy.choose_spec
  have hleft : ∀ x ∈ D, h (g x) = x := fun x hx => by
    have hgx : g x ∈ g '' D := ⟨x, hx, rfl⟩
    exact hinj (hh_spec _ hgx).1 hx (hh_spec _ hgx).2
  refine ⟨h, ⟨hg.image hg.1 subset_rfl, ?_⟩, hleft, hh_spec⟩
  refine (hg.2.preimage_comp (Sum.swap : α ⊕ β → β ⊕ α)).congr fun z => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hl : (z ∘ Sum.swap) ∘ Sum.inl = z ∘ Sum.inr := rfl
  have hr : (z ∘ Sum.swap) ∘ Sum.inr = z ∘ Sum.inl := rfl
  rw [hl, hr]
  constructor
  · rintro ⟨hx, hgx⟩
    exact ⟨⟨z ∘ Sum.inr, hx, hgx⟩, hgx ▸ hleft _ hx⟩
  · rintro ⟨hy, hhy⟩
    have hsp := hh_spec _ hy
    rw [hhy] at hsp
    exact hsp

end IsRealDefinableFunOn

namespace IsRealDefinableOn

variable {α : Type u} {β : Type v}

theorem dom {D : Set (α → ℝ)} {g : (α → ℝ) → ℝ} (hg : IsRealDefinableOn D g) :
    IsRealDefinable D := hg.1

theorem graph {D : Set (α → ℝ)} {g : (α → ℝ) → ℝ} (hg : IsRealDefinableOn D g) :
    IsRealDefinable {z : Option α → ℝ | z ∘ some ∈ D ∧ g (z ∘ some) = z none} := hg.2

theorem mono {D D' : Set (α → ℝ)} {g : (α → ℝ) → ℝ}
    (hg : IsRealDefinableOn D g) (hD' : IsRealDefinable D') (hsub : D' ⊆ D) :
    IsRealDefinableOn D' g :=
  ⟨hD', ((hD'.preimage_comp some).inter hg.2).congr fun z => by
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hsub h1, h3⟩⟩⟩

theorem congr {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg : IsRealDefinableOn D g₁) (heq : ∀ x ∈ D, g₁ x = g₂ x) :
    IsRealDefinableOn D g₂ :=
  ⟨hg.1, hg.2.congr fun z => by
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hz => by rw [heq _ hz]⟩

theorem eval_mvPolynomial {D : Set (α → ℝ)} (hD : IsRealDefinable D) (p : MvPolynomial α ℝ) :
    IsRealDefinableOn D (fun x => MvPolynomial.eval x p) := by
  refine ⟨hD, ?_⟩
  have h1 := hD.preimage_comp (some : α → Option α)
  have h2 := IsRealDefinable.setOf_eq (MvPolynomial.rename some p) (MvPolynomial.X none)
  refine (h1.inter h2).congr fun z => ?_
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    MvPolynomial.eval_rename, MvPolynomial.eval_X]

theorem const {D : Set (α → ℝ)} (hD : IsRealDefinable D) (c : ℝ) :
    IsRealDefinableOn D (fun _ => c) := by
  simpa only [MvPolynomial.eval_C] using eval_mvPolynomial hD (MvPolynomial.C c)

theorem coord {D : Set (α → ℝ)} (hD : IsRealDefinable D) (i : α) :
    IsRealDefinableOn D (fun x => x i) := by
  simpa only [MvPolynomial.eval_X] using eval_mvPolynomial hD (MvPolynomial.X i)

theorem comp_fun [Finite β] {D : Set (α → ℝ)} {E : Set (β → ℝ)}
    {f : (α → ℝ) → (β → ℝ)} {g : (β → ℝ) → ℝ}
    (hg : IsRealDefinableOn E g) (hf : IsRealDefinableFunOn D f)
    (hmaps : ∀ x ∈ D, f x ∈ E) :
    IsRealDefinableOn D (g ∘ f) := by
  rw [isRealDefinableOn_iff_funOn] at hg ⊢
  exact hg.comp hf hmaps

/-- Binary combinator for scalar real-definable functions given a definable relation `R ⊆ Fin 3 → ℝ`
characterizing the output coordinate `2` in terms of inputs `0` and `1`. -/
private theorem binary_op {D : Set (α → ℝ)} {g₁ g₂ h : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂)
    {R : Set (Fin 3 → ℝ)} (hR : IsRealDefinable R)
    (hspec : ∀ x ∈ D, ∀ y : ℝ, h x = y ↔ ![g₁ x, g₂ x, y] ∈ R) :
    IsRealDefinableOn D h := by
  refine ⟨hg₁.1, ?_⟩
  let lift₂ : Option α → Option (Option (Option α)) :=
    Option.elim' none (fun a => some (some (some a)))
  let lift₁' : Option α → Option (Option (Option α)) :=
    Option.elim' (some none) (fun a => some (some (some a)))
  let relMap : Fin 3 → Option (Option (Option α)) :=
    ![some none, none, some (some none)]
  have hA : IsRealDefinable {z : Option (Option (Option α)) → ℝ |
      (z ∘ lift₁') ∘ some ∈ D ∧ g₁ ((z ∘ lift₁') ∘ some) = z (some none)} := by
    refine (hg₁.2.preimage_comp lift₁').congr fun z => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, lift₁', Function.comp_apply, Option.elim'_none]
  have hB : IsRealDefinable {z : Option (Option (Option α)) → ℝ |
      (z ∘ lift₂) ∘ some ∈ D ∧ g₂ ((z ∘ lift₂) ∘ some) = z none} := by
    refine (hg₂.2.preimage_comp lift₂).congr fun z => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, lift₂, Function.comp_apply, Option.elim'_none]
  have hC : IsRealDefinable ((fun z : Option (Option (Option α)) → ℝ => z ∘ relMap) ⁻¹' R) :=
    hR.preimage_comp relMap
  have hex := IsRealDefinable.exists_option (IsRealDefinable.exists_option ((hA.inter hB).inter hC))
  refine hex.congr fun w => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨u₁, u₂, ⟨⟨hw, hu₁⟩, ⟨_, hu₂⟩⟩, hr⟩
    have hw' : w ∘ some ∈ D := hw
    have hu₁' : g₁ (w ∘ some) = u₁ := hu₁
    have hu₂' : g₂ (w ∘ some) = u₂ := hu₂
    have hvec : Option.elim' u₂ (Option.elim' u₁ w) ∘ relMap =
        ![g₁ (w ∘ some), g₂ (w ∘ some), w none] := by
      funext i
      match i with
      | ⟨0, _⟩ => exact hu₁'.symm
      | ⟨1, _⟩ => exact hu₂'.symm
      | ⟨2, _⟩ => rfl
    exact ⟨hw', (hspec _ hw' (w none)).mpr (hvec ▸ hr)⟩
  · rintro ⟨hw, hhy⟩
    refine ⟨g₁ (w ∘ some), g₂ (w ∘ some), ⟨⟨hw, rfl⟩, ⟨hw, rfl⟩⟩, ?_⟩
    have hvec : Option.elim' (g₂ (w ∘ some)) (Option.elim' (g₁ (w ∘ some)) w) ∘ relMap =
        ![g₁ (w ∘ some), g₂ (w ∘ some), w none] := by
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    rw [hvec]
    exact (hspec _ hw (w none)).mp hhy

theorem add {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂) :
    IsRealDefinableOn D (fun x => g₁ x + g₂ x) :=
  binary_op hg₁ hg₂
    (IsRealDefinable.setOf_eq (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 2))
    fun _ _ _ => by
      simp only [Set.mem_ofPred_eq, map_add, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

theorem sub {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂) :
    IsRealDefinableOn D (fun x => g₁ x - g₂ x) :=
  binary_op hg₁ hg₂
    (IsRealDefinable.setOf_eq (MvPolynomial.X 0 - MvPolynomial.X 1) (MvPolynomial.X 2))
    fun _ _ _ => by
      simp only [Set.mem_ofPred_eq, map_sub, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

theorem neg {D : Set (α → ℝ)} {g : (α → ℝ) → ℝ} (hg : IsRealDefinableOn D g) :
    IsRealDefinableOn D (fun x => -g x) := by
  simpa only [zero_sub] using (const hg.1 0).sub hg

theorem mul {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂) :
    IsRealDefinableOn D (fun x => g₁ x * g₂ x) :=
  binary_op hg₁ hg₂
    (IsRealDefinable.setOf_eq (MvPolynomial.X 0 * MvPolynomial.X 1) (MvPolynomial.X 2))
    fun _ _ _ => by
      simp only [Set.mem_ofPred_eq, map_mul, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Quotient of two real-definable scalar functions (using Lean's `x / 0 = 0` convention). -/
theorem div {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂) :
    IsRealDefinableOn D (fun x => g₁ x / g₂ x) := by
  have hR : IsRealDefinable {v : Fin 3 → ℝ |
      (v 1 = 0 ∧ v 2 = 0) ∨ (v 1 ≠ 0 ∧ v 2 * v 1 = v 0)} := by
    have h0 := (IsRealDefinable.setOf_eq_zero (MvPolynomial.X (1 : Fin 3))).inter
      (IsRealDefinable.setOf_eq_zero (MvPolynomial.X (2 : Fin 3)))
    have h1 := (IsRealDefinable.setOf_ne (MvPolynomial.X (1 : Fin 3)) 0).inter
      (IsRealDefinable.setOf_eq (MvPolynomial.X 2 * MvPolynomial.X 1) (MvPolynomial.X 0))
    refine (h0.union h1).congr fun v => ?_
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, map_mul, map_zero,
      MvPolynomial.eval_X]
  refine binary_op hg₁ hg₂ hR fun x _ y => ?_
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases h0 : g₂ x = 0
  · simp only [h0, div_zero, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    exact eq_comm
  · simp only [h0, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    constructor
    · intro h; rw [← h, div_mul_cancel₀ _ h0]
    · intro h; exact (div_eq_iff h0).mpr h.symm

/-- Absolute value of a real-definable scalar function. -/
theorem abs {D : Set (α → ℝ)} {g : (α → ℝ) → ℝ} (hg : IsRealDefinableOn D g) :
    IsRealDefinableOn D (fun x => |g x|) := by
  have hR : IsRealDefinable {v : Fin 3 → ℝ |
      (0 ≤ v 0 ∧ v 2 = v 0) ∨ (v 0 < 0 ∧ v 2 = -v 0)} := by
    have h1 := (IsRealDefinable.setOf_nonneg (MvPolynomial.X (0 : Fin 3))).inter
      (IsRealDefinable.setOf_eq (MvPolynomial.X 2) (MvPolynomial.X 0))
    have h2 := (IsRealDefinable.setOf_lt (MvPolynomial.X (0 : Fin 3)) 0).inter
      (IsRealDefinable.setOf_eq (MvPolynomial.X 2) (-MvPolynomial.X 0))
    refine (h1.union h2).congr fun v => ?_
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, map_zero, map_neg,
      MvPolynomial.eval_X]
  refine binary_op hg hg hR fun x _ y => ?_
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val]
  by_cases h0 : 0 ≤ g x
  · rw [abs_of_nonneg h0]
    simp only [h0, true_and, not_lt.mpr h0, false_and, or_false]
    exact eq_comm
  · have hlt : g x < 0 := lt_of_not_ge h0
    rw [abs_of_neg hlt]
    simp only [h0, false_and, hlt, true_and, false_or]
    exact eq_comm

/-- Square root of a real-definable scalar function (using Lean's `Real.sqrt u = 0` for
`u ≤ 0`). -/
theorem sqrt {D : Set (α → ℝ)} {g : (α → ℝ) → ℝ} (hg : IsRealDefinableOn D g) :
    IsRealDefinableOn D (fun x => Real.sqrt (g x)) := by
  have hR : IsRealDefinable {v : Fin 3 → ℝ |
      (v 0 ≤ 0 ∧ v 2 = 0) ∨ (0 < v 0 ∧ 0 ≤ v 2 ∧ v 2 * v 2 = v 0)} := by
    have h1 := (IsRealDefinable.setOf_nonpos (MvPolynomial.X (0 : Fin 3))).inter
      (IsRealDefinable.setOf_eq_zero (MvPolynomial.X (2 : Fin 3)))
    have h2 := ((IsRealDefinable.setOf_pos (MvPolynomial.X (0 : Fin 3))).inter
      (IsRealDefinable.setOf_nonneg (MvPolynomial.X (2 : Fin 3)))).inter
      (IsRealDefinable.setOf_eq (MvPolynomial.X 2 * MvPolynomial.X 2) (MvPolynomial.X 0))
    refine (h1.union h2).congr fun v => ?_
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, map_mul,
      MvPolynomial.eval_X, and_assoc]
  refine binary_op hg hg hR fun x _ y => ?_
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val]
  by_cases h0 : g x ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos h0]
    simp only [h0, true_and, not_lt.mpr h0, false_and, or_false]
    exact eq_comm
  · have hpos : 0 < g x := lt_of_not_ge h0
    simp only [h0, false_and, hpos, true_and, false_or]
    constructor
    · intro h
      rw [← h]
      exact ⟨Real.sqrt_nonneg _, Real.mul_self_sqrt hpos.le⟩
    · rintro ⟨hy, hsq⟩
      rw [← hsq, Real.sqrt_mul_self hy]

theorem setOf_lt {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂) :
    IsRealDefinable {x : α → ℝ | x ∈ D ∧ g₁ x < g₂ x} := by
  have hdiff := hg₂.sub hg₁
  have hE := hdiff.2.inter (IsRealDefinable.setOf_pos (MvPolynomial.X (none : Option α)))
  refine (IsRealDefinable.exists_option hE).congr fun x => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, option_elim'_comp_some, Option.elim'_none,
    MvPolynomial.eval_X]
  constructor
  · rintro ⟨y, ⟨hx, hy⟩, hpos⟩
    exact ⟨hx, sub_pos.mp (hy.symm ▸ hpos)⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨g₂ x - g₁ x, ⟨hx, rfl⟩, sub_pos.mpr hlt⟩

theorem setOf_le {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂) :
    IsRealDefinable {x : α → ℝ | x ∈ D ∧ g₁ x ≤ g₂ x} := by
  have hdiff := hg₂.sub hg₁
  have hE := hdiff.2.inter (IsRealDefinable.setOf_nonneg (MvPolynomial.X (none : Option α)))
  refine (IsRealDefinable.exists_option hE).congr fun x => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, option_elim'_comp_some, Option.elim'_none,
    MvPolynomial.eval_X]
  constructor
  · rintro ⟨y, ⟨hx, hy⟩, hnn⟩
    exact ⟨hx, sub_nonneg.mp (hy.symm ▸ hnn)⟩
  · rintro ⟨hx, hle⟩
    exact ⟨g₂ x - g₁ x, ⟨hx, rfl⟩, sub_nonneg.mpr hle⟩

theorem setOf_eq {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂) :
    IsRealDefinable {x : α → ℝ | x ∈ D ∧ g₁ x = g₂ x} :=
  ((hg₁.setOf_le hg₂).inter (hg₂.setOf_le hg₁)).congr fun x => by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩ => ⟨hx, le_antisymm h1 h2⟩,
      fun ⟨hx, heq⟩ => ⟨⟨hx, heq.le⟩, ⟨hx, heq.ge⟩⟩⟩

end IsRealDefinableOn

/-! ### Squared Euclidean distance, metric balls, norm, and topological closure -/

/-- Squared Euclidean distance `∑ i, (x i - y i) ^ 2` between vectors in `α → ℝ`. -/
def sqDist {α : Type u} [Fintype α] (x y : α → ℝ) : ℝ :=
  ∑ i : α, (x i - y i) ^ 2

theorem sqDist_apply {α : Type u} [Fintype α] (x y : α → ℝ) :
    sqDist x y = ∑ i : α, (x i - y i) ^ 2 := by
  unfold sqDist; rfl

theorem sqDist_nonneg {α : Type u} [Fintype α] (x y : α → ℝ) : 0 ≤ sqDist x y := by
  rw [sqDist_apply]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqDist_eq_zero_iff {α : Type u} [Fintype α] {x y : α → ℝ} :
    sqDist x y = 0 ↔ x = y := by
  rw [sqDist_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    funext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
  · intro h i _
    rw [h, sub_self, sq, mul_zero]

theorem sqDist_comm {α : Type u} [Fintype α] (x y : α → ℝ) : sqDist x y = sqDist y x := by
  simp only [sqDist_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem isRealDefinableOn_sqDist {α : Type u} [Fintype α] :
    IsRealDefinableOn Set.univ (fun z : α ⊕ α → ℝ => sqDist (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
  let p : MvPolynomial (α ⊕ α) ℝ :=
    ∑ i : α, (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) ^ 2
  refine (IsRealDefinableOn.eval_mvPolynomial IsRealDefinable.univ p).congr fun z _ => ?_
  simp only [p, map_sum, map_pow, map_sub, MvPolynomial.eval_X, sqDist_apply, Function.comp_apply]

theorem isRealDefinable_setOf_sqDist_lt {α : Type u} [Fintype α] (c : α → ℝ) (r : ℝ) :
    IsRealDefinable {x : α → ℝ | sqDist x c < r} := by
  let p : MvPolynomial α ℝ := ∑ i : α, (MvPolynomial.X i - MvPolynomial.C (c i)) ^ 2
  refine (IsRealDefinable.setOf_lt p (MvPolynomial.C r)).congr fun x => ?_
  simp only [p, Set.mem_ofPred_eq, map_sum, map_pow, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, sqDist_apply]

theorem isRealDefinable_setOf_sqDist_le {α : Type u} [Fintype α] (c : α → ℝ) (r : ℝ) :
    IsRealDefinable {x : α → ℝ | sqDist x c ≤ r} := by
  let p : MvPolynomial α ℝ := ∑ i : α, (MvPolynomial.X i - MvPolynomial.C (c i)) ^ 2
  refine (IsRealDefinable.setOf_le p (MvPolynomial.C r)).congr fun x => ?_
  simp only [p, Set.mem_ofPred_eq, map_sum, map_pow, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, sqDist_apply]

/-- Every open sup-norm ball `Metric.ball c r` in `α → ℝ` (`[Fintype α]`) is real-definable. -/
theorem isRealDefinable_ball {α : Type u} [Fintype α] (c : α → ℝ) (r : ℝ) :
    IsRealDefinable (Metric.ball c r) := by
  have h1 := IsRealDefinable.const (α := α) (0 < r)
  have h2 := IsRealDefinable.iInter fun i : α =>
    (IsRealDefinable.setOf_lt (MvPolynomial.C (-r))
      (MvPolynomial.X i - MvPolynomial.C (c i))).inter
    (IsRealDefinable.setOf_lt (MvPolynomial.X i - MvPolynomial.C (c i)) (MvPolynomial.C r))
  refine (h1.inter h2).congr fun x => ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, MvPolynomial.eval_C, map_sub,
    MvPolynomial.eval_X, Metric.mem_ball]
  constructor
  · rintro ⟨hr, hi⟩
    rw [dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq, abs_lt]
    exact hi i
  · intro h
    have hr : 0 < r := lt_of_le_of_lt dist_nonneg h
    refine ⟨hr, fun i => ?_⟩
    have hi := (dist_pi_lt_iff hr).mp h i
    rw [Real.dist_eq, abs_lt] at hi
    exact hi

/-- Every closed sup-norm ball `Metric.closedBall c r` in `α → ℝ` (`[Fintype α]`) is
real-definable. -/
theorem isRealDefinable_closedBall {α : Type u} [Fintype α] (c : α → ℝ) (r : ℝ) :
    IsRealDefinable (Metric.closedBall c r) := by
  have h1 := IsRealDefinable.const (α := α) (0 ≤ r)
  have h2 := IsRealDefinable.iInter fun i : α =>
    (IsRealDefinable.setOf_le (MvPolynomial.C (-r))
      (MvPolynomial.X i - MvPolynomial.C (c i))).inter
    (IsRealDefinable.setOf_le (MvPolynomial.X i - MvPolynomial.C (c i)) (MvPolynomial.C r))
  refine (h1.inter h2).congr fun x => ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, MvPolynomial.eval_C, map_sub,
    MvPolynomial.eval_X, Metric.mem_closedBall]
  constructor
  · rintro ⟨hr, hi⟩
    rw [dist_pi_le_iff hr]
    intro i
    rw [Real.dist_eq, abs_le]
    exact hi i
  · intro h
    have hr : 0 ≤ r := le_trans dist_nonneg h
    refine ⟨hr, fun i => ?_⟩
    have hi := (dist_pi_le_iff hr).mp h i
    rw [Real.dist_eq, abs_le] at hi
    exact hi

/-- The sup-norm `x ↦ ‖x‖` on `α → ℝ` (`[Fintype α]`) is globally real-definable. -/
theorem isRealDefinableOn_norm {α : Type u} [Fintype α] :
    IsRealDefinableOn Set.univ (fun x : α → ℝ => ‖x‖) := by
  refine ⟨IsRealDefinable.univ, ?_⟩
  have hnn := IsRealDefinable.setOf_nonneg (MvPolynomial.X (none : Option α))
  have hle := IsRealDefinable.iInter fun i : α =>
    (IsRealDefinable.setOf_le (-MvPolynomial.X (none : Option α))
      (MvPolynomial.X (some i))).inter
    (IsRealDefinable.setOf_le (MvPolynomial.X (some i)) (MvPolynomial.X (none : Option α)))
  have hatt := (IsRealDefinable.setOf_eq_zero (MvPolynomial.X (none : Option α))).union
    (IsRealDefinable.iUnion fun i : α =>
      (IsRealDefinable.setOf_eq (MvPolynomial.X (some i))
        (MvPolynomial.X (none : Option α))).union
      (IsRealDefinable.setOf_eq (-MvPolynomial.X (some i))
        (MvPolynomial.X (none : Option α))))
  refine ((hnn.inter hle).inter hatt).congr fun z => ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_iUnion,
    Set.mem_univ, true_and, map_neg, MvPolynomial.eval_X]
  constructor
  · rintro ⟨⟨hr0, hbound⟩, hmax⟩
    have hnorm_le : ‖z ∘ some‖ ≤ z none := by
      rw [pi_norm_le_iff_of_nonneg hr0]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      exact hbound i
    rcases hmax with hrzero | ⟨i, hi | hi⟩
    · exact le_antisymm (hrzero ▸ hnorm_le) (hrzero ▸ norm_nonneg _)
    · refine le_antisymm hnorm_le ?_
      calc z none = z (some i) := hi.symm
        _ ≤ |z (some i)| := le_abs_self _
        _ = ‖(z ∘ some) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖z ∘ some‖ := norm_le_pi_norm (z ∘ some) i
    · refine le_antisymm hnorm_le ?_
      calc z none = -z (some i) := hi.symm
        _ ≤ |z (some i)| := neg_le_abs _
        _ = ‖(z ∘ some) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖z ∘ some‖ := norm_le_pi_norm (z ∘ some) i
  · intro heq
    rw [← heq]
    refine ⟨⟨norm_nonneg _, fun i => ?_⟩, ?_⟩
    · have hi : |z (some i)| ≤ ‖z ∘ some‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (z ∘ some) i
      exact abs_le.mp hi
    · by_cases hzero : ‖z ∘ some‖ = 0
      · exact Or.inl hzero
      · right
        have hne : (Finset.univ : Finset α).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have : IsEmpty α := ⟨fun a => by
            have := Finset.mem_univ a
            rw [hempty] at this
            exact Finset.notMem_empty a this⟩
          exact hzero (norm_eq_zero.mpr (Subsingleton.elim (z ∘ some) 0))
        obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i : α => ‖(z ∘ some) i‖) hne
        have hnorm_eq : ‖z ∘ some‖ = |z (some i)| := by
          refine le_antisymm ?_ ?_
          · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
            intro j
            rw [← Real.norm_eq_abs]
            exact hi j (Finset.mem_univ j)
          · rw [← Real.norm_eq_abs]
            exact norm_le_pi_norm (z ∘ some) i
        refine ⟨i, ?_⟩
        rcases le_or_gt 0 (z (some i)) with hnn' | hneg'
        · left; rw [hnorm_eq, abs_of_nonneg hnn']
        · right; rw [hnorm_eq, abs_of_neg hneg']

namespace IsRealDefinable

/-- The topological closure of a real-definable set in `α → ℝ` (`[Finite α]`) is
real-definable. -/
theorem closure {α : Type u} [Finite α] {A : Set (α → ℝ)} (hA : IsRealDefinable A) :
    IsRealDefinable (_root_.closure A) := by
  have := Fintype.ofFinite α
  have h1 : IsRealDefinable {z : Option α ⊕ α → ℝ | z ∘ Sum.inr ∈ A} :=
    hA.preimage_comp Sum.inr
  have h2 := iInter fun i : α =>
    (setOf_lt (-MvPolynomial.X (Sum.inl none))
      (MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl (some i)))).inter
    (setOf_lt (MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl (some i)))
      (MvPolynomial.X (Sum.inl none)))
  have hbody := (setOf_pos (MvPolynomial.X (none : Option α))).imp (exists_sum (h1.inter h2))
  refine (forall_option hbody).congr fun x => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Sum.elim_comp_inr,
    Sum.elim_inr, Sum.elim_inl, Option.elim'_none, Option.elim'_some,
    map_neg, map_sub, MvPolynomial.eval_X, Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨y, hyA, hy⟩ := h ε hε
    refine ⟨y, hyA, ?_⟩
    rw [dist_comm, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq, abs_lt]
    exact hy i
  · intro h ε hε
    obtain ⟨y, hyA, hy⟩ := h ε hε
    refine ⟨y, hyA, fun i => ?_⟩
    rw [dist_comm, dist_pi_lt_iff hε] at hy
    have hi := hy i
    rw [Real.dist_eq, abs_lt] at hi
    exact hi

/-- The topological interior of a real-definable set in `α → ℝ` (`[Finite α]`) is
real-definable. -/
theorem interior {α : Type u} [Finite α] {A : Set (α → ℝ)} (hA : IsRealDefinable A) :
    IsRealDefinable (_root_.interior A) := by
  rw [interior_eq_compl_closure_compl]
  exact hA.compl.closure.compl

/-- The topological frontier of a real-definable set in `α → ℝ` (`[Finite α]`) is
real-definable. -/
theorem frontier {α : Type u} [Finite α] {A : Set (α → ℝ)} (hA : IsRealDefinable A) :
    IsRealDefinable (_root_.frontier A) :=
  hA.closure.diff hA.interior

/-! ### Slice suprema, slice infima, and squared distance to a set -/

/-- The fiberwise supremum `x ↦ sSup {t : ℝ | Option.elim' t x ∈ E}` of a real-definable set
`E ⊆ (Option α → ℝ)` is globally real-definable (following Lean's `Real.sSup` convention returning
`0` on empty or unbounded-above slices). -/
theorem sSup_option {α : Type u} {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) :
    IsRealDefinableOn Set.univ (fun x : α → ℝ => sSup {t : ℝ | Option.elim' t x ∈ E}) := by
  refine ⟨univ, ?_⟩
  let dropNone : Option α → Option (Option α) := Option.elim' none (fun a => some (some a))
  have hNonempty : IsRealDefinable {w : Option α → ℝ | ∃ t : ℝ, Option.elim' t (w ∘ some) ∈ E} :=
    (exists_option hE).preimage_comp some
  have hUpperBase : IsRealDefinable {z : Option (Option α) → ℝ |
      Option.elim' (z none) ((z ∘ some) ∘ some) ∈ E → z none ≤ z (some none)} := by
    have h1 : IsRealDefinable ((fun z : Option (Option α) → ℝ => z ∘ dropNone) ⁻¹' E) :=
      hE.preimage_comp dropNone
    have h2 := setOf_le (MvPolynomial.X (none : Option (Option α)))
      (MvPolynomial.X (some none))
    refine (h1.imp h2).congr fun z => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, MvPolynomial.eval_X]
    have hcomp : z ∘ dropNone = Option.elim' (z none) ((z ∘ some) ∘ some) := by
      funext o; cases o <;> rfl
    rw [hcomp]
  have hUpper : IsRealDefinable {w : Option α → ℝ |
      ∀ t : ℝ, Option.elim' t (w ∘ some) ∈ E → t ≤ w none} :=
    (forall_option hUpperBase).congr fun w => by
      simp only [Set.mem_ofPred_eq, Option.elim'_none, Option.elim'_some, option_elim'_comp_some]
  have hBdd : IsRealDefinable {w : Option α → ℝ |
      ∃ M : ℝ, ∀ t : ℝ, Option.elim' t (w ∘ some) ∈ E → t ≤ M} :=
    ((exists_option hUpper).preimage_comp some).congr fun w => by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Option.elim'_none, option_elim'_comp_some]
  have hTight : IsRealDefinable {w : Option α → ℝ |
      ∀ u : ℝ, u < w none → ∃ t : ℝ, Option.elim' t (w ∘ some) ∈ E ∧ u < t} := by
    let drop2 : Option α → Option (Option (Option α)) :=
      Option.elim' none (fun a => some (some (some a)))
    have h1 := hE.preimage_comp drop2
    have h2 := setOf_lt (MvPolynomial.X (some none : Option (Option (Option α))))
      (MvPolynomial.X none)
    have h_ex := exists_option (h1.inter h2)
    have h_imp := (setOf_lt (MvPolynomial.X (none : Option (Option α)))
      (MvPolynomial.X (some none))).imp h_ex
    refine (forall_option h_imp).congr fun w => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, MvPolynomial.eval_X,
      Option.elim'_none, Option.elim'_some]
    refine forall_congr' fun u => imp_congr_right fun _ => exists_congr fun t =>
      and_congr_left fun _ => ?_
    have hcomp : Option.elim' t (Option.elim' u w) ∘ drop2 = Option.elim' t (w ∘ some) := by
      funext o; cases o <;> rfl
    rw [hcomp]
  have hGood := ((hNonempty.inter hBdd).inter (hUpper.inter hTight))
  have hBad := (hNonempty.inter hBdd).compl.inter (setOf_eq_zero (MvPolynomial.X (none : Option α)))
  refine (hGood.union hBad).congr fun w => ?_
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
    Set.mem_univ, true_and, MvPolynomial.eval_X]
  set S : Set ℝ := {t : ℝ | Option.elim' t (w ∘ some) ∈ E}
  by_cases hNB : S.Nonempty ∧ BddAbove S
  · have hNB' : (∃ t, Option.elim' t (w ∘ some) ∈ E) ∧
        (∃ M, ∀ t, Option.elim' t (w ∘ some) ∈ E → t ≤ M) := hNB
    simp only [hNB', true_and, not_true_eq_false, false_and, or_false]
    constructor
    · rintro ⟨hup, ht⟩
      refine le_antisymm ?_ ?_
      · exact csSup_le hNB.1 fun t htS => hup t htS
      · by_contra hlt
        obtain ⟨t, htS, hgt⟩ := ht (sSup S) (not_le.mp hlt)
        exact not_lt_of_ge (le_csSup hNB.2 htS) hgt
    · intro heq
      rw [← heq]
      exact ⟨fun t htS => le_csSup hNB.2 htS, fun u hu => exists_lt_of_lt_csSup hNB.1 hu⟩
  · have hNB' : ¬ ((∃ t, Option.elim' t (w ∘ some) ∈ E) ∧
        (∃ M, ∀ t, Option.elim' t (w ∘ some) ∈ E → t ≤ M)) := hNB
    simp only [hNB', false_and, not_false_eq_true, true_and, false_or]
    have hsSup0 : sSup S = 0 := by
      rw [Real.sSup_def]
      exact dite_eq_right hNB
    rw [hsSup0]
    exact eq_comm

/-- The fiberwise infimum `x ↦ sInf {t : ℝ | Option.elim' t x ∈ E}` of a real-definable set
`E ⊆ (Option α → ℝ)` is globally real-definable. -/
theorem sInf_option {α : Type u} {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) :
    IsRealDefinableOn Set.univ (fun x : α → ℝ => sInf {t : ℝ | Option.elim' t x ∈ E}) := by
  have hnegE : IsRealDefinable {z : Option α → ℝ | Option.elim' (-z none) (z ∘ some) ∈ E} := by
    refine (hE.preimage_eval
      (Option.elim' (-MvPolynomial.X none) (fun a => MvPolynomial.X (some a)))).congr fun z => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hfun : (fun o => MvPolynomial.eval z
        (Option.elim' (-MvPolynomial.X none) (fun a => MvPolynomial.X (some a)) o)) =
        Option.elim' (-z none) (z ∘ some) := by
      funext o
      cases o with
      | none => simp only [Option.elim'_none, map_neg, MvPolynomial.eval_X]
      | some a => simp only [Option.elim'_some, MvPolynomial.eval_X, Function.comp_apply]
    rw [hfun]
  refine (sSup_option hnegE).neg.congr fun x _ => ?_
  rw [Real.sInf_def]
  congr 1

/-- Squared Euclidean distance from `x : α → ℝ` to a real-definable set `A ⊆ (α → ℝ)` is globally
real-definable. -/
theorem infSqDist {α : Type u} [Fintype α] {A : Set (α → ℝ)} (hA : IsRealDefinable A) :
    IsRealDefinableOn Set.univ (fun x : α → ℝ => sInf ((sqDist x) '' A)) := by
  have hE : IsRealDefinable {z : Option α → ℝ |
      ∃ y : α → ℝ, y ∈ A ∧ sqDist (z ∘ some) y = z none} := by
    let p : MvPolynomial (Option α ⊕ α) ℝ :=
      ∑ i : α, (MvPolynomial.X (Sum.inl (some i)) - MvPolynomial.X (Sum.inr i)) ^ 2
    have h1 := hA.preimage_comp (Sum.inr : α → Option α ⊕ α)
    have h2 := setOf_eq p (MvPolynomial.X (Sum.inl none))
    refine (exists_sum (h1.inter h2)).congr fun z => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Sum.elim_comp_inr,
      p, map_sum, map_pow, map_sub, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
      sqDist_apply, Function.comp_apply]
  refine (sInf_option hE).congr fun x _ => ?_
  congr 1

end IsRealDefinable

/-! ### Right-hand limits, continuity loci, derivatives, and critical values -/

/-- The graph of right-hand limits at `0⁺` of a scalar real-definable function `g` on `D`. -/
theorem IsRealDefinableOn.tendsto_nhdsWithin_Ioi_graph {α : Type u}
    {D : Set (Option α → ℝ)} {g : (Option α → ℝ) → ℝ} (hg : IsRealDefinableOn D g) :
    IsRealDefinable {w : Option α → ℝ |
      (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → Option.elim' ε (w ∘ some) ∈ D) ∧
      Filter.Tendsto (fun ε : ℝ => g (Option.elim' ε (w ∘ some)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (w none))} := by
  let projD : Option α → Option (Option (Option α)) :=
    Option.elim' none (fun a => some (some (some a)))
  have hdom : IsRealDefinable {w : Option α → ℝ |
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → Option.elim' ε (w ∘ some) ∈ D} := by
    have h1 := IsRealDefinable.setOf_pos (MvPolynomial.X (none : Option (Option (Option α))))
    have h2 := IsRealDefinable.setOf_lt (MvPolynomial.X (none : Option (Option (Option α))))
      (MvPolynomial.X (some none))
    have h3 : IsRealDefinable ((fun z : Option (Option (Option α)) → ℝ => z ∘ projD) ⁻¹' D) :=
      hg.1.preimage_comp projD
    have hfor := IsRealDefinable.forall_option ((h1.inter h2).imp h3)
    have hpos := IsRealDefinable.setOf_pos (MvPolynomial.X (none : Option (Option α)))
    refine (IsRealDefinable.exists_option (hpos.inter hfor)).congr fun w => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, MvPolynomial.eval_X,
      Option.elim'_none, Option.elim'_some, and_imp]
    refine exists_congr fun δ => and_congr_right fun _ => forall_congr' fun ε =>
      imp_congr_right fun _ => imp_congr_right fun _ => ?_
    have hcomp : Option.elim' ε (Option.elim' δ w) ∘ projD = Option.elim' ε (w ∘ some) := by
      funext o; cases o <;> rfl
    rw [hcomp]
  have htend : IsRealDefinable {w : Option α → ℝ |
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        ∃ v : ℝ, Option.elim' ε (w ∘ some) ∈ D ∧ g (Option.elim' ε (w ∘ some)) = v ∧
        -η < v - w none ∧ v - w none < η} := by
    let dMap : Option α → Option (Option (Option (Option (Option α)))) :=
      Option.elim' (some none) (fun a => some (some (some (some (some a)))))
    let graphMap : Option (Option α) → Option (Option (Option (Option (Option α)))) :=
      Option.elim' none dMap
    have hgraph : IsRealDefinable ((fun z => z ∘ graphMap) ⁻¹'
        {u : Option (Option α) → ℝ | u ∘ some ∈ D ∧ g (u ∘ some) = u none}) :=
      hg.2.preimage_comp graphMap
    have hbound1 := IsRealDefinable.setOf_lt
      (-MvPolynomial.X (some (some (some none)) : Option (Option (Option (Option (Option α))))))
      (MvPolynomial.X none - MvPolynomial.X (some (some (some (some none)))))
    have hbound2 := IsRealDefinable.setOf_lt
      (MvPolynomial.X none - MvPolynomial.X (some (some (some (some none)))) :
        MvPolynomial (Option (Option (Option (Option (Option α))))) ℝ)
      (MvPolynomial.X (some (some (some none))))
    have hex_v := IsRealDefinable.exists_option (hgraph.inter (hbound1.inter hbound2))
    have hε_cond := (IsRealDefinable.setOf_pos
      (MvPolynomial.X (none : Option (Option (Option (Option α)))))).inter
      (IsRealDefinable.setOf_lt
        (MvPolynomial.X (none : Option (Option (Option (Option α)))))
        (MvPolynomial.X (some none)))
    have hfor_ε := IsRealDefinable.forall_option (hε_cond.imp hex_v)
    have hex_δ := IsRealDefinable.exists_option
      ((IsRealDefinable.setOf_pos (MvPolynomial.X (none : Option (Option (Option α))))).inter
        hfor_ε)
    have hfor_η := IsRealDefinable.forall_option
      ((IsRealDefinable.setOf_pos (MvPolynomial.X (none : Option (Option α)))).imp hex_δ)
    refine hfor_η.congr fun w => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, map_neg, map_sub,
      MvPolynomial.eval_X, Option.elim'_none, Option.elim'_some]
    refine forall_congr' fun η => imp_congr_right fun _ => exists_congr fun δ =>
      and_congr_right fun _ => forall_congr' fun ε => ?_
    rw [and_imp]
    refine imp_congr_right fun _ => imp_congr_right fun _ => exists_congr fun v => ?_
    have hcomp : Option.elim' v (Option.elim' ε (Option.elim' δ (Option.elim' η w))) ∘ graphMap =
        Option.elim' v (Option.elim' ε (w ∘ some)) := by
      funext o
      cases o with
      | none => rfl
      | some o' => cases o' <;> rfl
    rw [hcomp]
    simp only [option_elim'_comp_some, Option.elim'_none, and_assoc]
  refine (hdom.inter htend).congr fun w => ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun ⟨δ₀, hδ₀, hD₀⟩ => ?_
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h η hη
    obtain ⟨δ, hδ, hbody⟩ := h η hη
    refine ⟨δ, hδ, fun ε hε_pos hε_lt => ?_⟩
    rw [Set.mem_Ioi] at hε_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_lt
    obtain ⟨v, _, hv, h1, h2⟩ := hbody ε hε_pos hε_lt
    rw [Real.dist_eq, abs_lt, hv]
    exact ⟨h1, h2⟩
  · intro h η hη
    obtain ⟨δ, hδ, hbody⟩ := h η hη
    refine ⟨min δ δ₀, lt_min hδ hδ₀, fun ε hε_pos hε_lt => ?_⟩
    have hεD : Option.elim' ε (w ∘ some) ∈ D :=
      hD₀ ε hε_pos (lt_of_lt_of_le hε_lt (min_le_right _ _))
    have hdist : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hres := hbody hε_pos hdist
    rw [Real.dist_eq, abs_lt] at hres
    exact ⟨g (Option.elim' ε (w ∘ some)), hεD, rfl, hres.1, hres.2⟩

/-- If `g : (Option α → ℝ) → ℝ` is real-definable on `D` and converges as `ε → 0⁺` to `L x` for
every `x` in a real-definable set `V` (with `(x, ε) ∈ D` for sufficiently small `ε > 0`), then `L`
is real-definable on `V`. -/
theorem IsRealDefinableOn.lim_nhdsWithin_Ioi {α : Type u}
    {D : Set (Option α → ℝ)} {g : (Option α → ℝ) → ℝ} {V : Set (α → ℝ)} {L : (α → ℝ) → ℝ}
    (hg : IsRealDefinableOn D g) (hV : IsRealDefinable V)
    (hdom : ∀ x ∈ V, ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → Option.elim' ε x ∈ D)
    (hlim : ∀ x ∈ V, Filter.Tendsto (fun ε : ℝ => g (Option.elim' ε x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (L x))) :
    IsRealDefinableOn V L := by
  refine ⟨hV, ((hV.preimage_comp some).inter hg.tendsto_nhdsWithin_Ioi_graph).congr fun w => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hw, _, htend⟩
    exact ⟨hw, tendsto_nhds_unique (hlim _ hw) htend⟩
  · rintro ⟨hw, hLw⟩
    exact ⟨hw, hdom _ hw, hLw ▸ hlim _ hw⟩

/-- The set of points in `D` where a real-definable map `g : (α → ℝ) → (β → ℝ)` is continuous
within `D` is real-definable. -/
theorem IsRealDefinableFunOn.setOf_continuousWithinAt {α : Type u} {β : Type v}
    [Finite α] [Finite β] {D : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)}
    (hg : IsRealDefinableFunOn D g) :
    IsRealDefinable {x : α → ℝ | x ∈ D ∧ ContinuousWithinAt g D x} := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have h_graph_cont : IsRealDefinable {p : α ⊕ β → ℝ |
      p ∘ Sum.inl ∈ D ∧ g (p ∘ Sum.inl) = p ∘ Sum.inr ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y : α → ℝ, y ∈ D → (∀ i : α, -δ < y i - p (Sum.inl i) ∧ y i - p (Sum.inl i) < δ) →
          ∃ vy : β → ℝ, (y ∈ D ∧ g y = vy) ∧
            ∀ j : β, -ε < vy j - p (Sum.inr j) ∧ vy j - p (Sum.inr j) < ε} := by
    let V := (Option (Option (α ⊕ β)) ⊕ α) ⊕ β
    let gMap : α ⊕ β → V :=
      Sum.elim (fun a => Sum.inl (Sum.inr a)) Sum.inr
    have hg_vy : IsRealDefinable ((fun z : V → ℝ => z ∘ gMap) ⁻¹'
        {u : α ⊕ β → ℝ | u ∘ Sum.inl ∈ D ∧ g (u ∘ Sum.inl) = u ∘ Sum.inr}) :=
      hg.2.preimage_comp gMap
    have hclose_vy := IsRealDefinable.iInter fun j : β =>
      (IsRealDefinable.setOf_lt
        (-MvPolynomial.X (Sum.inl (Sum.inl (some none)) : V))
        (MvPolynomial.X (Sum.inr j) -
          MvPolynomial.X (Sum.inl (Sum.inl (some (some (Sum.inr j))))))).inter
      (IsRealDefinable.setOf_lt
        (MvPolynomial.X (Sum.inr j : V) -
          MvPolynomial.X (Sum.inl (Sum.inl (some (some (Sum.inr j))))))
        (MvPolynomial.X (Sum.inl (Sum.inl (some none)))))
    have hex_vy := IsRealDefinable.exists_sum (hg_vy.inter hclose_vy)
    have hyD : IsRealDefinable {z : Option (Option (α ⊕ β)) ⊕ α → ℝ | z ∘ Sum.inr ∈ D} :=
      hg.1.preimage_comp Sum.inr
    have hclose_y := IsRealDefinable.iInter fun i : α =>
      (IsRealDefinable.setOf_lt
        (-MvPolynomial.X (Sum.inl none : Option (Option (α ⊕ β)) ⊕ α))
        (MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl (some (some (Sum.inl i)))))).inter
      (IsRealDefinable.setOf_lt
        (MvPolynomial.X (Sum.inr i : Option (Option (α ⊕ β)) ⊕ α) -
          MvPolynomial.X (Sum.inl (some (some (Sum.inl i)))))
        (MvPolynomial.X (Sum.inl none)))
    have hfor_y := IsRealDefinable.forall_sum ((hyD.inter hclose_y).imp hex_vy)
    have hex_δ := IsRealDefinable.exists_option
      ((IsRealDefinable.setOf_pos (MvPolynomial.X (none : Option (Option (α ⊕ β))))).inter hfor_y)
    have hfor_ε := IsRealDefinable.forall_option
      ((IsRealDefinable.setOf_pos (MvPolynomial.X (none : Option (α ⊕ β)))).imp hex_δ)
    refine (hg.2.inter hfor_ε).congr fun p => ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter,
      Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr,
      Option.elim'_none, Option.elim'_some, map_neg, map_sub, MvPolynomial.eval_X,
      and_imp, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun ε => imp_congr_right fun _ => exists_congr fun δ =>
        and_congr_right fun _ => forall_congr' fun y => imp_congr_right fun _ =>
          imp_congr_right fun _ => exists_congr fun vy => and_congr_left fun _ => ?_
    have hcomp : Sum.elim (Sum.elim (Option.elim' δ (Option.elim' ε p)) y) vy ∘ gMap =
        Sum.elim y vy := by
      funext ab; cases ab <;> rfl
    rw [hcomp]
    simp only [Sum.elim_comp_inl]
  refine (IsRealDefinable.exists_sum h_graph_cont).congr fun x => ?_
  simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨vx, hx, hgx, hcont⟩
    refine ⟨hx, ?_⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hbody⟩ := hcont ε hε
    refine ⟨δ, hδ, fun y hyD hdy => ?_⟩
    rw [dist_pi_lt_iff hδ] at hdy
    have hdy' : ∀ i : α, -δ < y i - x i ∧ y i - x i < δ := fun i => by
      have hi := hdy i
      rw [Real.dist_eq, abs_lt] at hi
      exact hi
    obtain ⟨vy, ⟨_, hgy⟩, hvy⟩ := hbody y hyD hdy'
    rw [dist_pi_lt_iff hε]
    intro j
    rw [Real.dist_eq, abs_lt, hgy, hgx]
    exact hvy j
  · rintro ⟨hx, hcont⟩
    refine ⟨g x, hx, rfl, ?_⟩
    rw [Metric.continuousWithinAt_iff] at hcont
    intro ε hε
    obtain ⟨δ, hδ, hbody⟩ := hcont ε hε
    refine ⟨δ, hδ, fun y hyD hdy => ?_⟩
    have hdist : dist y x < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      rw [Real.dist_eq, abs_lt]
      exact hdy i
    have hres := hbody hyD hdist
    rw [dist_pi_lt_iff hε] at hres
    refine ⟨g y, ⟨hyD, rfl⟩, fun j => ?_⟩
    have hj := hres j
    rw [Real.dist_eq, abs_lt] at hj
    exact hj

/-- On an open real-definable set `O`, the locus where a real-definable map is continuous is
real-definable. -/
theorem IsRealDefinableFunOn.setOf_continuousAt_of_isOpen {α : Type u} {β : Type v}
    [Finite α] [Finite β] {O : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)}
    (hO : IsOpen O) (hg : IsRealDefinableFunOn O g) :
    IsRealDefinable {x : α → ℝ | x ∈ O ∧ ContinuousAt g x} :=
  hg.setOf_continuousWithinAt.congr fun x => by
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hx => continuousWithinAt_iff_continuousAt (hO.mem_nhds hx)

/-! ### Fréchet derivatives and critical values -/

/-- Continuous linear map `(α → ℝ) →L[ℝ] (β → ℝ)` represented by a matrix `M : β × α → ℝ`. -/
private noncomputable def matrixToCLM {α : Type u} {β : Type v} [Fintype α]
    (M : β × α → ℝ) : (α → ℝ) →L[ℝ] (β → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v j => ∑ i : α, M (j, i) * v i
      map_add' := fun u v => by
        funext j
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring }

private theorem matrixToCLM_apply {α : Type u} {β : Type v} [Fintype α]
    (M : β × α → ℝ) (v : α → ℝ) (j : β) :
    matrixToCLM M v j = ∑ i : α, M (j, i) * v i := rfl

private theorem clm_eq_matrixToCLM {α : Type u} {β : Type v} [Fintype α]
    [DecidableEq α] (L : (α → ℝ) →L[ℝ] (β → ℝ)) :
    L = matrixToCLM (fun p : β × α => L (Pi.single p.2 1) p.1) := by
  ext v j
  rw [matrixToCLM_apply]
  have hv : v = ∑ i : α, v i • Pi.single i (1 : ℝ) := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem pi_norm_le_mul_pi_norm_iff {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    {ε : ℝ} (hε : 0 < ε) (v : β → ℝ) (h : α → ℝ) :
    ‖v‖ ≤ ε * ‖h‖ ↔ ∀ j : β, v j = 0 ∨ ∃ i : α, (v j) ^ 2 ≤ ε ^ 2 * (h i) ^ 2 := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (norm_nonneg h))]
  refine forall_congr' fun j => ?_
  rw [Real.norm_eq_abs]
  constructor
  · intro hv
    by_cases hv0 : v j = 0
    · exact Or.inl hv0
    · right
      have hne : (Finset.univ : Finset α).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have : IsEmpty α := ⟨fun a => by
          have := Finset.mem_univ a
          rw [hempty] at this
          exact Finset.notMem_empty a this⟩
        have h0 : ‖h‖ = 0 := norm_eq_zero.mpr (Subsingleton.elim h 0)
        rw [h0, mul_zero] at hv
        exact hv0 (abs_eq_zero.mp (le_antisymm hv (abs_nonneg _)))
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i : α => ‖h i‖) hne
      have hnorm_le : ‖h‖ ≤ |h i| := by
        rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
        intro k
        rw [← Real.norm_eq_abs]
        exact hi k (Finset.mem_univ k)
      have hle : |v j| ≤ ε * |h i| := le_trans hv (mul_le_mul_of_nonneg_left hnorm_le hε.le)
      refine ⟨i, ?_⟩
      have hsq := mul_self_le_mul_self (abs_nonneg (v j)) hle
      calc (v j) ^ 2 = |v j| * |v j| := by rw [sq, abs_mul_abs_self]
        _ ≤ (ε * |h i|) * (ε * |h i|) := hsq
        _ = (ε * ε) * (|h i| * |h i|) := by ring
        _ = ε ^ 2 * (h i) ^ 2 := by rw [abs_mul_abs_self, sq, sq]
  · intro hj
    rcases hj with hv0 | ⟨i, hsq⟩
    · rw [hv0, abs_zero]
      exact mul_nonneg hε.le (norm_nonneg h)
    · have h1 : |v j| ≤ ε * |h i| := by
        have := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le,
          Real.sqrt_sq_eq_abs] at this
        exact this
      have h2 : |h i| ≤ ‖h‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm h i
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hε.le)

/-- For an open real-definable set `O ⊆ (α → ℝ)` and a real-definable map `Φ : (α → ℝ) → (β → ℝ)`,
the graph of its Fréchet derivative matrix
`{(x, M) | x ∈ O ∧ HasFDerivAt Φ (matrixToCLM M) x}` is real-definable. -/
private theorem hasFDerivAt_matrix_graph {α : Type u} {β : Type v} [Fintype α] [Finite β]
    {O : Set (α → ℝ)} {Φ : (α → ℝ) → (β → ℝ)}
    (hO : IsOpen O) (hΦ : IsRealDefinableFunOn O Φ) :
    IsRealDefinable {p : α ⊕ (β × α) → ℝ |
      p ∘ Sum.inl ∈ O ∧ HasFDerivAt Φ (matrixToCLM (p ∘ Sum.inr)) (p ∘ Sum.inl)} := by
  have := Fintype.ofFinite β
  have h_with_vx : IsRealDefinable {q : (α ⊕ (β × α)) ⊕ β → ℝ |
      (q ∘ Sum.inl) ∘ Sum.inl ∈ O ∧ Φ ((q ∘ Sum.inl) ∘ Sum.inl) = q ∘ Sum.inr ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ h : α → ℝ, (∀ i : α, -δ < h i ∧ h i < δ) →
          ∃ vy : β → ℝ,
            (((q ∘ Sum.inl) ∘ Sum.inl + h) ∈ O ∧ Φ ((q ∘ Sum.inl) ∘ Sum.inl + h) = vy) ∧
            ∀ j : β,
              (vy j - q (Sum.inr j) - ∑ i : α, q (Sum.inl (Sum.inr (j, i))) * h i = 0) ∨
              ∃ i : α,
                (vy j - q (Sum.inr j) - ∑ k : α, q (Sum.inl (Sum.inr (j, k))) * h k) ^ 2 ≤
                  ε ^ 2 * (h i) ^ 2} := by
    let Q := (α ⊕ (β × α)) ⊕ β
    let W := (Option (Option Q) ⊕ α) ⊕ β
    let shiftEval : α ⊕ β → MvPolynomial W ℝ :=
      Sum.elim
        (fun a => MvPolynomial.X (Sum.inl (Sum.inl (some (some (Sum.inl (Sum.inl a)))))) +
          MvPolynomial.X (Sum.inl (Sum.inr a)))
        (fun b => MvPolynomial.X (Sum.inr b))
    have hgraph_vy : IsRealDefinable
        ((fun z : W → ℝ => fun ab => MvPolynomial.eval z (shiftEval ab)) ⁻¹'
        {u : α ⊕ β → ℝ | u ∘ Sum.inl ∈ O ∧ Φ (u ∘ Sum.inl) = u ∘ Sum.inr}) :=
      hΦ.2.preimage_eval shiftEval
    let diffPoly (j : β) : MvPolynomial W ℝ :=
      MvPolynomial.X (Sum.inr j) -
        MvPolynomial.X (Sum.inl (Sum.inl (some (some (Sum.inr j))))) -
        ∑ i : α, MvPolynomial.X (Sum.inl (Sum.inl (some (some (Sum.inl (Sum.inr (j, i))))))) *
          MvPolynomial.X (Sum.inl (Sum.inr i))
    have hbound_vy := IsRealDefinable.iInter fun j : β =>
      (IsRealDefinable.setOf_eq_zero (diffPoly j)).union
        (IsRealDefinable.iUnion fun i : α =>
          IsRealDefinable.setOf_le ((diffPoly j) ^ 2)
            ((MvPolynomial.X (Sum.inl (Sum.inl (some none)))) ^ 2 *
              (MvPolynomial.X (Sum.inl (Sum.inr i))) ^ 2))
    have hex_vy := IsRealDefinable.exists_sum (hgraph_vy.inter hbound_vy)
    have hh_small := IsRealDefinable.iInter fun i : α =>
      (IsRealDefinable.setOf_lt (-MvPolynomial.X (Sum.inl none : Option (Option Q) ⊕ α))
        (MvPolynomial.X (Sum.inr i))).inter
      (IsRealDefinable.setOf_lt (MvPolynomial.X (Sum.inr i : Option (Option Q) ⊕ α))
        (MvPolynomial.X (Sum.inl none)))
    have hfor_h := IsRealDefinable.forall_sum (hh_small.imp hex_vy)
    have hex_δ := IsRealDefinable.exists_option
      ((IsRealDefinable.setOf_pos (MvPolynomial.X (none : Option (Option Q)))).inter hfor_h)
    have hfor_ε := IsRealDefinable.forall_option
      ((IsRealDefinable.setOf_pos (MvPolynomial.X (none : Option Q))).imp hex_δ)
    let vxMap : α ⊕ β → Q := Sum.map Sum.inl id
    have hvx := hΦ.2.preimage_comp vxMap
    refine (hvx.inter hfor_ε).congr fun q => ?_
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_union, Set.mem_iUnion, Sum.elim_inl, Sum.elim_inr, Option.elim'_none,
      MvPolynomial.eval_X, map_pow, map_mul, map_neg, and_assoc]
    have hvl : (q ∘ vxMap) ∘ Sum.inl = (q ∘ Sum.inl) ∘ Sum.inl := rfl
    have hvr : (q ∘ vxMap) ∘ Sum.inr = q ∘ Sum.inr := rfl
    rw [hvl, hvr]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun ε => imp_congr_right fun _ => exists_congr fun δ =>
        and_congr_right fun _ => forall_congr' fun h => imp_congr_right fun _ =>
          exists_congr fun vy => ?_
    have hshift : (fun ab => MvPolynomial.eval
        (Sum.elim (Sum.elim (Option.elim' δ (Option.elim' ε q)) h) vy) (shiftEval ab)) =
        Sum.elim ((q ∘ Sum.inl) ∘ Sum.inl + h) vy := by
      funext ab
      cases ab with
      | inl a =>
        simp only [shiftEval, Sum.elim_inl, map_add, MvPolynomial.eval_X, Sum.elim_inr,
          Option.elim'_some, Pi.add_apply, Function.comp_apply]
      | inr b =>
        simp only [shiftEval, Sum.elim_inr, MvPolynomial.eval_X]
    rw [hshift]
    simp only [W, Q, Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, diffPoly,
      map_sub, map_sum, map_mul, MvPolynomial.eval_X, Sum.elim_inr, Sum.elim_inl,
      Option.elim'_some, Option.elim'_none]
  refine (IsRealDefinable.exists_sum h_with_vx).congr fun p => ?_
  simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨vx, hpO, hΦx, hderiv⟩
    refine ⟨hpO, ?_⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hbody⟩ := hderiv ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun h hh => ?_⟩
    rw [dist_zero_right, pi_norm_lt_iff hδ] at hh
    have hh' : ∀ i : α, -δ < h i ∧ h i < δ := fun i => by
      have hi := hh i
      rw [Real.norm_eq_abs, abs_lt] at hi
      exact hi
    obtain ⟨vy, ⟨_, hΦxh⟩, hvy⟩ := hbody h hh'
    rw [pi_norm_le_mul_pi_norm_iff hε]
    intro j
    have hj := hvy j
    simp only [Pi.sub_apply, matrixToCLM_apply, hΦxh, hΦx, Function.comp_apply]
    exact hj
  · rintro ⟨hpO, hfd⟩
    refine ⟨Φ (p ∘ Sum.inl), hpO, rfl, ?_⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hfd
    obtain ⟨δ₀, hδ₀, hballO⟩ := Metric.isOpen_iff.mp hO (p ∘ Sum.inl) hpO
    intro ε hε
    obtain ⟨δ₁, hδ₁, hbody⟩ := Metric.eventually_nhds_iff.mp (hfd hε)
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun h hh => ?_⟩
    have hnorm : ‖h‖ < min δ₀ δ₁ := by
      rw [pi_norm_lt_iff (lt_min hδ₀ hδ₁)]
      intro i
      rw [Real.norm_eq_abs, abs_lt]
      exact hh i
    have hxhO : p ∘ Sum.inl + h ∈ O := hballO (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_lt_of_le hnorm (min_le_left _ _))
    have hle := hbody (by
      rw [dist_zero_right]
      exact lt_of_lt_of_le hnorm (min_le_right _ _))
    rw [pi_norm_le_mul_pi_norm_iff hε] at hle
    refine ⟨Φ (p ∘ Sum.inl + h), ⟨hxhO, rfl⟩, fun j => ?_⟩
    simpa only [Pi.sub_apply, matrixToCLM_apply, Function.comp_apply] using hle j

/-- On an open real-definable set `O`, the locus where a real-definable map `Φ : (α → ℝ) → (β → ℝ)`
is Fréchet differentiable is real-definable. -/
theorem IsRealDefinableFunOn.setOf_differentiableAt {α : Type u} {β : Type v}
    [Finite α] [Finite β] {O : Set (α → ℝ)} {Φ : (α → ℝ) → (β → ℝ)}
    (hO : IsOpen O) (hΦ : IsRealDefinableFunOn O Φ) :
    IsRealDefinable {x : α → ℝ | x ∈ O ∧ DifferentiableAt ℝ Φ x} := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  refine (IsRealDefinable.exists_sum (hasFDerivAt_matrix_graph hO hΦ)).congr fun x => ?_
  simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr]
  constructor
  · rintro ⟨M, hxO, hfd⟩
    exact ⟨hxO, hfd.differentiableAt⟩
  · rintro ⟨hxO, hdiff⟩
    obtain ⟨L, hL⟩ := hdiff
    refine ⟨fun p : β × α => L (Pi.single p.2 1) p.1, hxO, ?_⟩
    rwa [← clm_eq_matrixToCLM L]

/-- On an open real-definable set `O`, the Fréchet derivative matrix
`x ↦ (fderiv ℝ Φ x (Pi.single i 1) j)` of a real-definable map `Φ : (α → ℝ) → (β → ℝ)` is
real-definable on `O` (following Mathlib's `fderiv = 0` convention at non-differentiable points). -/
theorem IsRealDefinableFunOn.fderivMatrix {α : Type u} {β : Type v}
    [Finite α] [Finite β] [DecidableEq α] {O : Set (α → ℝ)} {Φ : (α → ℝ) → (β → ℝ)}
    (hO : IsOpen O) (hΦ : IsRealDefinableFunOn O Φ) :
    IsRealDefinableFunOn O (fun x (p : β × α) => fderiv ℝ Φ x (Pi.single p.2 1) p.1) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  refine ⟨hΦ.1, ?_⟩
  have hdiff := hasFDerivAt_matrix_graph hO hΦ
  have hndiff : IsRealDefinable {z : α ⊕ (β × α) → ℝ |
      z ∘ Sum.inl ∈ O ∧ ¬ DifferentiableAt ℝ Φ (z ∘ Sum.inl) ∧ z ∘ Sum.inr = 0} := by
    have h1 := (hΦ.1.preimage_comp (Sum.inl : α → α ⊕ (β × α))).inter
      ((hΦ.setOf_differentiableAt hO).compl.preimage_comp Sum.inl)
    have h2 : IsRealDefinable {z : α ⊕ (β × α) → ℝ | z ∘ Sum.inr = 0} := by
      refine (IsRealDefinable.iInter fun p : β × α =>
        IsRealDefinable.setOf_eq_zero (MvPolynomial.X (Sum.inr p : α ⊕ (β × α)))).congr fun z => ?_
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, MvPolynomial.eval_X]
      exact ⟨fun h => funext h, fun h p => congrFun h p⟩
    refine (h1.inter h2).congr fun z => ?_
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and]
    exact ⟨fun ⟨⟨hzO, hnd⟩, hz0⟩ => ⟨hzO, hnd hzO, hz0⟩,
      fun ⟨hzO, hnd, hz0⟩ => ⟨⟨hzO, fun _ => hnd⟩, hz0⟩⟩
  refine (hdiff.union hndiff).congr fun z => ?_
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hzO, hfd⟩ | ⟨hzO, hnd, hz0⟩)
    · refine ⟨hzO, ?_⟩
      funext p
      rw [hfd.fderiv, matrixToCLM_apply]
      rw [Finset.sum_eq_single p.2]
      · simp only [Pi.single_eq_same, mul_one, Function.comp_apply]
      · intro i _ hi
        simp only [Pi.single_eq_of_ne hi, mul_zero]
      · intro h; exact absurd (Finset.mem_univ p.2) h
    · refine ⟨hzO, ?_⟩
      rw [fderiv_zero_of_not_differentiableAt hnd, hz0]
      funext p
      simp only [zero_apply, Pi.zero_apply]
  · rintro ⟨hzO, heq⟩
    by_cases hd : DifferentiableAt ℝ Φ (z ∘ Sum.inl)
    · left
      refine ⟨hzO, ?_⟩
      have hfd := hd.hasFDerivAt
      rwa [clm_eq_matrixToCLM (fderiv ℝ Φ (z ∘ Sum.inl)), heq] at hfd
    · right
      refine ⟨hzO, hd, ?_⟩
      rw [← heq, fderiv_zero_of_not_differentiableAt hd]
      funext p
      simp only [zero_apply, Pi.zero_apply]

/-- On an open real-definable set `O`, the directional partial derivative
`x ↦ fderiv ℝ g x (Pi.single i 1)` of a scalar real-definable function `g : (α → ℝ) → ℝ` is
real-definable on `O`. -/
theorem IsRealDefinableOn.fderiv_single {α : Type u} [Finite α] [DecidableEq α]
    {O : Set (α → ℝ)} {g : (α → ℝ) → ℝ} (hO : IsOpen O) (hg : IsRealDefinableOn O g) (i : α) :
    IsRealDefinableOn O (fun x => fderiv ℝ g x (Pi.single i 1)) := by
  have := Fintype.ofFinite α
  have hg' : IsRealDefinableFunOn O (fun x (_ : Unit) => g x) :=
    isRealDefinableOn_iff_funOn.mp hg
  have hmat := (IsRealDefinableFunOn.iff_forall_coord.mp (hg'.fderivMatrix hO)).2 ((), i)
  refine hmat.congr fun x _ => ?_
  by_cases hd : DifferentiableAt ℝ (fun y (_ : Unit) => g y) x
  · have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()).hasFDerivAt.comp x
      hd.hasFDerivAt).fderiv
    exact (congrArg (fun L => L (Pi.single i 1)) hfd).symm
  · have hnd : ¬ DifferentiableAt ℝ g x :=
      fun hgdiff => hd (differentiableAt_pi.mpr fun _ => hgdiff)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
    rfl

/-- On an open real-definable set `O`, the partial derivative
`x ↦ deriv (fun t => g (Function.update x i t)) (x i)` of a scalar real-definable function
`g : (α → ℝ) → ℝ` is real-definable on `O`. -/
theorem IsRealDefinableOn.partialDeriv {α : Type u} [Finite α] [DecidableEq α]
    {O : Set (α → ℝ)} {g : (α → ℝ) → ℝ} (hO : IsOpen O) (hg : IsRealDefinableOn O g) (i : α) :
    IsRealDefinableOn O (fun x => deriv (fun t => g (Function.update x i t)) (x i)) := by
  have := Fintype.ofFinite α
  have hHasDeriv : IsRealDefinable {w : Option α → ℝ |
      w ∘ some ∈ O ∧
      HasDerivAt (fun t => g (Function.update (w ∘ some) i t)) (w none) (w (some i))} := by
    have h_with_vx : IsRealDefinable {q : Option α ⊕ Unit → ℝ |
        (q ∘ Sum.inl) ∘ some ∈ O ∧ g ((q ∘ Sum.inl) ∘ some) = q (Sum.inr ()) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ h : ℝ, -δ < h → h < δ →
            ∃ vy : ℝ,
              (Function.update ((q ∘ Sum.inl) ∘ some) i (q (Sum.inl (some i)) + h) ∈ O ∧
                g (Function.update ((q ∘ Sum.inl) ∘ some) i (q (Sum.inl (some i)) + h)) = vy) ∧
              (vy - q (Sum.inr ()) - q (Sum.inl none) * h) ^ 2 ≤ ε ^ 2 * h ^ 2} := by
      let Q := Option α ⊕ Unit
      let W := Option (Option (Option (Option Q)))
      let updMap : Option α → MvPolynomial W ℝ :=
        Option.elim' (MvPolynomial.X none)
          (fun a => if a = i then
              MvPolynomial.X (some (some (some (some (Sum.inl (some i)))))) +
                MvPolynomial.X (some none)
            else MvPolynomial.X (some (some (some (some (Sum.inl (some a)))))))
      have hgraph_vy := hg.2.preimage_eval updMap
      let diffPoly : MvPolynomial W ℝ :=
        MvPolynomial.X none -
          MvPolynomial.X (some (some (some (some (Sum.inr ()))))) -
          MvPolynomial.X (some (some (some (some (Sum.inl none))))) * MvPolynomial.X (some none)
      have hbound := IsRealDefinable.setOf_le (diffPoly ^ 2)
        ((MvPolynomial.X (some (some (some none)))) ^ 2 * (MvPolynomial.X (some none)) ^ 2)
      have hex_vy := IsRealDefinable.exists_option (hgraph_vy.inter hbound)
      have hh_small := (IsRealDefinable.setOf_lt
        (-MvPolynomial.X (some none : Option (Option (Option Q))))
        (MvPolynomial.X none)).inter
        (IsRealDefinable.setOf_lt (MvPolynomial.X (none : Option (Option (Option Q))))
          (MvPolynomial.X (some none)))
      have hfor_h := IsRealDefinable.forall_option (hh_small.imp hex_vy)
      have hex_δ := IsRealDefinable.exists_option
        ((IsRealDefinable.setOf_pos (MvPolynomial.X (none : Option (Option Q)))).inter hfor_h)
      have hfor_ε := IsRealDefinable.forall_option
        ((IsRealDefinable.setOf_pos (MvPolynomial.X (none : Option Q))).imp hex_δ)
      let vxMap : Option α → Q := Option.elim' (Sum.inr ()) (fun a => Sum.inl (some a))
      have hvx := hg.2.preimage_comp vxMap
      refine (hvx.inter hfor_ε).congr fun q => ?_
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        Option.elim'_none, Option.elim'_some, MvPolynomial.eval_X, map_pow, map_mul,
        map_neg, and_imp, and_assoc]
      have hvl : (q ∘ vxMap) ∘ some = (q ∘ Sum.inl) ∘ some := rfl
      have hvr : (q ∘ vxMap) none = q (Sum.inr ()) := rfl
      rw [hvl, hvr]
      refine and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun ε => imp_congr_right fun _ => exists_congr fun δ =>
          and_congr_right fun _ => forall_congr' fun h => imp_congr_right fun _ =>
            imp_congr_right fun _ => exists_congr fun vy => ?_
      have hupd : (fun o => MvPolynomial.eval
          (Option.elim' vy (Option.elim' h (Option.elim' δ (Option.elim' ε q)))) (updMap o)) =
          Option.elim' vy
            (Function.update ((q ∘ Sum.inl) ∘ some) i (q (Sum.inl (some i)) + h)) := by
        funext o
        cases o with
        | none => simp only [updMap, Option.elim'_none, MvPolynomial.eval_X]
        | some a =>
          simp only [updMap, Option.elim'_some, Function.update]
          split_ifs with ha
          · subst ha
            simp only [map_add, MvPolynomial.eval_X, Option.elim'_some, Option.elim'_none]
          · simp only [MvPolynomial.eval_X, Option.elim'_some, Function.comp_apply]
      rw [hupd]
      simp only [W, Q, option_elim'_comp_some, updMap, diffPoly, Set.mem_ofPred_eq, map_sub,
        map_mul, MvPolynomial.eval_X, Option.elim'_none, Option.elim'_some]
    refine (IsRealDefinable.exists_sum h_with_vx).congr fun w => ?_
    simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨vx, hwO, hgx, hder⟩
      refine ⟨hwO, ?_⟩
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro ε hε
      obtain ⟨δ, hδ, hbody⟩ := hder ε hε
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ, hδ, fun h hh => ?_⟩
      rw [dist_zero_right, Real.norm_eq_abs, abs_lt] at hh
      obtain ⟨vy, ⟨_, hgy⟩, hsq⟩ := hbody h hh.1 hh.2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
      have hself : Function.update (w ∘ some) i (w (some i)) = w ∘ some :=
        Function.update_eq_self i (w ∘ some)
      rw [hself]
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le,
        Real.sqrt_sq_eq_abs] at hrt
      rw [hgy, hgx, mul_comm h (w none)]
      exact hrt
    · rintro ⟨hwO, hder⟩
      refine ⟨fun _ => g (w ∘ some), hwO, rfl, ?_⟩
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hder
      obtain ⟨δ₀, hδ₀, hballO⟩ := Metric.isOpen_iff.mp hO (w ∘ some) hwO
      intro ε hε
      obtain ⟨δ₁, hδ₁, hbody⟩ := Metric.eventually_nhds_iff.mp (hder hε)
      refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun h h1 h2 => ?_⟩
      have habs : |h| < min δ₀ δ₁ := abs_lt.mpr ⟨h1, h2⟩
      have hupdO : Function.update (w ∘ some) i (w (some i) + h) ∈ O := hballO (by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ₀]
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, Real.dist_eq, Function.comp_apply, add_sub_cancel_left]
          exact lt_of_lt_of_le habs (min_le_left _ _)
        · simp only [Function.update_of_ne hj, dist_self]
          exact hδ₀)
      have hle := hbody (by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact lt_of_lt_of_le habs (min_le_right _ _))
      have hself : Function.update (w ∘ some) i (w (some i)) = w ∘ some :=
        Function.update_eq_self i (w ∘ some)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, hself, mul_comm h (w none)] at hle
      refine ⟨g (Function.update (w ∘ some) i (w (some i) + h)), ⟨hupdO, rfl⟩, ?_⟩
      have hsq := mul_self_le_mul_self (abs_nonneg _) hle
      calc (g (Function.update (w ∘ some) i (w (some i) + h)) - g (w ∘ some) - w none * h) ^ 2
          = |g (Function.update (w ∘ some) i (w (some i) + h)) - g (w ∘ some) - w none * h| *
              |g (Function.update (w ∘ some) i (w (some i) + h)) - g (w ∘ some) - w none * h| := by
            rw [sq, abs_mul_abs_self]
        _ ≤ (ε * |h|) * (ε * |h|) := hsq
        _ = ε ^ 2 * h ^ 2 := by
            calc (ε * |h|) * (ε * |h|) = (ε * ε) * (|h| * |h|) := by ring
              _ = ε ^ 2 * h ^ 2 := by rw [abs_mul_abs_self, sq, sq]
  refine ⟨hg.1, ?_⟩
  have hdiffAt : IsRealDefinable {x : α → ℝ |
      x ∈ O ∧ DifferentiableAt ℝ (fun t => g (Function.update x i t)) (x i)} :=
    (IsRealDefinable.exists_option hHasDeriv).congr fun x => by
      simp only [Set.mem_ofPred_eq, option_elim'_comp_some, Option.elim'_none, Option.elim'_some]
      exact ⟨fun ⟨L, hxO, hL⟩ => ⟨hxO, hL.differentiableAt⟩,
        fun ⟨hxO, hd⟩ => ⟨_, hxO, hd.hasDerivAt⟩⟩
  have hndiff : IsRealDefinable {w : Option α → ℝ |
      w ∘ some ∈ O ∧
      ¬ DifferentiableAt ℝ (fun t => g (Function.update (w ∘ some) i t)) (w (some i)) ∧
      w none = 0} := by
    have h1 := (hg.1.preimage_comp some).inter (hdiffAt.compl.preimage_comp some)
    have h2 := IsRealDefinable.setOf_eq_zero (MvPolynomial.X (none : Option α))
    refine (h1.inter h2).congr fun w => ?_
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
      MvPolynomial.eval_X, Function.comp_apply, not_and]
    exact ⟨fun ⟨⟨hwO, hnd⟩, hw0⟩ => ⟨hwO, hnd hwO, hw0⟩,
      fun ⟨hwO, hnd, hw0⟩ => ⟨⟨hwO, fun _ => hnd⟩, hw0⟩⟩
  refine (hHasDeriv.union hndiff).congr fun w => ?_
  simp only [Set.mem_union, Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro (⟨hwO, hL⟩ | ⟨hwO, hnd, hw0⟩)
    · exact ⟨hwO, hL.deriv⟩
    · exact ⟨hwO, by rw [deriv_zero_of_not_differentiableAt hnd, hw0]⟩
  · rintro ⟨hwO, heq⟩
    by_cases hd : DifferentiableAt ℝ (fun t => g (Function.update (w ∘ some) i t)) (w (some i))
    · left
      exact ⟨hwO, heq ▸ hd.hasDerivAt⟩
    · right
      exact ⟨hwO, hd, by rw [← heq, deriv_zero_of_not_differentiableAt hd]⟩

/-- On an open real-definable set `O`, the critical-point set
`{x ∈ O | ¬ Function.Surjective (fderiv ℝ Φ x)}` of a real-definable map `Φ : (α → ℝ) → (β → ℝ)`
is unconditionally real-definable. -/
theorem IsRealDefinableFunOn.setOf_not_surjective_fderiv {α : Type u} {β : Type v}
    [Finite α] [Finite β] {O : Set (α → ℝ)} {Φ : (α → ℝ) → (β → ℝ)}
    (hO : IsOpen O) (hΦ : IsRealDefinableFunOn O Φ) :
    IsRealDefinable {x : α → ℝ | x ∈ O ∧ ¬ Function.Surjective (fderiv ℝ Φ x)} := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hmat := hΦ.fderivMatrix hO
  have hNotSurjMat : IsRealDefinable {M : β × α → ℝ |
      ¬ Function.Surjective (matrixToCLM M)} := by
    let P (j : β) : MvPolynomial (((β × α) ⊕ β) ⊕ α) ℝ :=
      ∑ i : α, MvPolynomial.X (Sum.inl (Sum.inl (j, i))) * MvPolynomial.X (Sum.inr i)
    have hneq := IsRealDefinable.iUnion fun j : β =>
      IsRealDefinable.setOf_ne (P j) (MvPolynomial.X (Sum.inl (Sum.inr j)))
    have hfor_v := IsRealDefinable.forall_sum hneq
    refine (IsRealDefinable.exists_sum hfor_v).congr fun M => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Sum.elim_inl, Sum.elim_inr,
      P, map_sum, map_mul, MvPolynomial.eval_X, Function.Surjective, not_forall, not_exists]
    refine exists_congr fun w => forall_congr' fun v => ?_
    constructor
    · rintro ⟨j, hj⟩ heq
      exact hj (congrFun heq j)
    · intro hne
      by_contra hall
      push Not at hall
      exact hne (funext fun j => hall j)
  refine (hmat.preimage hNotSurjMat).congr fun x => ?_
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ?_
  rw [← clm_eq_matrixToCLM (fderiv ℝ Φ x)]

/-- On an open real-definable set `O`, the critical-value set
`{y : β → ℝ | ∃ x ∈ O, Φ x = y ∧ ¬ Function.Surjective (fderiv ℝ Φ x)}` of a real-definable map
`Φ : (α → ℝ) → (β → ℝ)` is unconditionally real-definable.

Consequently, `RealDefinableFacts.sard` needs to assume only the classical empty-interior
conclusion (Sard's theorem), not real-definability of the critical-value set. -/
theorem IsRealDefinableFunOn.criticalValues {α : Type u} {β : Type v}
    [Finite α] [Finite β] {O : Set (α → ℝ)} {Φ : (α → ℝ) → (β → ℝ)}
    (hO : IsOpen O) (hΦ : IsRealDefinableFunOn O Φ) :
    IsRealDefinable {y : β → ℝ | ∃ x ∈ O, Φ x = y ∧ ¬ Function.Surjective (fderiv ℝ Φ x)} := by
  have hcrit := hΦ.setOf_not_surjective_fderiv hO
  refine (hΦ.image hcrit fun _ hx => hx.1).congr fun y => ?_
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact exists_congr fun x => ⟨fun ⟨⟨hxO, hns⟩, hxy⟩ => ⟨hxO, hxy, hns⟩,
    fun ⟨hxO, hxy, hns⟩ => ⟨⟨hxO, hns⟩, hxy⟩⟩

end Cslib
