/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# General Idempotent Algebras, Terms, Taylor Terms, and Projection Quotients

This module formalizes general finite-arity idempotent algebras (`IdemAlg`) over an arbitrary
positive-arity algebraic signature (`AlgSig`), together with their formal term calculus (`AlgTerm`,
including substitution `AlgTerm.subst` and star-composition `AlgTerm.star`), subalgebras
(`IdemAlg.IsSubalg`, `IdemAlg.Subgen`), finite and indexed direct products (`IdemAlg.prod`,
`IdemAlg.pi`, `IdemAlg.pow`), Taylor terms (`IdemAlg.IsTaylorTerm`, `IdemAlg.HasTaylorTerm`), and
2-element projection quotients of finite subpowers (`AlgProjQuotient`).

The basic universal-algebraic constructions follow Chapter II of
[Burris and Sankappanavar][BurrisSankappanavar1981] and Section 1.2 of
[Barto and Kozik][BartoKozik2012]; Taylor terms and 2-element projection quotients follow
[Barto and Kozik][BartoKozik2012] Section 1.3 (Definition 1.1 and Theorem 1.2, p. 5) and
[Bodirsky][Bodirsky2026] Sections 42.3 and 49.5 (cf.
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017] Section 4.4 Definition 39).

## Main definitions

* `Cslib.Logic.Polymorphism.AlgSig`: algebraic signature of operation symbols with positive finite
  arities (`arityPos`).
* `Cslib.Logic.Polymorphism.IdemAlg`: idempotent algebra over `sig`, with products
  `IdemAlg.prod`, `IdemAlg.pi`, and `IdemAlg.pow`.
* `Cslib.Logic.Polymorphism.AlgTerm`: formal `k`-ary terms over `sig`, with evaluation
  `AlgTerm.eval`, substitution `AlgTerm.subst`, basic operation terms `AlgTerm.basic`, and
  star-composition `AlgTerm.star`.
* `Cslib.Logic.Polymorphism.IdemAlg.IsSubalg`, `Cslib.Logic.Polymorphism.IdemAlg.Subgen`:
  subuniverses, induced subtype algebras, and generated subalgebras.
* `Cslib.Logic.Polymorphism.IdemAlg.IsTaylorTerm`, `Cslib.Logic.Polymorphism.IdemAlg.HasTaylorTerm`:
  Taylor terms for idempotent algebras.
* `Cslib.Logic.Polymorphism.AlgProjQuotient`: surjective 2-element projection quotient of a finite
  subpower of an idempotent algebra.

## Main results

* `Cslib.Logic.Polymorphism.AlgTerm.eval_star`: evaluation law for star-composition of terms.
* `Cslib.Logic.Polymorphism.IdemAlg.HasTaylorTerm.of_prod_left`,
  `Cslib.Logic.Polymorphism.IdemAlg.HasTaylorTerm.of_prod_right`,
  `Cslib.Logic.Polymorphism.IdemAlg.HasTaylorTerm.of_subsingleton`: projection and subsingleton
  preservation of Taylor terms.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [M. Bodirsky, *Graph Homomorphisms and Universal Algebra*][Bodirsky2026]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

public section

namespace Cslib.Logic.Polymorphism

universe u v w

/-! ### Signatures and idempotent algebras -/

/-- An algebraic signature consisting of operation symbols of positive finite arities
[Burris and Sankappanavar][BurrisSankappanavar1981], Chapter II. -/
structure AlgSig : Type (w + 1) where
  /-- Type of basic operation symbols. -/
  Op : Type w
  /-- Finite arity of each operation symbol. -/
  arity : Op → ℕ
  /-- Every operation symbol has positive arity. -/
  arityPos : ∀ f : Op, 0 < arity f

/-- An idempotent algebra of signature `sig` on carrier `α`: every basic operation `f` satisfies
`op f (a, …, a) = a` [Burris and Sankappanavar][BurrisSankappanavar1981],
[Barto and Kozik][BartoKozik2012]. -/
@[ext]
structure IdemAlg (sig : AlgSig.{w}) (α : Type u) where
  /-- Interpretation of each operation symbol `f : sig.Op`. -/
  op : (f : sig.Op) → (Fin (sig.arity f) → α) → α
  /-- Idempotency: `op f (a, …, a) = a`. -/
  op_idem : ∀ (f : sig.Op) (a : α), op f (fun _ => a) = a

namespace IdemAlg

/-- Direct product of two idempotent algebras over a common signature. -/
@[expose] def prod {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    (A : IdemAlg sig α) (B : IdemAlg sig β) : IdemAlg sig (α × β) where
  op f x := (A.op f (Prod.fst ∘ x), B.op f (Prod.snd ∘ x))
  op_idem f p := Prod.ext (A.op_idem f p.1) (B.op_idem f p.2)

@[simp]
theorem prod_op {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    (A : IdemAlg sig α) (B : IdemAlg sig β) (f : sig.Op) (x : Fin (sig.arity f) → α × β) :
    (A.prod B).op f x = (A.op f (Prod.fst ∘ x), B.op f (Prod.snd ∘ x)) := rfl

/-- Indexed direct product of a family of idempotent algebras over a common signature. -/
@[expose] def pi {sig : AlgSig.{w}} {ι : Type u} {β : ι → Type v}
    (F : ∀ i, IdemAlg sig (β i)) : IdemAlg sig (∀ i, β i) where
  op f x i := (F i).op f (fun j => x j i)
  op_idem f x := funext fun i => (F i).op_idem f (x i)

@[simp]
theorem pi_op {sig : AlgSig.{w}} {ι : Type u} {β : ι → Type v}
    (F : ∀ i, IdemAlg sig (β i)) (f : sig.Op) (x : Fin (sig.arity f) → ∀ i, β i) (i : ι) :
    (IdemAlg.pi F).op f x i = (F i).op f (fun j => x j i) := rfl

/-- `n`-th direct power `A^n` on `Fin n → α`. -/
abbrev pow {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) (n : ℕ) :
    IdemAlg sig (Fin n → α) :=
  IdemAlg.pi (fun _ : Fin n => A)

end IdemAlg

/-! ### Formal terms, substitution, and star-composition -/

/-- Formal `k`-ary terms over signature `sig`, built from coordinate variables `Fin k` and
operation symbols `sig.Op` [Burris and Sankappanavar][BurrisSankappanavar1981]. -/
inductive AlgTerm (sig : AlgSig.{w}) (k : ℕ) : Type w
  | var (i : Fin k) : AlgTerm sig k
  | op (f : sig.Op) (args : Fin (sig.arity f) → AlgTerm sig k) : AlgTerm sig k

namespace AlgTerm

/-- Evaluate a `k`-ary formal term in an idempotent algebra `A`. -/
@[expose] def eval {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) {k : ℕ} :
    AlgTerm sig k → (Fin k → α) → α
  | .var i, x => x i
  | .op f args, x => A.op f (fun j => (args j).eval A x)

@[simp]
theorem eval_var {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) {k : ℕ}
    (i : Fin k) (x : Fin k → α) :
    (AlgTerm.var (sig := sig) i).eval A x = x i := rfl

@[simp]
theorem eval_op {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) {k : ℕ}
    (f : sig.Op) (args : Fin (sig.arity f) → AlgTerm sig k) (x : Fin k → α) :
    (AlgTerm.op f args).eval A x = A.op f (fun j => (args j).eval A x) := rfl

/-- Every `AlgTerm` is idempotent in every `IdemAlg`. -/
@[simp]
theorem eval_const {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) {k : ℕ}
    (t : AlgTerm sig k) (a : α) :
    t.eval A (fun _ => a) = a := by
  induction t with
  | var _ => rfl
  | op f _ ih => simp only [eval_op, ih, A.op_idem]

/-- Substitute `m`-ary terms into the `k` variables of a `k`-ary term. -/
@[expose] def subst {sig : AlgSig.{w}} {k m : ℕ} :
    AlgTerm sig k → (Fin k → AlgTerm sig m) → AlgTerm sig m
  | .var i, s => s i
  | .op f args, s => .op f (fun j => (args j).subst s)

theorem eval_subst {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) {k m : ℕ}
    (t : AlgTerm sig k) (s : Fin k → AlgTerm sig m) (x : Fin m → α) :
    (t.subst s).eval A x = t.eval A (fun i => (s i).eval A x) := by
  induction t with
  | var _ => rfl
  | op _ _ ih =>
    simp only [subst, eval_op]
    congr 1; funext j; exact ih j

/-- Formal term representing a single basic operation symbol `f : sig.Op`. -/
@[expose] def basic {sig : AlgSig.{w}} (f : sig.Op) : AlgTerm sig (sig.arity f) :=
  .op f .var

@[simp]
theorem eval_basic {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α)
    (f : sig.Op) (x : Fin (sig.arity f) → α) :
    (basic f).eval A x = A.op f x := rfl

/-- Star-composition `s * t` of an `m`-ary term `s` and an `n`-ary term `t`, yielding an
`(m * n)`-ary term `(s * t)(x_{a,b}) = s(t(x_{0,·}), …, t(x_{m-1,·}))` indexed via
`finProdFinEquiv` [Barto and Kozik][BartoKozik2012], Section 1.2 (p. 4) and Section 2.2
Proposition 2.4. -/
@[expose] def star {sig : AlgSig.{w}} {m n : ℕ}
    (s : AlgTerm sig m) (t : AlgTerm sig n) : AlgTerm sig (m * n) :=
  s.subst fun a => t.subst fun b => .var (finProdFinEquiv (a, b))

/-- Evaluating the star-composition `s.star t` in `A` applies `s` to the evaluations of `t` on
each `n`-tuple `fun b => x (finProdFinEquiv (a, b))` for `a : Fin m`. -/
theorem eval_star {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) {m n : ℕ}
    (s : AlgTerm sig m) (t : AlgTerm sig n) (x : Fin (m * n) → α) :
    (s.star t).eval A x =
      s.eval A (fun a => t.eval A (fun b => x (finProdFinEquiv (a, b)))) := by
  simp only [star, eval_subst, eval_var]

theorem eval_prod {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    (A : IdemAlg sig α) (B : IdemAlg sig β) {k : ℕ} (t : AlgTerm sig k) (x : Fin k → α × β) :
    t.eval (A.prod B) x = (t.eval A (Prod.fst ∘ x), t.eval B (Prod.snd ∘ x)) := by
  induction t with
  | var _ => rfl
  | op f _ ih =>
    simp only [eval_op, IdemAlg.prod_op]
    exact Prod.ext
      (congrArg (A.op f) (funext fun j => congrArg Prod.fst (ih j)))
      (congrArg (B.op f) (funext fun j => congrArg Prod.snd (ih j)))

theorem eval_pi {sig : AlgSig.{w}} {ι : Type u} {β : ι → Type v}
    (F : ∀ i, IdemAlg sig (β i)) {k : ℕ} (t : AlgTerm sig k) (x : Fin k → ∀ i, β i) (i : ι) :
    t.eval (IdemAlg.pi F) x i = t.eval (F i) (fun j => x j i) := by
  induction t with
  | var _ => rfl
  | op _ _ ih =>
    simp only [eval_op, IdemAlg.pi_op]
    congr 1; funext j; exact ih j

end AlgTerm

/-! ### Subalgebras and generated subalgebras -/

namespace IdemAlg

/-- A subset `S ⊆ α` is a subalgebra (subuniverse) of `A` if it is closed under every basic
operation `A.op f` [Burris and Sankappanavar][BurrisSankappanavar1981],
[Barto and Kozik][BartoKozik2012]. -/
@[expose] def IsSubalg {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) (S : Set α) : Prop :=
  ∀ (f : sig.Op) (x : Fin (sig.arity f) → α), (∀ i, x i ∈ S) → A.op f x ∈ S

theorem IsSubalg.op_mem {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α} {S : Set α}
    (hS : A.IsSubalg S) (f : sig.Op) (x : Fin (sig.arity f) → α) (hx : ∀ i, x i ∈ S) :
    A.op f x ∈ S :=
  hS f x hx

theorem IsSubalg.eval_mem {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α} {S : Set α}
    (hS : A.IsSubalg S) {k : ℕ} (t : AlgTerm sig k) {x : Fin k → α} (hx : ∀ i, x i ∈ S) :
    t.eval A x ∈ S := by
  induction t with
  | var i => exact hx i
  | op f _ ih => exact hS f _ (fun j => ih j)

theorem isSubalg_univ {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) :
    A.IsSubalg Set.univ :=
  fun _ _ _ => trivial

/-- By idempotency, every singleton `{a}` is a subalgebra of `A`. -/
theorem isSubalg_singleton {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) (a : α) :
    A.IsSubalg {a} := by
  intro f x hx
  have h : x = fun _ => a := funext hx
  rw [h, A.op_idem]
  rfl

theorem IsSubalg.inter {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α} {S T : Set α}
    (hS : A.IsSubalg S) (hT : A.IsSubalg T) : A.IsSubalg (S ∩ T) :=
  fun f x hx => ⟨hS f x (fun i => (hx i).1), hT f x (fun i => (hx i).2)⟩

/-- Restricting an `IdemAlg` to the subtype of a subalgebra `S`. -/
@[expose] def IsSubalg.subtypeAlg {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {S : Set α} (hS : A.IsSubalg S) : IdemAlg sig S where
  op f x := ⟨A.op f (Subtype.val ∘ x), hS f (Subtype.val ∘ x) (fun i => (x i).property)⟩
  op_idem f a := Subtype.ext (A.op_idem f a.val)

@[simp]
theorem IsSubalg.subtypeAlg_op_val {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {S : Set α} (hS : A.IsSubalg S) (f : sig.Op) (x : Fin (sig.arity f) → S) :
    (hS.subtypeAlg.op f x).val = A.op f (Subtype.val ∘ x) := rfl

theorem IsSubalg.subtypeAlg_eval_val {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {S : Set α} (hS : A.IsSubalg S) {k : ℕ} (t : AlgTerm sig k) (x : Fin k → S) :
    (t.eval hS.subtypeAlg x).val = t.eval A (Subtype.val ∘ x) := by
  induction t with
  | var _ => rfl
  | op f _ ih =>
    simp only [AlgTerm.eval_op, IsSubalg.subtypeAlg_op_val]
    congr 1; funext j; exact ih j

/-- Subalgebra of `A` generated by a subset `G ⊆ α`. -/
inductive Subgen {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) (G : Set α) : α → Prop
  | mem {x : α} (hx : x ∈ G) : Subgen A G x
  | op (f : sig.Op) {x : Fin (sig.arity f) → α} (hx : ∀ i, Subgen A G (x i)) :
      Subgen A G (A.op f x)

theorem Subgen.eval {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α} {G : Set α}
    {k : ℕ} (t : AlgTerm sig k) {x : Fin k → α} (hx : ∀ i, A.Subgen G (x i)) :
    A.Subgen G (t.eval A x) := by
  induction t with
  | var i => exact hx i
  | op f _ ih => exact Subgen.op f (fun j => ih j)

/-- `{x | A.Subgen G x}` is a subalgebra of `A`. -/
theorem isSubalg_subgen {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) (G : Set α) :
    A.IsSubalg {x | A.Subgen G x} :=
  fun f _ hx => Subgen.op f hx

/-- `{x | A.Subgen G x}` is the least subalgebra of `A` containing `G`. -/
theorem subgen_subset {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α} {G S : Set α}
    (hS : A.IsSubalg S) (hGS : G ⊆ S) : {x | A.Subgen G x} ⊆ S := by
  intro x hx
  induction hx with
  | mem h => exact hGS h
  | op f _ ih => exact hS.op_mem f _ ih

end IdemAlg

/-! ### Taylor terms and 2-element projection quotients -/

namespace IdemAlg

/-- A `k`-ary formal term `t` is a Taylor term for `A` if for every coordinate `i : Fin k`, `A`
satisfies a two-variable identity `t(u ↦ x, y) = t(v ↦ x, y)` whose masks `u, v : Fin k → Bool`
disagree at coordinate `i` [Barto and Kozik][BartoKozik2012], Section 1.3 (p. 5);
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Definition 39 (p. 17).
Idempotency holds automatically because `A` is an `IdemAlg`. -/
@[expose] def IsTaylorTerm {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) {k : ℕ}
    (t : AlgTerm sig k) : Prop :=
  ∀ i : Fin k, ∃ u v : Fin k → Bool, u i ≠ v i ∧
    ∀ x y : α,
      t.eval A (fun j => if u j then x else y) = t.eval A (fun j => if v j then x else y)

/-- `A` admits a Taylor term if some formal term `t : AlgTerm sig k` satisfies
`A.IsTaylorTerm t`. -/
@[expose] def HasTaylorTerm {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) : Prop :=
  ∃ (k : ℕ) (t : AlgTerm sig k), A.IsTaylorTerm t

/-- Every idempotent algebra on a subsingleton carrier (including the empty carrier) trivially
admits the unary variable term as a Taylor term. -/
theorem HasTaylorTerm.of_subsingleton {sig : AlgSig.{w}} {α : Type u} [Subsingleton α]
    (A : IdemAlg sig α) : A.HasTaylorTerm :=
  ⟨1, .var ⟨0, by decide⟩, fun _ =>
    ⟨fun _ => true, fun _ => false, fun h => Bool.noConfusion h, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- Projecting a Taylor term of `A.prod B` to `A` when `β` is nonempty. -/
theorem HasTaylorTerm.of_prod_left {sig : AlgSig.{w}} {α : Type u} {β : Type v} [Nonempty β]
    {A : IdemAlg sig α} {B : IdemAlg sig β} (ht : (A.prod B).HasTaylorTerm) :
    A.HasTaylorTerm := by
  obtain ⟨b₀⟩ := ‹Nonempty β›
  obtain ⟨k, t, hT⟩ := ht
  refine ⟨k, t, fun i => ?_⟩
  obtain ⟨u, v, huv, heq⟩ := hT i
  refine ⟨u, v, huv, fun x y => ?_⟩
  have h := congrArg Prod.fst (heq (x, b₀) (y, b₀))
  simpa only [AlgTerm.eval_prod, Function.comp_def, apply_ite Prod.fst] using h

/-- Projecting a Taylor term of `A.prod B` to `B` when `α` is nonempty. -/
theorem HasTaylorTerm.of_prod_right {sig : AlgSig.{w}} {α : Type u} {β : Type v} [Nonempty α]
    {A : IdemAlg sig α} {B : IdemAlg sig β} (ht : (A.prod B).HasTaylorTerm) :
    B.HasTaylorTerm := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨k, t, hT⟩ := ht
  refine ⟨k, t, fun i => ?_⟩
  obtain ⟨u, v, huv, heq⟩ := hT i
  refine ⟨u, v, huv, fun x y => ?_⟩
  have h := congrArg Prod.snd (heq (a₀, x) (a₀, y))
  simpa only [AlgTerm.eval_prod, Function.comp_def, apply_ite Prod.snd] using h

end IdemAlg

/-- A surjective 2-element projection quotient of a finite subpower of `A`: a subuniverse
`dom ⊆ (Fin dim → α)` of `A.pow dim` equipped with a surjection `coord : dom → Bool` on which
every basic operation `f : sig.Op` acts as a coordinate projection
[Barto and Kozik][BartoKozik2012], Section 1.3 Theorem 1.2 (p. 5); [Bodirsky][Bodirsky2026],
Section 42.3 Corollary 42.16. -/
structure AlgProjQuotient {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) where
  /-- Dimension `dim` of the host finite power `A.pow dim`. -/
  dim : ℕ
  /-- Subuniverse `dom ⊆ (Fin dim → α)` of `A.pow dim`. -/
  dom : Set (Fin dim → α)
  /-- Subalgebra closure of `dom` in `A.pow dim`. -/
  isSubalg : (A.pow dim).IsSubalg dom
  /-- Quotient map `coord : dom → Bool`. -/
  coord : dom → Bool
  /-- Surjectivity of `coord` onto `Bool`. -/
  surj : Function.Surjective coord
  /-- Every basic operation acts on `dom` via `coord` as a coordinate projection. -/
  proj : ∀ (f : sig.Op), ∃ idx : Fin (sig.arity f), ∀ xs : Fin (sig.arity f) → dom,
    coord ⟨(A.pow dim).op f (Subtype.val ∘ xs),
      isSubalg f (Subtype.val ∘ xs) (fun i => (xs i).property)⟩ = coord (xs idx)

namespace AlgProjQuotient

/-- Any 2-element projection quotient has positive power dimension `0 < Q.dim`. -/
theorem dimPos {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α} (Q : AlgProjQuotient A) :
    0 < Q.dim := by
  obtain ⟨x, hx⟩ := Q.surj true
  obtain ⟨y, hy⟩ := Q.surj false
  have hne : x.val ≠ y.val := fun hxy =>
    Bool.noConfusion (hx.symm.trans ((congrArg Q.coord (Subtype.ext hxy)).trans hy))
  by_contra h0
  exact hne (funext fun i => False.elim (h0 (Nat.zero_lt_of_lt i.isLt)))

/-- Any 2-element projection quotient has a nonempty domain subpower. -/
theorem nonempty_dom {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α} (Q : AlgProjQuotient A) :
    Q.dom.Nonempty := by
  obtain ⟨x, _⟩ := Q.surj true
  exact ⟨x.val, x.property⟩

end AlgProjQuotient

/-! ### Boundary and non-vacuity witnesses -/

/-- Boundary witness: on a subsingleton carrier over an empty signature, a Taylor term exists
and no 2-element projection quotient exists. -/
private example :
    let emptySig : AlgSig := ⟨PEmpty, PEmpty.elim, fun f => f.elim⟩
    let A : IdemAlg emptySig Unit := ⟨fun f => f.elim, fun f => f.elim⟩
    A.HasTaylorTerm ∧ IsEmpty (AlgProjQuotient A) := by
  refine ⟨IdemAlg.HasTaylorTerm.of_subsingleton _, ⟨fun Q => ?_⟩⟩
  obtain ⟨x, hx⟩ := Q.surj true
  obtain ⟨y, hy⟩ := Q.surj false
  have hxy : x = y := Subtype.ext (funext fun _ => rfl)
  exact Bool.noConfusion (hx.symm.trans ((congrArg Q.coord hxy).trans hy))

/-- Boundary witness: on a 2-element carrier over an empty signature, a concrete 1-dimensional
`AlgProjQuotient` exists. -/
private example :
    let emptySig : AlgSig := ⟨PEmpty, PEmpty.elim, fun f => f.elim⟩
    let A : IdemAlg emptySig Bool := ⟨fun f => f.elim, fun f => f.elim⟩
    Nonempty (AlgProjQuotient A) :=
  ⟨{ dim := 1
     dom := Set.univ
     isSubalg := IdemAlg.isSubalg_univ _
     coord := fun x => x.val ⟨0, by decide⟩
     surj := fun b => ⟨⟨fun _ => b, Set.mem_univ _⟩, rfl⟩
     proj := fun f => f.elim }⟩

/-- Non-vacuity witness: the 2-element Boolean semilattice `(Bool, &&)` admits a binary Taylor
term (`x && y = y && x`), while the 2-element first-projection algebra admits an
`AlgProjQuotient`. -/
private example :
    let binSig : AlgSig := ⟨Unit, fun _ => 2, fun _ => Nat.zero_lt_two⟩
    let semilat : IdemAlg binSig Bool :=
      ⟨fun _ x => x ⟨0, Nat.zero_lt_two⟩ && x ⟨1, Nat.one_lt_two⟩, fun _ a => Bool.and_self a⟩
    let proj : IdemAlg binSig Bool := ⟨fun _ x => x ⟨0, Nat.zero_lt_two⟩, fun _ _ => rfl⟩
    semilat.HasTaylorTerm ∧ Nonempty (AlgProjQuotient proj) := by
  refine ⟨⟨2, AlgTerm.basic (), fun i => ?_⟩,
    ⟨{ dim := 1
       dom := Set.univ
       isSubalg := IdemAlg.isSubalg_univ _
       coord := fun x => x.val ⟨0, by decide⟩
       surj := fun b => ⟨⟨fun _ => b, Set.mem_univ _⟩, rfl⟩
       proj := fun _ => ⟨⟨0, Nat.zero_lt_two⟩, fun _ => rfl⟩ }⟩⟩
  match i with
  | 0 =>
    exact ⟨![true, false], ![false, true], by decide, fun x y => by cases x <;> cases y <;> rfl⟩
  | 1 =>
    exact ⟨![false, true], ![true, false], by decide, fun x y => by cases x <;> cases y <;> rfl⟩

end Cslib.Logic.Polymorphism
