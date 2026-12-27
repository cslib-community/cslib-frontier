/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.IdemAlg
public import CslibFrontier.Logics.Polymorphism.SymmetricAbsorption
public import Mathlib.Basic.Finite.Defs

import CslibFrontier.Logics.Polymorphism.Absorption.Taylor
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Absorbing Subalgebras, the Barto–Kozik Absorption Theorem, and Taylor Characterization

This module formalizes term absorption for general idempotent algebras (`IdemAlg.IsAbsorbingInBy`,
`IdemAlg.IsAbsorbingIn`, `IdemAlg.IsAbsorbing`, `IdemAlg.IsAbsFree`), transitivity and binary
intersection of absorption via `AlgTerm.star` ([Barto and Kozik][BartoKozik2012], Section 2.2
Proposition 2.4), the general Barto–Kozik Absorption Theorem for finite idempotent algebras in a
common Taylor variety ([Barto and Kozik][BartoKozik2012], Section 2.2 Theorem 2.11 (forward
direction of Section 2.1 Theorem 2.3; the converse is not formalized)), and the Taylor / 2-element
projection-quotient characterization ([Barto and Kozik][BartoKozik2012], Section 1.3 Theorem 1.2;
[Bodirsky][Bodirsky2026], Section 42.3 Corollary 42.16 and Section 49.5 Theorem 49.16 &
Remark 49.17; cf. [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Definition 39
and Theorem 40).

The algebra-independent relational primitives `relPow`, `IsSubdirect`, `IsLinked`,
`eq_univ_of_two_linked`, `eq_univ_of_isLinked`, and `exists_common_neighbor_succ_of_center` are
reused from `CslibFrontier.Logics.Polymorphism.SymmetricAbsorption`.

Scope: this module covers general idempotent algebra absorption, the Barto–Kozik Absorption Theorem
([BartoKozik2012], Section 2.2 Theorem 2.11 (forward direction of Section 2.1 Theorem 2.3; the
converse is not formalized)), and the Taylor / 2-element projection-quotient equivalence; the Smooth
Theorem ([BartoKozik2012], Section 3 Theorem 3.1), smooth-digraph retraction and algebraic-length-1
loop theorems ([BartoKozik2012], Section 3.2 Theorems 3.4–3.6), the Cyclic Term Theorem
([BartoKozik2012], Section 4 Theorem 4.1), WNU/cyclic/Siggers equivalences
([BartoKrokhinWillard2017], Section 4.4 Theorem 41), and CSP NP-completeness
([BartoKrokhinWillard2017], Section 4.4 Corollary 42) are out of scope here.

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.IsAbsorbingInBy`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsAbsorbingIn`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsAbsorbing`: term absorption `B ◁ Q` and `B ◁ A` inside an
  `IdemAlg` [Barto and Kozik][BartoKozik2012], Section 2.1 Definition 2.1.
* `Cslib.Logic.Polymorphism.IdemAlg.IsAbsFree`: absence of proper nonempty absorbing subalgebras.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.isAbsorbingIn_trans`: transitivity of absorption via
  star-composition [Barto and Kozik][BartoKozik2012], Section 2.2 Proposition 2.4.
* `Cslib.Logic.Polymorphism.IdemAlg.isAbsorbingIn_inter`: closure of absorption under binary
  intersection via star-composition [Barto and Kozik][BartoKozik2012], Section 2.2 Proposition 2.4.
* `Cslib.Logic.Polymorphism.IdemAlg.left_center_isAbsorbing`: left-center absorption theorem on a
  finite Taylor algebra for a left-total subalgebra relation into an absorption-free algebra.
* `Cslib.Logic.Polymorphism.IdemAlg.subdirect_linked_eq_univ`: every linked subdirect subalgebra
  relation between finite absorption-free Taylor algebras equals `Set.univ`.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_proper_absorbing_of_subdirect_linked`: the Barto–Kozik
  Absorption Theorem for finite idempotent algebras in a common Taylor variety
  [Barto and Kozik][BartoKozik2012], Section 2.2 Theorem 2.11 (forward direction of Section 2.1
  Theorem 2.3; the converse is not formalized).
* `Cslib.Logic.Polymorphism.IdemAlg.not_hasTaylorTerm_iff_exists_projQuotient`: a finite
  idempotent algebra lacks a Taylor term if and only if some finite subpower (concretely `F_2(A)`)
  admits a surjective 2-element projection quotient [Barto and Kozik][BartoKozik2012], Section 1.3
  Theorem 1.2; [Bodirsky][Bodirsky2026], Section 42.3 Corollary 42.16 and Section 49.5 Theorem 49.16
  (cf. [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Definition 39 and
  Theorem 40).

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [M. Bodirsky, *Graph Homomorphisms and Universal Algebra*][Bodirsky2026]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

/-! ### Term absorption definitions and Proposition 2.4 -/

public section

/-- `B` absorbs `Q` via the `k`-ary formal term `t` inside `A`: `B` and `Q` are subalgebras of `A`
with `B ⊆ Q`, and evaluating `t` on any tuple from `Q` with at most one entry outside `B` lands in
`B` [Barto and Kozik][BartoKozik2012], Section 2.1 Definition 2.1. -/
@[expose] def IsAbsorbingInBy {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) {k : ℕ}
    (t : AlgTerm sig k) (B Q : Set α) : Prop :=
  A.IsSubalg B ∧ A.IsSubalg Q ∧ B ⊆ Q ∧
    ∀ (x : Fin k → α) (j : Fin k), (∀ i, x i ∈ Q) → (∀ i ≠ j, x i ∈ B) → t.eval A x ∈ B

/-- `B` is an absorbing subalgebra of `Q` in `A` (`B ◁ Q`) if some formal term `t` witnesses
`A.IsAbsorbingInBy t B Q` [Barto and Kozik][BartoKozik2012], Definition 2.1. -/
@[expose] def IsAbsorbingIn {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) (B Q : Set α) : Prop :=
  ∃ (k : ℕ) (t : AlgTerm sig k), A.IsAbsorbingInBy t B Q

/-- `B` is an absorbing subalgebra of `A` (`B ◁ A`) if `B` absorbs `Set.univ` in `A`. -/
@[expose] def IsAbsorbing {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) (B : Set α) : Prop :=
  A.IsAbsorbingIn B Set.univ

/-- `A` is absorption-free if it has no proper nonempty absorbing subalgebra. -/
@[expose] def IsAbsFree {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) : Prop :=
  ∀ S : Set α, S.Nonempty → S ≠ Set.univ → ¬ A.IsAbsorbing S

/-- Explicit star-composition witness for transitivity of absorption
[Barto and Kozik][BartoKozik2012], Section 2.2 Proposition 2.4. -/
theorem IsAbsorbingInBy.star_trans {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {m n : ℕ} {s : AlgTerm sig m} {t : AlgTerm sig n} {C B Q : Set α}
    (hCB : A.IsAbsorbingInBy s C B) (hBQ : A.IsAbsorbingInBy t B Q) :
    A.IsAbsorbingInBy (s.star t) C Q := by
  refine ⟨hCB.1, hBQ.2.1, hCB.2.2.1.trans hBQ.2.2.1, fun x j hxQ hxC => ?_⟩
  rw [AlgTerm.eval_star]
  obtain ⟨⟨a₀, b₀⟩, rfl⟩ := finProdFinEquiv.surjective j
  refine hCB.2.2.2 _ a₀ (fun a => hBQ.2.2.2 _ b₀ (fun b => hxQ _) fun b hb => ?_)
    fun a ha => hCB.1.eval_mem t fun b => ?_
  · exact hCB.2.2.1 (hxC _ fun h => hb (congrArg Prod.snd (finProdFinEquiv.injective h)))
  · exact hxC _ fun h => ha (congrArg Prod.fst (finProdFinEquiv.injective h))

/-- Explicit star-composition witness for binary intersection of absorbing subalgebras
[Barto and Kozik][BartoKozik2012], Section 2.2 Proposition 2.4. -/
theorem IsAbsorbingInBy.star_inter {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {m n : ℕ} {s : AlgTerm sig m} {t : AlgTerm sig n} {B₁ B₂ Q : Set α}
    (h₁ : A.IsAbsorbingInBy s B₁ Q) (h₂ : A.IsAbsorbingInBy t B₂ Q) :
    A.IsAbsorbingInBy (s.star t) (B₁ ∩ B₂) Q := by
  refine ⟨h₁.1.inter h₂.1, h₁.2.1, Set.inter_subset_left.trans h₁.2.2.1, fun x j hxQ hxB => ?_⟩
  rw [AlgTerm.eval_star]
  obtain ⟨⟨a₀, b₀⟩, rfl⟩ := finProdFinEquiv.surjective j
  refine ⟨h₁.2.2.2 _ a₀ (fun a => h₁.2.1.eval_mem t fun b => hxQ _) fun a ha =>
    h₁.1.eval_mem t fun b =>
      (hxB _ fun h => ha (congrArg Prod.fst (finProdFinEquiv.injective h))).1,
    h₂.1.eval_mem s fun a => h₂.2.2.2 _ b₀ (fun b => hxQ _) fun b hb =>
      (hxB _ fun h => hb (congrArg Prod.snd (finProdFinEquiv.injective h))).2⟩

/-- **Transitivity of absorption** ([Barto and Kozik][BartoKozik2012], Section 2.2
Proposition 2.4): if `C` absorbs `B` and `B` absorbs `Q` in `A`, then `C` absorbs `Q` in `A`. -/
theorem isAbsorbingIn_trans {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {C B Q : Set α} (hCB : A.IsAbsorbingIn C B) (hBQ : A.IsAbsorbingIn B Q) :
    A.IsAbsorbingIn C Q := by
  obtain ⟨_, s, hs⟩ := hCB
  obtain ⟨_, t, ht⟩ := hBQ
  exact ⟨_, s.star t, hs.star_trans ht⟩

/-- **Intersection of absorbing subalgebras** ([Barto and Kozik][BartoKozik2012], Section 2.2
Proposition 2.4): if `B₁` and `B₂` both absorb `Q` in `A`, then `B₁ ∩ B₂` absorbs `Q` in `A`. -/
theorem isAbsorbingIn_inter {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {B₁ B₂ Q : Set α} (h₁ : A.IsAbsorbingIn B₁ Q) (h₂ : A.IsAbsorbingIn B₂ Q) :
    A.IsAbsorbingIn (B₁ ∩ B₂) Q := by
  obtain ⟨m, s, hs⟩ := h₁
  obtain ⟨n, t, ht⟩ := h₂
  exact ⟨m * n, s.star t, hs.star_inter ht⟩

/-! ### Internal relational closure and Taylor center absorption machinery -/

/-- Relational composition `SetRel.comp` preserves subalgebras of product `IdemAlg`s. -/
private theorem isSubalg_comp {sig : AlgSig} {α β γ : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {C : IdemAlg sig γ}
    {R : SetRel α β} {S : SetRel β γ}
    (hR : (A.prod B).IsSubalg R) (hS : (B.prod C).IsSubalg S) :
    (A.prod C).IsSubalg (R.comp S) := fun f x hx => by
  choose b hbR hbS using hx
  exact ⟨B.op f b, hR.op_mem f (fun i => ((x i).1, b i)) hbR,
    hS.op_mem f (fun i => (b i, (x i).2)) hbS⟩

/-- Relational converse `SetRel.inv` preserves subalgebras of product `IdemAlg`s. -/
private theorem isSubalg_inv {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {R : SetRel α β}
    (hR : (A.prod B).IsSubalg R) :
    (B.prod A).IsSubalg R.inv :=
  fun f x hx => hR.op_mem f (fun i => ((x i).2, (x i).1)) hx

/-- Relational powers `relPow R n` preserve subalgebras of `A.prod A`. -/
private theorem isSubalg_relPow {sig : AlgSig} {α : Type*} {A : IdemAlg sig α} {R : SetRel α α}
    (hR : (A.prod A).IsSubalg R) (n : ℕ) :
    (A.prod A).IsSubalg (relPow R n) := by
  induction n with
  | zero => exact fun f _ hx => congrArg (A.op f) (funext hx)
  | succ _ ih => exact isSubalg_comp ih hR

/-- Right fiber `{b | (a, b) ∈ R}` of a binary relation `R ⊆ α × β` over `a`. -/
private def fiber {α β : Type*} (R : Set (α × β)) (a : α) : Set β :=
  {b | (a, b) ∈ R}

/-- Upper fiber cone `{x | fiber R a ⊆ fiber R x}` of elements whose fiber contains `fiber R a`. -/
private def upperFiber {α β : Type*} (R : Set (α × β)) (a : α) : Set α :=
  {x | fiber R a ⊆ fiber R x}

/-- Lower fiber cone `{x | fiber R x ⊆ fiber R a}` of elements whose fiber is contained in
`fiber R a`. -/
private def lowerFiber {α β : Type*} (R : Set (α × β)) (a : α) : Set α :=
  {x | fiber R x ⊆ fiber R a}

/-- Left center `{a | ∀ b, (a, b) ∈ R}` of a binary relation `R ⊆ α × β`. -/
private def leftCenter {α β : Type*} (R : Set (α × β)) : Set α :=
  {a | ∀ b, (a, b) ∈ R}

/-- Binary term obtained from an `m`-ary term `t` by substituting `.var 0` on `true` coordinates
of `u` and `.var 1` on `false` coordinates of `u`. -/
private def binTermOfMask {sig : AlgSig} {m : ℕ} (t : AlgTerm sig m) (u : Fin m → Bool) :
    AlgTerm sig 2 :=
  t.subst fun j => if u j then .var ⟨0, by decide⟩ else .var ⟨1, by decide⟩

/-- Arity of the right-nested star-fold of a list of binary terms. -/
private def starFoldArity {sig : AlgSig} : List (AlgTerm sig 2) → ℕ
  | [] => 1
  | _ :: ps => 2 * starFoldArity ps

/-- Right-nested star-composition of a list of binary terms. -/
private def starFold {sig : AlgSig} : (l : List (AlgTerm sig 2)) → AlgTerm sig (starFoldArity l)
  | [] => .var ⟨0, Nat.zero_lt_one⟩
  | p :: ps => p.star (starFold ps)

/-- Arity of the `n`-fold star-power of a `k`-ary term. -/
private def starPowArity (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => k * starPowArity k n

/-- `n`-fold star-power of a `k`-ary term `t`. -/
private def starPow {sig : AlgSig} {k : ℕ} (t : AlgTerm sig k) :
    (n : ℕ) → AlgTerm sig (starPowArity k n)
  | 0 => .var ⟨0, Nat.zero_lt_one⟩
  | n + 1 => t.star (starPow t n)

private theorem isSubalg_fiber {sig : AlgSig} {α β : Type*} {A : IdemAlg sig α} {B : IdemAlg sig β}
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (a : α) :
    B.IsSubalg (fiber R a) := by
  intro f x hx
  have h := hR f (fun i => (a, x i)) hx
  simp only [prod_op, Function.comp_def, A.op_idem] at h
  exact h

private theorem isSubalg_upperFiber {sig : AlgSig} {α β : Type*} {A : IdemAlg sig α}
    {B : IdemAlg sig β}
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (a : α) :
    A.IsSubalg (upperFiber R a) := by
  intro f x hx b hb
  have hmem : (A.op f x, B.op f (fun _ => b)) ∈ R :=
    hR f (fun i => (x i, b)) fun i => hx i hb
  rwa [B.op_idem] at hmem

private theorem isSubalg_leftCenter {sig : AlgSig} {α β : Type*} {A : IdemAlg sig α}
    {B : IdemAlg sig β}
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) :
    A.IsSubalg (leftCenter R) := by
  intro f x hx b
  have h : (A.op f x, B.op f fun _ => b) ∈ R := hR f (fun i => (x i, b)) (fun i => hx i b)
  rwa [B.op_idem] at h

private theorem isTaylorTerm_norm {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {m : ℕ} {t : AlgTerm sig m} (ht : A.IsTaylorTerm t) (i : Fin m) :
    ∃ u v : Fin m → Bool, u i = true ∧ v i = false ∧
      ∀ x y : α,
        t.eval A (fun j => if u j then x else y) = t.eval A (fun j => if v j then x else y) := by
  obtain ⟨u, v, huv, heq⟩ := ht i
  cases hu : u i <;> cases hv : v i
  · exact absurd (hu.trans hv.symm) huv
  · exact ⟨v, u, hv, hu, fun x y => (heq x y).symm⟩
  · exact ⟨u, v, hu, hv, heq⟩
  · exact absurd (hu.trans hv.symm) huv

/-- For any `a ∉ leftCenter R` and any `m`-ary term `t`, if `B` is absorption-free then some
coordinate `i : Fin m` forces `t` to strictly enlarge `fiber R a` whenever all inputs lie in
`upperFiber R a` and the `i`-th input lies in `leftCenter R`. -/
private theorem exists_coord_strict_fiber {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (hB : B.IsAbsFree)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (hR1 : ∀ a : α, ∃ b : β, (a, b) ∈ R)
    {a : α} (ha : a ∉ leftCenter R) {m : ℕ} (t : AlgTerm sig m) :
    ∃ i : Fin m, ∀ x : Fin m → α, (∀ j, x j ∈ upperFiber R a) → x i ∈ leftCenter R →
      fiber R a ⊂ fiber R (t.eval A x) := by
  have hforall : ¬ ∀ (y : Fin m → β) (i : Fin m),
      (∀ j, y j ∈ Set.univ) → (∀ j ≠ i, y j ∈ fiber R a) → t.eval B y ∈ fiber R a :=
    fun h => hB (fiber R a) (hR1 a) (fun heq => ha fun b => Set.eq_univ_iff_forall.mp heq b)
      ⟨m, t, isSubalg_fiber hR a, isSubalg_univ B, Set.subset_univ _, h⟩
  simp only [not_forall] at hforall
  obtain ⟨y, i, _, hyj, hnot⟩ := hforall
  refine ⟨i, fun x hx hxi => ⟨(isSubalg_upperFiber hR a).eval_mem t hx, fun hsub => hnot ?_⟩⟩
  have hmem := hR.eval_mem t (x := fun j => (x j, y j)) fun j =>
    if hji : j = i then hji ▸ hxi (y j) else hx j (hyj j hji)
  rw [AlgTerm.eval_prod] at hmem
  exact hsub hmem

/-- Specializing `exists_coord_strict_fiber` via the normalized Taylor identities of `t` yields, for
each `a ∉ leftCenter R`, a binary term `binTermOfMask t (u i)` strictly enlarging `fiber R a` on
both `upperFiber R a × leftCenter R` and `leftCenter R × upperFiber R a`. -/
private theorem exists_bin_strict_fiber {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} (hB : B.IsAbsFree)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (hR1 : ∀ a : α, ∃ b : β, (a, b) ∈ R)
    {m : ℕ} (t : AlgTerm sig m) (u v : Fin m → Fin m → Bool)
    (hu : ∀ i, u i i = true) (hv : ∀ i, v i i = false)
    (huv : ∀ i (x y : α),
      t.eval A (fun j => if u i j then x else y) = t.eval A (fun j => if v i j then x else y))
    {a : α} (ha : a ∉ leftCenter R) :
    ∃ i : Fin m, ∀ x ∈ upperFiber R a, ∀ c ∈ leftCenter R,
      fiber R a ⊂ fiber R ((binTermOfMask t (u i)).eval A ![x, c]) ∧
      fiber R a ⊂ fiber R ((binTermOfMask t (u i)).eval A ![c, x]) := by
  obtain ⟨i, hi⟩ := exists_coord_strict_fiber hB hR hR1 ha t
  refine ⟨i, fun x hx c hc => ?_⟩
  have heval (p q : α) :
      (binTermOfMask t (u i)).eval A ![p, q] = t.eval A (fun j => if u i j then p else q) := by
    rw [binTermOfMask, AlgTerm.eval_subst]
    congr 1; funext j; cases u i j <;> rfl
  have huf : c ∈ upperFiber R a := fun _ _ => hc _
  refine ⟨?_, ?_⟩
  · rw [heval, huv]
    exact hi (fun j => if v i j then x else c)
      (fun j => by cases v i j <;> [exact huf; exact hx])
      (by rw [ite_eq_right (Bool.eq_false_iff.mp (hv i))]; exact hc)
  · rw [heval]
    exact hi (fun j => if u i j then c else x)
      (fun j => by cases u i j <;> [exact hx; exact huf])
      (by rw [ite_eq_left (hu i)]; exact hc)

/-- Star-folding a list of binary terms preserves `upperFiber R a` and strictly enlarges `fiber R a`
whenever at least one term in the list strictly enlarges `fiber R a` on both sides against
`leftCenter R`. -/
private theorem starFold_strict_fiber {sig : AlgSig} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    (l : List (AlgTerm sig 2)) {a : α}
    (hp : ∃ p ∈ l, ∀ z ∈ upperFiber R a, ∀ c ∈ leftCenter R,
      fiber R a ⊂ fiber R (p.eval A ![z, c]) ∧ fiber R a ⊂ fiber R (p.eval A ![c, z]))
    (x : Fin (starFoldArity l) → α) (j : Fin (starFoldArity l))
    (hj : x j ∈ upperFiber R a) (hx : ∀ i ≠ j, x i ∈ leftCenter R) :
    fiber R a ⊂ fiber R ((starFold l).eval A x) := by
  induction l with
  | nil =>
    obtain ⟨_, hp_mem, _⟩ := hp
    exact (List.not_mem_nil hp_mem).elim
  | cons q ps ih =>
    obtain ⟨⟨u₀, b₀⟩, rfl⟩ := finProdFinEquiv.surjective j
    let y : Fin 2 → α := fun u => (starFold ps).eval A (fun b => x (finProdFinEquiv (u, b)))
    have hy_lc : ∀ u ≠ u₀, y u ∈ leftCenter R := fun u hu =>
      (isSubalg_leftCenter hR).eval_mem (starFold ps) fun b =>
        hx _ fun h => hu (congrArg Prod.fst (finProdFinEquiv.injective h))
    have hx_snd : ∀ b ≠ b₀, x (finProdFinEquiv (u₀, b)) ∈ leftCenter R := fun b hb =>
      hx _ fun h => hb (congrArg Prod.snd (finProdFinEquiv.injective h))
    have heval : (starFold (q :: ps)).eval A x = q.eval A y :=
      AlgTerm.eval_star A q (starFold ps) x
    rw [heval]
    obtain ⟨p, hp_mem, hp_prop⟩ := hp
    rcases List.mem_cons.mp hp_mem with rfl | hps
    · have hy_uf : y u₀ ∈ upperFiber R a :=
        (isSubalg_upperFiber hR a).eval_mem (starFold ps) fun b =>
          if hb : b = b₀ then hb ▸ hj else fun _ _ => hx_snd b hb _
      rw [show y = ![y 0, y 1] from funext fun u => by fin_cases u <;> rfl]
      fin_cases u₀
      · exact (hp_prop (y 0) hy_uf (y 1) (hy_lc 1 (by decide))).1
      · exact (hp_prop (y 1) hy_uf (y 0) (hy_lc 0 (by decide))).2
    · exact ssubset_of_ssubset_of_subset
        (ih ⟨p, hps, hp_prop⟩ (fun b => x (finProdFinEquiv (u₀, b))) b₀ hj hx_snd) <|
        (isSubalg_upperFiber hR (y u₀)).eval_mem q fun u =>
          if hu : u = u₀ then hu ▸ Set.Subset.rfl else fun d _ => hy_lc u hu d

/-- Iterating a fiber-enlarging term `G` via `starPow` `n` times either lands in `leftCenter R` or
increases the cardinality of `lowerFiber R (x j)` by at least `n`. -/
private theorem starPow_card_fiber {sig : AlgSig} {α β : Type*} [Finite α]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    {K : ℕ} (G : AlgTerm sig K)
    (hG : ∀ a, a ∉ leftCenter R → ∀ (y : Fin K → α) (b : Fin K),
      y b = a → (∀ r ≠ b, y r ∈ leftCenter R) → fiber R a ⊂ fiber R (G.eval A y))
    (n : ℕ) (x : Fin (starPowArity K n) → α) (j : Fin (starPowArity K n))
    (hx : ∀ i ≠ j, x i ∈ leftCenter R) :
    (starPow G n).eval A x ∈ leftCenter R ∨
      (lowerFiber R (x j)).ncard + n ≤ (lowerFiber R ((starPow G n).eval A x)).ncard := by
  induction n with
  | zero =>
    exact Or.inr (by rw [starPow, AlgTerm.eval_var, Fin.eq_zero j, Nat.add_zero]; exact le_rfl)
  | succ n ih =>
    obtain ⟨⟨r₀, c₀⟩, rfl⟩ := finProdFinEquiv.surjective j
    let y : Fin K → α := fun r => (starPow G n).eval A fun c => x (finProdFinEquiv (r, c))
    have hlc := isSubalg_leftCenter hR
    have hy_ne : ∀ r ≠ r₀, y r ∈ leftCenter R := fun r hr =>
      hlc.eval_mem (starPow G n) fun c =>
        hx _ fun h => hr (congrArg Prod.fst (finProdFinEquiv.injective h))
    have heval : (starPow G (n + 1)).eval A x = G.eval A y :=
      AlgTerm.eval_star A G (starPow G n) x
    rw [heval]
    by_cases hy₀ : y r₀ ∈ leftCenter R
    · exact Or.inl (hlc.eval_mem G fun r => if hr : r = r₀ then hr ▸ hy₀ else hy_ne r hr)
    · have hc₀ : ∀ c ≠ c₀, x (finProdFinEquiv (r₀, c)) ∈ leftCenter R := fun c hc =>
        hx _ fun h => hc (congrArg Prod.snd (finProdFinEquiv.injective h))
      have hcard : (lowerFiber R (x (finProdFinEquiv (r₀, c₀)))).ncard + n ≤
          (lowerFiber R (y r₀)).ncard :=
        (ih (fun c => x (finProdFinEquiv (r₀, c))) c₀ hc₀).resolve_left hy₀
      have hstrict := hG (y r₀) hy₀ y r₀ rfl hy_ne
      have hsub : lowerFiber R (y r₀) ⊂ lowerFiber R (G.eval A y) :=
        ⟨fun _ hw => hw.trans hstrict.1, fun hsub => hstrict.2 (hsub Set.Subset.rfl)⟩
      have hlt : (lowerFiber R (y r₀)).ncard < (lowerFiber R (G.eval A y)).ncard :=
        Set.ncard_lt_ncard hsub (Set.toFinite _)
      exact Or.inr (by omega)

/-! ### Left-center absorption theorem and Barto–Kozik Absorption Theorem -/

/-- **Taylor Left-Center Absorption Theorem**: if `A` is finite and admits a Taylor term, `B` is
absorption-free, and `R ⊆ α × β` is a subalgebra of `A.prod B` with total left projection, then
the left center `{a | ∀ b, (a, b) ∈ R}` absorbs `A`
([Barto and Kozik][BartoKozik2012], Section 2.2). -/
theorem left_center_isAbsorbing {sig : AlgSig} {α β : Type*} [Finite α]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (hB : B.IsAbsFree)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (hR1 : ∀ a : α, ∃ b : β, (a, b) ∈ R) :
    A.IsAbsorbing {a : α | ∀ b : β, (a, b) ∈ R} := by
  obtain ⟨m, t, ht⟩ := htA
  choose u v hu hv huv using fun i => isTaylorTerm_norm ht i
  let l : List (AlgTerm sig 2) := List.ofFn fun i : Fin m => binTermOfMask t (u i)
  let G := starFold l
  have hG : ∀ a, a ∉ leftCenter R → ∀ (y : Fin (starFoldArity l) → α) (b : Fin (starFoldArity l)),
      y b = a → (∀ r ≠ b, y r ∈ leftCenter R) → fiber R a ⊂ fiber R (G.eval A y) := by
    intro a ha y b hyb hy
    obtain ⟨i, hi⟩ := exists_bin_strict_fiber hB hR hR1 t u v hu hv huv ha
    exact starFold_strict_fiber hR l ⟨binTermOfMask t (u i), List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
      y b (hyb ▸ Set.Subset.rfl) hy
  let n := Nat.card α + 1
  refine ⟨starPowArity (starFoldArity l) n, starPow G n, isSubalg_leftCenter hR,
    isSubalg_univ A, Set.subset_univ _, fun x j _ hx => ?_⟩
  rcases starPow_card_fiber hR G hG n x j hx with hmem | hcard
  · exact hmem
  · have hle : (lowerFiber R ((starPow G n).eval A x)).ncard ≤ Nat.card α := by
      simpa only [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    omega

/-- Inductive arity extension of common right neighbors when `A` is finite, Taylor, and
absorption-free: if every `k`-tuple (`k ≥ 2`) in `α` shares a right `R`-neighbor, then so does
every `(k + 1)`-tuple. -/
private theorem exists_common_neighbor_succ {sig : AlgSig} {α β : Type*} [Finite α]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (hA : A.IsAbsFree)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) {k : ℕ} (hk : 2 ≤ k)
    (ih : ∀ s : Fin k → α, ∃ b : β, ∀ i, (s i, b) ∈ R)
    (s : Fin (k + 1) → α) : ∃ b : β, ∀ i, (s i, b) ∈ R := by
  refine exists_common_neighbor_succ_of_center hk ih s fun hrefl hne =>
    by_contra fun hneU => hA _ hne hneU
      (left_center_isAbsorbing htA hA ?_ fun a => ⟨a, hrefl a⟩)
  intro f x hx
  choose b hbs hb1 hb2 using hx
  refine ⟨B.op f b, fun i => ?_,
    hR.op_mem f (fun j => ((x j).1, b j)) hb1, hR.op_mem f (fun j => ((x j).2, b j)) hb2⟩
  have hm := hR.op_mem f (fun j => (s ⟨i.val, by omega⟩, b j)) fun j => hbs j i
  simpa only [prod_op, Function.comp_def, A.op_idem] using hm

/-- Every `2`-linked (`R.comp R.inv = Set.univ`) subdirect subalgebra relation between finite
absorption-free Taylor algebras is `Set.univ`. -/
private theorem full_of_two_linked {sig : AlgSig} {α β : Type*} [Finite α] [Finite β]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    (hA : A.IsAbsFree) (hB : B.IsAbsFree)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R) (hsub : IsSubdirect R)
    (h2 : SetRel.comp R (SetRel.inv R) = Set.univ) :
    R = Set.univ :=
  eq_univ_of_two_linked h2 (fun hk ih => exists_common_neighbor_succ htA hA hR hk ih)
    fun hCne => by_contra fun hCneU =>
      hB _ hCne hCneU (left_center_isAbsorbing htB hA (isSubalg_inv hR) hsub.2)

/-- Contrapositive form of the Barto–Kozik Absorption Theorem: every linked subdirect subalgebra
relation between finite absorption-free Taylor algebras equals `Set.univ`
[Barto and Kozik][BartoKozik2012], Section 2.2 Theorem 2.11 (forward direction of Section 2.1
Theorem 2.3; the converse is not formalized). -/
theorem subdirect_linked_eq_univ {sig : AlgSig} {α β : Type*} [Finite α] [Finite β]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    (hA : A.IsAbsFree) (hB : B.IsAbsFree)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    (hsub : IsSubdirect R) (hlink : IsLinked R) :
    R = Set.univ :=
  eq_univ_of_isLinked hlink (full_of_two_linked htA htB hA hB hR hsub)
    fun n => full_of_two_linked htA htA hA hA
      (isSubalg_relPow (isSubalg_comp hR (isSubalg_inv hR)) n)

/-- **Barto–Kozik Absorption Theorem** ([Barto and Kozik][BartoKozik2012], Section 2.2 Theorem 2.11
(forward direction of Section 2.1 Theorem 2.3; the converse is not formalized)): if `A` and `B` are
finite idempotent algebras in a common Taylor variety (witnessed by `(A.prod B).HasTaylorTerm`) and
`R` is a proper subdirect linked subalgebra of `A.prod B`, then either `A` or `B` has a proper
nonempty absorbing subalgebra. -/
theorem exists_proper_absorbing_of_subdirect_linked {sig : AlgSig}
    {α : Type*} {β : Type*} [Finite α] [Finite β]
    (A : IdemAlg sig α) (B : IdemAlg sig β)
    (ht : (A.prod B).HasTaylorTerm)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    (hsub : IsSubdirect R) (hlink : IsLinked R) (hne : R ≠ Set.univ) :
    (∃ S : Set α, S.Nonempty ∧ S ≠ Set.univ ∧ A.IsAbsorbing S) ∨
    (∃ T : Set β, T.Nonempty ∧ T ≠ Set.univ ∧ B.IsAbsorbing T) := by
  by_contra h
  obtain ⟨⟨a, b⟩, _⟩ := not_forall.mp (mt Set.eq_univ_of_forall hne)
  have : Nonempty α := ⟨a⟩
  have : Nonempty β := ⟨b⟩
  have hA : A.IsAbsFree := fun S hSn hSu hSa => h (Or.inl ⟨S, hSn, hSu, hSa⟩)
  have hB : B.IsAbsFree := fun T hTn hTu hTa => h (Or.inr ⟨T, hTn, hTu, hTa⟩)
  exact hne (subdirect_linked_eq_univ ht.of_prod_left ht.of_prod_right hA hB hR hsub hlink)

/-- **Taylor Term Characterization** ([Barto and Kozik][BartoKozik2012], Section 1.3 Theorem 1.2;
[Bodirsky][Bodirsky2026], Section 42.3 Corollary 42.16 and Section 49.5 Theorem 49.16; cf.
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Definition 39 and Theorem 40):
a finite idempotent algebra `A` fails to admit a Taylor term if and only if some finite subpower of
`A` (concretely the 2-generated free algebra `F_2(A)`) admits a surjective 2-element projection
quotient `AlgProjQuotient A`. -/
theorem not_hasTaylorTerm_iff_exists_projQuotient {sig : AlgSig} {α : Type*} [Finite α]
    (A : IdemAlg sig α) :
    ¬ A.HasTaylorTerm ↔ Nonempty (AlgProjQuotient A) := by
  exact ⟨exists_projQuotient_of_not_hasTaylorTerm A, not_hasTaylorTerm_of_projQuotient⟩

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity witness for `IsAbsorbing` and `exists_proper_absorbing_of_subdirect_linked`: on
the 2-element Boolean semilattice `(Bool, &&)`, `{false}` is a proper nonempty absorbing
subalgebra, and `R = {(false, false), (false, true), (true, false)}` is a proper subdirect linked
subalgebra of `semilat.prod semilat` (with `(semilat.prod semilat).HasTaylorTerm`). -/
private example :
    let binSig : AlgSig := ⟨Unit, fun _ => 2, fun _ => Nat.zero_lt_two⟩
    let semilat : IdemAlg binSig Bool :=
      ⟨fun _ x => x ⟨0, Nat.zero_lt_two⟩ && x ⟨1, Nat.one_lt_two⟩, fun _ a => Bool.and_self a⟩
    let R : Set (Bool × Bool) := {p | p.1 = false ∨ p.2 = false}
    (semilat.prod semilat).HasTaylorTerm ∧
      (semilat.prod semilat).IsSubalg R ∧
      IsSubdirect R ∧
      IsLinked R ∧
      R ≠ Set.univ ∧
      semilat.IsAbsorbing {false} := by
  intro binSig semilat R
  refine ⟨⟨2, AlgTerm.basic (), fun i => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨![true, false], ![false, true], by fin_cases i <;> decide, fun x y =>
      Prod.ext (Bool.and_comm x.1 y.1) (Bool.and_comm x.2 y.2)⟩
  · intro _ x hx
    rcases hx ⟨0, Nat.zero_lt_two⟩ with h0 | h0
    · exact Or.inl (by simp only [prod_op, semilat, Function.comp_apply, h0, Bool.false_and])
    · exact Or.inr (by simp only [prod_op, semilat, Function.comp_apply, h0, Bool.false_and])
  · exact ⟨fun _ => ⟨false, Or.inr rfl⟩, fun _ => ⟨false, Or.inl rfl⟩⟩
  · refine ⟨1, Nat.zero_lt_one, Set.eq_univ_of_forall fun p => ?_⟩
    exact ⟨p.1, rfl, ⟨false, Or.inr rfl, Or.inr rfl⟩⟩
  · intro hU
    have hmem : (true, true) ∈ R := by rw [hU]; trivial
    rcases hmem with h | h <;> exact Bool.noConfusion h
  · refine ⟨2, AlgTerm.basic (), IdemAlg.isSubalg_singleton semilat false,
      IdemAlg.isSubalg_univ semilat, Set.subset_univ _, fun x j _ hx => ?_⟩
    simp only [AlgTerm.eval_basic, semilat, Set.mem_singleton_iff]
    fin_cases j
    · rw [hx ⟨1, Nat.one_lt_two⟩ (by decide), Bool.and_false]
    · rw [hx ⟨0, Nat.zero_lt_two⟩ (by decide), Bool.false_and]

end

end Cslib.Logic.Polymorphism.IdemAlg
