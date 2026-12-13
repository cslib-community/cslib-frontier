/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Unification

/-!
# Unification on a finite set of subterms

Identify syntactically equal subterms, including repeated variables. A unifier
identifies the roots, and equal function applications have equal heads and
corresponding arguments. To exclude cyclic equations, require a strict order
from each child to its parent that respects the identifications.

## Main definitions

* `ValidEquivalence` describes compatible identifications and a strict order
  on a finite list of subterms, using `root` and `children`.

## Main results

* `mem_unifiable_iff_validEquivalence` characterizes finite unifiability by the
  existence of a valid equivalence identifying the roots.

## References

* [DworkKanellakisMitchell1984], §2.2, Proposition 1, finite case on the
  graph of subterms.
-/

public section

open Cslib.TermRewriting FirstOrder FirstOrder.Language

namespace Cslib.Complexity.Unification

variable {L : Language} {α : Type*}

/-- A valid equivalence relation in the sense of [DworkKanellakisMitchell1984], p. 39.
The `args` condition makes `same` a correspondence. Together with reflexivity, symmetry
and transitivity this gives a c-e relation. The `heads` condition gives homogeneity.
The strict order `below` witnesses acyclicity of the classes. It needs to respect
equivalence only at its upper endpoint. -/
structure ValidEquivalence (nodes : List (L.Term α))
    (same below : L.Term α → L.Term α → Prop) : Prop where
  /-- Identical subterms coincide. -/
  refl : ∀ x ∈ nodes, same x x
  /-- Equality is symmetric. -/
  symm : ∀ x ∈ nodes, ∀ y ∈ nodes, same x y → same y x
  /-- Equality is transitive. -/
  trans : ∀ x ∈ nodes, ∀ y ∈ nodes, ∀ z ∈ nodes, same x y → same y z → same x z
  /-- Distinct function symbols cannot coincide. -/
  heads : ∀ x ∈ nodes, ∀ y ∈ nodes, same x y → isVar x ∨ isVar y ∨ root x = root y
  /-- Corresponding children of identified nodes are identified. -/
  args : ∀ x ∈ nodes, ∀ y ∈ nodes, same x y →
    ∀ p ∈ (children x).zip (children y), same p.1 p.2
  /-- The strict order is irreflexive. -/
  irrefl : ∀ x ∈ nodes, ¬ below x x
  /-- Every argument lies strictly below its parent. -/
  child : ∀ x ∈ nodes, ∀ y ∈ children x, below y x
  /-- A chain of descents is strict. -/
  chain : ∀ x ∈ nodes, ∀ y ∈ nodes, ∀ z ∈ nodes, below x y → below y z → below x z
  /-- Equivalent nodes have the same strict predecessors. -/
  transport : ∀ x ∈ nodes, ∀ y ∈ nodes, ∀ z ∈ nodes, below x y → same y z → below x z

namespace ValidEquivalence

variable {nodes : List (L.Term α)} {same below : L.Term α → L.Term α → Prop}

private theorem of_subst (nodes : List (L.Term α)) (σ : α → L.Term α) :
    ValidEquivalence nodes (fun x y => x.subst σ = y.subst σ)
      (fun x y => termSize (x.subst σ) < termSize (y.subst σ)) where
  refl _ _ := rfl
  symm _ _ _ _ := Eq.symm
  trans _ _ _ _ _ _ := Eq.trans
  heads x _ y _ h := by
    have hroot := congrArg root h
    cases x <;> cases y <;> simp only [isVar_var, isVar_func, Bool.false_eq_true,
      true_or, false_or]
    exact hroot
  args x _ y _ h := by
    cases x <;> cases y <;> simp only [children, List.zip_nil_left, List.zip_nil_right,
      List.not_mem_nil, false_implies, implies_true]
    obtain ⟨rfl, _, ht⟩ := Term.func.inj h
    simp only [List.zip_map', List.forall_mem_map]
    exact fun i _ => congrFun (eq_of_heq ht) i
  irrefl _ _ := lt_irrefl _
  child x _ y hy := by
    cases x with
    | var => simp [children] at hy
    | @func n f ts =>
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact termSize_lt_termSize_func f (fun j => (ts j).subst σ) i
  chain _ _ _ _ _ _ := lt_trans
  transport _ _ _ _ _ _ h e := e ▸ h

-- Equivalent nodes have identical sets of predecessors. Along a strict
-- edge these sets increase properly, so their cardinalities give a rank.
private theorem exists_level (h : ValidEquivalence nodes same below) :
    ∃ level : L.Term α → ℕ, (∀ x, level x ≤ nodes.length) ∧
      (∀ x ∈ nodes, ∀ y ∈ nodes, same x y → level x = level y) ∧
      (∀ x ∈ nodes, ∀ y ∈ nodes, below x y → level x < level y) := by
  classical
  let pred (x : L.Term α) := nodes.toFinset.filter fun t => below t x
  refine ⟨fun x => (pred x).card, fun _ =>
    (Finset.card_filter_le _ _).trans (List.toFinset_card_le _), ?_, ?_⟩
  · intro x hx y hy he
    refine congrArg Finset.card (Finset.filter_congr ?_)
    intro t ht
    rw [List.mem_toFinset] at ht
    exact ⟨fun htx => h.transport t ht x hx y hy htx he,
      fun hty => h.transport t ht y hy x hx hty (h.symm x hx y hy he)⟩
  · intro x hx y hy hxy
    have incl : pred x ⊆ pred y := Finset.monotone_filter_right _ fun t ht htx =>
      h.chain t (List.mem_toFinset.mp ht) x hx y hy htx hxy
    have hmem : x ∈ pred y := by simp [pred, hx, hxy]
    have hnot : x ∉ pred x := by simp [pred, h.irrefl x hx]
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset incl).mpr ⟨x, hmem, hnot⟩)

-- Assign a new value to each class with a function application, using the
-- previous values of its children. The choice of application is immaterial.
private theorem lift_values (h : ValidEquivalence nodes same below)
    (closed : ∀ x ∈ nodes, ∀ y ∈ children x, y ∈ nodes)
    (v : L.Term α → L.Term α) (hv : ∀ x ∈ nodes, ∀ y ∈ nodes, same x y → v x = v y) :
    ∃ w : L.Term α → L.Term α,
      (∀ x ∈ nodes, ∀ y ∈ nodes, same x y → w x = w y) ∧
      ∀ {n} (f : L.Functions n) (ts : Fin n → L.Term α),
        Term.func f ts ∈ nodes → w (.func f ts) = .func f (v ∘ ts) := by
  classical
  let values (x : L.Term α) : Set (L.Term α) :=
    {z | ∃ (n : ℕ) (f : L.Functions n) (ts : Fin n → L.Term α),
      Term.func f ts ∈ nodes ∧ same x (.func f ts) ∧ z = .func f (v ∘ ts)}
  let choose (s : Set (L.Term α)) (d : L.Term α) := if hs : s.Nonempty then hs.some else d
  refine ⟨fun x => choose (values x) (v x), ?_, ?_⟩
  · intro x hx y hy he
    have heq : values x = values y := by
      ext z
      refine exists_congr fun n => exists_congr fun f => exists_congr fun ts => ?_
      exact and_congr_right fun ht => and_congr_left fun _ =>
        ⟨h.trans y hy x hx _ ht (h.symm x hx y hy he), h.trans x hx y hy _ ht he⟩
    exact congrArg₂ choose heq (hv x hx y hy he)
  · intro n f ts ht
    have hs : (values (.func f ts)).Nonempty :=
      ⟨_, n, f, ts, ht, h.refl _ ht, rfl⟩
    simp only [choose, dite_eq_left hs]
    obtain ⟨m, g, us, hu, he, hz⟩ := hs.some_mem
    have hh := h.heads _ ht _ hu he
    simp only [isVar_func, Bool.false_eq_true, false_or, root, Sum.inr.injEq,
      Sigma.mk.inj_iff] at hh
    obtain ⟨rfl, rfl⟩ := hh
    rw [hz]
    congr 1
    funext i
    have args := h.args _ ht _ hu he
    simp only [children, List.zip_map', List.forall_mem_map] at args
    exact (hv (ts i) (closed _ ht _ (by simp [children]))
      (us i) (closed _ hu _ (by simp [children])) (args i (List.mem_finRange i))).symm

-- Extend the valuation one level at a time. Keep all values below the
-- current level, so applications just assigned have their final arguments.
private theorem realize (h : ValidEquivalence nodes same below)
    (closed : ∀ x ∈ nodes, ∀ y ∈ children x, y ∈ nodes) (d : L.Term α) :
    ∃ σ : α → L.Term α, ∀ x ∈ nodes, ∀ y ∈ nodes, same x y → x.subst σ = y.subst σ := by
  obtain ⟨level, bound, agree, strict⟩ := h.exists_level
  have lower {n : ℕ} {f : L.Functions n} {ts : Fin n → L.Term α}
      (ht : Term.func f ts ∈ nodes) (i : Fin n) : level (ts i) < level (.func f ts) :=
    strict _ (closed _ ht _ (by simp [children])) _ ht (h.child _ ht _ (by simp [children]))
  have stage (k : ℕ) : ∃ v : L.Term α → L.Term α,
      (∀ x ∈ nodes, ∀ y ∈ nodes, same x y → v x = v y) ∧
      ∀ {n} (f : L.Functions n) (ts : Fin n → L.Term α), Term.func f ts ∈ nodes →
        level (.func f ts) < k → v (.func f ts) = .func f (v ∘ ts) := by
    induction k with
    | zero =>
      exact ⟨fun _ => d, fun _ _ _ _ _ => rfl, fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨v, hv, app⟩ := ih
      obtain ⟨w, hw, step⟩ := h.lift_values closed v hv
      let u x := if level x < k then v x else w x
      refine ⟨u, ?_, ?_⟩
      · intro x hx y hy he
        simp only [u, agree x hx y hy he, hv x hx y hy he, hw x hx y hy he]
      · intro n f ts ht hk
        have hu : u ∘ ts = v ∘ ts := by
          funext i
          exact ite_eq_left (lt_of_lt_of_le (lower ht i) (Nat.le_of_lt_succ hk))
        rw [hu]
        unfold u
        split
        · exact app f ts ht ‹_›
        · exact step f ts ht
  obtain ⟨v, hv, app⟩ := stage (nodes.length + 1)
  let σ := v ∘ Term.var
  have eval (x : L.Term α) (hx : x ∈ nodes) : x.subst σ = v x := by
    induction x with
    | var => rfl
    | func f ts ih =>
      rw [app f ts hx (Nat.lt_succ_of_le (bound _)), Term.subst]
      exact congrArg (Term.func f) (funext fun i => ih i (closed _ hx _ (by simp [children])))
  exact ⟨σ, fun x hx y hy he => (eval x hx).trans ((hv x hx y hy he).trans (eval y hy).symm)⟩

end ValidEquivalence

/-- On any finite list closed under taking arguments and containing both sides,
a finite unifier exists exactly when a valid equivalence identifies the roots. -/
theorem mem_unifiable_iff_validEquivalence (p : UnificationInstance L α)
    (nodes : List (L.Term α)) (hl : p.lhs ∈ nodes) (hr : p.rhs ∈ nodes)
    (closed : ∀ x ∈ nodes, ∀ y ∈ children x, y ∈ nodes) :
    p ∈ Unifiable L α ↔ ∃ same below, ValidEquivalence nodes same below ∧ same p.lhs p.rhs := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨_, _, ValidEquivalence.of_subst nodes σ, hσ⟩
  · rintro ⟨same, below, h, he⟩
    obtain ⟨σ, hσ⟩ := h.realize closed p.lhs
    exact ⟨σ, hσ _ hl _ hr he⟩

end Cslib.Complexity.Unification
