/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import CslibFrontier.Logics.Polymorphism
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-!
# Finite-domain constraint relations and Inv–Pol primitive-positive definability

This module defines constraint relations `langRelation` and common polymorphisms
`HasLangPolymorphism` for fixed-arity constraint languages over an arbitrary domain `D`
(the domain-general counterparts of `CSP.booleanRelation` and `CSP.HasPolymorphism`, agreeing
definitionally at `D = Bool`), together with equality-allowing primitive-positive gadgets `PPDefEq`
and the converse direction of the finite-domain Inv–Pol Galois connection.

## Source mapping

`exists_ppDefEq_of_polymorphisms` formalizes the `Inv(Pol(Γ)) ⊆ ⟨Γ⟩_pp` direction of
[Chen2006CSP], Theorem 3.13 (finite language, arXiv v1, pp. 9–10) and Exercise 3.14 (infinite
language over a finite domain, arXiv v1, p. 10), and [Bodirsky2026], Theorem 22.5 (arXiv v3 HTML,
Section 21.2 / 22):

* **Domain and language:** `D` is finite (`[Finite D]`), while the relation alphabet `Rel` may be
  infinite. Empty and nullary relations are permitted in `(arity, sem)`, and the target arity `n`
  may be `0`.
* **Polymorphisms:** `hinv` quantifies over all positive finite arities `k > 0` (`Fin k → D`),
  matching `Pol(Γ)` in [Chen2006CSP], Definition 3.10 and [Bodirsky2026], Section 22.
* **Nonemptiness of the target relation:** `PPDefEq` models finite conjunctions of atomic
  constraints and free-variable equalities without a falsity constant `⊥` (matching [Chen2006CSP],
  Definition 3.7, arXiv v1, p. 7). Accordingly `exists_ppDefEq_of_polymorphisms` assumes
  `hne : R.Nonempty`, whereas [Bodirsky2026], Theorem 22.5 handles `R = ∅` separately via `⊥`.

## Main definitions

* `Cslib.Complexity.FinCSP.langRelation`: relation denoted by a symbol at its declared arity.
* `Cslib.Complexity.FinCSP.HasLangPolymorphism`: common polymorphism of a constraint language.
* `Cslib.Complexity.FinCSP.PPDefEq`: equality-allowing primitive-positive gadget.

## Main results

* `Cslib.Complexity.FinCSP.exists_ppDefEq_of_polymorphisms`: finite-domain Inv–Pol
  primitive-positive definability with equality for nonempty invariant relations.
-/

public section

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.PL

/-- The `arity r`-ary relation denoted by symbol `r` in a constraint language over `D`.
At `D = Bool`, this agrees definitionally with `CSP.booleanRelation`. -/
@[expose] def langRelation {D Rel : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (r : Rel) : Set (Fin (arity r) → D) :=
  {a | sem r (List.ofFn a) = true}

/-- Membership in `langRelation`. -/
@[simp]
theorem mem_langRelation_iff {D Rel : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {r : Rel} {a : Fin (arity r) → D} :
    a ∈ langRelation arity sem r ↔ sem r (List.ofFn a) = true :=
  Iff.rfl

/-- An operation `f : (J → D) → D` is a polymorphism of a constraint language `(arity, sem)` if
it preserves `langRelation arity sem r` for every `r : Rel`. At `D = Bool`, this agrees
definitionally with `CSP.HasPolymorphism`. -/
@[expose] def HasLangPolymorphism {D Rel J : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (f : (J → D) → D) : Prop :=
  ∀ r : Rel, IsPolymorphism f (langRelation arity sem r)

/-- An equality-allowing primitive-positive gadget defining a relation `R ⊆ D^n` over a
constraint language `(arity, sem)`, without a falsity constant `⊥`. -/
structure PPDefEq {D Rel : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    {n : ℕ} (R : Set (Fin n → D)) where
  /-- Pairs of free coordinates equated in the primitive-positive formula. -/
  eqPairs : List (Fin n × Fin n)
  /-- Number of existentially quantified auxiliary variables. -/
  numAux : ℕ
  /-- Finite conjunction over free and auxiliary variables. -/
  body : CSP Rel (Fin n ⊕ Fin numAux)
  /-- Every constraint has its exact declared arity. -/
  wellFormed : body.WellFormed arity
  /-- Exact primitive-positive defining equivalence. -/
  correct : ∀ a : Fin n → D, a ∈ R ↔
    (∀ p ∈ eqPairs, a p.1 = a p.2) ∧
    ∃ b : Fin numAux → D, body.eval sem (Sum.elim a b) = true

/-- **Finite-domain Inv–Pol (`Inv(Pol(Γ)) ⊆ ⟨Γ⟩_pp`):**
Over any finite domain `D` and any (possibly infinite) constraint language `(arity, sem)`, every
nonempty relation `R` preserved by all positive-arity (`0 < k`) polymorphisms of `(arity, sem)`
has a finite equality-allowing primitive-positive definition over `(arity, sem)`.

Formalizes the converse direction of [Chen2006CSP], Theorem 3.13 (arXiv v1, pp. 9–10) and
Exercise 3.14 (p. 10), and [Bodirsky2026], Theorem 22.5 (arXiv v3 HTML, Section 21.2 / 22), with
`hne : R.Nonempty` because `PPDefEq` does not include a falsity constant `⊥`. -/
theorem exists_ppDefEq_of_polymorphisms {D Rel : Type*} [Finite D]
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) {n : ℕ} (R : Set (Fin n → D))
    (hne : R.Nonempty)
    (hinv : ∀ (k : ℕ), 0 < k → ∀ f : (Fin k → D) → D,
      HasLangPolymorphism arity sem f → IsPolymorphism f R) :
    Nonempty (PPDefEq arity sem R) := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Nonempty R := hne.to_subtype
  let C := R → D
  let _ : Fintype C := Fintype.ofFinite C
  let col : Fin n → C := fun i t ↦ t.val i
  let eqPairs : List (Fin n × Fin n) :=
    (Finset.univ.filter fun p : Fin n × Fin n ↦ col p.1 = col p.2).toList
  have hmemEq : ∀ p : Fin n × Fin n, p ∈ eqPairs ↔ col p.1 = col p.2 := by
    intro p; simp [eqPairs]
  let bad : Finset (C → D) := Finset.univ.filter fun f : C → D ↦ ¬ HasLangPolymorphism arity sem f
  have hbadWit : ∀ f : bad, ∃ (r : Rel) (scope : Fin (arity r) → C),
      (∀ t : R, sem r (List.ofFn fun i ↦ scope i t) = true) ∧
      sem r (List.ofFn fun i ↦ f.val (scope i)) = false := by
    intro ⟨f, hf⟩
    have hnot : ¬ HasLangPolymorphism arity sem f := (Finset.mem_filter.mp hf).2
    unfold HasLangPolymorphism IsPolymorphism langRelation at hnot
    push Not at hnot
    obtain ⟨r, mat, hmat, hfail⟩ := hnot
    exact ⟨r, fun i t ↦ mat t i, fun t ↦ hmat t, Bool.eq_false_iff.mpr hfail⟩
  choose witRel witScope hwitGood hwitBad using hbadWit
  let bodyC : CSP Rel C :=
    bad.attach.toList.map fun fb ↦ ⟨witRel fb, List.ofFn (witScope fb)⟩
  have hwfC : bodyC.WellFormed arity := by
    intro c hc
    obtain ⟨fb, _, rfl⟩ := List.mem_map.mp hc
    simp
  have hevalC : ∀ f : C → D, bodyC.eval sem f = true ↔ HasLangPolymorphism arity sem f := by
    intro f
    constructor
    · intro h
      by_contra hnot
      have hfb : f ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hnot⟩
      have hc : (⟨witRel ⟨f, hfb⟩, List.ofFn (witScope ⟨f, hfb⟩)⟩ : Constraint Rel C) ∈ bodyC :=
        List.mem_map.mpr ⟨⟨f, hfb⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      have htrue := (List.all_eq_true.mp h) _ hc
      simp only [Constraint.eval, List.map_ofFn] at htrue
      exact Bool.false_ne_true ((hwitBad ⟨f, hfb⟩).symm.trans htrue)
    · intro hf
      rw [CSP.eval, List.all_eq_true]
      intro c hc
      obtain ⟨fb, _, rfl⟩ := List.mem_map.mp hc
      simp only [Constraint.eval, List.map_ofFn]
      exact hf (witRel fb) (fun t i ↦ witScope fb i t) (hwitGood fb)
  let eC := Fintype.equivFin C
  let port : C → Fin n ⊕ Fin (Fintype.card C) := fun c ↦
    if h : ∃ i : Fin n, col i = c then Sum.inl h.choose else Sum.inr (eC c)
  refine ⟨⟨eqPairs, Fintype.card C, bodyC.relabel port, ?_, ?_⟩⟩
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    simpa [Constraint.relabel] using hwfC d hd
  · intro a
    constructor
    · intro ha
      refine ⟨fun p hp ↦ congrFun ((hmemEq p).mp hp) ⟨a, ha⟩,
        fun j ↦ (eC.symm j) ⟨a, ha⟩, ?_⟩
      rw [CSP.eval_relabel]
      have heq : (Sum.elim a fun j ↦ (eC.symm j) ⟨a, ha⟩) ∘ port =
          fun c : C ↦ c ⟨a, ha⟩ := by
        funext c
        simp only [Function.comp_apply, port]
        split_ifs with h
        · exact congrFun h.choose_spec ⟨a, ha⟩
        · simp
      rw [heq, hevalC]
      intro r
      exact isPolymorphism_projection (⟨a, ha⟩ : R) _
    · rintro ⟨heq, b, hb⟩
      rw [CSP.eval_relabel] at hb
      let f : C → D := (Sum.elim a b) ∘ port
      have hf : HasLangPolymorphism arity sem f := (hevalC f).mp hb
      let eR := Fintype.equivFin R
      let g : (Fin (Fintype.card R) → D) → D := fun v ↦ f (v ∘ eR)
      have hg : HasLangPolymorphism arity sem g := fun r mat hmat ↦
        hf r (fun t ↦ mat (eR t)) (fun t ↦ hmat (eR t))
      have hmem := hinv (Fintype.card R) Fintype.card_pos g hg
        (fun j ↦ (eR.symm j).val) (fun j ↦ (eR.symm j).property)
      have hres : (fun i : Fin n ↦ g (fun j ↦ (eR.symm j).val i)) = a := by
        funext i
        have hcol : (fun j ↦ (eR.symm j).val i) ∘ eR = col i := funext fun t ↦ by simp [col]
        change f ((fun j ↦ (eR.symm j).val i) ∘ eR) = a i
        rw [hcol]
        have hex : ∃ k : Fin n, col k = col i := ⟨i, rfl⟩
        simp only [f, Function.comp_apply, port, hex, ↓reduceDIte, Sum.elim_inl]
        exact heq (hex.choose, i) ((hmemEq _).mpr hex.choose_spec)
      rwa [hres] at hmem

end Cslib.Complexity.FinCSP
