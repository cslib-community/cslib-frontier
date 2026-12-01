/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.ExactArity
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.InvPol
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.CSP.Basic
import CslibFrontier.Computability.Complexity.Problems.CSP.Schaefer
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive.Replacement
import CslibFrontier.Logics.Propositional.CSP.ToBoolean
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite-Domain Nonuniform Constraint Satisfaction Problems

This module establishes the first complexity-theoretic and structural clients of the
domain-general exact-arity CSP problem `Cslib.Complexity.ExactCSPSAT` over finite domains `D`:

* **Native `NP` membership (`exactCSPSAT_mem_NP`):** every fixed finite constraint language over
  any finite domain `D` lies in native `NP (encCSP encRel encNat)`. When `D` is empty, no
  assignment `ℕ → D` exists so the problem is empty; when `D` is nonempty, dense relabeling and
  the binary-width compiler `CSP.toBoolean` reduce `ExactCSPSAT` via the shared exact-arity guard
  `ExactCSPSAT.polyTimeReducible_of_guard` directly to Boolean `CSPSAT.mem_NP`.
* **Core retraction (`IsCore`, `exists_core_retract`):** every constraint language over a nonempty
  finite domain retracts to an induced core language with identical satisfiability on all
  well-formed instances ([Bodirsky2026], Section 2.4 Proposition 2.7 and Section 17.1, arXiv v3
  HTML; uniqueness up to isomorphism is not formalized here).
* **Two-element dichotomy (`exactCSPSAT_mem_P_or_npComplete_of_card_two`):** transports the
  existing Boolean Schaefer dichotomy `CSPSAT.mem_P_or_npComplete` along an equivalence `Bool ≃ D`
  for any finite domain `D` of cardinality `2`.

The finite-domain Inv–Pol Galois connection lives in `FiniteDomain.InvPol`, deterministic
polynomial-time equality contraction in `FiniteDomain.EqualityContraction`, and the algebraic
reductions in `FiniteDomain.Reduction`.

## Main definitions

* `Cslib.Complexity.FinCSP.IsCore`: bijective-endomorphism core predicate for a constraint language.

## Main results

* `Cslib.Complexity.FinCSP.exactCSPSAT_mem_NP`: native `NP` membership for any finite domain `D`
  (including empty `D`) and finite relation alphabet `Rel`.
* `Cslib.Complexity.FinCSP.exists_core_retract`: existence of a nonempty equisatisfiable core
  retract.
* `Cslib.Complexity.FinCSP.exactCSPSAT_mem_P_or_npComplete_of_card_two`: two-element finite-domain
  `P ∨ NPComplete` dichotomy obtained by transporting `CSPSAT.mem_P_or_npComplete` along
  `Bool ≃ D`.
-/

public section

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Native `NP` membership via compilation to Boolean `CSPSAT` -/

/-- Every fixed finite constraint language over a finite domain `D` (including empty `D`, where
the problem is `∅`) has its exact-arity CSP decision problem in native `NP (encCSP encRel encNat)`.
For nonempty `D`, this compiles densely relabeled instances via `CSP.toBoolean` and reduces to
Boolean `CSPSAT.mem_NP` through `ExactCSPSAT.polyTimeReducible_of_guard`. -/
theorem exactCSPSAT_mem_NP {D : Type*} [Finite D]
    {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    ExactCSPSAT D arity sem ∈ NP (encCSP encRel encNat) := by
  classical
  by_cases hD : Nonempty D
  · let _ : Fintype D := Fintype.ofFinite D
    let q : ℕ := Fintype.card D
    have hq : 0 < q := Fintype.card_pos
    let _ : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
    let eD : D ≃ Fin q := Fintype.equivFin D
    let semFin : Rel → List (Fin q) → Bool := fun r l ↦ sem r (l.map eD.symm)
    let b : ℕ := CSP.bitWidth q
    let arityB : Option Rel → ℕ
      | none => b
      | some r => arity r * b
    let compile (F : CSP Rel ℕ) : CSP (Option Rel) ℕ :=
      F.denseRelabel.toBoolean q F.distinctVars.length
    have hdense : ComputableInPolyTime (CSP.denseRelabel (Rel := Rel) (V := ℕ))
        (encCSP encRel encNat) (encCSP encRel encNat) := by
      have hunary : ComputableInPolyTime (CSP.denseRelabel (Rel := Rel) (V := ℕ))
          (encCSP encRel encNat) (encCSP encRel encUnary) := by
        unfold CSP.denseRelabel CSP.relabel Constraint.relabel
        fun_prop
      exact (CSP.computableInPolyTime_unary_to_binary encRel).comp hunary
    have hbitScope : ComputableInPolyTime (CSP.bitScope b) encNat (encList encNat) := by
      unfold CSP.bitScope
      exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.const (List.range b))
        (ComputableInPolyTime.binary_add.comp
          ((ComputableInPolyTime.binary_mul' (ComputableInPolyTime.fst encNat encNat)
              (ComputableInPolyTime.const b)).prod
            (ComputableInPolyTime.snd encNat encNat)))
    have hcompile : ComputableInPolyTime compile
        (encCSP encRel encNat) (encCSP (encOption encRel) encNat) := by
      let encOut := encConstraint (encOption encRel) encNat
      have hbitScopeU : ComputableInPolyTime (CSP.bitScope b) encUnary (encList encNat) :=
        hbitScope.comp ComputableInPolyTime.unary_to_binary
      have hnone : ComputableInPolyTime
          (fun F : CSP Rel ℕ ↦
            (List.range F.distinctVars.length).map fun v ↦
              (⟨none, CSP.bitScope b v⟩ : Constraint (Option Rel) ℕ))
          (encCSP encRel encNat) (encList encOut) := by fun_prop
      have hsome : ComputableInPolyTime
          (fun F : CSP Rel ℕ ↦ F.denseRelabel.map fun c ↦
            (⟨some c.rel, c.scope.flatMap (CSP.bitScope b)⟩ : Constraint (Option Rel) ℕ))
          (encCSP encRel encNat) (encList encOut) := by fun_prop
      exact ComputableInPolyTime.listAppend' hnone hsome
    let reject : CSP (Option Rel) ℕ := CSP.malformedReject arityB none
    have hreject : reject ∉ CSPSAT arityB (CSP.semBoolean q semFin) :=
      fun h ↦ CSP.not_wellFormed_malformedReject arityB none h.1
    have hred : PolyTimeReducible (encCSP encRel encNat) (encCSP (encOption encRel) encNat)
        (ExactCSPSAT D arity sem) (CSPSAT arityB (CSP.semBoolean q semFin)) := by
      refine ExactCSPSAT.polyTimeReducible_of_guard encRel arity sem reject hcompile
        (fun F hwf ↦ ?_) hreject
      have hwfComp : (compile F).WellFormed arityB := by
        intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
          simp [arityB, CSP.bitScope, b]
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h2
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
          have hlen : e.scope.length = arity e.rel := hwf e he
          simp [arityB, Constraint.relabel, List.length_flatMap, CSP.bitScope, b,
            Function.comp_def, hlen]
      rw [CSPSAT.mem_iff, and_iff_right hwfComp]
      have hvars : ∀ v ∈ F.denseRelabel.vars, v < F.distinctVars.length := by
        intro v hv
        rw [CSP.length_distinctVars]
        exact Finset.mem_range.mp (CSP.vars_denseRelabel_toFinset F ▸ List.mem_toFinset.mpr hv)
      rw [CSP.satisfiable_toBoolean q F.distinctVars.length semFin F.denseRelabel hvars,
        ← CSP.modelCount_pos_iff (sem := semFin), CSP.modelCount_denseRelabel,
        CSP.modelCount_pos_iff (sem := semFin)]
      constructor
      · rintro ⟨σ, hσ⟩
        refine ⟨eD ∘ σ, ?_⟩
        simpa [CSP.eval, Constraint.eval, semFin, List.map_map, Function.comp_def] using hσ
      · rintro ⟨σ, hσ⟩
        refine ⟨eD.symm ∘ σ, ?_⟩
        simpa [CSP.eval, Constraint.eval, semFin, List.map_map, Function.comp_def] using hσ
    exact hred.mem_NP (CSPSAT.mem_NP (encOption encRel) arityB (CSP.semBoolean q semFin))
  · have hemp : ExactCSPSAT D arity sem = ∅ := by
      ext F
      simp only [ExactCSPSAT.mem_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, σ, _⟩
      exact hD ⟨σ 0⟩
    rw [hemp]
    exact empty_mem_NP

/-! ### Core retraction and two-element domain dichotomy -/

/-- A constraint language `(arity, sem)` over `D` is a core if every unary polymorphism of it is
bijective ([Bodirsky2026], Section 2.4 and Section 17.1, arXiv v3 HTML). On a finite domain, every
bijective endomorphism is an automorphism (its inverse is a positive iterate). -/
@[expose] def IsCore {D Rel : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool) : Prop :=
  ∀ e : D → D, HasLangPolymorphism arity sem (fun x : Fin 1 → D ↦ e (x 0)) →
    Function.Bijective e

/-- Every constraint language over a nonempty finite domain `D` retracts to an induced core
constraint language on a nonempty subset `S ⊆ D` with identical satisfiability on all well-formed
instances. Formalizes the existence and equisatisfiability part of [Bodirsky2026], Proposition 2.7
and Section 17.1 (arXiv v3 HTML; uniqueness of the core up to isomorphism is not asserted here). -/
theorem exists_core_retract {D Rel : Type*} [Finite D] [Nonempty D]
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    ∃ (S : Set D) (_ : Nonempty S),
      IsCore arity (fun r (l : List S) ↦ sem r (l.map Subtype.val)) ∧
      ∀ F : CSP Rel ℕ, F.WellFormed arity →
        (F.Satisfiable sem ↔ F.Satisfiable (fun r (l : List S) ↦ sem r (l.map Subtype.val))) := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let Endos : Set (D → D) := {e | HasLangPolymorphism arity sem (fun x : Fin 1 → D ↦ e (x 0))}
  have hidMem : id ∈ Endos := fun _ ↦ isPolymorphism_projection (0 : Fin 1) _
  let sizes : Set ℕ := (fun e : D → D ↦ (Set.range e).toFinset.card) '' Endos
  have hsizesNE : sizes.Nonempty := ⟨_, id, hidMem, rfl⟩
  obtain ⟨e, heEnd, heCard⟩ := Nat.find_spec (show ∃ k, k ∈ sizes from hsizesNE)
  have hmin : ∀ g ∈ Endos, (Set.range e).toFinset.card ≤ (Set.range g).toFinset.card := by
    intro g hg
    dsimp only at heCard
    rw [heCard]
    exact Nat.find_min' (show ∃ k, k ∈ sizes from hsizesNE) ⟨g, hg, rfl⟩
  let S : Set D := Set.range e
  let d₀ : D := Classical.arbitrary D
  have hSne : Nonempty S := ⟨⟨e d₀, d₀, rfl⟩⟩
  refine ⟨S, hSne, ?_, ?_⟩
  · intro g hg
    let h : D → D := fun x ↦ (g ⟨e x, x, rfl⟩).val
    have hhEnd : h ∈ Endos := by
      intro r a ha
      have haS : ∀ j : Fin 1, (fun i : Fin (arity r) ↦ (⟨e (a j i), a j i, rfl⟩ : S)) ∈
          langRelation arity (fun r (l : List S) ↦ sem r (l.map Subtype.val)) r := by
        intro j
        rw [mem_langRelation_iff, List.map_ofFn]
        exact mem_langRelation_iff.mp (heEnd r (fun _ ↦ a j) (fun _ ↦ ha j))
      have hres := mem_langRelation_iff.mp (hg r (fun j i ↦ ⟨e (a j i), a j i, rfl⟩) haS)
      rw [mem_langRelation_iff]
      rw [List.map_ofFn] at hres
      exact hres
    have hsub : (Set.range h).toFinset ⊆ (Set.range e).toFinset := by
      intro y hy
      obtain ⟨x, rfl⟩ := Set.mem_toFinset.mp hy
      exact Set.mem_toFinset.mpr (g ⟨e x, x, rfl⟩).property
    have hcardEq : (Set.range h).toFinset.card = (Set.range e).toFinset.card :=
      le_antisymm (Finset.card_le_card hsub) (hmin h hhEnd)
    have hsetEq : (Set.range h).toFinset = (Set.range e).toFinset :=
      Finset.eq_of_subset_of_card_le hsub hcardEq.ge
    have hsurj : Function.Surjective g := by
      intro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := Set.mem_toFinset.mp (hsetEq ▸ Set.mem_toFinset.mpr hy)
      exact ⟨⟨e x, x, rfl⟩, Subtype.ext hx⟩
    exact ⟨(Finite.injective_iff_surjective (f := g)).mpr hsurj, hsurj⟩
  · intro F hwf
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨fun v ↦ ⟨e (σ v), σ v, rfl⟩, ?_⟩
      rw [CSP.eval, List.all_eq_true]
      intro c hc
      have hlen := hwf c hc
      have hev := (List.all_eq_true.mp hσ) c hc
      have ha : (fun i : Fin (arity c.rel) ↦ σ (c.scope.getD i.val 0)) ∈
          langRelation arity sem c.rel := by
        rw [mem_langRelation_iff, List.ofFn_getD_eq_map_of_length σ 0 hlen]
        exact hev
      have hres := mem_langRelation_iff.mp
        (heEnd c.rel (fun _ i ↦ σ (c.scope.getD i.val 0)) (fun _ ↦ ha))
      change sem c.rel ((c.scope.map fun v ↦ (⟨e (σ v), σ v, rfl⟩ : S)).map Subtype.val) = true
      rw [List.map_map]
      change sem c.rel (c.scope.map fun v ↦ e (σ v)) = true
      rw [← List.ofFn_getD_eq_map_of_length (fun v ↦ e (σ v)) 0 hlen]
      exact hres
    · rintro ⟨σ, hσ⟩
      refine ⟨fun v ↦ (σ v).val, ?_⟩
      rw [CSP.eval, List.all_eq_true]
      intro c hc
      have hev := (List.all_eq_true.mp hσ) c hc
      simpa [Constraint.eval, List.map_map, Function.comp_def] using hev

/-- **Two-element finite-domain CSP dichotomy (transport of Boolean Schaefer):**
Every fixed finite constraint language over a two-element domain `D` (`Fintype.card D = 2`) has
`ExactCSPSAT D arity sem` either in native `P` or native `NPComplete` under `encCSP encRel encNat`.
Obtained by transporting the existing Boolean Schaefer dichotomy `CSPSAT.mem_P_or_npComplete`
([Chen2006CSP], Theorem 3.20, arXiv v1, p. 12) along an equivalence `Bool ≃ D`. -/
theorem exactCSPSAT_mem_P_or_npComplete_of_card_two {D : Type*} [Fintype D]
    (hcard : Fintype.card D = 2)
    {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    ExactCSPSAT D arity sem ∈ P (encCSP encRel encNat) ∨
      NPComplete (encCSP encRel encNat) (ExactCSPSAT D arity sem) := by
  let e : Bool ≃ D := Fintype.equivOfCardEq (by simp [hcard])
  let semB : Rel → List Bool → Bool := fun r l ↦ sem r (l.map e)
  have hEq : ExactCSPSAT D arity sem = CSPSAT arity semB := by
    ext F
    simp only [ExactCSPSAT.mem_iff]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨σ, hσ⟩
      refine ⟨e.symm ∘ σ, ?_⟩
      simpa [CSP.eval, Constraint.eval, semB, List.map_map, Function.comp_def] using hσ
    · rintro ⟨σ, hσ⟩
      refine ⟨e ∘ σ, ?_⟩
      simpa [CSP.eval, Constraint.eval, semB, List.map_map, Function.comp_def] using hσ
  rw [hEq]
  exact CSPSAT.mem_P_or_npComplete encRel arity semB

end Cslib.Complexity.FinCSP
