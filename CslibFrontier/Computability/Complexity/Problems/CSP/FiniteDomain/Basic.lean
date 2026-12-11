/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.ExactArity
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.CSP.Basic
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Computability.PolyTime.CSP.ToBoolean
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive.Replacement
import CslibFrontier.Logics.Propositional.CSP.ToBoolean
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite-Domain Nonuniform Constraint Satisfaction Problems

This module establishes native `NP` membership and the core predicate for the domain-general
exact-arity CSP problem `Cslib.Complexity.ExactCSPSAT` over finite domains `D`:

* **Native `NP` membership (`exactCSPSAT_mem_NP`):** every fixed finite constraint language over
  any finite domain `D` lies in native `NP (encCSP encRel encNat)`. When `D` is empty, no
  assignment `ℕ → D` exists so the problem is empty; when `D` is nonempty, dense relabeling and
  the shared binary-width compiler `CSP.toBoolean` reduce `ExactCSPSAT` via
  `ExactCSPSAT.polyTimeReducible_of_guard` directly to Boolean `CSPSAT.mem_NP`.
* **Core predicate (`IsCore`):** a constraint language is a core iff every unary polymorphism is
  bijective ([Bodirsky2026], Section 2.4 and Section 17.1, arXiv v3 HTML), consumed by the
  constant-expansion reduction in `FiniteDomain.Reduction`.

The finite-domain Inv–Pol Galois connection lives in `FiniteDomain.InvPol`, deterministic
polynomial-time equality contraction in `FiniteDomain.EqualityContraction`, and the algebraic
reductions in `FiniteDomain.Reduction`.

## Main definitions

* `Cslib.Complexity.FinCSP.IsCore`: bijective-endomorphism core predicate for a constraint language.

## Main results

* `Cslib.Complexity.FinCSP.exactCSPSAT_mem_NP`: native `NP` membership for any finite domain `D`
  (including empty `D`) and finite relation alphabet `Rel`.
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
    let toDecl (F : CSP Rel ℕ) : DeclaredCSP Rel :=
      ⟨F.distinctVars.length, F.denseRelabel⟩
    let compile (F : CSP Rel ℕ) : CSP (Option Rel) ℕ :=
      (toDecl F).formula.toBoolean q (toDecl F).numVars
    have htoDecl : ComputableInPolyTime toDecl (encCSP encRel encNat) (encDeclaredCSP encRel) := by
      dsimp only [toDecl]
      fun_prop
    have hcompile : ComputableInPolyTime compile
        (encCSP encRel encNat) (encCSP (encSilentOption encRel) encNat) :=
      (CSP.computableInPolyTime_toBoolean encRel q).comp htoDecl
    let reject : CSP (Option Rel) ℕ := CSP.malformedReject arityB none
    have hreject : reject ∉ CSPSAT arityB (CSP.semBoolean q semFin) :=
      fun h ↦ CSP.not_wellFormed_malformedReject arityB none h.1
    have hred : PolyTimeReducible (encCSP encRel encNat) (encCSP (encSilentOption encRel) encNat)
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
      rw [show compile F = F.denseRelabel.toBoolean q F.distinctVars.length from rfl,
        CSP.satisfiable_toBoolean q F.distinctVars.length semFin F.denseRelabel hvars,
        ← CSP.modelCount_pos_iff (sem := semFin), CSP.modelCount_denseRelabel,
        CSP.modelCount_pos_iff (sem := semFin)]
      constructor
      · rintro ⟨σ, hσ⟩
        refine ⟨eD ∘ σ, ?_⟩
        simpa [CSP.eval, Constraint.eval, semFin, List.map_map, Function.comp_def] using hσ
      · rintro ⟨σ, hσ⟩
        refine ⟨eD.symm ∘ σ, ?_⟩
        simpa [CSP.eval, Constraint.eval, semFin, List.map_map, Function.comp_def] using hσ
    exact hred.mem_NP (CSPSAT.mem_NP (encSilentOption encRel) arityB (CSP.semBoolean q semFin))
  · have hemp : ExactCSPSAT D arity sem = ∅ := by
      ext F
      simp only [ExactCSPSAT.mem_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, σ, _⟩
      exact hD ⟨σ 0⟩
    rw [hemp]
    exact empty_mem_NP

/-! ### Core predicate -/

/-- A constraint language `(arity, sem)` over `D` is a core if every unary polymorphism of it is
bijective ([Bodirsky2026], Section 2.4 and Section 17.1, arXiv v3 HTML). On a finite domain, every
bijective endomorphism is an automorphism (its inverse is a positive iterate). -/
@[expose] def IsCore {D Rel : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool) : Prop :=
  ∀ e : D → D, CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ e (x 0)) →
    Function.Bijective e

end Cslib.Complexity.FinCSP
