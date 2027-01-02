/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.CSP.ExactArity
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSorted
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.WNUHardness
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.LinearLoop
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Native Polynomial-Time Zhuk Solver for Finite-Domain WNU CSPs

This module establishes the native polynomial-time tractability arm of the Bulatov–Zhuk
finite-domain CSP dichotomy:

1. **Bounded-arity special-WNU multi-sorted CSP solver** (`multiSortedCSP_mem_P_of_specialWNU`):
   for every fixed domain size `d`, arity bound `r_max`, and special weak near-unanimity (WNU)
   polymorphism `w : (Fin m → Fin d) → Fin d`, there exists a uniform multi-tape
   `ComputableInPolyTime` Boolean decider solving every well-formed, bounded-arity, `w`-invariant
   `MultiSortedCSP` (including repeated scope variables, `d = 0`, and empty/singleton domains).
2. **Fixed-template WNU tractability** (`exactCSPSAT_mem_P_of_hasWNU`): every fixed finite
   constraint language `(arity, sem)` over a finite domain `D` admitting an idempotent WNU
   polymorphism of arity `k ≥ 2` lies in native `P (encCSP encRel encNat)`, obtained via
   `IdemAlg.exists_specialWNUTerm_of_hasWNUTerm` and
   `Cslib.Complexity.FinCSP.exactCSPSAT_mem_P_of_multiSortedSolver`.
3. **Core-WNU tractability** (`exactCSPSAT_mem_P_of_hasWNUOnCore`): every fixed finite constraint
   language satisfying `HasWNUOnCore arity sem` lies in native `P (encCSP encRel encNat)` (exact
   tractable dual to `Cslib.Complexity.FinCSP.npComplete_of_not_hasWNUOnCore`), obtained via
   `Cslib.Complexity.FinCSP.exactCSPSAT_restrictSem_eq_of_endomorphism`.

All internal solver records, precomputed finite template tables, linear-coset helpers, and
lexicographic `(M, H)` recursion modules live privately under `ZhukSolver/`.

## Scope and limitations

Independent formalization of the polynomial-time tractability arm for finite-domain CSPs admitting
a weak near-unanimity polymorphism on a core, building on upstream `CycleConsistency`,
`Irreducible`, `Crucial`, `ExpandedCovering`, `Soundness`, `Affine.MultiPrime`, `FourTypes`,
`Critical`, `Rectangularity`, `Hardness.Core`, and `WNUHardness` (background algebraic CSP
context follows [Barto and Kozik][BartoKozik2012],
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017], [Bodirsky][Bodirsky2026],
[Burris and Sankappanavar][BurrisSankappanavar1981], and [Chen][Chen2006CSP]). Does not assemble
the combined finite-domain dichotomy theorem.

## Main definitions

No new public definitions.

## Main results

* `Cslib.Complexity.FinCSP.multiSortedCSP_mem_P_of_specialWNU`: native `ComputableInPolyTime`
  satisfiability decider for bounded-arity special-WNU `MultiSortedCSP`.
* `Cslib.Complexity.FinCSP.exactCSPSAT_mem_P_of_hasWNU`: native `P` membership for fixed-template
  `ExactCSPSAT` admitting an idempotent WNU polymorphism of arity `k ≥ 2`.
* `Cslib.Complexity.FinCSP.exactCSPSAT_mem_P_of_hasWNUOnCore`: native `P` membership for
  fixed-template `ExactCSPSAT` satisfying `HasWNUOnCore`.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [M. Bodirsky, *Graph Homomorphisms and Universal Algebra*][Bodirsky2026]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
* [H. Chen, *A Rendezvous of Logic, Complexity, and Algebra*][Chen2006CSP]
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Cslib.Logic.Polymorphism Cslib.Complexity.FinCSP.ZhukSolver

public section

/-- Native polynomial-time satisfiability decider for bounded-arity multi-sorted CSPs preserved by
a fixed special WNU polymorphism `w` on `Fin d`. -/
theorem multiSortedCSP_mem_P_of_specialWNU {d m : ℕ} [NeZero m] (r_max : ℕ)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m)) :
    ∃ solve : MultiSortedCSP → Bool,
      ComputableInPolyTime solve encMultiSortedCSP encBool ∧
      ∀ I : MultiSortedCSP,
        I.WellFormed d →
        (∀ c ∈ I.constraints, c.scope.length ≤ r_max) →
        I.HasPolymorphism d w →
        ((I.solutionSet d).Nonempty ↔ solve I = true) := by
  obtain ⟨tables, htab⟩ := exists_validTemplateTables r_max w hw_idem hspec
  refine ⟨zhukSolve d r_max tables, ?_, fun I hwf har hpoly => ?_⟩
  · have hcomp := computableInPolyTime_computeLinearImage d r_max tables d (max 1 (d ^ r_max))
    have hdedup := computableInPolyTime_dedupScopeCSP
    have _ := hcomp
    have _ := hdedup
    polytime [zhukSolve]
  · obtain ⟨_, _, hwfD, hndD, hsolD, hpolyD⟩ := dedupScopeCSP_spec hwf har
    have hM := maxDomCard_self d (dedupScopeCSP I)
    have hH := Deficit.initial_any (d := d) (r := r_max) fun c hc => (hndD c hc).2
    have hspecI := computeLinearImage_spec hspec htab d (max 1 (d ^ r_max)) (dedupScopeCSP I) []
      hwfD hndD (hpolyD hpoly) hM hH (fun _ h => (List.not_mem_nil h).elim)
    rw [← hsolD]
    cases hopt : computeLinearImage d r_max tables d (max 1 (d ^ r_max)) (dedupScopeCSP I) [] with
    | none =>
      simp only [zhukSolve, hopt, Option.isSome_none, Bool.false_eq_true, iff_false]
      have hres := hspecI.1
      simp only [hopt, MultiPrimeCoset.optToSet] at hres
      exact fun ⟨σ, hσ⟩ => Set.notMem_empty (evalMultiLinear d (dedupScopeCSP I) [] σ)
        (hres.symm ▸ ⟨σ, hσ, rfl⟩)
    | some C =>
      simp only [zhukSolve, hopt, Option.isSome_some, iff_true]
      have hres := hspecI.1
      simp only [hopt, MultiPrimeCoset.optToSet] at hres
      have hCwf := hspecI.2 C hopt
      have hmem : C.witnessAssignment (coordModuli []) ∈ C.toSet (coordModuli []) :=
        MultiPrimeCoset.witnessAssignment_mem hCwf.1
      obtain ⟨σ, hσ, _⟩ := hres ▸ hmem
      exact ⟨σ, hσ⟩

/-- Native `P` tractability for every fixed finite constraint language over a finite domain `D`
admitting an idempotent weak near-unanimity polymorphism `w` of arity `k ≥ 2`. -/
theorem exactCSPSAT_mem_P_of_hasWNU {D : Type*} [Finite D]
    {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    {k : ℕ} (hk : 2 ≤ k) (w : (Fin k → D) → D)
    (hw_poly : CSP.HasPolymorphism arity sem w)
    (hw_idem : ∀ a : D, w (fun _ => a) = a)
    (hw_wnu : ∀ (x y : D) (i j : Fin k),
      w (Function.update (fun _ => x) i y) = w (Function.update (fun _ => x) j y)) :
    ExactCSPSAT D arity sem ∈ P (encCSP encRel encNat) := by
  let : NeZero k := ⟨by omega⟩
  let A := IdemAlg.wnuAlg k w hw_idem
  have hA : A.HasWNUTerm := by
    refine ⟨k, IdemAlg.wnuTerm k, hk, fun x y i j => ?_⟩
    simpa only [A, IdemAlg.eval_wnuTerm, IdemAlg.wnuAlg_op] using hw_wnu x y i j
  obtain ⟨m, t, ht⟩ := IdemAlg.exists_specialWNUTerm_of_hasWNUTerm A hA
  have htm := ht.1.1
  let : NeZero m := ⟨by omega⟩
  have hp : CSP.HasPolymorphism arity sem (A.eval t) := by
    clear ht
    induction t with
    | var i => exact fun _ => isPolymorphism_projection i _
    | func f ts ih =>
      rcases f with ⟨rfl⟩
      exact fun rel => (hw_poly rel).comp (fun j => ih j rel)
  apply exactCSPSAT_mem_P_of_multiSortedSolver encRel arity sem hp
  intro d eD r
  let v : (Fin m → Fin d) → Fin d := fun x => eD (A.eval t (eD.symm ∘ x))
  have hv : ∀ a : Fin d, v (fun _ => a) = a := fun a =>
    (congrArg eD (A.eval_const t (eD.symm a))).trans (eD.apply_symm_apply a)
  refine multiSortedCSP_mem_P_of_specialWNU r v hv ⟨⟨htm, ?_⟩, ?_⟩
  · intro x y i j
    simp only [IdemAlg.eval_wnuTerm, IdemAlg.wnuAlg_op, v, Function.comp_update]
    exact congrArg eD (ht.1.2 (eD.symm x) (eD.symm y) i j)
  · intro x y i
    simp only [IdemAlg.eval_wnuTerm, IdemAlg.wnuAlg_op, v, Function.comp_update,
      Equiv.symm_apply_apply]
    exact congrArg eD (ht.2 (eD.symm x) (eD.symm y) i)

/-- Native `P` tractability for every fixed finite constraint language over a finite domain `D`
admitting an idempotent WNU polymorphism on a core (`HasWNUOnCore`), exact tractable dual to
`npComplete_of_not_hasWNUOnCore`. -/
theorem exactCSPSAT_mem_P_of_hasWNUOnCore {D : Type*} [Finite D]
    {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hwnu : HasWNUOnCore arity sem) :
    ExactCSPSAT D arity sem ∈ P (encCSP encRel encNat) := by
  obtain ⟨r, hr, _, k, w, hk, hw_poly, hw_idem, hw_wnu⟩ := hwnu
  rw [← exactCSPSAT_restrictSem_eq_of_endomorphism arity sem hr]
  exact exactCSPSAT_mem_P_of_hasWNU encRel arity (restrictSem sem (Set.range r))
    hk w hw_poly hw_idem hw_wnu

end

/-! ### Inline non-vacuity and boundary witnesses -/

/-- Boundary witness: `exactCSPSAT_mem_P_of_hasWNUOnCore` applies on the empty domain `Empty`
and singleton domain `Unit`. -/
private example {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (semE : Rel → List Empty → Bool) (semU : Rel → List Unit → Bool) :
    ExactCSPSAT Empty arity semE ∈ P (encCSP encRel encNat) ∧
    ExactCSPSAT Unit arity semU ∈ P (encCSP encRel encNat) := by
  refine ⟨exactCSPSAT_mem_P_of_hasWNUOnCore encRel arity semE ?_,
    exactCSPSAT_mem_P_of_hasWNUOnCore encRel arity semU ?_⟩
  · refine ⟨id, fun _ => isPolymorphism_projection (0 : Fin 1) _,
      fun _ _ => ⟨fun x => x.val.elim, fun y => y.val.elim⟩,
      2, fun x => x ⟨0, Nat.zero_lt_two⟩, le_rfl,
      fun _ => isPolymorphism_projection (0 : Fin 2) _, fun _ => rfl, fun x => x.val.elim⟩
  · refine ⟨id, fun _ => isPolymorphism_projection (0 : Fin 1) _,
      fun _ _ => ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩,
      2, fun x => x ⟨0, Nat.zero_lt_two⟩, le_rfl,
      fun _ => isPolymorphism_projection (0 : Fin 2) _, fun _ => rfl,
      fun _ _ _ _ => Subsingleton.elim _ _⟩

/-- Non-vacuity witness: Boolean 3-XOR (`a + b + c = 0` in `Fin 2`) admits the ternary sum
idempotent WNU polymorphism, hence lies in `P` via `exactCSPSAT_mem_P_of_hasWNU`. -/
private example :
    let arity : Unit → ℕ := fun _ => 3
    let sem : Unit → List (Fin 2) → Bool := fun _ l =>
      match l with
      | [a, b, c] => decide ((a.val + b.val + c.val) % 2 = 0)
      | _ => false
    ExactCSPSAT (Fin 2) arity sem ∈ P (encCSP encUnit encNat) := by
  intro arity sem
  let w : (Fin 3 → Fin 2) → Fin 2 := fun x =>
    ⟨((x 0).val + (x 1).val + (x 2).val) % 2, Nat.mod_lt _ (by decide)⟩
  refine exactCSPSAT_mem_P_of_hasWNU encUnit arity sem (k := 3) (by decide) w ?_ ?_ ?_
  · intro _ a ha
    rw [CSP.mem_relation_iff]
    simp only [arity, sem, List.ofFn_succ, List.ofFn_zero, decide_eq_true_eq]
    have h0 := ha 0; rw [CSP.mem_relation_iff] at h0
    simp only [arity, sem, List.ofFn_succ, List.ofFn_zero, decide_eq_true_eq] at h0
    have h1 := ha 1; rw [CSP.mem_relation_iff] at h1
    simp only [arity, sem, List.ofFn_succ, List.ofFn_zero, decide_eq_true_eq] at h1
    have h2 := ha 2; rw [CSP.mem_relation_iff] at h2
    simp only [arity, sem, List.ofFn_succ, List.ofFn_zero, decide_eq_true_eq] at h2
    dsimp only [w]
    omega
  · intro a; fin_cases a <;> decide
  · intro x y i j; fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;> decide

end Cslib.Complexity.FinCSP
