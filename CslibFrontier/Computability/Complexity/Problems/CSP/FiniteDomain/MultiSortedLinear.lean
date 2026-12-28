/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSorted
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Affine.MultiPrime
public import CslibFrontier.Logics.Polymorphism.PCLinear
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear.Defs

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear.AffineCompile
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear.Decouple
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear.PolyTime

/-!
# Multi-sorted prime-linear CSP compilation, solver, and PC/linear decoupling

This module provides the headline compilation, solving, decoupling, and polynomial-time
computability theorems for prime-linear WNU quotients of multi-sorted finite-domain CSPs
(`MultiSortedCSP`):

1. **Exact prime-linear compilation** (`compileMultiSortedLinear_spec`): for any well-formed
   `MultiSortedCSP` and prime-linear WNU quotient `q`, `compileMultiSortedLinear I q` produces a
   well-formed `MultiPrimeInstance` whose `solutionSet` equals `q.quotientSolutionSet d I`
   (handling repeated scope variables, nullary constraints, empty domains/tuples, and
   `q.linearVars = []`).
2. **Exact prime-linear solver** (`solveMultiSortedLinear_spec`): composing with
   `MultiPrimeCoset.solveLinear` yields exact `Option MultiPrimeCoset` characterization,
   well-formedness and witness extraction for returned cosets, and satisfiability equivalence.
3. **PC / prime-linear decoupling under cycle-consistency** (`pc_linear_decouple_spec`): in a
   well-formed, cycle-consistent instance with an idempotent WNU polymorphism `w` whose variables
   partition into subsingleton, `IsGoodPC`, and bijective prime-linear domains, every quotient
   solution `y ∈ q.quotientSolutionSet d I` lifts to a full CSP solution while independently
   allowing any single `IsGoodPC` variable `x₀` to be pinned to any value `a₀ ∈ I.domSet d x₀.val`;
   consequently `I` is satisfiable iff `solveMultiSortedLinear I q` returns `some _`.
4. **Uniform multi-tape polynomial time** (`computableInPolyTime_solveMultiSortedLinear`):
   `solveMultiSortedLinear` is `ComputableInPolyTime` under
   `encProd encMultiSortedCSP encLinearQuotientMap → encOption encMultiPrimeCoset`.

The implementation is factored across four focused submodules under `MultiSortedLinear/`:
`Defs` (structures, encodings, compiler), `AffineCompile` (finite-group affine-Maltsev closure,
prime-block splitting, and `kernelBasisWord` exactness), `Decouple` (cycle-consistent
bijection-path transport and constraintwise `subdirect_pc_primeLinear_decomp`), and `PolyTime`
(uniform multi-tape polynomial-time compilation certificates).

This is an independent formulation citing [Barto and Kozik][BartoKozik2012] and
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017] for background algebraic foundations.

## Main definitions

All public definitions (`LinearQuotientMap`, `encLinearQuotientMap`,
`LinearQuotientMap.linearVars`, `linearModuli`, `eval`, `WellFormed`, `projectAssignment`,
`quotientSolutionSet`, `IsWNUQuotient`, `compileConstraintPrimeBlock`,
`compileConstraintEquations`, `compileMultiSortedLinear`, `solveMultiSortedLinear`,
`MultiSortedCSP.domWNUAlg`) are re-exported from
`CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear.Defs`.

## Main results

* `Cslib.Complexity.FinCSP.compileMultiSortedLinear_spec`: well-formedness and exact
  quotient-solution-set equality of `compileMultiSortedLinear I q`.
* `Cslib.Complexity.FinCSP.solveMultiSortedLinear_spec`: exact solution-set coset, witness
  extraction, and nonemptiness equivalence for `solveMultiSortedLinear I q`.
* `Cslib.Complexity.FinCSP.pc_linear_decouple_spec`: independent lifting and `IsGoodPC` pinning
  of quotient solutions under cycle-consistency, yielding exact satisfiability equivalence with
  `solveMultiSortedLinear I q`.
* `Cslib.Complexity.FinCSP.computableInPolyTime_solveMultiSortedLinear`: uniform multi-tape
  polynomial-time certificate for `solveMultiSortedLinear`.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012] (background algebraic foundations).
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017] (background survey on algebraic CSPs).
-/

public section

namespace Cslib.Complexity.FinCSP

/-- Exact compilation specification: `compileMultiSortedLinear I q` is well-formed and has
`solutionSet` equal to `q.quotientSolutionSet d I`. -/
theorem compileMultiSortedLinear_spec {d m : ℕ} {I : MultiSortedCSP}
    {q : LinearQuotientMap} {w : (Fin m → Fin d) → Fin d}
    (hwf : I.WellFormed d) (hq : q.IsWNUQuotient d I w) :
    (compileMultiSortedLinear I q).WellFormed ∧
    (compileMultiSortedLinear I q).solutionSet = q.quotientSolutionSet d I := by
  have hbeq : (I.domains.length != I.numVars) = false := bne_eq_false_iff_eq.mpr hwf.1
  have hcos : (compileMultiSortedLinear I q).cosets = [] := rfl
  cases hne : I.isLocallyNonempty
  · have heqs : (compileMultiSortedLinear I q).equations = [⟨2, [], 1⟩] := by
      simp only [compileMultiSortedLinear, hbeq, hne, Bool.not_false, Bool.false_or, ↓reduceIte]
    refine ⟨⟨linearModuli_prime hq.1, fun e he => List.mem_singleton.1 (heqs ▸ he) ▸
      ⟨Nat.prime_two, fun _ ht => (List.not_mem_nil ht).elim⟩,
      fun _ h => (List.not_mem_nil h).elim⟩, Set.ext fun y => ?_⟩
    simp only [MultiPrimeInstance.solutionSet, Set.mem_ofPred_eq, heqs, hcos,
      List.mem_singleton, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      PrimeEquation.Holds, List.map_nil, List.sum_nil]
    refine ⟨fun h => False.elim ((by decide : (0 : ZMod 2) ≠ 1) h), fun hy =>
      (Bool.false_ne_true (hne.symm.trans ((I.isLocallyNonempty_iff hwf).2
        ⟨fun x => (hy.1 x).imp fun _ h => h.1, fun c hc => (hy.2 c hc).imp fun _ h => h.1⟩))).elim⟩
  · have hdom_ne := ((I.isLocallyNonempty_iff hwf).1 hne).1
    let domCon (x : ℕ) : MultiConstraint := ⟨[x], (I.domains.getD x []).map ([·])⟩
    have heqs : (compileMultiSortedLinear I q).equations =
        (q.linearVars.map domCon).flatMap (compileConstraintEquations q) ++
          I.constraints.flatMap (compileConstraintEquations q) := by
      simp only [compileMultiSortedLinear, hbeq, hne, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, domCon]
    have hxlt_of_mem : ∀ x ∈ q.linearVars, x < I.numVars := fun x hx =>
      hq.1.1 ▸ ((q.linearVars_spec.2.1 x).1 hx).1
    have hdom_spec (x : ℕ) (hx : x ∈ q.linearVars) :
        (∀ e ∈ compileConstraintEquations q (domCon x), e.WellFormed (q.linearModuli.getD · 0)) ∧
        ∀ y : MultiPrimeAssignment q.linearModuli,
          (∀ e ∈ compileConstraintEquations q (domCon x), e.Holds (MultiPrimeAssignment.extend y)) ↔
            ∃ a ∈ I.domSet d x, ∀ k : Fin q.linearModuli.length,
              q.linearVars.getD k.val 0 = x →
                ((q.eval x a.val).val : ZMod q.linearModuli[k]) = y k := by
      have hxlt := hxlt_of_mem x hx
      have hrel (t : Fin 1 → Fin d) : t ∈ (domCon x).relSet d ↔ t 0 ∈ I.domSet d x := by
        change List.ofFn (fun i : Fin 1 => (t i).val) ∈ (I.domains.getD x []).map ([·]) ↔
          (t 0).val ∈ I.domains.getD x []
        simp only [List.ofFn_succ, List.ofFn_zero, List.mem_map, List.cons.injEq, and_true,
          exists_eq_right]
      have hc_wf : (domCon x).WellFormed d I.numVars :=
        ⟨fun z hz => List.mem_singleton.1 hz ▸ hxlt, fun t ht => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hwf.1.symm ▸ hxlt),
            Option.getD_some] at ha
          exact ⟨rfl, fun v hv => List.mem_singleton.1 hv ▸ hwf.2.1 _ (List.getElem_mem _) a ha⟩⟩
      obtain ⟨hwf_e, hiff_e⟩ := compileConstraintEquations_spec hc_wf
        hq.1 hq.2.1 (fun t ht i => Fin.eq_zero i ▸ (hrel t).1 ht)
        (fun ts hts => (hrel _).2 (hq.2.2.1.1 x hxlt _ fun r => (hrel _).1 (hts r))) hq.2.2.2.2
      exact ⟨hwf_e, fun y => (hiff_e y).trans ⟨fun ⟨t, ht, hm⟩ => ⟨t 0, (hrel t).1 ht, hm 0⟩,
        fun ⟨a, ha, hm⟩ => ⟨fun _ => a, (hrel _).2 ha, fun i => Fin.eq_zero i ▸ hm⟩⟩⟩
    have hcon_spec := fun c hc =>
      compileConstraintEquations_spec (hwf.2.2 c hc) hq.1 hq.2.1
        (hq.2.2.2.1 c hc) (hq.2.2.1.2 c hc) hq.2.2.2.2
    refine ⟨⟨linearModuli_prime hq.1, fun e he => ?_, fun _ h => (List.not_mem_nil h).elim⟩,
      Set.ext fun y => ?_⟩
    · simp only [heqs, List.mem_append, List.mem_flatMap, List.mem_map] at he
      exact he.elim (fun ⟨_, ⟨x, hx, rfl⟩, heq⟩ => (hdom_spec x hx).1 e heq)
        fun ⟨c, hc, heq⟩ => (hcon_spec c hc).1 e heq
    · simp only [MultiPrimeInstance.solutionSet, LinearQuotientMap.quotientSolutionSet,
        Set.mem_ofPred_eq, heqs, hcos, List.mem_append, List.mem_flatMap,
        List.mem_map, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨fun hy => ⟨fun x => ?_, fun c hc =>
          ((hcon_spec c hc).2 y).1 fun e he => hy e (Or.inr ⟨c, hc, he⟩)⟩,
        fun ⟨hdom_y, hcon_y⟩ e h => h.elim
          (fun ⟨_, ⟨x, hx, rfl⟩, he⟩ =>
            ((hdom_spec x hx).2 y).2 (hdom_y ⟨x, hxlt_of_mem x hx⟩) e he)
          (fun ⟨c, hc, he⟩ => ((hcon_spec c hc).2 y).2 (hcon_y c hc) e he)⟩
      by_cases hx : x.val ∈ q.linearVars
      · exact ((hdom_spec x.val hx).2 y).1 fun e he =>
          hy e (Or.inl ⟨domCon x.val, ⟨x.val, hx, rfl⟩, he⟩)
      · exact (hdom_ne x).elim fun a ha =>
          ⟨a, ha, fun k hk => absurd (hk ▸ q.getD_linearVars_mem k) hx⟩

/-- Exact solver specification for `solveMultiSortedLinear I q`: `optToSet` equals
`q.quotientSolutionSet d I`, every returned coset `C` is well-formed with witness in
`q.quotientSolutionSet d I`, and `q.quotientSolutionSet d I` is nonempty iff
`solveMultiSortedLinear` returns `some _`. -/
theorem solveMultiSortedLinear_spec {d m : ℕ} {I : MultiSortedCSP}
    {q : LinearQuotientMap} {w : (Fin m → Fin d) → Fin d}
    (hwf : I.WellFormed d) (hq : q.IsWNUQuotient d I w) :
    MultiPrimeCoset.optToSet q.linearModuli (solveMultiSortedLinear I q) =
      q.quotientSolutionSet d I ∧
    (∀ C, solveMultiSortedLinear I q = some C →
      C.WellFormed q.linearModuli ∧
      C.witnessAssignment q.linearModuli ∈ q.quotientSolutionSet d I) ∧
    ((q.quotientSolutionSet d I).Nonempty ↔ (solveMultiSortedLinear I q).isSome = true) := by
  obtain ⟨hinst_wf, hinst_set⟩ := compileMultiSortedLinear_spec hwf hq
  have hopt :
      MultiPrimeCoset.optToSet q.linearModuli (solveMultiSortedLinear I q) =
        q.quotientSolutionSet d I :=
    (MultiPrimeCoset.solveLinear_spec (compileMultiSortedLinear I q) hinst_wf).trans hinst_set
  have hcos : ∀ C, solveMultiSortedLinear I q = some C →
      C.WellFormed q.linearModuli ∧
      C.witnessAssignment q.linearModuli ∈ q.quotientSolutionSet d I := by
    intro C hC
    have hCwf : C.WellFormed q.linearModuli :=
      MultiPrimeCoset.wellFormed_solveLinear (compileMultiSortedLinear I q) hC
    refine ⟨hCwf, ?_⟩
    rw [← hopt, hC, MultiPrimeCoset.optToSet]
    exact MultiPrimeCoset.witnessAssignment_mem hCwf
  refine ⟨hopt, hcos, fun ⟨y, hy⟩ => ?_, fun hsome => ?_⟩
  · rw [← hopt] at hy
    cases hsol : solveMultiSortedLinear I q with
    | none =>
      rw [hsol, MultiPrimeCoset.optToSet] at hy
      exact hy.elim
    | some _ =>
      rfl
  · obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨C.witnessAssignment q.linearModuli, (hcos C hC).2⟩

/-- Decoupling of `IsGoodPC`, subsingleton, and bijective prime-linear variables under
cycle-consistency: every quotient solution lifts to a global CSP solution while allowing any
single `IsGoodPC` variable to be pinned to any domain value, and global satisfiability is
equivalent to `(solveMultiSortedLinear I q).isSome = true`. -/
theorem pc_linear_decouple_spec {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {q : LinearQuotientMap} {w : (Fin m → Fin d) → Fin d}
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d)
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hq : q.IsWNUQuotient d I w)
    (hclass : ∀ x : Fin I.numVars,
      (Subsingleton (I.domSet d x.val) ∧ q.moduli.getD x.val 0 = 0) ∨
      (Cslib.Logic.Polymorphism.IdemAlg.IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 x) ∧
        q.moduli.getD x.val 0 = 0) ∨
      ((q.moduli.getD x.val 0).Prime ∧
        Function.Bijective (fun a : I.domSet d x.val => q.eval x.val a.val.val))) :
    (∀ y ∈ q.quotientSolutionSet d I,
      (∀ (x₀ : Fin I.numVars) (a₀ : Fin d), a₀ ∈ I.domSet d x₀.val →
        Cslib.Logic.Polymorphism.IdemAlg.IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 x₀) →
        ∃ σ ∈ I.solutionSet d, q.projectAssignment d I σ = y ∧ σ x₀ = a₀) ∧
      (∃ σ ∈ I.solutionSet d, q.projectAssignment d I σ = y)) ∧
    ((I.solutionSet d).Nonempty ↔ (solveMultiSortedLinear I q).isSome = true) ∧
    (∀ (x₀ : Fin I.numVars) (a₀ : Fin d), a₀ ∈ I.domSet d x₀.val →
      Cslib.Logic.Polymorphism.IdemAlg.IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 x₀) →
      ((I.solutionSet d).Nonempty ↔ ∃ σ ∈ I.solutionSet d, σ x₀ = a₀)) := by
  have hlift : ∀ y ∈ q.quotientSolutionSet d I,
      (∀ (x₀ : Fin I.numVars) (a₀ : Fin d), a₀ ∈ I.domSet d x₀.val →
        Cslib.Logic.Polymorphism.IdemAlg.IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 x₀) →
        ∃ σ ∈ I.solutionSet d, q.projectAssignment d I σ = y ∧ σ x₀ = a₀) ∧
      (∃ σ ∈ I.solutionSet d, q.projectAssignment d I σ = y) := fun y hy =>
    ⟨fun x₀ a₀ ha₀ hpc₀ =>
      let ⟨σ, hσ, hproj, hpin⟩ :=
        lift_quotientSolution_with_pc_pin hwf hcc hw_idem hq hclass hy (some ⟨x₀, ⟨a₀, ha₀, hpc₀⟩⟩)
      ⟨σ, hσ, hproj, hpin x₀ a₀ ha₀ hpc₀ rfl⟩,
    let ⟨σ, hσ, hproj, _⟩ :=
      lift_quotientSolution_with_pc_pin hwf hcc hw_idem hq hclass hy none
    ⟨σ, hσ, hproj⟩⟩
  refine ⟨hlift, ?_, fun x₀ a₀ ha₀ hpc₀ => ?_⟩
  · exact ⟨fun ⟨σ, hσ⟩ =>
        (solveMultiSortedLinear_spec hwf hq).2.2.mp
          ⟨q.projectAssignment d I σ, projectAssignment_mem_quotientSolutionSet hσ⟩,
      fun hsome =>
        let ⟨y, hy⟩ := (solveMultiSortedLinear_spec hwf hq).2.2.mpr hsome
        let ⟨σ, hσ, _⟩ := (hlift y hy).2
        ⟨σ, hσ⟩⟩
  · exact ⟨fun ⟨σ, hσ⟩ =>
        let ⟨σ', hσ', _, hx₀⟩ :=
          (hlift _ (projectAssignment_mem_quotientSolutionSet hσ)).1 x₀ a₀ ha₀ hpc₀
        ⟨σ', hσ', hx₀⟩,
      fun ⟨σ, hσ, _⟩ => ⟨σ, hσ⟩⟩

/-- Uniform multi-tape polynomial-time certificate for `solveMultiSortedLinear`. -/
theorem computableInPolyTime_solveMultiSortedLinear :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : MultiSortedCSP × LinearQuotientMap => solveMultiSortedLinear p.1 p.2)
      (Turing.MultiTapeTM.encProd encMultiSortedCSP encLinearQuotientMap)
      (Turing.MultiTapeTM.encOption encMultiPrimeCoset) := by
  exact MultiPrimeCoset.computableInPolyTime_solveLinear.comp
    computableInPolyTime_compileMultiSortedLinear

attribute [fun_prop] computableInPolyTime_solveMultiSortedLinear

end Cslib.Complexity.FinCSP

end

/-! ### Executable boundary witnesses -/

namespace Cslib.Complexity.FinCSP

open Cslib.FieldOps Turing.MultiTapeTM

/-- Boundary witness: mixed prime-2 / prime-3 solvable `MultiSortedCSP` (`x₀ + x₂ ≡ 1 (mod 2)`
and `x₁ ≡ 2 (mod 3)`) compiles and solves to `some C` with witness satisfying both equations. -/
private example :
    let I : MultiSortedCSP :=
      ⟨3, [[0, 1], [0, 1, 2], [0, 1]],
        [⟨[0, 2], [[0, 1], [1, 0]]⟩, ⟨[1], [[2]]⟩]⟩
    let q : LinearQuotientMap := ⟨[2, 3, 2], [[0, 1], [0, 1, 2], [0, 1]]⟩
    ((solveMultiSortedLinear I q).map fun C =>
      let w := C.witness
      w.length == 3 && (w.getD 0 0 + w.getD 2 0) % 2 == 1 && w.getD 1 0 % 3 == 2) =
      some true := by
  unfold solveMultiSortedLinear compileMultiSortedLinear compileConstraintEquations
    compileConstraintPrimeBlock LinearQuotientMap.linearVars LinearQuotientMap.linearModuli
    MultiSortedCSP.isLocallyNonempty MultiPrimeCoset.solveLinear MultiPrimeCoset.witness
    solvePrimeBlock equationToRow coordsOf affineCosetOfEquations affineCosetUniv
    addEquationsWith addEquation kernelBasisWord kernelStep dot zmodBinOps zmodOps
    BinaryGcd.modInv
  decide

/-- Boundary witness: mixed prime-2 / prime-3 unsatisfiable `MultiSortedCSP` (`x₀ + x₂ ≡ 0` and
`x₀ + x₂ ≡ 1 (mod 2)` alongside `x₁ ∈ ZMod 3`) solves to `none`. -/
private example :
    let I : MultiSortedCSP :=
      ⟨3, [[0, 1], [0, 1, 2], [0, 1]],
        [⟨[0, 2], [[0, 0], [1, 1]]⟩, ⟨[0, 2], [[0, 1], [1, 0]]⟩]⟩
    let q : LinearQuotientMap := ⟨[2, 3, 2], [[0, 1], [0, 1, 2], [0, 1]]⟩
    solveMultiSortedLinear I q = none := by
  unfold solveMultiSortedLinear compileMultiSortedLinear compileConstraintEquations
    compileConstraintPrimeBlock LinearQuotientMap.linearVars LinearQuotientMap.linearModuli
    MultiSortedCSP.isLocallyNonempty MultiPrimeCoset.solveLinear solvePrimeBlock equationToRow
    coordsOf affineCosetOfEquations affineCosetUniv addEquationsWith addEquation kernelBasisWord
    kernelStep dot zmodBinOps zmodOps BinaryGcd.modInv
  decide

/-- Boundary witness: repeated scope variable `scope = [0, 0]` — contradictory off-diagonal
tuples `[[0, 1], [1, 0]]` solve to `none`, while diagonal tuples `[[0, 0], [1, 1]]` solve to
`some _`. -/
private example :
    let q : LinearQuotientMap := ⟨[2], [[0, 1]]⟩
    let Iunsat : MultiSortedCSP := ⟨1, [[0, 1]], [⟨[0, 0], [[0, 1], [1, 0]]⟩]⟩
    let Isat : MultiSortedCSP := ⟨1, [[0, 1]], [⟨[0, 0], [[0, 0], [1, 1]]⟩]⟩
    solveMultiSortedLinear Iunsat q = none ∧ (solveMultiSortedLinear Isat q).isSome = true := by
  unfold solveMultiSortedLinear compileMultiSortedLinear compileConstraintEquations
    compileConstraintPrimeBlock LinearQuotientMap.linearVars LinearQuotientMap.linearModuli
    MultiSortedCSP.isLocallyNonempty MultiPrimeCoset.solveLinear solvePrimeBlock equationToRow
    coordsOf affineCosetOfEquations affineCosetUniv addEquationsWith addEquation kernelBasisWord
    kernelStep dot zmodBinOps zmodOps BinaryGcd.modInv
  decide

/-- Boundary witness: isolated singleton linear variable (`x₀ ∈ {1}` mapped to `2 mod 3`, no
constraints) solves to `some C` with witness `[2]`. -/
private example :
    let I : MultiSortedCSP := ⟨1, [[1]], []⟩
    let q : LinearQuotientMap := ⟨[3], [[0, 2]]⟩
    (solveMultiSortedLinear I q).map MultiPrimeCoset.witness = some [2] := by
  unfold solveMultiSortedLinear compileMultiSortedLinear compileConstraintEquations
    compileConstraintPrimeBlock LinearQuotientMap.linearVars LinearQuotientMap.linearModuli
    MultiSortedCSP.isLocallyNonempty MultiPrimeCoset.solveLinear MultiPrimeCoset.witness
    solvePrimeBlock equationToRow coordsOf affineCosetOfEquations affineCosetUniv
    addEquationsWith addEquation kernelBasisWord kernelStep dot zmodBinOps zmodOps
    BinaryGcd.modInv
  decide

/-- Boundary witness: empty `numVars = 0`, nullary nonempty constraint `⟨[], [[]]⟩`, nullary
empty constraint `⟨[], []⟩`, and malformed `domains.length ≠ numVars` guard. -/
private example :
    let q0 : LinearQuotientMap := ⟨[], []⟩
    let Iempty : MultiSortedCSP := ⟨0, [], []⟩
    let InullSat : MultiSortedCSP := ⟨0, [], [⟨[], [[]]⟩]⟩
    let InullUnsat : MultiSortedCSP := ⟨0, [], [⟨[], []⟩]⟩
    let Imalformed : MultiSortedCSP := ⟨1, [], []⟩
    (solveMultiSortedLinear Iempty q0).map MultiPrimeCoset.witness = some [] ∧
    (solveMultiSortedLinear InullSat q0).map MultiPrimeCoset.witness = some [] ∧
    solveMultiSortedLinear InullUnsat q0 = none ∧
    solveMultiSortedLinear Imalformed ⟨[2], [[0]]⟩ = none := by
  unfold solveMultiSortedLinear compileMultiSortedLinear compileConstraintEquations
    compileConstraintPrimeBlock LinearQuotientMap.linearVars LinearQuotientMap.linearModuli
    MultiSortedCSP.isLocallyNonempty MultiPrimeCoset.solveLinear MultiPrimeCoset.witness
    solvePrimeBlock equationToRow coordsOf affineCosetOfEquations affineCosetUniv
    addEquationsWith addEquation kernelBasisWord kernelStep dot zmodBinOps zmodOps
    BinaryGcd.modInv
  decide

/-- Non-vacuity witness for `pc_linear_decouple_spec`: a cycle-consistent 2-variable
`MultiSortedCSP` combining a subsingleton variable (`x₀ ∈ {0}`) with a bijective `ZMod 2`
prime-linear variable (`x₁ ∈ {0, 1}`) under ternary addition `w` on `Fin 2`. -/
private example :
    let I : MultiSortedCSP := ⟨2, [[0], [0, 1]], []⟩
    let q : LinearQuotientMap := ⟨[0, 2], [[0], [0, 1]]⟩
    (I.solutionSet 2).Nonempty ↔ (solveMultiSortedLinear I q).isSome = true := by
  let I : MultiSortedCSP := ⟨2, [[0], [0, 1]], []⟩
  let q : LinearQuotientMap := ⟨[0, 2], [[0], [0, 1]]⟩
  let w : (Fin 3 → Fin 2) → Fin 2 := fun a => a 0 + a 1 + a 2
  have h2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> [exact .inl rfl; exact .inr rfl]
  have hdom0 (a : Fin 2) : a ∈ I.domSet 2 0 ↔ a = 0 := by
    rcases h2 a with rfl | rfl <;> simp [MultiSortedCSP.domSet, I]
  have hdom1 (a : Fin 2) : a ∈ I.domSet 2 1 := by
    rcases h2 a with rfl | rfl <;> simp [MultiSortedCSP.domSet, I]
  have heval1 (a : Fin 2) : q.eval 1 a.val = (a.val : ZMod 2) := by
    rcases h2 a with rfl | rfl <;> rfl
  have hwf : I.WellFormed 2 := ⟨rfl, by decide, fun _ h => (List.not_mem_nil h).elim⟩
  have hw_idem (a : Fin 2) : w (fun _ => a) = a := by fin_cases a <;> rfl
  have hpoly : I.HasPolymorphism 2 w :=
    ⟨fun x hx a ha => by
      match x, hx with
      | 0, _ => exact (hdom0 _).2 (by
          simp only [w, (hdom0 _).1 (ha 0), (hdom0 _).1 (ha 1), (hdom0 _).1 (ha 2)]; rfl)
      | 1, _ => exact hdom1 _,
     fun _ h => (List.not_mem_nil h).elim⟩
  have hq : q.IsWNUQuotient 2 I w :=
    ⟨⟨rfl, fun x hx => by
        match x, hx with | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr Nat.prime_two⟩,
     by decide, hpoly, fun _ h => (List.not_mem_nil h).elim, fun x hx hp a _ => by
      match x, hx with
      | 0, _ => exact absurd hp (by decide)
      | 1, _ =>
        rw [heval1, Fin.sum_univ_three, heval1, heval1, heval1]
        rcases h2 (a 0) with h0 | h0 <;> rcases h2 (a 1) with h1 | h1 <;>
          rcases h2 (a 2) with h2' | h2' <;> simp only [w, h0, h1, h2'] <;> rfl⟩
  have hcc : I.IsCycleConsistent 2 :=
    ⟨⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩,
     fun _ _ _ _ p hp => by
      cases p with
      | nil => rfl
      | cons _ _ => exact (List.not_mem_nil hp.choose_spec.1.1).elim⟩
  have hclass : ∀ x : Fin I.numVars,
      (Subsingleton (I.domSet 2 x.val) ∧ q.moduli.getD x.val 0 = 0) ∨
      (Cslib.Logic.Polymorphism.IdemAlg.IsGoodPC (I.domWNUAlg 2 w hw_idem hq.2.2.1 x) ∧
        q.moduli.getD x.val 0 = 0) ∨
      ((q.moduli.getD x.val 0).Prime ∧
        Function.Bijective (fun a : I.domSet 2 x.val => q.eval x.val a.val.val)) := fun x => by
    match x with
    | ⟨0, _⟩ => exact Or.inl ⟨⟨fun a b => Subtype.ext (((hdom0 a.val).1 a.property).trans
        ((hdom0 b.val).1 b.property).symm)⟩, rfl⟩
    | ⟨1, _⟩ =>
      refine Or.inr (Or.inr ⟨Nat.prime_two, fun ⟨a, _⟩ ⟨b, _⟩ hab => Subtype.ext ?_, fun z => ?_⟩)
      · have hab' : (a.val : ZMod 2) = (b.val : ZMod 2) :=
          (heval1 a).symm.trans (hab.trans (heval1 b))
        rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
          first | rfl | exact absurd hab' (by decide)
      · let z' : ZMod 2 := z
        exact ⟨⟨⟨z'.val, z'.val_lt⟩, hdom1 _⟩,
          (heval1 ⟨z'.val, z'.val_lt⟩).trans (ZMod.natCast_zmod_val z')⟩
  exact (pc_linear_decouple_spec hwf hcc hw_idem hq hclass).2.1

end Cslib.Complexity.FinCSP
