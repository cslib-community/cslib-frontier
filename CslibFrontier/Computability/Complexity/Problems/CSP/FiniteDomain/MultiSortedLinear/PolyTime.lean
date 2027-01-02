/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Tactic.PolyTime

/-!
# Multi-tape polynomial-time certificate for multi-sorted prime-linear compilation

This submodule certifies that `compileMultiSortedLinear` runs in uniform multi-tape polynomial time
under `encProd encMultiSortedCSP encLinearQuotientMap → encMultiPrimeInstance`, composing
`FieldOps.IsPolyTime.kernelBasisWord` and `FieldOps.IsPolyTime.dot` on `zmodBinOps_isPolyTime`.

## Main results

* `Cslib.Complexity.FinCSP.computableInPolyTime_affineBlockEquations`: shared uniform multi-tape
  polynomial-time certificate for compiling an evaluated prime-block tuple list into
  `PrimeEquation ℕ`s via `FieldOps.kernelBasisWord` and `FieldOps.dot`.
* `Cslib.Complexity.FinCSP.computableInPolyTime_compileMultiSortedLinear`: uniform multi-tape
  polynomial-time certificate for `compileMultiSortedLinear`.

## References

* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017] (background survey on algebraic CSPs).
-/

namespace Cslib.Complexity.FinCSP

open Cslib.FieldOps Turing.MultiTapeTM

/-! ### Internal polynomial-time decomposition lemmas -/

/-- `LinearQuotientMap.linearVars` is computable in polynomial time. -/
private theorem isPolyTime_linearVars :
    ComputableInPolyTime LinearQuotientMap.linearVars
      encLinearQuotientMap (encList encUnary) := by
  polytime [LinearQuotientMap.linearVars]

/-- `LinearQuotientMap.linearModuli` is computable in polynomial time. -/
private theorem isPolyTime_linearModuli :
    ComputableInPolyTime LinearQuotientMap.linearModuli
      encLinearQuotientMap (encList encNat) := by
  have hvars := isPolyTime_linearVars
  polytime [LinearQuotientMap.linearModuli]

/-- Uniform multi-tape polynomial-time certificate for compiling a prime-block tuple list into
`PrimeEquation ℕ`s by shifting at the first tuple, extracting a kernel basis via
`FieldOps.kernelBasisWord (zmodBinOps p)`, and pairing each basis row with variable indices and
`FieldOps.dot (zmodBinOps p)`. -/
public theorem computableInPolyTime_affineBlockEquations {α : Type} {encA : α ↪ List Bool}
    {prime : α → ℕ} {tuples : α → List (List ℕ)} {cols : α → ℕ}
    {evalTuple : α → List ℕ → List ℕ} {varIdx : α → ℕ → ℕ}
    (hprime : ComputableInPolyTime prime encA encNat)
    (htuples : ComputableInPolyTime tuples encA (encList (encList encUnary)))
    (hcols : ComputableInPolyTime cols encA encUnary)
    (heval : ComputableInPolyTime (fun p : α × List ℕ => evalTuple p.1 p.2)
      (encProd encA (encList encUnary)) (encList encNat))
    (hvar : ComputableInPolyTime (fun p : α × ℕ => varIdx p.1 p.2)
      (encProd encA encUnary) encUnary) :
    ComputableInPolyTime (fun x : α =>
      let ops := zmodBinOps (prime x)
      let u₀ := evalTuple x ((tuples x).getD 0 [])
      let shifted := (tuples x).map fun t =>
        let u := evalTuple x t
        (List.range (cols x)).map fun j =>
          ops.sub (u.getD j ops.zero) (u₀.getD j ops.zero)
      let basis := ops.kernelBasisWord (cols x) shifted
      basis.map fun row =>
        let terms := (List.range (cols x)).map fun j =>
          ⟨varIdx x j, row.getD j ops.zero⟩
        ⟨prime x, terms, ops.dot row u₀⟩)
      encA (encList encPrimeEquation) := by
  open ComputableInPolyTime in
  let u₀ (x : α) : List ℕ := evalTuple x ((tuples x).getD 0 [])
  have hu₀ : ComputableInPolyTime u₀ encA (encList encNat) := by polytime [u₀]
  have hshifted : ComputableInPolyTime
      (fun x : α => (tuples x).map fun t => (List.range (cols x)).map fun j =>
        (zmodBinOps (prime x)).sub
          ((evalTuple x t).getD j (zmodBinOps (prime x)).zero)
          ((u₀ x).getD j (zmodBinOps (prime x)).zero))
      encA (encWordMatrix encNat) := by
    refine mapWithInput htuples (listTabulate (by polytime) ?_)
    have hz : ComputableInPolyTime (fun r : (α × List ℕ) × ℕ => (zmodBinOps (prime r.1.1)).zero)
        (encProd (encProd encA (encList encUnary)) encUnary) encNat :=
      zmodBinOps_isPolyTime.zero (by polytime)
    exact zmodBinOps_isPolyTime.sub (by polytime)
      (listGetD_dyn (by polytime) (by polytime) hz)
      (listGetD_dyn (by polytime) (by polytime) hz)
  have hbasis := zmodBinOps_isPolyTime.kernelBasisWord hprime hcols hshifted
  have hterms : ComputableInPolyTime
      (fun xr : α × List ℕ => (List.range (cols xr.1)).map fun j =>
        ⟨varIdx xr.1 j, xr.2.getD j (zmodBinOps (prime xr.1)).zero⟩)
      (encProd encA (encList encNat)) (encList encPrimeTerm) := by
    refine listTabulate (by polytime) ?_
    have hz : ComputableInPolyTime (fun r : (α × List ℕ) × ℕ => (zmodBinOps (prime r.1.1)).zero)
        (encProd (encProd encA (encList encNat)) encUnary) encNat :=
      zmodBinOps_isPolyTime.zero (by polytime)
    exact encPrimeTerm_mk_polyTime (by polytime) (listGetD_dyn (by polytime) (by polytime) hz)
  exact mapWithInput hbasis (encPrimeEquation_mk_polyTime (by polytime) hterms
    (zmodBinOps_isPolyTime.dot (by polytime) (by polytime) (by polytime)))

/-- `compileConstraintPrimeBlock` is computable in polynomial time via
`computableInPolyTime_affineBlockEquations`. -/
private theorem isPolyTime_compileConstraintPrimeBlock :
    ComputableInPolyTime
      (fun p : (LinearQuotientMap × MultiConstraint) × ℕ =>
        compileConstraintPrimeBlock p.1.1 p.1.2 p.2)
      (encProd (encProd encLinearQuotientMap encMultiConstraint) encNat)
      (encList encPrimeEquation) := by
  open ComputableInPolyTime in
  let P := (LinearQuotientMap × MultiConstraint) × ℕ
  let encIn := encProd (encProd encLinearQuotientMap encMultiConstraint) encNat
  let pos (p : P) : List ℕ :=
    (List.range p.1.2.scope.length).filter fun i =>
      decide (p.1.1.moduli.getD (p.1.2.scope.getD i 0) 0 = p.2)
  have hpos : ComputableInPolyTime pos encIn (encList encUnary) := by polytime [pos]
  let evalTuple (p : P) (t : List ℕ) : List ℕ :=
    (pos p).map fun i =>
      (zmodBinOps p.2).norm ((p.1.1.maps.getD (p.1.2.scope.getD i 0) []).getD (t.getD i 0) 0)
  have heval : ComputableInPolyTime (fun pt : P × List ℕ => evalTuple pt.1 pt.2)
      (encProd encIn (encList encUnary)) (encList encNat) :=
    mapWithInput (hpos.comp (fst _ _)) (zmodBinOps_isPolyTime.norm (by polytime) (by polytime))
  let varIdx (p : P) (j : ℕ) : ℕ :=
    p.1.1.linearVars.idxOf (p.1.2.scope.getD ((pos p).getD j 0) 0)
  have hvar : ComputableInPolyTime (fun pj : P × ℕ => varIdx pj.1 pj.2)
      (encProd encIn encUnary) encUnary :=
    idxOfWithInput (isPolyTime_linearVars.comp (by polytime))
      (listGetDWithInput (by polytime) (listGetDWithInput (hpos.comp (fst _ _)) (snd _ _) 0) 0)
  have hbody := computableInPolyTime_affineBlockEquations
    (encA := encIn) (prime := fun p : P => p.2) (tuples := fun p : P => p.1.2.tuples)
    (cols := fun p : P => (pos p).length) (evalTuple := evalTuple) (varIdx := varIdx)
    (by polytime) (by polytime) hpos.length_list' heval hvar
  unfold compileConstraintPrimeBlock
  refine (by polytime : ComputableInPolyTime (fun p : P => p.1.2.tuples.isEmpty)
    encIn encBool).ite (const ([⟨2, [], 1⟩] : List (PrimeEquation ℕ))) ?_
  exact hbody

/-- `compileConstraintEquations` is computable in polynomial time. -/
private theorem isPolyTime_compileConstraintEquations :
    ComputableInPolyTime
      (fun p : LinearQuotientMap × MultiConstraint => compileConstraintEquations p.1 p.2)
      (encProd encLinearQuotientMap encMultiConstraint)
      (encList encPrimeEquation) := by
  have hblock := isPolyTime_compileConstraintPrimeBlock
  polytime [compileConstraintEquations]

/-! ### Cross-module public API -/

public section

/-- Uniform multi-tape polynomial-time certificate for `compileMultiSortedLinear`. -/
theorem computableInPolyTime_compileMultiSortedLinear :
    ComputableInPolyTime
      (fun p : MultiSortedCSP × LinearQuotientMap => compileMultiSortedLinear p.1 p.2)
      (encProd encMultiSortedCSP encLinearQuotientMap)
      encMultiPrimeInstance := by
  have hvars := isPolyTime_linearVars
  have hmods := isPolyTime_linearModuli
  have heqs := isPolyTime_compileConstraintEquations
  polytime [compileMultiSortedLinear]

attribute [fun_prop] computableInPolyTime_compileMultiSortedLinear

end

end Cslib.Complexity.FinCSP
