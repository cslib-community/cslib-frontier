/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Irreducible
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Affine.MultiPrime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option

/-!
# Definitions and Executable Algorithm for the Finite-Domain CSP Zhuk Solver

Internal definitions module for the native polynomial-time Zhuk solver on bounded-arity
special-WNU multi-sorted finite-domain CSPs (`MultiSortedCSP`). All solver records, lookup
tables, linear-coset operations, and recursive solver routines live privately under
`ZhukSolver/` (imported privately by `ZhukSolver.lean`) so the public surface of `ZhukSolver`
remains limited to the three headline tractability theorems.

## Main definitions

* `Cslib.Complexity.FinCSP.ZhukSolver.LinearCoord`, `encLinearCoord`, `MultiLinearQuot`,
  `encMultiLinearQuot`, `coordModuli`, `evalMultiLinear`, `IsValidLinearQuot`: multi-coordinate
  prime-linear quotient specifications (supporting up to `d` prime coordinates per variable).
* `Cslib.Complexity.FinCSP.ZhukSolver.compileMultiLinear`, `solveMultiLinear`,
  `multiPrimeAffineHull`, `multiPrimeLinearProject`, `multiPrimePivotCut`, `shiftBlockOrigin`,
  `evalFramePoint`: executable multi-prime affine-coset operations built on `MultiPrimeCoset`
  and `FieldOps`.
* `Cslib.Complexity.FinCSP.ZhukSolver.TemplateTables`, `dedupScopeCSP`, `pinGuard`, `pinChild`,
  `outerLoop`, `greedyWeaken`, `linearLoop`, `stepBody`, `computeLinearImage`, `zhukSolve`:
  precomputed finite template tables, scope deduplication, active-pin guard/child projection,
  and lexicographic `(M, H)` structural recursion implementing Zhuk's solver.

## Main results

Definitions only; semantic specifications and `ComputableInPolyTime` certificates live in
`ZhukSolver/{Deficit,LinearCore,LinearOps,Template,OuterLoop,LinearFrame,LinearLoop,PolyTime}`.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

public section

namespace Cslib.Complexity.FinCSP.ZhukSolver

open Cslib.FieldOps Cslib.Logic Turing.MultiTapeTM

/-! ### Multi-coordinate linear quotients and encodings -/

/-- A single prime-linear quotient coordinate on variable `var` with prime modulus `prime` and
residue lookup table `table` (`table.getD a 0` mod `prime`). -/
structure LinearCoord where
  /-- Variable index in `Fin I.numVars`. -/
  var : ℕ
  /-- Prime modulus for this coordinate. -/
  prime : ℕ
  /-- Lookup table mapping domain value `a < d` to its residue `< prime`. -/
  table : List ℕ
deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `LinearCoord`: unary `var`, binary `prime`, and binary-entry `table`. -/
enc_structure encLinearCoord : LinearCoord where
  var : encUnary,
  prime : encNat,
  table : (encList encNat)

/-- Multi-coordinate prime-linear quotient list (allowing multiple prime coordinates per
variable). -/
abbrev MultiLinearQuot : Type := List LinearCoord

/-- Framed list encoding of `MultiLinearQuot`. -/
abbrev encMultiLinearQuot : MultiLinearQuot ↪ List Bool :=
  encList encLinearCoord

/-- Silent-option encoding of `Option MultiPrimeCoset`. -/
abbrev encOptMultiPrimeCoset : Option MultiPrimeCoset ↪ List Bool :=
  encSilentOption encMultiPrimeCoset

/-- Product encoding of solver inputs `(I, q) : MultiSortedCSP × MultiLinearQuot`. -/
abbrev encSolverInput : (MultiSortedCSP × MultiLinearQuot) ↪ List Bool :=
  encProd encMultiSortedCSP encMultiLinearQuot

/-- Silent-option encoding of `Option MultiSortedCSP`. -/
abbrev encOptMultiSortedCSP : Option MultiSortedCSP ↪ List Bool :=
  encSilentOption encMultiSortedCSP

/-- Encoding of the Step 4 linear-loop state `Option (Bool × MultiPrimeCoset)` (`none` = failed,
`some (true, B)` = done, `some (false, B)` = active). -/
abbrev encLinearLoopState : Option (Bool × MultiPrimeCoset) ↪ List Bool :=
  encSilentOption (encProd encBool encMultiPrimeCoset)

/-- Product encoding of a coset-block coordinate selector `((B, p), r)` (binary prime `p`, unary
direction index `r`). -/
abbrev encCosetBlockIdx : ((MultiPrimeCoset × ℕ) × ℕ) ↪ List Bool :=
  encProd (encProd encMultiPrimeCoset encNat) encUnary

/-- Per-coordinate prime moduli of a `MultiLinearQuot`. -/
@[expose] def coordModuli (q : MultiLinearQuot) : List ℕ :=
  q.map (·.prime)

/-- Residue of domain value `a` under coordinate `c` in `ZMod c.prime`. -/
@[expose] def LinearCoord.eval (c : LinearCoord) (a : ℕ) : ZMod c.prime :=
  ((c.table.getD a 0 : ℕ) : ZMod c.prime)

/-- Evaluate a CSP assignment `σ : Fin I.numVars → Fin d` along all coordinates of `q`. -/
@[expose] def evalMultiLinear (d : ℕ) (I : MultiSortedCSP) (q : MultiLinearQuot)
    (σ : Fin I.numVars → Fin d) : MultiPrimeAssignment (coordModuli q) :=
  fun k =>
    let c := q[k.val]'(by simpa only [coordModuli, List.length_map] using k.isLt)
    if h : c.var < I.numVars then
      (((c.table.getD (σ ⟨c.var, h⟩).val 0 : ℕ) : ZMod (coordModuli q)[k]))
    else 0

/-- Validity of a `MultiLinearQuot` on `I` for polymorphism `w`: every coordinate targets an
in-range variable with prime modulus `≤ d`, table of length `d` with entries `< prime`, and
`c.eval` sends `w` to the coordinatewise sum on `I.domSet d c.var`. -/
@[expose] def IsValidLinearQuot {m : ℕ} (d : ℕ) (I : MultiSortedCSP)
    (w : (Fin m → Fin d) → Fin d) (q : MultiLinearQuot) : Prop :=
  ∀ c ∈ q,
    c.var < I.numVars ∧ c.prime.Prime ∧ c.prime ≤ d ∧ c.table.length = d ∧
    (∀ v ∈ c.table, v < c.prime) ∧
    (∀ a : Fin m → Fin d, (∀ k : Fin m, a k ∈ I.domSet d c.var) →
      c.eval (w a).val = ∑ k : Fin m, c.eval (a k).val)

/-! ### Multi-coordinate linear compilation and affine-coset operations -/

/-- Compile the `p`-prime coordinate block of constraint `c` under `q` into `PrimeEquation ℕ`s via
`FieldOps.kernelBasisWord (zmodBinOps p)`. -/
@[expose] def compileMultiConstraintPrimeBlock (q : MultiLinearQuot) (c : MultiConstraint)
    (p : ℕ) : List (PrimeEquation ℕ) :=
  let ops := zmodBinOps p
  let activeCoords := (List.range q.length).filter fun k =>
    let ck := q.getD k default
    decide (ck.prime = p) && decide (ck.var ∈ c.scope)
  if c.tuples.isEmpty then
    [⟨2, [], 1⟩]
  else if activeCoords.isEmpty then
    []
  else
    let evalTuple (t : List ℕ) : List ℕ :=
      activeCoords.map fun k =>
        let ck := q.getD k default
        let pos := c.scope.idxOf ck.var
        ops.norm (ck.table.getD (t.getD pos 0) 0)
    let u₀ := evalTuple (c.tuples.getD 0 [])
    let shifted := c.tuples.map fun t =>
      let u := evalTuple t
      (List.range activeCoords.length).map fun j =>
        ops.sub (u.getD j ops.zero) (u₀.getD j ops.zero)
    let basis := ops.kernelBasisWord activeCoords.length shifted
    basis.map fun row =>
      let terms := (List.range activeCoords.length).map fun j =>
        ⟨activeCoords.getD j 0, row.getD j ops.zero⟩
      ⟨p, terms, ops.dot row u₀⟩

/-- Compile a single constraint `c` into `PrimeEquation ℕ`s across all distinct primes of `q`. -/
@[expose] def compileMultiConstraintEquations (q : MultiLinearQuot) (c : MultiConstraint) :
    List (PrimeEquation ℕ) :=
  if c.tuples.isEmpty then
    [⟨2, [], 1⟩]
  else
    (coordModuli q).dedup.flatMap (compileMultiConstraintPrimeBlock q c)

/-- Compile a `MultiSortedCSP` and `MultiLinearQuot` into a `MultiPrimeInstance` enforcing both
per-variable unary domain images and all constraint relations. -/
@[expose] def compileMultiLinear (I : MultiSortedCSP) (q : MultiLinearQuot) : MultiPrimeInstance :=
  { moduli := coordModuli q
    equations :=
      if I.domains.length != I.numVars || !I.isLocallyNonempty then
        [⟨2, [], 1⟩]
      else
        let domEqs := ((List.range I.numVars).map fun x =>
          ⟨[x], (I.domains.getD x []).map ([·])⟩).flatMap (compileMultiConstraintEquations q)
        let conEqs := I.constraints.flatMap (compileMultiConstraintEquations q)
        domEqs ++ conEqs
    cosets := [] }

/-- Solve the multi-coordinate linear quotient system of `I` under `q`. -/
@[expose] def solveMultiLinear (I : MultiSortedCSP) (q : MultiLinearQuot) :
    Option MultiPrimeCoset :=
  MultiPrimeCoset.solveLinear (compileMultiLinear I q)

/-- Blockwise affine hull of a list of `MultiPrimeCoset`s sharing the same `moduli`, computed via
`FieldOps.kernelBasisWord` and `FieldOps.addEquationsWith`. Returns `none` on an empty list. -/
@[expose] def multiPrimeAffineHull (moduli : List ℕ) (cs : List MultiPrimeCoset) :
    Option MultiPrimeCoset :=
  match cs with
  | [] => none
  | C₀ :: _ =>
    let buildBlock (p : ℕ) : Option PrimeCosetBlock :=
      let ops := zmodBinOps p
      let coords := coordsOf moduli p
      let cols := coords.length
      let o₀ := match C₀.blocks.find? fun b => decide (b.prime = p) with
        | some b => b.coset.origin
        | none => List.replicate cols ops.zero
      let blocks := cs.flatMap fun C =>
        match C.blocks.find? fun b => decide (b.prime = p) with
        | some b => [b.coset]
        | none => []
      let diffRows := blocks.map fun cos =>
        (List.range cols).map fun j =>
          ops.sub (cos.origin.getD j ops.zero) (o₀.getD j ops.zero)
      let basisRows := blocks.flatMap (·.basis)
      let ann := ops.kernelBasisWord cols (diffRows ++ basisRows)
      let cosetOpt := ops.addEquationsWith id (fun a => ops.dot a o₀) ann
        (some (ops.affineCosetUniv cols))
      cosetOpt.map fun cos => ⟨p, coords, cos⟩
    let built := moduli.dedup.map buildBlock
    if built.all Option.isSome then
      some ⟨moduli, built.flatMap fun o => o.elim [] ([·])⟩
    else none

/-- Canonical sorted duplicate-free subset of `{0, ..., d - 1}` represented by domain list `dom`. -/
@[expose] def canonDom (d : ℕ) (dom : List ℕ) : List ℕ :=
  (List.range d).filter fun a => dom.any (· == a)

/-- Compute affine-map coefficients `(offset, [(k, lam_k), ...])` expressing output coordinate
`c_out` on domain `canonDom d (I.domains.getD c_out.var [])` in terms of the same-variable
same-prime coordinates of `q_min`. Uniformly maps constant coordinates (whether on singleton or
nontrivial domains) to `offset = c₀` and zero linear coefficients. -/
@[expose] def linearCoordAffineCoeffs (d : ℕ) (I : MultiSortedCSP) (q_min : MultiLinearQuot)
    (c_out : LinearCoord) : ℕ × List (ℕ × ℕ) :=
  let ops := zmodBinOps c_out.prime
  let dom := canonDom d (I.domains.getD c_out.var [])
  let a₀ := dom.getD 0 0
  let y₀ := ops.norm (c_out.table.getD a₀ 0)
  let inCoords := (List.range q_min.length).filter fun k =>
    let ck := q_min.getD k default
    decide (ck.var = c_out.var) && decide (ck.prime = c_out.prime)
  let rows := inCoords.map fun k =>
    let ck := q_min.getD k default
    let u₀ := ops.norm (ck.table.getD a₀ 0)
    dom.map fun a => ops.sub (ops.norm (ck.table.getD a 0)) u₀
  let rhs := dom.map fun a => ops.sub (ops.norm (c_out.table.getD a 0)) y₀
  let lam := ops.vecMulSolveWord dom.length rows rhs
  let shift := (List.range inCoords.length).foldl (fun acc j =>
    let ck := q_min.getD (inCoords.getD j 0) default
    ops.add acc (ops.mul (lam.getD j ops.zero) (ops.norm (ck.table.getD a₀ 0)))) ops.zero
  let offset := ops.sub y₀ shift
  let pairs := (List.range inCoords.length).map fun j =>
    (inCoords.getD j 0, lam.getD j ops.zero)
  (offset, pairs)

/-- Project a solved minimal-linear coset `B` over `q_min` onto an arbitrary valid output
quotient `q_out` on `I`, uniformly handling constant coordinates and primes absent from
`B.moduli`. -/
@[expose] def multiPrimeLinearProject (d : ℕ) (I : MultiSortedCSP)
    (q_min q_out : MultiLinearQuot) (B : MultiPrimeCoset) : Option MultiPrimeCoset :=
  let moduliOut := coordModuli q_out
  let buildBlock (p : ℕ) : Option PrimeCosetBlock :=
    let ops := zmodBinOps p
    let outCoords := coordsOf moduliOut p
    let mOut := outCoords.length
    let affineSpecs := outCoords.map fun i =>
      linearCoordAffineCoeffs d I q_min (q_out.getD i default)
    let (originOut, genOut) :=
      match B.blocks.find? fun b => decide (b.prime = p) with
      | none =>
        (affineSpecs.map Prod.fst, [])
      | some bIn =>
        let evalAffine (v : List ℕ) (withOffset : Bool) : List ℕ :=
          affineSpecs.map fun (off, pairs) =>
            let init := if withOffset then off else ops.zero
            pairs.foldl (fun acc (k, lam) =>
              ops.add acc (ops.mul lam (v.getD (bIn.coords.idxOf k) ops.zero))) init
        (evalAffine bIn.coset.origin true, bIn.coset.basis.map fun v => evalAffine v false)
    let ann := ops.kernelBasisWord mOut genOut
    let cosetOpt := ops.addEquationsWith id (fun a => ops.dot a originOut) ann
      (some (ops.affineCosetUniv mOut))
    cosetOpt.map fun cos => ⟨p, outCoords, cos⟩
  let built := moduliOut.dedup.map buildBlock
  if built.all Option.isSome then
    some ⟨moduliOut, built.flatMap fun o => o.elim [] ([·])⟩
  else none

/-- Exact pivot hyperplane cut on block `p` of `B` along equation `∑ j, α[j] * a_j = 1` with
pivot `j₀` (`α[j₀] ≠ 0` mod `p`), exact even when `b.coset.basis` has dependent rows. -/
@[expose] def multiPrimePivotCut (B : MultiPrimeCoset) (p j₀ : ℕ) (α : List ℕ) :
    MultiPrimeCoset :=
  let ops := zmodBinOps p
  { B with
    blocks := B.blocks.map fun b =>
      if b.prime == p then
        let cols := b.coords.length
        let invPiv := ops.inv (α.getD j₀ ops.zero)
        let pivRow := b.coset.basis.getD j₀ []
        let origin' := (List.range cols).map fun c =>
          ops.add (b.coset.origin.getD c ops.zero) (ops.mul invPiv (pivRow.getD c ops.zero))
        let basis' := (List.range cols).map fun j =>
          if j == j₀ then
            List.replicate cols ops.zero
          else
            let row := b.coset.basis.getD j []
            let scale := ops.mul (α.getD j ops.zero) invPiv
            (List.range cols).map fun c =>
              ops.sub (row.getD c ops.zero) (ops.mul scale (pivRow.getD c ops.zero))
        ⟨b.prime, b.coords, ⟨cols, origin', basis'⟩⟩
      else b }

/-- Shift the origin of prime block `p` in `B` by `b.coset.basis[r]`, preserving `B.toSet` and all
basis rows. -/
@[expose] def shiftBlockOrigin (B : MultiPrimeCoset) (p r : ℕ) : MultiPrimeCoset :=
  let ops := zmodBinOps p
  { B with
    blocks := B.blocks.map fun b =>
      if b.prime == p then
        let cols := b.coords.length
        let dir := b.coset.basis.getD r []
        let origin' := (List.range cols).map fun c =>
          ops.add (b.coset.origin.getD c ops.zero) (dir.getD c ops.zero)
        ⟨b.prime, b.coords, ⟨cols, origin', b.coset.basis⟩⟩
      else b }

/-- Residue list for the frame/axis point `origin + c • basis[r]` in prime block `p` of `B`
(equals `B.witness` when `c = 0`). -/
@[expose] def evalFramePoint (B : MultiPrimeCoset) (p r c : ℕ) : List ℕ :=
  let w := B.witness
  match B.blocks.find? fun b => decide (b.prime = p) with
  | none => w
  | some b =>
    let ops := zmodBinOps p
    let dir := b.coset.basis.getD r []
    (List.range B.moduli.length).map fun k =>
      if decide (k ∈ b.coords) then
        let pos := b.coords.idxOf k
        ops.add (b.coset.origin.getD pos ops.zero) (ops.mul c (dir.getD pos ops.zero))
      else w.getD k 0

/-! ### Bounded-arity Cartesian products, canonical constraint keys, and active-pin helpers -/

/-- Bounded-depth Cartesian product of domain lists (unrolls to `r` layers for fixed `r_max`). -/
@[expose] def allTuplesBounded : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | r + 1, dom :: rest =>
    let tail := allTuplesBounded r rest
    dom.flatMap fun a => tail.map (a :: ·)

/-- Canonical bounded-arity key `(scopeDoms, canonTuples)` of constraint `c` on domains `doms`. -/
@[expose] def canonConstraintKey (d r_max : ℕ) (doms : List (List ℕ)) (c : MultiConstraint) :
    List (List ℕ) × List (List ℕ) :=
  let scopeDoms := c.scope.map fun x => canonDom d (doms.getD x [])
  let tuples := (allTuplesBounded r_max scopeDoms).filter fun t => c.tuples.any (· == t)
  (scopeDoms, tuples)

/-- Executable count of missing tuples in `c.domRelSet d I` (matches `Deficit.miss d I c` for
well-formed bounded-arity constraints). -/
@[expose] def defectCard (d r_max : ℕ) (I : MultiSortedCSP) (c : MultiConstraint) : ℕ :=
  let scopeDoms := c.scope.map fun x => canonDom d (I.domains.getD x [])
  ((allTuplesBounded r_max scopeDoms).filter fun t => !c.tuples.any (· == t)).length

/-- Test whether every constraint in `I` is full on its current domain box (`defectCard = 0`). -/
@[expose] def isAllFull (d r_max : ℕ) (I : MultiSortedCSP) : Bool :=
  I.constraints.all fun c => decide (defectCard d r_max I c = 0)

/-- Test whether every pin `a ∈ D_x` shrinks every active variable of `I` under
`cycleConsistentClosure d`. -/
@[expose] def pinGuard (d : ℕ) (I : MultiSortedCSP) (x : ℕ) : Bool :=
  (I.domains.getD x []).all fun a =>
    let S := I.shrunkVars ((I.fixVar x a).cycleConsistentClosure d)
    I.constraints.all fun c => c.scope.all fun y => S.any (· == y)

/-- Compute the shrunk subinstance at pin `(x, a)` together with the remapped indices of
`activeVars` inside `S = I.shrunkVars ((I.fixVar x a).cycleConsistentClosure d)`. -/
@[expose] def pinChild (d : ℕ) (I : MultiSortedCSP) (x a : ℕ) (activeVars : List ℕ) :
    MultiSortedCSP × List ℕ :=
  let S := I.shrunkVars ((I.fixVar x a).cycleConsistentClosure d)
  (I.shrunkSubinstance d x a, activeVars.map S.idxOf)

/-! ### Precomputed finite template tables -/

/-- Finite template-dependent lookup tables for fixed `(d, r_max, w)`, kept internal to
`ZhukSolver/`. Every entry is a plain finite list so lookup is `ComputableInPolyTime` and
`computeLinearImage` stays 100% executable. -/
structure TemplateTables where
  /-- Maps `canonDom d P` to `canonDom d (Subgen_w P)`. -/
  subgenWTable : List (List ℕ × List ℕ)
  /-- Maps nontrivial `w`-subalgebra `canonDom d D` with a Type 1 or Type 2 reduction to a proper
  nonempty binary-absorbing or central subalgebra `B ⊂ D`. -/
  binAbsOrCenterTable : List (List ℕ × List ℕ)
  /-- Maps nontrivial BAF+CF `w`-subalgebra `canonDom d D` admitting a proper PC congruence to a
  proper equivalence class `C ⊂ D`. -/
  pcClassTable : List (List ℕ × List ℕ)
  /-- Maps nontrivial BAF+CF no-PC `w`-subalgebra `canonDom d D` to its minimal prime-linear
  quotient coordinates `[(p_j, table_j), ...]`. -/
  linearTable : List (List ℕ × List (ℕ × List ℕ))
  /-- Maps canonical bounded-arity subdirect `w`-invariant constraint keys `(scopeDoms, tuples)` to
  critical factor decompositions `[(posIdx, factorTuples), ...]`. -/
  critDecompTable : List ((List (List ℕ) × List (List ℕ)) × List (List ℕ × List (List ℕ)))
  /-- Maps canonical bounded-arity critical constraint keys to their unique strict cover tuple
  list on the same scope. -/
  uniqueCoverTable : List ((List (List ℕ) × List (List ℕ)) × List (List ℕ))
deriving DecidableEq, Repr

/-- Look up `Subgen_w(P)` in `tables.subgenWTable`, defaulting to `P`. -/
@[expose] def lookupSubgenW (tables : TemplateTables) (P : List ℕ) : List ℕ :=
  (tables.subgenWTable.lookup P).getD P

/-- Decompose a single constraint `c` into critical factors using `tables.critDecompTable`. -/
@[expose] def critDecomposeConstraint (d r_max : ℕ) (tables : TemplateTables)
    (doms : List (List ℕ)) (c : MultiConstraint) : List MultiConstraint :=
  let key := canonConstraintKey d r_max doms c
  match tables.critDecompTable.lookup key with
  | none => []
  | some factors =>
    factors.map fun (posIdx, factorTuples) =>
      ⟨posIdx.map fun i => c.scope.getD i 0, factorTuples⟩

/-- Decompose all constraints of `I` into duplicate-free critical constraints (dropping full
constraints). -/
@[expose] def critDecomposeCSP (d r_max : ℕ) (tables : TemplateTables) (I : MultiSortedCSP) :
    MultiSortedCSP :=
  { I with
    constraints :=
      (I.constraints.flatMap (critDecomposeConstraint d r_max tables I.domains)).eraseDups }

/-- Replace a critical constraint `c` by its unique strict cover on the same scope using
`tables.uniqueCoverTable`. -/
@[expose] def uniqueCoverConstraint (d r_max : ℕ) (tables : TemplateTables)
    (doms : List (List ℕ)) (c : MultiConstraint) : MultiConstraint :=
  let key := canonConstraintKey d r_max doms c
  ⟨c.scope, (tables.uniqueCoverTable.lookup key).getD c.tuples⟩

/-- Form the simultaneous unique-cover instance `K*` of `K_crit`. -/
@[expose] def uniqueCoverCSP (d r_max : ℕ) (tables : TemplateTables) (I : MultiSortedCSP) :
    MultiSortedCSP :=
  { I with constraints := I.constraints.map (uniqueCoverConstraint d r_max tables I.domains) }

/-! ### Scope deduplication and domain helpers -/

/-- Deduplicate repeated scope variables in a single constraint, filtering out tuples that
disagree on repeated scope positions before projecting onto `c.scope.eraseDups`. -/
@[expose] def dedupScopeConstraint (c : MultiConstraint) : MultiConstraint :=
  let sc := c.scope.eraseDups
  let keepPos := sc.map c.scope.idxOf
  let validTuples := c.tuples.filter fun t =>
    (List.range c.scope.length).all fun i =>
      (List.range c.scope.length).all fun j =>
        !decide (c.scope.getD i 0 = c.scope.getD j 0) ||
        decide (t.getD i 0 = t.getD j 0)
  ⟨sc, validTuples.map fun t => keepPos.map fun i => t.getD i 0⟩

/-- Deduplicate every constraint scope of `I` once at multi-sorted solver entry. -/
@[expose] def dedupScopeCSP (I : MultiSortedCSP) : MultiSortedCSP :=
  { I with constraints := I.constraints.map dedupScopeConstraint }

/-- Replace variable `x`'s domain list in `I` with `dom`. -/
@[expose] def setVarDom (I : MultiSortedCSP) (x : ℕ) (dom : List ℕ) : MultiSortedCSP :=
  { I with
    domains := I.domains.zipIdx.map fun (old, y) => if y == x then dom else old }

/-- Build the minimal prime-linear quotient `q_min` of `I` from `tables.linearTable`. -/
@[expose] def buildMinLinearQuot (d : ℕ) (tables : TemplateTables) (I : MultiSortedCSP) :
    MultiLinearQuot :=
  (List.range I.numVars).flatMap fun x =>
    let dom := canonDom d (I.domains.getD x [])
    match tables.linearTable.lookup dom with
    | none => []
    | some coords => coords.map fun (p, tbl) => ⟨x, p, tbl⟩

/-- Restrict every variable's domain in `I` to the fibre of residue vector `y` under `q_min`. -/
@[expose] def restrictToFibre (I : MultiSortedCSP) (q_min : MultiLinearQuot) (y : List ℕ) :
    MultiSortedCSP :=
  { I with
    domains := I.domains.zipIdx.map fun (dom, x) =>
      dom.filter fun a =>
        (List.range q_min.length).all fun k =>
          let c := q_min.getD k default
          !decide (c.var = x) || decide (c.table.getD a 0 % c.prime = y.getD k 0 % c.prime) }

/-! ### Outer domain-shrink loop (Steps 1–3) -/

/-- One round of the outer domain-shrink loop: cycle-consistency closure, `makeIrreducible` via
`recM` and `Subgen_w`, Types 1–2 binary-absorbing/central shrink, Type 3 PC-class shrink, and
Step 3 `K*` Condition 3 pins via `recH`. -/
@[expose] def outerStep (d r_max : ℕ) (tables : TemplateTables)
    (recM recH : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset) :
    Option MultiSortedCSP → Option MultiSortedCSP
  | none => none
  | some K =>
    let K₁ := K.cycleConsistentClosure d
    if !K₁.isLocallyNonempty then none
    else if isAllFull d r_max K₁ then some K₁
    else
      -- Step 1: makeIrreducible via Subgen_w of passing shrunk-projection values
      let irredDoms := (List.range K₁.numVars).map fun x =>
        let dom := canonDom d (K₁.domains.getD x [])
        if 2 ≤ dom.length then
          let passing := dom.filter fun a => (recM (K₁.shrunkSubinstance d x a) []).isSome
          lookupSubgenW tables passing
        else dom
      let irredShrank := (List.range K₁.numVars).any fun x =>
        decide ((irredDoms.getD x []).length < (canonDom d (K₁.domains.getD x [])).length)
      if irredShrank then
        some { K₁ with domains := irredDoms }
      else
        -- Step 2a: Types 1–2 (binary absorbing or central subalgebra)
        let baOpt := (List.range K₁.numVars).findSome? fun x =>
          let dom := canonDom d (K₁.domains.getD x [])
          if 2 ≤ dom.length then
            (tables.binAbsOrCenterTable.lookup dom).map fun B => (x, B)
          else none
        match baOpt with
        | some (x, B) => some (setVarDom K₁ x B)
        | none =>
          -- Step 2b: Type 3 (polynomially complete quotient class)
          let pcOpt := (List.range K₁.numVars).findSome? fun x =>
            let dom := canonDom d (K₁.domains.getD x [])
            if 2 ≤ dom.length then
              (tables.pcClassTable.lookup dom).map fun C => (x, C)
            else none
          match pcOpt with
          | some (x, C) => some (setVarDom K₁ x C)
          | none =>
            -- Step 3: Condition 3 (all-covers subdirectness via recH on K*)
            let K_crit := critDecomposeCSP d r_max tables K₁
            let K_star := uniqueCoverCSP d r_max tables K_crit
            let c3Doms := (List.range K₁.numVars).map fun x =>
              let dom := canonDom d (K₁.domains.getD x [])
              dom.filter fun a =>
                (recH ((K_star.fixVar x a).cycleConsistentClosure d) []).isSome
            let c3Shrank := (List.range K₁.numVars).any fun x =>
              decide ((c3Doms.getD x []).length < (canonDom d (K₁.domains.getD x [])).length)
            if c3Shrank then
              some { K₁ with domains := c3Doms }
            else
              some K₁

/-- Bounded outer domain-shrink loop running `K.numVars * d + 1` iterations of `outerStep`. -/
@[expose] def outerLoop (d r_max : ℕ) (tables : TemplateTables)
    (recM recH : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (K : MultiSortedCSP) : Option MultiSortedCSP :=
  (outerStep d r_max tables recM recH)^[K.numVars * d + 1] (some K)

/-! ### Step 4 affine-frame linear loop -/

/-- Test whether a single residue vector `y` of `q_min` is feasible in `J` via `recM`. -/
@[expose] def framePointPasses
    (recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (q_min : MultiLinearQuot) (J : MultiSortedCSP) (y : List ℕ) : Bool :=
  (recM (restrictToFibre J q_min y) []).isSome

/-- Test whether all `1 + q_min.length` frame points of `B` pass in `J` via `recM`. -/
@[expose] def allFramePass
    (recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (q_min : MultiLinearQuot) (B : MultiPrimeCoset) (J : MultiSortedCSP) : Bool :=
  framePointPasses recM q_min J B.witness &&
    B.blocks.all fun b =>
      (List.range b.coords.length).all fun r =>
        framePointPasses recM q_min J (evalFramePoint B b.prime r 1)

/-- Single greedy-weakening attempt replacing `c` by `critDecomp(c*)` iff some frame point of `B`
still fails in the weakened instance. -/
@[expose] def greedyWeakenStep (d r_max : ℕ) (tables : TemplateTables)
    (recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (q_min : MultiLinearQuot) (B : MultiPrimeCoset) (J : MultiSortedCSP) (c : MultiConstraint) :
    MultiSortedCSP :=
  let cStar := uniqueCoverConstraint d r_max tables J.domains c
  let repl := critDecomposeConstraint d r_max tables J.domains cStar
  let J' : MultiSortedCSP :=
    { J with constraints := (J.constraints.filter (· != c) ++ repl).eraseDups }
  if allFramePass recM q_min B J' then J else J'

/-- One decreasing-`defectCard` pass at defect level `h`. -/
@[expose] def greedyWeakenPass (d r_max : ℕ) (tables : TemplateTables)
    (recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (q_min : MultiLinearQuot) (B : MultiPrimeCoset) (J : MultiSortedCSP) (h : ℕ) :
    MultiSortedCSP :=
  let cands := J.constraints.filter fun c => decide (defectCard d r_max J c = h)
  cands.foldl (greedyWeakenStep d r_max tables recM q_min B) J

/-- Single-pass decreasing-`defectCard` (`d ^ r_max` down to `1`) greedy crucial-for-`B` weakening
on `K_crit`. -/
@[expose] def greedyWeaken (d r_max : ℕ) (tables : TemplateTables)
    (recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (q_min : MultiLinearQuot) (B : MultiPrimeCoset) (K_crit : MultiSortedCSP) : MultiSortedCSP :=
  ((List.range (d ^ r_max)).reverse.map (· + 1)).foldl
    (greedyWeakenPass d r_max tables recM q_min B) K_crit

/-- Post-weakening origin shift: locate a frame point of `B` that fails in `J` and shift the
corresponding block's origin to that frame point so `0 ∉ φ⁻¹(J)`. -/
@[expose] def shiftOriginToFailingFrame
    (recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (q_min : MultiLinearQuot) (B : MultiPrimeCoset) (J : MultiSortedCSP) : MultiPrimeCoset :=
  if !framePointPasses recM q_min J B.witness then
    B
  else
    let found := B.blocks.findSome? fun b =>
      (List.range b.coords.length).findSome? fun r =>
        if !framePointPasses recM q_min J (evalFramePoint B b.prime r 1) then
          some (b.prime, r)
        else none
    match found with
    | none => B
    | some (p, r) => shiftBlockOrigin B p r

/-- Case 4b hyperplane cut: query nonzero axis points `Pi.single r c` (`1 ≤ c < min b.prime d`)
on `B_sh` via `recM`, returning `none` if none pass and otherwise applying `multiPrimePivotCut`
on the unique active prime block. -/
@[expose] def case4bCut (d : ℕ)
    (recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (q_min : MultiLinearQuot) (B_sh : MultiPrimeCoset) (J : MultiSortedCSP) :
    Option MultiPrimeCoset :=
  let firstHit := B_sh.blocks.findSome? fun b =>
    (List.range b.coords.length).findSome? fun r =>
      ((List.range (min b.prime d - 1)).map (· + 1)).findSome? fun c =>
        if framePointPasses recM q_min J (evalFramePoint B_sh b.prime r c) then
          some (b, r)
        else none
  match firstHit with
  | none => none
  | some (b₀, r₀) =>
    let ops := zmodBinOps b₀.prime
    let α := (List.range b₀.coords.length).map fun j =>
      let hit := ((List.range (min b₀.prime d - 1)).map (· + 1)).find? fun c =>
        framePointPasses recM q_min J (evalFramePoint B_sh b₀.prime j c)
      match hit with
      | none => ops.zero
      | some c => ops.inv c
    some (multiPrimePivotCut B_sh b₀.prime r₀ α)

/-- Case 4c active-pin cut (`pinGuard d J x₀ = true`): recursively compute active quotient images
for each distinct `a ∈ D_{x₀}` via `recM` on `J.shrunkSubinstance d x₀ a`, take the blockwise
affine hull, and intersect with `B_sh` via `MultiPrimeCoset.solveLinear`. -/
@[expose] def case4cCut (d : ℕ)
    (recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (q_min : MultiLinearQuot) (B_sh : MultiPrimeCoset) (J : MultiSortedCSP) (x₀ : ℕ) :
    Option MultiPrimeCoset :=
  let activeIdx := (List.range q_min.length).filter fun k =>
    let v := (q_min.getD k default).var
    J.constraints.any fun c => c.scope.any (· == v)
  let activeModuli := activeIdx.map fun k => (q_min.getD k default).prime
  let activeVars := activeIdx.map fun k => (q_min.getD k default).var
  let childCosets := (canonDom d (J.domains.getD x₀ [])).flatMap fun a =>
    let (J_a, remappedVars) := pinChild d J x₀ a activeVars
    let q_a := (List.range activeIdx.length).map fun j =>
      let c := q_min.getD (activeIdx.getD j 0) default
      ⟨remappedVars.getD j 0, c.prime, c.table⟩
    match recM J_a q_a with
    | none => []
    | some C_a => [C_a]
  match multiPrimeAffineHull activeModuli childCosets with
  | none => none
  | some A_W =>
    let liftedBlocks := A_W.blocks.map fun b =>
      ⟨b.prime, b.coords.map fun idx => activeIdx.getD idx 0, b.coset⟩
    MultiPrimeCoset.solveLinear ⟨B_sh.moduli, [], B_sh.blocks ++ liftedBlocks⟩

/-- One iteration of the Step 4 affine-frame loop on `Option (Bool × MultiPrimeCoset)`. -/
@[expose] def linearStep (d r_max : ℕ) (tables : TemplateTables)
    (recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (K_crit : MultiSortedCSP) (q_min : MultiLinearQuot) :
    Option (Bool × MultiPrimeCoset) → Option (Bool × MultiPrimeCoset)
  | none => none
  | some (true, B) => some (true, B)
  | some (false, B) =>
    if allFramePass recM q_min B K_crit then
      some (true, B)
    else
      let J := greedyWeaken d r_max tables recM q_min B K_crit
      let B_sh := shiftOriginToFailingFrame recM q_min B J
      let activeVarOpt := J.constraints.findSome? fun c => c.scope.head?
      let nextB :=
        match activeVarOpt with
        | none => case4bCut d recM q_min B_sh J
        | some x₀ =>
          if pinGuard d J x₀ then
            case4cCut d recM q_min B_sh J x₀
          else
            case4bCut d recM q_min B_sh J
      nextB.map fun B' => (false, B')

/-- Full Step 4 linear loop: initialize `B₀ := solveMultiLinear K_crit q_min`, iterate
`linearStep` up to `q_min.length + 1` times, and project the final `B` onto `q_out`. -/
@[expose] def linearLoop (d r_max : ℕ) (tables : TemplateTables)
    (recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (K_crit : MultiSortedCSP) (q_out : MultiLinearQuot) : Option MultiPrimeCoset :=
  let q_min := buildMinLinearQuot d tables K_crit
  match solveMultiLinear K_crit q_min with
  | none => none
  | some B₀ =>
    let finalState :=
      (linearStep d r_max tables recM K_crit q_min)^[q_min.length + 1] (some (false, B₀))
    match finalState with
    | some (true, B) => multiPrimeLinearProject d K_crit q_min q_out B
    | _ => none

/-! ### Lexicographic `(M, H)` recursive solver and top-level decider -/

/-- Shared non-base step body parameterized by the two lower-rank oracles `recM` (at `(M - 1, d^r)`)
and `recH` (at `(M, H - 1)`). -/
@[expose] def stepBody (d r_max : ℕ) (tables : TemplateTables)
    (recM recH : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (K : MultiSortedCSP) (q : MultiLinearQuot) : Option MultiPrimeCoset :=
  match outerLoop d r_max tables recM recH K with
  | none => none
  | some K_fin =>
    if !K_fin.isLocallyNonempty then none
    else if isAllFull d r_max K_fin then
      solveMultiLinear ⟨K_fin.numVars, K_fin.domains, []⟩ q
    else
      linearLoop d r_max tables recM (critDecomposeCSP d r_max tables K_fin) q

/-- Exact quotient-image solver by lexicographic structural recursion on `(M, H)` (where `M`
bounds `maxDomCard d K` and `H` bounds `Deficit.Bound d H K`). Calls only two lower-rank oracles
`recM := computeLinearImage d r_max tables (M + 1) (max 1 (d ^ r_max))` and
`recH := computeLinearImage d r_max tables (M + 2) H`. -/
@[expose] def computeLinearImage (d r_max : ℕ) (tables : TemplateTables) :
    ℕ → ℕ → MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset
  | 0, _, K, q =>
    if K.isLocallyNonempty && isAllFull d r_max K then
      solveMultiLinear ⟨K.numVars, K.domains, []⟩ q
    else none
  | 1, _, K, q =>
    if K.isLocallyNonempty && isAllFull d r_max K then
      solveMultiLinear ⟨K.numVars, K.domains, []⟩ q
    else none
  | _ + 2, 0, K, q =>
    if K.isLocallyNonempty && isAllFull d r_max K then
      solveMultiLinear ⟨K.numVars, K.domains, []⟩ q
    else none
  | M + 2, H + 1, K, q =>
    if !K.isLocallyNonempty then none
    else if isAllFull d r_max K then
      solveMultiLinear ⟨K.numVars, K.domains, []⟩ q
    else
      stepBody d r_max tables
        (computeLinearImage d r_max tables (M + 1) (max 1 (d ^ r_max)))
        (computeLinearImage d r_max tables (M + 2) H)
        K q

/-- Top-level Boolean satisfiability decider: deduplicate constraint scopes once and invoke
`computeLinearImage d r_max tables d (max 1 (d ^ r_max))` with empty output quotient `[]`. -/
@[expose] def zhukSolve (d r_max : ℕ) (tables : TemplateTables) (I : MultiSortedCSP) : Bool :=
  (computeLinearImage d r_max tables d (max 1 (d ^ r_max)) (dedupScopeCSP I) []).isSome

end Cslib.Complexity.FinCSP.ZhukSolver

end
