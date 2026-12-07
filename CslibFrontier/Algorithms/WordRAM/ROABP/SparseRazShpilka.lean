/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ROABP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Computability.WordRAM.Time
public import CslibFrontier.Computability.WordRAM.Turing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Sparse-Exponent Commutative Raz–Shpilka PIT on the Word RAM

This module formalizes white-box deterministic polynomial identity testing (PIT) for
commutative read-once oblivious algebraic branching programs (`Cslib.Circuits.Arithmetic.roabpProd`)
with binary-encoded sparse exponents over prime fields `ZMod p` on the canonical single-word
`Cslib.WordRAM` (`Program .standard 28`), adapting [Raz and Shpilka][RazShpilka2005] and
[Nisan][Nisan1991NonCommutative], together with Boolean-quotient layer reduction, exact hypercube
`#SAT` contraction, and zero-swell multi-prime Chinese Remainder Theorem (CRT) lowering of
integer-coefficient sparse ROABP identity testing over `ℚ` to `Cslib.Complexity.P` via
[Cook and Reckhow][CookReckhow1973].

## Main definitions

* `Cslib.Algorithms.WordRAM.ROABP.SparseNatCellTerm`,
  `Cslib.Algorithms.WordRAM.ROABP.SparseIntCellTerm`: sparse matrix-layer monomial terms.
* `Cslib.Algorithms.WordRAM.ROABP.ModSparseROABP`,
  `Cslib.Algorithms.WordRAM.ROABP.IntSparseROABP`: modular and integer-coefficient sparse ROABP
  instances with binary encodings `encModSparseROABP` and `encIntSparseROABP`.
* `Cslib.Algorithms.WordRAM.ROABP.boolReduceLayers`,
  `Cslib.Algorithms.WordRAM.ROABP.ModSparseROABP.boolReduce`: multilinear Boolean-quotient
  layer reduction `X^e ↦ X` (`e ≥ 1`).
* `Cslib.Algorithms.WordRAM.ROABP.encodeModSparseROABP`,
  `Cslib.Algorithms.WordRAM.ROABP.FitsModROABPWidth`,
  `Cslib.Algorithms.WordRAM.ROABP.modSparseROABPTime`: single-word WordRAM input layout,
  word-width contract, and explicit instruction bound.
* `Cslib.Algorithms.WordRAM.ROABP.sparseRazShpilkaProgram`: 28-register standard-basis WordRAM
  decider for modular sparse ROABP identity testing.
* `Cslib.Algorithms.WordRAM.ROABP.SparseRatROABPPIT`: integer-coefficient sparse ROABP identity
  testing over `ℚ`.

## Main results

* `Cslib.Algorithms.WordRAM.ROABP.linearIndependent_mul_X_pow_of_notMem`: active-exponent
  linear independence across read-once layers.
* `Cslib.Algorithms.WordRAM.ROABP.forall_boolEval_eq_zero_iff_roabpProd_boolReduce_eq_zero`:
  exact `{0,1}^n` functional vanishing equivalence for `boolReduceLayers` over every field.
* `Cslib.Algorithms.WordRAM.ROABP.sum_boolCube_eval_roabpProd`: exact hypercube sum contraction.
* `Cslib.Algorithms.WordRAM.ROABP.answers_sparseRazShpilkaProgram`: certified WordRAM execution
  of `sparseRazShpilkaProgram` within `modSparseROABPTime` (together with width-obliviousness
  `not_readsWidth_sparseRazShpilkaProgram` and determinism `isRandFree_sparseRazShpilkaProgram`).
* `Cslib.Algorithms.WordRAM.ROABP.sparseRatROABPPIT_mem_P`: deterministic polynomial-time
  membership `SparseRatROABPPIT ∈ Complexity.P encIntSparseROABP`.

## References

* [N. Nisan, *Lower Bounds for Non-Commutative Computation*][Nisan1991NonCommutative]
* [R. Raz and A. Shpilka, *Deterministic polynomial identity testing in non-commutative
  models*][RazShpilka2005]
* [M. A. Forbes and A. Shpilka, *Quasipolynomial-Time Identity Testing of Non-Commutative and
  Read-Once Oblivious Algebraic Branching Programs*][ForbesShpilka2013]
* [S. A. Cook and R. A. Reckhow, *Time bounded random access machines*][CookReckhow1973]
-/

public section

namespace Cslib.Algorithms.WordRAM.ROABP

open Cslib.WordRAM Cslib.Circuits.Arithmetic Cslib.Complexity MvPolynomial
open _root_.Turing.MultiTapeTM

/-! ## Data types and binary encodings -/

/-- A sparse univariate term `coeff * X^exp` in entry `(row, col)` of a modular ROABP layer. -/
structure SparseNatCellTerm where
  /-- Source state index in `0, …, width - 1`. -/
  row : ℕ
  /-- Target state index in `0, …, width - 1`. -/
  col : ℕ
  /-- Exponent of the layer variable (encoded in binary). -/
  exp : ℕ
  /-- Nonnegative residue coefficient (encoded in binary). -/
  coeff : ℕ
  deriving DecidableEq, Repr

/-- Binary tuple encoding of `SparseNatCellTerm`. -/
enc_structure encSparseNatCellTerm : SparseNatCellTerm where
  row : encNat,
  col : encNat,
  exp : encNat,
  coeff : encNat

/-- A sparse univariate term `coeff * X^exp` in entry `(row, col)` of an integer ROABP layer. -/
structure SparseIntCellTerm where
  /-- Source state index in `0, …, width - 1`. -/
  row : ℕ
  /-- Target state index in `0, …, width - 1`. -/
  col : ℕ
  /-- Exponent of the layer variable (encoded in binary). -/
  exp : ℕ
  /-- Signed integer coefficient (encoded in sign-magnitude binary). -/
  coeff : ℤ
  deriving DecidableEq, Repr

/-- Binary tuple encoding of `SparseIntCellTerm`. -/
enc_structure encSparseIntCellTerm : SparseIntCellTerm where
  row : encNat,
  col : encNat,
  exp : encNat,
  coeff : encIntBin

/-- Binary framed encoding of a modular sparse layer. -/
abbrev encSparseNatLayer : List SparseNatCellTerm ↪ List Bool :=
  encList encSparseNatCellTerm

/-- Binary framed encoding of a list of modular sparse layers. -/
abbrev encSparseNatLayerList : List (List SparseNatCellTerm) ↪ List Bool :=
  encList encSparseNatLayer

/-- Binary framed encoding of an integer sparse layer. -/
abbrev encSparseIntLayer : List SparseIntCellTerm ↪ List Bool :=
  encList encSparseIntCellTerm

/-- Binary framed encoding of a list of integer sparse layers. -/
abbrev encSparseIntLayerList : List (List SparseIntCellTerm) ↪ List Bool :=
  encList encSparseIntLayer

/-- Binary framed encoding of a read-once variable order. -/
abbrev encVarOrder : List ℕ ↪ List Bool :=
  encList encNat

/-- A modular sparse-exponent commutative ROABP instance over `ZMod modulus`. -/
structure ModSparseROABP where
  /-- Prime modulus `p`. -/
  modulus : ℕ
  /-- Ambient number of variables `n`. -/
  numVars : ℕ
  /-- Declared matrix width `w`. -/
  width : ℕ
  /-- Source state index `src < width`. -/
  src : ℕ
  /-- Sink state index `snk < width`. -/
  snk : ℕ
  /-- Read-once variable order `order` of length equal to `layers.length`. -/
  order : List ℕ
  /-- Sparse layer matrices aligned with `order`. -/
  layers : List (List SparseNatCellTerm)
  deriving DecidableEq, Repr

/-- Binary tuple encoding of `ModSparseROABP`. -/
enc_structure encModSparseROABP : ModSparseROABP where
  modulus : encNat,
  numVars : encNat,
  width : encNat,
  src : encNat,
  snk : encNat,
  order : encVarOrder,
  layers : encSparseNatLayerList

/-- An integer-coefficient sparse-exponent commutative ROABP instance over `ℚ` (via `ℤ ↪ ℚ`). -/
structure IntSparseROABP where
  /-- Ambient number of variables `n`. -/
  numVars : ℕ
  /-- Declared matrix width `w`. -/
  width : ℕ
  /-- Source state index `src < width`. -/
  src : ℕ
  /-- Sink state index `snk < width`. -/
  snk : ℕ
  /-- Read-once variable order `order` of length equal to `layers.length`. -/
  order : List ℕ
  /-- Sparse integer layer matrices aligned with `order`. -/
  layers : List (List SparseIntCellTerm)
  deriving DecidableEq, Repr

/-- Binary tuple encoding of `IntSparseROABP`. -/
enc_structure encIntSparseROABP : IntSparseROABP where
  numVars : encNat,
  width : encNat,
  src : encNat,
  snk : encNat,
  order : encVarOrder,
  layers : encSparseIntLayerList

/-! ## Semantics, well-formedness, and Boolean quotient -/

/-- Structural well-formedness of a modular sparse ROABP. -/
@[expose] def ModSparseROABP.WellFormed (inst : ModSparseROABP) : Prop :=
  inst.src < inst.width ∧
  inst.snk < inst.width ∧
  inst.order.length = inst.layers.length ∧
  inst.order.Nodup ∧
  (∀ v ∈ inst.order, v < inst.numVars) ∧
  (∀ L ∈ inst.layers, ∀ t ∈ L, t.row < inst.width ∧ t.col < inst.width)

/-- Structural well-formedness of an integer sparse ROABP. -/
@[expose] def IntSparseROABP.WellFormed (inst : IntSparseROABP) : Prop :=
  inst.src < inst.width ∧
  inst.snk < inst.width ∧
  inst.order.length = inst.layers.length ∧
  inst.order.Nodup ∧
  (∀ v ∈ inst.order, v < inst.numVars) ∧
  (∀ L ∈ inst.layers, ∀ t ∈ L, t.row < inst.width ∧ t.col < inst.width)

/-- Evaluate a sparse modular layer list to a `w × w` univariate polynomial matrix over `ZMod p`. -/
@[expose] noncomputable def evalSparseNatLayer (p w : ℕ) (terms : List SparseNatCellTerm) :
    Matrix (Fin w) (Fin w) (Polynomial (ZMod p)) :=
  Matrix.of fun r c =>
    (terms.map fun t =>
      if t.row = r.val ∧ t.col = c.val then
        Polynomial.monomial t.exp (t.coeff : ZMod p)
      else 0).sum

/-- Evaluate a sparse integer layer list to a `w × w` univariate polynomial matrix over `ℤ`. -/
@[expose] noncomputable def evalSparseIntLayer (w : ℕ) (terms : List SparseIntCellTerm) :
    Matrix (Fin w) (Fin w) (Polynomial ℤ) :=
  Matrix.of fun r c =>
    (terms.map fun t =>
      if t.row = r.val ∧ t.col = c.val then
        Polynomial.monomial t.exp t.coeff
      else 0).sum

/-- Multivariate layer matrix for variable `v` in a modular sparse ROABP. -/
@[expose] noncomputable def sparseNatLayerMvMatrix (p n w : ℕ) (v : ℕ)
    (terms : List SparseNatCellTerm) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) (ZMod p)) :=
  if hv : v < n then
    (evalSparseNatLayer p w terms).map
      (Polynomial.aeval (X ⟨v, hv⟩ : MvPolynomial (Fin n) (ZMod p)))
  else 1

/-- Multivariate layer matrix for variable `v` in an integer sparse ROABP. -/
@[expose] noncomputable def sparseIntLayerMvMatrix (n w : ℕ) (v : ℕ)
    (terms : List SparseIntCellTerm) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) ℤ) :=
  if hv : v < n then
    (evalSparseIntLayer w terms).map
      (Polynomial.aeval (X ⟨v, hv⟩ : MvPolynomial (Fin n) ℤ))
  else 1

/-- Multivariate polynomial over `ZMod inst.modulus` denoted by a modular sparse ROABP. -/
@[expose] noncomputable def ModSparseROABP.toMvPolynomial (inst : ModSparseROABP) :
    MvPolynomial (Fin inst.numVars) (ZMod inst.modulus) :=
  if h : inst.src < inst.width ∧ inst.snk < inst.width then
    ((inst.order.zip inst.layers).map fun pair =>
      sparseNatLayerMvMatrix inst.modulus inst.numVars inst.width pair.fst pair.snd).prod
      ⟨inst.src, h.left⟩ ⟨inst.snk, h.right⟩
  else 0

/-- Boolean evaluation of a modular sparse ROABP at `b : Fin inst.numVars → Bool`. -/
@[expose] noncomputable def ModSparseROABP.evalBool (inst : ModSparseROABP)
    (b : Fin inst.numVars → Bool) : ZMod inst.modulus :=
  MvPolynomial.eval (fun i => if b i then (1 : ZMod inst.modulus) else 0) inst.toMvPolynomial

/-- Multivariate polynomial over `ℤ` denoted by an integer sparse ROABP. -/
@[expose] noncomputable def IntSparseROABP.toIntMvPolynomial (inst : IntSparseROABP) :
    MvPolynomial (Fin inst.numVars) ℤ :=
  if h : inst.src < inst.width ∧ inst.snk < inst.width then
    ((inst.order.zip inst.layers).map fun pair =>
      sparseIntLayerMvMatrix inst.numVars inst.width pair.fst pair.snd).prod
      ⟨inst.src, h.left⟩ ⟨inst.snk, h.right⟩
  else 0

/-- Multivariate polynomial over `ℚ` denoted by an integer sparse ROABP. -/
@[expose] noncomputable def IntSparseROABP.toRatMvPolynomial (inst : IntSparseROABP) :
    MvPolynomial (Fin inst.numVars) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) inst.toIntMvPolynomial

/-- Boolean-quotient reduction `X^e ↦ X` (`e ≥ 1`) of a univariate polynomial. -/
@[expose] noncomputable def boolReducePoly {R : Type*} [CommRing R] (p : Polynomial R) :
    Polynomial R :=
  Polynomial.C (p.eval 0) + Polynomial.C (p.eval 1 - p.eval 0) * Polynomial.X

/-- Apply `boolReducePoly` entrywise to every layer matrix of an ROABP. -/
@[expose] noncomputable def boolReduceLayers {R : Type*} [CommRing R] {n w : ℕ}
    (M : Fin n → Matrix (Fin w) (Fin w) (Polynomial R)) :
    Fin n → Matrix (Fin w) (Fin w) (Polynomial R) :=
  fun i => (M i).map boolReducePoly

/-- Reduce a single sparse modular term modulo `X^2 - X`. -/
@[expose] def boolReduceNatTerm (t : SparseNatCellTerm) : SparseNatCellTerm :=
  { t with exp := if t.exp = 0 then 0 else 1 }

/-- Reduce every layer of a modular sparse ROABP modulo `X^2 - X`. -/
@[expose] def ModSparseROABP.boolReduce (inst : ModSparseROABP) : ModSparseROABP :=
  { inst with layers := inst.layers.map (List.map boolReduceNatTerm) }

/-- Reduce an integer sparse ROABP modulo `p`. -/
@[expose] def IntSparseROABP.reduceMod (inst : IntSparseROABP) (p : ℕ) : ModSparseROABP where
  modulus := p
  numVars := inst.numVars
  width := inst.width
  src := inst.src
  snk := inst.snk
  order := inst.order
  layers := inst.layers.map (List.map fun t =>
    { row := t.row, col := t.col, exp := t.exp, coeff := (t.coeff % (p : ℤ)).toNat })

/-- Integer-coefficient sparse ROABP polynomial identity testing language over `ℚ`. -/
@[expose] def SparseRatROABPPIT : Set IntSparseROABP :=
  {inst | inst.WellFormed ∧ inst.toRatMvPolynomial = 0}

/-! ## WordRAM encoding, width contract, and time bound -/

/-- Deduplicated list of states referenced by `src`, `snk`, and all layer terms. -/
@[expose] def ModSparseROABP.activeStates (inst : ModSparseROABP) : List ℕ :=
  (inst.src :: inst.snk ::
    (inst.layers.flatten.flatMap fun t => [t.row, t.col])).eraseDupsBy
      (fun a b => decide (a = b))

/-- Effective active state width `≤ min inst.width (2 + 2 * totalTerms)`. -/
@[expose] def ModSparseROABP.effWidth (inst : ModSparseROABP) : ℕ :=
  inst.activeStates.length

/-- Deduplicated active exponents of a single sparse layer. -/
@[expose] def layerActiveExps (terms : List SparseNatCellTerm) : List ℕ :=
  (terms.map fun t => t.exp).eraseDupsBy (fun a b => decide (a = b))

/-- Maximum number of distinct active exponents across all layers. -/
@[expose] def ModSparseROABP.maxActiveExps (inst : ModSparseROABP) : ℕ :=
  (inst.layers.map fun L => (layerActiveExps L).length).foldl max 0

/-- Total number of sparse terms across all layers. -/
@[expose] def ModSparseROABP.totalTerms (inst : ModSparseROABP) : ℕ :=
  (inst.layers.map List.length).sum

/-- Encode a single layer grouped by active exponent using compressed state indices. -/
@[expose] def encodeGroupedLayer (p : ℕ) (states : List ℕ) (terms : List SparseNatCellTerm) :
    List ℕ :=
  let exps := layerActiveExps terms
  exps.length ::
    (exps.flatMap fun e =>
      let grp := terms.filter fun t => decide (t.exp = e)
      grp.length :: (grp.flatMap fun t =>
        [states.idxOf t.row, states.idxOf t.col, t.coeff % p]))

/-- Single-word WordRAM input encoding of a modular sparse ROABP with exponent grouping and
active-state compression (independent of binary exponent and unused-width magnitudes). -/
@[expose] def encodeModSparseROABP (inst : ModSparseROABP) : List ℕ :=
  let states := inst.activeStates
  [inst.modulus, states.length, states.idxOf inst.src, states.idxOf inst.snk, inst.layers.length] ++
    (inst.layers.flatMap (encodeGroupedLayer inst.modulus states))

/-- Single-word width contract for `sparseRazShpilkaProgram`: every residue product `p^2`,
input word, and `O(effWidth^2)` workspace address fits in an `ω`-bit word. -/
@[expose] def FitsModROABPWidth (inst : ModSparseROABP) (ω : ℕ) : Prop :=
  Fits ω (inst.modulus * inst.modulus + 4 * inst.modulus +
    3 * inst.effWidth * inst.effWidth + 2 * inst.effWidth +
    (encodeModSparseROABP inst).length + 32)

/-- Explicit worst-case WordRAM instruction bound for `sparseRazShpilkaProgram`. -/
@[expose] def modSparseROABPTime (inst : ModSparseROABP) : ℕ :=
  let L := inst.layers.length
  let w := inst.effWidth
  let s := inst.maxActiveExps
  let m := inst.totalTerms
  let lp := Nat.log 2 inst.modulus + 1
  L * (64 * w * w * w * s + 32 * w * w * s + 64 * w * w + 32 * w * lp + 64 * w + 64) +
    32 * m * w + 64 * w * w + 64 * w + 128

/-! ## Algebraic core: active-exponent independence, Boolean quotient, and `#SAT` -/

private theorem coeff_eq_zero_of_mem_supported_of_notMem {F : Type*} [Field F] {n : ℕ}
    {S : Set (Fin n)} {j : Fin n} (hj : j ∉ S) {f : MvPolynomial (Fin n) F}
    (hf : f ∈ supported F S) {μ : Fin n →₀ ℕ} (hμ : μ j ≠ 0) : f.coeff μ = 0 := by
  classical
  by_contra hne
  exact hj (mem_supported.1 hf (Finset.mem_coe.2 ((mem_vars_iff_mem_support j).2
    ⟨μ, mem_support_iff.2 hne, Finsupp.mem_support_iff.2 hμ⟩)))

/-- Active-exponent linear independence across a read-once layer: multiplying linearly independent
polynomials supported away from variable `j` by distinct powers `X j ^ e` preserves linear
independence regardless of exponent magnitudes. -/
theorem linearIndependent_mul_X_pow_of_notMem {F : Type*} [Field F] {n k : ℕ}
    {S : Set (Fin n)} {j : Fin n} (hj : j ∉ S)
    {p : Fin k → MvPolynomial (Fin n) F} (hp_supp : ∀ u, p u ∈ supported F S)
    (hp_ind : LinearIndependent F p) {exps : List ℕ} (hexps : exps.Nodup) :
    LinearIndependent F (fun q : Fin k × Fin exps.length =>
      p (Prod.fst q) * (X j : MvPolynomial (Fin n) F) ^ exps[(Prod.snd q).val]) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  rcases q with ⟨u₀, m₀⟩
  let g : MvPolynomial (Fin n) F := ∑ u : Fin k, c (u, m₀) • p u
  have hg_supp : g ∈ supported F S :=
    Subalgebra.sum_mem _ fun u _ => Subalgebra.smul_mem _ (hp_supp u) _
  have hg_zero : g = 0 := by
    ext μ
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases hμj : μ j = 0
    · let μ' : Fin n →₀ ℕ := μ + Finsupp.single j exps[m₀.val]
      have hμ'_j : μ' j = exps[m₀.val] := by
        simp [μ', hμj]
      have hμ'_erase : μ'.erase j = μ := by
        ext i
        by_cases hij : i = j
        · subst hij
          simp [hμj]
        · simp [μ', Finsupp.erase_ne hij]
      have hcoeff0 : (∑ q : Fin k × Fin exps.length,
          c q • (p q.fst * (X j : MvPolynomial (Fin n) F) ^ exps[q.snd.val])).coeff μ' = 0 := by
        have h1 := congrArg (fun f => f.coeff μ') hc
        simpa only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using h1
      rw [Fintype.sum_prod_type, MvPolynomial.coeff_sum] at hcoeff0
      have hterm (u : Fin k) (m : Fin exps.length) :
          c (u, m) * (p u * (X j : MvPolynomial (Fin n) F) ^ exps[m.val]).coeff μ' =
            if m = m₀ then c (u, m₀) * (p u).coeff μ else 0 := by
        rw [mul_comm (p u),
          show (X j : MvPolynomial (Fin n) F) ^ exps[m.val] =
            Polynomial.aeval (X j : MvPolynomial (Fin n) F)
              ((Polynomial.X : Polynomial F) ^ exps[m.val]) by simp,
          coeff_aeval_X_mul_of_mem_supported hj _ (hp_supp u) μ', hμ'_j, hμ'_erase,
          Polynomial.coeff_X_pow]
        by_cases hm : m = m₀
        · subst hm
          simp
        · have hne : exps[m₀.val] ≠ exps[m.val] := by
            intro heq
            have hidx := (List.Nodup.getElem_inj_iff hexps).1 heq
            exact hm (Fin.ext hidx.symm)
          simp [hm, hne]
      have hsum_eq : (∑ u : Fin k, ∑ m : Fin exps.length,
          (c (u, m) • (p u * (X j : MvPolynomial (Fin n) F) ^ exps[m.val])).coeff μ') =
          g.coeff μ := by
        simp only [g, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_congr rfl fun m _ => hterm u m]
        simp
      have hcoeff0' : (∑ u : Fin k, ∑ m : Fin exps.length,
          (c (u, m) • (p u * (X j : MvPolynomial (Fin n) F) ^ exps[m.val])).coeff μ') = 0 := by
        simpa only [MvPolynomial.coeff_sum] using hcoeff0
      exact hsum_eq.symm.trans hcoeff0'
    · exact coeff_eq_zero_of_mem_supported_of_notMem hj hg_supp hμj
  exact Fintype.linearIndependent_iff.mp hp_ind (fun u => c (u, m₀)) hg_zero u₀

private theorem boolReducePoly_eval_zero {R : Type*} [CommRing R] (p : Polynomial R) :
    (boolReducePoly p).eval 0 = p.eval 0 := by
  simp [boolReducePoly]

private theorem boolReducePoly_eval_one {R : Type*} [CommRing R] (p : Polynomial R) :
    (boolReducePoly p).eval 1 = p.eval 1 := by
  simp [boolReducePoly]

private theorem boolReducePoly_coeff_of_two_le {R : Type*} [CommRing R] (p : Polynomial R)
    {e : ℕ} (he : 2 ≤ e) : (boolReducePoly p).coeff e = 0 := by
  rcases e with _ | _ | e
  · omega
  · omega
  · simp [boolReducePoly, Polynomial.coeff_mul_X]

private theorem eval_roabpProd_boolReduceLayers {F : Type*} [Field F] {n w : ℕ}
    (M : Fin n → Matrix (Fin w) (Fin w) (Polynomial F)) (l : List (Fin n)) (s t : Fin w)
    (b : Fin n → Bool) :
    eval (fun i => if b i then (1 : F) else 0) (roabpProd (boolReduceLayers M) l s t) =
      eval (fun i => if b i then (1 : F) else 0) (roabpProd M l s t) := by
  rw [eval_roabpProd, eval_roabpProd]
  have hlist :
      (l.map fun i => (boolReduceLayers M i).map (Polynomial.eval (if b i then (1 : F) else 0))) =
      (l.map fun i => (M i).map (Polynomial.eval (if b i then (1 : F) else 0))) := by
    refine List.map_congr_left fun i _ => ?_
    ext r c
    simp only [boolReduceLayers, Matrix.map_apply]
    cases b i
    · simpa using boolReducePoly_eval_zero (M i r c)
    · simpa using boolReducePoly_eval_one (M i r c)
  rw [hlist]

private theorem roabpProd_boolReduceLayers_multilinear {F : Type*} [Field F] {n w : ℕ}
    (M : Fin n → Matrix (Fin w) (Fin w) (Polynomial F)) {l : List (Fin n)} (hl : l.Nodup)
    (s t : Fin w) (m : Fin n →₀ ℕ)
    (hm : (roabpProd (boolReduceLayers M) l s t).coeff m ≠ 0) (i : Fin n) : m i ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ m i := by omega
  apply hm
  by_cases hi : i ∈ l
  · by_cases hall : ∀ j ∉ l, m j = 0
    · rw [coeff_roabpProd (boolReduceLayers M) hl m hall s t]
      have hzero_mat : layerCoeff (boolReduceLayers M) i (m i) = 0 := by
        ext r c
        simp only [layerCoeff, boolReduceLayers, Matrix.map_apply, Matrix.zero_apply]
        exact boolReducePoly_coeff_of_two_le (M i r c) h2
      have hmem0 : (0 : Matrix (Fin w) (Fin w) F) ∈
          l.map fun j => layerCoeff (boolReduceLayers M) j (m j) :=
        hzero_mat ▸ List.mem_map_of_mem hi
      rw [List.prod_eq_zero hmem0, Matrix.zero_apply]
    · push Not at hall
      obtain ⟨j, hj, hmj⟩ := hall
      exact coeff_roabpProd_eq_zero (boolReduceLayers M) l hj hmj s t
  · exact coeff_roabpProd_eq_zero (boolReduceLayers M) l hi (by omega) s t

private theorem eq_zero_of_multilinear_forall_boolEval_eq_zero {F : Type*} [Field F] {n : ℕ}
    {f : MvPolynomial (Fin n) F} (hml : ∀ m, f.coeff m ≠ 0 → ∀ i, m i ≤ 1)
    (heval : ∀ b : Fin n → Bool, eval (fun i => if b i then (1 : F) else 0) f = 0) :
    f = 0 := by
  classical
  by_contra hne
  have hsupp : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨m, hm_mem, hm_min⟩ :=
    Finset.exists_min_image f.support (fun d => d.support.card) hsupp
  let b : Fin n → Bool := fun i => decide (m i = 1)
  have hval := heval b
  rw [MvPolynomial.eval_eq'] at hval
  have hterm : ∀ d ∈ f.support, d ≠ m →
      f.coeff d * ∏ i : Fin n, (if b i then (1 : F) else 0) ^ d i = 0 := by
    intro d hd hdm
    have hns : ¬ (d.support ⊆ m.support) := by
      intro hsub
      have heq_supp : d.support = m.support :=
        Finset.eq_of_subset_of_card_le hsub (hm_min d hd)
      apply hdm
      ext i
      by_cases hi : i ∈ d.support
      · have hi' : i ∈ m.support := heq_supp ▸ hi
        have hd1 : d i ≤ 1 := hml d (mem_support_iff.mp hd) i
        have hm1 : m i ≤ 1 := hml m (mem_support_iff.mp hm_mem) i
        have hdpos : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
        have hmpos : m i ≠ 0 := Finsupp.mem_support_iff.mp hi'
        omega
      · have hi' : i ∉ m.support := heq_supp ▸ hi
        rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hi']
    obtain ⟨i, hid, him⟩ := Finset.not_subset.mp hns
    have hmi0 : m i = 0 := Finsupp.notMem_support_iff.mp him
    have hdi0 : d i ≠ 0 := Finsupp.mem_support_iff.mp hid
    have hbi : b i = false := by simp [b, hmi0]
    have hprod0 : ∏ j : Fin n, (if b j then (1 : F) else 0) ^ d j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hbi, zero_pow hdi0])
    rw [hprod0, mul_zero]
  rw [Finset.sum_eq_single m hterm (fun hm => (hm hm_mem).elim)] at hval
  have hprod1 : ∏ i : Fin n, (if b i then (1 : F) else 0) ^ m i = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have hm1 : m i ≤ 1 := hml m (mem_support_iff.mp hm_mem) i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with h0 | h1
    · simp [h0]
    · simp [b, h1]
  rw [hprod1, mul_one] at hval
  exact (mem_support_iff.mp hm_mem) hval

/-- Exact Boolean-quotient equivalence over any field (including `ZMod 2`): an ROABP vanishes
on the Boolean cube `{0,1}^n` if and only if its multilinearized layer reduction is identically
zero as a formal polynomial. -/
theorem forall_boolEval_eq_zero_iff_roabpProd_boolReduce_eq_zero {F : Type*} [Field F]
    {n w : ℕ} (M : Fin n → Matrix (Fin w) (Fin w) (Polynomial F)) (l : List (Fin n))
    (hl : l.Nodup) (s t : Fin w) :
    (∀ b : Fin n → Bool,
      eval (fun i => if b i then (1 : F) else 0) (roabpProd M l s t) = 0) ↔
      roabpProd (boolReduceLayers M) l s t = 0 := by
  constructor
  · intro h
    refine eq_zero_of_multilinear_forall_boolEval_eq_zero
      (roabpProd_boolReduceLayers_multilinear M hl s t) fun b => ?_
    rw [eval_roabpProd_boolReduceLayers]
    exact h b
  · intro h b
    rw [← eval_roabpProd_boolReduceLayers M l s t b, h, map_zero]

private theorem sum_boolSubcube_matrixProd {F : Type*} [Field F] {n w : ℕ}
    (A : Fin n → Bool → Matrix (Fin w) (Fin w) F) :
    ∀ (l : List (Fin n)) (U : Finset (Fin n)), l.Nodup → (hU : ∀ i ∈ l, i ∈ U) →
      (∑ b : {x : Fin n // x ∈ U} → Bool,
        (l.attach.map fun x => A x.val (b ⟨x.val, hU x.val x.property⟩)).prod) =
        (2 : F) ^ (U.card - l.length) • (l.map fun i => A i false + A i true).prod
  | [], U, _, _ => by
    simp only [List.attach_nil, List.map_nil, List.prod_nil, List.length_nil, Nat.sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    ext r c
    simp [nsmul_eq_mul]
  | i :: l', U, hl, hU => by
    classical
    obtain ⟨hil', hl'⟩ := List.nodup_cons.mp hl
    have hiU : i ∈ U := hU i List.mem_cons_self
    let U' : Finset (Fin n) := U.erase i
    have hU' : ∀ j ∈ l', j ∈ U' := fun j hj =>
      Finset.mem_erase.mpr ⟨fun hji => hil' (hji ▸ hj), hU j (List.mem_cons_of_mem i hj)⟩
    let e : ({x : Fin n // x ∈ U} → Bool) ≃ Bool × ({x : Fin n // x ∈ U'} → Bool) :=
      { toFun := fun b =>
          (b ⟨i, hiU⟩, fun x => b ⟨x.val, Finset.mem_of_mem_erase x.property⟩)
        invFun := fun p x =>
          if hx : x.val = i then p.fst
          else p.snd ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩
        left_inv := fun b => by
          funext x
          by_cases hx : x.val = i
          · simp only [hx, ↓reduceDIte]
            congr 1
            exact Subtype.ext hx.symm
          · simp [hx]
        right_inv := fun p => by
          ext
          · simp
          · rename_i x
            have hne : x.val ≠ i := (Finset.mem_erase.mp x.property).left
            simp [hne] }
    have hcard : U.card - (i :: l').length = U'.card - l'.length := by
      have hcu : U'.card + 1 = U.card := by
        simpa [U'] using Finset.card_erase_add_one hiU
      simp only [List.length_cons]
      omega
    have hsum :
        (∑ b : {x : Fin n // x ∈ U} → Bool,
          ((i :: l').attach.map fun x => A x.val (b ⟨x.val, hU x.val x.property⟩)).prod) =
        ∑ p : Bool × ({x : Fin n // x ∈ U'} → Bool),
          A i p.fst *
            (l'.attach.map fun x => A x.val (p.snd ⟨x.val, hU' x.val x.property⟩)).prod := by
      refine Fintype.sum_equiv e _ _ fun b => ?_
      rw [List.attach_cons, List.map_cons, List.prod_cons, List.map_map]
      rfl
    rw [hsum, Fintype.sum_prod_type]
    have hfactor :
        (∑ x : Bool, ∑ b' : {y : Fin n // y ∈ U'} → Bool,
          A i x * (l'.attach.map fun y => A y.val (b' ⟨y.val, hU' y.val y.property⟩)).prod) =
        (∑ x : Bool, A i x) *
          (∑ b' : {y : Fin n // y ∈ U'} → Bool,
            (l'.attach.map fun y => A y.val (b' ⟨y.val, hU' y.val y.property⟩)).prod) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
    rw [hfactor, sum_boolSubcube_matrixProd A l' U' hl' hU', hcard]
    have hbool : (∑ x : Bool, A i x) = A i false + A i true := by
      simp [add_comm]
    rw [hbool, List.map_cons, List.prod_cons, Matrix.mul_smul]

/-- Exact hypercube `#SAT` sum contraction for a read-once oblivious ABP over any field. -/
theorem sum_boolCube_eval_roabpProd {F : Type*} [Field F] {n w : ℕ}
    (M : Fin n → Matrix (Fin w) (Fin w) (Polynomial F)) (l : List (Fin n))
    (hl : l.Nodup) (s t : Fin w) :
    (∑ b : Fin n → Bool,
      eval (fun i => if b i then (1 : F) else 0) (roabpProd M l s t)) =
      (2 : F) ^ (n - l.length) *
        ((l.map fun i => (M i).map (fun p => p.eval 0 + p.eval 1)).prod s t) := by
  let A : Fin n → Bool → Matrix (Fin w) (Fin w) F :=
    fun i x => (M i).map (Polynomial.eval (if x then (1 : F) else 0))
  have hEval (b : Fin n → Bool) :
      eval (fun i => if b i then (1 : F) else 0) (roabpProd M l s t) =
        (l.map fun i => A i (b i)).prod s t :=
    eval_roabpProd M l (fun i => if b i then (1 : F) else 0) s t
  simp_rw [hEval]
  rw [← Matrix.sum_apply]
  let e : (Fin n → Bool) ≃ ({x : Fin n // x ∈ (Finset.univ : Finset (Fin n))} → Bool) :=
    { toFun := fun b x => b x.val
      invFun := fun b i => b ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum :
      (∑ b : Fin n → Bool, (l.map fun i => A i (b i)).prod) =
      ∑ b : {x : Fin n // x ∈ (Finset.univ : Finset (Fin n))} → Bool,
        (l.attach.map fun x => A x.val (b ⟨x.val, Finset.mem_univ x.val⟩)).prod := by
    refine Fintype.sum_equiv e _ _ fun b => ?_
    congr 1
    refine List.ext_getElem (by simp) fun k hk1 hk2 => by simp [e]
  rw [hsum, sum_boolSubcube_matrixProd A l Finset.univ hl (fun i _ => Finset.mem_univ i)]
  simp only [Finset.card_univ, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul]
  have hlist :
      (l.map fun i => A i false + A i true) =
      (l.map fun i => (M i).map (fun p => p.eval 0 + p.eval 1)) := by
    refine List.map_congr_left fun i _ => ?_
    ext r c
    simp [A]
  rw [hlist]

/-! ## Bridge between `ModSparseROABP` and `roabpProd` -/

private theorem evalSparseNatLayer_boolReduce (p w : ℕ) (terms : List SparseNatCellTerm) :
    evalSparseNatLayer p w (terms.map boolReduceNatTerm) =
      (evalSparseNatLayer p w terms).map boolReducePoly := by
  have hadd : ∀ a b : Polynomial (ZMod p),
      boolReducePoly (a + b) = boolReducePoly a + boolReducePoly b := by
    intro a b
    simp only [boolReducePoly, Polynomial.eval_add, map_add, map_sub]
    ring
  induction terms with
  | nil =>
    refine Matrix.ext fun r c => ?_
    simp [evalSparseNatLayer, boolReducePoly]
  | cons t ts ih =>
    refine Matrix.ext fun r c => ?_
    have ihrc := congrFun (congrFun ih r) c
    simp only [evalSparseNatLayer, Matrix.of_apply, Matrix.map_apply, List.map_cons,
      List.sum_cons, boolReduceNatTerm] at ihrc ⊢
    rw [ihrc, hadd]
    congr 1
    by_cases hrc : t.row = r.val ∧ t.col = c.val
    · simp only [hrc, and_self, ↓reduceIte]
      by_cases he : t.exp = 0
      · simp [he, boolReducePoly]
      · simp only [he, ↓reduceIte, boolReducePoly, Polynomial.eval_monomial, zero_pow he,
          mul_zero, one_pow, mul_one, sub_zero, map_zero, zero_add]
        simpa only [pow_one] using (Polynomial.C_mul_X_pow_eq_monomial (n := 1)
          (a := (t.coeff : ZMod p))).symm
    · simp [hrc, boolReducePoly]

private noncomputable def modSparseToLayers (inst : ModSparseROABP) :
    Fin inst.numVars → Matrix (Fin inst.width) (Fin inst.width) (Polynomial (ZMod inst.modulus)) :=
  fun i =>
    if i.val ∈ inst.order then
      evalSparseNatLayer inst.modulus inst.width (inst.layers.getD (inst.order.idxOf i.val) [])
    else 1

private def modSparseVarOrder (inst : ModSparseROABP) (hwf : inst.WellFormed) :
    List (Fin inst.numVars) :=
  inst.order.attach.map fun x => ⟨x.val, hwf.2.2.2.2.1 x.val x.property⟩

private theorem modSparseVarOrder_nodup (inst : ModSparseROABP) (hwf : inst.WellFormed) :
    (modSparseVarOrder inst hwf).Nodup := by
  unfold modSparseVarOrder
  have h1 : inst.order.attach.Nodup := List.nodup_attach.mpr hwf.2.2.2.1
  refine List.Nodup.map ?_ h1
  intro a b hab
  exact Subtype.ext (congrArg Fin.val hab)

private theorem getElem_order_specs {α : Type*} {numVars : ℕ} {order : List ℕ} {layers : List α}
    (hlen : order.length = layers.length) (hnodup : order.Nodup)
    (hvars : ∀ v ∈ order, v < numVars) {k : ℕ} (hk : k < order.length) :
    k < layers.length ∧ order[k] < numVars ∧ order[k] ∈ order ∧ order.idxOf order[k] = k :=
  ⟨hlen ▸ hk, hvars _ (List.getElem_mem hk), List.getElem_mem hk,
    List.Nodup.idxOf_getElem hnodup k hk⟩

private theorem list_zip_map_eq_attach_map {α β : Type*} {numVars : ℕ}
    {order : List ℕ} {layers : List α} (hlen : order.length = layers.length)
    (hvars : ∀ v ∈ order, v < numVars)
    (f : ℕ × α → β) (g : Fin numVars → β)
    (hstep : ∀ k (hk : k < order.length),
      f (order[k], layers[k]'(hlen ▸ hk)) = g ⟨order[k], hvars _ (List.getElem_mem hk)⟩) :
    (order.zip layers).map f =
      (order.attach.map fun x => ⟨x.val, hvars x.val x.property⟩).map g := by
  have hlen1 : (order.zip layers).length = order.length := by
    rw [List.length_zip, hlen, Nat.min_self]
  refine List.ext_getElem (by simp [hlen1]) fun k hk1 _ => ?_
  have hk : k < order.length := by simpa [hlen1] using hk1
  simp only [List.getElem_map, List.getElem_zip, List.getElem_attach]
  exact hstep k hk

private theorem toMvPolynomial_eq_roabpProd (inst : ModSparseROABP)
    (hprime : inst.modulus.Prime) (hwf : inst.WellFormed) :
    haveI : Fact inst.modulus.Prime := ⟨hprime⟩
    inst.toMvPolynomial =
      roabpProd (modSparseToLayers inst) (modSparseVarOrder inst hwf)
        ⟨inst.src, hwf.1⟩ ⟨inst.snk, hwf.2.1⟩ := by
  have : Fact inst.modulus.Prime := ⟨hprime⟩
  simp only [ModSparseROABP.toMvPolynomial, hwf.1, hwf.2.1, and_self, ↓reduceDIte, roabpProd,
    modSparseVarOrder]
  rw [list_zip_map_eq_attach_map hwf.2.2.1 hwf.2.2.2.2.1
    (fun pair => sparseNatLayerMvMatrix inst.modulus inst.numVars inst.width pair.fst pair.snd)
    (fun i => (modSparseToLayers inst i).map
      (Polynomial.aeval (X i : MvPolynomial (Fin inst.numVars) (ZMod inst.modulus))))
    fun k hk => by
      obtain ⟨hkL, hv, hmem, hidx⟩ := getElem_order_specs hwf.2.2.1 hwf.2.2.2.1 hwf.2.2.2.2.1 hk
      simp only [sparseNatLayerMvMatrix, hv, ↓reduceDIte, modSparseToLayers, hmem, ↓reduceIte,
        hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL, Option.getD_some]]

private theorem modSparseToLayers_boolReduce (inst : ModSparseROABP) :
    modSparseToLayers inst.boolReduce = boolReduceLayers (modSparseToLayers inst) := by
  funext i
  dsimp only [modSparseToLayers, ModSparseROABP.boolReduce, boolReduceLayers]
  by_cases h : i.val ∈ inst.order
  · simp only [h, ↓reduceIte]
    by_cases hk : inst.order.idxOf i.val < inst.layers.length
    · have hk' : inst.order.idxOf i.val <
          (inst.layers.map (List.map boolReduceNatTerm)).length := by
        simpa using hk
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem hk', Option.getD_some, List.getElem_map]
      exact evalSparseNatLayer_boolReduce inst.modulus inst.width
        inst.layers[inst.order.idxOf i.val]
    · have hk' : ¬ inst.order.idxOf i.val <
          (inst.layers.map (List.map boolReduceNatTerm)).length := by
        simpa using hk
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk),
        List.getElem?_eq_none (Nat.le_of_not_lt hk'), Option.getD_none]
      have hnil := evalSparseNatLayer_boolReduce inst.modulus inst.width []
      rw [List.map_nil] at hnil
      exact hnil
  · simp only [h, ↓reduceIte]
    refine Matrix.ext fun r c => ?_
    change (1 : Matrix (Fin inst.width) (Fin inst.width) (Polynomial (ZMod inst.modulus))) r c =
      boolReducePoly
        ((1 : Matrix (Fin inst.width) (Fin inst.width) (Polynomial (ZMod inst.modulus))) r c)
    rw [Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc
      simp [boolReducePoly]
    · simp [hrc, boolReducePoly]

/-- `ModSparseROABP.boolReduce` preserves structural well-formedness. -/
theorem ModSparseROABP.WellFormed.boolReduce {inst : ModSparseROABP} (hwf : inst.WellFormed) :
    inst.boolReduce.WellFormed := by
  obtain ⟨hsrc, hsnk, hlen, hnodup, hvars, hterms⟩ := hwf
  refine ⟨hsrc, hsnk, by simpa [ModSparseROABP.boolReduce] using hlen, hnodup, hvars, ?_⟩
  intro L hL t ht
  simp only [ModSparseROABP.boolReduce, List.mem_map] at hL
  obtain ⟨L₀, hL₀, rfl⟩ := hL
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
  exact hterms L₀ hL₀ t₀ ht₀

/-- Exact Boolean-cube vanishing equivalence for `ModSparseROABP.boolReduce` over prime moduli. -/
theorem ModSparseROABP.forall_evalBool_eq_zero_iff_boolReduce_toMvPolynomial_eq_zero
    (inst : ModSparseROABP) (hprime : inst.modulus.Prime) (hwf : inst.WellFormed) :
    (∀ b : Fin inst.numVars → Bool, inst.evalBool b = 0) ↔
      inst.boolReduce.toMvPolynomial = 0 := by
  have : Fact inst.modulus.Prime := ⟨hprime⟩
  have h1 := toMvPolynomial_eq_roabpProd inst hprime hwf
  have h2 := toMvPolynomial_eq_roabpProd inst.boolReduce hprime hwf.boolReduce
  have horder : modSparseVarOrder inst.boolReduce hwf.boolReduce = modSparseVarOrder inst hwf := rfl
  simp only [ModSparseROABP.evalBool, h1, h2, horder, modSparseToLayers_boolReduce]
  exact forall_boolEval_eq_zero_iff_roabpProd_boolReduce_eq_zero
    (modSparseToLayers inst) (modSparseVarOrder inst hwf)
    (modSparseVarOrder_nodup inst hwf) ⟨inst.src, hwf.1⟩ ⟨inst.snk, hwf.2.1⟩

/-! ## State compression for binary-encoded widths -/

private theorem prod_compress_matrices {R : Type*} [CommRing R] {w w' : ℕ}
    (f : Fin w' ↪ Fin w) :
    ∀ (As : List (Matrix (Fin w) (Fin w) R)),
      (∀ A ∈ As, ∀ i j : Fin w, A i j ≠ 0 → i ∈ Set.range f ∧ j ∈ Set.range f) →
      ∀ (a b : Fin w'),
        (As.map fun A => Matrix.of fun x y : Fin w' => A (f x) (f y)).prod a b =
          As.prod (f a) (f b)
  | [], _, a, b => by
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    by_cases h : a = b
    · subst h; simp
    · have hf : f a ≠ f b := fun heq => h (f.injective heq)
      simp [h, hf]
  | A :: Bs, hA, a, b => by
    classical
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Matrix.of_apply]
    have hBs : ∀ B ∈ Bs, ∀ i j : Fin w, B i j ≠ 0 → i ∈ Set.range f ∧ j ∈ Set.range f :=
      fun B hB => hA B (List.mem_cons_of_mem A hB)
    have hih := fun x : Fin w' => prod_compress_matrices f Bs hBs x b
    simp_rw [hih]
    rw [← Finset.sum_image (f := fun x : Fin w => A (f a) x * Bs.prod x (f b))
      (g := fun x : Fin w' => f x) (by intro x _ y _ hxy; exact f.injective hxy)]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    have hnot : x ∉ Set.range f := by
      rintro ⟨y, rfl⟩
      exact hx (Finset.mem_image_of_mem f (Finset.mem_univ y))
    have hAx : A (f a) x = 0 := by
      by_contra hne
      exact hnot (hA A List.mem_cons_self (f a) x hne).right
    rw [hAx, zero_mul]

/-- A state-compressed, residue-reduced sparse term within a single active-exponent group. -/
private structure GroupedCellTerm where
  /-- Compressed source state index `< effWidth`. -/
  row : ℕ
  /-- Compressed target state index `< effWidth`. -/
  col : ℕ
  /-- Reduced residue coefficient `< modulus`. -/
  coeff : ℕ
  deriving DecidableEq, Repr

/-- Compressed layer list of grouped terms by distinct active exponent. -/
private def groupedLayerTerms (p : ℕ) (states : List ℕ) (terms : List SparseNatCellTerm) :
    List (List GroupedCellTerm) :=
  (layerActiveExps terms).map fun e =>
    (terms.filter fun t => decide (t.exp = e)).map fun t =>
      { row := states.idxOf t.row, col := states.idxOf t.col, coeff := t.coeff % p }

/-! ## Pure functional model of online-echelon sparse Raz–Shpilka -/

/-- Binary modular exponentiation `res * base ^ exp % p` matching the WordRAM loop. -/
private def modPowAux (p : ℕ) (base exp res : ℕ) : ℕ :=
  if exp = 0 then res
  else
    let res' := if exp &&& 1 = 1 then (res * base) % p else res
    modPowAux p ((base * base) % p) (exp >>> 1) res'
termination_by exp
decreasing_by
  simp only [Nat.shiftRight_eq_div_pow, pow_one]
  omega

private theorem modPowAux_eq {p : ℕ} (hp : 1 < p) :
    ∀ (exp base res : ℕ), res < p →
      modPowAux p base exp res = (res * base ^ exp) % p := by
  intro exp
  induction exp using Nat.strong_induction_on with
  | _ exp ih =>
    intro base res hres
    rw [modPowAux]
    by_cases h0 : exp = 0
    · subst h0
      simpa using (Nat.mod_eq_of_lt hres).symm
    · simp only [h0, ↓reduceIte]
      have hhalf : exp >>> 1 < exp := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have hbit : exp &&& 1 = exp % 2 := by
        rw [Nat.and_one_is_mod]
      have hdiv : exp >>> 1 = exp / 2 := by
        simp [Nat.shiftRight_eq_div_pow]
      set res' := if exp &&& 1 = 1 then (res * base) % p else res
      have hres' : res' < p := by
        dsimp only [res']
        split_ifs
        · exact Nat.mod_lt _ (by omega)
        · exact hres
      change modPowAux p (base * base % p) (exp >>> 1) res' = res * base ^ exp % p
      rw [ih (exp >>> 1) hhalf ((base * base) % p) res' hres']
      rw [← ZMod.natCast_eq_natCast_iff']
      have hmod2 : exp % 2 = 0 ∨ exp % 2 = 1 := Nat.mod_two_eq_zero_or_one exp
      have hexp : exp = 2 * (exp / 2) + exp % 2 := (Nat.div_add_mod exp 2).symm
      dsimp only [res']
      rw [hbit, hdiv]
      rcases hmod2 with he | ho
      · simp only [he, Nat.zero_ne_one, ↓reduceIte, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow]
        conv_rhs => rw [hexp, he, add_zero, mul_comm 2, pow_mul, sq]
        ring
      · simp only [ho, ↓reduceIte, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow]
        conv_rhs => rw [hexp, ho, pow_succ, mul_comm 2, pow_mul, sq]
        ring

private theorem modPowAux_lt {p : ℕ} (hp : 1 < p) (base exp res : ℕ) (hres : res < p) :
    modPowAux p base exp res < p := by
  rw [modPowAux_eq hp exp base res hres]
  exact Nat.mod_lt _ (by omega)

private theorem zmod_mul_modPowAux_eq_one {p a : ℕ} (hprime : p.Prime)
    (ha0 : 0 < a) (hap : a < p) :
    (a : ZMod p) * ((modPowAux p a (p - 2) 1 : ℕ) : ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hprime⟩
  have hp1 : 1 < p := hprime.one_lt
  rw [modPowAux_eq hp1 (p - 2) a 1 hp1, one_mul, ZMod.natCast_mod, Nat.cast_pow]
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h
    exact (Nat.le_of_dvd ha0 hdvd).not_gt hap
  rw [← pow_succ', show p - 2 + 1 = p - 1 by have := hprime.two_le; omega]
  simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one (a : ZMod p) ha_ne

/-- One pivot-elimination step reducing `row` by pivot row `c` of `(has, U)`. -/
private def reduceRowStep (p w : ℕ) (has : Fin w → ℕ) (U : Matrix (Fin w) (Fin w) ℕ)
    (row : Fin w → ℕ) (c : Fin w) : Fin w → ℕ :=
  if has c = 1 then
    let factor := row c
    let negF := (p - factor) % p
    fun j => (row j + negF * U c j) % p
  else row

/-- Reduce a row vector against all existing pivot rows in `(has, U)` in column order. -/
private def reduceRowNat (p w : ℕ) (has : Fin w → ℕ) (U : Matrix (Fin w) (Fin w) ℕ)
    (row : Fin w → ℕ) : Fin w → ℕ :=
  (List.finRange w).foldl (reduceRowStep p w has U) row

/-- First nonzero coordinate of `row`, if any. -/
private def firstNonzero? (w : ℕ) (row : Fin w → ℕ) : Option (Fin w) :=
  (List.finRange w).find? fun c => decide (row c ≠ 0)

/-- Insert one row into the online row-echelon basis `(has, U)` modulo `p`. -/
private def insertRowNat (p w : ℕ) (state : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ)
    (row : Fin w → ℕ) : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ :=
  let r := reduceRowNat p w state.fst state.snd row
  match firstNonzero? w r with
  | none => state
  | some piv =>
    let inv := modPowAux p (r piv) (p - 2) 1
    let has' := Function.update state.fst piv 1
    let U' := Matrix.of fun i j => if i = piv then (r j * inv) % p else state.snd i j
    (has', U')

/-- Accumulate `W = currU * C_{r, g} (mod p)` from the grouped sparse terms of one
exponent group. -/
private def accumGroupNat (p w : ℕ) (currU : Matrix (Fin w) (Fin w) ℕ)
    (terms : List GroupedCellTerm) : Matrix (Fin w) (Fin w) ℕ :=
  terms.foldl (fun W t =>
    Matrix.of fun u j =>
      if t.col = j.val then
        if hrow : t.row < w then
          (W u j + (currU u ⟨t.row, hrow⟩ * t.coeff) % p) % p
        else W u j
      else W u j) 0

/-- Process one exponent group of a layer: form `W` and insert all `w` rows into `nextState`. -/
private def processGroupNat (p w : ℕ) (currU : Matrix (Fin w) (Fin w) ℕ)
    (nextState : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ)
    (terms : List GroupedCellTerm) : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ :=
  let W := accumGroupNat p w currU terms
  (List.finRange w).foldl (fun st u => insertRowNat p w st (fun j => W u j)) nextState

/-- Process one complete layer by folding `processGroupNat` over its exponent groups. -/
private def processLayerNat (p w : ℕ) (currState : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ)
    (groups : List (List GroupedCellTerm)) : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ :=
  groups.foldl (processGroupNat p w currState.snd) (fun _ => 0, 0)

/-- Initial echelon basis for `e_src`: pivot at `src` with row `e_src`. -/
private def initStateNat (w src : ℕ) : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ :=
  (fun c => if c.val = src then 1 else 0,
   Matrix.of fun i j => if i.val = src ∧ j.val = src then 1 else 0)

/-- Pure functional mirror of `sparseRazShpilkaProgram`: returns `true` iff every entry of column
`snk` in the final compressed basis matrix is zero. -/
def sparseRazShpilkaDecide (inst : ModSparseROABP) : Bool :=
  let states := inst.activeStates
  let w := states.length
  let src' := states.idxOf inst.src
  let snk' := states.idxOf inst.snk
  let groupsList := inst.layers.map (groupedLayerTerms inst.modulus states)
  let finalState := groupsList.foldl (processLayerNat inst.modulus w) (initStateNat w src')
  (List.finRange w).all fun u =>
    if hsnk : snk' < w then decide (finalState.snd u ⟨snk', hsnk⟩ = 0) else true

/-! ## Correctness of the online-echelon sparse Raz–Shpilka algorithm -/

/-- Structural echelon-basis invariant over `ZMod p` for a state `(has, U)`. -/
private structure EchelonShape (p w : ℕ) (has : Fin w → ℕ) (U : Matrix (Fin w) (Fin w) ℕ) :
    Prop where
  has_le : ∀ c, has c ≤ 1
  U_lt : ∀ i j, U i j < p
  diag_one : ∀ c, has c = 1 → U c c = 1
  lower_zero : ∀ c, has c = 1 → ∀ j : Fin w, j.val < c.val → U c j = 0
  inactive_zero : ∀ c, has c = 0 → ∀ j : Fin w, U c j = 0

private theorem reduceRowStep_lt {p w : ℕ} (hp : 0 < p) {has : Fin w → ℕ}
    {U : Matrix (Fin w) (Fin w) ℕ} {row : Fin w → ℕ} (hrow : ∀ j, row j < p) (c : Fin w) :
    ∀ j, reduceRowStep p w has U row c j < p := by
  intro j
  unfold reduceRowStep
  split_ifs
  · exact Nat.mod_lt _ hp
  · exact hrow j

private theorem foldl_reduceRowStep_spec {p w : ℕ} (hp : 1 < p) {has : Fin w → ℕ}
    {U : Matrix (Fin w) (Fin w) ℕ} (hsh : EchelonShape p w has U)
    {row : Fin w → ℕ} (hrow : ∀ j, row j < p) :
    ∀ (k : ℕ), k ≤ w →
      let r := ((List.finRange w).take k).foldl (reduceRowStep p w has U) row
      (∀ j, r j < p) ∧
      (∀ c : Fin w, c.val < k → has c = 1 → r c = 0) ∧
      ∃ lam : Fin w → ZMod p,
        (∀ c, (c.val ≥ k ∨ has c = 0) → lam c = 0) ∧
        ∀ j : Fin w, (row j : ZMod p) =
          (r j : ZMod p) + ∑ c : Fin w, lam c * (U c j : ZMod p) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨hrow, fun c hc => absurd hc (Nat.not_lt_zero _), fun _ => 0, fun _ _ => rfl, ?_⟩
    intro j
    simp
  | succ k ih =>
    intro hk
    have hklt : k < w := by omega
    obtain ⟨hr_lt, hr_zero, lam, hlam_supp, hlam_eq⟩ := ih (Nat.le_of_succ_le hk)
    let c₀ : Fin w := ⟨k, hklt⟩
    have htake : (List.finRange w).take (k + 1) = (List.finRange w).take k ++ [c₀] := by
      rw [List.take_succ_eq_append_getElem (by simp [hklt])]
      simp [c₀]
    set r₀ := ((List.finRange w).take k).foldl (reduceRowStep p w has U) row
    have hr1 : ((List.finRange w).take (k + 1)).foldl (reduceRowStep p w has U) row =
        reduceRowStep p w has U r₀ c₀ := by
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hr1]
    refine ⟨reduceRowStep_lt (by omega) hr_lt c₀, ?_, ?_⟩
    · intro c hc hhas
      unfold reduceRowStep
      split_ifs with hc0
      · by_cases hcc : c = c₀
        · subst hcc
          dsimp only
          have h1 : U c₀ c₀ = 1 := hsh.diag_one c₀ hc0
          have hlt : r₀ c₀ < p := hr_lt c₀
          rw [h1, mul_one]
          by_cases hrz : r₀ c₀ = 0
          · simp [hrz]
          · have hmod : (p - r₀ c₀) % p = p - r₀ c₀ := Nat.mod_eq_of_lt (by omega)
            rw [hmod, show r₀ c₀ + (p - r₀ c₀) = p by omega, Nat.mod_self]
        · have hclt : c.val < k := by
            have : c.val ≠ k := fun h => hcc (Fin.ext h)
            omega
          have hrc0 : r₀ c = 0 := hr_zero c hclt hhas
          have hUc : U c₀ c = 0 := hsh.lower_zero c₀ hc0 c hclt
          simp [hrc0, hUc]
      · have hclt : c.val < k := by
          have : c.val ≠ k := fun h => hc0 (by convert hhas; exact Fin.ext h.symm)
          omega
        exact hr_zero c hclt hhas
    · by_cases hc0 : has c₀ = 1
      · refine ⟨Function.update lam c₀ (r₀ c₀ : ZMod p), ?_, ?_⟩
        · intro c hc
          by_cases hcc : c = c₀
          · subst hcc
            rcases hc with hge | hz
            · exact absurd (Nat.lt_succ_self k) (Nat.not_lt.mpr hge)
            · omega
          · rw [Function.update_of_ne hcc]
            apply hlam_supp
            rcases hc with hge | hz
            · exact Or.inl (by omega)
            · exact Or.inr hz
        · intro j
          rw [hlam_eq j]
          have hstep : (reduceRowStep p w has U r₀ c₀ j : ZMod p) =
              (r₀ j : ZMod p) - (r₀ c₀ : ZMod p) * (U c₀ j : ZMod p) := by
            simp only [reduceRowStep, hc0, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
            rw [Nat.cast_sub (hr_lt c₀).le, ZMod.natCast_self, zero_sub]
            ring
          rw [hstep]
          have hsum_upd :
              (∑ c : Fin w, Function.update lam c₀ (r₀ c₀ : ZMod p) c * (U c j : ZMod p)) =
              (r₀ c₀ : ZMod p) * (U c₀ j : ZMod p) + ∑ c : Fin w, lam c * (U c j : ZMod p) := by
            have hlam0 : lam c₀ = 0 := hlam_supp c₀ (Or.inl le_rfl)
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), Function.update_self]
            conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), hlam0, zero_mul,
              zero_add]
            congr 1
            refine Finset.sum_congr rfl fun c hc => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
          rw [hsum_upd]
          ring
      · refine ⟨lam, ?_, ?_⟩
        · intro c hc
          apply hlam_supp
          rcases hc with hge | hz
          · by_cases hcc : c = c₀
            · subst hcc; exact Or.inl le_rfl
            · exact Or.inl (by omega)
          · exact Or.inr hz
        · intro j
          simp only [reduceRowStep, hc0, ↓reduceIte]
          exact hlam_eq j

private theorem reduceRowNat_spec {p w : ℕ} (hp : 1 < p) {has : Fin w → ℕ}
    {U : Matrix (Fin w) (Fin w) ℕ} (hsh : EchelonShape p w has U)
    {row : Fin w → ℕ} (hrow : ∀ j, row j < p) :
    let r := reduceRowNat p w has U row
    (∀ j, r j < p) ∧
    (∀ c : Fin w, has c = 1 → r c = 0) ∧
    ∃ lam : Fin w → ZMod p,
      (∀ c, has c = 0 → lam c = 0) ∧
      ∀ j : Fin w, (row j : ZMod p) =
        (r j : ZMod p) + ∑ c : Fin w, lam c * (U c j : ZMod p) := by
  have h := foldl_reduceRowStep_spec hp hsh hrow w le_rfl
  have htake : (List.finRange w).take w = List.finRange w := by simp
  dsimp only at h
  rw [htake] at h
  obtain ⟨h1, h2, lam, h3, h4⟩ := h
  exact ⟨h1, fun c hc => h2 c c.isLt hc, lam, fun c hc => h3 c (Or.inr hc), h4⟩

private theorem firstNonzero?_eq_none_iff {w : ℕ} (r : Fin w → ℕ) :
    firstNonzero? w r = none ↔ ∀ j : Fin w, r j = 0 := by
  simp only [firstNonzero?, List.find?_eq_none, List.mem_finRange, true_implies,
    decide_eq_true_eq, not_not]

private theorem firstNonzero?_eq_some_spec {w : ℕ} {r : Fin w → ℕ} {piv : Fin w}
    (h : firstNonzero? w r = some piv) :
    r piv ≠ 0 ∧ ∀ j : Fin w, j.val < piv.val → r j = 0 := by
  unfold firstNonzero? at h
  obtain ⟨h1, pfx, sfx, heq, hfalse⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨of_decide_eq_true h1, fun j hj => ?_⟩
  by_contra hne
  have hjmem : j ∈ pfx := by
    have hjfin : j ∈ List.finRange w := List.mem_finRange j
    rw [heq] at hjfin
    simp only [List.mem_append, List.mem_cons] at hjfin
    rcases hjfin with hjp | rfl | hjs
    · exact hjp
    · omega
    · have hpfx_len : pfx.length = piv.val := by
        have hlt : pfx.length < (List.finRange w).length := by rw [heq]; simp
        have hget' : (List.finRange w)[pfx.length]'hlt = piv := by
          simp [heq]
        simp only [List.getElem_finRange] at hget'
        exact congrArg Fin.val hget'
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hjs
      have hlt2 : pfx.length + 1 + idx < (List.finRange w).length := by rw [heq]; simp; omega
      have hget2 : (List.finRange w)[pfx.length + 1 + idx]'hlt2 = j := by
        have : (pfx ++ piv :: sfx)[pfx.length + 1 + idx]'(by simp; omega) = sfx[idx] := by
          rw [List.getElem_append_right (by omega)]
          have : pfx.length + 1 + idx - pfx.length = idx + 1 := by omega
          simp [this]
        simpa [heq, hidx_eq] using this
      simp only [List.getElem_finRange] at hget2
      have hval : pfx.length + 1 + idx = j.val := congrArg Fin.val hget2
      omega
  have hdj := hfalse j hjmem
  exact hne (by simpa using hdj)

/-- Combined echelon + ghost-basis invariant for a running sum of `target : Fin w → MvPoly`. -/
private def GhostBasisInv {p n w : ℕ} (S : Set (Fin n))
    (has : Fin w → ℕ) (U : Matrix (Fin w) (Fin w) ℕ)
    (target : Fin w → MvPolynomial (Fin n) (ZMod p))
    (spanSet : Set (MvPolynomial (Fin n) (ZMod p))) : Prop :=
  EchelonShape p w has U ∧
  ∃ b : Fin w → MvPolynomial (Fin n) (ZMod p),
    (∀ c, has c = 1 → b c ∈ supported (ZMod p) S) ∧
    (∀ c, has c = 1 → b c ∈ Submodule.span (ZMod p) spanSet) ∧
    LinearIndependent (ZMod p) (fun c : {c : Fin w // has c = 1} => b c.val) ∧
    (∀ q : Fin w, target q = ∑ c : Fin w, if has c = 1 then (U c q : ZMod p) • b c else 0)

private theorem ghostBasisInv_insertRow_zero {p n w : ℕ} {S : Set (Fin n)}
    {has : Fin w → ℕ} {U : Matrix (Fin w) (Fin w) ℕ}
    {target : Fin w → MvPolynomial (Fin n) (ZMod p)}
    {spanSet : Set (MvPolynomial (Fin n) (ZMod p))}
    (hinv : GhostBasisInv S has U target spanSet) :
    insertRowNat p w (has, U) (fun _ => 0) = (has, U) := by
  obtain ⟨hsh, _⟩ := hinv
  have hred : reduceRowNat p w has U (fun _ => 0) = fun _ => 0 := by
    have hstep : ∀ (xs : List (Fin w)),
        xs.foldl (reduceRowStep p w has U) (fun _ => 0) = fun _ => 0 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons c cs ih =>
        have h0 : reduceRowStep p w has U (fun _ => 0) c = fun _ => 0 := by
          funext j
          unfold reduceRowStep
          split_ifs
          · simp
          · rfl
        rw [List.foldl_cons, h0, ih]
    exact hstep (List.finRange w)
  simp only [insertRowNat, hred]
  have hnone : firstNonzero? w (fun _ => 0) = none :=
    (firstNonzero?_eq_none_iff _).mpr fun _ => rfl
  rw [hnone]

private theorem echelonShape_insertPivot {p w : ℕ} (hprime : p.Prime)
    {has : Fin w → ℕ} {U : Matrix (Fin w) (Fin w) ℕ} (hsh : EchelonShape p w has U)
    {r : Fin w → ℕ} {piv : Fin w} (hr_lt : ∀ j, r j < p)
    (hrpiv_ne : r piv ≠ 0) (hr_before : ∀ j < piv, r j = 0) :
    EchelonShape p w (Function.update has piv 1)
      (Matrix.of fun i j =>
        if i = piv then (r j * modPowAux p (r piv) (p - 2) 1) % p else U i j) := by
  have hp1 : 1 < p := hprime.one_lt
  have hinv_mul : (r piv : ZMod p) * (modPowAux p (r piv) (p - 2) 1 : ZMod p) = 1 :=
    zmod_mul_modPowAux_eq_one hprime (Nat.pos_of_ne_zero hrpiv_ne) (hr_lt piv)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    by_cases hc : c = piv
    · rw [hc]
      simp
    · simpa [Function.update_of_ne hc] using hsh.has_le c
  · intro i j
    simp only [Matrix.of_apply]
    split_ifs
    · exact Nat.mod_lt _ hprime.pos
    · exact hsh.U_lt i j
  · intro c hc
    by_cases hcp : c = piv
    · subst hcp
      simp only [Matrix.of_apply, ↓reduceIte]
      have h1 : ((r c * modPowAux p (r c) (p - 2) 1 % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] using hinv_mul
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
      rw [Nat.mod_mod, Nat.mod_eq_of_lt hp1] at hmod
      exact hmod
    · simp only [Function.update_of_ne hcp] at hc
      simp only [Matrix.of_apply, hcp, ↓reduceIte]
      exact hsh.diag_one c hc
  · intro c hc j hj
    by_cases hcp : c = piv
    · subst hcp
      simp only [Matrix.of_apply, ↓reduceIte, hr_before j hj, zero_mul, Nat.zero_mod]
    · simp only [Function.update_of_ne hcp] at hc
      simp only [Matrix.of_apply, hcp, ↓reduceIte]
      exact hsh.lower_zero c hc j hj
  · intro c hc j
    have hcp : c ≠ piv := fun h => by
      rw [h, Function.update_self] at hc
      exact Nat.one_ne_zero hc
    simp only [Function.update_of_ne hcp] at hc
    simp only [Matrix.of_apply, hcp, ↓reduceIte]
    exact hsh.inactive_zero c hc j

private theorem coeff_eq_zero_of_add_smul_eq_zero {p n : ℕ} [Fact p.Prime]
    {S : Set (MvPolynomial (Fin n) (ZMod p))}
    {v q : MvPolynomial (Fin n) (ZMod p)} {c : ZMod p}
    (hv : v ∈ Submodule.span (ZMod p) S) (hq : q ∉ Submodule.span (ZMod p) S)
    (h : v + c • q = 0) : c = 0 := by
  by_contra hne
  have h1 : c • q = -v := eq_neg_of_add_eq_zero_right h
  have hq_eq : q = (-c⁻¹) • v := by
    calc q = c⁻¹ • (c • q) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (-c⁻¹) • v := by rw [h1, smul_neg, neg_smul]
  exact hq (hq_eq ▸ Submodule.smul_mem _ _ hv)

private theorem linearIndependent_insertPivot {p n w : ℕ} [Fact p.Prime]
    {has : Fin w → ℕ} {piv : Fin w} (hpiv0 : has piv = 0)
    {b : Fin w → MvPolynomial (Fin n) (ZMod p)}
    {spanSet : Set (MvPolynomial (Fin n) (ZMod p))}
    {qpoly : MvPolynomial (Fin n) (ZMod p)} {lam : Fin w → ZMod p} {rpiv : ZMod p}
    (hrpiv_ne : rpiv ≠ 0)
    (hb_span : ∀ c, has c = 1 → b c ∈ Submodule.span (ZMod p) spanSet)
    (hb_ind : LinearIndependent (ZMod p) (fun c : {c : Fin w // has c = 1} => b c.val))
    (hq_ind : qpoly ∉ Submodule.span (ZMod p) spanSet) :
    LinearIndependent (ZMod p)
      (fun c : {c : Fin w // Function.update has piv 1 c = 1} =>
        if c.val = piv then rpiv • qpoly else b c.val + lam c.val • qpoly) := by
  let has' := Function.update has piv 1
  let b' : Fin w → MvPolynomial (Fin n) (ZMod p) := fun c =>
    if c = piv then rpiv • qpoly else b c + lam c • qpoly
  rw [Fintype.linearIndependent_iff]
  intro α hα
  let pivSub : {c : Fin w // has' c = 1} := ⟨piv, by simp [has']⟩
  have hne_piv : ∀ c : {c : Fin w // has c = 1}, c.val ≠ piv := fun c h => by
    have hcp := c.property
    rw [h, hpiv0] at hcp
    exact Nat.zero_ne_one hcp
  let oldToNew : {c : Fin w // has c = 1} → {c : Fin w // has' c = 1} :=
    fun c => ⟨c.val, by simp [has', hne_piv c, c.property]⟩
  have hbij : (∑ c ∈ Finset.univ.erase pivSub, α c • b' c.val) =
      ∑ c : {c : Fin w // has c = 1}, α (oldToNew c) • b' (oldToNew c).val := by
    refine (Finset.sum_bij (fun c _ => oldToNew c) ?_ ?_ ?_ fun _ _ => rfl).symm
    · intro c _
      exact Finset.mem_erase.mpr
        ⟨fun heq => hne_piv c (congrArg Subtype.val heq), Finset.mem_univ _⟩
    · intro _ _ _ _ h
      exact Subtype.ext (congrArg (fun x : {c : Fin w // has' c = 1} => x.val) h)
    · intro c hc
      have hne : c.val ≠ piv := fun h => (Finset.mem_erase.mp hc).left (Subtype.ext h)
      have hc1 : has c.val = 1 := by
        have hcp := c.property
        simpa [has', hne] using hcp
      exact ⟨⟨c.val, hc1⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pivSub), hbij] at hα
  have hα' :
      (∑ c : {c : Fin w // has c = 1}, α (oldToNew c) • b c.val) +
        (α pivSub * rpiv + ∑ c : {c : Fin w // has c = 1}, α (oldToNew c) * lam c.val) • qpoly =
        0 := by
    have h1 : ∀ c : {c : Fin w // has c = 1},
        α (oldToNew c) • b' (oldToNew c).val =
          α (oldToNew c) • b c.val + (α (oldToNew c) * lam c.val) • qpoly := fun c => by
      simp [b', oldToNew, hne_piv c, smul_add, smul_smul]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_smul] at hα
    have hpiv_term : α pivSub • b' pivSub.val = (α pivSub * rpiv) • qpoly := by
      simp [b', pivSub, smul_smul]
    rw [hpiv_term] at hα
    rw [add_smul, ← hα]
    abel
  have hmem_span : (∑ c : {c : Fin w // has c = 1}, α (oldToNew c) • b c.val) ∈
      Submodule.span (ZMod p) spanSet :=
    Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hb_span c.val c.property)
  have hqcoeff0 := coeff_eq_zero_of_add_smul_eq_zero hmem_span hq_ind hα'
  rw [hqcoeff0, zero_smul, add_zero] at hα'
  have hold0 : ∀ c : {c : Fin w // has c = 1}, α (oldToNew c) = 0 :=
    Fintype.linearIndependent_iff.mp hb_ind (fun c => α (oldToNew c)) hα'
  have hpiv0_α : α pivSub = 0 :=
    (mul_eq_zero.mp (by simpa [hold0] using hqcoeff0)).resolve_right hrpiv_ne
  intro c
  by_cases hcp : c.val = piv
  · exact (Subtype.ext hcp : c = pivSub) ▸ hpiv0_α
  · have hc1 : has c.val = 1 := by
      have hprop := c.property
      simpa [has', hcp] using hprop
    exact (Subtype.ext rfl : c = oldToNew ⟨c.val, hc1⟩) ▸ hold0 ⟨c.val, hc1⟩

private theorem sum_insertPivot_eq {p n w : ℕ} [Fact p.Prime]
    {has : Fin w → ℕ} {U : Matrix (Fin w) (Fin w) ℕ} (hhas_le : ∀ c, has c ≤ 1)
    {piv : Fin w} (hpiv0 : has piv = 0)
    {b : Fin w → MvPolynomial (Fin n) (ZMod p)} {qpoly : MvPolynomial (Fin n) (ZMod p)}
    {r : Fin w → ℕ} {inv : ℕ} (hinv_mul : (r piv : ZMod p) * (inv : ZMod p) = 1)
    {lam : Fin w → ZMod p} (hlam_zero : ∀ c, has c = 0 → lam c = 0)
    {j : Fin w} {rowj : ZMod p}
    (hlam_eq : rowj = (r j : ZMod p) + ∑ c : Fin w, lam c * (U c j : ZMod p)) :
    (∑ c : Fin w, if has c = 1 then (U c j : ZMod p) • b c else 0) + rowj • qpoly =
      ∑ c : Fin w,
        if Function.update has piv 1 c = 1 then
          ((if c = piv then (r j * inv) % p else U c j : ℕ) : ZMod p) •
            (if c = piv then (r piv : ZMod p) • qpoly else b c + lam c • qpoly)
        else 0 := by
  rw [hlam_eq, add_smul, Finset.sum_smul]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ piv)]
  have hpiv_rhs :
      (if Function.update has piv 1 piv = 1 then
          ((if piv = piv then (r j * inv) % p else U piv j : ℕ) : ZMod p) •
            (if piv = piv then (r piv : ZMod p) • qpoly else b piv + lam piv • qpoly)
        else 0) = (r j : ZMod p) • qpoly := by
    simp only [Function.update_self, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, smul_smul]
    congr 1
    calc (r j : ZMod p) * (inv : ZMod p) * (r piv : ZMod p)
        = (r j : ZMod p) * ((r piv : ZMod p) * (inv : ZMod p)) := by ring
      _ = (r j : ZMod p) := by rw [hinv_mul, mul_one]
  rw [hpiv_rhs]
  have hrest :
      (∑ c ∈ Finset.univ.erase piv,
        if Function.update has piv 1 c = 1 then
          ((if c = piv then (r j * inv) % p else U c j : ℕ) : ZMod p) •
            (if c = piv then (r piv : ZMod p) • qpoly else b c + lam c • qpoly)
        else 0) =
      (∑ c : Fin w, if has c = 1 then (U c j : ZMod p) • b c else 0) +
        ∑ c : Fin w, (lam c * (U c j : ZMod p)) • qpoly := by
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ piv)]
    have hpiv_lhs :
        ((if has piv = 1 then (U piv j : ZMod p) • b piv else 0) +
          (lam piv * (U piv j : ZMod p)) • qpoly) = 0 := by
      simp [hpiv0, hlam_zero piv hpiv0]
    rw [hpiv_lhs, zero_add]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hne : c ≠ piv := Finset.ne_of_mem_erase hc
    simp only [Function.update_of_ne hne, hne, ↓reduceIte]
    by_cases h1 : has c = 1
    · simp only [h1, ↓reduceIte, smul_add, smul_smul, mul_comm]
    · have hc0 : has c = 0 := by
        have := hhas_le c
        omega
      simp [h1, hlam_zero c hc0]
  rw [hrest]
  abel

private theorem ghostBasisInv_insertRow {p n w : ℕ} (hprime : p.Prime) {S : Set (Fin n)}
    {has : Fin w → ℕ} {U : Matrix (Fin w) (Fin w) ℕ}
    {target : Fin w → MvPolynomial (Fin n) (ZMod p)}
    {spanSet : Set (MvPolynomial (Fin n) (ZMod p))}
    {row : Fin w → ℕ} (hrow : ∀ j, row j < p)
    {qpoly : MvPolynomial (Fin n) (ZMod p)} (hq_supp : qpoly ∈ supported (ZMod p) S)
    (hq_ind : qpoly ∉ Submodule.span (ZMod p) spanSet)
    (hinv : GhostBasisInv S has U target spanSet) :
    let st' := insertRowNat p w (has, U) row
    GhostBasisInv S st'.fst st'.snd
      (fun j => target j + (row j : ZMod p) • qpoly)
      (insert qpoly spanSet) := by
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hsh, b, hb_supp, hb_span, hb_ind, hb_eq⟩ := hinv
  obtain ⟨hr_lt, hr_zero, lam, hlam_zero, hlam_eq⟩ := reduceRowNat_spec hprime.one_lt hsh hrow
  set r := reduceRowNat p w has U row
  have hsub : Submodule.span (ZMod p) spanSet ≤ Submodule.span (ZMod p) (insert qpoly spanSet) :=
    Submodule.span_mono (Set.subset_insert _ _)
  have hq_mem : qpoly ∈ Submodule.span (ZMod p) (insert qpoly spanSet) :=
    Submodule.subset_span (Set.mem_insert _ _)
  cases hfn : firstNonzero? w r with
  | none =>
    have hr0 : ∀ j, r j = 0 := (firstNonzero?_eq_none_iff r).mp hfn
    dsimp only [insertRowNat]
    rw [hfn]
    refine ⟨hsh, fun c => b c + lam c • qpoly,
      fun c hc => Subalgebra.add_mem _ (hb_supp c hc) (Subalgebra.smul_mem _ hq_supp _),
      fun c hc => Submodule.add_mem _ (hsub (hb_span c hc)) (Submodule.smul_mem _ _ hq_mem),
      ?_, fun j => ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro α hα
      have hsplit :
          (∑ c : {c : Fin w // has c = 1}, α c • b c.val) +
            (∑ c : {c : Fin w // has c = 1}, α c * lam c.val) • qpoly = 0 := by
        simpa only [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul] using hα
      have hmem_span : (∑ c : {c : Fin w // has c = 1}, α c • b c.val) ∈
          Submodule.span (ZMod p) spanSet :=
        Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hb_span c.val c.property)
      have hcoeff0 := coeff_eq_zero_of_add_smul_eq_zero hmem_span hq_ind hsplit
      rw [hcoeff0, zero_smul, add_zero] at hsplit
      exact Fintype.linearIndependent_iff.mp hb_ind α hsplit
    · dsimp only
      rw [hb_eq j, hlam_eq j, hr0 j, Nat.cast_zero, zero_add, Finset.sum_smul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : has c = 1
      · simp only [hc, ↓reduceIte, smul_add, smul_smul, mul_comm]
      · have hc0 : has c = 0 := by
          have := hsh.has_le c
          omega
        simp [hc, hlam_zero c hc0]
  | some piv =>
    obtain ⟨hrpiv_ne, hr_before⟩ := firstNonzero?_eq_some_spec hfn
    have hpiv0 : has piv = 0 := by
      have hle := hsh.has_le piv
      by_contra hne
      exact hrpiv_ne (hr_zero piv (by omega))
    have hinv_mul : (r piv : ZMod p) * (modPowAux p (r piv) (p - 2) 1 : ZMod p) = 1 :=
      zmod_mul_modPowAux_eq_one hprime (Nat.pos_of_ne_zero hrpiv_ne) (hr_lt piv)
    have hrpiv_zmod_ne : (r piv : ZMod p) ≠ 0 := fun h =>
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hrpiv_ne)
        ((ZMod.natCast_eq_zero_iff (r piv) p).mp h)).not_gt (hr_lt piv)
    dsimp only [insertRowNat]
    rw [hfn]
    refine ⟨echelonShape_insertPivot hprime hsh hr_lt hrpiv_ne hr_before,
      fun c => if c = piv then (r piv : ZMod p) • qpoly else b c + lam c • qpoly,
      fun c hc => ?_, fun c hc => ?_,
      linearIndependent_insertPivot hpiv0 hrpiv_zmod_ne hb_span hb_ind hq_ind,
      fun j => by
        dsimp only [Matrix.of_apply]
        rw [hb_eq j]
        exact sum_insertPivot_eq hsh.has_le hpiv0 hinv_mul hlam_zero (hlam_eq j)⟩
    · by_cases hcp : c = piv
      · subst hcp
        simpa using Subalgebra.smul_mem _ hq_supp (r c : ZMod p)
      · simp only [Function.update_of_ne hcp] at hc
        simpa [hcp] using Subalgebra.add_mem _ (hb_supp c hc) (Subalgebra.smul_mem _ hq_supp _)
    · by_cases hcp : c = piv
      · subst hcp
        simpa using Submodule.smul_mem _ _ hq_mem
      · simp only [Function.update_of_ne hcp] at hc
        simpa [hcp] using Submodule.add_mem _ (hsub (hb_span c hc)) (Submodule.smul_mem _ _ hq_mem)

private theorem accumGroupNat_spec {p w : ℕ} (hp : 0 < p)
    (currU : Matrix (Fin w) (Fin w) ℕ)
    (terms : List GroupedCellTerm) (ht : ∀ t ∈ terms, t.row < w ∧ t.col < w) :
    (∀ u j, accumGroupNat p w currU terms u j < p) ∧
    ∀ u j : Fin w,
      (accumGroupNat p w currU terms u j : ZMod p) =
        ∑ q : Fin w, (currU u q : ZMod p) *
          ((terms.map fun t =>
            if t.row = q.val ∧ t.col = j.val then (t.coeff : ZMod p) else 0).sum) := by
  induction terms using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ _ => hp, fun _ _ => by simp [accumGroupNat]⟩
  | append_singleton terms t ih =>
    have ht_prev : ∀ x ∈ terms, x.row < w ∧ x.col < w :=
      fun x hx => ht x (List.mem_append_left _ hx)
    have ht_cur : t.row < w ∧ t.col < w := ht t (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨hprev_lt, hprev_eq⟩ := ih ht_prev
    have hstep : accumGroupNat p w currU (terms ++ [t]) =
        Matrix.of fun u j =>
          if t.col = j.val then
            if hrow : t.row < w then
              (accumGroupNat p w currU terms u j +
                (currU u ⟨t.row, hrow⟩ * t.coeff) % p) % p
            else accumGroupNat p w currU terms u j
          else accumGroupNat p w currU terms u j := by
      simp [accumGroupNat]
    rw [hstep]
    refine ⟨?_, ?_⟩
    · intro u j
      simp only [Matrix.of_apply]
      split_ifs
      · exact Nat.mod_lt _ hp
      · exact hprev_lt u j
      · exact hprev_lt u j
    · intro u j
      simp only [Matrix.of_apply, ht_cur.left, ↓reduceDIte]
      have hterm_sum :
          (∑ q : Fin w, (currU u q : ZMod p) *
            (((terms ++ [t]).map fun x =>
              if x.row = q.val ∧ x.col = j.val then (x.coeff : ZMod p) else 0).sum)) =
          (∑ q : Fin w, (currU u q : ZMod p) *
            ((terms.map fun x =>
              if x.row = q.val ∧ x.col = j.val then (x.coeff : ZMod p) else 0).sum)) +
          if t.col = j.val then
            (currU u ⟨t.row, ht_cur.left⟩ : ZMod p) * (t.coeff : ZMod p)
          else 0 := by
        simp_rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        by_cases hj : t.col = j.val
        · simp only [hj, and_true, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨t.row, ht_cur.left⟩]
          · simp
          · intro q _ hq
            have hne : t.row ≠ q.val := fun h => hq (Fin.ext h.symm)
            simp [hne]
          · simp
        · simp [hj]
      rw [hterm_sum, ← hprev_eq u j]
      by_cases hj : t.col = j.val
      · simp only [hj, ↓reduceIte]
        rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul]
      · simp only [hj, ↓reduceIte, add_zero]

private theorem sum_fin_lt_succ {M : Type*} [AddCommMonoid M] {m k : ℕ} (hk : k < m)
    (f : Fin m → M) :
    (∑ i : Fin m, if i.val < k + 1 then f i else 0) =
      (∑ i : Fin m, if i.val < k then f i else 0) + f ⟨k, hk⟩ := by
  let x₀ : Fin m := ⟨k, hk⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
  simp only [x₀, Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : i.val ≠ k := fun h => (Finset.mem_erase.mp hi).left (Fin.ext h)
  have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
  simp [hiff]

private theorem rowSet_insert_eq {w l m : ℕ} {currHas : Fin w → ℕ}
    {baseSet : Set ({u : Fin w // currHas u = 1} × Fin l)} {g₀ : Fin l}
    {hmlt : m < w} (hu1 : currHas ⟨m, hmlt⟩ = 1) :
    insert ((⟨⟨m, hmlt⟩, hu1⟩ : {u : Fin w // currHas u = 1}), g₀)
        (baseSet ∪ {pair | pair.snd = g₀ ∧ pair.fst.val.val < m}) =
      baseSet ∪ {pair | pair.snd = g₀ ∧ pair.fst.val.val < m + 1} := by
  ext pair
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | h | ⟨hg, hu⟩)
    · exact Or.inr ⟨rfl, Nat.lt_succ_self m⟩
    · exact Or.inl h
    · exact Or.inr ⟨hg, Nat.lt_succ_of_lt hu⟩
  · rintro (h | ⟨hg, hu⟩)
    · exact Or.inr (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
      · exact Or.inr (Or.inr ⟨hg, hlt⟩)
      · exact Or.inl (Prod.ext (Subtype.ext (Fin.ext heq)) hg)

private theorem processGroupNat_spec {p n w l : ℕ} (hprime : p.Prime)
    {S : Set (Fin n)} {v : Fin n}
    {currHas : Fin w → ℕ} {currU : Matrix (Fin w) (Fin w) ℕ}
    (hsh : EchelonShape p w currHas currU)
    {qBasis : {u : Fin w // currHas u = 1} × Fin l → MvPolynomial (Fin n) (ZMod p)}
    {qFull : Fin l → Fin w → MvPolynomial (Fin n) (ZMod p)}
    (hq_eq : ∀ (u : {u : Fin w // currHas u = 1}) (g : Fin l), qBasis (u, g) = qFull g u.val)
    (hq_supp : ∀ g u, currHas u = 1 → qFull g u ∈ supported (ZMod p) (insert v S))
    (hq_ind : LinearIndependent (ZMod p) qBasis)
    {g₀ : Fin l} {terms : List GroupedCellTerm} (hterms : ∀ t ∈ terms, t.row < w ∧ t.col < w)
    {st₀ : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ}
    {baseTarget : Fin w → MvPolynomial (Fin n) (ZMod p)}
    {baseSet : Set ({u : Fin w // currHas u = 1} × Fin l)}
    (hdisj : ∀ u : {u : Fin w // currHas u = 1}, (u, g₀) ∉ baseSet)
    (hprev : GhostBasisInv (insert v S) st₀.fst st₀.snd baseTarget (qBasis '' baseSet)) :
    let res := processGroupNat p w currU st₀ terms
    GhostBasisInv (insert v S) res.fst res.snd
      (fun j => baseTarget j +
        ∑ u : Fin w, if currHas u = 1 then
          (accumGroupNat p w currU terms u j : ZMod p) • qFull g₀ u else 0)
      (qBasis '' (baseSet ∪ {pair | pair.snd = g₀})) := by
  have : Fact p.Prime := ⟨hprime⟩
  set W := accumGroupNat p w currU terms
  obtain ⟨hW_lt, hW_eq⟩ := accumGroupNat_spec hprime.pos currU terms hterms
  let rowSet (m : ℕ) : Set ({u : Fin w // currHas u = 1} × Fin l) :=
    baseSet ∪ {pair | pair.snd = g₀ ∧ pair.fst.val.val < m}
  let rowTarget (m : ℕ) (j : Fin w) : MvPolynomial (Fin n) (ZMod p) :=
    baseTarget j +
      ∑ u : Fin w, if u.val < m then
        (if currHas u = 1 then (W u j : ZMod p) • qFull g₀ u else 0) else 0
  have hrowLoop : ∀ m (_ : m ≤ w),
      let st := ((List.finRange w).take m).foldl
        (fun st u => insertRowNat p w st (fun j => W u j)) st₀
      GhostBasisInv (insert v S) st.fst st.snd (rowTarget m) (qBasis '' rowSet m) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hset : rowSet 0 = baseSet := by
        ext pair
        simp [rowSet]
      have htar : rowTarget 0 = baseTarget := by
        funext j
        simp [rowTarget]
      simpa [hset, htar] using hprev
    | succ m ihm =>
      intro hm
      have hmlt : m < w := by omega
      have hih := ihm (Nat.le_of_succ_le hm)
      let u₀ : Fin w := ⟨m, hmlt⟩
      have htake_u : (List.finRange w).take (m + 1) = (List.finRange w).take m ++ [u₀] := by
        rw [List.take_succ_eq_append_getElem (by simp [hmlt])]
        simp [u₀]
      set stU := ((List.finRange w).take m).foldl
        (fun st u => insertRowNat p w st (fun j => W u j)) st₀
      dsimp only
      rw [htake_u, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change GhostBasisInv (insert v S) (insertRowNat p w stU (fun j => W u₀ j)).fst
        (insertRowNat p w stU (fun j => W u₀ j)).snd (rowTarget (m + 1)) (qBasis '' rowSet (m + 1))
      by_cases hu1 : currHas u₀ = 1
      · let x₀ : {u : Fin w // currHas u = 1} × Fin l := (⟨u₀, hu1⟩, g₀)
        have hx_notMem : x₀ ∉ rowSet m := by
          rintro (h1 | ⟨_, h2⟩)
          · exact hdisj ⟨u₀, hu1⟩ h1
          · exact (Nat.lt_irrefl m) h2
        have hstep := ghostBasisInv_insertRow hprime (hW_lt u₀)
          (hq_eq ⟨u₀, hu1⟩ g₀ ▸ hq_supp g₀ u₀ hu1) (hq_ind.notMem_span_image hx_notMem) hih
        have hset_eq : insert (qBasis x₀) (qBasis '' rowSet m) = qBasis '' rowSet (m + 1) := by
          rw [← Set.image_insert_eq]
          exact congrArg (qBasis '' ·) (rowSet_insert_eq hu1)
        have htar_eq : (fun j => rowTarget m j + (W u₀ j : ZMod p) • qBasis x₀) =
            rowTarget (m + 1) := by
          funext j
          simp only [rowTarget, hq_eq, x₀, sum_fin_lt_succ hmlt, u₀, hu1, ↓reduceIte, add_assoc]
        have hstep' : GhostBasisInv (insert v S)
            (insertRowNat p w stU (fun j => W u₀ j)).fst
            (insertRowNat p w stU (fun j => W u₀ j)).snd
            (fun j => rowTarget m j + (W u₀ j : ZMod p) • qBasis x₀)
            (insert (qBasis x₀) (qBasis '' rowSet m)) := by
          simpa only [Prod.mk.eta] using hstep
        rwa [hset_eq, htar_eq] at hstep'
      · have hu0 : currHas u₀ = 0 := by
          have := hsh.has_le u₀
          omega
        have hW0 : (fun j => W u₀ j) = fun _ => 0 := by
          funext j
          have hz : (W u₀ j : ZMod p) = 0 := by
            rw [hW_eq u₀ j]
            exact Finset.sum_eq_zero fun q _ => by
              rw [hsh.inactive_zero u₀ hu0 q, Nat.cast_zero, zero_mul]
          exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz) (hW_lt u₀ j)
        rw [hW0, ghostBasisInv_insertRow_zero hih]
        have hset_eq : rowSet (m + 1) = rowSet m := by
          ext pair
          simp only [rowSet, Set.mem_union, Set.mem_ofPred_eq]
          refine or_congr_right (and_congr_right fun _ => ?_)
          have hne : pair.fst.val.val ≠ m := fun h => by
            have h1 := pair.fst.property
            rw [show pair.fst.val = u₀ from Fin.ext h, hu0] at h1
            exact Nat.zero_ne_one h1
          omega
        have htar_eq : rowTarget (m + 1) = rowTarget m := by
          funext j
          simp only [rowTarget, sum_fin_lt_succ hmlt, u₀, hu0, zero_ne_one, ↓reduceIte, add_zero]
        simpa only [hset_eq, htar_eq] using hih
  have hres := hrowLoop w le_rfl
  have htake_w : (List.finRange w).take w = List.finRange w := by simp
  have hset_w : rowSet w = baseSet ∪ {pair | pair.snd = g₀} := by
    ext pair
    simp [rowSet]
  have htar_w : rowTarget w = fun j => baseTarget j +
      ∑ u : Fin w, if currHas u = 1 then (W u j : ZMod p) • qFull g₀ u else 0 := by
    funext j
    simp [rowTarget]
  simpa only [processGroupNat, htake_w, hset_w, htar_w] using hres

private theorem processLayerNat_spec {p n w : ℕ} (hprime : p.Prime)
    {S : Set (Fin n)} {v : Fin n} (hv : v ∉ S)
    {currHas : Fin w → ℕ} {currU : Matrix (Fin w) (Fin w) ℕ}
    {vec : Fin w → MvPolynomial (Fin n) (ZMod p)}
    (hinv : GhostBasisInv S currHas currU vec Set.univ)
    (exps : List ℕ) (hexps : exps.Nodup)
    (groups : Fin exps.length → List GroupedCellTerm)
    (hgroups : ∀ g, ∀ t ∈ groups g, t.row < w ∧ t.col < w) :
    let res := processLayerNat p w (currHas, currU) (List.ofFn groups)
    let Mv : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) (ZMod p)) :=
      Matrix.of fun r c =>
        ∑ g : Fin exps.length,
          (((groups g).map fun t =>
            if t.row = r.val ∧ t.col = c.val then (t.coeff : ZMod p) else 0).sum •
            (X v : MvPolynomial (Fin n) (ZMod p)) ^ exps[g.val])
    GhostBasisInv (insert v S) res.fst res.snd
      (fun j => ∑ q : Fin w, vec q * Mv q j) Set.univ := by
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hsh, b, hb_supp, _, hb_ind, hb_eq⟩ := hinv
  let active : Type := {u : Fin w // currHas u = 1}
  let qFull : Fin exps.length → Fin w → MvPolynomial (Fin n) (ZMod p) :=
    fun g u => b u * (X v : MvPolynomial (Fin n) (ZMod p)) ^ exps[g.val]
  let qBasis : active × Fin exps.length → MvPolynomial (Fin n) (ZMod p) :=
    fun pair => qFull pair.snd pair.fst.val
  let eAct : active ≃ Fin (Fintype.card active) := Fintype.equivFin active
  have hq_ind : LinearIndependent (ZMod p) qBasis := by
    have hq_ind_fin := linearIndependent_mul_X_pow_of_notMem hv
      (fun i => hb_supp (eAct.symm i).val (eAct.symm i).property)
      (hb_ind.comp eAct.symm eAct.symm.injective) hexps
    let eProd : active × Fin exps.length ≃ Fin (Fintype.card active) × Fin exps.length :=
      Equiv.prodCongr eAct (Equiv.refl _)
    simpa [qBasis, qFull, eProd, Function.comp_def] using hq_ind_fin.comp eProd eProd.injective
  have hq_supp : ∀ g u, currHas u = 1 → qFull g u ∈ supported (ZMod p) (insert v S) :=
    fun _ u hu => Subalgebra.mul_mem _
      (MvPolynomial.supported_mono (Set.subset_insert v S) (hb_supp u hu))
      (Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr (Set.mem_insert v S)) _)
  let groupSet (k : ℕ) : Set (active × Fin exps.length) := {pair | pair.snd.val < k}
  let groupTarget (k : ℕ) (j : Fin w) : MvPolynomial (Fin n) (ZMod p) :=
    ∑ g : Fin exps.length, if g.val < k then
      ∑ u : Fin w, if currHas u = 1 then
        (accumGroupNat p w currU (groups g) u j : ZMod p) • qFull g u else 0 else 0
  have hgroupLoop : ∀ k (_ : k ≤ exps.length),
      let st := ((List.ofFn groups).take k).foldl (processGroupNat p w currU) (fun _ => 0, 0)
      GhostBasisInv (insert v S) st.fst st.snd (groupTarget k) (qBasis '' groupSet k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, List.foldl_nil]
      refine ⟨⟨fun _ => Nat.zero_le 1, fun _ _ => hprime.pos,
        fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ _ => rfl⟩,
        fun _ => 0, fun _ h => by simp at h, fun _ h => by simp at h,
        Fintype.linearIndependent_iff.mpr fun _ _ c => by have h := c.property; simp at h,
        fun j => by simp [groupTarget]⟩
    | succ k ih =>
      intro hk
      have hklt : k < exps.length := by omega
      let g₀ : Fin exps.length := ⟨k, hklt⟩
      have htake : (List.ofFn groups).take (k + 1) = (List.ofFn groups).take k ++ [groups g₀] := by
        rw [List.take_succ_eq_append_getElem (by simp [hklt])]
        simp [g₀]
      have hstep := processGroupNat_spec hprime hsh (g₀ := g₀) (fun _ _ => rfl) hq_supp hq_ind
        (hgroups g₀)
        (fun _ h => Nat.lt_irrefl k (show k < k from h))
        (ih (Nat.le_of_succ_le hk))
      have hset_k1 : groupSet k ∪ {pair | pair.snd = g₀} = groupSet (k + 1) := by
        ext pair
        simp only [groupSet, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (h | h)
          · exact Nat.lt_succ_of_lt h
          · rw [h]
            exact Nat.lt_succ_self k
        · intro h
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr (Fin.ext heq)
      have htar_k1 : (fun j => groupTarget k j +
          ∑ u : Fin w, if currHas u = 1 then
            (accumGroupNat p w currU (groups g₀) u j : ZMod p) • qFull g₀ u else 0) =
          groupTarget (k + 1) := by
        funext j
        simp only [groupTarget, sum_fin_lt_succ hklt, g₀]
      dsimp only
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simpa only [active, hset_k1, htar_k1] using hstep
  have hfinal := hgroupLoop exps.length le_rfl
  have htake_all : (List.ofFn groups).take exps.length = List.ofFn groups := by simp
  dsimp only [processLayerNat]
  rw [htake_all] at hfinal
  obtain ⟨hsh', b', hb'_supp, _, hb'_ind, hb'_eq⟩ := hfinal
  refine ⟨hsh', b', hb'_supp, fun _ _ => Submodule.subset_span (Set.mem_univ _),
    hb'_ind, fun j => ?_⟩
  rw [← hb'_eq j]
  simp only [groupTarget, Fin.is_lt, ↓reduceIte, Matrix.of_apply, qFull]
  simp_rw [hb_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hWg := (accumGroupNat_spec hprime.pos currU (groups g) (hgroups g)).right
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : currHas u = 1
  · simp only [hu, ↓reduceIte, hWg u j, Finset.sum_smul]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [smul_eq_C_mul, map_mul]
    ring
  · simp [hu]

private theorem activeStates_nodup (inst : ModSparseROABP) : inst.activeStates.Nodup :=
  List.nodup_eraseDupsBy_eq _

private theorem mem_activeStates_iff (inst : ModSparseROABP) (x : ℕ) :
    x ∈ inst.activeStates ↔
      x = inst.src ∨ x = inst.snk ∨ ∃ L ∈ inst.layers, ∃ t ∈ L, x = t.row ∨ x = t.col := by
  simp only [ModSparseROABP.activeStates, List.mem_eraseDupsBy_eq, List.mem_cons,
    List.mem_flatMap, List.mem_flatten, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | ⟨t, ⟨L, hL, ht⟩, htc⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨L, hL, t, ht, htc⟩)
  · rintro (rfl | rfl | ⟨L, hL, t, ht, htc⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨t, ⟨L, hL, ht⟩, htc⟩)

private theorem activeStates_lt_width {inst : ModSparseROABP} (hwf : inst.WellFormed) :
    ∀ x ∈ inst.activeStates, x < inst.width := by
  intro x hx
  rcases (mem_activeStates_iff inst x).mp hx with rfl | rfl | ⟨L, hL, t, ht, rfl | rfl⟩
  · exact hwf.1
  · exact hwf.2.1
  · exact (hwf.2.2.2.2.2 L hL t ht).1
  · exact (hwf.2.2.2.2.2 L hL t ht).2

private theorem list_sum_partition_by_key {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    (key : α → β) (f : α → M) (keys : List β) (hkeys : keys.Nodup) :
    ∀ (L : List α), (∀ a ∈ L, key a ∈ keys) →
      (L.map f).sum =
        (keys.map fun k => ((L.filter fun a => decide (key a = k)).map f).sum).sum := by
  intro L
  induction L with
  | nil =>
    intro _
    simp only [List.map_nil, List.sum_nil, List.filter_nil]
    symm
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      rfl
  | cons a as ih =>
    intro hmem
    have ha_mem : key a ∈ keys := hmem a List.mem_cons_self
    have has_mem : ∀ x ∈ as, key x ∈ keys := fun x hx => hmem x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons, ih has_mem]
    have hsplit : (keys.map fun k =>
        (((a :: as).filter fun x => decide (key x = k)).map f).sum) =
      List.zipWith (· + ·)
        (keys.map fun k => if key a = k then f a else 0)
        (keys.map fun k => ((as.filter fun x => decide (key x = k)).map f).sum) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      have hi : i < keys.length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_zipWith, List.filter_cons]
      by_cases hka : key a = keys[i]
      · simp [hka]
      · simp [hka]
    have hsum_zip : ∀ (xs ys : List M), xs.length = ys.length →
        (List.zipWith (· + ·) xs ys).sum = xs.sum + ys.sum := by
      intro xs
      induction xs with
      | nil => intro ys hy; cases ys <;> simp at hy ⊢
      | cons x xs ihx =>
        intro ys hy
        cases ys with
        | nil => simp at hy
        | cons y ys =>
          simp only [List.zipWith_cons_cons, List.sum_cons, ihx ys (by simpa using hy)]
          ac_rfl
    rw [hsplit, hsum_zip _ _ (by simp)]
    congr 1
    clear ih hmem has_mem hsplit hsum_zip
    induction keys with
    | nil => simp at ha_mem
    | cons k ks ihk =>
      obtain ⟨hk_not, hks⟩ := List.nodup_cons.mp hkeys
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha_mem with rfl | ha_ks
      · simp only [↓reduceIte]
        have h0 : (ks.map fun k' => if key a = k' then f a else 0).sum = 0 :=
          List.sum_eq_zero fun x hx => by
            obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hx
            have hne : key a ≠ k' := fun h => hk_not (h ▸ hk')
            simp [hne]
        rw [h0, add_zero]
      · have hne : key a ≠ k := fun h => hk_not (h ▸ ha_ks)
        simp only [hne, ↓reduceIte, zero_add]
        exact ihk hks ha_ks

private theorem idxOf_eq_iff_getElem_of_nodup {l : List ℕ} (hnd : l.Nodup)
    {x : ℕ} (hx : x ∈ l) (i : Fin l.length) :
    x = l[i.val] ↔ l.idxOf x = i.val := by
  constructor
  · intro h
    rw [h, List.Nodup.idxOf_getElem hnd i.val i.isLt]
  · intro h
    have hlt : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
    have hget : l[l.idxOf x]'hlt = x := List.getElem_idxOf hlt
    rw [← hget]
    exact congrArg (fun idx : Fin l.length => l[idx.val])
      (Fin.ext h : (⟨l.idxOf x, hlt⟩ : Fin l.length) = i)

private theorem echelonShape_initStateNat {p w src : ℕ} (hp1 : 1 < p) :
    EchelonShape p w (initStateNat w src).fst (initStateNat w src).snd :=
  ⟨fun c => by dsimp only [initStateNat]; split_ifs <;> omega,
   fun i j => by dsimp only [initStateNat, Matrix.of_apply]; split_ifs <;> omega,
   fun c hc => by
     dsimp only [initStateNat] at hc ⊢
     have hcs : c.val = src := by
       by_cases h : c.val = src
       · exact h
       · simp [h] at hc
     simp [hcs],
   fun c hc j hj => by
     dsimp only [initStateNat] at hc ⊢
     have hcs : c.val = src := by
       by_cases h : c.val = src
       · exact h
       · simp [h] at hc
     have hne : j.val ≠ src := by omega
     simp [hne],
   fun c hc j => by
     dsimp only [initStateNat] at hc ⊢
     have hne : c.val ≠ src := fun h => by simp [h] at hc
     simp [hne]⟩

private theorem ghostBasisInv_initStateNat {p n w src : ℕ} (hprime : p.Prime)
    (hsrc_lt : src < w) {S : Set (Fin n)} :
    GhostBasisInv (p := p) S (initStateNat w src).fst (initStateNat w src).snd
      (fun j => if (⟨src, hsrc_lt⟩ : Fin w) = j then 1 else 0) Set.univ := by
  refine ⟨echelonShape_initStateNat hprime.one_lt, fun _ => 1,
    fun _ _ => one_mem _, fun _ _ => Submodule.subset_span (Set.mem_univ _), ?_, fun j => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro α hα c
    have huniq : ∀ x : {c : Fin w // (initStateNat w src).fst c = 1},
        x = ⟨⟨src, hsrc_lt⟩, by simp [initStateNat]⟩ := fun x => by
      have hx := x.property
      dsimp only [initStateNat] at hx
      have hxv : x.val.val = src := by
        by_cases h : x.val.val = src
        · exact h
        · simp [h] at hx
      exact Subtype.ext (Fin.ext hxv)
    rw [Finset.sum_eq_single c (fun x _ hxc => (hxc ((huniq x).trans (huniq c).symm)).elim)
      (fun hc => (hc (Finset.mem_univ c)).elim)] at hα
    simpa [smul_eq_C_mul] using hα
  · rw [Finset.sum_eq_single ⟨src, hsrc_lt⟩]
    · by_cases hj : (⟨src, hsrc_lt⟩ : Fin w) = j
      · subst hj
        simp [initStateNat]
      · have hne : j.val ≠ src := fun h => hj (Fin.ext h.symm)
        simp [hj, hne, initStateNat]
    · intro c _ hc
      have hne : c.val ≠ src := fun h => hc (Fin.ext h)
      simp [initStateNat, hne]
    · simp

private theorem toMvPolynomial_eq_activeCompressed_prod (inst : ModSparseROABP)
    (hwf : inst.WellFormed) :
    let states := inst.activeStates
    let hsrc_lt : states.idxOf inst.src < states.length :=
      List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst inst.src).mpr (Or.inl rfl))
    let hsnk_lt : states.idxOf inst.snk < states.length :=
      List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst inst.snk).mpr (Or.inr (Or.inl rfl)))
    let emb : Fin states.length ↪ Fin inst.width :=
      ⟨fun i => ⟨states[i.val], activeStates_lt_width hwf _ (List.getElem_mem i.isLt)⟩,
       fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff (activeStates_nodup inst)).mp
         (congrArg Fin.val hab))⟩
    inst.toMvPolynomial =
      ((inst.order.zip inst.layers).map fun pair =>
        Matrix.of fun a b =>
          sparseNatLayerMvMatrix inst.modulus inst.numVars inst.width pair.fst pair.snd
            (emb a) (emb b)).prod
        ⟨states.idxOf inst.src, hsrc_lt⟩ ⟨states.idxOf inst.snk, hsnk_lt⟩ := by
  intro states hsrc_lt hsnk_lt emb
  have hemb_src : emb ⟨states.idxOf inst.src, hsrc_lt⟩ = ⟨inst.src, hwf.1⟩ :=
    Fin.ext (List.getElem_idxOf hsrc_lt)
  have hemb_snk : emb ⟨states.idxOf inst.snk, hsnk_lt⟩ = ⟨inst.snk, hwf.2.1⟩ :=
    Fin.ext (List.getElem_idxOf hsnk_lt)
  simp only [ModSparseROABP.toMvPolynomial, hwf.1, hwf.2.1, and_self, ↓reduceDIte]
  rw [← hemb_src, ← hemb_snk]
  symm
  have hmap :
      ((inst.order.zip inst.layers).map fun pair =>
        Matrix.of fun a b =>
          sparseNatLayerMvMatrix inst.modulus inst.numVars inst.width pair.fst pair.snd
            (emb a) (emb b)) =
      ((inst.order.zip inst.layers).map fun pair =>
        sparseNatLayerMvMatrix inst.modulus inst.numVars inst.width pair.fst pair.snd).map
        (fun A => Matrix.of fun x y => A (emb x) (emb y)) := by
    simp [List.map_map, Function.comp_def]
  rw [hmap]
  refine prod_compress_matrices emb _ ?_ ⟨states.idxOf inst.src, hsrc_lt⟩
    ⟨states.idxOf inst.snk, hsnk_lt⟩
  intro A hA i j hne
  obtain ⟨⟨v, L⟩, hvL, rfl⟩ := List.mem_map.mp hA
  have hLmem : L ∈ inst.layers := (List.of_mem_zip hvL).2
  have hvlt : v < inst.numVars := hwf.2.2.2.2.1 v (List.of_mem_zip hvL).1
  simp only [sparseNatLayerMvMatrix, hvlt, ↓reduceDIte, Matrix.map_apply,
    evalSparseNatLayer, Matrix.of_apply] at hne
  have hex : ∃ t ∈ L, t.row = i.val ∧ t.col = j.val := by
    by_contra hnone
    push Not at hnone
    apply hne
    have hsum0 : (L.map fun t =>
        if t.row = i.val ∧ t.col = j.val then
          Polynomial.monomial t.exp (t.coeff : ZMod inst.modulus)
        else 0).sum = 0 :=
      List.sum_eq_zero fun x hx => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        split_ifs with hrc
        · exact (hnone t ht hrc.1 hrc.2).elim
        · rfl
    rw [hsum0, map_zero]
  obtain ⟨t, ht, hrow, hcol⟩ := hex
  have hi_mem : i.val ∈ states := (mem_activeStates_iff inst i.val).mpr
    (Or.inr (Or.inr ⟨L, hLmem, t, ht, Or.inl hrow.symm⟩))
  have hj_mem : j.val ∈ states := (mem_activeStates_iff inst j.val).mpr
    (Or.inr (Or.inr ⟨L, hLmem, t, ht, Or.inr hcol.symm⟩))
  exact ⟨⟨⟨states.idxOf i.val, List.idxOf_lt_length_of_mem hi_mem⟩,
      Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem hi_mem))⟩,
    ⟨⟨states.idxOf j.val, List.idxOf_lt_length_of_mem hj_mem⟩,
      Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem hj_mem))⟩⟩

private theorem activeCompressedLayer_eq_groupedSum (inst : ModSparseROABP)
    (hwf : inst.WellFormed) (v : ℕ) (hv : v < inst.numVars)
    (L : List SparseNatCellTerm) (hL : L ∈ inst.layers) :
    let states := inst.activeStates
    let emb : Fin states.length ↪ Fin inst.width :=
      ⟨fun i => ⟨states[i.val], activeStates_lt_width hwf _ (List.getElem_mem i.isLt)⟩,
       fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff (activeStates_nodup inst)).mp
         (congrArg Fin.val hab))⟩
    let exps := layerActiveExps L
    let groups : Fin exps.length → List GroupedCellTerm := fun g =>
      (L.filter fun t => decide (t.exp = exps[g.val])).map fun t =>
        { row := states.idxOf t.row, col := states.idxOf t.col, coeff := t.coeff % inst.modulus }
    (Matrix.of fun a b =>
      sparseNatLayerMvMatrix inst.modulus inst.numVars inst.width v L (emb a) (emb b)) =
    Matrix.of fun r c =>
      ∑ g : Fin exps.length,
        (((groups g).map fun t =>
          if t.row = r.val ∧ t.col = c.val then (t.coeff : ZMod inst.modulus) else 0).sum •
          (X ⟨v, hv⟩ : MvPolynomial (Fin inst.numVars) (ZMod inst.modulus)) ^ exps[g.val]) := by
  intro states emb exps groups
  refine Matrix.ext fun r c => ?_
  simp only [sparseNatLayerMvMatrix, hv, ↓reduceDIte, Matrix.map_apply,
    evalSparseNatLayer, Matrix.of_apply, map_list_sum, List.map_map]
  let fTerm : SparseNatCellTerm → MvPolynomial (Fin inst.numVars) (ZMod inst.modulus) :=
    fun t => Polynomial.aeval (X ⟨v, hv⟩ : MvPolynomial (Fin inst.numVars) (ZMod inst.modulus))
      (if t.row = (emb r).val ∧ t.col = (emb c).val then
        Polynomial.monomial t.exp (t.coeff : ZMod inst.modulus) else 0)
  have hpart := list_sum_partition_by_key (fun t : SparseNatCellTerm => t.exp) fTerm
    exps (List.nodup_eraseDupsBy_eq _) L
    (fun t ht => (List.mem_eraseDupsBy_eq).mpr (List.mem_map_of_mem ht))
  change (L.map fTerm).sum = _
  rw [hpart]
  have hsum_fin :
      (exps.map fun e => ((L.filter fun t => decide (t.exp = e)).map fTerm).sum).sum =
      ∑ g : Fin exps.length,
        ((L.filter fun t => decide (t.exp = exps[g.val])).map fTerm).sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun i _ _ => by simp
  rw [hsum_fin]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [groups, fTerm, List.map_map, Function.comp_def, List.sum_smul]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have htf := List.mem_filter.mp ht
  have hte : t.exp = exps[g.val] := of_decide_eq_true htf.right
  have hrow_iff : t.row = (emb r).val ↔ states.idxOf t.row = r.val :=
    idxOf_eq_iff_getElem_of_nodup (activeStates_nodup inst)
      ((mem_activeStates_iff inst t.row).mpr (Or.inr (Or.inr ⟨L, hL, t, htf.left, Or.inl rfl⟩))) r
  have hcol_iff : t.col = (emb c).val ↔ states.idxOf t.col = c.val :=
    idxOf_eq_iff_getElem_of_nodup (activeStates_nodup inst)
      ((mem_activeStates_iff inst t.col).mpr (Or.inr (Or.inr ⟨L, hL, t, htf.left, Or.inr rfl⟩))) c
  by_cases hrc : states.idxOf t.row = r.val ∧ states.idxOf t.col = c.val
  · have hrc' : t.row = (emb r).val ∧ t.col = (emb c).val :=
      ⟨hrow_iff.mpr hrc.1, hcol_iff.mpr hrc.2⟩
    rw [ite_eq_left hrc', ite_eq_left hrc, hte, Polynomial.aeval_monomial, algebraMap_eq,
      ZMod.natCast_mod, smul_eq_C_mul]
  · have hrc' : ¬ (t.row = (emb r).val ∧ t.col = (emb c).val) :=
      fun h => hrc ⟨hrow_iff.mp h.1, hcol_iff.mp h.2⟩
    simp [hrc, hrc']

private theorem ghostBasisInv_layerLoop (inst : ModSparseROABP)
    (hprime : inst.modulus.Prime) (hwf : inst.WellFormed) :
    let states := inst.activeStates
    let w := states.length
    let src' := states.idxOf inst.src
    let hsrc_lt : src' < w :=
      List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst inst.src).mpr (Or.inl rfl))
    let emb : Fin w ↪ Fin inst.width :=
      ⟨fun i => ⟨states[i.val], activeStates_lt_width hwf _ (List.getElem_mem i.isLt)⟩,
       fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff (activeStates_nodup inst)).mp
         (congrArg Fin.val hab))⟩
    let compMat (v : ℕ) (L : List SparseNatCellTerm) :
        Matrix (Fin w) (Fin w) (MvPolynomial (Fin inst.numVars) (ZMod inst.modulus)) :=
      Matrix.of fun a b =>
        sparseNatLayerMvMatrix inst.modulus inst.numVars inst.width v L (emb a) (emb b)
    let groupsList := inst.layers.map (groupedLayerTerms inst.modulus states)
    let prefVars (k : ℕ) : Set (Fin inst.numVars) :=
      {x | ∃ i, ∃ _ : i < k, ∃ hi' : i < inst.order.length, inst.order[i]'hi' = x.val}
    let prefVec (k : ℕ) (j : Fin w) : MvPolynomial (Fin inst.numVars) (ZMod inst.modulus) :=
      (((inst.order.zip inst.layers).take k).map fun pair => compMat pair.fst pair.snd).prod
        ⟨src', hsrc_lt⟩ j
    ∀ k (_ : k ≤ inst.layers.length),
      let st := (groupsList.take k).foldl (processLayerNat inst.modulus w) (initStateNat w src')
      GhostBasisInv (prefVars k) st.fst st.snd (prefVec k) Set.univ := by
  intro states w src' hsrc_lt emb compMat groupsList prefVars prefVec k
  induction k with
  | zero =>
    intro _
    simpa only [List.take_zero, List.foldl_nil, prefVec, List.map_nil, List.prod_nil,
      Matrix.one_apply] using ghostBasisInv_initStateNat (S := prefVars 0) hprime hsrc_lt
  | succ k ih =>
    intro hk
    have hk_ord : k < inst.order.length := by
      rw [hwf.2.2.1]
      omega
    let v : ℕ := inst.order[k]'hk_ord
    have hv_lt : v < inst.numVars := hwf.2.2.2.2.1 v (List.getElem_mem hk_ord)
    have hv_notMem : (⟨v, hv_lt⟩ : Fin inst.numVars) ∉ prefVars k := by
      rintro ⟨i, hik, _, hvi⟩
      have hidx := (List.Nodup.getElem_inj_iff hwf.2.2.2.1).mp hvi
      omega
    let L := inst.layers[k]'(by omega)
    have hLmem : L ∈ inst.layers := List.getElem_mem (by omega)
    let exps := layerActiveExps L
    let groups : Fin exps.length → List GroupedCellTerm := fun g =>
      (L.filter fun t => decide (t.exp = exps[g.val])).map fun t =>
        { row := states.idxOf t.row, col := states.idxOf t.col, coeff := t.coeff % inst.modulus }
    have hgroups_wf : ∀ g, ∀ t ∈ groups g, t.row < w ∧ t.col < w := fun g x hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      have htL : t ∈ L := (List.mem_filter.mp ht).left
      exact ⟨List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst t.row).mpr
          (Or.inr (Or.inr ⟨L, hLmem, t, htL, Or.inl rfl⟩))),
        List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst t.col).mpr
          (Or.inr (Or.inr ⟨L, hLmem, t, htL, Or.inr rfl⟩)))⟩
    have hstep := processLayerNat_spec hprime hv_notMem (ih (Nat.le_of_succ_le hk)) exps
      (List.nodup_eraseDupsBy_eq _) groups hgroups_wf
    have hofFn : List.ofFn groups = groupedLayerTerms inst.modulus states L := by
      unfold groupedLayerTerms
      exact List.ext_getElem (by simp [exps]) fun _ _ _ => by simp [groups, exps]
    have htake_g : groupsList.take (k + 1) =
        groupsList.take k ++ [groupedLayerTerms inst.modulus states L] := by
      rw [List.take_succ_eq_append_getElem (by simp [groupsList]; omega)]
      simp [groupsList, L]
    have hpref_vars : insert (⟨v, hv_lt⟩ : Fin inst.numVars) (prefVars k) = prefVars (k + 1) := by
      ext x
      simp only [Set.mem_insert_iff, prefVars, Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | ⟨i, hi, hi', heq⟩)
        · exact ⟨k, Nat.lt_succ_self k, hk_ord, rfl⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, hi', heq⟩
      · rintro ⟨i, hi, hi', heq⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inr ⟨i, hlt, hi', heq⟩
        · exact Or.inl (Fin.ext heq.symm)
    have hpref_vec :
        (fun j => ∑ q : Fin w, prefVec k q * (compMat v L q j)) = prefVec (k + 1) := by
      funext j
      have htake_z : (inst.order.zip inst.layers).take (k + 1) =
          (inst.order.zip inst.layers).take k ++ [(v, L)] := by
        rw [List.take_succ_eq_append_getElem
          (by rw [List.length_zip, hwf.2.2.1, Nat.min_self]; omega)]
        simp [v, L]
      simp only [prefVec, htake_z, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, Matrix.mul_apply]
    dsimp only
    rw [htake_g, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hofFn]
    have hcm := activeCompressedLayer_eq_groupedSum inst hwf v hv_lt L hLmem
    dsimp only at hstep hcm
    rwa [hpref_vars, ← hcm, hpref_vec] at hstep

/-- Pure correctness of `sparseRazShpilkaDecide`: for any prime modulus and structurally
well-formed modular sparse ROABP, `sparseRazShpilkaDecide inst = true` iff
`inst.toMvPolynomial = 0`. -/
theorem sparseRazShpilkaDecide_eq_true_iff (inst : ModSparseROABP)
    (hprime : inst.modulus.Prime) (hwf : inst.WellFormed) :
    sparseRazShpilkaDecide inst = true ↔ inst.toMvPolynomial = 0 := by
  have : Fact inst.modulus.Prime := ⟨hprime⟩
  let states := inst.activeStates
  let w := states.length
  let src' := states.idxOf inst.src
  let snk' := states.idxOf inst.snk
  have hsnk_lt : snk' < w :=
    List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst inst.snk).mpr (Or.inr (Or.inl rfl)))
  let groupsList := inst.layers.map (groupedLayerTerms inst.modulus states)
  have hdone := ghostBasisInv_layerLoop inst hprime hwf inst.layers.length le_rfl
  dsimp only at hdone
  rw [show groupsList.take inst.layers.length = groupsList by simp [groupsList]] at hdone
  set finalState := groupsList.foldl (processLayerNat inst.modulus w) (initStateNat w src')
  obtain ⟨hshF, bF, _, _, hbF_ind, hbF_eq⟩ := hdone
  have htake_z :
      (inst.order.zip inst.layers).take inst.layers.length = inst.order.zip inst.layers :=
    List.take_of_length_le (by rw [List.length_zip, hwf.2.2.1, Nat.min_self])
  have hpoly_eq : inst.toMvPolynomial =
      ∑ c : Fin w, if finalState.fst c = 1 then
        (finalState.snd c ⟨snk', hsnk_lt⟩ : ZMod inst.modulus) • bF c else 0 := by
    rw [toMvPolynomial_eq_activeCompressed_prod inst hwf]
    simpa only [htake_z] using hbF_eq ⟨snk', hsnk_lt⟩
  have hdec : sparseRazShpilkaDecide inst = true ↔
      ∀ u : Fin w, finalState.snd u ⟨snk', hsnk_lt⟩ = 0 := by
    dsimp only [sparseRazShpilkaDecide]
    change ((List.finRange w).all fun u =>
      if hsnk : snk' < w then decide (finalState.snd u ⟨snk', hsnk⟩ = 0) else true) = true ↔ _
    simp only [hsnk_lt, ↓reduceDIte, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq]
  rw [hdec, hpoly_eq]
  refine ⟨fun hall => Finset.sum_eq_zero fun c _ => by simp [hall c], fun hsum0 u => ?_⟩
  have hsum_sub :
      (∑ c : {c : Fin w // finalState.fst c = 1},
        (finalState.snd c.val ⟨snk', hsnk_lt⟩ : ZMod inst.modulus) • bF c.val) = 0 := by
    rw [← Finset.sum_filter] at hsum0
    rw [← hsum0]
    exact Finset.sum_bij (fun c _ => c.val)
      (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun c hc => ⟨⟨c, (Finset.mem_filter.mp hc).right⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  by_cases hu : finalState.fst u = 1
  · have hz := Fintype.linearIndependent_iff.mp hbF_ind
      (fun c => (finalState.snd c.val ⟨snk', hsnk_lt⟩ : ZMod inst.modulus)) hsum_sub ⟨u, hu⟩
    exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz)
      (hshF.U_lt u ⟨snk', hsnk_lt⟩)
  · have hu0 : finalState.fst u = 0 := by
      have := hshF.has_le u
      omega
    exact hshF.inactive_zero u hu0 ⟨snk', hsnk_lt⟩

/-! ## Multi-prime CRT reduction for `IntSparseROABP` -/

/-- Sum of bit-lengths `t.coeff.natAbs.size + 1` over all integer terms (in unary). -/
@[expose] def intCoeffBitBudget (inst : IntSparseROABP) : ℕ :=
  (inst.layers.map fun L => (L.map fun t => t.coeff.natAbs.size + 1).sum).sum

/-- Number of primes needed to certify `inst.toIntMvPolynomial = 0` via CRT. -/
@[expose] def crtNumPrimes (inst : IntSparseROABP) : ℕ :=
  inst.layers.length * (inst.width.size + intCoeffBitBudget inst) + 1

/-- Explicit Chebyshev prime upper bound guaranteeing at least `crtNumPrimes inst` primes. -/
@[expose] def crtPrimeBound (inst : IntSparseROABP) : ℕ :=
  let K := crtNumPrimes inst
  (K + 1) * (2 * Nat.log 2 (K + 1) + 4)

private theorem int_emod_toNat_cast_zmod {p : ℕ} (hp : 0 < p) (z : ℤ) :
    (((z % (p : ℤ)).toNat : ℕ) : ZMod p) = (z : ZMod p) := by
  have hnn : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hp.ne')
  rw [← Int.cast_natCast (R := ZMod p), Int.toNat_of_nonneg hnn, ZMod.intCast_mod]

private theorem reduceMod_wellFormed {inst : IntSparseROABP} (hwf : inst.WellFormed) (p : ℕ) :
    (inst.reduceMod p).WellFormed := by
  obtain ⟨hsrc, hsnk, hlen, hnodup, hvars, hterms⟩ := hwf
  refine ⟨hsrc, hsnk, by simpa [IntSparseROABP.reduceMod] using hlen, hnodup, hvars, ?_⟩
  intro L hL t ht
  simp only [IntSparseROABP.reduceMod, List.mem_map] at hL
  obtain ⟨L₀, hL₀, rfl⟩ := hL
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
  exact hterms L₀ hL₀ t₀ ht₀

private theorem reduceMod_toMvPolynomial {inst : IntSparseROABP} {p : ℕ} (hp : 0 < p) :
    (inst.reduceMod p).toMvPolynomial =
      MvPolynomial.map (Int.castRingHom (ZMod p)) inst.toIntMvPolynomial := by
  unfold ModSparseROABP.toMvPolynomial IntSparseROABP.toIntMvPolynomial IntSparseROABP.reduceMod
  dsimp only
  by_cases h : inst.src < inst.width ∧ inst.snk < inst.width
  · simp only [h.left, h.right, and_self, ↓reduceDIte]
    have hmat :
        ((inst.order.zip (inst.layers.map (List.map fun t =>
          { row := t.row, col := t.col, exp := t.exp, coeff := (t.coeff % (p : ℤ)).toNat }))).map
            fun pair => sparseNatLayerMvMatrix p inst.numVars inst.width pair.fst pair.snd).prod =
        (MvPolynomial.map (Int.castRingHom (ZMod p))).mapMatrix
          ((inst.order.zip inst.layers).map fun pair =>
            sparseIntLayerMvMatrix inst.numVars inst.width pair.fst pair.snd).prod := by
      rw [map_list_prod, List.map_map]
      congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_zip, Function.comp_apply]
      refine Matrix.ext fun r c => ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sparseNatLayerMvMatrix,
        sparseIntLayerMvMatrix]
      by_cases hv : inst.order[i]'(by simp only [List.length_map, List.length_zip] at hi1; omega) <
          inst.numVars
      · simp only [hv, ↓reduceDIte, Matrix.map_apply, evalSparseNatLayer, evalSparseIntLayer,
          Matrix.of_apply, map_list_sum, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
        have hi_ord : i < inst.order.length := by
          simp only [List.length_map, List.length_zip] at hi1; omega
        change (Polynomial.aeval
          (X ⟨inst.order[i]'hi_ord, hv⟩ : MvPolynomial (Fin inst.numVars) (ZMod p))) _ = _
        by_cases hrc : t.row = r.val ∧ t.col = c.val
        · simp [hrc, Polynomial.aeval_monomial, algebraMap_eq, int_emod_toNat_cast_zmod hp]
        · simp [hrc]
      · simp only [hv, ↓reduceDIte, Matrix.one_apply]
        split_ifs <;> simp
    have hent := congrFun (congrFun hmat ⟨inst.src, h.left⟩) ⟨inst.snk, h.right⟩
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply] using hent
  · simp only [h, ↓reduceDIte, map_zero]

private theorem sum_natAbs_lt_two_pow_size (xs : List ℕ) :
    xs.sum < 2 ^ (xs.map fun a => a.size + 1).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.sum_cons, List.map_cons, pow_add]
    have ha : a < 2 ^ a.size := Nat.lt_size_self a
    have h1 : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (xs.map fun a => a.size + 1).sum := Nat.one_le_two_pow
    rw [pow_succ]
    have hmul : 2 ^ a.size + 2 ^ (xs.map fun a => a.size + 1).sum ≤
        2 ^ a.size * 2 * 2 ^ (xs.map fun a => a.size + 1).sum := by
      nlinarith
    exact lt_of_lt_of_le (Nat.add_lt_add ha ih) hmul

private theorem natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem evalSparseIntLayer_coeff_natAbs_lt (inst : IntSparseROABP)
    {L : List SparseIntCellTerm} (hL : L ∈ inst.layers) (r c : Fin inst.width) (e : ℕ) :
    ((evalSparseIntLayer inst.width L r c).coeff e).natAbs < 2 ^ intCoeffBitBudget inst := by
  simp only [evalSparseIntLayer, Matrix.of_apply, Polynomial.coeff_list_sum]
  have hsum_le :
      ((L.map fun t : SparseIntCellTerm => if t.row = r.val ∧ t.col = c.val then
        Polynomial.monomial t.exp t.coeff else 0).map
        fun p : Polynomial ℤ => p.coeff e).sum.natAbs ≤
      (L.map fun t : SparseIntCellTerm => t.coeff.natAbs).sum := by
    clear hL
    induction L with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      have hterm : ((if t.row = r.val ∧ t.col = c.val then
          Polynomial.monomial t.exp t.coeff else 0).coeff e).natAbs ≤ t.coeff.natAbs := by
        split_ifs
        · rw [Polynomial.coeff_monomial, Finsupp.single_apply]
          split_ifs <;> omega
        · simp
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hterm ih)
  have hlt_L : (L.map fun t => t.coeff.natAbs).sum <
      2 ^ (L.map fun t => t.coeff.natAbs.size + 1).sum := by
    simpa [List.map_map, Function.comp_def] using
      sum_natAbs_lt_two_pow_size (L.map fun t => t.coeff.natAbs)
  have hle_B : (L.map fun t => t.coeff.natAbs.size + 1).sum ≤ intCoeffBitBudget inst :=
    List.le_sum_of_mem (List.mem_map_of_mem hL)
  exact lt_of_le_of_lt hsum_le (lt_of_lt_of_le hlt_L (Nat.pow_le_pow_right (by decide) hle_B))

private theorem matrixList_prod_natAbs_lt {w B : ℕ}
    (As : List (Matrix (Fin w) (Fin w) ℤ))
    (hAs : ∀ A ∈ As, ∀ r c, (A r c).natAbs < 2 ^ B) (r c : Fin w) :
    (As.prod r c).natAbs < 2 ^ (As.length * (w.size + B) + 1) := by
  induction As generalizing r c with
  | nil =>
    simp only [List.prod_nil, List.length_nil, zero_mul, zero_add, pow_one, Matrix.one_apply]
    split_ifs <;> decide
  | cons A Bs ih =>
    have hA := hAs A List.mem_cons_self
    have hBs := fun q => ih (fun X hX => hAs X (List.mem_cons_of_mem A hX)) q c
    rw [List.prod_cons, Matrix.mul_apply, List.length_cons]
    have habs : (∑ q : Fin w, A r q * Bs.prod q c).natAbs ≤
        ∑ q : Fin w, (A r q).natAbs * (Bs.prod q c).natAbs :=
      (natAbs_finset_sum_le _ _).trans (by simp [Int.natAbs_mul])
    have hsum_le :
        (∑ q : Fin w, (A r q).natAbs * (Bs.prod q c).natAbs) ≤
        w * (2 ^ B * 2 ^ (Bs.length * (w.size + B) + 1)) := by
      calc ∑ q : Fin w, (A r q).natAbs * (Bs.prod q c).natAbs
          ≤ ∑ _q : Fin w, (2 ^ B * 2 ^ (Bs.length * (w.size + B) + 1)) :=
            Finset.sum_le_sum fun q _ => Nat.mul_le_mul (hA r q).le (hBs q).le
        _ = w * (2 ^ B * 2 ^ (Bs.length * (w.size + B) + 1)) := by simp
    calc (∑ q : Fin w, A r q * Bs.prod q c).natAbs
        ≤ w * (2 ^ B * 2 ^ (Bs.length * (w.size + B) + 1)) := habs.trans hsum_le
      _ < 2 ^ w.size * (2 ^ B * 2 ^ (Bs.length * (w.size + B) + 1)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self w) (by positivity)
      _ = 2 ^ ((Bs.length + 1) * (w.size + B) + 1) := by
          rw [← pow_add, ← pow_add]
          congr 1
          ring

private theorem toRatMvPolynomial_eq_roabpProd (inst : IntSparseROABP) (hwf : inst.WellFormed) :
    let Mq : Fin inst.numVars → Matrix (Fin inst.width) (Fin inst.width) (Polynomial ℚ) :=
      fun i =>
        if i.val ∈ inst.order then
          (evalSparseIntLayer inst.width (inst.layers.getD (inst.order.idxOf i.val) [])).map
            (Polynomial.map (Int.castRingHom ℚ))
        else 1
    let lFin : List (Fin inst.numVars) :=
      inst.order.attach.map fun x => ⟨x.val, hwf.2.2.2.2.1 x.val x.property⟩
    inst.toRatMvPolynomial = roabpProd Mq lFin ⟨inst.src, hwf.1⟩ ⟨inst.snk, hwf.2.1⟩ := by
  intro Mq lFin
  simp only [IntSparseROABP.toRatMvPolynomial, IntSparseROABP.toIntMvPolynomial,
    hwf.1, hwf.2.1, and_self, ↓reduceDIte, roabpProd]
  have hmat :
      (MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix
        ((inst.order.zip inst.layers).map fun pair =>
          sparseIntLayerMvMatrix inst.numVars inst.width pair.fst pair.snd).prod =
      (lFin.map fun i => (Mq i).map
        (Polynomial.aeval (X i : MvPolynomial (Fin inst.numVars) ℚ))).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (list_zip_map_eq_attach_map hwf.2.2.1 hwf.2.2.2.2.1
      (fun pair => (MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix
        (sparseIntLayerMvMatrix inst.numVars inst.width pair.fst pair.snd))
      (fun i => (Mq i).map (Polynomial.aeval (X i : MvPolynomial (Fin inst.numVars) ℚ)))
      fun k hk => by
        obtain ⟨hkL, hv, hmem, hidx⟩ := getElem_order_specs hwf.2.2.1 hwf.2.2.2.1 hwf.2.2.2.2.1 hk
        refine Matrix.ext fun r c => ?_
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sparseIntLayerMvMatrix, hv,
          ↓reduceDIte, Mq, hmem, ↓reduceIte, hidx, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hkL, Option.getD_some]
        generalize evalSparseIntLayer inst.width inst.layers[k] r c = p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
        | monomial e a => simp [Polynomial.aeval_monomial, algebraMap_eq])
  have hent := congrFun (congrFun hmat ⟨inst.src, hwf.1⟩) ⟨inst.snk, hwf.2.1⟩
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply] using hent

private theorem toIntMvPolynomial_coeff_lt (inst : IntSparseROABP) (hwf : inst.WellFormed)
    (m : Fin inst.numVars →₀ ℕ) :
    (inst.toIntMvPolynomial.coeff m).natAbs < 2 ^ crtNumPrimes inst := by
  let Mq : Fin inst.numVars → Matrix (Fin inst.width) (Fin inst.width) (Polynomial ℚ) :=
    fun i =>
      if i.val ∈ inst.order then
        (evalSparseIntLayer inst.width (inst.layers.getD (inst.order.idxOf i.val) [])).map
          (Polynomial.map (Int.castRingHom ℚ))
      else 1
  let lFin : List (Fin inst.numVars) :=
    inst.order.attach.map fun x => ⟨x.val, hwf.2.2.2.2.1 x.val x.property⟩
  have hlFin_nodup : lFin.Nodup :=
    List.Nodup.map (fun _ _ hab => Subtype.ext (congrArg Fin.val hab))
      (List.nodup_attach.mpr hwf.2.2.2.1)
  have hcast_coeff : ((inst.toIntMvPolynomial.coeff m : ℤ) : ℚ) =
      (roabpProd Mq lFin ⟨inst.src, hwf.1⟩ ⟨inst.snk, hwf.2.1⟩).coeff m := by
    rw [← toRatMvPolynomial_eq_roabpProd inst hwf, IntSparseROABP.toRatMvPolynomial,
      MvPolynomial.coeff_map]
    rfl
  by_cases hall : ∀ i ∉ lFin, m i = 0
  · rw [coeff_roabpProd Mq hlFin_nodup m hall] at hcast_coeff
    let As : List (Matrix (Fin inst.width) (Fin inst.width) ℤ) :=
      (inst.order.zip inst.layers).map fun pair =>
        if hv : pair.fst < inst.numVars then
          (evalSparseIntLayer inst.width pair.snd).map fun p => p.coeff (m ⟨pair.fst, hv⟩)
        else 0
    have hAs_len : As.length = inst.layers.length := by simp [As, hwf.2.2.1]
    have hAs_eq : ((As.prod ⟨inst.src, hwf.1⟩ ⟨inst.snk, hwf.2.1⟩ : ℤ) : ℚ) =
        (lFin.map fun i => layerCoeff Mq i (m i)).prod ⟨inst.src, hwf.1⟩ ⟨inst.snk, hwf.2.1⟩ := by
      have hmat :
          (Int.castRingHom ℚ).mapMatrix As.prod =
            (lFin.map fun i => layerCoeff Mq i (m i)).prod := by
        rw [map_list_prod]
        congr 1
        have hlen1 : (inst.order.zip inst.layers).length = inst.order.length := by
          rw [List.length_zip, hwf.2.2.1, Nat.min_self]
        refine List.ext_getElem (by simp [As, hlen1, lFin]) fun k hk1 hk2 => ?_
        have hk : k < inst.order.length := by simpa [As, hlen1] using hk1
        obtain ⟨hkL, hv, hmem, hidx⟩ := getElem_order_specs hwf.2.2.1 hwf.2.2.2.1 hwf.2.2.2.2.1 hk
        rw [List.getElem_map, List.getElem_map, List.getElem_map]
        refine Matrix.ext fun r c => ?_
        simp only [List.getElem_zip, RingHom.mapMatrix_apply, Matrix.map_apply, hv, ↓reduceDIte,
          lFin, List.getElem_map, List.getElem_attach, layerCoeff, Mq, hmem, ↓reduceIte, hidx,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL, Option.getD_some,
          Polynomial.coeff_map]
      have hent := congrFun (congrFun hmat ⟨inst.src, hwf.1⟩) ⟨inst.snk, hwf.2.1⟩
      simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] using hent
    rw [Int.cast_injective (hcast_coeff.trans hAs_eq.symm)]
    have hbd := matrixList_prod_natAbs_lt As (fun A hA r c => by
      obtain ⟨⟨v, L⟩, hvL, rfl⟩ := List.mem_map.mp hA
      have hv : v < inst.numVars := hwf.2.2.2.2.1 v (List.of_mem_zip hvL).1
      simp only [hv, ↓reduceDIte, Matrix.map_apply]
      exact evalSparseIntLayer_coeff_natAbs_lt inst (List.of_mem_zip hvL).2 r c (m ⟨v, hv⟩))
      ⟨inst.src, hwf.1⟩ ⟨inst.snk, hwf.2.1⟩
    simpa only [hAs_len, crtNumPrimes] using hbd
  · push Not at hall
    obtain ⟨i, hi, hmi⟩ := hall
    rw [coeff_roabpProd_eq_zero Mq lFin hi hmi] at hcast_coeff
    have h0 : inst.toIntMvPolynomial.coeff m = 0 :=
      Int.cast_injective (by simpa only [Int.cast_zero] using hcast_coeff)
    rw [h0, Int.natAbs_zero]
    positivity

/-- Zero-swell multi-prime CRT criterion: a well-formed integer-coefficient sparse ROABP over `ℚ`
is identically zero iff its reduction modulo every prime `p ≤ crtPrimeBound inst` is zero. -/
theorem toRatMvPolynomial_eq_zero_iff_forall_prime_le (inst : IntSparseROABP)
    (hwf : inst.WellFormed) :
    inst.toRatMvPolynomial = 0 ↔
      ∀ p ≤ crtPrimeBound inst, p.Prime → (inst.reduceMod p).toMvPolynomial = 0 := by
  have hrat_iff : inst.toRatMvPolynomial = 0 ↔ inst.toIntMvPolynomial = 0 := by
    constructor
    · intro h
      ext m
      have hm : ((inst.toIntMvPolynomial.coeff m : ℤ) : ℚ) = 0 := by
        have h1 := MvPolynomial.coeff_map (Int.castRingHom ℚ) inst.toIntMvPolynomial m
        have h2 := congrArg (fun f : MvPolynomial (Fin inst.numVars) ℚ => f.coeff m) h
        have h3 : (MvPolynomial.map (Int.castRingHom ℚ) inst.toIntMvPolynomial).coeff m = 0 := by
          simpa [IntSparseROABP.toRatMvPolynomial] using h2
        simpa [Int.coe_castRingHom] using h1.symm.trans h3
      exact Int.cast_injective (by
        simpa only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Int.cast_zero] using hm)
    · intro h
      simp [IntSparseROABP.toRatMvPolynomial, h]
  rw [hrat_iff]
  constructor
  · intro h0 p _ hp
    rw [reduceMod_toMvPolynomial hp.pos, h0, map_zero]
    rfl
  · intro hall
    by_contra hne
    have hex : ∃ m : Fin inst.numVars →₀ ℕ, inst.toIntMvPolynomial.coeff m ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (MvPolynomial.ext _ _ fun m => by
        simpa [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using h m)
    obtain ⟨m, hm⟩ := hex
    set a := (inst.toIntMvPolynomial.coeff m).natAbs
    have ha_pos : 0 < a := Int.natAbs_pos.mpr hm
    have ha_lt : a < 2 ^ crtNumPrimes inst := toIntMvPolynomial_coeff_lt inst hwf m
    have hdvd_each : ∀ p ∈ Nat.primesLE (crtPrimeBound inst), p ∣ a := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
      have hp_le : p ≤ crtPrimeBound inst := Nat.le_of_mem_primesLE hp
      have hz := hall p hp_le hp_prime
      rw [reduceMod_toMvPolynomial hp_prime.pos] at hz
      have hcm : ((inst.toIntMvPolynomial.coeff m : ℤ) : ZMod p) = 0 := by
        have h1 := MvPolynomial.coeff_map (Int.castRingHom (ZMod p)) inst.toIntMvPolynomial m
        have h2 := congrArg (fun f : MvPolynomial (Fin inst.numVars) (ZMod p) => f.coeff m) hz
        have h3 : (MvPolynomial.map (Int.castRingHom (ZMod p))
            inst.toIntMvPolynomial).coeff m = 0 := by
          exact h2.trans rfl
        simpa [Int.coe_castRingHom] using h1.symm.trans h3
      have hdvdZ : (p : ℤ) ∣ inst.toIntMvPolynomial.coeff m :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcm
      exact Int.natCast_dvd.mp hdvdZ
    have hprod_dvd : (∏ p ∈ Nat.primesLE (crtPrimeBound inst), p) ∣ a := by
      refine Finset.prod_primes_dvd a (fun p hp => (Nat.prime_of_mem_primesLE hp).prime) hdvd_each
    have hprod_ge : 2 ^ crtNumPrimes inst ≤ ∏ p ∈ Nat.primesLE (crtPrimeBound inst), p := by
      have hcard := Nat.le_card_primesLE_mul_log (crtNumPrimes inst)
      calc 2 ^ crtNumPrimes inst
          ≤ 2 ^ (Nat.primesLE (crtPrimeBound inst)).card :=
            Nat.pow_le_pow_right (by decide) hcard
        _ = ∏ _p ∈ Nat.primesLE (crtPrimeBound inst), 2 := by simp
        _ ≤ ∏ p ∈ Nat.primesLE (crtPrimeBound inst), p :=
            Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primesLE hp).two_le
    exact (hprod_ge.trans (Nat.le_of_dvd ha_pos hprod_dvd)).not_gt ha_lt

/-! ## Canonical 28-register WordRAM sparse Raz–Shpilka implementation -/

-- Register allocation for the 28-register standard-basis sparse Raz–Shpilka decider.
namespace Reg

/-- Constant `0`. -/
private abbrev zero : Fin 28 := 0
/-- Constant `1`. -/
private abbrev one : Fin 28 := 1
/-- Prime modulus `p`. -/
private abbrev pReg : Fin 28 := 2
/-- Effective state width `w`. -/
private abbrev wReg : Fin 28 := 3
/-- Square width `w * w`. -/
private abbrev w2Reg : Fin 28 := 4
/-- Base address of `currHas[0 .. w - 1]`. -/
private abbrev currHasBase : Fin 28 := 5
/-- Base address of `currU[0 .. w * w - 1]`. -/
private abbrev currUBase : Fin 28 := 6
/-- Base address of `nextHas[0 .. w - 1]`. -/
private abbrev nextHasBase : Fin 28 := 7
/-- Base address of `nextU[0 .. w * w - 1]`. -/
private abbrev nextUBase : Fin 28 := 8
/-- Base address of temporary group matrix `W[0 .. w * w - 1]`. -/
private abbrev wMatBase : Fin 28 := 9
/-- Stream read cursor into the encoded input array. -/
private abbrev cursor : Fin 28 := 10
/-- Remaining layers counter. -/
private abbrev layersRem : Fin 28 := 11
/-- Remaining exponent groups in the current layer. -/
private abbrev groupsRem : Fin 28 := 12
/-- Remaining sparse terms in the current exponent group. -/
private abbrev termsRem : Fin 28 := 13
/-- Row loop index `u`. -/
private abbrev uReg : Fin 28 := 14
/-- Pivot column loop index `c`. -/
private abbrev cReg : Fin 28 := 15
/-- Inner column loop index `j`. -/
private abbrev jReg : Fin 28 := 16
/-- Row base pointer / current term row / copy destination. -/
private abbrev rowBase : Fin 28 := 17
/-- Pivot row base pointer / current term col / copy source. -/
private abbrev pivBase : Fin 28 := 18
/-- Scratch A: factor, pivot index, term coefficient, or `modPow` base. -/
private abbrev tmpA : Fin 28 := 19
/-- Scratch B: negated factor, `W` row pointer, or `modPow` exponent. -/
private abbrev tmpB : Fin 28 := 20
/-- Scratch C: slice length, pivot-found flag, or `modPow` result. -/
private abbrev tmpC : Fin 28 := 21
/-- Scratch D: `modPow` bit or `currU` row pointer. -/
private abbrev tmpD : Fin 28 := 22
/-- Scratch memory address 1. -/
private abbrev addr1 : Fin 28 := 23
/-- Scratch memory address 2. -/
private abbrev addr2 : Fin 28 := 24
/-- Scratch loaded value 1. -/
private abbrev val1 : Fin 28 := 25
/-- Scratch loaded value 2. -/
private abbrev val2 : Fin 28 := 26
/-- Halting output register (`1` if polynomial is identically zero, `0` otherwise). -/
private abbrev outReg : Fin 28 := 27

end Reg

open Reg

private def zeroSliceBody : Code .standard 28 := ram[
  addr1 ← rowBase + jReg;
  *addr1 ← zero;
  jReg ← jReg + one ]

private def zeroSliceCode : Code .standard 28 := ram[
  jReg ← zero;
  ⟪.loop (.lt jReg tmpC) zeroSliceBody⟫ ]

private def copySliceBody : Code .standard 28 := ram[
  addr1 ← pivBase + jReg;
  val1 ← *addr1;
  addr2 ← rowBase + jReg;
  *addr2 ← val1;
  jReg ← jReg + one ]

private def copySliceCode : Code .standard 28 := ram[
  jReg ← zero;
  ⟪.loop (.lt jReg tmpC) copySliceBody⟫ ]

private def modPowBody : Code .standard 28 := ram[
  tmpD ← tmpB &&& one;
  if tmpD = one then [
    tmpC ← tmpC * tmpA;
    tmpC ← tmpC % pReg
  ] else [
    tmpC ← tmpC
  ];
  tmpA ← tmpA * tmpA;
  tmpA ← tmpA % pReg;
  tmpB ← tmpB >>> one ]

private def modPowCode : Code .standard 28 := ram[
  tmpC ← one;
  ⟪.loop (.lt zero tmpB) modPowBody⟫ ]

private def reduceRowInnerBody : Code .standard 28 := ram[
  addr1 ← pivBase + jReg;
  val1 ← *addr1;
  val1 ← tmpB * val1;
  addr2 ← rowBase + jReg;
  val2 ← *addr2;
  val2 ← val2 + val1;
  val2 ← val2 % pReg;
  *addr2 ← val2;
  jReg ← jReg + one ]

private def reduceRowInnerCode : Code .standard 28 := ram[
  jReg ← zero;
  ⟪.loop (.lt jReg wReg) reduceRowInnerBody⟫ ]

private def reduceRowOuterBody : Code .standard 28 := ram[
  addr1 ← nextHasBase + cReg;
  val1 ← *addr1;
  if val1 = one then [
    addr2 ← rowBase + cReg;
    tmpA ← *addr2;
    tmpB ← pReg - tmpA;
    tmpB ← tmpB % pReg;
    ⟪reduceRowInnerCode⟫
  ] else [
    tmpA ← tmpA
  ];
  pivBase ← pivBase + wReg;
  cReg ← cReg + one ]

private def reduceRowCode : Code .standard 28 := ram[
  cReg ← zero;
  pivBase ← nextUBase;
  ⟪.loop (.lt cReg wReg) reduceRowOuterBody⟫ ]

private def findPivotBody : Code .standard 28 := ram[
  if tmpC = zero then [
    addr1 ← rowBase + cReg;
    val1 ← *addr1;
    if zero < val1 then [
      tmpC ← one;
      tmpA ← cReg
    ] else [
      tmpC ← tmpC
    ]
  ] else [
    tmpC ← tmpC
  ];
  cReg ← cReg + one ]

private def findPivotCode : Code .standard 28 := ram[
  tmpC ← zero;
  tmpA ← zero;
  cReg ← zero;
  ⟪.loop (.lt cReg wReg) findPivotBody⟫ ]

private def normRowBody : Code .standard 28 := ram[
  addr1 ← rowBase + jReg;
  val1 ← *addr1;
  val1 ← val1 * tmpC;
  val1 ← val1 % pReg;
  addr2 ← pivBase + jReg;
  *addr2 ← val1;
  jReg ← jReg + one ]

private def insertPivotCode : Code .standard 28 := ram[
  addr1 ← nextHasBase + tmpA;
  *addr1 ← one;
  val1 ← tmpA * wReg;
  pivBase ← nextUBase + val1;
  addr2 ← rowBase + tmpA;
  tmpA ← *addr2;
  tmpB ← #2;
  tmpB ← pReg - tmpB;
  ⟪modPowCode⟫;
  jReg ← zero;
  ⟪.loop (.lt jReg wReg) normRowBody⟫ ]

private def insertRowCode : Code .standard 28 := ram[
  ⟪reduceRowCode⟫;
  ⟪findPivotCode⟫;
  if tmpC = one then [
    ⟪insertPivotCode⟫
  ] else [
    tmpC ← tmpC
  ] ]

private def termRowBody : Code .standard 28 := ram[
  addr1 ← tmpD + rowBase;
  val1 ← *addr1;
  val1 ← val1 * tmpA;
  val1 ← val1 % pReg;
  addr2 ← tmpB + pivBase;
  val2 ← *addr2;
  val2 ← val2 + val1;
  val2 ← val2 % pReg;
  *addr2 ← val2;
  tmpD ← tmpD + wReg;
  tmpB ← tmpB + wReg;
  uReg ← uReg + one ]

private def termBody : Code .standard 28 := ram[
  rowBase ← *cursor;
  cursor ← cursor + one;
  pivBase ← *cursor;
  cursor ← cursor + one;
  tmpA ← *cursor;
  cursor ← cursor + one;
  uReg ← zero;
  tmpD ← currUBase;
  tmpB ← wMatBase;
  ⟪.loop (.lt uReg wReg) termRowBody⟫;
  termsRem ← termsRem - one ]

private def insertAllRowsBody : Code .standard 28 := ram[
  ⟪insertRowCode⟫;
  rowBase ← rowBase + wReg;
  uReg ← uReg + one ]

private def groupBody : Code .standard 28 := ram[
  rowBase ← wMatBase;
  tmpC ← w2Reg;
  ⟪zeroSliceCode⟫;
  termsRem ← *cursor;
  cursor ← cursor + one;
  ⟪.loop (.lt zero termsRem) termBody⟫;
  uReg ← zero;
  rowBase ← wMatBase;
  ⟪.loop (.lt uReg wReg) insertAllRowsBody⟫;
  groupsRem ← groupsRem - one ]

private def layerBody : Code .standard 28 := ram[
  rowBase ← nextHasBase;
  tmpC ← wReg;
  ⟪zeroSliceCode⟫;
  rowBase ← nextUBase;
  tmpC ← w2Reg;
  ⟪zeroSliceCode⟫;
  groupsRem ← *cursor;
  cursor ← cursor + one;
  ⟪.loop (.lt zero groupsRem) groupBody⟫;
  rowBase ← currHasBase;
  pivBase ← nextHasBase;
  tmpC ← wReg;
  ⟪copySliceCode⟫;
  rowBase ← currUBase;
  pivBase ← nextUBase;
  tmpC ← w2Reg;
  ⟪copySliceCode⟫;
  layersRem ← layersRem - one ]

private def checkSnkBody : Code .standard 28 := ram[
  addr1 ← tmpD + tmpA;
  val1 ← *addr1;
  if zero < val1 then [
    outReg ← zero
  ] else [
    outReg ← outReg
  ];
  tmpD ← tmpD + wReg;
  uReg ← uReg + one ]

private def setupCode : Code .standard 28 := ram[
  zero ← #0;
  one ← #1;
  val1 ← *zero;
  pReg ← *one;
  addr1 ← #2;
  wReg ← *addr1;
  addr1 ← #3;
  tmpA ← *addr1;
  addr1 ← #5;
  layersRem ← *addr1;
  w2Reg ← wReg * wReg;
  currHasBase ← val1 + one;
  currUBase ← currHasBase + wReg;
  nextHasBase ← currUBase + w2Reg;
  nextUBase ← nextHasBase + wReg;
  wMatBase ← nextUBase + w2Reg;
  cursor ← #6;
  addr1 ← currHasBase + tmpA;
  *addr1 ← one;
  val2 ← tmpA * wReg;
  addr2 ← currUBase + val2;
  addr2 ← addr2 + tmpA;
  *addr2 ← one ]

private def finalCheckCode : Code .standard 28 := ram[
  addr1 ← #4;
  tmpA ← *addr1;
  outReg ← one;
  uReg ← zero;
  tmpD ← currUBase;
  ⟪.loop (.lt uReg wReg) checkSnkBody⟫ ]

/-- Structured 28-register standard-basis WordRAM code for sparse Raz–Shpilka PIT. -/
private def sparseRazShpilkaCode : Code .standard 28 := ram[
  ⟪setupCode⟫;
  ⟪.loop (.lt zero layersRem) layerBody⟫;
  ⟪finalCheckCode⟫ ]

/-- Compiled 28-register standard-basis WordRAM program for modular sparse Raz–Shpilka PIT. -/
def sparseRazShpilkaProgram : Program .standard 28 :=
  sparseRazShpilkaCode.program outReg

private theorem not_readsWidth_sparseRazShpilkaCode : ¬sparseRazShpilkaCode.ReadsWidth := by
  decide

/-- `sparseRazShpilkaProgram` never reads the physical machine word width `width%`. -/
theorem not_readsWidth_sparseRazShpilkaProgram : ¬sparseRazShpilkaProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_sparseRazShpilkaCode outReg

private theorem isRandFree_sparseRazShpilkaCode : sparseRazShpilkaCode.IsRandFree := by
  decide

/-- `sparseRazShpilkaProgram` is completely deterministic (`rand`-free). -/
theorem isRandFree_sparseRazShpilkaProgram : sparseRazShpilkaProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_sparseRazShpilkaCode

/-! ## WordRAM memory views and verified subroutine contracts -/

private def VecMem (mem : ℕ → ℕ) (base len : ℕ) (v : Fin len → ℕ) : Prop :=
  ∀ i : Fin len, mem (base + i.val) = v i

private def MatMem (mem : ℕ → ℕ) (base w : ℕ) (M : Matrix (Fin w) (Fin w) ℕ) : Prop :=
  ∀ i j : Fin w, mem (base + i.val * w + j.val) = M i j

private def FrameOutside (lo hi : ℕ) (mem₀ mem₁ : ℕ → ℕ) : Prop :=
  ∀ a, ¬(lo ≤ a ∧ a < hi) → mem₁ a = mem₀ a

private theorem vecMem_frame {mem₀ mem₁ : ℕ → ℕ} {base len lo hi : ℕ} {v : Fin len → ℕ}
    (hv : VecMem mem₀ base len v) (hf : FrameOutside lo hi mem₀ mem₁)
    (hdisj : base + len ≤ lo ∨ hi ≤ base) : VecMem mem₁ base len v := by
  intro i
  rw [hf (base + i.val) (by omega)]
  exact hv i

private theorem fin_mul_add_lt {w i j : ℕ} (hi : i < w) (hj : j < w) : i * w + j < w * w := by
  calc i * w + j < i * w + w := Nat.add_lt_add_left hj _
    _ = (i + 1) * w := by ring
    _ ≤ w * w := Nat.mul_le_mul_right w hi

private theorem fin_mul_add_inj {w i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ < w) (hj₂ : j₂ < w)
    (h : i₁ * w + j₁ = i₂ * w + j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hwpos : 0 < w := Nat.zero_lt_of_lt hj₁
  have hdiv := congrArg (· / w) h
  have hmod := congrArg (· % w) h
  rw [Nat.mul_comm i₁ w, Nat.mul_add_div hwpos, Nat.div_eq_of_lt hj₁, Nat.add_zero,
    Nat.mul_comm i₂ w, Nat.mul_add_div hwpos, Nat.div_eq_of_lt hj₂, Nat.add_zero] at hdiv
  rw [Nat.mul_comm i₁ w, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₁,
    Nat.mul_comm i₂ w, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₂] at hmod
  exact ⟨hdiv, hmod⟩

private theorem take_succ_finRange {w k : ℕ} (hk : k < w) :
    (List.finRange w).take (k + 1) = (List.finRange w).take k ++ [⟨k, hk⟩] := by
  rw [List.take_succ_eq_append_getElem (by simp [hk])]
  simp

private theorem ne_of_val_lt {i : Fin 28} (r : Fin 28) {k : ℕ} (hi : i.val < k) (hr : k ≤ r.val) :
    i ≠ r :=
  fun h => Nat.not_lt_of_ge hr (h ▸ hi)

private theorem ne_of_lt_or_out {i : Fin 28} (r : Fin 28) {k : ℕ}
    (hi : i.val < k ∨ i = outReg) (hr : k ≤ r.val ∧ r ≠ outReg) : i ≠ r := by
  rcases hi with h | rfl
  · exact ne_of_val_lt r h hr.1
  · exact hr.2.symm

private theorem ne_of_keep15 {i : Fin 28} (r : Fin 28)
    (hi : i.val < 15 ∨ i = rowBase ∨ i = outReg)
    (hr : 15 ≤ r.val ∧ r ≠ rowBase ∧ r ≠ outReg) : i ≠ r := by
  rcases hi with h | rfl | rfl
  · exact ne_of_val_lt r h hr.1
  · exact hr.2.1.symm
  · exact hr.2.2.symm

private theorem ne_of_lt_ne_cur {i : Fin 28} (r : Fin 28) {k : ℕ}
    (hi : i.val < k ∧ i ≠ cursor ∨ i = outReg) (hr : k ≤ r.val ∧ r ≠ outReg) : i ≠ r := by
  rcases hi with ⟨h, _⟩ | rfl
  · exact ne_of_val_lt r h hr.1
  · exact hr.2.symm

private theorem lt_or_out_of_lt_ne_cur {i : Fin 28} {k m : ℕ} (hkm : k ≤ m)
    (hi : i.val < k ∧ i ≠ cursor ∨ i = outReg) : i.val < m ∨ i = outReg := by
  rcases hi with ⟨h, _⟩ | h
  · exact Or.inl (Nat.lt_of_lt_of_le h hkm)
  · exact Or.inr h

private theorem ne_cursor_of_lt_ne_cur {i : Fin 28} {k : ℕ}
    (hi : i.val < k ∧ i ≠ cursor ∨ i = outReg) : i ≠ cursor := by
  rcases hi with ⟨_, hc⟩ | rfl
  · exact hc
  · decide

private theorem set_regs_of_val_lt {i : Fin 28} (r : Fin 28) {k : ℕ}
    (hi : i.val < k) (hr : k ≤ r.val) (x : Data 28) (v : ℕ) :
    (x.set r v).regs i = x.regs i :=
  Data.set_regs_of_ne (ne_of_val_lt r hi hr) v

private theorem set_regs_of_lt_or_out {i : Fin 28} (r : Fin 28) {k : ℕ}
    (hi : i.val < k ∨ i = outReg) (hr : k ≤ r.val ∧ r ≠ outReg) (x : Data 28) (v : ℕ) :
    (x.set r v).regs i = x.regs i :=
  Data.set_regs_of_ne (ne_of_lt_or_out r hi hr) v

private theorem set_regs_of_keep15 {i : Fin 28} (r : Fin 28)
    (hi : i.val < 15 ∨ i = rowBase ∨ i = outReg)
    (hr : 15 ≤ r.val ∧ r ≠ rowBase ∧ r ≠ outReg) (x : Data 28) (v : ℕ) :
    (x.set r v).regs i = x.regs i :=
  Data.set_regs_of_ne (ne_of_keep15 r hi hr) v

private theorem set_regs_of_lt_ne_cur {i : Fin 28} (r : Fin 28) {k : ℕ}
    (hi : i.val < k ∧ i ≠ cursor ∨ i = outReg) (hr : k ≤ r.val ∧ r ≠ outReg)
    (x : Data 28) (v : ℕ) : (x.set r v).regs i = x.regs i :=
  Data.set_regs_of_ne (ne_of_lt_ne_cur r hi hr) v

private theorem set_regs_cursor_of_lt_ne_cur {i : Fin 28} {k : ℕ}
    (hi : i.val < k ∧ i ≠ cursor ∨ i = outReg) (x : Data 28) (v : ℕ) :
    (x.set cursor v).regs i = x.regs i :=
  Data.set_regs_of_ne (ne_cursor_of_lt_ne_cur hi) v

private theorem matMem_frame {mem₀ mem₁ : ℕ → ℕ} {base w lo hi : ℕ}
    {M : Matrix (Fin w) (Fin w) ℕ} (hM : MatMem mem₀ base w M)
    (hf : FrameOutside lo hi mem₀ mem₁) (hdisj : base + w * w ≤ lo ∨ hi ≤ base) :
    MatMem mem₁ base w M := by
  intro i j
  have hlt := fin_mul_add_lt i.isLt j.isLt
  rw [hf (base + i.val * w + j.val) (by omega)]
  exact hM i j

private theorem holdsList_frame {mem₀ mem₁ : ℕ → ℕ} {base lo hi : ℕ} {xs : List ℕ}
    (hl : Block.HoldsList base xs mem₀) (hf : FrameOutside lo hi mem₀ mem₁)
    (hdisj : base + xs.length ≤ lo ∨ hi ≤ base) : Block.HoldsList base xs mem₁ :=
  hl.frame fun a ha1 ha2 => hf a (by omega)

/-- Fixed header/base register invariant preserved throughout the main loops. -/
private structure CoreRegs (p w workBase : ℕ) (x : Data 28) : Prop where
  hzero : x.regs zero = 0
  hone : x.regs one = 1
  hp : x.regs pReg = p
  hw : x.regs wReg = w
  hw2 : x.regs w2Reg = w * w
  hch : x.regs currHasBase = workBase
  hcu : x.regs currUBase = workBase + w
  hnh : x.regs nextHasBase = workBase + w + w * w
  hnu : x.regs nextUBase = workBase + 2 * w + w * w
  hwm : x.regs wMatBase = workBase + 2 * w + 2 * (w * w)

private theorem coreRegs_of_eq {p w workBase : ℕ} {x y : Data 28}
    (h : CoreRegs p w workBase x) (heq : ∀ i : Fin 28, i.val < 10 → y.regs i = x.regs i) :
    CoreRegs p w workBase y where
  hzero := (heq zero (by decide)).trans h.hzero
  hone := (heq one (by decide)).trans h.hone
  hp := (heq pReg (by decide)).trans h.hp
  hw := (heq wReg (by decide)).trans h.hw
  hw2 := (heq w2Reg (by decide)).trans h.hw2
  hch := (heq currHasBase (by decide)).trans h.hch
  hcu := (heq currUBase (by decide)).trans h.hcu
  hnh := (heq nextHasBase (by decide)).trans h.hnh
  hnu := (heq nextUBase (by decide)).trans h.hnu
  hwm := (heq wMatBase (by decide)).trans h.hwm

private theorem coreRegs_of_keep15 {p w workBase : ℕ} {x y : Data 28}
    (h : CoreRegs p w workBase x)
    (heq : ∀ i : Fin 28, i.val < 15 ∨ i = rowBase ∨ i = outReg → y.regs i = x.regs i) :
    CoreRegs p w workBase y :=
  coreRegs_of_eq h fun i hi => heq i (Or.inl (by omega))

private theorem coreRegs_of_lt14 {p w workBase : ℕ} {x y : Data 28}
    (h : CoreRegs p w workBase x)
    (heq : ∀ i : Fin 28, i.val < 14 ∨ i = outReg → y.regs i = x.regs i) :
    CoreRegs p w workBase y :=
  coreRegs_of_eq h fun i hi => heq i (Or.inl (by omega))

private theorem zeroSlice_post_core {p w workBase b l : ℕ} {x z : Data 28}
    (h : CoreRegs p w workBase x)
    (hz : ∀ i : Fin 28, i ≠ jReg → i ≠ addr1 → z.regs i = ((x.set rowBase b).set tmpC l).regs i) :
    CoreRegs p w workBase z ∧ ∀ i : Fin 28, i.val < 16 ∨ i = outReg → z.regs i = x.regs i := by
  have hreg : ∀ i : Fin 28, i.val < 16 ∨ i = outReg → z.regs i = x.regs i := fun i hi => by
    rw [hz i (ne_of_lt_or_out jReg hi (by decide)) (ne_of_lt_or_out addr1 hi (by decide))]
    simp only [set_regs_of_lt_or_out tmpC hi (by decide),
      set_regs_of_lt_or_out rowBase hi (by decide)]
  exact ⟨coreRegs_of_eq h fun i hi => hreg i (Or.inl (by omega)), hreg⟩

private theorem copySlice_post_core {p w workBase d s l : ℕ} {x z : Data 28}
    (h : CoreRegs p w workBase x)
    (hz : ∀ i : Fin 28, i ≠ jReg → i ≠ addr1 → i ≠ addr2 → i ≠ val1 →
      z.regs i = (((x.set rowBase d).set pivBase s).set tmpC l).regs i) :
    CoreRegs p w workBase z ∧ ∀ i : Fin 28, i.val < 16 ∨ i = outReg → z.regs i = x.regs i := by
  have hreg : ∀ i : Fin 28, i.val < 16 ∨ i = outReg → z.regs i = x.regs i := fun i hi => by
    rw [hz i (ne_of_lt_or_out jReg hi (by decide)) (ne_of_lt_or_out addr1 hi (by decide))
      (ne_of_lt_or_out addr2 hi (by decide)) (ne_of_lt_or_out val1 hi (by decide))]
    simp only [set_regs_of_lt_or_out tmpC hi (by decide),
      set_regs_of_lt_or_out pivBase hi (by decide),
      set_regs_of_lt_or_out rowBase hi (by decide)]
  exact ⟨coreRegs_of_eq h fun i hi => hreg i (Or.inl (by omega)), hreg⟩

private abbrev WordFit (ω p w workBase : ℕ) : Prop :=
  Fits ω (p * p + 4 * p + workBase + 2 * w + 3 * (w * w) + 31)

private theorem zeroSliceCode_spec {ω base len : ℕ} (x : Data 28)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hb : x.regs rowBase = base) (hl : x.regs tmpC = len)
    (hfit : Fits ω (base + len)) :
    ∃ y, ExecWithin ω zeroSliceCode x y (5 * len + 3) ∧
      (∀ k < len, y.mem (base + k) = 0) ∧
      FrameOutside base (base + len) x.mem y.mem ∧
      (∀ i : Fin 28, i ≠ jReg → i ≠ addr1 → y.regs i = x.regs i) := by
  unfold zeroSliceCode
  wram_exec [hz]
  let P (j : ℕ) (s : Data 28) : Prop :=
    s.regs zero = 0 ∧ s.regs one = 1 ∧ s.regs rowBase = base ∧ s.regs tmpC = len ∧
    (∀ k < j, s.mem (base + k) = 0) ∧ FrameOutside base (base + j) x.mem s.mem ∧
    (∀ i : Fin 28, i ≠ jReg → i ≠ addr1 → s.regs i = x.regs i)
  refine WP.of_spec (ExecWithin.loop_count (N := len) (T := 3) P (fun _ hy => hy.2.2.2.1)
    ?_ ?_ ?_) ?_
  · rintro s ⟨shz, sho, shb, shl, hpref, hfr, hreg⟩ hlt
    unfold zeroSliceBody
    have hf1 : Fits ω (base + s.regs jReg) := hfit.of_le (by omega)
    have hf2 : Fits ω (s.regs jReg + 1) := hfit.of_le (by omega)
    wram_exec [shz, sho, shb]
    refine ⟨⟨shz, sho, shb, shl, ?_, ?_, ?_⟩, by wram_simp⟩
    · intro k hk
      by_cases hkj : k = s.regs jReg
      · subst hkj; wram_simp
      · wram_simp [show base + k ≠ base + s.regs jReg by omega]
        exact hpref k (by omega)
    · intro a ha
      wram_simp [show a ≠ base + s.regs jReg by omega]
      exact hfr a (by omega)
    · intro i hij hia
      wram_simp [hij, hia]
      exact hreg i hij hia
  · wram_simp; omega
  · refine ⟨by wram_simp [hz], by wram_simp [ho], by wram_simp [hb], by wram_simp [hl],
      fun k hk => by wram_simp at hk,
      fun a _ => rfl, fun i hij _ => by wram_simp [hij]⟩
  · rintro y ⟨⟨_, _, _, _, hpref, hfr, hreg⟩, _⟩
    exact ⟨by wram_simp; omega, hpref, hfr, hreg⟩

private theorem copySliceCode_spec {ω dst src len : ℕ} (x : Data 28)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hd : x.regs rowBase = dst) (hs : x.regs pivBase = src) (hl : x.regs tmpC = len)
    (hdisj : dst + len ≤ src ∨ src + len ≤ dst)
    (hfit : Fits ω (max (dst + len) (src + len))) :
    ∃ y, ExecWithin ω copySliceCode x y (7 * len + 3) ∧
      (∀ k < len, y.mem (dst + k) = x.mem (src + k)) ∧
      FrameOutside dst (dst + len) x.mem y.mem ∧
      (∀ i : Fin 28, i ≠ jReg → i ≠ addr1 → i ≠ addr2 → i ≠ val1 → y.regs i = x.regs i) := by
  unfold copySliceCode
  wram_exec [hz]
  let P (j : ℕ) (s : Data 28) : Prop :=
    s.regs zero = 0 ∧ s.regs one = 1 ∧ s.regs rowBase = dst ∧ s.regs pivBase = src ∧
    s.regs tmpC = len ∧
    (∀ k < j, s.mem (dst + k) = x.mem (src + k)) ∧ FrameOutside dst (dst + j) x.mem s.mem ∧
    (∀ i : Fin 28, i ≠ jReg → i ≠ addr1 → i ≠ addr2 → i ≠ val1 → s.regs i = x.regs i)
  refine WP.of_spec (ExecWithin.loop_count (N := len) (T := 5) P (fun _ hy => hy.2.2.2.2.1)
    ?_ ?_ ?_) ?_
  · rintro s ⟨shz, sho, shd, shs, shl, hpref, hfr, hreg⟩ hlt
    unfold copySliceBody
    have hf1 : Fits ω (src + s.regs jReg) := hfit.of_le (by omega)
    have hf2 : Fits ω (dst + s.regs jReg) := hfit.of_le (by omega)
    have hf3 : Fits ω (s.regs jReg + 1) := hfit.of_le (by omega)
    have hsrc_eq : s.mem (src + s.regs jReg) = x.mem (src + s.regs jReg) :=
      hfr (src + s.regs jReg) (by omega)
    wram_exec [sho, shd, shs]
    refine ⟨⟨shz, sho, shd, shs, shl, ?_, ?_, ?_⟩, by wram_simp⟩
    · intro k hk
      by_cases hkj : k = s.regs jReg
      · subst hkj; wram_simp [hsrc_eq]
      · wram_simp [show dst + k ≠ dst + s.regs jReg by omega]
        exact hpref k (by omega)
    · intro a ha
      wram_simp [show a ≠ dst + s.regs jReg by omega]
      exact hfr a (by omega)
    · intro i hij ha1 ha2 hv1
      wram_simp [hij, ha1, ha2, hv1]
      exact hreg i hij ha1 ha2 hv1
  · wram_simp; omega
  · refine ⟨by wram_simp [hz], by wram_simp [ho], by wram_simp [hd], by wram_simp [hs],
      by wram_simp [hl], fun k hk => by wram_simp at hk,
      fun a _ => rfl, fun i hij _ _ _ => by wram_simp [hij]⟩
  · rintro y ⟨⟨_, _, _, _, _, hpref, hfr, hreg⟩, _⟩
    exact ⟨by wram_simp; omega, hpref, hfr, hreg⟩

private theorem size_shiftRight_one_lt {b : ℕ} (hb : 0 < b) : (b >>> 1).size < b.size := by
  rw [Nat.shiftRight_eq_div_pow, pow_one]
  have hs : 0 < b.size := Nat.size_pos.mpr hb
  have hlt : b < 2 ^ b.size := Nat.lt_size_self b
  have hdiv : b / 2 < 2 ^ (b.size - 1) := by
    have : 2 * 2 ^ (b.size - 1) = 2 ^ b.size := by
      rw [← pow_succ', Nat.sub_add_cancel hs]
    omega
  have hle : (b / 2).size ≤ b.size - 1 := Nat.size_le.mpr hdiv
  omega

private theorem modPowCode_spec {ω p base exp : ℕ} (x : Data 28)
    (hp : 1 < p) (hbase : base < p) (hexp : exp ≤ p)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hpr : x.regs pReg = p) (ha : x.regs tmpA = base) (hb : x.regs tmpB = exp)
    (hfit : Fits ω (p * p + 4)) :
    ∃ y, ExecWithin ω modPowCode x y (9 * exp.size + 3) ∧
      y.regs tmpC = modPowAux p base exp 1 ∧ y.mem = x.mem ∧
      (∀ i : Fin 28, i ≠ tmpA → i ≠ tmpB → i ≠ tmpC → i ≠ tmpD → y.regs i = x.regs i) := by
  unfold modPowCode
  wram_exec [ho]
  let I (s : Data 28) : Prop :=
    s.regs zero = 0 ∧ s.regs one = 1 ∧ s.regs pReg = p ∧
    s.regs tmpA < p ∧ s.regs tmpB ≤ exp ∧ s.regs tmpC < p ∧
    modPowAux p (s.regs tmpA) (s.regs tmpB) (s.regs tmpC) = modPowAux p base exp 1 ∧
    s.mem = x.mem ∧
    (∀ i : Fin 28, i ≠ tmpA → i ≠ tmpB → i ≠ tmpC → i ≠ tmpD → s.regs i = x.regs i)
  let μ (s : Data 28) : ℕ := (s.regs tmpB).size
  refine WP.of_spec (ExecWithin.loop_invariant (T := 7) I μ ?_ ?_) ?_
  · rintro s ⟨shz, sho, shp, sha, shb, shc, heq, hmem, hreg⟩ hcond
    have hbpos : 0 < s.regs tmpB := by simpa [Cond.holds_lt, shz] using hcond
    have hbne : s.regs tmpB ≠ 0 := hbpos.ne'
    have hmul_ca : Fits ω (s.regs tmpC * s.regs tmpA) :=
      hfit.of_le (by have := Nat.mul_le_mul sha.le shc.le; nlinarith)
    have hmul_aa : Fits ω (s.regs tmpA * s.regs tmpA) :=
      hfit.of_le (by nlinarith)
    have hmod_ca : Fits ω (s.regs tmpC * s.regs tmpA % p) :=
      hfit.of_le ((Nat.mod_lt _ (by omega)).le.trans (by nlinarith))
    have hmod_aa : Fits ω (s.regs tmpA * s.regs tmpA % p) :=
      hfit.of_le ((Nat.mod_lt _ (by omega)).le.trans (by nlinarith))
    have hand_fit : Fits ω (s.regs tmpB &&& 1) :=
      hfit.of_le (by rw [Nat.and_one_is_mod]; have := Nat.mod_lt (s.regs tmpB) two_pos; omega)
    have hshr_le : s.regs tmpB >>> 1 ≤ exp := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]
      exact (Nat.div_le_self _ _).trans shb
    have hshr_fit : Fits ω (s.regs tmpB >>> 1) :=
      hfit.of_le (by nlinarith)
    unfold modPowBody
    wram_exec [sho, shp]
    · have hstep_eq : modPowAux p (s.regs tmpA * s.regs tmpA % p) (s.regs tmpB >>> 1)
          (s.regs tmpC * s.regs tmpA % p) = modPowAux p base exp 1 := by
        rw [← heq]
        conv_rhs => rw [modPowAux]
        simp only [hbne, ↓reduceIte, hc]
      refine ⟨⟨shz, sho, shp, Nat.mod_lt _ (by omega), hshr_le,
        Nat.mod_lt _ (by omega), hstep_eq, hmem, ?_⟩, size_shiftRight_one_lt hbpos⟩
      intro i ha' hb' hc' hd'
      wram_simp
      exact hreg i ha' hb' hc' hd'
    · have hstep_eq : modPowAux p (s.regs tmpA * s.regs tmpA % p) (s.regs tmpB >>> 1)
          (s.regs tmpC) = modPowAux p base exp 1 := by
        rw [← heq]
        conv_rhs => rw [modPowAux]
        simp only [hbne, ↓reduceIte, hc]
      refine ⟨⟨shz, sho, shp, Nat.mod_lt _ (by omega), hshr_le,
        shc, hstep_eq, hmem, ?_⟩, size_shiftRight_one_lt hbpos⟩
      intro i ha' hb' hc' hd'
      wram_simp
      exact hreg i ha' hb' hc' hd'
  · refine ⟨by wram_simp [hz], by wram_simp [ho], by wram_simp [hpr],
      by wram_simp [ha]; exact hbase, by wram_simp [hb]; exact le_rfl,
      by wram_simp; exact hp, by wram_simp [ha, hb], rfl,
      fun i _ _ hc' _ => by wram_simp [hc']⟩
  · rintro y ⟨⟨shz, _, _, _, _, _, heq, hmem, hreg⟩, hstop⟩
    have hb0 : y.regs tmpB = 0 := by
      simp only [Cond.holds_lt, shz, not_lt, Nat.le_zero] at hstop
      exact hstop
    rw [hb0, modPowAux] at heq
    simp only [↓reduceIte] at heq
    refine ⟨?_, heq, hmem, hreg⟩
    wram_simp [μ, hb]
    omega

private theorem reduceRowInnerCode_spec {ω p w rBase pBase negF : ℕ} (x : Data 28)
    (hp : 0 < p) (hneg : negF < p)
    {row pivRow : Fin w → ℕ} (hrow_lt : ∀ j, row j < p) (hpiv_lt : ∀ j, pivRow j < p)
    (hdisj : rBase + w ≤ pBase ∨ pBase + w ≤ rBase)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hpr : x.regs pReg = p) (hwr : x.regs wReg = w)
    (hrb : x.regs rowBase = rBase) (hpb : x.regs pivBase = pBase) (hnb : x.regs tmpB = negF)
    (hrow_mem : VecMem x.mem rBase w row) (hpiv_mem : VecMem x.mem pBase w pivRow)
    (hfit : Fits ω (p * p + max (rBase + w) (pBase + w) + 4)) :
    ∃ y, ExecWithin ω reduceRowInnerCode x y (11 * w + 3) ∧
      VecMem y.mem rBase w (fun j => (row j + negF * pivRow j) % p) ∧
      FrameOutside rBase (rBase + w) x.mem y.mem ∧
      (∀ i : Fin 28, i ≠ jReg → i ≠ addr1 → i ≠ addr2 → i ≠ val1 → i ≠ val2 →
        y.regs i = x.regs i) := by
  unfold reduceRowInnerCode
  wram_exec [hz]
  let P (k : ℕ) (s : Data 28) : Prop :=
    s.regs zero = 0 ∧ s.regs one = 1 ∧ s.regs pReg = p ∧ s.regs wReg = w ∧
    s.regs rowBase = rBase ∧ s.regs pivBase = pBase ∧ s.regs tmpB = negF ∧
    (∀ j : Fin w, s.mem (rBase + j.val) =
      if j.val < k then (row j + negF * pivRow j) % p else row j) ∧
    FrameOutside rBase (rBase + k) x.mem s.mem ∧
    (∀ i : Fin 28, i ≠ jReg → i ≠ addr1 → i ≠ addr2 → i ≠ val1 → i ≠ val2 →
      s.regs i = x.regs i)
  refine WP.of_spec (ExecWithin.loop_count (N := w) (T := 9) P (fun _ hy => hy.2.2.2.1)
    ?_ ?_ ?_) ?_
  · rintro s ⟨shz, sho, shp, shw, shrb, shpb, shnb, hcur, hfr, hreg⟩ hlt
    let j₀ : Fin w := ⟨s.regs jReg, hlt⟩
    have hpiv_val : s.mem (pBase + s.regs jReg) = pivRow j₀ := by
      rw [hfr (pBase + s.regs jReg) (by omega)]
      exact hpiv_mem j₀
    have hrow_val : s.mem (rBase + s.regs jReg) = row j₀ := by
      simpa [j₀] using hcur j₀
    have hf1 : Fits ω (pBase + s.regs jReg) := hfit.of_le (by omega)
    have hf2 : Fits ω (rBase + s.regs jReg) := hfit.of_le (by omega)
    have hf3 : Fits ω (s.regs jReg + 1) := hfit.of_le (by omega)
    have hprod_le : row j₀ + negF * pivRow j₀ ≤ p * p :=
      calc row j₀ + negF * pivRow j₀ ≤ p + negF * p :=
            Nat.add_le_add (hrow_lt j₀).le (Nat.mul_le_mul_left negF (hpiv_lt j₀).le)
        _ = (negF + 1) * p := by ring
        _ ≤ p * p := Nat.mul_le_mul_right p hneg
    have hf4 : Fits ω (negF * pivRow j₀) := hfit.of_le (by omega)
    have hf5 : Fits ω (row j₀ + negF * pivRow j₀) := hfit.of_le (by omega)
    have hf6 : Fits ω ((row j₀ + negF * pivRow j₀) % p) := by
      have hp_le : p ≤ p * p := Nat.le_mul_self p
      exact hfit.of_le ((Nat.mod_lt _ hp).le.trans (by omega))
    unfold reduceRowInnerBody
    wram_exec [sho, shp, shrb, shpb, shnb, hpiv_val, hrow_val]
    refine ⟨⟨shz, sho, shp, shw, shrb, shpb, shnb, ?_, ?_, ?_⟩, by wram_simp⟩
    · intro j
      by_cases hjj : j.val = s.regs jReg
      · have hjeq : j = j₀ := Fin.ext hjj
        subst hjeq
        wram_simp
        simp [j₀]
      · wram_simp [show rBase + j.val ≠ rBase + s.regs jReg by omega]
        rw [hcur j]
        have hiff : (j.val ≤ s.regs jReg) ↔ (j.val < s.regs jReg) := by omega
        simp [hiff]
    · intro a ha
      wram_simp [show a ≠ rBase + s.regs jReg by omega]
      exact hfr a (by omega)
    · intro i hij ha1 ha2 hv1 hv2
      wram_simp [hij, ha1, ha2, hv1, hv2]
      exact hreg i hij ha1 ha2 hv1 hv2
  · wram_simp
    omega
  · refine ⟨by wram_simp [hz], by wram_simp [ho], by wram_simp [hpr], by wram_simp [hwr],
      by wram_simp [hrb], by wram_simp [hpb], by wram_simp [hnb],
      fun j => by wram_simp [hrow_mem j], fun a _ => rfl,
      fun i hij _ _ _ _ => by wram_simp [hij]⟩
  · rintro y ⟨⟨_, _, _, _, _, _, _, hcur, hfr, hreg⟩, _⟩
    refine ⟨by
      wram_simp
      omega, fun j => ?_, hfr, hreg⟩
    simpa [j.isLt] using hcur j

private theorem reduceRowOuterBody_spec {ω p w workBase rBase : ℕ} (s : Data 28)
    (hp : 1 < p) (sc : CoreRegs p w workBase s)
    (srb : s.regs rowBase = rBase) (hlt : s.regs cReg < w)
    (spb : s.regs pivBase = workBase + 2 * w + w * w + s.regs cReg * w)
    (hrb_ge : workBase + 2 * w + 2 * (w * w) ≤ rBase)
    (hrb_le : rBase + w ≤ workBase + 2 * w + 3 * (w * w))
    {nextHas : Fin w → ℕ} {nextU : Matrix (Fin w) (Fin w) ℕ} {curRow : Fin w → ℕ}
    (hU_lt : ∀ i j, nextU i j < p) (hcur_lt : ∀ j, curRow j < p)
    (hnh_mem : VecMem s.mem (workBase + w + w * w) w nextHas)
    (hnu_mem : MatMem s.mem (workBase + 2 * w + w * w) w nextU)
    (srow : VecMem s.mem rBase w curRow) (hfit : WordFit ω p w workBase) :
    ∃ z, ExecWithin ω reduceRowOuterBody s z (11 * w + 12) ∧
      CoreRegs p w workBase z ∧ z.regs rowBase = rBase ∧
      z.regs pivBase = workBase + 2 * w + w * w + (s.regs cReg + 1) * w ∧
      z.regs cReg = s.regs cReg + 1 ∧
      VecMem z.mem rBase w (reduceRowStep p w nextHas nextU curRow ⟨s.regs cReg, hlt⟩) ∧
      FrameOutside rBase (rBase + w) s.mem z.mem ∧
      (∀ i : Fin 28, i.val < 15 ∨ i = rowBase ∨ i = outReg → z.regs i = s.regs i) := by
  let c₀ : Fin w := ⟨s.regs cReg, hlt⟩
  have hcw_le : (s.regs cReg + 1) * w ≤ w * w := Nat.mul_le_mul_right w hlt
  have hnh_val : s.mem (workBase + w + w * w + s.regs cReg) = nextHas c₀ := hnh_mem c₀
  have hrc_val : s.mem (rBase + s.regs cReg) = curRow c₀ := srow c₀
  have hrc_lt : curRow c₀ < p := hcur_lt c₀
  have hf_nh : Fits ω (workBase + w + w * w + s.regs cReg) := hfit.of_le (by omega)
  have hf_piv : Fits ω (workBase + 2 * w + w * w + s.regs cReg * w + w) :=
    hfit.of_le (by nlinarith)
  have hf_c1 : Fits ω (s.regs cReg + 1) := hfit.of_le (by omega)
  have hf_rb : Fits ω (rBase + s.regs cReg) := hfit.of_le (by omega)
  have hf_sub : Fits ω (p - curRow c₀) := hfit.of_le ((Nat.sub_le p _).trans (by nlinarith))
  have hf_mod : Fits ω ((p - curRow c₀) % p) :=
    hfit.of_le ((Nat.mod_lt _ (by omega)).le.trans (by nlinarith))
  unfold reduceRowOuterBody
  wram_exec [sc.hnh, sc.hone, sc.hp, sc.hw, srb, spb, hnh_val, hrc_val]
  · have hpiv_mem : VecMem s.mem (workBase + 2 * w + w * w + s.regs cReg * w) w
        (fun j => nextU c₀ j) := fun j => hnu_mem c₀ j
    have hinner_fit : Fits ω (p * p + max (rBase + w)
        (workBase + 2 * w + w * w + s.regs cReg * w + w) + 4) :=
      hfit.of_le (by
        have : max (rBase + w) (workBase + 2 * w + w * w + s.regs cReg * w + w) ≤
            workBase + 2 * w + 3 * (w * w) := max_le hrb_le (by nlinarith)
        omega)
    refine WP.of_spec (reduceRowInnerCode_spec (negF := (p - curRow c₀) % p) _
      (by omega) (Nat.mod_lt _ (by omega)) hcur_lt (hU_lt c₀) (Or.inr (by nlinarith))
      (by wram_simp [sc.hzero]) (by wram_simp [sc.hone]) (by wram_simp [sc.hp])
      (by wram_simp [sc.hw]) (by wram_simp [srb]) (by wram_simp [spb])
      (by wram_simp [hrc_val]) srow hpiv_mem hinner_fit) ?_
    rintro z ⟨hz_row, hz_fr, hz_reg⟩
    have hz_keep : ∀ i : Fin 28, i.val < 15 ∨ i = rowBase ∨ i = outReg → z.regs i = s.regs i :=
      fun i hi => by
        rw [hz_reg i (ne_of_keep15 jReg hi (by decide)) (ne_of_keep15 addr1 hi (by decide))
          (ne_of_keep15 addr2 hi (by decide)) (ne_of_keep15 val1 hi (by decide))
          (ne_of_keep15 val2 hi (by decide))]
        simp only [set_regs_of_keep15 tmpB hi (by decide), set_regs_of_keep15 tmpA hi (by decide),
          set_regs_of_keep15 addr2 hi (by decide), set_regs_of_keep15 val1 hi (by decide),
          set_regs_of_keep15 addr1 hi (by decide)]
    have hzc : CoreRegs p w workBase z := coreRegs_of_keep15 sc hz_keep
    have hz_pb : z.regs pivBase = workBase + 2 * w + w * w + s.regs cReg * w :=
      (hz_reg pivBase (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by wram_simp [spb])
    have hz_c : z.regs cReg = s.regs cReg :=
      (hz_reg cReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by wram_simp)
    have hz_rb : z.regs rowBase = rBase := (hz_keep rowBase (Or.inr (Or.inl rfl))).trans srb
    wram_exec [hzc.hw, hzc.hone, hz_pb, hz_c]
    have hstep_eq : reduceRowStep p w nextHas nextU curRow c₀ =
        fun j => (curRow j + (p - curRow c₀) % p * nextU c₀ j) % p := by
      funext j
      simp [reduceRowStep, hc]
    refine (fun hreg => ⟨coreRegs_of_keep15 sc hreg, by wram_simp [hz_rb],
      by wram_simp; ring, by wram_simp, by rw [hstep_eq]; exact hz_row, hz_fr, hreg⟩)
      fun i hi => by
        simp only [set_regs_of_keep15 cReg hi (by decide),
          set_regs_of_keep15 pivBase hi (by decide)]
        exact hz_keep i hi
  · have hstep_eq : reduceRowStep p w nextHas nextU curRow c₀ = curRow := by
      funext j
      simp [reduceRowStep, hc]
    refine (fun hreg => ⟨coreRegs_of_keep15 sc hreg, by wram_simp [srb],
      by wram_simp; ring, by wram_simp, by rw [hstep_eq]; exact srow, fun _ _ => rfl, hreg⟩)
      fun i hi => by
        simp only [set_regs_of_keep15 cReg hi (by decide),
          set_regs_of_keep15 pivBase hi (by decide), set_regs_of_keep15 tmpA hi (by decide),
          set_regs_of_keep15 val1 hi (by decide), set_regs_of_keep15 addr1 hi (by decide)]

private theorem reduceRowCode_spec {ω p w workBase rBase : ℕ} (x : Data 28)
    (hp : 1 < p) (hcore : CoreRegs p w workBase x) (hrb : x.regs rowBase = rBase)
    (hrb_ge : workBase + 2 * w + 2 * (w * w) ≤ rBase)
    (hrb_le : rBase + w ≤ workBase + 2 * w + 3 * (w * w))
    {nextHas : Fin w → ℕ} {nextU : Matrix (Fin w) (Fin w) ℕ} {row : Fin w → ℕ}
    (hU_lt : ∀ i j, nextU i j < p) (hrow_lt : ∀ j, row j < p)
    (hnh_mem : VecMem x.mem (workBase + w + w * w) w nextHas)
    (hnu_mem : MatMem x.mem (workBase + 2 * w + w * w) w nextU)
    (hrow_mem : VecMem x.mem rBase w row)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω reduceRowCode x y (11 * w * w + 14 * w + 4) ∧
      VecMem y.mem rBase w (reduceRowNat p w nextHas nextU row) ∧
      FrameOutside rBase (rBase + w) x.mem y.mem ∧
      CoreRegs p w workBase y ∧
      (∀ i : Fin 28, i.val < 15 ∨ i = rowBase ∨ i = outReg → y.regs i = x.regs i) := by
  unfold reduceRowCode
  wram_exec [hcore.hzero, hcore.hnu]
  let rowAt (k : ℕ) : Fin w → ℕ :=
    ((List.finRange w).take k).foldl (reduceRowStep p w nextHas nextU) row
  have hrowAt_succ : ∀ k (hk : k < w),
      rowAt (k + 1) = reduceRowStep p w nextHas nextU (rowAt k) ⟨k, hk⟩ := fun k hk => by
    dsimp only [rowAt]
    rw [take_succ_finRange hk, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hrowAt_lt : ∀ k (_ : k ≤ w) (j : Fin w), rowAt k j < p := by
    intro k
    induction k with
    | zero => intro _ j; exact hrow_lt j
    | succ k ih =>
      intro hk j
      rw [hrowAt_succ k (by omega)]
      exact reduceRowStep_lt (by omega) (ih (Nat.le_of_succ_le hk)) ⟨k, by omega⟩ j
  let P (k : ℕ) (s : Data 28) : Prop :=
    CoreRegs p w workBase s ∧ s.regs rowBase = rBase ∧
    s.regs pivBase = workBase + 2 * w + w * w + k * w ∧
    VecMem s.mem rBase w (rowAt k) ∧ FrameOutside rBase (rBase + w) x.mem s.mem ∧
    (∀ i : Fin 28, i.val < 15 ∨ i = rowBase ∨ i = outReg → s.regs i = x.regs i)
  refine WP.of_spec (ExecWithin.loop_count (N := w) (T := 11 * w + 12) P
    (fun _ hy => hy.1.hw) ?_ ?_ ?_) ?_
  · rintro s ⟨sc, srb, spb, srow, sfr, sreg⟩ hlt
    obtain ⟨z, hz_ex, hz_core, hz_rb, hz_pb, hz_c, hz_row, hz_fr, hz_reg⟩ :=
      reduceRowOuterBody_spec s hp sc srb hlt spb hrb_ge hrb_le hU_lt (hrowAt_lt _ hlt.le)
        (vecMem_frame hnh_mem sfr (Or.inl (by omega)))
        (matMem_frame hnu_mem sfr (Or.inl (by omega))) srow hfit
    exact ⟨z, hz_ex, ⟨hz_core, hz_rb, hz_pb, hrowAt_succ _ hlt ▸ hz_row,
      fun a ha => (hz_fr a ha).trans (sfr a ha), fun i hi => (hz_reg i hi).trans (sreg i hi)⟩, hz_c⟩
  · wram_simp
    omega
  · have hinit_reg : ∀ i : Fin 28, i.val < 15 ∨ i = rowBase ∨ i = outReg →
        ((x.set cReg 0).set pivBase (workBase + 2 * w + w * w)).regs i = x.regs i := fun i hi => by
      simp only [set_regs_of_keep15 pivBase hi (by decide), set_regs_of_keep15 cReg hi (by decide)]
    refine ⟨coreRegs_of_keep15 hcore hinit_reg, by wram_simp [hrb], ?_, ?_, fun _ _ => rfl,
      hinit_reg⟩
    · wram_simp
      ring
    · have hc0 : ((x.set cReg 0).set pivBase (workBase + 2 * w + w * w)).regs cReg = 0 := by
        wram_simp
      rw [hc0]
      exact hrow_mem
  · rintro y ⟨⟨yc, _, _, yrow, yfr, yreg⟩, _⟩
    have htake_w : (List.finRange w).take w = List.finRange w := by simp
    refine ⟨by
      wram_simp
      nlinarith, ?_, yfr, yc, yreg⟩
    simpa only [rowAt, htake_w, reduceRowNat] using yrow

private theorem findPivotCode_spec {ω p w workBase rBase : ℕ} (x : Data 28)
    (hcore : CoreRegs p w workBase x) (hrb : x.regs rowBase = rBase)
    (hrb_le : rBase + w ≤ workBase + 2 * w + 3 * (w * w))
    {row : Fin w → ℕ} (hrow_mem : VecMem x.mem rBase w row)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω findPivotCode x y (9 * w + 5) ∧
      (match firstNonzero? w row with
        | none => y.regs tmpC = 0
        | some piv => y.regs tmpC = 1 ∧ y.regs tmpA = piv.val) ∧
      y.mem = x.mem ∧
      CoreRegs p w workBase y ∧
      (∀ i : Fin 28, i.val < 15 ∨ i = rowBase ∨ i = outReg → y.regs i = x.regs i) := by
  unfold findPivotCode
  wram_exec [hcore.hzero]
  let foundAt (k : ℕ) : Option (Fin w) :=
    ((List.finRange w).take k).find? fun c => decide (row c ≠ 0)
  let P (k : ℕ) (s : Data 28) : Prop :=
    CoreRegs p w workBase s ∧ s.regs rowBase = rBase ∧ s.mem = x.mem ∧
    (match foundAt k with
      | none => s.regs tmpC = 0
      | some piv => s.regs tmpC = 1 ∧ s.regs tmpA = piv.val) ∧
    (∀ i : Fin 28, i.val < 15 ∨ i = rowBase ∨ i = outReg → s.regs i = x.regs i)
  refine WP.of_spec (ExecWithin.loop_count (N := w) (T := 7) P (fun _ hy => hy.1.hw)
    ?_ ?_ ?_) ?_
  · rintro s ⟨sc, srb, smem, hfound, sreg⟩ hlt
    let c₀ : Fin w := ⟨s.regs cReg, hlt⟩
    have hfound_succ : foundAt (s.regs cReg + 1) =
        match foundAt (s.regs cReg) with
        | some piv => some piv
        | none => if row c₀ ≠ 0 then some c₀ else none := by
      dsimp only [foundAt]
      rw [take_succ_finRange hlt, List.find?_append]
      cases ((List.finRange w).take (s.regs cReg)).find? fun c => decide (row c ≠ 0) with
      | some piv => rfl
      | none =>
        simp only [Option.none_or, List.find?_cons, List.find?_nil]
        by_cases h0 : row c₀ ≠ 0 <;> simp [h0, c₀]
    have hf_rb : Fits ω (rBase + s.regs cReg) := hfit.of_le (by omega)
    have hf_c1 : Fits ω (s.regs cReg + 1) := hfit.of_le (by omega)
    have hval : s.mem (rBase + s.regs cReg) = row c₀ := smem ▸ hrow_mem c₀
    unfold findPivotBody
    wram_exec [sc.hzero, sc.hone, srb, hval]
    · have hnone : foundAt (s.regs cReg) = none := by
        cases hf : foundAt (s.regs cReg) with
        | none => rfl
        | some piv =>
          rw [hf] at hfound
          omega
      have hne : row c₀ ≠ 0 := by omega
      refine (fun hreg => ⟨⟨coreRegs_of_keep15 hcore hreg, by wram_simp [srb], smem, ?_, hreg⟩,
        by wram_simp⟩) fun i hi => by
        simp only [set_regs_of_keep15 cReg hi (by decide), set_regs_of_keep15 tmpA hi (by decide),
          set_regs_of_keep15 tmpC hi (by decide), set_regs_of_keep15 val1 hi (by decide),
          set_regs_of_keep15 addr1 hi (by decide)]
        exact sreg i hi
      rw [hfound_succ, hnone, show (if row c₀ ≠ 0 then some c₀ else none) = some c₀ by simp [hne]]
      exact ⟨by wram_simp, by wram_simp [c₀]⟩
    · have hnone : foundAt (s.regs cReg) = none := by
        cases hf : foundAt (s.regs cReg) with
        | none => rfl
        | some piv =>
          rw [hf] at hfound
          omega
      have htmp0 : s.regs tmpC = 0 := by rwa [hnone] at hfound
      have hz : row c₀ = 0 := by omega
      refine (fun hreg => ⟨⟨coreRegs_of_keep15 hcore hreg, by wram_simp [srb], smem, ?_, hreg⟩,
        by wram_simp⟩) fun i hi => by
        simp only [set_regs_of_keep15 cReg hi (by decide), set_regs_of_keep15 tmpC hi (by decide),
          set_regs_of_keep15 val1 hi (by decide), set_regs_of_keep15 addr1 hi (by decide)]
        exact sreg i hi
      rw [hfound_succ, hnone, show (if row c₀ ≠ 0 then some c₀ else none) = none by simp [hz]]
      wram_simp [htmp0]
    · cases hf : foundAt (s.regs cReg) with
      | none =>
        rw [hf] at hfound
        exact absurd hfound hc
      | some piv =>
        rw [hf] at hfound
        refine (fun hreg => ⟨⟨coreRegs_of_keep15 hcore hreg, by wram_simp [srb], smem, ?_, hreg⟩,
          by wram_simp⟩) fun i hi => by
          simp only [set_regs_of_keep15 cReg hi (by decide), set_regs_of_keep15 tmpC hi (by decide)]
          exact sreg i hi
        rw [hfound_succ, hf]
        exact ⟨by wram_simp [hfound.1], by wram_simp [hfound.2]⟩
  · wram_simp
    omega
  · have hinit_reg : ∀ i : Fin 28, i.val < 15 ∨ i = rowBase ∨ i = outReg →
        (((x.set tmpC 0).set tmpA 0).set cReg 0).regs i = x.regs i := fun i hi => by
      simp only [set_regs_of_keep15 cReg hi (by decide), set_regs_of_keep15 tmpA hi (by decide),
        set_regs_of_keep15 tmpC hi (by decide)]
    refine ⟨coreRegs_of_keep15 hcore hinit_reg, by wram_simp [hrb], rfl, ?_, hinit_reg⟩
    have hc0 : (((x.set tmpC 0).set tmpA 0).set cReg 0).regs cReg = 0 := by wram_simp
    rw [hc0, show foundAt 0 = none by simp [foundAt]]
    wram_simp
  · rintro y ⟨⟨yc, _, ymem, yfound, yreg⟩, _⟩
    have htake_w : (List.finRange w).take w = List.finRange w := by simp
    refine ⟨by
      wram_simp
      omega, by simpa only [foundAt, htake_w, firstNonzero?] using yfound, ymem, yc, yreg⟩

private theorem normRowLoop_spec {ω p w workBase rBase inv : ℕ} (m : Data 28)
    (hp : 1 < p) (hmc : CoreRegs p w workBase m) (hm_rb : m.regs rowBase = rBase)
    (piv : Fin w) (hm_pb : m.regs pivBase = workBase + 2 * w + w * w + piv.val * w)
    (hm_j : m.regs jReg = 0) (hm_inv : m.regs tmpC = inv) (hinv_lt : inv < p)
    (hrb_ge : workBase + 2 * w + 2 * (w * w) ≤ rBase)
    (hrb_le : rBase + w ≤ workBase + 2 * w + 3 * (w * w))
    {nextHas : Fin w → ℕ} {nextU : Matrix (Fin w) (Fin w) ℕ} {row : Fin w → ℕ}
    (hrow_lt : ∀ j, row j < p)
    (hnh_mem : VecMem m.mem (workBase + w + w * w) w nextHas)
    (hnu_mem : MatMem m.mem (workBase + 2 * w + w * w) w nextU)
    (hrow_mem : VecMem m.mem rBase w row) (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω (.loop (.lt jReg wReg) normRowBody) m y (9 * w + 2) ∧
      VecMem y.mem (workBase + w + w * w) w nextHas ∧
      MatMem y.mem (workBase + 2 * w + w * w) w
        (Matrix.of fun i j => if i = piv then (row j * inv) % p else nextU i j) ∧
      FrameOutside (workBase + 2 * w + w * w) (workBase + 2 * w + 2 * (w * w)) m.mem y.mem ∧
      CoreRegs p w workBase y ∧
      (∀ i : Fin 28, i.val < 15 ∨ i = rowBase ∨ i = outReg → y.regs i = m.regs i) := by
  have hpiv_mul_le : (piv.val + 1) * w ≤ w * w := Nat.mul_le_mul_right w piv.isLt
  let P (k : ℕ) (s : Data 28) : Prop :=
    CoreRegs p w workBase s ∧ s.regs rowBase = rBase ∧
    s.regs pivBase = workBase + 2 * w + w * w + piv.val * w ∧ s.regs tmpC = inv ∧
    VecMem s.mem (workBase + w + w * w) w nextHas ∧
    (∀ i j : Fin w, s.mem (workBase + 2 * w + w * w + i.val * w + j.val) =
      if i = piv ∧ j.val < k then (row j * inv) % p else nextU i j) ∧
    FrameOutside (workBase + 2 * w + w * w) (workBase + 2 * w + 2 * (w * w)) m.mem s.mem ∧
    (∀ i : Fin 28, i.val < 15 ∨ i = rowBase ∨ i = outReg → s.regs i = m.regs i)
  refine (WP.of_spec (ExecWithin.loop_count (N := w) (T := 7) P (fun _ hy => hy.1.hw)
    ?_ ?_ ?_) ?_).exists_execWithin
  · rintro s ⟨sc, srb, spb, sinv, snh, snu, sfr, sreg⟩ hlt
    let j₀ : Fin w := ⟨s.regs jReg, hlt⟩
    have hrow_j : s.mem (rBase + s.regs jReg) = row j₀ := by
      rw [sfr (rBase + s.regs jReg) (by omega)]
      exact hrow_mem j₀
    have hf1 : Fits ω (rBase + s.regs jReg) := hfit.of_le (by omega)
    have hf2 : Fits ω (row j₀ * inv) :=
      hfit.of_le (by have := Nat.mul_le_mul (hrow_lt j₀).le hinv_lt.le; nlinarith)
    have hf3 : Fits ω (row j₀ * inv % p) :=
      hfit.of_le ((Nat.mod_lt _ (by omega)).le.trans (by nlinarith))
    have hf4 : Fits ω (workBase + 2 * w + w * w + piv.val * w + s.regs jReg) :=
      hfit.of_le (by nlinarith)
    have hf5 : Fits ω (s.regs jReg + 1) := hfit.of_le (by omega)
    unfold normRowBody
    wram_exec [sc.hp, sc.hone, srb, spb, sinv, hrow_j]
    refine (fun hreg => ⟨⟨coreRegs_of_keep15 hmc hreg, by wram_simp [srb], by wram_simp [spb],
      by wram_simp [sinv], ?_, ?_, ?_, hreg⟩, by wram_simp⟩) fun i hi => by
      simp only [Data.write_regs, set_regs_of_keep15 jReg hi (by decide),
        set_regs_of_keep15 addr2 hi (by decide), set_regs_of_keep15 val1 hi (by decide),
        set_regs_of_keep15 addr1 hi (by decide)]
      exact sreg i hi
    · intro c
      wram_simp [show workBase + w + w * w + c.val ≠
          workBase + 2 * w + w * w + piv.val * w + s.regs jReg by omega]
      exact snh c
    · intro i j
      by_cases hij : i = piv ∧ j.val = s.regs jReg
      · obtain ⟨rfl, hjeq⟩ := hij
        have hjf : j = j₀ := Fin.ext hjeq
        subst hjf
        wram_simp
        simp [j₀]
      · have haddr_ne : workBase + 2 * w + w * w + i.val * w + j.val ≠
            workBase + 2 * w + w * w + piv.val * w + s.regs jReg := fun heq => by
          obtain ⟨hd, hm⟩ := fin_mul_add_inj j.isLt hlt (by omega : i.val * w + j.val =
            piv.val * w + s.regs jReg)
          exact hij ⟨Fin.ext hd, hm⟩
        wram_simp [haddr_ne]
        rw [snu i j]
        have hiff : (i = piv ∧ j.val ≤ s.regs jReg) ↔ (i = piv ∧ j.val < s.regs jReg) := by
          constructor
          · rintro ⟨rfl, h⟩
            exact ⟨rfl, by omega⟩
          · rintro ⟨rfl, h⟩
            exact ⟨rfl, by omega⟩
        simp [hiff]
    · intro a ha
      have hlt_addr := fin_mul_add_lt piv.isLt hlt
      wram_simp [show a ≠ workBase + 2 * w + w * w + piv.val * w + s.regs jReg by omega]
      exact sfr a ha
  · omega
  · refine ⟨hmc, hm_rb, hm_pb, hm_inv, hnh_mem,
      fun i j => by simpa [hm_j] using hnu_mem i j, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro y ⟨⟨yc, _, _, _, ynh, ynu, yfr, yreg⟩, _⟩
    refine ⟨by
      wram_simp [hm_j]
      omega, ynh, fun i j => ?_, yfr, yc, yreg⟩
    simpa [j.isLt] using ynu i j

private theorem insertPivotCode_spec {ω p w workBase rBase : ℕ} (x : Data 28)
    (hp : 1 < p) (hcore : CoreRegs p w workBase x) (hrb : x.regs rowBase = rBase)
    (hrb_ge : workBase + 2 * w + 2 * (w * w) ≤ rBase)
    (hrb_le : rBase + w ≤ workBase + 2 * w + 3 * (w * w))
    {nextHas : Fin w → ℕ} {nextU : Matrix (Fin w) (Fin w) ℕ} {row : Fin w → ℕ}
    (hrow_lt : ∀ j, row j < p) (piv : Fin w) (hpiv_reg : x.regs tmpA = piv.val)
    (hnh_mem : VecMem x.mem (workBase + w + w * w) w nextHas)
    (hnu_mem : MatMem x.mem (workBase + 2 * w + w * w) w nextU)
    (hrow_mem : VecMem x.mem rBase w row)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω insertPivotCode x y (9 * w + 9 * (Nat.log 2 p + 1) + 14) ∧
      VecMem y.mem (workBase + w + w * w) w (Function.update nextHas piv 1) ∧
      MatMem y.mem (workBase + 2 * w + w * w) w
        (Matrix.of fun i j =>
          if i = piv then (row j * modPowAux p (row piv) (p - 2) 1) % p else nextU i j) ∧
      FrameOutside (workBase + w + w * w) (workBase + 2 * w + 2 * (w * w)) x.mem y.mem ∧
      CoreRegs p w workBase y ∧
      (∀ i : Fin 28, i.val < 15 ∨ i = rowBase ∨ i = outReg → y.regs i = x.regs i) := by
  have hpiv_mul_le : (piv.val + 1) * w ≤ w * w := Nat.mul_le_mul_right w piv.isLt
  have hf_nh : Fits ω (workBase + w + w * w + piv.val) := hfit.of_le (by omega)
  have hf_pw : Fits ω (piv.val * w) := hfit.of_le (by nlinarith)
  have hf_pb : Fits ω (workBase + 2 * w + w * w + piv.val * w) := hfit.of_le (by nlinarith)
  have hf_rb : Fits ω (rBase + piv.val) := hfit.of_le (by omega)
  have hf_2 : Fits ω 2 := hfit.of_le (by omega)
  have hf_p2 : Fits ω (p - 2) := hfit.of_le ((Nat.sub_le p 2).trans (by omega))
  have hrow_piv_mem :
      (Function.update x.mem (workBase + w + w * w + piv.val) 1) (rBase + piv.val) = row piv := by
    rw [Function.update_of_ne (by omega)]
    exact hrow_mem piv
  unfold insertPivotCode
  wram_exec [hcore.hnh, hcore.hone, hcore.hw, hcore.hnu, hcore.hp, hrb, hpiv_reg, hrow_piv_mem]
  let inv := modPowAux p (row piv) (p - 2) 1
  have hinv_lt : inv < p := modPowAux_lt hp (row piv) (p - 2) 1 hp
  refine WP.of_spec (modPowCode_spec _ hp (hrow_lt piv) (Nat.sub_le p 2)
    (by wram_simp [hcore.hzero]) (by wram_simp [hcore.hone]) (by wram_simp [hcore.hp])
    (by wram_simp [show rBase + piv.val ≠ workBase + w + w * w + piv.val by omega, hrow_mem piv])
    (by wram_simp) (hfit.of_le (by omega))) ?_
  rintro m ⟨hm_inv, hm_mem, hm_reg⟩
  have hm_keep : ∀ i : Fin 28, i.val < 15 ∨ i = rowBase ∨ i = outReg → m.regs i = x.regs i :=
    fun i hi => by
      rw [hm_reg i (ne_of_keep15 tmpA hi (by decide)) (ne_of_keep15 tmpB hi (by decide))
        (ne_of_keep15 tmpC hi (by decide)) (ne_of_keep15 tmpD hi (by decide))]
      simp only [Data.write_regs, set_regs_of_keep15 tmpB hi (by decide),
        set_regs_of_keep15 tmpA hi (by decide), set_regs_of_keep15 addr2 hi (by decide),
        set_regs_of_keep15 pivBase hi (by decide), set_regs_of_keep15 val1 hi (by decide),
        set_regs_of_keep15 addr1 hi (by decide)]
  have hmc : CoreRegs p w workBase m := coreRegs_of_keep15 hcore hm_keep
  have hm_rb : m.regs rowBase = rBase := (hm_keep rowBase (Or.inr (Or.inl rfl))).trans hrb
  have hm_pb : m.regs pivBase = workBase + 2 * w + w * w + piv.val * w :=
    (hm_reg pivBase (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp)
  wram_exec [hmc.hzero]
  have hm_nh : VecMem (m.set jReg 0).mem (workBase + w + w * w) w (Function.update nextHas piv 1) :=
    fun c => by
      rw [Data.set_mem_apply, hm_mem]
      by_cases hcp : c = piv
      · subst hcp
        wram_simp
        simp
      · simp only [Function.update_of_ne hcp]
        wram_simp [show workBase + w + w * w + c.val ≠ workBase + w + w * w + piv.val by
          intro h
          exact hcp (Fin.ext (by omega))]
        exact hnh_mem c
  have hm_nu : MatMem (m.set jReg 0).mem (workBase + 2 * w + w * w) w nextU := fun i j => by
    rw [Data.set_mem_apply, hm_mem]
    wram_simp [show workBase + 2 * w + w * w + i.val * w + j.val ≠
        workBase + w + w * w + piv.val by omega]
    exact hnu_mem i j
  have hm_row : VecMem (m.set jReg 0).mem rBase w row := fun j => by
    rw [Data.set_mem_apply, hm_mem]
    wram_simp [show rBase + j.val ≠ workBase + w + w * w + piv.val by omega]
    exact hrow_mem j
  refine WP.of_spec (normRowLoop_spec (m.set jReg 0) hp
    (coreRegs_of_eq hmc fun _ hi => set_regs_of_val_lt jReg hi (by decide) _ _)
    (by wram_simp [hm_rb]) piv (by wram_simp [hm_pb]) (by wram_simp) (by wram_simp [hm_inv, inv])
    hinv_lt hrb_ge hrb_le hrow_lt hm_nh hm_nu hm_row hfit) ?_
  rintro y ⟨ynh, ynu, yfr, yc, yreg⟩
  have hsize_le : (p - 2).size ≤ Nat.log 2 p + 1 :=
    Nat.size_le.mpr (lt_of_le_of_lt (Nat.sub_le p 2) (Nat.lt_pow_succ_log_self Nat.one_lt_two p))
  refine ⟨by
    wram_simp
    omega, ynh, ynu, fun a ha => ?_, yc, fun i hi => ?_⟩
  · rw [yfr a (by omega), Data.set_mem_apply, hm_mem]
    wram_simp [show a ≠ workBase + w + w * w + piv.val by omega]
  · rw [yreg i hi, Data.set_regs_of_ne (ne_of_keep15 jReg hi (by decide))]
    exact hm_keep i hi

private def pivotCount {w : ℕ} (has : Fin w → ℕ) : ℕ :=
  (Finset.univ.filter fun c : Fin w => has c = 1).card

private theorem pivotCount_le {w : ℕ} (has : Fin w → ℕ) : pivotCount has ≤ w := by
  unfold pivotCount
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin w)) (fun c => has c = 1)

private theorem pivotCount_update_one {w : ℕ} {has : Fin w → ℕ} {piv : Fin w} (h0 : has piv = 0) :
    pivotCount (Function.update has piv 1) = pivotCount has + 1 := by
  have hmem : piv ∉ Finset.univ.filter fun c : Fin w => has c = 1 := by simp [h0]
  have heq : (Finset.univ.filter fun c : Fin w => Function.update has piv 1 c = 1) =
      insert piv (Finset.univ.filter fun c : Fin w => has c = 1) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hcp : c = piv
    · subst hcp
      simp
    · simp [hcp]
  rw [pivotCount, heq, Finset.card_insert_of_notMem hmem, pivotCount]

private theorem echelonShape_insertRowNat {p w : ℕ} (hprime : p.Prime)
    {has : Fin w → ℕ} {U : Matrix (Fin w) (Fin w) ℕ} (hsh : EchelonShape p w has U)
    {row : Fin w → ℕ} (hrow : ∀ j, row j < p) :
    let st' := insertRowNat p w (has, U) row
    EchelonShape p w st'.fst st'.snd ∧
    pivotCount has ≤ pivotCount st'.fst ∧
    (match firstNonzero? w (reduceRowNat p w has U row) with
      | none => pivotCount st'.fst = pivotCount has
      | some _ => pivotCount st'.fst = pivotCount has + 1) := by
  obtain ⟨hr_lt, hr_zero, _⟩ := reduceRowNat_spec hprime.one_lt hsh hrow
  set r := reduceRowNat p w has U row
  cases hfn : firstNonzero? w r with
  | none =>
    dsimp only [insertRowNat]
    rw [hfn]
    exact ⟨hsh, le_rfl, rfl⟩
  | some piv =>
    obtain ⟨hrpiv_ne, hr_before⟩ := firstNonzero?_eq_some_spec hfn
    have hpiv0 : has piv = 0 := by
      have hle := hsh.has_le piv
      by_contra hne
      exact hrpiv_ne (hr_zero piv (by omega))
    have hcnt := pivotCount_update_one hpiv0
    dsimp only [insertRowNat]
    rw [hfn]
    dsimp only
    exact ⟨echelonShape_insertPivot hprime hsh hr_lt hrpiv_ne hr_before, by omega, hcnt⟩

private def rowBaseTime (w : ℕ) : ℕ := 11 * w * w + 23 * w + 13
private def pivExtraTime (p w : ℕ) : ℕ := 9 * w + 9 * (Nat.log 2 p + 1) + 15

private theorem insertRowCode_spec {ω p w workBase rBase : ℕ} (x : Data 28)
    (hprime : p.Prime) (hcore : CoreRegs p w workBase x) (hrb : x.regs rowBase = rBase)
    (hrb_ge : workBase + 2 * w + 2 * (w * w) ≤ rBase)
    (hrb_le : rBase + w ≤ workBase + 2 * w + 3 * (w * w))
    {st : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ} (hsh : EchelonShape p w st.fst st.snd)
    {row : Fin w → ℕ} (hrow_lt : ∀ j, row j < p)
    (hnh_mem : VecMem x.mem (workBase + w + w * w) w st.fst)
    (hnu_mem : MatMem x.mem (workBase + 2 * w + w * w) w st.snd)
    (hrow_mem : VecMem x.mem rBase w row)
    (hfit : WordFit ω p w workBase) :
    let st' := insertRowNat p w st row
    ∃ y, ExecWithin ω insertRowCode x y
        (rowBaseTime w + (pivotCount st'.fst - pivotCount st.fst) * pivExtraTime p w) ∧
      VecMem y.mem (workBase + w + w * w) w st'.fst ∧
      MatMem y.mem (workBase + 2 * w + w * w) w st'.snd ∧
      FrameOutside (workBase + w + w * w) (workBase + 2 * w + 3 * (w * w)) x.mem y.mem ∧
      FrameOutside rBase (rBase + w)
        (fun a => if workBase + 2 * w + 2 * (w * w) ≤ a ∧ a < workBase + 2 * w + 3 * (w * w)
          then x.mem a else y.mem a) y.mem ∧
      CoreRegs p w workBase y ∧
      (∀ i : Fin 28, i.val < 15 ∨ i = rowBase ∨ i = outReg → y.regs i = x.regs i) := by
  have hp1 : 1 < p := hprime.one_lt
  obtain ⟨hr_lt, _, _⟩ := reduceRowNat_spec hp1 hsh hrow_lt
  obtain ⟨_, _, hcnt_match⟩ := echelonShape_insertRowNat hprime hsh hrow_lt
  dsimp only
  unfold insertRowCode
  refine (WP.seq ?_).exists_execWithin
  wram_call (reduceRowCode_spec x hp1 hcore hrb hrb_ge hrb_le hsh.U_lt hrow_lt
    hnh_mem hnu_mem hrow_mem hfit) with z₁ ⟨hz1_row, hz1_fr, hz1_core, hz1_reg⟩
  have hz1_rb : z₁.regs rowBase = rBase := (hz1_reg rowBase (Or.inr (Or.inl rfl))).trans hrb
  have hz1_nh : VecMem z₁.mem (workBase + w + w * w) w st.fst :=
    vecMem_frame hnh_mem hz1_fr (Or.inl (by omega))
  have hz1_nu : MatMem z₁.mem (workBase + 2 * w + w * w) w st.snd :=
    matMem_frame hnu_mem hz1_fr (Or.inl (by omega))
  wram_call (findPivotCode_spec z₁ hz1_core hz1_rb hrb_le hz1_row hfit)
    with z₂ ⟨hz2_find, hz2_mem, hz2_core, hz2_reg⟩
  have hz2_rb : z₂.regs rowBase = rBase := (hz2_reg rowBase (Or.inr (Or.inl rfl))).trans hz1_rb
  set r := reduceRowNat p w st.fst st.snd row
  cases hfn : firstNonzero? w r with
  | none =>
    rw [hfn] at hz2_find hcnt_match
    wram_exec [hz2_find, hz2_core.hone]
    refine (fun hreg => ⟨by
      wram_simp [rowBaseTime]
      omega, ?_, ?_, ?_, ?_, coreRegs_of_keep15 hcore hreg, hreg⟩) fun i hi => by
      simp only [set_regs_of_keep15 tmpC hi (by decide)]
      exact (hz2_reg i hi).trans (hz1_reg i hi)
    · dsimp only [insertRowNat]
      rw [hfn]
      exact hz2_mem ▸ hz1_nh
    · dsimp only [insertRowNat]
      rw [hfn]
      exact hz2_mem ▸ hz1_nu
    · intro a ha
      rw [Data.set_mem_apply, hz2_mem]
      exact hz1_fr a (by omega)
    · intro a ha
      dsimp only
      rw [Data.set_mem_apply, hz2_mem]
      split_ifs with hW
      · exact hz1_fr a ha
      · rfl
  | some piv =>
    rw [hfn] at hz2_find hcnt_match
    wram_exec [hz2_find.1, hz2_core.hone]
    wram_call (insertPivotCode_spec z₂ hp1 hz2_core hz2_rb hrb_ge hrb_le hr_lt piv hz2_find.2
      (hz2_mem ▸ hz1_nh) (hz2_mem ▸ hz1_nu) (hz2_mem ▸ hz1_row) hfit)
      with z₃ ⟨hz3_nh, hz3_nu, hz3_fr, hz3_core, hz3_reg⟩
    have hdiff : pivotCount (insertRowNat p w st row).fst - pivotCount st.fst = 1 := by
      have : pivotCount (insertRowNat p w st row).fst = pivotCount st.fst + 1 := hcnt_match
      omega
    refine ⟨by
      wram_simp [rowBaseTime, pivExtraTime, hdiff]
      omega, ?_, ?_, ?_, ?_, hz3_core, ?_⟩
    · dsimp only [insertRowNat]
      rw [hfn]
      exact hz3_nh
    · dsimp only [insertRowNat]
      rw [hfn]
      exact hz3_nu
    · intro a ha
      rw [hz3_fr a (by omega), hz2_mem, hz1_fr a (by omega)]
    · intro a ha
      dsimp only
      split_ifs with hW
      · rw [hz3_fr a (by omega), hz2_mem, hz1_fr a ha]
      · rfl
    · intro i hi
      exact (hz3_reg i hi).trans ((hz2_reg i hi).trans (hz1_reg i hi))

private theorem termRowLoop_spec {ω p w workBase : ℕ} (x : Data 28)
    (hp : 0 < p) (hcore : CoreRegs p w workBase x)
    (t : GroupedCellTerm) (ht_row : t.row < w) (ht_col : t.col < w) (ht_coeff : t.coeff < p)
    {currU W : Matrix (Fin w) (Fin w) ℕ}
    (hU_lt : ∀ i j, currU i j < p) (hW_lt : ∀ i j, W i j < p)
    (hcu_mem : MatMem x.mem (workBase + w) w currU)
    (hW_mem : MatMem x.mem (workBase + 2 * w + 2 * (w * w)) w W)
    (hu0 : x.regs uReg = 0) (hd0 : x.regs tmpD = workBase + w)
    (hb0 : x.regs tmpB = workBase + 2 * w + 2 * (w * w))
    (hrb : x.regs rowBase = t.row) (hpb : x.regs pivBase = t.col) (hca : x.regs tmpA = t.coeff)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω (.loop (.lt uReg wReg) termRowBody) x y (14 * w + 2) ∧
      MatMem y.mem (workBase + 2 * w + 2 * (w * w)) w
        (Matrix.of fun u j =>
          if t.col = j.val then (W u j + (currU u ⟨t.row, ht_row⟩ * t.coeff) % p) % p
          else W u j) ∧
      FrameOutside (workBase + 2 * w + 2 * (w * w)) (workBase + 2 * w + 3 * (w * w)) x.mem y.mem ∧
      CoreRegs p w workBase y ∧
      (∀ i : Fin 28, i.val < 14 ∨ i = outReg → y.regs i = x.regs i) := by
  let P (k : ℕ) (s : Data 28) : Prop :=
    CoreRegs p w workBase s ∧
    s.regs tmpD = workBase + w + k * w ∧
    s.regs tmpB = workBase + 2 * w + 2 * (w * w) + k * w ∧
    s.regs rowBase = t.row ∧ s.regs pivBase = t.col ∧ s.regs tmpA = t.coeff ∧
    (∀ u j : Fin w, s.mem (workBase + 2 * w + 2 * (w * w) + u.val * w + j.val) =
      if u.val < k ∧ t.col = j.val then
        (W u j + (currU u ⟨t.row, ht_row⟩ * t.coeff) % p) % p
      else W u j) ∧
    FrameOutside (workBase + 2 * w + 2 * (w * w)) (workBase + 2 * w + 3 * (w * w)) x.mem s.mem ∧
    (∀ i : Fin 28, i.val < 14 ∨ i = outReg → s.regs i = x.regs i)
  refine (WP.of_spec (ExecWithin.loop_count (N := w) (T := 12) P (fun _ hy => hy.1.hw)
    ?_ ?_ ?_) ?_).exists_execWithin
  · rintro s ⟨sc, shd, shb, shrb, shpb, shca, hWcur, sfr, sreg⟩ hlt
    let u₀ : Fin w := ⟨s.regs uReg, hlt⟩
    have huw_le : (s.regs uReg + 1) * w ≤ w * w := Nat.mul_le_mul_right w hlt
    have hlt_row := fin_mul_add_lt hlt ht_row
    have hlt_col := fin_mul_add_lt hlt ht_col
    have hU_val : s.mem (workBase + w + s.regs uReg * w + t.row) = currU u₀ ⟨t.row, ht_row⟩ := by
      rw [sfr (workBase + w + s.regs uReg * w + t.row) (by omega)]
      exact hcu_mem u₀ ⟨t.row, ht_row⟩
    have hW_val : s.mem (workBase + 2 * w + 2 * (w * w) + s.regs uReg * w + t.col) =
        W u₀ ⟨t.col, ht_col⟩ := by
      simpa [u₀] using hWcur u₀ ⟨t.col, ht_col⟩
    have hf1 : Fits ω (workBase + w + s.regs uReg * w + t.row) := hfit.of_le (by omega)
    have hmul_le : currU u₀ ⟨t.row, ht_row⟩ * t.coeff ≤ p * p :=
      Nat.mul_le_mul (hU_lt u₀ ⟨t.row, ht_row⟩).le ht_coeff.le
    have hf2 : Fits ω (currU u₀ ⟨t.row, ht_row⟩ * t.coeff) := hfit.of_le (by omega)
    have hf3 : Fits ω (currU u₀ ⟨t.row, ht_row⟩ * t.coeff % p) :=
      hfit.of_le ((Nat.mod_lt _ hp).le.trans (by omega))
    have hf4 : Fits ω (workBase + 2 * w + 2 * (w * w) + s.regs uReg * w + t.col) :=
      hfit.of_le (by omega)
    have hf5 : Fits ω (W u₀ ⟨t.col, ht_col⟩ + currU u₀ ⟨t.row, ht_row⟩ * t.coeff % p) := by
      have h1 := hW_lt u₀ ⟨t.col, ht_col⟩
      have h2 := Nat.mod_lt (currU u₀ ⟨t.row, ht_row⟩ * t.coeff) hp
      exact hfit.of_le (by omega)
    have hf6 : Fits ω ((W u₀ ⟨t.col, ht_col⟩ + currU u₀ ⟨t.row, ht_row⟩ * t.coeff % p) % p) :=
      hfit.of_le ((Nat.mod_lt _ hp).le.trans (by omega))
    have hf7 : Fits ω (workBase + w + s.regs uReg * w + w) := hfit.of_le (by nlinarith)
    have hf8 : Fits ω (workBase + 2 * w + 2 * (w * w) + s.regs uReg * w + w) :=
      hfit.of_le (by nlinarith)
    have hf9 : Fits ω (s.regs uReg + 1) := hfit.of_le (by omega)
    unfold termRowBody
    wram_exec [sc.hp, sc.hw, sc.hone, shd, shb, shrb, shpb, shca, hU_val, hW_val]
    refine (fun hreg => ⟨⟨coreRegs_of_lt14 hcore hreg,
      by wram_simp; ring, by wram_simp; ring, by wram_simp [shrb], by wram_simp [shpb],
      by wram_simp [shca], ?_, ?_, hreg⟩, by wram_simp⟩) fun i hi => by
      rw [set_regs_of_lt_or_out uReg hi (by decide), set_regs_of_lt_or_out tmpB hi (by decide),
        set_regs_of_lt_or_out tmpD hi (by decide), Data.write_regs,
        set_regs_of_lt_or_out val2 hi (by decide), set_regs_of_lt_or_out val2 hi (by decide),
        set_regs_of_lt_or_out val2 hi (by decide), set_regs_of_lt_or_out addr2 hi (by decide),
        set_regs_of_lt_or_out val1 hi (by decide), set_regs_of_lt_or_out val1 hi (by decide),
        set_regs_of_lt_or_out val1 hi (by decide), set_regs_of_lt_or_out addr1 hi (by decide)]
      exact sreg i hi
    · intro u j
      by_cases huj : u = u₀ ∧ t.col = j.val
      · obtain ⟨rfl, hjc⟩ := huj
        have hjf : j = ⟨t.col, ht_col⟩ := Fin.ext hjc.symm
        subst hjf
        wram_simp
        simp [u₀]
      · have haddr_ne : workBase + 2 * w + 2 * (w * w) + u.val * w + j.val ≠
            workBase + 2 * w + 2 * (w * w) + s.regs uReg * w + t.col := fun heq => by
          obtain ⟨hd, hm⟩ := fin_mul_add_inj j.isLt ht_col
            (by omega : u.val * w + j.val = s.regs uReg * w + t.col)
          exact huj ⟨Fin.ext hd, hm.symm⟩
        wram_simp [haddr_ne]
        rw [hWcur u j]
        have hiff : (u.val ≤ s.regs uReg ∧ t.col = j.val) ↔
            (u.val < s.regs uReg ∧ t.col = j.val) := by
          constructor
          · rintro ⟨hu, hj⟩
            have hne : u.val ≠ s.regs uReg := fun h => huj ⟨Fin.ext h, hj⟩
            exact ⟨by omega, hj⟩
          · rintro ⟨hu, hj⟩
            exact ⟨by omega, hj⟩
        simp [hiff]
    · intro a ha
      wram_simp [show a ≠ workBase + 2 * w + 2 * (w * w) + s.regs uReg * w + t.col by omega]
      exact sfr a ha
  · omega
  · refine ⟨hcore, by simpa [hu0] using hd0, by simpa [hu0] using hb0, hrb, hpb, hca,
      fun u j => by simpa [hu0] using hW_mem u j, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro y ⟨⟨yc, _, _, _, _, _, hWcur, yfr, yreg⟩, _⟩
    refine ⟨by
      wram_simp [hu0]
      omega, fun u j => ?_, yfr, yc, yreg⟩
    simpa [u.isLt] using hWcur u j

private def encodeGroupTerms (terms : List GroupedCellTerm) : List ℕ :=
  terms.length :: (terms.flatMap fun t => [t.row, t.col, t.coeff])

private def encodeGroupedLayerOf (groups : List (List GroupedCellTerm)) : List ℕ :=
  groups.length :: (groups.flatMap encodeGroupTerms)

private theorem encodeGroupedLayer_eq (p : ℕ) (states : List ℕ) (terms : List SparseNatCellTerm) :
    encodeGroupedLayer p states terms =
      encodeGroupedLayerOf (groupedLayerTerms p states terms) := by
  simp only [encodeGroupedLayer, encodeGroupedLayerOf, groupedLayerTerms, encodeGroupTerms,
    List.length_map, List.flatMap_map]

private theorem flatMap_triple_length (ts : List GroupedCellTerm) :
    (ts.flatMap fun t => [t.row, t.col, t.coeff]).length = 3 * ts.length := by
  induction ts with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem termLoop_spec {ω p w workBase : ℕ} (hp : 0 < p)
    {currU : Matrix (Fin w) (Fin w) ℕ} (hU_lt : ∀ i j, currU i j < p)
    (terms : List GroupedCellTerm) (ht_wf : ∀ t ∈ terms, t.row < w ∧ t.col < w ∧ t.coeff < p)
    (rest : List ℕ) (pos : ℕ)
    (hpos_end : pos + (terms.flatMap fun t => [t.row, t.col, t.coeff]).length +
      rest.length ≤ workBase)
    (W₀ : Matrix (Fin w) (Fin w) ℕ) (hW₀_lt : ∀ i j, W₀ i j < p)
    (x : Data 28) (hcore : CoreRegs p w workBase x)
    (hcur : x.regs cursor = pos) (htrem : x.regs termsRem = terms.length)
    (hcu_mem : MatMem x.mem (workBase + w) w currU)
    (hW_mem : MatMem x.mem (workBase + 2 * w + 2 * (w * w)) w W₀)
    (hstream : Block.HoldsList pos ((terms.flatMap fun t => [t.row, t.col, t.coeff]) ++ rest) x.mem)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω (.loop (.lt zero termsRem) termBody) x y
        (terms.length * (14 * w + 14) + 2) ∧
      y.regs cursor = pos + 3 * terms.length ∧
      MatMem y.mem (workBase + 2 * w + 2 * (w * w)) w
        (terms.foldl (fun W t =>
          Matrix.of fun u j =>
            if t.col = j.val then
              if hrow : t.row < w then
                (W u j + (currU u ⟨t.row, hrow⟩ * t.coeff) % p) % p
              else W u j
            else W u j) W₀) ∧
      FrameOutside (workBase + 2 * w + 2 * (w * w)) (workBase + 2 * w + 3 * (w * w)) x.mem y.mem ∧
      CoreRegs p w workBase y ∧
      (∀ i : Fin 28, i.val < 13 ∧ i ≠ cursor ∨ i = outReg → y.regs i = x.regs i) := by
  induction terms generalizing pos W₀ x with
  | nil =>
    have hstop : ¬ (Cond.lt zero termsRem).Holds x := by
      simp [Cond.holds_lt, hcore.hzero, htrem]
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by simp), by simpa using hcur, hW_mem,
      fun _ _ => rfl, hcore, fun _ _ => rfl⟩
  | cons t ts ih =>
    have ht_cur := ht_wf t List.mem_cons_self
    have hts_wf : ∀ t' ∈ ts, t'.row < w ∧ t'.col < w ∧ t'.coeff < p :=
      fun t' ht' => ht_wf t' (List.mem_cons_of_mem t ht')
    have hflat_cons : ((t :: ts).flatMap fun t => [t.row, t.col, t.coeff]) ++ rest =
        t.row :: t.col :: t.coeff :: ((ts.flatMap fun t => [t.row, t.col, t.coeff]) ++ rest) := by
      simp
    rw [hflat_cons] at hstream
    obtain ⟨hmem0, hst1⟩ := Block.holdsList_cons_iff.mp hstream
    obtain ⟨hmem1, hst2⟩ := Block.holdsList_cons_iff.mp hst1
    obtain ⟨hmem2, hst3⟩ := Block.holdsList_cons_iff.mp hst2
    have hpos3 : pos + 1 + 1 + 1 = pos + 3 := by omega
    rw [hpos3] at hst3
    have hflat_len : ((t :: ts).flatMap fun t => [t.row, t.col, t.coeff]).length =
        3 + (ts.flatMap fun t => [t.row, t.col, t.coeff]).length := by
      rw [flatMap_triple_length, flatMap_triple_length, List.length_cons]
      omega
    have hts_len := flatMap_triple_length ts
    have hf1 : Fits ω (pos + 1) := hfit.of_le (by omega)
    have hf2 : Fits ω (pos + 2) := hfit.of_le (by omega)
    have hf3 : Fits ω (pos + 3) := hfit.of_le (by omega)
    have hf_sub : Fits ω ts.length := hfit.of_le (by omega)
    have hcond : (Cond.lt zero termsRem).Holds x := by
      simp [Cond.holds_lt, hcore.hzero, htrem]
    refine (WP.loop_iter hcond ?_).exists_execWithin
    unfold termBody
    have hmem1' : x.mem (pos + 1) = t.col := hmem1
    have hmem2' : x.mem (pos + 2) = t.coeff := by simpa only [Nat.add_assoc] using hmem2
    wram_exec [hcore.hzero, hcore.hone, hcore.hcu, hcore.hwm, hcur, hmem0, hmem1', hmem2']
    let W₁ : Matrix (Fin w) (Fin w) ℕ :=
      Matrix.of fun u j =>
        if t.col = j.val then (W₀ u j + (currU u ⟨t.row, ht_cur.1⟩ * t.coeff) % p) % p
        else W₀ u j
    have hW₁_lt : ∀ u j, W₁ u j < p := fun u j => by
      simp only [W₁, Matrix.of_apply]
      split_ifs
      · exact Nat.mod_lt _ hp
      · exact hW₀_lt u j
    refine WP.of_spec (termRowLoop_spec _ hp (coreRegs_of_eq hcore fun i hi => by
        simp only [set_regs_of_val_lt tmpB hi (by decide), set_regs_of_val_lt tmpD hi (by decide),
          set_regs_of_val_lt uReg hi (by decide), set_regs_of_val_lt cursor hi (by decide),
          set_regs_of_val_lt tmpA hi (by decide), set_regs_of_val_lt pivBase hi (by decide),
          set_regs_of_val_lt rowBase hi (by decide)])
      t ht_cur.1 ht_cur.2.1 ht_cur.2.2 hU_lt hW₀_lt hcu_mem hW_mem (by wram_simp)
      (by wram_simp [hcore.hcu]) (by wram_simp [hcore.hwm]) (by wram_simp [hmem0])
      (by wram_simp [hmem1']) (by wram_simp [hmem2']) hfit) ?_
    rintro z₁ ⟨hz1_W, hz1_fr, hz1_core, hz1_reg⟩
    have hz1_tr : z₁.regs termsRem = ts.length + 1 :=
      (hz1_reg termsRem (Or.inl (by decide))).trans (by wram_simp [htrem, List.length_cons])
    have hz1_cur : z₁.regs cursor = pos + 3 :=
      (hz1_reg cursor (Or.inl (by decide))).trans (by wram_simp)
    wram_exec [hz1_core.hone, hz1_tr]
    refine WP.of_spec (ih hts_wf (pos + 3) (by omega) W₁ hW₁_lt _
      (coreRegs_of_eq hz1_core fun _ hi => set_regs_of_val_lt termsRem hi (by decide) _ _)
      (by wram_simp [hz1_cur]) (by wram_simp)
      (matMem_frame hcu_mem hz1_fr (Or.inl (by omega))) hz1_W
      (holdsList_frame hst3 hz1_fr (Or.inl (by simp only [List.length_append]; omega)))) ?_
    rintro z₂ ⟨hz2_cur, hz2_W, hz2_fr, hz2_core, hz2_reg⟩
    refine ⟨?_, ?_, ?_, fun a ha => (hz2_fr a ha).trans (hz1_fr a ha), hz2_core, fun i hi => ?_⟩
    · wram_simp
      simp only [List.length_cons]
      have hmul : (ts.length + 1) * (14 * w + 14) = ts.length * (14 * w + 14) + (14 * w + 14) := by
        ring
      omega
    · rw [hz2_cur, List.length_cons]
      omega
    · simpa only [List.foldl_cons, ht_cur.1, ↓reduceDIte] using hz2_W
    · have hlt14 := lt_or_out_of_lt_ne_cur (m := 14) (by decide) hi
      rw [hz2_reg i hi, Data.set_regs_of_ne (ne_of_lt_ne_cur termsRem hi (by decide)),
        hz1_reg i hlt14]
      simp only [set_regs_of_lt_or_out tmpB hlt14 (by decide),
        set_regs_of_lt_or_out tmpD hlt14 (by decide), set_regs_of_lt_or_out uReg hlt14 (by decide),
        set_regs_cursor_of_lt_ne_cur hi, set_regs_of_lt_or_out tmpA hlt14 (by decide),
        set_regs_of_lt_or_out pivBase hlt14 (by decide),
        set_regs_of_lt_or_out rowBase hlt14 (by decide)]

private theorem echelonShape_foldl_insertRowNat {p w : ℕ} (hprime : p.Prime)
    {W : Matrix (Fin w) (Fin w) ℕ} (hW_lt : ∀ u j, W u j < p)
    (us : List (Fin w)) {st : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ}
    (hsh : EchelonShape p w st.fst st.snd) :
    let res := us.foldl (fun s u => insertRowNat p w s (fun j => W u j)) st
    EchelonShape p w res.fst res.snd ∧ pivotCount st.fst ≤ pivotCount res.fst := by
  induction us generalizing st with
  | nil => exact ⟨hsh, le_rfl⟩
  | cons u us ih =>
    obtain ⟨hsh', hle', _⟩ := echelonShape_insertRowNat hprime hsh (hW_lt u)
    obtain ⟨hsh'', hle''⟩ := ih hsh'
    exact ⟨hsh'', hle'.trans hle''⟩

private theorem echelonShape_processGroupNat {p w : ℕ} (hprime : p.Prime)
    {currU : Matrix (Fin w) (Fin w) ℕ} {g : List GroupedCellTerm}
    (hg : ∀ t ∈ g, t.row < w ∧ t.col < w)
    {st : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ} (hsh : EchelonShape p w st.fst st.snd) :
    let res := processGroupNat p w currU st g
    EchelonShape p w res.fst res.snd ∧ pivotCount st.fst ≤ pivotCount res.fst :=
  echelonShape_foldl_insertRowNat hprime (accumGroupNat_spec hprime.pos currU g hg).1
    (List.finRange w) hsh

private theorem echelonShape_foldl_processGroupNat {p w : ℕ} (hprime : p.Prime)
    {currU : Matrix (Fin w) (Fin w) ℕ} {gs : List (List GroupedCellTerm)}
    (hgs : ∀ g ∈ gs, ∀ t ∈ g, t.row < w ∧ t.col < w)
    {st : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ} (hsh : EchelonShape p w st.fst st.snd) :
    let res := gs.foldl (processGroupNat p w currU) st
    EchelonShape p w res.fst res.snd ∧ pivotCount st.fst ≤ pivotCount res.fst := by
  induction gs generalizing st with
  | nil => exact ⟨hsh, le_rfl⟩
  | cons g gs ih =>
    obtain ⟨hsh', hle'⟩ := echelonShape_processGroupNat hprime (hgs g List.mem_cons_self) hsh
    obtain ⟨hsh'', hle''⟩ := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) hsh'
    exact ⟨hsh'', hle'.trans hle''⟩

private theorem insertAllRows_tail_mem {w workBase k : ℕ} {mem₀ mem₁ : ℕ → ℕ}
    {W : Matrix (Fin w) (Fin w) ℕ}
    (hWfr : FrameOutside (workBase + 2 * w + 2 * (w * w) + k * w)
      (workBase + 2 * w + 2 * (w * w) + k * w + w)
      (fun a => if workBase + 2 * w + 2 * (w * w) ≤ a ∧ a < workBase + 2 * w + 3 * (w * w)
        then mem₀ a else mem₁ a) mem₁)
    (sWrem : ∀ u j : Fin w, k ≤ u.val →
      mem₀ (workBase + 2 * w + 2 * (w * w) + u.val * w + j.val) = W u j) :
    ∀ u j : Fin w, k + 1 ≤ u.val →
      mem₁ (workBase + 2 * w + 2 * (w * w) + u.val * w + j.val) = W u j := fun u j hu => by
  have hlt_u := fin_mul_add_lt u.isLt j.isLt
  have hge_u : k * w + w ≤ u.val * w + j.val := by
    have : (k + 1) * w ≤ u.val * w := Nat.mul_le_mul_right w hu
    nlinarith
  have h1 := hWfr (workBase + 2 * w + 2 * (w * w) + u.val * w + j.val) (by omega)
  simp only [show workBase + 2 * w + 2 * (w * w) ≤
      workBase + 2 * w + 2 * (w * w) + u.val * w + j.val ∧
      workBase + 2 * w + 2 * (w * w) + u.val * w + j.val <
      workBase + 2 * w + 3 * (w * w) by omega, and_self, ↓reduceIte] at h1
  exact h1.trans (sWrem u j (by omega))

private theorem insertAllRowsLoop_spec {ω p w workBase : ℕ} (hprime : p.Prime)
    {W : Matrix (Fin w) (Fin w) ℕ} (hW_lt : ∀ i j, W i j < p)
    {st₀ : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ} (hsh₀ : EchelonShape p w st₀.fst st₀.snd)
    (x : Data 28) (hcore : CoreRegs p w workBase x)
    (hu0 : x.regs uReg = 0) (hrb0 : x.regs rowBase = workBase + 2 * w + 2 * (w * w))
    (hnh_mem : VecMem x.mem (workBase + w + w * w) w st₀.fst)
    (hnu_mem : MatMem x.mem (workBase + 2 * w + w * w) w st₀.snd)
    (hW_mem : MatMem x.mem (workBase + 2 * w + 2 * (w * w)) w W)
    (hfit : WordFit ω p w workBase) :
    let stF := (List.finRange w).foldl (fun st u => insertRowNat p w st (fun j => W u j)) st₀
    ∃ y, ExecWithin ω (.loop (.lt uReg wReg) insertAllRowsBody) x y
        (w * (rowBaseTime w + 4) +
          (pivotCount stF.fst - pivotCount st₀.fst) * pivExtraTime p w + 2) ∧
      VecMem y.mem (workBase + w + w * w) w stF.fst ∧
      MatMem y.mem (workBase + 2 * w + w * w) w stF.snd ∧
      FrameOutside (workBase + w + w * w) (workBase + 2 * w + 3 * (w * w)) x.mem y.mem ∧
      CoreRegs p w workBase y ∧
      (∀ i : Fin 28, i.val < 14 ∨ i = outReg → y.regs i = x.regs i) := by
  let stAt (k : ℕ) : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ :=
    ((List.finRange w).take k).foldl (fun st u => insertRowNat p w st (fun j => W u j)) st₀
  have hshAt : ∀ k, EchelonShape p w (stAt k).fst (stAt k).snd :=
    fun k => (echelonShape_foldl_insertRowNat hprime hW_lt ((List.finRange w).take k) hsh₀).1
  have hloop : ∀ (rem k : ℕ), k + rem = w → ∀ (s : Data 28),
      CoreRegs p w workBase s → s.regs uReg = k →
      s.regs rowBase = workBase + 2 * w + 2 * (w * w) + k * w →
      VecMem s.mem (workBase + w + w * w) w (stAt k).fst →
      MatMem s.mem (workBase + 2 * w + w * w) w (stAt k).snd →
      (∀ u j : Fin w, k ≤ u.val →
        s.mem (workBase + 2 * w + 2 * (w * w) + u.val * w + j.val) = W u j) →
      ∃ y, ExecWithin ω (.loop (.lt uReg wReg) insertAllRowsBody) s y
          (rem * (rowBaseTime w + 4) +
            (pivotCount (stAt w).fst - pivotCount (stAt k).fst) * pivExtraTime p w + 2) ∧
        VecMem y.mem (workBase + w + w * w) w (stAt w).fst ∧
        MatMem y.mem (workBase + 2 * w + w * w) w (stAt w).snd ∧
        FrameOutside (workBase + w + w * w) (workBase + 2 * w + 3 * (w * w)) s.mem y.mem ∧
        CoreRegs p w workBase y ∧
        (∀ i : Fin 28, i.val < 14 ∨ i = outReg → y.regs i = s.regs i) := by
    intro rem
    induction rem with
    | zero =>
      intro k hk s sc su _ snh snu _
      have hkw : k = w := by omega
      subst hkw
      have hstop : ¬ (Cond.lt uReg wReg).Holds s := by simp [Cond.holds_lt, su, sc.hw]
      exact ⟨s, (ExecWithin.loop_exit hstop).mono (by simp), snh, snu, fun _ _ => rfl, sc,
        fun _ _ => rfl⟩
    | succ rem ih =>
      intro k hk s sc su srb snh snu sWrem
      have hklt : k < w := by omega
      let u₀ : Fin w := ⟨k, hklt⟩
      have hcond : (Cond.lt uReg wReg).Holds s := by simp [Cond.holds_lt, su, sc.hw, hklt]
      have hst_succ : stAt (k + 1) = insertRowNat p w (stAt k) (fun j => W u₀ j) := by
        dsimp only [stAt]
        rw [take_succ_finRange hklt, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨_, hcnt_le1, _⟩ := echelonShape_insertRowNat hprime (hshAt k) (hW_lt u₀)
      have hcnt_le2 : pivotCount (stAt (k + 1)).fst ≤ pivotCount (stAt w).fst := by
        have hsplit : stAt w = ((List.finRange w).drop (k + 1)).foldl
            (fun st u => insertRowNat p w st (fun j => W u j)) (stAt (k + 1)) := by
          dsimp only [stAt]
          rw [List.take_of_length_le (by simp), ← List.foldl_append, List.take_append_drop]
        rw [hsplit]
        exact (echelonShape_foldl_insertRowNat hprime hW_lt _ (hshAt (k + 1))).2
      have hkw_le : (k + 1) * w ≤ w * w := Nat.mul_le_mul_right w hklt
      refine (WP.loop_iter hcond ?_).exists_execWithin
      unfold insertAllRowsBody
      wram_call (insertRowCode_spec s hprime sc srb (by omega) (by nlinarith) (hshAt k) (hW_lt u₀)
        snh snu (fun j => sWrem u₀ j le_rfl) hfit)
        with z₁ ⟨hz1_nh, hz1_nu, hz1_fr, hz1_Wfr, hz1_core, hz1_reg⟩
      have hz1_rb : z₁.regs rowBase = workBase + 2 * w + 2 * (w * w) + k * w :=
        (hz1_reg rowBase (Or.inr (Or.inl rfl))).trans srb
      have hz1_u : z₁.regs uReg = k := (hz1_reg uReg (Or.inl (by decide))).trans su
      have hf_rb1 : Fits ω (workBase + 2 * w + 2 * (w * w) + k * w + w) :=
        hfit.of_le (by nlinarith)
      have hf_u1 : Fits ω (k + 1) := hfit.of_le (by omega)
      wram_exec [hz1_core.hw, hz1_core.hone, hz1_rb, hz1_u]
      refine WP.of_spec (ih (k + 1) (by omega) _
        (coreRegs_of_eq hz1_core fun i hi => by
          simp only [set_regs_of_val_lt uReg hi (by decide),
            set_regs_of_val_lt rowBase hi (by decide)])
        (by wram_simp) (by wram_simp; ring)
        (hst_succ.symm ▸ hz1_nh) (hst_succ.symm ▸ hz1_nu)
        (insertAllRows_tail_mem hz1_Wfr sWrem)) ?_
      rintro z₂ ⟨hz2_nh, hz2_nu, hz2_fr, hz2_core, hz2_reg⟩
      refine ⟨?_, hz2_nh, hz2_nu, fun a ha => (hz2_fr a ha).trans (hz1_fr a ha), hz2_core,
        fun i hi => ?_⟩
      · wram_simp
        rw [← hst_succ]
        have hle1 : pivotCount (stAt k).fst ≤ pivotCount (stAt (k + 1)).fst :=
          hst_succ.symm ▸ hcnt_le1
        have hmul_tel :
            (pivotCount (stAt w).fst - pivotCount (stAt (k + 1)).fst) * pivExtraTime p w +
            (pivotCount (stAt (k + 1)).fst - pivotCount (stAt k).fst) * pivExtraTime p w =
            (pivotCount (stAt w).fst - pivotCount (stAt k).fst) * pivExtraTime p w := by
          rw [← Nat.add_mul, show (pivotCount (stAt w).fst - pivotCount (stAt (k + 1)).fst) +
              (pivotCount (stAt (k + 1)).fst - pivotCount (stAt k).fst) =
              pivotCount (stAt w).fst - pivotCount (stAt k).fst by omega]
        have hstep_mul : (rem + 1) * (rowBaseTime w + 4) =
            rem * (rowBaseTime w + 4) + (rowBaseTime w + 4) := by ring
        omega
      · have hlt15 : i.val < 15 ∨ i = rowBase ∨ i = outReg := by
          rcases hi with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr h)
        rw [hz2_reg i hi]
        simp only [set_regs_of_lt_or_out uReg hi (by decide),
          set_regs_of_lt_or_out rowBase hi (by decide)]
        exact hz1_reg i hlt15
  have hdone := hloop w 0 (by omega) x hcore hu0 (by simpa using hrb0) hnh_mem hnu_mem
    (fun u j _ => hW_mem u j)
  have htake_w : (List.finRange w).take w = List.finRange w := by simp
  simpa only [stAt, List.take_zero, List.foldl_nil, htake_w] using hdone

private theorem groupBody_spec {ω p w workBase : ℕ} (hprime : p.Prime)
    {currU : Matrix (Fin w) (Fin w) ℕ} (hU_lt : ∀ i j, currU i j < p)
    (g : List GroupedCellTerm) (hg_wf : ∀ t ∈ g, t.row < w ∧ t.col < w ∧ t.coeff < p)
    (rest : List ℕ) (pos grem : ℕ)
    (hpos_end : pos + 1 + 3 * g.length + rest.length ≤ workBase)
    (hgrem_fit : grem ≤ workBase)
    (st₀ : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ) (hsh₀ : EchelonShape p w st₀.fst st₀.snd)
    (x : Data 28) (hcore : CoreRegs p w workBase x)
    (hcur : x.regs cursor = pos) (hgrem : x.regs groupsRem = grem + 1)
    (hcu_mem : MatMem x.mem (workBase + w) w currU)
    (hnh_mem : VecMem x.mem (workBase + w + w * w) w st₀.fst)
    (hnu_mem : MatMem x.mem (workBase + 2 * w + w * w) w st₀.snd)
    (hstream : Block.HoldsList pos (encodeGroupTerms g ++ rest) x.mem)
    (hfit : WordFit ω p w workBase) :
    let st₁ := processGroupNat p w currU st₀ g
    ∃ y, ExecWithin ω groupBody x y
        (w * (rowBaseTime w + 4) + 5 * w * w + 15 + g.length * (14 * w + 14) +
          (pivotCount st₁.fst - pivotCount st₀.fst) * pivExtraTime p w) ∧
      y.regs cursor = pos + 1 + 3 * g.length ∧ y.regs groupsRem = grem ∧
      VecMem y.mem (workBase + w + w * w) w st₁.fst ∧
      MatMem y.mem (workBase + 2 * w + w * w) w st₁.snd ∧
      FrameOutside (workBase + w + w * w) (workBase + 2 * w + 3 * (w * w)) x.mem y.mem ∧
      CoreRegs p w workBase y ∧
      (∀ i : Fin 28, i.val < 12 ∧ i ≠ cursor ∨ i = outReg → y.regs i = x.regs i) := by
  have hp0 : 0 < p := hprime.pos
  have hglen_3 := flatMap_triple_length g
  obtain ⟨hmem_glen, hst_g⟩ := Block.holdsList_cons_iff.mp hstream
  unfold groupBody
  wram_exec [hcore.hwm, hcore.hw2]
  refine WP.of_spec (zeroSliceCode_spec (base := workBase + 2 * w + 2 * (w * w)) (len := w * w) _
    (by wram_simp [hcore.hzero]) (by wram_simp [hcore.hone]) (by wram_simp) (by wram_simp)
    (hfit.of_le (by omega))) ?_
  rintro z₁ ⟨hz1_zero, hz1_fr, hz1_reg⟩
  obtain ⟨hz1_core, hz1_keep⟩ := zeroSlice_post_core hcore hz1_reg
  have hz1_cur : z₁.regs cursor = pos := (hz1_keep cursor (Or.inl (by decide))).trans hcur
  have hz1_grem : z₁.regs groupsRem = grem + 1 :=
    (hz1_keep groupsRem (Or.inl (by decide))).trans hgrem
  have hz1_glen : z₁.mem pos = g.length := (hz1_fr pos (by omega)).trans hmem_glen
  have hf_pos1 : Fits ω (pos + 1) := hfit.of_le (by omega)
  wram_exec [hz1_core.hone, hz1_cur, hz1_glen]
  have hW0_mem : MatMem z₁.mem (workBase + 2 * w + 2 * (w * w)) w 0 := fun u j => by
    simpa only [Nat.add_assoc, Matrix.zero_apply] using hz1_zero _ (fin_mul_add_lt u.isLt j.isLt)
  have hz1_cu : MatMem z₁.mem (workBase + w) w currU :=
    matMem_frame hcu_mem hz1_fr (Or.inl (by omega))
  have hz1_st : Block.HoldsList (pos + 1)
      ((g.flatMap fun t => [t.row, t.col, t.coeff]) ++ rest) z₁.mem :=
    holdsList_frame hst_g hz1_fr (Or.inl (by simp only [List.length_append, hglen_3]; omega))
  refine WP.of_spec (termLoop_spec hp0 hU_lt g hg_wf rest (pos + 1) (by omega) 0 (fun _ _ => hp0) _
    (coreRegs_of_eq hz1_core fun i hi => by
      simp only [set_regs_of_val_lt cursor hi (by decide),
        set_regs_of_val_lt termsRem hi (by decide)])
    (by wram_simp) (by wram_simp) hz1_cu hW0_mem hz1_st hfit) ?_
  rintro z₂ ⟨hz2_cur, hz2_W, hz2_fr, hz2_core, hz2_reg⟩
  wram_exec [hz2_core.hzero, hz2_core.hwm]
  have hW_spec := accumGroupNat_spec hp0 currU g (fun t ht => ⟨(hg_wf t ht).1, (hg_wf t ht).2.1⟩)
  have hz2_nh : VecMem z₂.mem (workBase + w + w * w) w st₀.fst :=
    vecMem_frame (vecMem_frame hnh_mem hz1_fr (Or.inl (by omega))) hz2_fr (Or.inl (by omega))
  have hz2_nu : MatMem z₂.mem (workBase + 2 * w + w * w) w st₀.snd :=
    matMem_frame (matMem_frame hnu_mem hz1_fr (Or.inl (by omega))) hz2_fr (Or.inl (by omega))
  refine WP.of_spec (insertAllRowsLoop_spec hprime hW_spec.1 hsh₀ _
    (coreRegs_of_eq hz2_core fun i hi => by
      simp only [set_regs_of_val_lt rowBase hi (by decide),
        set_regs_of_val_lt uReg hi (by decide)])
    (by wram_simp) (by wram_simp) hz2_nh hz2_nu hz2_W hfit) ?_
  rintro z₃ ⟨hz3_nh, hz3_nu, hz3_fr, hz3_core, hz3_reg⟩
  have hz3_grem : z₃.regs groupsRem = grem + 1 :=
    (hz3_reg groupsRem (Or.inl (by decide))).trans (by
      wram_simp
      exact (hz2_reg groupsRem (Or.inl ⟨by decide, by decide⟩)).trans (by wram_simp [hz1_grem]))
  have hz3_cur : z₃.regs cursor = pos + 1 + 3 * g.length :=
    (hz3_reg cursor (Or.inl (by decide))).trans (by wram_simp [hz2_cur])
  have hf_gs : Fits ω grem := hfit.of_le (by omega)
  wram_exec [hz3_core.hone, hz3_grem]
  refine ⟨by
    have h5w : 5 * w * w = 5 * (w * w) := by ring
    change _ ≤ w * (rowBaseTime w + 4) + 5 * w * w + 15 + g.length * (14 * w + 14) +
      (pivotCount (processGroupNat p w currU st₀ g).fst - pivotCount st₀.fst) * pivExtraTime p w
    dsimp only [processGroupNat]
    omega, by wram_simp [hz3_cur], by wram_simp, hz3_nh, hz3_nu, fun a ha => ?_,
    coreRegs_of_eq hz3_core fun _ hi => set_regs_of_val_lt groupsRem hi (by decide) _ _,
    fun i hi => ?_⟩
  · rw [Data.set_mem_apply, hz3_fr a ha, Data.set_mem_apply, Data.set_mem_apply,
      hz2_fr a (by omega), Data.set_mem_apply, Data.set_mem_apply, hz1_fr a (by omega),
      Data.set_mem_apply, Data.set_mem_apply]
  · have hlt14 := lt_or_out_of_lt_ne_cur (m := 14) (by decide) hi
    have hlt13 : i.val < 13 ∧ i ≠ cursor ∨ i = outReg := by
      rcases hi with ⟨h, hc⟩ | h
      · exact Or.inl ⟨by omega, hc⟩
      · exact Or.inr h
    rw [Data.set_regs_of_ne (ne_of_lt_ne_cur groupsRem hi (by decide)), hz3_reg i hlt14]
    simp only [set_regs_of_lt_or_out rowBase hlt14 (by decide),
      set_regs_of_lt_or_out uReg hlt14 (by decide)]
    rw [hz2_reg i hlt13]
    simp only [set_regs_of_lt_ne_cur termsRem hi (by decide), set_regs_cursor_of_lt_ne_cur hi]
    exact hz1_keep i (lt_or_out_of_lt_ne_cur (m := 16) (by decide) hi)

private theorem length_le_length_flatMap_cons {α β : Type*}
    (enc : α → List β) (hne : ∀ a, 1 ≤ (enc a).length) (xs : List α) :
    xs.length ≤ (xs.flatMap enc).length := by
  induction xs with
  | nil => simp
  | cons a _ ih =>
    have ha := hne a
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem groupLoop_spec {ω p w workBase : ℕ} (hprime : p.Prime)
    {currU : Matrix (Fin w) (Fin w) ℕ} (hU_lt : ∀ i j, currU i j < p)
    (groups : List (List GroupedCellTerm))
    (hgroups_wf : ∀ g ∈ groups, ∀ t ∈ g, t.row < w ∧ t.col < w ∧ t.coeff < p)
    (rest : List ℕ) (pos : ℕ)
    (hpos_end : pos + (groups.flatMap encodeGroupTerms).length + rest.length ≤ workBase)
    (st₀ : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ) (hsh₀ : EchelonShape p w st₀.fst st₀.snd)
    (x : Data 28) (hcore : CoreRegs p w workBase x)
    (hcur : x.regs cursor = pos) (hgrem : x.regs groupsRem = groups.length)
    (hcu_mem : MatMem x.mem (workBase + w) w currU)
    (hnh_mem : VecMem x.mem (workBase + w + w * w) w st₀.fst)
    (hnu_mem : MatMem x.mem (workBase + 2 * w + w * w) w st₀.snd)
    (hstream : Block.HoldsList pos (groups.flatMap encodeGroupTerms ++ rest) x.mem)
    (hfit : WordFit ω p w workBase) :
    let stF := groups.foldl (processGroupNat p w currU) st₀
    ∃ y, ExecWithin ω (.loop (.lt zero groupsRem) groupBody) x y
        (groups.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17) +
          (groups.map List.length).sum * (14 * w + 14) +
          (pivotCount stF.fst - pivotCount st₀.fst) * pivExtraTime p w + 2) ∧
      y.regs cursor = pos + (groups.flatMap encodeGroupTerms).length ∧
      VecMem y.mem (workBase + w + w * w) w stF.fst ∧
      MatMem y.mem (workBase + 2 * w + w * w) w stF.snd ∧
      FrameOutside (workBase + w + w * w) (workBase + 2 * w + 3 * (w * w)) x.mem y.mem ∧
      CoreRegs p w workBase y ∧
      (∀ i : Fin 28, i.val < 12 ∧ i ≠ cursor ∨ i = outReg → y.regs i = x.regs i) := by
  induction groups generalizing pos st₀ x with
  | nil =>
    have hstop : ¬ (Cond.lt zero groupsRem).Holds x := by
      simp [Cond.holds_lt, hcore.hzero, hgrem]
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by simp), by simpa using hcur, hnh_mem, hnu_mem,
      fun _ _ => rfl, hcore, fun _ _ => rfl⟩
  | cons g gs ih =>
    have hg_wf := hgroups_wf g List.mem_cons_self
    have hgs_wf : ∀ g' ∈ gs, ∀ t ∈ g', t.row < w ∧ t.col < w ∧ t.coeff < p :=
      fun g' hg' => hgroups_wf g' (List.mem_cons_of_mem g hg')
    have hglen_3 := flatMap_triple_length g
    have hflat_len : ((g :: gs).flatMap encodeGroupTerms).length =
        1 + 3 * g.length + (gs.flatMap encodeGroupTerms).length := by
      simp only [List.flatMap_cons, List.length_append, encodeGroupTerms, List.length_cons, hglen_3]
      omega
    have hlen_gs : gs.length ≤ (gs.flatMap encodeGroupTerms).length :=
      length_le_length_flatMap_cons encodeGroupTerms (fun _ => by simp [encodeGroupTerms]) gs
    have hstream' : Block.HoldsList pos
        (encodeGroupTerms g ++ (gs.flatMap encodeGroupTerms ++ rest)) x.mem := by
      simpa only [List.flatMap_cons, List.append_assoc] using hstream
    refine (WP.loop_iter (by simp [Cond.holds_lt, hcore.hzero, hgrem]) ?_).exists_execWithin
    refine WP.of_spec (groupBody_spec hprime hU_lt g hg_wf (gs.flatMap encodeGroupTerms ++ rest)
      pos gs.length (by simp only [List.length_append]; omega) (by omega) st₀ hsh₀ x hcore
      hcur hgrem hcu_mem hnh_mem hnu_mem hstream' hfit) ?_
    rintro z₁ ⟨hz1_cur, hz1_grem, hz1_nh, hz1_nu, hz1_fr, hz1_core, hz1_reg⟩
    set st₁ := processGroupNat p w currU st₀ g
    obtain ⟨hsh_st1, hcnt_st1⟩ := echelonShape_processGroupNat hprime (currU := currU)
      (fun t ht => ⟨(hg_wf t ht).1, (hg_wf t ht).2.1⟩) hsh₀
    have hcnt_gs := (echelonShape_foldl_processGroupNat hprime (currU := currU)
      (fun g' hg' t ht => ⟨(hgs_wf g' hg' t ht).1, (hgs_wf g' hg' t ht).2.1⟩) hsh_st1).2
    have hst_gs : Block.HoldsList (pos + 1 + 3 * g.length)
        (gs.flatMap encodeGroupTerms ++ rest) z₁.mem := by
      have h1 := (Block.holdsList_append_iff.mp hstream').2
      rw [show (encodeGroupTerms g).length = 1 + 3 * g.length by
        simp [encodeGroupTerms, hglen_3]; omega] at h1
      exact holdsList_frame (by simpa only [Nat.add_assoc] using h1) hz1_fr
        (Or.inl (by simp only [List.length_append]; omega))
    have hz1_cu : MatMem z₁.mem (workBase + w) w currU :=
      matMem_frame hcu_mem hz1_fr (Or.inl (by omega))
    refine WP.of_spec (ih hgs_wf (pos + 1 + 3 * g.length) (by omega) st₁ hsh_st1 z₁ hz1_core
      hz1_cur hz1_grem hz1_cu hz1_nh hz1_nu hst_gs) ?_
    rintro z₂ ⟨hz2_cur, hz2_nh, hz2_nu, hz2_fr, hz2_core, hz2_reg⟩
    refine ⟨?_, by rw [hz2_cur, hflat_len]; omega, hz2_nh, hz2_nu,
      fun a ha => (hz2_fr a ha).trans (hz1_fr a ha), hz2_core,
      fun i hi => (hz2_reg i hi).trans (hz1_reg i hi)⟩
    wram_simp
    set stF := gs.foldl (processGroupNat p w currU) st₁
    have hmul_tel :
        (pivotCount stF.fst - pivotCount st₁.fst) * pivExtraTime p w +
        (pivotCount st₁.fst - pivotCount st₀.fst) * pivExtraTime p w =
        (pivotCount stF.fst - pivotCount st₀.fst) * pivExtraTime p w := by
      rw [← Nat.add_mul, show (pivotCount stF.fst - pivotCount st₁.fst) +
          (pivotCount st₁.fst - pivotCount st₀.fst) =
          pivotCount stF.fst - pivotCount st₀.fst by
            dsimp only [stF, st₁] at hcnt_st1 hcnt_gs ⊢; omega]
    have h1 : (gs.length + 1) * (w * (rowBaseTime w + 4) + 5 * w * w + 17) =
        gs.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17) +
          (w * (rowBaseTime w + 4) + 5 * w * w + 17) := by ring
    have h2 : (g.length + (gs.map List.length).sum) * (14 * w + 14) =
        g.length * (14 * w + 14) + (gs.map List.length).sum * (14 * w + 14) := by ring
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.foldl_cons]
    dsimp only [stF, st₁] at hmul_tel ⊢
    omega

private theorem copySlice_matMem_eq {w dst src : ℕ} {mem₃ mem₄ mem₅ : ℕ → ℕ}
    {M : Matrix (Fin w) (Fin w) ℕ}
    (hcopy : ∀ k < w * w, mem₅ (dst + k) = mem₄ (src + k))
    (hfr : ∀ k < w * w, mem₄ (src + k) = mem₃ (src + k))
    (hM : MatMem mem₃ src w M) : MatMem mem₅ dst w M := fun i j => by
  have hlt := fin_mul_add_lt i.isLt j.isLt
  rw [Nat.add_assoc, hcopy _ hlt, hfr _ hlt, ← Nat.add_assoc]
  exact hM i j

private theorem layerBody_spec {ω p w workBase : ℕ} (hprime : p.Prime)
    (gs : List (List GroupedCellTerm))
    (hgs_wf : ∀ g ∈ gs, ∀ t ∈ g, t.row < w ∧ t.col < w ∧ t.coeff < p)
    (rest : List ℕ) (pos lrem : ℕ)
    (hpos_end : pos + 1 + (gs.flatMap encodeGroupTerms).length + rest.length ≤ workBase)
    (hlrem_fit : lrem ≤ workBase)
    (st₀ : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ) (hsh₀ : EchelonShape p w st₀.fst st₀.snd)
    (x : Data 28) (hcore : CoreRegs p w workBase x)
    (hcur : x.regs cursor = pos) (hlrem : x.regs layersRem = lrem + 1)
    (hcu_mem : MatMem x.mem (workBase + w) w st₀.snd)
    (hstream : Block.HoldsList pos (encodeGroupedLayerOf gs ++ rest) x.mem)
    (hfit : WordFit ω p w workBase) :
    let st₁ := processLayerNat p w st₀ gs
    ∃ y, ExecWithin ω layerBody x y
        (gs.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17) +
          (gs.map List.length).sum * (14 * w + 14) +
          w * pivExtraTime p w + 12 * (w * w) + 12 * w + 27) ∧
      y.regs cursor = pos + 1 + (gs.flatMap encodeGroupTerms).length ∧
      y.regs layersRem = lrem ∧
      VecMem y.mem workBase w st₁.fst ∧
      MatMem y.mem (workBase + w) w st₁.snd ∧
      FrameOutside workBase (workBase + 2 * w + 3 * (w * w)) x.mem y.mem ∧
      CoreRegs p w workBase y := by
  obtain ⟨hmem_gslen, hst_gs⟩ := Block.holdsList_cons_iff.mp hstream
  unfold layerBody
  wram_exec [hcore.hnh, hcore.hw]
  refine WP.of_spec (zeroSliceCode_spec (base := workBase + w + w * w) (len := w) _
    (by wram_simp [hcore.hzero]) (by wram_simp [hcore.hone]) (by wram_simp) (by wram_simp)
    (hfit.of_le (by omega))) ?_
  rintro z₁ ⟨hz1_zero, hz1_fr, hz1_reg⟩
  obtain ⟨hz1_core, hz1_keep⟩ := zeroSlice_post_core hcore hz1_reg
  wram_exec [hz1_core.hnu, hz1_core.hw2]
  refine WP.of_spec (zeroSliceCode_spec (base := workBase + 2 * w + w * w) (len := w * w) _
    (by wram_simp [hz1_core.hzero]) (by wram_simp [hz1_core.hone]) (by wram_simp) (by wram_simp)
    (hfit.of_le (by omega))) ?_
  rintro z₂ ⟨hz2_zero, hz2_fr, hz2_reg⟩
  obtain ⟨hz2_core, hz2_keep⟩ := zeroSlice_post_core hz1_core hz2_reg
  have hz2_cur : z₂.regs cursor = pos :=
    (hz2_keep cursor (Or.inl (by decide))).trans
      ((hz1_keep cursor (Or.inl (by decide))).trans hcur)
  have hz2_lrem : z₂.regs layersRem = lrem + 1 :=
    (hz2_keep layersRem (Or.inl (by decide))).trans
      ((hz1_keep layersRem (Or.inl (by decide))).trans hlrem)
  have hz2_gslen : z₂.mem pos = gs.length :=
    (hz2_fr pos (by omega)).trans ((hz1_fr pos (by omega)).trans hmem_gslen)
  have hf_pos1 : Fits ω (pos + 1) := hfit.of_le (by omega)
  wram_exec [hz2_core.hone, hz2_cur, hz2_gslen]
  have hsh_zero : EchelonShape p w (fun _ : Fin w => 0) 0 :=
    ⟨fun _ => Nat.zero_le 1, fun _ _ => hprime.pos, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ _ _ => rfl⟩
  have hz2_cu : MatMem z₂.mem (workBase + w) w st₀.snd :=
    matMem_frame (matMem_frame hcu_mem hz1_fr (Or.inl (by omega))) hz2_fr (Or.inl (by omega))
  have hz2_nh : VecMem z₂.mem (workBase + w + w * w) w (fun _ => 0) :=
    vecMem_frame (fun c => hz1_zero c.val c.isLt) hz2_fr (Or.inl (by omega))
  have hz2_nu : MatMem z₂.mem (workBase + 2 * w + w * w) w 0 := fun i j => by
    simpa only [Nat.add_assoc, Matrix.zero_apply] using hz2_zero _ (fin_mul_add_lt i.isLt j.isLt)
  have hz2_st : Block.HoldsList (pos + 1) (gs.flatMap encodeGroupTerms ++ rest) z₂.mem :=
    holdsList_frame
      (holdsList_frame hst_gs hz1_fr (Or.inl (by simp only [List.length_append]; omega)))
      hz2_fr (Or.inl (by simp only [List.length_append]; omega))
  refine WP.of_spec (groupLoop_spec hprime hsh₀.U_lt gs hgs_wf rest (pos + 1) (by omega)
    (fun _ => 0, 0) hsh_zero _
    (coreRegs_of_eq hz2_core fun i hi => by
      simp only [set_regs_of_val_lt cursor hi (by decide),
        set_regs_of_val_lt groupsRem hi (by decide)])
    (by wram_simp) (by wram_simp) hz2_cu hz2_nh hz2_nu hz2_st hfit) ?_
  rintro z₃ ⟨hz3_cur, hz3_nh, hz3_nu, hz3_fr, hz3_core, hz3_reg⟩
  wram_exec [hz3_core.hch, hz3_core.hnh, hz3_core.hw]
  refine WP.of_spec (copySliceCode_spec (dst := workBase) (src := workBase + w + w * w) (len := w)
    _ (by wram_simp [hz3_core.hzero]) (by wram_simp [hz3_core.hone]) (by wram_simp) (by wram_simp)
    (by wram_simp) (Or.inl (by omega)) (hfit.of_le (max_le (by omega) (by omega)))) ?_
  rintro z₄ ⟨hz4_copy, hz4_fr, hz4_reg⟩
  obtain ⟨hz4_core, hz4_keep⟩ := copySlice_post_core hz3_core hz4_reg
  wram_exec [hz4_core.hcu, hz4_core.hnu, hz4_core.hw2]
  refine WP.of_spec (copySliceCode_spec (dst := workBase + w) (src := workBase + 2 * w + w * w)
    (len := w * w) _ (by wram_simp [hz4_core.hzero]) (by wram_simp [hz4_core.hone])
    (by wram_simp) (by wram_simp) (by wram_simp) (Or.inl (by omega))
    (hfit.of_le (max_le (by omega) (by omega)))) ?_
  rintro z₅ ⟨hz5_copy, hz5_fr, hz5_reg⟩
  obtain ⟨hz5_core, hz5_keep⟩ := copySlice_post_core hz4_core hz5_reg
  have hz5_lrem : z₅.regs layersRem = lrem + 1 :=
    (hz5_keep layersRem (Or.inl (by decide))).trans
      ((hz4_keep layersRem (Or.inl (by decide))).trans
        ((hz3_reg layersRem (Or.inl ⟨by decide, by decide⟩)).trans (by wram_simp [hz2_lrem])))
  have hz5_cur : z₅.regs cursor = pos + 1 + (gs.flatMap encodeGroupTerms).length :=
    (hz5_keep cursor (Or.inl (by decide))).trans
      ((hz4_keep cursor (Or.inl (by decide))).trans hz3_cur)
  have hf_rl : Fits ω lrem := hfit.of_le (by omega)
  wram_exec [hz5_core.hone, hz5_lrem]
  refine ⟨?_, by wram_simp [hz5_cur], by wram_simp, ?_, ?_, fun a ha => ?_,
    coreRegs_of_eq hz5_core fun _ hi => set_regs_of_val_lt layersRem hi (by decide) _ _⟩
  · wram_simp
    let hasF := (gs.foldl (processGroupNat p w st₀.2) (fun _ => 0, 0)).1
    have hpiv_mul : (pivotCount hasF - pivotCount (fun _ : Fin w => 0)) * pivExtraTime p w ≤
        w * pivExtraTime p w :=
      Nat.mul_le_mul_right (pivExtraTime p w)
        ((Nat.sub_le (pivotCount hasF) _).trans (pivotCount_le hasF))
    dsimp only [processLayerNat, hasF] at hpiv_mul ⊢
    omega
  · intro c
    rw [Data.set_mem_apply, hz5_fr (workBase + c.val) (by omega)]
    wram_simp
    rw [hz4_copy c.val c.isLt]
    wram_simp
    exact hz3_nh c
  · refine copySlice_matMem_eq (mem₄ := z₄.mem) ?_ ?_ hz3_nu
    · intro k hk
      simpa only [Data.set_mem_apply] using hz5_copy k hk
    · intro k hk
      simpa only [Data.set_mem_apply] using hz4_fr (workBase + 2 * w + w * w + k) (by omega)
  · rw [Data.set_mem_apply, hz5_fr a (by omega), Data.set_mem_apply, Data.set_mem_apply,
      Data.set_mem_apply, hz4_fr a (by omega), Data.set_mem_apply, Data.set_mem_apply,
      Data.set_mem_apply, hz3_fr a (by omega), Data.set_mem_apply, Data.set_mem_apply,
      hz2_fr a (by omega), Data.set_mem_apply, Data.set_mem_apply, hz1_fr a (by omega),
      Data.set_mem_apply, Data.set_mem_apply]

private theorem layerLoop_spec {ω p w workBase : ℕ} (hprime : p.Prime)
    (layers : List (List (List GroupedCellTerm)))
    (hlayers_wf : ∀ gs ∈ layers, ∀ g ∈ gs, ∀ t ∈ g, t.row < w ∧ t.col < w ∧ t.coeff < p)
    (rest : List ℕ) (pos : ℕ)
    (hpos_end : pos + (layers.flatMap encodeGroupedLayerOf).length + rest.length ≤ workBase)
    (st₀ : (Fin w → ℕ) × Matrix (Fin w) (Fin w) ℕ) (hsh₀ : EchelonShape p w st₀.fst st₀.snd)
    (x : Data 28) (hcore : CoreRegs p w workBase x)
    (hcur : x.regs cursor = pos) (hlrem : x.regs layersRem = layers.length)
    (hch_mem : VecMem x.mem workBase w st₀.fst)
    (hcu_mem : MatMem x.mem (workBase + w) w st₀.snd)
    (hstream : Block.HoldsList pos (layers.flatMap encodeGroupedLayerOf ++ rest) x.mem)
    (hfit : WordFit ω p w workBase) :
    let stF := layers.foldl (processLayerNat p w) st₀
    ∃ y, ExecWithin ω (.loop (.lt zero layersRem) layerBody) x y
        ((layers.map fun gs =>
            gs.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17) +
            (gs.map List.length).sum * (14 * w + 14) +
            w * pivExtraTime p w + 12 * (w * w) + 12 * w + 29).sum + 2) ∧
      VecMem y.mem workBase w stF.fst ∧
      MatMem y.mem (workBase + w) w stF.snd ∧
      FrameOutside workBase (workBase + 2 * w + 3 * (w * w)) x.mem y.mem ∧
      CoreRegs p w workBase y := by
  induction layers generalizing pos st₀ x with
  | nil =>
    have hstop : ¬ (Cond.lt zero layersRem).Holds x := by
      simp [Cond.holds_lt, hcore.hzero, hlrem]
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by simp), hch_mem, hcu_mem,
      fun _ _ => rfl, hcore⟩
  | cons gs restL ih =>
    have hgs_wf := hlayers_wf gs List.mem_cons_self
    have hrestL_wf : ∀ gs' ∈ restL, ∀ g ∈ gs', ∀ t ∈ g, t.row < w ∧ t.col < w ∧ t.coeff < p :=
      fun gs' hgs' => hlayers_wf gs' (List.mem_cons_of_mem gs hgs')
    have hflat_len : ((gs :: restL).flatMap encodeGroupedLayerOf).length =
        1 + (gs.flatMap encodeGroupTerms).length +
          (restL.flatMap encodeGroupedLayerOf).length := by
      simp only [List.flatMap_cons, List.length_append, encodeGroupedLayerOf, List.length_cons]
      omega
    have hlen_rl : restL.length ≤ (restL.flatMap encodeGroupedLayerOf).length :=
      length_le_length_flatMap_cons encodeGroupedLayerOf
        (fun _ => by simp [encodeGroupedLayerOf]) restL
    have hstream' : Block.HoldsList pos
        (encodeGroupedLayerOf gs ++ (restL.flatMap encodeGroupedLayerOf ++ rest)) x.mem := by
      simpa only [List.flatMap_cons, List.append_assoc] using hstream
    refine (WP.loop_iter (by simp [Cond.holds_lt, hcore.hzero, hlrem]) ?_).exists_execWithin
    refine WP.of_spec (layerBody_spec hprime gs hgs_wf (restL.flatMap encodeGroupedLayerOf ++ rest)
      pos restL.length (by simp only [List.length_append]; omega) (by omega) st₀ hsh₀ x hcore
      hcur hlrem hcu_mem hstream' hfit) ?_
    rintro z₁ ⟨hz1_cur, hz1_lrem, hz1_ch, hz1_cu, hz1_fr, hz1_core⟩
    set st₁ := processLayerNat p w st₀ gs
    have hsh_zero : EchelonShape p w (fun _ : Fin w => 0) 0 :=
      ⟨fun _ => Nat.zero_le 1, fun _ _ => hprime.pos, fun _ h => by simp at h,
        fun _ h => by simp at h, fun _ _ _ => rfl⟩
    have hsh_st1 : EchelonShape p w st₁.fst st₁.snd :=
      (echelonShape_foldl_processGroupNat hprime
        (fun g hg t ht => ⟨(hgs_wf g hg t ht).1, (hgs_wf g hg t ht).2.1⟩) hsh_zero).1
    have hz1_st : Block.HoldsList (pos + 1 + (gs.flatMap encodeGroupTerms).length)
        (restL.flatMap encodeGroupedLayerOf ++ rest) z₁.mem := by
      have h1 := (Block.holdsList_append_iff.mp hstream').2
      rw [show (encodeGroupedLayerOf gs).length = 1 + (gs.flatMap encodeGroupTerms).length by
        simp [encodeGroupedLayerOf]; omega] at h1
      exact holdsList_frame (by simpa only [Nat.add_assoc] using h1) hz1_fr
        (Or.inl (by simp only [List.length_append]; omega))
    refine WP.of_spec (ih hrestL_wf (pos + 1 + (gs.flatMap encodeGroupTerms).length) (by omega)
      st₁ hsh_st1 z₁ hz1_core hz1_cur hz1_lrem hz1_ch hz1_cu hz1_st) ?_
    rintro z₂ ⟨hz2_ch, hz2_cu, hz2_fr, hz2_core⟩
    refine ⟨by
      wram_simp
      simp only [List.map_cons, List.sum_cons]
      omega, hz2_ch, hz2_cu, fun a ha => (hz2_fr a ha).trans (hz1_fr a ha), hz2_core⟩

private theorem finalCheckCode_spec {ω p w workBase snk : ℕ} (x : Data 28)
    (hcore : CoreRegs p w workBase x) (hsnk : snk < w) (hmem4 : x.mem 4 = snk)
    {finalU : Matrix (Fin w) (Fin w) ℕ}
    (hcu_mem : MatMem x.mem (workBase + w) w finalU)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω finalCheckCode x y (9 * w + 8) ∧
      y.regs outReg =
        if (List.finRange w).all fun u => decide (finalU u ⟨snk, hsnk⟩ = 0) then 1 else 0 := by
  have hf4 : Fits ω 4 := hfit.of_le (by omega)
  unfold finalCheckCode
  wram_exec [hcore.hone, hcore.hzero, hcore.hcu, hmem4]
  let P (k : ℕ) (s : Data 28) : Prop :=
    s.regs zero = 0 ∧ s.regs one = 1 ∧ s.regs wReg = w ∧ s.regs tmpA = snk ∧
    s.regs tmpD = workBase + w + k * w ∧ s.mem = x.mem ∧
    s.regs outReg =
      if ((List.finRange w).take k).all fun u => decide (finalU u ⟨snk, hsnk⟩ = 0) then 1 else 0
  refine WP.of_spec (ExecWithin.loop_count (N := w) (T := 7) P (fun _ hy => hy.2.2.1)
    ?_ ?_ ?_) ?_
  · rintro s ⟨shz, sho, shw, sha, shd, smem, hout⟩ hlt
    let u₀ : Fin w := ⟨s.regs uReg, hlt⟩
    have huw_le : (s.regs uReg + 1) * w ≤ w * w := Nat.mul_le_mul_right w hlt
    have hval : s.mem (workBase + w + s.regs uReg * w + snk) = finalU u₀ ⟨snk, hsnk⟩ :=
      smem ▸ hcu_mem u₀ ⟨snk, hsnk⟩
    have hf1 : Fits ω (workBase + w + s.regs uReg * w + snk) := hfit.of_le (by nlinarith)
    have hf2 : Fits ω (workBase + w + s.regs uReg * w + w) := hfit.of_le (by nlinarith)
    have hf3 : Fits ω (s.regs uReg + 1) := hfit.of_le (by omega)
    have htake : (List.finRange w).take (s.regs uReg + 1) =
        (List.finRange w).take (s.regs uReg) ++ [u₀] := by
      rw [List.take_succ_eq_append_getElem (by simp [hlt])]; simp [u₀]
    unfold checkSnkBody
    wram_exec [shz, sho, shw, sha, shd, hval]
    · have hne : finalU u₀ ⟨snk, hsnk⟩ ≠ 0 := by omega
      refine ⟨⟨shz, sho, shw, sha, by wram_simp; ring, smem, ?_⟩, by wram_simp⟩
      rw [htake, List.all_append, List.all_cons, List.all_nil]
      wram_simp
      simp [hne]
    · have h0 : finalU u₀ ⟨snk, hsnk⟩ = 0 := by omega
      refine ⟨⟨shz, sho, shw, sha, by wram_simp; ring, smem, ?_⟩, by wram_simp⟩
      rw [htake, List.all_append, List.all_cons, List.all_nil]
      wram_simp
      simp [h0, hout]
  · wram_simp; omega
  · refine ⟨by wram_simp [hcore.hzero], by wram_simp [hcore.hone], by wram_simp [hcore.hw],
      by wram_simp, by wram_simp; ring, rfl, ?_⟩
    have hu0 : (((((x.set addr1 4).set tmpA snk).set outReg 1).set uReg 0).set tmpD
        (workBase + w)).regs uReg = 0 := by wram_simp
    rw [hu0]
    simp only [List.take_zero, List.all_nil, ↓reduceIte]
    wram_simp
  · rintro y ⟨⟨_, _, _, _, _, _, hout⟩, _⟩
    have htake_w : (List.finRange w).take w = List.finRange w := by simp
    exact ⟨by wram_simp; omega, by simpa only [htake_w] using hout⟩

private theorem list_map_const_one_sum {α : Type*} (xs : List α) :
    (xs.map fun _ => (1 : ℕ)).sum = xs.length := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private theorem sum_group_lengths_eq (p : ℕ) (states : List ℕ) (L : List SparseNatCellTerm) :
    ((groupedLayerTerms p states L).map List.length).sum = L.length := by
  have hpart := list_sum_partition_by_key (fun t : SparseNatCellTerm => t.exp) (fun _ => (1 : ℕ))
    (layerActiveExps L) (List.nodup_eraseDupsBy_eq _) L
    (fun t ht => (List.mem_eraseDupsBy_eq).mpr (List.mem_map_of_mem ht))
  rw [← list_map_const_one_sum L, hpart]
  simp only [groupedLayerTerms, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, List.length_map]
  exact (list_map_const_one_sum _).symm

private theorem foldl_max_ge_of_mem : ∀ (xs : List ℕ) (acc x : ℕ),
    x ∈ xs → x ≤ xs.foldl max acc
  | [], _, _, h => by simp at h
  | a :: xs, acc, x, h => by
    have hacc : ∀ (ys : List ℕ) (u v : ℕ), u ≤ v → ys.foldl max u ≤ ys.foldl max v := by
      intro ys; induction ys with
      | nil => intro _ _ huv; exact huv
      | cons b bs ihb => intro u v huv; exact ihb _ _ (max_le_max_right b huv)
    have hge : ∀ (ys : List ℕ) (u : ℕ), u ≤ ys.foldl max u := by
      intro ys; induction ys with
      | nil => intro _; exact le_rfl
      | cons b bs ihb => intro u; exact (le_max_left u b).trans (ihb (max u b))
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact (le_max_right acc x).trans (hge xs (max acc x))
    · exact foldl_max_ge_of_mem xs (max acc a) x hmem

private theorem setupCode_spec {ω p w src snk numL : ℕ} (input : List ℕ)
    (hsrc_lt : src < w) (hlen5 : 5 ≤ input.length)
    (hm0 : (Data.init input : Data 28).mem 0 = input.length)
    (hm1 : (Data.init input : Data 28).mem 1 = p)
    (hm2 : (Data.init input : Data 28).mem 2 = w)
    (hm3 : (Data.init input : Data 28).mem 3 = src)
    (hm4 : (Data.init input : Data 28).mem 4 = snk)
    (hm5 : (Data.init input : Data 28).mem 5 = numL)
    (hfit : WordFit ω p w (input.length + 1)) :
    ∃ y, ExecWithin ω setupCode (.init input) y 23 ∧
      CoreRegs p w (input.length + 1) y ∧
      y.regs cursor = 6 ∧ y.regs layersRem = numL ∧
      VecMem y.mem (input.length + 1) w (initStateNat w src).fst ∧
      MatMem y.mem (input.length + 1 + w) w (initStateNat w src).snd ∧
      y.mem 4 = snk ∧
      ∀ a, a < input.length + 1 → y.mem a = (Data.init input : Data 28).mem a := by
  let workBase := input.length + 1
  have hsrcw_le : (src + 1) * w ≤ w * w := Nat.mul_le_mul_right w hsrc_lt
  have hf0 : Fits ω 0 := hfit.of_le (by omega)
  have hf1 : Fits ω 1 := hfit.of_le (by omega)
  have hf2 : Fits ω 2 := hfit.of_le (by omega)
  have hf3 : Fits ω 3 := hfit.of_le (by omega)
  have hf5 : Fits ω 5 := hfit.of_le (by omega)
  have hf6 : Fits ω 6 := hfit.of_le (by omega)
  have hfw2 : Fits ω (w * w) := hfit.of_le (by omega)
  have hfwb : Fits ω workBase := hfit.of_le (by omega)
  have hfcu : Fits ω (workBase + w) := hfit.of_le (by omega)
  have hfnh : Fits ω (workBase + w + w * w) := hfit.of_le (by omega)
  have hfnu : Fits ω (workBase + w + w * w + w) := hfit.of_le (by omega)
  have hfwm : Fits ω (workBase + w + w * w + w + w * w) := hfit.of_le (by omega)
  have hsrc_mul : src * w + src ≤ w * w := by
    calc src * w + src ≤ src * w + w := Nat.add_le_add_left hsrc_lt.le _
      _ = (src + 1) * w := by ring
      _ ≤ w * w := hsrcw_le
  have hfsrc1 : Fits ω (workBase + src) := hfit.of_le (by omega)
  have hfsrc2 : Fits ω (src * w) := hfit.of_le (by omega)
  have hfsrc3 : Fits ω (workBase + w + src * w) := hfit.of_le (by omega)
  have hfsrc4 : Fits ω (workBase + w + src * w + src) := hfit.of_le (by omega)
  unfold setupCode
  wram_exec [hm0, hm1, hm2, hm3, hm5]
  refine ⟨⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp; omega, by wram_simp; omega⟩,
    by wram_simp, by wram_simp, ?_, ?_, ?_, ?_⟩
  · intro c
    simp only [initStateNat]
    wram_simp [show workBase + c.val ≠ workBase + w + src * w + src by omega]
    by_cases hc : c.val = src
    · rw [hc]; wram_simp
    · wram_simp [show workBase + c.val ≠ workBase + src by omega]
      simp only [hc, ↓reduceIte, Data.init, show input.length + 1 + c.val ≠ 0 by omega, ↓reduceIte,
        List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega : input.length ≤ input.length + 1 + c.val - 1),
        Option.getD_none]
  · intro i j
    simp only [initStateNat, Matrix.of_apply]
    by_cases hij : i.val = src ∧ j.val = src
    · rw [hij.1, hij.2]; wram_simp
    · have hne_u : workBase + w + i.val * w + j.val ≠ workBase + w + src * w + src := fun heq =>
        hij (fin_mul_add_inj j.isLt hsrc_lt (by omega : i.val * w + j.val = src * w + src))
      wram_simp [hne_u, show workBase + w + i.val * w + j.val ≠ workBase + src by omega]
      simp only [hij, ↓reduceIte, Data.init,
        show input.length + 1 + w + i.val * w + j.val ≠ 0 by omega, ↓reduceIte,
        List.getD_eq_getElem?_getD,
        List.getElem?_eq_none
          (by omega : input.length ≤ input.length + 1 + w + i.val * w + j.val - 1),
        Option.getD_none]
  · wram_simp [show (4 : ℕ) ≠ workBase + w + src * w + src by omega,
      show (4 : ℕ) ≠ workBase + src by omega, hm4]
  · intro a ha
    wram_simp [show a ≠ workBase + w + src * w + src by omega,
      show a ≠ workBase + src by omega]

private theorem modSparseROABPTime_layerSum_le (inst : ModSparseROABP) (hw : 1 ≤ inst.effWidth) :
    let w := inst.effWidth
    let groupsList := inst.layers.map (groupedLayerTerms inst.modulus inst.activeStates)
    (groupsList.map fun gs =>
      gs.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17) +
      (gs.map List.length).sum * (14 * w + 14) +
      w * pivExtraTime inst.modulus w + 12 * (w * w) + 12 * w + 29).sum + 9 * w + 33 ≤
      modSparseROABPTime inst - 1 := by
  set w := inst.effWidth
  set s := inst.maxActiveExps
  set lp := Nat.log 2 inst.modulus + 1
  have hterm_each : ∀ L ∈ inst.layers,
      let gs := groupedLayerTerms inst.modulus inst.activeStates L
      gs.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17) +
      (gs.map List.length).sum * (14 * w + 14) +
      w * pivExtraTime inst.modulus w + 12 * (w * w) + 12 * w + 29 ≤
      (64 * w * w * w * s + 32 * w * w * s + 64 * w * w + 32 * w * lp + 64 * w + 64) +
        32 * L.length * w := by
    intro L hL gs
    have hgs_len : gs.length ≤ s := by
      have h1 : gs.length = (layerActiveExps L).length := by simp [gs, groupedLayerTerms]
      rw [h1]
      exact foldl_max_ge_of_mem (inst.layers.map fun L => (layerActiveExps L).length) 0 _
        (List.mem_map_of_mem hL)
    have hgs_terms : (gs.map List.length).sum = L.length := sum_group_lengths_eq _ _ _
    rw [hgs_terms]
    have h1 : w * (rowBaseTime w + 4) + 5 * w * w + 17 ≤ 64 * w * w * w + 32 * w * w := by
      unfold rowBaseTime
      have hw2 : w ≤ w * w := Nat.le_mul_self w
      have hw3 : w * w ≤ w * w * w := by nlinarith
      nlinarith
    have h2 : gs.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17) ≤
        64 * w * w * w * s + 32 * w * w * s := by
      calc gs.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17)
          ≤ s * (64 * w * w * w + 32 * w * w) := Nat.mul_le_mul hgs_len h1
        _ = 64 * w * w * w * s + 32 * w * w * s := by ring
    have h3 : L.length * (14 * w + 14) ≤ 32 * L.length * w := by
      have : 14 * w + 14 ≤ 32 * w := by omega
      calc L.length * (14 * w + 14) ≤ L.length * (32 * w) := Nat.mul_le_mul_left _ this
        _ = 32 * L.length * w := by ring
    have h4 : w * pivExtraTime inst.modulus w + 12 * (w * w) + 12 * w + 29 ≤
        64 * w * w + 32 * w * lp + 64 * w + 64 := by
      unfold pivExtraTime
      dsimp only [lp]
      nlinarith
    omega
  have hlist_sum : ∀ (Ls : List (List SparseNatCellTerm)),
      (∀ L ∈ Ls,
        let gs := groupedLayerTerms inst.modulus inst.activeStates L
        gs.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17) +
        (gs.map List.length).sum * (14 * w + 14) +
        w * pivExtraTime inst.modulus w + 12 * (w * w) + 12 * w + 29 ≤
        (64 * w * w * w * s + 32 * w * w * s + 64 * w * w + 32 * w * lp + 64 * w + 64) +
          32 * L.length * w) →
      ((Ls.map (groupedLayerTerms inst.modulus inst.activeStates)).map fun gs =>
        gs.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17) +
        (gs.map List.length).sum * (14 * w + 14) +
        w * pivExtraTime inst.modulus w + 12 * (w * w) + 12 * w + 29).sum ≤
      Ls.length *
        (64 * w * w * w * s + 32 * w * w * s + 64 * w * w + 32 * w * lp + 64 * w + 64) +
        32 * (Ls.map List.length).sum * w := by
    intro Ls
    induction Ls with
    | nil => intro _; simp
    | cons L Ls ihL =>
      intro hall
      have hL := hall L List.mem_cons_self
      have hLs := ihL fun L' hL' => hall L' (List.mem_cons_of_mem L hL')
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hLs ⊢
      have hmul1 : (Ls.length + 1) *
          (64 * w * w * w * s + 32 * w * w * s + 64 * w * w + 32 * w * lp + 64 * w + 64) =
          Ls.length *
            (64 * w * w * w * s + 32 * w * w * s + 64 * w * w + 32 * w * lp + 64 * w + 64) +
          (64 * w * w * w * s + 32 * w * w * s + 64 * w * w + 32 * w * lp + 64 * w + 64) := by
        ring
      have hmul2 : 32 * (L.length + (Ls.map List.length).sum) * w =
          32 * L.length * w + 32 * (Ls.map List.length).sum * w := by ring
      omega
  have hsum := hlist_sum inst.layers hterm_each
  unfold modSparseROABPTime
  dsimp only [w, s, lp, ModSparseROABP.totalTerms] at hsum ⊢
  omega

private theorem encodeModSparseROABP_init_stream (inst : ModSparseROABP) :
    let states := inst.activeStates
    let input := encodeModSparseROABP inst
    let groupsList := inst.layers.map (groupedLayerTerms inst.modulus states)
    5 ≤ input.length ∧
      (groupsList.flatMap encodeGroupedLayerOf).length + 5 = input.length ∧
      (Data.init input : Data 28).mem 0 = input.length ∧
      (Data.init input : Data 28).mem 1 = inst.modulus ∧
      (Data.init input : Data 28).mem 2 = states.length ∧
      (Data.init input : Data 28).mem 3 = states.idxOf inst.src ∧
      (Data.init input : Data 28).mem 4 = states.idxOf inst.snk ∧
      (Data.init input : Data 28).mem 5 = inst.layers.length ∧
      ∀ {mem : ℕ → ℕ},
        (∀ a < input.length + 1, mem a = (Data.init input : Data 28).mem a) →
        Block.HoldsList 6 (groupsList.flatMap encodeGroupedLayerOf ++ []) mem := by
  intro states input groupsList
  have hlayers_enc :
      input = [inst.modulus, states.length, states.idxOf inst.src, states.idxOf inst.snk,
          inst.layers.length] ++ groupsList.flatMap encodeGroupedLayerOf := by
    simp only [input, encodeModSparseROABP, groupsList, List.flatMap_map]
    congr 1
    exact List.flatMap_congr fun L _ => encodeGroupedLayer_eq inst.modulus states L
  have hstream_len : (groupsList.flatMap encodeGroupedLayerOf).length + 5 = input.length := by
    have h1 := congrArg List.length hlayers_enc
    rw [List.length_append] at h1
    simp only [List.length_cons, List.length_nil] at h1
    omega
  have hinit_mem : ∀ (k : ℕ) (hk : k < input.length),
      (Data.init input : Data 28).mem (1 + k) = input[k]'hk := fun k hk => by
    simp [Data.init, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  refine ⟨by omega, hstream_len, by simp [Data.init],
    by simp [Data.init, hlayers_enc],
    by simp [Data.init, hlayers_enc],
    by simp [Data.init, hlayers_enc],
    by simp [Data.init, hlayers_enc],
    by simp [Data.init, hlayers_enc],
    fun hmem i => ?_⟩
  have hi : i.val < (groupsList.flatMap encodeGroupedLayerOf).length := by simpa using i.isLt
  dsimp only [Block.read]
  change _ = (groupsList.flatMap encodeGroupedLayerOf ++ [])[i.val]
  rw [hmem (6 + i.val) (by omega)]
  have hget := hinit_mem (5 + i.val) (by omega)
  rw [show 1 + (5 + i.val) = 6 + i.val by omega] at hget
  rw [hget]
  simp only [hlayers_enc, List.append_nil]
  rw [List.getElem_append_right (by simp)]
  simp

/-- Certified execution of `sparseRazShpilkaCode` from `Data.init (encodeModSparseROABP inst)`. -/
private theorem exec_sparseRazShpilkaCode (inst : ModSparseROABP) (ω : ℕ)
    (hprime : inst.modulus.Prime) (hfit : FitsModROABPWidth inst ω) :
    ∃ y, ExecWithin ω sparseRazShpilkaCode (.init (encodeModSparseROABP inst)) y
        (modSparseROABPTime inst - 1) ∧
      y.regs outReg = if sparseRazShpilkaDecide inst then 1 else 0 := by
  let states := inst.activeStates
  let w := states.length
  let src' := states.idxOf inst.src
  let snk' := states.idxOf inst.snk
  let input := encodeModSparseROABP inst
  let workBase := input.length + 1
  have hsrc_lt : src' < w :=
    List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst inst.src).mpr (Or.inl rfl))
  have hsnk_lt : snk' < w :=
    List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst inst.snk).mpr (Or.inr (Or.inl rfl)))
  have hw_pos : 1 ≤ w := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hsrc_lt)
  have hwf_fit : WordFit ω inst.modulus w workBase := by
    have heq :
        inst.modulus * inst.modulus + 4 * inst.modulus + workBase + 2 * w + 3 * (w * w) + 31 =
        inst.modulus * inst.modulus + 4 * inst.modulus + 3 * inst.effWidth * inst.effWidth +
          2 * inst.effWidth + (encodeModSparseROABP inst).length + 32 := by
      dsimp only [workBase, w, input, ModSparseROABP.effWidth]
      ring
    dsimp only [WordFit]
    rw [heq]
    exact hfit
  obtain ⟨hlen_ge5, hstream_len, hm0, hm1, hm2, hm3, hm4, hm5, hstream_of⟩ :=
    encodeModSparseROABP_init_stream inst
  let groupsList := inst.layers.map (groupedLayerTerms inst.modulus states)
  have hgroupsList_wf : ∀ gs ∈ groupsList, ∀ g ∈ gs, ∀ t ∈ g,
      t.row < w ∧ t.col < w ∧ t.coeff < inst.modulus := by
    intro gs hgs g hg t ht
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hgs
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hg
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    have htL : t₀ ∈ L := (List.mem_filter.mp ht₀).left
    exact ⟨List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst t₀.row).mpr
        (Or.inr (Or.inr ⟨L, hL, t₀, htL, Or.inl rfl⟩))),
      List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst t₀.col).mpr
        (Or.inr (Or.inr ⟨L, hL, t₀, htL, Or.inr rfl⟩))),
      Nat.mod_lt _ hprime.pos⟩
  change ∃ y, ExecWithin ω sparseRazShpilkaCode (.init input) y (modSparseROABPTime inst - 1) ∧
    y.regs outReg = if sparseRazShpilkaDecide inst then 1 else 0
  unfold sparseRazShpilkaCode
  refine (WP.seq (WP.of_spec (setupCode_spec input hsrc_lt hlen_ge5 hm0 hm1 hm2 hm3 hm4 hm5
    hwf_fit) ?_)).exists_execWithin
  rintro z₀ ⟨hz0_core, hz0_cur, hz0_lrem, hz0_ch, hz0_cu, hz0_m4, hz0_in⟩
  refine WP.seq (WP.of_spec (layerLoop_spec hprime groupsList hgroupsList_wf [] 6
    (by
      dsimp only [workBase, input, groupsList, states] at hstream_len ⊢
      simp only [List.length_nil, add_zero]
      omega)
    (initStateNat w src') (echelonShape_initStateNat hprime.one_lt) z₀ hz0_core hz0_cur
    (by simpa [groupsList] using hz0_lrem) hz0_ch hz0_cu (hstream_of hz0_in) hwf_fit) ?_)
  rintro z₁ ⟨_, hz1_cu, hz1_fr, hz1_core⟩
  have hz1_m4 : z₁.mem 4 = snk' :=
    (hz1_fr 4 (by dsimp only [workBase, input] at hlen_ge5 ⊢; omega)).trans hz0_m4
  refine WP.of_spec (finalCheckCode_spec z₁ hz1_core hsnk_lt hz1_m4 hz1_cu hwf_fit) ?_
  rintro z₂ hz2_out
  refine ⟨?_, ?_⟩
  · have hbd := modSparseROABPTime_layerSum_le inst hw_pos
    dsimp only [ModSparseROABP.effWidth] at hbd
    dsimp only [w, groupsList, states] at hbd ⊢
    omega
  · rw [hz2_out]
    dsimp only [sparseRazShpilkaDecide]
    change (if ((List.finRange w).all fun u =>
        decide ((groupsList.foldl (processLayerNat inst.modulus w) (initStateNat w src')).snd
          u ⟨snk', hsnk_lt⟩ = 0)) then 1 else 0) =
      if ((List.finRange w).all fun u =>
        if hsnk : snk' < w then
          decide ((groupsList.foldl (processLayerNat inst.modulus w) (initStateNat w src')).snd
            u ⟨snk', hsnk⟩ = 0)
        else true) then 1 else 0
    simp only [hsnk_lt, ↓reduceDIte]

/-- Certified WordRAM decision contract for `sparseRazShpilkaProgram`: for every prime modulus,
well-formed modular sparse ROABP, and fitting single-word width `ω`, `sparseRazShpilkaProgram`
halts within `modSparseROABPTime inst` instructions with output `1 ↔ inst.toMvPolynomial = 0`. -/
theorem answers_sparseRazShpilkaProgram (inst : ModSparseROABP) (ω : ℕ)
    (hprime : inst.modulus.Prime) (hwf : inst.WellFormed)
    (hfit : FitsModROABPWidth inst ω) :
    sparseRazShpilkaProgram.Answers ω (encodeModSparseROABP inst)
      (inst.toMvPolynomial = 0) (modSparseROABPTime inst) := by
  obtain ⟨y, hy, hout⟩ := exec_sparseRazShpilkaCode inst ω hprime hfit
  obtain ⟨n, hn, hexec⟩ := hy
  refine ⟨y.regs outReg, n + 1, hexec.executes outReg, ?_, ?_, ?_⟩
  · have hpos : 1 ≤ modSparseROABPTime inst := by
      unfold modSparseROABPTime; dsimp only; omega
    omega
  · rw [hout]; split_ifs <;> omega
  · rw [hout, ← sparseRazShpilkaDecide_eq_true_iff inst hprime hwf]
    cases sparseRazShpilkaDecide inst <;> simp

/-! ## Polynomial-time Turing lowering and `SparseRatROABPPIT ∈ P` -/

section PolyTimeLowering

open _root_.Turing.MultiTapeTM.ComputableInPolyTime

private theorem unary_sum_polyTime :
    ComputableInPolyTime (fun l : List ℕ => l.sum) (encList encUnary) encUnary := by
  have heq (l : List ℕ) : l.sum = l.foldl (· + ·) 0 := by
    have hgen (acc : ℕ) (xs : List ℕ) : xs.foldl (· + ·) acc = acc + xs.sum := by
      induction xs generalizing acc with
      | nil => simp
      | cons a xs ih => simp [ih, Nat.add_assoc]
    simpa using (hgen 0 l).symm
  have hsum_le (l : List ℕ) : l.sum ≤ (encList encUnary l).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.sum_cons, encList_cons, List.length_append, length_delimit,
        encUnary_apply, List.length_replicate]
      omega
  have hfold := foldl' (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
    (list := id) (init := fun _ => 0) (step := fun a b => a + b)
    id' (const 0) unary_add (B := fun l => (encList encUnary l).length) .self
    (fun l i _ => by
      simp only [encUnary_apply, List.length_replicate, id_eq]
      rw [← heq]
      exact (hsum_le (l.take i)).trans (length_encList_take_le encUnary l i))
  simpa only [← heq, id_eq] using hfold

private theorem boolReduceNatTerm_polyTime :
    ComputableInPolyTime boolReduceNatTerm encSparseNatCellTerm encSparseNatCellTerm := by
  have hexp : ComputableInPolyTime (fun t : SparseNatCellTerm => if t.exp = 0 then 0 else 1)
      encSparseNatCellTerm encNat :=
    (((encSparseNatCellTerm_exp_polyTime id').decide_eq' (const 0)).ite'
      (encMid := encNat) (const 0) (const 1)).of_enc_eq fun t => by simp
  exact encSparseNatCellTerm_mk_polyTime
    (encSparseNatCellTerm_row_polyTime id')
    (encSparseNatCellTerm_col_polyTime id')
    hexp
    (encSparseNatCellTerm_coeff_polyTime id')

/-- `ModSparseROABP.boolReduce` is computable in polynomial time. -/
theorem ModSparseROABP.boolReduce_polyTime :
    ComputableInPolyTime ModSparseROABP.boolReduce encModSparseROABP encModSparseROABP := by
  unfold ModSparseROABP.boolReduce
  have hlayer : ComputableInPolyTime (List.map boolReduceNatTerm)
      encSparseNatLayer encSparseNatLayer :=
    mapWithInput id' (boolReduceNatTerm_polyTime.comp (snd encSparseNatLayer encSparseNatCellTerm))
  have hlayers : ComputableInPolyTime (fun inst : ModSparseROABP =>
      inst.layers.map (List.map boolReduceNatTerm))
      encModSparseROABP encSparseNatLayerList :=
    mapWithInput (encModSparseROABP_layers_polyTime id')
      (hlayer.comp (snd encModSparseROABP encSparseNatLayer))
  exact encModSparseROABP_mk_polyTime
    (encModSparseROABP_modulus_polyTime id')
    (encModSparseROABP_numVars_polyTime id')
    (encModSparseROABP_width_polyTime id')
    (encModSparseROABP_src_polyTime id')
    (encModSparseROABP_snk_polyTime id')
    (encModSparseROABP_order_polyTime id')
    hlayers

private theorem activeStates_polyTime :
    ComputableInPolyTime ModSparseROABP.activeStates encModSparseROABP (encList encNat) := by
  unfold ModSparseROABP.activeStates
  have hflat : ComputableInPolyTime (fun inst : ModSparseROABP => inst.layers.flatten)
      encModSparseROABP (encList encSparseNatCellTerm) :=
    (flatten encSparseNatCellTerm).comp (encModSparseROABP_layers_polyTime id')
  have hpairList : ComputableInPolyTime
      (fun q : ModSparseROABP × SparseNatCellTerm => [q.snd.row, q.snd.col])
      (encProd encModSparseROABP encSparseNatCellTerm) (encList encNat) :=
    (encSparseNatCellTerm_row_polyTime (snd _ _)).cons'
      ((encSparseNatCellTerm_col_polyTime (snd _ _)).cons' (const []))
  have hraw : ComputableInPolyTime (fun inst : ModSparseROABP =>
      inst.src :: inst.snk :: (inst.layers.flatten.flatMap fun t => [t.row, t.col]))
      encModSparseROABP (encList encNat) :=
    (encModSparseROABP_src_polyTime id').cons'
      ((encModSparseROABP_snk_polyTime id').cons' (flatMapWithInput hflat hpairList))
  exact eraseDupsByWithInput hraw (decide_eq' (fst _ _).snd' (snd _ _))

private theorem layerActiveExps_polyTime :
    ComputableInPolyTime layerActiveExps encSparseNatLayer (encList encNat) := by
  unfold layerActiveExps
  have hexps : ComputableInPolyTime (fun terms : List SparseNatCellTerm =>
      terms.map fun t => t.exp) encSparseNatLayer (encList encNat) :=
    mapWithInput id' (encSparseNatCellTerm_exp_polyTime (snd _ _))
  exact eraseDupsByWithInput hexps (decide_eq' (fst _ _).snd' (snd _ _))

private theorem encodeGroupedLayer_polyTime :
    ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × List SparseNatCellTerm =>
        encodeGroupedLayer q.fst.fst q.fst.snd q.snd)
      (encProd (encProd encNat (encList encNat)) encSparseNatLayer) (encList encNat) := by
  unfold encodeGroupedLayer
  let encQ := encProd (encProd encNat (encList encNat)) encSparseNatLayer
  have hterms : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × List SparseNatCellTerm => q.snd) encQ encSparseNatLayer :=
    snd _ _
  have hexps : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × List SparseNatCellTerm => layerActiveExps q.snd)
      encQ (encList encNat) :=
    layerActiveExps_polyTime.comp hterms
  have hexpsLen : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × List SparseNatCellTerm => (layerActiveExps q.snd).length)
      encQ encNat :=
    unary_to_binary.comp ((length_list encNat).comp hexps)
  have hgrp : ComputableInPolyTime
      (fun r : ((ℕ × List ℕ) × List SparseNatCellTerm) × ℕ =>
        r.fst.snd.filter fun t => decide (t.exp = r.snd))
      (encProd encQ encNat) encSparseNatLayer :=
    filterWithInput (hterms.comp (fst encQ encNat))
      (decide_eq' (encSparseNatCellTerm_exp_polyTime (snd _ _))
        ((snd encQ encNat).comp (fst _ _)))
  have hgrpLen : ComputableInPolyTime
      (fun r : ((ℕ × List ℕ) × List SparseNatCellTerm) × ℕ =>
        (r.fst.snd.filter fun t => decide (t.exp = r.snd)).length)
      (encProd encQ encNat) encNat :=
    unary_to_binary.comp ((length_list encSparseNatCellTerm).comp hgrp)
  have htermWords : ComputableInPolyTime
      (fun u : (((ℕ × List ℕ) × List SparseNatCellTerm) × ℕ) × SparseNatCellTerm =>
        [u.fst.fst.fst.snd.idxOf u.snd.row,
         u.fst.fst.fst.snd.idxOf u.snd.col,
         u.snd.coeff % u.fst.fst.fst.fst])
      (encProd (encProd encQ encNat) encSparseNatCellTerm) (encList encNat) := by
    have hstates : ComputableInPolyTime
        (fun u : (((ℕ × List ℕ) × List SparseNatCellTerm) × ℕ) × SparseNatCellTerm =>
          u.fst.fst.fst.snd)
        (encProd (encProd encQ encNat) encSparseNatCellTerm) (encList encNat) :=
      (fst _ _).fst'.fst'.snd'
    have hmod : ComputableInPolyTime
        (fun u : (((ℕ × List ℕ) × List SparseNatCellTerm) × ℕ) × SparseNatCellTerm =>
          u.fst.fst.fst.fst)
        (encProd (encProd encQ encNat) encSparseNatCellTerm) encNat :=
      (fst _ _).fst'.fst'.fst'
    have hrow := unary_to_binary.comp
      (idxOfWithInput hstates (encSparseNatCellTerm_row_polyTime (snd _ _)))
    have hcol := unary_to_binary.comp
      (idxOfWithInput hstates (encSparseNatCellTerm_col_polyTime (snd _ _)))
    have hcoeff := binary_mod' (encSparseNatCellTerm_coeff_polyTime (snd _ _)) hmod
    exact hrow.cons' (hcol.cons' (hcoeff.cons' (const [])))
  have hgrpBody : ComputableInPolyTime
      (fun r : ((ℕ × List ℕ) × List SparseNatCellTerm) × ℕ =>
        let grp := r.fst.snd.filter fun t => decide (t.exp = r.snd)
        grp.length :: (grp.flatMap fun t =>
          [r.fst.fst.snd.idxOf t.row, r.fst.fst.snd.idxOf t.col, t.coeff % r.fst.fst.fst]))
      (encProd encQ encNat) (encList encNat) :=
    hgrpLen.cons' (flatMapWithInput hgrp htermWords)
  exact hexpsLen.cons' (flatMapWithInput hexps hgrpBody)

/-- WordRAM input encoding `encodeModSparseROABP` is computable in polynomial time. -/
theorem encodeModSparseROABP_polyTime :
    ComputableInPolyTime encodeModSparseROABP encModSparseROABP (encList encNat) := by
  unfold encodeModSparseROABP
  have hmod := encModSparseROABP_modulus_polyTime id'
  have hstates := activeStates_polyTime
  have hw := unary_to_binary.comp ((length_list encNat).comp hstates)
  have hsrc := unary_to_binary.comp
    (idxOfWithInput hstates (encModSparseROABP_src_polyTime id'))
  have hsnk := unary_to_binary.comp
    (idxOfWithInput hstates (encModSparseROABP_snk_polyTime id'))
  have hL := unary_to_binary.comp
    ((length_list encSparseNatLayer).comp (encModSparseROABP_layers_polyTime id'))
  have hhdr : ComputableInPolyTime (fun inst : ModSparseROABP =>
      [inst.modulus, inst.activeStates.length, inst.activeStates.idxOf inst.src,
       inst.activeStates.idxOf inst.snk, inst.layers.length])
      encModSparseROABP (encList encNat) :=
    hmod.cons' (hw.cons' (hsrc.cons' (hsnk.cons' (hL.cons' (const [])))))
  have hpar : ComputableInPolyTime (fun inst : ModSparseROABP =>
      (inst.modulus, inst.activeStates))
      encModSparseROABP (encProd encNat (encList encNat)) :=
    hmod.prod hstates
  have hbody := flatMapWith encodeGroupedLayer_polyTime hpar
    (encModSparseROABP_layers_polyTime id')
  exact listAppend' hhdr hbody

private def decideIntWellFormed (inst : IntSparseROABP) : Bool :=
  decide (inst.src < inst.width) &&
  decide (inst.snk < inst.width) &&
  decide (inst.order.length = inst.layers.length) &&
  decide inst.order.Nodup &&
  inst.order.all (fun v => decide (v < inst.numVars)) &&
  inst.layers.all (fun L => L.all fun t =>
    decide (t.row < inst.width) && decide (t.col < inst.width))

private theorem decideIntWellFormed_eq_true_iff (inst : IntSparseROABP) :
    decideIntWellFormed inst = true ↔ inst.WellFormed := by
  simp [decideIntWellFormed, IntSparseROABP.WellFormed, and_assoc]

private theorem decideIntWellFormed_polyTime :
    ComputableInPolyTime decideIntWellFormed encIntSparseROABP encBool := by
  unfold decideIntWellFormed
  have h1 := binary_lt' (encIntSparseROABP_src_polyTime id')
    (encIntSparseROABP_width_polyTime id')
  have h2 := binary_lt' (encIntSparseROABP_snk_polyTime id')
    (encIntSparseROABP_width_polyTime id')
  have h3 := decide_eq'
    ((length_list encNat).comp (encIntSparseROABP_order_polyTime id'))
    ((length_list encSparseIntLayer).comp (encIntSparseROABP_layers_polyTime id'))
  have h4 := decide_nodup (encIntSparseROABP_order_polyTime id')
  have h5 := allWith
    (binary_lt' (snd encIntSparseROABP encNat)
      (encIntSparseROABP_numVars_polyTime (fst encIntSparseROABP encNat)))
    id' (encIntSparseROABP_order_polyTime id')
  have h6inner : ComputableInPolyTime
      (fun q : IntSparseROABP × List SparseIntCellTerm =>
        q.snd.all fun t => decide (t.row < q.fst.width) && decide (t.col < q.fst.width))
      (encProd encIntSparseROABP encSparseIntLayer) encBool :=
    allWith
      (bool_and'
        (binary_lt' (encSparseIntCellTerm_row_polyTime (snd _ _))
          (encIntSparseROABP_width_polyTime (fst _ _)))
        (binary_lt' (encSparseIntCellTerm_col_polyTime (snd _ _))
          (encIntSparseROABP_width_polyTime (fst _ _))))
      (fst encIntSparseROABP encSparseIntLayer)
      (snd encIntSparseROABP encSparseIntLayer)
  have h6 := allWith h6inner id' (encIntSparseROABP_layers_polyTime id')
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5) h6

private theorem reduceMod_unary_polyTime :
    ComputableInPolyTime (fun q : IntSparseROABP × ℕ => q.fst.reduceMod q.snd)
      (encProd encIntSparseROABP encUnary) encModSparseROABP := by
  unfold IntSparseROABP.reduceMod
  let encQ := encProd encIntSparseROABP encUnary
  have hinst := fst encIntSparseROABP encUnary
  have hp : ComputableInPolyTime (fun q : IntSparseROABP × ℕ => q.snd) encQ encNat :=
    unary_to_binary.comp (snd encIntSparseROABP encUnary)
  have hterm : ComputableInPolyTime
      (fun r : ℕ × SparseIntCellTerm =>
        ({ row := r.snd.row, col := r.snd.col, exp := r.snd.exp,
           coeff := (r.snd.coeff % (r.fst : ℤ)).toNat } : SparseNatCellTerm))
      (encProd encNat encSparseIntCellTerm) encSparseNatCellTerm :=
    encSparseNatCellTerm_mk_polyTime
      (encSparseIntCellTerm_row_polyTime (snd _ _))
      (encSparseIntCellTerm_col_polyTime (snd _ _))
      (encSparseIntCellTerm_exp_polyTime (snd _ _))
      (intBin_emodNat' (encSparseIntCellTerm_coeff_polyTime (snd _ _)) (fst _ _))
  have hlayer : ComputableInPolyTime
      (fun r : ℕ × List SparseIntCellTerm =>
        r.snd.map fun t =>
          ({ row := t.row, col := t.col, exp := t.exp,
             coeff := (t.coeff % (r.fst : ℤ)).toNat } : SparseNatCellTerm))
      (encProd encNat encSparseIntLayer) encSparseNatLayer :=
    mapWith hterm (fst encNat encSparseIntLayer) (snd encNat encSparseIntLayer)
  have hlayers := mapWith hlayer hp (encIntSparseROABP_layers_polyTime hinst)
  exact encModSparseROABP_mk_polyTime hp
    (encIntSparseROABP_numVars_polyTime hinst)
    (encIntSparseROABP_width_polyTime hinst)
    (encIntSparseROABP_src_polyTime hinst)
    (encIntSparseROABP_snk_polyTime hinst)
    (encIntSparseROABP_order_polyTime hinst)
    hlayers

private def trivialZeroModROABP : ModSparseROABP where
  modulus := 2
  numVars := 1
  width := 2
  src := 0
  snk := 1
  order := []
  layers := []

private theorem trivialZeroModROABP_prime : trivialZeroModROABP.modulus.Prime :=
  Nat.prime_two

private def safeReduceMod (q : IntSparseROABP × ℕ) : ModSparseROABP :=
  if decideIntWellFormed q.fst && decide q.snd.Prime then
    q.fst.reduceMod q.snd
  else trivialZeroModROABP

private theorem safeReduceMod_prime (q : IntSparseROABP × ℕ) :
    (safeReduceMod q).modulus.Prime := by
  unfold safeReduceMod
  split_ifs with h
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).right
  · exact trivialZeroModROABP_prime

private theorem safeReduceMod_modulus_le (q : IntSparseROABP × ℕ) :
    (safeReduceMod q).modulus ≤ q.snd + 2 := by
  unfold safeReduceMod
  split_ifs <;> simp [IntSparseROABP.reduceMod, trivialZeroModROABP]

private theorem safeReduceMod_polyTime :
    ComputableInPolyTime safeReduceMod
      (encProd encIntSparseROABP encUnary) encModSparseROABP := by
  unfold safeReduceMod
  have hcond := bool_and'
    (decideIntWellFormed_polyTime.comp (fst encIntSparseROABP encUnary))
    (unary_decide_prime.comp (snd encIntSparseROABP encUnary))
  exact hcond.ite' reduceMod_unary_polyTime (const trivialZeroModROABP)

private def safeModWidth (q : IntSparseROABP × ℕ) : ℕ :=
  let m := safeReduceMod q
  let s := (q.snd + 2) + m.effWidth + (encList encNat (encodeModSparseROABP m)).length + 32
  2 * s + 4

private theorem safeModWidth_polyTime :
    ComputableInPolyTime safeModWidth (encProd encIntSparseROABP encUnary) encUnary := by
  unfold safeModWidth ModSparseROABP.effWidth
  have henc := encodeModSparseROABP_polyTime.comp safeReduceMod_polyTime
  have hw := (length_list encNat).comp (activeStates_polyTime.comp safeReduceMod_polyTime)
  have hlen := (encoding_length (encList encNat)).comp henc
  have hp := unary_add.comp ((snd encIntSparseROABP encUnary).prod (const 2))
  have hs := unary_add.comp ((unary_add.comp ((unary_add.comp (hp.prod hw)).prod hlen)).prod
    (const 32))
  exact unary_add.comp ((unary_mul.comp ((const 2).prod hs)).prod (const 4))

private theorem safeModWidth_inputFits (q : IntSparseROABP × ℕ) :
    InputFits (safeModWidth q) (encodeModSparseROABP (safeReduceMod q)) := by
  refine inputFits_of_length_encList_le ?_
  unfold safeModWidth
  dsimp only
  omega

private theorem safeModWidth_fitsModROABP (q : IntSparseROABP × ℕ) :
    FitsModROABPWidth (safeReduceMod q) (safeModWidth q) := by
  unfold FitsModROABPWidth safeModWidth
  rw [fits_iff]
  dsimp only
  set m := safeReduceMod q
  set encLen := (encList encNat (encodeModSparseROABP m)).length
  set s := (q.snd + 2) + m.effWidth + encLen + 32
  have hp_le : m.modulus ≤ s := (safeReduceMod_modulus_le q).trans (by omega)
  have hw_le : m.effWidth ≤ s := by omega
  have hL_le : (encodeModSparseROABP m).length ≤ s :=
    (length_le_length_encList encNat (encodeModSparseROABP m)).trans (by omega)
  have hs32 : 32 ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hpow : s < 2 ^ s := Nat.lt_two_pow_self
  have hpp : m.modulus * m.modulus ≤ s * s := Nat.mul_le_mul hp_le hp_le
  have hww : m.effWidth * m.effWidth ≤ s * s := Nat.mul_le_mul hw_le hw_le
  have h4p : 4 * m.modulus ≤ 4 * (s * s) := by nlinarith
  have h2w : 2 * m.effWidth ≤ 2 * (s * s) := by nlinarith
  have hL : (encodeModSparseROABP m).length ≤ s * s := by nlinarith
  have h32 : 32 ≤ s * s := by nlinarith
  have hsum : m.modulus * m.modulus + 4 * m.modulus +
      3 * m.effWidth * m.effWidth + 2 * m.effWidth +
      (encodeModSparseROABP m).length + 32 ≤ 12 * (s * s) := by
    nlinarith
  have hpow_eq : 2 ^ (2 * s + 4) = 16 * (2 ^ s * 2 ^ s) := by
    rw [pow_add, two_mul, pow_add]
    ring
  rw [hpow_eq]
  have hsq : s * s < 2 ^ s * 2 ^ s := Nat.mul_lt_mul'' hpow hpow
  nlinarith

private theorem maxActiveExps_le_totalTerms (m : ModSparseROABP) :
    m.maxActiveExps ≤ m.totalTerms := by
  unfold ModSparseROABP.maxActiveExps ModSparseROABP.totalTerms
  have hfold_le : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl max acc ≤ max acc xs.sum := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.sum_cons]
      exact (ih (max acc x)).trans (by omega)
  have h1 := hfold_le (m.layers.map fun L => (layerActiveExps L).length) 0
  rw [Nat.zero_max] at h1
  refine h1.trans ?_
  have hsum_le : ∀ (ls : List (List SparseNatCellTerm)),
      (ls.map fun L => (layerActiveExps L).length).sum ≤ (ls.map List.length).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons L ls ih =>
      simp only [List.map_cons, List.sum_cons]
      have hL : (layerActiveExps L).length ≤ L.length := by
        unfold layerActiveExps
        exact List.eraseDupsBy_sublist.length_le.trans (by simp)
      omega
  exact hsum_le m.layers

private theorem safeModTime_polyBounded :
    PolyBounded (fun q : IntSparseROABP × ℕ => (encProd encIntSparseROABP encUnary q).length)
      (fun q => modSparseROABPTime (safeReduceMod q)) := by
  let encQ := encProd encIntSparseROABP encUnary
  let ub (q : IntSparseROABP × ℕ) : ℕ :=
    let m := safeReduceMod q
    let L := m.layers.length
    let w := m.effWidth
    let t := m.layers.flatten.length
    let lp := q.snd + 3
    L * (64 * w * w * w * t + 32 * w * w * t + 64 * w * w + 32 * w * lp + 64 * w + 64) +
      32 * t * w + 64 * w * w + 64 * w + 128
  have hub_poly : ComputableInPolyTime ub encQ encUnary := by
    unfold ub ModSparseROABP.effWidth
    have hL : ComputableInPolyTime (fun q => (safeReduceMod q).layers.length) encQ encUnary :=
      (length_list encSparseNatLayer).comp
        (encModSparseROABP_layers_polyTime safeReduceMod_polyTime)
    have hw : ComputableInPolyTime (fun q => (safeReduceMod q).activeStates.length)
        encQ encUnary :=
      (length_list encNat).comp (activeStates_polyTime.comp safeReduceMod_polyTime)
    have ht : ComputableInPolyTime (fun q => (safeReduceMod q).layers.flatten.length)
        encQ encUnary :=
      (length_list encSparseNatCellTerm).comp
        ((flatten encSparseNatCellTerm).comp
          (encModSparseROABP_layers_polyTime safeReduceMod_polyTime))
    have hlp : ComputableInPolyTime (fun q : IntSparseROABP × ℕ => q.snd + 3) encQ encUnary :=
      unary_add.comp ((snd encIntSparseROABP encUnary).prod (const 3))
    have mulU {f g : IntSparseROABP × ℕ → ℕ}
        (hf : ComputableInPolyTime f encQ encUnary)
        (hg : ComputableInPolyTime g encQ encUnary) :
        ComputableInPolyTime (fun q => f q * g q) encQ encUnary :=
      unary_mul.comp (hf.prod hg)
    have addU {f g : IntSparseROABP × ℕ → ℕ}
        (hf : ComputableInPolyTime f encQ encUnary)
        (hg : ComputableInPolyTime g encQ encUnary) :
        ComputableInPolyTime (fun q => f q + g q) encQ encUnary :=
      unary_add.comp (hf.prod hg)
    have h1 := mulU (mulU (mulU (mulU (const 64) hw) hw) hw) ht
    have h2 := mulU (mulU (mulU (const 32) hw) hw) ht
    have h3 := mulU (mulU (const 64) hw) hw
    have h4 := mulU (mulU (const 32) hw) hlp
    have h5 := mulU (const 64) hw
    have hinner := addU (addU (addU (addU (addU h1 h2) h3) h4) h5) (const 64)
    exact addU (addU (addU (addU (mulU hL hinner) (mulU (mulU (const 32) ht) hw)) h3) h5)
      (const 128)
  obtain ⟨c, d, hub⟩ := hub_poly.polyBounded.exists_le
  refine PolyBounded.of_forall_le c d fun q => ?_
  refine le_trans ?_ (hub q)
  unfold modSparseROABPTime ub
  dsimp only
  set m := safeReduceMod q
  have ht_eq : m.totalTerms = m.layers.flatten.length := by
    simp [ModSparseROABP.totalTerms, List.length_flatten]
  have hs_le : m.maxActiveExps ≤ m.layers.flatten.length :=
    ht_eq ▸ maxActiveExps_le_totalTerms m
  have hlp_le : Nat.log 2 m.modulus + 1 ≤ q.snd + 3 := by
    have hlog := Nat.log_le_self 2 m.modulus
    have hm : m.modulus ≤ q.snd + 2 := safeReduceMod_modulus_le q
    omega
  rw [ht_eq]
  have ha : 64 * m.effWidth * m.effWidth * m.effWidth * m.maxActiveExps ≤
      64 * m.effWidth * m.effWidth * m.effWidth * m.layers.flatten.length :=
    Nat.mul_le_mul_left _ hs_le
  have hb : 32 * m.effWidth * m.effWidth * m.maxActiveExps ≤
      32 * m.effWidth * m.effWidth * m.layers.flatten.length :=
    Nat.mul_le_mul_left _ hs_le
  have hc : 32 * m.effWidth * (Nat.log 2 m.modulus + 1) ≤
      32 * m.effWidth * (q.snd + 3) :=
    Nat.mul_le_mul_left _ hlp_le
  have hd : m.layers.length *
      (64 * m.effWidth * m.effWidth * m.effWidth * m.maxActiveExps +
        32 * m.effWidth * m.effWidth * m.maxActiveExps +
        64 * m.effWidth * m.effWidth +
        32 * m.effWidth * (Nat.log 2 m.modulus + 1) +
        64 * m.effWidth + 64) ≤
      m.layers.length *
      (64 * m.effWidth * m.effWidth * m.effWidth * m.layers.flatten.length +
        32 * m.effWidth * m.effWidth * m.layers.flatten.length +
        64 * m.effWidth * m.effWidth +
        32 * m.effWidth * (q.snd + 3) +
        64 * m.effWidth + 64) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

private def safeModDecideNat (q : IntSparseROABP × ℕ) : ℕ :=
  if sparseRazShpilkaDecide (safeReduceMod q) then 1 else 0

private theorem safeModDecideNat_polyTime :
    ComputableInPolyTime safeModDecideNat (encProd encIntSparseROABP encUnary) encNat := by
  have hcomp : sparseRazShpilkaProgram.ComputesInTime
      (fun _ q => encodeModSparseROABP (safeReduceMod q))
      (fun q _ => modSparseROABPTime (safeReduceMod q))
      (fun q ω => FitsModROABPWidth (safeReduceMod q) ω)
      safeModDecideNat := by
    intro q ω hfit _
    obtain ⟨y, hy, hout⟩ := exec_sparseRazShpilkaCode (safeReduceMod q) ω
      (safeReduceMod_prime q) hfit
    obtain ⟨n, hn, hexec⟩ := hy
    have hpos : 1 ≤ modSparseROABPTime (safeReduceMod q) := by
      unfold modSparseROABPTime; dsimp only; omega
    refine ⟨n + 1, ?_, by dsimp only; omega⟩
    have hex : Executes ω sparseRazShpilkaProgram
        (State.init (encodeModSparseROABP (safeReduceMod q))) (y.regs outReg) (n + 1) :=
      hexec.executes outReg
    simpa only [safeModDecideNat, hout] using hex
  exact hcomp.turingComputableInPolyTime_of_width
    Cslib.WordRAM.checkedOp_polyTime
    safeModWidth_polyTime
    safeModWidth_fitsModROABP
    safeModWidth_inputFits
    (encodeModSparseROABP_polyTime.comp safeReduceMod_polyTime)
    safeModTime_polyBounded

private theorem intCoeffBitBudget_polyTime :
    ComputableInPolyTime intCoeffBitBudget encIntSparseROABP encUnary := by
  have heq (inst : IntSparseROABP) :
      intCoeffBitBudget inst =
        (inst.layers.flatten.map fun t => t.coeff.natAbs.size + 1).sum := by
    unfold intCoeffBitBudget
    induction inst.layers with
    | nil => simp
    | cons L ls ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
        List.sum_append, ih]
  have hflat : ComputableInPolyTime (fun inst : IntSparseROABP => inst.layers.flatten)
      encIntSparseROABP (encList encSparseIntCellTerm) :=
    (flatten encSparseIntCellTerm).comp (encIntSparseROABP_layers_polyTime id')
  have hterm : ComputableInPolyTime
      (fun q : IntSparseROABP × SparseIntCellTerm => q.snd.coeff.natAbs.size + 1)
      (encProd encIntSparseROABP encSparseIntCellTerm) encUnary :=
    unary_add.comp
      ((binary_size.comp (intBin_natAbs.comp (encSparseIntCellTerm_coeff_polyTime (snd _ _)))).prod
        (const 1))
  have hsum := unary_sum_polyTime.comp
    (mapWithInput (f := fun _ t => t.coeff.natAbs.size + 1) hflat hterm)
  exact hsum.of_enc_eq fun inst => congrArg encUnary (heq inst)

private theorem crtPrimeBound_polyTime :
    ComputableInPolyTime crtPrimeBound encIntSparseROABP encUnary := by
  unfold crtPrimeBound crtNumPrimes
  have hL := (length_list encSparseIntLayer).comp (encIntSparseROABP_layers_polyTime id')
  have hw := binary_size.comp (encIntSparseROABP_width_polyTime id')
  have hB := intCoeffBitBudget_polyTime
  have hK := unary_add.comp ((unary_mul.comp (hL.prod (unary_add.comp (hw.prod hB)))).prod
    (const 1))
  have hK1 := unary_add.comp (hK.prod (const 1))
  have hlog := unary_log_two.comp hK1
  have hfac := unary_add.comp ((unary_mul.comp ((const 2).prod hlog)).prod (const 4))
  exact unary_mul.comp (hK1.prod hfac)

private def decideSparseRatROABPPIT (inst : IntSparseROABP) : Bool :=
  decideIntWellFormed inst &&
  (List.range (crtPrimeBound inst + 1)).all fun p =>
    !decide p.Prime || decide (safeModDecideNat (inst, p) = 1)

private theorem decideSparseRatROABPPIT_polyTime :
    ComputableInPolyTime decideSparseRatROABPPIT encIntSparseROABP encBool := by
  unfold decideSparseRatROABPPIT
  have hrange : ComputableInPolyTime (fun inst : IntSparseROABP =>
      List.range (crtPrimeBound inst + 1)) encIntSparseROABP (encList encUnary) :=
    range.comp (unary_add.comp (crtPrimeBound_polyTime.prod (const 1)))
  have hbody : ComputableInPolyTime
      (fun q : IntSparseROABP × ℕ =>
        !decide q.snd.Prime || decide (safeModDecideNat q = 1))
      (encProd encIntSparseROABP encUnary) encBool :=
    bool_or'
      (bool_not.comp (unary_decide_prime.comp (snd encIntSparseROABP encUnary)))
      (safeModDecideNat_polyTime.decide_eq' (const 1))
  exact bool_and' decideIntWellFormed_polyTime (allWith hbody id' hrange)

/-- Deterministic polynomial-time membership `SparseRatROABPPIT ∈ Complexity.P encIntSparseROABP`,
certified by lowering `sparseRazShpilkaProgram` via Cook–Reckhow
(`CslibFrontier.Computability.WordRAM.Turing`) across the Chebyshev CRT prime bound
`crtPrimeBound`. -/
theorem sparseRatROABPPIT_mem_P :
    SparseRatROABPPIT ∈ Complexity.P encIntSparseROABP := by
  refine ⟨decideSparseRatROABPPIT, decideSparseRatROABPPIT_polyTime, fun inst => ?_⟩
  simp only [SparseRatROABPPIT, Set.mem_ofPred_eq, decideSparseRatROABPPIT, Bool.and_eq_true,
    decideIntWellFormed_eq_true_iff, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  refine and_congr_right fun hwf => ?_
  rw [toRatMvPolynomial_eq_zero_iff_forall_prime_le inst hwf]
  constructor
  · intro hall p hp_lt
    by_cases hp : p.Prime
    · right
      have hsafe : safeReduceMod (inst, p) = inst.reduceMod p := by
        simp [safeReduceMod, (decideIntWellFormed_eq_true_iff inst).mpr hwf, hp]
      have hdec : sparseRazShpilkaDecide (inst.reduceMod p) = true :=
        (sparseRazShpilkaDecide_eq_true_iff (inst.reduceMod p) hp
          (reduceMod_wellFormed hwf p)).mpr (hall p (by omega) hp)
      simp [safeModDecideNat, hsafe, hdec]
    · exact Or.inl hp
  · intro hall p hp_le hp
    have hcase := hall p (by omega)
    have h1 : safeModDecideNat (inst, p) = 1 := hcase.resolve_left (not_not.mpr hp)
    have hsafe : safeReduceMod (inst, p) = inst.reduceMod p := by
      simp [safeReduceMod, (decideIntWellFormed_eq_true_iff inst).mpr hwf, hp]
    have hdec : sparseRazShpilkaDecide (inst.reduceMod p) = true := by
      unfold safeModDecideNat at h1
      rw [hsafe] at h1
      cases hd : sparseRazShpilkaDecide (inst.reduceMod p) with
      | true => rfl
      | false => simp [hd] at h1
    exact (sparseRazShpilkaDecide_eq_true_iff (inst.reduceMod p) hp
      (reduceMod_wellFormed hwf p)).mp hdec

end PolyTimeLowering

end Cslib.Algorithms.WordRAM.ROABP
