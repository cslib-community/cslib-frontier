/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle
public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent
public import CslibFrontier.Computability.Circuit.Arithmetic.RootCircuit
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Field-polymorphic algebraic computation trees and uniform BSS machines

Defines branch-alphabet-parameterized algebraic computation trees `Cslib.BSS.AlgTree` (supporting
`+, -, *, /`, field constants, and configurable branch tests `β` — `EqBranch.zero` for `v = 0` or
`PosBranch.pos` for `0 < v` — with division-by-zero-safe `Option` semantics), canonical uniform
Blum–Shub–Smale register machines `Cslib.BSS.BSSMachine` ([BlumShubSmale1989; Burgisser2000]) with
indirect tape addressing, working registers, elementary index counters, and explicit unrolling at
input dimension `n` and time budget `T` into an `AlgTree` of depth at most `T`, and a unified
symbolic trace and `Synthesis` engine modulo any prime-ideal predicate `P` (reused by
`CslibFrontier.Computability.BSS.OrderedTree`).

This module develops classical algebraic complexity theory (`[BlumShubSmale1989]`,
`[Burgisser2000]`, `[Meer2000]`, `[Strassen1973b]`): it establishes generic-path rational
extraction over every infinite field `K` (and quantitative Schwartz–Zippel extraction over large
finite fields) together with explicit uniform `O(n²)` BSS machines witnessing membership of
`permFamily K` and `hcFamily K` in Bürgisser's Boolean-sum counting class `SumFP_BSS K`
([Burgisser2000], distinct from Meer's discrete root-counting `#P_K` [Meer2000]).

## Main definitions

* `Cslib.BSS.EqBranch`, `Cslib.BSS.PosBranch`, `Cslib.BSS.BranchSem`: branch-test alphabets and
  semantic interpretation (`= 0` vs `0 < ·`).
* `Cslib.BSS.AlgOp`, `Cslib.BSS.AlgArg`, `Cslib.BSS.AlgTree`: unified field-polymorphic algebraic
  computation trees with `+`, `-`, `*`, `/`, scalar constants, and `.branch` nodes.
* `Cslib.BSS.AlgLanguage`, `Cslib.BSS.ADT_poly`: nonuniform algebraic language families and
  index-parameterized polynomial-depth algebraic decision tree classes.
* `Cslib.BSS.SymRat`, `Cslib.BSS.AlgTraceResult`, `Cslib.BSS.AlgTree.traceMod`,
  `Cslib.BSS.AlgTree.genericTrace`: unified symbolic fraction trace and simultaneous circuit
  synthesis modulo any prime-ideal predicate `P`.
* `Cslib.BSS.BSSInstr`, `Cslib.BSS.BSSMachine`, `Cslib.BSS.BSSMachine.unroll`: canonical uniform
  Blum–Shub–Smale machines (parameterized by branch alphabet `β`) and depth-`≤ fuel` unrolling.
* `Cslib.BSS.FieldFuncFamily`, `Cslib.BSS.FP_BSS`, `Cslib.BSS.FP_ADT_poly`, `Cslib.BSS.SumFP_BSS`,
  `Cslib.BSS.SumFP_ADT_poly`: uniform BSS complexity classes (with running time and polynomial
  witness length bounded in the input dimension) and index-parameterized polynomial-depth algebraic
  tree classes.

## Main results

* `Cslib.BSS.AlgTree.traceMod_invariants`, `Cslib.BSS.AlgTree.traceMod_eval_sound`,
  `Cslib.BSS.AlgTree.synthesis_traceModFrom`: unified prime-ideal trace soundness and simultaneous
  `5 * T.depth` synthesis bounds.
* `Cslib.BSS.AlgTree.exists_rational_repr_of_infinite`: generic-path rational extraction over every
  infinite field (`HasCircuit` size `≤ 5 * T.depth + 3`, zero uncountability required).
* `Cslib.BSS.AlgTree.exists_rational_repr_of_card_gt`: quantitative Schwartz–Zippel rational
  extraction over finite fields when `(T.depth + 1) * 2 ^ T.depth + f.totalDegree < Fintype.card K`.
* `Cslib.BSS.BSSMachine.evalArg_unroll_of_halted`, `Cslib.BSS.BSSMachine.depth_unroll_le`:
  exact simulation of a `T`-step uniform BSS machine by a depth-`≤ T` `AlgTree`.
* `Cslib.BSS.permFamily_mem_SumFP_BSS`, `Cslib.BSS.hcFamily_mem_SumFP_BSS`: explicit uniform BSS
  machines placing `permFamily K` and `hcFamily K` in `SumFP_BSS K` over every field `K`.

## References

* [L. Blum, M. Shub, S. Smale, *On a Theory of Computation and Complexity over the Real Numbers*]
  [BlumShubSmale1989] (uniform BSS register-machine model; primary text not checked for
  section-level locators)
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
  (algebraic classes and Boolean-sum counting class `∑·FP_K`)
* [K. Meer, *Counting Problems over the Reals*][Meer2000] (contrasted discrete root-counting
  `#P_K`; primary text not checked for section-level locators)
* [V. Strassen, *Vermeidung von Divisionen*][Strassen1973b] (division elimination)
-/

public section

namespace Cslib.BSS

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial Filter Finset

universe u

/-! ### Section 1: Branch-test alphabets and unified algebraic computation trees -/

/-- Branch-test alphabet for unordered equality-branching computation trees and BSS machines
(`v = 0`). -/
inductive EqBranch : Type
  /-- Equality test `v = 0`. -/
  | zero
  deriving DecidableEq

/-- Branch-test alphabet for ordered algebraic computation trees and BSS machines (`0 < v`,
subsuming `<`, `≤`, `=`, `≠`). -/
inductive PosBranch : Type
  /-- Strict positivity test `0 < v`. -/
  | pos
  deriving DecidableEq

/-- Semantic interpretation of branch-test alphabet `β` over a carrier `K`. -/
class BranchSem (β : Type) (K : Type u) : Type u where
  /-- Predicate tested at a branch node of kind `k` on value `v : K`. -/
  branchPred : β → K → Prop

instance instBranchSemEqBranch (K : Type u) [Zero K] : BranchSem EqBranch K where
  branchPred _ v := v = 0

instance instBranchSemPosBranch (R : Type u) [Zero R] [LT R] : BranchSem PosBranch R where
  branchPred _ v := 0 < v

@[simp] theorem branchPred_zero {K : Type u} [Zero K] (v : K) :
    BranchSem.branchPred EqBranch.zero v ↔ v = 0 := Iff.rfl

@[simp] theorem branchPred_pos {R : Type u} [Zero R] [LT R] (v : R) :
    BranchSem.branchPred PosBranch.pos v ↔ 0 < v := Iff.rfl

/-- Binary arithmetic operations of an algebraic computation tree (`+`, `-`, `*`, `/`). -/
inductive AlgOp : Type
  /-- Addition `a + b`. -/
  | add
  /-- Subtraction `a - b`. -/
  | sub
  /-- Multiplication `a * b`. -/
  | mul
  /-- Division `a / b` (terminating with `none` when `b = 0`). -/
  | div
  deriving DecidableEq

/-- Operands of an algebraic computation tree over a field `K` with input coordinate type `σ`. -/
inductive AlgArg (K : Type u) (σ : Type*) : Type _
  /-- Input coordinate `i`. -/
  | input (i : σ)
  /-- Field constant `c : K`. -/
  | const (c : K)
  /-- Previously computed value at 0-based index `j` (defaulting to `0` if out of range). -/
  | val (j : ℕ)

/-- Evaluate an operand at input `x : σ → K` and list `vals` of earlier computed values. -/
@[expose] def AlgArg.eval {K : Type u} {σ : Type*} [Zero K] (x : σ → K) (vals : List K) :
    AlgArg K σ → K
  | .input i => x i
  | .const c => c
  | .val j => vals.getD j 0

/-- Field-polymorphic algebraic computation tree over `K` with operations `+`, `-`, `*`, `/`,
branch tests indexed by `β` (defaulting to `EqBranch` for `v = 0`, or `PosBranch` for `0 < v`),
and leaf outputs of type `α` (e.g. `Bool` for decision trees or `AlgArg K σ` for function trees).
-/
inductive AlgTree (K : Type u) (σ : Type*) (α : Type*) (β : Type := EqBranch) : Type _
  /-- Leaf outputting `out : α`. -/
  | leaf (out : α)
  /-- Compute `op a b`, append the result to the computed-value list, and continue with `next`. -/
  | comp (op : AlgOp) (a b : AlgArg K σ) (next : AlgTree K σ α β)
  /-- Branch to `yes` if `BranchSem.branchPred kind v`, else to `no`. -/
  | branch (kind : β) (v : AlgArg K σ) (yes no : AlgTree K σ α β)

/-- Maximum number of internal computation and branch nodes along any root-to-leaf path. -/
@[expose] def AlgTree.depth {K : Type u} {σ α : Type*} {β : Type} : AlgTree K σ α β → ℕ
  | .leaf _ => 0
  | .comp _ _ _ next => next.depth + 1
  | .branch _ _ yes no => max yes.depth no.depth + 1

/-- Division-free predicate on `AlgTree`. -/
@[expose] def AlgTree.IsDivFree {K : Type u} {σ α : Type*} {β : Type} : AlgTree K σ α β → Prop
  | .leaf _ => True
  | .comp op _ _ next => op ≠ .div ∧ next.IsDivFree
  | .branch _ _ yes no => yes.IsDivFree ∧ no.IsDivFree

/-- Multiplicative depth of a division-free `AlgTree` (`mul` costs `1`, `add`/`sub`/branches cost
`0`). -/
@[expose] def AlgTree.mulDepth {K : Type u} {σ α : Type*} {β : Type} : AlgTree K σ α β → ℕ
  | .leaf _ => 0
  | .comp .mul _ _ next => next.mulDepth + 1
  | .comp _ _ _ next => next.mulDepth
  | .branch _ _ yes no => max yes.mulDepth no.mulDepth

/-- Execute an `AlgTree` from a list `vals` of previously computed values, returning the leaf
output paired with the final computed-value list, or `none` if a division by zero occurs. -/
noncomputable def AlgTree.runFrom {K : Type u} [Field K] {σ α : Type*} {β : Type} [BranchSem β K]
    (x : σ → K) (vals : List K) : AlgTree K σ α β → Option (α × List K)
  | .leaf out => some (out, vals)
  | .comp .add a b next => next.runFrom x (vals ++ [a.eval x vals + b.eval x vals])
  | .comp .sub a b next => next.runFrom x (vals ++ [a.eval x vals - b.eval x vals])
  | .comp .mul a b next => next.runFrom x (vals ++ [a.eval x vals * b.eval x vals])
  | .comp .div a b next =>
      let bv := b.eval x vals
      @ite _ (bv = 0) (Classical.propDecidable _) none
        (next.runFrom x (vals ++ [a.eval x vals / bv]))
  | .branch k v yes no =>
      @ite _ (BranchSem.branchPred k (v.eval x vals)) (Classical.propDecidable _)
        (yes.runFrom x vals) (no.runFrom x vals)

/-- Evaluate an `AlgTree` from a list `vals` of previously computed values, returning its leaf
output (or `none` on division by zero). -/
@[expose] noncomputable def AlgTree.evalFrom {K : Type u} [Field K] {σ α : Type*} {β : Type}
    [BranchSem β K] (T : AlgTree K σ α β) (x : σ → K) (vals : List K) : Option α :=
  (T.runFrom x vals).map Prod.fst

/-- Evaluate an `AlgTree` from the root, returning its leaf output (or `none` on division by
zero). -/
@[expose] noncomputable def AlgTree.eval {K : Type u} [Field K] {σ α : Type*} {β : Type}
    [BranchSem β K] (T : AlgTree K σ α β) (x : σ → K) : Option α :=
  T.evalFrom x []

/-- Evaluate a scalar-output `AlgTree K σ (AlgArg K σ) β` from the root, returning the field value
referenced by its leaf operand (or `none` on division by zero). -/
@[expose] noncomputable def AlgTree.evalArg {K : Type u} [Field K] {σ : Type*} {β : Type}
    [BranchSem β K] (T : AlgTree K σ (AlgArg K σ) β) (x : σ → K) : Option K :=
  (T.runFrom x []).map fun p => p.1.eval x p.2

/-- Acceptance predicate of a Boolean decision tree: execution reaches `some true` without dividing
by zero. -/
@[expose] def AlgTree.Accepts {K : Type u} [Field K] {σ : Type*} {β : Type} [BranchSem β K]
    (T : AlgTree K σ Bool β) (x : σ → K) : Prop :=
  T.eval x = some true

theorem AlgTree.runFrom_leaf {K : Type u} [Field K] {σ α : Type*} {β : Type} [BranchSem β K]
    (x : σ → K) (vals : List K) (out : α) :
    (AlgTree.leaf out : AlgTree K σ α β).runFrom x vals = some (out, vals) := by
  rw [AlgTree.runFrom]

theorem AlgTree.runFrom_comp_add {K : Type u} [Field K] {σ α : Type*} {β : Type} [BranchSem β K]
    (x : σ → K) (vals : List K) (a b : AlgArg K σ) (next : AlgTree K σ α β) :
    (AlgTree.comp .add a b next).runFrom x vals =
      next.runFrom x (vals ++ [a.eval x vals + b.eval x vals]) := by
  rw [AlgTree.runFrom]

theorem AlgTree.runFrom_comp_sub {K : Type u} [Field K] {σ α : Type*} {β : Type} [BranchSem β K]
    (x : σ → K) (vals : List K) (a b : AlgArg K σ) (next : AlgTree K σ α β) :
    (AlgTree.comp .sub a b next).runFrom x vals =
      next.runFrom x (vals ++ [a.eval x vals - b.eval x vals]) := by
  rw [AlgTree.runFrom]

theorem AlgTree.runFrom_comp_mul {K : Type u} [Field K] {σ α : Type*} {β : Type} [BranchSem β K]
    (x : σ → K) (vals : List K) (a b : AlgArg K σ) (next : AlgTree K σ α β) :
    (AlgTree.comp .mul a b next).runFrom x vals =
      next.runFrom x (vals ++ [a.eval x vals * b.eval x vals]) := by
  rw [AlgTree.runFrom]

theorem AlgTree.runFrom_comp_div {K : Type u} [Field K] {σ α : Type*} {β : Type} [BranchSem β K]
    (x : σ → K) (vals : List K) (a b : AlgArg K σ) (next : AlgTree K σ α β) :
    (AlgTree.comp .div a b next).runFrom x vals =
      @ite _ (b.eval x vals = 0) (Classical.propDecidable _) none
        (next.runFrom x (vals ++ [a.eval x vals / b.eval x vals])) := by
  rw [AlgTree.runFrom]

theorem AlgTree.runFrom_branch {K : Type u} [Field K] {σ α : Type*} {β : Type} [BranchSem β K]
    (x : σ → K) (vals : List K) (k : β) (v : AlgArg K σ) (yes no : AlgTree K σ α β) :
    (AlgTree.branch k v yes no).runFrom x vals =
      @ite _ (BranchSem.branchPred k (v.eval x vals)) (Classical.propDecidable _)
        (yes.runFrom x vals) (no.runFrom x vals) := by
  rw [AlgTree.runFrom]

theorem AlgTree.evalFrom_leaf {K : Type u} [Field K] {σ α : Type*} {β : Type} [BranchSem β K]
    (x : σ → K) (vals : List K) (out : α) :
    (AlgTree.leaf out : AlgTree K σ α β).evalFrom x vals = some out := by
  simp only [AlgTree.evalFrom, AlgTree.runFrom_leaf, Option.map_some]

theorem AlgTree.evalFrom_comp_add {K : Type u} [Field K] {σ α : Type*} {β : Type} [BranchSem β K]
    (x : σ → K) (vals : List K) (a b : AlgArg K σ) (next : AlgTree K σ α β) :
    (AlgTree.comp .add a b next).evalFrom x vals =
      next.evalFrom x (vals ++ [a.eval x vals + b.eval x vals]) := by
  simp only [AlgTree.evalFrom, AlgTree.runFrom_comp_add]

theorem AlgTree.evalFrom_comp_sub {K : Type u} [Field K] {σ α : Type*} {β : Type} [BranchSem β K]
    (x : σ → K) (vals : List K) (a b : AlgArg K σ) (next : AlgTree K σ α β) :
    (AlgTree.comp .sub a b next).evalFrom x vals =
      next.evalFrom x (vals ++ [a.eval x vals - b.eval x vals]) := by
  simp only [AlgTree.evalFrom, AlgTree.runFrom_comp_sub]

theorem AlgTree.evalFrom_comp_mul {K : Type u} [Field K] {σ α : Type*} {β : Type} [BranchSem β K]
    (x : σ → K) (vals : List K) (a b : AlgArg K σ) (next : AlgTree K σ α β) :
    (AlgTree.comp .mul a b next).evalFrom x vals =
      next.evalFrom x (vals ++ [a.eval x vals * b.eval x vals]) := by
  simp only [AlgTree.evalFrom, AlgTree.runFrom_comp_mul]

theorem AlgTree.evalFrom_comp_div {K : Type u} [Field K] {σ α : Type*} {β : Type} [BranchSem β K]
    (x : σ → K) (vals : List K) (a b : AlgArg K σ) (next : AlgTree K σ α β) :
    (AlgTree.comp .div a b next).evalFrom x vals =
      @ite _ (b.eval x vals = 0) (Classical.propDecidable _) none
        (next.evalFrom x (vals ++ [a.eval x vals / b.eval x vals])) := by
  classical
  simp only [AlgTree.evalFrom, AlgTree.runFrom_comp_div]
  split_ifs <;> rfl

theorem AlgTree.evalFrom_branch {K : Type u} [Field K] {σ α : Type*} {β : Type} [BranchSem β K]
    (x : σ → K) (vals : List K) (k : β) (v : AlgArg K σ) (yes no : AlgTree K σ α β) :
    (AlgTree.branch k v yes no).evalFrom x vals =
      @ite _ (BranchSem.branchPred k (v.eval x vals)) (Classical.propDecidable _)
        (yes.evalFrom x vals) (no.evalFrom x vals) := by
  classical
  simp only [AlgTree.evalFrom, AlgTree.runFrom_branch]
  split_ifs <;> rfl

/-- A nonuniform language family over a field `K`: at size parameter `n`, a subset of
`K ^ (inputDim n)`. -/
structure AlgLanguage (K : Type u) : Type u where
  /-- Number of field input coordinates at size parameter `n`. -/
  inputDim : ℕ → ℕ
  /-- Accepted points at size parameter `n`. -/
  mem (n : ℕ) : Set (Fin (inputDim n) → K)

/-- Index-parameterized polynomial-depth algebraic decision tree class `ADT_poly`: languages
whose input dimension is polynomially bounded and that are decided by `AlgTree`s of depth
`T.depth ≤ d n` (allowing up to `2 ^ (d n)` leaves and `2 ^ (d n + 1) - 1` total nodes, with no
polynomial bound on tree size or restriction on hardcoded field constants). -/
@[expose, nolint defsWithUnderscore] def ADT_poly (K : Type u) [Field K]
    (β : Type := EqBranch) [BranchSem β K] : Set (AlgLanguage K) :=
  {L | PolynomiallyBounded L.inputDim ∧
    ∃ d : ℕ → ℕ, PolynomiallyBounded d ∧
      ∀ n, ∃ T : AlgTree K (Fin (L.inputDim n)) Bool β,
        T.depth ≤ d n ∧ ∀ x, T.Accepts x ↔ x ∈ L.mem n}

/-! ### Section 2: Shared symbolic rational fractions and simultaneous `Synthesis` engine -/

/-- A formal polynomial fraction `num / den` in `MvPolynomial σ K`. -/
structure SymRat (K : Type u) (σ : Type*) [CommSemiring K] where
  /-- Numerator polynomial. -/
  num : MvPolynomial σ K
  /-- Denominator polynomial. -/
  den : MvPolynomial σ K

/-- Symbolic fraction of an operand given the list of previously computed symbolic fractions. -/
@[expose] noncomputable def AlgArg.symRat {K : Type u} [CommSemiring K] {σ : Type*}
    (vals : List (SymRat K σ)) : AlgArg K σ → SymRat K σ
  | .input i => ⟨X i, 1⟩
  | .const c => ⟨C c, 1⟩
  | .val j => vals.getD j ⟨0, 1⟩

/-- Symbolic fraction operation on two formal fractions. -/
@[expose] noncomputable def AlgOp.symRat {K : Type u} [CommRing K] {σ : Type*} :
    AlgOp → SymRat K σ → SymRat K σ → SymRat K σ
  | .add, fa, fb => ⟨fa.num * fb.den + fb.num * fa.den, fa.den * fb.den⟩
  | .sub, fa, fb => ⟨fa.num * fb.den - fb.num * fa.den, fa.den * fb.den⟩
  | .mul, fa, fb => ⟨fa.num * fb.num, fa.den * fb.den⟩
  | .div, fa, fb => ⟨fa.num * fb.den, fa.den * fb.num⟩

/-- Append the symbolic fraction computed by `op` on operands `a, b` to `vals`. -/
noncomputable abbrev SymRat.appendOpStep {K : Type u} [CommRing K] {σ : Type*}
    (vals : List (SymRat K σ)) (op : AlgOp) (a b : AlgArg K σ) : List (SymRat K σ) :=
  vals ++ [op.symRat (a.symRat vals) (b.symRat vals)]

/-- Predicate stating that concrete values `cvals` match symbolic fractions `svals` at `x` with
every denominator nonzero at `x`. -/
@[expose] def RatValsMatch {K : Type u} [Field K] {σ : Type*}
    (x : σ → K) (svals : List (SymRat K σ)) (cvals : List K) : Prop :=
  svals.length = cvals.length ∧
    ∀ j (hj : j < svals.length),
      eval x (svals[j]).den ≠ 0 ∧
        cvals.getD j 0 = eval x (svals[j]).num / eval x (svals[j]).den

theorem ratValsMatch_nil {K : Type u} [Field K] {σ : Type*} (x : σ → K) :
    RatValsMatch x [] [] :=
  ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

theorem eval_algArg_of_ratValsMatch {K : Type u} [Field K] {σ : Type*}
    {x : σ → K} {svals : List (SymRat K σ)} {cvals : List K}
    (hm : RatValsMatch x svals cvals) (a : AlgArg K σ) :
    eval x (a.symRat svals).den ≠ 0 ∧
      a.eval x cvals = eval x (a.symRat svals).num / eval x (a.symRat svals).den := by
  cases a with
  | input i => simp [AlgArg.eval, AlgArg.symRat]
  | const c => simp [AlgArg.eval, AlgArg.symRat]
  | val j =>
    by_cases hj : j < svals.length
    · have hget : svals.getD j ⟨0, 1⟩ = svals[j] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      simpa only [AlgArg.eval, AlgArg.symRat, hget] using hm.2 j hj
    · have hgetS : svals.getD j ⟨0, 1⟩ = ⟨0, 1⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
      have hjc : ¬ j < cvals.length := by rw [← hm.1]; exact hj
      have hgetC : cvals.getD j 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hjc)]
      rw [AlgArg.eval, AlgArg.symRat, hgetS, hgetC]
      simp

theorem ratValsMatch_append {K : Type u} [Field K] {σ : Type*}
    {x : σ → K} {svals : List (SymRat K σ)} {cvals : List K}
    (hm : RatValsMatch x svals cvals) {fr : SymRat K σ} {r : K}
    (hden : eval x fr.den ≠ 0) (hr : r = eval x fr.num / eval x fr.den) :
    RatValsMatch x (svals ++ [fr]) (cvals ++ [r]) := by
  refine ⟨by simp [hm.1], fun j hj => ?_⟩
  rw [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < svals.length
  · have hltc : j < cvals.length := by rw [← hm.1]; exact hlt
    have hs : (svals ++ [fr])[j] = svals[j] := List.getElem_append_left hlt
    have hc : (cvals ++ [r]).getD j 0 = cvals.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hltc]
    simpa only [hs, hc] using hm.2 j hlt
  · have hjeq : j = svals.length := by omega
    subst hjeq
    have hs : (svals ++ [fr])[svals.length] = fr := by simp
    have hc : (cvals ++ [r]).getD svals.length 0 = r := by
      rw [hm.1]
      simp [List.getD_eq_getElem?_getD]
    rw [hs, hc]
    exact ⟨hden, hr⟩

/-- Shared step soundness for `add`, `sub`, `mul` on `RatValsMatch`. -/
theorem ratValsMatch_step_nondiv {K : Type u} [Field K] {σ : Type*}
    {x : σ → K} {svals : List (SymRat K σ)} {cvals : List K}
    (hm : RatValsMatch x svals cvals) (op : AlgOp) (hop : op ≠ .div) (a b : AlgArg K σ) :
    let fa := a.symRat svals
    let fb := b.symRat svals
    let fr := op.symRat fa fb
    let v : K := match op with
      | .add => a.eval x cvals + b.eval x cvals
      | .sub => a.eval x cvals - b.eval x cvals
      | .mul => a.eval x cvals * b.eval x cvals
      | .div => 0
    RatValsMatch x (svals ++ [fr]) (cvals ++ [v]) := by
  obtain ⟨hda, ha⟩ := eval_algArg_of_ratValsMatch hm a
  obtain ⟨hdb, hb⟩ := eval_algArg_of_ratValsMatch hm b
  cases op with
  | add =>
    refine ratValsMatch_append hm (by rw [AlgOp.symRat, map_mul]; exact mul_ne_zero hda hdb) ?_
    dsimp only [AlgOp.symRat]
    rw [ha, hb, map_add, map_mul, map_mul, map_mul]
    field_simp [hda, hdb]
  | sub =>
    refine ratValsMatch_append hm (by rw [AlgOp.symRat, map_mul]; exact mul_ne_zero hda hdb) ?_
    dsimp only [AlgOp.symRat]
    rw [ha, hb, map_sub, map_mul, map_mul, map_mul]
    field_simp [hda, hdb]
  | mul =>
    refine ratValsMatch_append hm (by rw [AlgOp.symRat, map_mul]; exact mul_ne_zero hda hdb) ?_
    dsimp only [AlgOp.symRat]
    rw [ha, hb, map_mul, map_mul]
    field_simp [hda, hdb]
  | div => exact absurd rfl hop

/-- Shared step soundness for `div` on `RatValsMatch` when the divisor numerator is nonzero at `x`.
-/
theorem ratValsMatch_step_div {K : Type u} [Field K] {σ : Type*}
    {x : σ → K} {svals : List (SymRat K σ)} {cvals : List K}
    (hm : RatValsMatch x svals cvals) (a b : AlgArg K σ)
    (hbnum : eval x (b.symRat svals).num ≠ 0) :
    b.eval x cvals ≠ 0 ∧
      RatValsMatch x (svals ++ [AlgOp.div.symRat (a.symRat svals) (b.symRat svals)])
        (cvals ++ [a.eval x cvals / b.eval x cvals]) := by
  obtain ⟨hda, ha⟩ := eval_algArg_of_ratValsMatch hm a
  obtain ⟨hdb, hb⟩ := eval_algArg_of_ratValsMatch hm b
  refine ⟨by rw [hb]; exact div_ne_zero hbnum hdb,
    ratValsMatch_append hm (by rw [AlgOp.symRat, map_mul]; exact mul_ne_zero hda hbnum) ?_⟩
  dsimp only [AlgOp.symRat]
  rw [ha, hb, map_mul, map_mul]
  field_simp [hda, hdb, hbnum]

/-- Denominator non-membership in a prime-like predicate `P` (where `¬ P 1`) for `a.symRat vals`. -/
theorem algArg_symRat_den_not_P {K : Type u} [CommSemiring K] {σ : Type*}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1)
    {vals : List (SymRat K σ)} (hvals : ∀ fr ∈ vals, ¬ P fr.den) (a : AlgArg K σ) :
    ¬ P (a.symRat vals).den := by
  cases a with
  | input _ => exact hP1
  | const _ => exact hP1
  | val j =>
    by_cases hj : j < vals.length
    · have hget : vals.getD j ⟨0, 1⟩ = vals[j] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rw [AlgArg.symRat, hget]
      exact hvals _ (List.getElem_mem hj)
    · have hget : vals.getD j ⟨0, 1⟩ = ⟨0, 1⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
      rw [AlgArg.symRat, hget]
      exact hP1

/-- Shared non-division step invariant for `¬ P fr.den` across `traceMod` and `lexTraceMod`. -/
theorem symRat_nondiv_den_not_P {K : Type u} [CommRing K] {σ : Type*}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1) (hPmul : ∀ p q, P (p * q) → P p ∨ P q)
    {vals : List (SymRat K σ)} (hvals : ∀ fr ∈ vals, ¬ P fr.den)
    (op : AlgOp) (hop : op ≠ .div) (a b : AlgArg K σ) :
    ∀ fr ∈ vals ++ [op.symRat (a.symRat vals) (b.symRat vals)], ¬ P fr.den := by
  intro fr hfr
  rcases List.mem_append.mp hfr with hfr | hfr
  · exact hvals fr hfr
  · rw [List.mem_singleton.mp hfr]
    have hden : (op.symRat (a.symRat vals) (b.symRat vals)).den =
        (a.symRat vals).den * (b.symRat vals).den := by
      cases op with
      | add | sub | mul => rfl
      | div => exact absurd rfl hop
    rw [hden]
    intro h
    exact (hPmul _ _ h).elim (algArg_symRat_den_not_P hP1 hvals a)
      (algArg_symRat_den_not_P hP1 hvals b)

/-- Shared division-free operand degree bound (reused by `AlgTree` and `OrderedTree`). -/
theorem divFree_symRat_arg {K : Type u} [CommSemiring K] {σ : Type*}
    {vals : List (SymRat K σ)} {k : ℕ}
    (hvals : ∀ fr ∈ vals, fr.den = 1 ∧ fr.num.totalDegree ≤ 2 ^ k) (a : AlgArg K σ) :
    (a.symRat vals).den = 1 ∧ (a.symRat vals).num.totalDegree ≤ 2 ^ k := by
  cases a with
  | input i =>
    exact ⟨rfl, (MvPolynomial.totalDegree_X_le i).trans (Nat.one_le_pow k 2 (by decide))⟩
  | const _ => exact ⟨rfl, by simp [AlgArg.symRat]⟩
  | val j =>
    by_cases hj : j < vals.length
    · have hget : vals.getD j ⟨0, 1⟩ = vals[j] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rw [AlgArg.symRat, hget]
      exact hvals _ (List.getElem_mem hj)
    · have hget : vals.getD j ⟨0, 1⟩ = ⟨0, 1⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
      rw [AlgArg.symRat, hget]
      exact ⟨rfl, by simp⟩

/-- Shared division-free step degree preservation for `.add` and `.sub`. -/
theorem divFree_symRat_step_add_sub {K : Type u} [CommRing K] {σ : Type*}
    {vals : List (SymRat K σ)} {k : ℕ}
    (hvals : ∀ fr ∈ vals, fr.den = 1 ∧ fr.num.totalDegree ≤ 2 ^ k)
    (op : AlgOp) (hop : op = .add ∨ op = .sub) (a b : AlgArg K σ) :
    ∀ fr ∈ vals ++ [op.symRat (a.symRat vals) (b.symRat vals)],
      fr.den = 1 ∧ fr.num.totalDegree ≤ 2 ^ k := by
  intro fr hfr
  rcases List.mem_append.mp hfr with hfr | hfr
  · exact hvals fr hfr
  · rw [List.mem_singleton.mp hfr]
    have ha := divFree_symRat_arg hvals a
    have hb := divFree_symRat_arg hvals b
    rcases hop with rfl | rfl
    · rw [AlgOp.symRat, ha.1, hb.1, mul_one, mul_one]
      exact ⟨one_mul 1, (totalDegree_add _ _).trans (max_le ha.2 hb.2)⟩
    · rw [AlgOp.symRat, ha.1, hb.1, mul_one, mul_one]
      exact ⟨one_mul 1, (totalDegree_sub _ _).trans (max_le ha.2 hb.2)⟩

/-- Shared division-free step degree bound for `.mul` (doubling the exponent `k ↦ k + 1`). -/
theorem divFree_symRat_step_mul {K : Type u} [CommRing K] {σ : Type*}
    {vals : List (SymRat K σ)} {k : ℕ}
    (hvals : ∀ fr ∈ vals, fr.den = 1 ∧ fr.num.totalDegree ≤ 2 ^ k)
    (a b : AlgArg K σ) :
    ∀ fr ∈ vals ++ [AlgOp.mul.symRat (a.symRat vals) (b.symRat vals)],
      fr.den = 1 ∧ fr.num.totalDegree ≤ 2 ^ (k + 1) := by
  have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
  intro fr hfr
  rcases List.mem_append.mp hfr with hfr | hfr
  · exact ⟨(hvals fr hfr).1, (hvals fr hfr).2.trans hle⟩
  · have ha := divFree_symRat_arg hvals a
    have hb := divFree_symRat_arg hvals b
    rw [List.mem_singleton.mp hfr, AlgOp.symRat, ha.1, hb.1, mul_one, pow_succ, mul_two]
    exact ⟨rfl, (totalDegree_mul _ _).trans (Nat.add_le_add ha.2 hb.2)⟩

/-! ### Reusable simultaneous `Synthesis` engine along symbolic traces -/

section RatSynthesis

variable {K : Type u} [CommRing K]

/-- Lift a polynomial `p : MvPolynomial (Fin n) K` to its `aeval` function. -/
@[expose] noncomputable def bssEvalFn {n : ℕ} (p : MvPolynomial (Fin n) K) :
    (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K :=
  fun y => aeval y p

theorem bssEvalFn_X {n : ℕ} (i : Fin n) :
    bssEvalFn (X i : MvPolynomial (Fin n) K) = fun y => y i :=
  funext fun y => aeval_X y i

theorem bssEvalFn_C {n : ℕ} (c : K) :
    bssEvalFn (C c : MvPolynomial (Fin n) K) = fun _ => C c :=
  funext fun y => aeval_C y c

theorem bssEvalFn_add {n : ℕ} (p q : MvPolynomial (Fin n) K) :
    bssEvalFn (p + q) = fun y => bssEvalFn p y + bssEvalFn q y :=
  funext fun y => map_add (aeval y) p q

theorem bssEvalFn_mul {n : ℕ} (p q : MvPolynomial (Fin n) K) :
    bssEvalFn (p * q) = fun y => bssEvalFn p y * bssEvalFn q y :=
  funext fun y => map_mul (aeval y) p q

theorem bssEvalFn_sub {n : ℕ} (p q : MvPolynomial (Fin n) K) :
    bssEvalFn (p - q) = fun y => bssEvalFn p y + C (-1 : K) * bssEvalFn q y := by
  funext y
  simp only [bssEvalFn, map_sub, map_neg, map_one]
  ring

/-- Available polynomial functions from inputs, `{1, -1, B}`, all numerators/denominators of
`vals`, and all zero-test polynomials `Es`, renamed along `e : σ ≃ Fin n`. Shared across
`AlgTree` and `OrderedTree`. -/
@[expose] noncomputable def bssTraceStateSet {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K) :=
  inputs n ∪
    {bssEvalFn (C (1 : K)), bssEvalFn (C (-1 : K)), bssEvalFn (rename e B)} ∪
    {g | ∃ fr ∈ vals, g = bssEvalFn (rename e fr.num) ∨ g = bssEvalFn (rename e fr.den)} ∪
    {g | ∃ E ∈ Es, g = bssEvalFn (rename e E)}

theorem mem_bssTraceStateSet_one {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    bssEvalFn (C (1 : K)) ∈ bssTraceStateSet e vals B Es :=
  Or.inl (Or.inl (Or.inr (Set.mem_insert _ _)))

theorem mem_bssTraceStateSet_neg_one {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    bssEvalFn (C (-1 : K)) ∈ bssTraceStateSet e vals B Es :=
  Or.inl (Or.inl (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))

theorem mem_bssTraceStateSet_B {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    bssEvalFn (rename e B) ∈ bssTraceStateSet e vals B Es :=
  Or.inl (Or.inl (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))

theorem mem_bssTraceStateSet_num {σ : Type*} {n : ℕ} {e : σ ≃ Fin n}
    {vals : List (SymRat K σ)} {B : MvPolynomial σ K} {Es : List (MvPolynomial σ K)}
    {fr : SymRat K σ} (hfr : fr ∈ vals) :
    bssEvalFn (rename e fr.num) ∈ bssTraceStateSet e vals B Es :=
  Or.inl (Or.inr ⟨fr, hfr, Or.inl rfl⟩)

theorem mem_bssTraceStateSet_den {σ : Type*} {n : ℕ} {e : σ ≃ Fin n}
    {vals : List (SymRat K σ)} {B : MvPolynomial σ K} {Es : List (MvPolynomial σ K)}
    {fr : SymRat K σ} (hfr : fr ∈ vals) :
    bssEvalFn (rename e fr.den) ∈ bssTraceStateSet e vals B Es :=
  Or.inl (Or.inr ⟨fr, hfr, Or.inr rfl⟩)

theorem mem_bssTraceStateSet_zeroTest {σ : Type*} {n : ℕ} {e : σ ≃ Fin n}
    {vals : List (SymRat K σ)} {B : MvPolynomial σ K} {Es : List (MvPolynomial σ K)}
    {E : MvPolynomial σ K} (hE : E ∈ Es) :
    bssEvalFn (rename e E) ∈ bssTraceStateSet e vals B Es :=
  Or.inr ⟨E, hE, rfl⟩

theorem synthesis_initial_bssTraceStateSet {σ : Type*} {n : ℕ} (e : σ ≃ Fin n) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) (inputs n)
      (bssTraceStateSet e ([] : List (SymRat K σ)) 1 []) 2 := by
  have h1 : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (inputs n) {bssEvalFn (C (1 : K))} 1 := by
    rw [bssEvalFn_C]
    exact Synthesis.arith_const (constant := C) (1 : K)
  have hm1 : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (inputs n) {bssEvalFn (C (-1 : K))} 1 := by
    rw [bssEvalFn_C]
    exact Synthesis.arith_const (constant := C) (-1 : K)
  refine ((Synthesis.of_subset Set.Subset.rfl).union (h1.union hm1)).mono Set.Subset.rfl ?_
    (by omega)
  intro g hg
  rcases hg with ((h | h) | ⟨_, h, _⟩) | ⟨_, h, _⟩
  · exact Or.inl h
  · rcases h with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · have h1eq : rename e (1 : MvPolynomial σ K) = C (1 : K) := by rw [map_one, C_1]
      rw [h1eq]
      exact Or.inr (Or.inl rfl)
  · exact absurd h List.not_mem_nil
  · exact absurd h List.not_mem_nil

private theorem synthesis_bssMul {n : ℕ}
    {S : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    {p q : MvPolynomial (Fin n) K} (hp : bssEvalFn p ∈ S) (hq : bssEvalFn q ∈ S) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
      {bssEvalFn (p * q)} 1 := by
  rw [bssEvalFn_mul]
  exact Synthesis.arith_mul hp hq

private theorem synthesis_bssAdd {n : ℕ}
    {S : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    {p q : MvPolynomial (Fin n) K} (hp : bssEvalFn p ∈ S) (hq : bssEvalFn q ∈ S) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
      {bssEvalFn (p + q)} 1 := by
  rw [bssEvalFn_add]
  exact Synthesis.arith_add hp hq

private theorem synthesis_bssSub {n : ℕ}
    {S : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    {p q : MvPolynomial (Fin n) K}
    (hm1 : bssEvalFn (C (-1 : K)) ∈ S) (hp : bssEvalFn p ∈ S) (hq : bssEvalFn q ∈ S) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
      {bssEvalFn (p - q)} 2 := by
  have hneg : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
      {bssEvalFn (C (-1 : K) * q)} 1 :=
    synthesis_bssMul hm1 hq
  have hadd : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (S ∪ {bssEvalFn (C (-1 : K) * q)}) {bssEvalFn (p + C (-1 : K) * q)} 1 :=
    synthesis_bssAdd (Set.mem_union_left _ hp) (Set.mem_union_right _ rfl)
  refine (hneg.trans hadd).mono Set.Subset.rfl ?_ (by omega)
  intro g hg
  rcases hg with rfl
  simp only [Set.mem_singleton_iff]
  rw [bssEvalFn_sub, bssEvalFn_add, bssEvalFn_mul, bssEvalFn_C]

private theorem synthesis_bssTraceArg {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (a : AlgArg K σ) :
    (bssEvalFn (rename e (a.symRat vals).num) ∈ bssTraceStateSet e vals B Es ∧
      bssEvalFn (rename e (a.symRat vals).den) ∈ bssTraceStateSet e vals B Es) ∨
    ((a.symRat vals).den = 1 ∧
      Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
        (bssTraceStateSet e vals B Es) {bssEvalFn (rename e (a.symRat vals).num)} 1) := by
  cases a with
  | input i =>
    left
    refine ⟨?_, ?_⟩
    · simp only [AlgArg.symRat, rename_X, bssEvalFn_X]
      exact Or.inl (Or.inl (Or.inl ⟨e i, rfl⟩))
    · rw [AlgArg.symRat, map_one, ← C_1]
      exact mem_bssTraceStateSet_one e vals B Es
  | const c =>
    right
    refine ⟨rfl, ?_⟩
    simpa only [AlgArg.symRat, rename_C, bssEvalFn_C] using
      Synthesis.arith_const (constant := C) (n := n) c
  | val j =>
    by_cases hj : j < vals.length
    · left
      have hget : vals.getD j ⟨0, 1⟩ = vals[j] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      have hmem : vals[j] ∈ vals := List.getElem_mem hj
      rw [AlgArg.symRat, hget]
      exact ⟨mem_bssTraceStateSet_num hmem, mem_bssTraceStateSet_den hmem⟩
    · right
      have hget : vals.getD j ⟨0, 1⟩ = ⟨0, 1⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
      rw [AlgArg.symRat, hget]
      refine ⟨rfl, ?_⟩
      rw [map_zero, ← C_0, bssEvalFn_C]
      exact Synthesis.arith_const (constant := C) (n := n) (0 : K)

theorem synthesis_bssTraceArg_le_one {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (a : AlgArg K σ) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      {bssEvalFn (rename e (a.symRat vals).num), bssEvalFn (rename e (a.symRat vals).den)} 1 := by
  rcases synthesis_bssTraceArg e vals B Es a with ⟨hn, hd⟩ | ⟨hd1, hsyn⟩
  · exact (Synthesis.of_subset (by rintro g (rfl | rfl) <;> assumption)).mono
      Set.Subset.rfl Set.Subset.rfl (Nat.zero_le 1)
  · have hdmem : bssEvalFn (rename e (a.symRat vals).den) ∈ bssTraceStateSet e vals B Es := by
      rw [hd1, map_one, ← C_1]
      exact mem_bssTraceStateSet_one e vals B Es
    refine (hsyn.union (Synthesis.of_mem hdmem)).mono Set.Subset.rfl ?_ (by omega)
    rintro g (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem bssTraceStateSet_append_subset {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (fr : SymRat K σ) (B : MvPolynomial σ K)
    (Es : List (MvPolynomial σ K)) :
    bssTraceStateSet e (vals ++ [fr]) B Es ⊆
      bssTraceStateSet e vals B Es ∪
        {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} := by
  rintro g (((h | h) | ⟨q, hq, hq'⟩) | h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (Or.inl (Or.inr ⟨q, hq, hq'⟩))
    · rw [List.mem_singleton.mp hq] at hq'
      exact Or.inr hq'
  · exact Or.inl (Or.inr h)

private theorem bssTraceStateSet_cons_Es_subset {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (B E : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    bssTraceStateSet e vals B (E :: Es) ⊆
      bssTraceStateSet e vals B Es ∪ {bssEvalFn (rename e E)} := by
  rintro g (((h | h) | h) | ⟨E', hE', rfl⟩)
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · rcases List.mem_cons.mp hE' with rfl | hE'
    · exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨E', hE', rfl⟩)

private theorem bssTraceStateSet_update_B_subset {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (B B' : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    bssTraceStateSet e vals B' Es ⊆
      bssTraceStateSet e vals B Es ∪ {bssEvalFn (rename e B')} := by
  rintro g (((h | h) | h) | h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · rcases h with rfl | rfl | rfl
    · exact Or.inl (mem_bssTraceStateSet_one e vals B Es)
    · exact Or.inl (mem_bssTraceStateSet_neg_one e vals B Es)
    · exact Or.inr rfl
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)

private theorem bssTraceStateSet_append_update_B_subset {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (fr : SymRat K σ) (B B' : MvPolynomial σ K)
    (Es : List (MvPolynomial σ K)) :
    bssTraceStateSet e (vals ++ [fr]) B' Es ⊆
      bssTraceStateSet e vals B Es ∪
        {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den), bssEvalFn (rename e B')} := by
  intro g hg
  rcases bssTraceStateSet_append_subset e vals fr B' Es hg with h | h
  · rcases bssTraceStateSet_update_B_subset e vals B B' Es h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inr h'))
  · rcases h with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

private theorem synthesis_bssTraceStep_linear {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (a b : AlgArg K σ)
    (op₁ : MvPolynomial σ K → MvPolynomial σ K → MvPolynomial σ K)
    (op₂ : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K → MvPolynomial (Fin n) K)
    (hop : ∀ p q, rename e (op₁ p q) = op₂ (rename e p) (rename e q))
    (k : ℕ) (hk : k ≤ 2)
    (hcomb : ∀ {S} {p q : MvPolynomial (Fin n) K},
      bssEvalFn (C (-1 : K)) ∈ S → bssEvalFn p ∈ S → bssEvalFn q ∈ S →
      Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
        {bssEvalFn (op₂ p q)} k) :
    let fa := a.symRat vals
    let fb := b.symRat vals
    let fr : SymRat K σ := ⟨op₁ (fa.num * fb.den) (fb.num * fa.den), fa.den * fb.den⟩
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es) (bssTraceStateSet e (vals ++ [fr]) B Es) 5 := by
  intro fa fb fr
  have hm1 : bssEvalFn (C (-1 : K)) ∈ bssTraceStateSet e vals B Es :=
    mem_bssTraceStateSet_neg_one e vals B Es
  have hfr : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} 5 := by
    have hnum_eq : rename e fr.num =
        op₂ (rename e fa.num * rename e fb.den) (rename e fb.num * rename e fa.den) := by
      simp only [fr, hop, map_mul]
    have hden_eq : rename e fr.den = rename e fa.den * rename e fb.den := by
      simp only [fr, map_mul]
    have hjoin : ∀ {c₁ c₂ : ℕ},
        Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
          (bssTraceStateSet e vals B Es) {bssEvalFn (rename e fr.num)} c₁ →
        Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
          (bssTraceStateSet e vals B Es) {bssEvalFn (rename e fr.den)} c₂ →
        c₁ + c₂ ≤ 5 →
        Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
          (bssTraceStateSet e vals B Es)
          {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} 5 :=
      fun hn hd hle => (hn.union hd).mono Set.Subset.rfl (fun _ h => h.imp id id) hle
    rcases synthesis_bssTraceArg e vals B Es a with ⟨han, had⟩ | ⟨had1, hasyn⟩ <;>
    rcases synthesis_bssTraceArg e vals B Es b with ⟨hbn, hbd⟩ | ⟨hbd1, hbsyn⟩
    · exact hjoin
        (hnum_eq.symm ▸ ((synthesis_bssMul han hbd).union (synthesis_bssMul hbn had)).trans
          (hcomb (Set.mem_union_left _ hm1) (Set.mem_union_right _ (Or.inl rfl))
            (Set.mem_union_right _ (Or.inr rfl))))
        (hden_eq.symm ▸ synthesis_bssMul had hbd) (by omega)
    · exact hjoin
        (by rw [hnum_eq, hbd1, map_one, mul_one]
            exact hbsyn.trans ((synthesis_bssMul (Set.mem_union_right _ rfl)
              (Set.mem_union_left _ had)).trans (hcomb
                (Set.mem_union_left _ (Set.mem_union_left _ hm1))
                (Set.mem_union_left _ (Set.mem_union_left _ han))
                (Set.mem_union_right _ rfl))))
        (by rw [hden_eq, hbd1, map_one, mul_one]; exact Synthesis.of_mem had) (by omega)
    · exact hjoin
        (by rw [hnum_eq, had1, map_one, mul_one]
            exact hasyn.trans ((synthesis_bssMul (Set.mem_union_right _ rfl)
              (Set.mem_union_left _ hbd)).trans (hcomb
                (Set.mem_union_left _ (Set.mem_union_left _ hm1))
                (Set.mem_union_right _ rfl)
                (Set.mem_union_left _ (Set.mem_union_left _ hbn)))))
        (by rw [hden_eq, had1, map_one, one_mul]; exact Synthesis.of_mem hbd) (by omega)
    · exact hjoin
        (by rw [hnum_eq, had1, hbd1, map_one, mul_one, mul_one]
            exact (hasyn.union hbsyn).trans (hcomb (Set.mem_union_left _ hm1)
              (Set.mem_union_right _ (Or.inl rfl)) (Set.mem_union_right _ (Or.inr rfl))))
        (by rw [hden_eq, had1, hbd1, map_one, mul_one, ← C_1]
            exact Synthesis.of_mem (mem_bssTraceStateSet_one e vals B Es)) (by omega)
  exact ((Synthesis.of_subset Set.Subset.rfl).union hfr).mono Set.Subset.rfl
    (bssTraceStateSet_append_subset e vals fr B Es) (by omega)

private theorem synthesis_bssTracePair_mul {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (a b : AlgArg K σ) (isDiv : Bool) :
    let fa := a.symRat vals
    let fb := b.symRat vals
    let fr := (if isDiv then AlgOp.div else AlgOp.mul).symRat fa fb
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} 4 := by
  intro fa fb fr
  have hargs := (synthesis_bssTraceArg_le_one e vals B Es a).union
    (synthesis_bssTraceArg_le_one e vals B Es b)
  let S' := bssTraceStateSet e vals B Es ∪
    ({bssEvalFn (rename e fa.num), bssEvalFn (rename e fa.den)} ∪
      {bssEvalFn (rename e fb.num), bssEvalFn (rename e fb.den)})
  have ha_num : bssEvalFn (rename e fa.num) ∈ S' := Set.mem_union_right _ (Or.inl (Or.inl rfl))
  have ha_den : bssEvalFn (rename e fa.den) ∈ S' := Set.mem_union_right _ (Or.inl (Or.inr rfl))
  have hb_num : bssEvalFn (rename e fb.num) ∈ S' := Set.mem_union_right _ (Or.inr (Or.inl rfl))
  have hb_den : bssEvalFn (rename e fb.den) ∈ S' := Set.mem_union_right _ (Or.inr (Or.inr rfl))
  have hmulPair {p₁ q₁ p₂ q₂ : MvPolynomial σ K}
      (hp₁ : bssEvalFn (rename e p₁) ∈ S') (hq₁ : bssEvalFn (rename e q₁) ∈ S')
      (hp₂ : bssEvalFn (rename e p₂) ∈ S') (hq₂ : bssEvalFn (rename e q₂) ∈ S')
      (hnum : fr.num = p₁ * q₁) (hden : fr.den = p₂ * q₂) :
      Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S'
        {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} 2 := by
    refine ((synthesis_bssMul hp₁ hq₁).union (synthesis_bssMul hp₂ hq₂)).mono
      Set.Subset.rfl ?_ le_rfl
    rintro g (rfl | rfl)
    · exact Or.inl (by simp [hnum, map_mul])
    · exact Or.inr (by simp [hden, map_mul])
  have hpair : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S'
      {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} 2 := by
    cases isDiv with
    | false => exact hmulPair ha_num hb_num ha_den hb_den rfl rfl
    | true => exact hmulPair ha_num hb_den ha_den hb_num rfl rfl
  exact (hargs.trans hpair).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Synthesize any single `AlgOp` step on `bssTraceStateSet` (leaving `B` and `Es` unchanged) in at
most `5` gates. Reused across `AlgTree` and `OrderedTree`. -/
theorem synthesis_bssTraceStep_op {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (op : AlgOp) (a b : AlgArg K σ) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      (bssTraceStateSet e (vals ++ [op.symRat (a.symRat vals) (b.symRat vals)]) B Es) 5 := by
  cases op with
  | add =>
    exact synthesis_bssTraceStep_linear e vals B Es a b (· + ·) (· + ·)
      (fun p q => map_add (rename e) p q) 1 (by omega) (fun _ hp hq => synthesis_bssAdd hp hq)
  | sub =>
    exact synthesis_bssTraceStep_linear e vals B Es a b (· - ·) (· - ·)
      (fun p q => map_sub (rename e) p q) 2 le_rfl (fun hm1 hp hq => synthesis_bssSub hm1 hp hq)
  | mul =>
    exact ((Synthesis.of_subset Set.Subset.rfl).union
      (synthesis_bssTracePair_mul e vals B Es a b false)).mono Set.Subset.rfl
      (bssTraceStateSet_append_subset e vals _ B Es) (by omega)
  | div =>
    exact ((Synthesis.of_subset Set.Subset.rfl).union
      (synthesis_bssTracePair_mul e vals B Es a b true)).mono Set.Subset.rfl
      (bssTraceStateSet_append_subset e vals _ B Es) (by omega)

/-- Compose one `AlgOp` step on `bssTraceStateSet` with a downstream synthesis continuation
(reused in `OrderedTree`). -/
theorem synthesis_bssTraceCompOp {σ : Type*} {n c : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (op : AlgOp) (a b : AlgArg K σ)
    {T : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    (hnext : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e (SymRat.appendOpStep vals op a b) B Es) T c) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es) T (5 + c) :=
  (synthesis_bssTraceStep_op e vals B Es op a b).trans
    (hnext.mono Set.subset_union_right Set.Subset.rfl le_rfl)

/-- Synthesize one non-vanishing `.div` step together with `B * fb.num` in at most `5` gates. -/
theorem synthesis_bssTraceStep_div_guard {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (a b : AlgArg K σ) :
    let fa := a.symRat vals
    let fb := b.symRat vals
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      (bssTraceStateSet e (vals ++ [AlgOp.div.symRat fa fb]) (B * fb.num) Es) 5 := by
  intro fa fb
  set fr := AlgOp.div.symRat fa fb
  let S' := bssTraceStateSet e vals B Es ∪
    ({bssEvalFn (rename e fa.num), bssEvalFn (rename e fa.den)} ∪
      {bssEvalFn (rename e fb.num), bssEvalFn (rename e fb.den)})
  have hB' : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S'
      {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den),
        bssEvalFn (rename e (B * fb.num))} 3 := by
    have hm1 := synthesis_bssMul (K := K) (S := S') (Set.mem_union_right _ (Or.inl (Or.inl rfl)))
      (Set.mem_union_right _ (Or.inr (Or.inr rfl)))
    have hm2 := synthesis_bssMul (K := K) (S := S') (Set.mem_union_right _ (Or.inl (Or.inr rfl)))
      (Set.mem_union_right _ (Or.inr (Or.inl rfl)))
    have hm3 := synthesis_bssMul (K := K) (S := S')
      (Set.mem_union_left _ (mem_bssTraceStateSet_B e vals B Es))
      (Set.mem_union_right _ (Or.inr (Or.inl rfl)))
    refine ((hm1.union hm2).union hm3).mono Set.Subset.rfl ?_ (by omega)
    rintro g (rfl | rfl | rfl)
    · exact Or.inl (Or.inl (by simp [fr, AlgOp.symRat, map_mul]))
    · exact Or.inl (Or.inr (by simp [fr, AlgOp.symRat, map_mul]))
    · exact Or.inr (by simp [map_mul])
  have hnew := ((synthesis_bssTraceArg_le_one e vals B Es a).union
    (synthesis_bssTraceArg_le_one e vals B Es b)).trans hB'
  exact ((Synthesis.of_subset Set.Subset.rfl).union hnew).mono Set.Subset.rfl
    (bssTraceStateSet_append_update_B_subset e vals fr B (B * fb.num) Es) (by omega)

/-- Record a tested numerator `(v.symRat vals).num` into `Es` in at most `1` gate. -/
theorem synthesis_bssTraceStep_cons_Es {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (v : AlgArg K σ) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      (bssTraceStateSet e vals B ((v.symRat vals).num :: Es)) 1 := by
  have hv : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es) {bssEvalFn (rename e (v.symRat vals).num)} 1 :=
    (synthesis_bssTraceArg_le_one e vals B Es v).mono Set.Subset.rfl
      (Set.singleton_subset_iff.mpr (Or.inl rfl)) le_rfl
  exact ((Synthesis.of_subset Set.Subset.rfl).union hv).mono Set.Subset.rfl
    (bssTraceStateSet_cons_Es_subset e vals B (v.symRat vals).num Es) (by omega)

/-- Multiply a tested numerator `(v.symRat vals).num` into the guard `B` in at most `2` gates. -/
theorem synthesis_bssTraceStep_update_B {σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (vals : List (SymRat K σ)) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (v : AlgArg K σ) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      (bssTraceStateSet e vals (B * (v.symRat vals).num) Es) 2 := by
  have hv := synthesis_bssTraceArg_le_one e vals B Es v
  have hmul : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es ∪
        {bssEvalFn (rename e (v.symRat vals).num), bssEvalFn (rename e (v.symRat vals).den)})
      {bssEvalFn (rename e (B * (v.symRat vals).num))} 1 := by
    simp only [map_mul]
    exact synthesis_bssMul (Set.mem_union_left _ (mem_bssTraceStateSet_B e vals B Es))
      (Set.mem_union_right _ (Or.inl rfl))
  have hB' : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es) {bssEvalFn (rename e (B * (v.symRat vals).num))} 2 :=
    (hv.trans hmul).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  exact ((Synthesis.of_subset Set.Subset.rfl).union hB').mono Set.Subset.rfl
    (bssTraceStateSet_update_B_subset e vals B (B * (v.symRat vals).num) Es) (by omega)

/-- Convert a `Synthesis` of `{bssEvalFn P}` from `inputs n` directly into `HasCircuit P cost`. -/
theorem hasCircuit_of_synthesis_bssEvalFn {n : ℕ} {P : MvPolynomial (Fin n) K} {cost : ℕ}
    (hsyn : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (inputs n) {bssEvalFn P} cost) :
    HasCircuit P cost := by
  obtain ⟨c, hc, hsize⟩ := hsyn.exists_circuit_polynomial
  exact ⟨c, by simpa only [bssEvalFn, aeval_X_left_apply] using hc, hsize⟩

/-- Extract `HasCircuit` bounds for numerator and denominator of `a.symRat vals` given a synthesis
of `bssTraceStateSet (Equiv.refl (Fin n)) vals B Es` in `cost` gates. -/
theorem hasCircuit_symRat_of_synthesis_traceStateSet {n : ℕ}
    {vals : List (SymRat K (Fin n))} {B : MvPolynomial (Fin n) K}
    {Es : List (MvPolynomial (Fin n) K)} {cost : ℕ}
    (hsyn : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) (inputs n)
      (bssTraceStateSet (Equiv.refl (Fin n)) vals B Es) cost)
    (a : AlgArg K (Fin n)) :
    HasCircuit (a.symRat vals).num (cost + 1) ∧ HasCircuit (a.symRat vals).den (cost + 1) := by
  have harg := synthesis_bssTraceArg_le_one (Equiv.refl (Fin n)) vals B Es a
  have hfull := hsyn.trans (harg.mono Set.subset_union_right Set.Subset.rfl le_rfl)
  have hextract {p : MvPolynomial (Fin n) K}
      (hp : bssEvalFn (rename (Equiv.refl (Fin n)) p) ∈
        ({bssEvalFn (rename (Equiv.refl (Fin n)) (a.symRat vals).num),
          bssEvalFn (rename (Equiv.refl (Fin n)) (a.symRat vals).den)} : Set _)) :
      HasCircuit p (cost + 1) := by
    have h := hfull.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr hp) le_rfl
    exact hasCircuit_of_synthesis_bssEvalFn
      (by simpa only [Equiv.coe_refl, MvPolynomial.rename_id, AlgHom.id_apply] using h)
  exact ⟨hextract (Or.inl rfl), hextract (Or.inr rfl)⟩

/-- Extract a `HasCircuit` bound for any `E ∈ Es` from a synthesis of
`bssTraceStateSet (Equiv.refl (Fin n)) vals B Es`. -/
theorem hasCircuit_zeroTest_of_synthesis_traceStateSet {n : ℕ}
    {vals : List (SymRat K (Fin n))} {B : MvPolynomial (Fin n) K}
    {Es : List (MvPolynomial (Fin n) K)} {cost : ℕ}
    (hsyn : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) (inputs n)
      (bssTraceStateSet (Equiv.refl (Fin n)) vals B Es) cost)
    {E : MvPolynomial (Fin n) K} (hE : E ∈ Es) :
    HasCircuit E cost := by
  have h := hsyn.mono Set.Subset.rfl
    (Set.singleton_subset_iff.mpr (mem_bssTraceStateSet_zeroTest hE)) le_rfl
  exact hasCircuit_of_synthesis_bssEvalFn
    (by simpa only [Equiv.coe_refl, MvPolynomial.rename_id, AlgHom.id_apply] using h)

end RatSynthesis

/-! ### Section 3: Unified symbolic trace modulo a prime predicate `P` and rational extraction -/

/-- Result of tracing an equality-branching `AlgTree` symbolically modulo a polynomial vanishing
predicate `P` (including `AlgTree.genericTrace` at `P p := p = 0`). -/
structure AlgTraceResult (K : Type u) (σ α : Type*) [CommSemiring K] where
  /-- Leaf outcome reached along the traced path (`none` indicates division by zero modulo `P`). -/
  outcome : Option α
  /-- Symbolic rational fractions computed along the traced path. -/
  vals : List (SymRat K σ)
  /-- Product of all `¬ P` divisor numerators and `no`-branch tested numerators along the path. -/
  denomProd : MvPolynomial σ K
  /-- Numerators satisfying `P` encountered along the path (including the divisor numerator if
  `outcome = none`). -/
  zeroTests : List (MvPolynomial σ K)

/-- Trace an equality-branching `AlgTree` symbolically modulo a predicate `P`: take `yes` at
`.branch .zero` iff `P fv.num`, and abort at `.comp .div` iff `P fb.num`. -/
noncomputable def AlgTree.traceModFrom {K : Type u} [CommRing K] {σ α : Type*}
    (P : MvPolynomial σ K → Prop) (vals : List (SymRat K σ))
    (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    AlgTree K σ α → AlgTraceResult K σ α
  | .leaf out => ⟨some out, vals, B, Es⟩
  | .comp .add a b next =>
      next.traceModFrom P (vals ++ [AlgOp.add.symRat (a.symRat vals) (b.symRat vals)]) B Es
  | .comp .sub a b next =>
      next.traceModFrom P (vals ++ [AlgOp.sub.symRat (a.symRat vals) (b.symRat vals)]) B Es
  | .comp .mul a b next =>
      next.traceModFrom P (vals ++ [AlgOp.mul.symRat (a.symRat vals) (b.symRat vals)]) B Es
  | .comp .div a b next =>
      let fb := b.symRat vals
      @ite _ (P fb.num) (Classical.propDecidable _) ⟨none, vals, B, fb.num :: Es⟩
        (next.traceModFrom P (vals ++ [AlgOp.div.symRat (a.symRat vals) fb]) (B * fb.num) Es)
  | .branch .zero v yes no =>
      let fv := v.symRat vals
      @ite _ (P fv.num) (Classical.propDecidable _)
        (yes.traceModFrom P vals B (fv.num :: Es))
        (no.traceModFrom P vals (B * fv.num) Es)

/-- Trace an equality-branching `AlgTree` from the root modulo a predicate `P`. -/
@[expose] noncomputable def AlgTree.traceMod {K : Type u} [CommRing K] {σ α : Type*}
    (P : MvPolynomial σ K → Prop) (T : AlgTree K σ α) : AlgTraceResult K σ α :=
  T.traceModFrom P [] 1 []

/-- Trace `T` symbolically from the root along its generic path (`P p := p = 0`). -/
@[expose] noncomputable def AlgTree.genericTrace {K : Type u} [CommRing K] {σ α : Type*}
    (T : AlgTree K σ α) : AlgTraceResult K σ α :=
  T.traceMod (· = 0)

section TraceModProps

/-- Unified trace invariants for any prime-like predicate `P` (`¬ P 1` and
`P (p * q) → P p ∨ P q`). -/
theorem AlgTree.traceModFrom_invariants {K : Type u} [CommRing K] {σ α : Type*}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1) (hPmul : ∀ p q, P (p * q) → P p ∨ P q) :
    ∀ (T : AlgTree K σ α) (vals : List (SymRat K σ))
      (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)),
      ¬ P B → (∀ E ∈ Es, P E) → (∀ fr ∈ vals, ¬ P fr.den) →
      let res := T.traceModFrom P vals B Es
      ¬ P res.denomProd ∧ (B ∣ res.denomProd) ∧
      (∀ E ∈ res.zeroTests, P E) ∧ (∀ E ∈ Es, E ∈ res.zeroTests) ∧
      (∀ fr ∈ res.vals, ¬ P fr.den)
  | .leaf _, _, _, _, hB, hEs, hvals => ⟨hB, dvd_refl _, hEs, fun _ h => h, hvals⟩
  | .comp op a b next, vals, B, Es, hB, hEs, hvals => by
      cases op with
      | add | sub | mul =>
        exact AlgTree.traceModFrom_invariants hP1 hPmul next _ B Es hB hEs
          (symRat_nondiv_den_not_P hP1 hPmul hvals _ (by decide) a b)
      | div =>
        classical
        dsimp only [AlgTree.traceModFrom]
        split_ifs with hP
        · refine ⟨hB, dvd_refl _, ?_, fun E hE => List.mem_cons_of_mem _ hE, hvals⟩
          intro E hE
          rcases List.mem_cons.mp hE with rfl | hE'
          · exact hP
          · exact hEs E hE'
        · have hB' : ¬ P (B * (b.symRat vals).num) := fun h => (hPmul _ _ h).elim hB hP
          have hvals' : ∀ fr ∈ vals ++ [AlgOp.div.symRat (a.symRat vals) (b.symRat vals)],
              ¬ P fr.den := fun fr hfr => by
            rcases List.mem_append.mp hfr with hfr | hfr
            · exact hvals fr hfr
            · rw [List.mem_singleton.mp hfr]
              intro h
              exact (hPmul _ _ h).elim (algArg_symRat_den_not_P hP1 hvals a) hP
          obtain ⟨h1, h2, h3, h4, h5⟩ := AlgTree.traceModFrom_invariants hP1 hPmul next _
            (B * (b.symRat vals).num) Es hB' hEs hvals'
          exact ⟨h1, dvd_trans (dvd_mul_right B _) h2, h3, h4, h5⟩
  | .branch .zero v yes no, vals, B, Es, hB, hEs, hvals => by
      classical
      dsimp only [AlgTree.traceModFrom]
      split_ifs with hP
      · have hEs' : ∀ E ∈ (v.symRat vals).num :: Es, P E := by
          intro E hE
          rcases List.mem_cons.mp hE with rfl | hE'
          · exact hP
          · exact hEs E hE'
        obtain ⟨h1, h2, h3, h4, h5⟩ := AlgTree.traceModFrom_invariants hP1 hPmul yes vals B
          ((v.symRat vals).num :: Es) hB hEs' hvals
        exact ⟨h1, h2, h3, fun E hE => h4 E (List.mem_cons_of_mem _ hE), h5⟩
      · have hB' : ¬ P (B * (v.symRat vals).num) := fun h => (hPmul _ _ h).elim hB hP
        obtain ⟨h1, h2, h3, h4, h5⟩ := AlgTree.traceModFrom_invariants hP1 hPmul no vals
          (B * (v.symRat vals).num) Es hB' hEs hvals
        exact ⟨h1, dvd_trans (dvd_mul_right B _) h2, h3, h4, h5⟩

/-- Root-level trace invariants for `T.traceMod P`. -/
theorem AlgTree.traceMod_invariants {K : Type u} [CommRing K] {σ α : Type*}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1) (hPmul : ∀ p q, P (p * q) → P p ∨ P q)
    (T : AlgTree K σ α) :
    let res := T.traceMod P
    ¬ P res.denomProd ∧ (∀ E ∈ res.zeroTests, P E) ∧ (∀ fr ∈ res.vals, ¬ P fr.den) := by
  have h := AlgTree.traceModFrom_invariants hP1 hPmul T [] 1 [] hP1
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
  exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩

/-- Unified semantic soundness of `traceModFrom`: at any point `x` avoiding `res.denomProd = 0`
and satisfying all `E ∈ res.zeroTests`, concrete execution matches the symbolic trace. -/
theorem AlgTree.traceModFrom_sound {K : Type u} [Field K] {σ α : Type*}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1) (hPmul : ∀ p q, P (p * q) → P p ∨ P q) :
    ∀ (T : AlgTree K σ α) (vals : List (SymRat K σ)) (cvals : List K)
      (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) (x : σ → K),
      ¬ P B → (∀ E ∈ Es, P E) → (∀ fr ∈ vals, ¬ P fr.den) →
      RatValsMatch x vals cvals →
      let res := T.traceModFrom P vals B Es
      MvPolynomial.eval x res.denomProd ≠ 0 →
      (∀ E ∈ res.zeroTests, MvPolynomial.eval x E = 0) →
      match res.outcome with
      | none => T.runFrom x cvals = none
      | some out => ∃ cvals', T.runFrom x cvals = some (out, cvals') ∧
          RatValsMatch x res.vals cvals'
  | .leaf out, _, cvals, _, _, _, _, _, _, hm, _, _ => ⟨cvals, AlgTree.runFrom_leaf .., hm⟩
  | .comp op a b next, vals, cvals, B, Es, x, hB, hEs, hvals, hm, hden, hzero => by
      cases op with
      | add | sub | mul =>
        rw [AlgTree.runFrom]
        exact AlgTree.traceModFrom_sound hP1 hPmul next _ _ B Es x hB hEs
          (symRat_nondiv_den_not_P hP1 hPmul hvals _ (by decide) a b)
          (ratValsMatch_step_nondiv hm _ (by decide) a b) hden hzero
      | div =>
        classical
        dsimp only [AlgTree.traceModFrom] at hden hzero ⊢
        rw [AlgTree.runFrom_comp_div]
        by_cases hP : P (b.symRat vals).num
        · simp only [hP, ↓reduceIte] at hden hzero ⊢
          have hb0 : MvPolynomial.eval x (b.symRat vals).num = 0 := hzero _ (List.mem_cons_self ..)
          have hbeval : b.eval x cvals = 0 := by
            rw [(eval_algArg_of_ratValsMatch hm b).2, hb0, zero_div]
          simp only [hbeval, ↓reduceIte]
        · simp only [hP, ↓reduceIte] at hden hzero ⊢
          have hB' : ¬ P (B * (b.symRat vals).num) := fun h => (hPmul _ _ h).elim hB hP
          have hvals' : ∀ fr ∈ vals ++ [AlgOp.div.symRat (a.symRat vals) (b.symRat vals)],
              ¬ P fr.den := fun fr hfr => (List.mem_append.mp hfr).elim (hvals fr) fun h => by
            rw [List.mem_singleton.mp h]; exact fun hp =>
              (hPmul _ _ hp).elim (algArg_symRat_den_not_P hP1 hvals a) hP
          have hdvd := (AlgTree.traceModFrom_invariants hP1 hPmul next _
            (B * (b.symRat vals).num) Es hB' hEs hvals').2.1
          have hbnum : MvPolynomial.eval x (b.symRat vals).num ≠ 0 :=
            right_ne_zero_of_mul fun hz => by
              rcases hdvd with ⟨q, hq⟩
              exact hden (by rw [hq, map_mul, map_mul, hz, zero_mul])
          obtain ⟨hbeval_ne, hm'⟩ := ratValsMatch_step_div hm a b hbnum
          simp only [hbeval_ne, ↓reduceIte]
          exact AlgTree.traceModFrom_sound hP1 hPmul next _ _ (B * (b.symRat vals).num) Es x
            hB' hEs hvals' hm' hden hzero
  | .branch .zero v yes no, vals, cvals, B, Es, x, hB, hEs, hvals, hm, hden, hzero => by
      classical
      dsimp only [AlgTree.traceModFrom] at hden hzero ⊢
      rw [AlgTree.runFrom_branch]
      simp only [branchPred_zero]
      by_cases hP : P (v.symRat vals).num
      · simp only [hP, ↓reduceIte] at hden hzero ⊢
        have hEs' : ∀ E ∈ (v.symRat vals).num :: Es, P E :=
          fun E hE => (List.mem_cons.mp hE).elim (· ▸ hP) (hEs E)
        have hmem := (AlgTree.traceModFrom_invariants hP1 hPmul yes vals B
          ((v.symRat vals).num :: Es) hB hEs' hvals).2.2.2.1 _ (List.mem_cons_self ..)
        have hveval : v.eval x cvals = 0 := by
          rw [(eval_algArg_of_ratValsMatch hm v).2, hzero _ hmem, zero_div]
        simp only [hveval, ↓reduceIte]
        exact AlgTree.traceModFrom_sound hP1 hPmul yes vals cvals B ((v.symRat vals).num :: Es) x
          hB hEs' hvals hm hden hzero
      · simp only [hP, ↓reduceIte] at hden hzero ⊢
        have hB' : ¬ P (B * (v.symRat vals).num) := fun h => (hPmul _ _ h).elim hB hP
        have hdvd := (AlgTree.traceModFrom_invariants hP1 hPmul no vals
          (B * (v.symRat vals).num) Es hB' hEs hvals).2.1
        have hvnum : MvPolynomial.eval x (v.symRat vals).num ≠ 0 :=
          right_ne_zero_of_mul fun hz => by
            rcases hdvd with ⟨q, hq⟩
            exact hden (by rw [hq, map_mul, map_mul, hz, zero_mul])
        have hveval_ne : v.eval x cvals ≠ 0 := by
          rw [(eval_algArg_of_ratValsMatch hm v).2]
          exact div_ne_zero hvnum (eval_algArg_of_ratValsMatch hm v).1
        simp only [hveval_ne, ↓reduceIte]
        exact AlgTree.traceModFrom_sound hP1 hPmul no vals cvals (B * (v.symRat vals).num) Es x
          hB' hEs hvals hm hden hzero

/-- Root-level evaluation soundness of `T.traceMod P`. -/
theorem AlgTree.traceMod_eval_sound {K : Type u} [Field K] {σ α : Type*}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1) (hPmul : ∀ p q, P (p * q) → P p ∨ P q)
    (T : AlgTree K σ α) (x : σ → K)
    (hden : MvPolynomial.eval x (T.traceMod P).denomProd ≠ 0)
    (hzero : ∀ E ∈ (T.traceMod P).zeroTests, MvPolynomial.eval x E = 0) :
    T.eval x = (T.traceMod P).outcome := by
  have hs := AlgTree.traceModFrom_sound hP1 hPmul T [] [] 1 [] x hP1
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
    (ratValsMatch_nil x) hden hzero
  cases hout : (T.traceMod P).outcome with
  | none =>
    rw [show T.traceModFrom P [] 1 [] = T.traceMod P from rfl, hout] at hs
    simp only [AlgTree.eval, AlgTree.evalFrom, hs, Option.map_none]
  | some out =>
    rw [show T.traceModFrom P [] 1 [] = T.traceMod P from rfl, hout] at hs
    rcases hs with ⟨cvals', hrun, _⟩
    simp only [AlgTree.eval, AlgTree.evalFrom, hrun, Option.map_some]

/-- Unified simultaneous circuit synthesis bound along `traceModFrom`: the synthesis cost plus
`3` times the number of new zero-tests is at most `5 * T.depth`. -/
theorem AlgTree.synthesis_traceModFrom {K : Type u} [CommRing K] {σ α : Type*} {n : ℕ}
    (e : σ ≃ Fin n) (P : MvPolynomial σ K → Prop) :
    ∀ (T : AlgTree K σ α) (vals : List (SymRat K σ))
      (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)),
      let res := T.traceModFrom P vals B Es
      Es.length ≤ res.zeroTests.length ∧
      ∃ cost : ℕ, cost + 3 * (res.zeroTests.length - Es.length) ≤ 5 * T.depth ∧
        Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
          (bssTraceStateSet e vals B Es)
          (bssTraceStateSet e res.vals res.denomProd res.zeroTests) cost
  | .leaf _, _, _, _ =>
      ⟨le_rfl, 0, by dsimp only [AlgTree.traceModFrom]; simp [AlgTree.depth],
        Synthesis.of_subset Set.Subset.rfl⟩
  | .comp op a b next, vals, B, Es => by
      cases op with
      | add | sub | mul =>
        obtain ⟨hlen, cost, hcost, hsyn⟩ := AlgTree.synthesis_traceModFrom e P next _ B Es
        refine ⟨hlen, 5 + cost, by dsimp only [AlgTree.traceModFrom, AlgTree.depth]; omega,
          (synthesis_bssTraceStep_op e vals B Es _ a b).trans
            (hsyn.mono Set.subset_union_right Set.Subset.rfl le_rfl)⟩
      | div =>
        classical
        dsimp only [AlgTree.traceModFrom]
        split_ifs with hP
        · refine ⟨Nat.le_succ _, 1, by simp only [AlgTree.depth, List.length_cons]; omega,
            synthesis_bssTraceStep_cons_Es e vals B Es b⟩
        · obtain ⟨hlen, cost, hcost, hsyn⟩ :=
            AlgTree.synthesis_traceModFrom e P next _ (B * (b.symRat vals).num) Es
          refine ⟨hlen, 5 + cost, by simp only [AlgTree.depth]; omega,
            (synthesis_bssTraceStep_div_guard e vals B Es a b).trans
              (hsyn.mono Set.subset_union_right Set.Subset.rfl le_rfl)⟩
  | .branch .zero v yes no, vals, B, Es => by
      classical
      dsimp only [AlgTree.traceModFrom]
      split_ifs with hP
      · obtain ⟨hlen, cost, hcost, hsyn⟩ :=
          AlgTree.synthesis_traceModFrom e P yes vals B ((v.symRat vals).num :: Es)
        simp only [List.length_cons] at hlen hcost
        refine ⟨by omega, 1 + cost, by simp only [AlgTree.depth]; omega,
          (synthesis_bssTraceStep_cons_Es e vals B Es v).trans
            (hsyn.mono Set.subset_union_right Set.Subset.rfl le_rfl)⟩
      · obtain ⟨hlen, cost, hcost, hsyn⟩ :=
          AlgTree.synthesis_traceModFrom e P no vals (B * (v.symRat vals).num) Es
        refine ⟨hlen, 2 + cost, by simp only [AlgTree.depth]; omega,
          (synthesis_bssTraceStep_update_B e vals B Es v).trans
            (hsyn.mono Set.subset_union_right Set.Subset.rfl le_rfl)⟩

/-- Single non-division `.comp` step for division-free total-degree invariants on `vals` and `Es`:
preserves denominator `1` and advances the exponent `k` by `1` iff `op = .mul`. -/
theorem divFree_symRat_step_op {K : Type u} [CommRing K] {σ : Type*}
    {vals : List (SymRat K σ)} {Es : List (MvPolynomial σ K)} {k : ℕ}
    (hvals : ∀ fr ∈ vals, fr.den = 1 ∧ fr.num.totalDegree ≤ 2 ^ k)
    (hEs : ∀ E ∈ Es, E.totalDegree ≤ 2 ^ k)
    {op : AlgOp} (hndiv : op ≠ .div) (a b : AlgArg K σ) :
    (∀ fr ∈ vals ++ [op.symRat (a.symRat vals) (b.symRat vals)],
      fr.den = 1 ∧ fr.num.totalDegree ≤ 2 ^ (if op = .mul then k + 1 else k)) ∧
    (∀ E ∈ Es, E.totalDegree ≤ 2 ^ (if op = .mul then k + 1 else k)) := by
  cases op with
  | add => exact ⟨divFree_symRat_step_add_sub hvals .add (Or.inl rfl) a b, hEs⟩
  | sub => exact ⟨divFree_symRat_step_add_sub hvals .sub (Or.inr rfl) a b, hEs⟩
  | mul =>
    have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
    exact ⟨divFree_symRat_step_mul hvals a b, fun E hE => (hEs E hE).trans hle⟩
  | div => exact absurd rfl hndiv

/-- Shared `.comp` induction step for division-free total-degree bounds across equality- and
order-branching traces. -/
theorem AlgTree.divFree_comp_degree_bound {K : Type u} [CommRing K] {σ α : Type*} {β : Type}
    {op : AlgOp} {a b : AlgArg K σ} {next : AlgTree K σ α β}
    {vals : List (SymRat K σ)} {Es : List (MvPolynomial σ K)} {k : ℕ} {E : MvPolynomial σ K}
    (hndiv : op ≠ .div)
    (hvals : ∀ fr ∈ vals, fr.den = 1 ∧ fr.num.totalDegree ≤ 2 ^ k)
    (hEs : ∀ E' ∈ Es, E'.totalDegree ≤ 2 ^ k)
    (hrec : (∀ fr ∈ SymRat.appendOpStep vals op a b,
        fr.den = 1 ∧ fr.num.totalDegree ≤ 2 ^ (if op = .mul then k + 1 else k)) →
      (∀ E' ∈ Es, E'.totalDegree ≤ 2 ^ (if op = .mul then k + 1 else k)) →
      E.totalDegree ≤ 2 ^ ((if op = .mul then k + 1 else k) + next.mulDepth)) :
    E.totalDegree ≤ 2 ^ (k + (AlgTree.comp op a b next).mulDepth) := by
  obtain ⟨hv', hEs'⟩ := divFree_symRat_step_op hvals hEs hndiv a b
  have hpow : (if op = .mul then k + 1 else k) + next.mulDepth =
      k + (AlgTree.comp op a b next).mulDepth := by
    cases op with
    | add | sub => simp [AlgTree.mulDepth]
    | mul =>
      simp only [↓reduceIte, AlgTree.mulDepth]
      omega
    | div => exact absurd rfl hndiv
  rw [← hpow]
  exact hrec hv' hEs'

/-- Shared `.branch` degree monotonicity helper for division-free symbolic traces: lifts a
`2 ^ (k + child.mulDepth)` bound from either branch child to the parent `.branch` node. -/
theorem AlgTree.divFree_branch_le {K : Type u} [CommRing K] {σ α : Type*} {β : Type}
    {kind : β} {v : AlgArg K σ} {yes no : AlgTree K σ α β} {k : ℕ} {E : MvPolynomial σ K}
    (h : E.totalDegree ≤ 2 ^ (k + yes.mulDepth) ∨ E.totalDegree ≤ 2 ^ (k + no.mulDepth)) :
    E.totalDegree ≤ 2 ^ (k + (AlgTree.branch kind v yes no).mulDepth) := by
  refine h.elim ?_ ?_ <;> intro hE
  · exact hE.trans (Nat.pow_le_pow_right (by decide) (by simp only [AlgTree.mulDepth]; omega))
  · exact hE.trans (Nat.pow_le_pow_right (by decide) (by simp only [AlgTree.mulDepth]; omega))

/-- Appending the symbolic numerator of an argument preserves a `2 ^ k` total-degree invariant. -/
theorem AlgTree.divFree_zeroTests_cons {K : Type u} [CommRing K] {σ : Type*}
    {vals : List (SymRat K σ)} {Es : List (MvPolynomial σ K)} {k : ℕ}
    (hvals : ∀ fr ∈ vals, fr.den = 1 ∧ fr.num.totalDegree ≤ 2 ^ k)
    (hEs : ∀ E' ∈ Es, E'.totalDegree ≤ 2 ^ k) (v : AlgArg K σ) :
    ∀ E' ∈ (v.symRat vals).num :: Es, E'.totalDegree ≤ 2 ^ k :=
  fun E' hE' => (List.mem_cons.mp hE').elim (· ▸ (divFree_symRat_arg hvals v).2) (hEs E')

/-- Division-free total-degree bound on all `zeroTests` of `T.traceModFrom P`. -/
theorem AlgTree.traceModFrom_divFree_totalDegree_le {K : Type u} [CommRing K] {σ α : Type*}
    (P : MvPolynomial σ K → Prop) :
    ∀ (T : AlgTree K σ α) (vals : List (SymRat K σ))
      (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) (k : ℕ),
      T.IsDivFree →
      (∀ fr ∈ vals, fr.den = 1 ∧ fr.num.totalDegree ≤ 2 ^ k) →
      (∀ E ∈ Es, E.totalDegree ≤ 2 ^ k) →
      ∀ E ∈ (T.traceModFrom P vals B Es).zeroTests, E.totalDegree ≤ 2 ^ (k + T.mulDepth)
  | .leaf _, _, _, _, _, _, _, hEs, E, hE =>
      (hEs E hE).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  | .comp op a b next, vals, B, Es, k, ⟨hndiv, hnext⟩, hvals, hEs, E, hE =>
      AlgTree.divFree_comp_degree_bound (op := op) (a := a) (b := b) (next := next) hndiv hvals hEs
        fun hv' hEs' => by
          cases op with
          | add | sub | mul =>
            exact AlgTree.traceModFrom_divFree_totalDegree_le P next _ B Es _ hnext hv' hEs' E hE
          | div => exact absurd rfl hndiv
  | .branch .zero v yes no, vals, B, Es, k, ⟨hy, hn⟩, hvals, hEs, E, hE => by
      classical
      dsimp only [AlgTree.traceModFrom] at hE
      split_ifs at hE with hP
      · exact AlgTree.divFree_branch_le <| Or.inl <|
          AlgTree.traceModFrom_divFree_totalDegree_le P yes vals B _ k hy hvals
            (AlgTree.divFree_zeroTests_cons hvals hEs v) E hE
      · exact AlgTree.divFree_branch_le <| Or.inr <|
          AlgTree.traceModFrom_divFree_totalDegree_le P no vals _ Es k hn hvals hEs E hE

private theorem totalDegree_symRat_arg_le {K : Type u} [CommSemiring K] {σ : Type*}
    {vals : List (SymRat K σ)} {M : ℕ} (hM : 1 ≤ M)
    (hvals : ∀ fr ∈ vals, fr.num.totalDegree ≤ M ∧ fr.den.totalDegree ≤ M)
    (a : AlgArg K σ) :
    (a.symRat vals).num.totalDegree ≤ M ∧ (a.symRat vals).den.totalDegree ≤ M := by
  cases a with
  | input i =>
    simp only [AlgArg.symRat, totalDegree_one, Nat.zero_le, and_true]
    exact (MvPolynomial.totalDegree_X_le i).trans hM
  | const c =>
    simp only [AlgArg.symRat, totalDegree_C, totalDegree_one, Nat.zero_le, and_self]
  | val j =>
    by_cases hj : j < vals.length
    · have hget : vals.getD j ⟨0, 1⟩ = vals[j] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rw [AlgArg.symRat, hget]
      exact hvals _ (List.getElem_mem hj)
    · have hget : vals.getD j ⟨0, 1⟩ = ⟨0, 1⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
      rw [AlgArg.symRat, hget]
      simp only [totalDegree_zero, totalDegree_one, Nat.zero_le, and_self]

private theorem totalDegree_symRat_append_le {K : Type u} [CommRing K] {σ : Type*}
    {vals : List (SymRat K σ)} {k : ℕ}
    (hvals : ∀ fr ∈ vals, fr.num.totalDegree ≤ 2 ^ k ∧ fr.den.totalDegree ≤ 2 ^ k)
    (op : AlgOp) (a b : AlgArg K σ) :
    ∀ fr ∈ vals ++ [op.symRat (a.symRat vals) (b.symRat vals)],
      fr.num.totalDegree ≤ 2 ^ (k + 1) ∧ fr.den.totalDegree ≤ 2 ^ (k + 1) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have ha := totalDegree_symRat_arg_le h1 hvals a
  have hb := totalDegree_symRat_arg_le h1 hvals b
  intro fr hfr
  rcases List.mem_append.mp hfr with hfr | hfr
  · have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
    exact ⟨(hvals fr hfr).1.trans hle, (hvals fr hfr).2.trans hle⟩
  · rw [List.mem_singleton.mp hfr, pow_succ, mul_two]
    cases op with
    | add =>
      exact ⟨(totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by omega)) ((totalDegree_mul _ _).trans (by omega))),
        (totalDegree_mul _ _).trans (by omega)⟩
    | sub =>
      exact ⟨(totalDegree_sub _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by omega)) ((totalDegree_mul _ _).trans (by omega))),
        (totalDegree_mul _ _).trans (by omega)⟩
    | mul =>
      exact ⟨(totalDegree_mul _ _).trans (by omega), (totalDegree_mul _ _).trans (by omega)⟩
    | div =>
      exact ⟨(totalDegree_mul _ _).trans (by omega), (totalDegree_mul _ _).trans (by omega)⟩

private theorem totalDegree_traceModFrom_le {K : Type u} [CommRing K] {σ α : Type*}
    (P : MvPolynomial σ K → Prop) :
    ∀ (T : AlgTree K σ α) (vals : List (SymRat K σ))
      (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) (k : ℕ),
      (∀ fr ∈ vals, fr.num.totalDegree ≤ 2 ^ k ∧ fr.den.totalDegree ≤ 2 ^ k) →
      let res := T.traceModFrom P vals B Es
      (∀ fr ∈ res.vals,
        fr.num.totalDegree ≤ 2 ^ (k + T.depth) ∧ fr.den.totalDegree ≤ 2 ^ (k + T.depth)) ∧
      res.denomProd.totalDegree ≤ B.totalDegree + T.depth * 2 ^ (k + T.depth)
  | .leaf _, _, _, _, _, hvals =>
      ⟨by simpa only [AlgTree.traceModFrom, AlgTree.depth, add_zero] using hvals,
        by simp [AlgTree.traceModFrom, AlgTree.depth]⟩
  | .comp op a b next, vals, B, Es, k, hvals => by
      cases op with
      | add | sub | mul =>
        obtain ⟨hv, hB⟩ := totalDegree_traceModFrom_le P next _ B Es (k + 1)
          (totalDegree_symRat_append_le hvals _ a b)
        rw [show k + 1 + next.depth = k + (next.depth + 1) by omega] at hv hB
        refine ⟨hv, hB.trans ?_⟩
        simp only [AlgTree.depth]
        have := Nat.mul_le_mul_right (2 ^ (k + (next.depth + 1))) (Nat.le_add_right next.depth 1)
        omega
      | div =>
        classical
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        dsimp only [AlgTree.traceModFrom]
        split_ifs
        · have hle : 2 ^ k ≤ 2 ^ (k + (next.depth + 1)) :=
            Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
          exact ⟨fun fr hfr => ⟨(hvals fr hfr).1.trans hle, (hvals fr hfr).2.trans hle⟩,
            Nat.le_add_right _ _⟩
        · obtain ⟨hv, hB⟩ := totalDegree_traceModFrom_le P next _ (B * (b.symRat vals).num) Es
            (k + 1) (totalDegree_symRat_append_le hvals .div a b)
          rw [show k + 1 + next.depth = k + (next.depth + 1) by omega] at hv hB
          refine ⟨hv, hB.trans ?_⟩
          have hbm : (B * (b.symRat vals).num).totalDegree ≤
              B.totalDegree + 2 ^ (k + (next.depth + 1)) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add_left
              ((totalDegree_symRat_arg_le h1 hvals b).1.trans
                (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) _)
          simp only [AlgTree.depth, add_mul, one_mul]
          omega
  | .branch .zero v yes no, vals, B, Es, k, hvals => by
      classical
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      dsimp only [AlgTree.traceModFrom]
      split_ifs
      · obtain ⟨hv, hB⟩ := totalDegree_traceModFrom_le P yes vals B ((v.symRat vals).num :: Es) k
          hvals
        have hle_p : 2 ^ (k + yes.depth) ≤ 2 ^ (k + (max yes.depth no.depth + 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact ⟨fun fr hfr => ⟨(hv fr hfr).1.trans hle_p, (hv fr hfr).2.trans hle_p⟩,
          hB.trans (by
            simp only [AlgTree.depth]
            exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) hle_p) _)⟩
      · obtain ⟨hv, hB⟩ := totalDegree_traceModFrom_le P no vals (B * (v.symRat vals).num) Es k
          hvals
        have hle_p : 2 ^ (k + no.depth) ≤ 2 ^ (k + (max yes.depth no.depth + 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        refine ⟨fun fr hfr => ⟨(hv fr hfr).1.trans hle_p, (hv fr hfr).2.trans hle_p⟩, hB.trans ?_⟩
        have hbm : (B * (v.symRat vals).num).totalDegree ≤
            B.totalDegree + 2 ^ (k + (max yes.depth no.depth + 1)) :=
          (totalDegree_mul _ _).trans (Nat.add_le_add_left
            ((totalDegree_symRat_arg_le h1 hvals v).1.trans
              (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) _)
        have := Nat.mul_le_mul (le_max_right yes.depth no.depth) hle_p
        simp only [AlgTree.depth, add_mul, one_mul]
        omega

/-- **Generic-path rational extraction (shared core):** any `AlgTree` of depth `t` yields a nonzero
guard `denomProd` and, whenever `res.outcome = some out`, formal polynomials `N, D` with `D ≠ 0`,
`HasCircuit N (5 * t + 3)`, `HasCircuit D (5 * t + 3)`, degree bounds `≤ 2 ^ t`, guard degree
`≤ t * 2 ^ t`, and `T.evalArg x = some (eval x N / eval x D)` at every point `x` with
`eval x res.denomProd ≠ 0`. -/
theorem AlgTree.genericTrace_extract {K : Type u} [Field K] {n : ℕ}
    (T : AlgTree K (Fin n) (AlgArg K (Fin n))) :
    let res := T.genericTrace
    res.denomProd ≠ 0 ∧ res.denomProd.totalDegree ≤ T.depth * 2 ^ T.depth ∧
    (∀ x, MvPolynomial.eval x res.denomProd ≠ 0 → res.outcome = none → T.evalArg x = none) ∧
    (∀ out, res.outcome = some out →
      let fr := out.symRat res.vals
      fr.den ≠ 0 ∧ fr.num.totalDegree ≤ 2 ^ T.depth ∧ fr.den.totalDegree ≤ 2 ^ T.depth ∧
      HasCircuit fr.num (5 * T.depth + 3) ∧ HasCircuit fr.den (5 * T.depth + 3) ∧
      ∀ x, MvPolynomial.eval x res.denomProd ≠ 0 →
        MvPolynomial.eval x fr.den ≠ 0 ∧
          T.evalArg x = some (MvPolynomial.eval x fr.num / MvPolynomial.eval x fr.den)) := by
  intro res
  have hP1 : ¬ ((1 : MvPolynomial (Fin n) K) = 0) := one_ne_zero
  have hPmul : ∀ p q : MvPolynomial (Fin n) K, p * q = 0 → p = 0 ∨ q = 0 :=
    fun _ _ h => mul_eq_zero.mp h
  have hinv := T.traceMod_invariants (P := (· = 0)) hP1 hPmul
  have hdeg := totalDegree_traceModFrom_le (· = 0) T [] 1 [] 0
    (fun _ h => absurd h List.not_mem_nil)
  simp only [zero_add, totalDegree_one] at hdeg
  have hsound (x : Fin n → K) (hx : MvPolynomial.eval x res.denomProd ≠ 0) :=
    AlgTree.traceModFrom_sound (P := (· = 0)) hP1 hPmul T [] [] 1 [] x hP1
      (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
      (ratValsMatch_nil x) hx (fun E hE => by rw [hinv.2.1 E hE, map_zero])
  refine ⟨hinv.1, hdeg.2, ?_, ?_⟩
  · intro x hx hnone
    have hs := hsound x hx
    rw [show T.traceModFrom (· = 0) [] 1 [] = res from rfl, hnone] at hs
    simp only [AlgTree.evalArg, hs, Option.map_none]
  · intro out hout fr
    have hfr_den : fr.den ≠ 0 := algArg_symRat_den_not_P (P := (· = 0)) hP1 hinv.2.2 out
    have hfr_deg := totalDegree_symRat_arg_le (Nat.one_le_pow T.depth 2 (by decide)) hdeg.1 out
    obtain ⟨_, cost, hcost, hsyn⟩ := AlgTree.synthesis_traceModFrom (Equiv.refl (Fin n)) (· = 0)
      T [] 1 []
    have hsyn_full : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
        (inputs n) (bssTraceStateSet (Equiv.refl (Fin n)) res.vals res.denomProd res.zeroTests)
        (2 + cost) :=
      (synthesis_initial_bssTraceStateSet (Equiv.refl (Fin n))).trans
        (hsyn.mono Set.subset_union_right Set.Subset.rfl le_rfl)
    obtain ⟨hN, hD⟩ := hasCircuit_symRat_of_synthesis_traceStateSet hsyn_full out
    refine ⟨hfr_den, hfr_deg.1, hfr_deg.2, hN.mono (by omega), hD.mono (by omega), fun x hx => ?_⟩
    have hs := hsound x hx
    rw [show T.traceModFrom (· = 0) [] 1 [] = res from rfl, hout] at hs
    obtain ⟨cvals', hrun, hm⟩ := hs
    obtain ⟨hden_x, hev_x⟩ := eval_algArg_of_ratValsMatch hm out
    exact ⟨hden_x, by simp only [AlgTree.evalArg, hrun, Option.map_some, hev_x, fr]⟩

private theorem AlgTree.exists_rational_repr_of_nonvanish {K : Type u} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} (T : AlgTree K (Fin n) (AlgArg K (Fin n)))
    (hcomp : ∀ x : Fin n → K, T.evalArg x = some (MvPolynomial.eval x f))
    (hnonvan : ∀ p : MvPolynomial (Fin n) K, p ≠ 0 →
      p.totalDegree ≤ (T.depth + 1) * 2 ^ T.depth + f.totalDegree →
      ∃ x : Fin n → K, MvPolynomial.eval x p ≠ 0) :
    ∃ N D : MvPolynomial (Fin n) K,
      D ≠ 0 ∧ f * D = N ∧
      HasCircuit N (5 * T.depth + 3) ∧ HasCircuit D (5 * T.depth + 3) := by
  obtain ⟨hB0, hBdeg, hnone, hsome⟩ := T.genericTrace_extract
  have hB_le : T.genericTrace.denomProd.totalDegree ≤
      (T.depth + 1) * 2 ^ T.depth + f.totalDegree := by
    have : T.depth * 2 ^ T.depth ≤ (T.depth + 1) * 2 ^ T.depth :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  cases hout : T.genericTrace.outcome with
  | none =>
    obtain ⟨x₀, hx₀⟩ := hnonvan _ hB0 hB_le
    have h1 := hnone x₀ hx₀ hout
    have h2 := hcomp x₀
    rw [h1] at h2
    exact nomatch h2
  | some out =>
    obtain ⟨hD0, hNdeg, hDdeg, hN, hD, hsound⟩ := hsome out hout
    set fr := out.symRat T.genericTrace.vals
    refine ⟨fr.num, fr.den, hD0, ?_, hN, hD⟩
    have hprod_zero : T.genericTrace.denomProd * (f * fr.den - fr.num) = 0 := by
      by_contra hne
      have hpdeg : (T.genericTrace.denomProd * (f * fr.den - fr.num)).totalDegree ≤
          (T.depth + 1) * 2 ^ T.depth + f.totalDegree := by
        have hsub : (f * fr.den - fr.num).totalDegree ≤ f.totalDegree + 2 ^ T.depth :=
          (totalDegree_sub _ _).trans (max_le
            ((totalDegree_mul _ _).trans (Nat.add_le_add_left hDdeg _))
            (hNdeg.trans (Nat.le_add_left _ _)))
        have hmul := (totalDegree_mul _ _).trans (Nat.add_le_add hBdeg hsub)
        rw [add_mul, one_mul]
        omega
      obtain ⟨x₀, hx₀⟩ := hnonvan _ hne hpdeg
      rw [map_mul] at hx₀
      have hBx : MvPolynomial.eval x₀ T.genericTrace.denomProd ≠ 0 := left_ne_zero_of_mul hx₀
      have hdiff : MvPolynomial.eval x₀ (f * fr.den - fr.num) ≠ 0 := right_ne_zero_of_mul hx₀
      obtain ⟨hDx, hTev⟩ := hsound x₀ hBx
      have heq : MvPolynomial.eval x₀ fr.num / MvPolynomial.eval x₀ fr.den =
          MvPolynomial.eval x₀ f :=
        Option.some.inj (hTev.symm.trans (hcomp x₀))
      apply hdiff
      rw [map_sub, map_mul, ← heq, div_mul_cancel₀ _ hDx, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod_zero).resolve_left hB0)

/-- **Generic-path rational extraction over every infinite field `K`** (all characteristics, zero
uncountability required): if `T : AlgTree K (Fin n) (AlgArg K (Fin n))` computes `eval · f` at
every point of `K ^ n`, then there exist `N, D : MvPolynomial (Fin n) K` with `D ≠ 0`, `f * D = N`,
`HasCircuit N (5 * T.depth + 3)`, and `HasCircuit D (5 * T.depth + 3)`. -/
theorem AlgTree.exists_rational_repr_of_infinite {K : Type u} [Field K] [Infinite K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} (T : AlgTree K (Fin n) (AlgArg K (Fin n)))
    (hcomp : ∀ x : Fin n → K, T.evalArg x = some (MvPolynomial.eval x f)) :
    ∃ N D : MvPolynomial (Fin n) K,
      D ≠ 0 ∧ f * D = N ∧
      HasCircuit N (5 * T.depth + 3) ∧ HasCircuit D (5 * T.depth + 3) :=
  T.exists_rational_repr_of_nonvanish hcomp fun _ hp _ =>
    not_forall.mp fun h => hp (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)

/-- **Quantitative large-finite-field rational extraction via Schwartz–Zippel:** over any finite
field `K` with `(T.depth + 1) * 2 ^ T.depth + f.totalDegree < Fintype.card K`, if `T` computes
`eval · f` everywhere on `K ^ n`, then `f` has a rational representation `f * D = N` (`D ≠ 0`) with
`HasCircuit N (5 * T.depth + 3)` and `HasCircuit D (5 * T.depth + 3)`. -/
theorem AlgTree.exists_rational_repr_of_card_gt {K : Type u} [Field K] [Fintype K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} (T : AlgTree K (Fin n) (AlgArg K (Fin n)))
    (hcard : (T.depth + 1) * 2 ^ T.depth + f.totalDegree < Fintype.card K)
    (hcomp : ∀ x : Fin n → K, T.evalArg x = some (MvPolynomial.eval x f)) :
    ∃ N D : MvPolynomial (Fin n) K,
      D ≠ 0 ∧ f * D = N ∧
      HasCircuit N (5 * T.depth + 3) ∧ HasCircuit D (5 * T.depth + 3) :=
  T.exists_rational_repr_of_nonvanish hcomp fun _ hp hdeg => by
    obtain ⟨x₀, _, hx₀⟩ :=
      Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hp
      (S := Finset.univ) (by simpa only [Finset.card_univ] using lt_of_le_of_lt hdeg hcard)
    exact ⟨x₀, hx₀⟩

end TraceModProps

/-! ### Section 4: Canonical uniform Blum–Shub–Smale machines (`BSSMachine`) and unrolling -/

/-- Instructions of a canonical uniform Blum–Shub–Smale machine over `K` with `numWork` named
field working registers, an infinite addressable field tape `ℕ → K` (initialized with the input
vector at indices `0 .. n - 1`), `numIdx` elementary integer index registers (with `idx 0`
initialized to the input length `n`), and field branch alphabet `β` (defaulting to `EqBranch` for
`= 0`, or `PosBranch` for `0 < ·`). -/
inductive BSSInstr (K : Type u) (numWork numIdx : ℕ) (β : Type := EqBranch) : Type u
  /-- Load field constant `c` into working register `dst`. -/
  | constLoad (dst : Fin numWork) (c : K)
  /-- Indirect read from field tape: `work dst := tape (idx r)`. -/
  | load (dst : Fin numWork) (r : Fin numIdx)
  /-- Indirect write to field tape: `tape (idx r) := work src`. -/
  | store (r : Fin numIdx) (src : Fin numWork)
  /-- Copy working register: `work dst := work src`. -/
  | copy (dst src : Fin numWork)
  /-- Field arithmetic `work dst := op (work a) (work b)` (aborts on division by `0`). -/
  | arith (op : AlgOp) (dst a b : Fin numWork)
  /-- Branch to instruction `target` if `BranchSem.branchPred kind (work a)`, else `pc + 1`. -/
  | branch (kind : β) (a : Fin numWork) (target : ℕ)
  /-- Set integer index register `idx r := 0`. -/
  | idxZero (r : Fin numIdx)
  /-- Increment integer index register `idx r := idx r + 1`. -/
  | idxInc (r : Fin numIdx)
  /-- Decrement integer index register `idx r := idx r - 1`. -/
  | idxDec (r : Fin numIdx)
  /-- Copy integer index register `idx dst := idx src`. -/
  | idxCopy (dst src : Fin numIdx)
  /-- Add integer index registers `idx dst := idx a + idx b`. -/
  | idxAdd (dst a b : Fin numIdx)
  /-- Branch to instruction index `target` if `idx a = idx b`, else advance `pc + 1`. -/
  | idxBranchEq (a b : Fin numIdx) (target : ℕ)
  /-- Unconditional jump to instruction index `target`. -/
  | goto (target : ℕ)
  /-- Halt and output `work out`. -/
  | halt (out : Fin numWork)

/-- A uniform Blum–Shub–Smale register machine over a field `K` with branch alphabet `β`
([BlumShubSmale1989; Burgisser2000]): a single fixed finite program independent of input length
`n`. -/
structure BSSMachine (K : Type u) (β : Type := EqBranch) : Type u where
  /-- Number of field working registers. -/
  numWork : ℕ
  /-- Number of integer index registers. -/
  numIdx : ℕ
  /-- Finite program list; execution begins at instruction `0`. -/
  prog : List (BSSInstr K numWork numIdx β)

/-- Runtime configuration of a `BSSMachine`. -/
structure BSSState (K : Type u) (numWork numIdx : ℕ) : Type u where
  /-- Current program counter. -/
  pc : ℕ
  /-- Values of field working registers. -/
  work : Fin numWork → K
  /-- Infinite addressable field tape. -/
  tape : ℕ → K
  /-- Elementary integer index registers. -/
  idx : Fin numIdx → ℕ

/-- Outcome of a single `BSSMachine` step. -/
inductive BSSStepResult (K : Type u) (numWork numIdx : ℕ) : Type u
  /-- Transition to a successor configuration. -/
  | next (st : BSSState K numWork numIdx)
  /-- Halted normally with scalar output `val`. -/
  | halted (val : K)
  /-- Aborted due to division by zero (or out-of-bounds program counter). -/
  | aborted

/-- Outcome of bounded-step `BSSMachine` execution. -/
inductive BSSOutcome (K : Type u) : Type u
  /-- Did not halt within the allotted step budget. -/
  | timeout
  /-- Aborted (division by zero or invalid program counter). -/
  | aborted
  /-- Halted with output `val`. -/
  | halted (val : K)

/-- Initial machine configuration for input `x : Fin n → K`: `tape` holds `x` at `0 .. n - 1`
(and `0` elsewhere), `work` is zeroed, and `idx 0 = n` (all other index registers `0`). -/
@[expose] def BSSMachine.initState {K : Type u} [Zero K] {β : Type} (M : BSSMachine K β) {n : ℕ}
    (x : Fin n → K) : BSSState K M.numWork M.numIdx where
  pc := 0
  work := fun _ => 0
  tape := fun k => if hk : k < n then x ⟨k, hk⟩ else 0
  idx := fun r => if r.val = 0 then n else 0

/-- Execute a single instruction `instr` on state `st`. -/
@[expose] noncomputable def BSSInstr.exec {K : Type u} [Field K] {nw ni : ℕ} {β : Type}
    [BranchSem β K] (st : BSSState K nw ni) : BSSInstr K nw ni β → BSSStepResult K nw ni
  | .constLoad dst c => .next { st with pc := st.pc + 1, work := Function.update st.work dst c }
  | .load dst r =>
      .next { st with pc := st.pc + 1, work := Function.update st.work dst (st.tape (st.idx r)) }
  | .store r src =>
      .next { st with pc := st.pc + 1, tape := Function.update st.tape (st.idx r) (st.work src) }
  | .copy dst src =>
      .next { st with pc := st.pc + 1, work := Function.update st.work dst (st.work src) }
  | .arith .add dst a b =>
      .next { st with
        pc := st.pc + 1
        work := Function.update st.work dst (st.work a + st.work b) }
  | .arith .sub dst a b =>
      .next { st with
        pc := st.pc + 1
        work := Function.update st.work dst (st.work a - st.work b) }
  | .arith .mul dst a b =>
      .next { st with
        pc := st.pc + 1
        work := Function.update st.work dst (st.work a * st.work b) }
  | .arith .div dst a b =>
      @ite _ (st.work b = 0) (Classical.propDecidable _) .aborted
        (.next { st with
          pc := st.pc + 1
          work := Function.update st.work dst (st.work a / st.work b) })
  | .branch k a target =>
      .next { st with
        pc := @ite _ (BranchSem.branchPred k (st.work a)) (Classical.propDecidable _)
          target (st.pc + 1) }
  | .idxZero r => .next { st with pc := st.pc + 1, idx := Function.update st.idx r 0 }
  | .idxInc r => .next { st with pc := st.pc + 1, idx := Function.update st.idx r (st.idx r + 1) }
  | .idxDec r => .next { st with pc := st.pc + 1, idx := Function.update st.idx r (st.idx r - 1) }
  | .idxCopy dst src =>
      .next { st with pc := st.pc + 1, idx := Function.update st.idx dst (st.idx src) }
  | .idxAdd dst a b =>
      .next { st with pc := st.pc + 1, idx := Function.update st.idx dst (st.idx a + st.idx b) }
  | .idxBranchEq a b target =>
      .next { st with pc := if st.idx a = st.idx b then target else st.pc + 1 }
  | .goto target => .next { st with pc := target }
  | .halt out => .halted (st.work out)

/-- Execute a single step of `M`. -/
@[expose] noncomputable def BSSMachine.step {K : Type u} [Field K] {β : Type} [BranchSem β K]
    (M : BSSMachine K β) (st : BSSState K M.numWork M.numIdx) :
    BSSStepResult K M.numWork M.numIdx :=
  match M.prog[st.pc]? with
  | none => .aborted
  | some instr => instr.exec st

/-- Unfold `BSSMachine.step` for a non-halting step from a concrete instruction lookup. -/
private theorem BSSMachine.step_of_eq {K : Type u} [Field K] {β : Type} [BranchSem β K]
    {nw ni : ℕ} {prog : List (BSSInstr K nw ni β)}
    {pc pc' : ℕ} {work work' : Fin nw → K} {tape tape' : ℕ → K} {idx idx' : Fin ni → ℕ}
    {instr : BSSInstr K nw ni β}
    (hp : prog[pc]? = some instr)
    (hres : instr.exec ⟨pc, work, tape, idx⟩ = .next ⟨pc', work', tape', idx'⟩) :
    BSSMachine.step ⟨nw, ni, prog⟩ ⟨pc, work, tape, idx⟩ = .next ⟨pc', work', tape', idx'⟩ := by
  simp only [BSSMachine.step, hp]
  exact hres

/-- Unfold `BSSMachine.step` for a halting step from a concrete instruction lookup. -/
private theorem BSSMachine.step_of_eq_halted {K : Type u} [Field K] {β : Type} [BranchSem β K]
    {nw ni : ℕ} {prog : List (BSSInstr K nw ni β)}
    {pc : ℕ} {work : Fin nw → K} {tape : ℕ → K} {idx : Fin ni → ℕ}
    {instr : BSSInstr K nw ni β} {v : K}
    (hp : prog[pc]? = some instr) (hres : instr.exec ⟨pc, work, tape, idx⟩ = .halted v) :
    BSSMachine.step ⟨nw, ni, prog⟩ ⟨pc, work, tape, idx⟩ = .halted v := by
  simp only [BSSMachine.step, hp]
  exact hres

/-- Execute `M` from configuration `st` for at most `fuel` steps. -/
@[expose] noncomputable def BSSMachine.runFrom {K : Type u} [Field K] {β : Type} [BranchSem β K]
    (M : BSSMachine K β) :
    ℕ → BSSState K M.numWork M.numIdx → BSSOutcome K
  | 0, _ => .timeout
  | fuel + 1, st =>
    match M.step st with
    | .next st' => M.runFrom fuel st'
    | .halted v => .halted v
    | .aborted => .aborted

/-- Execute `M` on input `x : Fin n → K` for at most `fuel` steps. -/
@[expose] noncomputable def BSSMachine.run {K : Type u} [Field K] {β : Type} [BranchSem β K]
    (M : BSSMachine K β) (fuel : ℕ) {n : ℕ} (x : Fin n → K) : BSSOutcome K :=
  M.runFrom fuel (M.initState x)

/-- Reachability of `st'` from `st` in exactly `k` non-halting steps of `M`. -/
def BSSMachine.ReachIn {K : Type u} [Field K] {β : Type} [BranchSem β K] (M : BSSMachine K β) :
    ℕ → BSSState K M.numWork M.numIdx → BSSState K M.numWork M.numIdx → Prop
  | 0, st, st' => st = st'
  | k + 1, st, st'' => ∃ st', M.step st = .next st' ∧ M.ReachIn k st' st''

theorem BSSMachine.ReachIn.trans {K : Type u} [Field K] {β : Type} [BranchSem β K]
    {M : BSSMachine K β} {a b : ℕ} {s₁ s₂ s₃ : BSSState K M.numWork M.numIdx}
    (h₁ : M.ReachIn a s₁ s₂) (h₂ : M.ReachIn b s₂ s₃) : M.ReachIn (a + b) s₁ s₃ := by
  induction a generalizing s₁ with
  | zero => subst h₁; simpa only [zero_add] using h₂
  | succ a ih =>
    rcases h₁ with ⟨s', hstep, hrest⟩
    rw [Nat.succ_add]
    exact ⟨s', hstep, ih hrest⟩

theorem BSSMachine.runFrom_add_of_reachIn {K : Type u} [Field K] {β : Type} [BranchSem β K]
    {M : BSSMachine K β} {a b : ℕ} {s₁ s₂ : BSSState K M.numWork M.numIdx}
    (h : M.ReachIn a s₁ s₂) :
    M.runFrom (a + b) s₁ = M.runFrom b s₂ := by
  induction a generalizing s₁ with
  | zero => subst h; rw [zero_add]
  | succ a ih =>
    rcases h with ⟨s', hstep, hrest⟩
    rw [Nat.succ_add, BSSMachine.runFrom, hstep]
    exact ih hrest

theorem BSSMachine.runFrom_succ_next {K : Type u} [Field K] {β : Type} [BranchSem β K]
    {M : BSSMachine K β} {n : ℕ} {s s' : BSSState K M.numWork M.numIdx}
    (h : M.step s = .next s') : M.runFrom (n + 1) s = M.runFrom n s' := by
  rw [BSSMachine.runFrom, h]

theorem BSSMachine.runFrom_halted_mono {K : Type u} [Field K] {β : Type} [BranchSem β K]
    {M : BSSMachine K β} {a b : ℕ} {st : BSSState K M.numWork M.numIdx} {v : K}
    (h : M.runFrom a st = .halted v) (hab : a ≤ b) : M.runFrom b st = .halted v := by
  induction a generalizing b st with
  | zero => simp [BSSMachine.runFrom] at h
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [BSSMachine.runFrom] at h ⊢
      cases hs : M.step st with
      | next st' =>
        rw [hs] at h
        exact ih h (by omega)
      | halted w =>
        rw [hs] at h
        exact h
      | aborted =>
        rw [hs] at h
        exact h

/-! ### Explicit depth-`≤ fuel` unrolling of a uniform `BSSMachine` into an `AlgTree` -/

/-- Unroll `M : BSSMachine K β` at fixed input length `n` and step budget `fuel` from symbolic
state `(pc, idx, symWork, symTape, nextVal)` into an `AlgTree K (Fin n) (AlgArg K (Fin n)) β`. -/
def BSSMachine.unrollFrom {K : Type u} [Zero K] {β : Type} (M : BSSMachine K β) (n : ℕ) :
    ℕ → ℕ → (Fin M.numIdx → ℕ) → (Fin M.numWork → AlgArg K (Fin n)) →
      (ℕ → AlgArg K (Fin n)) → ℕ → AlgTree K (Fin n) (AlgArg K (Fin n)) β
  | 0, _, _, _, _, _ => .leaf (.const 0)
  | fuel + 1, pc, idx, symWork, symTape, nextVal =>
    match M.prog[pc]? with
    | none => .leaf (.const 0)
    | some instr =>
      match instr with
      | .constLoad dst c =>
          M.unrollFrom n fuel (pc + 1) idx (Function.update symWork dst (.const c)) symTape nextVal
      | .load dst r =>
          M.unrollFrom n fuel (pc + 1) idx (Function.update symWork dst (symTape (idx r))) symTape
            nextVal
      | .store r src =>
          M.unrollFrom n fuel (pc + 1) idx symWork (Function.update symTape (idx r) (symWork src))
            nextVal
      | .copy dst src =>
          M.unrollFrom n fuel (pc + 1) idx (Function.update symWork dst (symWork src)) symTape
            nextVal
      | .arith op dst a b =>
          .comp op (symWork a) (symWork b)
            (M.unrollFrom n fuel (pc + 1) idx (Function.update symWork dst (.val nextVal)) symTape
              (nextVal + 1))
      | .branch k a target =>
          .branch k (symWork a)
            (M.unrollFrom n fuel target idx symWork symTape nextVal)
            (M.unrollFrom n fuel (pc + 1) idx symWork symTape nextVal)
      | .idxZero r =>
          M.unrollFrom n fuel (pc + 1) (Function.update idx r 0) symWork symTape nextVal
      | .idxInc r =>
          M.unrollFrom n fuel (pc + 1) (Function.update idx r (idx r + 1)) symWork symTape nextVal
      | .idxDec r =>
          M.unrollFrom n fuel (pc + 1) (Function.update idx r (idx r - 1)) symWork symTape nextVal
      | .idxCopy dst src =>
          M.unrollFrom n fuel (pc + 1) (Function.update idx dst (idx src)) symWork symTape nextVal
      | .idxAdd dst a b =>
          M.unrollFrom n fuel (pc + 1) (Function.update idx dst (idx a + idx b)) symWork symTape
            nextVal
      | .idxBranchEq a b target =>
          M.unrollFrom n fuel (if idx a = idx b then target else pc + 1) idx symWork symTape nextVal
      | .goto target =>
          M.unrollFrom n fuel target idx symWork symTape nextVal
      | .halt out => .leaf (symWork out)

/-- Unroll uniform `M : BSSMachine K β` at input length `n` and time budget `fuel` into an
algebraic computation tree `AlgTree K (Fin n) (AlgArg K (Fin n)) β`. -/
@[expose] def BSSMachine.unroll {K : Type u} [Zero K] {β : Type} (M : BSSMachine K β)
    (n fuel : ℕ) : AlgTree K (Fin n) (AlgArg K (Fin n)) β :=
  M.unrollFrom n fuel 0 (fun r => if r.val = 0 then n else 0) (fun _ => .const 0)
    (fun k => if hk : k < n then .input ⟨k, hk⟩ else .const 0) 0

private theorem BSSMachine.depth_unrollFrom_le {K : Type u} [Zero K] {β : Type}
    (M : BSSMachine K β) (n : ℕ) :
    ∀ (fuel pc : ℕ) (idx : Fin M.numIdx → ℕ) (symWork : Fin M.numWork → AlgArg K (Fin n))
      (symTape : ℕ → AlgArg K (Fin n)) (nextVal : ℕ),
      (M.unrollFrom n fuel pc idx symWork symTape nextVal).depth ≤ fuel
  | 0, _, _, _, _, _ => le_rfl
  | fuel + 1, pc, idx, symWork, symTape, nextVal => by
      dsimp only [BSSMachine.unrollFrom]
      cases M.prog[pc]? with
      | none => exact Nat.zero_le _
      | some instr =>
        cases instr with
        | constLoad _ _ | load _ _ | store _ _ | copy _ _ | idxZero _ | idxInc _ | idxDec _
        | idxCopy _ _ | idxAdd _ _ _ | idxBranchEq _ _ _ | goto _ =>
          exact (M.depth_unrollFrom_le n fuel ..).trans (Nat.le_succ _)
        | arith _ _ _ _ =>
          simp only [AlgTree.depth]
          exact Nat.succ_le_succ (M.depth_unrollFrom_le n fuel ..)
        | branch _ _ _ =>
          simp only [AlgTree.depth]
          exact Nat.succ_le_succ (max_le (M.depth_unrollFrom_le n fuel ..)
            (M.depth_unrollFrom_le n fuel ..))
        | halt _ => exact Nat.zero_le _

/-- Unrolling a `fuel`-step BSS machine produces an `AlgTree` of depth at most `fuel`. -/
theorem BSSMachine.depth_unroll_le {K : Type u} [Zero K] {β : Type} (M : BSSMachine K β)
    (n fuel : ℕ) : (M.unroll n fuel).depth ≤ fuel :=
  M.depth_unrollFrom_le n fuel ..

/-- Appending a newly computed value preserves the evaluation of every operand referencing indices
below `vals.length`. -/
theorem algArg_eval_append_of_lt {K : Type u} [Zero K] {σ : Type*}
    (x : σ → K) (vals : List K) (v : K) :
    ∀ (a : AlgArg K σ), (∀ j, a = .val j → j < vals.length) →
      a.eval x (vals ++ [v]) = a.eval x vals
  | .input _, _ => rfl
  | .const _, _ => rfl
  | .val j, h => by
      have hj : j < vals.length := h j rfl
      simp only [AlgArg.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private theorem symMap_update_spec {K : Type u} [Zero K] {σ ι : Type*} [DecidableEq ι]
    (x : σ → K) (vals : List K) (sym : ι → AlgArg K σ) (val : ι → K)
    (hS : ∀ w, (sym w).eval x vals = val w) (hSb : ∀ w j, sym w = .val j → j < vals.length)
    (dst : ι) (v : K) (arg : AlgArg K σ) (harg : arg.eval x vals = v)
    (hargb : ∀ j, arg = .val j → j < vals.length) :
    (∀ w, (Function.update sym dst arg w).eval x vals = Function.update val dst v w) ∧
    (∀ w j, Function.update sym dst arg w = .val j → j < vals.length) :=
  ⟨fun w => by by_cases hw : w = dst <;> simp [hw, harg, hS w],
   fun w j h => by
     by_cases hw : w = dst
     · subst hw
       exact hargb j (by simpa using h)
     · exact hSb w j (by simpa [hw] using h)⟩

private theorem symMap_update_append_spec {K : Type u} [Zero K] {σ ι : Type*} [DecidableEq ι]
    (x : σ → K) (vals : List K) (sym : ι → AlgArg K σ) (val : ι → K)
    (hS : ∀ w, (sym w).eval x vals = val w) (hSb : ∀ w j, sym w = .val j → j < vals.length)
    (dst : ι) (v : K) :
    (∀ w, (Function.update sym dst (.val vals.length) w).eval x (vals ++ [v]) =
      Function.update val dst v w) ∧
    (∀ w j, Function.update sym dst (.val vals.length) w = .val j → j < (vals ++ [v]).length) := by
  refine ⟨fun w => ?_, fun w j h => ?_⟩
  · by_cases hw : w = dst
    · subst hw
      simp [AlgArg.eval, List.getD_eq_getElem?_getD]
    · simp only [Function.update_of_ne hw]
      rw [algArg_eval_append_of_lt x vals v _ (hSb w), hS w]
  · by_cases hw : w = dst
    · subst hw
      simp only [Function.update_self, AlgArg.val.injEq] at h
      simp [← h]
    · simp only [Function.update_of_ne hw] at h
      simpa using Nat.lt_succ_of_lt (hSb w j h)

private theorem BSSMachine.unrollFrom_sound {K : Type u} [Field K] {β : Type} [BranchSem β K]
    (M : BSSMachine K β) {n : ℕ} (x : Fin n → K) :
    ∀ (fuel : ℕ) (st : BSSState K M.numWork M.numIdx) (vals : List K)
      (symWork : Fin M.numWork → AlgArg K (Fin n)) (symTape : ℕ → AlgArg K (Fin n)),
      (∀ w, (symWork w).eval x vals = st.work w) →
      (∀ k, (symTape k).eval x vals = st.tape k) →
      (∀ w j, symWork w = .val j → j < vals.length) →
      (∀ k j, symTape k = .val j → j < vals.length) →
      ∀ y : K, M.runFrom fuel st = .halted y →
        ((M.unrollFrom n fuel st.pc st.idx symWork symTape vals.length).runFrom x vals).map
          (fun p => p.1.eval x p.2) = some y
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [BSSMachine.runFrom] at h
  | fuel + 1, st, vals, symWork, symTape, hW, hT, hWb, hTb, y, hrun => by
      have hStepVal (dst : Fin M.numWork) (v : K)
          (hrun' : M.runFrom fuel
            { st with pc := st.pc + 1, work := Function.update st.work dst v } = .halted y) :
          ((M.unrollFrom n fuel (st.pc + 1) st.idx (Function.update symWork dst (.val vals.length))
            symTape (vals.length + 1)).runFrom x (vals ++ [v])).map
            (fun p => p.1.eval x p.2) = some y := by
        have hlen : (vals ++ [v]).length = vals.length + 1 := by simp
        obtain ⟨hW', hWb'⟩ := symMap_update_append_spec x vals symWork st.work hW hWb dst v
        rw [← hlen]
        exact M.unrollFrom_sound x fuel
          { st with pc := st.pc + 1, work := Function.update st.work dst v } (vals ++ [v]) _
          symTape hW' (fun k => by rw [algArg_eval_append_of_lt x vals v _ (hTb k), hT k])
          hWb' (fun k j h => hlen ▸ Nat.lt_succ_of_lt (hTb k j h)) y hrun'
      have hUpdWork (dst : Fin M.numWork) (v : K) (arg : AlgArg K (Fin n))
          (harg : arg.eval x vals = v) (hargb : ∀ j, arg = .val j → j < vals.length)
          (hrun' : M.runFrom fuel
            { st with pc := st.pc + 1, work := Function.update st.work dst v } = .halted y) :
          ((M.unrollFrom n fuel (st.pc + 1) st.idx (Function.update symWork dst arg)
            symTape vals.length).runFrom x vals).map (fun p => p.1.eval x p.2) = some y := by
        obtain ⟨hW', hWb'⟩ := symMap_update_spec x vals symWork st.work hW hWb dst v arg harg hargb
        exact M.unrollFrom_sound x fuel
          { st with pc := st.pc + 1, work := Function.update st.work dst v } vals _ symTape
          hW' hT hWb' hTb y hrun'
      dsimp only [BSSMachine.runFrom, BSSMachine.step] at hrun
      dsimp only [BSSMachine.unrollFrom]
      cases hp : M.prog[st.pc]? with
      | none =>
        rw [hp] at hrun
        cases hrun
      | some instr =>
        rw [hp] at hrun
        cases instr with
        | constLoad dst c =>
          exact hUpdWork dst c (.const c) rfl (fun _ h => by cases h) hrun
        | load dst r =>
          exact hUpdWork dst (st.tape (st.idx r)) (symTape (st.idx r)) (hT _) (hTb _) hrun
        | store r src =>
          dsimp only [BSSInstr.exec] at hrun
          obtain ⟨hT', hTb'⟩ :=
            symMap_update_spec x vals symTape st.tape hT hTb (st.idx r) _ _ (hW src) (hWb src)
          exact M.unrollFrom_sound x fuel
            { st with pc := st.pc + 1, tape := Function.update st.tape (st.idx r) (st.work src) }
            vals symWork _ hW hT' hWb hTb' y hrun
        | copy dst src =>
          exact hUpdWork dst (st.work src) (symWork src) (hW _) (hWb _) hrun
        | arith op dst a b =>
          cases op with
          | add | sub | mul =>
            dsimp only [BSSInstr.exec] at hrun
            rw [AlgTree.runFrom, hW a, hW b]
            exact hStepVal dst _ hrun
          | div =>
            classical
            dsimp only [BSSInstr.exec] at hrun
            rw [AlgTree.runFrom_comp_div, hW a, hW b]
            by_cases hb0 : st.work b = 0
            · simp only [hb0, ↓reduceIte] at hrun
              cases hrun
            · simp only [hb0, ↓reduceIte] at hrun ⊢
              exact hStepVal dst (st.work a / st.work b) hrun
        | branch k a target =>
          classical
          dsimp only [BSSInstr.exec] at hrun
          rw [AlgTree.runFrom_branch, hW a]
          split_ifs with hpred <;> simp only [hpred, ↓reduceIte] at hrun
          · exact M.unrollFrom_sound x fuel { st with pc := target } vals symWork symTape
              hW hT hWb hTb y hrun
          · exact M.unrollFrom_sound x fuel { st with pc := st.pc + 1 } vals symWork symTape
              hW hT hWb hTb y hrun
        | idxZero _ | idxInc _ | idxDec _ | idxCopy _ _ | idxAdd _ _ _ | idxBranchEq _ _ _
        | goto _ =>
          dsimp only [BSSInstr.exec] at hrun
          have hKeep (pc' : ℕ) (idx' : Fin M.numIdx → ℕ)
              (hrun' : M.runFrom fuel { st with pc := pc', idx := idx' } = .halted y) :=
            M.unrollFrom_sound x fuel { st with pc := pc', idx := idx' } vals symWork symTape
              hW hT hWb hTb y hrun'
          exact hKeep _ _ hrun
        | halt out =>
          dsimp only [BSSInstr.exec] at hrun
          cases hrun
          simp only [AlgTree.runFrom_leaf, Option.map_some, hW out]

/-- **Exact simulation of `BSSMachine` by `AlgTree`:** whenever `M : BSSMachine K β` halts on input
`x : Fin n → K` within `fuel` steps returning `y`, its unrolled tree `M.unroll n fuel` (of depth
`≤ fuel`) evaluates to `some y`. -/
theorem BSSMachine.evalArg_unroll_of_halted {K : Type u} [Field K] {β : Type} [BranchSem β K]
    (M : BSSMachine K β) {n fuel : ℕ} {x : Fin n → K} {y : K} (h : M.run fuel x = .halted y) :
    (M.unroll n fuel).evalArg x = some y :=
  M.unrollFrom_sound x fuel (M.initState x) [] (fun _ => .const 0)
    (fun k => if hk : k < n then .input ⟨k, hk⟩ else .const 0)
    (fun _ => rfl)
    (fun k => by dsimp only [BSSMachine.initState]; split_ifs <;> rfl)
    (fun _ _ h => by cases h)
    (fun k _ h => by split_ifs at h)
    y h

/-! ### Section 5: Uniform BSS complexity classes (`FP_BSS`, `SumFP_BSS`) and tree classes -/

/-- A family of scalar functions over a field `K`: at size parameter `n`, a function
`(Fin (dim n) → K) → K`. -/
structure FieldFuncFamily (K : Type u) : Type u where
  /-- Input dimension at size parameter `n`. -/
  dim : ℕ → ℕ
  /-- Function evaluated at size parameter `n`. -/
  eval (n : ℕ) : (Fin (dim n) → K) → K

/-- Canonical coercion of a polynomial family `f : PolynomialFamily K` to its pointwise
`FieldFuncFamily K`. -/
@[expose] noncomputable def
    _root_.Cslib.Circuits.Arithmetic.PolynomialFamily.toFieldFuncFamily
    {K : Type u} [CommSemiring K]
    (f : PolynomialFamily K) : FieldFuncFamily K where
  dim := f.vars
  eval n x := MvPolynomial.eval x (f.poly n)

/-- Convert a Boolean witness vector `e : Fin w → Bool` into `{0, 1}`-valued field entries. -/
@[expose] def boolToField {K : Type u} [Zero K] [One K] {w : ℕ} (e : Fin w → Bool) : Fin w → K :=
  fun i => if e i then 1 else 0

/-- Uniform polynomial-time Blum–Shub–Smale function class `FP_K` ([BlumShubSmale1989;
Burgisser2000]): families of polynomially bounded input dimension computed by a single uniform
`BSSMachine K β` within time `T (f.dim n)` polynomially bounded in the input dimension `f.dim n`
(defaulting to `β = EqBranch` for `FP_K`, or `β = PosBranch` for ordered `FP_R^≤`). -/
@[expose, nolint defsWithUnderscore] def FP_BSS (K : Type u) [Field K]
    (β : Type := EqBranch) [BranchSem β K] : Set (FieldFuncFamily K) :=
  {f | PolynomiallyBounded f.dim ∧
    ∃ (M : BSSMachine K β) (T : ℕ → ℕ), PolynomiallyBounded T ∧
      ∀ n (x : Fin (f.dim n) → K), M.run (T (f.dim n)) x = .halted (f.eval n x)}

/-- Index-parameterized polynomial-depth algebraic computation tree function class
`FP_ADT_poly`: families of polynomially bounded input dimension computed by `AlgTree`s of depth
`T.depth ≤ d n` (allowing up to `2 ^ (d n)` leaves and `2 ^ (d n + 1) - 1` total nodes, with no
polynomial bound on tree size or restriction on hardcoded field constants). -/
@[expose, nolint defsWithUnderscore] def FP_ADT_poly (K : Type u) [Field K]
    (β : Type := EqBranch) [BranchSem β K] : Set (FieldFuncFamily K) :=
  {f | PolynomiallyBounded f.dim ∧
    ∃ d : ℕ → ℕ, PolynomiallyBounded d ∧
      ∀ n, ∃ T : AlgTree K (Fin (f.dim n)) (AlgArg K (Fin (f.dim n))) β,
        T.depth ≤ d n ∧ ∀ x, T.evalArg x = some (f.eval n x)}

/-- Bürgisser's uniform Boolean-sum counting class `∑·FP_K` ([Burgisser2000, Chapters 2 & 8]):
families of the form `f n x = ∑_{e ∈ {0, 1}^{w.eval (f.dim n)}} M(x, e)` where `w : Polynomial ℕ`
fixes a polynomial witness length in the input dimension `f.dim n` and `M` is a uniform
`BSSMachine K β` halting within time `T (f.dim n)` polynomially bounded in `f.dim n`. (Note: this
is Bürgisser's exponential Boolean-sum analogue of `#P`, distinct from Meer's discrete
root-counting `#P_K` [Meer2000].) -/
@[expose, nolint defsWithUnderscore] def SumFP_BSS (K : Type u) [Field K]
    (β : Type := EqBranch) [BranchSem β K] : Set (FieldFuncFamily K) :=
  {f | PolynomiallyBounded f.dim ∧
    ∃ (w : Polynomial ℕ) (M : BSSMachine K β) (T : ℕ → ℕ),
      PolynomiallyBounded T ∧
      ∀ n (x : Fin (f.dim n) → K),
        ∃ v : (Fin (w.eval (f.dim n)) → Bool) → K,
          (∀ e, M.run (T (f.dim n)) (Fin.append x (boolToField e)) = .halted (v e)) ∧
          f.eval n x = ∑ e : Fin (w.eval (f.dim n)) → Bool, v e}

/-- Index-parameterized polynomial-depth algebraic tree Boolean-sum class `SumFP_ADT_poly`:
families of the form `f n x = ∑_{e ∈ {0, 1}^{w n}} T_n(x, e)` for `AlgTree`s `T_n` of depth
`T_n.depth ≤ d n` (allowing up to `2 ^ (d n)` leaves and `2 ^ (d n + 1) - 1` total nodes, with no
polynomial bound on tree size or restriction on hardcoded field constants). -/
@[expose, nolint defsWithUnderscore] def SumFP_ADT_poly (K : Type u) [Field K]
    (β : Type := EqBranch) [BranchSem β K] : Set (FieldFuncFamily K) :=
  {f | PolynomiallyBounded f.dim ∧
    ∃ (w d : ℕ → ℕ), PolynomiallyBounded w ∧ PolynomiallyBounded d ∧
      ∀ n, ∃ T : AlgTree K (Fin (f.dim n + w n)) (AlgArg K (Fin (f.dim n + w n))) β,
        T.depth ≤ d n ∧
        ∀ x : Fin (f.dim n) → K,
          ∃ v : (Fin (w n) → Bool) → K,
            (∀ e, T.evalArg (Fin.append x (boolToField e)) = some (v e)) ∧
            f.eval n x = ∑ e : Fin (w n) → Bool, v e}

private theorem fin_append_zero_eq {α : Type*} {n : ℕ} (x : Fin n → α) (y : Fin 0 → α) :
    Fin.append x y = x := by
  funext i
  simpa only [Fin.append_left] using
    congrArg (Fin.append x y) (Fin.ext rfl : i = Fin.castAdd 0 i)

private theorem sumFP_witness_of_eq {K : Type u} [Field K] {β : Type} [BranchSem β K]
    {M : BSSMachine K β} {fuel d k k' : ℕ} (hk : k = k') {x : Fin d → K} {y : K}
    (h : ∃ v : (Fin k' → Bool) → K,
      (∀ e, M.run fuel (Fin.append x (boolToField e)) = .halted (v e)) ∧
      y = ∑ e : Fin k' → Bool, v e) :
    ∃ v : (Fin k → Bool) → K,
      (∀ e, M.run fuel (Fin.append x (boolToField e)) = .halted (v e)) ∧
      y = ∑ e : Fin k → Bool, v e :=
  hk ▸ h

private theorem mem_SumFP_BSS_of_sq_witness {K : Type u} [Field K]
    (poly : ∀ n, MvPolynomial (Fin (n * n)) K) (M : BSSMachine K) (c : ℕ)
    (v : ∀ n, (Fin (n * n) → K) → (Fin (n * n) → Bool) → K)
    (hrun : ∀ n (x : Fin (n * n) → K) (e : Fin (n * n) → Bool),
      M.run (c * (n * n + 1)) (Fin.append x (boolToField e)) = .halted (v n x e))
    (hsum : ∀ n (x : Fin (n * n) → K),
      MvPolynomial.eval x (poly n) = ∑ e : Fin (n * n) → Bool, v n x e) :
    (⟨fun n => n * n, poly⟩ : PolynomialFamily K).toFieldFuncFamily ∈ SumFP_BSS K := by
  refine ⟨PolynomiallyBounded.id.mul PolynomiallyBounded.id, Polynomial.X, M,
    fun m => c * (m + 1), PolynomiallyBounded.of_forall_le c 1 (fun _ => by simp),
    fun n x => ?_⟩
  refine sumFP_witness_of_eq Polynomial.eval_X ?_
  change Fin (n * n) → K at x
  change ∃ w : (Fin (n * n) → Bool) → K,
    (∀ e, M.run (c * (n * n + 1)) (Fin.append x (boolToField e)) = .halted (w e)) ∧
    MvPolynomial.eval x (poly n) = ∑ e : Fin (n * n) → Bool, w e
  exact ⟨v n x, hrun n x, hsum n x⟩

theorem FP_BSS_subset_FP_ADT_poly (K : Type u) [Field K] {β : Type} [BranchSem β K] :
    FP_BSS K β ⊆ FP_ADT_poly K β := by
  rintro f ⟨hdim, M, T, hT, hrun⟩
  exact ⟨hdim, fun n => T (f.dim n), hT.comp hdim, fun n =>
    ⟨M.unroll (f.dim n) (T (f.dim n)), M.depth_unroll_le _ _,
      fun x => M.evalArg_unroll_of_halted (hrun n x)⟩⟩

theorem FP_BSS_subset_SumFP_BSS (K : Type u) [Field K] {β : Type} [BranchSem β K] :
    FP_BSS K β ⊆ SumFP_BSS K β := by
  rintro f ⟨hdim, M, T, hT, hrun⟩
  refine ⟨hdim, 0, M, T, hT, fun n x => sumFP_witness_of_eq Polynomial.eval_zero ?_⟩
  exact ⟨fun _ => f.eval n x, fun e => by rw [fin_append_zero_eq]; exact hrun n x, by simp⟩

theorem FP_ADT_poly_subset_SumFP_ADT_poly (K : Type u) [Field K] {β : Type}
    [BranchSem β K] : FP_ADT_poly K β ⊆ SumFP_ADT_poly K β := by
  rintro f ⟨hdim, d, hd, htrees⟩
  refine ⟨hdim, fun _ => 0, d, PolynomiallyBounded.const 0, hd, fun n => ?_⟩
  obtain ⟨T, hTd, hTev⟩ := htrees n
  exact ⟨T, hTd, fun x => ⟨fun _ => f.eval n x,
    fun e => by rw [fin_append_zero_eq]; exact hTev x, by simp⟩⟩

theorem SumFP_BSS_subset_SumFP_ADT_poly (K : Type u) [Field K] {β : Type}
    [BranchSem β K] : SumFP_BSS K β ⊆ SumFP_ADT_poly K β := by
  rintro f ⟨hdim, w, M, T, hT, hsum⟩
  refine ⟨hdim, fun n => w.eval (f.dim n), fun n => T (f.dim n),
    (PolynomiallyBounded.polynomial_eval w).comp hdim, hT.comp hdim, fun n =>
    ⟨M.unroll (f.dim n + w.eval (f.dim n)) (T (f.dim n)), M.depth_unroll_le _ _, fun x => ?_⟩⟩
  obtain ⟨v, hv, hfeq⟩ := hsum n x
  exact ⟨v, fun e => M.evalArg_unroll_of_halted (hv e), hfeq⟩

/-! ### Section 6: Explicit uniform BSS machines for `permFamily` and `hcFamily` in `SumFP_BSS` -/

section UniformSumFPMachines

/-! #### 6.1 Uniform Ryser witness machine (`permFamily K ∈ SumFP_BSS K`) -/

/-- Explicit uniform `BSSMachine K` evaluating the padded Ryser inner witness on input
`(X, e) : Fin (n * n + n * n) → K` in `O(n²)` steps with zero divisions: returns `0` if any
padding witness bit `e_j` (`n ≤ j < n²`) is nonzero, and otherwise outputs
`(∏ j < n, (2 * e j - 1)) * ∏ i < n, ∑ j < n, e j * X (i, j)`.
Work registers (`Fin 4`): `0 = acc`, `1 = rowSum`, `2 = term`, `3 = tmp`.
Index registers (`Fin 7`): `0 = N`, `1 = n`, `2 = sq`, `3 = i`, `4 = j`, `5 = ptr`, `6 = rowBase`.
-/
@[expose] def ryserBSSMachine (K : Type u) [Ring K] : BSSMachine K where
  numWork := 4
  numIdx := 7
  prog := [
    -- Phase 1 (0..6): recover `n` and `sq = n * n` from `N = n * n + n * n`.
    .idxAdd 5 2 2,        -- 0: ptr := sq + sq
    .idxBranchEq 5 0 7,   -- 1: if ptr = N goto 7
    .idxAdd 2 2 1,        -- 2: sq := sq + n
    .idxAdd 2 2 1,        -- 3: sq := sq + n
    .idxInc 2,            -- 4: sq := sq + 1
    .idxInc 1,            -- 5: n := n + 1
    .goto 0,              -- 6
    -- Phase 1b (7..15): verify padding bits `tape[sq + j] = 0` for `n ≤ j < sq`; else halt `0`.
    .idxCopy 4 1,         -- 7: j := n
    .idxBranchEq 4 2 16,  -- 8: if j = sq goto 16
    .idxAdd 5 2 4,        -- 9: ptr := sq + j
    .load 2 5,            -- 10: term := tape[sq + j]
    .branch .zero 2 14,   -- 11: if term = 0 goto 14
    .constLoad 0 0,       -- 12: acc := 0
    .halt 0,              -- 13: halt 0
    .idxInc 4,            -- 14: j := j + 1
    .goto 8,              -- 15
    -- Phase 2 (16..27): acc := ∏_{j < n} (2 * e_j - 1)
    .constLoad 0 1,       -- 16: acc := 1
    .idxZero 4,           -- 17: j := 0
    .idxBranchEq 4 1 28,  -- 18: if j = n goto 28
    .idxAdd 5 2 4,        -- 19: ptr := sq + j
    .load 2 5,            -- 20: term := tape[sq + j]
    .constLoad 3 2,       -- 21: tmp := 2
    .arith .mul 2 3 2,    -- 22: term := 2 * term
    .constLoad 3 1,       -- 23: tmp := 1
    .arith .sub 2 2 3,    -- 24: term := term - 1
    .arith .mul 0 0 2,    -- 25: acc := acc * term
    .idxInc 4,            -- 26: j := j + 1
    .goto 18,             -- 27
    -- Phase 3 (28..46): for i = 0..n-1, acc *= ∑_{j < n} e_j * X(i, j)
    .idxZero 3,           -- 28: i := 0
    .idxZero 6,           -- 29: rowBase := 0
    .idxBranchEq 3 1 46,  -- 30: if i = n goto 46
    .constLoad 1 0,       -- 31: rowSum := 0
    .idxZero 4,           -- 32: j := 0
    .idxBranchEq 4 1 42,  -- 33: if j = n goto 42
    .idxAdd 5 2 4,        -- 34: ptr := sq + j
    .load 2 5,            -- 35: term := tape[sq + j]
    .idxAdd 5 6 4,        -- 36: ptr := rowBase + j
    .load 3 5,            -- 37: tmp := tape[rowBase + j]
    .arith .mul 2 2 3,    -- 38: term := term * tmp
    .arith .add 1 1 2,    -- 39: rowSum := rowSum + term
    .idxInc 4,            -- 40: j := j + 1
    .goto 33,             -- 41
    .arith .mul 0 0 1,    -- 42: acc := acc * rowSum
    .idxAdd 6 6 1,        -- 43: rowBase := rowBase + n
    .idxInc 3,            -- 44: i := i + 1
    .goto 30,             -- 45
    .halt 0               -- 46: halt acc
  ]

private theorem BSSMachine.reachIn_idxZero_pair {K : Type u} [Field K] {M : BSSMachine K}
    {pc : ℕ} {r₁ r₂ : Fin M.numIdx} {work : Fin M.numWork → K} {tape : ℕ → K}
    {idx : Fin M.numIdx → ℕ}
    (hp0 : M.prog[pc]? = some (.idxZero r₁)) (hp1 : M.prog[pc + 1]? = some (.idxZero r₂)) :
    M.ReachIn 2 ⟨pc, work, tape, idx⟩
      ⟨pc + 2, work, tape, Function.update (Function.update idx r₁ 0) r₂ 0⟩ :=
  ⟨⟨pc + 1, work, tape, Function.update idx r₁ 0⟩, BSSMachine.step_of_eq hp0 rfl,
    ⟨pc + 2, work, tape, Function.update (Function.update idx r₁ 0) r₂ 0⟩,
    BSSMachine.step_of_eq hp1 rfl, rfl⟩

private theorem BSSMachine.runFrom_one_halted_of_eq {K : Type u} [Field K] {M : BSSMachine K}
    {st : BSSState K M.numWork M.numIdx} {out : Fin M.numWork}
    (hp : M.prog[st.pc]? = some (.halt out)) :
    M.runFrom 1 st = .halted (st.work out) := by
  rw [BSSMachine.runFrom, BSSMachine.step_of_eq_halted hp rfl]

private theorem bss_findN_loop {K : Type u} [Field K] (M : BSSMachine K)
    {r0 r1 r2 r5 : Fin M.numIdx}
    (hdist : r0 ≠ r1 ∧ r0 ≠ r2 ∧ r0 ≠ r5 ∧ r1 ≠ r2 ∧ r1 ≠ r5 ∧ r2 ≠ r5 := by decide)
    (hp0 : M.prog[0]? = some (.idxAdd r5 r2 r2))
    (hp1 : M.prog[1]? = some (.idxBranchEq r5 r0 7))
    (hp2 : M.prog[2]? = some (.idxAdd r2 r2 r1))
    (hp3 : M.prog[3]? = some (.idxAdd r2 r2 r1))
    (hp4 : M.prog[4]? = some (.idxInc r2))
    (hp5 : M.prog[5]? = some (.idxInc r1))
    (hp6 : M.prog[6]? = some (.goto 0))
    (n : ℕ) (tape : ℕ → K) (work : Fin M.numWork → K) :
    ∀ k ≤ n, ∀ idx : Fin M.numIdx → ℕ,
      idx r0 = n * n + n * n → idx r1 = k → idx r2 = k * k →
      ∃ idx' : Fin M.numIdx → ℕ,
        idx' r0 = n * n + n * n ∧ idx' r1 = n ∧ idx' r2 = n * n ∧
        M.ReachIn (7 * (n - k) + 2) ⟨0, work, tape, idx⟩ ⟨7, work, tape, idx'⟩ := by
  rcases hdist with ⟨h01, h02, h05, h12, h15, h25⟩
  intro k hk
  induction hrem : n - k generalizing k with
  | zero =>
    intro idx h0 h1 h2
    have hkn : k = n := by omega
    rcases hkn.symm with rfl
    set idx1 := Function.update idx r5 (n * n + n * n)
    have hstep0 : M.step ⟨0, work, tape, idx⟩ = .next ⟨1, work, tape, idx1⟩ :=
      BSSMachine.step_of_eq hp0 (by simp [BSSInstr.exec, idx1, h2])
    have hstep1 : M.step ⟨1, work, tape, idx1⟩ = .next ⟨7, work, tape, idx1⟩ :=
      BSSMachine.step_of_eq hp1 (by simp [BSSInstr.exec, idx1, h05, h0])
    exact ⟨idx1, by simp [idx1, h05, h0], by simp [idx1, h15, h1], by simp [idx1, h25, h2],
      ⟨⟨1, work, tape, idx1⟩, hstep0, ⟨7, work, tape, idx1⟩, hstep1, rfl⟩⟩
  | succ r ih =>
    intro idx h0 h1 h2
    have hlt : k < n := by omega
    have hne : k * k + k * k ≠ n * n + n * n := by nlinarith
    set idx1 := Function.update idx r5 (k * k + k * k)
    set idx2 := Function.update idx1 r2 (k * k + k)
    set idx3 := Function.update idx2 r2 (k * k + k + k)
    set idx4 := Function.update idx3 r2 (k * k + k + k + 1)
    set idx5 := Function.update idx4 r1 (k + 1)
    have hstep7 : M.ReachIn 7 ⟨0, work, tape, idx⟩ ⟨0, work, tape, idx5⟩ :=
      ⟨⟨1, work, tape, idx1⟩,
        BSSMachine.step_of_eq hp0 (by simp [BSSInstr.exec, idx1, h2]),
       ⟨2, work, tape, idx1⟩,
        BSSMachine.step_of_eq hp1 (by simp [BSSInstr.exec, idx1, h05, h0, hne]),
       ⟨3, work, tape, idx2⟩,
        BSSMachine.step_of_eq hp2 (by simp [BSSInstr.exec, idx2, idx1, h15, h25, h1, h2]),
       ⟨4, work, tape, idx3⟩,
        BSSMachine.step_of_eq hp3 (by simp [BSSInstr.exec, idx3, idx2, idx1, h12, h15, h1]),
       ⟨5, work, tape, idx4⟩,
        BSSMachine.step_of_eq hp4 (by simp [BSSInstr.exec, idx4, idx3]),
       ⟨6, work, tape, idx5⟩,
        BSSMachine.step_of_eq hp5
          (by simp [BSSInstr.exec, idx5, idx4, idx3, idx2, idx1, h12, h15, h1]),
       ⟨0, work, tape, idx5⟩, BSSMachine.step_of_eq hp6 rfl, rfl⟩
    obtain ⟨idx', h0', h1', h2', hrest⟩ := ih (k + 1) (by omega) (by omega) idx5
      (by simp [idx5, idx4, idx3, idx2, idx1, h01, h02, h05, h0])
      (by simp [idx5])
      (by
        simp only [idx5, Function.update_of_ne h12.symm, idx4, Function.update_self]
        ring)
    exact ⟨idx', h0', h1', h2', by
      rw [show 7 * (r + 1) + 2 = 7 + (7 * r + 2) by omega]
      exact hstep7.trans hrest⟩

private theorem ryser_findN {K : Type u} [Field K] (n : ℕ) (tape : ℕ → K) (work : Fin 4 → K) :
    ∀ k ≤ n, ∀ idx : Fin 7 → ℕ,
      idx 0 = n * n + n * n → idx 1 = k → idx 2 = k * k →
      ∃ idx' : Fin 7 → ℕ,
        idx' 0 = n * n + n * n ∧ idx' 1 = n ∧ idx' 2 = n * n ∧
        (ryserBSSMachine K).ReachIn (7 * (n - k) + 2)
          ⟨0, work, tape, idx⟩ ⟨7, work, tape, idx'⟩ :=
  bss_findN_loop (ryserBSSMachine K) (r0 := (0 : Fin 7)) (r1 := (1 : Fin 7)) (r2 := (2 : Fin 7))
    (r5 := (5 : Fin 7)) (by dsimp [ryserBSSMachine]; decide) rfl rfl rfl rfl rfl rfl rfl
    n tape work

private theorem ryser_padCheck {K : Type u} [Field K] (n : ℕ) (tape : ℕ → K) :
    ∀ k ≤ n * n, ∀ (work : Fin 4 → K) (idx : Fin 7 → ℕ),
      idx 1 = n → idx 2 = n * n → idx 4 = k →
      ((∀ j ∈ Finset.Ico k (n * n), tape (n * n + j) = 0) →
        ∃ (work' : Fin 4 → K) (idx' : Fin 7 → ℕ),
          idx' 1 = n ∧ idx' 2 = n * n ∧
          (ryserBSSMachine K).ReachIn (6 * (n * n - k) + 1)
            ⟨8, work, tape, idx⟩ ⟨16, work', tape, idx'⟩) ∧
      ((∃ j ∈ Finset.Ico k (n * n), tape (n * n + j) ≠ 0) →
        ∃ (t : ℕ) (work' : Fin 4 → K) (idx' : Fin 7 → ℕ),
          t ≤ 6 * (n * n - k) + 5 ∧ work' 0 = 0 ∧
          (ryserBSSMachine K).ReachIn t ⟨8, work, tape, idx⟩ ⟨13, work', tape, idx'⟩) := by
  intro k hk
  induction hrem : n * n - k generalizing k with
  | zero =>
    intro work idx h1 h2 h4
    have hkn : k = n * n := by omega
    rcases hkn.symm with rfl
    refine ⟨fun _ => ⟨work, idx, h1, h2, ⟨⟨16, work, tape, idx⟩, ?_, rfl⟩⟩,
      fun ⟨j, hj, _⟩ => by simp at hj⟩
    exact BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h2, h4])
  | succ r ih =>
    intro work idx h1 h2 h4
    have hlt : k < n * n := by omega
    have hne : k ≠ n * n := by omega
    set idx1 := Function.update idx 5 (n * n + k)
    set w1 := Function.update work 2 (tape (n * n + k))
    have hpre : (ryserBSSMachine K).ReachIn 3 ⟨8, work, tape, idx⟩ ⟨11, w1, tape, idx1⟩ :=
      ⟨⟨9, work, tape, idx⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h2, h4, hne]),
        ⟨10, work, tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx1, h2, h4]),
        ⟨11, w1, tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w1, idx1]), rfl⟩
    by_cases hzk : tape (n * n + k) = 0
    · set idx2 := Function.update idx1 4 (k + 1)
      have hstep6 : (ryserBSSMachine K).ReachIn 6 ⟨8, work, tape, idx⟩ ⟨8, w1, tape, idx2⟩ := by
        have hpost : (ryserBSSMachine K).ReachIn 3 ⟨11, w1, tape, idx1⟩ ⟨8, w1, tape, idx2⟩ :=
          ⟨⟨14, w1, tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w1, hzk]),
            ⟨15, w1, tape, idx2⟩,
            BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx2, idx1, h4]),
            ⟨8, w1, tape, idx2⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩
        exact hpre.trans hpost
      obtain ⟨hOk, hFail⟩ := ih (k + 1) (by omega) (by omega) w1 idx2
        (by simp [idx2, idx1, h1]) (by simp [idx2, idx1, h2]) (by simp [idx2])
      refine ⟨fun hall => ?_, fun hex => ?_⟩
      · obtain ⟨work', idx', h1', h2', hrest⟩ :=
          hOk fun j hj => hall j (Finset.mem_Ico.2 ⟨by linarith [(Finset.mem_Ico.1 hj).1],
            (Finset.mem_Ico.1 hj).2⟩)
        exact ⟨work', idx', h1', h2', by
          rw [show 6 * (r + 1) + 1 = 6 + (6 * r + 1) by omega]; exact hstep6.trans hrest⟩
      · rcases hex with ⟨j, hj, hnz⟩
        have hjk : j ≠ k := fun h => hnz (h ▸ hzk)
        obtain ⟨t, work', idx', ht, hw0, hrest⟩ :=
          hFail ⟨j, Finset.mem_Ico.2 ⟨by have := (Finset.mem_Ico.1 hj).1; omega,
            (Finset.mem_Ico.1 hj).2⟩, hnz⟩
        exact ⟨6 + t, work', idx', by omega, hw0, hstep6.trans hrest⟩
    · refine ⟨fun hall => absurd (hall k (Finset.mem_Ico.2 ⟨le_rfl, hlt⟩)) hzk, fun _ => ?_⟩
      set w2 := Function.update w1 0 (0 : K)
      have hfail2 : (ryserBSSMachine K).ReachIn 2 ⟨11, w1, tape, idx1⟩ ⟨13, w2, tape, idx1⟩ :=
        ⟨⟨12, w1, tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w1, hzk]),
          ⟨13, w2, tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w2]), rfl⟩
      exact ⟨5, w2, idx1, by omega, by simp [w2], hpre.trans hfail2⟩

private theorem ryser_signLoop {K : Type u} [Field K] (n : ℕ) (tape : ℕ → K) :
    ∀ k ≤ n, ∀ (work : Fin 4 → K) (idx : Fin 7 → ℕ),
      idx 1 = n → idx 2 = n * n → idx 4 = k →
      ∃ (work' : Fin 4 → K) (idx' : Fin 7 → ℕ),
        work' 0 = work 0 * ∏ j ∈ Finset.Ico k n, (2 * tape (n * n + j) - 1) ∧
        idx' 1 = n ∧ idx' 2 = n * n ∧
        (ryserBSSMachine K).ReachIn (10 * (n - k) + 1)
          ⟨18, work, tape, idx⟩ ⟨28, work', tape, idx'⟩ := by
  intro k hk
  induction hrem : n - k generalizing k with
  | zero =>
    intro work idx h1 h2 h4
    have hkn : k = n := by omega
    rcases hkn.symm with rfl
    refine ⟨work, idx, by simp, h1, h2, ?_⟩
    refine ⟨⟨28, work, tape, idx⟩, ?_, rfl⟩
    exact BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h4])
  | succ r ih =>
    intro work idx h1 h2 h4
    have hlt : k < n := by omega
    have hne : k ≠ n := by omega
    set idx1 := Function.update idx 5 (n * n + k)
    set w1 := Function.update work 2 (tape (n * n + k))
    set w2 := Function.update w1 3 (2 : K)
    set w3 := Function.update w2 2 ((2 : K) * tape (n * n + k))
    set w4 := Function.update w3 3 (1 : K)
    set w5 := Function.update w4 2 ((2 : K) * tape (n * n + k) - 1)
    set w6 := Function.update w5 0 (work 0 * ((2 : K) * tape (n * n + k) - 1))
    set idx2 := Function.update idx1 4 (k + 1)
    have hstep10 : (ryserBSSMachine K).ReachIn 10 ⟨18, work, tape, idx⟩ ⟨18, w6, tape, idx2⟩ :=
      ⟨⟨19, work, tape, idx⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h4, hne]),
        ⟨20, work, tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx1, h2, h4]),
        ⟨21, w1, tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w1, idx1]),
        ⟨22, w2, tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w2]),
        ⟨23, w3, tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w3, w2, w1]),
        ⟨24, w4, tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w4]),
        ⟨25, w5, tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w5, w4, w3]),
        ⟨26, w6, tape, idx1⟩, BSSMachine.step_of_eq rfl
          (by simp [BSSInstr.exec, w6, w5, w4, w3, w2, w1]),
        ⟨27, w6, tape, idx2⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx2, idx1, h4]),
        ⟨18, w6, tape, idx2⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩
    obtain ⟨work', idx', hw0, h1', h2', hrest⟩ := ih (k + 1) (by omega) (by omega) w6 idx2
      (by simp [idx2, idx1, h1]) (by simp [idx2, idx1, h2]) (by simp [idx2])
    refine ⟨work', idx', ?_, h1', h2', ?_⟩
    · rw [← Finset.insert_Ico_succ_left_eq_Ico hlt, Order.succ_eq_add_one,
        Finset.prod_insert (by simp), ← mul_assoc, hw0]
      simp [w6]
    · rw [show 10 * (r + 1) + 1 = 10 + (10 * r + 1) by omega]; exact hstep10.trans hrest

private theorem ryser_innerLoop {K : Type u} [Field K] (n i : ℕ) (tape : ℕ → K) :
    ∀ k ≤ n, ∀ (work : Fin 4 → K) (idx : Fin 7 → ℕ),
      idx 1 = n → idx 2 = n * n → idx 3 = i → idx 4 = k → idx 6 = i * n →
      ∃ (work' : Fin 4 → K) (idx' : Fin 7 → ℕ),
        work' 0 = work 0 ∧
        work' 1 = work 1 + ∑ j ∈ Finset.Ico k n, tape (n * n + j) * tape (i * n + j) ∧
        idx' 1 = n ∧ idx' 2 = n * n ∧ idx' 3 = i ∧ idx' 6 = i * n ∧
        (ryserBSSMachine K).ReachIn (9 * (n - k) + 1)
          ⟨33, work, tape, idx⟩ ⟨42, work', tape, idx'⟩ := by
  intro k hk
  induction hrem : n - k generalizing k with
  | zero =>
    intro work idx h1 h2 h3 h4 h6
    have hkn : k = n := by omega
    rcases hkn.symm with rfl
    refine ⟨work, idx, rfl, by simp, h1, h2, h3, h6, ⟨⟨42, work, tape, idx⟩, ?_, rfl⟩⟩
    exact BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h4])
  | succ r ih =>
    intro work idx h1 h2 h3 h4 h6
    have hlt : k < n := by omega
    have hne : k ≠ n := by omega
    set idx1 := Function.update idx 5 (n * n + k)
    set w1 := Function.update work 2 (tape (n * n + k))
    set idx2 := Function.update idx1 5 (i * n + k)
    set w2 := Function.update w1 3 (tape (i * n + k))
    set w3 := Function.update w2 2 (tape (n * n + k) * tape (i * n + k))
    set w4 := Function.update w3 1 (work 1 + tape (n * n + k) * tape (i * n + k))
    set idx3 := Function.update idx2 4 (k + 1)
    have hstep9 : (ryserBSSMachine K).ReachIn 9 ⟨33, work, tape, idx⟩ ⟨33, w4, tape, idx3⟩ :=
      ⟨⟨34, work, tape, idx⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h4, hne]),
        ⟨35, work, tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx1, h2, h4]),
        ⟨36, w1, tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w1, idx1]),
        ⟨37, w1, tape, idx2⟩, BSSMachine.step_of_eq rfl
          (by simp [BSSInstr.exec, idx2, idx1, h6, h4]),
        ⟨38, w2, tape, idx2⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w2, idx2]),
        ⟨39, w3, tape, idx2⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w3, w2, w1]),
        ⟨40, w4, tape, idx2⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w4, w3, w2, w1]),
        ⟨41, w4, tape, idx3⟩, BSSMachine.step_of_eq rfl
          (by simp [BSSInstr.exec, idx3, idx2, idx1, h4]),
        ⟨33, w4, tape, idx3⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩
    obtain ⟨work', idx', hw0, hw1, h1', h2', h3', h6', hrest⟩ :=
      ih (k + 1) (by omega) (by omega) w4 idx3
        (by simp [idx3, idx2, idx1, h1]) (by simp [idx3, idx2, idx1, h2])
        (by simp [idx3, idx2, idx1, h3]) (by simp [idx3]) (by simp [idx3, idx2, idx1, h6])
    refine ⟨work', idx', by rw [hw0]; simp [w4, w3, w2, w1], ?_, h1', h2', h3', h6', ?_⟩
    · rw [← Finset.insert_Ico_succ_left_eq_Ico hlt, Order.succ_eq_add_one,
        Finset.sum_insert (by simp), ← add_assoc, hw1]
      simp [w4]
    · rw [show 9 * (r + 1) + 1 = 9 + (9 * r + 1) by omega]; exact hstep9.trans hrest

private theorem ryser_outerLoop {K : Type u} [Field K] (n : ℕ) (tape : ℕ → K) :
    ∀ k ≤ n, ∀ (work : Fin 4 → K) (idx : Fin 7 → ℕ),
      idx 1 = n → idx 2 = n * n → idx 3 = k → idx 6 = k * n →
      ∃ (work' : Fin 4 → K) (idx' : Fin 7 → ℕ),
        work' 0 = work 0 *
          ∏ i ∈ Finset.Ico k n, ∑ j ∈ Finset.range n, tape (n * n + j) * tape (i * n + j) ∧
        (ryserBSSMachine K).ReachIn ((9 * n + 8) * (n - k) + 1)
          ⟨30, work, tape, idx⟩ ⟨46, work', tape, idx'⟩ := by
  intro k hk
  induction hrem : n - k generalizing k with
  | zero =>
    intro work idx h1 h2 h3 h6
    have hkn : k = n := by omega
    rcases hkn.symm with rfl
    refine ⟨work, idx, by simp, ⟨⟨46, work, tape, idx⟩, ?_, rfl⟩⟩
    exact BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h3])
  | succ r ih =>
    intro work idx h1 h2 h3 h6
    have hlt : k < n := by omega
    have hne : k ≠ n := by omega
    set w0 := Function.update work 1 (0 : K)
    set idx0 := Function.update idx 4 0
    have hpre : (ryserBSSMachine K).ReachIn 3 ⟨30, work, tape, idx⟩ ⟨33, w0, tape, idx0⟩ :=
      ⟨⟨31, work, tape, idx⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h3, hne]),
        ⟨32, w0, tape, idx⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w0]),
        ⟨33, w0, tape, idx0⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx0]), rfl⟩
    obtain ⟨w1, idx1, hw10, hw11, h1', h2', h3', h6', hinner⟩ :=
      ryser_innerLoop n k tape 0 (Nat.zero_le n) w0 idx0 (by simp [idx0, h1]) (by simp [idx0, h2])
        (by simp [idx0, h3]) (by simp [idx0]) (by simp [idx0, h6])
    simp only [Nat.sub_zero, Nat.Ico_zero_eq_range] at hinner hw11
    have hw10' : w1 0 = work 0 := by rw [hw10]; simp [w0]
    have hw11' : w1 1 = ∑ j ∈ Finset.range n, tape (n * n + j) * tape (k * n + j) := by
      rw [hw11]; simp [w0]
    set w2 := Function.update w1 0 (w1 0 * w1 1)
    set idx2 := Function.update idx1 6 (k * n + n)
    set idx3 := Function.update idx2 3 (k + 1)
    have hpost : (ryserBSSMachine K).ReachIn 4 ⟨42, w1, tape, idx1⟩ ⟨30, w2, tape, idx3⟩ :=
      ⟨⟨43, w2, tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w2]),
        ⟨44, w2, tape, idx2⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx2, h6', h1']),
        ⟨45, w2, tape, idx3⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx3, idx2, h3']),
        ⟨30, w2, tape, idx3⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩
    obtain ⟨work', idx', hw', hrest⟩ := ih (k + 1) (by omega) (by omega) w2 idx3
      (by simp [idx3, idx2, h1']) (by simp [idx3, idx2, h2']) (by simp [idx3])
      (by simp only [idx3, Function.update_of_ne (by decide : (6 : Fin 7) ≠ 3), idx2,
            Function.update_self]; ring)
    refine ⟨work', idx', ?_, ?_⟩
    · rw [← Finset.insert_Ico_succ_left_eq_Ico hlt, Order.succ_eq_add_one,
        Finset.prod_insert (by simp), ← mul_assoc, hw']
      simp [w2, hw10', hw11']
    · rw [show (9 * n + 8) * (r + 1) + 1 = 3 + (9 * n + 1) + 4 + ((9 * n + 8) * r + 1) by ring]
      exact ((hpre.trans hinner).trans hpost).trans hrest

private def ryserPadBits (n : ℕ) (e : Fin n → Bool) : Fin (n * n) → Bool :=
  fun j => if hj : j.val < n then e ⟨j.val, hj⟩ else false

private theorem ryserPadBits_injective (n : ℕ) : Function.Injective (ryserPadBits n) := by
  intro e₁ e₂ h
  funext j
  have hj : j.val < n * n := by nlinarith [j.isLt]
  have := congrFun h ⟨j.val, hj⟩
  simpa [ryserPadBits, j.isLt] using this

private noncomputable def ryserPaddedVal {K : Type u} [Field K] (n : ℕ) (x : Fin (n * n) → K)
    (e : Fin (n * n) → Bool) : K :=
  if ∀ j : Fin (n * n), n ≤ j.val → e j = false then
    MvPolynomial.eval
      (Fin.append x (boolToField (fun j : Fin n => e ⟨j.val, by nlinarith [j.isLt]⟩)))
      (ryserPoly K n)
  else 0

/-- **Uniform BSS membership of the permanent in Bürgisser's `∑·FP_K`:** over every field `K`,
`(permFamily K).toFieldFuncFamily ∈ SumFP_BSS K`, witnessed by the explicit uniform `O(n²)`-time
machine `ryserBSSMachine K` with polynomial witness length `w = X` (`n²` bits, zero-checked on
padding indices `n ≤ j < n²`). -/
theorem permFamily_mem_SumFP_BSS (K : Type u) [Field K] :
    (permFamily K).toFieldFuncFamily ∈ SumFP_BSS K := by
  refine mem_SumFP_BSS_of_sq_witness (fun n => (genericMatrix K n).permanent)
    (ryserBSSMachine K) 80 (fun n x e => ryserPaddedVal n x e) (fun n x e => ?_) (fun n x => ?_)
  · set inp : Fin (n * n + n * n) → K := Fin.append x (boolToField e)
    set st0 : BSSState K 4 7 := (ryserBSSMachine K).initState inp
    obtain ⟨idx1, _, h1_1, h1_2, hfind⟩ :=
      ryser_findN n st0.tape st0.work 0 (Nat.zero_le n) st0.idx
        (by simp [st0, BSSMachine.initState]) (by simp [st0, BSSMachine.initState])
        (by simp [st0, BSSMachine.initState])
    set idx_pad := Function.update idx1 4 n
    have hcopy : (ryserBSSMachine K).ReachIn 1 ⟨7, st0.work, st0.tape, idx1⟩
        ⟨8, st0.work, st0.tape, idx_pad⟩ :=
      ⟨⟨8, st0.work, st0.tape, idx_pad⟩,
        BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx_pad, h1_1]), rfl⟩
    obtain ⟨hpadOk, hpadFail⟩ := ryser_padCheck n st0.tape n (by nlinarith) st0.work idx_pad
      (by simp [idx_pad, h1_1]) (by simp [idx_pad, h1_2]) (by simp [idx_pad])
    have htape_e (j : Fin (n * n)) :
        st0.tape (n * n + j.val) = if e j then 1 else 0 := by
      have hlt : n * n + j.val < n * n + n * n := Nat.add_lt_add_left j.isLt _
      have heq : (⟨n * n + j.val, hlt⟩ : Fin (n * n + n * n)) = Fin.natAdd (n * n) j :=
        Fin.ext rfl
      simp only [st0, BSSMachine.initState, hlt, ↓reduceDIte, heq, inp, Fin.append_right,
        boolToField]
    by_cases hpad : ∀ j : Fin (n * n), n ≤ j.val → e j = false
    · have hzeroIco : ∀ j ∈ Finset.Ico n (n * n), st0.tape (n * n + j) = 0 := by
        intro j hj
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.1 hj
        rw [htape_e ⟨j, hhi⟩, hpad ⟨j, hhi⟩ hlo]
        simp
      obtain ⟨w_p, idx_p, hp1, hp2, hpad_r⟩ := hpadOk hzeroIco
      set w_init := Function.update w_p 0 (1 : K)
      set idx_init := Function.update idx_p 4 0
      have hsetup1 : (ryserBSSMachine K).ReachIn 2 ⟨16, w_p, st0.tape, idx_p⟩
          ⟨18, w_init, st0.tape, idx_init⟩ :=
        ⟨⟨17, w_init, st0.tape, idx_p⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w_init]),
          ⟨18, w_init, st0.tape, idx_init⟩,
          BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx_init]), rfl⟩
      obtain ⟨w2, idx2, hw20, h2_1, h2_2, hsign⟩ :=
        ryser_signLoop n st0.tape 0 (Nat.zero_le n) w_init idx_init
          (by simp [idx_init, hp1]) (by simp [idx_init, hp2]) (by simp [idx_init])
      set idx3 := Function.update idx2 3 0
      set idx4 := Function.update idx3 6 0
      have hsetup2 : (ryserBSSMachine K).ReachIn 2 ⟨28, w2, st0.tape, idx2⟩
          ⟨30, w2, st0.tape, idx4⟩ :=
        BSSMachine.reachIn_idxZero_pair rfl rfl
      obtain ⟨w3, idx5, hw30, houter⟩ :=
        ryser_outerLoop n st0.tape 0 (Nat.zero_le n) w2 idx4
          (by simp [idx4, idx3, h2_1]) (by simp [idx4, idx3, h2_2]) (by simp [idx4, idx3])
          (by simp [idx4])
      have hrun : (ryserBSSMachine K).runFrom (80 * (n * n + 1)) st0 = .halted (w3 0) :=
        BSSMachine.runFrom_halted_mono
          ((BSSMachine.runFrom_add_of_reachIn
            ((((((hfind.trans hcopy).trans hpad_r).trans hsetup1).trans hsign).trans
              hsetup2).trans houter)).trans (BSSMachine.runFrom_one_halted_of_eq rfl))
          (by simp only [Nat.sub_zero]; nlinarith [Nat.sub_le (n * n) n])
      have hval : w3 0 = ryserPaddedVal n x e := by
        rw [ryserPaddedVal, ite_eq_left hpad]
        set e' : Fin n → Bool := fun j => e ⟨j.val, by nlinarith [j.isLt]⟩
        simp only [Nat.Ico_zero_eq_range] at hw20 hw30
        rw [hw30, hw20, show w_init 0 = 1 from by simp [w_init], one_mul]
        simp only [ryserPoly, map_mul, map_prod, map_sub, map_ofNat, map_one, map_sum, eval_X]
        have htape_e' (j : Fin n) :
            st0.tape (n * n + j.val) = Fin.append x (boolToField e') (Fin.natAdd (n * n) j) := by
          rw [htape_e ⟨j.val, by nlinarith [j.isLt]⟩]
          simp [e', boolToField]
        congr 1
        · rw [← Fin.prod_univ_eq_prod_range (fun j => 2 * st0.tape (n * n + j) - 1) n]
          exact Finset.prod_congr rfl fun j _ => by rw [htape_e' j]
        · rw [← Fin.prod_univ_eq_prod_range
            (fun i => ∑ j ∈ Finset.range n, st0.tape (n * n + j) * st0.tape (i * n + j)) n]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Fin.sum_univ_eq_sum_range (fun j =>
              st0.tape (n * n + j) * st0.tape (i.val * n + j)) n]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hlt2 : i.val * n + j.val < n * n + n * n := by nlinarith [i.isLt, j.isLt]
          have heq2 : (⟨i.val * n + j.val, hlt2⟩ : Fin (n * n + n * n)) =
              Fin.castAdd (n * n) (finProdFinEquiv (i, j)) := by
            ext
            simp [finProdFinEquiv]
            ring
          rw [htape_e' j]
          simp [st0, BSSMachine.initState, hlt2, heq2, inp]
      rwa [hval] at hrun
    · push Not at hpad
      rcases hpad with ⟨j, hj_lo, hj_ne⟩
      have hnz : st0.tape (n * n + j.val) ≠ 0 := by
        rw [htape_e j, Bool.eq_true_of_not_eq_false hj_ne]
        simp
      obtain ⟨t, wf, idxf, ht, hwf0, hfail_r⟩ :=
        hpadFail ⟨j.val, Finset.mem_Ico.2 ⟨hj_lo, j.isLt⟩, hnz⟩
      rw [ryserPaddedVal, ite_eq_right fun h => hj_ne (h j hj_lo)]
      have hrun : (ryserBSSMachine K).runFrom (80 * (n * n + 1)) st0 = .halted (wf 0) :=
        BSSMachine.runFrom_halted_mono
          ((BSSMachine.runFrom_add_of_reachIn ((hfind.trans hcopy).trans hfail_r)).trans
            (BSSMachine.runFrom_one_halted_of_eq rfl))
          (by simp only [Nat.sub_zero]; nlinarith [Nat.sub_le (n * n) n])
      rwa [hwf0] at hrun
  · rw [← booleanSum_ryserPoly (R := K) n, booleanSum, map_sum]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (ryserPadBits n))),
      Finset.sum_image (ryserPadBits_injective n).injOn]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [ryserPaddedVal, ite_eq_left fun j hj => by simp [ryserPadBits, show ¬ j.val < n by omega]]
      have he_eq : (fun j : Fin n => ryserPadBits n e ⟨j.val, by nlinarith [j.isLt]⟩) = e :=
        funext fun j => by simp [ryserPadBits, j.isLt]
      rw [he_eq]
      have hev : (MvPolynomial.eval x : MvPolynomial (Fin (n * n)) K →+* K).comp
          (projection (booleanAssignment e)).toRingHom =
          MvPolynomial.eval (Fin.append x (boolToField e)) := by
        ext i
        · simp
        · refine Fin.addCases (fun a => by simp [booleanAssignment])
            (fun b => by cases hb : e b <;> simp [booleanAssignment, boolToField, hb]) i
      exact (congrArg (fun φ : MvPolynomial (Fin (n * n + n)) K →+* K => φ (ryserPoly K n))
        hev).symm
    · intro e _ he
      rw [ryserPaddedVal, ite_eq_right fun hpad => he <| Finset.mem_image.2
        ⟨fun j : Fin n => e ⟨j.val, by nlinarith [j.isLt]⟩, Finset.mem_univ _, funext fun j => by
          by_cases hj : j.val < n
          · simp [ryserPadBits, hj]
          · simp [ryserPadBits, hj, hpad j (by omega)]⟩]

/-! #### 6.2 Uniform Hamiltonian-cycle witness machine (`hcFamily K ∈ SumFP_BSS K`) -/

/-- Explicit uniform `BSSMachine K` evaluating the Hamiltonian-cycle permutation-table witness on
input `(X, e) : Fin (n * n + n * n) → K` in `O(n²)` steps over **every** field `K` (including
characteristic `2`, using integer counters rather than field-characteristic sums).
Work registers (`Fin 2`): `0 = acc`, `1 = tmp`.
Index registers (`Fin 10`): `0 = N`, `1 = n`, `2 = sq`, `3 = i`, `4 = u`, `5 = ptr`, `6 = base`,
`7 = cnt/v`, `8 = one`, `9 = aux`. -/
@[expose] def hcBSSMachine (K : Type u) [Ring K] : BSSMachine K where
  numWork := 2
  numIdx := 10
  prog := [
    -- Phase 1 (0..6): recover `n`, `sq = n * n` from `N = sq + sq`
    .idxAdd 5 2 2,        -- 0: ptr := sq + sq
    .idxBranchEq 5 0 7,   -- 1: if ptr = N goto 7
    .idxAdd 2 2 1,        -- 2: sq := sq + n
    .idxAdd 2 2 1,        -- 3: sq := sq + n
    .idxInc 2,            -- 4: sq := sq + 1
    .idxInc 1,            -- 5: n := n + 1
    .goto 0,              -- 6
    -- Setup & n = 0 & e(0,0) check (7..12)
    .constLoad 0 1,       -- 7: acc := 1
    .idxZero 8,           -- 8: one := 0
    .idxBranchEq 1 8 81,  -- 9: if n = 0 goto 81 (halt 0 with acc = 1)
    .idxInc 8,            -- 10: one := 1
    .load 1 2,            -- 11: tmp := tape[sq] = e(0, 0)
    .branch .zero 1 79,   -- 12: if tmp = 0 goto 79 (haltZero)
    -- Phase 2 (13..30): verify every row i < n has exactly one u < n with e(i, u) ≠ 0
    .idxZero 3,           -- 13: i := 0
    .idxZero 6,           -- 14: base := 0
    .idxBranchEq 3 1 31,  -- 15: if i = n goto 31
    .idxZero 7,           -- 16: cnt := 0
    .idxZero 4,           -- 17: u := 0
    .idxBranchEq 4 1 26,  -- 18: if u = n goto 26
    .idxAdd 5 2 6,        -- 19: ptr := sq + base
    .idxAdd 5 5 4,        -- 20: ptr := sq + base + u
    .load 1 5,            -- 21: tmp := tape[ptr]
    .branch .zero 1 24,   -- 22: if tmp = 0 goto 24
    .idxInc 7,            -- 23: cnt := cnt + 1
    .idxInc 4,            -- 24: u := u + 1
    .goto 18,             -- 25
    .idxBranchEq 7 8 28,  -- 26: if cnt = 1 goto 28
    .goto 79,             -- 27: goto haltZero
    .idxAdd 6 6 1,        -- 28: base := base + n
    .idxInc 3,            -- 29: i := i + 1
    .goto 15,             -- 30
    -- Phase 3 (31..48): verify every col u < n has exactly one i < n with e(i, u) ≠ 0
    .idxZero 4,           -- 31: u := 0
    .idxBranchEq 4 1 49,  -- 32: if u = n goto 49
    .idxZero 7,           -- 33: cnt := 0
    .idxZero 3,           -- 34: i := 0
    .idxZero 6,           -- 35: base := 0
    .idxBranchEq 3 1 45,  -- 36: if i = n goto 45
    .idxAdd 5 2 6,        -- 37: ptr := sq + base
    .idxAdd 5 5 4,        -- 38: ptr := sq + base + u
    .load 1 5,            -- 39: tmp := tape[ptr]
    .branch .zero 1 42,   -- 40: if tmp = 0 goto 42
    .idxInc 7,            -- 41: cnt := cnt + 1
    .idxAdd 6 6 1,        -- 42: base := base + n
    .idxInc 3,            -- 43: i := i + 1
    .goto 36,             -- 44
    .idxBranchEq 7 8 47,  -- 45: if cnt = 1 goto 47
    .goto 79,             -- 46: goto haltZero
    .idxInc 4,            -- 47: u := u + 1
    .goto 32,             -- 48
    -- Phase 4 (49..78): multiply edges X(π i, π (finRotate n i)) for i = 0..n-1
    .idxZero 3,           -- 49: i := 0
    .idxZero 6,           -- 50: base := 0
    .idxBranchEq 3 1 81,  -- 51: if i = n goto 81 (halt acc)
    .idxZero 4,           -- 52: u := 0
    .idxZero 9,           -- 53: aux := 0 (= u * n)
    .idxAdd 5 2 6,        -- 54: ptr := sq + base
    .idxAdd 5 5 4,        -- 55: ptr := sq + base + u
    .load 1 5,            -- 56: tmp := tape[ptr]
    .branch .zero 1 59,   -- 57: if tmp = 0 goto 59
    .goto 62,             -- 58: found u!
    .idxInc 4,            -- 59: u := u + 1
    .idxAdd 9 9 1,        -- 60: aux := aux + n
    .goto 54,             -- 61
    .idxInc 3,            -- 62: i := i + 1
    .idxAdd 6 6 1,        -- 63: base := base + n
    .idxBranchEq 3 1 66,  -- 64: if i = n goto 66
    .goto 67,             -- 65
    .idxZero 6,           -- 66: base := 0 (wrap to position 0)
    .idxZero 7,           -- 67: v := 0
    .idxAdd 5 2 6,        -- 68: ptr := sq + base
    .idxAdd 5 5 7,        -- 69: ptr := sq + base + v
    .load 1 5,            -- 70: tmp := tape[ptr]
    .branch .zero 1 73,   -- 71: if tmp = 0 goto 73
    .goto 75,             -- 72: found v!
    .idxInc 7,            -- 73: v := v + 1
    .goto 68,             -- 74
    .idxAdd 5 9 7,        -- 75: ptr := aux + v (= u * n + v)
    .load 1 5,            -- 76: tmp := tape[ptr]
    .arith .mul 0 0 1,    -- 77: acc := acc * tmp
    .goto 51,             -- 78
    -- HaltZero (79..80) and HaltAcc (81)
    .constLoad 0 0,       -- 79: acc := 0
    .halt 0,              -- 80
    .halt 0               -- 81
  ]

private def hcOrderBits (n : ℕ) (π : Equiv.Perm (Fin n)) : Fin (n * n) → Bool :=
  fun q => decide (π (finProdFinEquiv.symm q).1 = (finProdFinEquiv.symm q).2)

private theorem hcOrderBits_injective (n : ℕ) : Function.Injective (hcOrderBits n) := by
  intro π π' h
  exact Equiv.ext fun i => Eq.symm (of_decide_eq_true <| by
    simpa only [hcOrderBits, Equiv.symm_apply_apply, decide_true] using
      (congrFun h (finProdFinEquiv (i, π i))).symm)

private theorem hc_findN {K : Type u} [Field K] (n : ℕ) (tape : ℕ → K) (work : Fin 2 → K) :
    ∀ k ≤ n, ∀ idx : Fin 10 → ℕ,
      idx 0 = n * n + n * n → idx 1 = k → idx 2 = k * k →
      ∃ idx' : Fin 10 → ℕ,
        idx' 1 = n ∧ idx' 2 = n * n ∧
        (hcBSSMachine K).ReachIn (7 * (n - k) + 2) ⟨0, work, tape, idx⟩ ⟨7, work, tape, idx'⟩ := by
  intro k hk idx h0 h1 h2
  obtain ⟨idx', _, h1', h2', hr⟩ :=
    bss_findN_loop (hcBSSMachine K) (r0 := (0 : Fin 10)) (r1 := (1 : Fin 10)) (r2 := (2 : Fin 10))
      (r5 := (5 : Fin 10)) (by dsimp [hcBSSMachine]; decide) rfl rfl rfl rfl rfl rfl rfl
      n tape work k hk idx h0 h1 h2
  exact ⟨idx', h1', h2', hr⟩

private theorem hc_load_entry {K : Type u} [Field K] {pc : ℕ} {r : Fin 10} (hr5 : r ≠ 5)
    (hp0 : (hcBSSMachine K).prog[pc]? = some (.idxAdd (5 : Fin 10) (2 : Fin 10) (6 : Fin 10)))
    (hp1 : (hcBSSMachine K).prog[pc + 1]? = some (.idxAdd (5 : Fin 10) (5 : Fin 10) r))
    (hp2 : (hcBSSMachine K).prog[pc + 2]? = some (.load (1 : Fin 2) (5 : Fin 10)))
    (work : Fin 2 → K) (tape : ℕ → K) (idx : Fin 10 → ℕ) :
    (hcBSSMachine K).ReachIn 3 ⟨pc, work, tape, idx⟩
      ⟨pc + 3, Function.update work (1 : Fin 2) (tape (idx 2 + idx 6 + idx r)), tape,
        Function.update idx (5 : Fin 10) (idx 2 + idx 6 + idx r)⟩ := by
  set idx1 := Function.update idx 5 (idx 2 + idx 6)
  set idx2 := Function.update idx 5 (idx 2 + idx 6 + idx r)
  have hupd : Function.update idx1 5 (idx1 5 + idx1 r) = idx2 := by
    simp [idx1, idx2, Function.update_of_ne hr5, Function.update_idem]
  refine ⟨⟨pc + 1, work, tape, idx1⟩, BSSMachine.step_of_eq hp0 rfl,
    ⟨pc + 2, work, tape, idx2⟩, BSSMachine.step_of_eq hp1 (by simp [BSSInstr.exec, hupd]),
    ⟨pc + 3, Function.update work (1 : Fin 2) (tape (idx 2 + idx 6 + idx r)), tape, idx2⟩,
    BSSMachine.step_of_eq hp2 (by simp [BSSInstr.exec, idx2, Nat.add_assoc]; rfl), rfl⟩

private theorem hc_branch_inc_cnt {K : Type u} [Field K] [DecidableEq K] {pc : ℕ}
    (hp0 : (hcBSSMachine K).prog[pc]? = some (.branch .zero (1 : Fin 2) (pc + 2)))
    (hp1 : (hcBSSMachine K).prog[pc + 1]? = some (.idxInc (7 : Fin 10)))
    (work : Fin 2 → K) (tape : ℕ → K) (idx : Fin 10 → ℕ) :
    ∃ (tb : ℕ) (idxB : Fin 10 → ℕ), tb ≤ 2 ∧
      (∀ r : Fin 10, r ≠ 7 → idxB r = idx r) ∧
      idxB 7 = idx 7 + (if work 1 = 0 then 0 else 1) ∧
      (hcBSSMachine K).ReachIn tb ⟨pc, work, tape, idx⟩ ⟨pc + 2, work, tape, idxB⟩ := by
  classical
  by_cases hw : work 1 = 0
  · exact ⟨1, idx, by omega, fun _ _ => rfl, by simp [hw],
      ⟨⟨pc + 2, work, tape, idx⟩, BSSMachine.step_of_eq hp0 (by simp [BSSInstr.exec, hw]), rfl⟩⟩
  · set idx3 := Function.update idx 7 (idx 7 + 1)
    exact ⟨2, idx3, le_rfl, fun r hr => Function.update_of_ne hr _ _, by simp [idx3, hw],
      ⟨⟨pc + 1, work, tape, idx⟩, BSSMachine.step_of_eq hp0 (by simp [BSSInstr.exec, hw]),
        ⟨pc + 2, work, tape, idx3⟩, BSSMachine.step_of_eq hp1 rfl, rfl⟩⟩

private theorem hc_check_one_abort {K : Type u} [Field K] {pc : ℕ}
    (hp0 : (hcBSSMachine K).prog[pc]? = some (.idxBranchEq (7 : Fin 10) (8 : Fin 10) (pc + 2)))
    (hp1 : (hcBSSMachine K).prog[pc + 1]? = some (.goto 79))
    (work : Fin 2 → K) (tape : ℕ → K) (idx : Fin 10 → ℕ) (hne : idx 7 ≠ idx 8) :
    (hcBSSMachine K).ReachIn 2 ⟨pc, work, tape, idx⟩ ⟨79, work, tape, idx⟩ :=
  ⟨⟨pc + 1, work, tape, idx⟩, BSSMachine.step_of_eq hp0 (by simp [BSSInstr.exec, hne]),
    ⟨79, work, tape, idx⟩, BSSMachine.step_of_eq hp1 rfl, rfl⟩

private theorem hc_ico_loop {K : Type u} [Field K] (n pcStart pcExit stepBound : ℕ)
    (tape : ℕ → K) (Inv : ℕ → (Fin 10 → ℕ) → Prop) (P : ℕ → Prop)
    (hdone : ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ), Inv n idx →
      (hcBSSMachine K).ReachIn 1 ⟨pcStart, work, tape, idx⟩ ⟨pcExit, work, tape, idx⟩)
    (hstep : ∀ k < n, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ), Inv k idx →
      (P k → ∃ (t : ℕ) (w' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        t ≤ stepBound ∧ w' 0 = work 0 ∧ Inv (k + 1) idx' ∧
        (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨pcStart, w', tape, idx'⟩) ∧
      (¬ P k → ∃ (t : ℕ) (w' : Fin 2 → K) (idx' : Fin 10 → ℕ), t ≤ stepBound + 2 ∧
        (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨79, w', tape, idx'⟩)) :
    ∀ k ≤ n, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ), Inv k idx →
      ((∀ i ∈ Finset.Ico k n, P i) →
        ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
          t ≤ stepBound * (n - k) + 1 ∧ work' 0 = work 0 ∧ Inv n idx' ∧
          (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨pcExit, work', tape, idx'⟩) ∧
      ((∃ i ∈ Finset.Ico k n, ¬ P i) →
        ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
          t ≤ stepBound * (n - k) + 2 ∧
          (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨79, work', tape, idx'⟩) := by
  classical
  intro k hk
  induction hrem : n - k generalizing k with
  | zero =>
    intro work idx hinv
    have hkn : k = n := by omega
    rcases hkn.symm with rfl
    exact ⟨fun _ => ⟨1, work, idx, by omega, rfl, hinv, hdone work idx hinv⟩,
      fun ⟨i, hi, _⟩ => by have := Finset.mem_Ico.mp hi; omega⟩
  | succ r ih =>
    intro work idx hinv
    have hlt : k < n := by omega
    have hbound : stepBound * (r + 1) = stepBound * r + stepBound := by ring
    obtain ⟨hok, hfail⟩ := hstep k hlt work idx hinv
    by_cases hPk : P k
    · obtain ⟨ts, w1, idx1, hts, hw1, hinv1, hstep_r⟩ := hok hPk
      obtain ⟨ihOk, ihFail⟩ := ih (k + 1) (by omega) (by omega) w1 idx1 hinv1
      refine ⟨fun hall => ?_, fun ⟨i, hi, hni⟩ => ?_⟩
      · obtain ⟨tr, w', idx', htr, hw', hinv', hrest⟩ := ihOk fun i hi =>
          hall i (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hi).1; omega,
            (Finset.mem_Ico.mp hi).2⟩)
        exact ⟨ts + tr, w', idx', by omega, hw'.trans hw1, hinv', hstep_r.trans hrest⟩
      · have hik : i ≠ k := fun h => hni (h ▸ hPk)
        obtain ⟨tr, w', idx', htr, hrest⟩ := ihFail ⟨i,
          Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hi).1; omega,
            (Finset.mem_Ico.mp hi).2⟩, hni⟩
        exact ⟨ts + tr, w', idx', by omega, hstep_r.trans hrest⟩
    · refine ⟨fun hall => absurd (hall k (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)) hPk, fun _ => ?_⟩
      obtain ⟨tf, wf, idxf, htf, hfail_r⟩ := hfail hPk
      exact ⟨tf, wf, idxf, by omega, hfail_r⟩

private theorem card_filter_Ico_succ_left {K : Type u} [Zero K] [DecidableEq K]
    (f : ℕ → K) {k n : ℕ} (hlt : k < n) :
    #{u ∈ Finset.Ico k n | f u ≠ 0} =
      (if f k = 0 then 0 else 1) + #{u ∈ Finset.Ico (k + 1) n | f u ≠ 0} := by
  rw [← Finset.insert_Ico_succ_left_eq_Ico hlt, Order.succ_eq_add_one, Finset.filter_insert]
  by_cases h0 : f k = 0
  · simp [h0]
  · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp)]
    omega

private def hcGridInv (n r c rowOff : ℕ) (f : Fin 10 → ℕ) : Prop :=
  f 1 = n ∧ f 2 = n * n ∧ f 3 = r ∧ f 4 = c ∧ f 6 = rowOff ∧ f 8 = 1

private theorem hc_count_loop {K : Type u} [Field K] [DecidableEq K]
    (n pcStart pcExit postSteps : ℕ) (rLoop : Fin 10) (tape : ℕ → K) (addr : ℕ → ℕ)
    (Inv : ℕ → (Fin 10 → ℕ) → Prop)
    (hInv_eq : ∀ k idx, Inv k idx → idx 1 = n ∧ idx rLoop = k ∧ idx 2 + idx 6 + idx 4 = addr k)
    (hpost : ∀ k < n, ∀ (work : Fin 2 → K) (idx idxB : Fin 10 → ℕ),
      Inv k idx → (∀ r : Fin 10, r ≠ 7 → idxB r = Function.update idx 5 (addr k) r) →
      ∃ idxN : Fin 10 → ℕ, Inv (k + 1) idxN ∧ idxN 7 = idxB 7 ∧
        (hcBSSMachine K).ReachIn postSteps ⟨pcStart + 6, work, tape, idxB⟩
          ⟨pcStart, work, tape, idxN⟩)
    (hp_br : (hcBSSMachine K).prog[pcStart]? = some (.idxBranchEq rLoop (1 : Fin 10) pcExit) :=
      by rfl)
    (hp_l0 :
      (hcBSSMachine K).prog[pcStart + 1]? = some (.idxAdd (5 : Fin 10) (2 : Fin 10) (6 : Fin 10)) :=
        by rfl)
    (hp_l1 :
      (hcBSSMachine K).prog[pcStart + 2]? = some (.idxAdd (5 : Fin 10) (5 : Fin 10) (4 : Fin 10)) :=
        by rfl)
    (hp_l2 : (hcBSSMachine K).prog[pcStart + 3]? = some (.load (1 : Fin 2) (5 : Fin 10)) := by rfl)
    (hp_b0 :
      (hcBSSMachine K).prog[pcStart + 4]? = some (.branch .zero (1 : Fin 2) (pcStart + 6)) :=
        by rfl)
    (hp_b1 : (hcBSSMachine K).prog[pcStart + 5]? = some (.idxInc (7 : Fin 10)) := by rfl) :
    ∀ k ≤ n, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ), Inv k idx →
      ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        t ≤ (postSteps + 6) * (n - k) + 1 ∧ work' 0 = work 0 ∧ Inv n idx' ∧
        idx' 7 = idx 7 + #{u ∈ Finset.Ico k n | tape (addr u) ≠ 0} ∧
        (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨pcExit, work', tape, idx'⟩ := by
  classical
  intro k hk
  induction hrem : n - k generalizing k with
  | zero =>
    intro work idx hInv
    have hkn : k = n := by omega
    rcases hkn.symm with rfl
    obtain ⟨h1, hr, _⟩ := hInv_eq n idx hInv
    exact ⟨1, work, idx, by omega, rfl, hInv, by simp,
      ⟨⟨pcExit, work, tape, idx⟩,
        BSSMachine.step_of_eq hp_br (by simp [BSSInstr.exec, h1, hr]), rfl⟩⟩
  | succ r ih =>
    intro work idx hInv
    have hlt : k < n := by omega
    obtain ⟨h1, hr, haddr⟩ := hInv_eq k idx hInv
    have hne : k ≠ n := by omega
    have hbr0 : (hcBSSMachine K).ReachIn 1 ⟨pcStart, work, tape, idx⟩
        ⟨pcStart + 1, work, tape, idx⟩ :=
      ⟨⟨pcStart + 1, work, tape, idx⟩,
        BSSMachine.step_of_eq hp_br (by simp [BSSInstr.exec, h1, hr, hne]), rfl⟩
    have hload := hc_load_entry (K := K) (pc := pcStart + 1) (r := 4) (by decide)
      hp_l0 hp_l1 hp_l2 work tape idx
    rw [haddr] at hload
    set w1 := Function.update work 1 (tape (addr k))
    set idx2 := Function.update idx 5 (addr k)
    obtain ⟨tb, idxB, htb, hb_ne, hb7, hbr⟩ :=
      hc_branch_inc_cnt (K := K) (pc := pcStart + 4) hp_b0 hp_b1 w1 tape idx2
    obtain ⟨idxN, hInvN, hN7, hpost_r⟩ := hpost k hlt w1 idx idxB hInv hb_ne
    obtain ⟨t, work', idx', ht, hw0, hInv', h7', hrest⟩ :=
      ih (k + 1) (by omega) (by omega) w1 idxN hInvN
    refine ⟨1 + 3 + tb + postSteps + t, work', idx', by nlinarith, by rw [hw0]; simp [w1], hInv',
      ?_, (((hbr0.trans hload).trans hbr).trans hpost_r).trans hrest⟩
    rw [h7', card_filter_Ico_succ_left (fun u => tape (addr u)) hlt, hN7, hb7]
    simp only [w1, idx2, Function.update_self, Function.update_of_ne (by decide : (7 : Fin 10) ≠ 5)]
    omega

private theorem hc_rowCount {K : Type u} [Field K] [DecidableEq K] (n i : ℕ) (tape : ℕ → K)
    (k : ℕ) (hk : k ≤ n) (work : Fin 2 → K) (idx : Fin 10 → ℕ)
    (h1 : idx 1 = n) (h2 : idx 2 = n * n) (h3 : idx 3 = i) (h4 : idx 4 = k)
    (h6 : idx 6 = i * n) (h8 : idx 8 = 1) :
    ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
      t ≤ 8 * (n - k) + 1 ∧ work' 0 = work 0 ∧
      idx' 1 = n ∧ idx' 2 = n * n ∧ idx' 3 = i ∧ idx' 6 = i * n ∧ idx' 8 = 1 ∧
      idx' 7 = idx 7 + #{u ∈ Finset.Ico k n | tape (n * n + i * n + u) ≠ 0} ∧
      (hcBSSMachine K).ReachIn t ⟨18, work, tape, idx⟩ ⟨26, work', tape, idx'⟩ := by
  have hstep : ∀ j < n, ∀ (w : Fin 2 → K) (f idxB : Fin 10 → ℕ), hcGridInv n i j (i * n) f →
      (∀ r : Fin 10, r ≠ 7 → idxB r = Function.update f 5 (n * n + i * n + j) r) →
      ∃ idxN : Fin 10 → ℕ, hcGridInv n i (j + 1) (i * n) idxN ∧ idxN 7 = idxB 7 ∧
        (hcBSSMachine K).ReachIn 2 ⟨24, w, tape, idxB⟩ ⟨18, w, tape, idxN⟩ := by
    intro j _ w f idxB ⟨f1, f2, f3, f4, f6, f8⟩ hb
    set idxN := Function.update idxB 4 (j + 1)
    exact ⟨idxN, ⟨by simp [idxN, hb 1 (by decide), f1], by simp [idxN, hb 2 (by decide), f2],
        by simp [idxN, hb 3 (by decide), f3], by simp [idxN],
        by simp [idxN, hb 6 (by decide), f6], by simp [idxN, hb 8 (by decide), f8]⟩,
      by simp [idxN],
      ⟨⟨25, w, tape, idxN⟩,
        BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idxN, hb 4 (by decide), f4]),
        ⟨18, w, tape, idxN⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩⟩
  obtain ⟨t, w', idx', ht, hw0, ⟨h1', h2', h3', _, h6', h8'⟩, h7', hr⟩ :=
    (hc_count_loop n 18 26 2 4 tape (fun u => n * n + i * n + u) (fun j => hcGridInv n i j (i * n))
      (fun _ _ ⟨f1, f2, _, f4, f6, _⟩ => ⟨f1, f4, by rw [f2, f6, f4]⟩) hstep)
      k hk work idx ⟨h1, h2, h3, h4, h6, h8⟩
  exact ⟨t, w', idx', ht, hw0, h1', h2', h3', h6', h8', h7', hr⟩

private theorem hc_colCount {K : Type u} [Field K] [DecidableEq K] (n u : ℕ) (tape : ℕ → K)
    (k : ℕ) (hk : k ≤ n) (work : Fin 2 → K) (idx : Fin 10 → ℕ)
    (h1 : idx 1 = n) (h2 : idx 2 = n * n) (h3 : idx 3 = k) (h4 : idx 4 = u)
    (h6 : idx 6 = k * n) (h8 : idx 8 = 1) :
    ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
      t ≤ 9 * (n - k) + 1 ∧ work' 0 = work 0 ∧
      idx' 1 = n ∧ idx' 2 = n * n ∧ idx' 4 = u ∧ idx' 8 = 1 ∧
      idx' 7 = idx 7 + #{i ∈ Finset.Ico k n | tape (n * n + i * n + u) ≠ 0} ∧
      (hcBSSMachine K).ReachIn t ⟨36, work, tape, idx⟩ ⟨45, work', tape, idx'⟩ := by
  have hstep : ∀ j < n, ∀ (w : Fin 2 → K) (f idxB : Fin 10 → ℕ), hcGridInv n j u (j * n) f →
      (∀ r : Fin 10, r ≠ 7 → idxB r = Function.update f 5 (n * n + j * n + u) r) →
      ∃ idxN : Fin 10 → ℕ, hcGridInv n (j + 1) u ((j + 1) * n) idxN ∧ idxN 7 = idxB 7 ∧
        (hcBSSMachine K).ReachIn 3 ⟨42, w, tape, idxB⟩ ⟨36, w, tape, idxN⟩ := by
    intro j _ w f idxB ⟨f1, f2, f3, f4, f6, f8⟩ hb
    set idxC := Function.update idxB 6 (j * n + n)
    set idxN := Function.update idxC 3 (j + 1)
    exact ⟨idxN, ⟨by simp [idxN, idxC, hb 1 (by decide), f1],
        by simp [idxN, idxC, hb 2 (by decide), f2], by simp [idxN],
        by simp [idxN, idxC, hb 4 (by decide), f4],
        by simp only [idxN, Function.update_of_ne (by decide : (6 : Fin 10) ≠ 3), idxC,
          Function.update_self]; ring,
        by simp [idxN, idxC, hb 8 (by decide), f8]⟩,
      by simp [idxN, idxC],
      ⟨⟨43, w, tape, idxC⟩,
        BSSMachine.step_of_eq rfl
          (by simp [BSSInstr.exec, idxC, hb 6 (by decide), hb 1 (by decide), f6, f1]),
        ⟨44, w, tape, idxN⟩,
        BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idxN, idxC, hb 3 (by decide), f3]),
        ⟨36, w, tape, idxN⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩⟩
  obtain ⟨t, w', idx', ht, hw0, ⟨h1', h2', _, h4', _, h8'⟩, h7', hr⟩ :=
    (hc_count_loop n 36 45 3 3 tape (fun i => n * n + i * n + u) (fun j => hcGridInv n j u (j * n))
      (fun _ _ ⟨f1, f2, f3, f4, f6, _⟩ => ⟨f1, f3, by rw [f2, f6, f4]⟩) hstep)
      k hk work idx ⟨h1, h2, h3, h4, h6, h8⟩
  exact ⟨t, w', idx', ht, hw0, h1', h2', h4', h8', h7', hr⟩

private theorem hc_rowLoop {K : Type u} [Field K] [DecidableEq K] (n : ℕ) (tape : ℕ → K) :
    ∀ k ≤ n, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ),
      idx 1 = n → idx 2 = n * n → idx 3 = k → idx 6 = k * n → idx 8 = 1 →
      ((∀ i ∈ Finset.Ico k n, #{u ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} = 1) →
        ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
          t ≤ (8 * n + 8) * (n - k) + 1 ∧ work' 0 = work 0 ∧
          idx' 1 = n ∧ idx' 2 = n * n ∧ idx' 8 = 1 ∧
          (hcBSSMachine K).ReachIn t ⟨15, work, tape, idx⟩ ⟨31, work', tape, idx'⟩) ∧
      ((∃ i ∈ Finset.Ico k n, #{u ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} ≠ 1) →
        ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
          t ≤ (8 * n + 8) * (n - k) + 2 ∧
          (hcBSSMachine K).ReachIn t ⟨15, work, tape, idx⟩ ⟨79, work', tape, idx'⟩) := by
  classical
  let Inv (k : ℕ) (idx : Fin 10 → ℕ) : Prop :=
    idx 1 = n ∧ idx 2 = n * n ∧ idx 3 = k ∧ idx 6 = k * n ∧ idx 8 = 1
  have hloop := hc_ico_loop n 15 31 (8 * n + 8) tape Inv
    (fun i => #{u ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} = 1)
    (fun work idx ⟨h1, _, h3, _, _⟩ =>
      ⟨⟨31, work, tape, idx⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h3]), rfl⟩)
    (fun k hlt work idx ⟨h1, h2, h3, h6, h8⟩ => by
      have hne : k ≠ n := by omega
      have h15 : (hcBSSMachine K).ReachIn 1 ⟨15, work, tape, idx⟩ ⟨16, work, tape, idx⟩ :=
        ⟨⟨16, work, tape, idx⟩,
          BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h3, hne]), rfl⟩
      have h16 : (hcBSSMachine K).ReachIn 2 ⟨16, work, tape, idx⟩
          ⟨18, work, tape, Function.update (Function.update idx (7 : Fin 10) 0) (4 : Fin 10) 0⟩ :=
        BSSMachine.reachIn_idxZero_pair rfl rfl
      set idx2 := Function.update (Function.update idx 7 0) 4 0
      obtain ⟨tc, w1, idx3, htc, hw0, h1', h2', h3', h6', h8', h7', hcnt⟩ :=
        hc_rowCount n k tape 0 (Nat.zero_le n) work idx2
          (by simp [idx2, h1]) (by simp [idx2, h2]) (by simp [idx2, h3]) (by simp [idx2])
          (by simp [idx2, h6]) (by simp [idx2, h8])
      simp only [Nat.sub_zero, Nat.Ico_zero_eq_range] at htc h7'
      have h7eq : idx3 7 = #{u ∈ Finset.range n | tape (n * n + k * n + u) ≠ 0} := by
        simpa [idx2] using h7'
      refine ⟨fun hk1 => ?_, fun hk1 => ?_⟩
      · set idx4 := Function.update idx3 6 (k * n + n)
        set idx5 := Function.update idx4 3 (k + 1)
        have hpost : (hcBSSMachine K).ReachIn 4 ⟨26, w1, tape, idx3⟩ ⟨15, w1, tape, idx5⟩ :=
          ⟨⟨28, w1, tape, idx3⟩,
            BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h7eq, hk1, h8']),
            ⟨29, w1, tape, idx4⟩,
            BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx4, h6', h1']),
            ⟨30, w1, tape, idx5⟩,
            BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx5, idx4, h3']),
            ⟨15, w1, tape, idx5⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩
        exact ⟨1 + 2 + tc + 4, w1, idx5, by omega, hw0,
          ⟨by simp [idx5, idx4, h1'], by simp [idx5, idx4, h2'], by simp [idx5],
            by
              simp only [idx5, Function.update_of_ne (by decide : (6 : Fin 10) ≠ 3), idx4,
                Function.update_self]
              ring,
            by simp [idx5, idx4, h8']⟩,
          (((h15.trans h16).trans hcnt).trans hpost)⟩
      · exact ⟨1 + 2 + tc + 2, w1, idx3, by omega,
          (((h15.trans h16).trans hcnt).trans
            (hc_check_one_abort (pc := 26) rfl rfl w1 tape idx3
              (by rw [h7eq, h8']; exact hk1)))⟩)
  intro k hk work idx h1 h2 h3 h6 h8
  obtain ⟨hok, hfail⟩ := hloop k hk work idx ⟨h1, h2, h3, h6, h8⟩
  exact ⟨fun hall => by
    obtain ⟨t, w', idx', ht, hw', ⟨h1', h2', _, _, h8'⟩, hr⟩ := hok hall
    exact ⟨t, w', idx', ht, hw', h1', h2', h8', hr⟩, hfail⟩

private theorem hc_colLoop {K : Type u} [Field K] [DecidableEq K] (n : ℕ) (tape : ℕ → K) :
    ∀ k ≤ n, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ),
      idx 1 = n → idx 2 = n * n → idx 4 = k → idx 8 = 1 →
      ((∀ u ∈ Finset.Ico k n, #{i ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} = 1) →
        ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
          t ≤ (9 * n + 9) * (n - k) + 1 ∧ work' 0 = work 0 ∧
          idx' 1 = n ∧ idx' 2 = n * n ∧
          (hcBSSMachine K).ReachIn t ⟨32, work, tape, idx⟩ ⟨49, work', tape, idx'⟩) ∧
      ((∃ u ∈ Finset.Ico k n, #{i ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} ≠ 1) →
        ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
          t ≤ (9 * n + 9) * (n - k) + 2 ∧
          (hcBSSMachine K).ReachIn t ⟨32, work, tape, idx⟩ ⟨79, work', tape, idx'⟩) := by
  classical
  let Inv (k : ℕ) (idx : Fin 10 → ℕ) : Prop :=
    idx 1 = n ∧ idx 2 = n * n ∧ idx 4 = k ∧ idx 8 = 1
  have hloop := hc_ico_loop n 32 49 (9 * n + 9) tape Inv
    (fun u => #{i ∈ Finset.range n | tape (n * n + i * n + u) ≠ 0} = 1)
    (fun work idx ⟨h1, _, h4, _⟩ =>
      ⟨⟨49, work, tape, idx⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h4]), rfl⟩)
    (fun k hlt work idx ⟨h1, h2, h4, h8⟩ => by
      have hne : k ≠ n := by omega
      have h32 : (hcBSSMachine K).ReachIn 1 ⟨32, work, tape, idx⟩ ⟨33, work, tape, idx⟩ :=
        ⟨⟨33, work, tape, idx⟩,
          BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h4, hne]), rfl⟩
      have h33 : (hcBSSMachine K).ReachIn 2 ⟨33, work, tape, idx⟩
          ⟨35, work, tape, Function.update (Function.update idx (7 : Fin 10) 0) (3 : Fin 10) 0⟩ :=
        BSSMachine.reachIn_idxZero_pair rfl rfl
      set idx2 := Function.update (Function.update idx 7 0) 3 0
      set idx3 := Function.update idx2 6 0
      have h35 : (hcBSSMachine K).ReachIn 1 ⟨35, work, tape, idx2⟩ ⟨36, work, tape, idx3⟩ :=
        ⟨⟨36, work, tape, idx3⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩
      obtain ⟨tc, w1, idx4, htc, hw0, h1', h2', h4', h8', h7', hcnt⟩ :=
        hc_colCount n k tape 0 (Nat.zero_le n) work idx3
          (by simp [idx3, idx2, h1]) (by simp [idx3, idx2, h2]) (by simp [idx3, idx2])
          (by simp [idx3, idx2, h4]) (by simp [idx3]) (by simp [idx3, idx2, h8])
      simp only [Nat.sub_zero, Nat.Ico_zero_eq_range] at htc h7'
      have h7eq : idx4 7 = #{i ∈ Finset.range n | tape (n * n + i * n + k) ≠ 0} := by
        simpa [idx3, idx2] using h7'
      refine ⟨fun hk1 => ?_, fun hk1 => ?_⟩
      · set idx5 := Function.update idx4 4 (k + 1)
        have hpost : (hcBSSMachine K).ReachIn 3 ⟨45, w1, tape, idx4⟩ ⟨32, w1, tape, idx5⟩ :=
          ⟨⟨47, w1, tape, idx4⟩,
            BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h7eq, hk1, h8']),
            ⟨48, w1, tape, idx5⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx5, h4']),
            ⟨32, w1, tape, idx5⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩
        exact ⟨1 + 2 + 1 + tc + 3, w1, idx5, by omega, hw0,
          ⟨by simp [idx5, h1'], by simp [idx5, h2'], by simp [idx5], by simp [idx5, h8']⟩,
          ((((h32.trans h33).trans h35).trans hcnt).trans hpost)⟩
      · exact ⟨1 + 2 + 1 + tc + 2, w1, idx4, by omega,
          ((((h32.trans h33).trans h35).trans hcnt).trans
            (hc_check_one_abort (pc := 45) rfl rfl w1 tape idx4 (by rw [h7eq, h8']; exact hk1)))⟩)
  intro k hk work idx h1 h2 h4 h8
  obtain ⟨hok, hfail⟩ := hloop k hk work idx ⟨h1, h2, h4, h8⟩
  exact ⟨fun hall => by
    obtain ⟨t, w', idx', ht, hw', ⟨h1', h2', _, _⟩, hr⟩ := hok hall
    exact ⟨t, w', idx', ht, hw', h1', h2', hr⟩, hfail⟩

private theorem hc_find_loop {K : Type u} [Field K]
    (n b target pcStart pcExit missSteps : ℕ) (r : Fin 10) (hr5 : r ≠ 5) (tape : ℕ → K)
    (Inv : ℕ → (Fin 10 → ℕ) → Prop)
    (hzero : ∀ u < target, tape (n * n + b + u) = 0) (hnz : tape (n * n + b + target) ≠ 0)
    (hp_l0 :
      (hcBSSMachine K).prog[pcStart]? = some (.idxAdd (5 : Fin 10) (2 : Fin 10) (6 : Fin 10)))
    (hp_l1 : (hcBSSMachine K).prog[pcStart + 1]? = some (.idxAdd (5 : Fin 10) (5 : Fin 10) r))
    (hp_l2 : (hcBSSMachine K).prog[pcStart + 2]? = some (.load (1 : Fin 2) (5 : Fin 10)))
    (hp_br :
      (hcBSSMachine K).prog[pcStart + 3]? = some (.branch .zero (1 : Fin 2) (pcStart + 5)))
    (hp_hit : (hcBSSMachine K).prog[pcStart + 4]? = some (.goto pcExit))
    (hInv_eq : ∀ u f, Inv u f → f 2 = n * n ∧ f 6 = b ∧ f r = u)
    (hInv_5 : ∀ u f v, Inv u f → Inv u (Function.update f 5 v))
    (hmiss : ∀ u < target, ∀ (w : Fin 2 → K) (f : Fin 10 → ℕ), Inv u f →
      ∃ f' : Fin 10 → ℕ, Inv (u + 1) f' ∧
        (hcBSSMachine K).ReachIn missSteps
          ⟨pcStart + 5, w, tape, Function.update f (5 : Fin 10) (n * n + b + u)⟩
          ⟨pcStart, w, tape, f'⟩) :
    ∀ u ≤ target, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ), Inv u idx →
      ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        t ≤ (missSteps + 4) * (target - u) + 5 ∧ work' 0 = work 0 ∧ Inv target idx' ∧
        (hcBSSMachine K).ReachIn t ⟨pcStart, work, tape, idx⟩ ⟨pcExit, work', tape, idx'⟩ := by
  intro u hu
  induction hrem : target - u generalizing u with
  | zero =>
    intro work idx hInv
    have hut : u = target := by omega
    rcases hut.symm with rfl
    obtain ⟨h2, h6, hr⟩ := hInv_eq target idx hInv
    have hload :=
      hc_load_entry (K := K) (pc := pcStart) (r := r) hr5 hp_l0 hp_l1 hp_l2 work tape idx
    rw [h2, h6, hr] at hload
    set w1 := Function.update work 1 (tape (n * n + b + target))
    set idx2 := Function.update idx 5 (n * n + b + target)
    have htail : (hcBSSMachine K).ReachIn 2 ⟨pcStart + 3, w1, tape, idx2⟩
        ⟨pcExit, w1, tape, idx2⟩ :=
      ⟨⟨pcStart + 4, w1, tape, idx2⟩,
        BSSMachine.step_of_eq hp_br (by simp [BSSInstr.exec, w1, hnz]),
        ⟨pcExit, w1, tape, idx2⟩, BSSMachine.step_of_eq hp_hit rfl, rfl⟩
    exact ⟨3 + 2, w1, idx2, by omega, by simp [w1], hInv_5 target idx _ hInv, hload.trans htail⟩
  | succ rem ih =>
    intro work idx hInv
    have hlt : u < target := by omega
    have hz : tape (n * n + b + u) = 0 := hzero u hlt
    obtain ⟨h2, h6, hr⟩ := hInv_eq u idx hInv
    have hload :=
      hc_load_entry (K := K) (pc := pcStart) (r := r) hr5 hp_l0 hp_l1 hp_l2 work tape idx
    rw [h2, h6, hr] at hload
    set w1 := Function.update work 1 (tape (n * n + b + u))
    set idx2 := Function.update idx 5 (n * n + b + u)
    have hbr : (hcBSSMachine K).ReachIn 1 ⟨pcStart + 3, w1, tape, idx2⟩
        ⟨pcStart + 5, w1, tape, idx2⟩ :=
      ⟨⟨pcStart + 5, w1, tape, idx2⟩, BSSMachine.step_of_eq hp_br (by simp [BSSInstr.exec, w1, hz]),
        rfl⟩
    obtain ⟨idx', hInv', hmiss_r⟩ := hmiss u hlt w1 idx hInv
    obtain ⟨t, work', idx'', ht, hw0, hInv'', hrest⟩ :=
      ih (u + 1) (by omega) (by omega) w1 idx' hInv'
    exact ⟨3 + 1 + missSteps + t, work', idx'', by nlinarith, by rw [hw0]; simp [w1], hInv'',
      ((hload.trans hbr).trans hmiss_r).trans hrest⟩

private theorem hc_findU {K : Type u} [Field K] (n b target : ℕ) (tape : ℕ → K)
    (hzero : ∀ u < target, tape (n * n + b + u) = 0) (hnz : tape (n * n + b + target) ≠ 0) :
    ∀ u ≤ target, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ),
      idx 1 = n → idx 2 = n * n → idx 4 = u → idx 6 = b → idx 9 = u * n →
      ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        t ≤ 7 * (target - u) + 5 ∧ work' 0 = work 0 ∧
        idx' 1 = n ∧ idx' 2 = n * n ∧ idx' 3 = idx 3 ∧ idx' 6 = b ∧ idx' 9 = target * n ∧
        (hcBSSMachine K).ReachIn t ⟨54, work, tape, idx⟩ ⟨62, work', tape, idx'⟩ := by
  intro u hu work idx h1 h2 h4 h6 h9
  let Inv (j : ℕ) (f : Fin 10 → ℕ) : Prop :=
    f 1 = n ∧ f 2 = n * n ∧ f 3 = idx 3 ∧ f 4 = j ∧ f 6 = b ∧ f 9 = j * n
  obtain ⟨t, w', idx', ht, hw0, ⟨h1', h2', h3', _, h6', h9'⟩, hr⟩ :=
    hc_find_loop n b target 54 62 3 4 (by decide) tape Inv hzero hnz rfl rfl rfl rfl rfl
      (fun _ _ ⟨_, f2, _, f4, f6, _⟩ => ⟨f2, f6, f4⟩)
      (fun _ _ _ ⟨f1, f2, f3, f4, f6, f9⟩ =>
        ⟨by simp [f1], by simp [f2], by simp [f3], by simp [f4], by simp [f6], by simp [f9]⟩)
      (fun j _ w f ⟨f1, f2, f3, f4, f6, f9⟩ => by
        set f2' := Function.update f 5 (n * n + b + j)
        set f3' := Function.update f2' 4 (j + 1)
        set f4' := Function.update f3' 9 (j * n + n)
        exact ⟨f4', ⟨by simp [f4', f3', f2', f1], by simp [f4', f3', f2', f2],
            by simp [f4', f3', f2', f3], by simp [f4', f3'], by simp [f4', f3', f2', f6],
            by simp only [f4', Function.update_self]; ring⟩,
          ⟨⟨60, w, tape, f3'⟩,
            BSSMachine.step_of_eq rfl (by
              have h4' : f2' 4 = j := by simp [f2', f4]
              simp only [BSSInstr.exec, f3']
              exact congrArg (fun a => BSSStepResult.next
                ⟨60, w, tape, Function.update f2' 4 (a + 1)⟩) h4'),
            ⟨61, w, tape, f4'⟩,
            BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, f4', f3', f2', f9, f1]),
            ⟨54, w, tape, f4'⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩⟩)
      u hu work idx ⟨h1, h2, rfl, h4, h6, h9⟩
  exact ⟨t, w', idx', ht, hw0, h1', h2', h3', h6', h9', hr⟩

private theorem hc_findV {K : Type u} [Field K] (n b target : ℕ) (tape : ℕ → K)
    (hzero : ∀ v < target, tape (n * n + b + v) = 0) (hnz : tape (n * n + b + target) ≠ 0) :
    ∀ v ≤ target, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ),
      idx 1 = n → idx 2 = n * n → idx 6 = b → idx 7 = v →
      ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        t ≤ 6 * (target - v) + 5 ∧ work' 0 = work 0 ∧
        idx' 1 = n ∧ idx' 2 = n * n ∧ idx' 3 = idx 3 ∧ idx' 6 = b ∧ idx' 7 = target ∧
        idx' 9 = idx 9 ∧
        (hcBSSMachine K).ReachIn t ⟨68, work, tape, idx⟩ ⟨75, work', tape, idx'⟩ := by
  intro v hv work idx h1 h2 h6 h7
  let Inv (j : ℕ) (f : Fin 10 → ℕ) : Prop :=
    f 1 = n ∧ f 2 = n * n ∧ f 3 = idx 3 ∧ f 6 = b ∧ f 7 = j ∧ f 9 = idx 9
  obtain ⟨t, w', idx', ht, hw0, ⟨h1', h2', h3', h6', h7', h9'⟩, hr⟩ :=
    hc_find_loop n b target 68 75 2 7 (by decide) tape Inv hzero hnz rfl rfl rfl rfl rfl
      (fun _ _ ⟨_, f2, _, f6, f7, _⟩ => ⟨f2, f6, f7⟩)
      (fun _ _ _ ⟨f1, f2, f3, f6, f7, f9⟩ =>
        ⟨by simp [f1], by simp [f2], by simp [f3], by simp [f6], by simp [f7], by simp [f9]⟩)
      (fun j _ w f ⟨f1, f2, f3, f6, f7, f9⟩ => by
        set f2' := Function.update f 5 (n * n + b + j)
        set f3' := Function.update f2' 7 (j + 1)
        exact ⟨f3', ⟨by simp [f3', f2', f1], by simp [f3', f2', f2],
            by simp [f3', f2', f3], by simp [f3', f2', f6], by simp [f3'],
            by simp [f3', f2', f9]⟩,
          ⟨⟨74, w, tape, f3'⟩,
            BSSMachine.step_of_eq rfl (by
              have h7' : f2' 7 = j := by simp [f2', f7]
              simp only [BSSInstr.exec, f3']
              exact congrArg (fun a => BSSStepResult.next
                ⟨74, w, tape, Function.update f2' 7 (a + 1)⟩) h7'),
            ⟨68, w, tape, f3'⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩⟩)
      v hv work idx ⟨h1, h2, rfl, h6, h7, rfl⟩
  exact ⟨t, w', idx', ht, hw0, h1', h2', h3', h6', h7', h9', hr⟩

private theorem hc_edgeLoop_wrap {K : Type u} [Field K] {k m : ℕ} (hlt : m < k + 1)
    (w1 : Fin 2 → K) (tape : ℕ → K) (idx3 : Fin 10 → ℕ)
    (h1' : idx3 1 = k + 1) (h2' : idx3 2 = (k + 1) * (k + 1)) (h3'' : idx3 3 = m)
    (h6' : idx3 6 = m * (k + 1)) :
    let mi : Fin (k + 1) := ⟨m, hlt⟩
    ∃ idx4 : Fin 10 → ℕ,
      idx4 1 = k + 1 ∧ idx4 2 = (k + 1) * (k + 1) ∧ idx4 3 = m + 1 ∧
      idx4 6 = (finRotate (k + 1) mi).val * (k + 1) ∧ idx4 7 = 0 ∧ idx4 9 = idx3 9 ∧
      (hcBSSMachine K).ReachIn 5 ⟨62, w1, tape, idx3⟩ ⟨68, w1, tape, idx4⟩ := by
  intro mi
  have hrot_val : (finRotate (k + 1) mi).val = if m + 1 = k + 1 then 0 else m + 1 := by
    rw [finRotate_apply, Fin.val_add_one]
    by_cases hlast : mi = Fin.last k
    · have hm_eq : m = k := by simpa only [mi, Fin.val_last] using congrArg Fin.val hlast
      simp [hlast, hm_eq]
    · have hm_ne : m ≠ k := fun he => hlast (Fin.ext (by simpa only [mi, Fin.val_last] using he))
      simp [hlast, hm_ne, mi]
  set ia := Function.update idx3 3 (m + 1)
  set ib := Function.update ia 6 (m * (k + 1) + (k + 1))
  have h62_64 : (hcBSSMachine K).ReachIn 2 ⟨62, w1, tape, idx3⟩ ⟨64, w1, tape, ib⟩ :=
    ⟨⟨63, w1, tape, ia⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, ia, h3'']),
      ⟨64, w1, tape, ib⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, ib, ia, h6', h1']),
      rfl⟩
  by_cases hwrap : m + 1 = k + 1
  · set ic := Function.update ib 6 0
    set id_ := Function.update ic 7 0
    have htail : (hcBSSMachine K).ReachIn 3 ⟨64, w1, tape, ib⟩ ⟨68, w1, tape, id_⟩ :=
      ⟨⟨66, w1, tape, ib⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, ib, ia, h1', hwrap]),
        ⟨67, w1, tape, ic⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, ic]),
        ⟨68, w1, tape, id_⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, id_]), rfl⟩
    refine ⟨id_, by simp [id_, ic, ib, ia, h1'], by simp [id_, ic, ib, ia, h2'],
      by simp [id_, ic, ib, ia], ?_, by simp [id_], by simp [id_, ic, ib, ia], h62_64.trans htail⟩
    simp only [hrot_val, hwrap, ↓reduceIte, zero_mul, id_,
      Function.update_of_ne (by decide : (6 : Fin 10) ≠ 7), ic, Function.update_self]
  · set id_ := Function.update ib 7 0
    have hmk : m ≠ k := by omega
    have htail : (hcBSSMachine K).ReachIn 3 ⟨64, w1, tape, ib⟩ ⟨68, w1, tape, id_⟩ :=
      ⟨⟨65, w1, tape, ib⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, ib, ia, h1', hmk]),
        ⟨67, w1, tape, ib⟩, BSSMachine.step_of_eq rfl rfl,
        ⟨68, w1, tape, id_⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, id_]), rfl⟩
    refine ⟨id_, by simp [id_, ib, ia, h1'], by simp [id_, ib, ia, h2'], by simp [id_, ib, ia], ?_,
      by simp [id_], by simp [id_, ib, ia], h62_64.trans htail⟩
    simp only [hrot_val, hwrap, ↓reduceIte, id_,
      Function.update_of_ne (by decide : (6 : Fin 10) ≠ 7), ib, Function.update_self]
    ring

private theorem hc_edgeLoop {K : Type u} [Field K] {k : ℕ} (π : Equiv.Perm (Fin (k + 1)))
    (tape : ℕ → K)
    (htape : ∀ (i u : Fin (k + 1)),
      tape ((k + 1) * (k + 1) + i.val * (k + 1) + u.val) = if π i = u then 1 else 0) :
    ∀ m ≤ k + 1, ∀ (work : Fin 2 → K) (idx : Fin 10 → ℕ),
      idx 1 = k + 1 → idx 2 = (k + 1) * (k + 1) → idx 3 = m →
      (m < k + 1 → idx 6 = m * (k + 1)) →
      ∃ (t : ℕ) (work' : Fin 2 → K) (idx' : Fin 10 → ℕ),
        t ≤ (13 * (k + 1) + 25) * (k + 1 - m) + 1 ∧
        work' 0 = work 0 *
          ∏ i : Fin (k + 1) with m ≤ i.val,
            tape ((π i).val * (k + 1) + (π (finRotate (k + 1) i)).val) ∧
        (hcBSSMachine K).ReachIn t ⟨51, work, tape, idx⟩ ⟨81, work', tape, idx'⟩ := by
  classical
  intro m hm
  induction hrem : (k + 1) - m generalizing m with
  | zero =>
    intro work idx h1 h2 h3 _
    have hmn : m = k + 1 := by omega
    rcases hmn.symm with rfl
    have hemp : (Finset.univ.filter fun i : Fin (k + 1) => k + 1 ≤ i.val) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      exact i.isLt
    exact ⟨1, work, idx, by omega, by rw [hemp, Finset.prod_empty, mul_one],
      ⟨⟨81, work, tape, idx⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h3]), rfl⟩⟩
  | succ r ih =>
    intro work idx h1 h2 h3 h6
    have hlt : m < k + 1 := by omega
    have hne : m ≠ k + 1 := by omega
    have h6m : idx 6 = m * (k + 1) := h6 hlt
    set mi : Fin (k + 1) := ⟨m, hlt⟩
    set uT := (π mi).val
    set vT := (π (finRotate (k + 1) mi)).val
    have h51 : (hcBSSMachine K).ReachIn 1 ⟨51, work, tape, idx⟩ ⟨52, work, tape, idx⟩ :=
      ⟨⟨52, work, tape, idx⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h3, hne]), rfl⟩
    set idx2 := Function.update (Function.update idx (4 : Fin 10) 0) (9 : Fin 10) 0
    have hrow_spec (j : Fin (k + 1)) :
        (∀ u < (π j).val, tape ((k + 1) * (k + 1) + j.val * (k + 1) + u) = 0) ∧
        tape ((k + 1) * (k + 1) + j.val * (k + 1) + (π j).val) ≠ 0 :=
      ⟨fun u hu => by
          have h := htape j ⟨u, hu.trans (π j).isLt⟩
          have hne_u : π j ≠ ⟨u, hu.trans (π j).isLt⟩ := fun he => hu.ne' (congrArg Fin.val he)
          simpa only [hne_u, ↓reduceIte] using h,
        by
          have h := htape j (π j)
          simp only [↓reduceIte] at h
          rw [h]
          exact one_ne_zero⟩
    obtain ⟨tu, w1, idx3, htu, hw10, h1', h2', h3', h6', h9', hfu⟩ :=
      hc_findU (k + 1) (m * (k + 1)) uT tape (hrow_spec mi).1 (hrow_spec mi).2 0 (Nat.zero_le _)
        work idx2 (by simp [idx2, h1]) (by simp [idx2, h2]) (by simp [idx2])
        (by simp [idx2, h6m]) (by simp [idx2])
    have h3'' : idx3 3 = m := by
      rw [h3']
      simp [idx2, h3]
    obtain ⟨idx4, h4_1, h4_2, h4_3, h4_6, h4_7, h4_9, hmid_r⟩ :=
      hc_edgeLoop_wrap hlt w1 tape idx3 h1' h2' h3'' h6'
    obtain ⟨tv, w2, idx5, htv, hw20, h5_1, h5_2, h5_3, h5_6, h5_7, h5_9, hfv⟩ :=
      hc_findV (k + 1) ((finRotate (k + 1) mi).val * (k + 1)) vT tape
        (hrow_spec (finRotate (k + 1) mi)).1 (hrow_spec (finRotate (k + 1) mi)).2
        0 (Nat.zero_le _) w1 idx4 h4_1 h4_2 h4_6 h4_7
    set idx6 := Function.update idx5 5 (uT * (k + 1) + vT)
    set w3 := Function.update w2 1 (tape (uT * (k + 1) + vT))
    set w4 := Function.update w3 0 (w2 0 * tape (uT * (k + 1) + vT))
    have hpost : (hcBSSMachine K).ReachIn 4 ⟨75, w2, tape, idx5⟩ ⟨51, w4, tape, idx6⟩ :=
      ⟨⟨76, w2, tape, idx6⟩,
        BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx6, h5_9, h4_9, h9', h5_7]),
        ⟨77, w3, tape, idx6⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w3, idx6]),
        ⟨78, w4, tape, idx6⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w4, w3]),
        ⟨51, w4, tape, idx6⟩, BSSMachine.step_of_eq rfl rfl, rfl⟩
    have h6_next : m + 1 < k + 1 → idx6 6 = (m + 1) * (k + 1) := fun hlt1 => by
      have hne_last : mi ≠ Fin.last k := fun he => by
        have := congrArg Fin.val he
        simp only [mi, Fin.val_last] at this
        omega
      have hrot : (finRotate (k + 1) mi).val = m + 1 := by
        rw [finRotate_apply, Fin.val_add_one]
        simp only [hne_last, ↓reduceIte, mi]
      simp only [idx6, Function.update_of_ne (by decide : (6 : Fin 10) ≠ 5), h5_6, hrot]
    obtain ⟨tr, work', idx', htr, hw', hrest⟩ :=
      ih (m + 1) (by omega) (by omega) w4 idx6
        (by simp [idx6, h5_1]) (by simp [idx6, h5_2]) (by simp [idx6, h5_3, h4_3]) h6_next
    have htu_b : tu ≤ 7 * (k + 1) + 5 := by
      have := (π mi).isLt
      omega
    have htv_b : tv ≤ 6 * (k + 1) + 5 := by
      have := (π (finRotate (k + 1) mi)).isLt
      omega
    refine ⟨1 + 2 + tu + 5 + tv + 4 + tr, work', idx', ?_, ?_,
      (((((h51.trans (BSSMachine.reachIn_idxZero_pair rfl rfl)).trans hfu).trans hmid_r).trans
        hfv).trans hpost).trans hrest⟩
    · have hstep_b : (13 * (k + 1) + 25) * (r + 1) =
          (13 * (k + 1) + 25) * r + (13 * (k + 1) + 25) := by ring
      omega
    · have hfilt : (Finset.univ.filter fun i : Fin (k + 1) => m ≤ i.val) =
          insert mi (Finset.univ.filter fun i : Fin (k + 1) => m + 1 ≤ i.val) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, mi]
        omega
      rw [hw', hfilt, Finset.prod_insert (by simp [mi]),
        show w4 0 = work 0 * tape (uT * (k + 1) + vT) from by simp [w4, w3, hw20, hw10], mul_assoc]

private theorem hc_bool_bijection {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    (e : Fin (n * n) → Bool)
    (hrow : ∀ i : Fin n, #{u ∈ Finset.range n |
      (if hu : u < n then (if e (finProdFinEquiv (i, ⟨u, hu⟩)) then (1 : K) else 0)
        else 0) ≠ 0} = 1)
    (hcol : ∀ u : Fin n, #{i ∈ Finset.range n |
      (if hi : i < n then (if e (finProdFinEquiv (⟨i, hi⟩, u)) then (1 : K) else 0)
        else 0) ≠ 0} = 1) :
    ∃ π : Equiv.Perm (Fin n), hcOrderBits n π = e := by
  classical
  have toFinCard : ∀ (p : Fin n → Bool),
      #{t ∈ Finset.range n | (if ht : t < n then (if p ⟨t, ht⟩ then (1 : K) else 0) else 0) ≠ 0} =
        1 → #{t : Fin n | p t = true} = 1 := fun p hp => by
    rw [← hp]
    refine Finset.card_bij (fun t _ => t.val)
      (fun t ht => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; simp [ht])
      (fun _ _ _ _ h => Fin.ext h) (fun t ht => ?_)
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    refine ⟨⟨t, ht.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    by_contra hf
    exact ht.2 (by simp [ht.1, Bool.eq_false_iff.mpr hf])
  have hrow' (i : Fin n) := toFinCard (fun u => e (finProdFinEquiv (i, u))) (hrow i)
  have hcol' (u : Fin n) := toFinCard (fun i => e (finProdFinEquiv (i, u))) (hcol u)
  have hex (i : Fin n) : ∃! u : Fin n, e (finProdFinEquiv (i, u)) = true := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hrow' i)
    have hmem : u ∈ Finset.univ.filter (fun t => e (finProdFinEquiv (i, t)) = true) :=
      hu ▸ Finset.mem_singleton_self u
    exact ⟨u, (Finset.mem_filter.mp hmem).2, fun v hv =>
      Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)⟩
  choose f hf huniq using hex
  have hinj : Function.Injective f := fun i j hij => by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hcol' (f i))
    exact (Finset.mem_singleton.mp (hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hf i⟩)).trans
      (Finset.mem_singleton.mp (hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij ▸ hf j⟩)).symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), funext fun q => ?_⟩
  obtain ⟨⟨i, u⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [Bool.eq_iff_iff]
  simp only [hcOrderBits, Equiv.symm_apply_apply, decide_eq_true_iff, Equiv.ofBijective_apply]
  exact ⟨fun hu => hu ▸ hf i, fun hu => (huniq i u hu).symm⟩

private noncomputable def hcWitnessVal {K : Type u} [Field K] :
    ∀ (n : ℕ), (Fin (n * n) → K) → (Fin (n * n) → Bool) → K
  | 0, _, _ => 1
  | k + 1, x, e =>
      @dite _ (∃ π : Equiv.Perm (Fin (k + 1)), hcOrderBits (k + 1) π = e ∧ π 0 = 0)
        (Classical.propDecidable _)
        (fun h => ∏ i : Fin (k + 1),
          x (finProdFinEquiv (h.choose i, h.choose (finRotate (k + 1) i))))
        (fun _ => 0)

private theorem hc_haltZero {K : Type u} [Field K] (w : Fin 2 → K) (tape : ℕ → K)
    (ix : Fin 10 → ℕ) :
    (hcBSSMachine K).runFrom 2 ⟨79, w, tape, ix⟩ = .halted 0 := by
  set w0 : Fin 2 → K := Function.update w 0 0
  have hs1 : (hcBSSMachine K).step ⟨79, w, tape, ix⟩ = .next ⟨80, w0, tape, ix⟩ :=
    BSSMachine.step_of_eq rfl rfl
  have hs2 : (hcBSSMachine K).step ⟨80, w0, tape, ix⟩ = .halted (w0 0) :=
    BSSMachine.step_of_eq_halted rfl rfl
  change (hcBSSMachine K).runFrom (1 + 1) ⟨79, w, tape, ix⟩ = .halted 0
  rw [BSSMachine.runFrom, hs1]
  change (hcBSSMachine K).runFrom (0 + 1) ⟨80, w0, tape, ix⟩ = .halted 0
  rw [BSSMachine.runFrom, hs2]
  simp [w0]

private theorem hc_run_init {K : Type u} [Field K] {n : ℕ}
    (x : Fin (n * n) → K) (e : Fin (n * n) → Bool) :
    let st0 : BSSState K 2 10 := (hcBSSMachine K).initState (Fin.append x (boolToField e))
    ∃ idx2 : Fin 10 → ℕ,
      idx2 1 = n ∧ idx2 2 = n * n ∧ idx2 8 = 0 ∧
      (hcBSSMachine K).ReachIn (7 * n + 4) st0
        ⟨9, Function.update st0.work (0 : Fin 2) (1 : K), st0.tape, idx2⟩ := by
  intro st0
  obtain ⟨idx1, h1_1, h1_2, hfind⟩ :=
    hc_findN n st0.tape st0.work 0 (Nat.zero_le n) st0.idx
      (by simp [st0, BSSMachine.initState]) (by simp [st0, BSSMachine.initState])
      (by simp [st0, BSSMachine.initState])
  set w1 : Fin 2 → K := Function.update st0.work 0 (1 : K)
  set idx2 : Fin 10 → ℕ := Function.update idx1 8 0
  have h78 : (hcBSSMachine K).ReachIn 2 ⟨7, st0.work, st0.tape, idx1⟩ ⟨9, w1, st0.tape, idx2⟩ :=
    ⟨⟨8, w1, st0.tape, idx1⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w1]),
      ⟨9, w1, st0.tape, idx2⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx2]), rfl⟩
  exact ⟨idx2, by simp [idx2, h1_1], by simp [idx2, h1_2], by simp [idx2], by
    rw [show 7 * n + 4 = (7 * (n - 0) + 2) + 2 by omega]
    exact hfind.trans h78⟩

private theorem hc_run_zero {K : Type u} [Field K]
    (x : Fin (0 * 0) → K) (e : Fin (0 * 0) → Bool) :
    (hcBSSMachine K).run (60 * (0 + 1) ^ 2) (Fin.append x (boolToField e)) =
      .halted (hcWitnessVal 0 x e) := by
  set st0 : BSSState K 2 10 := (hcBSSMachine K).initState (Fin.append x (boolToField e))
  obtain ⟨idx2, h1, _, h8, hinit⟩ := hc_run_init x e
  set w1 : Fin 2 → K := Function.update st0.work 0 (1 : K)
  have h9 : (hcBSSMachine K).ReachIn 1 ⟨9, w1, st0.tape, idx2⟩ ⟨81, w1, st0.tape, idx2⟩ :=
    ⟨⟨81, w1, st0.tape, idx2⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1, h8]), rfl⟩
  have hhalt : (hcBSSMachine K).runFrom 1 ⟨81, w1, st0.tape, idx2⟩ = .halted 1 := by
    have hs : (hcBSSMachine K).step ⟨81, w1, st0.tape, idx2⟩ = .halted (w1 0) :=
      BSSMachine.step_of_eq_halted rfl rfl
    rw [BSSMachine.runFrom, hs]
    simp [w1]
  exact BSSMachine.runFrom_halted_mono
    ((BSSMachine.runFrom_add_of_reachIn (hinit.trans h9)).trans hhalt) (by norm_num)

private theorem hc_card_one_of_unique {K : Type u} [Zero K] [DecidableEq K] {m : ℕ}
    (f : ℕ → K) (t : Fin m) (hft : ∀ j : Fin m, f j.val ≠ 0 ↔ j = t) :
    #{j ∈ Finset.range m | f j ≠ 0} = 1 := by
  have hfilt : (Finset.range m).filter (fun j => f j ≠ 0) = {t.val} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun ⟨hj, hnz⟩ => congrArg Fin.val ((hft ⟨j, hj⟩).mp hnz),
      fun h => h ▸ ⟨t.isLt, (hft t).mpr rfl⟩⟩
  rw [hfilt, Finset.card_singleton]

private theorem hc_run_succ_main {K : Type u} [Field K] [DecidableEq K] {k : ℕ}
    (x : Fin ((k + 1) * (k + 1)) → K) (e : Fin ((k + 1) * (k + 1)) → Bool)
    (he00 : e (finProdFinEquiv (0, 0)) = true)
    (hrows : ∀ i ∈ Finset.Ico 0 (k + 1),
      #{u ∈ Finset.range (k + 1) |
        ((hcBSSMachine K).initState (Fin.append x (boolToField e))).tape
          ((k + 1) * (k + 1) + i * (k + 1) + u) ≠ 0} = 1)
    (hcols : ∀ u ∈ Finset.Ico 0 (k + 1),
      #{i ∈ Finset.range (k + 1) |
        ((hcBSSMachine K).initState (Fin.append x (boolToField e))).tape
          ((k + 1) * (k + 1) + i * (k + 1) + u) ≠ 0} = 1)
    (htape_e : ∀ i u : Fin (k + 1),
      ((hcBSSMachine K).initState (Fin.append x (boolToField e))).tape
        ((k + 1) * (k + 1) + i.val * (k + 1) + u.val) =
        if e (finProdFinEquiv (i, u)) then 1 else 0)
    (htape_x : ∀ u v : Fin (k + 1),
      ((hcBSSMachine K).initState (Fin.append x (boolToField e))).tape
        (u.val * (k + 1) + v.val) = x (finProdFinEquiv (u, v)))
    {w4 : Fin 2 → K} {idx8 : Fin 10 → ℕ}
    (hw40 : w4 0 = 1) (h8_1 : idx8 1 = k + 1) (h8_2 : idx8 2 = (k + 1) * (k + 1)) :
    ∃ (te : ℕ) (w5 : Fin 2 → K) (idx11 : Fin 10 → ℕ),
      te ≤ (13 * (k + 1) + 25) * (k + 1) + 3 ∧
      w5 0 = hcWitnessVal (k + 1) x e ∧
      (hcBSSMachine K).ReachIn te
        ⟨49, w4, ((hcBSSMachine K).initState (Fin.append x (boolToField e))).tape, idx8⟩
        ⟨81, w5, ((hcBSSMachine K).initState (Fin.append x (boolToField e))).tape, idx11⟩ := by
  classical
  set st0 := (hcBSSMachine K).initState (Fin.append x (boolToField e))
  have hrow_fin (i : Fin (k + 1)) : #{u ∈ Finset.range (k + 1) |
      (if hu : u < k + 1 then (if e (finProdFinEquiv (i, ⟨u, hu⟩)) then (1 : K) else 0)
        else 0) ≠ 0} = 1 := by
    convert hrows i.val (Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.isLt⟩) using 2
    exact Finset.filter_congr fun u hu => by
      have hult := Finset.mem_range.mp hu
      simp [hult, htape_e i ⟨u, hult⟩]
  have hcol_fin (u : Fin (k + 1)) : #{i ∈ Finset.range (k + 1) |
      (if hi : i < k + 1 then (if e (finProdFinEquiv (⟨i, hi⟩, u)) then (1 : K) else 0)
        else 0) ≠ 0} = 1 := by
    convert hcols u.val (Finset.mem_Ico.mpr ⟨Nat.zero_le _, u.isLt⟩) using 2
    exact Finset.filter_congr fun i hi => by
      have hilt := Finset.mem_range.mp hi
      simp [hilt, htape_e ⟨i, hilt⟩ u]
  obtain ⟨π, hπ⟩ := hc_bool_bijection (K := K) e hrow_fin hcol_fin
  have hπ0 : π 0 = 0 := by
    simpa only [hcOrderBits, Equiv.symm_apply_apply, he00, decide_eq_true_eq] using
      congrFun hπ (finProdFinEquiv (0, 0))
  have htape_π (i u : Fin (k + 1)) :
      st0.tape ((k + 1) * (k + 1) + i.val * (k + 1) + u.val) = if π i = u then 1 else 0 := by
    rw [htape_e i u, ← hπ]
    simp [hcOrderBits]
  set idx10 := Function.update (Function.update idx8 (3 : Fin 10) 0) (6 : Fin 10) 0
  obtain ⟨te, w5, idx11, hte, hw50, hedge_r⟩ :=
    hc_edgeLoop π st0.tape htape_π 0 (Nat.zero_le (k + 1)) w4 idx10
      (by simp [idx10, h8_1]) (by simp [idx10, h8_2]) (by simp [idx10]) (fun _ => by simp [idx10])
  have hhex : ∃ π' : Equiv.Perm (Fin (k + 1)), hcOrderBits (k + 1) π' = e ∧ π' 0 = 0 :=
    ⟨π, hπ, hπ0⟩
  have hval : w5 0 = hcWitnessVal (k + 1) x e := by
    rw [hw50, hw40, one_mul, hcWitnessVal]
    simp only [hhex, ↓reduceDIte,
      hcOrderBits_injective (k + 1) (hhex.choose_spec.1.trans hπ.symm),
      Nat.zero_le, Finset.filter_true]
    exact Finset.prod_congr rfl fun i _ => htape_x (π i) (π (finRotate (k + 1) i))
  exact ⟨2 + te, w5, idx11, by simp only [Nat.sub_zero] at hte; omega, hval,
    (BSSMachine.reachIn_idxZero_pair rfl rfl).trans hedge_r⟩

private theorem hc_initState_tape_entries {K : Type u} [Field K] {m : ℕ}
    (x : Fin (m * m) → K) (e : Fin (m * m) → Bool) :
    let st0 := (hcBSSMachine K).initState (Fin.append x (boolToField e))
    (∀ i u : Fin m,
      st0.tape (m * m + i.val * m + u.val) = if e (finProdFinEquiv (i, u)) then 1 else 0) ∧
    (∀ u v : Fin m, st0.tape (u.val * m + v.val) = x (finProdFinEquiv (u, v))) := by
  intro st0
  refine ⟨fun i u => ?_, fun u v => ?_⟩
  · have hlt : m * m + i.val * m + u.val < m * m + m * m := by
      have hi : i.val + 1 ≤ m := i.isLt
      have hu : u.val < m := u.isLt
      nlinarith
    have heq : (⟨m * m + i.val * m + u.val, hlt⟩ : Fin (m * m + m * m)) =
        Fin.natAdd (m * m) (finProdFinEquiv (i, u)) := by
      ext
      simp [finProdFinEquiv]
      ring
    simp only [st0, BSSMachine.initState, hlt, ↓reduceDIte, heq, Fin.append_right, boolToField]
  · have hlt : u.val * m + v.val < m * m + m * m := by
      have hu : u.val + 1 ≤ m := u.isLt
      have hv : v.val < m := v.isLt
      nlinarith
    have heq : (⟨u.val * m + v.val, hlt⟩ : Fin (m * m + m * m)) =
        Fin.castAdd (m * m) (finProdFinEquiv (u, v)) := by
      ext
      simp [finProdFinEquiv]
      ring
    simp only [st0, BSSMachine.initState, hlt, ↓reduceDIte, heq, Fin.append_left]

private theorem hc_run_succ_haltZero {K : Type u} [Field K] {k t : ℕ}
    (x : Fin ((k + 1) * (k + 1)) → K) (e : Fin ((k + 1) * (k + 1)) → Bool)
    (hnotex : ¬ ∃ π : Equiv.Perm (Fin (k + 1)), hcOrderBits (k + 1) π = e ∧ π 0 = 0)
    (wf : Fin 2 → K) (idxf : Fin 10 → ℕ)
    (hreach : (hcBSSMachine K).ReachIn t
      ((hcBSSMachine K).initState (Fin.append x (boolToField e)))
      ⟨79, wf, ((hcBSSMachine K).initState (Fin.append x (boolToField e))).tape, idxf⟩)
    (ht : t + 2 ≤ 60 * (k + 1 + 1) ^ 2) :
    (hcBSSMachine K).run (60 * (k + 1 + 1) ^ 2) (Fin.append x (boolToField e)) =
      .halted (hcWitnessVal (k + 1) x e) := by
  rw [hcWitnessVal, dite_eq_right hnotex]
  exact BSSMachine.runFrom_halted_mono
    ((BSSMachine.runFrom_add_of_reachIn hreach).trans (hc_haltZero wf _ idxf)) ht

private theorem hc_run_succ {K : Type u} [Field K] {k : ℕ}
    (x : Fin ((k + 1) * (k + 1)) → K) (e : Fin ((k + 1) * (k + 1)) → Bool) :
    (hcBSSMachine K).run (60 * (k + 1 + 1) ^ 2) (Fin.append x (boolToField e)) =
      .halted (hcWitnessVal (k + 1) x e) := by
  classical
  let m := k + 1
  set inp : Fin (m * m + m * m) → K := Fin.append x (boolToField e)
  set st0 : BSSState K 2 10 := (hcBSSMachine K).initState inp
  obtain ⟨idx2, h1_1, h1_2, h2_8, hinit⟩ := hc_run_init x e
  set w1 := Function.update st0.work 0 (1 : K)
  set idx3 := Function.update idx2 8 1
  set w2 := Function.update w1 1 (st0.tape (m * m))
  have h9_12 : (hcBSSMachine K).ReachIn 3 ⟨9, w1, st0.tape, idx2⟩ ⟨12, w2, st0.tape, idx3⟩ :=
    ⟨⟨10, w1, st0.tape, idx2⟩,
      BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, h1_1, h2_8]),
      ⟨11, w1, st0.tape, idx3⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx3, h2_8]),
      ⟨12, w2, st0.tape, idx3⟩,
      BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w2, idx3, h1_2, m]), rfl⟩
  obtain ⟨htape_e, htape_x⟩ := hc_initState_tape_entries x e
  by_cases he00 : e (finProdFinEquiv (0, 0)) = false
  · have hzero00 : st0.tape (m * m) = 0 := by
      simpa only [Fin.val_zero, zero_mul, add_zero, he00, Bool.false_eq_true, ↓reduceIte] using
        htape_e 0 0
    have h12 : (hcBSSMachine K).ReachIn 1 ⟨12, w2, st0.tape, idx3⟩ ⟨79, w2, st0.tape, idx3⟩ :=
      ⟨⟨79, w2, st0.tape, idx3⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w2, hzero00]),
        rfl⟩
    refine hc_run_succ_haltZero x e (fun ⟨π, hπ, hπ0⟩ => ?_) w2 idx3
      ((hinit.trans h9_12).trans h12) (by clear * -; nlinarith)
    have := congrFun hπ (finProdFinEquiv (0, 0))
    simp [hcOrderBits, hπ0, he00] at this
  · have he00_t : e (finProdFinEquiv (0, 0)) = true := Bool.eq_true_of_not_eq_false he00
    have hnz00 : st0.tape (m * m) ≠ 0 := by
      have h := htape_e 0 0
      simp only [Fin.val_zero, zero_mul, add_zero, he00_t, ↓reduceIte] at h
      rw [h]
      exact one_ne_zero
    have h12 : (hcBSSMachine K).ReachIn 1 ⟨12, w2, st0.tape, idx3⟩ ⟨13, w2, st0.tape, idx3⟩ :=
      ⟨⟨13, w2, st0.tape, idx3⟩,
        BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, w2, hnz00]), rfl⟩
    set idx5 := Function.update (Function.update idx3 (3 : Fin 10) 0) (6 : Fin 10) 0
    have hpre := (hinit.trans h9_12).trans (h12.trans (BSSMachine.reachIn_idxZero_pair rfl rfl))
    obtain ⟨hrowOk, hrowFail⟩ := hc_rowLoop m st0.tape 0 (Nat.zero_le m) w2 idx5
      (by simp [idx5, idx3, h1_1, m]) (by simp [idx5, idx3, h1_2, m])
      (by simp [idx5]) (by simp [idx5]) (by simp [idx5, idx3])
    by_cases hrows : ∀ i ∈ Finset.Ico 0 m,
        #{u ∈ Finset.range m | st0.tape (m * m + i * m + u) ≠ 0} = 1
    · obtain ⟨tr, w3, idx6, htr, hw30, h6_1, h6_2, h6_8, hrow_r⟩ := hrowOk hrows
      set idx7 := Function.update idx6 4 0
      have h31 : (hcBSSMachine K).ReachIn 1 ⟨31, w3, st0.tape, idx6⟩ ⟨32, w3, st0.tape, idx7⟩ :=
        ⟨⟨32, w3, st0.tape, idx7⟩, BSSMachine.step_of_eq rfl (by simp [BSSInstr.exec, idx7]), rfl⟩
      obtain ⟨hcolOk, hcolFail⟩ := hc_colLoop m st0.tape 0 (Nat.zero_le m) w3 idx7
        (by simp [idx7, h6_1]) (by simp [idx7, h6_2]) (by simp [idx7]) (by simp [idx7, h6_8])
      by_cases hcols : ∀ u ∈ Finset.Ico 0 m,
          #{i ∈ Finset.range m | st0.tape (m * m + i * m + u) ≠ 0} = 1
      · obtain ⟨tc, w4, idx8, htc, hw40, h8_1, h8_2, hcol_r⟩ := hcolOk hcols
        obtain ⟨te, w5, idx11, hte, hval, hedge_r⟩ :=
          hc_run_succ_main x e he00_t hrows hcols htape_e htape_x (w4 := w4) (idx8 := idx8)
            (by rw [hw40, hw30]; simp [w2, w1]) h8_1 h8_2
        rw [← hval]
        exact BSSMachine.runFrom_halted_mono
          ((BSSMachine.runFrom_add_of_reachIn
            ((((hpre.trans hrow_r).trans h31).trans hcol_r).trans hedge_r)).trans
              (BSSMachine.runFrom_one_halted_of_eq rfl))
          (by
            clear * - htr htc hte
            dsimp only [m] at htr htc ⊢
            simp only [Nat.sub_zero] at *
            nlinarith)
      · push Not at hcols
        obtain ⟨tf, wf, idxf, htf, hcol_f⟩ := hcolFail hcols
        refine hc_run_succ_haltZero x e (fun ⟨π, hπ, _⟩ => ?_) wf idxf
          (((hpre.trans hrow_r).trans h31).trans hcol_f)
          (by
            clear * - htr htf
            dsimp only [m] at htr htf ⊢
            simp only [Nat.sub_zero] at *
            nlinarith)
        rcases hcols with ⟨u, hu, hne1⟩
        exact hne1 (hc_card_one_of_unique _ (π.symm ⟨u, (Finset.mem_Ico.mp hu).2⟩) fun i => by
          rw [htape_e i ⟨u, (Finset.mem_Ico.mp hu).2⟩, ← hπ]
          simp [hcOrderBits, Equiv.eq_symm_apply])
    · push Not at hrows
      obtain ⟨tf, wf, idxf, htf, hrow_f⟩ := hrowFail hrows
      refine hc_run_succ_haltZero x e (fun ⟨π, hπ, _⟩ => ?_) wf idxf (hpre.trans hrow_f)
        (by clear * - htf; dsimp only [m] at htf ⊢; simp only [Nat.sub_zero] at *; nlinarith)
      rcases hrows with ⟨i, hi, hne1⟩
      exact hne1 (hc_card_one_of_unique _ (π ⟨i, (Finset.mem_Ico.mp hi).2⟩) fun u => by
        rw [htape_e ⟨i, (Finset.mem_Ico.mp hi).2⟩ u, ← hπ]
        simp [hcOrderBits, eq_comm])

private theorem hcFamily_sum_witness {K : Type u} [Field K] (n : ℕ) (x : Fin (n * n) → K) :
    ∑ e : Fin (n * n) → Bool, hcWitnessVal n x e = MvPolynomial.eval x ((hcFamily K).poly n) := by
  classical
  dsimp only [hcFamily]
  cases n with
  | zero =>
    have : IsEmpty (Fin (0 * 0)) := ⟨fun i => i.elim0⟩
    rw [Matrix.hamiltonianCycleSum, Finset.sum_eq_single_of_mem 1
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Set.bijOn_univ.2 (Equiv.bijective _),
        fun i => i.elim0⟩) fun σ _ hne => absurd (Subsingleton.elim _ _) hne]
    simp [hcWitnessVal]
  | succ k =>
    rw [RingHom.map_hamiltonianCycleSum, Matrix.hamiltonianCycleSum_eq_sum_orders]
    symm
    rw [← Finset.sum_subset
      (Finset.subset_univ ((Finset.univ.filter fun π : Equiv.Perm (Fin (k + 1)) => π 0 = 0).image
        (hcOrderBits (k + 1)))),
      Finset.sum_image (hcOrderBits_injective (k + 1)).injOn]
    · refine Finset.sum_congr rfl fun π hπ => ?_
      have hπ0 : π 0 = 0 := (Finset.mem_filter.mp hπ).2
      have hex : ∃ π' : Equiv.Perm (Fin (k + 1)),
          hcOrderBits (k + 1) π' = hcOrderBits (k + 1) π ∧ π' 0 = 0 := ⟨π, rfl, hπ0⟩
      have hch : hex.choose = π := hcOrderBits_injective (k + 1) hex.choose_spec.1
      simp only [hcWitnessVal, hex, ↓reduceDIte, hch]
      exact Finset.prod_congr rfl fun i _ => by simp [genericMatrix]
    · intro e _ he
      have hnotex : ¬ ∃ π : Equiv.Perm (Fin (k + 1)), hcOrderBits (k + 1) π = e ∧ π 0 = 0 := by
        rintro ⟨π, rfl, hπ0⟩
        exact he (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ0⟩))
      simp [hcWitnessVal, hnotex]

/-- **Uniform BSS membership of the Hamiltonian cycle polynomial in Bürgisser's `∑·FP_K`:** over
**every** field `K` (including characteristic `2`!), `(hcFamily K).toFieldFuncFamily ∈ SumFP_BSS K`,
witnessed by the explicit uniform `O(n²)`-time machine `hcBSSMachine K` summing over `n²` Boolean
permutation-table bits. -/
theorem hcFamily_mem_SumFP_BSS (K : Type u) [Field K] :
    (hcFamily K).toFieldFuncFamily ∈ SumFP_BSS K := by
  refine mem_SumFP_BSS_of_sq_witness (fun n => (genericMatrix K n).hamiltonianCycleSum)
    (hcBSSMachine K) 120 hcWitnessVal (fun n x e => ?_) (fun n x => (hcFamily_sum_witness n x).symm)
  have hle : 60 * (n + 1) ^ 2 ≤ 120 * (n * n + 1) := by
    have h2n : 2 * n ≤ n * n + 1 := by
      cases n with
      | zero => omega
      | succ k => nlinarith
    nlinarith
  cases n with
  | zero => exact BSSMachine.runFrom_halted_mono (hc_run_zero x e) hle
  | succ k => exact BSSMachine.runFrom_halted_mono (hc_run_succ x e) hle

end UniformSumFPMachines

end Cslib.BSS
