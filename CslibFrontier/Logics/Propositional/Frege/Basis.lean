/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Semantics
public import CslibFrontier.Logics.Propositional.TseitinCNF
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Finite propositional connective bases and Spira–Reckhow balanced translation

This module defines arbitrary finite propositional connective bases
(`Cslib.Logic.PL.Frege.ConnectiveBasis`) and formulas over a basis
(`Cslib.Logic.PL.Frege.BasisFormula`), establishes functional completeness for the standard basis
`{⊥, ∧, ∨, →}` and Sheffer-stroke bases (`{nand}` for positive arities and `{⊥, nand}` at all
arities), and formalizes the **Spira–Reckhow balanced formula translation** ([Spira][Spira1971];
[Cook and Reckhow][CookReckhow1979]). This provides the formula-balancing component used to
translate arbitrary formulas between functionally complete finite connective bases with logarithmic
depth and explicit polynomial size blowup (avoiding the exponential blowup of naive
connective-by-connective translation on unbalanced trees).

## Scope

This module formalizes finite connective bases, functional completeness, and balanced cross-basis
formula translation (`bal0`, `bal1`, `balancedTranslate`); it does not formalize Frege proof
systems over arbitrary bases or proof-level Cook–Reckhow simulation.

## Main definitions

* `Cslib.Logic.PL.Frege.ConnectiveBasis`: a finite set of Boolean connectives with finite arities
  and truth tables.
* `Cslib.Logic.PL.Frege.BasisFormula`: propositional formulas over a `ConnectiveBasis` and atom
  type `V`, with `eval`, `size`, `depth`, `vars`, and uniform substitution `subst`.
* `Cslib.Logic.PL.Frege.ConnectiveBasis.IsFunctionallyComplete`: expressibility of every finite
  Boolean function over the basis (at all arities `k ≥ 0`).
* `Cslib.Logic.PL.Frege.stdBasis`, `Cslib.Logic.PL.Frege.nandBasis`,
  `Cslib.Logic.PL.Frege.nandBotBasis`: the standard basis `{⊥, ∧, ∨, →}` (matching
  `Cslib.Logic.PL.Proposition`), the single-connective Sheffer-stroke basis `{nand}`, and the
  constant-augmented basis `{⊥, nand}`.
* `Cslib.Logic.PL.Frege.BasisTranslation`, `Cslib.Logic.PL.Frege.BasisFormula.translateNaive`,
  `Cslib.Logic.PL.Frege.BasisFormula.translateProp`: connective dictionaries and direct
  connective-by-connective translation.
* `Cslib.Logic.PL.Frege.CtxFrame`, `Cslib.Logic.PL.Frege.plugCtx`, `Cslib.Logic.PL.Frege.ctxSize`:
  1-hole formula contexts over a basis.
* `Cslib.Logic.PL.Frege.BasisFormula.bal0`, `Cslib.Logic.PL.Frege.BasisFormula.bal1`: Spira–Reckhow
  balanced translation into `Cslib.Logic.PL.Proposition` with logarithmic depth and polynomial size.
* `Cslib.Logic.PL.Frege.BasisFormula.balancedTranslate`: semantics-preserving polynomial-size,
  logarithmic-depth translation between any two functionally complete finite connective bases.

## Main results

* `Cslib.Logic.PL.Frege.stdBasis_isFunctionallyComplete`,
  `Cslib.Logic.PL.Frege.nandBasis_expresses_pos`,
  `Cslib.Logic.PL.Frege.nandBotBasis_isFunctionallyComplete`: functional completeness of the
  standard and Sheffer-stroke bases.
* `Cslib.Logic.PL.Frege.BasisFormula.eval_bal0`, `Cslib.Logic.PL.Frege.BasisFormula.eval_bal1`:
  semantic preservation of the Spira–Reckhow balanced translation.
* `Cslib.Logic.PL.Frege.BasisFormula.depth_bal0_le`,
  `Cslib.Logic.PL.Frege.BasisFormula.depth_bal1_le`: explicit logarithmic depth bounds.
* `Cslib.Logic.PL.Frege.BasisFormula.eval_balancedTranslate`,
  `Cslib.Logic.PL.Frege.BasisFormula.depth_balancedTranslate_le`,
  `Cslib.Logic.PL.Frege.BasisFormula.size_balancedTranslate_le`: semantics-preserving logarithmic
  depth and explicit polynomial size translation between arbitrary functionally complete bases.

## References

* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
-/

public section

namespace Cslib.Logic.PL.Frege

open Finset

/-! ### 1. Finite propositional connective bases and formulas -/

/-- A finite propositional connective basis: a finite type `Conn` of connectives, each with a
finite arity and a Boolean truth table. -/
structure ConnectiveBasis where
  /-- The finite type of connectives in the basis. -/
  Conn : Type
  /-- Finiteness of the connective set. -/
  [fintypeConn : Fintype Conn]
  /-- Decidable equality on connectives. -/
  [decEqConn : DecidableEq Conn]
  /-- Arity of each connective. -/
  arity : Conn → ℕ
  /-- Boolean semantics (truth table) of each connective. -/
  evalConn : ∀ c : Conn, (Fin (arity c) → Bool) → Bool

attribute [instance] ConnectiveBasis.fintypeConn ConnectiveBasis.decEqConn

/-- Propositional formulas over a finite connective basis `B` and atom type `V`. -/
inductive BasisFormula (B : ConnectiveBasis) (V : Type*) where
  /-- A propositional variable. -/
  | atom (v : V) : BasisFormula B V
  /-- Application of a basis connective `c` to `B.arity c` subformulas. -/
  | app (c : B.Conn) (args : Fin (B.arity c) → BasisFormula B V) : BasisFormula B V

namespace BasisFormula

variable {B : ConnectiveBasis} {U V W : Type*}

/-- Boolean evaluation of a `BasisFormula` under a truth assignment `σ : V → Bool`. -/
@[expose] def eval (σ : V → Bool) : BasisFormula B V → Bool
  | .atom v => σ v
  | .app c args => B.evalConn c fun i => (args i).eval σ

@[simp] theorem eval_atom (σ : V → Bool) (v : V) : (atom v : BasisFormula B V).eval σ = σ v := rfl

@[simp] theorem eval_app (σ : V → Bool) (c : B.Conn)
    (args : Fin (B.arity c) → BasisFormula B V) :
    (app c args).eval σ = B.evalConn c (fun i => (args i).eval σ) := rfl

/-- Tree symbol size (node count) of a `BasisFormula`. -/
@[expose] def size : BasisFormula B V → ℕ
  | .atom _ => 1
  | .app _ args => 1 + ∑ i, (args i).size

@[simp] theorem size_atom (v : V) : (atom v : BasisFormula B V).size = 1 := rfl

@[simp] theorem size_app (c : B.Conn) (args : Fin (B.arity c) → BasisFormula B V) :
    (app c args).size = 1 + ∑ i, (args i).size := rfl

/-- Every `BasisFormula` has positive size (`1 ≤ φ.size`). -/
theorem size_pos (φ : BasisFormula B V) : 1 ≤ φ.size := by
  cases φ <;> simp

/-- Every argument of `app c args` is strictly smaller than `app c args`. -/
theorem size_arg_lt (c : B.Conn) (args : Fin (B.arity c) → BasisFormula B V)
    (i : Fin (B.arity c)) : (args i).size < (app c args).size := by
  rw [size_app]
  have hle : (args i).size ≤ ∑ j, (args j).size :=
    Finset.single_le_sum (f := fun j => (args j).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Depth of a `BasisFormula` (atoms have depth `0`). -/
@[expose] def depth : BasisFormula B V → ℕ
  | .atom _ => 0
  | .app _ args => 1 + Finset.univ.sup fun i => (args i).depth

@[simp] theorem depth_atom (v : V) : (atom v : BasisFormula B V).depth = 0 := rfl

@[simp] theorem depth_app (c : B.Conn) (args : Fin (B.arity c) → BasisFormula B V) :
    (app c args).depth = 1 + Finset.univ.sup (fun i => (args i).depth) := rfl

/-- Atom occurrences in a `BasisFormula`, listed from left to right. -/
@[expose] def vars : BasisFormula B V → List V
  | .atom v => [v]
  | .app c args => (List.finRange (B.arity c)).flatMap fun i => (args i).vars

@[simp] theorem vars_atom (v : V) : (atom v : BasisFormula B V).vars = [v] := rfl

@[simp] theorem mem_vars_app {c : B.Conn} {args : Fin (B.arity c) → BasisFormula B V} {v : V} :
    v ∈ (app c args).vars ↔ ∃ i, v ∈ (args i).vars := by
  simp [vars]

/-- Evaluation depends only on the values assigned to atoms in `vars`. -/
theorem eval_congr {σ τ : V → Bool} {φ : BasisFormula B V}
    (h : ∀ v ∈ φ.vars, σ v = τ v) : φ.eval σ = φ.eval τ := by
  induction φ with
  | atom v => exact h v List.mem_cons_self
  | app c args ih =>
    simp only [eval_app]
    congr 1
    funext i
    exact ih i fun v hv => h v (mem_vars_app.2 ⟨i, hv⟩)

/-- Uniform formula substitution `f : U → BasisFormula B V`. -/
@[expose] def subst (f : U → BasisFormula B V) : BasisFormula B U → BasisFormula B V
  | .atom u => f u
  | .app c args => .app c fun i => (args i).subst f

@[simp] theorem subst_atom (f : U → BasisFormula B V) (u : U) :
    (atom u : BasisFormula B U).subst f = f u := rfl

@[simp] theorem subst_app (f : U → BasisFormula B V) (c : B.Conn)
    (args : Fin (B.arity c) → BasisFormula B U) :
    (app c args).subst f = app c (fun i => (args i).subst f) := rfl

/-- Semantic substitution lemma. -/
theorem eval_subst (f : U → BasisFormula B V) (σ : V → Bool) (φ : BasisFormula B U) :
    (φ.subst f).eval σ = φ.eval fun u => (f u).eval σ := by
  induction φ with
  | atom u => rfl
  | app c args ih =>
    simp only [subst_app, eval_app]
    congr 1
    funext i
    exact ih i

/-- Substitution depends only on the values of `f` on `φ.vars`. -/
theorem subst_congr {f g : U → BasisFormula B V} {φ : BasisFormula B U}
    (h : ∀ u ∈ φ.vars, f u = g u) : φ.subst f = φ.subst g := by
  induction φ with
  | atom u => exact h u List.mem_cons_self
  | app c args ih =>
    simp only [subst_app]
    congr 1
    funext i
    exact ih i fun u hu => h u (mem_vars_app.2 ⟨i, hu⟩)

/-- Composition of substitutions. -/
theorem subst_comp (g : V → BasisFormula B W) (f : U → BasisFormula B V) (φ : BasisFormula B U) :
    (φ.subst f).subst g = φ.subst fun u => (f u).subst g := by
  induction φ with
  | atom u => rfl
  | app c args ih =>
    simp only [subst_app]
    congr 1
    funext i
    exact ih i

/-- Identity substitution. -/
@[simp] theorem subst_atom_id (φ : BasisFormula B V) : φ.subst atom = φ := by
  induction φ with
  | atom v => rfl
  | app c args ih =>
    simp only [subst_app]
    congr 1
    funext i
    exact ih i

/-- Substituting formulas of size at most `M` multiplies `BasisFormula.size` by at most
`max 1 M`. -/
theorem size_subst_le {f : U → BasisFormula B V} {M : ℕ} (hf : ∀ u, (f u).size ≤ M)
    (φ : BasisFormula B U) : (φ.subst f).size ≤ φ.size * max 1 M := by
  induction φ with
  | atom u =>
    simp only [subst_atom, size_atom, one_mul]
    exact (hf u).trans (le_max_right 1 M)
  | app c args ih =>
    simp only [subst_app, size_app]
    have hsum : ∑ i, ((args i).subst f).size ≤ ∑ i, (args i).size * max 1 M :=
      Finset.sum_le_sum fun i _ => ih i
    rw [← Finset.sum_mul] at hsum
    have h1 : 1 ≤ max 1 M := le_max_left 1 M
    calc 1 + ∑ i, ((args i).subst f).size
        ≤ max 1 M + (∑ i, (args i).size) * max 1 M := Nat.add_le_add h1 hsum
      _ = (1 + ∑ i, (args i).size) * max 1 M := by ring

/-- Substituting formulas of depth at most `D` increases `BasisFormula.depth` by at most `D`. -/
theorem depth_subst_le {f : U → BasisFormula B V} {D : ℕ} (hf : ∀ u, (f u).depth ≤ D)
    (φ : BasisFormula B U) : (φ.subst f).depth ≤ φ.depth + D := by
  induction φ with
  | atom u => simp [hf u]
  | app c args ih =>
    simp only [subst_app, depth_app]
    have hsup : (Finset.univ.sup fun i => ((args i).subst f).depth) ≤
        (Finset.univ.sup fun i => (args i).depth) + D := by
      refine Finset.sup_le fun i _ => (ih i).trans (Nat.add_le_add_right ?_ D)
      exact Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ i)
    omega

/-- Every atom occurring in `φ` has its substituted image size bounded by `(φ.subst f).size`. -/
theorem size_le_size_subst_of_mem_vars (f : U → BasisFormula B V) {φ : BasisFormula B U} {u : U}
    (hu : u ∈ φ.vars) : (f u).size ≤ (φ.subst f).size := by
  induction φ with
  | atom a =>
    simp only [vars_atom, List.mem_singleton] at hu
    subst hu
    exact le_rfl
  | app c args ih =>
    obtain ⟨i, hi⟩ := mem_vars_app.1 hu
    exact (ih i hi).trans (size_arg_lt c (fun j => (args j).subst f) i).le

end BasisFormula

/-! ### 2. Functional completeness, standard basis, and Sheffer-stroke (`nand`) basis -/

/-- A connective basis `B` is **functionally complete** (at all arities `k ≥ 0`) if every finite
Boolean function `(Fin k → Bool) → Bool` is represented by a `BasisFormula B (Fin k)`.

Because `k = 0` has no atoms (`BasisFormula B (Fin 0)` consists purely of closed constant terms),
this strong convention requires `B` to express both `0`-ary Boolean constants (`true` and `false`)
as closed formulas — e.g. `stdBasis` and `nandBotBasis`, whereas variable-only `nandBasis` is
complete for all `k ≥ 1` (`nandBasis_expresses_pos`). -/
@[expose] def ConnectiveBasis.IsFunctionallyComplete (B : ConnectiveBasis) : Prop :=
  ∀ (k : ℕ) (f : (Fin k → Bool) → Bool), ∃ φ : BasisFormula B (Fin k), ∀ σ, φ.eval σ = f σ

/-- The four connectives of `Cslib.Logic.PL.Proposition`: `⊥`, `∧`, `∨`, `→`. -/
inductive StdConn where
  | falsum
  | and
  | or
  | imp
  deriving DecidableEq

instance : Fintype StdConn where
  elems := {.falsum, .and, .or, .imp}
  complete c := by cases c <;> simp

/-- The standard connective basis `{⊥, ∧, ∨, →}` matching `Cslib.Logic.PL.Proposition`. -/
@[expose] def stdBasis : ConnectiveBasis where
  Conn := StdConn
  arity
    | .falsum => 0
    | .and => 2
    | .or => 2
    | .imp => 2
  evalConn
    | .falsum, _ => false
    | .and, v => v 0 && v 1
    | .or, v => v 0 || v 1
    | .imp, v => !(v 0) || v 1

/-- Convert a `Cslib.Logic.PL.Proposition V` to `BasisFormula stdBasis V`. -/
@[expose] def BasisFormula.ofProposition {V : Type*} : Proposition V → BasisFormula stdBasis V
  | .atom v => .atom v
  | .falsum => .app .falsum Fin.elim0
  | .and A B => .app .and fun i => if i.val = 0 then ofProposition A else ofProposition B
  | .or A B => .app .or fun i => if i.val = 0 then ofProposition A else ofProposition B
  | .imp A B => .app .imp fun i => if i.val = 0 then ofProposition A else ofProposition B

/-- Convert a `BasisFormula stdBasis V` back to `Cslib.Logic.PL.Proposition V`. -/
@[expose] def BasisFormula.toProposition {V : Type*} : BasisFormula stdBasis V → Proposition V
  | .atom v => .atom v
  | .app .falsum _ => .falsum
  | .app .and args =>
    .and (toProposition (args ⟨0, by decide⟩)) (toProposition (args ⟨1, by decide⟩))
  | .app .or args =>
    .or (toProposition (args ⟨0, by decide⟩)) (toProposition (args ⟨1, by decide⟩))
  | .app .imp args =>
    .imp (toProposition (args ⟨0, by decide⟩)) (toProposition (args ⟨1, by decide⟩))

@[simp] theorem BasisFormula.toProposition_ofProposition {V : Type*} (φ : Proposition V) :
    (ofProposition φ).toProposition = φ := by
  induction φ with
  | atom v => rfl
  | falsum => rfl
  | and A B ihA ihB =>
    change Proposition.and (ofProposition A).toProposition (ofProposition B).toProposition = _
    rw [ihA, ihB]
  | or A B ihA ihB =>
    change Proposition.or (ofProposition A).toProposition (ofProposition B).toProposition = _
    rw [ihA, ihB]
  | imp A B ihA ihB =>
    change Proposition.imp (ofProposition A).toProposition (ofProposition B).toProposition = _
    rw [ihA, ihB]

@[simp] theorem BasisFormula.ofProposition_toProposition {V : Type*}
    (φ : BasisFormula stdBasis V) : ofProposition φ.toProposition = φ := by
  induction φ with
  | atom v => rfl
  | app c args ih =>
    cases c with
    | falsum =>
      simp only [toProposition, ofProposition]
      congr 1
      funext i
      exact i.elim0
    | and | or | imp =>
      simp only [toProposition, ofProposition]
      congr 1
      funext i
      fin_cases i
      · exact ih ⟨0, by decide⟩
      · exact ih ⟨1, by decide⟩

@[simp] theorem BasisFormula.eval_ofProposition {V : Type*} (σ : V → Bool) (φ : Proposition V) :
    (ofProposition φ).eval σ = φ.eval σ := by
  induction φ with
  | atom v => rfl
  | falsum => rfl
  | and A B ihA ihB =>
    change ((ofProposition A).eval σ && (ofProposition B).eval σ) = (A.eval σ && B.eval σ)
    rw [ihA, ihB]
  | or A B ihA ihB =>
    change ((ofProposition A).eval σ || (ofProposition B).eval σ) = (A.eval σ || B.eval σ)
    rw [ihA, ihB]
  | imp A B ihA ihB =>
    rw [Proposition.eval_imp_bool]
    change (!(ofProposition A).eval σ || (ofProposition B).eval σ) = (!A.eval σ || B.eval σ)
    rw [ihA, ihB]

@[simp] theorem BasisFormula.eval_toProposition {V : Type*} (σ : V → Bool)
    (φ : BasisFormula stdBasis V) : φ.toProposition.eval σ = φ.eval σ := by
  rw [← eval_ofProposition, ofProposition_toProposition]

@[simp] theorem BasisFormula.size_ofProposition {V : Type*} (φ : Proposition V) :
    (ofProposition φ).size = φ.size := by
  induction φ with
  | atom v => rfl
  | falsum => simp [ofProposition, Proposition.size, stdBasis]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    change 1 + ∑ i : Fin 2,
      (if i.val = 0 then ofProposition A else ofProposition B).size = A.size + B.size + 1
    rw [Fin.sum_univ_two]
    change 1 + ((ofProposition A).size + (ofProposition B).size) = A.size + B.size + 1
    omega

@[simp] theorem BasisFormula.size_toProposition {V : Type*} (φ : BasisFormula stdBasis V) :
    φ.toProposition.size = φ.size := by
  rw [← size_ofProposition, ofProposition_toProposition]

theorem BasisFormula.ofProposition_subst {U V : Type*} (f : U → Proposition V)
    (φ : Proposition U) :
    ofProposition (φ.subst f) = (ofProposition φ).subst (fun u => ofProposition (f u)) := by
  induction φ with
  | atom u => rfl
  | falsum =>
    simp only [Proposition.subst, ofProposition]
    congr 1
    funext i
    exact i.elim0
  | and A B ihA ihB =>
    change ofProposition (.and (A.subst f) (B.subst f)) = _
    simp only [ofProposition]
    congr 1
    funext i
    fin_cases i
    · exact ihA
    · exact ihB
  | or A B ihA ihB =>
    change ofProposition (.or (A.subst f) (B.subst f)) = _
    simp only [ofProposition]
    congr 1
    funext i
    fin_cases i
    · exact ihA
    · exact ihB
  | imp A B ihA ihB =>
    change ofProposition (.imp (A.subst f) (B.subst f)) = _
    simp only [ofProposition]
    congr 1
    funext i
    fin_cases i
    · exact ihA
    · exact ihB

theorem BasisFormula.toProposition_subst {U V : Type*} (f : U → BasisFormula stdBasis V)
    (φ : BasisFormula stdBasis U) :
    (φ.subst f).toProposition = φ.toProposition.subst (fun u => (f u).toProposition) := by
  have h := ofProposition_subst (fun u => (f u).toProposition) φ.toProposition
  simp only [ofProposition_toProposition] at h
  rw [← h, toProposition_ofProposition]

/-- Depth of a `Proposition V` (atoms and `⊥` have depth `0`; binary connectives add `1`). -/
@[expose] def propDepth {V : Type*} : Proposition V → ℕ
  | .atom _ => 0
  | .falsum => 0
  | .and A B | .or A B | .imp A B => 1 + max (propDepth A) (propDepth B)

/-- Every `Proposition V` has `size + 1 ≤ 2 ^ (propDepth + 1)`. -/
theorem size_add_one_le_two_pow_propDepth {V : Type*} (φ : Proposition V) :
    φ.size + 1 ≤ 2 ^ (propDepth φ + 1) := by
  induction φ with
  | atom _ => simp [Proposition.size, propDepth]
  | falsum => simp [Proposition.size, propDepth]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [Proposition.size, propDepth]
    have hA : 2 ^ (propDepth A + 1) ≤ 2 ^ (max (propDepth A) (propDepth B) + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hB : 2 ^ (propDepth B + 1) ≤ 2 ^ (max (propDepth A) (propDepth B) + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ (1 + max (propDepth A) (propDepth B) + 1) =
        2 ^ (max (propDepth A) (propDepth B) + 1) + 2 ^ (max (propDepth A) (propDepth B) + 1) := by
      have : 1 + max (propDepth A) (propDepth B) + 1 =
          (max (propDepth A) (propDepth B) + 1) + 1 := by omega
      rw [this, pow_succ]
      ring
    omega

/-- Depth of a substituted `Proposition`. -/
theorem propDepth_subst_le {U V : Type*} {f : U → Proposition V} {D : ℕ}
    (hf : ∀ u, propDepth (f u) ≤ D) (φ : Proposition U) :
    propDepth (φ.subst f) ≤ propDepth φ + D := by
  induction φ with
  | atom u => simpa [Proposition.subst, propDepth] using hf u
  | falsum => simp [Proposition.subst, propDepth]
  | and A B ihA ihB =>
    change propDepth (.and (A.subst f) (B.subst f)) ≤ _
    simp only [propDepth]
    omega
  | or A B ihA ihB =>
    change propDepth (.or (A.subst f) (B.subst f)) ≤ _
    simp only [propDepth]
    omega
  | imp A B ihA ihB =>
    change propDepth (.imp (A.subst f) (B.subst f)) ≤ _
    simp only [propDepth]
    omega

/-- Disjunctive-normal-form synthesis over `Proposition (Fin k)` showing every Boolean function is
expressible in `stdBasis`. -/
private theorem exists_proposition_eval_eq :
    ∀ (k : ℕ) (f : (Fin k → Bool) → Bool), ∃ φ : Proposition (Fin k), ∀ σ, φ.eval σ = f σ
  | 0, f => by
    refine ⟨if f Fin.elim0 then ⊤ else ⊥, fun σ => ?_⟩
    rw [Subsingleton.elim σ Fin.elim0]
    cases hf : f Fin.elim0
    · simp
    · rfl
  | k + 1, f => by
    obtain ⟨φ₀, h₀⟩ := exists_proposition_eval_eq k (fun τ => f (Fin.cons false τ))
    obtain ⟨φ₁, h₁⟩ := exists_proposition_eval_eq k (fun τ => f (Fin.cons true τ))
    let lift : Proposition (Fin k) → Proposition (Fin (k + 1)) :=
      Proposition.subst (fun i => .atom i.succ)
    have hlift (ψ : Proposition (Fin k)) (σ : Fin (k + 1) → Bool) :
        (lift ψ).eval σ = ψ.eval (fun i => σ i.succ) := by
      dsimp only [lift]
      rw [← BasisFormula.eval_ofProposition, BasisFormula.ofProposition_subst,
        BasisFormula.eval_subst, BasisFormula.eval_ofProposition]
      rfl
    refine ⟨.or (.and (.atom 0) (lift φ₁)) (.and (Proposition.neg (.atom 0)) (lift φ₀)),
      fun σ => ?_⟩
    have heq : σ = Fin.cons (σ 0) (fun i => σ i.succ) := (Fin.cons_self_tail σ).symm
    conv_rhs => rw [heq]
    simp only [Proposition.eval, hlift, h₀, h₁]
    cases σ 0 <;> simp

/-- `stdBasis` (`{⊥, ∧, ∨, →}`) is functionally complete. -/
theorem stdBasis_isFunctionallyComplete : stdBasis.IsFunctionallyComplete := fun k f => by
  obtain ⟨φ, hφ⟩ := exists_proposition_eval_eq k f
  exact ⟨BasisFormula.ofProposition φ, fun σ => by rw [BasisFormula.eval_ofProposition, hφ]⟩

private theorem exists_basisFormula_of_prop_of_ops {B : ConnectiveBasis} {V : Type*}
    (botF : BasisFormula B V) (hbot : ∀ σ, botF.eval σ = false)
    (andF orF impF : BasisFormula B V → BasisFormula B V → BasisFormula B V)
    (hand : ∀ σ A B, (andF A B).eval σ = (A.eval σ && B.eval σ))
    (hor : ∀ σ A B, (orF A B).eval σ = (A.eval σ || B.eval σ))
    (himp : ∀ σ A B, (impF A B).eval σ = (!A.eval σ || B.eval σ))
    (φ : Proposition V) : ∃ ψ : BasisFormula B V, ∀ σ, ψ.eval σ = φ.eval σ := by
  induction φ with
  | atom v => exact ⟨.atom v, fun _ => rfl⟩
  | falsum => exact ⟨botF, hbot⟩
  | and A B ihA ihB =>
    obtain ⟨ψA, hA⟩ := ihA
    obtain ⟨ψB, hB⟩ := ihB
    exact ⟨andF ψA ψB, fun σ => by rw [hand, hA, hB, Proposition.eval_and_bool]⟩
  | or A B ihA ihB =>
    obtain ⟨ψA, hA⟩ := ihA
    obtain ⟨ψB, hB⟩ := ihB
    exact ⟨orF ψA ψB, fun σ => by rw [hor, hA, hB, Proposition.eval_or_bool]⟩
  | imp A B ihA ihB =>
    obtain ⟨ψA, hA⟩ := ihA
    obtain ⟨ψB, hB⟩ := ihB
    exact ⟨impF ψA ψB, fun σ => by rw [himp, hA, hB, Proposition.eval_imp_bool]⟩

/-- The single-connective Sheffer-stroke (`nand`) basis: arity `2`, truth table `!(a && b)`. -/
@[expose] def nandBasis : ConnectiveBasis where
  Conn := Unit
  arity _ := 2
  evalConn _ v := !(v 0 && v 1)

/-- Helper constructor for `nand` in `nandBasis`. -/
@[expose] def nandFormula {V : Type*} (A B : BasisFormula nandBasis V) : BasisFormula nandBasis V :=
  .app () fun i => if i.val = 0 then A else B

@[simp] theorem eval_nandFormula {V : Type*} (σ : V → Bool) (A B : BasisFormula nandBasis V) :
    (nandFormula A B).eval σ = !(A.eval σ && B.eval σ) := by
  simp [nandFormula, nandBasis]

/-- Functional completeness of `nandBasis` for every positive arity `k ≥ 1` (the `k = 0` constant
functions require a 0-ary constant or at least one variable). -/
theorem nandBasis_expresses_pos {k : ℕ} (hk : 0 < k) (f : (Fin k → Bool) → Bool) :
    ∃ φ : BasisFormula nandBasis (Fin k), ∀ σ, φ.eval σ = f σ := by
  obtain ⟨p, hp⟩ := exists_proposition_eval_eq k f
  let x₀ : BasisFormula nandBasis (Fin k) := .atom ⟨0, hk⟩
  let negN (A : BasisFormula nandBasis (Fin k)) := nandFormula A A
  let andN (A B : BasisFormula nandBasis (Fin k)) := negN (nandFormula A B)
  let orN (A B : BasisFormula nandBasis (Fin k)) := nandFormula (negN A) (negN B)
  let impN (A B : BasisFormula nandBasis (Fin k)) := nandFormula A (negN B)
  obtain ⟨ψ, hψ⟩ := exists_basisFormula_of_prop_of_ops
    (andN x₀ (negN x₀))
    (fun σ => by simp only [andN, negN, eval_nandFormula]; cases x₀.eval σ <;> rfl)
    andN orN impN
    (fun σ A B => by
      simp only [andN, negN, eval_nandFormula]
      cases A.eval σ <;> cases B.eval σ <;> rfl)
    (fun σ A B => by
      simp only [orN, negN, eval_nandFormula]
      cases A.eval σ <;> cases B.eval σ <;> rfl)
    (fun σ A B => by
      simp only [impN, negN, eval_nandFormula]
      cases A.eval σ <;> cases B.eval σ <;> rfl)
    p
  exact ⟨ψ, fun σ => (hψ σ).trans (hp σ)⟩

/-- Connective basis with `nand` and constant `⊥` (fully functionally complete at all arities
`k ≥ 0`, including `k = 0`). -/
inductive NandBotConn where
  | bot
  | nand
  deriving DecidableEq

instance : Fintype NandBotConn where
  elems := {.bot, .nand}
  complete c := by cases c <;> simp

/-- The Sheffer-stroke basis augmented with `⊥` (`{⊥, nand}`), functionally complete at all
arities `k ≥ 0`. -/
@[expose] def nandBotBasis : ConnectiveBasis where
  Conn := NandBotConn
  arity
    | .bot => 0
    | .nand => 2
  evalConn
    | .bot, _ => false
    | .nand, v => !(v 0 && v 1)

/-- `{⊥, nand}` (`nandBotBasis`) is functionally complete at all arities `k ≥ 0`. -/
theorem nandBotBasis_isFunctionallyComplete : nandBotBasis.IsFunctionallyComplete := fun k f => by
  obtain ⟨p, hp⟩ := exists_proposition_eval_eq k f
  let nd (A B : BasisFormula nandBotBasis (Fin k)) : BasisFormula nandBotBasis (Fin k) :=
    .app .nand fun i => if i.val = 0 then A else B
  let ng (A : BasisFormula nandBotBasis (Fin k)) := nd A A
  have hnd (σ : Fin k → Bool) (A B : BasisFormula nandBotBasis (Fin k)) :
      (nd A B).eval σ = !(A.eval σ && B.eval σ) := by
    simp [nd, nandBotBasis]
  obtain ⟨ψ, hψ⟩ := exists_basisFormula_of_prop_of_ops
    (BasisFormula.app (B := nandBotBasis) .bot Fin.elim0) (fun _ => rfl)
    (fun A B => ng (nd A B)) (fun A B => nd (ng A) (ng B)) (fun A B => nd A (ng B))
    (fun σ A B => by
      simp only [ng, hnd]
      cases A.eval σ <;> cases B.eval σ <;> rfl)
    (fun σ A B => by
      simp only [ng, hnd]
      cases A.eval σ <;> cases B.eval σ <;> rfl)
    (fun σ A B => by
      simp only [ng, hnd]
      cases A.eval σ <;> cases B.eval σ <;> rfl)
    p
  exact ⟨ψ, fun σ => (hψ σ).trans (hp σ)⟩

/-! ### 3. Naive connective-by-connective translation -/

/-- A connective dictionary mapping each connective `c : B₁.Conn` to a semantically equivalent
`BasisFormula B₂ (Fin (B₁.arity c))`. -/
structure BasisTranslation (B₁ B₂ : ConnectiveBasis) where
  /-- Defining `B₂`-formula for each connective of `B₁`. -/
  tr : ∀ c : B₁.Conn, BasisFormula B₂ (Fin (B₁.arity c))
  /-- Semantic faithfulness of each connective definition. -/
  eval_tr : ∀ (c : B₁.Conn) (v : Fin (B₁.arity c) → Bool), (tr c).eval v = B₁.evalConn c v

/-- Every functionally complete basis `B₂` admits a faithful `BasisTranslation` from any `B₁`. -/
noncomputable def BasisTranslation.ofComplete (B₁ : ConnectiveBasis) {B₂ : ConnectiveBasis}
    (hB₂ : B₂.IsFunctionallyComplete) : BasisTranslation B₁ B₂ where
  tr c := (hB₂ (B₁.arity c) (B₁.evalConn c)).choose
  eval_tr c := (hB₂ (B₁.arity c) (B₁.evalConn c)).choose_spec

/-- Maximum formula size of a connective definition in `T`. -/
@[expose] def BasisTranslation.maxSize {B₁ B₂ : ConnectiveBasis} (T : BasisTranslation B₁ B₂) : ℕ :=
  max 2 (Finset.univ.sup fun c => (T.tr c).size)

/-- Maximum formula depth of a connective definition in `T`. -/
@[expose] def BasisTranslation.maxDepth {B₁ B₂ : ConnectiveBasis} (T : BasisTranslation B₁ B₂) :
    ℕ :=
  max 1 (Finset.univ.sup fun c => (T.tr c).depth)

namespace BasisFormula

/-- Direct connective-by-connective translation along a `BasisTranslation B₁ B₂`. -/
@[expose] def translateNaive {B₁ B₂ : ConnectiveBasis} {V : Type*} (T : BasisTranslation B₁ B₂) :
    BasisFormula B₁ V → BasisFormula B₂ V
  | .atom v => .atom v
  | .app c args => (T.tr c).subst fun i => translateNaive T (args i)

@[simp] theorem translateNaive_atom {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B₁ B₂) (v : V) :
    translateNaive T (.atom v) = .atom v := rfl

@[simp] theorem translateNaive_app {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B₁ B₂) (c : B₁.Conn) (args : Fin (B₁.arity c) → BasisFormula B₁ V) :
    translateNaive T (.app c args) = (T.tr c).subst fun i => translateNaive T (args i) := rfl

/-- `translateNaive` preserves Boolean semantics. -/
theorem eval_translateNaive {B₁ B₂ : ConnectiveBasis} {V : Type*} (T : BasisTranslation B₁ B₂)
    (σ : V → Bool) (φ : BasisFormula B₁ V) :
    (translateNaive T φ).eval σ = φ.eval σ := by
  induction φ with
  | atom v => rfl
  | app c args ih =>
    rw [translateNaive_app, eval_subst, eval_app, T.eval_tr]
    congr 1
    funext i
    exact ih i

/-- `translateNaive` commutes with uniform substitution. -/
theorem translateNaive_subst {B₁ B₂ : ConnectiveBasis} {U V : Type*} (T : BasisTranslation B₁ B₂)
    (f : U → BasisFormula B₁ V) (φ : BasisFormula B₁ U) :
    translateNaive T (φ.subst f) = (translateNaive T φ).subst fun u => translateNaive T (f u) := by
  induction φ with
  | atom u => rfl
  | app c args ih =>
    simp only [subst_app, translateNaive_app, subst_comp]
    congr 1
    funext i
    exact ih i

/-- Depth bound for `translateNaive`: linear in `φ.depth`. -/
theorem depth_translateNaive_le {B₁ B₂ : ConnectiveBasis} {V : Type*} (T : BasisTranslation B₁ B₂)
    (φ : BasisFormula B₁ V) : (translateNaive T φ).depth ≤ T.maxDepth * φ.depth := by
  induction φ with
  | atom _ => simp
  | app c args ih =>
    rw [translateNaive_app, depth_app]
    let d := Finset.univ.sup fun i => (args i).depth
    have hD : ∀ i, (translateNaive T (args i)).depth ≤ T.maxDepth * d := fun i =>
      (ih i).trans (Nat.mul_le_mul_left _
        (Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ i)))
    have htr : (T.tr c).depth ≤ T.maxDepth :=
      (Finset.le_sup (f := fun c' => (T.tr c').depth) (Finset.mem_univ c)).trans (le_max_right _ _)
    have h1 := depth_subst_le hD (T.tr c)
    calc ((T.tr c).subst fun i => translateNaive T (args i)).depth
        ≤ (T.tr c).depth + T.maxDepth * d := h1
      _ ≤ T.maxDepth + T.maxDepth * d := Nat.add_le_add_right htr _
      _ = T.maxDepth * (1 + d) := by ring

/-- Size bound for `translateNaive`: exponential only in `φ.depth` (so polynomial on balanced
formulas). -/
theorem size_translateNaive_le {B₁ B₂ : ConnectiveBasis} {V : Type*} (T : BasisTranslation B₁ B₂)
    (φ : BasisFormula B₁ V) : (translateNaive T φ).size ≤ T.maxSize ^ (φ.depth + 1) := by
  have h1S : 1 ≤ T.maxSize := le_trans (by decide) (le_max_left 2 _)
  induction φ with
  | atom _ =>
    simp only [translateNaive_atom, size_atom, depth_atom, zero_add, pow_one]
    exact h1S
  | app c args ih =>
    rw [translateNaive_app, depth_app]
    let d := Finset.univ.sup fun i => (args i).depth
    have hM : ∀ i, (translateNaive T (args i)).size ≤ T.maxSize ^ (d + 1) := fun i =>
      (ih i).trans (Nat.pow_le_pow_right h1S (Nat.add_le_add_right
        (Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ i)) 1))
    have htr : (T.tr c).size ≤ T.maxSize :=
      (Finset.le_sup (f := fun c' => (T.tr c').size) (Finset.mem_univ c)).trans (le_max_right _ _)
    have h1pow : 1 ≤ T.maxSize ^ (d + 1) := Nat.one_le_pow _ _ h1S
    have hsub := size_subst_le hM (T.tr c)
    rw [Nat.max_eq_right h1pow] at hsub
    calc ((T.tr c).subst fun i => translateNaive T (args i)).size
        ≤ (T.tr c).size * T.maxSize ^ (d + 1) := hsub
      _ ≤ T.maxSize * T.maxSize ^ (d + 1) := Nat.mul_le_mul_right _ htr
      _ = T.maxSize ^ (1 + d + 1) := by
        rw [← pow_succ']
        congr 1
        omega

/-- Translating a `Proposition V` directly into any basis `B₂` along `T : stdBasis → B₂`. -/
@[expose] def translateProp {B₂ : ConnectiveBasis} {V : Type*} (T : BasisTranslation stdBasis B₂)
    (φ : Proposition V) : BasisFormula B₂ V :=
  translateNaive T (ofProposition φ)

theorem eval_translateProp {B₂ : ConnectiveBasis} {V : Type*} (T : BasisTranslation stdBasis B₂)
    (σ : V → Bool) (φ : Proposition V) : (translateProp T φ).eval σ = φ.eval σ := by
  rw [translateProp, eval_translateNaive, eval_ofProposition]

theorem translateProp_subst {B₂ : ConnectiveBasis} {U V : Type*} (T : BasisTranslation stdBasis B₂)
    (f : U → Proposition V) (φ : Proposition U) :
    translateProp T (φ.subst f) = (translateProp T φ).subst fun u => translateProp T (f u) := by
  rw [translateProp, ofProposition_subst, translateNaive_subst]
  rfl

theorem depth_ofProposition_le {V : Type*} (φ : Proposition V) :
    (ofProposition φ).depth ≤ propDepth φ + 1 := by
  induction φ with
  | atom _ => simp [ofProposition, propDepth]
  | falsum => simp [ofProposition, propDepth, stdBasis]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [ofProposition, depth_app, propDepth, stdBasis]
    have hsup : (Finset.univ.sup fun i : Fin 2 =>
        (if i.val = 0 then ofProposition A else ofProposition B).depth) ≤
        max (propDepth A) (propDepth B) + 1 := by
      refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · simp only [↓reduceIte]
        omega
      · simp only [one_ne_zero, ↓reduceIte]
        omega
    change 1 + (Finset.univ.sup fun i : Fin 2 =>
      (if i.val = 0 then ofProposition A else ofProposition B).depth) ≤ _
    omega

theorem size_translateProp_le {B₂ : ConnectiveBasis} {V : Type*} (T : BasisTranslation stdBasis B₂)
    (φ : Proposition V) : (translateProp T φ).size ≤ T.maxSize ^ (propDepth φ + 2) := by
  have h1S : 1 ≤ T.maxSize := le_trans (by decide) (le_max_left 2 _)
  exact (size_translateNaive_le T (ofProposition φ)).trans
    (Nat.pow_le_pow_right h1S (Nat.add_le_add_right (depth_ofProposition_le φ) 1))

theorem depth_translateProp_le {B₂ : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation stdBasis B₂) (φ : Proposition V) :
    (translateProp T φ).depth ≤ T.maxDepth * (propDepth φ + 1) :=
  (depth_translateNaive_le T (ofProposition φ)).trans
    (Nat.mul_le_mul_left _ (depth_ofProposition_le φ))

end BasisFormula

/-! ### 4. 1-Hole Contexts and Spira–Reckhow Balanced Translation into `Proposition V` -/

/-- A single-step 1-hole context frame over `B`: a connective `conn`, a designated hole slot
`hole : Fin (B.arity conn)`, and sibling formulas `args` (where `args hole` is unused). -/
structure CtxFrame (B : ConnectiveBasis) (V : Type*) where
  /-- The connective at this frame. -/
  conn : B.Conn
  /-- The argument slot occupied by the hole. -/
  hole : Fin (B.arity conn)
  /-- Sibling subformulas (only slots `i ≠ hole` are used). -/
  args : Fin (B.arity conn) → BasisFormula B V

/-- Plug a formula `ψ` into a single context frame `F`. -/
@[expose] def plugFrame {B : ConnectiveBasis} {V : Type*} (F : CtxFrame B V)
    (ψ : BasisFormula B V) : BasisFormula B V :=
  .app F.conn (Function.update F.args F.hole ψ)

/-- Size contribution of a single context frame `F`: `1` for the connective plus the sizes of all
non-hole sibling subformulas. -/
@[expose] def frameSize {B : ConnectiveBasis} {V : Type*} (F : CtxFrame B V) : ℕ :=
  1 + ∑ i : Fin (B.arity F.conn), if i = F.hole then 0 else (F.args i).size

theorem frameSize_pos {B : ConnectiveBasis} {V : Type*} (F : CtxFrame B V) : 1 ≤ frameSize F := by
  simp [frameSize]

theorem size_plugFrame {B : ConnectiveBasis} {V : Type*} (F : CtxFrame B V)
    (ψ : BasisFormula B V) : (plugFrame F ψ).size = frameSize F + ψ.size := by
  simp only [plugFrame, BasisFormula.size_app, frameSize]
  have hsum : (∑ i : Fin (B.arity F.conn), (Function.update F.args F.hole ψ i).size) =
      ψ.size + ∑ i : Fin (B.arity F.conn), if i = F.hole then 0 else (F.args i).size := by
    have hsplit : ∀ i : Fin (B.arity F.conn),
        (Function.update F.args F.hole ψ i).size =
          (if i = F.hole then ψ.size else 0) + (if i = F.hole then 0 else (F.args i).size) := by
      intro i
      by_cases h : i = F.hole
      · subst h
        simp
      · simp [h]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    simp
  omega

theorem size_sibling_lt_frameSize {B : ConnectiveBasis} {V : Type*} (F : CtxFrame B V)
    {i : Fin (B.arity F.conn)} (hi : i ≠ F.hole) : (F.args i).size < frameSize F := by
  rw [frameSize]
  have hle : (if i = F.hole then 0 else (F.args i).size) ≤
      ∑ j : Fin (B.arity F.conn), if j = F.hole then 0 else (F.args j).size :=
    Finset.single_le_sum (f := fun j => if j = F.hole then 0 else (F.args j).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [hi, ↓reduceIte] at hle
  omega

/-- Plug a formula `ψ` into a 1-hole context chain `C : List (CtxFrame B V)` (head is outermost). -/
@[expose] def plugCtx {B : ConnectiveBasis} {V : Type*} :
    List (CtxFrame B V) → BasisFormula B V → BasisFormula B V
  | [], ψ => ψ
  | F :: C, ψ => plugFrame F (plugCtx C ψ)

/-- Total size of a 1-hole context chain `C`. -/
@[expose] def ctxSize {B : ConnectiveBasis} {V : Type*} (C : List (CtxFrame B V)) : ℕ :=
  (C.map frameSize).sum

@[simp] theorem plugCtx_nil {B : ConnectiveBasis} {V : Type*} (ψ : BasisFormula B V) :
    plugCtx [] ψ = ψ := rfl

@[simp] theorem plugCtx_cons {B : ConnectiveBasis} {V : Type*} (F : CtxFrame B V)
    (C : List (CtxFrame B V)) (ψ : BasisFormula B V) :
    plugCtx (F :: C) ψ = plugFrame F (plugCtx C ψ) := rfl

@[simp] theorem plugCtx_append {B : ConnectiveBasis} {V : Type*} (C₁ C₂ : List (CtxFrame B V))
    (ψ : BasisFormula B V) : plugCtx (C₁ ++ C₂) ψ = plugCtx C₁ (plugCtx C₂ ψ) := by
  induction C₁ with
  | nil => rfl
  | cons F C₁ ih => simp [ih]

@[simp] theorem ctxSize_nil {B : ConnectiveBasis} {V : Type*} :
    ctxSize ([] : List (CtxFrame B V)) = 0 := rfl

@[simp] theorem ctxSize_cons {B : ConnectiveBasis} {V : Type*} (F : CtxFrame B V)
    (C : List (CtxFrame B V)) : ctxSize (F :: C) = frameSize F + ctxSize C := rfl

@[simp] theorem ctxSize_append {B : ConnectiveBasis} {V : Type*} (C₁ C₂ : List (CtxFrame B V)) :
    ctxSize (C₁ ++ C₂) = ctxSize C₁ + ctxSize C₂ := by
  simp [ctxSize, List.map_append, List.sum_append]

theorem length_le_ctxSize {B : ConnectiveBasis} {V : Type*} (C : List (CtxFrame B V)) :
    C.length ≤ ctxSize C := by
  induction C with
  | nil => simp
  | cons F C ih =>
    have := frameSize_pos F
    simp only [List.length_cons, ctxSize_cons]
    omega

theorem size_plugCtx {B : ConnectiveBasis} {V : Type*} (C : List (CtxFrame B V))
    (ψ : BasisFormula B V) : (plugCtx C ψ).size = ctxSize C + ψ.size := by
  induction C with
  | nil => simp
  | cons F C ih =>
    simp only [plugCtx_cons, size_plugFrame, ctxSize_cons, ih]
    omega

/-- Evaluate a single context frame with Boolean value `b` in its hole. -/
@[expose] def evalFrame {B : ConnectiveBasis} {V : Type*} (σ : V → Bool) (F : CtxFrame B V)
    (b : Bool) : Bool :=
  B.evalConn F.conn (Function.update (fun i => (F.args i).eval σ) F.hole b)

theorem eval_plugFrame {B : ConnectiveBasis} {V : Type*} (σ : V → Bool) (F : CtxFrame B V)
    (ψ : BasisFormula B V) :
    (plugFrame F ψ).eval σ = evalFrame σ F (ψ.eval σ) := by
  simp only [plugFrame, BasisFormula.eval_app, evalFrame]
  congr 1
  funext i
  by_cases h : i = F.hole
  · subst h
    simp
  · simp [h]

/-- Evaluate a 1-hole context chain `C` with Boolean value `b` in its hole. -/
@[expose] def evalCtx {B : ConnectiveBasis} {V : Type*} (σ : V → Bool) :
    List (CtxFrame B V) → Bool → Bool
  | [], b => b
  | F :: C, b => evalFrame σ F (evalCtx σ C b)

@[simp] theorem evalCtx_nil {B : ConnectiveBasis} {V : Type*} (σ : V → Bool) (b : Bool) :
    evalCtx σ ([] : List (CtxFrame B V)) b = b := rfl

@[simp] theorem evalCtx_cons {B : ConnectiveBasis} {V : Type*} (σ : V → Bool) (F : CtxFrame B V)
    (C : List (CtxFrame B V)) (b : Bool) :
    evalCtx σ (F :: C) b = evalFrame σ F (evalCtx σ C b) := rfl

theorem evalCtx_append {B : ConnectiveBasis} {V : Type*} (σ : V → Bool)
    (C₁ C₂ : List (CtxFrame B V)) (b : Bool) :
    evalCtx σ (C₁ ++ C₂) b = evalCtx σ C₁ (evalCtx σ C₂ b) := by
  induction C₁ with
  | nil => rfl
  | cons F C₁ ih => simp [ih]

theorem eval_plugCtx {B : ConnectiveBasis} {V : Type*} (σ : V → Bool) (C : List (CtxFrame B V))
    (ψ : BasisFormula B V) : (plugCtx C ψ).eval σ = evalCtx σ C (ψ.eval σ) := by
  induction C with
  | nil => rfl
  | cons F C ih => rw [plugCtx_cons, eval_plugFrame, ih, evalCtx_cons]

/-! ### 5. Heavy-child decomposition and weighted context midpoint -/

/-- Find a child of `args` whose size exceeds `bound / 2` (i.e. `2 * (args i).size > bound`). -/
private def findHeavyChild {B : ConnectiveBasis} {V : Type*} (bound : ℕ) (c : B.Conn)
    (args : Fin (B.arity c) → BasisFormula B V) : Option (Fin (B.arity c)) :=
  (List.finRange (B.arity c)).find? fun i => decide (bound < 2 * (args i).size)

private theorem findHeavyChild_some {B : ConnectiveBasis} {V : Type*} {bound : ℕ} {c : B.Conn}
    {args : Fin (B.arity c) → BasisFormula B V} {i : Fin (B.arity c)}
    (h : findHeavyChild bound c args = some i) : bound < 2 * (args i).size := by
  have := List.find?_some h
  simpa using this

private theorem findHeavyChild_none {B : ConnectiveBasis} {V : Type*} {bound : ℕ} {c : B.Conn}
    {args : Fin (B.arity c) → BasisFormula B V}
    (h : findHeavyChild bound c args = none) (i : Fin (B.arity c)) :
    2 * (args i).size ≤ bound := by
  have h' := List.find?_eq_none.1 h i (List.mem_finRange i)
  simp only [decide_eq_true_eq, not_lt] at h'
  exact h'

/-- Walk down the unique heavy child (with `2 * size > bound`) starting from `u`, returning the
context chain `C` and deepest heavy node `u₀` with `plugCtx C u₀ = u`. -/
def heavySplit {B : ConnectiveBasis} {V : Type*} (bound : ℕ) :
    BasisFormula B V → List (CtxFrame B V) × BasisFormula B V
  | .atom v => ([], .atom v)
  | .app c args =>
    match findHeavyChild bound c args with
    | none => ([], .app c args)
    | some i =>
      let res := heavySplit bound (args i)
      (⟨c, i, args⟩ :: res.1, res.2)
termination_by u => u.size
decreasing_by
  exact BasisFormula.size_arg_lt c args i

theorem plugCtx_heavySplit {B : ConnectiveBasis} {V : Type*} (bound : ℕ) (u : BasisFormula B V) :
    plugCtx (heavySplit bound u).1 (heavySplit bound u).2 = u := by
  fun_induction heavySplit bound u with
  | case1 v => rfl
  | case2 c args _ => rfl
  | case3 c args i _ res ih =>
    change plugFrame ⟨c, i, args⟩ (plugCtx res.1 res.2) = BasisFormula.app c args
    rw [ih]
    simp [plugFrame]

theorem heavySplit_size_gt {B : ConnectiveBasis} {V : Type*} {bound : ℕ} {u : BasisFormula B V}
    (hu : bound < 2 * u.size) : bound < 2 * (heavySplit bound u).2.size := by
  fun_induction heavySplit bound u with
  | case1 v => exact hu
  | case2 c args _ => exact hu
  | case3 c args i h res ih => exact ih (findHeavyChild_some h)

theorem heavySplit_children_le {B : ConnectiveBasis} {V : Type*} (bound : ℕ)
    (u : BasisFormula B V) :
    match (heavySplit bound u).2 with
    | .atom _ => True
    | .app _ args => ∀ i, 2 * (args i).size ≤ bound := by
  fun_induction heavySplit bound u with
  | case1 v => trivial
  | case2 c args h => exact findHeavyChild_none h
  | case3 c args i _ res ih => exact ih

/-- Find the first split index `p < C.length` where `2 * ctxSize (C.take (p + 1)) > ctxSize C`. -/
def midSplitIdx {B : ConnectiveBasis} {V : Type*} (C : List (CtxFrame B V)) : ℕ :=
  let s := ctxSize C
  let rec go (acc : ℕ) : List (CtxFrame B V) → ℕ
    | [] => 0
    | [_] => 0
    | F :: rest =>
      if s < 2 * (acc + frameSize F) then 0 else 1 + go (acc + frameSize F) rest
  go 0 C

private theorem midSplitIdx_go_spec {B : ConnectiveBasis} {V : Type*} (s : ℕ) :
    ∀ (acc : ℕ) (C : List (CtxFrame B V)),
      C ≠ [] → 2 * acc ≤ s → s < 2 * (acc + ctxSize C) →
      let p := midSplitIdx.go s acc C
      p < C.length ∧ 2 * (acc + ctxSize (C.take p)) ≤ s ∧
        s < 2 * (acc + ctxSize (C.take (p + 1))) := by
  intro acc C
  induction C generalizing acc with
  | nil =>
    intro h
    exact absurd rfl h
  | cons F rest ih =>
    intro _ hacc htot
    cases rest with
    | nil =>
      simp only [midSplitIdx.go, List.length_singleton, List.take_zero, ctxSize_nil, add_zero,
        List.take_succ_cons]
      exact ⟨by omega, hacc, htot⟩
    | cons F₂ rest₂ =>
      simp only [midSplitIdx.go]
      split_ifs with hgt
      · refine ⟨by simp, by simpa using hacc, ?_⟩
        simpa [ctxSize] using hgt
      · have hle : 2 * (acc + frameSize F) ≤ s := by omega
        have htot' : s < 2 * ((acc + frameSize F) + ctxSize (F₂ :: rest₂)) := by
          simp only [ctxSize_cons] at htot ⊢
          omega
        obtain ⟨hlt, hpre, hpost⟩ := ih (acc + frameSize F) (by simp) hle htot'
        set q := midSplitIdx.go s (acc + frameSize F) (F₂ :: rest₂)
        have h1q : 1 + q = q + 1 := Nat.add_comm 1 q
        refine ⟨by simp only [List.length_cons] at hlt ⊢; omega, ?_, ?_⟩
        · rw [h1q, List.take_succ_cons, ctxSize_cons]
          omega
        · rw [show 1 + q + 1 = (q + 1) + 1 by omega, List.take_succ_cons, ctxSize_cons]
          omega

theorem midSplitIdx_spec {B : ConnectiveBasis} {V : Type*} {C : List (CtxFrame B V)}
    (hC : C ≠ []) :
    let p := midSplitIdx C
    p < C.length ∧
      2 * ctxSize (C.take p) ≤ ctxSize C ∧
      ctxSize C < 2 * ctxSize (C.take (p + 1)) := by
  have hpos : 0 < ctxSize C := by
    cases C with
    | nil => exact absurd rfl hC
    | cons F rest =>
      have := frameSize_pos F
      simp only [ctxSize_cons]
      omega
  simpa [midSplitIdx] using midSplitIdx_go_spec (ctxSize C) 0 C hC (by omega) (by omega)

theorem ctxSize_drop_midSplitIdx_lt {B : ConnectiveBasis} {V : Type*} {C : List (CtxFrame B V)}
    (hC : C ≠ []) : 2 * ctxSize (C.drop (midSplitIdx C + 1)) < ctxSize C := by
  obtain ⟨-, -, hpost⟩ := midSplitIdx_spec hC
  have hsplit : C.take (midSplitIdx C + 1) ++ C.drop (midSplitIdx C + 1) = C :=
    List.take_append_drop _ C
  have hsum : ctxSize (C.take (midSplitIdx C + 1)) + ctxSize (C.drop (midSplitIdx C + 1)) =
      ctxSize C := by
    rw [← ctxSize_append, hsplit]
  omega

/-! ### 6. Spira–Reckhow balanced translation `bal0` and `bal1` -/

/-- Multiplexer `(sel ∧ hi) ∨ (¬sel ∧ lo)` in `Proposition V`. -/
@[expose] def propMux {V : Type*} (sel hi lo : Proposition V) : Proposition V :=
  .or (.and sel hi) (.and (Proposition.neg sel) lo)

@[simp] theorem eval_propMux {V : Type*} (σ : V → Bool) (sel hi lo : Proposition V) :
    (propMux sel hi lo).eval σ = if sel.eval σ then hi.eval σ else lo.eval σ := by
  simp only [propMux, Proposition.eval_or_bool, Proposition.eval_and_bool,
    Proposition.eval_imp_bool, Proposition.eval_bot_bool]
  cases sel.eval σ <;> cases hi.eval σ <;> cases lo.eval σ <;> rfl

theorem propDepth_propMux_le {V : Type*} (sel hi lo : Proposition V) :
    propDepth (propMux sel hi lo) ≤
      max (propDepth sel) (max (propDepth hi) (propDepth lo)) + 3 := by
  simp only [propMux, Proposition.neg, propDepth]
  omega

/-- Single-step translation of a connective `c : B.Conn` into `Proposition V` using a fixed
`T : BasisTranslation B stdBasis`. -/
@[expose] def applyStdConn {B : ConnectiveBasis} {V : Type*} (T : BasisTranslation B stdBasis)
    (c : B.Conn) (args : Fin (B.arity c) → Proposition V) : Proposition V :=
  (T.tr c).toProposition.subst args

theorem eval_applyStdConn {B : ConnectiveBasis} {V : Type*} (T : BasisTranslation B stdBasis)
    (σ : V → Bool) (c : B.Conn) (args : Fin (B.arity c) → Proposition V) :
    (applyStdConn T c args).eval σ = B.evalConn c fun i => (args i).eval σ := by
  rw [applyStdConn, ← BasisFormula.eval_ofProposition, BasisFormula.ofProposition_subst,
    BasisFormula.ofProposition_toProposition, BasisFormula.eval_subst, T.eval_tr]
  congr 1
  funext i
  exact BasisFormula.eval_ofProposition σ (args i)

/-- Maximum `propDepth` of any connective definition in `T : BasisTranslation B stdBasis`. -/
@[expose] def stdTrMaxDepth {B : ConnectiveBasis} (T : BasisTranslation B stdBasis) : ℕ :=
  Finset.univ.sup fun c => propDepth (T.tr c).toProposition

theorem propDepth_applyStdConn_le {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (c : B.Conn) (args : Fin (B.arity c) → Proposition V)
    {D : ℕ} (hD : ∀ i, propDepth (args i) ≤ D) :
    propDepth (applyStdConn T c args) ≤ stdTrMaxDepth T + D := by
  have hc : propDepth (T.tr c).toProposition ≤ stdTrMaxDepth T :=
    Finset.le_sup (f := fun c' => propDepth (T.tr c').toProposition) (Finset.mem_univ c)
  exact (propDepth_subst_le hD _).trans (Nat.add_le_add_right hc D)

private def boolConst {V : Type*} (b : Bool) : Proposition V :=
  if b then ⊤ else ⊥

private theorem eval_boolConst {V : Type*} (σ : V → Bool) (b : Bool) :
    (boolConst b : Proposition V).eval σ = b := by
  cases b <;> rfl

private theorem propDepth_boolConst_le {V : Type*} (b : Bool) :
    propDepth (boolConst b : Proposition V) ≤ 1 := by
  cases b <;> simp [boolConst, propDepth, Top.top, Proposition.verum]

private theorem two_mul_ctxSize_heavySplit_lt {B : ConnectiveBasis} {V : Type*}
    (φ : BasisFormula B V) :
    2 * ctxSize (heavySplit φ.size φ).1 + 1 < 2 * φ.size := by
  have hplug := plugCtx_heavySplit φ.size φ
  have hsz := size_plugCtx (heavySplit φ.size φ).1 (heavySplit φ.size φ).2
  rw [hplug] at hsz
  have hpos : 1 ≤ φ.size := φ.size_pos
  have hgt : φ.size < 2 * (heavySplit φ.size φ).2.size := heavySplit_size_gt (by omega)
  omega

private theorem ctxSize_take_midSplitIdx_lt {B : ConnectiveBasis} {V : Type*}
    (F₁ F₂ : CtxFrame B V) (rest : List (CtxFrame B V)) :
    let C := F₁ :: F₂ :: rest
    2 * ctxSize (C.take (midSplitIdx C)) + 1 < 2 * ctxSize C + 1 := by
  intro C
  have hP := (midSplitIdx_spec (C := C) (by simp [C])).2.1
  have hge2 : 2 ≤ ctxSize C := by
    have := length_le_ctxSize C
    simp only [C, List.length_cons] at this
    dsimp only [C]
    omega
  omega

/-- Combined tagged argument for the mutual Spira–Reckhow recursion (`bal0` on `.inl φ`, `bal1` on
`.inr (C, b)`), ordered by `2 * φ.size` vs `2 * ctxSize C + 1`. -/
private def balMeasure {B : ConnectiveBasis} {V : Type*} :
    BasisFormula B V ⊕ (List (CtxFrame B V) × Bool) → ℕ
  | .inl φ => 2 * φ.size
  | .inr (C, _) => 2 * ctxSize C + 1

private def balRec {B : ConnectiveBasis} {V : Type*} (T : BasisTranslation B stdBasis) :
    BasisFormula B V ⊕ (List (CtxFrame B V) × Bool) → Proposition V
  | .inl (.atom v) => .atom v
  | .inl (.app c args) =>
    let φ : BasisFormula B V := .app c args
    let sp := heavySplit φ.size φ
    match hsp : sp.2 with
    | .atom v => .atom v
    | .app cu argsu =>
      let valU := applyStdConn T cu fun i => balRec T (.inl (argsu i))
      propMux valU (balRec T (.inr (sp.1, true))) (balRec T (.inr (sp.1, false)))
  | .inr ([], b) => boolConst b
  | .inr ([F], b) =>
    applyStdConn T F.conn fun i =>
      if i = F.hole then boolConst b else balRec T (.inl (F.args i))
  | .inr (F₁ :: F₂ :: rest, b) =>
    let C := F₁ :: F₂ :: rest
    let p := midSplitIdx C
    let P := C.take p
    let Q := C.drop (p + 1)
    let F := C.get ⟨p, (midSplitIdx_spec (by simp [C])).1⟩
    let qVal := balRec T (.inr (Q, b))
    let fVal := applyStdConn T F.conn fun i =>
      if i = F.hole then qVal else balRec T (.inl (F.args i))
    propMux fVal (balRec T (.inr (P, true))) (balRec T (.inr (P, false)))
termination_by x => balMeasure x
decreasing_by
  · simp only [balMeasure]
    have hch := heavySplit_children_le φ.size φ
    dsimp only [sp] at hsp
    rw [hsp] at hch
    have hle := hch i
    have hpos : 1 ≤ φ.size := φ.size_pos
    dsimp only [φ] at hle hpos
    omega
  · exact two_mul_ctxSize_heavySplit_lt φ
  · exact two_mul_ctxSize_heavySplit_lt φ
  · simp only [balMeasure, ctxSize_cons, ctxSize_nil, add_zero]
    have hlt := size_sibling_lt_frameSize F (by assumption)
    omega
  · simp only [balMeasure]
    have hQ := ctxSize_drop_midSplitIdx_lt (C := C) (by simp [C])
    dsimp only [C] at hQ
    omega
  · simp only [balMeasure]
    have hlt := size_sibling_lt_frameSize F (by assumption)
    have hF_le : frameSize F ≤ ctxSize C :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem C _))
    dsimp only [C, F, p] at hlt hF_le
    omega
  · exact ctxSize_take_midSplitIdx_lt F₁ F₂ rest
  · exact ctxSize_take_midSplitIdx_lt F₁ F₂ rest

/-- Spira–Reckhow balanced translation of a formula `φ : BasisFormula B V` into `Proposition V`. -/
def BasisFormula.bal0 {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (φ : BasisFormula B V) : Proposition V :=
  balRec T (.inl φ)

/-- Spira–Reckhow balanced translation of a 1-hole context `C` (evaluated at Boolean hole value `b`)
into `Proposition V`. -/
def BasisFormula.bal1 {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (C : List (CtxFrame B V)) (b : Bool) : Proposition V :=
  balRec T (.inr (C, b))

/-- Unfolding equation for `bal0 (.atom v)`. -/
@[simp] theorem BasisFormula.bal0_atom {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (v : V) : bal0 T (.atom v) = .atom v := by
  simp [bal0, balRec]

/-- Unfolding equation for `bal1 [] b`. -/
@[simp] theorem BasisFormula.bal1_nil {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (b : Bool) :
    bal1 T ([] : List (CtxFrame B V)) b = if b then ⊤ else ⊥ := by
  simp [bal1, balRec, boolConst]

/-- Unfolding equation for `bal1 [F] b`. -/
theorem BasisFormula.bal1_singleton {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (F : CtxFrame B V) (b : Bool) :
    bal1 T [F] b = applyStdConn T F.conn fun i =>
      if i = F.hole then (if b then ⊤ else ⊥) else bal0 T (F.args i) := by
  simp [bal1, bal0, balRec, boolConst]

/-- Unfolding equation for `bal1` on a context of length at least `2`. -/
theorem BasisFormula.bal1_cons_cons {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (F₁ F₂ : CtxFrame B V) (rest : List (CtxFrame B V))
    (b : Bool) :
    let C := F₁ :: F₂ :: rest
    let p := midSplitIdx C
    let P := C.take p
    let Q := C.drop (p + 1)
    let F := C.get ⟨p, (midSplitIdx_spec (by simp [C])).1⟩
    bal1 T C b = propMux
      (applyStdConn T F.conn fun i => if i = F.hole then bal1 T Q b else bal0 T (F.args i))
      (bal1 T P true) (bal1 T P false) := by
  simp [bal1, bal0, balRec]

/-- Unfolding equation for `bal0 (.app c args)`. -/
theorem BasisFormula.bal0_app {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (c : B.Conn) (args : Fin (B.arity c) → BasisFormula B V) :
    let φ : BasisFormula B V := .app c args
    let sp := heavySplit φ.size φ
    bal0 T φ = match sp.2 with
      | .atom v => .atom v
      | .app cu argsu =>
        propMux (applyStdConn T cu fun i => bal0 T (argsu i))
          (bal1 T sp.1 true) (bal1 T sp.1 false) := by
  simp only [bal0, bal1]
  conv_lhs => rw [balRec]
  dsimp only
  cases (heavySplit (BasisFormula.app c args).size (.app c args)).2 <;> rfl

private theorem balRec_inl_app_eq {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) {c : B.Conn} {args : Fin (B.arity c) → BasisFormula B V}
    {cu : B.Conn} {argsu : Fin (B.arity cu) → BasisFormula B V}
    (hsp : (heavySplit (BasisFormula.app c args).size (.app c args)).2 = .app cu argsu) :
    let sp := heavySplit (BasisFormula.app c args).size (.app c args)
    balRec T (.inl (.app c args)) =
      propMux (applyStdConn T cu fun i => balRec T (.inl (argsu i)))
        (balRec T (.inr (sp.1, true))) (balRec T (.inr (sp.1, false))) := by
  intro sp
  conv_lhs => rw [balRec]
  dsimp only [sp]
  rw [hsp]

private theorem eval_balRec_app {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (σ : V → Bool) {c : B.Conn}
    {args : Fin (B.arity c) → BasisFormula B V}
    {cu : B.Conn} {argsu : Fin (B.arity cu) → BasisFormula B V}
    (hsp : (heavySplit (BasisFormula.app c args).size (.app c args)).2 = .app cu argsu)
    (ihArgs : ∀ i, (balRec T (.inl (argsu i))).eval σ = (argsu i).eval σ)
    (ihT : (balRec T
        (.inr ((heavySplit (BasisFormula.app c args).size (.app c args)).1, true))).eval σ =
        evalCtx σ (heavySplit (BasisFormula.app c args).size (.app c args)).1 true)
    (ihF : (balRec T
        (.inr ((heavySplit (BasisFormula.app c args).size (.app c args)).1, false))).eval σ =
        evalCtx σ (heavySplit (BasisFormula.app c args).size (.app c args)).1 false) :
    (balRec T (.inl (.app c args))).eval σ = (BasisFormula.app c args).eval σ := by
  set φ : BasisFormula B V := .app c args
  set sp := heavySplit φ.size φ
  rw [balRec_inl_app_eq T hsp]
  simp only [eval_propMux, eval_applyStdConn]
  dsimp only [φ, sp] at hsp ihT ihF ⊢
  rw [ihT, ihF]
  have hplug := plugCtx_heavySplit φ.size φ
  dsimp only [φ] at hplug hsp ⊢
  conv_rhs => rw [← hplug, eval_plugCtx, hsp, BasisFormula.eval_app]
  have hval : (B.evalConn cu fun i => (balRec T (.inl (argsu i))).eval σ) =
      B.evalConn cu fun i => (argsu i).eval σ := by
    congr 1
    funext i
    exact ihArgs i
  rw [hval]
  cases B.evalConn cu fun i => (argsu i).eval σ <;> rfl

private theorem eval_balRec_cons_cons {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (σ : V → Bool) (F₁ F₂ : CtxFrame B V)
    (rest : List (CtxFrame B V)) (b : Bool)
    (ihQ : (balRec T
        (.inr ((F₁ :: F₂ :: rest).drop (midSplitIdx (F₁ :: F₂ :: rest) + 1), b))).eval σ =
        evalCtx σ ((F₁ :: F₂ :: rest).drop (midSplitIdx (F₁ :: F₂ :: rest) + 1)) b)
    (ihArgs : ∀ i, i ≠ ((F₁ :: F₂ :: rest).get
          ⟨midSplitIdx (F₁ :: F₂ :: rest), (midSplitIdx_spec (by simp)).1⟩).hole →
        (balRec T (.inl (((F₁ :: F₂ :: rest).get
          ⟨midSplitIdx (F₁ :: F₂ :: rest), (midSplitIdx_spec (by simp)).1⟩).args i))).eval σ =
          (((F₁ :: F₂ :: rest).get
            ⟨midSplitIdx (F₁ :: F₂ :: rest), (midSplitIdx_spec (by simp)).1⟩).args i).eval σ)
    (ihPT : (balRec T
        (.inr ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest)), true))).eval σ =
        evalCtx σ ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest))) true)
    (ihPF : (balRec T (.inr ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest)), false))).eval
        σ = evalCtx σ ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest))) false) :
    (balRec T (.inr (F₁ :: F₂ :: rest, b))).eval σ = evalCtx σ (F₁ :: F₂ :: rest) b := by
  set C := F₁ :: F₂ :: rest
  set p := midSplitIdx C
  set P := C.take p
  set Q := C.drop (p + 1)
  set F := C.get ⟨p, (midSplitIdx_spec (by simp [C])).1⟩
  conv_lhs => rw [balRec]
  simp only [eval_propMux, eval_applyStdConn]
  dsimp only [C, p, P, Q, F] at ihQ ihArgs ihPT ihPF ⊢
  rw [ihPT, ihPF]
  have hC_split : C = P ++ F :: Q := by
    have hlt : p < C.length := (midSplitIdx_spec (C := C) (by simp [C])).1
    have h1 : C.take p ++ C.drop p = C := List.take_append_drop p C
    have h2 : C.drop p = F :: C.drop (p + 1) := List.drop_eq_getElem_cons hlt
    exact (h2 ▸ h1).symm
  dsimp only [C, p, P, Q, F] at hC_split
  conv_rhs => rw [hC_split, evalCtx_append, evalCtx_cons]
  have harg : (B.evalConn F.conn fun i =>
      (if i = F.hole then balRec T (.inr (Q, b)) else balRec T (.inl (F.args i))).eval σ) =
      evalFrame σ F (evalCtx σ Q b) := by
    simp only [evalFrame]
    congr 1
    funext i
    split_ifs with h
    · subst h
      rw [Function.update_self]
      exact ihQ
    · rw [Function.update_of_ne h]
      exact ihArgs i h
  dsimp only [C, p, P, Q, F] at harg ⊢
  rw [harg]
  cases evalFrame σ (C.get ⟨p, (midSplitIdx_spec (by simp [C])).1⟩) (evalCtx σ Q b) <;> rfl

/-- Semantic soundness of `bal0` and `bal1` simultaneously. -/
private theorem eval_balRec {B : ConnectiveBasis} {V : Type*} (T : BasisTranslation B stdBasis)
    (σ : V → Bool) : ∀ x : BasisFormula B V ⊕ (List (CtxFrame B V) × Bool),
    match x with
    | .inl φ => (balRec T (.inl φ)).eval σ = φ.eval σ
    | .inr (C, b) => (balRec T (.inr (C, b))).eval σ = evalCtx σ C b := by
  intro x
  fun_induction balRec T x with
  | case1 v => simp [balRec]
  | case2 c args φ sp v hsp =>
    have hplug := plugCtx_heavySplit φ.size φ
    have hgt : φ.size < 2 * sp.2.size := heavySplit_size_gt (by have := φ.size_pos; omega)
    rw [hsp, BasisFormula.size_atom] at hgt
    have hsz := size_plugCtx sp.1 sp.2
    rw [hplug, hsp, BasisFormula.size_atom] at hsz
    have hnil : sp.1 = [] := List.eq_nil_of_length_eq_zero (by
      have := length_le_ctxSize sp.1
      omega)
    rw [hnil, plugCtx_nil, hsp] at hplug
    exact absurd hplug (by simp [φ])
  | case3 c args _ _ cu argsu hsp _ ihArgs ihT ihF =>
    exact eval_balRec_app T σ hsp ihArgs ihT ihF
  | case4 b => simp [balRec, eval_boolConst]
  | case5 F b ih =>
    change (balRec T (.inr ([F], b))).eval σ = evalCtx σ [F] b
    conv_lhs => rw [balRec]
    simp only [eval_applyStdConn, evalCtx_cons, evalCtx_nil, evalFrame]
    congr 1
    funext i
    split_ifs with h
    · subst h
      simp [eval_boolConst]
    · simp [h, show (balRec T (.inl (F.args i))).eval σ = (F.args i).eval σ from ih i h]
  | case6 F₁ F₂ rest b _ _ _ _ _ _ _ ihQ ihArgs ihPT ihPF =>
    exact eval_balRec_cons_cons T σ F₁ F₂ rest b ihQ ihArgs ihPT ihPF

/-- `bal0` preserves Boolean semantics. -/
theorem BasisFormula.eval_bal0 {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (σ : V → Bool) (φ : BasisFormula B V) :
    (bal0 T φ).eval σ = φ.eval σ :=
  eval_balRec T σ (.inl φ)

/-- `bal1` preserves Boolean semantics. -/
theorem BasisFormula.eval_bal1 {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (σ : V → Bool) (C : List (CtxFrame B V)) (b : Bool) :
    (bal1 T C b).eval σ = evalCtx σ C b :=
  eval_balRec T σ (.inr (C, b))

/-- Helper: halving shrinks `Nat.clog 2` by at least `1`. -/
private theorem clog_le_pred_of_two_mul_le {m n : ℕ} (hn : 2 ≤ n) (h : 2 * m ≤ n) :
    Nat.clog 2 m + 1 ≤ Nat.clog 2 n := by
  have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
  by_cases hm : m ≤ 1
  · have hm0 : Nat.clog 2 m = 0 := by
      cases m with
      | zero => simp
      | succ m' =>
        have : m' = 0 := by omega
        subst this
        simp
    omega
  · have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
    have h2m : 2 * m ≤ 2 * 2 ^ (Nat.clog 2 n - 1) := by
      have heq : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      omega
    have hm_le : m ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
    have hclog : Nat.clog 2 m ≤ Nat.clog 2 n - 1 :=
      (Nat.clog_le_iff_le_pow (by omega)).2 hm_le
    omega

private theorem propDepth_balRec_app_small {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) {c : B.Conn}
    {args : Fin (B.arity c) → BasisFormula B V}
    {cu : B.Conn} {argsu : Fin (B.arity cu) → BasisFormula B V}
    (hsp : (heavySplit (BasisFormula.app c args).size (.app c args)).2 = .app cu argsu)
    (hφ1 : (BasisFormula.app c args).size ≤ 1) :
    let K := stdTrMaxDepth T + 5
    propDepth (balRec T (.inl (.app c args))) ≤
      3 * K * Nat.clog 2 (BasisFormula.app c args).size + K := by
  intro K
  set φ : BasisFormula B V := .app c args
  set sp := heavySplit φ.size φ
  rw [balRec_inl_app_eq T hsp]
  have hplug := plugCtx_heavySplit φ.size φ
  have hsz := size_plugCtx sp.1 sp.2
  rw [hplug] at hsz
  have hsp2 : 1 ≤ sp.2.size := sp.2.size_pos
  have hC0 : ctxSize sp.1 = 0 := by omega
  have harg_empty : ∀ i : Fin (B.arity cu), False := fun i => by
    have hlt := BasisFormula.size_arg_lt cu argsu i
    have hpos := (argsu i).size_pos
    rw [← hsp] at hlt
    omega
  have hvalU : propDepth (applyStdConn T cu fun i => balRec T (.inl (argsu i))) ≤
      stdTrMaxDepth T + 0 :=
    propDepth_applyStdConn_le T cu _ fun i => (harg_empty i).elim
  have hnil : sp.1 = [] := List.eq_nil_of_length_eq_zero (by
    have := length_le_ctxSize sp.1
    omega)
  have hTd : propDepth (balRec T (.inr (sp.1, true))) ≤ 1 := by
    rw [hnil, balRec]
    exact propDepth_boolConst_le true
  have hFd : propDepth (balRec T (.inr (sp.1, false))) ≤ 1 := by
    rw [hnil, balRec]
    exact propDepth_boolConst_le false
  have hmux := propDepth_propMux_le (applyStdConn T cu fun i => balRec T (.inl (argsu i)))
    (balRec T (.inr (sp.1, true))) (balRec T (.inr (sp.1, false)))
  dsimp only [K, φ, sp] at hvalU hTd hFd hmux ⊢
  omega

private theorem propDepth_balRec_app_ge_two {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) {c : B.Conn}
    {args : Fin (B.arity c) → BasisFormula B V}
    {cu : B.Conn} {argsu : Fin (B.arity cu) → BasisFormula B V}
    (hsp : (heavySplit (BasisFormula.app c args).size (.app c args)).2 = .app cu argsu)
    (hφ2 : 2 ≤ (BasisFormula.app c args).size)
    (ihArgs : ∀ i, propDepth (balRec T (.inl (argsu i))) ≤
      3 * (stdTrMaxDepth T + 5) * Nat.clog 2 (argsu i).size + (stdTrMaxDepth T + 5))
    (ihT : propDepth
        (balRec T (.inr ((heavySplit (BasisFormula.app c args).size (.app c args)).1, true))) ≤
      3 * (stdTrMaxDepth T + 5) *
          Nat.clog 2 (ctxSize (heavySplit (BasisFormula.app c args).size (.app c args)).1) +
        2 * (stdTrMaxDepth T + 5))
    (ihF : propDepth
        (balRec T (.inr ((heavySplit (BasisFormula.app c args).size (.app c args)).1, false))) ≤
      3 * (stdTrMaxDepth T + 5) *
          Nat.clog 2 (ctxSize (heavySplit (BasisFormula.app c args).size (.app c args)).1) +
        2 * (stdTrMaxDepth T + 5)) :
    let K := stdTrMaxDepth T + 5
    propDepth (balRec T (.inl (.app c args))) ≤
      3 * K * Nat.clog 2 (BasisFormula.app c args).size + K := by
  intro K
  set φ : BasisFormula B V := .app c args
  set sp := heavySplit φ.size φ
  rw [balRec_inl_app_eq T hsp]
  have hplug := plugCtx_heavySplit φ.size φ
  have hsz := size_plugCtx sp.1 sp.2
  rw [hplug] at hsz
  have hgt : φ.size < 2 * sp.2.size := heavySplit_size_gt (by omega)
  have hC_clog : Nat.clog 2 (ctxSize sp.1) + 1 ≤ Nat.clog 2 φ.size :=
    clog_le_pred_of_two_mul_le hφ2 (by omega)
  have hch := heavySplit_children_le φ.size φ
  rw [hsp] at hch
  have hArgs_d : ∀ i, propDepth (balRec T (.inl (argsu i))) ≤
      3 * K * (Nat.clog 2 φ.size - 1) + K := fun i => by
    have hclog := clog_le_pred_of_two_mul_le hφ2 (hch i)
    have h1 := ihArgs i
    have h3 : 3 * K * Nat.clog 2 (argsu i).size ≤ 3 * K * (Nat.clog 2 φ.size - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [K] at h3 ⊢
    omega
  have hvalU := propDepth_applyStdConn_le T cu _ hArgs_d
  have hC_mul : 3 * K * Nat.clog 2 (ctxSize sp.1) ≤ 3 * K * (Nat.clog 2 φ.size - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hmux := propDepth_propMux_le (applyStdConn T cu fun i => balRec T (.inl (argsu i)))
    (balRec T (.inr (sp.1, true))) (balRec T (.inr (sp.1, false)))
  have hc1 : 1 ≤ Nat.clog 2 φ.size := by omega
  have hmul_sub : 3 * K * (Nat.clog 2 φ.size - 1) + 3 * K = 3 * K * Nat.clog 2 φ.size := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hc1]
  dsimp only [K, φ, sp] at hmul_sub ihT ihF hvalU hmux hC_mul ⊢
  omega

private theorem propDepth_balRec_singleton {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (F : CtxFrame B V) (b : Bool)
    (ih : ∀ i, i ≠ F.hole → propDepth (balRec T (.inl (F.args i))) ≤
      3 * (stdTrMaxDepth T + 5) * Nat.clog 2 (F.args i).size + (stdTrMaxDepth T + 5)) :
    let K := stdTrMaxDepth T + 5
    propDepth (balRec T (.inr ([F], b))) ≤ 3 * K * Nat.clog 2 (ctxSize [F]) + 2 * K := by
  intro K
  conv_lhs => rw [balRec]
  have hD : ∀ i : Fin (B.arity F.conn),
      propDepth (if i = F.hole then boolConst b else balRec T (.inl (F.args i))) ≤
        3 * K * Nat.clog 2 (ctxSize [F]) + K := fun i => by
    split_ifs with h
    · have := propDepth_boolConst_le (V := V) b
      dsimp only [K]
      omega
    · have hlt := size_sibling_lt_frameSize F h
      have hclog : Nat.clog 2 (F.args i).size ≤ Nat.clog 2 (ctxSize [F]) :=
        Nat.clog_mono_right 2 (by simp [ctxSize]; omega)
      have h1 := ih i h
      have h2 : 3 * K * Nat.clog 2 (F.args i).size ≤ 3 * K * Nat.clog 2 (ctxSize [F]) :=
        Nat.mul_le_mul_left _ hclog
      dsimp only [K] at h2 ⊢
      omega
  have hres := propDepth_applyStdConn_le T F.conn _ hD
  dsimp only [K] at hres ⊢
  omega

private theorem propDepth_balRec_cons_cons {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (F₁ F₂ : CtxFrame B V) (rest : List (CtxFrame B V))
    (b : Bool)
    (ihQ : propDepth
        (balRec T (.inr ((F₁ :: F₂ :: rest).drop (midSplitIdx (F₁ :: F₂ :: rest) + 1), b))) ≤
      3 * (stdTrMaxDepth T + 5) *
          Nat.clog 2 (ctxSize ((F₁ :: F₂ :: rest).drop (midSplitIdx (F₁ :: F₂ :: rest) + 1))) +
        2 * (stdTrMaxDepth T + 5))
    (ihArgs : ∀ i, i ≠ ((F₁ :: F₂ :: rest).get
          ⟨midSplitIdx (F₁ :: F₂ :: rest), (midSplitIdx_spec (by simp)).1⟩).hole →
      propDepth (balRec T (.inl (((F₁ :: F₂ :: rest).get
          ⟨midSplitIdx (F₁ :: F₂ :: rest), (midSplitIdx_spec (by simp)).1⟩).args i))) ≤
        3 * (stdTrMaxDepth T + 5) * Nat.clog 2 ((((F₁ :: F₂ :: rest).get
          ⟨midSplitIdx (F₁ :: F₂ :: rest), (midSplitIdx_spec (by simp)).1⟩).args i).size) +
          (stdTrMaxDepth T + 5))
    (ihPT : propDepth
        (balRec T (.inr ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest)), true))) ≤
      3 * (stdTrMaxDepth T + 5) *
          Nat.clog 2 (ctxSize ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest)))) +
        2 * (stdTrMaxDepth T + 5))
    (ihPF : propDepth
        (balRec T (.inr ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest)), false))) ≤
      3 * (stdTrMaxDepth T + 5) *
          Nat.clog 2 (ctxSize ((F₁ :: F₂ :: rest).take (midSplitIdx (F₁ :: F₂ :: rest)))) +
        2 * (stdTrMaxDepth T + 5)) :
    let K := stdTrMaxDepth T + 5
    propDepth (balRec T (.inr (F₁ :: F₂ :: rest, b))) ≤
      3 * K * Nat.clog 2 (ctxSize (F₁ :: F₂ :: rest)) + 2 * K := by
  intro K
  set C := F₁ :: F₂ :: rest
  set p := midSplitIdx C
  set P := C.take p
  set Q := C.drop (p + 1)
  set F := C.get ⟨p, (midSplitIdx_spec (by simp [C])).1⟩
  conv_lhs => rw [balRec]
  have hC2 : 2 ≤ ctxSize C := by
    have := length_le_ctxSize C
    simp only [C, List.length_cons] at this
    dsimp only [C]
    omega
  have hP_clog : Nat.clog 2 (ctxSize P) + 1 ≤ Nat.clog 2 (ctxSize C) :=
    clog_le_pred_of_two_mul_le hC2 (midSplitIdx_spec (C := C) (by simp [C])).2.1
  have hQ_clog : Nat.clog 2 (ctxSize Q) + 1 ≤ Nat.clog 2 (ctxSize C) :=
    clog_le_pred_of_two_mul_le hC2
      (Nat.le_of_lt (ctxSize_drop_midSplitIdx_lt (C := C) (by simp [C])))
  have hc1 : 1 ≤ Nat.clog 2 (ctxSize C) := by omega
  have hmul_sub : 3 * K * (Nat.clog 2 (ctxSize C) - 1) + 3 * K =
      3 * K * Nat.clog 2 (ctxSize C) := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hc1]
  have hP_mul : 3 * K * Nat.clog 2 (ctxSize P) ≤ 3 * K * (Nat.clog 2 (ctxSize C) - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hQ_mul : 3 * K * Nat.clog 2 (ctxSize Q) ≤ 3 * K * (Nat.clog 2 (ctxSize C) - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hD : ∀ i : Fin (B.arity F.conn),
      propDepth (if i = F.hole then balRec T (.inr (Q, b)) else balRec T (.inl (F.args i))) ≤
        3 * K * Nat.clog 2 (ctxSize C) + K := fun i => by
    split_ifs with h
    · dsimp only [K, C, p, P, Q, F] at hmul_sub hQ_mul ihQ ⊢
      omega
    · have hlt := size_sibling_lt_frameSize F h
      have hF_le : frameSize F ≤ ctxSize C :=
        List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem C _))
      have hclog : Nat.clog 2 (F.args i).size ≤ Nat.clog 2 (ctxSize C) :=
        Nat.clog_mono_right 2 (by omega)
      have h1 := ihArgs i h
      have h2 : 3 * K * Nat.clog 2 (F.args i).size ≤ 3 * K * Nat.clog 2 (ctxSize C) :=
        Nat.mul_le_mul_left _ hclog
      dsimp only [K, C, p, P, Q, F] at h1 h2 ⊢
      omega
  have hfVal := propDepth_applyStdConn_le T F.conn _ hD
  refine (propDepth_propMux_le _ _ _).trans ?_
  dsimp only [K, C, p, P, Q, F] at hmul_sub ihPT ihPF hfVal hP_mul ⊢
  omega

/-- Simultaneous logarithmic depth bound for `bal0` and `bal1`. -/
private theorem propDepth_balRec_le {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) :
    let K := stdTrMaxDepth T + 5
    ∀ x : BasisFormula B V ⊕ (List (CtxFrame B V) × Bool),
    match x with
    | .inl φ => propDepth (balRec T (.inl φ)) ≤ 3 * K * Nat.clog 2 φ.size + K
    | .inr (C, b) =>
        propDepth (balRec T (.inr (C, b))) ≤ 3 * K * Nat.clog 2 (ctxSize C) + 2 * K := by
  intro K x
  fun_induction balRec T x with
  | case1 v =>
    change propDepth (balRec T (.inl (.atom v))) ≤ _
    simp [balRec, propDepth]
  | case2 c args φ sp v hsp =>
    change propDepth (balRec T (.inl φ)) ≤ _
    rw [show balRec T (.inl φ) = .atom v by
      conv_lhs => rw [balRec]
      dsimp only [φ, sp] at hsp ⊢
      rw [hsp]]
    simp [propDepth]
  | case3 c args φ _ cu argsu hsp _ ihArgs ihT ihF =>
    by_cases hφ1 : (BasisFormula.app c args).size ≤ 1
    · exact propDepth_balRec_app_small T hsp hφ1
    · exact propDepth_balRec_app_ge_two T hsp (by omega) ihArgs ihT ihF
  | case4 b =>
    change propDepth (balRec T (.inr ([], b))) ≤ _
    rw [balRec]
    have := propDepth_boolConst_le (V := V) b
    dsimp only [K]
    omega
  | case5 F b ih =>
    exact propDepth_balRec_singleton T F b ih
  | case6 F₁ F₂ rest b _ _ _ _ _ _ _ ihQ ihArgs ihPT ihPF =>
    exact propDepth_balRec_cons_cons T F₁ F₂ rest b ihQ ihArgs ihPT ihPF

/-- Logarithmic depth bound for `bal0`:
`propDepth (bal0 T φ) ≤ 3 * (stdTrMaxDepth T + 5) * Nat.clog 2 φ.size + (stdTrMaxDepth T + 5)`. -/
theorem BasisFormula.depth_bal0_le {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (φ : BasisFormula B V) :
    propDepth (bal0 T φ) ≤
      3 * (stdTrMaxDepth T + 5) * Nat.clog 2 φ.size + (stdTrMaxDepth T + 5) := by
  simpa [bal0] using propDepth_balRec_le T (.inl φ)

/-- Logarithmic depth bound for `bal1`:
`propDepth (bal1 T C b) ≤ 3 * (stdTrMaxDepth T + 5) * Nat.clog 2 (ctxSize C) +`
`2 * (stdTrMaxDepth T + 5)`. -/
theorem BasisFormula.depth_bal1_le {B : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B stdBasis) (C : List (CtxFrame B V)) (b : Bool) :
    propDepth (bal1 T C b) ≤
      3 * (stdTrMaxDepth T + 5) * Nat.clog 2 (ctxSize C) + 2 * (stdTrMaxDepth T + 5) := by
  simpa [bal1] using propDepth_balRec_le T (.inr (C, b))

/-! ### 7. Cross-basis balanced translation (polynomial size and logarithmic depth) -/

/-- Semantics-preserving, logarithmic-depth, polynomial-size translation from `BasisFormula B₁ V`
to `BasisFormula B₂ V` via `T₁ : B₁ → stdBasis` and `T₂ : stdBasis → B₂`. -/
@[expose] def BasisFormula.balancedTranslate {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T₁ : BasisTranslation B₁ stdBasis) (T₂ : BasisTranslation stdBasis B₂)
    (φ : BasisFormula B₁ V) : BasisFormula B₂ V :=
  translateProp T₂ (bal0 T₁ φ)

/-- `balancedTranslate` preserves Boolean semantics. -/
theorem BasisFormula.eval_balancedTranslate {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T₁ : BasisTranslation B₁ stdBasis) (T₂ : BasisTranslation stdBasis B₂)
    (σ : V → Bool) (φ : BasisFormula B₁ V) :
    (balancedTranslate T₁ T₂ φ).eval σ = φ.eval σ := by
  rw [balancedTranslate, eval_translateProp, eval_bal0]

/-- Logarithmic depth bound for `balancedTranslate`. -/
theorem BasisFormula.depth_balancedTranslate_le {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T₁ : BasisTranslation B₁ stdBasis) (T₂ : BasisTranslation stdBasis B₂)
    (φ : BasisFormula B₁ V) :
    (balancedTranslate T₁ T₂ φ).depth ≤
      T₂.maxDepth * (3 * (stdTrMaxDepth T₁ + 5) * Nat.clog 2 φ.size + (stdTrMaxDepth T₁ + 6)) := by
  have h1 := depth_translateProp_le T₂ (bal0 T₁ φ)
  have h2 := depth_bal0_le T₁ φ
  exact h1.trans (Nat.mul_le_mul_left _ (by omega))

/-- Explicit polynomial bound for powers with affine `Nat.clog 2` exponents:
`c ^ (a * Nat.clog 2 n + b) ≤ c ^ b * (2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c)`. -/
theorem pow_linear_clog_le_poly {c a b n : ℕ} :
    c ^ (a * Nat.clog 2 n + b) ≤ c ^ b * (2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c) := by
  have hc2 : c ≤ 2 ^ Nat.clog 2 c := Nat.le_pow_clog (by omega) c
  have h1 : c ^ (a * Nat.clog 2 n) ≤ ((2 ^ Nat.clog 2 c) ^ Nat.clog 2 n) ^ a := by
    rw [mul_comm a, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hc2 _) a
  have h2 : (2 ^ Nat.clog 2 c) ^ Nat.clog 2 n = (2 ^ Nat.clog 2 n) ^ Nat.clog 2 c := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h3 : (2 ^ Nat.clog 2 n) ^ Nat.clog 2 c ≤ (2 * (n + 1)) ^ Nat.clog 2 c :=
    Nat.pow_le_pow_left (Nat.two_pow_clog_two_le n) _
  have h4 : (2 * (n + 1)) ^ Nat.clog 2 c ≤ (2 * (c + 1)) * (n + 1) ^ Nat.clog 2 c := by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.two_pow_clog_two_le c)
  have h5 : c ^ (a * Nat.clog 2 n) ≤ (2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c) := by
    calc c ^ (a * Nat.clog 2 n)
        ≤ ((2 ^ Nat.clog 2 n) ^ Nat.clog 2 c) ^ a := by rwa [← h2]
      _ ≤ ((2 * (c + 1)) * (n + 1) ^ Nat.clog 2 c) ^ a := Nat.pow_le_pow_left (h3.trans h4) a
      _ = (2 * (c + 1)) ^ a * ((n + 1) ^ Nat.clog 2 c) ^ a := Nat.mul_pow _ _ a
      _ = (2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c) := by
          rw [← pow_mul, mul_comm (Nat.clog 2 c) a]
  calc c ^ (a * Nat.clog 2 n + b)
      = c ^ b * c ^ (a * Nat.clog 2 n) := by rw [pow_add, mul_comm]
    _ ≤ c ^ b * ((2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c)) := Nat.mul_le_mul_left _ h5
    _ = c ^ b * (2 * (c + 1)) ^ a * (n + 1) ^ (a * Nat.clog 2 c) := (mul_assoc _ _ _).symm

/-- Polynomial size bound for `balancedTranslate`: `(balancedTranslate T₁ T₂ φ).size` is bounded by
an explicit polynomial `C * (φ.size + 1) ^ e` whose constants depend only on `T₁` and `T₂`. -/
theorem BasisFormula.size_balancedTranslate_le {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T₁ : BasisTranslation B₁ stdBasis) (T₂ : BasisTranslation stdBasis B₂)
    (φ : BasisFormula B₁ V) :
    let K := stdTrMaxDepth T₁ + 5
    let S := T₂.maxSize
    (balancedTranslate T₁ T₂ φ).size ≤
      S ^ (K + 2) * (2 * (S + 1)) ^ (3 * K) * (φ.size + 1) ^ (3 * K * Nat.clog 2 S) := by
  intro K S
  have h1S : 1 ≤ S := le_trans (by decide) (le_max_left 2 _)
  have h1 : (balancedTranslate T₁ T₂ φ).size ≤ S ^ (propDepth (bal0 T₁ φ) + 2) :=
    size_translateProp_le T₂ (bal0 T₁ φ)
  have h2 : propDepth (bal0 T₁ φ) + 2 ≤ 3 * K * Nat.clog 2 φ.size + (K + 2) := by
    have := depth_bal0_le T₁ φ
    dsimp only [K]
    omega
  exact (h1.trans (Nat.pow_le_pow_right h1S h2)).trans pow_linear_clog_le_poly

end Cslib.Logic.PL.Frege
