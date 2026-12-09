/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.LineProof
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.List.Perm.Basic

/-!
# Parameterized unbounded-fan-in sequent calculus (`LK` / `PK_d`) and Tait equivalence

This module defines a single canonical parameterized unbounded-fan-in propositional sequent
calculus supporting bounded-depth `AC⁰`, `AC⁰[p]`, `TC⁰`, and `PTK` proof systems
([Krajíček][Krajicek1995]; [Maciel and Pitassi][MacielPitassi1998];
[Bonet, Pitassi, and Raz][BonetPitassiRaz2000]):

* **Extended unbounded-fan-in formulas (`Cslib.Logic.PL.Frege.ExtFormula`):** propositional
  formulas over an arbitrary extra connective family `Op` and variable type `V`, with `const`,
  `var`, `neg`, unbounded-fan-in `disj`/`conj`, and `ext op fs`. Evaluation (`ExtFormula.eval`),
  syntax-tree size (`ExtFormula.size`), and gate depth (`ExtFormula.depth`, where constants and
  variables have depth `0`, `neg` preserves depth, and `disj`/`conj`/`ext` add `1`, matching the
  standard bounded-depth `PK_d` / `AC⁰[p]` / `TC⁰` convention) are defined uniformly in `Op`.
* **Canonical instantiations:**
  - `AC0Formula V := ExtFormula PEmpty V` with `ac0Interp` (`AC⁰`-Frege / `PK_d`).
  - `AC0PFormula p V := ExtFormula (Finset (ZMod p)) V` with `ac0pInterp` (`MOD_p^R` gates for
    `AC⁰[p]`-Frege / `LK(p)`).
  - `TC0Formula V := ExtFormula ℕ V` with `tc0Interp` (exact threshold gates `Th_k` for
    `TC⁰`-Frege / `LK_d(TH)`).
* **Two-sided Gentzen `LK` and one-sided Tait calculi (`Sequent`, `LK`, `Tait`):**
  - `Sequent Op V` stores `ant` and `suc` (`Sequent.tait Δ := ⟨[], Δ⟩`, `Sequent.empty := ⟨[], []⟩`,
    `Sequent.toTait S := .tait (S.ant.map .neg ++ S.suc)`).
  - `LK.IsProof extRules Γ L` and `Tait.IsProof extRules Γ L` are direct `Cslib.Logic.PL.LineProof`
    derivations over `LK.coreRules Op V ∪ extRules` and `Tait.coreRules Op V ∪ extRules`, with
    bounded-depth predicates (`LK.IsDepthBoundedProof`, `Tait.IsDepthBoundedProof`) and
    refutation predicates (`LK.IsRefutation`, `Tait.IsRefutation`).
  - Pluggable sound extension rule sets for `AC⁰[p]` (`AC0P.modRules`, `AC0P.modRules_sound`) and
    `TC⁰` (`TC0.thRules`, `TC0.thRules_sound`).
* **Soundness and exact depth-preserving Gentzen ↔ Tait simulation:**
  - `LK.coreRules_sound`, `LK.IsProof.holds`, `LK.IsRefutation.not_satisfiable`, and their `Tait`
    counterparts.
  - `LK.exists_tait_of_gentzen`: translates every depth-`≤ d` Gentzen derivation `L` into a
    depth-`≤ d` one-sided Tait derivation `L'` via `Sequent.toTait` with at most `4 * L.length`
    lines (exact depth preservation and linear line overhead).
  - `LK.exists_gentzen_of_tait`: translates every depth-`≤ d` one-sided Tait derivation `L` into a
    depth-`≤ d` Gentzen derivation `L'` containing every line of `L` with at most
    `5 * (Sequent.proofSymbolSize L + L.length)` lines (exact depth preservation).

## Main definitions

* `Cslib.Logic.PL.Frege.ExtFormula`, `ExtFormula.eval`, `ExtFormula.size`, `ExtFormula.depth`.
* `Cslib.Logic.PL.Frege.AC0Formula`, `ac0Interp`, `AC0PFormula`, `ac0pInterp`, `TC0Formula`,
  `tc0Interp`.
* `Cslib.Logic.PL.Frege.Sequent`, `Sequent.tait`, `Sequent.toTait`, `Sequent.empty`,
  `Sequent.Holds`, `Sequent.symbolSize`, `Sequent.maxDepth`, `Sequent.proofSymbolSize`.
* `Cslib.Logic.PL.Frege.LK.IsCoreRule`, `LK.coreRules`, `LK.IsProof`, `LK.IsDepthBoundedProof`,
  `LK.IsRefutation`.
* `Cslib.Logic.PL.Frege.Tait.IsCoreRule`, `Tait.coreRules`, `Tait.IsProof`,
  `Tait.IsDepthBoundedProof`, `Tait.IsRefutation`.
* `Cslib.Logic.PL.Frege.AC0P.modRules`, `Cslib.Logic.PL.Frege.TC0.thRules`.

## Main results

* `Cslib.Logic.PL.Frege.LK.coreRules_sound`, `LK.IsProof.holds`, `LK.IsRefutation.not_satisfiable`.
* `Cslib.Logic.PL.Frege.Tait.coreRules_sound`, `Tait.IsProof.holds`,
  `Tait.IsRefutation.not_satisfiable`.
* `Cslib.Logic.PL.Frege.LK.exists_tait_of_gentzen`,
  `Cslib.Logic.PL.Frege.LK.exists_gentzen_of_tait`: exact depth-preserving two-way simulation
  between two-sided Gentzen `LK` and one-sided Tait derivations.
* `Cslib.Logic.PL.Frege.AC0P.modRules_sound`, `Cslib.Logic.PL.Frege.TC0.thRules_sound`.

## References

* [J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*,
  Section 4.3][Krajicek1995]
* [A. Maciel, T. Pitassi, *Towards lower bounds for bounded-depth Frege proofs with modular
  connectives*][MacielPitassi1998]
* [M. L. Bonet, T. Pitassi, R. Raz, *On interpolation and automatization for Frege systems*,
  §2][BonetPitassiRaz2000]
-/

public section

namespace Cslib.Logic.PL.Frege

open Cslib.Logic.PL

universe u v

/-! ### 1. Extended unbounded-fan-in formulas (`ExtFormula`) -/

/-- Unbounded-fan-in propositional formulas extended by an arbitrary extra connective family `Op`
(`PEmpty` for `AC⁰`/`PK_d`, `Finset (ZMod p)` for `AC⁰[p]`/`LK(p)`, `ℕ` for `TC⁰`/`LK_d(TH)`). -/
inductive ExtFormula (Op : Type u) (V : Type v) : Type (max u v) where
  /-- Boolean constant `⊥` (`false`) or `⊤` (`true`). -/
  | const (b : Bool) : ExtFormula Op V
  /-- Propositional variable. -/
  | var (v : V) : ExtFormula Op V
  /-- Negation `¬φ`. -/
  | neg (φ : ExtFormula Op V) : ExtFormula Op V
  /-- Unbounded-fan-in disjunction `⋁ fs`. -/
  | disj (fs : List (ExtFormula Op V)) : ExtFormula Op V
  /-- Unbounded-fan-in conjunction `⋀ fs`. -/
  | conj (fs : List (ExtFormula Op V)) : ExtFormula Op V
  /-- Extended unbounded-fan-in connective `op(fs)`. -/
  | ext (op : Op) (fs : List (ExtFormula Op V)) : ExtFormula Op V

namespace ExtFormula

variable {Op : Type u} {V : Type v}

mutual
  /-- Boolean evaluation of an `ExtFormula` given an interpretation `I` for `Op` and a truth
  assignment `σ : V → Bool`. -/
  @[expose] def eval (I : Op → List Bool → Bool) (σ : V → Bool) : ExtFormula Op V → Bool
    | .const b => b
    | .var v => σ v
    | .neg φ => !(eval I σ φ)
    | .disj fs => (evalList I σ fs).any id
    | .conj fs => (evalList I σ fs).all id
    | .ext op fs => I op (evalList I σ fs)

  /-- Elementwise evaluation on a list of `ExtFormula`s. -/
  @[expose] def evalList (I : Op → List Bool → Bool) (σ : V → Bool) :
      List (ExtFormula Op V) → List Bool
    | [] => []
    | f :: fs => eval I σ f :: evalList I σ fs
end

theorem evalList_eq_map (I : Op → List Bool → Bool) (σ : V → Bool)
    (fs : List (ExtFormula Op V)) : evalList I σ fs = fs.map (eval I σ) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [evalList, List.map_cons, ih]

@[simp] theorem eval_const (I : Op → List Bool → Bool) (σ : V → Bool) (b : Bool) :
    (const b : ExtFormula Op V).eval I σ = b := rfl

@[simp] theorem eval_var (I : Op → List Bool → Bool) (σ : V → Bool) (v : V) :
    (var v : ExtFormula Op V).eval I σ = σ v := rfl

@[simp] theorem eval_neg (I : Op → List Bool → Bool) (σ : V → Bool) (φ : ExtFormula Op V) :
    (neg φ).eval I σ = !(φ.eval I σ) := rfl

@[simp] theorem eval_disj (I : Op → List Bool → Bool) (σ : V → Bool)
    (fs : List (ExtFormula Op V)) :
    (disj fs).eval I σ = fs.any (eval I σ) := by
  change (evalList I σ fs).any id = fs.any (eval I σ)
  rw [evalList_eq_map, List.any_map]
  rfl

@[simp] theorem eval_conj (I : Op → List Bool → Bool) (σ : V → Bool)
    (fs : List (ExtFormula Op V)) :
    (conj fs).eval I σ = fs.all (eval I σ) := by
  change (evalList I σ fs).all id = fs.all (eval I σ)
  rw [evalList_eq_map, List.all_map]
  rfl

@[simp] theorem eval_ext (I : Op → List Bool → Bool) (σ : V → Bool) (op : Op)
    (fs : List (ExtFormula Op V)) :
    (ext op fs).eval I σ = I op (fs.map (eval I σ)) := by
  change I op (evalList I σ fs) = I op (fs.map (eval I σ))
  rw [evalList_eq_map]

theorem eval_disj_eq_true (I : Op → List Bool → Bool) (σ : V → Bool)
    (fs : List (ExtFormula Op V)) :
    (disj fs).eval I σ = true ↔ ∃ φ ∈ fs, φ.eval I σ = true := by
  rw [eval_disj, List.any_eq_true]

theorem eval_conj_eq_true (I : Op → List Bool → Bool) (σ : V → Bool)
    (fs : List (ExtFormula Op V)) :
    (conj fs).eval I σ = true ↔ ∀ φ ∈ fs, φ.eval I σ = true := by
  rw [eval_conj, List.all_eq_true]

mutual
  /-- Syntax-tree size (node count) of an `ExtFormula`. -/
  @[expose] def size : ExtFormula Op V → ℕ
    | .const _ => 1
    | .var _ => 1
    | .neg φ => 1 + size φ
    | .disj fs => 1 + sizeList fs
    | .conj fs => 1 + sizeList fs
    | .ext _ fs => 1 + sizeList fs

  /-- Sum of syntax-tree sizes across a list of `ExtFormula`s. -/
  @[expose] def sizeList : List (ExtFormula Op V) → ℕ
    | [] => 0
    | f :: fs => size f + sizeList fs
end

theorem sizeList_eq_sum (fs : List (ExtFormula Op V)) : sizeList fs = (fs.map size).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [sizeList, List.map_cons, List.sum_cons, ih]

@[simp] theorem size_const (b : Bool) : (const b : ExtFormula Op V).size = 1 := rfl
@[simp] theorem size_var (v : V) : (var v : ExtFormula Op V).size = 1 := rfl
@[simp] theorem size_neg (φ : ExtFormula Op V) : (neg φ).size = 1 + φ.size := rfl

theorem size_disj (fs : List (ExtFormula Op V)) : (disj fs).size = 1 + (fs.map size).sum :=
  congrArg (1 + ·) (sizeList_eq_sum fs)

theorem size_conj (fs : List (ExtFormula Op V)) : (conj fs).size = 1 + (fs.map size).sum :=
  congrArg (1 + ·) (sizeList_eq_sum fs)

theorem size_ext (op : Op) (fs : List (ExtFormula Op V)) :
    (ext op fs).size = 1 + (fs.map size).sum :=
  congrArg (1 + ·) (sizeList_eq_sum fs)

theorem size_pos (φ : ExtFormula Op V) : 1 ≤ φ.size := by
  cases φ <;> simp [size]

theorem length_le_sizeList (fs : List (ExtFormula Op V)) : fs.length ≤ sizeList fs := by
  induction fs with
  | nil => exact le_rfl
  | cons f fs ih =>
    have hf := f.size_pos
    simp only [List.length_cons, sizeList]; omega

mutual
  /-- Gate depth of an `ExtFormula`: constants and variables have depth `0`, negation preserves
  depth (the standard bounded-depth `PK_d` / `AC⁰[p]` / `TC⁰` convention, under which Gentzen
  and Tait sequents have identical depth), and each `disj`/`conj`/`ext` gate adds `1`. -/
  @[expose] def depth : ExtFormula Op V → ℕ
    | .const _ => 0
    | .var _ => 0
    | .neg φ => depth φ
    | .disj fs => listDepth fs + 1
    | .conj fs => listDepth fs + 1
    | .ext _ fs => listDepth fs + 1

  /-- Maximum gate depth of a list of `ExtFormula`s. -/
  @[expose] def listDepth : List (ExtFormula Op V) → ℕ
    | [] => 0
    | f :: fs => max (depth f) (listDepth fs)
end

@[simp] theorem depth_const (b : Bool) : (const b : ExtFormula Op V).depth = 0 := rfl
@[simp] theorem depth_var (v : V) : (var v : ExtFormula Op V).depth = 0 := rfl
@[simp] theorem depth_neg (φ : ExtFormula Op V) : (neg φ).depth = φ.depth := rfl
@[simp] theorem depth_disj (fs : List (ExtFormula Op V)) : (disj fs).depth = listDepth fs + 1 := rfl
@[simp] theorem depth_conj (fs : List (ExtFormula Op V)) : (conj fs).depth = listDepth fs + 1 := rfl
@[simp] theorem depth_ext (op : Op) (fs : List (ExtFormula Op V)) :
    (ext op fs).depth = listDepth fs + 1 := rfl

@[simp] theorem listDepth_nil : listDepth ([] : List (ExtFormula Op V)) = 0 := rfl
@[simp] theorem listDepth_cons (f : ExtFormula Op V) (fs : List (ExtFormula Op V)) :
    listDepth (f :: fs) = max f.depth (listDepth fs) := rfl

@[simp] theorem listDepth_append (fs gs : List (ExtFormula Op V)) :
    listDepth (fs ++ gs) = max (listDepth fs) (listDepth gs) := by
  induction fs with
  | nil => simp
  | cons f fs ih => simp only [List.cons_append, listDepth_cons, ih, max_assoc]

@[simp] theorem listDepth_map_neg (fs : List (ExtFormula Op V)) :
    listDepth (fs.map .neg) = listDepth fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [List.map_cons, listDepth_cons, depth_neg, ih]

theorem listDepth_le_iff {fs : List (ExtFormula Op V)} {d : ℕ} :
    listDepth fs ≤ d ↔ ∀ φ ∈ fs, φ.depth ≤ d := by
  induction fs with
  | nil => simp
  | cons f fs ih => simp [ih]

theorem depth_le_listDepth {φ : ExtFormula Op V} {fs : List (ExtFormula Op V)} (h : φ ∈ fs) :
    φ.depth ≤ listDepth fs :=
  listDepth_le_iff.1 le_rfl φ h

theorem listDepth_perm {fs gs : List (ExtFormula Op V)} (h : fs.Perm gs) :
    listDepth fs = listDepth gs :=
  le_antisymm (listDepth_le_iff.2 fun _ hφ => depth_le_listDepth (h.subset hφ))
    (listDepth_le_iff.2 fun _ hφ => depth_le_listDepth (h.symm.subset hφ))

end ExtFormula

/-! ### 2. Canonical formula instantiations (`AC⁰`, `AC⁰[p]`, `TC⁰`) -/

/-- Unbounded-fan-in `AC⁰` formulas (no extra connectives). -/
abbrev AC0Formula (V : Type v) := ExtFormula PEmpty V

/-- Interpretation of the empty connective family for `AC0Formula`. -/
@[expose] def ac0Interp : PEmpty → List Bool → Bool := PEmpty.elim

/-- Unbounded-fan-in `AC⁰[p]` formulas with arbitrary residue-set `MOD_p^R` gates
(`R : Finset (ZMod p)`). -/
abbrev AC0PFormula (p : ℕ) (V : Type v) := ExtFormula (Finset (ZMod p)) V

/-- Boolean semantics of `MOD_p^R`: true iff the number of `true` inputs modulo `p` lies in `R`. -/
@[expose] def ac0pInterp (p : ℕ) (R : Finset (ZMod p)) (bs : List Bool) : Bool :=
  decide ((bs.count true : ZMod p) ∈ R)

/-- Unbounded-fan-in `TC⁰` formulas with exact counting threshold gates `Th_k` (`k : ℕ`). -/
abbrev TC0Formula (V : Type v) := ExtFormula ℕ V

/-- Boolean semantics of `Th_k`: true iff at least `k` inputs evaluate to `true`. -/
@[expose] def tc0Interp (k : ℕ) (bs : List Bool) : Bool :=
  decide (k ≤ bs.count true)

/-! ### 3. Two-sided Gentzen sequents and one-sided Tait cedents (`Sequent`) -/

/-- A two-sided Gentzen sequent `ant ⊢ suc` over `ExtFormula Op V`, semantically denoting
`(⋀ ant) → (⋁ suc)`. A one-sided Tait cedent `⊢ Δ` is `Sequent.tait Δ := ⟨[], Δ⟩`. -/
@[ext]
structure Sequent (Op : Type u) (V : Type v) where
  /-- Antecedent (left-hand) formulas. -/
  ant : List (ExtFormula Op V)
  /-- Succedent (right-hand) formulas. -/
  suc : List (ExtFormula Op V)

namespace Sequent

variable {Op : Type u} {V : Type v}

/-- One-sided Tait sequent `⊢ Δ`. -/
abbrev tait (Δ : List (ExtFormula Op V)) : Sequent Op V := ⟨[], Δ⟩

/-- The empty sequent `⊢` (contradiction). -/
abbrev empty : Sequent Op V := ⟨[], []⟩

/-- Translation of a two-sided sequent `Γ ⊢ Δ` into the one-sided Tait sequent `⊢ ¬Γ, Δ`. -/
@[expose] def toTait (S : Sequent Op V) : Sequent Op V :=
  tait (S.ant.map .neg ++ S.suc)

/-- Semantic truth of a sequent `S` under interpretation `I` and truth assignment `σ`:
if every antecedent formula evaluates to `true`, then some succedent formula evaluates to `true`.
-/
@[expose] def Holds (I : Op → List Bool → Bool) (σ : V → Bool) (S : Sequent Op V) : Prop :=
  (∀ φ ∈ S.ant, φ.eval I σ = true) → ∃ ψ ∈ S.suc, ψ.eval I σ = true

/-- Total symbol size of a sequent (sum of formula sizes across antecedent and succedent). -/
@[expose] def symbolSize (S : Sequent Op V) : ℕ :=
  (S.ant.map ExtFormula.size).sum + (S.suc.map ExtFormula.size).sum

/-- Maximum gate depth of any formula appearing in `S`. -/
@[expose] def maxDepth (S : Sequent Op V) : ℕ :=
  max (ExtFormula.listDepth S.ant) (ExtFormula.listDepth S.suc)

/-- Total symbol size of a sequent derivation. -/
@[expose] def proofSymbolSize (L : List (Sequent Op V)) : ℕ :=
  (L.map symbolSize).sum

@[simp] theorem toTait_mk (Γ Δ : List (ExtFormula Op V)) :
    (⟨Γ, Δ⟩ : Sequent Op V).toTait = tait (Γ.map .neg ++ Δ) := rfl

theorem holds_empty (I : Op → List Bool → Bool) (σ : V → Bool) :
    ¬ (empty : Sequent Op V).Holds I σ := by
  intro h
  obtain ⟨_, hmem, _⟩ := h (by simp)
  exact List.not_mem_nil hmem

@[simp] theorem holds_tait (I : Op → List Bool → Bool) (σ : V → Bool)
    (Δ : List (ExtFormula Op V)) :
    (tait Δ).Holds I σ ↔ ∃ ψ ∈ Δ, ψ.eval I σ = true := by
  simp [Holds]

theorem holds_toTait_iff (I : Op → List Bool → Bool) (σ : V → Bool) (S : Sequent Op V) :
    S.toTait.Holds I σ ↔ S.Holds I σ := by
  rw [toTait, holds_tait]
  constructor
  · rintro ⟨χ, hχ, htrue⟩ hant
    rcases List.mem_append.1 hχ with hneg | hsuc
    · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hneg
      have h1 := hant φ hφ
      simp [h1] at htrue
    · exact ⟨χ, hsuc, htrue⟩
  · intro hS
    by_cases hant : ∀ φ ∈ S.ant, φ.eval I σ = true
    · obtain ⟨ψ, hψ, htrue⟩ := hS hant
      exact ⟨ψ, List.mem_append_right _ hψ, htrue⟩
    · push Not at hant
      obtain ⟨φ, hφ, hfalse⟩ := hant
      refine ⟨.neg φ, List.mem_append_left _ (List.mem_map_of_mem hφ), ?_⟩
      cases hval : φ.eval I σ
      · simp [hval]
      · exact absurd hval hfalse

@[simp] theorem maxDepth_tait (Δ : List (ExtFormula Op V)) :
    (tait Δ).maxDepth = ExtFormula.listDepth Δ := by
  simp [maxDepth]

@[simp] theorem maxDepth_toTait (S : Sequent Op V) : S.toTait.maxDepth = S.maxDepth := by
  simp [toTait, maxDepth]

@[simp] theorem proofSymbolSize_nil : proofSymbolSize ([] : List (Sequent Op V)) = 0 := rfl

@[simp] theorem proofSymbolSize_cons (S : Sequent Op V) (L : List (Sequent Op V)) :
    proofSymbolSize (S :: L) = S.symbolSize + proofSymbolSize L := rfl

/-- Map a sequent `LineRule` along a sequent translation `f`. -/
@[expose] def mapRule (f : Sequent Op V → Sequent Op V) (r : LineRule (Sequent Op V)) :
    LineRule (Sequent Op V) :=
  ⟨r.premises.map f, f r.concl⟩

end Sequent

/-! ### 4. Two-sided Gentzen sequent calculus (`LK`) -/

namespace LK

variable {Op : Type u} {V : Type v}

/-- Core inference rules of two-sided unbounded-fan-in Gentzen `LK` (`PK`): identity, Boolean
constants, structural weakening/contraction/exchange on both sides, negation left/right,
unbounded-fan-in disjunction and conjunction left/right, and cut. -/
inductive IsCoreRule (Op : Type u) (V : Type v) : LineRule (Sequent Op V) → Prop where
  | ax (φ : ExtFormula Op V) : IsCoreRule Op V ⟨[], ⟨[φ], [φ]⟩⟩
  | constFalseL : IsCoreRule Op V ⟨[], ⟨[.const false], []⟩⟩
  | constTrueR : IsCoreRule Op V ⟨[], ⟨[], [.const true]⟩⟩
  | weakL (Γ Δ : List (ExtFormula Op V)) (φ : ExtFormula Op V) :
      IsCoreRule Op V ⟨[⟨Γ, Δ⟩], ⟨φ :: Γ, Δ⟩⟩
  | weakR (Γ Δ : List (ExtFormula Op V)) (φ : ExtFormula Op V) :
      IsCoreRule Op V ⟨[⟨Γ, Δ⟩], ⟨Γ, φ :: Δ⟩⟩
  | contractL (Γ Δ : List (ExtFormula Op V)) (φ : ExtFormula Op V) :
      IsCoreRule Op V ⟨[⟨φ :: φ :: Γ, Δ⟩], ⟨φ :: Γ, Δ⟩⟩
  | contractR (Γ Δ : List (ExtFormula Op V)) (φ : ExtFormula Op V) :
      IsCoreRule Op V ⟨[⟨Γ, φ :: φ :: Δ⟩], ⟨Γ, φ :: Δ⟩⟩
  | exchangeL {Γ Γ' : List (ExtFormula Op V)} (h : Γ.Perm Γ') (Δ : List (ExtFormula Op V)) :
      IsCoreRule Op V ⟨[⟨Γ, Δ⟩], ⟨Γ', Δ⟩⟩
  | exchangeR (Γ : List (ExtFormula Op V)) {Δ Δ' : List (ExtFormula Op V)} (h : Δ.Perm Δ') :
      IsCoreRule Op V ⟨[⟨Γ, Δ⟩], ⟨Γ, Δ'⟩⟩
  | negL (Γ Δ : List (ExtFormula Op V)) (φ : ExtFormula Op V) :
      IsCoreRule Op V ⟨[⟨Γ, φ :: Δ⟩], ⟨.neg φ :: Γ, Δ⟩⟩
  | negR (Γ Δ : List (ExtFormula Op V)) (φ : ExtFormula Op V) :
      IsCoreRule Op V ⟨[⟨φ :: Γ, Δ⟩], ⟨Γ, .neg φ :: Δ⟩⟩
  | disjL (fs Γ Δ : List (ExtFormula Op V)) :
      IsCoreRule Op V ⟨fs.map fun φ => ⟨φ :: Γ, Δ⟩, ⟨.disj fs :: Γ, Δ⟩⟩
  | disjR {fs : List (ExtFormula Op V)} {φ : ExtFormula Op V} (hφ : φ ∈ fs)
      (Γ Δ : List (ExtFormula Op V)) :
      IsCoreRule Op V ⟨[⟨Γ, φ :: Δ⟩], ⟨Γ, .disj fs :: Δ⟩⟩
  | conjL {fs : List (ExtFormula Op V)} {φ : ExtFormula Op V} (hφ : φ ∈ fs)
      (Γ Δ : List (ExtFormula Op V)) :
      IsCoreRule Op V ⟨[⟨φ :: Γ, Δ⟩], ⟨.conj fs :: Γ, Δ⟩⟩
  | conjR (fs Γ Δ₁ Δ₂ : List (ExtFormula Op V)) :
      IsCoreRule Op V ⟨fs.map fun φ => ⟨Γ, Δ₁ ++ φ :: Δ₂⟩, ⟨Γ, Δ₁ ++ .conj fs :: Δ₂⟩⟩
  | cut (Γ₁ Γ₂ Δ₁ Δ₂ : List (ExtFormula Op V)) (φ : ExtFormula Op V) :
      IsCoreRule Op V ⟨[⟨Γ₁, φ :: Δ₁⟩, ⟨φ :: Γ₂, Δ₂⟩], ⟨Γ₁ ++ Γ₂, Δ₁ ++ Δ₂⟩⟩

/-- The set of core `LK` rules over `ExtFormula Op V`. -/
@[expose] def coreRules (Op : Type u) (V : Type v) : Set (LineRule (Sequent Op V)) :=
  {r | IsCoreRule Op V r}

/-- A DAG derivation in `LK` augmented with extension rules `extRules`. -/
@[expose] def IsProof (extRules : Set (LineRule (Sequent Op V)))
    (Γ : Set (Sequent Op V)) (L : List (Sequent Op V)) : Prop :=
  LineProof (coreRules Op V ∪ extRules) Γ L

/-- A depth-`≤ d` derivation in `LK` (`PK_d`) augmented with `extRules`. -/
@[expose] def IsDepthBoundedProof (extRules : Set (LineRule (Sequent Op V))) (d : ℕ)
    (Γ : Set (Sequent Op V)) (L : List (Sequent Op V)) : Prop :=
  IsProof extRules Γ L ∧ ∀ S ∈ L, S.maxDepth ≤ d

/-- A refutation in `LK` derives the empty sequent `⊢`. -/
@[expose] def IsRefutation (extRules : Set (LineRule (Sequent Op V)))
    (Γ : Set (Sequent Op V)) (L : List (Sequent Op V)) : Prop :=
  IsProof extRules Γ L ∧ Sequent.empty ∈ L

private theorem holds_of_conjR {I : Op → List Bool → Bool} {σ : V → Bool}
    {fs Γ Δ₁ Δ₂ : List (ExtFormula Op V)}
    (hp : ∀ S ∈ fs.map (fun φ => (⟨Γ, Δ₁ ++ φ :: Δ₂⟩ : Sequent Op V)), S.Holds I σ) :
    (⟨Γ, Δ₁ ++ .conj fs :: Δ₂⟩ : Sequent Op V).Holds I σ := by
  intro hant
  by_cases hside : ∃ ψ ∈ Δ₁ ++ Δ₂, ψ.eval I σ = true
  · obtain ⟨ψ, hψ, htrue⟩ := hside
    rcases List.mem_append.1 hψ with h1 | h2
    · exact ⟨ψ, List.mem_append_left _ h1, htrue⟩
    · exact ⟨ψ, List.mem_append_right _ (List.mem_cons_of_mem _ h2), htrue⟩
  · refine ⟨.conj fs, List.mem_append_right _ List.mem_cons_self, ?_⟩
    rw [ExtFormula.eval_conj_eq_true]
    intro φ hφ
    obtain ⟨ψ, hψ, htrue⟩ := hp ⟨Γ, Δ₁ ++ φ :: Δ₂⟩ (List.mem_map_of_mem hφ) hant
    rcases List.mem_append.1 hψ with h1 | h2
    · exact absurd ⟨ψ, List.mem_append_left _ h1, htrue⟩ hside
    · rcases List.mem_cons.1 h2 with rfl | h3
      · exact htrue
      · exact absurd ⟨ψ, List.mem_append_right _ h3, htrue⟩ hside

private theorem holds_of_negL {I : Op → List Bool → Bool} {σ : V → Bool}
    {Γ Δ : List (ExtFormula Op V)} {φ : ExtFormula Op V}
    (hp : (⟨Γ, φ :: Δ⟩ : Sequent Op V).Holds I σ) :
    (⟨.neg φ :: Γ, Δ⟩ : Sequent Op V).Holds I σ := by
  intro hant
  have hneg : (!φ.eval I σ) = true := hant (.neg φ) List.mem_cons_self
  obtain ⟨ψ, hψ, htrue⟩ := hp fun χ hχ => hant χ (List.mem_cons_of_mem _ hχ)
  rcases List.mem_cons.1 hψ with rfl | hψ'
  · simp [htrue] at hneg
  · exact ⟨ψ, hψ', htrue⟩

private theorem holds_of_negR {I : Op → List Bool → Bool} {σ : V → Bool}
    {Γ Δ : List (ExtFormula Op V)} {φ : ExtFormula Op V}
    (hp : (⟨φ :: Γ, Δ⟩ : Sequent Op V).Holds I σ) :
    (⟨Γ, .neg φ :: Δ⟩ : Sequent Op V).Holds I σ := by
  intro hant
  by_cases hφ : φ.eval I σ = true
  · obtain ⟨ψ, hψ, htrue⟩ := hp fun χ hχ =>
      (List.mem_cons.1 hχ).elim (fun h => h ▸ hφ) (hant χ)
    exact ⟨ψ, List.mem_cons_of_mem _ hψ, htrue⟩
  · refine ⟨.neg φ, List.mem_cons_self, ?_⟩
    cases hval : φ.eval I σ
    · simp [hval]
    · exact absurd hval hφ

private theorem holds_of_cut {I : Op → List Bool → Bool} {σ : V → Bool}
    {Γ₁ Γ₂ Δ₁ Δ₂ : List (ExtFormula Op V)} {φ : ExtFormula Op V}
    (hp1 : (⟨Γ₁, φ :: Δ₁⟩ : Sequent Op V).Holds I σ)
    (hp2 : (⟨φ :: Γ₂, Δ₂⟩ : Sequent Op V).Holds I σ) :
    (⟨Γ₁ ++ Γ₂, Δ₁ ++ Δ₂⟩ : Sequent Op V).Holds I σ := by
  intro hant
  have h1 : ∀ χ ∈ Γ₁, χ.eval I σ = true := fun χ hχ => hant χ (List.mem_append_left _ hχ)
  have h2 : ∀ χ ∈ Γ₂, χ.eval I σ = true := fun χ hχ => hant χ (List.mem_append_right _ hχ)
  obtain ⟨ψ, hψ, htrue⟩ := hp1 h1
  rcases List.mem_cons.1 hψ with hEq | hψ'
  · subst hEq
    obtain ⟨χ, hχ, hχt⟩ := hp2 fun ξ hξ =>
      (List.mem_cons.1 hξ).elim (fun h => h ▸ htrue) (h2 ξ)
    exact ⟨χ, List.mem_append_right _ hχ, hχt⟩
  · exact ⟨ψ, List.mem_append_left _ hψ', htrue⟩

/-- Every core rule of two-sided Gentzen `LK` is semantically sound for every interpretation `I`
and truth assignment `σ`. -/
theorem coreRules_sound (I : Op → List Bool → Bool) (σ : V → Bool)
    {r : LineRule (Sequent Op V)} (hr : r ∈ coreRules Op V)
    (hp : ∀ p ∈ r.premises, p.Holds I σ) : r.concl.Holds I σ := by
  cases hr with
  | ax φ => intro hant; exact ⟨φ, List.mem_cons_self, hant φ List.mem_cons_self⟩
  | constFalseL => intro hant; exact absurd (hant _ List.mem_cons_self) (by simp)
  | constTrueR => intro _; exact ⟨.const true, List.mem_cons_self, rfl⟩
  | weakL Γ Δ φ =>
    intro hant
    exact hp ⟨Γ, Δ⟩ List.mem_cons_self fun ψ hψ => hant ψ (List.mem_cons_of_mem _ hψ)
  | weakR Γ Δ φ =>
    intro hant
    obtain ⟨ψ, hψ, htrue⟩ := hp ⟨Γ, Δ⟩ List.mem_cons_self hant
    exact ⟨ψ, List.mem_cons_of_mem _ hψ, htrue⟩
  | contractL Γ Δ φ =>
    intro hant
    exact hp ⟨φ :: φ :: Γ, Δ⟩ List.mem_cons_self fun ψ hψ =>
      (List.mem_cons.1 hψ).elim (fun h => h ▸ hant φ List.mem_cons_self) (hant ψ)
  | contractR Γ Δ φ =>
    intro hant
    obtain ⟨ψ, hψ, htrue⟩ := hp ⟨Γ, φ :: φ :: Δ⟩ List.mem_cons_self hant
    exact (List.mem_cons.1 hψ).elim (fun h => ⟨ψ, h ▸ List.mem_cons_self, htrue⟩)
      (fun h' => ⟨ψ, h', htrue⟩)
  | @exchangeL Γ Γ' hperm Δ =>
    intro hant
    exact hp ⟨Γ, Δ⟩ List.mem_cons_self fun ψ hψ => hant ψ (hperm.subset hψ)
  | @exchangeR Γ Δ Δ' hperm =>
    intro hant
    obtain ⟨ψ, hψ, htrue⟩ := hp ⟨Γ, Δ⟩ List.mem_cons_self hant
    exact ⟨ψ, hperm.subset hψ, htrue⟩
  | negL Γ Δ φ => exact holds_of_negL (hp ⟨Γ, φ :: Δ⟩ List.mem_cons_self)
  | negR Γ Δ φ => exact holds_of_negR (hp ⟨φ :: Γ, Δ⟩ List.mem_cons_self)
  | disjL fs Γ Δ =>
    intro hant
    obtain ⟨φ, hφ, hφt⟩ := (ExtFormula.eval_disj_eq_true I σ fs).1 (hant _ List.mem_cons_self)
    exact hp ⟨φ :: Γ, Δ⟩ (List.mem_map_of_mem hφ) fun χ hχ =>
      (List.mem_cons.1 hχ).elim (fun h => h ▸ hφt) (fun h => hant χ (List.mem_cons_of_mem _ h))
  | @disjR fs φ hφ Γ Δ =>
    intro hant
    obtain ⟨ψ, hψ, htrue⟩ := hp ⟨Γ, φ :: Δ⟩ List.mem_cons_self hant
    exact (List.mem_cons.1 hψ).elim
      (fun h => ⟨.disj fs, List.mem_cons_self,
        (ExtFormula.eval_disj_eq_true I σ fs).2 ⟨φ, hφ, h ▸ htrue⟩⟩)
      (fun h' => ⟨ψ, List.mem_cons_of_mem _ h', htrue⟩)
  | @conjL fs φ hφ Γ Δ =>
    intro hant
    have hconj := (ExtFormula.eval_conj_eq_true I σ fs).1 (hant (.conj fs) List.mem_cons_self)
    exact hp ⟨φ :: Γ, Δ⟩ List.mem_cons_self fun χ hχ =>
      (List.mem_cons.1 hχ).elim (fun h => h ▸ hconj φ hφ)
        (fun h => hant χ (List.mem_cons_of_mem _ h))
  | conjR fs Γ Δ₁ Δ₂ => exact holds_of_conjR hp
  | cut Γ₁ Γ₂ Δ₁ Δ₂ φ =>
    exact holds_of_cut (hp ⟨Γ₁, φ :: Δ₁⟩ List.mem_cons_self)
      (hp ⟨φ :: Γ₂, Δ₂⟩ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- **Soundness of `LK` derivations** with any sound extension rule set `extRules`. -/
theorem IsProof.holds {I : Op → List Bool → Bool} {σ : V → Bool}
    {extRules : Set (LineRule (Sequent Op V))} {Γ : Set (Sequent Op V)} {L : List (Sequent Op V)}
    (hL : IsProof extRules Γ L)
    (hext : ∀ r ∈ extRules, (∀ p ∈ r.premises, p.Holds I σ) → r.concl.Holds I σ)
    (hΓ : ∀ S ∈ Γ, S.Holds I σ) : ∀ S ∈ L, S.Holds I σ :=
  LineProof.holds hL hΓ fun _ hr => hr.elim (coreRules_sound I σ) (hext _)

/-- **Refutation soundness of `LK`**: if `extRules` is sound under `I`, no truth assignment can
satisfy every hypothesis sequent in a refutable set `Γ`. -/
theorem IsRefutation.not_satisfiable {I : Op → List Bool → Bool}
    {extRules : Set (LineRule (Sequent Op V))} {Γ : Set (Sequent Op V)} {L : List (Sequent Op V)}
    (href : IsRefutation extRules Γ L)
    (hext : ∀ σ : V → Bool, ∀ r ∈ extRules, (∀ p ∈ r.premises, p.Holds I σ) → r.concl.Holds I σ) :
    ¬ ∃ σ : V → Bool, ∀ S ∈ Γ, S.Holds I σ := by
  rintro ⟨σ, hσ⟩
  exact Sequent.holds_empty I σ (href.1.holds (hext σ) hσ _ href.2)

end LK

/-! ### 5. One-sided Tait sequent calculus (`Tait`) -/

namespace Tait

variable {Op : Type u} {V : Type v}

/-- Core inference rules of the one-sided unbounded-fan-in Tait calculus over `Sequent.tait Δ`. -/
inductive IsCoreRule (Op : Type u) (V : Type v) : LineRule (Sequent Op V) → Prop where
  | ax (φ : ExtFormula Op V) : IsCoreRule Op V ⟨[], .tait [φ, .neg φ]⟩
  | constTrue : IsCoreRule Op V ⟨[], .tait [.const true]⟩
  | constFalse : IsCoreRule Op V ⟨[], .tait [.neg (.const false)]⟩
  | weak (Δ : List (ExtFormula Op V)) (φ : ExtFormula Op V) :
      IsCoreRule Op V ⟨[.tait Δ], .tait (φ :: Δ)⟩
  | contract (Δ : List (ExtFormula Op V)) (φ : ExtFormula Op V) :
      IsCoreRule Op V ⟨[.tait (φ :: φ :: Δ)], .tait (φ :: Δ)⟩
  | exchange {Δ Δ' : List (ExtFormula Op V)} (h : Δ.Perm Δ') :
      IsCoreRule Op V ⟨[.tait Δ], .tait Δ'⟩
  | disj {fs : List (ExtFormula Op V)} {φ : ExtFormula Op V} (hφ : φ ∈ fs)
      (Δ : List (ExtFormula Op V)) :
      IsCoreRule Op V ⟨[.tait (φ :: Δ)], .tait (.disj fs :: Δ)⟩
  | negDisj (fs Δ₁ Δ₂ : List (ExtFormula Op V)) :
      IsCoreRule Op V ⟨fs.map fun φ => .tait (Δ₁ ++ .neg φ :: Δ₂),
        .tait (Δ₁ ++ .neg (.disj fs) :: Δ₂)⟩
  | conj (fs Δ₁ Δ₂ : List (ExtFormula Op V)) :
      IsCoreRule Op V ⟨fs.map fun φ => .tait (Δ₁ ++ φ :: Δ₂),
        .tait (Δ₁ ++ .conj fs :: Δ₂)⟩
  | negConj {fs : List (ExtFormula Op V)} {φ : ExtFormula Op V} (hφ : φ ∈ fs)
      (Δ : List (ExtFormula Op V)) :
      IsCoreRule Op V ⟨[.tait (.neg φ :: Δ)], .tait (.neg (.conj fs) :: Δ)⟩
  | cut (Δ₁ Δ₂ : List (ExtFormula Op V)) (φ : ExtFormula Op V) :
      IsCoreRule Op V ⟨[.tait (φ :: Δ₁), .tait (.neg φ :: Δ₂)], .tait (Δ₁ ++ Δ₂)⟩

/-- The set of core one-sided Tait rules over `Sequent Op V`. -/
@[expose] def coreRules (Op : Type u) (V : Type v) : Set (LineRule (Sequent Op V)) :=
  {r | IsCoreRule Op V r}

/-- A DAG derivation in the one-sided Tait calculus augmented with `extRules`. -/
@[expose] def IsProof (extRules : Set (LineRule (Sequent Op V)))
    (Γ : Set (Sequent Op V)) (L : List (Sequent Op V)) : Prop :=
  LineProof (coreRules Op V ∪ extRules) Γ L

/-- A depth-`≤ d` one-sided Tait derivation augmented with `extRules`. -/
@[expose] def IsDepthBoundedProof (extRules : Set (LineRule (Sequent Op V))) (d : ℕ)
    (Γ : Set (Sequent Op V)) (L : List (Sequent Op V)) : Prop :=
  IsProof extRules Γ L ∧ ∀ S ∈ L, S.maxDepth ≤ d

/-- A refutation in the one-sided Tait calculus derives `Sequent.empty`. -/
@[expose] def IsRefutation (extRules : Set (LineRule (Sequent Op V)))
    (Γ : Set (Sequent Op V)) (L : List (Sequent Op V)) : Prop :=
  IsProof extRules Γ L ∧ Sequent.empty ∈ L

private theorem holds_of_negDisj {I : Op → List Bool → Bool} {σ : V → Bool}
    {fs Δ₁ Δ₂ : List (ExtFormula Op V)}
    (hp : ∀ S ∈ fs.map (fun φ => Sequent.tait (Δ₁ ++ .neg φ :: Δ₂)), S.Holds I σ) :
    (Sequent.tait (Δ₁ ++ .neg (.disj fs) :: Δ₂)).Holds I σ := by
  rw [Sequent.holds_tait]
  by_cases hside : ∃ ψ ∈ Δ₁ ++ Δ₂, ψ.eval I σ = true
  · obtain ⟨ψ, hψ, htrue⟩ := hside
    rcases List.mem_append.1 hψ with h1 | h2
    · exact ⟨ψ, List.mem_append_left _ h1, htrue⟩
    · exact ⟨ψ, List.mem_append_right _ (List.mem_cons_of_mem _ h2), htrue⟩
  · refine ⟨.neg (.disj fs), List.mem_append_right _ List.mem_cons_self, ?_⟩
    simp only [ExtFormula.eval_neg, Bool.not_eq_true']
    by_contra hne
    have hdisj : (ExtFormula.disj fs).eval I σ = true := by
      cases hval : (ExtFormula.disj fs).eval I σ <;> simp_all
    obtain ⟨φ, hφ, hφt⟩ := (ExtFormula.eval_disj_eq_true I σ fs).1 hdisj
    obtain ⟨ψ, hψ, htrue⟩ := (Sequent.holds_tait I σ _).1 (hp _ (List.mem_map_of_mem hφ))
    rcases List.mem_append.1 hψ with h1 | h2
    · exact hside ⟨ψ, List.mem_append_left _ h1, htrue⟩
    · rcases List.mem_cons.1 h2 with rfl | h3
      · simp [hφt] at htrue
      · exact hside ⟨ψ, List.mem_append_right _ h3, htrue⟩

/-- Every core Tait rule is semantically sound for every interpretation `I` and assignment `σ`. -/
theorem coreRules_sound (I : Op → List Bool → Bool) (σ : V → Bool)
    {r : LineRule (Sequent Op V)} (hr : r ∈ coreRules Op V)
    (hp : ∀ p ∈ r.premises, p.Holds I σ) : r.concl.Holds I σ := by
  cases hr with
  | ax φ =>
    rw [Sequent.holds_tait]
    cases hval : φ.eval I σ
    · exact ⟨.neg φ, List.mem_cons_of_mem _ List.mem_cons_self, by simp [hval]⟩
    · exact ⟨φ, List.mem_cons_self, hval⟩
  | constTrue => exact (Sequent.holds_tait I σ _).2 ⟨.const true, List.mem_cons_self, rfl⟩
  | constFalse => exact (Sequent.holds_tait I σ _).2 ⟨.neg (.const false), List.mem_cons_self, rfl⟩
  | weak Δ φ =>
    rw [Sequent.holds_tait]
    obtain ⟨ψ, hψ, htrue⟩ := (Sequent.holds_tait I σ Δ).1 (hp _ List.mem_cons_self)
    exact ⟨ψ, List.mem_cons_of_mem _ hψ, htrue⟩
  | contract Δ φ =>
    rw [Sequent.holds_tait]
    obtain ⟨ψ, hψ, htrue⟩ := (Sequent.holds_tait I σ _).1 (hp _ List.mem_cons_self)
    exact (List.mem_cons.1 hψ).elim (fun h => ⟨ψ, h ▸ List.mem_cons_self, htrue⟩)
      (fun h' => ⟨ψ, h', htrue⟩)
  | exchange hperm =>
    rw [Sequent.holds_tait]
    obtain ⟨ψ, hψ, htrue⟩ := (Sequent.holds_tait I σ _).1 (hp _ List.mem_cons_self)
    exact ⟨ψ, hperm.subset hψ, htrue⟩
  | @disj fs φ hφ Δ =>
    rw [Sequent.holds_tait]
    obtain ⟨ψ, hψ, htrue⟩ := (Sequent.holds_tait I σ _).1 (hp _ List.mem_cons_self)
    exact (List.mem_cons.1 hψ).elim
      (fun h => ⟨.disj fs, List.mem_cons_self,
        (ExtFormula.eval_disj_eq_true I σ fs).2 ⟨φ, hφ, h ▸ htrue⟩⟩)
      (fun h' => ⟨ψ, List.mem_cons_of_mem _ h', htrue⟩)
  | negDisj fs Δ₁ Δ₂ => exact holds_of_negDisj hp
  | conj fs Δ₁ Δ₂ => exact LK.coreRules_sound I σ (.conjR fs [] Δ₁ Δ₂) hp
  | @negConj fs φ hφ Δ =>
    rw [Sequent.holds_tait]
    obtain ⟨ψ, hψ, htrue⟩ := (Sequent.holds_tait I σ _).1 (hp _ List.mem_cons_self)
    rcases List.mem_cons.1 hψ with hEq | hψ'
    · subst hEq
      refine ⟨.neg (.conj fs), List.mem_cons_self, ?_⟩
      simp only [ExtFormula.eval_neg, Bool.not_eq_true'] at htrue ⊢
      by_contra hne
      have hc : (ExtFormula.conj fs).eval I σ = true := by
        cases hval : (ExtFormula.conj fs).eval I σ <;> simp_all
      have := (ExtFormula.eval_conj_eq_true I σ fs).1 hc φ hφ
      simp [htrue] at this
    · exact ⟨ψ, List.mem_cons_of_mem _ hψ', htrue⟩
  | cut Δ₁ Δ₂ φ =>
    rw [Sequent.holds_tait]
    obtain ⟨ψ₁, hψ₁, ht₁⟩ := (Sequent.holds_tait I σ _).1 (hp _ List.mem_cons_self)
    rcases List.mem_cons.1 hψ₁ with hEq₁ | hψ₁'
    · subst hEq₁
      obtain ⟨ψ₂, hψ₂, ht₂⟩ :=
        (Sequent.holds_tait I σ _).1 (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rcases List.mem_cons.1 hψ₂ with hEq₂ | hψ₂'
      · subst hEq₂; simp [ht₁] at ht₂
      · exact ⟨ψ₂, List.mem_append_right _ hψ₂', ht₂⟩
    · exact ⟨ψ₁, List.mem_append_left _ hψ₁', ht₁⟩

/-- **Soundness of one-sided Tait derivations** with any sound extension rule set `extRules`. -/
theorem IsProof.holds {I : Op → List Bool → Bool} {σ : V → Bool}
    {extRules : Set (LineRule (Sequent Op V))} {Γ : Set (Sequent Op V)} {L : List (Sequent Op V)}
    (hL : IsProof extRules Γ L)
    (hext : ∀ r ∈ extRules, (∀ p ∈ r.premises, p.Holds I σ) → r.concl.Holds I σ)
    (hΓ : ∀ S ∈ Γ, S.Holds I σ) : ∀ S ∈ L, S.Holds I σ :=
  LineProof.holds hL hΓ fun _ hr => hr.elim (coreRules_sound I σ) (hext _)

/-- **Refutation soundness of one-sided Tait derivations**. -/
theorem IsRefutation.not_satisfiable {I : Op → List Bool → Bool}
    {extRules : Set (LineRule (Sequent Op V))} {Γ : Set (Sequent Op V)} {L : List (Sequent Op V)}
    (href : IsRefutation extRules Γ L)
    (hext : ∀ σ : V → Bool, ∀ r ∈ extRules, (∀ p ∈ r.premises, p.Holds I σ) → r.concl.Holds I σ) :
    ¬ ∃ σ : V → Bool, ∀ S ∈ Γ, S.Holds I σ := by
  rintro ⟨σ, hσ⟩
  exact Sequent.holds_empty I σ (href.1.holds (hext σ) hσ _ href.2)

end Tait

/-! ### 6. Depth-preserving Gentzen ↔ Tait simulation -/

namespace LK

variable {Op : Type u} {V : Type v}

private theorem taitDepthStep {R : Set (LineRule (Sequent Op V))} {Γ : Set (Sequent Op V)}
    {d : ℕ} {M : List (Sequent Op V)} (hM : Tait.IsDepthBoundedProof R d Γ M)
    {tr : LineRule (Sequent Op V)} (htr : Tait.IsCoreRule Op V tr)
    (hp : ∀ p ∈ tr.premises, p ∈ M) (hd : tr.concl.maxDepth ≤ d) :
    Tait.IsDepthBoundedProof R d Γ (tr.concl :: M) :=
  ⟨hM.1.step (Or.inl htr) hp, fun T hT => (List.mem_cons.1 hT).elim (· ▸ hd) (hM.2 T)⟩

private theorem taitStep_negL {R : Set (LineRule (Sequent Op V))} {Γ : Set (Sequent Op V)}
    {d : ℕ} {L' : List (Sequent Op V)} (hL' : Tait.IsDepthBoundedProof R d Γ L')
    {Γ₀ Δ₀ : List (ExtFormula Op V)} {φ : ExtFormula Op V}
    (hp0 : Sequent.tait (Γ₀.map .neg ++ φ :: Δ₀) ∈ L')
    (hpd0 : (Sequent.tait (Γ₀.map .neg ++ φ :: Δ₀)).maxDepth ≤ d)
    (hc : (Sequent.tait (.neg (.neg φ) :: (Γ₀.map .neg ++ Δ₀))).maxDepth ≤ d) :
    ∃ L'', Tait.IsDepthBoundedProof R d Γ L'' ∧ (∀ S ∈ L', S ∈ L'') ∧
      Sequent.tait (.neg (.neg φ) :: (Γ₀.map .neg ++ Δ₀)) ∈ L'' ∧ L''.length ≤ L'.length + 4 := by
  have hφ : φ.depth ≤ d := by
    simp only [Sequent.maxDepth_tait, ExtFormula.listDepth_append,
      ExtFormula.listDepth_cons] at hpd0; omega
  have hd1 : (Sequent.tait (φ :: (Γ₀.map .neg ++ Δ₀))).maxDepth ≤ d := by
    rw [Sequent.maxDepth_tait, ← ExtFormula.listDepth_perm List.perm_middle]; exact hpd0
  have hd3 : (Sequent.tait ((Γ₀.map .neg ++ Δ₀) ++ [.neg (.neg φ)])).maxDepth ≤ d := by
    rw [Sequent.maxDepth_tait, ExtFormula.listDepth_perm (List.perm_append_singleton _ _)]
    exact hc
  have h1 := taitDepthStep hL' (.exchange List.perm_middle) (by simp [hp0]) hd1
  have h2 := taitDepthStep h1 (.ax (.neg φ)) (by simp) (by simp [hφ])
  have h3 := taitDepthStep h2 (.cut (Γ₀.map .neg ++ Δ₀) [.neg (.neg φ)] φ) (by simp) hd3
  have h4 := taitDepthStep h3
    (.exchange (List.perm_append_singleton (.neg (.neg φ)) (Γ₀.map .neg ++ Δ₀))) (by simp) hc
  exact ⟨_, h4, fun _ h => by simp [h], List.mem_cons_self, by simp⟩

private theorem taitStep_cut {R : Set (LineRule (Sequent Op V))} {Γ : Set (Sequent Op V)}
    {d : ℕ} {L' : List (Sequent Op V)} (hL' : Tait.IsDepthBoundedProof R d Γ L')
    {Γ₁ Γ₂ Δ₁ Δ₂ : List (ExtFormula Op V)} {φ : ExtFormula Op V}
    (hp1 : Sequent.tait (Γ₁.map .neg ++ φ :: Δ₁) ∈ L')
    (hp2 : Sequent.tait (.neg φ :: (Γ₂.map .neg ++ Δ₂)) ∈ L')
    (hpd1 : (Sequent.tait (Γ₁.map .neg ++ φ :: Δ₁)).maxDepth ≤ d)
    (hc : (Sequent.tait ((Γ₁ ++ Γ₂).map .neg ++ (Δ₁ ++ Δ₂))).maxDepth ≤ d) :
    ∃ L'', Tait.IsDepthBoundedProof R d Γ L'' ∧ (∀ S ∈ L', S ∈ L'') ∧
      Sequent.tait ((Γ₁ ++ Γ₂).map .neg ++ (Δ₁ ++ Δ₂)) ∈ L'' ∧ L''.length ≤ L'.length + 4 := by
  have hd1 : (Sequent.tait (φ :: (Γ₁.map .neg ++ Δ₁))).maxDepth ≤ d := by
    rw [Sequent.maxDepth_tait, ← ExtFormula.listDepth_perm List.perm_middle]; exact hpd1
  have hpermC : ((Γ₁.map ExtFormula.neg ++ Δ₁) ++ (Γ₂.map ExtFormula.neg ++ Δ₂)).Perm
      ((Γ₁ ++ Γ₂).map ExtFormula.neg ++ (Δ₁ ++ Δ₂)) := by
    rw [List.map_append, List.append_assoc, List.append_assoc]
    refine List.Perm.append_left (Γ₁.map ExtFormula.neg) ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right Δ₂
  have hd2 : (Sequent.tait ((Γ₁.map .neg ++ Δ₁) ++ (Γ₂.map .neg ++ Δ₂))).maxDepth ≤ d := by
    rw [Sequent.maxDepth_tait, ExtFormula.listDepth_perm hpermC]; exact hc
  have h1 := taitDepthStep hL' (.exchange List.perm_middle) (by simp [hp1]) hd1
  have h2 := taitDepthStep h1 (.cut (Γ₁.map .neg ++ Δ₁) (Γ₂.map .neg ++ Δ₂) φ)
    (by simp [hp2]) hd2
  have h3 := taitDepthStep h2 (.exchange hpermC) (by simp) hc
  exact ⟨_, h3, fun _ h => by simp [h], List.mem_cons_self, by simp⟩

private theorem taitStep_contractR {R : Set (LineRule (Sequent Op V))} {Γ : Set (Sequent Op V)}
    {d : ℕ} {L' : List (Sequent Op V)} (hL' : Tait.IsDepthBoundedProof R d Γ L')
    {Γ₀ Δ₀ : List (ExtFormula Op V)} {φ : ExtFormula Op V}
    (hp0 : Sequent.tait (Γ₀.map .neg ++ φ :: φ :: Δ₀) ∈ L')
    (hpd0 : (Sequent.tait (Γ₀.map .neg ++ φ :: φ :: Δ₀)).maxDepth ≤ d)
    (hc : (Sequent.tait (Γ₀.map .neg ++ φ :: Δ₀)).maxDepth ≤ d) :
    ∃ L'', Tait.IsDepthBoundedProof R d Γ L'' ∧ (∀ S ∈ L', S ∈ L'') ∧
      Sequent.tait (Γ₀.map .neg ++ φ :: Δ₀) ∈ L'' ∧ L''.length ≤ L'.length + 4 := by
  have hperm1 : (Γ₀.map ExtFormula.neg ++ φ :: φ :: Δ₀).Perm
      (φ :: φ :: (Γ₀.map ExtFormula.neg ++ Δ₀)) :=
    List.perm_middle.trans (List.Perm.cons φ List.perm_middle)
  have hd1 : (Sequent.tait (φ :: φ :: (Γ₀.map .neg ++ Δ₀))).maxDepth ≤ d := by
    rw [Sequent.maxDepth_tait, ← ExtFormula.listDepth_perm hperm1]; exact hpd0
  have hd2 : (Sequent.tait (φ :: (Γ₀.map .neg ++ Δ₀))).maxDepth ≤ d := by
    rw [Sequent.maxDepth_tait, ← ExtFormula.listDepth_perm List.perm_middle]; exact hc
  have h1 := taitDepthStep hL' (.exchange hperm1) (by simpa using hp0) hd1
  have h2 := taitDepthStep h1 (.contract (Γ₀.map .neg ++ Δ₀) φ) (by simp) hd2
  have h3 := taitDepthStep h2 (.exchange List.perm_middle.symm) (by simp) hc
  exact ⟨_, h3, fun _ h => by simp [h], List.mem_cons_self, by simp⟩

private theorem taitStep_of_core {R : Set (LineRule (Sequent Op V))} {Γ : Set (Sequent Op V)}
    {d : ℕ} {L' : List (Sequent Op V)} (hL' : Tait.IsDepthBoundedProof R d Γ L')
    {r : LineRule (Sequent Op V)} (hr : IsCoreRule Op V r)
    (hprem : ∀ p ∈ r.premises, p.toTait ∈ L')
    (hpd : ∀ p ∈ r.premises, p.maxDepth ≤ d) (hcd : r.concl.maxDepth ≤ d) :
    ∃ L'', Tait.IsDepthBoundedProof R d Γ L'' ∧ (∀ S ∈ L', S ∈ L'') ∧
      r.concl.toTait ∈ L'' ∧ L''.length ≤ L'.length + 4 := by
  have hcdT : r.concl.toTait.maxDepth ≤ d := by simpa only [Sequent.maxDepth_toTait] using hcd
  cases hr with
  | ax φ =>
    have hφ : φ.depth ≤ d := by simpa [Sequent.maxDepth] using hcd
    have h1 := taitDepthStep hL' (.ax φ) (by simp) (by simp [hφ])
    have h2 := taitDepthStep h1 (.exchange (List.Perm.swap (.neg φ) φ [])) (by simp) (by simp [hφ])
    exact ⟨_, h2, fun _ h => by simp [h], List.mem_cons_self, by simp⟩
  | constFalseL =>
    exact ⟨_, taitDepthStep hL' .constFalse (by simp) (by simp), fun _ h => by simp [h],
      List.mem_cons_self, by simp⟩
  | constTrueR =>
    exact ⟨_, taitDepthStep hL' .constTrue (by simp) (by simp), fun _ h => by simp [h],
      List.mem_cons_self, by simp⟩
  | weakL Γ₀ Δ₀ φ =>
    have hp0 : Sequent.tait (Γ₀.map .neg ++ Δ₀) ∈ L' := hprem _ List.mem_cons_self
    exact ⟨_, taitDepthStep hL' (.weak (Γ₀.map .neg ++ Δ₀) (.neg φ)) (by simp [hp0])
      (by simpa [Sequent.toTait] using hcdT), fun _ h => by simp [h], List.mem_cons_self, by simp⟩
  | weakR Γ₀ Δ₀ φ =>
    have hp0 : Sequent.tait (Γ₀.map .neg ++ Δ₀) ∈ L' := hprem _ List.mem_cons_self
    have hc : (Sequent.tait (Γ₀.map .neg ++ φ :: Δ₀)).maxDepth ≤ d := by
      simpa [Sequent.toTait] using hcdT
    have hd1 : (Sequent.tait (φ :: (Γ₀.map .neg ++ Δ₀))).maxDepth ≤ d := by
      rw [Sequent.maxDepth_tait, ← ExtFormula.listDepth_perm List.perm_middle]; exact hc
    have h1 := taitDepthStep hL' (.weak (Γ₀.map .neg ++ Δ₀) φ) (by simp [hp0]) hd1
    have h2 := taitDepthStep h1 (.exchange List.perm_middle.symm) (by simp) hc
    exact ⟨_, h2, fun _ h => by simp [h], List.mem_cons_self, by simp⟩
  | contractL Γ₀ Δ₀ φ =>
    have hp0 : Sequent.tait (.neg φ :: .neg φ :: (Γ₀.map .neg ++ Δ₀)) ∈ L' :=
      hprem _ List.mem_cons_self
    exact ⟨_, taitDepthStep hL' (.contract (Γ₀.map .neg ++ Δ₀) (.neg φ)) (by simp [hp0])
      (by simpa [Sequent.toTait] using hcdT), fun _ h => by simp [h], List.mem_cons_self, by simp⟩
  | contractR Γ₀ Δ₀ φ =>
    exact taitStep_contractR hL' (hprem _ List.mem_cons_self)
      (by simpa [Sequent.maxDepth] using hpd _ List.mem_cons_self)
      (by simpa [Sequent.toTait] using hcdT)
  | @exchangeL Γ₀ Γ₀' hperm Δ₀ =>
    have hp0 : Sequent.tait (Γ₀.map .neg ++ Δ₀) ∈ L' := hprem _ List.mem_cons_self
    exact ⟨_, taitDepthStep hL' (.exchange ((hperm.map .neg).append_right Δ₀))
      (by simp [hp0]) (by simpa [Sequent.toTait] using hcdT), fun _ h => by simp [h],
      List.mem_cons_self, by simp⟩
  | @exchangeR Γ₀ Δ₀ Δ₀' hperm =>
    have hp0 : Sequent.tait (Γ₀.map .neg ++ Δ₀) ∈ L' := hprem _ List.mem_cons_self
    exact ⟨_, taitDepthStep hL' (.exchange (hperm.append_left (Γ₀.map .neg)))
      (by simp [hp0]) (by simpa [Sequent.toTait] using hcdT), fun _ h => by simp [h],
      List.mem_cons_self, by simp⟩
  | negL Γ₀ Δ₀ φ =>
    exact taitStep_negL hL' (hprem _ List.mem_cons_self)
      (by simpa [Sequent.maxDepth] using hpd _ List.mem_cons_self)
      (by simpa [Sequent.toTait] using hcdT)
  | negR Γ₀ Δ₀ φ =>
    have hp0 : Sequent.tait (.neg φ :: (Γ₀.map .neg ++ Δ₀)) ∈ L' := hprem _ List.mem_cons_self
    exact ⟨_, taitDepthStep hL' (.exchange List.perm_middle.symm) (by simp [hp0])
      (by simpa [Sequent.toTait] using hcdT), fun _ h => by simp [h], List.mem_cons_self, by simp⟩
  | disjL fs Γ₀ Δ₀ =>
    refine ⟨_, taitDepthStep hL' (.negDisj fs [] (Γ₀.map .neg ++ Δ₀)) (fun p hp => ?_)
      (by simpa [Sequent.toTait] using hcdT), fun _ h => by simp [h], List.mem_cons_self, by simp⟩
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hp
    exact hprem ⟨φ :: Γ₀, Δ₀⟩ (List.mem_map_of_mem hφ)
  | @disjR fs φ hφ Γ₀ Δ₀ =>
    have hp0 : Sequent.tait (Γ₀.map .neg ++ φ :: Δ₀) ∈ L' := hprem _ List.mem_cons_self
    have hc : (Sequent.tait (Γ₀.map .neg ++ .disj fs :: Δ₀)).maxDepth ≤ d := by
      simpa [Sequent.toTait] using hcdT
    have hd1 : (Sequent.tait (φ :: (Γ₀.map .neg ++ Δ₀))).maxDepth ≤ d := by
      rw [Sequent.maxDepth_tait, ← ExtFormula.listDepth_perm List.perm_middle]
      simpa [Sequent.maxDepth] using hpd _ List.mem_cons_self
    have hd2 : (Sequent.tait (.disj fs :: (Γ₀.map .neg ++ Δ₀))).maxDepth ≤ d := by
      rw [Sequent.maxDepth_tait, ← ExtFormula.listDepth_perm List.perm_middle]; exact hc
    have h1 := taitDepthStep hL' (.exchange List.perm_middle) (by simp [hp0]) hd1
    have h2 := taitDepthStep h1 (.disj hφ (Γ₀.map .neg ++ Δ₀)) (by simp) hd2
    have h3 := taitDepthStep h2 (.exchange List.perm_middle.symm) (by simp) hc
    exact ⟨_, h3, fun _ h => by simp [h], List.mem_cons_self, by simp⟩
  | @conjL fs φ hφ Γ₀ Δ₀ =>
    have hp0 : Sequent.tait (.neg φ :: (Γ₀.map .neg ++ Δ₀)) ∈ L' := hprem _ List.mem_cons_self
    exact ⟨_, taitDepthStep hL' (.negConj hφ (Γ₀.map .neg ++ Δ₀)) (by simp [hp0])
      (by simpa [Sequent.toTait] using hcdT), fun _ h => by simp [h], List.mem_cons_self, by simp⟩
  | conjR fs Γ₀ Δ₁ Δ₂ =>
    have h1 := taitDepthStep hL' (.conj fs (Γ₀.map .neg ++ Δ₁) Δ₂) (fun p hp => by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hp
      have hm := hprem ⟨Γ₀, Δ₁ ++ φ :: Δ₂⟩ (List.mem_map_of_mem hφ)
      simpa only [Sequent.toTait_mk, List.append_assoc] using hm)
      (by simpa only [Sequent.toTait_mk, List.append_assoc] using hcdT)
    refine ⟨_, h1, fun _ h => by simp [h], ?_, by simp⟩
    simpa only [Sequent.toTait_mk, List.append_assoc] using
      (List.mem_cons_self :
        Sequent.tait ((Γ₀.map .neg ++ Δ₁) ++ .conj fs :: Δ₂) ∈ _)
  | cut Γ₁ Γ₂ Δ₁ Δ₂ φ =>
    exact taitStep_cut hL' (hprem _ List.mem_cons_self)
      (hprem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (by simpa [Sequent.maxDepth] using hpd _ List.mem_cons_self)
      (by simpa [Sequent.toTait] using hcdT)

/-- **Exact depth-preserving Gentzen-to-Tait simulation**: every depth-`≤ d` Gentzen `LK`
derivation `L` from `Γ` with extension rules `extRules` translates via `Sequent.toTait` into a
depth-`≤ d` one-sided Tait derivation `L'` from `Sequent.toTait '' Γ` with translated extension
rules `Sequent.mapRule Sequent.toTait '' extRules`, using at most `4 * L.length` lines. -/
theorem exists_tait_of_gentzen {extRules : Set (LineRule (Sequent Op V))} {d : ℕ}
    {Γ : Set (Sequent Op V)} {L : List (Sequent Op V)}
    (hL : IsDepthBoundedProof extRules d Γ L) :
    ∃ L' : List (Sequent Op V),
      Tait.IsDepthBoundedProof (Sequent.mapRule Sequent.toTait '' extRules) d
        (Sequent.toTait '' Γ) L' ∧
      (∀ S ∈ L, S.toTait ∈ L') ∧ L'.length ≤ 4 * L.length := by
  obtain ⟨hproof, hdep⟩ := hL
  induction hproof with
  | nil => exact ⟨[], ⟨.nil, by simp⟩, by simp, by simp⟩
  | @hyp ls S _ hS ih =>
    obtain ⟨L', hL', hmem, hlen⟩ := ih fun T hT => hdep T (List.mem_cons_of_mem _ hT)
    have hSd : S.toTait.maxDepth ≤ d := by
      simpa only [Sequent.maxDepth_toTait] using hdep S List.mem_cons_self
    refine ⟨S.toTait :: L', ⟨hL'.1.hyp ⟨S, hS, rfl⟩, fun T hT =>
      (List.mem_cons.1 hT).elim (· ▸ hSd) (hL'.2 T)⟩, ?_, ?_⟩
    · intro T hT
      exact (List.mem_cons.1 hT).elim (· ▸ List.mem_cons_self)
        (fun hT' => List.mem_cons_of_mem _ (hmem T hT'))
    · simp only [List.length_cons]; omega
  | @step ls r _ hr hp ih =>
    have hls_d : ∀ T ∈ ls, T.maxDepth ≤ d := fun T hT => hdep T (List.mem_cons_of_mem _ hT)
    obtain ⟨L', hL', hmem, hlen⟩ := ih hls_d
    have hcd : r.concl.maxDepth ≤ d := hdep r.concl List.mem_cons_self
    rcases hr with hcore | hext
    · obtain ⟨L'', hL'', hsub, hc, hlen''⟩ := taitStep_of_core hL' hcore
        (fun p hpr => hmem p (hp p hpr)) (fun p hpr => hls_d p (hp p hpr)) hcd
      refine ⟨L'', hL'', fun T hT => (List.mem_cons.1 hT).elim (· ▸ hc)
        (fun hT' => hsub _ (hmem T hT')), ?_⟩
      simp only [List.length_cons]; omega
    · have htr : Sequent.mapRule Sequent.toTait r ∈
          Tait.coreRules Op V ∪ (Sequent.mapRule Sequent.toTait '' extRules) :=
        Or.inr ⟨r, hext, rfl⟩
      have hcd' : r.concl.toTait.maxDepth ≤ d := by simpa only [Sequent.maxDepth_toTait] using hcd
      have hL'' : Tait.IsDepthBoundedProof (Sequent.mapRule Sequent.toTait '' extRules) d
          (Sequent.toTait '' Γ) (r.concl.toTait :: L') :=
        ⟨hL'.1.step htr fun p hpr => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpr
          exact hmem q (hp q hq),
        fun T hT => (List.mem_cons.1 hT).elim (· ▸ hcd') (hL'.2 T)⟩
      refine ⟨r.concl.toTait :: L', hL'', fun T hT =>
        (List.mem_cons.1 hT).elim (· ▸ List.mem_cons_self)
          (fun hT' => List.mem_cons_of_mem _ (hmem T hT')), ?_⟩
      simp only [List.length_cons]; omega

private theorem lkDepthStep {R : Set (LineRule (Sequent Op V))} {Γ : Set (Sequent Op V)}
    {d : ℕ} {M : List (Sequent Op V)} (hM : IsDepthBoundedProof R d Γ M)
    {lr : LineRule (Sequent Op V)} (hlr : IsCoreRule Op V lr)
    (hp : ∀ p ∈ lr.premises, p ∈ M) (hd : lr.concl.maxDepth ≤ d) :
    IsDepthBoundedProof R d Γ (lr.concl :: M) :=
  ⟨hM.1.step (Or.inl hlr) hp, fun T hT => (List.mem_cons.1 hT).elim (· ▸ hd) (hM.2 T)⟩

private theorem lk_move_neg_to_ant {R : Set (LineRule (Sequent Op V))}
    {Γ : Set (Sequent Op V)} {d : ℕ} {L' : List (Sequent Op V)}
    (hL' : IsDepthBoundedProof R d Γ L')
    {φ : ExtFormula Op V} {Δ : List (ExtFormula Op V)}
    (hp : Sequent.tait (.neg φ :: Δ) ∈ L') (hd : (Sequent.tait (.neg φ :: Δ)).maxDepth ≤ d) :
    ∃ L'', IsDepthBoundedProof R d Γ L'' ∧ (∀ S ∈ L', S ∈ L'') ∧
      (⟨[φ], Δ⟩ : Sequent Op V) ∈ L'' ∧ L''.length ≤ L'.length + 3 := by
  have hφd : φ.depth ≤ d := by
    simp only [Sequent.maxDepth_tait, ExtFormula.listDepth_cons, ExtFormula.depth_neg] at hd; omega
  have hΔd : ExtFormula.listDepth Δ ≤ d := by
    simp only [Sequent.maxDepth_tait, ExtFormula.listDepth_cons] at hd; omega
  have h1 := lkDepthStep hL' (.ax φ) (by simp) (by simp [Sequent.maxDepth, hφd])
  have h2 := lkDepthStep h1 (.negL [φ] [] φ) (by simp) (by simp [Sequent.maxDepth, hφd])
  have h3 : IsDepthBoundedProof R d Γ (⟨[φ], Δ⟩ :: ⟨[.neg φ, φ], []⟩ :: ⟨[φ], [φ]⟩ :: L') := by
    have hstep := h2.1.step (Or.inl (.cut [] [φ] Δ [] (.neg φ))) (by simp [hp])
    simp only [List.nil_append, List.append_nil] at hstep
    exact ⟨hstep, fun T hT => (List.mem_cons.1 hT).elim
      (fun h => by subst h; simp [Sequent.maxDepth, hφd, hΔd]) (h2.2 T)⟩
  exact ⟨_, h3, fun _ h => by simp [h], List.mem_cons_self, by simp⟩

private theorem taitNegDisj_toLK {R : Set (LineRule (Sequent Op V))}
    {Γ : Set (Sequent Op V)} {d : ℕ} {L' : List (Sequent Op V)}
    (hL' : IsDepthBoundedProof R d Γ L')
    {fs Δ₁ Δ₂ : List (ExtFormula Op V)}
    (hprem : ∀ φ ∈ fs, Sequent.tait (Δ₁ ++ .neg φ :: Δ₂) ∈ L')
    (hcd : (Sequent.tait (Δ₁ ++ .neg (.disj fs) :: Δ₂)).maxDepth ≤ d) :
    ∃ L'', IsDepthBoundedProof R d Γ L'' ∧ (∀ S ∈ L', S ∈ L'') ∧
      Sequent.tait (Δ₁ ++ .neg (.disj fs) :: Δ₂) ∈ L'' ∧
      L''.length ≤ L'.length + 4 * fs.length + 3 := by
  have hΔd : ExtFormula.listDepth (Δ₁ ++ Δ₂) ≤ d := by
    simp only [Sequent.maxDepth_tait, ExtFormula.listDepth_append,
      ExtFormula.listDepth_cons] at hcd ⊢; omega
  have hdisjd : (ExtFormula.disj fs).depth ≤ d := by
    simp only [Sequent.maxDepth_tait, ExtFormula.listDepth_append, ExtFormula.listDepth_cons,
      ExtFormula.depth_neg] at hcd; omega
  have hloop : ∀ (gs : List (ExtFormula Op V)),
      (∀ φ ∈ gs, Sequent.tait (Δ₁ ++ .neg φ :: Δ₂) ∈ L') → (∀ φ ∈ gs, φ.depth ≤ d) →
      ∃ M, IsDepthBoundedProof R d Γ M ∧ (∀ S ∈ L', S ∈ M) ∧
        (∀ φ ∈ gs, (⟨[φ], Δ₁ ++ Δ₂⟩ : Sequent Op V) ∈ M) ∧
        M.length ≤ L'.length + 4 * gs.length := by
    intro gs
    induction gs with
    | nil => intro _ _; exact ⟨L', hL', fun _ h => h, by simp, by simp⟩
    | cons φ gs ih =>
      intro hgp hgd
      obtain ⟨M₁, hM₁, hsub₁, hgs, hlen₁⟩ := ih
        (fun x hx => hgp x (List.mem_cons_of_mem _ hx))
        (fun x hx => hgd x (List.mem_cons_of_mem _ hx))
      have hdex : (Sequent.tait (.neg φ :: (Δ₁ ++ Δ₂))).maxDepth ≤ d := by
        have hφ := hgd φ List.mem_cons_self
        simp only [Sequent.maxDepth_tait, ExtFormula.listDepth_cons, ExtFormula.depth_neg]; omega
      have hM₂ := lkDepthStep hM₁ (.exchangeR [] List.perm_middle)
        (by simp [hsub₁ _ (hgp φ List.mem_cons_self)]) hdex
      obtain ⟨M₃, hM₃, hsub₃, hφM, hlen₃⟩ := lk_move_neg_to_ant hM₂ List.mem_cons_self hdex
      refine ⟨M₃, hM₃, fun S hS => hsub₃ _ (List.mem_cons_of_mem _ (hsub₁ S hS)),
        fun x hx => (List.mem_cons.1 hx).elim (· ▸ hφM)
          (fun hx' => hsub₃ _ (List.mem_cons_of_mem _ (hgs x hx'))), ?_⟩
      simp only [List.length_cons] at hlen₃ ⊢; omega
  obtain ⟨M, hM, hsubM, hants, hlenM⟩ := hloop fs hprem fun φ hφ => by
    have hlt := ExtFormula.depth_le_listDepth hφ
    simp only [ExtFormula.depth_disj] at hdisjd; omega
  have h1 := lkDepthStep hM (.disjL fs [] (Δ₁ ++ Δ₂)) (fun p hp => by
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hp; exact hants φ hφ)
    (by simp only [Sequent.maxDepth, ExtFormula.listDepth_cons, ExtFormula.listDepth_nil]; omega)
  have h2 := lkDepthStep h1 (.negR [] (Δ₁ ++ Δ₂) (.disj fs)) (by simp)
    (by simp only [Sequent.maxDepth, ExtFormula.listDepth_cons, ExtFormula.listDepth_nil,
      ExtFormula.depth_neg]; omega)
  have h3 := lkDepthStep h2 (.exchangeR [] List.perm_middle.symm) (by simp) hcd
  refine ⟨_, h3, fun S hS => by simp [hsubM S hS], List.mem_cons_self, ?_⟩
  simp only [List.length_cons]; omega

private theorem lkStep_of_taitCore {R : Set (LineRule (Sequent Op V))}
    {Γ : Set (Sequent Op V)} {d : ℕ} {L' : List (Sequent Op V)}
    (hL' : IsDepthBoundedProof R d Γ L')
    {r : LineRule (Sequent Op V)} (hr : Tait.IsCoreRule Op V r)
    (hprem : ∀ p ∈ r.premises, p ∈ L')
    (hpd : ∀ p ∈ r.premises, p.maxDepth ≤ d) (hcd : r.concl.maxDepth ≤ d) :
    ∃ L'', IsDepthBoundedProof R d Γ L'' ∧ (∀ S ∈ L', S ∈ L'') ∧
      r.concl ∈ L'' ∧ L''.length ≤ L'.length + 5 * (r.concl.symbolSize + 1) := by
  cases hr with
  | ax φ =>
    have hφ : φ.depth ≤ d := by simpa [Sequent.maxDepth_tait] using hcd
    have h1 := lkDepthStep hL' (.ax φ) (by simp) (by simp [Sequent.maxDepth, hφ])
    have h2 := lkDepthStep h1 (.negR [] [φ] φ) (by simp) (by simp [Sequent.maxDepth, hφ])
    have h3 := lkDepthStep h2 (.exchangeR [] (List.Perm.swap φ (.neg φ) [])) (by simp) hcd
    exact ⟨_, h3, fun _ h => by simp [h], List.mem_cons_self, by simp; omega⟩
  | constTrue =>
    exact ⟨_, lkDepthStep hL' .constTrueR (by simp) hcd, fun _ h => by simp [h],
      List.mem_cons_self, by simp; omega⟩
  | constFalse =>
    have h1 := lkDepthStep hL' .constFalseL (by simp) (by simp [Sequent.maxDepth])
    have h2 := lkDepthStep h1 (.negR [] [] (.const false)) (by simp) hcd
    exact ⟨_, h2, fun _ h => by simp [h], List.mem_cons_self, by simp; omega⟩
  | weak Δ φ =>
    exact ⟨_, lkDepthStep hL' (.weakR [] Δ φ) (by simp [hprem _ List.mem_cons_self]) hcd,
      fun _ h => by simp [h], List.mem_cons_self, by simp; omega⟩
  | contract Δ φ =>
    exact ⟨_, lkDepthStep hL' (.contractR [] Δ φ) (by simp [hprem _ List.mem_cons_self]) hcd,
      fun _ h => by simp [h], List.mem_cons_self, by simp; omega⟩
  | exchange hperm =>
    exact ⟨_, lkDepthStep hL' (.exchangeR [] hperm) (by simp [hprem _ List.mem_cons_self]) hcd,
      fun _ h => by simp [h], List.mem_cons_self, by simp; omega⟩
  | disj hφ Δ =>
    exact ⟨_, lkDepthStep hL' (.disjR hφ [] Δ) (by simp [hprem _ List.mem_cons_self]) hcd,
      fun _ h => by simp [h], List.mem_cons_self, by simp; omega⟩
  | negDisj fs Δ₁ Δ₂ =>
    obtain ⟨L'', hL'', hsub, hmem, hlen⟩ := taitNegDisj_toLK hL'
      (fun φ hφ => hprem _ (List.mem_map_of_mem hφ)) hcd
    have hfs : fs.length ≤ (Sequent.tait (Δ₁ ++ .neg (.disj fs) :: Δ₂)).symbolSize := by
      have h1 : fs.length ≤ (ExtFormula.neg (.disj fs)).size := by
        have := ExtFormula.length_le_sizeList fs
        simp only [ExtFormula.size_neg, ExtFormula.size_disj, ← ExtFormula.sizeList_eq_sum]; omega
      have h2 : (ExtFormula.neg (.disj fs)).size ≤
          ((Δ₁ ++ .neg (.disj fs) :: Δ₂).map ExtFormula.size).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _
          (List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
      simpa [Sequent.symbolSize] using h1.trans h2
    exact ⟨L'', hL'', hsub, hmem, by dsimp only; omega⟩
  | conj fs Δ₁ Δ₂ =>
    exact ⟨_, lkDepthStep hL' (.conjR fs [] Δ₁ Δ₂) hprem hcd, fun _ h => by simp [h],
      List.mem_cons_self, by simp; omega⟩
  | @negConj fs φ hφ Δ =>
    obtain ⟨M, hM, hsubM, hφM, hlenM⟩ :=
      lk_move_neg_to_ant hL' (hprem _ List.mem_cons_self) (hpd _ List.mem_cons_self)
    have hcd' : (⟨[.conj fs], Δ⟩ : Sequent Op V).maxDepth ≤ d := by
      simpa [Sequent.maxDepth] using hcd
    have h1 := lkDepthStep hM (.conjL hφ [] Δ) (by simp [hφM]) hcd'
    have h2 := lkDepthStep h1 (.negR [] Δ (.conj fs)) (by simp) hcd
    exact ⟨_, h2, fun _ h => by simp [hsubM _ h], List.mem_cons_self, by simp; omega⟩
  | cut Δ₁ Δ₂ φ =>
    have hp1 := hprem _ List.mem_cons_self
    obtain ⟨M, hM, hsubM, hφM, hlenM⟩ := lk_move_neg_to_ant hL'
      (hprem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (hpd _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h1 := lkDepthStep hM (.cut [] [] Δ₁ Δ₂ φ) (by simp [hsubM _ hp1, hφM]) hcd
    exact ⟨_, h1, fun _ h => by simp [hsubM _ h], List.mem_cons_self, by simp; omega⟩

/-- **Exact depth-preserving Tait-to-Gentzen simulation**: every depth-`≤ d` one-sided Tait
derivation `L` from `Γ` with extension rules `extRules` embeds into a depth-`≤ d` two-sided
Gentzen `LK` derivation `L'` from `Γ` with the same `extRules`, containing every line of `L`, with
at most `5 * (Sequent.proofSymbolSize L + L.length)` lines. -/
theorem exists_gentzen_of_tait {extRules : Set (LineRule (Sequent Op V))} {d : ℕ}
    {Γ : Set (Sequent Op V)} {L : List (Sequent Op V)}
    (hL : Tait.IsDepthBoundedProof extRules d Γ L) :
    ∃ L' : List (Sequent Op V),
      IsDepthBoundedProof extRules d Γ L' ∧ (∀ S ∈ L, S ∈ L') ∧
      L'.length ≤ 5 * (Sequent.proofSymbolSize L + L.length) := by
  obtain ⟨hproof, hdep⟩ := hL
  induction hproof with
  | nil => exact ⟨[], ⟨.nil, by simp⟩, by simp, by simp⟩
  | @hyp ls S _ hS ih =>
    obtain ⟨L', hL', hmem, hlen⟩ := ih fun T hT => hdep T (List.mem_cons_of_mem _ hT)
    have hSd : S.maxDepth ≤ d := hdep S List.mem_cons_self
    refine ⟨S :: L', ⟨hL'.1.hyp hS, fun T hT =>
      (List.mem_cons.1 hT).elim (· ▸ hSd) (hL'.2 T)⟩, fun T hT =>
      (List.mem_cons.1 hT).elim (· ▸ List.mem_cons_self)
        (fun hT' => List.mem_cons_of_mem _ (hmem T hT')), ?_⟩
    simp only [List.length_cons, Sequent.proofSymbolSize_cons]; omega
  | @step ls r _ hr hp ih =>
    have hls_d : ∀ T ∈ ls, T.maxDepth ≤ d := fun T hT => hdep T (List.mem_cons_of_mem _ hT)
    obtain ⟨L', hL', hmem, hlen⟩ := ih hls_d
    have hcd : r.concl.maxDepth ≤ d := hdep r.concl List.mem_cons_self
    rcases hr with hcore | hext
    · obtain ⟨L'', hL'', hsub, hc, hlen''⟩ := lkStep_of_taitCore hL' hcore
        (fun p hpr => hmem p (hp p hpr)) (fun p hpr => hls_d p (hp p hpr)) hcd
      refine ⟨L'', hL'', fun T hT => (List.mem_cons.1 hT).elim (· ▸ hc)
        (fun hT' => hsub _ (hmem T hT')), ?_⟩
      simp only [List.length_cons, Sequent.proofSymbolSize_cons]; omega
    · have hL'' : IsDepthBoundedProof extRules d Γ (r.concl :: L') :=
        ⟨hL'.1.step (Or.inr hext) fun p hpr => hmem p (hp p hpr),
        fun T hT => (List.mem_cons.1 hT).elim (· ▸ hcd) (hL'.2 T)⟩
      refine ⟨r.concl :: L', hL'', fun T hT =>
        (List.mem_cons.1 hT).elim (· ▸ List.mem_cons_self)
          (fun hT' => List.mem_cons_of_mem _ (hmem T hT')), ?_⟩
      simp only [List.length_cons, Sequent.proofSymbolSize_cons]; omega

end LK

/-! ### 7. Modular counting rules (`AC0P.modRules`) and threshold rules (`TC0.thRules`) -/

namespace AC0P

variable {p : ℕ} {V : Type v}

/-- Defining Gentzen sequent axioms for modular counting gates `MOD_p^R` (`LK(p)` / `PK(p)`):
empty-set falsity, empty-input base axioms, finite union split/merge, and recursive single-element
residue transitions. -/
inductive IsModRule (p : ℕ) (V : Type v) : LineRule (Sequent (Finset (ZMod p)) V) → Prop where
  | emptySet (fs : List (AC0PFormula p V)) :
      IsModRule p V ⟨[], ⟨[.ext ∅ fs], []⟩⟩
  | emptyR {R : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ R) :
      IsModRule p V ⟨[], ⟨[], [.ext R []]⟩⟩
  | emptyL {R : Finset (ZMod p)} (h0 : (0 : ZMod p) ∉ R) :
      IsModRule p V ⟨[], ⟨[.ext R []], []⟩⟩
  | unionL (R₁ R₂ : Finset (ZMod p)) (fs : List (AC0PFormula p V)) :
      IsModRule p V ⟨[], ⟨[.ext (R₁ ∪ R₂) fs], [.ext R₁ fs, .ext R₂ fs]⟩⟩
  | unionR₁ (R₁ R₂ : Finset (ZMod p)) (fs : List (AC0PFormula p V)) :
      IsModRule p V ⟨[], ⟨[.ext R₁ fs], [.ext (R₁ ∪ R₂) fs]⟩⟩
  | unionR₂ (R₁ R₂ : Finset (ZMod p)) (fs : List (AC0PFormula p V)) :
      IsModRule p V ⟨[], ⟨[.ext R₂ fs], [.ext (R₁ ∪ R₂) fs]⟩⟩
  | consFalseR (a : ZMod p) (g : AC0PFormula p V) (fs : List (AC0PFormula p V)) :
      IsModRule p V ⟨[], ⟨[.ext {a} fs], [g, .ext {a} (g :: fs)]⟩⟩
  | consTrueR (a : ZMod p) (g : AC0PFormula p V) (fs : List (AC0PFormula p V)) :
      IsModRule p V ⟨[], ⟨[g, .ext {a - 1} fs], [.ext {a} (g :: fs)]⟩⟩
  | consElimFalse (a : ZMod p) (g : AC0PFormula p V) (fs : List (AC0PFormula p V)) :
      IsModRule p V ⟨[], ⟨[.ext {a} (g :: fs)], [g, .ext {a} fs]⟩⟩
  | consElimTrue (a : ZMod p) (g : AC0PFormula p V) (fs : List (AC0PFormula p V)) :
      IsModRule p V ⟨[], ⟨[g, .ext {a} (g :: fs)], [.ext {a - 1} fs]⟩⟩

/-- The set of `MOD_p^R` sequent axioms for `LK(p)` / `AC⁰[p]`-Frege. -/
@[expose] def modRules (p : ℕ) (V : Type v) : Set (LineRule (Sequent (Finset (ZMod p)) V)) :=
  {r | IsModRule p V r}

/-- Every `MOD_p^R` sequent axiom in `AC0P.modRules p V` is semantically sound under `ac0pInterp p`.
-/
theorem modRules_sound (p : ℕ) (σ : V → Bool)
    {r : LineRule (Sequent (Finset (ZMod p)) V)} (hr : r ∈ modRules p V)
    (_hp : ∀ q ∈ r.premises, q.Holds (ac0pInterp p) σ) : r.concl.Holds (ac0pInterp p) σ := by
  cases hr with
  | emptySet fs =>
    intro hant; have h := hant _ List.mem_cons_self; simp [ac0pInterp] at h
  | emptyR h0 =>
    intro _; exact ⟨_, List.mem_cons_self, by simp [ac0pInterp, h0]⟩
  | emptyL h0 =>
    intro hant; have h := hant _ List.mem_cons_self; simp [ac0pInterp, h0] at h
  | unionL R₁ R₂ fs =>
    intro hant
    have h := hant _ List.mem_cons_self
    simp only [ExtFormula.eval_ext, ac0pInterp, decide_eq_true_eq, Finset.mem_union] at h
    exact h.elim (fun h1 => ⟨_, List.mem_cons_self, by simp [ac0pInterp, h1]⟩)
      (fun h2 => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [ac0pInterp, h2]⟩)
  | unionR₁ R₁ R₂ fs | unionR₂ R₁ R₂ fs =>
    intro hant
    have h := hant _ List.mem_cons_self
    simp only [ExtFormula.eval_ext, ac0pInterp, decide_eq_true_eq] at h
    exact ⟨_, List.mem_cons_self, by simp [ac0pInterp, h]⟩
  | consFalseR a g fs =>
    intro hant
    have h := hant _ List.mem_cons_self
    simp only [ExtFormula.eval_ext, ac0pInterp, decide_eq_true_eq, Finset.mem_singleton] at h
    cases hg : g.eval (ac0pInterp p) σ
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [ac0pInterp, hg, h]⟩
    · exact ⟨g, List.mem_cons_self, hg⟩
  | consTrueR a g fs =>
    intro hant
    have hg := hant g List.mem_cons_self
    have h := hant _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [ExtFormula.eval_ext, ac0pInterp, decide_eq_true_eq, Finset.mem_singleton] at h
    refine ⟨_, List.mem_cons_self, ?_⟩
    simp only [ExtFormula.eval_ext, ac0pInterp, decide_eq_true_eq, Finset.mem_singleton,
      List.map_cons, List.count_cons, hg, beq_self_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    rw [h, sub_add_cancel]
  | consElimFalse a g fs =>
    intro hant
    have h := hant _ List.mem_cons_self
    simp only [ExtFormula.eval_ext, ac0pInterp, decide_eq_true_eq, Finset.mem_singleton,
      List.map_cons, List.count_cons] at h
    cases hg : g.eval (ac0pInterp p) σ
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      simp only [ExtFormula.eval_ext, ac0pInterp, decide_eq_true_eq, Finset.mem_singleton]
      simpa only [hg, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, add_zero] using h
    · exact ⟨g, List.mem_cons_self, hg⟩
  | consElimTrue a g fs =>
    intro hant
    have hg := hant g List.mem_cons_self
    have h := hant _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [ExtFormula.eval_ext, ac0pInterp, decide_eq_true_eq, Finset.mem_singleton,
      List.map_cons, List.count_cons, hg, beq_self_eq_true, ↓reduceIte, Nat.cast_add,
      Nat.cast_one] at h
    refine ⟨_, List.mem_cons_self, ?_⟩
    simp only [ExtFormula.eval_ext, ac0pInterp, decide_eq_true_eq, Finset.mem_singleton]
    rw [← h, add_sub_cancel_right]

end AC0P

namespace TC0

variable {V : Type v}

/-- Defining Gentzen sequent axioms for exact counting threshold gates `Th_k` (`LK_d(TH)` /
`TC⁰`-Frege, [MacielPitassi1998; BonetPitassiRaz2000, §2]). -/
inductive IsThRule (V : Type v) : LineRule (Sequent ℕ V) → Prop where
  | atLeastZero (fs : List (TC0Formula V)) :
      IsThRule V ⟨[], ⟨[], [.ext 0 fs]⟩⟩
  | atLeastNil (k : ℕ) :
      IsThRule V ⟨[], ⟨[.ext (k + 1) []], []⟩⟩
  | atLeastConsIntroRight (k : ℕ) (a : TC0Formula V) (fs : List (TC0Formula V)) :
      IsThRule V ⟨[], ⟨[.ext (k + 1) fs], [.ext (k + 1) (a :: fs)]⟩⟩
  | atLeastConsIntroLeft (k : ℕ) (a : TC0Formula V) (fs : List (TC0Formula V)) :
      IsThRule V ⟨[], ⟨[a, .ext k fs], [.ext (k + 1) (a :: fs)]⟩⟩
  | atLeastConsElimHead (k : ℕ) (a : TC0Formula V) (fs : List (TC0Formula V)) :
      IsThRule V ⟨[], ⟨[.ext (k + 1) (a :: fs)], [.ext (k + 1) fs, a]⟩⟩
  | atLeastConsElimTail (k : ℕ) (a : TC0Formula V) (fs : List (TC0Formula V)) :
      IsThRule V ⟨[], ⟨[.ext (k + 1) (a :: fs)], [.ext (k + 1) fs, .ext k fs]⟩⟩

/-- The set of threshold sequent axioms for `LK_d(TH)` / `TC⁰`-Frege. -/
@[expose] def thRules (V : Type v) : Set (LineRule (Sequent ℕ V)) :=
  {r | IsThRule V r}

/-- Every threshold sequent axiom in `TC0.thRules V` is semantically sound under `tc0Interp`. -/
theorem thRules_sound (σ : V → Bool)
    {r : LineRule (Sequent ℕ V)} (hr : r ∈ thRules V)
    (_hp : ∀ q ∈ r.premises, q.Holds tc0Interp σ) : r.concl.Holds tc0Interp σ := by
  cases hr with
  | atLeastZero fs =>
    intro _; exact ⟨_, List.mem_cons_self, by simp [tc0Interp]⟩
  | atLeastNil k =>
    intro hant; have h := hant _ List.mem_cons_self; simp [tc0Interp] at h
  | atLeastConsIntroRight k a fs =>
    intro hant
    have h := hant _ List.mem_cons_self
    simp only [ExtFormula.eval_ext, tc0Interp, decide_eq_true_eq] at h
    refine ⟨_, List.mem_cons_self, ?_⟩
    simp only [ExtFormula.eval_ext, tc0Interp, decide_eq_true_eq, List.map_cons, List.count_cons]
    omega
  | atLeastConsIntroLeft k a fs =>
    intro hant
    have ha := hant a List.mem_cons_self
    have h := hant _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [ExtFormula.eval_ext, tc0Interp, decide_eq_true_eq] at h
    refine ⟨_, List.mem_cons_self, ?_⟩
    simp only [ExtFormula.eval_ext, tc0Interp, decide_eq_true_eq, List.map_cons, List.count_cons,
      ha, beq_self_eq_true, ↓reduceIte]
    omega
  | atLeastConsElimHead k a fs =>
    intro hant
    have h := hant _ List.mem_cons_self
    simp only [ExtFormula.eval_ext, tc0Interp, decide_eq_true_eq, List.map_cons,
      List.count_cons] at h
    cases ha : a.eval tc0Interp σ
    · refine ⟨_, List.mem_cons_self, ?_⟩
      simp only [ExtFormula.eval_ext, tc0Interp, decide_eq_true_eq]
      simp only [ha, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at h
      omega
    · exact ⟨a, List.mem_cons_of_mem _ List.mem_cons_self, ha⟩
  | atLeastConsElimTail k a fs =>
    intro hant
    have h := hant _ List.mem_cons_self
    simp only [ExtFormula.eval_ext, tc0Interp, decide_eq_true_eq, List.map_cons,
      List.count_cons] at h
    refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    simp only [ExtFormula.eval_ext, tc0Interp, decide_eq_true_eq]
    cases ha : a.eval tc0Interp σ
    · simp only [ha, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at h; omega
    · simp only [ha, beq_self_eq_true, ↓reduceIte] at h; omega

end TC0

end Cslib.Logic.PL.Frege
