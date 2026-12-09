/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
public import CslibFrontier.Logics.Propositional.CNF.ExactDistinct
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.Logics.Propositional.Resolution.Restrict

/-!
# Bounded-width CNF formulas and fixed-arity 3-clauses

This module provides two layers of width structure on top of `Cslib.Logic.PL.CNF`:

1. **Syntactic width bounds** (`Clause.HasWidthLe`, `CNF.IsKCNF`): predicates asserting that a
   clause has at most `k` literals (`c.length ≤ k`) and that every clause of a formula does. These
   are decidable without `[DecidableEq V]`, monotone in `k`, closed under concatenation,
   relabelling, and single-variable or partial-assignment restriction, and bridge both to
   resolution distinct-literal width (`Clause.width`), exact-`k` distinct-variable formulas
   (`CNF.IsExactDistinct`), and `ClauseSet` clause cardinalities.
2. **Fixed-arity 3-clauses** (`Clause3`, `CNF3`): a three-field clause structure storing its three
   literals directly without a length invariant, bridging to `Clause` and `CNF` via
   `Clause3.toClause`, `CNF3.toCNF`, and the partial inverse `Clause.toClause3?` / `CNF.toCNF3?`
   that pads nonempty clauses of width at most `3` while rejecting empty or over-wide clauses via
   `Option`.

## Main definitions

* `Cslib.Logic.PL.Clause.HasWidthLe`, `Cslib.Logic.PL.CNF.IsKCNF`: syntactic `k`-CNF width
  predicates.
* `Cslib.Logic.PL.Clause3`, `Cslib.Logic.PL.CNF3`: fixed-arity 3-clauses and 3-CNF formulas, with
  `toClause`, `toCNF`, `eval`, `HasDistinctVars`, `Satisfiable`, and `relabel`.
* `Cslib.Logic.PL.Clause.toClause3?`, `Cslib.Logic.PL.CNF.toCNF3?`: padding conversion from
  nonempty clauses of width at most `3` into fixed-arity `Clause3` / `CNF3`.

## Main results

* `Cslib.Logic.PL.CNF.isKCNF_relabel`, `Cslib.Logic.PL.CNF.IsKCNF.restrict`,
  `Cslib.Logic.PL.CNF.IsKCNF.restrictBy`: invariance and closure of `CNF.IsKCNF` under relabelling
  and restrictions.
* `Cslib.Logic.PL.CNF.IsKCNF.card_le_of_mem_toClauseSet`,
  `Cslib.Logic.PL.ClauseSet.isKCNF_toCNF`: width bridges between `CNF` and `ClauseSet`.
* `Cslib.Logic.PL.CNF.satisfiable_iff_eq_nil_of_isKCNF_zero`: `0`-CNF satisfiability boundary.
* `Cslib.Logic.PL.Clause3.eval_toClause`, `Cslib.Logic.PL.CNF3.eval_toCNF`,
  `Cslib.Logic.PL.CNF3.satisfiable_toCNF_iff`, `Cslib.Logic.PL.CNF3.isKCNF_three_toCNF`,
  `Cslib.Logic.PL.Clause3.isExactThreeDistinct_toClause_iff`,
  `Cslib.Logic.PL.CNF3.satisfiable_relabel`: semantic and structural bridges for `Clause3`/`CNF3`.
* `Cslib.Logic.PL.CNF.isSome_toCNF3?_iff`, `Cslib.Logic.PL.CNF.eval_of_toCNF3?_eq_some`,
  `Cslib.Logic.PL.CNF3.toCNF3?_toCNF`: characterization and soundness of padding into `CNF3`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 2.3][AroraBarak09]
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
-/

public section

namespace Cslib.Logic.PL

variable {V W : Type*}

/-! ### Bounded syntactic clause width (`k`-CNF) -/

/-- A clause has **width at most `k`** when it contains at most `k` literals. -/
@[expose] def Clause.HasWidthLe (k : ℕ) (c : Clause V) : Prop :=
  c.length ≤ k

/-- A formula is a **`k`-CNF** when every clause has width at most `k`. -/
@[expose] def CNF.IsKCNF (k : ℕ) (φ : CNF V) : Prop :=
  ∀ c ∈ φ, c.HasWidthLe k

/-- Whether a clause has width at most `k` is decidable. -/
instance {k : ℕ} {c : Clause V} : Decidable (c.HasWidthLe k) :=
  inferInstanceAs (Decidable (c.length ≤ k))

/-- Whether a formula is a `k`-CNF is decidable. -/
instance {k : ℕ} {φ : CNF V} : Decidable (φ.IsKCNF k) :=
  inferInstanceAs (Decidable (∀ c ∈ φ, c.HasWidthLe k))

/-- Width bounds on clauses are monotone in `k`. -/
theorem Clause.HasWidthLe.mono {k k' : ℕ} {c : Clause V} (hc : c.HasWidthLe k) (hk : k ≤ k') :
    c.HasWidthLe k' :=
  Nat.le_trans hc hk

/-- A clause of syntactic width at most `k` has distinct-literal resolution width at most `k`. -/
theorem Clause.HasWidthLe.width_le [DecidableEq V] {k : ℕ} {c : Clause V}
    (hc : c.HasWidthLe k) : c.width ≤ k :=
  (List.toFinset_card_le c).trans hc

/-- Relabelling a clause preserves its width bound. -/
@[simp] theorem Clause.hasWidthLe_relabel {k : ℕ} (f : V → W) (c : Clause V) :
    (c.relabel f).HasWidthLe k ↔ c.HasWidthLe k := by
  simp [HasWidthLe]

/-- An exact `k`-literal clause with distinct variables has width at most `k`. -/
theorem Clause.IsExactDistinct.hasWidthLe {k : ℕ} {c : Clause V} (hc : c.IsExactDistinct k) :
    c.HasWidthLe k :=
  le_of_eq hc.1

/-- The empty formula is a `k`-CNF for every `k`. -/
@[simp] theorem CNF.isKCNF_nil (k : ℕ) : CNF.IsKCNF k ([] : CNF V) :=
  fun _ hc => nomatch hc

/-- A `cons` formula is a `k`-CNF iff its head clause has width at most `k` and its tail is a
`k`-CNF. -/
@[simp] theorem CNF.isKCNF_cons {k : ℕ} {c : Clause V} {φ : CNF V} :
    CNF.IsKCNF k (c :: φ) ↔ c.HasWidthLe k ∧ φ.IsKCNF k := by
  simp [IsKCNF]

/-- Concatenating two formulas yields a `k`-CNF iff both formulas are `k`-CNFs. -/
@[simp] theorem CNF.isKCNF_append {k : ℕ} {φ ψ : CNF V} :
    CNF.IsKCNF k (φ ++ ψ) ↔ φ.IsKCNF k ∧ ψ.IsKCNF k := by
  simp [IsKCNF, or_imp, forall_and]

/-- `CNF.IsKCNF` is monotone in the width bound `k`. -/
theorem CNF.IsKCNF.mono {k k' : ℕ} {φ : CNF V} (hφ : φ.IsKCNF k) (hk : k ≤ k') :
    φ.IsKCNF k' :=
  fun c hc => (hφ c hc).mono hk

/-- Relabelling a formula preserves `CNF.IsKCNF`. -/
@[simp] theorem CNF.isKCNF_relabel {k : ℕ} (f : V → W) (φ : CNF V) :
    (φ.relabel f).IsKCNF k ↔ φ.IsKCNF k := by
  simp [IsKCNF, CNF.relabel]

/-- Single-variable restriction preserves `CNF.IsKCNF`. -/
theorem CNF.IsKCNF.restrict [DecidableEq V] {k : ℕ} {φ : CNF V} (hφ : φ.IsKCNF k) (v : V)
    (b : Bool) : (φ.restrict v b).IsKCNF k := by
  intro c hc
  obtain ⟨d, hd, -, rfl⟩ := CNF.mem_restrict.mp hc
  exact (List.length_filter_le _ _).trans (hφ d hd)

/-- Partial-assignment restriction preserves `CNF.IsKCNF`. -/
theorem CNF.IsKCNF.restrictBy {k : ℕ} {φ : CNF V} (hφ : φ.IsKCNF k) (ρ : V → Option Bool) :
    (φ.restrictBy ρ).IsKCNF k :=
  CNF.length_le_of_mem_restrictBy hφ

/-- Every exact `k`-CNF with distinct variables per clause is a `k`-CNF. -/
theorem CNF.IsExactDistinct.isKCNF {k : ℕ} {φ : CNF V} (hφ : φ.IsExactDistinct k) :
    φ.IsKCNF k :=
  fun c hc => (hφ c hc).hasWidthLe

/-- Every clause in the `ClauseSet` of a `k`-CNF has cardinality at most `k`. -/
theorem CNF.IsKCNF.card_le_of_mem_toClauseSet [DecidableEq V] {k : ℕ} {φ : CNF V}
    (hφ : φ.IsKCNF k) {C : Finset (Literal V)} (hC : C ∈ φ.toClauseSet) : C.card ≤ k := by
  obtain ⟨c, hc, hle⟩ := CNF.exists_card_le_of_mem_toClauseSet hC
  exact hle.trans (hφ c hc)

/-- A `ClauseSet` whose clauses have cardinality at most `k` translates to a `k`-CNF. -/
theorem ClauseSet.isKCNF_toCNF {ψ : ClauseSet V} {k : ℕ} (hk : ∀ C ∈ ψ, C.card ≤ k) :
    ψ.toCNF.IsKCNF k :=
  fun _ hc => ClauseSet.length_le_of_mem_toCNF hk hc

/-- At the `k = 0` boundary, every clause is empty, so a `0`-CNF is satisfiable iff it has no
clauses. -/
theorem CNF.satisfiable_iff_eq_nil_of_isKCNF_zero {φ : CNF V} (hφ : φ.IsKCNF 0) :
    φ.Satisfiable ↔ φ = [] := by
  cases φ with
  | nil => exact ⟨fun _ => rfl, fun _ => ⟨fun _ => false, rfl⟩⟩
  | cons c ψ =>
    refine ⟨?_, fun h => nomatch h⟩
    rintro ⟨σ, hσ⟩
    have hc0 : c = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hφ c List.mem_cons_self))
    simp [hc0] at hσ

/-! ### Fixed-arity 3-clauses and 3-CNF formulas -/

/-- A fixed-arity three-literal clause `l₁ ∨ l₂ ∨ l₃`, storing its three literals directly without
requiring a length invariant. -/
structure Clause3 (V : Type*) where
  /-- The first literal. -/
  l₁ : Literal V
  /-- The second literal. -/
  l₂ : Literal V
  /-- The third literal. -/
  l₃ : Literal V
deriving DecidableEq, Repr

/-- A fixed-arity 3-CNF formula: a conjunction of three-literal clauses. -/
abbrev CNF3 (V : Type*) : Type _ := List (Clause3 V)

/-- View a fixed-arity 3-clause as a general list `Clause V`. -/
@[expose] def Clause3.toClause (c : Clause3 V) : Clause V :=
  [c.l₁, c.l₂, c.l₃]

/-- Evaluate a fixed-arity 3-clause under `σ`. -/
@[expose] def Clause3.eval (σ : V → Bool) (c : Clause3 V) : Bool :=
  Literal.eval σ c.l₁ || Literal.eval σ c.l₂ || Literal.eval σ c.l₃

/-- A fixed-arity 3-clause has pairwise distinct variables. -/
@[expose] def Clause3.HasDistinctVars (c : Clause3 V) : Prop :=
  c.l₁.1 ≠ c.l₂.1 ∧ c.l₁.1 ≠ c.l₃.1 ∧ c.l₂.1 ≠ c.l₃.1

/-- Whether a fixed-arity 3-clause has pairwise distinct variables is decidable. -/
instance [DecidableEq V] {c : Clause3 V} : Decidable c.HasDistinctVars :=
  inferInstanceAs (Decidable (c.l₁.1 ≠ c.l₂.1 ∧ c.l₁.1 ≠ c.l₃.1 ∧ c.l₂.1 ≠ c.l₃.1))

/-- Rename the variables of a fixed-arity 3-clause along `f`. -/
@[expose] def Clause3.relabel (f : V → W) (c : Clause3 V) : Clause3 W :=
  ⟨Prod.map f id c.l₁, Prod.map f id c.l₂, Prod.map f id c.l₃⟩

/-- View a fixed-arity 3-CNF formula as a general `CNF V`. -/
@[expose] def CNF3.toCNF (φ : CNF3 V) : CNF V :=
  φ.map Clause3.toClause

/-- Evaluate a fixed-arity 3-CNF formula under `σ`. -/
@[expose] def CNF3.eval (σ : V → Bool) (φ : CNF3 V) : Bool :=
  φ.all (Clause3.eval σ)

/-- A fixed-arity 3-CNF formula is satisfiable when some assignment satisfies every clause. -/
@[expose] def CNF3.Satisfiable (φ : CNF3 V) : Prop :=
  ∃ σ : V → Bool, φ.eval σ = true

/-- Rename the variables of a fixed-arity 3-CNF formula along `f`. -/
@[expose] def CNF3.relabel (f : V → W) (φ : CNF3 V) : CNF3 W :=
  φ.map (Clause3.relabel f)

/-- `Clause3.toClause` always has length `3`. -/
@[simp] theorem Clause3.length_toClause (c : Clause3 V) : c.toClause.length = 3 := rfl

/-- Evaluating `c.toClause` agrees with `c.eval`. -/
@[simp] theorem Clause3.eval_toClause (σ : V → Bool) (c : Clause3 V) :
    c.toClause.eval σ = c.eval σ := by
  simp [toClause, eval, Bool.or_assoc]

/-- A fixed-arity 3-clause holds iff at least one of its three literals holds. -/
theorem Clause3.eval_eq_true_iff (σ : V → Bool) (c : Clause3 V) :
    c.eval σ = true ↔ σ c.l₁.1 = c.l₁.2 ∨ σ c.l₂.1 = c.l₂.2 ∨ σ c.l₃.1 = c.l₃.2 := by
  simp [eval, Bool.or_eq_true, or_assoc]

/-- `c.toClause` is an exact 3-clause with distinct variables iff `c.HasDistinctVars`. -/
theorem Clause3.isExactThreeDistinct_toClause_iff {c : Clause3 V} :
    c.toClause.IsExactThreeDistinct ↔ c.HasDistinctVars := by
  rw [Clause.isExactThreeDistinct_iff]
  constructor
  · rintro ⟨l₁, l₂, l₃, heq, h12, h13, h23⟩
    simp only [toClause, List.cons.injEq, and_true] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨h12, h13, h23⟩
  · rintro ⟨h12, h13, h23⟩
    exact ⟨c.l₁, c.l₂, c.l₃, rfl, h12, h13, h23⟩

/-- Relabelling commutes with `Clause3.toClause`. -/
@[simp] theorem Clause3.toClause_relabel (f : V → W) (c : Clause3 V) :
    (c.relabel f).toClause = c.toClause.relabel f := rfl

/-- Evaluating a relabelled 3-clause `c.relabel f` under `σ` evaluates `c` under `σ ∘ f`. -/
@[simp] theorem Clause3.eval_relabel (f : V → W) (σ : W → Bool) (c : Clause3 V) :
    (c.relabel f).eval σ = c.eval (σ ∘ f) := by
  rw [← eval_toClause, toClause_relabel, Clause.eval_relabel, eval_toClause]

/-- Injective relabelling preserves pairwise distinct variables in a 3-clause. -/
theorem Clause3.HasDistinctVars.relabel {f : V → W} (hf : Function.Injective f) {c : Clause3 V}
    (hc : c.HasDistinctVars) : (c.relabel f).HasDistinctVars :=
  ⟨hf.ne hc.1, hf.ne hc.2.1, hf.ne hc.2.2⟩

/-- Evaluating `φ.toCNF` agrees with `φ.eval`. -/
@[simp] theorem CNF3.eval_toCNF (σ : V → Bool) (φ : CNF3 V) :
    φ.toCNF.eval σ = φ.eval σ := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [toCNF, List.map_cons, CNF.eval_cons, Clause3.eval_toClause, eval, List.all_cons]
    exact congrArg (c.eval σ && ·) ih

/-- A fixed-arity 3-CNF holds iff every clause holds. -/
theorem CNF3.eval_eq_true_iff (σ : V → Bool) (φ : CNF3 V) :
    φ.eval σ = true ↔ ∀ c ∈ φ, c.eval σ = true := by
  simp [eval]

/-- `φ.toCNF` is satisfiable iff `φ` is satisfiable. -/
theorem CNF3.satisfiable_toCNF_iff (φ : CNF3 V) : φ.toCNF.Satisfiable ↔ φ.Satisfiable := by
  simp [CNF.Satisfiable, Satisfiable]

/-- Every fixed-arity 3-CNF translates to a `3`-CNF. -/
theorem CNF3.isKCNF_three_toCNF (φ : CNF3 V) : φ.toCNF.IsKCNF 3 := by
  intro c hc
  obtain ⟨c₃, -, rfl⟩ := List.mem_map.mp hc
  exact le_rfl

/-- `φ.toCNF` is an exact 3-CNF with distinct variables iff every clause of `φ` has distinct
variables. -/
theorem CNF3.isExactThreeDistinct_toCNF_iff {φ : CNF3 V} :
    φ.toCNF.IsExactThreeDistinct ↔ ∀ c ∈ φ, c.HasDistinctVars := by
  simp [CNF.IsExactThreeDistinct, toCNF, Clause3.isExactThreeDistinct_toClause_iff]

/-- Relabelling commutes with `CNF3.toCNF`. -/
@[simp] theorem CNF3.toCNF_relabel (f : V → W) (φ : CNF3 V) :
    (φ.relabel f).toCNF = φ.toCNF.relabel f := by
  simp [relabel, toCNF, CNF.relabel, List.map_map, Function.comp_def]

/-- Evaluating a relabelled 3-CNF `φ.relabel f` under `σ` evaluates `φ` under `σ ∘ f`. -/
@[simp] theorem CNF3.eval_relabel (f : V → W) (σ : W → Bool) (φ : CNF3 V) :
    (φ.relabel f).eval σ = φ.eval (σ ∘ f) := by
  rw [← eval_toCNF, toCNF_relabel, CNF.eval_relabel, eval_toCNF]

/-- Injective relabelling preserves satisfiability of fixed-arity 3-CNF formulas. -/
theorem CNF3.satisfiable_relabel {f : V → W} (hf : Function.Injective f) (φ : CNF3 V) :
    (φ.relabel f).Satisfiable ↔ φ.Satisfiable := by
  rw [← satisfiable_toCNF_iff, toCNF_relabel, CNF.satisfiable_relabel hf, satisfiable_toCNF_iff]

/-! ### Padding nonempty width-`≤ 3` clauses into `Clause3` / `CNF3` -/

/-- Pad a nonempty clause of length at most `3` into a fixed-arity `Clause3` by repeating its last
literal; returns `none` for empty or wider clauses. -/
@[expose] def Clause.toClause3? : Clause V → Option (Clause3 V)
  | [l₁] => some ⟨l₁, l₁, l₁⟩
  | [l₁, l₂] => some ⟨l₁, l₂, l₂⟩
  | [l₁, l₂, l₃] => some ⟨l₁, l₂, l₃⟩
  | _ => none

/-- Pad every clause of a CNF formula into a `Clause3`, returning `none` if any clause is empty or
has more than `3` literals. -/
@[expose] def CNF.toCNF3? : CNF V → Option (CNF3 V)
  | [] => some []
  | c :: φ =>
    match c.toClause3?, CNF.toCNF3? φ with
    | some c₃, some ψ => some (c₃ :: ψ)
    | _, _ => none

/-- `c.toClause3?` succeeds iff `c` is nonempty and has width at most `3`. -/
theorem Clause.isSome_toClause3?_iff {c : Clause V} :
    c.toClause3?.isSome ↔ c ≠ [] ∧ c.HasWidthLe 3 := by
  match c with
  | [] => simp [toClause3?]
  | [_] | [_, _] | [_, _, _] => simp [toClause3?, HasWidthLe]
  | _ :: _ :: _ :: _ :: _ => simp [toClause3?, HasWidthLe]

/-- Padding preserves clause evaluation. -/
theorem Clause.eval_of_toClause3?_eq_some {c : Clause V} {c₃ : Clause3 V}
    (h : c.toClause3? = some c₃) (σ : V → Bool) : c₃.eval σ = c.eval σ := by
  match c, h with
  | [_], rfl => simp [Clause3.eval]
  | [_, _], rfl => simp [Clause3.eval]
  | [_, _, _], rfl => simp [Clause3.eval, Bool.or_assoc]

/-- Converting a `Clause3` to a `Clause` and back recovers the original 3-clause. -/
@[simp] theorem Clause3.toClause3?_toClause (c : Clause3 V) :
    c.toClause.toClause3? = some c := rfl

/-- `φ.toCNF3?` succeeds iff `φ` is a `3`-CNF with no empty clause. -/
theorem CNF.isSome_toCNF3?_iff {φ : CNF V} :
    φ.toCNF3?.isSome ↔ φ.IsKCNF 3 ∧ ∀ c ∈ φ, c ≠ [] := by
  induction φ with
  | nil => simp [toCNF3?]
  | cons c ψ ih =>
    simp only [toCNF3?, isKCNF_cons, List.mem_cons, forall_eq_or_imp]
    cases hc : c.toClause3? with
    | none =>
      have hnot : ¬ (c ≠ [] ∧ c.HasWidthLe 3) := by
        rw [← Clause.isSome_toClause3?_iff, hc]
        simp
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      rintro ⟨hcw, _⟩ hcne _
      exact hnot ⟨hcne, hcw⟩
    | some c₃ =>
      have hok : c ≠ [] ∧ c.HasWidthLe 3 := Clause.isSome_toClause3?_iff.mp (by simp [hc])
      cases hψ : CNF.toCNF3? ψ with
      | none =>
        have hnot : ¬ (CNF.IsKCNF 3 ψ ∧ ∀ d ∈ ψ, d ≠ []) := by
          rw [← ih, hψ]
          simp
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
        rintro ⟨_, hψw⟩ _ hψne
        exact hnot ⟨hψw, hψne⟩
      | some ψ₃ =>
        have hψok : CNF.IsKCNF 3 ψ ∧ ∀ d ∈ ψ, d ≠ [] := ih.mp (by simp [hψ])
        exact ⟨fun _ => ⟨⟨hok.2, hψok.1⟩, hok.1, hψok.2⟩, fun _ => rfl⟩

/-- Padding a CNF formula into `CNF3` preserves evaluation pointwise. -/
theorem CNF.eval_of_toCNF3?_eq_some {φ : CNF V} {ψ : CNF3 V} (h : φ.toCNF3? = some ψ)
    (σ : V → Bool) : ψ.eval σ = φ.eval σ := by
  induction φ generalizing ψ with
  | nil =>
    cases h
    rfl
  | cons c φ ih =>
    simp only [toCNF3?] at h
    cases hc : c.toClause3? with
    | none => simp [hc] at h
    | some c₃ =>
      cases hφ : CNF.toCNF3? φ with
      | none => simp [hc, hφ] at h
      | some ψ' =>
        simp only [hc, hφ, Option.some.injEq] at h
        subst h
        simp only [CNF3.eval, List.all_cons, CNF.eval_cons]
        rw [Clause.eval_of_toClause3?_eq_some hc σ]
        exact congrArg (c.eval σ && ·) (ih hφ)

/-- Padding preserves satisfiability. -/
theorem CNF.satisfiable_of_toCNF3?_eq_some {φ : CNF V} {ψ : CNF3 V} (h : φ.toCNF3? = some ψ) :
    ψ.Satisfiable ↔ φ.Satisfiable :=
  exists_congr fun σ => by rw [eval_of_toCNF3?_eq_some h σ]

/-- Converting a `CNF3` to a `CNF` and back recovers the original formula. -/
@[simp] theorem CNF3.toCNF3?_toCNF (φ : CNF3 V) : φ.toCNF.toCNF3? = some φ := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    rw [CNF3.toCNF, List.map_cons, CNF.toCNF3?, Clause3.toClause3?_toClause, ← CNF3.toCNF, ih]

end Cslib.Logic.PL
