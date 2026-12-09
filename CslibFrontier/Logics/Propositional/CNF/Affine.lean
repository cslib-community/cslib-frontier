/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Logics.Propositional.CNF.Parity
public import CslibFrontier.Logics.Propositional.CNF.Width
public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.Logics.Propositional.ParitySystem
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Affine CNF and affine DNF formulas over `𝔽₂`

This module builds affine normal forms directly on top of the existing parity-equation and
parity-system primitives `Cslib.Logic.PL.ParityEquation` and `Cslib.Logic.PL.ParitySystem` (from
`CslibFrontier.Logics.Propositional.ParitySystem`), together with `Cslib.parityOn` and
`Cslib.Logic.PL.CNF.parityOnEq`:

* Each atom is a `ParityEquation V` (`⊕_{v ∈ e.vars} x_v = e.rhs`), extended here with Boolean
  evaluation (`ParityEquation.eval`), negation (`ParityEquation.negate`), single-literal embedding
  (`ParityEquation.ofLiteral`), partial-assignment restriction (`ParityEquation.restrict`), and
  general (not necessarily injective) relabelling via mod-2 fiber parity
  (`ParityEquation.relabel`).
* A `ParitySystem V` is read conjunctively as an affine subspace indicator (`ParitySystem.eval`,
  agreeing with `ParitySystem.Holds`). An `AffineDNF V` is a disjunction of parity systems, while
  an `AffineClause V` is a disjunction of parity equations and an `AffineCNF V` is a conjunction of
  affine clauses.
* Negating every equation swaps `AffineCNF` and `AffineDNF` by exact De Morgan duality
  (`AffineCNF.eval_negate`, `AffineDNF.eval_negate`).
* Ordinary `CNF` and `DNF` formulas embed faithfully via `CNF.toAffineCNF` and `DNF.toAffineDNF`,
  and arbitrary `AffineCNF` formulas compile back to ordinary `CNF` without auxiliary variables via
  `AffineCNF.toCNF`, combining `CNF.parityOnEq` with CNF distribution (`AffineCNF.eval_toCNF`,
  `AffineCNF.isKCNF_toCNF`, `AffineCNF.length_toCNF_le`).

## Main definitions

* `Cslib.Logic.PL.ParityEquation.eval`, `Cslib.Logic.PL.ParityEquation.negate`,
  `Cslib.Logic.PL.ParityEquation.ofLiteral`, `Cslib.Logic.PL.ParityEquation.restrict`,
  `Cslib.Logic.PL.ParityEquation.relabel`: Boolean operations on `𝔽₂` parity atoms.
* `Cslib.Logic.PL.AffineClause`, `Cslib.Logic.PL.AffineCNF`, `Cslib.Logic.PL.AffineDNF`:
  affine clauses, affine CNFs, and affine DNFs, with `eval`, `Satisfiable`, `negate`, `restrict`,
  and `relabel`.
* `Cslib.Logic.PL.CNF.toAffineCNF`, `Cslib.Logic.PL.DNF.toAffineDNF`,
  `Cslib.Logic.PL.ParitySystem.toAffineCNF`: embeddings into affine normal forms.
* `Cslib.Logic.PL.AffineClause.toCNF`, `Cslib.Logic.PL.AffineCNF.toCNF`: canonical compilation of
  affine clauses and affine CNFs into ordinary `CNF`.

## Main results

* `Cslib.Logic.PL.ParityEquation.eval_restrict`, `Cslib.Logic.PL.ParityEquation.eval_relabel`:
  exact evaluation under partial assignments and arbitrary relabelling maps.
* `Cslib.Logic.PL.AffineCNF.eval_negate`, `Cslib.Logic.PL.AffineDNF.eval_negate`: exact De Morgan
  duality between `AffineCNF` and `AffineDNF`.
* `Cslib.Logic.PL.CNF.eval_toAffineCNF`, `Cslib.Logic.PL.CNF.toAffineCNF_negate`: faithful
  embedding of ordinary normal forms compatible with De Morgan duality.
* `Cslib.Logic.PL.AffineCNF.eval_restrict`, `Cslib.Logic.PL.AffineCNF.satisfiable_restrict_iff`,
  `Cslib.Logic.PL.AffineCNF.satisfiable_relabel`: restriction and relabelling closure.
* `Cslib.Logic.PL.AffineCNF.eval_toCNF`, `Cslib.Logic.PL.AffineCNF.satisfiable_toCNF_iff`,
  `Cslib.Logic.PL.AffineCNF.isKCNF_toCNF`, `Cslib.Logic.PL.AffineCNF.length_toCNF_le`,
  `Cslib.Logic.PL.AffineCNF.length_toCNF_le_mul_two_pow`: soundness, width bound, and explicit
  clause-count upper bounds for `AffineCNF.toCNF`.

## References

* [A. Urquhart, *Hard examples for resolution*][Urquhart1987]
* [G. Schoenebeck, *Linear level Lasserre lower bounds for certain k-CSPs*][Schoenebeck2008]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Logic.PL

open Finset

variable {V W : Type*}

/-! ### Boolean operations on `ParityEquation` -/

/-- Evaluate a parity equation `⊕_{v ∈ e.vars} x_v = e.rhs` under `σ`. -/
@[expose] def ParityEquation.eval (σ : V → Bool) (e : ParityEquation V) : Bool :=
  parityOn e.vars σ == e.rhs

/-- Negate a parity equation by flipping its right-hand side. -/
@[expose] def ParityEquation.negate (e : ParityEquation V) : ParityEquation V :=
  ⟨e.vars, !e.rhs⟩

/-- View a propositional literal `(v, b)` as the singleton parity equation `x_v = b`. -/
@[expose] def ParityEquation.ofLiteral (l : Literal V) : ParityEquation V :=
  ⟨{l.1}, l.2⟩

/-- Restrict a parity equation by a partial assignment `ρ`: keep the free variables of `e` and
absorb the parity of the variables fixed to `true` into the right-hand side. -/
@[expose] def ParityEquation.restrict (e : ParityEquation V)
    (ρ : Cslib.BitString.PartialAssignment V) : ParityEquation V :=
  ⟨e.vars.filter fun v => ρ v = none,
    e.rhs ^^ decide (#(e.vars.filter fun v => ρ v = some true) % 2 = 1)⟩

/-- Relabel the variables of a parity equation along an arbitrary map `f : V → W`, cancelling
variables whose fibers under `f` have even cardinality modulo `2`. -/
@[expose] def ParityEquation.relabel [DecidableEq W] (f : V → W) (e : ParityEquation V) :
    ParityEquation W :=
  ⟨(e.vars.image f).filter fun w => #(e.vars.filter fun v => f v = w) % 2 = 1, e.rhs⟩

/-- A parity equation holds under `σ` iff `parityOn e.vars σ = e.rhs`. -/
@[simp] theorem ParityEquation.eval_eq_true_iff (σ : V → Bool) (e : ParityEquation V) :
    e.eval σ = true ↔ parityOn e.vars σ = e.rhs := by
  simp only [eval, Bool.beq_to_eq]

/-- Negating a parity equation twice returns it unchanged. -/
@[simp] theorem ParityEquation.negate_negate (e : ParityEquation V) :
    e.negate.negate = e := by
  cases e
  simp [negate]

/-- Negating a parity equation negates its Boolean value. -/
@[simp] theorem ParityEquation.eval_negate (σ : V → Bool) (e : ParityEquation V) :
    e.negate.eval σ = !e.eval σ := by
  simp only [eval, negate]
  cases parityOn e.vars σ <;> cases e.rhs <;> rfl

/-- Evaluating a literal embedded as a parity equation agrees with `Literal.eval`. -/
@[simp] theorem ParityEquation.eval_ofLiteral (σ : V → Bool) (l : Literal V) :
    (ParityEquation.ofLiteral l).eval σ = Literal.eval σ l := by
  simp [ofLiteral, eval, Literal.eval]

/-- Embedding a literal commutes with negation. -/
@[simp] theorem ParityEquation.negate_ofLiteral (l : Literal V) :
    (ParityEquation.ofLiteral l).negate = ParityEquation.ofLiteral l.negate := by
  cases l
  rfl

/-- Evaluating a restricted parity equation `e.restrict ρ` at `x` equals evaluating `e` at
`ρ.fill x`. -/
@[simp] theorem ParityEquation.eval_restrict (e : ParityEquation V)
    (ρ : Cslib.BitString.PartialAssignment V) (x : V → Bool) :
    (e.restrict ρ).eval x = e.eval (ρ.fill x) := by
  have hpar : parityOn e.vars (ρ.fill x) =
      (parityOn (e.vars.filter fun v => ρ v = none) x ^^
        decide (#(e.vars.filter fun v => ρ v = some true) % 2 = 1)) := by
    rw [parityOn_eq_sum, ← Finset.sum_filter_add_sum_filter_not e.vars (fun v => ρ v = none),
      Bool.add_eq_xor]
    congr 1
    · rw [parityOn_eq_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      exact Cslib.BitString.PartialAssignment.fill_of_eq_none (Finset.mem_filter.mp hv).2 x
    · have hfixed : ∑ v ∈ e.vars.filter (fun v => ¬ ρ v = none), ρ.fill x v =
          parityOn (e.vars.filter fun v => ¬ ρ v = none) (fun v => decide (ρ v = some true)) := by
        rw [parityOn_eq_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hne : ρ v ≠ none := (Finset.mem_filter.mp hv).2
        cases hρ : ρ v with
        | none => exact absurd hρ hne
        | some b =>
          rw [Cslib.BitString.PartialAssignment.fill_of_eq_some hρ]
          cases b <;> rfl
      have hfilt : (e.vars.filter fun v => ¬ ρ v = none).filter
          (fun v => decide (ρ v = some true) = true) = e.vars.filter fun v => ρ v = some true := by
        ext v
        simp only [Finset.mem_filter, decide_eq_true_eq]
        exact ⟨fun ⟨⟨hv, _⟩, h⟩ => ⟨hv, h⟩, fun ⟨hv, h⟩ => ⟨⟨hv, by simp [h]⟩, h⟩⟩
      rw [hfixed, parityOn, hfilt]
  simp only [eval, restrict, hpar]
  cases parityOn (e.vars.filter fun v => ρ v = none) x <;>
    cases decide (#(e.vars.filter fun v => ρ v = some true) % 2 = 1) <;>
    cases e.rhs <;> rfl

/-- Every variable remaining in `e.restrict ρ` is left free by `ρ`. -/
theorem ParityEquation.eq_none_of_mem_vars_restrict {e : ParityEquation V}
    {ρ : Cslib.BitString.PartialAssignment V} {v : V} (hv : v ∈ (e.restrict ρ).vars) :
    ρ v = none :=
  (Finset.mem_filter.mp hv).2

/-- Restricting a parity equation never increases its support size. -/
theorem ParityEquation.card_vars_restrict_le (e : ParityEquation V)
    (ρ : Cslib.BitString.PartialAssignment V) : #(e.restrict ρ).vars ≤ #e.vars :=
  Finset.card_filter_le _ _

/-- Restricting commutes with negation on parity equations. -/
@[simp] theorem ParityEquation.restrict_negate (e : ParityEquation V)
    (ρ : Cslib.BitString.PartialAssignment V) : e.negate.restrict ρ = (e.restrict ρ).negate := by
  cases e with
  | mk vars rhs =>
    simp only [restrict, negate, ParityEquation.mk.injEq, true_and]
    cases rhs
    · simp only [Bool.not_false, Bool.true_xor, Bool.false_xor]
      rfl
    · simp only [Bool.not_true, Bool.false_xor, Bool.true_xor, Bool.not_not]
      rfl

private theorem nsmul_bool (n : ℕ) (b : Bool) : n • b = if n % 2 = 1 then b else false := by
  induction n with
  | zero => simp [Bool.zero_eq_false]
  | succ n ih =>
    rw [succ_nsmul, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases b <;>
      simp [h, Nat.add_mod, Bool.add_eq_xor]

/-- Evaluating a relabelled parity equation `e.relabel f` under `σ` equals evaluating `e` under
`σ ∘ f`, for any map `f : V → W` (injectivity is not required). -/
@[simp] theorem ParityEquation.eval_relabel [DecidableEq W] (f : V → W) (σ : W → Bool)
    (e : ParityEquation V) : (e.relabel f).eval σ = e.eval (σ ∘ f) := by
  have hpar : parityOn (e.relabel f).vars σ = parityOn e.vars (σ ∘ f) := by
    rw [parityOn_eq_sum, parityOn_eq_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := f) (t := e.vars.image f)
        (fun _ hv => Finset.mem_image_of_mem f hv)]
    rw [relabel, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hconst : ∑ v ∈ e.vars.filter (fun v => f v = w), (σ ∘ f) v =
        #(e.vars.filter fun v => f v = w) • σ w := by
      rw [← Finset.sum_const]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp [(Finset.mem_filter.mp hv).2]
    rw [hconst, nsmul_bool]
    rfl
  simp only [eval, relabel] at hpar ⊢
  rw [hpar]

/-- Along an injective map `f`, the support of `e.relabel f` is `e.vars.image f`. -/
theorem ParityEquation.vars_relabel_of_injective [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) (e : ParityEquation V) :
    (e.relabel f).vars = e.vars.image f := by
  rw [relabel, Finset.filter_eq_self]
  intro w hw
  obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hw
  have hfib : e.vars.filter (fun v => f v = f v₀) = {v₀} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton, hf.eq_iff]
    exact ⟨And.right, fun h => ⟨h ▸ hv₀, h⟩⟩
  simp [hfib]

/-- Relabelling a parity equation never increases its support size. -/
theorem ParityEquation.card_vars_relabel_le [DecidableEq W] (f : V → W) (e : ParityEquation V) :
    #(e.relabel f).vars ≤ #e.vars :=
  (Finset.card_filter_le _ _).trans Finset.card_image_le

/-- Relabelling commutes with negation on parity equations. -/
@[simp] theorem ParityEquation.relabel_negate [DecidableEq W] (f : V → W) (e : ParityEquation V) :
    e.negate.relabel f = (e.relabel f).negate := rfl

/-! ### Affine clauses, affine CNFs, and affine DNFs -/

/-- An **affine clause**: a disjunction of `𝔽₂` parity equations. -/
abbrev AffineClause (V : Type*) : Type _ := List (ParityEquation V)

/-- A formula in **affine conjunctive normal form**: a conjunction of affine clauses. -/
abbrev AffineCNF (V : Type*) : Type _ := List (AffineClause V)

/-- A formula in **affine disjunctive normal form**: a disjunction of `ParitySystem`s (affine
subspaces given by conjunctions of `𝔽₂` parity equations). -/
abbrev AffineDNF (V : Type*) : Type _ := List (ParitySystem V)

/-- Evaluate a parity system (conjunction of parity equations) under `σ`. -/
@[expose] def ParitySystem.eval (σ : V → Bool) (P : ParitySystem V) : Bool :=
  P.all (ParityEquation.eval σ)

/-- Evaluate an affine clause (disjunction of parity equations) under `σ`. -/
@[expose] def AffineClause.eval (σ : V → Bool) (c : AffineClause V) : Bool :=
  c.any (ParityEquation.eval σ)

/-- Evaluate an affine CNF formula (conjunction of affine clauses) under `σ`. -/
@[expose] def AffineCNF.eval (σ : V → Bool) (φ : AffineCNF V) : Bool :=
  φ.all (AffineClause.eval σ)

/-- Evaluate an affine DNF formula (disjunction of parity systems) under `σ`. -/
@[expose] def AffineDNF.eval (σ : V → Bool) (φ : AffineDNF V) : Bool :=
  φ.any (ParitySystem.eval σ)

/-- An affine CNF formula is satisfiable when some assignment makes it true. -/
@[expose] def AffineCNF.Satisfiable (φ : AffineCNF V) : Prop :=
  ∃ σ : V → Bool, φ.eval σ = true

/-- An affine DNF formula is satisfiable when some assignment makes it true. -/
@[expose] def AffineDNF.Satisfiable (φ : AffineDNF V) : Prop :=
  ∃ σ : V → Bool, φ.eval σ = true

/-- `ParitySystem.eval` agrees with `ParitySystem.Holds`. -/
theorem ParitySystem.eval_eq_true_iff (σ : V → Bool) (P : ParitySystem V) :
    P.eval σ = true ↔ P.Holds σ := by
  simp [eval, Holds]

/-- An affine clause holds iff some equation in it holds. -/
theorem AffineClause.eval_eq_true_iff (σ : V → Bool) (c : AffineClause V) :
    c.eval σ = true ↔ ∃ e ∈ c, parityOn e.vars σ = e.rhs := by
  simp [eval]

/-- An affine CNF holds iff every clause in it holds. -/
theorem AffineCNF.eval_eq_true_iff (σ : V → Bool) (φ : AffineCNF V) :
    φ.eval σ = true ↔ ∀ c ∈ φ, c.eval σ = true := by
  simp [eval]

/-- An affine DNF holds iff some parity system (affine subspace) in it holds. -/
theorem AffineDNF.eval_eq_true_iff (σ : V → Bool) (φ : AffineDNF V) :
    φ.eval σ = true ↔ ∃ P ∈ φ, P.Holds σ := by
  simp [eval, ParitySystem.eval_eq_true_iff]

@[simp] theorem ParitySystem.eval_nil (σ : V → Bool) : ParitySystem.eval σ [] = true := rfl

@[simp] theorem ParitySystem.eval_cons (σ : V → Bool) (e : ParityEquation V)
    (P : ParitySystem V) :
    ParitySystem.eval σ (e :: P) = (e.eval σ && P.eval σ) := rfl

@[simp] theorem AffineClause.eval_nil (σ : V → Bool) : AffineClause.eval σ [] = false := rfl

@[simp] theorem AffineClause.eval_cons (σ : V → Bool) (e : ParityEquation V)
    (c : AffineClause V) :
    AffineClause.eval σ (e :: c) = (e.eval σ || c.eval σ) := rfl

@[simp] theorem AffineCNF.eval_nil (σ : V → Bool) : AffineCNF.eval σ [] = true := rfl

@[simp] theorem AffineCNF.eval_cons (σ : V → Bool) (c : AffineClause V) (φ : AffineCNF V) :
    AffineCNF.eval σ (c :: φ) = (c.eval σ && φ.eval σ) := rfl

@[simp] theorem AffineCNF.eval_append (σ : V → Bool) (φ ψ : AffineCNF V) :
    AffineCNF.eval σ (φ ++ ψ) = (φ.eval σ && ψ.eval σ) := by
  simp [eval, List.all_append]

@[simp] theorem AffineDNF.eval_nil (σ : V → Bool) : AffineDNF.eval σ [] = false := rfl

@[simp] theorem AffineDNF.eval_cons (σ : V → Bool) (P : ParitySystem V) (φ : AffineDNF V) :
    AffineDNF.eval σ (P :: φ) = (P.eval σ || φ.eval σ) := rfl

@[simp] theorem AffineDNF.eval_append (σ : V → Bool) (φ ψ : AffineDNF V) :
    AffineDNF.eval σ (φ ++ ψ) = (φ.eval σ || ψ.eval σ) := by
  simp [eval, List.any_append]

/-! ### De Morgan duality -/

/-- The affine clause negating a parity system (excluding the affine subspace). -/
@[expose] def ParitySystem.negate (P : ParitySystem V) : AffineClause V :=
  P.map ParityEquation.negate

/-- The parity system negating an affine clause. -/
@[expose] def AffineClause.negate (c : AffineClause V) : ParitySystem V :=
  c.map ParityEquation.negate

/-- The affine CNF negating an affine DNF. -/
@[expose] def AffineDNF.negate (φ : AffineDNF V) : AffineCNF V :=
  φ.map ParitySystem.negate

/-- The affine DNF negating an affine CNF. -/
@[expose] def AffineCNF.negate (φ : AffineCNF V) : AffineDNF V :=
  φ.map AffineClause.negate

/-- Evaluating `P.negate` as an affine clause negates `P.eval σ`. -/
@[simp] theorem ParitySystem.eval_negate (σ : V → Bool) (P : ParitySystem V) :
    AffineClause.eval σ P.negate = !P.eval σ := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    simp only [negate, List.map_cons, AffineClause.eval_cons, ParityEquation.eval_negate,
      eval_cons, Bool.not_and]
    exact congrArg (!e.eval σ || ·) ih

/-- Evaluating `c.negate` as a parity system negates `c.eval σ`. -/
@[simp] theorem AffineClause.eval_negate (σ : V → Bool) (c : AffineClause V) :
    ParitySystem.eval σ c.negate = !c.eval σ := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    simp only [negate, List.map_cons, ParitySystem.eval_cons, ParityEquation.eval_negate,
      eval_cons, Bool.not_or]
    exact congrArg (!e.eval σ && ·) ih

/-- **De Morgan duality**: negating an `AffineDNF` yields an `AffineCNF` computing its Boolean
complement. -/
@[simp] theorem AffineDNF.eval_negate (σ : V → Bool) (φ : AffineDNF V) :
    AffineCNF.eval σ φ.negate = !φ.eval σ := by
  induction φ with
  | nil => rfl
  | cons P φ ih =>
    simp only [negate, List.map_cons, AffineCNF.eval_cons, ParitySystem.eval_negate,
      eval_cons, Bool.not_or]
    exact congrArg (!P.eval σ && ·) ih

/-- **De Morgan duality**: negating an `AffineCNF` yields an `AffineDNF` computing its Boolean
complement. -/
@[simp] theorem AffineCNF.eval_negate (σ : V → Bool) (φ : AffineCNF V) :
    AffineDNF.eval σ φ.negate = !φ.eval σ := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [negate, List.map_cons, AffineDNF.eval_cons, AffineClause.eval_negate,
      eval_cons, Bool.not_and]
    exact congrArg (!c.eval σ || ·) ih

@[simp] theorem ParitySystem.negate_negate (P : ParitySystem V) :
    AffineClause.negate (ParitySystem.negate P) = P := by
  simp [ParitySystem.negate, AffineClause.negate, List.map_map, Function.comp_def]

@[simp] theorem AffineClause.negate_negate (c : AffineClause V) :
    ParitySystem.negate (AffineClause.negate c) = c := by
  simp [ParitySystem.negate, AffineClause.negate, List.map_map, Function.comp_def]

@[simp] theorem AffineCNF.negate_negate (φ : AffineCNF V) :
    AffineDNF.negate (AffineCNF.negate φ) = φ := by
  simp [AffineCNF.negate, AffineDNF.negate, List.map_map, Function.comp_def]

@[simp] theorem AffineDNF.negate_negate (φ : AffineDNF V) :
    AffineCNF.negate (AffineDNF.negate φ) = φ := by
  simp [AffineCNF.negate, AffineDNF.negate, List.map_map, Function.comp_def]

/-! ### Embeddings of ordinary CNF, DNF, and `ParitySystem` -/

/-- Embed an ordinary clause as an affine clause of singleton parity equations. -/
@[expose] def Clause.toAffineClause (c : Clause V) : AffineClause V :=
  c.map ParityEquation.ofLiteral

/-- Embed an ordinary CNF formula as an affine CNF formula. -/
@[expose] def CNF.toAffineCNF (φ : CNF V) : AffineCNF V :=
  φ.map Clause.toAffineClause

/-- Embed an ordinary DNF term as a parity system of singleton parity equations. -/
@[expose] def Term.toParitySystem (t : Term V) : ParitySystem V :=
  t.map ParityEquation.ofLiteral

/-- Embed an ordinary DNF formula as an affine DNF formula. -/
@[expose] def DNF.toAffineDNF (φ : DNF V) : AffineDNF V :=
  φ.map Term.toParitySystem

/-- Embed a `ParitySystem` as a width-1 `AffineCNF` (one singleton affine clause per equation). -/
@[expose] def ParitySystem.toAffineCNF (P : ParitySystem V) : AffineCNF V :=
  P.map fun e => [e]

/-- Embedding a clause into `AffineClause` preserves evaluation. -/
@[simp] theorem Clause.eval_toAffineClause (σ : V → Bool) (c : Clause V) :
    c.toAffineClause.eval σ = c.eval σ := by
  simp [AffineClause.eval, Clause.eval, toAffineClause, List.any_map, Function.comp_def]

/-- Embedding a CNF formula into `AffineCNF` preserves evaluation. -/
@[simp] theorem CNF.eval_toAffineCNF (σ : V → Bool) (φ : CNF V) :
    φ.toAffineCNF.eval σ = φ.eval σ := by
  simp [AffineCNF.eval, CNF.eval, toAffineCNF, List.all_map, Function.comp_def]

/-- Embedding a CNF formula into `AffineCNF` preserves satisfiability. -/
theorem CNF.satisfiable_toAffineCNF_iff (φ : CNF V) :
    φ.toAffineCNF.Satisfiable ↔ φ.Satisfiable := by
  simp [AffineCNF.Satisfiable, CNF.Satisfiable]

/-- Embedding a DNF term into `ParitySystem` preserves evaluation. -/
@[simp] theorem Term.eval_toParitySystem (σ : V → Bool) (t : Term V) :
    t.toParitySystem.eval σ = t.eval σ := by
  simp [ParitySystem.eval, Term.eval, toParitySystem, List.all_map, Function.comp_def]

/-- Embedding a DNF formula into `AffineDNF` preserves evaluation. -/
@[simp] theorem DNF.eval_toAffineDNF (σ : V → Bool) (φ : DNF V) :
    φ.toAffineDNF.eval σ = φ.eval σ := by
  simp [AffineDNF.eval, DNF.eval, toAffineDNF, List.any_map, Function.comp_def]

/-- Embedding a `ParitySystem` as a width-1 `AffineCNF` preserves evaluation. -/
@[simp] theorem ParitySystem.eval_toAffineCNF (σ : V → Bool) (P : ParitySystem V) :
    P.toAffineCNF.eval σ = P.eval σ := by
  simp [AffineCNF.eval, ParitySystem.eval, toAffineCNF, List.all_map, Function.comp_def]

/-- Embedding ordinary CNF and DNF commutes with De Morgan negation. -/
@[simp] theorem CNF.toAffineCNF_negate (φ : CNF V) :
    φ.negate.toAffineDNF = φ.toAffineCNF.negate := by
  simp only [CNF.negate, DNF.toAffineDNF, CNF.toAffineCNF, AffineCNF.negate,
    List.map_map, Function.comp_def]
  refine List.map_congr_left fun c _ => ?_
  simp [Clause.negate, Term.toParitySystem, Clause.toAffineClause, AffineClause.negate,
    List.map_map, Function.comp_def, ParityEquation.ofLiteral, ParityEquation.negate]

/-! ### Restriction and relabelling closure -/

/-- Restrict a parity system by a partial assignment `ρ`. -/
@[expose] def ParitySystem.restrict (P : ParitySystem V)
    (ρ : Cslib.BitString.PartialAssignment V) : ParitySystem V :=
  P.map fun e => e.restrict ρ

/-- Restrict an affine clause by a partial assignment `ρ`. -/
@[expose] def AffineClause.restrict (c : AffineClause V)
    (ρ : Cslib.BitString.PartialAssignment V) : AffineClause V :=
  c.map fun e => e.restrict ρ

/-- Restrict an affine CNF formula by a partial assignment `ρ`. -/
@[expose] def AffineCNF.restrict (φ : AffineCNF V)
    (ρ : Cslib.BitString.PartialAssignment V) : AffineCNF V :=
  φ.map fun c => c.restrict ρ

/-- Restrict an affine DNF formula by a partial assignment `ρ`. -/
@[expose] def AffineDNF.restrict (φ : AffineDNF V)
    (ρ : Cslib.BitString.PartialAssignment V) : AffineDNF V :=
  φ.map fun P => P.restrict ρ

@[simp] theorem ParitySystem.eval_restrict (P : ParitySystem V)
    (ρ : Cslib.BitString.PartialAssignment V) (x : V → Bool) :
    (P.restrict ρ).eval x = P.eval (ρ.fill x) := by
  simp [eval, restrict, List.all_map, Function.comp_def]

@[simp] theorem AffineClause.eval_restrict (c : AffineClause V)
    (ρ : Cslib.BitString.PartialAssignment V) (x : V → Bool) :
    (c.restrict ρ).eval x = c.eval (ρ.fill x) := by
  simp [eval, restrict, List.any_map, Function.comp_def]

/-- Restricting an `AffineCNF` by `ρ` evaluates identically to evaluating on `ρ.fill x`. -/
@[simp] theorem AffineCNF.eval_restrict (φ : AffineCNF V)
    (ρ : Cslib.BitString.PartialAssignment V) (x : V → Bool) :
    (φ.restrict ρ).eval x = φ.eval (ρ.fill x) := by
  simp [eval, restrict, List.all_map, Function.comp_def]

/-- Restricting an `AffineDNF` by `ρ` evaluates identically to evaluating on `ρ.fill x`. -/
@[simp] theorem AffineDNF.eval_restrict (φ : AffineDNF V)
    (ρ : Cslib.BitString.PartialAssignment V) (x : V → Bool) :
    (φ.restrict ρ).eval x = φ.eval (ρ.fill x) := by
  simp [eval, restrict, List.any_map, Function.comp_def]

/-- `φ.restrict ρ` is satisfiable iff `φ` has a satisfying assignment agreeing with `ρ`. -/
theorem AffineCNF.satisfiable_restrict_iff (φ : AffineCNF V)
    (ρ : Cslib.BitString.PartialAssignment V) :
    (φ.restrict ρ).Satisfiable ↔ ∃ σ : V → Bool, ρ.Agrees σ ∧ φ.eval σ = true := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨ρ.fill x, Cslib.BitString.PartialAssignment.agrees_fill ρ x, by simpa using hx⟩
  · rintro ⟨σ, hσρ, hσ⟩
    refine ⟨σ, ?_⟩
    rw [eval_restrict, Cslib.BitString.PartialAssignment.agrees_iff_fill_eq.mp hσρ]
    exact hσ

/-- Relabel a parity system along `f : V → W`. -/
@[expose] def ParitySystem.relabel [DecidableEq W] (f : V → W) (P : ParitySystem V) :
    ParitySystem W :=
  P.map (ParityEquation.relabel f)

/-- Relabel an affine clause along `f : V → W`. -/
@[expose] def AffineClause.relabel [DecidableEq W] (f : V → W) (c : AffineClause V) :
    AffineClause W :=
  c.map (ParityEquation.relabel f)

/-- Relabel an affine CNF formula along `f : V → W`. -/
@[expose] def AffineCNF.relabel [DecidableEq W] (f : V → W) (φ : AffineCNF V) : AffineCNF W :=
  φ.map (AffineClause.relabel f)

/-- Relabel an affine DNF formula along `f : V → W`. -/
@[expose] def AffineDNF.relabel [DecidableEq W] (f : V → W) (φ : AffineDNF V) : AffineDNF W :=
  φ.map (ParitySystem.relabel f)

@[simp] theorem ParitySystem.eval_relabel [DecidableEq W] (f : V → W) (σ : W → Bool)
    (P : ParitySystem V) : (P.relabel f).eval σ = P.eval (σ ∘ f) := by
  simp [eval, relabel, List.all_map, Function.comp_def]

@[simp] theorem AffineClause.eval_relabel [DecidableEq W] (f : V → W) (σ : W → Bool)
    (c : AffineClause V) : (c.relabel f).eval σ = c.eval (σ ∘ f) := by
  simp [eval, relabel, List.any_map, Function.comp_def]

@[simp] theorem AffineCNF.eval_relabel [DecidableEq W] (f : V → W) (σ : W → Bool)
    (φ : AffineCNF V) : (φ.relabel f).eval σ = φ.eval (σ ∘ f) := by
  simp [eval, relabel, List.all_map, Function.comp_def]

@[simp] theorem AffineDNF.eval_relabel [DecidableEq W] (f : V → W) (σ : W → Bool)
    (φ : AffineDNF V) : (φ.relabel f).eval σ = φ.eval (σ ∘ f) := by
  simp [eval, relabel, List.any_map, Function.comp_def]

/-- Injective relabelling preserves satisfiability of affine CNF formulas. -/
theorem AffineCNF.satisfiable_relabel [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    (φ : AffineCNF V) : (φ.relabel f).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ ∘ f, by simpa using hσ⟩
  · rintro ⟨σ, hσ⟩
    classical
    refine ⟨Function.extend f σ (fun _ => false), ?_⟩
    rwa [eval_relabel, Function.extend_comp hf]

/-! ### Canonical CNF compilation via `CNF.parityOnEq` -/

/-- Disjunction of two CNF formulas by distributing `∨` over `∧`. -/
private def disjCNF (φ ψ : CNF V) : CNF V :=
  φ.flatMap fun c => ψ.map fun d => c ++ d

private theorem eval_disjCNF (σ : V → Bool) (φ ψ : CNF V) :
    (disjCNF φ ψ).eval σ = (φ.eval σ || ψ.eval σ) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, disjCNF, CNF.eval_flatMap_eq_true_iff,
    CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [CNF.eval_map_eq_true_iff, Clause.eval, List.any_append, Bool.or_eq_true]
  by_cases hφ : ∀ c ∈ φ, c.any (Literal.eval σ) = true
  · exact ⟨fun _ => Or.inl hφ, fun _ c hc _ _ => Or.inl (hφ c hc)⟩
  · push Not at hφ
    obtain ⟨c, hc, hcf⟩ := hφ
    refine ⟨fun h => Or.inr fun d hd => (h c hc d hd).resolve_left hcf,
      fun h => h.elim (fun h' => absurd (h' c hc) hcf) fun h' _ _ d hd => Or.inr (h' d hd)⟩

private theorem length_disjCNF (φ ψ : CNF V) :
    (disjCNF φ ψ).length = φ.length * ψ.length := by
  simp [disjCNF, List.length_flatMap, List.map_const', List.sum_replicate]

private theorem mem_disjCNF {φ ψ : CNF V} {e : Clause V} :
    e ∈ disjCNF φ ψ ↔ ∃ c ∈ φ, ∃ d ∈ ψ, c ++ d = e := by
  simp [disjCNF]

/-- Canonical compilation of an affine clause `e₁ ∨ ⋯ ∨ eₘ` into an equivalent ordinary `CNF V`
without auxiliary variables, expanding each equation via `CNF.parityOnEq` and distributing `∨`
across `∧`. -/
noncomputable def AffineClause.toCNF [DecidableEq V] : AffineClause V → CNF V
  | [] => [[]]
  | e :: c => disjCNF (CNF.parityOnEq e.vars e.rhs) (AffineClause.toCNF c)

/-- Canonical compilation of an affine CNF formula into an equivalent ordinary `CNF V`. -/
noncomputable def AffineCNF.toCNF [DecidableEq V] (φ : AffineCNF V) : CNF V :=
  φ.flatMap AffineClause.toCNF

/-- The empty affine clause compiles to the unsatisfiable singleton empty-clause CNF `[[]]`. -/
@[simp] theorem AffineClause.toCNF_nil [DecidableEq V] :
    AffineClause.toCNF ([] : AffineClause V) = [[]] := by
  rw [AffineClause.toCNF]

/-- A singleton affine clause `[e]` compiles directly to `CNF.parityOnEq e.vars e.rhs`. -/
@[simp] theorem AffineClause.toCNF_singleton [DecidableEq V] (e : ParityEquation V) :
    AffineClause.toCNF ([e] : AffineClause V) = CNF.parityOnEq e.vars e.rhs := by
  simp [AffineClause.toCNF, disjCNF]

/-- **Soundness of affine-clause CNF compilation**: `c.toCNF` evaluates identically to `c`. -/
@[simp] theorem AffineClause.eval_toCNF [DecidableEq V] (c : AffineClause V) (σ : V → Bool) :
    c.toCNF.eval σ = c.eval σ := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    rw [toCNF, eval_disjCNF, ih, eval_cons]
    congr 1
    rw [Bool.eq_iff_iff, CNF.eval_parityOnEq_eq_true_iff, ParityEquation.eval_eq_true_iff]

/-- Every clause of `c.toCNF` has length equal to the sum of the support sizes of the equations in
`c`. -/
theorem AffineClause.length_of_mem_toCNF [DecidableEq V] {c : AffineClause V} {d : Clause V}
    (hd : d ∈ c.toCNF) : d.length = (c.map fun e => #e.vars).sum := by
  induction c generalizing d with
  | nil =>
    obtain rfl := List.mem_singleton.mp hd
    rfl
  | cons e c ih =>
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := mem_disjCNF.mp hd
    rw [List.length_append, CNF.length_of_mem_parityOnEq hd₁, ih hd₂, List.map_cons, List.sum_cons]

/-- Explicit exponential clause-count bound for compiling an affine clause: `c.toCNF` has at most
`2 ^ (∑_{e ∈ c} #e.vars)` clauses. -/
theorem AffineClause.length_toCNF_le [DecidableEq V] (c : AffineClause V) :
    c.toCNF.length ≤ 2 ^ (c.map fun e => #e.vars).sum := by
  induction c with
  | nil => simp [toCNF]
  | cons e c ih =>
    rw [toCNF, length_disjCNF, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (CNF.length_parityOnEq_le e.vars e.rhs) ih

/-- **Soundness of `AffineCNF.toCNF`**: compiling an affine CNF formula preserves evaluation
pointwise without auxiliary variables. -/
@[simp] theorem AffineCNF.eval_toCNF [DecidableEq V] (φ : AffineCNF V) (σ : V → Bool) :
    φ.toCNF.eval σ = φ.eval σ := by
  rw [Bool.eq_iff_iff, toCNF, CNF.eval_flatMap_eq_true_iff, eval_eq_true_iff]
  simp only [AffineClause.eval_toCNF]

/-- Compiling an affine CNF formula to ordinary `CNF` preserves satisfiability. -/
theorem AffineCNF.satisfiable_toCNF_iff [DecidableEq V] (φ : AffineCNF V) :
    φ.toCNF.Satisfiable ↔ φ.Satisfiable := by
  simp [CNF.Satisfiable, Satisfiable]

/-- If every affine clause of `φ` has total equation support size at most `w`, then `φ.toCNF` is a
`w`-CNF. -/
theorem AffineCNF.isKCNF_toCNF [DecidableEq V] {φ : AffineCNF V} {w : ℕ}
    (hw : ∀ c ∈ φ, (c.map fun e => #e.vars).sum ≤ w) : φ.toCNF.IsKCNF w := by
  intro d hd
  obtain ⟨c, hc, hdc⟩ := List.mem_flatMap.mp hd
  rw [Clause.HasWidthLe, AffineClause.length_of_mem_toCNF hdc]
  exact hw c hc

/-- Explicit clause-count upper bound for `AffineCNF.toCNF`: at most the sum over clauses `c ∈ φ`
of `2 ^ (∑_{e ∈ c} #e.vars)`. -/
theorem AffineCNF.length_toCNF_le [DecidableEq V] (φ : AffineCNF V) :
    φ.toCNF.length ≤ (φ.map fun c => 2 ^ (c.map fun e => #e.vars).sum).sum := by
  rw [toCNF, List.length_flatMap]
  induction φ with
  | nil => simp
  | cons c φ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (AffineClause.length_toCNF_le c) ih

/-- Uniform clause-count upper bound when every affine clause of `φ` has total equation support
size at most `w`: `φ.toCNF` has at most `φ.length * 2 ^ w` clauses. -/
theorem AffineCNF.length_toCNF_le_mul_two_pow [DecidableEq V] {φ : AffineCNF V} {w : ℕ}
    (hw : ∀ c ∈ φ, (c.map fun e => #e.vars).sum ≤ w) :
    φ.toCNF.length ≤ φ.length * 2 ^ w := by
  refine (length_toCNF_le φ).trans ?_
  induction φ with
  | nil => simp
  | cons c φ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hc : 2 ^ (c.map fun e => #e.vars).sum ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide) (hw c List.mem_cons_self)
    have hφ := ih fun c' hc' => hw c' (List.mem_cons_of_mem _ hc')
    omega

end Cslib.Logic.PL
