/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.FirstOrder.Basic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Sort

/-!
# Krajíček–Pudlák–Takeuti (1991) KPT Witnessing and Universal Herbrand Theorem

This module formalizes the Krajíček–Pudlák–Takeuti (1991, Lemma 2; *Ann. Pure Appl. Logic*
52(1–2):143–153) Student–Teacher Witnessing Theorem, Herbrand's Theorem for arbitrary universal
first-order theories, interactive Student–Teacher protocol semantics, sharp round-count and
Herbrand-width hierarchy separations, abstract conditional single-term witnessing, and a concrete
finite 9-symbol, 16-axiom quantifier-free universal conditional-arithmetic base theory directly
atop Mathlib's canonical `FirstOrder.Language` and `CslibFrontier.Logics.FirstOrder.Basic`.

**Scope note on Part 5B (`condArithLang`, `condArithTheory`):** Part 5B is a finite 9-symbol,
16-axiom quantifier-free universal conditional-arithmetic base theory—*not* Cook's `PV` (1975) or
KPT's `PV₁` (1991). It omits Cobham's poly-time function symbols, induction on notation
(open/`PIND`/`LIND`), `Σ^b_1` bounded quantifiers, and any `MultiTapeTM` / `ComputableInPolyTime`
bridge; full `PV`/`PV₁` and `Σ^b_1` witnessing remain open.

## Main definitions

- `Cslib.Logic.FO.mvKptSubst`, `Cslib.Logic.FO.mvKptDisjunction`,
  `Cslib.Logic.FO.mvHerbrandDisjunction`: multi-variable KPT and Herbrand disjunction sentences.
- `Cslib.Logic.FO.kptSubst`, `Cslib.Logic.FO.kptDisjunction`,
  `Cslib.Logic.FO.herbrandDisjunction`: single-variable KPT and Herbrand disjunction sentences.
- `Cslib.Logic.FO.StudentTeacherStrategy`, `Cslib.Logic.FO.StudentTeacherStrategy.evalRound`,
  `Cslib.Logic.FO.StudentTeacherStrategy.winsIn`,
  `Cslib.Logic.FO.StudentTeacherStrategy.WinsOverTheory`: deterministic interactive Student
  strategies and winning conditions.
- `Cslib.Logic.FO.TeacherStrategy`, `Cslib.Logic.FO.SimpleTeacherStrategy`,
  `Cslib.Logic.FO.TeacherStrategy.IsHonest`, `Cslib.Logic.FO.PlayTranscript`,
  `Cslib.Logic.FO.playPrefix`, `Cslib.Logic.FO.playTranscript`: adaptive history-dependent
  Teacher strategies and inductive play transcripts.
- `Cslib.Logic.FO.chainLang`, `Cslib.Logic.FO.chainTheory`, `Cslib.Logic.FO.chainFormula`,
  `Cslib.Logic.FO.chainWinningStrategy`, `Cslib.Logic.FO.chainModelStructure`: unary-chain
  hierarchy family yielding a zero-axiom one-versus-two separation at one predicate.
- `Cslib.Logic.FO.orderLang`, `Cslib.Logic.FO.noChainTheory`, `Cslib.Logic.FO.minElemFormula`,
  `Cslib.Logic.FO.chainStrategy`: fixed-signature family separating every round count.
- `Cslib.Logic.FO.finConstLang`, `Cslib.Logic.FO.finConstTerm`,
  `Cslib.Logic.FO.finConstDistinctTheory`, `Cslib.Logic.FO.distinctFromAllFormula`: arbitrary-width
  Herbrand disjunction hierarchy family.
- `Cslib.Logic.FO.HasCaseSplit`, `Cslib.Logic.FO.HasBooleanCondBasis`,
  `Cslib.Logic.FO.HasBooleanCondBasis.toHasCaseSplit`: abstract conditional definition-by-cases
  interfaces for collapsing Herbrand disjunctions into single terms.
- `Cslib.Logic.FO.CondArithFunc`, `Cslib.Logic.FO.CondArithRel`,
  `Cslib.Logic.FO.condArithLang`, `Cslib.Logic.FO.condArithTheory`,
  `Cslib.Logic.FO.natCondArithStructure`, `Cslib.Logic.FO.condArithHasBooleanCondBasis`:
  finite 9-symbol, 16-axiom quantifier-free universal conditional-arithmetic base theory and its
  standard natural-number model (not Cook's PV or KPT's PV₁; omits Cobham poly-time symbols,
  induction on notation, bounded quantifiers, and any poly-time Turing-machine bridge).

## Main results

- `Cslib.Logic.FO.kpt_multivar_semantic_iff`, `Cslib.Logic.FO.kpt_multivar_iff`,
  `Cslib.Logic.FO.kpt_fin_iff`, `Cslib.Logic.FO.kpt_closed_exists_forall_iff`,
  `Cslib.Logic.FO.kpt_witnessing_iff`: bidirectional KPT Witnessing Theorems for arbitrary
  universal first-order theories.
- `Cslib.Logic.FO.herbrand_multivar_iff`, `Cslib.Logic.FO.herbrand_fin_iff`,
  `Cslib.Logic.FO.herbrand_universal_exists`, `Cslib.Logic.FO.herbrand_closeEx_iff`,
  `Cslib.Logic.FO.herbrand_guarded_universal_exists`: bidirectional Universal Herbrand Theorems.
- `Cslib.Logic.FO.winsIn_iff_realize_kptDisjunction`,
  `Cslib.Logic.FO.winsOverTheory_iff_kptDisjunction`,
  `Cslib.Logic.FO.kpt_student_teacher_witnessing_iff`,
  `Cslib.Logic.FO.winsIn_iff_forall_teacherStrategy`,
  `Cslib.Logic.FO.winsIn_iff_forall_simpleTeacherStrategy`,
  `Cslib.Logic.FO.winsIn_iff_forall_honest_teacherStrategy`: exact equivalence between KPT
  disjunctions, static adversaries, adaptive Teachers, and honest Teachers.
- `Cslib.Logic.FO.StudentTeacherStrategy.winsOverTheory_onLHom`,
  `Cslib.Logic.FO.StudentTeacherStrategy.winsIn_of_embedding_isQF`,
  `Cslib.Logic.FO.StudentTeacherStrategy.winsIn_iff_of_equiv`,
  `Cslib.Logic.FO.StudentTeacherStrategy.winsIn_append_sup`: functoriality, substructure
  inheritance, isomorphism invariance, and sequential strategy concatenation.
- `Cslib.Logic.FO.kpt_round_hierarchy_strict`, `Cslib.Logic.FO.kpt_one_vs_two_separation`,
  `Cslib.Logic.FO.kpt_strict_round_hierarchy`,
  `Cslib.Logic.FO.herbrand_finConst_width_separation`: sharp round-count and Herbrand-width
  separation theorems.
- `Cslib.Logic.FO.herbrand_multivar_single_term_iff`,
  `Cslib.Logic.FO.herbrand_single_term_iff`, `Cslib.Logic.FO.isUniversal_condArithTheory`,
  `Cslib.Logic.FO.natCondArithStructure_models_condArithTheory`,
  `Cslib.Logic.FO.condArith_multivar_single_term_witnessing_iff`,
  `Cslib.Logic.FO.condArith_single_term_witnessing_iff`: abstract and concrete
  conditional-arithmetic single-term witnessing theorems (for the quantifier-free 9-symbol,
  16-axiom fragment, not full Cook PV / KPT PV₁).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Logic.FO

open FirstOrder Language

/-! ## Section 1: Core Definitions and Realization Lemmas -/

/-- Multi-variable KPT substitution for round `i : Fin k`, mapping `(x : α, y : β, z : γ)` into
terms over `α ⊕ (Fin k × γ)`. -/
@[expose] def mvKptSubst {L : Language.{0, 0}} {α β γ : Type} {k : ℕ}
    (ts : ∀ i : Fin k, β → L.Term (α ⊕ (Fin i.val × γ))) (i : Fin k) :
    ((α ⊕ β) ⊕ γ) → L.Term (α ⊕ (Fin k × γ))
  | Sum.inl (Sum.inl a) => Term.var (Sum.inl a)
  | Sum.inl (Sum.inr b) =>
      Term.relabel
        (Sum.map id (fun p : Fin i.val × γ =>
          ((⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ : Fin k), p.snd)))
        (ts i b)
  | Sum.inr g => Term.var (Sum.inr (i, g))

/-- Multi-variable `k`-round KPT Herbrand disjunction sentence
`∀ (x : α → _) (z : Fin k × γ → _), ⋁_{i < k} φ(x, t_i(x, z₀, …, z_{i-1}), z_i)`. -/
@[expose] noncomputable def mvKptDisjunction {L : Language.{0, 0}} {α β γ : Type}
    [Finite α] [Finite γ]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) {k : ℕ}
    (ts : ∀ i : Fin k, β → L.Term (α ⊕ (Fin i.val × γ))) : L.Sentence :=
  closeAll (α ⊕ (Fin k × γ))
    (Formula.iSup fun i : Fin k => φ.subst (mvKptSubst ts i))

/-- Multi-variable Herbrand disjunction sentence `∀ (x : α → _), ⋁_{i < k} φ(x, t_i(x))`. -/
@[expose] noncomputable def mvHerbrandDisjunction {L : Language.{0, 0}} {α β : Type} [Finite α]
    (φ : L.Formula (α ⊕ β)) {k : ℕ} (ts : Fin k → β → L.Term α) : L.Sentence :=
  closeAll α (Formula.iSup fun i : Fin k => φ.subst (Sum.elim Term.var (ts i)))

/-- Single-variable KPT substitution for round `i : Fin k`, mapping
`x ↦ x`, `y ↦ t_i(x, z₀, …, z_{i-1})`, and `z ↦ z_i`. -/
@[expose] def kptSubst {L : Language.{0, 0}} {k : ℕ}
    (ts : ∀ i : Fin k, L.Term (Unit ⊕ Fin i.val)) (i : Fin k) :
    ((Unit ⊕ Unit) ⊕ Unit) → L.Term (Unit ⊕ Fin k)
  | Sum.inl (Sum.inl ()) => Term.var (Sum.inl ())
  | Sum.inl (Sum.inr ()) =>
      Term.relabel
        (Sum.map id (fun j : Fin i.val => (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin k)))
        (ts i)
  | Sum.inr () => Term.var (Sum.inr i)

/-- Single-variable `k`-round KPT Herbrand disjunction sentence
`∀ x z₀ … z_{k-1}, ⋁_{i < k} φ(x, t_i(x, z₀, …, z_{i-1}), z_i)`. -/
@[expose] noncomputable def kptDisjunction {L : Language.{0, 0}}
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) {k : ℕ}
    (ts : ∀ i : Fin k, L.Term (Unit ⊕ Fin i.val)) : L.Sentence :=
  closeAll (Unit ⊕ Fin k) (Formula.iSup fun i : Fin k => φ.subst (kptSubst ts i))

/-- Single-variable Herbrand disjunction sentence `∀ x, ⋁_{i < k} φ(x, t_i(x))`. -/
@[expose] noncomputable def herbrandDisjunction {L : Language.{0, 0}}
    (φ : L.Formula (Unit ⊕ Unit)) {k : ℕ} (ts : Fin k → L.Term Unit) : L.Sentence :=
  closeAll Unit
    (Formula.iSup fun i : Fin k =>
      φ.subst (Sum.elim (fun _ => Term.var ()) (fun _ => ts i)))

private lemma isUniversal_alls {L : Language.{0, 0}} {α : Type} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsUniversal → φ.alls.IsUniversal
  | 0, _, h => h
  | _ + 1, φ, h => isUniversal_alls (φ := φ.all) h.all

/-- The universal closure `closeAll V φ` of any quantifier-free formula `φ` is a universal
sentence. -/
theorem isUniversal_closeAll {L : Language.{0, 0}} (V : Type) [Finite V]
    {φ : L.Formula V} (hφ : φ.IsQF) : (closeAll V φ).IsUniversal := by
  unfold closeAll Formula.iAlls
  exact isUniversal_alls ((hφ.relabel _).relabel _).isUniversal

/-- Term substitution preserves `BoundedFormula.IsQF`. -/
theorem isQF_subst {L : Language.{0, 0}} {α β : Type} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (f : α → L.Term β) :
    (φ.subst f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ => exact BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.equal _ _)
    | rel R ts => exact BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel R _)
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

/-- Realization of `∀ (x : α → _) ∃ (y : β → _) ∀ (z : γ → _), φ(x, y, z)`. -/
theorem realize_mvForallExistsForall {L : Language.{0, 0}} {α β γ M : Type}
    [Finite α] [Finite β] [Finite γ] [L.Structure M]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) :
    M ⊨ closeAll α (Formula.iExs β (Formula.iAlls γ φ)) ↔
      ∀ (x : α → M), ∃ (y : β → M), ∀ (z : γ → M),
        φ.Realize (Sum.elim (Sum.elim x y) z) := by
  rw [realize_closeAll]
  constructor
  · intro h x
    rcases Formula.realize_iExs.mp (h x) with ⟨y, hy⟩
    exact ⟨y, fun z => Formula.realize_iAlls.mp hy z⟩
  · intro h x
    rw [Formula.realize_iExs]
    rcases h x with ⟨y, hy⟩
    exact ⟨y, Formula.realize_iAlls.mpr hy⟩

/-- Realization of `mvKptDisjunction φ ts` in any `L`-structure `M`. -/
theorem realize_mvKptDisjunction {L : Language.{0, 0}} {α β γ M : Type}
    [Finite α] [Finite γ] [L.Structure M]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) {k : ℕ}
    (ts : ∀ i : Fin k, β → L.Term (α ⊕ (Fin i.val × γ))) :
    M ⊨ mvKptDisjunction φ ts ↔
      ∀ (x : α → M) (zs : Fin k → γ → M), ∃ i : Fin k,
        φ.Realize (Sum.elim
          (Sum.elim x (fun b => (ts i b).realize
            (Sum.elim x (fun p => zs ⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ p.snd))))
          (zs i)) := by
  unfold mvKptDisjunction
  rw [realize_closeAll]
  constructor
  · intro h x zs
    rcases Formula.realize_iSup.mp (h (Sum.elim x (fun p => zs p.fst p.snd))) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [Formula.Realize, BoundedFormula.realize_subst] at hi
    have hfun : (fun a : (α ⊕ β) ⊕ γ =>
        Term.realize (Sum.elim x (fun p : Fin k × γ => zs p.fst p.snd)) (mvKptSubst ts i a)) =
        Sum.elim
          (Sum.elim x (fun b => (ts i b).realize
            (Sum.elim x (fun p => zs ⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ p.snd))))
          (zs i) := by
      funext a
      rcases a with (a0 | b) | g
      · rfl
      · simp only [mvKptSubst, Term.realize_relabel, Sum.elim_inl, Sum.elim_inr]
        congr 1
        funext p
        rcases p with a1 | ⟨j, g1⟩ <;> rfl
      · rfl
    rwa [hfun] at hi
  · intro h v
    rw [Formula.realize_iSup]
    rcases h (fun a => v (Sum.inl a)) (fun i g => v (Sum.inr (i, g))) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [Formula.Realize, BoundedFormula.realize_subst]
    have hfun : (fun a : (α ⊕ β) ⊕ γ => Term.realize v (mvKptSubst ts i a)) =
        Sum.elim
          (Sum.elim (fun a => v (Sum.inl a))
            (fun b => (ts i b).realize
              (Sum.elim (fun a => v (Sum.inl a))
                (fun p => v (Sum.inr (⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩, p.snd))))))
          (fun g => v (Sum.inr (i, g))) := by
      funext a
      rcases a with (a0 | b) | g
      · rfl
      · simp only [mvKptSubst, Term.realize_relabel, Sum.elim_inl, Sum.elim_inr]
        congr 1
        funext p
        rcases p with a1 | ⟨j, g1⟩ <;> rfl
      · rfl
    rw [hfun]
    exact hi

/-- Realization of `mvHerbrandDisjunction φ ts` in any `L`-structure `M`. -/
theorem realize_mvHerbrandDisjunction {L : Language.{0, 0}} {α β M : Type}
    [Finite α] [L.Structure M]
    (φ : L.Formula (α ⊕ β)) {k : ℕ} (ts : Fin k → β → L.Term α) :
    M ⊨ mvHerbrandDisjunction φ ts ↔
      ∀ (x : α → M), ∃ i : Fin k, φ.Realize (Sum.elim x (fun b => (ts i b).realize x)) := by
  unfold mvHerbrandDisjunction
  rw [realize_closeAll]
  constructor
  · intro h x
    rcases Formula.realize_iSup.mp (h x) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [Formula.Realize, BoundedFormula.realize_subst] at hi
    have hfun : (fun a : α ⊕ β => Term.realize x (Sum.elim Term.var (ts i) a)) =
        Sum.elim x (fun b => (ts i b).realize x) := by
      funext a
      rcases a with a0 | b <;> rfl
    rwa [hfun] at hi
  · intro h x
    rw [Formula.realize_iSup]
    rcases h x with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [Formula.Realize, BoundedFormula.realize_subst]
    have hfun : (fun a : α ⊕ β => Term.realize x (Sum.elim Term.var (ts i) a)) =
        Sum.elim x (fun b => (ts i b).realize x) := by
      funext a
      rcases a with a0 | b <;> rfl
    rw [hfun]
    exact hi

/-- Realization of single-variable `kptDisjunction φ ts` in any `L`-structure `M`. -/
theorem realize_kptDisjunction {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) {k : ℕ}
    (ts : ∀ i : Fin k, L.Term (Unit ⊕ Fin i.val)) :
    M ⊨ kptDisjunction φ ts ↔
      ∀ (x : M) (zs : Fin k → M), ∃ i : Fin k,
        φ.Realize (Sum.elim
          (Sum.elim (fun _ => x)
            (fun _ => (ts i).realize
              (Sum.elim (fun _ => x) (fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩))))
          (fun _ => zs i)) := by
  unfold kptDisjunction
  rw [realize_closeAll]
  constructor
  · intro h x zs
    rcases Formula.realize_iSup.mp (h (Sum.elim (fun _ => x) zs)) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [Formula.Realize, BoundedFormula.realize_subst] at hi
    have hfun : (fun a : (Unit ⊕ Unit) ⊕ Unit =>
        Term.realize (Sum.elim (fun _ => x) zs) (kptSubst ts i a)) =
        Sum.elim
          (Sum.elim (fun _ => x)
            (fun _ => (ts i).realize
              (Sum.elim (fun _ => x) (fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩))))
          (fun _ => zs i) := by
      funext a
      rcases a with (⟨⟩ | ⟨⟩) | ⟨⟩
      · rfl
      · simp only [kptSubst, Term.realize_relabel, Sum.elim_inl, Sum.elim_inr]
        congr 1
        funext p
        rcases p with ⟨⟩ | j <;> rfl
      · rfl
    rwa [hfun] at hi
  · intro h v
    rw [Formula.realize_iSup]
    rcases h (v (Sum.inl ())) (fun i => v (Sum.inr i)) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [Formula.Realize, BoundedFormula.realize_subst]
    have hfun : (fun a : (Unit ⊕ Unit) ⊕ Unit => Term.realize v (kptSubst ts i a)) =
        Sum.elim
          (Sum.elim (fun _ => v (Sum.inl ()))
            (fun _ => (ts i).realize
              (Sum.elim (fun _ => v (Sum.inl ()))
                (fun j : Fin i.val => v (Sum.inr ⟨j.val, lt_trans j.isLt i.isLt⟩)))))
          (fun _ => v (Sum.inr i)) := by
      funext a
      rcases a with (⟨⟩ | ⟨⟩) | ⟨⟩
      · rfl
      · simp only [kptSubst, Term.realize_relabel, Sum.elim_inl, Sum.elim_inr]
        congr 1
        funext p
        rcases p with ⟨⟩ | j <;> rfl
      · rfl
    rw [hfun]
    exact hi

/-- Realization of single-variable `herbrandDisjunction φ ts` in any `L`-structure `M`. -/
theorem realize_herbrandDisjunction {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (φ : L.Formula (Unit ⊕ Unit)) {k : ℕ} (ts : Fin k → L.Term Unit) :
    M ⊨ herbrandDisjunction φ ts ↔
      ∀ x : M, ∃ i : Fin k,
        φ.Realize (Sum.elim (fun _ => x) (fun _ => (ts i).realize (fun _ => x))) := by
  unfold herbrandDisjunction
  rw [realize_closeAll]
  constructor
  · intro h x
    rcases Formula.realize_iSup.mp (h (fun _ => x)) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [Formula.Realize, BoundedFormula.realize_subst] at hi
    have hfun : (fun a : Unit ⊕ Unit =>
        Term.realize (fun _ => x) (Sum.elim (fun _ => Term.var ()) (fun _ => ts i) a)) =
        Sum.elim (fun _ => x) (fun _ => (ts i).realize (fun _ => x)) := by
      funext a
      rcases a with ⟨⟩ | ⟨⟩ <;> rfl
    rwa [hfun] at hi
  · intro h v
    rw [Formula.realize_iSup]
    rcases h (v ()) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [Formula.Realize, BoundedFormula.realize_subst]
    have hv : v = fun _ : Unit => v () := by
      funext u
      cases u
      rfl
    have hfun : (fun a : Unit ⊕ Unit =>
        Term.realize v (Sum.elim (fun _ => Term.var ()) (fun _ => ts i) a)) =
        Sum.elim (fun _ => v ()) (fun _ => (ts i).realize (fun _ => v ())) := by
      funext a
      rcases a with ⟨⟩ | ⟨⟩
      · rfl
      · change (ts i).realize v = (ts i).realize (fun _ => v ())
        rw [← hv]
    rw [hfun]
    exact hi

/-! ## Section 2: Unified Multi-Variable and Single-Variable KPT & Universal Herbrand Theorems -/

private def MVCum (L : Language.{0, 0}) (α β γ : Type) : ℕ → Type
  | 0 => α
  | n + 1 => MVCum L α β γ n ⊕ ((β → L.Term (MVCum L α β γ n)) × γ)

private abbrev MVProposal (L : Language.{0, 0}) (α β γ : Type) : Type :=
  Σ n : ℕ, (β → L.Term (MVCum L α β γ n))

private abbrev MVConst (L : Language.{0, 0}) (α β γ : Type) : Type :=
  α ⊕ (MVProposal L α β γ × γ)

private def mvkptCumToConst {L : Language.{0, 0}} {α β γ : Type} :
    ∀ {n : ℕ}, MVCum L α β γ n → MVConst L α β γ
  | 0, a => Sum.inl a
  | _ + 1, Sum.inl x => mvkptCumToConst x
  | n + 1, Sum.inr pg => Sum.inr (⟨n, pg.fst⟩, pg.snd)

private def mvkptConstStage {L : Language.{0, 0}} {α β γ : Type} :
    MVConst L α β γ → ℕ
  | Sum.inl _ => 0
  | Sum.inr (p, _) => p.fst + 1

private lemma mvkpt_cumToConst_stage_le {L : Language.{0, 0}} {α β γ : Type} :
    ∀ {n : ℕ} (x : MVCum L α β γ n), mvkptConstStage (mvkptCumToConst x) ≤ n
  | 0, _ => le_refl 0
  | _ + 1, Sum.inl x => Nat.le_succ_of_le (mvkpt_cumToConst_stage_le x)
  | n + 1, Sum.inr _ => le_refl (n + 1)

private def mvkptLiftCumAdd {L : Language.{0, 0}} {α β γ : Type} (k : ℕ) :
    ∀ (d : ℕ), MVCum L α β γ k → MVCum L α β γ (k + d)
  | 0, x => x
  | d + 1, x => Sum.inl (mvkptLiftCumAdd k d x)

private lemma mvkpt_cumToConst_liftCumAdd {L : Language.{0, 0}} {α β γ : Type} (k : ℕ) :
    ∀ (d : ℕ) (x : MVCum L α β γ k),
      mvkptCumToConst (mvkptLiftCumAdd k d x) = mvkptCumToConst x
  | 0, _ => rfl
  | d + 1, x => mvkpt_cumToConst_liftCumAdd k d x

private lemma mvkpt_cumToConst_cast {L : Language.{0, 0}} {α β γ : Type} {a b : ℕ}
    (h : a = b) (x : MVCum L α β γ a) :
    mvkptCumToConst (cast (congrArg (MVCum L α β γ) h) x) = mvkptCumToConst x := by
  subst h
  rfl

private def mvkptConstToBaseCum {L : Language.{0, 0}} {α β γ : Type} :
    (c : MVConst L α β γ) → MVCum L α β γ (mvkptConstStage c)
  | Sum.inl a => a
  | Sum.inr (⟨_, f⟩, g) => Sum.inr (f, g)

private lemma mvkpt_cumToConst_base {L : Language.{0, 0}} {α β γ : Type}
    (c : MVConst L α β γ) :
    mvkptCumToConst (mvkptConstToBaseCum c) = c := by
  rcases c with a | ⟨⟨n, f⟩, g⟩ <;> rfl

private def mvkptConstToCum {L : Language.{0, 0}} {α β γ : Type} (M : ℕ)
    (c : MVConst L α β γ) (hc : mvkptConstStage c ≤ M) : MVCum L α β γ M :=
  cast (congrArg (MVCum L α β γ) (Nat.add_sub_cancel' hc))
    (mvkptLiftCumAdd (mvkptConstStage c) (M - mvkptConstStage c) (mvkptConstToBaseCum c))

private lemma mvkpt_cumToConst_constToCum {L : Language.{0, 0}} {α β γ : Type} (M : ℕ)
    (c : MVConst L α β γ) (hc : mvkptConstStage c ≤ M) :
    mvkptCumToConst (mvkptConstToCum M c hc) = c := by
  unfold mvkptConstToCum
  rw [mvkpt_cumToConst_cast (Nat.add_sub_cancel' hc), mvkpt_cumToConst_liftCumAdd,
    mvkpt_cumToConst_base]

private def mvkptPropTerm {L : Language.{0, 0}} {α β γ : Type}
    (p : MVProposal L α β γ) (b : β) : L.Term (MVConst L α β γ) :=
  (p.snd b).relabel mvkptCumToConst

private lemma mvkpt_mem_varFinset_relabel {L : Language.{0, 0}} {δ ε : Type}
    [DecidableEq ε] (g : δ → ε) (t : L.Term δ) (e : ε)
    (he : e ∈ (t.relabel g).varFinset) : ∃ d : δ, g d = e := by
  induction t with
  | var d =>
    simp only [Term.relabel, Term.varFinset, Finset.mem_singleton] at he
    exact ⟨d, he.symm⟩
  | func f ts ih =>
    simp only [Term.relabel, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at he
    rcases he with ⟨i, hi⟩
    exact ih i hi

private def mvkptConstProp {L : Language.{0, 0}} {α β γ : Type} :
    MVConst L α β γ → Finset (MVProposal L α β γ)
  | Sum.inl _ => ∅
  | Sum.inr (q, _) => {q}

private noncomputable def mvkptPropDeps {L : Language.{0, 0}} {α β γ : Type}
    [Fintype β] [DecidableEq (MVConst L α β γ)] [DecidableEq (MVProposal L α β γ)]
    (p : MVProposal L α β γ) : Finset (MVProposal L α β γ) :=
  Finset.univ.biUnion (fun b : β => (mvkptPropTerm p b).varFinset.biUnion mvkptConstProp)

private lemma mvkpt_propDeps_stage_lt {L : Language.{0, 0}} {α β γ : Type}
    [Fintype β] [DecidableEq (MVConst L α β γ)] [DecidableEq (MVProposal L α β γ)]
    {p q : MVProposal L α β γ} (hq : q ∈ mvkptPropDeps p) : q.fst < p.fst := by
  rcases Finset.mem_biUnion.mp hq with ⟨b, _, hqb⟩
  rcases Finset.mem_biUnion.mp hqb with ⟨c, hcb, hqc⟩
  rcases c with a | ⟨r, g⟩
  · simp only [mvkptConstProp, Finset.notMem_empty] at hqc
  · simp only [mvkptConstProp, Finset.mem_singleton] at hqc
    subst hqc
    rcases mvkpt_mem_varFinset_relabel mvkptCumToConst (p.snd b) (Sum.inr (q, g)) hcb with
      ⟨x, hx⟩
    have hle := mvkpt_cumToConst_stage_le x
    rw [hx] at hle
    exact Nat.lt_of_succ_le hle

private noncomputable def mvkptCloseStep {L : Language.{0, 0}} {α β γ : Type}
    [Fintype β] [DecidableEq (MVConst L α β γ)] [DecidableEq (MVProposal L α β γ)]
    (S : Finset (MVProposal L α β γ)) : Finset (MVProposal L α β γ) :=
  S ∪ S.biUnion mvkptPropDeps

private lemma mvkpt_subset_closeStep_iterate {L : Language.{0, 0}} {α β γ : Type}
    [Fintype β] [DecidableEq (MVConst L α β γ)] [DecidableEq (MVProposal L α β γ)]
    (S : Finset (MVProposal L α β γ)) : ∀ r : ℕ, S ⊆ mvkptCloseStep^[r] S
  | 0 => Finset.Subset.refl S
  | r + 1 => by
    rw [Function.iterate_succ_apply']
    exact (mvkpt_subset_closeStep_iterate S r).trans Finset.subset_union_left

private lemma mvkpt_closeStep_stage_bound {L : Language.{0, 0}} {α β γ : Type}
    [Fintype β] [DecidableEq (MVConst L α β γ)] [DecidableEq (MVProposal L α β γ)]
    (S : Finset (MVProposal L α β γ)) :
    ∀ (r : ℕ) (p : MVProposal L α β γ),
      p ∈ mvkptCloseStep^[r + 1] S → p ∉ mvkptCloseStep^[r] S →
      p.fst + r + 1 ≤ S.sup Sigma.fst
  | 0, p, hp1, hp0 => by
    simp only [Function.iterate_zero, id_eq] at hp1 hp0
    rcases Finset.mem_union.mp hp1 with h | h
    · exact absurd h hp0
    · rcases Finset.mem_biUnion.mp h with ⟨a, haS, hpa⟩
      have hlt : p.fst < a.fst := mvkpt_propDeps_stage_lt hpa
      have hle : a.fst ≤ S.sup Sigma.fst := Finset.le_sup (f := Sigma.fst) haS
      omega
  | r + 1, p, hp1, hp0 => by
    rw [Function.iterate_succ_apply'] at hp1
    rcases Finset.mem_union.mp hp1 with h | h
    · exact absurd h hp0
    · rcases Finset.mem_biUnion.mp h with ⟨a, ha1, hpa⟩
      have ha0 : a ∉ mvkptCloseStep^[r] S := by
        intro hmem
        apply hp0
        rw [Function.iterate_succ_apply']
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, hmem, hpa⟩)
      have ih := mvkpt_closeStep_stage_bound S r a ha1 ha0
      have hlt : p.fst < a.fst := mvkpt_propDeps_stage_lt hpa
      omega

private lemma mvkpt_closeStep_closed {L : Language.{0, 0}} {α β γ : Type}
    [Fintype β] [DecidableEq (MVConst L α β γ)] [DecidableEq (MVProposal L α β γ)]
    (S : Finset (MVProposal L α β γ)) {p q : MVProposal L α β γ}
    (hp : p ∈ mvkptCloseStep^[S.sup Sigma.fst] S) (hq : q ∈ mvkptPropDeps p) :
    q ∈ mvkptCloseStep^[S.sup Sigma.fst] S := by
  by_contra hnot
  have hq1 : q ∈ mvkptCloseStep^[S.sup Sigma.fst + 1] S := by
    rw [Function.iterate_succ_apply']
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hq⟩)
  have hbd := mvkpt_closeStep_stage_bound S (S.sup Sigma.fst) q hq1 hnot
  omega

private def mvkptConstTerm {L : Language.{0, 0}} {α β γ : Type}
    (t : L.Term (MVConst L α β γ)) : L[[MVConst L α β γ]].Term Empty :=
  ((L.lhomWithConstants (MVConst L α β γ)).onTerm t).subst (fun c => (L.con c).term)

private lemma mvkpt_realize_constTerm {L : Language.{0, 0}} {α β γ : Type} {M : Type}
    [L.Structure M] [L[[MVConst L α β γ]].Structure M]
    [(L.lhomWithConstants (MVConst L α β γ)).IsExpansionOn M]
    (t : L.Term (MVConst L α β γ)) (v : Empty → M) :
    (mvkptConstTerm t).realize v = t.realize (fun c => (L.con c : M)) := by
  unfold mvkptConstTerm
  rw [Term.realize_subst]
  have h1 : (fun c : MVConst L α β γ => Term.realize v (L.con c).term) =
      (fun c => (L.con c : M)) := by
    funext c
    exact Term.realize_constants
  rw [h1]
  exact LHom.realize_onTerm (L.lhomWithConstants (MVConst L α β γ)) t (fun c => (L.con c : M))

private def mvkptInstSent {L : Language.{0, 0}} {α β γ : Type}
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) (p : MVProposal L α β γ) :
    L[[MVConst L α β γ]].Sentence :=
  ((L.lhomWithConstants (MVConst L α β γ)).onFormula φ).subst
    (Sum.elim
      (Sum.elim (fun a : α => mvkptConstTerm (Term.var (Sum.inl a)))
        (fun b : β => mvkptConstTerm (mvkptPropTerm p b)))
      (fun g : γ => mvkptConstTerm (Term.var (Sum.inr (p, g)))))

private lemma mvkpt_realize_instSent {L : Language.{0, 0}} {α β γ : Type} {M : Type}
    [L.Structure M] [L[[MVConst L α β γ]].Structure M]
    [(L.lhomWithConstants (MVConst L α β γ)).IsExpansionOn M]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) (p : MVProposal L α β γ) :
    M ⊨ mvkptInstSent φ p ↔
      φ.Realize (Sum.elim
        (Sum.elim (fun a : α => (L.con (Sum.inl a : MVConst L α β γ) : M))
          (fun b : β => (mvkptPropTerm p b).realize (fun c => (L.con c : M))))
        (fun g : γ => (L.con (Sum.inr (p, g) : MVConst L α β γ) : M))) := by
  unfold Sentence.Realize mvkptInstSent
  rw [Formula.Realize, BoundedFormula.realize_subst]
  have hfun :
      (fun a : (α ⊕ β) ⊕ γ =>
        Term.realize (default : Empty → M)
          (Sum.elim
            (Sum.elim (fun a0 : α => mvkptConstTerm (Term.var (Sum.inl a0)))
              (fun b : β => mvkptConstTerm (mvkptPropTerm p b)))
            (fun g : γ => mvkptConstTerm (Term.var (Sum.inr (p, g)))) a)) =
      Sum.elim
        (Sum.elim (fun a0 : α => (L.con (Sum.inl a0 : MVConst L α β γ) : M))
          (fun b : β => (mvkptPropTerm p b).realize (fun c => (L.con c : M))))
        (fun g : γ => (L.con (Sum.inr (p, g) : MVConst L α β γ) : M)) := by
    funext a
    rcases a with (a0 | b) | g
    · exact mvkpt_realize_constTerm (Term.var (Sum.inl a0)) _
    · exact mvkpt_realize_constTerm (mvkptPropTerm p b) _
    · exact mvkpt_realize_constTerm (Term.var (Sum.inr (p, g))) _
  rw [hfun]
  exact LHom.realize_onFormula (L.lhomWithConstants (MVConst L α β γ)) φ

private def mvkptWitnessAxiom {L : Language.{0, 0}} {α β γ : Type}
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) (p : MVProposal L α β γ) :
    L[[MVConst L α β γ]].Sentence :=
  (mvkptInstSent φ p).not

private def mvkptExtendedTheory {L : Language.{0, 0}} {α β γ : Type}
    (T : L.Theory) (φ : L.Formula ((α ⊕ β) ⊕ γ)) : L[[MVConst L α β γ]].Theory :=
  (L.lhomWithConstants (MVConst L α β γ)).onTheory T ∪
    Set.range (fun p : MVProposal L α β γ => mvkptWitnessAxiom φ p)

private lemma mvkpt_extendedTheory_unsat
    (L : Language.{0, 0}) {α β γ : Type} [Finite β]
    (hTerm : Nonempty (L.Term α))
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) (hφ : φ.IsQF)
    (hAll : ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M), ∃ y : β → M, ∀ z : γ → M,
      φ.Realize (Sum.elim (Sum.elim x y) z)) :
    ¬ (mvkptExtendedTheory T φ).IsSatisfiable := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  rintro ⟨M⟩
  let _ : L.Structure M := (L.lhomWithConstants (MVConst L α β γ)).reduct M
  have _ : (L.lhomWithConstants (MVConst L α β γ)).IsExpansionOn M :=
    LHom.isExpansionOn_reduct (L.lhomWithConstants (MVConst L α β γ)) M
  have hMext : (M : Type) ⊨ mvkptExtendedTheory T φ := M.is_model
  have hMonT : (M : Type) ⊨ (L.lhomWithConstants (MVConst L α β γ)).onTheory T :=
    Theory.Model.mono hMext Set.subset_union_left
  have _ : (M : Type) ⊨ T :=
    (LHom.onTheory_model (L.lhomWithConstants (MVConst L α β γ)) T).mp hMonT
  let cVal : MVConst L α β γ → M := fun c => (L.con c : M)
  let S : L.Substructure M := Substructure.closure L (Set.range cVal)
  have hSnonempty : Nonempty S := by
    let t0 : L.Term α := Classical.choice hTerm
    let t0' : L.Term ↥(Set.range cVal) :=
      t0.relabel (fun a => ⟨cVal (Sum.inl a), ⟨Sum.inl a, rfl⟩⟩)
    have hmem : t0'.realize Subtype.val ∈ S :=
      (Substructure.mem_closure_iff_exists_term (L := L) (s := Set.range cVal)).mpr ⟨t0', rfl⟩
    exact ⟨⟨t0'.realize Subtype.val, hmem⟩⟩
  have _ : (S : Type) ⊨ T := Theory.IsUniversal.models_of_embedding S.subtype
  let MS : T.ModelType.{0, 0, 0} := Theory.ModelType.of T S
  let xS : α → S := fun a => ⟨cVal (Sum.inl a), Substructure.subset_closure ⟨Sum.inl a, rfl⟩⟩
  rcases hAll MS xS with ⟨yS, hyS⟩
  let yElem : β → S := yS
  have hyTermEx : ∀ b : β, ∃ t : L.Term (MVConst L α β γ), t.realize cVal = (yElem b).val := by
    intro b
    have hyMem : (yElem b).val ∈ Substructure.closure L (Set.range cVal) := (yElem b).property
    rcases (Substructure.mem_closure_iff_exists_term (L := L) (s := Set.range cVal)).mp hyMem with
      ⟨t0, ht0⟩
    refine ⟨t0.relabel (fun a => Classical.choose a.property), ?_⟩
    rw [Term.realize_relabel]
    have hcomp : cVal ∘ (fun a : ↥(Set.range cVal) => Classical.choose a.property) =
        Subtype.val := by
      funext a
      exact Classical.choose_spec a.property
    rw [hcomp]
    exact ht0
  let tFam : β → L.Term (MVConst L α β γ) := fun b => Classical.choose (hyTermEx b)
  have htFamVal : ∀ b : β, (tFam b).realize cVal = (yElem b).val :=
    fun b => Classical.choose_spec (hyTermEx b)
  let allVars : Finset (MVConst L α β γ) := Finset.univ.biUnion (fun b : β => (tFam b).varFinset)
  let Mmax : ℕ := allVars.sup mvkptConstStage
  let fNew : β → L.Term (MVCum L α β γ Mmax) := fun b =>
    (tFam b).restrictVar (fun c =>
      have hcMem : c.val ∈ allVars := Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, c.property⟩
      mvkptConstToCum Mmax c.val (Finset.le_sup (f := mvkptConstStage) hcMem))
  let pNew : MVProposal L α β γ := ⟨Mmax, fNew⟩
  have hpNewTerm : ∀ b : β, (mvkptPropTerm pNew b).realize cVal = (yElem b).val := by
    intro b
    change ((fNew b).relabel mvkptCumToConst).realize cVal = (yElem b).val
    rw [Term.realize_relabel]
    have hres : (fNew b).realize (cVal ∘ mvkptCumToConst) = (tFam b).realize cVal :=
      Term.realize_restrictVar cVal (fun c => by
        change cVal (mvkptCumToConst (mvkptConstToCum Mmax c.val _)) = cVal c.val
        rw [mvkpt_cumToConst_constToCum])
    rw [hres, htFamVal b]
  let zS : γ → S := fun g =>
    ⟨cVal (Sum.inr (pNew, g)), Substructure.subset_closure ⟨Sum.inr (pNew, g), rfl⟩⟩
  have hphiS : φ.Realize (Sum.elim (Sum.elim xS yElem) zS) := hyS zS
  have hphiM : φ.Realize
      (Sum.elim (Sum.elim (fun a => cVal (Sum.inl a)) (fun b => (yElem b).val))
        (fun g => cVal (Sum.inr (pNew, g)))) := by
    have hemb := (hφ.realize_embedding S.subtype
      (v := Sum.elim (Sum.elim xS yElem) zS) (xs := Fin.elim0)).mpr hphiS
    have hv : (S.subtype ∘ Sum.elim (Sum.elim xS yElem) zS) =
        Sum.elim (Sum.elim (fun a => cVal (Sum.inl a)) (fun b => (yElem b).val))
          (fun g => cVal (Sum.inr (pNew, g))) := by
      funext a
      rcases a with (a0 | b) | g <;> rfl
    have hxs : (S.subtype ∘ Fin.elim0) = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    rw [hv, hxs] at hemb
    exact hemb
  have hAxMem : mvkptWitnessAxiom φ pNew ∈ mvkptExtendedTheory T φ :=
    Set.mem_union_right _ ⟨pNew, rfl⟩
  have hAxSat : (M : Type) ⊨ mvkptWitnessAxiom φ pNew :=
    (Theory.model_iff (mvkptExtendedTheory T φ)).mp hMext _ hAxMem
  have hNotInst : ¬ ((M : Type) ⊨ mvkptInstSent φ pNew) :=
    (Sentence.realize_not M).mp hAxSat
  apply hNotInst
  rw [mvkpt_realize_instSent]
  have hfun : Sum.elim
      (Sum.elim (fun a : α => (L.con (Sum.inl a : MVConst L α β γ) : M))
        (fun b : β => (mvkptPropTerm pNew b).realize (fun c => (L.con c : M))))
      (fun g : γ => (L.con (Sum.inr (pNew, g) : MVConst L α β γ) : M)) =
      Sum.elim (Sum.elim (fun a => cVal (Sum.inl a)) (fun b => (yElem b).val))
        (fun g => cVal (Sum.inr (pNew, g))) := by
    funext a
    rcases a with (a0 | b) | g
    · rfl
    · exact hpNewTerm b
    · rfl
  rw [hfun]
  exact hphiM

private lemma mvkpt_semantic_forward
    (L : Language.{0, 0}) {α β γ : Type} [Finite β]
    (hTerm : Nonempty (L.Term α))
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) (hφ : φ.IsQF)
    (hAll : ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M), ∃ y : β → M, ∀ z : γ → M,
      φ.Realize (Sum.elim (Sum.elim x y) z)) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (ts : ∀ i : Fin k, β → L.Term (α ⊕ (Fin i.val × γ))),
      ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M) (zs : Fin k → γ → M),
        ∃ i : Fin k,
          φ.Realize (Sum.elim
            (Sum.elim x (fun b => (ts i b).realize
              (Sum.elim x (fun p => zs ⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ p.snd))))
            (zs i)) := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  have hUnsat : ¬ (mvkptExtendedTheory T φ).IsSatisfiable :=
    mvkpt_extendedTheory_unsat L hTerm T φ hφ hAll
  have hNotFinSat : ¬ (mvkptExtendedTheory T φ).IsFinitelySatisfiable :=
    fun h => hUnsat
      ((Theory.isSatisfiable_iff_isFinitelySatisfiable (T := mvkptExtendedTheory T φ)).mpr h)
  unfold Theory.IsFinitelySatisfiable at hNotFinSat
  push Not at hNotFinSat
  rcases hNotFinSat with ⟨T0, hT0sub, hT0unsat⟩
  let T0wit : Finset L[[MVConst L α β γ]].Sentence :=
    T0.filter (fun ψ => ψ ∉ (L.lhomWithConstants (MVConst L α β γ)).onTheory T)
  have hT0wit_ex : ∀ ψ ∈ T0wit, ∃ p : MVProposal L α β γ, mvkptWitnessAxiom φ p = ψ := by
    intro ψ hψ
    rcases Finset.mem_filter.mp hψ with ⟨hψT0, hψNotT⟩
    rcases hT0sub hψT0 with hInT | hInR
    · exact absurd hInT hψNotT
    · exact hInR
  let F0 : Finset (MVProposal L α β γ) :=
    T0wit.attach.image (fun s => Classical.choose (hT0wit_ex s.val s.property))
  let defaultProp : MVProposal L α β γ := ⟨0, fun _ : β => Classical.choice hTerm⟩
  let S0 : Finset (MVProposal L α β γ) := insert defaultProp F0
  let G : Finset (MVProposal L α β γ) := mvkptCloseStep^[S0.sup Sigma.fst] S0
  let l : List (MVProposal L α β γ) := G.toList.mergeSort (fun a b => decide (a.fst ≤ b.fst))
  have hlPerm : l.Perm G.toList := List.mergeSort_perm G.toList _
  have hlNodup : l.Nodup := hlPerm.nodup_iff.mpr G.nodup_toList
  have hlMem : ∀ p : MVProposal L α β γ, p ∈ l ↔ p ∈ G := fun p => by
    rw [hlPerm.mem_iff, Finset.mem_toList]
  have hlPairwise : l.Pairwise (fun a b => a.fst ≤ b.fst) := by
    have hpw := List.pairwise_mergeSort
      (le := fun a b : MVProposal L α β γ => decide (a.fst ≤ b.fst))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hab hbc)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total a.fst b.fst)
      G.toList
    exact hpw.imp (fun hab => of_decide_eq_true hab)
  have hdefMem : defaultProp ∈ G :=
    mvkpt_subset_closeStep_iterate S0 (S0.sup Sigma.fst) (Finset.mem_insert_self _ _)
  have hkPos : 1 ≤ l.length :=
    Nat.succ_le_of_lt (List.length_pos_of_mem ((hlMem _).mpr hdefMem))
  have hStageLtIdx : ∀ (i j : Fin l.length),
      (l[j.val]).fst < (l[i.val]).fst → j.val < i.val := by
    intro i j hlt
    by_contra hge
    have hle : i.val ≤ j.val := Nat.le_of_not_lt hge
    rcases Nat.eq_or_lt_of_le hle with heq | hlt'
    · have hij : i = j := Fin.ext heq
      subst hij
      exact Nat.lt_irrefl _ hlt
    · have hpw := List.pairwise_iff_getElem.mp hlPairwise i.val j.val i.isLt j.isLt hlt'
      omega
  have hDepInG : ∀ (i : Fin l.length) (b : β) (q : MVProposal L α β γ) (g : γ),
      Sum.inr (q, g) ∈ (mvkptPropTerm l[i.val] b).varFinset →
      q ∈ G ∧ q.fst < (l[i.val]).fst := by
    intro i b q g hqMem
    have hpi : l[i.val] ∈ G := (hlMem _).mp (List.getElem_mem i.isLt)
    have hqDep : q ∈ mvkptPropDeps l[i.val] :=
      Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b,
        Finset.mem_biUnion.mpr ⟨Sum.inr (q, g), hqMem, Finset.mem_singleton_self q⟩⟩
    exact ⟨mvkpt_closeStep_closed S0 hpi hqDep, mvkpt_propDeps_stage_lt hqDep⟩
  let ts : ∀ i : Fin l.length, β → L.Term (α ⊕ (Fin i.val × γ)) := fun i b =>
    (mvkptPropTerm l[i.val] b).restrictVar (fun c =>
      match hce : c.val with
      | Sum.inl a => Sum.inl a
      | Sum.inr (q, g) =>
        have hqMem : Sum.inr (q, g) ∈ (mvkptPropTerm l[i.val] b).varFinset := by
          rw [← hce]
          exact c.property
        have hqL : q ∈ l := (hlMem q).mpr (hDepInG i b q g hqMem).1
        have hltLen : l.idxOf q < l.length := List.idxOf_lt_length_of_mem hqL
        have hget : l[l.idxOf q] = q := List.getElem_idxOf hltLen
        have hltI : l.idxOf q < i.val := by
          apply hStageLtIdx i ⟨l.idxOf q, hltLen⟩
          rw [hget]
          exact (hDepInG i b q g hqMem).2
        Sum.inr (⟨l.idxOf q, hltI⟩, g))
  refine ⟨l.length, hkPos, ts, ?_⟩
  intro M x zs
  by_contra hNone
  push Not at hNone
  let dflt : M := Classical.arbitrary M
  let cVal : MVConst L α β γ → M
    | Sum.inl a => x a
    | Sum.inr (q, g) =>
      if hq : q ∈ l then zs ⟨l.idxOf q, List.idxOf_lt_length_of_mem hq⟩ g else dflt
  let _ : (constantsOn (MVConst L α β γ)).Structure M := constantsOn.structure cVal
  let _ : L[[MVConst L α β γ]].Structure M := L.withConstantsStructure (MVConst L α β γ)
  have _ : (L.lhomWithConstants (MVConst L α β γ)).IsExpansionOn M :=
    L.withConstants_expansion (MVConst L α β γ)
  have hcValIdx : ∀ (i : Fin l.length) (g : γ), cVal (Sum.inr (l[i.val], g)) = zs i g := by
    intro i g
    have hmem : l[i.val] ∈ l := List.getElem_mem i.isLt
    simp only [cVal, hmem, ↓reduceDIte]
    have hidx : (⟨l.idxOf l[i.val], List.idxOf_lt_length_of_mem hmem⟩ : Fin l.length) = i :=
      Fin.ext (hlNodup.idxOf_getElem i.val i.isLt)
    rw [hidx]
  have hT0mod : (M : Type) ⊨ (T0 : L[[MVConst L α β γ]].Theory) := by
    refine ⟨fun ψ hψ => ?_⟩
    have hψFin : ψ ∈ T0 := hψ
    by_cases hInT : ψ ∈ (L.lhomWithConstants (MVConst L α β γ)).onTheory T
    · have hMonT : (M : Type) ⊨ (L.lhomWithConstants (MVConst L α β γ)).onTheory T :=
        (LHom.onTheory_model (L.lhomWithConstants (MVConst L α β γ)) T).mpr M.is_model
      exact (Theory.model_iff _).mp hMonT ψ hInT
    · have hψWit : ψ ∈ T0wit := Finset.mem_filter.mpr ⟨hψFin, hInT⟩
      let p0 := Classical.choose (hT0wit_ex ψ hψWit)
      have hpEq : mvkptWitnessAxiom φ p0 = ψ := Classical.choose_spec (hT0wit_ex ψ hψWit)
      have hpInF0 : p0 ∈ F0 :=
        Finset.mem_image.mpr ⟨⟨ψ, hψWit⟩, Finset.mem_attach _ _, rfl⟩
      have hpInG : p0 ∈ G :=
        mvkpt_subset_closeStep_iterate S0 (S0.sup Sigma.fst) (Finset.mem_insert_of_mem hpInF0)
      have hpInL : p0 ∈ l := (hlMem _).mpr hpInG
      let idx : Fin l.length := ⟨l.idxOf p0, List.idxOf_lt_length_of_mem hpInL⟩
      have hgetIdx : l[idx.val] = p0 := List.getElem_idxOf idx.isLt
      rw [← hpEq]
      refine (Sentence.realize_not (M : Type)).mpr ?_
      rw [mvkpt_realize_instSent]
      have hfun : Sum.elim
          (Sum.elim (fun a : α => (L.con (Sum.inl a : MVConst L α β γ) : M))
            (fun b : β => (mvkptPropTerm p0 b).realize (fun c => (L.con c : M))))
          (fun g : γ => (L.con (Sum.inr (p0, g) : MVConst L α β γ) : M)) =
          Sum.elim
            (Sum.elim x (fun b => (ts idx b).realize
              (Sum.elim x (fun p => zs ⟨p.fst.val, lt_trans p.fst.isLt idx.isLt⟩ p.snd))))
            (zs idx) := by
        funext a
        rcases a with (a0 | b) | g
        · rfl
        · change (mvkptPropTerm p0 b).realize cVal = _
          rw [← hgetIdx]
          symm
          apply Term.realize_restrictVar cVal
          rintro ⟨c, hc⟩
          rcases c with a1 | ⟨q, g1⟩
          · rfl
          · have hqL : q ∈ l := (hlMem q).mpr (hDepInG idx b q g1 hc).1
            simp only [Sum.elim_inr, cVal, hqL, ↓reduceDIte]
        · change cVal (Sum.inr (p0, g)) = zs idx g
          rw [← hgetIdx]
          exact hcValIdx idx g
      rw [hfun]
      exact hNone idx
  exact hT0unsat ⟨Theory.ModelType.of (T0 : L[[MVConst L α β γ]].Theory) M⟩

private lemma mvkpt_semantic_backward
    (L : Language.{0, 0}) {α β γ : Type}
    (T : L.Theory) (φ : L.Formula ((α ⊕ β) ⊕ γ))
    (k : ℕ) (ts : ∀ i : Fin k, β → L.Term (α ⊕ (Fin i.val × γ)))
    (hDisj : ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M) (zs : Fin k → γ → M),
      ∃ i : Fin k,
        φ.Realize (Sum.elim
          (Sum.elim x (fun b => (ts i b).realize
            (Sum.elim x (fun p => zs ⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ p.snd))))
          (zs i))) :
    ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M), ∃ y : β → M, ∀ z : γ → M,
      φ.Realize (Sum.elim (Sum.elim x y) z) := by
  classical
  intro M x
  by_contra hNoY
  push Not at hNoY
  let pick : ∀ (n : ℕ), n ≤ k → Fin n → γ → M := fun n =>
    Nat.recOn n (fun _ => Fin.elim0) fun m ih hm =>
      let prev : Fin m → γ → M := ih (Nat.le_of_succ_le hm)
      let y_m : β → M := fun b =>
        (ts ⟨m, hm⟩ b).realize (Sum.elim x (fun p : Fin m × γ => prev p.fst p.snd))
      let z_m : γ → M := Classical.choose (hNoY y_m)
      Fin.snoc prev z_m
  have hpick_lt : ∀ (n : ℕ) (hn : n ≤ k) (j : ℕ) (hj : j < n),
      pick n hn ⟨j, hj⟩ =
        pick (j + 1) (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hj hn))
          ⟨j, Nat.lt_succ_self j⟩ := by
    intro n
    induction n with
    | zero =>
      intro _ j hj
      exact absurd hj (Nat.not_lt_zero j)
    | succ m ih =>
      intro hm j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · dsimp only [pick]
        have hfin : (⟨j, hj⟩ : Fin (m + 1)) = (⟨j, hlt⟩ : Fin m).castSucc := rfl
        rw [hfin, Fin.snoc_castSucc]
        exact ih (Nat.le_of_succ_le hm) j hlt
      · subst heq
        rfl
  let zs : Fin k → γ → M := pick k (le_refl k)
  rcases hDisj M x zs with ⟨i, hi⟩
  have hprev : (fun p : Fin i.val × γ => zs ⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ p.snd) =
      (fun p : Fin i.val × γ => pick i.val (Nat.le_of_lt i.isLt) p.fst p.snd) := by
    funext p
    dsimp only [zs]
    rw [hpick_lt k (le_refl k) p.fst.val (lt_trans p.fst.isLt i.isLt),
      hpick_lt i.val (Nat.le_of_lt i.isLt) p.fst.val p.fst.isLt]
  have hzi : zs i = Classical.choose
      (hNoY (fun b => (ts i b).realize
        (Sum.elim x (fun p : Fin i.val × γ => pick i.val (Nat.le_of_lt i.isLt) p.fst p.snd)))) := by
    dsimp only [zs]
    rw [hpick_lt k (le_refl k) i.val i.isLt]
    dsimp only [pick]
    have hlast : (⟨i.val, Nat.lt_succ_self i.val⟩ : Fin (i.val + 1)) = Fin.last i.val := rfl
    rw [hlast, Fin.snoc_last]
  have hspec := Classical.choose_spec
    (hNoY (fun b => (ts i b).realize
      (Sum.elim x (fun p : Fin i.val × γ => pick i.val (Nat.le_of_lt i.isLt) p.fst p.snd))))
  rw [← hzi] at hspec
  rw [hprev] at hi
  exact hspec hi

/-- Semantic multi-variable Krajíček–Pudlák–Takeuti (1991, Lemma 2) Witnessing Theorem for
arbitrary types `α, γ`, finite `β`, and `Nonempty (L.Term α)`. -/
theorem kpt_multivar_semantic_iff
    (L : Language.{0, 0}) {α β γ : Type} [Finite β]
    (hTerm : Nonempty (L.Term α))
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) (hφ : φ.IsQF) :
    (∀ (M : T.ModelType.{0, 0, 0}) (x : α → M), ∃ y : β → M, ∀ z : γ → M,
        φ.Realize (Sum.elim (Sum.elim x y) z)) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : ∀ i : Fin k, β → L.Term (α ⊕ (Fin i.val × γ))),
        ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M) (zs : Fin k → γ → M),
          ∃ i : Fin k,
            φ.Realize (Sum.elim
              (Sum.elim x (fun b => (ts i b).realize
                (Sum.elim x (fun p => zs ⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ p.snd))))
              (zs i)) := by
  constructor
  · exact mvkpt_semantic_forward L hTerm T φ hφ
  · rintro ⟨k, _, ts, hDisj⟩
    exact mvkpt_semantic_backward L T φ k ts hDisj

/-- **Multi-Variable KPT (1991) Witnessing Theorem**: for any universal theory `T`, finite variable
types `α, β, γ` with `Nonempty (L.Term α)`, and quantifier-free `φ : L.Formula ((α ⊕ β) ⊕ γ)`,
`T ⊨ᵇ ∀ x ∃ y ∀ z, φ(x, y, z)` iff there exist `k ≥ 1` and round-by-round term tuples `ts` such
that `T ⊨ᵇ mvKptDisjunction φ ts`. -/
theorem kpt_multivar_iff
    (L : Language.{0, 0}) {α β γ : Type} [Finite α] [Finite β] [Finite γ]
    (hTerm : Nonempty (L.Term α))
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll α (Formula.iExs β (Formula.iAlls γ φ))) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : ∀ i : Fin k, β → L.Term (α ⊕ (Fin i.val × γ))),
        Theory.ModelsBoundedFormula.{0, 0, 0} T (mvKptDisjunction φ ts) := by
  rw [Theory.models_sentence_iff]
  have hLHS : (∀ (M : T.ModelType.{0, 0, 0}),
      (M : Type) ⊨ closeAll α (Formula.iExs β (Formula.iAlls γ φ))) ↔
      ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M), ∃ y : β → M, ∀ z : γ → M,
        φ.Realize (Sum.elim (Sum.elim x y) z) := by
    constructor
    · intro h M
      exact (realize_mvForallExistsForall φ).mp (h M)
    · intro h M
      exact (realize_mvForallExistsForall φ).mpr (h M)
  rw [hLHS, kpt_multivar_semantic_iff L hTerm T φ hφ]
  constructor
  · rintro ⟨k, hk, ts, hts⟩
    refine ⟨k, hk, ts, (Theory.models_sentence_iff (T := T)).mpr (fun M => ?_)⟩
    exact (realize_mvKptDisjunction φ ts).mpr (hts M)
  · rintro ⟨k, hk, ts, hts⟩
    refine ⟨k, hk, ts, fun M => ?_⟩
    exact (realize_mvKptDisjunction φ ts).mp ((Theory.models_sentence_iff (T := T)).mp hts M)

/-- **Finite-Tuple KPT (1991) Witnessing Theorem** for `∀ (x : Fin m) ∃ (y : Fin n) ∀ (z : Fin p)`
whenever `1 ≤ m`. -/
theorem kpt_fin_iff
    (L : Language.{0, 0}) {m n p : ℕ} (hm : 1 ≤ m)
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((Fin m ⊕ Fin n) ⊕ Fin p)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll (Fin m) (Formula.iExs (Fin n) (Formula.iAlls (Fin p) φ))) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k)
        (ts : ∀ i : Fin k, Fin n → L.Term (Fin m ⊕ (Fin i.val × Fin p))),
        Theory.ModelsBoundedFormula.{0, 0, 0} T (mvKptDisjunction φ ts) :=
  kpt_multivar_iff L ⟨Term.var ⟨0, hm⟩⟩ T φ hφ

/-- **Parameter-Free Closed `∃ y⃗ ∀ z⃗` KPT Witnessing Theorem** over any language containing at
least one constant symbol `c : L.Constants`. -/
theorem kpt_closed_exists_forall_iff
    (L : Language.{0, 0}) (c : L.Constants) {β γ : Type} [Finite β] [Finite γ]
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((Empty ⊕ β) ⊕ γ)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll Empty (Formula.iExs β (Formula.iAlls γ φ))) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : ∀ i : Fin k, β → L.Term (Empty ⊕ (Fin i.val × γ))),
        Theory.ModelsBoundedFormula.{0, 0, 0} T (mvKptDisjunction φ ts) :=
  kpt_multivar_iff L ⟨c.term⟩ T φ hφ

/-- **Krajíček–Pudlák–Takeuti (1991) KPT Witnessing Theorem**: for any universal first-order theory
`T` and quantifier-free formula `φ(x, y, z)`, `T ⊨ᵇ ∀ x ∃ y ∀ z, φ(x, y, z)` iff there exist
`k ≥ 1` and adaptive terms `t_i(x, z₀, …, z_{i-1})` such that `T ⊨ᵇ kptDisjunction φ ts`. -/
theorem kpt_witnessing_iff
    (L : Language.{0, 0}) (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit φ))) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : ∀ i : Fin k, L.Term (Unit ⊕ Fin i.val)),
        Theory.ModelsBoundedFormula.{0, 0, 0} T (kptDisjunction φ ts) := by
  rw [kpt_multivar_iff L ⟨Term.var ()⟩ T φ hφ]
  constructor
  · rintro ⟨k, hk, ts, hts⟩
    let ts' : ∀ i : Fin k, L.Term (Unit ⊕ Fin i.val) :=
      fun i => (ts i ()).relabel (Sum.map id Prod.fst)
    refine ⟨k, hk, ts', (Theory.models_sentence_iff (T := T)).mpr (fun M => ?_)⟩
    refine (realize_kptDisjunction φ ts').mpr (fun x zs => ?_)
    have hM := (realize_mvKptDisjunction φ ts).mp
      ((Theory.models_sentence_iff (T := T)).mp hts M) (fun _ => x) (fun i _ => zs i)
    rcases hM with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have harg : Sum.elim
        (Sum.elim (fun _ : Unit => x)
          (fun _ : Unit => (ts' i).realize
            (Sum.elim (fun _ => x) (fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩))))
        (fun _ : Unit => zs i) =
        Sum.elim
          (Sum.elim (fun _ : Unit => x)
            (fun b : Unit => (ts i b).realize
              (Sum.elim (fun _ => x)
                (fun p : Fin i.val × Unit => zs ⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩))))
          (fun _ : Unit => zs i) := by
      funext a
      rcases a with (⟨⟩ | ⟨⟩) | ⟨⟩
      · rfl
      · dsimp only [ts', Sum.elim_inl, Sum.elim_inr]
        rw [Term.realize_relabel]
        congr 1
        funext p
        rcases p with ⟨⟩ | ⟨j, ⟨⟩⟩ <;> rfl
      · rfl
    rw [harg]
    exact hi
  · rintro ⟨k, hk, ts, hts⟩
    let ts' : ∀ i : Fin k, Unit → L.Term (Unit ⊕ (Fin i.val × Unit)) :=
      fun i _ => (ts i).relabel (Sum.map id (fun j => (j, ())))
    refine ⟨k, hk, ts', (Theory.models_sentence_iff (T := T)).mpr (fun M => ?_)⟩
    refine (realize_mvKptDisjunction φ ts').mpr (fun x zs => ?_)
    have hM := (realize_kptDisjunction φ ts).mp
      ((Theory.models_sentence_iff (T := T)).mp hts M) (x ()) (fun i => zs i ())
    rcases hM with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have harg : Sum.elim
        (Sum.elim x (fun b : Unit => (ts' i b).realize
          (Sum.elim x (fun p : Fin i.val × Unit =>
            zs ⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ p.snd))))
        (zs i) =
        Sum.elim
          (Sum.elim (fun _ : Unit => x ())
            (fun _ : Unit => (ts i).realize
              (Sum.elim (fun _ => x ())
                (fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩ ()))))
          (fun _ : Unit => zs i ()) := by
      funext a
      rcases a with (⟨⟩ | ⟨⟩) | ⟨⟩
      · rfl
      · dsimp only [ts', Sum.elim_inl, Sum.elim_inr]
        rw [Term.realize_relabel]
        congr 1
        funext p
        rcases p with ⟨⟩ | j <;> rfl
      · rfl
    rw [harg]
    exact hi

/-- **Multi-Variable Universal Herbrand Theorem** derived directly as the `γ = Empty` specialization
of `kpt_multivar_semantic_iff`. -/
theorem herbrand_multivar_iff
    (L : Language.{0, 0}) {α β : Type} [Finite α] [Finite β]
    (hTerm : Nonempty (L.Term α))
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula (α ⊕ β)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll α (Formula.iExs β φ)) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : Fin k → β → L.Term α),
        Theory.ModelsBoundedFormula.{0, 0, 0} T (mvHerbrandDisjunction φ ts) := by
  let φ' : L.Formula ((α ⊕ β) ⊕ Empty) := φ.relabel Sum.inl
  have hφ' : φ'.IsQF := hφ.relabel _
  have hLHS : Theory.ModelsBoundedFormula.{0, 0, 0} T (closeAll α (Formula.iExs β φ)) ↔
      ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M), ∃ y : β → M, ∀ z : Empty → M,
        φ'.Realize (Sum.elim (Sum.elim x y) z) := by
    rw [Theory.models_sentence_iff]
    constructor
    · intro h M x
      have hx := Formula.realize_iExs.mp ((realize_closeAll α _).mp (h M) x)
      rcases hx with ⟨y, hy⟩
      refine ⟨y, fun z => ?_⟩
      exact (Formula.realize_relabel (g := Sum.inl)).mpr hy
    · intro h M
      refine (realize_closeAll α _).mpr (fun x => ?_)
      rw [Formula.realize_iExs]
      rcases h M x with ⟨y, hy⟩
      exact ⟨y, (Formula.realize_relabel (g := Sum.inl)).mp (hy Empty.elim)⟩
  rw [hLHS, kpt_multivar_semantic_iff L hTerm T φ' hφ']
  constructor
  · rintro ⟨k, hk, ts, hts⟩
    let ts' : Fin k → β → L.Term α := fun i b =>
      (ts i b).relabel (Sum.elim id (fun p : Fin i.val × Empty => p.snd.elim))
    refine ⟨k, hk, ts', (Theory.models_sentence_iff (T := T)).mpr (fun M => ?_)⟩
    refine (realize_mvHerbrandDisjunction φ ts').mpr (fun x => ?_)
    rcases hts M x (fun _ => Empty.elim) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hi' := (Formula.realize_relabel (g := Sum.inl)).mp hi
    have hEq : (fun b : β => (ts' i b).realize x) =
        (fun b : β => (ts i b).realize
          (Sum.elim x (fun p : Fin i.val × Empty => p.snd.elim))) := by
      funext b
      dsimp only [ts']
      rw [Term.realize_relabel]
      congr 1
      funext p
      rcases p with a | ⟨_, e⟩
      · rfl
      · exact e.elim
    rw [hEq]
    exact hi'
  · rintro ⟨k, hk, ts, hts⟩
    let ts' : ∀ i : Fin k, β → L.Term (α ⊕ (Fin i.val × Empty)) :=
      fun i b => (ts i b).relabel Sum.inl
    refine ⟨k, hk, ts', fun M x zs => ?_⟩
    have hM := (realize_mvHerbrandDisjunction φ ts).mp
      ((Theory.models_sentence_iff (T := T)).mp hts M) x
    rcases hM with ⟨i, hi⟩
    refine ⟨i, (Formula.realize_relabel (g := Sum.inl)).mpr ?_⟩
    have hEq : (fun b : β => (ts' i b).realize
        (Sum.elim x (fun p : Fin i.val × Empty =>
          zs ⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ p.snd))) =
        (fun b : β => (ts i b).realize x) := by
      funext b
      dsimp only [ts']
      rw [Term.realize_relabel]
      rfl
    have hcomp : Sum.elim (Sum.elim x (fun b => (ts' i b).realize
        (Sum.elim x (fun p : Fin i.val × Empty =>
          zs ⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ p.snd))))
        (zs i) ∘ Sum.inl = Sum.elim x (fun b => (ts i b).realize x) := by
      funext a
      rcases a with a0 | b
      · rfl
      · exact congrFun hEq b
    rw [hcomp]
    exact hi

/-- **Finite-Tuple Universal Herbrand Theorem** for `∀ (x : Fin m) ∃ (y : Fin n), φ(x, y)`
whenever `1 ≤ m`. -/
theorem herbrand_fin_iff
    (L : Language.{0, 0}) {m n : ℕ} (hm : 1 ≤ m)
    (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula (Fin m ⊕ Fin n)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll (Fin m) (Formula.iExs (Fin n) φ)) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : Fin k → Fin n → L.Term (Fin m)),
        Theory.ModelsBoundedFormula.{0, 0, 0} T (mvHerbrandDisjunction φ ts) :=
  herbrand_multivar_iff L ⟨Term.var ⟨0, hm⟩⟩ T φ hφ

/-- **Herbrand's Theorem for Universal First-Order Theories**: for any universal theory `T` and
quantifier-free formula `φ(x, y)`, `T ⊨ᵇ ∀ x ∃ y, φ(x, y)` iff there exist `k ≥ 1` terms
`ts : Fin k → L.Term Unit` such that `T ⊨ᵇ herbrandDisjunction φ ts`. -/
theorem herbrand_universal_exists
    (L : Language.{0, 0}) (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula (Unit ⊕ Unit)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll Unit (Formula.iExs Unit φ)) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : Fin k → L.Term Unit),
        Theory.ModelsBoundedFormula.{0, 0, 0} T (herbrandDisjunction φ ts) := by
  rw [herbrand_multivar_iff L ⟨Term.var ()⟩ T φ hφ]
  constructor
  · rintro ⟨k, hk, ts, hts⟩
    refine ⟨k, hk, fun i => ts i (), (Theory.models_sentence_iff (T := T)).mpr (fun M => ?_)⟩
    refine (realize_herbrandDisjunction φ (fun i => ts i ())).mpr (fun x => ?_)
    rcases (realize_mvHerbrandDisjunction φ ts).mp
        ((Theory.models_sentence_iff (T := T)).mp hts M) (fun _ => x) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hEq : Sum.elim (fun _ : Unit => x) (fun _ : Unit => (ts i ()).realize (fun _ => x)) =
        Sum.elim (fun _ : Unit => x) (fun b : Unit => (ts i b).realize (fun _ => x)) := by
      funext a
      rcases a with ⟨⟩ | ⟨⟩ <;> rfl
    rw [hEq]
    exact hi
  · rintro ⟨k, hk, ts, hts⟩
    refine ⟨k, hk, fun i _ => ts i, (Theory.models_sentence_iff (T := T)).mpr (fun M => ?_)⟩
    refine (realize_mvHerbrandDisjunction φ (fun i _ => ts i)).mpr (fun x => ?_)
    rcases (realize_herbrandDisjunction φ ts).mp
        ((Theory.models_sentence_iff (T := T)).mp hts M) (x ()) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hx : x = fun _ : Unit => x () := by
      funext u
      cases u
      rfl
    have hEq : Sum.elim x (fun _ : Unit => (ts i).realize x) =
        Sum.elim (fun _ : Unit => x ()) (fun _ : Unit => (ts i).realize (fun _ => x ())) := by
      funext a
      rcases a with ⟨⟩ | ⟨⟩
      · rfl
      · change (ts i).realize x = (ts i).realize (fun _ => x ())
        rw [← hx]
    rw [hEq]
    exact hi

/-- **Existential-Sentence Universal Herbrand Theorem (`closeEx`)**: over a universal theory `T` in
a language with at least one closed term, `T ⊨ᵇ closeEx β φ` holds iff a nonempty finite
disjunction of closed-term instances `φ(ts i)` is valid over `T`. -/
theorem herbrand_closeEx_iff
    (L : Language.{0, 0}) (T : L.Theory) [T.IsUniversal]
    (β : Type) [Finite β] [Nonempty (L.Term Empty)]
    (φ : L.Formula β) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T (closeEx β φ) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : Fin k → β → L.Term Empty),
        Theory.ModelsBoundedFormula.{0, 0, 0} T
          (Formula.iSup fun i : Fin k => φ.subst (ts i)) := by
  have hiff : Theory.ModelsBoundedFormula.{0, 0, 0} T (closeEx β φ) ↔
      Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll Empty (Formula.iExs β (φ.relabel Sum.inr))) := by
    rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
    constructor
    · intro h M
      rw [realize_closeAll]
      intro _
      rcases (realize_closeEx β φ).mp (h M) with ⟨y, hy⟩
      rw [Formula.realize_iExs]
      refine ⟨y, ?_⟩
      rw [Formula.realize_relabel]
      exact hy
    · intro h M
      rw [realize_closeEx]
      have hM := (realize_closeAll Empty _).mp (h M) Empty.elim
      rcases Formula.realize_iExs.mp hM with ⟨y, hy⟩
      rw [Formula.realize_relabel] at hy
      exact ⟨y, hy⟩
  rw [hiff, herbrand_multivar_iff L ‹Nonempty (L.Term Empty)› T (φ.relabel Sum.inr) (hφ.relabel _)]
  constructor
  · rintro ⟨k, hk, ts, hdisj⟩
    refine ⟨k, hk, ts, ?_⟩
    rw [Theory.models_sentence_iff] at hdisj ⊢
    intro M
    have hM := (realize_closeAll Empty _).mp (hdisj M) default
    rcases Formula.realize_iSup.mp hM with ⟨i, hi⟩
    change Formula.Realize (Formula.iSup fun j : Fin k => φ.subst (ts j)) (default : Empty → M)
    rw [Formula.realize_iSup]
    refine ⟨i, ?_⟩
    rw [Formula.Realize, BoundedFormula.realize_subst] at hi ⊢
    change (φ.relabel Sum.inr).Realize _ at hi
    rw [Formula.realize_relabel] at hi
    exact hi
  · rintro ⟨k, hk, ts, hdisj⟩
    refine ⟨k, hk, ts, ?_⟩
    rw [Theory.models_sentence_iff] at hdisj ⊢
    intro M
    unfold mvHerbrandDisjunction
    rw [realize_closeAll]
    intro v
    have hM : Formula.Realize (Formula.iSup fun j : Fin k => φ.subst (ts j))
        (default : Empty → M) := hdisj M
    rcases Formula.realize_iSup.mp hM with ⟨i, hi⟩
    rw [Formula.realize_iSup]
    refine ⟨i, ?_⟩
    rw [Formula.Realize, BoundedFormula.realize_subst] at hi ⊢
    change (φ.relabel Sum.inr).Realize _
    rw [Formula.realize_relabel]
    have hfun : (fun b : β => Term.realize v (ts i b)) =
        (fun b : β => Term.realize (default : Empty → M) (ts i b)) := by
      funext b
      have hv : v = (default : Empty → M) := funext fun e => e.elim
      rw [hv]
    change φ.Realize (fun b : β => Term.realize v (ts i b))
    rw [hfun]
    exact hi

/-- **Guarded Universal Herbrand Theorem**: over a universal theory `T`, for a quantifier-free
guard `χ : L.Formula α` and matrix `φ : L.Formula (α ⊕ β)`, `T ⊨ᵇ ∀ x, χ(x) → ∃ y, φ(x, y)`
holds iff there exist `k ≥ 1` term tuples `ts` such that
`T ⊨ᵇ ∀ x, χ(x) → ⋁_{i < k} φ(x, ts i x)`. -/
theorem herbrand_guarded_universal_exists
    (L : Language.{0, 0}) (T : L.Theory) [T.IsUniversal]
    (α β : Type) [Finite α] [Finite β] [Nonempty (L.Term α)]
    (χ : L.Formula α) (hχ : χ.IsQF)
    (φ : L.Formula (α ⊕ β)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll α (χ.imp (Formula.iExs β φ))) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (ts : Fin k → β → L.Term α),
        Theory.ModelsBoundedFormula.{0, 0, 0} T
          (closeAll α
            (χ.imp (Formula.iSup fun i : Fin k => φ.subst (Sum.elim Term.var (ts i))))) := by
  let ψ : L.Formula (α ⊕ β) := (χ.relabel Sum.inl).imp φ
  have hψ : ψ.IsQF := BoundedFormula.IsQF.imp (hχ.relabel _) hφ
  have hiff :
      Theory.ModelsBoundedFormula.{0, 0, 0} T (closeAll α (χ.imp (Formula.iExs β φ))) ↔
        Theory.ModelsBoundedFormula.{0, 0, 0} T (closeAll α (Formula.iExs β ψ)) := by
    rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
    constructor
    · intro h M
      rw [realize_closeAll]
      intro v
      have hM := (realize_closeAll α _).mp (h M) v
      rw [Formula.realize_iExs]
      by_cases hχv : χ.Realize v
      · rcases Formula.realize_iExs.mp (Formula.realize_imp.mp hM hχv) with ⟨y, hy⟩
        exact ⟨y, Formula.realize_imp.mpr fun _ => hy⟩
      · refine ⟨fun _ => Classical.arbitrary M, ?_⟩
        refine Formula.realize_imp.mpr fun hχ' => ?_
        rw [Formula.realize_relabel] at hχ'
        exact False.elim (hχv hχ')
    · intro h M
      rw [realize_closeAll]
      intro v
      have hM := (realize_closeAll α _).mp (h M) v
      rcases Formula.realize_iExs.mp hM with ⟨y, hy⟩
      refine Formula.realize_imp.mpr fun hχv => ?_
      rw [Formula.realize_iExs]
      refine ⟨y, Formula.realize_imp.mp hy ?_⟩
      rw [Formula.realize_relabel]
      exact hχv
  rw [hiff, herbrand_multivar_iff L ‹Nonempty (L.Term α)› T ψ hψ]
  constructor
  · rintro ⟨k, hk, ts, hdisj⟩
    refine ⟨k, hk, ts, ?_⟩
    rw [Theory.models_sentence_iff] at hdisj ⊢
    intro M
    rw [realize_closeAll]
    intro v
    have hM := (realize_closeAll α _).mp (hdisj M) v
    refine Formula.realize_imp.mpr fun hχv => ?_
    rcases Formula.realize_iSup.mp hM with ⟨i, hi⟩
    rw [Formula.realize_iSup]
    refine ⟨i, ?_⟩
    rw [Formula.Realize, BoundedFormula.realize_subst] at hi ⊢
    change ψ.Realize _ at hi
    refine Formula.realize_imp.mp hi ?_
    rw [Formula.realize_relabel]
    exact hχv
  · rintro ⟨k, hk, ts, hdisj⟩
    refine ⟨k, hk, ts, ?_⟩
    rw [Theory.models_sentence_iff] at hdisj ⊢
    intro M
    unfold mvHerbrandDisjunction
    rw [realize_closeAll]
    intro v
    have hM := (realize_closeAll α _).mp (hdisj M) v
    rw [Formula.realize_iSup]
    by_cases hχv : χ.Realize v
    · rcases Formula.realize_iSup.mp (Formula.realize_imp.mp hM hχv) with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [Formula.Realize, BoundedFormula.realize_subst] at hi ⊢
      change ψ.Realize _
      exact Formula.realize_imp.mpr fun _ => hi
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [Formula.Realize, BoundedFormula.realize_subst]
      change ψ.Realize _
      refine Formula.realize_imp.mpr fun hχ' => ?_
      rw [Formula.realize_relabel] at hχ'
      exact False.elim (hχv hχ')

/-! ## Section 3: Interactive `k`-Round Student–Teacher Protocols & Structural Invariance -/

/-- A `k`-round deterministic Student strategy in the KPT witnessing game: at round `i`, the
Student outputs a candidate witness term depending only on the input `x` and prior Teacher
counterexamples `z₀, …, z_{i-1}`. -/
structure StudentTeacherStrategy (L : Language.{0, 0}) (k : ℕ) where
  /-- Round-`i` term proposing candidate `y_i` from input `x` and prior counterexamples `z_{<i}`. -/
  roundTerm : ∀ i : Fin k, L.Term (Unit ⊕ Fin i.val)

/-- Evaluate the Student's round-`i` candidate witness in a structure `M`. -/
@[expose] def StudentTeacherStrategy.evalRound {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) {M : Type} [L.Structure M]
    (x : M) (zs : Fin k → M) (i : Fin k) : M :=
  (S.roundTerm i).realize
    (Sum.elim (fun _ => x) (fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩))

/-- The Student strategy `S` wins for `φ(x, y, z)` in structure `M` against every tuple of Teacher
responses `zs : Fin k → M`. -/
@[expose] def StudentTeacherStrategy.winsIn {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit))
    (M : Type) [L.Structure M] : Prop :=
  ∀ (x : M) (zs : Fin k → M),
    ∃ i : Fin k,
      φ.Realize (Sum.elim (Sum.elim (fun _ => x) (fun _ => S.evalRound x zs i)) (fun _ => zs i))

/-- The Student strategy `S` wins for `φ(x, y, z)` across every `Type 0` model of `T`. -/
@[expose] def StudentTeacherStrategy.WinsOverTheory {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (T : L.Theory)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) : Prop :=
  ∀ (M : T.ModelType.{0, 0, 0}), S.winsIn φ M

/-- Model-level equivalence: `S` wins for `φ` in `M` iff `M ⊨ kptDisjunction φ S.roundTerm`. -/
theorem winsIn_iff_realize_kptDisjunction {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit))
    (M : Type) [L.Structure M] :
    S.winsIn φ M ↔ M ⊨ kptDisjunction φ S.roundTerm :=
  (realize_kptDisjunction φ S.roundTerm).symm

/-- Theory-level equivalence: `S` wins for `φ` over every model of `T` iff
`T ⊨ᵇ kptDisjunction φ S.roundTerm`. -/
theorem winsOverTheory_iff_kptDisjunction {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (T : L.Theory)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) :
    S.WinsOverTheory T φ ↔
      Theory.ModelsBoundedFormula.{0, 0, 0} T (kptDisjunction φ S.roundTerm) := by
  rw [StudentTeacherStrategy.WinsOverTheory, Theory.models_sentence_iff]
  exact forall_congr' (fun M => winsIn_iff_realize_kptDisjunction S φ M)

/-- **KPT Student–Teacher Protocol Witnessing Theorem**: for any universal theory `T` and
quantifier-free `φ(x, y, z)`, `T ⊨ᵇ ∀ x ∃ y ∀ z, φ(x, y, z)` iff there exist `k ≥ 1` and a
deterministic `k`-round Student strategy `S` winning over `T`. -/
theorem kpt_student_teacher_witnessing_iff
    (L : Language.{0, 0}) (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit φ))) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (S : StudentTeacherStrategy L k), S.WinsOverTheory T φ := by
  rw [kpt_witnessing_iff L T φ hφ]
  constructor
  · rintro ⟨k, hk, ts, hts⟩
    exact ⟨k, hk, ⟨ts⟩, (winsOverTheory_iff_kptDisjunction ⟨ts⟩ T φ).mpr hts⟩
  · rintro ⟨k, hk, S, hS⟩
    exact ⟨k, hk, S.roundTerm, (winsOverTheory_iff_kptDisjunction S T φ).mp hS⟩

/-- A full history-dependent adaptive Teacher strategy for a `k`-round game on `M`. -/
structure TeacherStrategy (M : Type*) (k : ℕ) where
  /-- Round-`i` Teacher response as a function of `x`, `y_{≤ i}`, and `z_{< i}`. -/
  respond : ∀ i : Fin k, M → (Fin (i.val + 1) → M) → (Fin i.val → M) → M

/-- A memoryless / round-local adaptive Teacher strategy depending only on `(i, x, y_i)`. -/
structure SimpleTeacherStrategy (M : Type*) (k : ℕ) where
  /-- Round-`i` response given input `x` and current Student proposal `y_i`. -/
  respond : Fin k → M → M → M

/-- View a round-local `SimpleTeacherStrategy` as a full history-dependent `TeacherStrategy`. -/
@[expose] def SimpleTeacherStrategy.toTeacherStrategy {M : Type*} {k : ℕ}
    (τ : SimpleTeacherStrategy M k) : TeacherStrategy M k where
  respond i x ys _ := τ.respond i x (ys (Fin.last i.val))

/-- View a static counterexample tuple `zs : Fin k → M` as a `SimpleTeacherStrategy`. -/
@[expose] def SimpleTeacherStrategy.ofStatic {M : Type*} {k : ℕ} (zs : Fin k → M) :
    SimpleTeacherStrategy M k where
  respond i _ _ := zs i

/-- View a static counterexample tuple `zs : Fin k → M` as a `TeacherStrategy`. -/
@[expose] def TeacherStrategy.ofStatic {M : Type*} {k : ℕ} (zs : Fin k → M) :
    TeacherStrategy M k :=
  (SimpleTeacherStrategy.ofStatic zs).toTeacherStrategy

/-- Transcript of the first `m` rounds of an interactive Student–Teacher play. -/
structure PlayTranscript (M : Type*) (m : ℕ) where
  /-- Student's proposals `y₀, …, y_{m-1}`. -/
  student : Fin m → M
  /-- Teacher's responses `z₀, …, z_{m-1}`. -/
  teacher : Fin m → M

/-- Inductive prefix of the interactive play between Student `S` and Teacher `τ` on input `x`. -/
@[expose] def playPrefix {L : Language.{0, 0}} {M : Type*} [L.Structure M] {k : ℕ}
    (S : StudentTeacherStrategy L k) (τ : TeacherStrategy M k) (x : M) :
    (m : ℕ) → m ≤ k → PlayTranscript M m
  | 0, _ => ⟨Fin.elim0, Fin.elim0⟩
  | m + 1, hm =>
      let prev := playPrefix S τ x m (Nat.le_of_succ_le hm)
      let i : Fin k := ⟨m, hm⟩
      let yi : M := (S.roundTerm i).realize (Sum.elim (fun _ => x) prev.teacher)
      let ys' : Fin (m + 1) → M := Fin.snoc prev.student yi
      let zi : M := τ.respond i x ys' prev.teacher
      let zs' : Fin (m + 1) → M := Fin.snoc prev.teacher zi
      ⟨ys', zs'⟩

/-- Full `k`-round interactive play transcript of Student `S` against Teacher `τ` on input `x`. -/
@[expose] def playTranscript {L : Language.{0, 0}} {M : Type*} [L.Structure M] {k : ℕ}
    (S : StudentTeacherStrategy L k) (τ : TeacherStrategy M k) (x : M) :
    PlayTranscript M k :=
  playPrefix S τ x k (le_refl k)

private theorem playPrefix_student_eq {L : Language.{0, 0}} {M : Type*} [L.Structure M] {k : ℕ}
    (S : StudentTeacherStrategy L k) (τ : TeacherStrategy M k) (x : M) :
    ∀ {m n : ℕ} (hm : m ≤ n) (hn : n ≤ k) (j : Fin m),
      (playPrefix S τ x n hn).student ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ =
        (playPrefix S τ x m (le_trans hm hn)).student j := by
  intro m n hm
  induction n with
  | zero =>
    intro hn j
    have h0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst h0
    exact Fin.elim0 j
  | succ n ih =>
    intro hn j
    by_cases hmn : m ≤ n
    · have hlt : j.val < n := lt_of_lt_of_le j.isLt hmn
      have hcast : (⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin (n + 1)) =
          Fin.castSucc (⟨j.val, hlt⟩ : Fin n) := by
        ext; rfl
      rw [hcast]
      dsimp only [playPrefix]
      rw [Fin.snoc_castSucc]
      exact ih hmn (Nat.le_of_succ_le hn) j
    · have heq : m = n + 1 := by omega
      subst heq
      rfl

private theorem playPrefix_teacher_eq {L : Language.{0, 0}} {M : Type*} [L.Structure M] {k : ℕ}
    (S : StudentTeacherStrategy L k) (τ : TeacherStrategy M k) (x : M) :
    ∀ {m n : ℕ} (hm : m ≤ n) (hn : n ≤ k) (j : Fin m),
      (playPrefix S τ x n hn).teacher ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ =
        (playPrefix S τ x m (le_trans hm hn)).teacher j := by
  intro m n hm
  induction n with
  | zero =>
    intro hn j
    have h0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst h0
    exact Fin.elim0 j
  | succ n ih =>
    intro hn j
    by_cases hmn : m ≤ n
    · have hlt : j.val < n := lt_of_lt_of_le j.isLt hmn
      have hcast : (⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin (n + 1)) =
          Fin.castSucc (⟨j.val, hlt⟩ : Fin n) := by
        ext; rfl
      rw [hcast]
      dsimp only [playPrefix]
      rw [Fin.snoc_castSucc]
      exact ih hmn (Nat.le_of_succ_le hn) j
    · have heq : m = n + 1 := by omega
      subst heq
      rfl

/-- At every round `i`, the Student's interactive move equals `S.evalRound` on Teacher's play. -/
theorem playTranscript_student_eq_evalRound {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {k : ℕ} (S : StudentTeacherStrategy L k) (τ : TeacherStrategy M k) (x : M) (i : Fin k) :
    (playTranscript S τ x).student i =
      S.evalRound x (playTranscript S τ x).teacher i := by
  have hi : i.val + 1 ≤ k := i.isLt
  have h1 := playPrefix_student_eq S τ x hi (le_refl k) (Fin.last i.val)
  have hidx : (⟨(Fin.last i.val).val, lt_of_lt_of_le (Fin.last i.val).isLt hi⟩ : Fin k) = i := by
    ext; rfl
  unfold playTranscript
  rw [← hidx, h1]
  dsimp only [playPrefix]
  rw [Fin.snoc_last]
  unfold StudentTeacherStrategy.evalRound
  congr 1
  funext u
  cases u with
  | inl _ => rfl
  | inr j =>
    have ht := playPrefix_teacher_eq S τ x (Nat.le_of_lt i.isLt) (le_refl k) j
    exact ht.symm

/-- At every round `i`, the Teacher's interactive response equals `τ.respond` on the transcript
prefix up to round `i`. -/
theorem playTranscript_teacher_eq_respond {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    {k : ℕ} (S : StudentTeacherStrategy L k) (τ : TeacherStrategy M k) (x : M) (i : Fin k) :
    (playTranscript S τ x).teacher i =
      τ.respond i x
        (fun j : Fin (i.val + 1) => (playTranscript S τ x).student ⟨j.val, by omega⟩)
        (fun j : Fin i.val => (playTranscript S τ x).teacher ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
  have hi : i.val + 1 ≤ k := i.isLt
  have h1 := playPrefix_teacher_eq S τ x hi (le_refl k) (Fin.last i.val)
  have hidx : (⟨(Fin.last i.val).val, lt_of_lt_of_le (Fin.last i.val).isLt hi⟩ : Fin k) = i := by
    ext; rfl
  unfold playTranscript
  rw [← hidx, h1]
  dsimp only [playPrefix]
  rw [Fin.snoc_last]
  have hys : Fin.snoc (playPrefix S τ x i.val (Nat.le_of_succ_le hi)).student
        ((S.roundTerm i).realize
          (Sum.elim (fun _ => x) (playPrefix S τ x i.val (Nat.le_of_succ_le hi)).teacher)) =
      fun j : Fin (i.val + 1) =>
        (playPrefix S τ x k (le_refl k)).student ⟨j.val, by omega⟩ := by
    funext j
    exact (playPrefix_student_eq S τ x hi (le_refl k) j).symm
  have hzs : (playPrefix S τ x i.val (Nat.le_of_succ_le hi)).teacher =
      fun j : Fin i.val =>
        (playPrefix S τ x k (le_refl k)).teacher ⟨j.val, lt_trans j.isLt i.isLt⟩ := by
    funext j
    exact (playPrefix_teacher_eq S τ x (Nat.le_of_succ_le hi) (le_refl k) j).symm
  rw [hys, hzs]
  rfl

/-- Against a static Teacher `TeacherStrategy.ofStatic zs`, the Teacher transcript is `zs`. -/
theorem playTranscript_ofStatic_teacher {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    {k : ℕ} (S : StudentTeacherStrategy L k) (zs : Fin k → M) (x : M) :
    (playTranscript S (TeacherStrategy.ofStatic zs) x).teacher = zs := by
  funext i
  rw [playTranscript_teacher_eq_respond]
  rfl

/-- Exact game-theoretic equivalence: winning against static tuples `zs : Fin k → M` is equivalent
to winning against every adaptive history-dependent Teacher `τ : TeacherStrategy M k`. -/
theorem winsIn_iff_forall_teacherStrategy {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit))
    (M : Type) [L.Structure M] :
    S.winsIn φ M ↔
      ∀ (x : M) (τ : TeacherStrategy M k), ∃ i : Fin k,
        φ.Realize (Sum.elim
          (Sum.elim (fun _ => x) (fun _ => (playTranscript S τ x).student i))
          (fun _ => (playTranscript S τ x).teacher i)) := by
  constructor
  · intro hwin x τ
    rcases hwin x (playTranscript S τ x).teacher with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [playTranscript_student_eq_evalRound S τ x i]
    exact hi
  · intro hgame x zs
    rcases hgame x (TeacherStrategy.ofStatic zs) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have ht := playTranscript_ofStatic_teacher S zs x
    have hs := playTranscript_student_eq_evalRound S (TeacherStrategy.ofStatic zs) x i
    rw [ht] at hs
    rw [hs, ht] at hi
    exact hi

/-- Exact equivalence with round-local adaptive Teachers `SimpleTeacherStrategy M k`. -/
theorem winsIn_iff_forall_simpleTeacherStrategy {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit))
    (M : Type) [L.Structure M] :
    S.winsIn φ M ↔
      ∀ (x : M) (τ : SimpleTeacherStrategy M k), ∃ i : Fin k,
        φ.Realize (Sum.elim
          (Sum.elim (fun _ => x) (fun _ => (playTranscript S τ.toTeacherStrategy x).student i))
          (fun _ => (playTranscript S τ.toTeacherStrategy x).teacher i)) := by
  constructor
  · intro hwin x τ
    exact (winsIn_iff_forall_teacherStrategy S φ M).mp hwin x τ.toTeacherStrategy
  · intro hsimple x zs
    rcases hsimple x (SimpleTeacherStrategy.ofStatic zs) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have ht := playTranscript_ofStatic_teacher S zs x
    have hs := playTranscript_student_eq_evalRound S (TeacherStrategy.ofStatic zs) x i
    rw [ht] at hs
    change φ.Realize (Sum.elim
      (Sum.elim (fun _ => x)
        (fun _ => (playTranscript S (TeacherStrategy.ofStatic zs) x).student i))
      (fun _ => (playTranscript S (TeacherStrategy.ofStatic zs) x).teacher i)) at hi
    rw [hs, ht] at hi
    exact hi

/-- Theory-level interactive Teacher-strategy equivalence. -/
theorem winsOverTheory_iff_forall_teacherStrategy {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (T : L.Theory)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) :
    S.WinsOverTheory T φ ↔
      ∀ (M : T.ModelType.{0, 0, 0}) (x : M) (τ : TeacherStrategy M k), ∃ i : Fin k,
        φ.Realize (Sum.elim
          (Sum.elim (fun _ => x) (fun _ => (playTranscript S τ x).student i))
          (fun _ => (playTranscript S τ x).teacher i)) := by
  constructor
  · intro hwin M
    exact (winsIn_iff_forall_teacherStrategy S φ M).mp (hwin M)
  · intro hgame M
    exact (winsIn_iff_forall_teacherStrategy S φ M).mpr (hgame M)

/-- A Teacher strategy is honest for `φ` if whenever the Student's round-`i` proposal `y_i` has a
counterexample in `M`, the Teacher returns a genuine counterexample falsifying `φ(x, y_i, z_i)`. -/
@[expose] def TeacherStrategy.IsHonest {L : Language.{0, 0}} {M : Type*} [L.Structure M] {k : ℕ}
    (τ : TeacherStrategy M k) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) : Prop :=
  ∀ (i : Fin k) (x : M) (ys : Fin (i.val + 1) → M) (zs : Fin i.val → M),
    (∃ z : M, ¬ φ.Realize (Sum.elim (Sum.elim (fun _ => x) (fun _ => ys (Fin.last i.val)))
      (fun _ => z))) →
    ¬ φ.Realize (Sum.elim (Sum.elim (fun _ => x) (fun _ => ys (Fin.last i.val)))
      (fun _ => τ.respond i x ys zs))

/-- Restricting the adversary to honest counterexample-producing Teachers preserves exact winning
equivalence (`winsIn`). -/
theorem winsIn_iff_forall_honest_teacherStrategy {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit))
    (M : Type) [L.Structure M] :
    S.winsIn φ M ↔
      ∀ (x : M) (τ : TeacherStrategy M k), τ.IsHonest φ → ∃ i : Fin k,
        φ.Realize (Sum.elim
          (Sum.elim (fun _ => x) (fun _ => (playTranscript S τ x).student i))
          (fun _ => (playTranscript S τ x).teacher i)) := by
  classical
  constructor
  · intro hwin x τ _
    exact (winsIn_iff_forall_teacherStrategy S φ M).mp hwin x τ
  · intro hhonest
    by_contra hnot
    unfold StudentTeacherStrategy.winsIn at hnot
    push Not at hnot
    rcases hnot with ⟨x, zs, hfail⟩
    let τ : TeacherStrategy M k :=
      { respond := fun i x' ys _ =>
          if ¬ φ.Realize (Sum.elim (Sum.elim (fun _ => x') (fun _ => ys (Fin.last i.val)))
              (fun _ => zs i)) then
            zs i
          else if h : ∃ z : M, ¬ φ.Realize
              (Sum.elim (Sum.elim (fun _ => x') (fun _ => ys (Fin.last i.val))) (fun _ => z)) then
            Classical.choose h
          else x' }
    have hτHonest : τ.IsHonest φ := by
      intro i x' ys _ hex
      dsimp only [τ]
      by_cases h1 : ¬ φ.Realize
          (Sum.elim (Sum.elim (fun _ => x') (fun _ => ys (Fin.last i.val))) (fun _ => zs i))
      · simp only [h1]
        exact h1
      · simp only [h1, ↓reduceIte, hex, ↓reduceDIte]
        exact Classical.choose_spec hex
    have hagree : ∀ (m : ℕ) (hm : m ≤ k) (j : Fin m),
        (playPrefix S τ x m hm).teacher j = zs ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ := by
      intro m
      induction m with
      | zero => intro _ j; exact Fin.elim0 j
      | succ m ih =>
        intro hm j
        refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · dsimp only [playPrefix]
          rw [Fin.snoc_last]
          have hprev : (playPrefix S τ x m (Nat.le_of_succ_le hm)).teacher =
              fun r : Fin m => zs ⟨r.val, lt_trans r.isLt hm⟩ := by
            funext r
            exact ih (Nat.le_of_succ_le hm) r
          have hy : (S.roundTerm ⟨m, hm⟩).realize
              (Sum.elim (fun _ => x) (playPrefix S τ x m (Nat.le_of_succ_le hm)).teacher) =
              S.evalRound x zs ⟨m, hm⟩ := by
            rw [hprev]
            rfl
          dsimp only [τ]
          rw [Fin.snoc_last, hy]
          simp only [hfail ⟨m, hm⟩]
          rfl
        · dsimp only [playPrefix]
          rw [Fin.snoc_castSucc]
          exact ih (Nat.le_of_succ_le hm) j₀
    have hteacher : (playTranscript S τ x).teacher = zs := by
      funext i
      exact hagree k (le_refl k) i
    rcases hhonest x τ hτHonest with ⟨i, hi⟩
    rw [playTranscript_student_eq_evalRound, hteacher] at hi
    exact hfail i hi

/-- Lift a `k₁`-round Student strategy to a `k₂`-round strategy by preserving the first `min k₁ k₂`
rounds and padding any extra rounds with the input variable `x`. -/
@[expose] def StudentTeacherStrategy.pad {L : Language.{0, 0}} {k₁ : ℕ}
    (S : StudentTeacherStrategy L k₁) (k₂ : ℕ) : StudentTeacherStrategy L k₂ where
  roundTerm i :=
    if hi : i.val < k₁ then S.roundTerm ⟨i.val, hi⟩
    else Term.var (Sum.inl ())

/-- Padding a winning strategy preserves winning in every structure `M`. -/
theorem StudentTeacherStrategy.winsIn_pad {L : Language.{0, 0}} {k₁ k₂ : ℕ}
    (S : StudentTeacherStrategy L k₁) (h : k₁ ≤ k₂)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) (M : Type) [L.Structure M]
    (hwin : S.winsIn φ M) : (S.pad k₂).winsIn φ M := by
  intro x zs
  let zs₁ : Fin k₁ → M := fun j => zs ⟨j.val, lt_of_lt_of_le j.isLt h⟩
  rcases hwin x zs₁ with ⟨i, hi⟩
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt h⟩, ?_⟩
  have heval : (S.pad k₂).evalRound x zs ⟨i.val, lt_of_lt_of_le i.isLt h⟩ =
      S.evalRound x zs₁ i := by
    unfold StudentTeacherStrategy.evalRound StudentTeacherStrategy.pad
    simp only [i.isLt, ↓reduceDIte]
    rfl
  rw [heval]
  exact hi

/-- Padding a winning strategy preserves winning over any theory `T`. -/
theorem StudentTeacherStrategy.winsOverTheory_pad {L : Language.{0, 0}} {k₁ k₂ : ℕ}
    (S : StudentTeacherStrategy L k₁) (h : k₁ ≤ k₂)
    (T : L.Theory) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit))
    (hwin : S.WinsOverTheory T φ) : (S.pad k₂).WinsOverTheory T φ :=
  fun M => S.winsIn_pad h φ M (hwin M)

/-- Existence of a winning Student strategy is monotone in the round count `k`. -/
theorem exists_winsOverTheory_mono {L : Language.{0, 0}} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (T : L.Theory) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) :
    (∃ S : StudentTeacherStrategy L k₁, S.WinsOverTheory T φ) →
      ∃ S : StudentTeacherStrategy L k₂, S.WinsOverTheory T φ := by
  rintro ⟨S, hS⟩
  exact ⟨S.pad k₂, S.winsOverTheory_pad h T φ hS⟩

/-- Build a 1-round Student strategy from a single witness term `t : L.Term Unit`. -/
@[expose] def StudentTeacherStrategy.ofSingleTerm {L : Language.{0, 0}} (t : L.Term Unit) :
    StudentTeacherStrategy L 1 where
  roundTerm _ := t.relabel Sum.inl

/-- Extract the single term `L.Term Unit` underlying a 1-round Student strategy. -/
@[expose] def StudentTeacherStrategy.toSingleTerm {L : Language.{0, 0}}
    (S : StudentTeacherStrategy L 1) : L.Term Unit :=
  (S.roundTerm 0).relabel (Sum.elim id Fin.elim0)

private theorem realize_toSingleTerm {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (S : StudentTeacherStrategy L 1) (x : M) (zs : Fin 1 → M) :
    S.evalRound x zs 0 = S.toSingleTerm.realize (fun _ => x) := by
  unfold StudentTeacherStrategy.evalRound StudentTeacherStrategy.toSingleTerm
  rw [Term.realize_relabel]
  congr 1
  funext u
  cases u with
  | inl _ => rfl
  | inr j => exact Fin.elim0 j

/-- 1-round Student winning in `M` is equivalent to universal single-term witnessing
`∀ x z : M, φ(x, t(x), z)`. -/
theorem winsIn_one_iff {L : Language.{0, 0}} (S : StudentTeacherStrategy L 1)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) (M : Type) [L.Structure M] :
    S.winsIn φ M ↔
      ∀ x z : M, φ.Realize (Sum.elim
        (Sum.elim (fun _ => x) (fun _ => S.toSingleTerm.realize (fun _ => x)))
        (fun _ => z)) := by
  constructor
  · intro hwin x z
    rcases hwin x (fun _ => z) with ⟨i, hi⟩
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    rw [realize_toSingleTerm] at hi
    exact hi
  · intro h x zs
    refine ⟨0, ?_⟩
    rw [realize_toSingleTerm]
    exact h x (zs 0)

/-- Existence of a winning 1-round Student strategy over `T` is equivalent to single-term
witnessing `∃ t : L.Term Unit, ∀ M ⊨ T, ∀ x z, φ(x, t(x), z)`. -/
theorem exists_winsOverTheory_one_iff {L : Language.{0, 0}} (T : L.Theory)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) :
    (∃ S : StudentTeacherStrategy L 1, S.WinsOverTheory T φ) ↔
      ∃ t : L.Term Unit, ∀ (M : T.ModelType.{0, 0, 0}) (x z : M),
        φ.Realize (Sum.elim (Sum.elim (fun _ => x) (fun _ => t.realize (fun _ => x)))
          (fun _ => z)) := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S.toSingleTerm, fun M => (winsIn_one_iff S φ M).mp (hS M)⟩
  · rintro ⟨t, ht⟩
    refine ⟨StudentTeacherStrategy.ofSingleTerm t, fun M => ?_⟩
    rw [winsIn_one_iff]
    intro x z
    have hrel : (StudentTeacherStrategy.ofSingleTerm t).toSingleTerm.realize (fun _ => x) =
        t.realize (fun _ => x) := by
      unfold StudentTeacherStrategy.toSingleTerm StudentTeacherStrategy.ofSingleTerm
      rw [Term.realize_relabel, Term.realize_relabel]
      rfl
    rw [hrel]
    exact ht M x z

/-- Collapse a `k`-round Student strategy to `k` unary Herbrand terms by substituting `x` for all
Teacher counterexample variables `z_j`. -/
@[expose] def StudentTeacherStrategy.toHerbrandTerms {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) : Fin k → L.Term Unit :=
  fun i => (S.roundTerm i).relabel (fun _ => ())

/-- For a `z`-independent formula `ψ.relabel Sum.inl`, any winning `k`-round Student strategy
directly yields a valid `k`-term Herbrand disjunction `T ⊨ᵇ herbrandDisjunction ψ ts`. -/
theorem herbrandDisjunction_of_winsOverTheory_relabel {L : Language.{0, 0}} {k : ℕ}
    (T : L.Theory) (ψ : L.Formula (Unit ⊕ Unit)) (S : StudentTeacherStrategy L k)
    (hwin : S.WinsOverTheory T (Formula.relabel Sum.inl ψ)) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T (herbrandDisjunction ψ S.toHerbrandTerms) := by
  rw [Theory.models_sentence_iff]
  intro M
  unfold herbrandDisjunction
  rw [realize_closeAll]
  intro v
  rw [Formula.realize_iSup]
  rcases hwin M (v ()) (fun _ => v ()) with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rw [Formula.realize_relabel] at hi
  change BoundedFormula.Realize (ψ.subst _) v Fin.elim0
  rw [BoundedFormula.realize_subst]
  have hfn : (fun a : Unit ⊕ Unit => Term.realize v
        (Sum.elim (fun _ => Term.var ()) (fun _ => S.toHerbrandTerms i) a)) =
      (Sum.elim (Sum.elim (fun _ => v ()) (fun _ => S.evalRound (v ()) (fun _ => v ()) i))
        (fun _ : Unit => v ())) ∘ Sum.inl := by
    funext a
    cases a with
    | inl u =>
      have hu : u = () := Subsingleton.elim u ()
      subst hu
      rfl
    | inr _ =>
      dsimp only [Function.comp_apply, Sum.elim_inr]
      unfold StudentTeacherStrategy.toHerbrandTerms StudentTeacherStrategy.evalRound
      rw [Term.realize_relabel]
      congr 1
      funext w
      cases w <;> rfl
  rw [hfn]
  exact hi

/-- No `0`-round Student strategy can win in a nonempty structure `M`. -/
theorem not_winsIn_zero {L : Language.{0, 0}} (S : StudentTeacherStrategy L 0)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) (M : Type) [L.Structure M] [Nonempty M] :
    ¬ S.winsIn φ M := by
  intro hwin
  obtain ⟨x⟩ := ‹Nonempty M›
  rcases hwin x Fin.elim0 with ⟨i, _⟩
  exact Fin.elim0 i

/-- No `0`-round Student strategy can win over a satisfiable theory `T`. -/
theorem not_winsOverTheory_zero {L : Language.{0, 0}} (S : StudentTeacherStrategy L 0)
    (T : L.Theory) (hT : T.IsSatisfiable) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) :
    ¬ S.WinsOverTheory T φ := by
  intro hwin
  rcases hT with ⟨M⟩
  exact not_winsIn_zero S φ M (hwin M)

/-- Winning over `T₁` implies winning over any stronger theory `T₂ ⊇ T₁`. -/
theorem winsOverTheory_mono_theory {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) {T₁ T₂ : L.Theory} (hsub : T₁ ⊆ T₂)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) (hwin : S.WinsOverTheory T₁ φ) :
    S.WinsOverTheory T₂ φ := by
  intro M
  have hM1 : M ⊨ T₁ := Theory.Model.mono M.is_model hsub
  let M₁ : T₁.ModelType.{0, 0, 0} :=
    @Theory.ModelType.of L T₁ M M.struc hM1 M.nonempty'
  exact hwin M₁

/-- Translate a `k`-round Student strategy along a language homomorphism `f : L₁ →ᴸ L₂`. -/
@[expose] def StudentTeacherStrategy.onLHom {L₁ L₂ : Language.{0, 0}} {k : ℕ}
    (f : L₁ →ᴸ L₂) (S : StudentTeacherStrategy L₁ k) : StudentTeacherStrategy L₂ k where
  roundTerm i := f.onTerm (S.roundTerm i)

/-- Under an expansion `f : L₁ →ᴸ L₂` on `M`, `onLHom` preserves round evaluation. -/
theorem StudentTeacherStrategy.evalRound_onLHom {L₁ L₂ : Language.{0, 0}} {k : ℕ}
    (f : L₁ →ᴸ L₂) (S : StudentTeacherStrategy L₁ k) {M : Type}
    [L₁.Structure M] [L₂.Structure M] [f.IsExpansionOn M]
    (x : M) (zs : Fin k → M) (i : Fin k) :
    (S.onLHom f).evalRound x zs i = S.evalRound x zs i := by
  unfold StudentTeacherStrategy.evalRound StudentTeacherStrategy.onLHom
  exact f.realize_onTerm (S.roundTerm i) _

/-- Under an expansion `f : L₁ →ᴸ L₂` on `M`, `S.onLHom f` wins for `f.onFormula φ` iff
`S` wins for `φ`. -/
theorem StudentTeacherStrategy.winsIn_onLHom {L₁ L₂ : Language.{0, 0}} {k : ℕ}
    (f : L₁ →ᴸ L₂) (S : StudentTeacherStrategy L₁ k)
    (φ : L₁.Formula ((Unit ⊕ Unit) ⊕ Unit)) (M : Type)
    [L₁.Structure M] [L₂.Structure M] [f.IsExpansionOn M] :
    (S.onLHom f).winsIn (f.onFormula φ) M ↔ S.winsIn φ M := by
  unfold StudentTeacherStrategy.winsIn
  refine forall_congr' fun x => forall_congr' fun zs => exists_congr fun i => ?_
  rw [S.evalRound_onLHom f x zs i]
  exact f.realize_onFormula φ

/-- Lifting a winning strategy along a theory interpretation `f.onTheory T₁ ⊆ T₂`. -/
theorem StudentTeacherStrategy.winsOverTheory_onLHom {L₁ L₂ : Language.{0, 0}} {k : ℕ}
    (f : L₁ →ᴸ L₂) (S : StudentTeacherStrategy L₁ k)
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (hsub : f.onTheory T₁ ⊆ T₂)
    (φ : L₁.Formula ((Unit ⊕ Unit) ⊕ Unit)) (hwin : S.WinsOverTheory T₁ φ) :
    (S.onLHom f).WinsOverTheory T₂ (f.onFormula φ) := by
  intro M₂
  let _ : L₁.Structure M₂ := f.reduct M₂
  have _ : f.IsExpansionOn M₂ := f.isExpansionOn_reduct M₂
  have hM2_on : M₂ ⊨ f.onTheory T₁ := Theory.Model.mono M₂.is_model hsub
  have hM1 : M₂ ⊨ T₁ := (f.onTheory_model T₁).mp hM2_on
  let M₁ : T₁.ModelType.{0, 0, 0} :=
    @Theory.ModelType.of L₁ T₁ M₂ (f.reduct M₂) hM1 M₂.nonempty'
  exact (S.winsIn_onLHom f φ M₂).mpr (hwin M₁)

/-- Any `L`-homomorphism commutes with `StudentTeacherStrategy.evalRound`. -/
theorem StudentTeacherStrategy.evalRound_homClass {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) {M N : Type} [L.Structure M] [L.Structure N]
    {F : Type*} [FunLike F M N] [L.HomClass F M N] (g : F)
    (x : M) (zs : Fin k → M) (i : Fin k) :
    S.evalRound (g x) (g ∘ zs) i = g (S.evalRound x zs i) := by
  unfold StudentTeacherStrategy.evalRound
  have hcomp :
      Sum.elim (fun _ : Unit => g x)
        (fun j : Fin i.val => (g ∘ zs) ⟨j.val, lt_trans j.isLt i.isLt⟩) =
      g ∘ Sum.elim (fun _ : Unit => x)
        (fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
    funext u
    cases u <;> rfl
  rw [hcomp]
  exact HomClass.realize_term g

/-- Winning strategies for quantifier-free formulas inherit downward along any `L`-embedding
(in particular, to every substructure). -/
theorem StudentTeacherStrategy.winsIn_of_embedding_isQF {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) {φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)} (hφ : φ.IsQF)
    {M N : Type} [L.Structure M] [L.Structure N]
    {F : Type*} [FunLike F M N] [EmbeddingLike F M N] [L.StrongHomClass F M N] (g : F)
    (hwin : S.winsIn φ N) : S.winsIn φ M := by
  intro x zs
  rcases hwin (g x) (g ∘ zs) with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rw [S.evalRound_homClass g x zs i] at hi
  have hcomp :
      Sum.elim (Sum.elim (fun _ : Unit => g x) (fun _ : Unit => g (S.evalRound x zs i)))
        (fun _ : Unit => (g ∘ zs) i) =
      g ∘ Sum.elim (Sum.elim (fun _ : Unit => x) (fun _ : Unit => S.evalRound x zs i))
        (fun _ : Unit => zs i) := by
    funext u
    rcases u with (_ | _) | _ <;> rfl
  rw [hcomp] at hi
  have h0 : (⇑g ∘ (Fin.elim0 : Fin 0 → M)) = (Fin.elim0 : Fin 0 → N) :=
    funext fun j => Fin.elim0 j
  have hrew := hφ.realize_embedding g (v := Sum.elim (Sum.elim (fun _ => x)
    (fun _ => S.evalRound x zs i)) (fun _ => zs i)) (xs := Fin.elim0)
  rw [h0] at hrew
  exact hrew.mp hi

/-- Winning a `k`-round KPT game is invariant under `L`-isomorphisms `M ≃[L] N` for arbitrary
formulas `φ`. -/
theorem StudentTeacherStrategy.winsIn_iff_of_equiv {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit))
    {M N : Type} [L.Structure M] [L.Structure N] (g : M ≃[L] N) :
    S.winsIn φ M ↔ S.winsIn φ N := by
  have hdir : ∀ {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B),
      S.winsIn φ B → S.winsIn φ A := by
    intro A B _ _ e hwin x zs
    rcases hwin (e x) (e ∘ zs) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [S.evalRound_homClass e x zs i] at hi
    have hcomp :
        Sum.elim (Sum.elim (fun _ : Unit => e x) (fun _ : Unit => e (S.evalRound x zs i)))
          (fun _ : Unit => (e ∘ zs) i) =
        e ∘ Sum.elim (Sum.elim (fun _ : Unit => x) (fun _ : Unit => S.evalRound x zs i))
          (fun _ : Unit => zs i) := by
      funext u
      rcases u with (_ | _) | _ <;> rfl
    rw [hcomp] at hi
    exact (StrongHomClass.realize_formula e φ).mp hi
  exact ⟨hdir g.symm, hdir g⟩

/-- Sequential concatenation `S₁.append S₂` of a `k₁`-round strategy and a `k₂`-round strategy:
executes `S₁` on rounds `0 .. k₁ - 1` and `S₂` on rounds `k₁ .. k₁ + k₂ - 1`. -/
@[expose] def StudentTeacherStrategy.append {L : Language.{0, 0}} {k₁ k₂ : ℕ}
    (S₁ : StudentTeacherStrategy L k₁) (S₂ : StudentTeacherStrategy L k₂) :
    StudentTeacherStrategy L (k₁ + k₂) where
  roundTerm i :=
    if hi : i.val < k₁ then
      S₁.roundTerm ⟨i.val, hi⟩
    else
      (S₂.roundTerm ⟨i.val - k₁, by omega⟩).relabel
        (Sum.map id (fun j : Fin (i.val - k₁) => (⟨k₁ + j.val, by omega⟩ : Fin i.val)))

/-- On the first `k₁` rounds, `(S₁.append S₂).evalRound` agrees with `S₁.evalRound`. -/
theorem StudentTeacherStrategy.evalRound_append_left {L : Language.{0, 0}} {k₁ k₂ : ℕ}
    (S₁ : StudentTeacherStrategy L k₁) (S₂ : StudentTeacherStrategy L k₂)
    {M : Type} [L.Structure M] (x : M) (zs : Fin (k₁ + k₂) → M) (i : Fin k₁) :
    (S₁.append S₂).evalRound x zs ⟨i.val, by omega⟩ =
      S₁.evalRound x (fun j : Fin k₁ => zs ⟨j.val, by omega⟩) i := by
  unfold StudentTeacherStrategy.evalRound StudentTeacherStrategy.append
  simp only [i.isLt, ↓reduceDIte]

/-- On the remaining `k₂` rounds, `(S₁.append S₂).evalRound` agrees with `S₂.evalRound` evaluated
on the suffix counterexample stream `j ↦ zs (k₁ + j)`. -/
theorem StudentTeacherStrategy.evalRound_append_right {L : Language.{0, 0}} {k₁ k₂ : ℕ}
    (S₁ : StudentTeacherStrategy L k₁) (S₂ : StudentTeacherStrategy L k₂)
    {M : Type} [L.Structure M] (x : M) (zs : Fin (k₁ + k₂) → M) (j : Fin k₂) :
    (S₁.append S₂).evalRound x zs ⟨k₁ + j.val, by omega⟩ =
      S₂.evalRound x (fun r : Fin k₂ => zs ⟨k₁ + r.val, by omega⟩) j := by
  unfold StudentTeacherStrategy.evalRound StudentTeacherStrategy.append
  have hnot : ¬ (k₁ + j.val < k₁) := by omega
  simp only [hnot, ↓reduceDIte]
  rw [Term.realize_relabel]
  have hgen : ∀ (m : ℕ) (hm : m < k₂) (heq : m = j.val),
      (S₂.roundTerm ⟨m, hm⟩).realize
        (Sum.elim (fun _ => x)
          (fun r : Fin (k₁ + j.val) => zs ⟨r.val, lt_trans r.isLt (by omega)⟩) ∘
          Sum.map id (fun r : Fin m => (⟨k₁ + r.val, by omega⟩ : Fin (k₁ + j.val)))) =
      (S₂.roundTerm j).realize
        (Sum.elim (fun _ => x)
          (fun r : Fin j.val => zs ⟨k₁ + r.val, by omega⟩)) := by
    rintro _ hm rfl
    congr 1
    funext u
    cases u <;> rfl
  exact hgen (k₁ + j.val - k₁) (by omega) (Nat.add_sub_cancel_left k₁ j.val)

/-- Pointwise disjunctive case-splitting without conditional symbols: if for every `x : M`, either
`S₁` wins for `φ₁` at `x` or `S₂` wins for `φ₂` at `x`, then `S₁.append S₂` wins for `φ₁ ⊔ φ₂` in
`k₁ + k₂` rounds. -/
theorem StudentTeacherStrategy.winsIn_append_sup {L : Language.{0, 0}} {k₁ k₂ : ℕ}
    (S₁ : StudentTeacherStrategy L k₁) (S₂ : StudentTeacherStrategy L k₂)
    (φ₁ φ₂ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) (M : Type) [L.Structure M]
    (hsplit : ∀ x : M,
      (∀ zs₁ : Fin k₁ → M, ∃ i : Fin k₁,
        φ₁.Realize (Sum.elim (Sum.elim (fun _ => x) (fun _ => S₁.evalRound x zs₁ i))
          (fun _ => zs₁ i))) ∨
      (∀ zs₂ : Fin k₂ → M, ∃ j : Fin k₂,
        φ₂.Realize (Sum.elim (Sum.elim (fun _ => x) (fun _ => S₂.evalRound x zs₂ j))
          (fun _ => zs₂ j)))) :
    (S₁.append S₂).winsIn (φ₁ ⊔ φ₂) M := by
  intro x zs
  rcases hsplit x with h1 | h2
  · rcases h1 (fun r : Fin k₁ => zs ⟨r.val, by omega⟩) with ⟨i, hi⟩
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    rw [S₁.evalRound_append_left S₂ x zs i]
    change BoundedFormula.Realize (φ₁ ⊔ φ₂) _ Fin.elim0
    rw [BoundedFormula.realize_sup]
    exact Or.inl hi
  · rcases h2 (fun r : Fin k₂ => zs ⟨k₁ + r.val, by omega⟩) with ⟨j, hj⟩
    refine ⟨⟨k₁ + j.val, by omega⟩, ?_⟩
    rw [S₁.evalRound_append_right S₂ x zs j]
    change BoundedFormula.Realize (φ₁ ⊔ φ₂) _ Fin.elim0
    rw [BoundedFormula.realize_sup]
    exact Or.inr hj

/-! ## Section 4: Sharp Round-Count and Herbrand-Width Hierarchy Separations -/

/-! ### Part 4A: Unary-Chain KPT Hierarchy & Zero-Axiom `1`-vs-`2` Drinker Separation -/

/-- Purely relational language with `n` unary predicates `P₀, …, P_{n-1}` and zero functions. -/
@[expose] def chainLang (n : ℕ) : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 1 => Fin n
    | _ => PEmpty

private theorem chainLang_term_isVar {n : ℕ} {α : Type*} (t : (chainLang n).Term α) :
    ∃ a : α, t = Term.var a := by
  cases t with
  | var a => exact ⟨a, rfl⟩
  | func f _ => exact PEmpty.elim f

/-- Interpretation of the `j`-th unary predicate `P_j(u)` in a `chainLang n`-structure `M`. -/
@[expose] def chainHolds {n : ℕ} {M : Type*} [(chainLang n).Structure M] (j : Fin n) (u : M) :
    Prop :=
  @Structure.RelMap (chainLang n) M _ 1 j (fun _ => u)

/-- Unary atomic formula `P_j(u)` in `chainLang n`. -/
@[expose] def chainRel (n : ℕ) (j : Fin n) {α : Type} (u : α) : (chainLang n).Formula α :=
  BoundedFormula.rel (l := 1) j (fun _ => Term.var (Sum.inl u))

private theorem chainRel_isQF (n : ℕ) (j : Fin n) {α : Type} (u : α) :
    (chainRel n j u).IsQF :=
  (BoundedFormula.IsAtomic.rel (L := chainLang n) (l := 1) j _).isQF

private theorem realize_chainRel {n : ℕ} (j : Fin n) {α : Type} (u : α)
    {M : Type*} [(chainLang n).Structure M] (v : α → M) :
    (chainRel n j u).Realize v ↔ chainHolds j (v u) :=
  Iff.rfl

/-- Universal monotonicity axiom `∀ u, P_{j+1}(u) → P_j(u)` for `j : Fin (n - 1)`. -/
@[expose] def chainAxiom (n : ℕ) (j : Fin (n - 1)) : (chainLang n).Sentence :=
  ∀' (BoundedFormula.rel (l := 1) (⟨j.val + 1, by omega⟩ : Fin n)
        (fun _ => Term.var (Sum.inr 0)) ⟹
      BoundedFormula.rel (l := 1) (⟨j.val, by omega⟩ : Fin n)
        (fun _ => Term.var (Sum.inr 0)))

private theorem chainAxiom_isUniversal (n : ℕ) (j : Fin (n - 1)) :
    (chainAxiom n j).IsUniversal := by
  unfold chainAxiom
  exact (BoundedFormula.IsQF.imp
    (BoundedFormula.IsAtomic.rel (L := chainLang n) (l := 1) _ _).isQF
    (BoundedFormula.IsAtomic.rel (L := chainLang n) (l := 1) _ _).isQF).isUniversal.all

private theorem realize_chainAxiom {n : ℕ} (j : Fin (n - 1))
    {M : Type*} [(chainLang n).Structure M] :
    M ⊨ chainAxiom n j ↔
      ∀ u : M,
        chainHolds (⟨j.val + 1, by omega⟩ : Fin n) u →
        chainHolds (⟨j.val, by omega⟩ : Fin n) u := by
  change BoundedFormula.Realize (chainAxiom n j) Empty.elim Fin.elim0 ↔ _
  unfold chainAxiom chainHolds
  rw [BoundedFormula.realize_all]
  refine forall_congr' fun u => ?_
  rw [BoundedFormula.realize_imp]
  change (@Structure.RelMap (chainLang n) M _ 1 ⟨j.val + 1, by omega⟩
      (fun _ => Term.realize (Sum.elim Empty.elim (Fin.snoc Fin.elim0 u))
        (Term.var (Sum.inr (0 : Fin 1)))) →
    @Structure.RelMap (chainLang n) M _ 1 ⟨j.val, by omega⟩
      (fun _ => Term.realize (Sum.elim Empty.elim (Fin.snoc Fin.elim0 u))
        (Term.var (Sum.inr (0 : Fin 1))))) ↔ _
  have h0 : Fin.snoc (α := fun _ => M) Fin.elim0 u (0 : Fin 1) = u := by
    change Fin.snoc (α := fun _ => M) Fin.elim0 u (Fin.last 0) = u
    exact Fin.snoc_last (α := fun _ => M) u Fin.elim0
  simp only [Term.realize_var, Sum.elim_inr, h0]

/-- Universal theory asserting the linear inclusion chain `P_{n-1} ⊆ … ⊆ P₁ ⊆ P₀`. -/
@[expose] def chainTheory (n : ℕ) : (chainLang n).Theory :=
  Set.range (chainAxiom n)

/-- `chainTheory n` is a universal theory for every `n : ℕ`. -/
theorem chainTheory_isUniversal (n : ℕ) : (chainTheory n).IsUniversal :=
  ⟨by
    rintro σ ⟨j, rfl⟩
    exact chainAxiom_isUniversal n j⟩

/-- At `n = 1`, `chainTheory 1` is the empty theory `∅`. -/
theorem chainTheory_one_eq_empty : chainTheory 1 = ∅ := by
  ext σ
  simp only [chainTheory, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
  intro j
  exact Fin.elim0 j

/-- Prefix conjunction `⋀_{j < m} (P_j(z) → P_j(y))` built explicitly for `m ≤ n`. -/
@[expose] def chainFormulaPrefix (n : ℕ) : (m : ℕ) → m ≤ n →
    (chainLang n).Formula ((Unit ⊕ Unit) ⊕ Unit)
  | 0, _ => ⊤
  | m + 1, hm =>
      chainFormulaPrefix n m (Nat.le_of_succ_le hm) ⊓
        (chainRel n ⟨m, hm⟩ (Sum.inr ()) ⟹ chainRel n ⟨m, hm⟩ (Sum.inl (Sum.inr ())))

/-- Quantifier-free formula `φ_n(x, y, z) := ⋀_{j < n} (P_j(z) → P_j(y))`. -/
@[expose] def chainFormula (n : ℕ) : (chainLang n).Formula ((Unit ⊕ Unit) ⊕ Unit) :=
  chainFormulaPrefix n n (le_refl n)

private theorem chainFormulaPrefix_isQF (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n), (chainFormulaPrefix n m hm).IsQF
  | 0, _ => BoundedFormula.IsQF.top
  | m + 1, hm =>
      BoundedFormula.IsQF.inf (chainFormulaPrefix_isQF n m (Nat.le_of_succ_le hm))
        (BoundedFormula.IsQF.imp (chainRel_isQF n ⟨m, hm⟩ _) (chainRel_isQF n ⟨m, hm⟩ _))

/-- `chainFormula n` is quantifier-free for every `n : ℕ`. -/
theorem chainFormula_isQF (n : ℕ) : (chainFormula n).IsQF :=
  chainFormulaPrefix_isQF n n (le_refl n)

private theorem realize_chainFormulaPrefix {n : ℕ} {M : Type*} [(chainLang n).Structure M]
    (v : (Unit ⊕ Unit) ⊕ Unit → M) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (chainFormulaPrefix n m hm).Realize v ↔
        ∀ j : Fin n, j.val < m →
          chainHolds j (v (Sum.inr ())) →
          chainHolds j (v (Sum.inl (Sum.inr ()))) := by
  intro m
  induction m with
  | zero =>
    intro _
    change BoundedFormula.Realize (⊤ : (chainLang n).BoundedFormula _ 0) v Fin.elim0 ↔ _
    simp only [BoundedFormula.realize_top, Nat.not_lt_zero, IsEmpty.forall_iff]
    exact ⟨fun _ _ => trivial, fun _ => trivial⟩
  | succ m ih =>
    intro hm
    unfold chainFormulaPrefix
    change BoundedFormula.Realize ((chainFormulaPrefix n m (Nat.le_of_succ_le hm)) ⊓ _)
      v Fin.elim0 ↔ _
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_imp]
    have h1 := ih (Nat.le_of_succ_le hm)
    have h2 := realize_chainRel (n := n) ⟨m, hm⟩ (Sum.inr ()) v
    have h3 := realize_chainRel (n := n) ⟨m, hm⟩ (Sum.inl (Sum.inr ())) v
    change (chainFormulaPrefix n m (Nat.le_of_succ_le hm)).Realize v ∧
      ((chainRel n ⟨m, hm⟩ (Sum.inr ())).Realize v →
        (chainRel n ⟨m, hm⟩ (Sum.inl (Sum.inr ()))).Realize v) ↔ _
    rw [h1, h2, h3]
    constructor
    · rintro ⟨hprev, hlast⟩ j hj
      by_cases hlt : j.val < m
      · exact hprev j hlt
      · have heq : j = ⟨m, hm⟩ := by ext; dsimp; omega
        subst heq
        exact hlast
    · intro hall
      exact ⟨fun j hj => hall j (by omega), hall ⟨m, hm⟩ (Nat.lt_succ_self m)⟩

/-- Realization of `chainFormula n` at `(x, y, z)`. -/
theorem realize_chainFormula {n : ℕ} {M : Type*} [(chainLang n).Structure M]
    (x y z : M) :
    (chainFormula n).Realize (Sum.elim (Sum.elim (fun _ => x) (fun _ => y)) (fun _ => z)) ↔
      ∀ j : Fin n, chainHolds j z → chainHolds j y := by
  unfold chainFormula
  rw [realize_chainFormulaPrefix]
  simp only [Fin.is_lt, forall_true_left, Sum.elim_inr, Sum.elim_inl]

private theorem chainTheory_mono_rel {n : ℕ} {M : Type*} [(chainLang n).Structure M]
    [M ⊨ chainTheory n] {i j : Fin n} (hij : i.val ≤ j.val) (u : M)
    (hj : chainHolds j u) :
    chainHolds i u := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero =>
    have heq : i = j := by ext; omega
    subst heq
    exact hj
  | succ d ih =>
    have hjlt : j.val < n := j.isLt
    have hlt : i.val + d < n - 1 := by omega
    let step : Fin (n - 1) := ⟨i.val + d, hlt⟩
    have hax : M ⊨ chainAxiom n step :=
      Theory.realize_sentence_of_mem (chainTheory n) ⟨step, rfl⟩
    have hstep := (realize_chainAxiom step).mp hax u
    have hjEq : (⟨step.val + 1, by omega⟩ : Fin n) = j := by ext; dsimp [step]; omega
    rw [hjEq] at hstep
    have hprev : chainHolds (⟨i.val + d, by omega⟩ : Fin n) u := hstep hj
    exact ih (j := ⟨i.val + d, by omega⟩) (by dsimp; omega) hprev rfl

/-- `chainTheory n` entails the `∀ x ∃ y ∀ z` sentence for `chainFormula n`. -/
theorem chainTheory_models_forall_exists_forall (n : ℕ) :
    Theory.ModelsBoundedFormula.{0, 0, 0} (chainTheory n)
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit (chainFormula n)))) := by
  classical
  rw [Theory.models_sentence_iff]
  intro M
  rw [realize_closeAll]
  intro vx
  rw [Formula.realize_iExs]
  let hit : Finset (Fin n) := Finset.univ.filter fun j : Fin n => ∃ w : M, chainHolds j w
  by_cases hne : hit.Nonempty
  · let jmax : Fin n := hit.max' hne
    have hjmax_mem : jmax ∈ hit := Finset.max'_mem hit hne
    rcases (Finset.mem_filter.mp hjmax_mem).right with ⟨y, hy⟩
    refine ⟨fun _ => y, ?_⟩
    rw [Formula.realize_iAlls]
    intro vz
    have hEq : (Sum.elim (Sum.elim vx (fun _ : Unit => y)) vz : (Unit ⊕ Unit) ⊕ Unit → M) =
        Sum.elim (Sum.elim (fun _ => vx ()) (fun _ => y)) (fun _ => vz ()) := by
      funext a
      rcases a with (u | _) | u
      · have hu : u = () := Subsingleton.elim u (); subst hu; rfl
      · rfl
      · have hu : u = () := Subsingleton.elim u (); subst hu; rfl
    rw [hEq, realize_chainFormula]
    intro j hjz
    have hjmem : j ∈ hit := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨vz (), hjz⟩⟩
    exact chainTheory_mono_rel (Finset.le_max' hit j hjmem) y hy
  · refine ⟨fun _ => vx (), ?_⟩
    rw [Formula.realize_iAlls]
    intro vz
    have hEq : (Sum.elim (Sum.elim vx (fun _ : Unit => vx ())) vz : (Unit ⊕ Unit) ⊕ Unit → M) =
        Sum.elim (Sum.elim (fun _ => vx ()) (fun _ => vx ())) (fun _ => vz ()) := by
      funext a
      rcases a with (u | _) | u
      · have hu : u = () := Subsingleton.elim u (); subst hu; rfl
      · rfl
      · have hu : u = () := Subsingleton.elim u (); subst hu; rfl
    rw [hEq, realize_chainFormula]
    intro j hjz
    exfalso
    exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨vz (), hjz⟩⟩⟩

/-- Explicit `(n + 1)`-round Student strategy for `chainFormula n`: propose `x` at round `0`, and
propose the previous Teacher counterexample `z_{i-1}` at round `i`. -/
@[expose] def chainWinningStrategy (n : ℕ) : StudentTeacherStrategy (chainLang n) (n + 1) where
  roundTerm i :=
    if hi : 0 < i.val then
      Term.var (Sum.inr ⟨i.val - 1, by omega⟩)
    else
      Term.var (Sum.inl ())

/-- The explicit `(n + 1)`-round strategy `chainWinningStrategy n` wins over `chainTheory n`. -/
theorem chainWinningStrategy_winsOverTheory (n : ℕ) :
    (chainWinningStrategy n).WinsOverTheory (chainTheory n) (chainFormula n) := by
  classical
  intro M x zs
  by_contra hnot
  push Not at hnot
  have hfail : ∀ i : Fin (n + 1), ∃ j : Fin n,
      chainHolds j (zs i) ∧ ¬ chainHolds j ((chainWinningStrategy n).evalRound x zs i) := by
    intro i
    have hi := hnot i
    rw [realize_chainFormula] at hi
    push Not at hi
    exact hi
  have hclimb : ∀ (m : ℕ) (hm : m < n + 1) (j : Fin n), j.val ≤ m →
      chainHolds j (zs ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm j hj
      rcases hfail ⟨0, hm⟩ with ⟨j₀, hj₀, _⟩
      exact chainTheory_mono_rel (by omega) (zs ⟨0, hm⟩) hj₀
    | succ m ih =>
      intro hm j hj
      rcases hfail ⟨m + 1, hm⟩ with ⟨j₀, hj₀z, hj₀y⟩
      have heval : (chainWinningStrategy n).evalRound x zs ⟨m + 1, hm⟩ =
          zs ⟨m, by omega⟩ := by
        unfold StudentTeacherStrategy.evalRound chainWinningStrategy
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
        rfl
      rw [heval] at hj₀y
      have hgt : m < j₀.val := by
        by_contra hle
        exact hj₀y (ih (by omega) j₀ (by omega))
      exact chainTheory_mono_rel (by omega) (zs ⟨m + 1, hm⟩) hj₀z
  rcases hfail ⟨n, Nat.lt_succ_self n⟩ with ⟨j₀, _, hj₀y⟩
  cases n with
  | zero => exact Fin.elim0 j₀
  | succ m =>
    have heval : (chainWinningStrategy (m + 1)).evalRound x zs ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
        zs ⟨m, by omega⟩ := by
      unfold StudentTeacherStrategy.evalRound chainWinningStrategy
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
      rfl
    rw [heval] at hj₀y
    exact hj₀y (hclimb m (by omega) j₀ (by omega))

/-- The `(n + 1)`-element canonical separating structure `Fin (n + 1)` for `chainLang n`,
interpreting `P_j(a) ↔ j.val < a.val`. -/
@[expose, instance_reducible]
def chainModelStructure (n : ℕ) : (chainLang n).Structure (Fin (n + 1)) where
  funMap f := PEmpty.elim f
  RelMap := fun {l} r v =>
    match l, r with
    | 1, j => j.val < (v 0).val
    | 0, r => PEmpty.elim r
    | _ + 2, r => PEmpty.elim r

private theorem chainModel_models_chainTheory (n : ℕ) :
    @Theory.Model (chainLang n) (Fin (n + 1)) (chainModelStructure n) (chainTheory n) := by
  let _ : (chainLang n).Structure (Fin (n + 1)) := chainModelStructure n
  rw [Theory.model_iff]
  rintro σ ⟨j, rfl⟩
  rw [realize_chainAxiom]
  intro u hu
  change j.val < u.val
  change j.val + 1 < u.val at hu
  omega

/-- No `n`-round Student strategy wins for `chainFormula n` over `chainTheory n`. -/
theorem not_winsOverTheory_chain (n : ℕ) (S : StudentTeacherStrategy (chainLang n) n) :
    ¬ S.WinsOverTheory (chainTheory n) (chainFormula n) := by
  intro hwin
  let M : (chainTheory n).ModelType.{0, 0, 0} :=
    @Theory.ModelType.of (chainLang n) (chainTheory n) (Fin (n + 1))
      (chainModelStructure n) (chainModel_models_chainTheory n) ⟨0⟩
  let x : M := (0 : Fin (n + 1))
  let zs : Fin n → M := fun i => (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1))
  rcases hwin M x zs with ⟨i, hi⟩
  rw [realize_chainFormula] at hi
  have hle : (S.evalRound (M := M) x zs i : Fin (n + 1)).val ≤ i.val := by
    unfold StudentTeacherStrategy.evalRound
    rcases chainLang_term_isVar (S.roundTerm i) with ⟨a, ha⟩
    rw [ha]
    cases a with
    | inl _ =>
      simp only [Term.realize_var, Sum.elim_inl]
      exact Nat.zero_le i.val
    | inr j =>
      simp only [Term.realize_var, Sum.elim_inr]
      change j.val + 1 ≤ i.val
      omega
  have hz : chainHolds (M := M) i (zs i) := by
    change i.val < i.val + 1
    omega
  have hy : chainHolds (M := M) i (S.evalRound (M := M) x zs i) := hi i hz
  change i.val < (S.evalRound (M := M) x zs i : Fin (n + 1)).val at hy
  omega

/-- **Strict Infinite KPT Round Hierarchy**: for every `n : ℕ`, `chainTheory n` is a universal
theory, `chainFormula n` is quantifier-free, `chainTheory n ⊨ᵇ ∀ x ∃ y ∀ z, chainFormula n`,
there is an explicit winning `(n + 1)`-round Student strategy, and no `n`-round strategy wins. -/
theorem kpt_round_hierarchy_strict (n : ℕ) :
    (chainTheory n).IsUniversal ∧
    (chainFormula n).IsQF ∧
    Theory.ModelsBoundedFormula.{0, 0, 0} (chainTheory n)
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit (chainFormula n)))) ∧
    (∃ S : StudentTeacherStrategy (chainLang n) (n + 1),
      S.WinsOverTheory (chainTheory n) (chainFormula n)) ∧
    (¬ ∃ S : StudentTeacherStrategy (chainLang n) n,
      S.WinsOverTheory (chainTheory n) (chainFormula n)) := by
  refine ⟨chainTheory_isUniversal n, chainFormula_isQF n,
    chainTheory_models_forall_exists_forall n,
    ⟨chainWinningStrategy n, chainWinningStrategy_winsOverTheory n⟩, ?_⟩
  rintro ⟨S, hS⟩
  exact not_winsOverTheory_chain n S hS

/-- **Concrete `1`-vs-`2` KPT Round Separation over the Empty Theory**: for the universal Drinker
formula `P(z) → P(y)` over `∅`, `∅ ⊨ᵇ ∀ x ∃ y ∀ z φ`, the explicit 2-round strategy `(x, z₀)`
wins, and no 1-round strategy wins. -/
theorem kpt_one_vs_two_separation :
    (chainFormula 1).IsQF ∧
    Theory.ModelsBoundedFormula.{0, 0, 0} (∅ : (chainLang 1).Theory)
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit (chainFormula 1)))) ∧
    (chainWinningStrategy 1).WinsOverTheory (∅ : (chainLang 1).Theory) (chainFormula 1) ∧
    (¬ ∃ S : StudentTeacherStrategy (chainLang 1) 1,
      S.WinsOverTheory (∅ : (chainLang 1).Theory) (chainFormula 1)) := by
  rcases kpt_round_hierarchy_strict 1 with ⟨_, hqf, hmod, _, hno⟩
  have hwin := chainWinningStrategy_winsOverTheory 1
  rw [chainTheory_one_eq_empty] at hmod hno hwin
  exact ⟨hqf, hmod, hwin, hno⟩

/-! ### Part 4B: Fixed-Signature Strict `k`-Round KPT Hierarchy (`orderLang`) -/

/-- Pure binary-relation language with a single binary relation symbol and no function or constant
symbols. -/
@[expose] def orderLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => PUnit
    | _ => Empty

/-- The unique binary relation symbol of `orderLang`. -/
@[expose] def orderRelSym : orderLang.Relations 2 := PUnit.unit

private lemma realize_orderRelAtom {α M : Type} [orderLang.Structure M]
    (t₁ t₂ : orderLang.Term α) (v : α → M) :
    (Relations.formula (L := orderLang) orderRelSym ![t₁, t₂]).Realize v ↔
      Structure.RelMap orderRelSym ![t₁.realize v, t₂.realize v] := by
  unfold Relations.formula
  rw [Formula.Realize, BoundedFormula.realize_rel]
  refine iff_of_eq (congrArg (Structure.RelMap orderRelSym) ?_)
  funext i
  match i with
  | ⟨0, _⟩ => simp only [Term.realize_relabel]; rfl
  | ⟨1, _⟩ => simp only [Term.realize_relabel]; rfl

private lemma isQF_orderRelAtom {α : Type} (t₁ t₂ : orderLang.Term α) :
    (Relations.formula (L := orderLang) orderRelSym ![t₁, t₂]).IsQF := by
  unfold Relations.formula
  exact BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel _ _)

/-- Quantifier-free formula over `orderLang` asserting that `u₀, …, u_k` is not a strictly
descending `R`-chain of length `k`. -/
@[expose] def noChainFormula : (k : ℕ) → orderLang.Formula (Fin (k + 1))
  | 0 => BoundedFormula.falsum
  | k + 1 =>
    (noChainFormula k).relabel Fin.castSucc ⊔
      (Relations.formula (L := orderLang) orderRelSym
        ![Term.var (Fin.last (k + 1)), Term.var (Fin.last k).castSucc]).not

private lemma isQF_noChainFormula : ∀ k : ℕ, (noChainFormula k).IsQF
  | 0 => BoundedFormula.IsQF.falsum
  | k + 1 =>
    BoundedFormula.IsQF.sup ((isQF_noChainFormula k).relabel _)
      (isQF_orderRelAtom _ _).not

private lemma realize_noChainFormula {M : Type} [orderLang.Structure M] :
    ∀ (k : ℕ) (u : Fin (k + 1) → M),
      (noChainFormula k).Realize u ↔
        ∃ j : Fin k, ¬ Structure.RelMap orderRelSym ![u j.succ, u j.castSucc]
  | 0, _ => by
    constructor
    · intro h; exact False.elim h
    · rintro ⟨j, _⟩; exact Fin.elim0 j
  | k + 1, u => by
    change ((noChainFormula k).relabel Fin.castSucc ⊔
      (Relations.formula (L := orderLang) orderRelSym
        ![Term.var (Fin.last (k + 1)), Term.var (Fin.last k).castSucc]).not).Realize
        u ↔ _
    rw [Formula.Realize, BoundedFormula.realize_sup]
    change ((noChainFormula k).relabel Fin.castSucc).Realize u ∨
      ((Relations.formula (L := orderLang) orderRelSym
        ![Term.var (Fin.last (k + 1)), Term.var (Fin.last k).castSucc]).not).Realize
        u ↔ _
    rw [Formula.realize_relabel, realize_noChainFormula k, Formula.realize_not,
      realize_orderRelAtom]
    simp only [Term.realize_var]
    constructor
    · rintro (⟨j, hj⟩ | hlast)
      · exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last k, hlast⟩
    · rintro ⟨j, hj⟩
      refine Fin.lastCases ?_ (fun j0 h0 => Or.inl ⟨j0, h0⟩) j hj
      intro hlast
      exact Or.inr hlast

/-- Universal theory over `orderLang` asserting that there is no descending `R`-chain of length
`k` (i.e., `k + 1` vertices `u₀, …, u_k` with `R(u_{j+1}, u_j)` for all `j < k`). -/
@[expose] noncomputable def noChainTheory (k : ℕ) : orderLang.Theory :=
  {closeAll (Fin (k + 1)) (noChainFormula k)}

/-- `noChainTheory k` is a universal theory for every `k : ℕ`. -/
theorem isUniversal_noChainTheory (k : ℕ) : (noChainTheory k).IsUniversal :=
  ⟨by
    intro ψ hψ
    unfold noChainTheory at hψ
    rw [Set.mem_singleton_iff] at hψ
    subst hψ
    exact isUniversal_closeAll (Fin (k + 1)) (isQF_noChainFormula k)⟩

/-- Quantifier-free formula `¬ R(z, y)` expressing that `z` does not witness non-minimality of
`y`. -/
@[expose] def minElemFormula : orderLang.Formula ((Unit ⊕ Unit) ⊕ Unit) :=
  (Relations.formula (L := orderLang) orderRelSym
    ![Term.var (Sum.inr ()), Term.var (Sum.inl (Sum.inr ()))]).not

/-- `minElemFormula` is quantifier-free. -/
theorem minElemFormula_isQF : minElemFormula.IsQF :=
  (isQF_orderRelAtom _ _).not

/-- Explicit `(k + 1)`-round adaptive KPT strategy for `orderLang`: propose `x` in round `0`, and
propose the Teacher's previous counterexample `z_{i-1}` in round `i ≥ 1`. -/
@[expose] def chainStrategy (k : ℕ) : ∀ i : Fin (k + 1), orderLang.Term (Unit ⊕ Fin i.val) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => Term.var (Sum.inl ())
    | ⟨j + 1, _⟩ => Term.var (Sum.inr ⟨j, Nat.lt_succ_self j⟩)

/-- `noChainTheory (k + 1)` models the `(k + 1)`-round KPT disjunction of `minElemFormula` using
`chainStrategy k`. -/
theorem noChainTheory_models_kptDisjunction (k : ℕ) :
    Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory (k + 1))
      (kptDisjunction minElemFormula (chainStrategy k)) := by
  rw [Theory.models_sentence_iff]
  intro M
  rw [realize_kptDisjunction]
  intro x zs
  have hMod : (M : Type) ⊨ closeAll (Fin (k + 2)) (noChainFormula (k + 1)) :=
    (Theory.model_iff (noChainTheory (k + 1))).mp M.is_model _ (Set.mem_singleton _)
  let u : Fin (k + 2) → M := Fin.cons x zs
  have hu := (realize_noChainFormula (k + 1) u).mp
    ((realize_closeAll (Fin (k + 2)) _).mp hMod u)
  rcases hu with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  unfold minElemFormula
  rw [Formula.realize_not, realize_orderRelAtom]
  simp only [Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  have hval : (chainStrategy k j).realize
      (Sum.elim (fun _ => x) (fun r => zs ⟨r.val, lt_trans r.isLt j.isLt⟩)) = u j.castSucc := by
    rcases j with ⟨n, _⟩
    cases n with
    | zero => rfl
    | succ _ => rfl
  rw [hval]
  exact hj

/-- `noChainTheory (k + 1)` models `∀ x ∃ y ∀ z, ¬ R(z, y)`. -/
theorem noChainTheory_models_exists_min (k : ℕ) :
    Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory (k + 1))
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit minElemFormula))) := by
  have _ : (noChainTheory (k + 1)).IsUniversal := isUniversal_noChainTheory (k + 1)
  exact (kpt_witnessing_iff orderLang (noChainTheory (k + 1))
      minElemFormula minElemFormula_isQF).mpr
    ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), chainStrategy k,
      noChainTheory_models_kptDisjunction k⟩

@[instance_reducible]
private def finOrderStruct (k : ℕ) : orderLang.Structure (Fin (k + 1)) where
  funMap {_} f := Empty.elim f
  RelMap {n} R v :=
    match n, R with
    | 2, PUnit.unit => (v 0).val < (v 1).val

private lemma orderLang_term_is_var {α : Type} (t : orderLang.Term α) :
    ∃ a : α, t = Term.var a := by
  cases t with
  | var a => exact ⟨a, rfl⟩
  | func f _ => exact Empty.elim f

private lemma finOrder_models_noChain (k : ℕ) :
    let _ : orderLang.Structure (Fin (k + 1)) := finOrderStruct k
    (Fin (k + 1)) ⊨ noChainTheory (k + 1) := by
  let _ : orderLang.Structure (Fin (k + 1)) := finOrderStruct k
  refine ⟨fun ψ hψ => ?_⟩
  unfold noChainTheory at hψ
  rw [Set.mem_singleton_iff] at hψ
  subst hψ
  refine (realize_closeAll (Fin (k + 2)) _).mpr (fun u => ?_)
  rw [realize_noChainFormula]
  by_contra hAll
  push Not at hAll
  have hStep : ∀ (r : ℕ) (hr : r ≤ k + 1), (u ⟨r, Nat.lt_succ_of_le hr⟩).val + r ≤ (u 0).val := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [Nat.add_zero]
      exact le_refl _
    | succ r ih =>
      intro hr
      have hPrev := ih (Nat.le_of_succ_le hr)
      have hLt : (u ⟨r + 1, Nat.lt_succ_of_le hr⟩).val <
          (u ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩).val :=
        hAll ⟨r, hr⟩
      omega
  have hEnd := hStep (k + 1) (le_refl (k + 1))
  have hBound : (u 0).val < k + 1 := (u 0).isLt
  omega

/-- No `m`-round KPT strategy with `m ≤ k` can witness `minElemFormula` over
`noChainTheory (k + 1)` (refuted by `Fin (k + 1)` with `<`). -/
theorem noChainTheory_not_kpt_le (k m : ℕ) (hm : m ≤ k)
    (ts : ∀ i : Fin m, orderLang.Term (Unit ⊕ Fin i.val)) :
    ¬ Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory (k + 1))
        (kptDisjunction minElemFormula ts) := by
  intro hMod
  let _ : orderLang.Structure (Fin (k + 1)) := finOrderStruct k
  have _ : (Fin (k + 1)) ⊨ noChainTheory (k + 1) := finOrder_models_noChain k
  let M : (noChainTheory (k + 1)).ModelType.{0, 0, 0} :=
    Theory.ModelType.of (noChainTheory (k + 1)) (Fin (k + 1))
  have hDisj := (realize_kptDisjunction minElemFormula ts).mp
    ((Theory.models_sentence_iff (T := noChainTheory (k + 1))).mp hMod M)
  let x : Fin (k + 1) := Fin.last k
  let zs : Fin m → Fin (k + 1) := fun i => ⟨k - 1 - i.val, by omega⟩
  rcases hDisj x zs with ⟨i, hi⟩
  unfold minElemFormula at hi
  rw [Formula.realize_not, realize_orderRelAtom] at hi
  simp only [Term.realize_var] at hi
  rcases orderLang_term_is_var (ts i) with ⟨v, hv⟩
  rw [hv] at hi
  rcases v with ⟨⟩ | j
  · apply hi
    change (zs i).val < x.val
    dsimp only [zs, x, Fin.last]
    omega
  · apply hi
    change (zs i).val < (zs ⟨j.val, lt_trans j.isLt i.isLt⟩).val
    dsimp only [zs]
    have hjlt : j.val < i.val := j.isLt
    have hilt : i.val < m := i.isLt
    omega

/-- **Fixed-Signature Infinite Strict `k`-Round KPT Hierarchy**: over the fixed single-relation
language `orderLang`, for every `k : ℕ`, `noChainTheory (k + 1)` is universal and models
`∀ x ∃ y ∀ z, ¬ R(z, y)` with a `(k + 1)`-round KPT disjunction, yet no `m`-round KPT disjunction
exists for any `m ≤ k`. -/
theorem kpt_strict_round_hierarchy (k : ℕ) :
    (noChainTheory (k + 1)).IsUniversal ∧
    minElemFormula.IsQF ∧
    Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory (k + 1))
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit minElemFormula))) ∧
    (∃ ts : ∀ i : Fin (k + 1), orderLang.Term (Unit ⊕ Fin i.val),
      Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory (k + 1))
        (kptDisjunction minElemFormula ts)) ∧
    (∀ (m : ℕ), m ≤ k → ∀ (ts : ∀ i : Fin m, orderLang.Term (Unit ⊕ Fin i.val)),
      ¬ Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory (k + 1))
        (kptDisjunction minElemFormula ts)) :=
  ⟨isUniversal_noChainTheory (k + 1),
    minElemFormula_isQF,
    noChainTheory_models_exists_min k,
    ⟨chainStrategy k, noChainTheory_models_kptDisjunction k⟩,
    fun m hm ts => noChainTheory_not_kpt_le k m hm ts⟩

/-! ### Part 4C: Arbitrary-Width Herbrand Hierarchy Separation (`k ≤ N` Fails, `N + 1` Succeeds) -/

/-- The language with `N + 1` constant symbols indexed by `Fin (N + 1)`. -/
abbrev finConstLang (N : ℕ) : Language.{0, 0} := Language.constantsOn (Fin (N + 1))

/-- Constant term for `c : Fin (N + 1)` in `finConstLang N`. -/
abbrev finConstTerm {N : ℕ} {α : Type} (c : Fin (N + 1)) : (finConstLang N).Term α :=
  Constants.term (L := finConstLang N) c

/-- The universal theory asserting all `N + 1` constants of `finConstLang N` are distinct. -/
@[expose] def finConstDistinctTheory (N : ℕ) : (finConstLang N).Theory :=
  {ψ | ∃ (a b : Fin (N + 1)), a ≠ b ∧
    ψ = ((finConstTerm (N := N) (α := Empty) a).equal
      (finConstTerm (N := N) (α := Empty) b)).not}

/-- The quantifier-free formula asserting that `y` is distinct from all `N` inputs
`x₀, …, x_{N-1}`. -/
@[expose] noncomputable def distinctFromAllFormula (N : ℕ) :
    (finConstLang N).Formula (Fin N ⊕ Unit) :=
  Formula.iInf fun r : Fin N =>
    ((Term.var (Sum.inl r) : (finConstLang N).Term (Fin N ⊕ Unit)).equal
      (Term.var (Sum.inr ()))).not

private theorem isQF_foldr_inf {L : Language} {α : Type} {n : ℕ}
    (l : List (L.BoundedFormula α n)) (hl : ∀ φ ∈ l, φ.IsQF) :
    (List.foldr (fun φ ψ => φ ⊓ ψ) ⊤ l).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons hd tl ih =>
    exact BoundedFormula.IsQF.inf (hl hd (List.mem_cons_self ..))
      (ih fun φ hφ => hl φ (List.mem_cons_of_mem hd hφ))

/-- `finConstDistinctTheory N` is a universal theory for every `N : ℕ`. -/
theorem isUniversal_finConstDistinctTheory (N : ℕ) :
    (finConstDistinctTheory N).IsUniversal :=
  ⟨by
    intro ψ hψ
    rcases hψ with ⟨a, b, _, rfl⟩
    exact BoundedFormula.IsUniversal.of_isQF
      (BoundedFormula.IsQF.imp (BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.equal _ _))
        BoundedFormula.IsQF.falsum)⟩

/-- `distinctFromAllFormula N` is quantifier-free for every `N : ℕ`. -/
theorem isQF_distinctFromAllFormula (N : ℕ) : (distinctFromAllFormula N).IsQF := by
  unfold distinctFromAllFormula Formula.iInf BoundedFormula.iInf
  refine isQF_foldr_inf _ ?_
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨r, _, rfl⟩
  exact BoundedFormula.IsQF.imp
    (BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.equal _ _))
    BoundedFormula.IsQF.falsum

private theorem realize_finConstTerm {N : ℕ} {M : Type} [(finConstLang N).Structure M]
    {α : Type} (v : α → M) (c : Fin (N + 1)) :
    Term.realize v (finConstTerm (N := N) c) =
      Structure.funMap (L := finConstLang N) (M := M) (n := 0) c Fin.elim0 := by
  simp only [finConstTerm, Constants.term, Term.realize]
  congr 1
  funext i
  exact i.elim0

private theorem finConst_injective_of_model (N : ℕ)
    (M : (finConstDistinctTheory N).ModelType.{0, 0, 0}) :
    Function.Injective (fun c : Fin (N + 1) =>
      Structure.funMap (L := finConstLang N) (M := M) (n := 0) c Fin.elim0) := by
  intro a b hab
  by_contra hne
  have hmem : ((finConstTerm (N := N) (α := Empty) a).equal
      (finConstTerm (N := N) (α := Empty) b)).not ∈ finConstDistinctTheory N :=
    ⟨a, b, hne, rfl⟩
  have hreal : (M : Type) ⊨ ((finConstTerm (N := N) (α := Empty) a).equal
      (finConstTerm (N := N) (α := Empty) b)).not :=
    (Theory.model_iff (finConstDistinctTheory N)).mp M.is_model _ hmem
  change Formula.Realize _ (default : Empty → M) at hreal
  apply Formula.realize_not.mp hreal
  rw [Formula.realize_equal, realize_finConstTerm, realize_finConstTerm]
  exact hab

/-- **Quantitative Arbitrary-Width Herbrand Hierarchy Separation**: for every `N : ℕ`, over the
universal theory `finConstDistinctTheory N` of `N + 1` distinct constants,
`finConstDistinctTheory N ⊨ᵇ ∀ x : Fin N → _, ∃ y, ∀ r, x r ≠ y`, the explicit `(N + 1)`-term
Herbrand disjunction succeeds, and no `k`-term Herbrand disjunction with `k ≤ N` is valid. -/
theorem herbrand_finConst_width_separation (N : ℕ) :
    Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory N)
        (closeAll (Fin N) (Formula.iExs Unit (distinctFromAllFormula N))) ∧
      Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory N)
        (mvHerbrandDisjunction (distinctFromAllFormula N)
          (fun c : Fin (N + 1) => fun _ : Unit => finConstTerm (N := N) c)) ∧
      ∀ (k : ℕ), k ≤ N →
        ∀ (ts : Fin k → Unit → (finConstLang N).Term (Fin N)),
          ¬ Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory N)
              (mvHerbrandDisjunction (distinctFromAllFormula N) ts) := by
  have _ : (finConstDistinctTheory N).IsUniversal := isUniversal_finConstDistinctTheory N
  have hdisj :
      Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory N)
        (mvHerbrandDisjunction (distinctFromAllFormula N)
          (fun c : Fin (N + 1) => fun _ : Unit => finConstTerm (N := N) c)) := by
    rw [Theory.models_sentence_iff]
    intro M
    rw [realize_mvHerbrandDisjunction]
    intro x
    let f : Fin (N + 1) → M :=
      fun c => Structure.funMap (L := finConstLang N) (M := M) (n := 0) c Fin.elim0
    have hfinj : Function.Injective f := finConst_injective_of_model N M
    classical
    have hnotSub : ¬ Finset.image f Finset.univ ⊆ Finset.image x Finset.univ := by
      intro hsub
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at hcard
      have hxcard : (Finset.image x Finset.univ).card ≤ N :=
        le_trans Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_fin])
      omega
    rw [Finset.not_subset] at hnotSub
    rcases hnotSub with ⟨m, hmImg, hmNotX⟩
    rcases Finset.mem_image.mp hmImg with ⟨c, _, rfl⟩
    refine ⟨c, ?_⟩
    rw [distinctFromAllFormula, Formula.realize_iInf]
    intro r
    rw [Formula.realize_not, Formula.realize_equal]
    change ¬ (x r = Term.realize x (finConstTerm (N := N) c))
    rw [realize_finConstTerm]
    intro heq
    exact hmNotX (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, heq⟩)
  have hall :
      Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory N)
        (closeAll (Fin N) (Formula.iExs Unit (distinctFromAllFormula N))) :=
    (herbrand_multivar_iff (finConstLang N) ⟨finConstTerm (N := N) 0⟩
      (finConstDistinctTheory N) (distinctFromAllFormula N)
      (isQF_distinctFromAllFormula N)).mpr ⟨N + 1, by omega, _, hdisj⟩
  refine ⟨hall, hdisj, ?_⟩
  intro k hk ts hts
  let instF : (finConstLang N).Structure (Fin (N + 1)) := constantsOn.structure id
  have hMF : @Theory.Model (finConstLang N) (Fin (N + 1)) instF (finConstDistinctTheory N) := by
    refine (@Theory.model_iff (finConstLang N) (Fin (N + 1)) instF
      (finConstDistinctTheory N)).mpr ?_
    intro ψ hψ
    rcases hψ with ⟨a, b, hab, rfl⟩
    change @Formula.Realize (finConstLang N) (Fin (N + 1)) instF Empty
      ((finConstTerm (N := N) (α := Empty) a).equal
        (finConstTerm (N := N) (α := Empty) b)).not default
    rw [Formula.realize_not, Formula.realize_equal]
    intro heq
    rw [@realize_finConstTerm N (Fin (N + 1)) instF Empty default a,
      @realize_finConstTerm N (Fin (N + 1)) instF Empty default b] at heq
    exact hab heq
  let MF : (finConstDistinctTheory N).ModelType.{0, 0, 0} :=
    @Theory.ModelType.of (finConstLang N) (finConstDistinctTheory N) (Fin (N + 1)) instF hMF ⟨0⟩
  have hM := (@realize_mvHerbrandDisjunction (finConstLang N) (Fin N) Unit (Fin (N + 1)) _ instF
    (distinctFromAllFormula N) k ts).mp ((Theory.models_sentence_iff.mp hts) MF)
  let x : Fin N → Fin (N + 1) := fun r =>
    if hr : r.val < k then
      match ts ⟨r.val, hr⟩ () with
      | Term.var _ => 0
      | Term.func (l := 0) c _ => c
      | Term.func (l := _ + 1) f _ => PEmpty.elim f
    else 0
  rcases hM x with ⟨i, hi⟩
  rw [distinctFromAllFormula, Formula.realize_iInf] at hi
  cases ht : ts i () with
  | var r =>
    have hir := hi r
    rw [Formula.realize_not, Formula.realize_equal] at hir
    apply hir
    change x r = @Term.realize (finConstLang N) (Fin (N + 1)) instF (Fin N) x (ts i ())
    rw [ht]
    rfl
  | func f args =>
    rename_i n
    cases n with
    | zero =>
      let r0 : Fin N := ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
      have hir := hi r0
      rw [Formula.realize_not, Formula.realize_equal] at hir
      apply hir
      have hxr0 : x r0 = f := by
        have hlt : r0.val < k := i.isLt
        have hidx : (⟨r0.val, hlt⟩ : Fin k) = i := Fin.ext rfl
        dsimp only [x]
        simp only [hlt, ↓reduceDIte, hidx, ht]
        rfl
      change x r0 = @Term.realize (finConstLang N) (Fin (N + 1)) instF (Fin N) x (ts i ())
      rw [hxr0, ht]
      rfl
    | succ _ =>
      exact PEmpty.elim f


/-! ## Section 5: Conditional Single-Term Witnessing and Universal Conditional Arithmetic -/

/-! ### Part 5A: Abstract Conditional Case-Splitting (`HasCaseSplit`, `HasBooleanCondBasis`) -/

/-- A theory `T` admits quantifier-free definition-by-cases (`if ψ then t₁ else t₂`) if for every
quantifier-free formula `ψ` and terms `t₁, t₂` there is a term agreeing with `t₁` where `ψ` holds
and with `t₂` where `ψ` fails across all models of `T`. -/
structure HasCaseSplit (L : Language.{0, 0}) (T : L.Theory) where
  /-- Conditional term selecting `t₁` when `ψ` holds and `t₂` otherwise. -/
  condTerm : ∀ {α : Type} (ψ : L.Formula α), ψ.IsQF → L.Term α → L.Term α → L.Term α
  /-- Realization of `condTerm` on the true branch. -/
  realize_condTerm_pos : ∀ {α : Type} (ψ : L.Formula α) (hψ : ψ.IsQF)
    (t₁ t₂ : L.Term α) (M : T.ModelType.{0, 0, 0}) (v : α → M),
    ψ.Realize v → (condTerm ψ hψ t₁ t₂).realize v = t₁.realize v
  /-- Realization of `condTerm` on the false branch. -/
  realize_condTerm_neg : ∀ {α : Type} (ψ : L.Formula α) (hψ : ψ.IsQF)
    (t₁ t₂ : L.Term α) (M : T.ModelType.{0, 0, 0}) (v : α → M),
    ¬ ψ.Realize v → (condTerm ψ hψ t₁ t₂).realize v = t₂.realize v

/-- Algebraic basis for building quantifier-free characteristic terms and `HasCaseSplit`:
distinct closed terms `0 ≠ 1`, a ternary conditional `cond(c, a, b)`, and characteristic terms
for equality and every atomic relation symbol (instantiated by `condArithTheory` below). -/
structure HasBooleanCondBasis (L : Language.{0, 0}) (T : L.Theory) where
  /-- Closed term representing Boolean `false` (`0`). -/
  zeroTerm : L.Term Empty
  /-- Closed term representing Boolean `true` (`1`). -/
  oneTerm : L.Term Empty
  /-- `0 ≠ 1` in every model of `T`. -/
  one_ne_zero : ∀ (M : T.ModelType.{0, 0, 0}),
    oneTerm.realize (Empty.elim : Empty → M) ≠ zeroTerm.realize (Empty.elim : Empty → M)
  /-- Ternary conditional term builder `cond(c, a, b)`. -/
  condOp : ∀ {α : Type}, L.Term α → L.Term α → L.Term α → L.Term α
  /-- `cond(c, a, b) = b` when `c = 0`. -/
  realize_condOp_zero : ∀ {α : Type} (c a b : L.Term α) (M : T.ModelType.{0, 0, 0}) (v : α → M),
    c.realize v = zeroTerm.realize (Empty.elim : Empty → M) →
    (condOp c a b).realize v = b.realize v
  /-- `cond(c, a, b) = a` when `c ≠ 0`. -/
  realize_condOp_ne_zero : ∀ {α : Type} (c a b : L.Term α) (M : T.ModelType.{0, 0, 0}) (v : α → M),
    c.realize v ≠ zeroTerm.realize (Empty.elim : Empty → M) →
    (condOp c a b).realize v = a.realize v
  /-- Characteristic term for equality `t₁ = t₂`. -/
  eqChar : ∀ {α : Type}, L.Term α → L.Term α → L.Term α
  /-- Correctness of `eqChar`: nonzero iff `t₁ = t₂`. -/
  realize_eqChar_ne_zero : ∀ {α : Type} (t₁ t₂ : L.Term α) (M : T.ModelType.{0, 0, 0}) (v : α → M),
    (eqChar t₁ t₂).realize v ≠ zeroTerm.realize (Empty.elim : Empty → M) ↔
      t₁.realize v = t₂.realize v
  /-- Characteristic term for each atomic relation `R(ts)`. -/
  relChar : ∀ {α : Type} {l : ℕ}, L.Relations l → (Fin l → L.Term α) → L.Term α
  /-- Correctness of `relChar`: nonzero iff `R(ts)` holds. -/
  realize_relChar_ne_zero : ∀ {α : Type} {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term α)
    (M : T.ModelType.{0, 0, 0}) (v : α → M),
    (relChar R ts).realize v ≠ zeroTerm.realize (Empty.elim : Empty → M) ↔
      Structure.RelMap R (fun i => (ts i).realize v)

private lemma realize_relabel_stripFin0 {L : Language.{0, 0}} {α M : Type} [L.Structure M]
    (t : L.Term (α ⊕ Fin 0)) (v : α → M) :
    (t.relabel (Sum.elim id Fin.elim0)).realize v = t.realize (Sum.elim v Fin.elim0) := by
  rw [Term.realize_relabel]
  congr 1
  funext x
  rcases x with a | i
  · rfl
  · exact Fin.elim0 i

/-- Computable characteristic term of a quantifier-free formula `ψ` built from a
`HasBooleanCondBasis`. -/
@[expose] def HasBooleanCondBasis.charTerm {L : Language.{0, 0}} {T : L.Theory}
    (B : HasBooleanCondBasis L T) {α : Type} :
    (ψ : L.Formula α) → ψ.IsQF → L.Term α
  | .falsum, _ => B.zeroTerm.relabel Empty.elim
  | .equal t₁ t₂, _ =>
      B.eqChar (t₁.relabel (Sum.elim id Fin.elim0)) (t₂.relabel (Sum.elim id Fin.elim0))
  | .rel R ts, _ => B.relChar R (fun i => (ts i).relabel (Sum.elim id Fin.elim0))
  | .imp ψ₁ ψ₂, h =>
      have h₁ : ψ₁.IsQF := by
        cases h with
        | of_isAtomic hAt => cases hAt
        | imp h1 _ => exact h1
      have h₂ : ψ₂.IsQF := by
        cases h with
        | of_isAtomic hAt => cases hAt
        | imp _ h2 => exact h2
      B.condOp (B.charTerm ψ₁ h₁) (B.charTerm ψ₂ h₂) (B.oneTerm.relabel Empty.elim)
  | .all _, h => by
      exfalso
      cases h with
      | of_isAtomic hAt => cases hAt

/-- Soundness of `HasBooleanCondBasis.charTerm`: `B.charTerm ψ hψ` evaluates to a nonzero value iff
`ψ` holds in every model of `T`. -/
theorem HasBooleanCondBasis.realize_charTerm {L : Language.{0, 0}} {T : L.Theory}
    (B : HasBooleanCondBasis L T) {α : Type} :
    ∀ (ψ : L.Formula α) (hψ : ψ.IsQF) (M : T.ModelType.{0, 0, 0}) (v : α → M),
      (B.charTerm ψ hψ).realize v ≠ B.zeroTerm.realize (Empty.elim : Empty → M) ↔
        ψ.Realize v
  | .falsum, _, M, v => by
      simp only [HasBooleanCondBasis.charTerm, Term.realize_relabel]
      have hcomp : v ∘ (Empty.elim : Empty → α) = Empty.elim := by
        funext e
        exact e.elim
      rw [hcomp]
      constructor
      · intro h
        exact absurd rfl h
      · intro h
        exact False.elim h
  | .equal t₁ t₂, _, M, v => by
      simp only [HasBooleanCondBasis.charTerm]
      rw [B.realize_eqChar_ne_zero, realize_relabel_stripFin0, realize_relabel_stripFin0]
      rfl
  | .rel R ts, _, M, v => by
      simp only [HasBooleanCondBasis.charTerm]
      rw [B.realize_relChar_ne_zero]
      have hts : (fun i => ((ts i).relabel (Sum.elim id Fin.elim0)).realize v) =
          (fun i => (ts i).realize (Sum.elim v Fin.elim0)) := by
        funext i
        exact realize_relabel_stripFin0 (ts i) v
      rw [hts]
      rfl
  | .imp ψ₁ ψ₂, hψ, M, v => by
      have h₁ : ψ₁.IsQF := by
        cases hψ with
        | of_isAtomic hAt => cases hAt
        | imp h1 _ => exact h1
      have h₂ : ψ₂.IsQF := by
        cases hψ with
        | of_isAtomic hAt => cases hAt
        | imp _ h2 => exact h2
      simp only [HasBooleanCondBasis.charTerm]
      have h1iff := B.realize_charTerm ψ₁ h₁ M v
      have h2iff := B.realize_charTerm ψ₂ h₂ M v
      by_cases hc :
          (B.charTerm ψ₁ h₁).realize v = B.zeroTerm.realize (Empty.elim : Empty → M)
      · rw [B.realize_condOp_zero _ _ _ M v hc, Term.realize_relabel]
        have hcomp : v ∘ (Empty.elim : Empty → α) = Empty.elim := by
          funext e
          exact e.elim
        rw [hcomp]
        constructor
        · intro _ hψ1
          exact absurd hc (h1iff.mpr hψ1)
        · intro _
          exact B.one_ne_zero M
      · rw [B.realize_condOp_ne_zero _ _ _ M v hc, h2iff]
        have hψ1 : ψ₁.Realize v := h1iff.mp hc
        constructor
        · intro hψ2 _
          exact hψ2
        · intro himp
          exact himp hψ1
  | .all _, hψ, _, _ => by
      exfalso
      cases hψ with
      | of_isAtomic hAt => cases hAt

/-- Any theory with a `HasBooleanCondBasis` (`0 ≠ 1`, `cond`, `eqChar`, `relChar`) admits full
quantifier-free definition-by-cases (`HasCaseSplit`). -/
@[expose] def HasBooleanCondBasis.toHasCaseSplit {L : Language.{0, 0}} {T : L.Theory}
    (B : HasBooleanCondBasis L T) : HasCaseSplit L T where
  condTerm ψ hψ t₁ t₂ := B.condOp (B.charTerm ψ hψ) t₁ t₂
  realize_condTerm_pos ψ hψ t₁ t₂ M v hpos :=
    B.realize_condOp_ne_zero _ t₁ t₂ M v ((B.realize_charTerm ψ hψ M v).mpr hpos)
  realize_condTerm_neg ψ hψ t₁ t₂ M v hneg := by
    apply B.realize_condOp_zero _ t₁ t₂ M v
    by_contra hne
    exact hneg ((B.realize_charTerm ψ hψ M v).mp hne)

private def foldCaseTerms {L : Language.{0, 0}} {T : L.Theory} (H : HasCaseSplit L T)
    {α β : Type} (φ : L.Formula (α ⊕ β)) (hφ : φ.IsQF) :
    ∀ (m : ℕ), (Fin (m + 1) → β → L.Term α) → β → L.Term α
  | 0, f => f 0
  | m + 1, f =>
      let ψm : L.Formula α := φ.subst (Sum.elim Term.var (f 0))
      let hψm : ψm.IsQF := isQF_subst hφ _
      fun b => H.condTerm ψm hψm (f 0 b) (foldCaseTerms H φ hφ m (fun j => f j.succ) b)

private lemma realize_foldCaseTerms {L : Language.{0, 0}} {T : L.Theory} (H : HasCaseSplit L T)
    {α β : Type} (φ : L.Formula (α ⊕ β)) (hφ : φ.IsQF) :
    ∀ (m : ℕ) (f : Fin (m + 1) → β → L.Term α) (M : T.ModelType.{0, 0, 0}) (x : α → M),
      (∃ i : Fin (m + 1), φ.Realize (Sum.elim x (fun b => (f i b).realize x))) →
      φ.Realize (Sum.elim x (fun b => (foldCaseTerms H φ hφ m f b).realize x))
  | 0, f, _, x, ⟨i, hi⟩ => by
      have hi0 : i = 0 := Fin.ext (by omega)
      rw [hi0] at hi
      simpa only [foldCaseTerms] using hi
  | m + 1, f, M, x, ⟨i, hi⟩ => by
      let ψm : L.Formula α := φ.subst (Sum.elim Term.var (f 0))
      have hψm : ψm.IsQF := isQF_subst hφ _
      have hψm_iff : ψm.Realize x ↔ φ.Realize (Sum.elim x (fun b => (f 0 b).realize x)) := by
        dsimp only [ψm]
        rw [Formula.Realize, BoundedFormula.realize_subst]
        have hfun : (fun a : α ⊕ β => Term.realize x (Sum.elim Term.var (f 0) a)) =
            Sum.elim x (fun b => (f 0 b).realize x) := by
          funext a
          rcases a with a0 | b <;> rfl
        rw [hfun]
        rfl
      by_cases h0 : ψm.Realize x
      · have heq : (fun b : β => (foldCaseTerms H φ hφ (m + 1) f b).realize x) =
            (fun b : β => (f 0 b).realize x) := by
          funext b
          exact H.realize_condTerm_pos ψm hψm (f 0 b) _ M x h0
        rw [heq]
        exact hψm_iff.mp h0
      · have heq : (fun b : β => (foldCaseTerms H φ hφ (m + 1) f b).realize x) =
            (fun b : β => (foldCaseTerms H φ hφ m (fun j => f j.succ) b).realize x) := by
          funext b
          exact H.realize_condTerm_neg ψm hψm (f 0 b) _ M x h0
        rw [heq]
        refine realize_foldCaseTerms H φ hφ m (fun j => f j.succ) M x ?_
        refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
        intro hzero
        exact absurd (hψm_iff.mpr hzero) h0

private lemma collapse_herbrand_disj
    {L : Language.{0, 0}} {T : L.Theory} (H : HasCaseSplit L T)
    {α β : Type} (φ : L.Formula (α ⊕ β)) (hφ : φ.IsQF) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (ts : Fin k → β → L.Term α),
      (∀ (M : T.ModelType.{0, 0, 0}) (x : α → M),
        ∃ i : Fin k, φ.Realize (Sum.elim x (fun b => (ts i b).realize x))) →
      ∃ t : β → L.Term α,
        ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M),
          φ.Realize (Sum.elim x (fun b => (t b).realize x))
  | 0, hk, _, _ => absurd hk (by omega)
  | m + 1, _, ts, hDisj =>
      ⟨foldCaseTerms H φ hφ m ts,
        fun M x => realize_foldCaseTerms H φ hφ m ts M x (hDisj M x)⟩

/-- **Multi-Variable Single-Term Witnessing**: in any universal theory `T` admitting
quantifier-free definition-by-cases (`HasCaseSplit L T`), a provable `∀ x ∃ y, φ(x, y)` formula
(with `φ.IsQF`) is witnessed by a single term tuple `t : β → L.Term α`. -/
theorem herbrand_multivar_single_term_iff
    (L : Language.{0, 0}) {α β : Type} [Finite α] [Finite β]
    (hTerm : Nonempty (L.Term α))
    (T : L.Theory) [T.IsUniversal] (H : HasCaseSplit L T)
    (φ : L.Formula (α ⊕ β)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T (closeAll α (Formula.iExs β φ)) ↔
      ∃ t : β → L.Term α,
        Theory.ModelsBoundedFormula.{0, 0, 0} T
          (closeAll α (φ.subst (Sum.elim Term.var t))) := by
  constructor
  · intro hAll
    rcases (herbrand_multivar_iff L hTerm T φ hφ).mp hAll with ⟨k, hk, ts, hDisj⟩
    have hSem : ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M),
        ∃ i : Fin k, φ.Realize (Sum.elim x (fun b => (ts i b).realize x)) := fun M =>
      (realize_mvHerbrandDisjunction φ ts).mp ((Theory.models_sentence_iff (T := T)).mp hDisj M)
    rcases collapse_herbrand_disj H φ hφ k hk ts hSem with ⟨t, ht⟩
    refine ⟨t, (Theory.models_sentence_iff (T := T)).mpr (fun M => ?_)⟩
    refine (realize_closeAll α _).mpr (fun x => ?_)
    rw [Formula.Realize, BoundedFormula.realize_subst]
    have hfun : (fun a : α ⊕ β => Term.realize x (Sum.elim Term.var t a)) =
        Sum.elim x (fun b => (t b).realize x) := by
      funext a
      rcases a with a0 | b <;> rfl
    rw [hfun]
    exact ht M x
  · rintro ⟨t, ht⟩
    rw [Theory.models_sentence_iff] at ht ⊢
    intro M
    refine (realize_closeAll α _).mpr (fun x => ?_)
    rw [Formula.realize_iExs]
    have hx := (realize_closeAll α _).mp (ht M) x
    rw [Formula.Realize, BoundedFormula.realize_subst] at hx
    have hfun : (fun a : α ⊕ β => Term.realize x (Sum.elim Term.var t a)) =
        Sum.elim x (fun b => (t b).realize x) := by
      funext a
      rcases a with a0 | b <;> rfl
    rw [hfun] at hx
    exact ⟨fun b => (t b).realize x, hx⟩

/-- **Single-Variable Single-Term Witnessing**: specialization of
`herbrand_multivar_single_term_iff` to `∀ x ∃ y, φ(x, y)`. -/
theorem herbrand_single_term_iff
    (L : Language.{0, 0}) (T : L.Theory) [T.IsUniversal] (H : HasCaseSplit L T)
    (φ : L.Formula (Unit ⊕ Unit)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T (closeAll Unit (Formula.iExs Unit φ)) ↔
      ∃ t : L.Term Unit,
        Theory.ModelsBoundedFormula.{0, 0, 0} T
          (closeAll Unit (φ.subst (Sum.elim (fun _ => Term.var ()) (fun _ => t)))) := by
  rw [herbrand_multivar_single_term_iff L ⟨Term.var ()⟩ T H φ hφ]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f (), ?_⟩
    have hEq : (Sum.elim Term.var f : Unit ⊕ Unit → L.Term Unit) =
        Sum.elim (fun _ => Term.var ()) (fun _ => f ()) := by
      funext a
      rcases a with ⟨⟩ | ⟨⟩ <;> rfl
    rwa [hEq] at hf
  · rintro ⟨t, ht⟩
    refine ⟨fun _ => t, ?_⟩
    have hEq : (Sum.elim Term.var (fun _ : Unit => t) : Unit ⊕ Unit → L.Term Unit) =
        Sum.elim (fun _ => Term.var ()) (fun _ => t) := by
      funext a
      rcases a with ⟨⟩ | ⟨⟩ <;> rfl
    rwa [hEq]

/-! ### Part 5B: Concrete Finite Universal Conditional-Arithmetic Base Theory

The language `condArithLang` and universal theory `condArithTheory` below form a finite 9-symbol,
16-axiom quantifier-free universal conditional-arithmetic base theory modeled by `ℕ`
(`natCondArithStructure`). This is *not* Cook's `PV` (1975) or KPT's `PV₁` (1991): it omits
Cobham's polynomial-time function symbols, induction on notation (open/`PIND`/`LIND`), `Σ^b_1`
bounded quantifiers, and any `MultiTapeTM` / `ComputableInPolyTime` bridge. Full `PV`/`PV₁` and
`Σ^b_1` witnessing remain open. -/

/-- Function symbols for the finite 9-symbol conditional-arithmetic language `condArithLang`. -/
inductive CondArithFunc : ℕ → Type
  /-- Constant symbol `0`. -/
  | zero : CondArithFunc 0
  /-- Constant symbol `1`. -/
  | one : CondArithFunc 0
  /-- Unary successor function `S(x)`. -/
  | succ : CondArithFunc 1
  /-- Binary addition `x + y`. -/
  | add : CondArithFunc 2
  /-- Binary multiplication `x * y`. -/
  | mul : CondArithFunc 2
  /-- Binary truncated subtraction `x ∸ y`. -/
  | sub : CondArithFunc 2
  /-- Binary equality test (`1` if `x = y`, else `0`). -/
  | eqTest : CondArithFunc 2
  /-- Binary order test (`1` if `x ≤ y`, else `0`). -/
  | leTest : CondArithFunc 2
  /-- Ternary conditional (`b` if `c = 0`, else `a`). -/
  | cond : CondArithFunc 3

/-- Relation symbols for the finite conditional-arithmetic language `condArithLang`. -/
inductive CondArithRel : ℕ → Type
  /-- Binary order relation `x ≤ y`. -/
  | le : CondArithRel 2

/-- First-order language for the finite 9-symbol conditional-arithmetic base theory
`condArithTheory` (not Cook's `PV` / KPT's `PV₁`). -/
@[expose] def condArithLang : Language.{0, 0} where
  Functions := CondArithFunc
  Relations := CondArithRel

/-- Constant term `0` in `condArithLang`. -/
@[expose] def condArithZero {α : Type} : condArithLang.Term α :=
  Term.func CondArithFunc.zero Fin.elim0

/-- Constant term `1` in `condArithLang`. -/
@[expose] def condArithOne {α : Type} : condArithLang.Term α :=
  Term.func CondArithFunc.one Fin.elim0

/-- Successor term `S(t)` in `condArithLang`. -/
@[expose] def condArithSucc {α : Type} (t : condArithLang.Term α) : condArithLang.Term α :=
  Term.func CondArithFunc.succ ![t]

/-- Addition term `t₁ + t₂` in `condArithLang`. -/
@[expose] def condArithAdd {α : Type} (t₁ t₂ : condArithLang.Term α) : condArithLang.Term α :=
  Term.func CondArithFunc.add ![t₁, t₂]

/-- Multiplication term `t₁ * t₂` in `condArithLang`. -/
@[expose] def condArithMul {α : Type} (t₁ t₂ : condArithLang.Term α) : condArithLang.Term α :=
  Term.func CondArithFunc.mul ![t₁, t₂]

/-- Truncated subtraction term `t₁ ∸ t₂` in `condArithLang`. -/
@[expose] def condArithSub {α : Type} (t₁ t₂ : condArithLang.Term α) : condArithLang.Term α :=
  Term.func CondArithFunc.sub ![t₁, t₂]

/-- Equality-test term `eqTest(t₁, t₂)` in `condArithLang`. -/
@[expose] def condArithEqTest {α : Type} (t₁ t₂ : condArithLang.Term α) : condArithLang.Term α :=
  Term.func CondArithFunc.eqTest ![t₁, t₂]

/-- Order-test term `leTest(t₁, t₂)` in `condArithLang`. -/
@[expose] def condArithLeTest {α : Type} (t₁ t₂ : condArithLang.Term α) : condArithLang.Term α :=
  Term.func CondArithFunc.leTest ![t₁, t₂]

/-- Conditional term `cond(c, a, b)` in `condArithLang` (`b` when `c = 0`, else `a`). -/
@[expose] def condArithCond {α : Type} (c a b : condArithLang.Term α) : condArithLang.Term α :=
  Term.func CondArithFunc.cond ![c, a, b]

/-- Atomic order formula `t₁ ≤ t₂` in `condArithLang`. -/
@[expose] def condArithLe {α : Type} (t₁ t₂ : condArithLang.Term α) : condArithLang.Formula α :=
  Relations.formula CondArithRel.le ![t₁, t₂]

/-- Finite 16-axiom quantifier-free universal conditional-arithmetic base theory axiomatizing
`0 ≠ 1`, `cond`, `eqTest`, `leTest`, primitive-recursive `+`, `*`, `∸`, and `x ≤ y ↔ x ∸ y = 0`.
This is a finite conditional-arithmetic fragment, not Cook's `PV` or KPT's `PV₁` (it omits Cobham
poly-time symbols, induction on notation, `Σ^b_1` bounded quantifiers, and any `MultiTapeTM`
bridge. -/
@[expose] noncomputable def condArithTheory : condArithLang.Theory :=
  let v1 : condArithLang.Term (Fin 1) := Term.var 0
  let v20 : condArithLang.Term (Fin 2) := Term.var 0
  let v21 : condArithLang.Term (Fin 2) := Term.var 1
  let v30 : condArithLang.Term (Fin 3) := Term.var 0
  let v31 : condArithLang.Term (Fin 3) := Term.var 1
  let v32 : condArithLang.Term (Fin 3) := Term.var 2
  { closeAll Empty (BoundedFormula.not (Term.equal condArithZero condArithOne)),
    closeAll (Fin 3)
      (BoundedFormula.imp (Term.equal v30 condArithZero)
        (Term.equal (condArithCond v30 v31 v32) v32)),
    closeAll (Fin 3)
      (BoundedFormula.imp (BoundedFormula.not (Term.equal v30 condArithZero))
        (Term.equal (condArithCond v30 v31 v32) v31)),
    closeAll (Fin 2)
      (BoundedFormula.imp (Term.equal v20 v21)
        (Term.equal (condArithEqTest v20 v21) condArithOne)),
    closeAll (Fin 2)
      (BoundedFormula.imp (BoundedFormula.not (Term.equal v20 v21))
        (Term.equal (condArithEqTest v20 v21) condArithZero)),
    closeAll (Fin 2)
      (BoundedFormula.imp (condArithLe v20 v21)
        (Term.equal (condArithLeTest v20 v21) condArithOne)),
    closeAll (Fin 2)
      (BoundedFormula.imp (BoundedFormula.not (condArithLe v20 v21))
        (Term.equal (condArithLeTest v20 v21) condArithZero)),
    closeAll (Fin 1) (Term.equal (condArithAdd v1 condArithZero) v1),
    closeAll (Fin 2)
      (Term.equal (condArithAdd v20 (condArithSucc v21))
        (condArithSucc (condArithAdd v20 v21))),
    closeAll (Fin 1) (Term.equal (condArithMul v1 condArithZero) condArithZero),
    closeAll (Fin 2)
      (Term.equal (condArithMul v20 (condArithSucc v21))
        (condArithAdd (condArithMul v20 v21) v20)),
    closeAll (Fin 1) (Term.equal (condArithSub v1 condArithZero) v1),
    closeAll (Fin 1) (Term.equal (condArithSub condArithZero v1) condArithZero),
    closeAll (Fin 2)
      (Term.equal (condArithSub (condArithSucc v20) (condArithSucc v21))
        (condArithSub v20 v21)),
    closeAll (Fin 2)
      (BoundedFormula.imp (condArithLe v20 v21)
        (Term.equal (condArithSub v20 v21) condArithZero)),
    closeAll (Fin 2)
      (BoundedFormula.imp (Term.equal (condArithSub v20 v21) condArithZero)
        (condArithLe v20 v21)) }

/-- Standard arithmetic interpretation of `condArithLang` on `ℕ`. -/
@[expose, instance_reducible] def natCondArithStructure : condArithLang.Structure ℕ where
  funMap
    | CondArithFunc.zero, _ => 0
    | CondArithFunc.one, _ => 1
    | CondArithFunc.succ, v => v 0 + 1
    | CondArithFunc.add, v => v 0 + v 1
    | CondArithFunc.mul, v => v 0 * v 1
    | CondArithFunc.sub, v => v 0 - v 1
    | CondArithFunc.eqTest, v => if v 0 = v 1 then 1 else 0
    | CondArithFunc.leTest, v => if v 0 ≤ v 1 then 1 else 0
    | CondArithFunc.cond, v => if v 0 = 0 then v 2 else v 1
  RelMap
    | CondArithRel.le, v => v 0 ≤ v 1

/-- Realization of `condArithZero` in any `condArithLang`-structure is independent of the variable
assignment. -/
theorem realize_condArithZero {M : Type*} [condArithLang.Structure M] {α : Type} (v : α → M) :
    (condArithZero : condArithLang.Term α).realize v =
      Structure.funMap (L := condArithLang) CondArithFunc.zero Fin.elim0 := by
  change Structure.funMap (L := condArithLang) CondArithFunc.zero
    (fun i => Term.realize v (Fin.elim0 i)) = _
  congr 1
  exact Subsingleton.elim _ _

/-- Realization of `condArithOne` in any `condArithLang`-structure is independent of the variable
assignment. -/
theorem realize_condArithOne {M : Type*} [condArithLang.Structure M] {α : Type} (v : α → M) :
    (condArithOne : condArithLang.Term α).realize v =
      Structure.funMap (L := condArithLang) CondArithFunc.one Fin.elim0 := by
  change Structure.funMap (L := condArithLang) CondArithFunc.one
    (fun i => Term.realize v (Fin.elim0 i)) = _
  congr 1
  exact Subsingleton.elim _ _

/-- Realization of `condArithCond c a b` in any `condArithLang`-structure. -/
theorem realize_condArithCond {M : Type*} [condArithLang.Structure M] {α : Type} (v : α → M)
    (c a b : condArithLang.Term α) :
    (condArithCond c a b).realize v =
      Structure.funMap (L := condArithLang) CondArithFunc.cond
        ![c.realize v, a.realize v, b.realize v] := by
  change Structure.funMap (L := condArithLang) CondArithFunc.cond
    (fun i => Term.realize v (![c, a, b] i)) = _
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-- Realization of `condArithEqTest t₁ t₂` in any `condArithLang`-structure. -/
theorem realize_condArithEqTest {M : Type*} [condArithLang.Structure M] {α : Type} (v : α → M)
    (t₁ t₂ : condArithLang.Term α) :
    (condArithEqTest t₁ t₂).realize v =
      Structure.funMap (L := condArithLang) CondArithFunc.eqTest
        ![t₁.realize v, t₂.realize v] := by
  change Structure.funMap (L := condArithLang) CondArithFunc.eqTest
    (fun i => Term.realize v (![t₁, t₂] i)) = _
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Realization of `condArithLeTest t₁ t₂` in any `condArithLang`-structure. -/
theorem realize_condArithLeTest {M : Type*} [condArithLang.Structure M] {α : Type} (v : α → M)
    (t₁ t₂ : condArithLang.Term α) :
    (condArithLeTest t₁ t₂).realize v =
      Structure.funMap (L := condArithLang) CondArithFunc.leTest
        ![t₁.realize v, t₂.realize v] := by
  change Structure.funMap (L := condArithLang) CondArithFunc.leTest
    (fun i => Term.realize v (![t₁, t₂] i)) = _
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Realization of `condArithLe t₁ t₂` in any `condArithLang`-structure. -/
theorem realize_condArithLe {M : Type*} [condArithLang.Structure M] {α : Type} (v : α → M)
    (t₁ t₂ : condArithLang.Term α) :
    (condArithLe t₁ t₂).Realize v ↔
      Structure.RelMap (L := condArithLang) CondArithRel.le ![t₁.realize v, t₂.realize v] := by
  have h0 :
      (condArithLe t₁ t₂).Realize v ↔
        Structure.RelMap (L := condArithLang) CondArithRel.le
          (fun i => Term.realize v (![t₁, t₂] i)) :=
    Formula.realize_rel (L := condArithLang) (R := (CondArithRel.le : condArithLang.Relations 2))
  have hfun : (fun i : Fin 2 => Term.realize v (![t₁, t₂] i)) =
      ![t₁.realize v, t₂.realize v] := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  rw [hfun] at h0
  exact h0

/-- `condArithTheory` is a universal first-order theory. -/
theorem isUniversal_condArithTheory : condArithTheory.IsUniversal :=
  ⟨by
    intro ψ hψ
    have hEqQF : ∀ {α : Type} (t₁ t₂ : condArithLang.Term α), (Term.equal t₁ t₂).IsQF :=
      fun _ _ => (BoundedFormula.IsAtomic.equal _ _).isQF
    have hLeQF : ∀ {α : Type} (t₁ t₂ : condArithLang.Term α), (condArithLe t₁ t₂).IsQF :=
      fun _ _ => (BoundedFormula.IsAtomic.rel _ _).isQF
    simp only [condArithTheory, Set.mem_insert_iff, Set.mem_singleton_iff] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact isUniversal_closeAll _ (hEqQF _ _).not
    · exact isUniversal_closeAll _ ((hEqQF _ _).imp (hEqQF _ _))
    · exact isUniversal_closeAll _ ((hEqQF _ _).not.imp (hEqQF _ _))
    · exact isUniversal_closeAll _ ((hEqQF _ _).imp (hEqQF _ _))
    · exact isUniversal_closeAll _ ((hEqQF _ _).not.imp (hEqQF _ _))
    · exact isUniversal_closeAll _ ((hLeQF _ _).imp (hEqQF _ _))
    · exact isUniversal_closeAll _ ((hLeQF _ _).not.imp (hEqQF _ _))
    · exact isUniversal_closeAll _ (hEqQF _ _)
    · exact isUniversal_closeAll _ (hEqQF _ _)
    · exact isUniversal_closeAll _ (hEqQF _ _)
    · exact isUniversal_closeAll _ (hEqQF _ _)
    · exact isUniversal_closeAll _ (hEqQF _ _)
    · exact isUniversal_closeAll _ (hEqQF _ _)
    · exact isUniversal_closeAll _ (hEqQF _ _)
    · exact isUniversal_closeAll _ ((hLeQF _ _).imp (hEqQF _ _))
    · exact isUniversal_closeAll _ ((hEqQF _ _).imp (hLeQF _ _))⟩

/-- The standard arithmetic structure `natCondArithStructure` on `ℕ` models `condArithTheory`. -/
theorem natCondArithStructure_models_condArithTheory :
    @Theory.Model condArithLang ℕ natCondArithStructure condArithTheory := by
  let _ : condArithLang.Structure ℕ := natCondArithStructure
  rw [Theory.model_iff]
  intro ψ hψ
  simp only [condArithTheory, Set.mem_insert_iff, Set.mem_singleton_iff] at hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    rw [realize_closeAll] <;>
    intro v
  · rw [Formula.realize_not, Formula.realize_equal]
    change (0 : ℕ) ≠ 1
    decide
  · rw [Formula.realize_imp, Formula.realize_equal, Formula.realize_equal]
    change v 0 = 0 → (if v 0 = 0 then v 2 else v 1) = v 2
    intro h0
    simp only [h0, ↓reduceIte]
  · rw [Formula.realize_imp, Formula.realize_not, Formula.realize_equal, Formula.realize_equal]
    change v 0 ≠ 0 → (if v 0 = 0 then v 2 else v 1) = v 1
    intro h0
    simp only [h0, ↓reduceIte]
  · rw [Formula.realize_imp, Formula.realize_equal, Formula.realize_equal]
    change v 0 = v 1 → (if v 0 = v 1 then (1 : ℕ) else 0) = 1
    intro heq
    simp only [heq, ↓reduceIte]
  · rw [Formula.realize_imp, Formula.realize_not, Formula.realize_equal, Formula.realize_equal]
    change v 0 ≠ v 1 → (if v 0 = v 1 then (1 : ℕ) else 0) = 0
    intro hne
    simp only [hne, ↓reduceIte]
  · rw [Formula.realize_imp, realize_condArithLe, Formula.realize_equal]
    change v 0 ≤ v 1 → (if v 0 ≤ v 1 then (1 : ℕ) else 0) = 1
    intro hle
    simp only [hle, ↓reduceIte]
  · rw [Formula.realize_imp, Formula.realize_not, realize_condArithLe, Formula.realize_equal]
    change ¬ v 0 ≤ v 1 → (if v 0 ≤ v 1 then (1 : ℕ) else 0) = 0
    intro hnle
    simp only [hnle, ↓reduceIte]
  · rw [Formula.realize_equal]
    change v 0 + 0 = v 0
    exact Nat.add_zero (v 0)
  · rw [Formula.realize_equal]
    change v 0 + (v 1 + 1) = v 0 + v 1 + 1
    exact Nat.add_succ (v 0) (v 1)
  · rw [Formula.realize_equal]
    change v 0 * 0 = 0
    exact Nat.mul_zero (v 0)
  · rw [Formula.realize_equal]
    change v 0 * (v 1 + 1) = v 0 * v 1 + v 0
    exact Nat.mul_succ (v 0) (v 1)
  · rw [Formula.realize_equal]
    change v 0 - 0 = v 0
    exact Nat.sub_zero (v 0)
  · rw [Formula.realize_equal]
    change 0 - v 0 = 0
    exact Nat.zero_sub (v 0)
  · rw [Formula.realize_equal]
    change (v 0 + 1) - (v 1 + 1) = v 0 - v 1
    exact Nat.succ_sub_succ (v 0) (v 1)
  · rw [Formula.realize_imp, realize_condArithLe, Formula.realize_equal]
    change v 0 ≤ v 1 → v 0 - v 1 = 0
    exact Nat.sub_eq_zero_of_le
  · rw [Formula.realize_imp, Formula.realize_equal, realize_condArithLe]
    change v 0 - v 1 = 0 → v 0 ≤ v 1
    exact Nat.le_of_sub_eq_zero

/-- Any extension `T ⊇ condArithTheory` inherits a canonical `HasBooleanCondBasis` from the
`condArithTheory` axioms for `0 ≠ 1`, `cond`, `eqTest`, and `leTest`. -/
@[expose] def condArithHasBooleanCondBasis (T : condArithLang.Theory)
    (hsub : condArithTheory ⊆ T) :
    HasBooleanCondBasis condArithLang T where
  zeroTerm := condArithZero
  oneTerm := condArithOne
  one_ne_zero M := by
    have hax := (Theory.model_iff T).mp M.is_model _ (hsub (Set.mem_insert _ _))
    rw [realize_closeAll] at hax
    have h0 := hax Empty.elim
    rw [Formula.realize_not, Formula.realize_equal] at h0
    exact Ne.symm h0
  condOp := condArithCond
  realize_condOp_zero c a b M v hc := by
    have hax := (Theory.model_iff T).mp M.is_model _
      (hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    rw [realize_closeAll] at hax
    have h1 := hax ![c.realize v, a.realize v, b.realize v]
    rw [Formula.realize_imp, Formula.realize_equal, Formula.realize_equal, realize_condArithCond,
      realize_condArithZero] at h1
    simp only [Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at h1
    rw [realize_condArithCond]
    apply h1
    rw [hc, realize_condArithZero]
  realize_condOp_ne_zero c a b M v hc := by
    have hax := (Theory.model_iff T).mp M.is_model _
      (hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    rw [realize_closeAll] at hax
    have h1 := hax ![c.realize v, a.realize v, b.realize v]
    rw [Formula.realize_imp, Formula.realize_not, Formula.realize_equal, Formula.realize_equal,
      realize_condArithCond, realize_condArithZero] at h1
    simp only [Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at h1
    rw [realize_condArithCond]
    apply h1
    rw [← realize_condArithZero (Empty.elim : Empty → M)]
    exact hc
  eqChar := condArithEqTest
  realize_eqChar_ne_zero t₁ t₂ M v := by
    have hmod := (Theory.model_iff T).mp M.is_model
    have h01 : (condArithZero : condArithLang.Term Empty).realize (Empty.elim : Empty → M) ≠
        (condArithOne : condArithLang.Term Empty).realize (Empty.elim : Empty → M) := by
      have hax := hmod _ (hsub (Set.mem_insert _ _))
      rw [realize_closeAll] at hax
      have h0 := hax Empty.elim
      rw [Formula.realize_not, Formula.realize_equal] at h0
      exact h0
    constructor
    · intro hne
      by_contra hneq
      have hax := hmod _ (hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
      rw [realize_closeAll] at hax
      have h1 := hax ![t₁.realize v, t₂.realize v]
      rw [Formula.realize_imp, Formula.realize_not, Formula.realize_equal, Formula.realize_equal,
        realize_condArithEqTest, realize_condArithZero] at h1
      simp only [Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      apply hne
      rw [realize_condArithEqTest, realize_condArithZero]
      exact h1 hneq
    · intro heq
      have hax := hmod _ (hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
      rw [realize_closeAll] at hax
      have h1 := hax ![t₁.realize v, t₂.realize v]
      rw [Formula.realize_imp, Formula.realize_equal, Formula.realize_equal,
        realize_condArithEqTest, realize_condArithOne] at h1
      simp only [Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      rw [realize_condArithEqTest, h1 heq, ← realize_condArithOne (Empty.elim : Empty → M)]
      exact Ne.symm h01
  relChar {_} {l} R ts :=
    match l, R, ts with
    | 2, CondArithRel.le, ts => condArithLeTest (ts 0) (ts 1)
  realize_relChar_ne_zero {_} {l} R ts M v := by
    cases R with
    | le =>
      have hmod := (Theory.model_iff T).mp M.is_model
      have h01 : (condArithZero : condArithLang.Term Empty).realize (Empty.elim : Empty → M) ≠
          (condArithOne : condArithLang.Term Empty).realize (Empty.elim : Empty → M) := by
        have hax := hmod _ (hsub (Set.mem_insert _ _))
        rw [realize_closeAll] at hax
        have h0 := hax Empty.elim
        rw [Formula.realize_not, Formula.realize_equal] at h0
        exact h0
      have hpair : (fun i : Fin 2 => (ts i).realize v) =
          ![(ts 0).realize v, (ts 1).realize v] := by
        funext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
      rw [hpair]
      constructor
      · intro hne
        by_contra hnle
        have hax := hmod _ (hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))))
        rw [realize_closeAll] at hax
        have h1 := hax ![(ts 0).realize v, (ts 1).realize v]
        rw [Formula.realize_imp, Formula.realize_not, realize_condArithLe, Formula.realize_equal,
          realize_condArithLeTest, realize_condArithZero] at h1
        simp only [Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
        apply hne
        rw [realize_condArithLeTest, realize_condArithZero]
        exact h1 hnle
      · intro hle
        have hax := hmod _ (hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))))
        rw [realize_closeAll] at hax
        have h1 := hax ![(ts 0).realize v, (ts 1).realize v]
        rw [Formula.realize_imp, realize_condArithLe, Formula.realize_equal,
          realize_condArithLeTest, realize_condArithOne] at h1
        simp only [Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
        rw [realize_condArithLeTest, h1 hle, ← realize_condArithOne (Empty.elim : Empty → M)]
        exact Ne.symm h01

/-- **Multi-Variable Conditional-Arithmetic Single-Term Witnessing**: over any universal extension
`T ⊇ condArithTheory`, a quantifier-free formula `φ(x, y)` satisfies `T ⊨ᵇ ∀ x ∃ y, φ(x, y)` iff
there is a single term tuple `t : β → condArithLang.Term α` witnessing `φ` in every model of `T`.
This covers the finite 9-symbol, 16-axiom quantifier-free conditional-arithmetic base theory, not
full Cook `PV` / KPT `PV₁` with Cobham poly-time symbols, induction on notation, or `Σ^b_1`
bounded quantifiers. -/
theorem condArith_multivar_single_term_witnessing_iff
    {α β : Type} [Finite α] [Finite β]
    (T : condArithLang.Theory) [T.IsUniversal] (hsub : condArithTheory ⊆ T)
    (φ : condArithLang.Formula (α ⊕ β)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T (closeAll α (Formula.iExs β φ)) ↔
      ∃ t : β → condArithLang.Term α,
        Theory.ModelsBoundedFormula.{0, 0, 0} T
          (closeAll α (φ.subst (Sum.elim Term.var t))) :=
  herbrand_multivar_single_term_iff condArithLang ⟨condArithZero⟩ T
    (condArithHasBooleanCondBasis T hsub).toHasCaseSplit φ hφ

/-- **Single-Variable Conditional-Arithmetic Single-Term Witnessing**: over any universal extension
`T ⊇ condArithTheory`, a quantifier-free formula `φ(x, y)` satisfies `T ⊨ᵇ ∀ x ∃ y, φ(x, y)` iff
there is a single `condArithLang`-term `t` witnessing `φ` in every model of `T`. This covers the
finite 9-symbol, 16-axiom quantifier-free conditional-arithmetic base theory, not full Cook `PV` /
KPT `PV₁`. -/
theorem condArith_single_term_witnessing_iff
    (T : condArithLang.Theory) [T.IsUniversal] (hsub : condArithTheory ⊆ T)
    (φ : condArithLang.Formula (Unit ⊕ Unit)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T (closeAll Unit (Formula.iExs Unit φ)) ↔
      ∃ t : condArithLang.Term Unit,
        Theory.ModelsBoundedFormula.{0, 0, 0} T
          (closeAll Unit (φ.subst (Sum.elim (fun _ => Term.var ()) (fun _ => t)))) :=
  herbrand_single_term_iff condArithLang T (condArithHasBooleanCondBasis T hsub).toHasCaseSplit φ hφ

end Cslib.Logic.FO
