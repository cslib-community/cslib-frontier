/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Redundancy.Basic
import CslibFrontier.Logics.Propositional.Redundancy.Restrictions
import CslibFrontier.Logics.Propositional.Redundancy.SetBlocked
import Mathlib.Data.List.TakeDrop

/-!
# Propagation Redundancy (`PR`/`DPR`/`DPR⁻`) and Substitution Redundancy (`SR`/`DSR`/`DSR⁻`)

Canonical formalization of propositional literal/constant substitutions (`SubstVal`, `Subst`),
propagation redundancy (`IsPRWith`, `IsPR`), substitution redundancy (`IsSRWith`, `IsSR`),
deletion-based redundancy proof systems (`DRAT`, `DPR`, `DSR`) and their no-new-variable fragments
(`DRAT⁻`, `DPR⁻`, `DSR⁻`), non-deletion `PR`/`SR` proofs, soundness, and proof-system / proof-size
simulation hierarchies over `Cslib.Logic.PL.ClauseSet`.

## Main definitions

* `SubstVal`, `SubstVal.negate`, `SubstVal.eval`, `Subst`, `Subst.id`, `Subst.ofPartialAssign`,
  `Subst.applyLit`, `Subst.evalAssign`, `Subst.applyClause`, `Subst.SatisfiesClause`,
  `Subst.applyFormula`: variable-to-constant-or-literal substitutions, pullback on total
  assignments, and syntactic action on clauses and formulas.
* `IsPRWith`, `IsPR`, `IsSRWith`, `IsSR`: propagation redundancy and substitution redundancy
  criteria over unit-propagation implication from `Γ|_{¬C}`.
* `RedundancyStep`, `RedundancyStep.apply`, `RedundancyStep.applyList`, `ValidDeletionDerivation`,
  `ValidDeletionProof`, `StepsNoNewVars`: addition/deletion redundancy proofs and the
  no-new-variable constraint.
* `IsDRATStep`, `IsPRStep`, `IsSRStep`, `IsPRProof`, `IsSRProof`, `IsPRNoNewVarProof`,
  `IsSRNoNewVarProof`, `IsDRATProof`, `IsDPRProof`, `IsDSRProof`, `IsDRATMinusProof`,
  `IsDPRMinusProof`, `IsDSRMinusProof`: non-deletion and deletion proof systems.
* `sizeDRAT`, `sizeDRATMinus`, `sizeDPR`, `sizeDPRMinus`, `sizeDSR`, `sizeDSRMinus`: minimum
  proof sizes in `ℕ∞`.

## Main results

* `Subst.sat_applyFormula_iff`, `sat_restrictFormula_iff`: semantic substitution and restriction
  characterizations relating `τ.applyFormula Γ` to the pullback assignment `τ.evalAssign σ`.
* `isPRWith_iff_isSRWith_ofPartialAssign`: exact agreement of `IsPRWith` with `IsSRWith` on
  constant-only substitutions `Subst.ofPartialAssign α`.
* `IsSRWith.formulaSat_insert`, `IsSR.equisatisfiable`, `IsPR.equisatisfiable`,
  `ValidDeletionProof.not_formulaSat`: equisatisfiability of `SR`/`PR` additions and refutation
  soundness for `DRAT`, `DPR`, `DSR`, `PR`, `SR`, and their no-new-variable fragments.
* `IsResStep.unitPropDerives`, `IsBC.isRAT`, `IsRAT.isPR`, `IsSBC.isPR`, `UnitPropDerives.isPR`,
  `IsPR.isSR`: canonical redundancy-criterion hierarchy.
* `IsResProof.exists_isDRATMinusProof`, `IsSBCNoNewVarProof.exists_isDPRMinusProof`,
  `IsERProof.exists_isDRATProof`, `IsERProof.exists_isDPRProof`, `IsERProof.exists_isDSRProof`,
  and `sizeDSR ≤ sizeDPR ≤ sizeDRAT ≤ sizeRes` (with `⁻` and `sizeSBCNoNew` analogues):
  proof-system and proof-size simulation hierarchy.

## References

* [M. Järvisalo, M. J. H. Heule, A. Biere, *Inprocessing Rules*][JarvisaloHeuleBiere2012]
* [M. J. H. Heule, B. Kiesl, A. Biere, *Short Proofs Without New
  Variables*][HeuleKieslBiere2017]
* [B. Kiesl, M. Seidl, H. Tompits, A. Biere, *Local Redundancy in SAT: Generalizations of Blocked
  Clauses*][KieslSeidlTompitsBiere2018]
* [S. Buss, N. Thapen, *DRAT and Propagation Redundancy Proofs Without New
  Variables*][BussThapen2021]
* [S. Buss, J. Nordström, *Proof Complexity and SAT Solving*][BussNordstrom2021]
* [Y. K. Tan, M. J. H. Heule, M. O. Myreen, *cake_lpr: Verified Propagation Redundancy Checking in
  CakeML*][TanHeuleMyreen2021]
-/

public section

namespace Cslib.Logic.PL.Redundancy

open Finset

/-! ### Substitutions and Semantic Substitution Lemma -/

section Substitutions

variable {V : Type*}

/-- The target value assigned to a propositional variable by a substitution: either a Boolean
constant or a literal. -/
inductive SubstVal (V : Type*) where
  | const (b : Bool)
  | lit (l : Literal V)
  deriving DecidableEq

/-- Negation of a substitution value: flips Boolean constants and negates literals. -/
def SubstVal.negate : SubstVal V → SubstVal V
  | .const b => .const !b
  | .lit l => .lit l.negate

@[simp] lemma SubstVal.negate_const (b : Bool) :
    (SubstVal.const b : SubstVal V).negate = .const !b := by
  simp [SubstVal.negate]

@[simp] lemma SubstVal.negate_lit (l : Literal V) :
    (SubstVal.lit l).negate = .lit l.negate := by
  simp [SubstVal.negate]

@[simp] lemma SubstVal.negate_negate (v : SubstVal V) : v.negate.negate = v := by
  cases v with
  | const b => simp
  | lit l => simp

/-- Evaluation of a substitution value under a total Boolean assignment `σ`. -/
def SubstVal.eval (σ : V → Bool) : SubstVal V → Bool
  | .const b => b
  | .lit l => Literal.eval σ l

@[simp] lemma SubstVal.eval_const (σ : V → Bool) (b : Bool) :
    (SubstVal.const b).eval σ = b := by
  simp [SubstVal.eval]

@[simp] lemma SubstVal.eval_lit (σ : V → Bool) (l : Literal V) :
    (SubstVal.lit l).eval σ = Literal.eval σ l := by
  simp [SubstVal.eval]

@[simp] lemma SubstVal.eval_negate (σ : V → Bool) (v : SubstVal V) :
    v.negate.eval σ = !(v.eval σ) := by
  cases v with
  | const b => simp
  | lit l => simp

/-- A propositional substitution `τ` mapping each variable to `none` (identity), `some (.const b)`
(Boolean constant `b`), or `some (.lit l)` (literal `l`). -/
abbrev Subst (V : Type*) : Type _ := V → Option (SubstVal V)

/-- The identity substitution fixing every variable. -/
def Subst.id : Subst V := fun _ => none

@[simp] lemma Subst.id_apply (v : V) : (Subst.id : Subst V) v = none := by
  simp [Subst.id]

/-- Embed a partial assignment `α` as a constant-only substitution. -/
def Subst.ofPartialAssign (α : PartialAssign V) : Subst V :=
  fun v => (α v).map SubstVal.const

@[simp] lemma Subst.ofPartialAssign_apply (α : PartialAssign V) (v : V) :
    Subst.ofPartialAssign α v = (α v).map SubstVal.const := by
  simp [Subst.ofPartialAssign]

/-- Apply a substitution `τ` to a literal `l = (v, b)`. -/
def Subst.applyLit (τ : Subst V) (l : Literal V) : SubstVal V :=
  match τ l.1 with
  | none => .lit l
  | some val => if l.2 then val else val.negate

lemma Subst.applyLit_of_none {τ : Subst V} {l : Literal V} (h : τ l.1 = none) :
    τ.applyLit l = .lit l := by
  simp [Subst.applyLit, h]

lemma Subst.applyLit_of_some {τ : Subst V} {l : Literal V} {val : SubstVal V}
    (h : τ l.1 = some val) : τ.applyLit l = if l.2 then val else val.negate := by
  simp [Subst.applyLit, h]

@[simp] lemma Subst.applyLit_id (l : Literal V) : Subst.id.applyLit l = .lit l := by
  simp [Subst.applyLit]

lemma Subst.applyLit_negate (τ : Subst V) (l : Literal V) :
    τ.applyLit l.negate = (τ.applyLit l).negate := by
  rcases l with ⟨v, b⟩
  cases h : τ v with
  | none => simp [Subst.applyLit, Std.Sat.Literal.negate, h]
  | some val => cases b <;> simp [Subst.applyLit, Std.Sat.Literal.negate, h]

lemma Subst.applyLit_ofPartialAssign_eq_const_true (α : PartialAssign V) (l : Literal V) :
    (Subst.ofPartialAssign α).applyLit l = .const true ↔ SatisfiesLit α l := by
  rcases l with ⟨v, b⟩
  rw [satisfiesLit_iff]
  cases h : α v with
  | none => simp [Subst.applyLit, Subst.ofPartialAssign, h]
  | some c => cases b <;> cases c <;> simp [Subst.applyLit, Subst.ofPartialAssign, h]

lemma Subst.applyLit_ofPartialAssign_eq_lit (α : PartialAssign V) (l m : Literal V) :
    (Subst.ofPartialAssign α).applyLit l = .lit m ↔ α l.1 = none ∧ m = l := by
  rcases l with ⟨v, b⟩
  cases h : α v with
  | none => simp [Subst.applyLit, Subst.ofPartialAssign, h, eq_comm]
  | some c => cases b <;> simp [Subst.applyLit, Subst.ofPartialAssign, h]

/-- Pullback of a total assignment `σ` along substitution `τ`. -/
def Subst.evalAssign (τ : Subst V) (σ : V → Bool) : V → Bool :=
  fun v => (τ v).elim (σ v) (SubstVal.eval σ)

lemma Subst.evalAssign_of_none {τ : Subst V} {σ : V → Bool} {v : V} (h : τ v = none) :
    τ.evalAssign σ v = σ v := by
  simp [Subst.evalAssign, h]

lemma Subst.evalAssign_of_some {τ : Subst V} {σ : V → Bool} {v : V} {val : SubstVal V}
    (h : τ v = some val) : τ.evalAssign σ v = val.eval σ := by
  simp [Subst.evalAssign, h]

@[simp] lemma Subst.evalAssign_id (σ : V → Bool) : Subst.id.evalAssign σ = σ := by
  funext v
  simp [Subst.evalAssign]

lemma Subst.evalAssign_ofPartialAssign (α : PartialAssign V) (σ : V → Bool) (v : V) :
    (Subst.ofPartialAssign α).evalAssign σ v = (α v).getD (σ v) := by
  cases h : α v <;> simp [Subst.evalAssign, Subst.ofPartialAssign, h]

/-- Evaluating `τ.applyLit l` under `σ` agrees with evaluating `l` under the pullback assignment
`τ.evalAssign σ`. -/
theorem Subst.eval_applyLit (τ : Subst V) (σ : V → Bool) (l : Literal V) :
    (τ.applyLit l).eval σ = Literal.eval (τ.evalAssign σ) l := by
  rcases l with ⟨v, b⟩
  cases h : τ v with
  | none => simp [Subst.applyLit, Subst.evalAssign, h]
  | some val => cases b <;> simp [Subst.applyLit, Subst.evalAssign, h]

section DecidableSubst

variable [DecidableEq V]

/-- Apply substitution `τ` to a clause `C`, retaining all literals mapped to literals (and dropping
literals mapped to Boolean constants). -/
def Subst.applyClause (τ : Subst V) (C : Finset (Literal V)) : Finset (Literal V) :=
  C.biUnion fun l =>
    match τ.applyLit l with
    | .const _ => ∅
    | .lit m => {m}

lemma Subst.mem_applyClause {τ : Subst V} {C : Finset (Literal V)} {m : Literal V} :
    m ∈ τ.applyClause C ↔ ∃ l ∈ C, τ.applyLit l = .lit m := by
  simp only [Subst.applyClause, mem_biUnion]
  constructor
  · rintro ⟨l, hl, hm⟩
    cases h : τ.applyLit l with
    | const b => simp [h] at hm
    | lit n =>
      simp only [h, mem_singleton] at hm
      exact ⟨l, hl, hm ▸ h⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨l, hl, by simp [h]⟩

@[simp] lemma Subst.applyClause_id (C : Finset (Literal V)) : Subst.id.applyClause C = C := by
  ext m
  simp [Subst.mem_applyClause]

@[simp] lemma Subst.applyClause_empty (τ : Subst V) : τ.applyClause ∅ = ∅ := by
  simp [Subst.applyClause]

lemma Subst.applyClause_union (τ : Subst V) (C D : Finset (Literal V)) :
    τ.applyClause (C ∪ D) = τ.applyClause C ∪ τ.applyClause D := by
  ext m
  simp only [Subst.mem_applyClause, mem_union]
  aesop

lemma Subst.applyClause_ofPartialAssign_subset (α : PartialAssign V) (C : Finset (Literal V)) :
    (Subst.ofPartialAssign α).applyClause C ⊆ restrictClause α C := by
  intro m hm
  obtain ⟨l, hl, hlit⟩ := Subst.mem_applyClause.mp hm
  obtain ⟨hnone, rfl⟩ := (Subst.applyLit_ofPartialAssign_eq_lit α l m).mp hlit
  exact mem_restrictClause.mpr ⟨hl, by simp [hnone]⟩

lemma Subst.applyClause_ofPartialAssign_eq_restrictClause {α : PartialAssign V}
    {C : Finset (Literal V)} (hunsat : ¬ SatisfiesClause α C) :
    (Subst.ofPartialAssign α).applyClause C = restrictClause α C := by
  apply Subset.antisymm (Subst.applyClause_ofPartialAssign_subset α C)
  intro m hm
  obtain ⟨hmC, hne⟩ := mem_restrictClause.mp hm
  have hnone : α m.1 = none := by
    cases h : α m.1 with
    | none => rfl
    | some b =>
      by_cases hb : b = m.2
      · exfalso
        exact hunsat (satisfiesClause_iff.mpr ⟨m, hmC, satisfiesLit_iff.mpr (hb ▸ h)⟩)
      · exfalso
        have hnot : b = !m.2 := by cases b <;> cases m.2 <;> simp_all
        exact hne (hnot ▸ h)
  exact Subst.mem_applyClause.mpr
    ⟨m, hmC, (Subst.applyLit_ofPartialAssign_eq_lit α m m).mpr ⟨hnone, rfl⟩⟩

/-- A substitution `τ` satisfies clause `C` if it maps some literal of `C` to `true` or turns
`C` into a tautology containing complementary literals. -/
def Subst.SatisfiesClause (τ : Subst V) (C : Finset (Literal V)) : Prop :=
  (∃ l ∈ C, τ.applyLit l = .const true) ∨ IsTautology (τ.applyClause C)

/-- Decidability of `Subst.SatisfiesClause`. -/
instance instDecidableSubstSatisfiesClause (τ : Subst V) (C : Finset (Literal V)) :
    Decidable (τ.SatisfiesClause C) :=
  inferInstanceAs
    (Decidable ((∃ l ∈ C, τ.applyLit l = .const true) ∨ IsTautology (τ.applyClause C)))

lemma Subst.satisfiesClause_iff {τ : Subst V} {C : Finset (Literal V)} :
    τ.SatisfiesClause C ↔ (∃ l ∈ C, τ.applyLit l = .const true) ∨ IsTautology (τ.applyClause C) :=
  Iff.rfl

lemma Subst.satisfiesClause_ofPartialAssign_iff {α : PartialAssign V} {C : Finset (Literal V)}
    (hC : IsNontaut C) :
    (Subst.ofPartialAssign α).SatisfiesClause C ↔ Redundancy.SatisfiesClause α C := by
  rw [Subst.satisfiesClause_iff, Redundancy.satisfiesClause_iff]
  constructor
  · rintro (⟨l, hl, htrue⟩ | htaut)
    · exact ⟨l, hl, (Subst.applyLit_ofPartialAssign_eq_const_true α l).mp htrue⟩
    · exfalso
      have hsub : (Subst.ofPartialAssign α).applyClause C ⊆ C :=
        (Subst.applyClause_ofPartialAssign_subset α C).trans (restrictClause_subset α C)
      obtain ⟨l, hl, hln⟩ := isTautology_iff.mp htaut
      exact isNontaut_iff.mp hC l (hsub hl) (hsub hln)
  · rintro ⟨l, hl, hsat⟩
    exact Or.inl ⟨l, hl, (Subst.applyLit_ofPartialAssign_eq_const_true α l).mpr hsat⟩

/-- Apply substitution `τ` to a clause set `Γ`: drop clauses satisfied by `τ` and apply `τ` to
each remaining clause. -/
def Subst.applyFormula (τ : Subst V) (Γ : ClauseSet V) : ClauseSet V :=
  (Γ.filter fun C => ¬ τ.SatisfiesClause C).image τ.applyClause

lemma Subst.mem_applyFormula {τ : Subst V} {Γ : ClauseSet V} {D : Finset (Literal V)} :
    D ∈ τ.applyFormula Γ ↔ ∃ C ∈ Γ, ¬ τ.SatisfiesClause C ∧ τ.applyClause C = D := by
  simp [Subst.applyFormula, and_assoc]

lemma Subst.applyFormula_ofPartialAssign_eq_restrictFormula {α : PartialAssign V}
    {Γ : ClauseSet V} (hΓ : IsNontautFormula Γ) :
    (Subst.ofPartialAssign α).applyFormula Γ = restrictFormula α Γ := by
  ext D
  rw [Subst.mem_applyFormula, mem_restrictFormula]
  constructor
  · rintro ⟨C, hC, hunsat, rfl⟩
    have hCnt : IsNontaut C := isNontautFormula_iff.mp hΓ C hC
    have hunsat' : ¬ Redundancy.SatisfiesClause α C :=
      (Subst.satisfiesClause_ofPartialAssign_iff hCnt).not.mp hunsat
    exact ⟨C, hC, hunsat', (Subst.applyClause_ofPartialAssign_eq_restrictClause hunsat').symm⟩
  · rintro ⟨C, hC, hunsat, rfl⟩
    have hCnt : IsNontaut C := isNontautFormula_iff.mp hΓ C hC
    refine ⟨C, hC, (Subst.satisfiesClause_ofPartialAssign_iff hCnt).not.mpr hunsat, ?_⟩
    exact Subst.applyClause_ofPartialAssign_eq_restrictClause hunsat

/-- Clause-level semantic substitution lemma: `τ.evalAssign σ` satisfies `C` iff either `τ`
already satisfies `C` or `σ` satisfies `τ.applyClause C`. -/
theorem Subst.sat_applyClause_iff (τ : Subst V) (C : Finset (Literal V)) (σ : V → Bool) :
    (∃ l ∈ C, τ.evalAssign σ l.1 = l.2) ↔
      τ.SatisfiesClause C ∨ ∃ m ∈ τ.applyClause C, σ m.1 = m.2 := by
  constructor
  · rintro ⟨l, hl, hsat⟩
    have heval : (τ.applyLit l).eval σ = true := by
      rw [Subst.eval_applyLit, Literal.eval_eq_true_iff]
      exact hsat
    cases h : τ.applyLit l with
    | const b =>
      rw [h, SubstVal.eval_const] at heval
      exact Or.inl (Subst.satisfiesClause_iff.mpr (Or.inl ⟨l, hl, heval ▸ h⟩))
    | lit m =>
      rw [h, SubstVal.eval_lit, Literal.eval_eq_true_iff] at heval
      exact Or.inr ⟨m, Subst.mem_applyClause.mpr ⟨l, hl, h⟩, heval⟩
  · rintro (hsat | ⟨m, hm, hσm⟩)
    · rcases Subst.satisfiesClause_iff.mp hsat with ⟨l, hl, htrue⟩ | htaut
      · refine ⟨l, hl, (Literal.eval_eq_true_iff _ _).mp ?_⟩
        rw [← Subst.eval_applyLit, htrue, SubstVal.eval_const]
      · obtain ⟨m, hm, hσm⟩ := htaut.exists_sat σ
        obtain ⟨l, hl, hlit⟩ := Subst.mem_applyClause.mp hm
        refine ⟨l, hl, (Literal.eval_eq_true_iff _ _).mp ?_⟩
        rw [← Subst.eval_applyLit, hlit, SubstVal.eval_lit, Literal.eval_eq_true_iff]
        exact hσm
    · obtain ⟨l, hl, hlit⟩ := Subst.mem_applyClause.mp hm
      refine ⟨l, hl, (Literal.eval_eq_true_iff _ _).mp ?_⟩
      rw [← Subst.eval_applyLit, hlit, SubstVal.eval_lit, Literal.eval_eq_true_iff]
      exact hσm

/-- Fundamental semantic substitution theorem: `σ` satisfies `τ.applyFormula Γ` if and only if
the pullback assignment `τ.evalAssign σ` satisfies `Γ`. -/
theorem Subst.sat_applyFormula_iff (τ : Subst V) (Γ : ClauseSet V) (σ : V → Bool) :
    (τ.applyFormula Γ).Sat σ ↔ Γ.Sat (τ.evalAssign σ) := by
  constructor
  · intro hσ C hC
    rw [Subst.sat_applyClause_iff]
    by_cases hsat : τ.SatisfiesClause C
    · exact Or.inl hsat
    · exact Or.inr (hσ (τ.applyClause C) (Subst.mem_applyFormula.mpr ⟨C, hC, hsat, rfl⟩))
  · intro hσ D hD
    obtain ⟨C, hC, hunsat, rfl⟩ := Subst.mem_applyFormula.mp hD
    exact ((Subst.sat_applyClause_iff τ C σ).mp (hσ C hC)).resolve_left hunsat

/-- Semantic restriction theorem for partial assignments: `σ` satisfies `restrictFormula α Γ` if
and only if `fun v => (α v).getD (σ v)` satisfies `Γ`. -/
theorem sat_restrictFormula_iff (α : PartialAssign V) (Γ : ClauseSet V) (σ : V → Bool) :
    (restrictFormula α Γ).Sat σ ↔ Γ.Sat (fun v => (α v).getD (σ v)) := by
  have heq : (Subst.ofPartialAssign α).evalAssign σ = fun v => (α v).getD (σ v) := by
    funext v
    exact Subst.evalAssign_ofPartialAssign α σ v
  rw [← heq, ← Subst.sat_applyFormula_iff]
  constructor
  · intro hσ D hD
    obtain ⟨C, hC, hunsat, rfl⟩ := Subst.mem_applyFormula.mp hD
    have hunsat' : ¬ SatisfiesClause α C := fun h =>
      hunsat (Subst.satisfiesClause_iff.mpr (Or.inl (let ⟨l, hl, hs⟩ := satisfiesClause_iff.mp h;
        ⟨l, hl, (Subst.applyLit_ofPartialAssign_eq_const_true α l).mpr hs⟩)))
    rw [Subst.applyClause_ofPartialAssign_eq_restrictClause hunsat']
    exact hσ _ (mem_restrictFormula.mpr ⟨C, hC, hunsat', rfl⟩)
  · intro hσ D hD
    obtain ⟨C, hC, hunsat, rfl⟩ := mem_restrictFormula.mp hD
    by_cases htaut : IsTautology (restrictClause α C)
    · exact htaut.exists_sat σ
    · have hunsat' : ¬ (Subst.ofPartialAssign α).SatisfiesClause C := by
        rw [Subst.satisfiesClause_iff,
          Subst.applyClause_ofPartialAssign_eq_restrictClause hunsat]
        rintro (⟨l, hl, htrue⟩ | ht)
        · exact hunsat (satisfiesClause_iff.mpr
            ⟨l, hl, (Subst.applyLit_ofPartialAssign_eq_const_true α l).mp htrue⟩)
        · exact htaut ht
      rw [← Subst.applyClause_ofPartialAssign_eq_restrictClause hunsat]
      exact hσ _ (Subst.mem_applyFormula.mpr ⟨C, hC, hunsat', rfl⟩)

end DecidableSubst

end Substitutions

/-! ### Unit Propagation Structural Lemmas -/

section UnitPropHelpers

variable {V : Type*} [DecidableEq V]

lemma IsUnitResStep.mono {Φ Ψ : ClauseSet V} {C : Finset (Literal V)}
    (h : IsUnitResStep Φ C) (hsub : Φ ⊆ Ψ) : IsUnitResStep Ψ C := by
  rcases isUnitResStep_iff.mp h with ⟨D₁, hD₁, D₂, hD₂, x, hcard, hR⟩ | ⟨D, hD, hW⟩
  · exact isUnitResStep_iff.mpr (Or.inl ⟨D₁, hsub hD₁, D₂, hsub hD₂, x, hcard, hR⟩)
  · exact isUnitResStep_iff.mpr (Or.inr ⟨D, hsub hD, hW⟩)

lemma IsUnitPropProof.mono_axioms {Γ Δ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsUnitPropProof Γ pf) (hsub : Γ ⊆ Δ) : ∃ pf', IsUnitPropProof Δ pf' := by
  obtain ⟨cs, -, -, hderiv, hbot⟩ := (isUnitPropProof_iff.mp hpf).exists_trace
  refine ⟨traceOfClauses Δ cs, isUnitPropProof_iff.mpr (isClauseProof_traceOfClauses
    (hderiv.mono_axioms (fun hs h => h.mono hs) hsub)
    (union_subset_union_left hsub hbot))⟩

lemma UnitPropDerives.mono {Γ Δ : ClauseSet V} {L : Finset (Literal V)}
    (h : UnitPropDerives Γ L) (hsub : Γ ⊆ Δ) : UnitPropDerives Δ L := by
  obtain ⟨pf, hpf⟩ := unitPropDerives_iff.mp h
  exact unitPropDerives_iff.mpr (hpf.mono_axioms (union_subset_union_left hsub))

lemma UnitPropDerives.weaken {Γ : ClauseSet V} {L₁ L₂ : Finset (Literal V)}
    (h : UnitPropDerives Γ L₁) (hsub : L₁ ⊆ L₂) : UnitPropDerives Γ L₂ := by
  obtain ⟨pf, hpf⟩ := unitPropDerives_iff.mp h
  exact unitPropDerives_iff.mpr
    (hpf.mono_axioms (union_subset_union_right (image_subset_image hsub)))

private lemma isUnitResStep_erase_lit {Φ : ClauseSet V} {E : Finset (Literal V)} {l : Literal V}
    (hEnt : IsNontaut E) (hE : E ∈ Φ) (hlE : l ∈ E) (hneg : ({l.negate} : Finset (Literal V)) ∈ Φ) :
    IsUnitResStep Φ (E.erase l) := by
  rcases l with ⟨x, b⟩
  cases b
  · refine isUnitResStep_iff.mpr (Or.inl ⟨{(x, true)}, hneg, E, hE, x, Or.inl (card_singleton _),
      isResolvent_iff.mpr ⟨mem_singleton_self _, hlE, ?_, ?_⟩⟩)
    · simpa using hEnt.subset (erase_subset (x, false) E)
    · simp
  · refine isUnitResStep_iff.mpr (Or.inl ⟨E, hE, {(x, false)}, hneg, x, Or.inr (card_singleton _),
      isResolvent_iff.mpr ⟨hlE, mem_singleton_self _, ?_, ?_⟩⟩)
    · simpa using hEnt.subset (erase_subset (x, true) E)
    · simp

private lemma unitProp_derive_sdiff {Φ : ClauseSet V} {D S : Finset (Literal V)}
    (hDnt : IsNontaut D) (hD : D ∈ Φ)
    (hS : ∀ l ∈ S, ({l.negate} : Finset (Literal V)) ∈ Φ) :
    ∃ cs : List (Finset (Literal V)),
      IsClauseDerivation IsUnitResStep Φ cs ∧ D \ S ∈ Φ ∪ cs.toFinset := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨[], IsClauseDerivation.nil _ _, by simp [hD]⟩
  | @insert l S' hlS' ih =>
    obtain ⟨cs, hderiv, hmem⟩ := ih fun m hm => hS m (mem_insert_of_mem hm)
    by_cases hl : l ∈ D \ S'
    · have hstep : IsUnitResStep (Φ ∪ cs.toFinset) ((D \ S').erase l) :=
        isUnitResStep_erase_lit (hDnt.subset sdiff_subset) hmem hl
          (mem_union_left _ (hS l (mem_insert_self l S')))
      refine ⟨cs ++ [(D \ S').erase l], hderiv.append (IsClauseDerivation.singleton hstep), ?_⟩
      have heq : D \ insert l S' = (D \ S').erase l := by
        ext m
        simp only [mem_sdiff, mem_insert, mem_erase, not_or]
        tauto
      rw [heq, List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
      simp
    · have heq : D \ insert l S' = D \ S' := by
        ext m
        simp only [mem_sdiff, mem_insert, not_or] at hl ⊢
        constructor
        · rintro ⟨hmD, -, hmS'⟩
          exact ⟨hmD, hmS'⟩
        · rintro ⟨hmD, hmS'⟩
          exact ⟨hmD, fun h => hl ⟨h ▸ hmD, h ▸ hmS'⟩, hmS'⟩
      exact ⟨cs, hderiv, heq ▸ hmem⟩

/-- Every tautological clause is derivable by unit propagation from any formula. -/
lemma unitPropDerives_of_isTautology {Γ : ClauseSet V} {L : Finset (Literal V)}
    (htaut : IsTautology L) : UnitPropDerives Γ L := by
  obtain ⟨⟨x, b⟩, hl, hln⟩ := isTautology_iff.mp htaut
  let Ψ : ClauseSet V := Γ ∪ L.image fun m => {m.negate}
  have hpair : ({(x, true)} : Finset (Literal V)) ∈ Ψ ∧
      ({(x, false)} : Finset (Literal V)) ∈ Ψ := by
    cases b
    · exact ⟨mem_union_right _ (mem_image.mpr ⟨(x, false), hl, rfl⟩),
        mem_union_right _ (mem_image.mpr ⟨(x, true), hln, rfl⟩)⟩
    · exact ⟨mem_union_right _ (mem_image.mpr ⟨(x, false), hln, rfl⟩),
        mem_union_right _ (mem_image.mpr ⟨(x, true), hl, rfl⟩)⟩
  have hstep : IsUnitResStep Ψ ∅ :=
    isUnitResStep_iff.mpr (Or.inl ⟨{(x, true)}, hpair.1, {(x, false)}, hpair.2, x,
      Or.inl (card_singleton _),
      isResolvent_iff.mpr ⟨mem_singleton_self _, mem_singleton_self _,
        by simpa using isNontaut_empty, by simp⟩⟩)
  exact unitPropDerives_iff.mpr ⟨traceOfClauses Ψ [∅], isUnitPropProof_iff.mpr
    (isClauseProof_traceOfClauses (IsClauseDerivation.singleton hstep) (by simp))⟩

/-- Every superclause of a clause in `Γ` is derivable from `Γ` by unit propagation. -/
lemma unitPropDerives_of_mem_of_subset {Γ : ClauseSet V} {D L : Finset (Literal V)}
    (hD : D ∈ Γ) (hDL : D ⊆ L) : UnitPropDerives Γ L := by
  by_cases htaut : IsTautology L
  · exact unitPropDerives_of_isTautology htaut
  · have hDnt : IsNontaut D := (isNontaut_iff.mpr fun l hl hln =>
      htaut (isTautology_iff.mpr ⟨l, hl, hln⟩)).subset hDL
    let Ψ : ClauseSet V := Γ ∪ L.image fun m => {m.negate}
    obtain ⟨cs, hderiv, hbot⟩ := unitProp_derive_sdiff (Φ := Ψ) (D := D) (S := D) hDnt
      (mem_union_left _ hD) fun l hl => mem_union_right _ (mem_image.mpr ⟨l, hDL hl, rfl⟩)
    rw [sdiff_self] at hbot
    exact unitPropDerives_iff.mpr ⟨traceOfClauses Ψ cs,
      isUnitPropProof_iff.mpr (isClauseProof_traceOfClauses hderiv hbot)⟩

private lemma derive_pivot_unit {Ψ : ClauseSet V} {D C : Finset (Literal V)} {p : Literal V}
    (hD : D ∈ Ψ) (hpD : p ∈ D) (hsub : D.erase p ⊆ C) (hCnt : IsNontaut C)
    (hunits : ∀ l ∈ C, ({l.negate} : Finset (Literal V)) ∈ Ψ) :
    ∃ cs : List (Finset (Literal V)),
      IsClauseDerivation IsUnitResStep Ψ cs ∧ ({p} : Finset (Literal V)) ∈ Ψ ∪ cs.toFinset := by
  by_cases hnp : p.negate ∈ D
  · have hne : p.negate ≠ p := by
      rcases p with ⟨x, b⟩
      cases b <;> simp [Std.Sat.Literal.negate]
    have hmem : ({p} : Finset (Literal V)) ∈ Ψ := by
      simpa [negate_negate] using hunits p.negate (hsub (mem_erase.mpr ⟨hne, hnp⟩))
    exact ⟨[], IsClauseDerivation.nil _ _, by simpa using hmem⟩
  · have hDnt : IsNontaut D := by
      rw [isNontaut_iff]
      intro l hl hln
      by_cases hlp : l = p
      · exact hnp (hlp ▸ hln)
      · by_cases hlnp : l.negate = p
        · have hl' : l = p.negate := by
            have := congrArg Std.Sat.Literal.negate hlnp
            simpa [negate_negate] using this
          exact hnp (hl' ▸ hl)
        · exact isNontaut_iff.mp hCnt l (hsub (mem_erase.mpr ⟨hlp, hl⟩))
            (hsub (mem_erase.mpr ⟨hlnp, hln⟩))
    obtain ⟨cs, hderiv, hmem⟩ := unitProp_derive_sdiff (Φ := Ψ) (D := D) (S := D.erase p)
      hDnt hD fun l hl => hunits l (hsub hl)
    have hsdiff : D \ D.erase p = {p} := by
      ext l
      simp only [mem_sdiff, mem_erase, mem_singleton, not_and]
      constructor
      · rintro ⟨hlD, h⟩
        by_contra hne
        exact h hne hlD
      · rintro rfl
        exact ⟨hpD, fun h _ => h rfl⟩
    exact ⟨cs, hderiv, hsdiff ▸ hmem⟩

/-- Every resolution or weakening step is an asymmetric tautology (`UnitPropDerives`). -/
theorem IsResStep.unitPropDerives {Φ : ClauseSet V} {C : Finset (Literal V)}
    (h : IsResStep Φ C) : UnitPropDerives Φ C := by
  rcases isResStep_iff.mp h with ⟨D₁, hD₁, D₂, hD₂, x, hRes⟩ | ⟨D, hD, hW⟩
  · obtain ⟨hx₁, hx₂, hnt, rfl⟩ := isResolvent_iff.mp hRes
    let C' := D₁.erase (x, true) ∪ D₂.erase (x, false)
    let Ψ : ClauseSet V := Φ ∪ C'.image fun m => {m.negate}
    have hunits : ∀ l ∈ C', ({l.negate} : Finset (Literal V)) ∈ Ψ :=
      fun l hl => mem_union_right _ (mem_image.mpr ⟨l, hl, rfl⟩)
    obtain ⟨cs₁, hd₁, hmem₁⟩ := derive_pivot_unit (mem_union_left _ hD₁) hx₁ subset_union_left
      hnt hunits
    obtain ⟨cs₂, hd₂, hmem₂⟩ := derive_pivot_unit (mem_union_left _ hD₂) hx₂ subset_union_right
      hnt hunits
    have hd₂' : IsClauseDerivation IsUnitResStep (Ψ ∪ cs₁.toFinset) cs₂ :=
      hd₂.mono_axioms (fun hs hr => hr.mono hs) subset_union_left
    have hpos : ({(x, true)} : Finset (Literal V)) ∈ Ψ ∪ (cs₁ ++ cs₂).toFinset := by
      rw [List.toFinset_append, ← union_assoc]
      exact mem_union_left _ hmem₁
    have hneg : ({(x, false)} : Finset (Literal V)) ∈ Ψ ∪ (cs₁ ++ cs₂).toFinset := by
      rw [List.toFinset_append]
      rcases mem_union.mp hmem₂ with h₁ | h₂
      · exact mem_union_left _ h₁
      · exact mem_union_right _ (mem_union_right _ h₂)
    have hbot : IsUnitResStep (Ψ ∪ (cs₁ ++ cs₂).toFinset) ∅ :=
      isUnitResStep_iff.mpr (Or.inl ⟨{(x, true)}, hpos, {(x, false)}, hneg, x,
        Or.inl (card_singleton _),
        isResolvent_iff.mpr ⟨mem_singleton_self _, mem_singleton_self _,
          by simpa using isNontaut_empty, by simp⟩⟩)
    exact unitPropDerives_iff.mpr ⟨traceOfClauses Ψ ((cs₁ ++ cs₂) ++ [∅]),
      isUnitPropProof_iff.mpr (isClauseProof_traceOfClauses
        ((hd₁.append hd₂').append (IsClauseDerivation.singleton hbot)) (by simp))⟩
  · exact unitPropDerives_of_mem_of_subset hD (isWeakening_iff.mp hW).1

lemma restrictFormula_union (α : PartialAssign V) (Γ Δ : ClauseSet V) :
    restrictFormula α (Γ ∪ Δ) = restrictFormula α Γ ∪ restrictFormula α Δ := by
  ext D
  simp only [mem_restrictFormula, mem_union]
  aesop

/-- If `C` is nontautological and `Γ ⊢₁ C`, then `Γ|_{¬C}` itself has a unit-propagation
refutation. -/
lemma UnitPropDerives.isUnitPropProof_restrict_negAssign {Γ : ClauseSet V}
    {C : Finset (Literal V)} (hC : IsNontaut C) (hup : UnitPropDerives Γ C) :
    ∃ pf, IsUnitPropProof (restrictFormula (negAssign C) Γ) pf := by
  obtain ⟨pf, hpf⟩ := unitPropDerives_iff.mp hup
  obtain ⟨pf', hpf', -⟩ := hpf.restrict (negAssign C)
  have hempty : restrictFormula (negAssign C) (C.image fun l => {l.negate}) = ∅ := by
    ext D
    simp only [mem_restrictFormula, mem_image, notMem_empty, iff_false]
    rintro ⟨E, ⟨l, hlC, rfl⟩, hunsat, -⟩
    exact hunsat (satisfiesClause_iff.mpr ⟨l.negate, mem_singleton_self _,
      (satisfiesLit_negAssign_iff hC).mpr (by simpa [negate_negate] using hlC)⟩)
  rw [restrictFormula_union, hempty, union_empty] at hpf'
  exact ⟨pf', hpf'⟩

end UnitPropHelpers

/-! ### Propagation Redundancy (`PR`) and Substitution Redundancy (`SR`) -/

section PRAndSR

variable {V : Type*} [DecidableEq V]

/-- `C` is propagation redundant (`PR`) with respect to `Γ` witnessed by partial assignment `α`:
`C` is nontautological, `α` satisfies `C`, and `Γ|_{¬C} ⊢₁ D|_α` for every clause `D ∈ Γ` not
satisfied by `α`. -/
def IsPRWith (Γ : ClauseSet V) (C : Finset (Literal V)) (α : PartialAssign V) : Prop :=
  IsNontaut C ∧ SatisfiesClause α C ∧
    ∀ D ∈ Γ, ¬ SatisfiesClause α D →
      UnitPropDerives (restrictFormula (negAssign C) Γ) (restrictClause α D)

/-- `C` is propagation redundant (`PR`) with respect to `Γ`. -/
def IsPR (Γ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  ∃ α : PartialAssign V, IsPRWith Γ C α

/-- `C` is substitution redundant (`SR`) with respect to `Γ` witnessed by substitution `τ`:
`C` is nontautological, `τ` satisfies `C`, and `Γ|_{¬C} ⊢₁ D|_τ` for every clause `D ∈ Γ` not
satisfied by `τ`. -/
def IsSRWith (Γ : ClauseSet V) (C : Finset (Literal V)) (τ : Subst V) : Prop :=
  IsNontaut C ∧ τ.SatisfiesClause C ∧
    ∀ D ∈ Γ, ¬ τ.SatisfiesClause D →
      UnitPropDerives (restrictFormula (negAssign C) Γ) (τ.applyClause D)

/-- `C` is substitution redundant (`SR`) with respect to `Γ`. -/
def IsSR (Γ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  ∃ τ : Subst V, IsSRWith Γ C τ

lemma isPRWith_iff {Γ : ClauseSet V} {C : Finset (Literal V)} {α : PartialAssign V} :
    IsPRWith Γ C α ↔
      IsNontaut C ∧ SatisfiesClause α C ∧
        ∀ D ∈ Γ, ¬ SatisfiesClause α D →
          UnitPropDerives (restrictFormula (negAssign C) Γ) (restrictClause α D) := Iff.rfl

lemma isPR_iff {Γ : ClauseSet V} {C : Finset (Literal V)} :
    IsPR Γ C ↔ ∃ α : PartialAssign V, IsPRWith Γ C α := Iff.rfl

lemma isSRWith_iff {Γ : ClauseSet V} {C : Finset (Literal V)} {τ : Subst V} :
    IsSRWith Γ C τ ↔
      IsNontaut C ∧ τ.SatisfiesClause C ∧
        ∀ D ∈ Γ, ¬ τ.SatisfiesClause D →
          UnitPropDerives (restrictFormula (negAssign C) Γ) (τ.applyClause D) := Iff.rfl

lemma isSR_iff {Γ : ClauseSet V} {C : Finset (Literal V)} :
    IsSR Γ C ↔ ∃ τ : Subst V, IsSRWith Γ C τ := Iff.rfl

/-- Exact agreement between propagation redundancy and substitution redundancy on constant-only
substitutions `Subst.ofPartialAssign α`. -/
theorem isPRWith_iff_isSRWith_ofPartialAssign {Γ : ClauseSet V} {C : Finset (Literal V)}
    {α : PartialAssign V} :
    IsPRWith Γ C α ↔ IsSRWith Γ C (Subst.ofPartialAssign α) := by
  rw [isPRWith_iff, isSRWith_iff]
  constructor
  · rintro ⟨hC, hsatC, himp⟩
    refine ⟨hC, (Subst.satisfiesClause_ofPartialAssign_iff hC).mpr hsatC, fun D hD hunsat => ?_⟩
    have hunsat' : ¬ SatisfiesClause α D := fun h =>
      hunsat (Subst.satisfiesClause_iff.mpr (Or.inl (let ⟨l, hl, hs⟩ := satisfiesClause_iff.mp h;
        ⟨l, hl, (Subst.applyLit_ofPartialAssign_eq_const_true α l).mpr hs⟩)))
    rw [Subst.applyClause_ofPartialAssign_eq_restrictClause hunsat']
    exact himp D hD hunsat'
  · rintro ⟨hC, hsatC, himp⟩
    refine ⟨hC, (Subst.satisfiesClause_ofPartialAssign_iff hC).mp hsatC, fun D hD hunsat => ?_⟩
    by_cases htaut : IsTautology (restrictClause α D)
    · exact unitPropDerives_of_isTautology htaut
    · have hunsat' : ¬ (Subst.ofPartialAssign α).SatisfiesClause D := by
        rw [Subst.satisfiesClause_iff,
          Subst.applyClause_ofPartialAssign_eq_restrictClause hunsat]
        rintro (⟨l, hl, htrue⟩ | ht)
        · exact hunsat (satisfiesClause_iff.mpr
            ⟨l, hl, (Subst.applyLit_ofPartialAssign_eq_const_true α l).mp htrue⟩)
        · exact htaut ht
      have hup := himp D hD hunsat'
      rwa [Subst.applyClause_ofPartialAssign_eq_restrictClause hunsat] at hup

/-- Every propagation-redundant clause is substitution redundant. -/
lemma IsPR.isSR {Γ : ClauseSet V} {C : Finset (Literal V)} (h : IsPR Γ C) : IsSR Γ C := by
  obtain ⟨α, hα⟩ := isPR_iff.mp h
  exact isSR_iff.mpr ⟨Subst.ofPartialAssign α, isPRWith_iff_isSRWith_ofPartialAssign.mp hα⟩

/-- Soundness of adding an `SR` clause: preserves satisfiability. -/
theorem IsSRWith.formulaSat_insert {Γ : ClauseSet V} {C : Finset (Literal V)} {τ : Subst V}
    (hSR : IsSRWith Γ C τ) (hsat : ClauseSet.Satisfiable Γ) :
    ClauseSet.Satisfiable (insert C Γ) := by
  obtain ⟨hCnt, hτC, himp⟩ := isSRWith_iff.mp hSR
  obtain ⟨σ, hσ⟩ := hsat
  by_cases hσC : ∃ l ∈ C, σ l.1 = l.2
  · exact ⟨σ, ClauseSet.sat_insert_iff.mpr ⟨hσC, hσ⟩⟩
  · push Not at hσC
    have hσ_neg : (restrictFormula (negAssign C) Γ).Sat σ := by
      rw [sat_restrictFormula_iff]
      intro D hD
      obtain ⟨l, hlD, hσl⟩ := hσ D hD
      refine ⟨l, hlD, ?_⟩
      cases hval : negAssign C l.1 with
      | none => simp [hval, hσl]
      | some b =>
        have hlnC : (l.1, !b) ∈ C :=
          (satisfiesLit_negAssign_iff hCnt (l := (l.1, b))).mp (satisfiesLit_iff.mpr hval)
        by_cases hb : b = l.2
        · simp [hval, hb]
        · exfalso
          have hnot : (!b) = l.2 := by cases b <;> cases l.2 <;> simp_all
          exact hσC (l.1, !b) hlnC (hσl.trans hnot.symm)
    refine ⟨τ.evalAssign σ, ClauseSet.sat_insert_iff.mpr ⟨?_, ?_⟩⟩
    · exact (Subst.sat_applyClause_iff τ C σ).mpr (Or.inl hτC)
    · rw [← Subst.sat_applyFormula_iff]
      intro D' hD'
      obtain ⟨D, hDΓ, hunsat, rfl⟩ := Subst.mem_applyFormula.mp hD'
      exact (himp D hDΓ hunsat).sat_of_sat hσ_neg

/-- Adding an `SR` clause preserves equisatisfiability. -/
theorem IsSR.equisatisfiable {Γ : ClauseSet V} {C : Finset (Literal V)} (h : IsSR Γ C) :
    Equisatisfiable Γ (insert C Γ) := by
  rw [equisatisfiable_iff]
  refine ⟨fun hsat => ?_, fun ⟨σ, hσ⟩ => ⟨σ, (ClauseSet.sat_insert_iff.mp hσ).2⟩⟩
  obtain ⟨τ, hτ⟩ := isSR_iff.mp h
  exact hτ.formulaSat_insert hsat

/-- Soundness of adding a `PR` clause: preserves satisfiability. -/
lemma IsPRWith.formulaSat_insert {Γ : ClauseSet V} {C : Finset (Literal V)} {α : PartialAssign V}
    (hPR : IsPRWith Γ C α) (hsat : ClauseSet.Satisfiable Γ) :
    ClauseSet.Satisfiable (insert C Γ) :=
  (isPRWith_iff_isSRWith_ofPartialAssign.mp hPR).formulaSat_insert hsat

/-- Adding a `PR` clause preserves equisatisfiability. -/
theorem IsPR.equisatisfiable {Γ : ClauseSet V} {C : Finset (Literal V)} (h : IsPR Γ C) :
    Equisatisfiable Γ (insert C Γ) :=
  h.isSR.equisatisfiable

/-! ### Redundancy-Criterion Hierarchy (`BC → RAT → PR → SR`, `SBC → PR`, `AT → PR`) -/

/-- Every blocked clause for literal `p` is a `RAT` clause for `p`. -/
lemma IsBC.isRAT {C : Finset (Literal V)} {p : Literal V} {Γ : ClauseSet V}
    (h : IsBC C p Γ) : IsRAT C p Γ := by
  obtain ⟨hnt, hp, hblock⟩ := isBC_iff.mp h
  exact isRAT_iff.mpr ⟨hnt, hp, fun D hD hnp => unitPropDerives_of_isTautology (hblock D hD hnp)⟩

lemma IsBlockedClause.isRATClause {C : Finset (Literal V)} {Γ : ClauseSet V}
    (h : IsBlockedClause C Γ) : IsRATClause C Γ := by
  obtain ⟨p, hp⟩ := isBlockedClause_iff.mp h
  exact isRATClause_iff.mpr ⟨p, hp.isRAT⟩

private lemma negAssign_eq_none_of_not_mem_vars {C : Finset (Literal V)} (hC : IsNontaut C)
    {v : V} (hv : v ∉ varsClause C) : negAssign C v = none := by
  cases h : negAssign C v with
  | none => rfl
  | some b =>
    have hmem : (v, !b) ∈ C :=
      (satisfiesLit_negAssign_iff hC (l := (v, b))).mp (satisfiesLit_iff.mpr h)
    exact absurd (mem_varsClause.mpr ⟨!b, hmem⟩) hv

private lemma sbcAssign_eq_none_of_not_mem_vars {C L : Finset (Literal V)} (hC : IsNontaut C)
    (hLC : L ⊆ C) {v : V} (hv : v ∉ varsClause C) : sbcAssign L (C \ L) v = none := by
  cases h : sbcAssign L (C \ L) v with
  | none => rfl
  | some b =>
    rcases (satisfiesLit_sbcAssign_iff hC hLC (l := (v, b))).mp (satisfiesLit_iff.mpr h) with
      hL | hCL
    · exact absurd (mem_varsClause.mpr ⟨b, hLC hL⟩) hv
    · exact absurd (mem_varsClause.mpr ⟨!b, (mem_sdiff.mp hCL).1⟩) hv

private lemma sbcAssign_eq_negAssign_of_not_mem_vars {C L : Finset (Literal V)}
    (hC : IsNontaut C) (hLC : L ⊆ C) {v : V} (hv : v ∉ varsClause L) :
    sbcAssign L (C \ L) v = negAssign C v := by
  have hvL : ∀ b : Bool, (v, b) ∉ L := fun b h => hv (mem_varsClause.mpr ⟨b, h⟩)
  cases h1 : sbcAssign L (C \ L) v with
  | none =>
    cases h2 : negAssign C v with
    | none => rfl
    | some b =>
      have hmemC : (v, !b) ∈ C :=
        (satisfiesLit_negAssign_iff hC (l := (v, b))).mp (satisfiesLit_iff.mpr h2)
      have hsat : SatisfiesLit (sbcAssign L (C \ L)) (v, b) :=
        (satisfiesLit_sbcAssign_iff hC hLC).mpr (Or.inr (mem_sdiff.mpr ⟨hmemC, hvL (!b)⟩))
      rw [satisfiesLit_iff, h1] at hsat
      cases hsat
  | some b =>
    rcases (satisfiesLit_sbcAssign_iff hC hLC (l := (v, b))).mp (satisfiesLit_iff.mpr h1) with
      hL | hCL
    · exact absurd hL (hvL b)
    · have hsat : SatisfiesLit (negAssign C) (v, b) :=
        (satisfiesLit_negAssign_iff hC).mpr (mem_sdiff.mp hCL).1
      exact (satisfiesLit_iff.mp hsat).symm

private lemma restrictClause_sbcAssign_eq_negAssign {C L D : Finset (Literal V)}
    (hC : IsNontaut C) (hLC : L ⊆ C) (hdisj : Disjoint (varsClause D) (varsClause L)) :
    (SatisfiesClause (sbcAssign L (C \ L)) D ↔ SatisfiesClause (negAssign C) D) ∧
      restrictClause (sbcAssign L (C \ L)) D = restrictClause (negAssign C) D := by
  have heq : ∀ l ∈ D, sbcAssign L (C \ L) l.1 = negAssign C l.1 := fun l hl =>
    sbcAssign_eq_negAssign_of_not_mem_vars hC hLC
      (disjoint_left.mp hdisj (mem_varsClause.mpr ⟨l.2, hl⟩))
  refine ⟨?_, ?_⟩
  · simp only [satisfiesClause_iff, satisfiesLit_iff]
    exact exists_congr fun l => and_congr_right fun hl => by rw [heq l hl]
  · ext l
    simp only [mem_restrictClause]
    exact and_congr_right fun hl => by rw [heq l hl]

private lemma rat_restrict_subset {Γ : ClauseSet V} {C D : Finset (Literal V)} {p : Literal V}
    (hC : IsNontaut C) (hpC : p ∈ C)
    (hunsat : ¬ SatisfiesClause (sbcAssign {p} (C \ {p})) D) :
    restrictFormula (negAssign C) (Γ ∪ (C.erase p ∪ D.erase p.negate).image fun l => {l.negate}) ⊆
      restrictFormula (negAssign C) Γ ∪
        (restrictClause (sbcAssign {p} (C \ {p})) D).image fun l => {l.negate} := by
  rw [restrictFormula_union]
  refine union_subset_union_right ?_
  intro E hE
  obtain ⟨F, hF, hFunsat, rfl⟩ := mem_restrictFormula.mp hE
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hF
  have hl_not_C : l ∉ C := fun hlC => hFunsat (satisfiesClause_iff.mpr
    ⟨l.negate, mem_singleton_self _, (satisfiesLit_negAssign_iff hC).mpr (by simpa using hlC)⟩)
  have hlD : l ∈ D.erase p.negate := (mem_union.mp hl).resolve_left fun h =>
    hl_not_C (mem_of_mem_erase h)
  have hln_not_C : l.negate ∉ C := fun hlnC => by
    by_cases hlnp : l.negate = p
    · have : l = p.negate := by
        have := congrArg Std.Sat.Literal.negate hlnp
        simpa [negate_negate] using this
      exact (mem_erase.mp hlD).1 this
    · refine hunsat (satisfiesClause_iff.mpr ⟨l, mem_of_mem_erase hlD,
        (satisfiesLit_sbcAssign_iff hC (singleton_subset_iff.mpr hpC)).mpr (Or.inr ?_)⟩)
      exact mem_sdiff.mpr ⟨hlnC, by simp [hlnp]⟩
  have hnot_vars : l.1 ∉ varsClause C := fun hv => by
    obtain ⟨b, hb⟩ := mem_varsClause.mp hv
    rcases l with ⟨v, b'⟩
    cases b <;> cases b' <;> simp_all [Std.Sat.Literal.negate]
  have hneg_none : negAssign C l.1 = none := negAssign_eq_none_of_not_mem_vars hC hnot_vars
  have hsbc_none : sbcAssign {p} (C \ {p}) l.1 = none :=
    sbcAssign_eq_none_of_not_mem_vars hC (singleton_subset_iff.mpr hpC) hnot_vars
  have hreq : restrictClause (negAssign C) {l.negate} = {l.negate} := by
    ext m
    simp only [mem_restrictClause, mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    simp [Std.Sat.Literal.negate, hneg_none]
  rw [hreq]
  exact mem_image.mpr ⟨l, mem_restrictClause.mpr ⟨mem_of_mem_erase hlD, by simp [hsbc_none]⟩, rfl⟩

/-- Every `RAT` clause is propagation redundant (`PR`), witnessed by flipping the pivot literal
relative to `negAssign C`. -/
theorem IsRAT.isPR {C : Finset (Literal V)} {p : Literal V} {Γ : ClauseSet V}
    (h : IsRAT C p Γ) : IsPR Γ C := by
  obtain ⟨hC, hpC, hrat⟩ := isRAT_iff.mp h
  let α : PartialAssign V := sbcAssign {p} (C \ {p})
  have hsub : ({p} : Finset (Literal V)) ⊆ C := singleton_subset_iff.mpr hpC
  refine isPR_iff.mpr ⟨α, isPRWith_iff.mpr ⟨hC,
    satisfiesClause_iff.mpr
      ⟨p, hpC, (satisfiesLit_sbcAssign_iff hC hsub).mpr (Or.inl (mem_singleton_self p))⟩,
    fun D hD hunsat => ?_⟩⟩
  by_cases hnp : p.negate ∈ D
  · obtain ⟨pf, hpf⟩ := unitPropDerives_iff.mp (hrat D hD hnp)
    obtain ⟨pf', hpf', -⟩ := hpf.restrict (negAssign C)
    exact unitPropDerives_iff.mpr (hpf'.mono_axioms (rat_restrict_subset hC hpC hunsat))
  · have hp_not_D : p ∉ D := fun hpD => hunsat (satisfiesClause_iff.mpr
      ⟨p, hpD, (satisfiesLit_sbcAssign_iff hC hsub).mpr (Or.inl (mem_singleton_self p))⟩)
    have hdisj : Disjoint (varsClause D) (varsClause {p}) := by
      rw [disjoint_left]
      intro v hvD hvP
      obtain ⟨b, hbD⟩ := mem_varsClause.mp hvD
      obtain ⟨b', hb'P⟩ := mem_varsClause.mp hvP
      have hvp : v = p.1 := by simpa using congrArg Prod.fst (mem_singleton.mp hb'P)
      subst hvp
      rcases p with ⟨x, bp⟩
      cases b <;> cases bp <;> simp_all [Std.Sat.Literal.negate]
    obtain ⟨hsat_iff, hreq⟩ := restrictClause_sbcAssign_eq_negAssign hC hsub hdisj
    rw [hreq]
    exact unitPropDerives_of_mem_of_subset
      (mem_restrictFormula.mpr ⟨D, hD, hsat_iff.not.mp hunsat, rfl⟩) Subset.rfl

lemma IsRATClause.isPR {C : Finset (Literal V)} {Γ : ClauseSet V}
    (h : IsRATClause C Γ) : IsPR Γ C := by
  obtain ⟨p, hp⟩ := isRATClause_iff.mp h
  exact hp.isPR

/-- Every set-blocked clause (`SBC`) is propagation redundant (`PR`), witnessed by
`sbcAssign L (C \ L)`. -/
theorem IsSBC.isPR {C L : Finset (Literal V)} {Γ : ClauseSet V}
    (h : IsSBC C L Γ) : IsPR Γ C := by
  obtain ⟨hC, ⟨l₀, hl₀⟩, hLC, hblock⟩ := isSBC_iff.mp h
  let α : PartialAssign V := sbcAssign L (C \ L)
  refine isPR_iff.mpr ⟨α, isPRWith_iff.mpr ⟨hC,
    satisfiesClause_iff.mpr ⟨l₀, hLC hl₀,
      (satisfiesLit_sbcAssign_iff hC hLC).mpr (Or.inl hl₀)⟩,
    fun D hD hunsat => ?_⟩⟩
  have hDL : Disjoint D L := disjoint_left.mpr fun l hlD hlL =>
    hunsat (satisfiesClause_iff.mpr ⟨l, hlD, (satisfiesLit_sbcAssign_iff hC hLC).mpr (Or.inl hlL)⟩)
  by_cases hDnL : (D ∩ negLitSet L).Nonempty
  · obtain ⟨l, hl, hln⟩ := isTautology_iff.mp (hblock D hD hDnL hDL)
    have hD_taut : IsTautology (restrictClause α D) := by
      have hnot_in_CL : ∀ m ∈ C \ L, m.negate ∉ D \ negLitSet L := fun m hm hmn =>
        hunsat (satisfiesClause_iff.mpr ⟨m.negate, (mem_sdiff.mp hmn).1,
          (satisfiesLit_sbcAssign_iff hC hLC).mpr (Or.inr (by simpa [negate_negate] using hm))⟩)
      rcases mem_union.mp hl with hlCL | hlD <;> rcases mem_union.mp hln with hlnCL | hlnD
      · exact absurd (mem_sdiff.mp hlnCL).1 (isNontaut_iff.mp hC l (mem_sdiff.mp hlCL).1)
      · exact absurd hlnD (hnot_in_CL l hlCL)
      · exact absurd hlD (by simpa [negate_negate] using hnot_in_CL l.negate hlnCL)
      · refine isTautology_iff.mpr ⟨l, mem_restrictClause.mpr ⟨(mem_sdiff.mp hlD).1, fun hf => ?_⟩,
          mem_restrictClause.mpr ⟨(mem_sdiff.mp hlnD).1, fun hf => ?_⟩⟩
        · exact hunsat (satisfiesClause_iff.mpr
            ⟨l.negate, (mem_sdiff.mp hlnD).1, satisfiesLit_iff.mpr hf⟩)
        · exact hunsat (satisfiesClause_iff.mpr
            ⟨l, (mem_sdiff.mp hlD).1,
              satisfiesLit_iff.mpr (by simpa [Std.Sat.Literal.negate] using hf)⟩)
    exact unitPropDerives_of_isTautology hD_taut
  · rw [not_nonempty_iff_eq_empty] at hDnL
    have hdisj : Disjoint (varsClause D) (varsClause L) := by
      rw [disjoint_left]
      intro v hvD hvL
      obtain ⟨b, hbD⟩ := mem_varsClause.mp hvD
      obtain ⟨b', hb'L⟩ := mem_varsClause.mp hvL
      by_cases hbb : b = b'
      · exact disjoint_left.mp hDL (hbb ▸ hbD) hb'L
      · have hneg : (v, b) ∈ D ∩ negLitSet L := by
          refine mem_inter.mpr ⟨hbD, mem_negLitSet.mpr ?_⟩
          have hb' : (!b) = b' := by cases b <;> cases b' <;> simp_all
          change (v, !b) ∈ L
          rwa [hb']
        rw [hDnL] at hneg
        exact absurd hneg (notMem_empty _)
    obtain ⟨hsat_iff, hreq⟩ := restrictClause_sbcAssign_eq_negAssign hC hLC hdisj
    rw [hreq]
    exact unitPropDerives_of_mem_of_subset
      (mem_restrictFormula.mpr ⟨D, hD, hsat_iff.not.mp hunsat, rfl⟩) Subset.rfl

lemma IsSBCClause.isPR {C : Finset (Literal V)} {Γ : ClauseSet V}
    (h : IsSBCClause C Γ) : IsPR Γ C := by
  obtain ⟨L, hL⟩ := isSBCClause_iff.mp h
  exact hL.isPR

lemma IsBC.isPR {C : Finset (Literal V)} {p : Literal V} {Γ : ClauseSet V}
    (h : IsBC C p Γ) : IsPR Γ C :=
  h.isRAT.isPR

/-- Every nonempty nontautological asymmetric tautology (`Γ ⊢₁ C`) is propagation redundant. -/
theorem UnitPropDerives.isPR {Γ : ClauseSet V} {C : Finset (Literal V)}
    (hC : IsNontaut C) (hne : C.Nonempty) (hup : UnitPropDerives Γ C) : IsPR Γ C := by
  obtain ⟨l₀, hl₀⟩ := hne
  obtain ⟨pf, hpf⟩ := hup.isUnitPropProof_restrict_negAssign hC
  let α : PartialAssign V := assignOfLitSet {l₀}
  have hnt_s : IsNontaut ({l₀} : Finset (Literal V)) := hC.subset (singleton_subset_iff.mpr hl₀)
  refine isPR_iff.mpr ⟨α, isPRWith_iff.mpr ⟨hC,
    satisfiesClause_iff.mpr
      ⟨l₀, hl₀, (satisfiesLit_assignOfLitSet_iff hnt_s).mpr (mem_singleton_self _)⟩,
    fun D _ _ => unitPropDerives_iff.mpr (hpf.mono_axioms subset_union_left)⟩⟩

end PRAndSR

/-! ### Deletion Proof Systems (`DRAT`, `DPR`, `DSR`, `DRAT⁻`, `DPR⁻`, `DSR⁻`) and `PR`/`SR` -/

section DeletionSystems

variable {V : Type*}

/-- A single step in a redundancy proof with clause deletion: either add or delete a clause. -/
inductive RedundancyStep (V : Type*) where
  | add (C : Finset (Literal V))
  | del (C : Finset (Literal V))
  deriving DecidableEq

variable [DecidableEq V]

/-- Apply a single addition or deletion step to a clause set. -/
def RedundancyStep.apply (Φ : ClauseSet V) : RedundancyStep V → ClauseSet V
  | .add C => insert C Φ
  | .del C => Φ.erase C

@[simp] lemma RedundancyStep.apply_add (Φ : ClauseSet V) (C : Finset (Literal V)) :
    RedundancyStep.apply Φ (.add C) = insert C Φ := by
  simp [RedundancyStep.apply]

@[simp] lemma RedundancyStep.apply_del (Φ : ClauseSet V) (C : Finset (Literal V)) :
    RedundancyStep.apply Φ (.del C) = Φ.erase C := by
  simp [RedundancyStep.apply]

/-- Apply a sequence of addition/deletion steps to a starting clause set. -/
def RedundancyStep.applyList (Γ : ClauseSet V) (steps : List (RedundancyStep V)) : ClauseSet V :=
  steps.foldl RedundancyStep.apply Γ

@[simp] lemma RedundancyStep.applyList_nil (Γ : ClauseSet V) :
    RedundancyStep.applyList Γ [] = Γ := by
  simp [RedundancyStep.applyList]

@[simp] lemma RedundancyStep.applyList_cons (Γ : ClauseSet V) (s : RedundancyStep V)
    (rest : List (RedundancyStep V)) :
    RedundancyStep.applyList Γ (s :: rest) =
      RedundancyStep.applyList (RedundancyStep.apply Γ s) rest := by
  simp [RedundancyStep.applyList]

lemma RedundancyStep.applyList_append (Γ : ClauseSet V)
    (s₁ s₂ : List (RedundancyStep V)) :
    RedundancyStep.applyList Γ (s₁ ++ s₂) =
      RedundancyStep.applyList (RedundancyStep.applyList Γ s₁) s₂ :=
  List.foldl_append

lemma RedundancyStep.applyList_map_add (Γ : ClauseSet V) (cs : List (Finset (Literal V))) :
    RedundancyStep.applyList Γ (cs.map RedundancyStep.add) = Γ ∪ cs.toFinset := by
  induction cs generalizing Γ with
  | nil => simp
  | cons c cs ih =>
    simp [ih (insert c Γ), insert_union, union_insert]

/-- A sequence of addition/deletion steps is a valid `rule`-derivation from `Γ` if each `add C`
satisfies `rule Φ C` with respect to the current clause set `Φ`. -/
def ValidDeletionDerivation (rule : ClauseSet V → Finset (Literal V) → Prop) :
    ClauseSet V → List (RedundancyStep V) → Prop
  | _, [] => True
  | Φ, .add C :: rest => rule Φ C ∧ ValidDeletionDerivation rule (insert C Φ) rest
  | Φ, .del C :: rest => ValidDeletionDerivation rule (Φ.erase C) rest

@[simp] lemma validDeletionDerivation_nil (rule : ClauseSet V → Finset (Literal V) → Prop)
    (Γ : ClauseSet V) : ValidDeletionDerivation rule Γ [] := trivial

lemma validDeletionDerivation_cons_add {rule : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {C : Finset (Literal V)} {rest : List (RedundancyStep V)} :
    ValidDeletionDerivation rule Γ (.add C :: rest) ↔
      rule Γ C ∧ ValidDeletionDerivation rule (insert C Γ) rest := Iff.rfl

lemma validDeletionDerivation_cons_del {rule : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {C : Finset (Literal V)} {rest : List (RedundancyStep V)} :
    ValidDeletionDerivation rule Γ (.del C :: rest) ↔
      ValidDeletionDerivation rule (Γ.erase C) rest := Iff.rfl

lemma ValidDeletionDerivation.append {rule : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {s₁ s₂ : List (RedundancyStep V)} :
    ValidDeletionDerivation rule Γ (s₁ ++ s₂) ↔
      ValidDeletionDerivation rule Γ s₁ ∧
        ValidDeletionDerivation rule (RedundancyStep.applyList Γ s₁) s₂ := by
  induction s₁ generalizing Γ with
  | nil => simp
  | cons s rest ih =>
    cases s with
    | add C =>
      simp only [List.cons_append, validDeletionDerivation_cons_add,
        RedundancyStep.applyList_cons, RedundancyStep.apply_add, ih, and_assoc]
    | del C =>
      simp only [List.cons_append, validDeletionDerivation_cons_del,
        RedundancyStep.applyList_cons, RedundancyStep.apply_del, ih]

lemma ValidDeletionDerivation.mono_rule {r₁ r₂ : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (h : ValidDeletionDerivation r₁ Γ steps) (himp : ∀ Φ C, r₁ Φ C → r₂ Φ C) :
    ValidDeletionDerivation r₂ Γ steps := by
  induction steps generalizing Γ with
  | nil => trivial
  | cons s rest ih =>
    cases s with
    | add C =>
      obtain ⟨hC, hrest⟩ := validDeletionDerivation_cons_add.mp h
      exact validDeletionDerivation_cons_add.mpr ⟨himp _ _ hC, ih hrest⟩
    | del C =>
      exact validDeletionDerivation_cons_del.mpr (ih (validDeletionDerivation_cons_del.mp h))

/-- A deletion refutation of `Γ` under addition rule `rule` is a valid derivation ending in a
clause set containing `∅`. -/
def ValidDeletionProof (rule : ClauseSet V → Finset (Literal V) → Prop)
    (Γ : ClauseSet V) (steps : List (RedundancyStep V)) : Prop :=
  ValidDeletionDerivation rule Γ steps ∧
    (∅ : Finset (Literal V)) ∈ RedundancyStep.applyList Γ steps

lemma validDeletionProof_iff {rule : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {steps : List (RedundancyStep V)} :
    ValidDeletionProof rule Γ steps ↔
      ValidDeletionDerivation rule Γ steps ∧
        (∅ : Finset (Literal V)) ∈ RedundancyStep.applyList Γ steps := Iff.rfl

lemma ValidDeletionProof.mono_rule {r₁ r₂ : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (h : ValidDeletionProof r₁ Γ steps) (himp : ∀ Φ C, r₁ Φ C → r₂ Φ C) :
    ValidDeletionProof r₂ Γ steps :=
  let ⟨hd, hbot⟩ := validDeletionProof_iff.mp h
  validDeletionProof_iff.mpr ⟨hd.mono_rule himp, hbot⟩

/-- A sequence of addition/deletion steps introduces no new variables relative to `Γ`: every
added clause uses only variables in `varsFormula Γ`. -/
def StepsNoNewVars (Γ : ClauseSet V) (steps : List (RedundancyStep V)) : Prop :=
  ∀ C, RedundancyStep.add C ∈ steps → varsClause C ⊆ varsFormula Γ

lemma stepsNoNewVars_iff {Γ : ClauseSet V} {steps : List (RedundancyStep V)} :
    StepsNoNewVars Γ steps ↔
      ∀ C, RedundancyStep.add C ∈ steps → varsClause C ⊆ varsFormula Γ := Iff.rfl

lemma StepsNoNewVars.varsFormula_applyList_subset {Γ : ClauseSet V}
    {steps : List (RedundancyStep V)} (h : StepsNoNewVars Γ steps) :
    varsFormula (RedundancyStep.applyList Γ steps) ⊆ varsFormula Γ := by
  suffices ∀ Φ, varsFormula Φ ⊆ varsFormula Γ →
      varsFormula (RedundancyStep.applyList Φ steps) ⊆ varsFormula Γ from this Γ Subset.rfl
  induction steps with
  | nil =>
    intro Φ hΦ
    exact hΦ
  | cons s rest ih =>
    intro Φ hΦ
    have hrest : StepsNoNewVars Γ rest := fun C hC =>
      stepsNoNewVars_iff.mp h C (List.mem_cons_of_mem s hC)
    cases s with
    | add C =>
      refine ih hrest (insert C Φ) ?_
      rw [varsFormula_insert]
      exact union_subset (stepsNoNewVars_iff.mp h C List.mem_cons_self) hΦ
    | del C =>
      exact ih hrest (Φ.erase C) ((varsFormula_mono (erase_subset C Φ)).trans hΦ)

/-- A single `DRAT` addition step: asymmetric tautology (`Φ ⊢₁ C`) or `RAT`. -/
def IsDRATStep (Φ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  UnitPropDerives Φ C ∨ IsRATClause C Φ

/-- A single `PR` / `DPR` addition step: asymmetric tautology (`Φ ⊢₁ C`) or `PR`. -/
def IsPRStep (Φ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  UnitPropDerives Φ C ∨ IsPR Φ C

/-- A single `SR` / `DSR` addition step: asymmetric tautology (`Φ ⊢₁ C`) or `SR`. -/
def IsSRStep (Φ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  UnitPropDerives Φ C ∨ IsSR Φ C

lemma isDRATStep_iff {Φ : ClauseSet V} {C : Finset (Literal V)} :
    IsDRATStep Φ C ↔ UnitPropDerives Φ C ∨ IsRATClause C Φ := Iff.rfl

lemma isPRStep_iff {Φ : ClauseSet V} {C : Finset (Literal V)} :
    IsPRStep Φ C ↔ UnitPropDerives Φ C ∨ IsPR Φ C := Iff.rfl

lemma isSRStep_iff {Φ : ClauseSet V} {C : Finset (Literal V)} :
    IsSRStep Φ C ↔ UnitPropDerives Φ C ∨ IsSR Φ C := Iff.rfl

/-- Non-deletion propagation-redundancy (`PR`) proof. -/
def IsPRProof (Γ : ClauseSet V) (pf : List (ClauseSet V)) : Prop :=
  IsClauseProof IsPRStep Γ pf

/-- Non-deletion substitution-redundancy (`SR`) proof. -/
def IsSRProof (Γ : ClauseSet V) (pf : List (ClauseSet V)) : Prop :=
  IsClauseProof IsSRStep Γ pf

/-- Non-deletion `PR⁻` proof (without new variables). -/
def IsPRNoNewVarProof (Γ : ClauseSet V) (pf : List (ClauseSet V)) : Prop :=
  IsPRProof Γ pf ∧ ProofNoNewVars Γ pf

/-- Non-deletion `SR⁻` proof (without new variables). -/
def IsSRNoNewVarProof (Γ : ClauseSet V) (pf : List (ClauseSet V)) : Prop :=
  IsSRProof Γ pf ∧ ProofNoNewVars Γ pf

/-- `DRAT` refutation (AT/RAT additions with clause deletion). -/
def IsDRATProof (Γ : ClauseSet V) (steps : List (RedundancyStep V)) : Prop :=
  ValidDeletionProof IsDRATStep Γ steps

/-- `DPR` refutation (AT/PR additions with clause deletion). -/
def IsDPRProof (Γ : ClauseSet V) (steps : List (RedundancyStep V)) : Prop :=
  ValidDeletionProof IsPRStep Γ steps

/-- `DSR` refutation (AT/SR additions with clause deletion). -/
def IsDSRProof (Γ : ClauseSet V) (steps : List (RedundancyStep V)) : Prop :=
  ValidDeletionProof IsSRStep Γ steps

/-- `DRAT⁻` refutation (without new variables). -/
def IsDRATMinusProof (Γ : ClauseSet V) (steps : List (RedundancyStep V)) : Prop :=
  IsDRATProof Γ steps ∧ StepsNoNewVars Γ steps

/-- `DPR⁻` refutation (without new variables). -/
def IsDPRMinusProof (Γ : ClauseSet V) (steps : List (RedundancyStep V)) : Prop :=
  IsDPRProof Γ steps ∧ StepsNoNewVars Γ steps

/-- `DSR⁻` refutation (without new variables). -/
def IsDSRMinusProof (Γ : ClauseSet V) (steps : List (RedundancyStep V)) : Prop :=
  IsDSRProof Γ steps ∧ StepsNoNewVars Γ steps

lemma isPRProof_iff {Γ : ClauseSet V} {pf : List (ClauseSet V)} :
    IsPRProof Γ pf ↔ IsClauseProof IsPRStep Γ pf := Iff.rfl

lemma isSRProof_iff {Γ : ClauseSet V} {pf : List (ClauseSet V)} :
    IsSRProof Γ pf ↔ IsClauseProof IsSRStep Γ pf := Iff.rfl

lemma isPRNoNewVarProof_iff {Γ : ClauseSet V} {pf : List (ClauseSet V)} :
    IsPRNoNewVarProof Γ pf ↔ IsPRProof Γ pf ∧ ProofNoNewVars Γ pf := Iff.rfl

lemma isSRNoNewVarProof_iff {Γ : ClauseSet V} {pf : List (ClauseSet V)} :
    IsSRNoNewVarProof Γ pf ↔ IsSRProof Γ pf ∧ ProofNoNewVars Γ pf := Iff.rfl

lemma isDRATProof_iff {Γ : ClauseSet V} {steps : List (RedundancyStep V)} :
    IsDRATProof Γ steps ↔ ValidDeletionProof IsDRATStep Γ steps := Iff.rfl

lemma isDPRProof_iff {Γ : ClauseSet V} {steps : List (RedundancyStep V)} :
    IsDPRProof Γ steps ↔ ValidDeletionProof IsPRStep Γ steps := Iff.rfl

lemma isDSRProof_iff {Γ : ClauseSet V} {steps : List (RedundancyStep V)} :
    IsDSRProof Γ steps ↔ ValidDeletionProof IsSRStep Γ steps := Iff.rfl

lemma isDRATMinusProof_iff {Γ : ClauseSet V} {steps : List (RedundancyStep V)} :
    IsDRATMinusProof Γ steps ↔ IsDRATProof Γ steps ∧ StepsNoNewVars Γ steps := Iff.rfl

lemma isDPRMinusProof_iff {Γ : ClauseSet V} {steps : List (RedundancyStep V)} :
    IsDPRMinusProof Γ steps ↔ IsDPRProof Γ steps ∧ StepsNoNewVars Γ steps := Iff.rfl

lemma isDSRMinusProof_iff {Γ : ClauseSet V} {steps : List (RedundancyStep V)} :
    IsDSRMinusProof Γ steps ↔ IsDSRProof Γ steps ∧ StepsNoNewVars Γ steps := Iff.rfl

/-- Minimum `DRAT` proof length (number of add/delete steps), or `⊤` if none exists. -/
noncomputable def sizeDRAT (Γ : ClauseSet V) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ steps, IsDRATProof Γ steps ∧ (steps.length : ℕ∞) = n }

/-- Minimum `DRAT⁻` proof length, or `⊤` if none exists. -/
noncomputable def sizeDRATMinus (Γ : ClauseSet V) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ steps, IsDRATMinusProof Γ steps ∧ (steps.length : ℕ∞) = n }

/-- Minimum `DPR` proof length, or `⊤` if none exists. -/
noncomputable def sizeDPR (Γ : ClauseSet V) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ steps, IsDPRProof Γ steps ∧ (steps.length : ℕ∞) = n }

/-- Minimum `DPR⁻` proof length, or `⊤` if none exists. -/
noncomputable def sizeDPRMinus (Γ : ClauseSet V) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ steps, IsDPRMinusProof Γ steps ∧ (steps.length : ℕ∞) = n }

/-- Minimum `DSR` proof length, or `⊤` if none exists. -/
noncomputable def sizeDSR (Γ : ClauseSet V) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ steps, IsDSRProof Γ steps ∧ (steps.length : ℕ∞) = n }

/-- Minimum `DSR⁻` proof length, or `⊤` if none exists. -/
noncomputable def sizeDSRMinus (Γ : ClauseSet V) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ steps, IsDSRMinusProof Γ steps ∧ (steps.length : ℕ∞) = n }

lemma sizeDRAT_le_of_proof {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (h : IsDRATProof Γ steps) : sizeDRAT Γ ≤ (steps.length : ℕ∞) :=
  sInf_le ⟨steps, h, rfl⟩

lemma le_sizeDRAT_of_forall {Γ : ClauseSet V} {m : ℕ∞}
    (h : ∀ steps, IsDRATProof Γ steps → m ≤ (steps.length : ℕ∞)) : m ≤ sizeDRAT Γ :=
  le_sInf fun _ ⟨steps, hsteps, heq⟩ => heq ▸ h steps hsteps

lemma sizeDRATMinus_le_of_proof {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (h : IsDRATMinusProof Γ steps) : sizeDRATMinus Γ ≤ (steps.length : ℕ∞) :=
  sInf_le ⟨steps, h, rfl⟩

lemma le_sizeDRATMinus_of_forall {Γ : ClauseSet V} {m : ℕ∞}
    (h : ∀ steps, IsDRATMinusProof Γ steps → m ≤ (steps.length : ℕ∞)) : m ≤ sizeDRATMinus Γ :=
  le_sInf fun _ ⟨steps, hsteps, heq⟩ => heq ▸ h steps hsteps

lemma sizeDPR_le_of_proof {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (h : IsDPRProof Γ steps) : sizeDPR Γ ≤ (steps.length : ℕ∞) :=
  sInf_le ⟨steps, h, rfl⟩

lemma le_sizeDPR_of_forall {Γ : ClauseSet V} {m : ℕ∞}
    (h : ∀ steps, IsDPRProof Γ steps → m ≤ (steps.length : ℕ∞)) : m ≤ sizeDPR Γ :=
  le_sInf fun _ ⟨steps, hsteps, heq⟩ => heq ▸ h steps hsteps

lemma sizeDPRMinus_le_of_proof {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (h : IsDPRMinusProof Γ steps) : sizeDPRMinus Γ ≤ (steps.length : ℕ∞) :=
  sInf_le ⟨steps, h, rfl⟩

lemma le_sizeDPRMinus_of_forall {Γ : ClauseSet V} {m : ℕ∞}
    (h : ∀ steps, IsDPRMinusProof Γ steps → m ≤ (steps.length : ℕ∞)) : m ≤ sizeDPRMinus Γ :=
  le_sInf fun _ ⟨steps, hsteps, heq⟩ => heq ▸ h steps hsteps

lemma sizeDSR_le_of_proof {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (h : IsDSRProof Γ steps) : sizeDSR Γ ≤ (steps.length : ℕ∞) :=
  sInf_le ⟨steps, h, rfl⟩

lemma le_sizeDSR_of_forall {Γ : ClauseSet V} {m : ℕ∞}
    (h : ∀ steps, IsDSRProof Γ steps → m ≤ (steps.length : ℕ∞)) : m ≤ sizeDSR Γ :=
  le_sInf fun _ ⟨steps, hsteps, heq⟩ => heq ▸ h steps hsteps

lemma sizeDSRMinus_le_of_proof {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (h : IsDSRMinusProof Γ steps) : sizeDSRMinus Γ ≤ (steps.length : ℕ∞) :=
  sInf_le ⟨steps, h, rfl⟩

lemma le_sizeDSRMinus_of_forall {Γ : ClauseSet V} {m : ℕ∞}
    (h : ∀ steps, IsDSRMinusProof Γ steps → m ≤ (steps.length : ℕ∞)) : m ≤ sizeDSRMinus Γ :=
  le_sInf fun _ ⟨steps, hsteps, heq⟩ => heq ▸ h steps hsteps

end DeletionSystems

/-! ### Generic Soundness and Proof-System Simulation Hierarchy -/

section SoundnessAndHierarchy

variable {V : Type*} [DecidableEq V]

/-- Generic satisfiability preservation along a valid deletion derivation for any
satisfiability-preserving addition rule. -/
lemma ValidDeletionDerivation.satisfiable_applyList
    {rule : ClauseSet V → Finset (Literal V) → Prop}
    (hsound : ∀ Φ C, rule Φ C → ClauseSet.Satisfiable Φ → ClauseSet.Satisfiable (insert C Φ))
    {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (hderiv : ValidDeletionDerivation rule Γ steps) (hsat : ClauseSet.Satisfiable Γ) :
    ClauseSet.Satisfiable (RedundancyStep.applyList Γ steps) := by
  induction steps generalizing Γ with
  | nil => exact hsat
  | cons s rest ih =>
    cases s with
    | add C =>
      obtain ⟨hrule, hrest⟩ := validDeletionDerivation_cons_add.mp hderiv
      exact ih hrest (hsound Γ C hrule hsat)
    | del C =>
      obtain ⟨σ, hσ⟩ := hsat
      exact ih (validDeletionDerivation_cons_del.mp hderiv)
        ⟨σ, fun D hD => hσ D (mem_of_mem_erase hD)⟩

/-- Generic refutation soundness for deletion proofs over any satisfiability-preserving rule. -/
theorem ValidDeletionProof.not_formulaSat
    {rule : ClauseSet V → Finset (Literal V) → Prop}
    (hsound : ∀ Φ C, rule Φ C → ClauseSet.Satisfiable Φ → ClauseSet.Satisfiable (insert C Φ))
    {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (hpf : ValidDeletionProof rule Γ steps) : ¬ ClauseSet.Satisfiable Γ := by
  obtain ⟨hderiv, hbot⟩ := validDeletionProof_iff.mp hpf
  intro hsat
  obtain ⟨σ, hσ⟩ := hderiv.satisfiable_applyList hsound hsat
  obtain ⟨l, hl, -⟩ := hσ ∅ hbot
  exact absurd hl (notMem_empty l)

private lemma isSRStep_formulaSat_insert {Φ : ClauseSet V} {C : Finset (Literal V)}
    (h : IsSRStep Φ C) (hsat : ClauseSet.Satisfiable Φ) :
    ClauseSet.Satisfiable (insert C Φ) := by
  rcases isSRStep_iff.mp h with hup | hsr
  · obtain ⟨σ, hσ⟩ := hsat
    exact ⟨σ, ClauseSet.sat_insert_iff.mpr ⟨hup.sat_of_sat hσ, hσ⟩⟩
  · exact (equisatisfiable_iff.mp hsr.equisatisfiable).mp hsat

/-! #### Step and Proof-System Inclusions -/

lemma IsResStep.isDRATStep {Φ : ClauseSet V} {C : Finset (Literal V)} (h : IsResStep Φ C) :
    IsDRATStep Φ C :=
  isDRATStep_iff.mpr (Or.inl h.unitPropDerives)

lemma IsBCStep.isDRATStep {Φ : ClauseSet V} {C : Finset (Literal V)} (h : IsBCStep Φ C) :
    IsDRATStep Φ C :=
  (isBCStep_iff.mp h).elim IsResStep.isDRATStep fun hbc =>
    isDRATStep_iff.mpr (Or.inr hbc.isRATClause)

lemma IsRATStep.isDRATStep {Φ : ClauseSet V} {C : Finset (Literal V)} (h : IsRATStep Φ C) :
    IsDRATStep Φ C :=
  (isRATStep_iff.mp h).elim IsResStep.isDRATStep fun hrat => isDRATStep_iff.mpr (Or.inr hrat)

lemma IsSBCStep.isPRStep {Φ : ClauseSet V} {C : Finset (Literal V)} (h : IsSBCStep Φ C) :
    IsPRStep Φ C :=
  (isSBCStep_iff.mp h).elim (fun hr => isPRStep_iff.mpr (Or.inl hr.unitPropDerives))
    fun hsbc => isPRStep_iff.mpr (Or.inr hsbc.isPR)

lemma IsDRATStep.isPRStep {Φ : ClauseSet V} {C : Finset (Literal V)} (h : IsDRATStep Φ C) :
    IsPRStep Φ C :=
  (isDRATStep_iff.mp h).elim (fun hup => isPRStep_iff.mpr (Or.inl hup))
    fun hrat => isPRStep_iff.mpr (Or.inr hrat.isPR)

lemma IsPRStep.isSRStep {Φ : ClauseSet V} {C : Finset (Literal V)} (h : IsPRStep Φ C) :
    IsSRStep Φ C :=
  (isPRStep_iff.mp h).elim (fun hup => isSRStep_iff.mpr (Or.inl hup))
    fun hpr => isSRStep_iff.mpr (Or.inr hpr.isSR)

lemma IsDRATProof.isDPRProof {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (h : IsDRATProof Γ steps) : IsDPRProof Γ steps :=
  isDPRProof_iff.mpr ((isDRATProof_iff.mp h).mono_rule fun _ _ => IsDRATStep.isPRStep)

lemma IsDPRProof.isDSRProof {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (h : IsDPRProof Γ steps) : IsDSRProof Γ steps :=
  isDSRProof_iff.mpr ((isDPRProof_iff.mp h).mono_rule fun _ _ => IsPRStep.isSRStep)

lemma IsDRATMinusProof.isDRATProof {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (h : IsDRATMinusProof Γ steps) : IsDRATProof Γ steps :=
  (isDRATMinusProof_iff.mp h).1

lemma IsDPRMinusProof.isDPRProof {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (h : IsDPRMinusProof Γ steps) : IsDPRProof Γ steps :=
  (isDPRMinusProof_iff.mp h).1

lemma IsDSRMinusProof.isDSRProof {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (h : IsDSRMinusProof Γ steps) : IsDSRProof Γ steps :=
  (isDSRMinusProof_iff.mp h).1

lemma IsDRATMinusProof.isDPRMinusProof {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (h : IsDRATMinusProof Γ steps) : IsDPRMinusProof Γ steps :=
  let ⟨hpf, hnv⟩ := isDRATMinusProof_iff.mp h
  isDPRMinusProof_iff.mpr ⟨hpf.isDPRProof, hnv⟩

lemma IsDPRMinusProof.isDSRMinusProof {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (h : IsDPRMinusProof Γ steps) : IsDSRMinusProof Γ steps :=
  let ⟨hpf, hnv⟩ := isDPRMinusProof_iff.mp h
  isDSRMinusProof_iff.mpr ⟨hpf.isDSRProof, hnv⟩

/-! #### Refutation Soundness for All Systems -/

/-- Soundness of `DSR` refutations. -/
theorem IsDSRProof.not_formulaSat {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (hpf : IsDSRProof Γ steps) : ¬ ClauseSet.Satisfiable Γ :=
  (isDSRProof_iff.mp hpf).not_formulaSat fun _ _ => isSRStep_formulaSat_insert

/-- Soundness of `DSR⁻` refutations. -/
theorem IsDSRMinusProof.not_formulaSat {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (hpf : IsDSRMinusProof Γ steps) : ¬ ClauseSet.Satisfiable Γ :=
  hpf.isDSRProof.not_formulaSat

/-- Soundness of `DPR` refutations. -/
theorem IsDPRProof.not_formulaSat {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (hpf : IsDPRProof Γ steps) : ¬ ClauseSet.Satisfiable Γ :=
  hpf.isDSRProof.not_formulaSat

/-- Soundness of `DPR⁻` refutations. -/
theorem IsDPRMinusProof.not_formulaSat {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (hpf : IsDPRMinusProof Γ steps) : ¬ ClauseSet.Satisfiable Γ :=
  hpf.isDPRProof.not_formulaSat

/-- Soundness of `DRAT` refutations. -/
theorem IsDRATProof.not_formulaSat {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (hpf : IsDRATProof Γ steps) : ¬ ClauseSet.Satisfiable Γ :=
  hpf.isDPRProof.not_formulaSat

/-- Soundness of `DRAT⁻` refutations. -/
theorem IsDRATMinusProof.not_formulaSat {Γ : ClauseSet V} {steps : List (RedundancyStep V)}
    (hpf : IsDRATMinusProof Γ steps) : ¬ ClauseSet.Satisfiable Γ :=
  hpf.isDRATProof.not_formulaSat

/-! #### Embedding Clause Proofs and Extended Resolution into Deletion Systems -/

private lemma isClauseDerivation_to_validDeletionDerivation
    {rule : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {cs : List (Finset (Literal V))}
    (hderiv : IsClauseDerivation rule Γ cs) :
    ValidDeletionDerivation rule Γ (cs.map RedundancyStep.add) := by
  induction cs generalizing Γ with
  | nil => simp
  | cons c cs ih =>
    refine validDeletionDerivation_cons_add.mpr ⟨?_, ih (isClauseDerivation_iff.mpr fun i hi => ?_)⟩
    · have h0 := isClauseDerivation_iff.mp hderiv 0 (by simp)
      simpa using h0
    · have hstep := isClauseDerivation_iff.mp hderiv (i + 1) (by simpa using hi)
      simpa [List.take_succ_cons, List.toFinset_cons, union_insert, insert_union] using hstep

/-- Every add-only `IsClauseProof` converts directly into a `ValidDeletionProof` of length
`pf.length - 1` (with `steps.length + 1 = pf.length`), preserving the no-new-variable condition. -/
lemma IsClauseProof.exists_validDeletionProof
    {rule : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {pf : List (ClauseSet V)} (hpf : IsClauseProof rule Γ pf) :
    ∃ steps : List (RedundancyStep V),
      ValidDeletionProof rule Γ steps ∧
      steps.length + 1 = pf.length ∧
      (ProofNoNewVars Γ pf → StepsNoNewVars Γ steps) := by
  obtain ⟨cs, rfl, -, hderiv, hbot⟩ := hpf.exists_trace
  refine ⟨cs.map RedundancyStep.add,
    validDeletionProof_iff.mpr ⟨isClauseDerivation_to_validDeletionDerivation hderiv, ?_⟩,
    by simp, fun hnv C hC => ?_⟩
  · rw [RedundancyStep.applyList_map_add]
    exact hbot
  obtain ⟨C', hC'cs, hEq⟩ := List.mem_map.mp hC
  cases hEq
  have hΦ : Γ ∪ cs.toFinset ∈ traceOfClauses Γ cs :=
    mem_traceOfClauses_iff.mpr ⟨cs.length, le_rfl, by simp⟩
  intro v hv
  exact proofNoNewVars_iff.mp hnv _ hΦ
    (mem_varsFormula.mpr ⟨C, mem_union_right _ (List.mem_toFinset.mpr hC'cs), hv⟩)

/-- Every non-deletion `PR` proof embeds into `DPR`. -/
lemma IsPRProof.exists_isDPRProof {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (h : IsPRProof Γ pf) :
    ∃ steps, IsDPRProof Γ steps ∧ steps.length + 1 = pf.length := by
  obtain ⟨steps, hpf, hlen, -⟩ := (isPRProof_iff.mp h).exists_validDeletionProof
  exact ⟨steps, isDPRProof_iff.mpr hpf, hlen⟩

/-- Every non-deletion `SR` proof embeds into `DSR`. -/
lemma IsSRProof.exists_isDSRProof {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (h : IsSRProof Γ pf) :
    ∃ steps, IsDSRProof Γ steps ∧ steps.length + 1 = pf.length := by
  obtain ⟨steps, hpf, hlen, -⟩ := (isSRProof_iff.mp h).exists_validDeletionProof
  exact ⟨steps, isDSRProof_iff.mpr hpf, hlen⟩

/-- Every non-deletion `PR⁻` proof embeds into `DPR⁻`. -/
lemma IsPRNoNewVarProof.exists_isDPRMinusProof {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (h : IsPRNoNewVarProof Γ pf) :
    ∃ steps, IsDPRMinusProof Γ steps ∧ steps.length + 1 = pf.length := by
  obtain ⟨hpr, hnv⟩ := isPRNoNewVarProof_iff.mp h
  obtain ⟨steps, hpf, hlen, hsnv⟩ := (isPRProof_iff.mp hpr).exists_validDeletionProof
  exact ⟨steps, isDPRMinusProof_iff.mpr ⟨isDPRProof_iff.mpr hpf, hsnv hnv⟩, hlen⟩

/-- Every non-deletion `SR⁻` proof embeds into `DSR⁻`. -/
lemma IsSRNoNewVarProof.exists_isDSRMinusProof {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (h : IsSRNoNewVarProof Γ pf) :
    ∃ steps, IsDSRMinusProof Γ steps ∧ steps.length + 1 = pf.length := by
  obtain ⟨hsr, hnv⟩ := isSRNoNewVarProof_iff.mp h
  obtain ⟨steps, hpf, hlen, hsnv⟩ := (isSRProof_iff.mp hsr).exists_validDeletionProof
  exact ⟨steps, isDSRMinusProof_iff.mpr ⟨isDSRProof_iff.mpr hpf, hsnv hnv⟩, hlen⟩

/-- Soundness of non-deletion `PR` proofs. -/
theorem IsPRProof.not_formulaSat {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsPRProof Γ pf) : ¬ ClauseSet.Satisfiable Γ :=
  let ⟨_, h, _⟩ := hpf.exists_isDPRProof
  h.not_formulaSat

/-- Soundness of non-deletion `SR` proofs. -/
theorem IsSRProof.not_formulaSat {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsSRProof Γ pf) : ¬ ClauseSet.Satisfiable Γ :=
  let ⟨_, h, _⟩ := hpf.exists_isDSRProof
  h.not_formulaSat

/-- Every `RAT` proof embeds into `DRAT`. -/
lemma IsRATProof.exists_isDRATProof {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (h : IsRATProof Γ pf) :
    ∃ steps, IsDRATProof Γ steps ∧ steps.length + 1 = pf.length := by
  obtain ⟨steps, hpf, hlen, -⟩ :=
    ((isRATProof_iff.mp h).mono_step fun _ _ => IsRATStep.isDRATStep).exists_validDeletionProof
  exact ⟨steps, isDRATProof_iff.mpr hpf, hlen⟩

/-- Every resolution proof embeds into `DRAT⁻` without increasing size (after normalizing out
new variables via `IsResProof.restrict_to_vars`). -/
theorem IsResProof.exists_isDRATMinusProof {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (h : IsResProof Γ pf) :
    ∃ steps, IsDRATMinusProof Γ steps ∧ steps.length ≤ pf.length := by
  obtain ⟨pf', hpf', hlen', hnv⟩ := h.restrict_to_vars
  obtain ⟨steps, hsteps, hslen, hsnv⟩ :=
    ((isResProof_iff.mp hpf').mono_step fun _ _ => IsResStep.isDRATStep).exists_validDeletionProof
  exact ⟨steps, isDRATMinusProof_iff.mpr ⟨isDRATProof_iff.mpr hsteps, hsnv hnv⟩, by omega⟩

/-- Every `SBC⁻` proof embeds into `DPR⁻` without increasing size. -/
theorem IsSBCNoNewVarProof.exists_isDPRMinusProof {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (h : IsSBCNoNewVarProof Γ pf) :
    ∃ steps, IsDPRMinusProof Γ steps ∧ steps.length ≤ pf.length := by
  obtain ⟨hsbc, hnv⟩ := isSBCNoNewVarProof_iff.mp h
  obtain ⟨steps, hsteps, hslen, hsnv⟩ :=
    ((isSBCProof_iff.mp hsbc).mono_step fun _ _ => IsSBCStep.isPRStep).exists_validDeletionProof
  exact ⟨steps, isDPRMinusProof_iff.mpr ⟨isDPRProof_iff.mpr hsteps, hsnv hnv⟩, by omega⟩

private lemma isNontaut_pair_of_ne_var {x : V} {b : Bool} {l : Literal V} (hne : x ≠ l.1) :
    IsNontaut ({(x, b), l} : Finset (Literal V)) := by
  rw [isNontaut_iff]
  intro m hm hmn
  rcases mem_insert.mp hm with rfl | hm' <;> rcases mem_insert.mp hmn with hmn1 | hmn2
  · cases b <;> simp [Std.Sat.Literal.negate] at hmn1
  · exact hne (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst (mem_singleton.mp hmn2))
  · rw [mem_singleton] at hm'
    subst hm'
    exact hne (by simpa [Std.Sat.Literal.negate] using (congrArg Prod.fst hmn1).symm)
  · rw [mem_singleton] at hm' hmn2
    subst hm'
    rcases m with ⟨v, bl⟩
    cases bl <;> simp [Std.Sat.Literal.negate] at hmn2

private lemma isNontaut_ext_triple {x : V} {p q : Literal V}
    (hxp : x ≠ p.1) (hxq : x ≠ q.1) (hpq : p ≠ q.negate) :
    IsNontaut ({(x, true), p.negate, q.negate} : Finset (Literal V)) := by
  rw [isNontaut_iff]
  intro m hm hmn
  simp only [mem_insert, mem_singleton] at hm hmn
  rcases hm with rfl | rfl | rfl <;> rcases hmn with h1 | h2 | h3
  · simp [Std.Sat.Literal.negate] at h1
  · exact hxp (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h2)
  · exact hxq (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h3)
  · exact hxp (by simpa [Std.Sat.Literal.negate] using (congrArg Prod.fst h1).symm)
  · rcases p with ⟨v, b⟩
    cases b <;> simp [Std.Sat.Literal.negate] at h2
  · exact hpq (by simpa [negate_negate] using h3)
  · exact hxq (by simpa [Std.Sat.Literal.negate] using (congrArg Prod.fst h1).symm)
  · have h2' := congrArg Std.Sat.Literal.negate h2
    exact hpq (by simpa [negate_negate] using h2'.symm)
  · rcases q with ⟨v, b⟩
    cases b <;> simp [Std.Sat.Literal.negate] at h3

private lemma extensionStep_drat_derivation {Φ : ClauseSet V} {x : V} {p q : Literal V}
    (hfresh : x ∉ varsFormula Φ) (hxp : x ≠ p.1) (hxq : x ≠ q.1) (hpq : p ≠ q.negate) :
    let c₁ : Finset (Literal V) := {(x, false), p}
    let c₂ : Finset (Literal V) := {(x, false), q}
    let c₃ : Finset (Literal V) := {(x, true), p.negate, q.negate}
    ValidDeletionDerivation IsDRATStep Φ [.add c₁, .add c₂, .add c₃] ∧
      RedundancyStep.applyList Φ [.add c₁, .add c₂, .add c₃] = Φ ∪ extensionClauses x p q := by
  intro c₁ c₂ c₃
  have hno_x : ∀ D ∈ Φ, ∀ b : Bool, (x, b) ∉ D := fun D hD b hmem =>
    hfresh (mem_varsFormula.mpr ⟨D, hD, mem_varsClause.mpr ⟨b, hmem⟩⟩)
  have hbc₁ : IsBC c₁ (x, false) Φ := isBC_iff.mpr ⟨isNontaut_pair_of_ne_var hxp,
    by simp [c₁], fun D hD hxt => absurd hxt (hno_x D hD true)⟩
  have hbc₂ : IsBC c₂ (x, false) (insert c₁ Φ) := isBC_iff.mpr ⟨isNontaut_pair_of_ne_var hxq,
    by simp [c₂], fun D hD hxt => by
      rcases mem_insert.mp hD with rfl | hDΦ
      · simp only [c₁, mem_insert, mem_singleton] at hxt
        rcases hxt with h | h
        · cases h
        · exact absurd (congrArg Prod.fst h) hxp
      · exact absurd hxt (hno_x D hDΦ true)⟩
  have hbc₃ : IsBC c₃ (x, true) (insert c₂ (insert c₁ Φ)) := isBC_iff.mpr
    ⟨isNontaut_ext_triple hxp hxq hpq, by simp [c₃], fun D hD hxf => by
      rcases mem_insert.mp hD with rfl | hD'
      · refine isTautology_iff.mpr ⟨q, mem_union_right _ (mem_erase.mpr ⟨?_, by simp [c₂]⟩),
          mem_union_left _ (mem_erase.mpr ⟨?_, by simp [c₃]⟩)⟩
        · exact fun h => hxq (congrArg Prod.fst h).symm
        · exact fun h => hxq (by simpa [Std.Sat.Literal.negate] using (congrArg Prod.fst h).symm)
      · rcases mem_insert.mp hD' with rfl | hDΦ
        · refine isTautology_iff.mpr ⟨p, mem_union_right _ (mem_erase.mpr ⟨?_, by simp [c₁]⟩),
            mem_union_left _ (mem_erase.mpr ⟨?_, by simp [c₃]⟩)⟩
          · exact fun h => hxp (congrArg Prod.fst h).symm
          · exact fun h => hxp (by simpa [Std.Sat.Literal.negate] using (congrArg Prod.fst h).symm)
        · exact absurd hxf (hno_x D hDΦ false)⟩
  refine ⟨?_, ?_⟩
  · refine validDeletionDerivation_cons_add.mpr
      ⟨isDRATStep_iff.mpr (Or.inr (isRATClause_iff.mpr ⟨_, hbc₁.isRAT⟩)),
      validDeletionDerivation_cons_add.mpr
        ⟨isDRATStep_iff.mpr (Or.inr (isRATClause_iff.mpr ⟨_, hbc₂.isRAT⟩)),
        validDeletionDerivation_cons_add.mpr
          ⟨isDRATStep_iff.mpr (Or.inr (isRATClause_iff.mpr ⟨_, hbc₃.isRAT⟩)), trivial⟩⟩⟩
  · ext D
    simp only [RedundancyStep.applyList_cons, RedundancyStep.apply_add,
      RedundancyStep.applyList_nil, mem_insert, mem_union, mem_extensionClauses, c₁, c₂, c₃]
    tauto

/-- Every Tseitin extension sequence is simulated by a `DRAT` derivation of length
`3 * extSteps.length` using only blocked-clause additions. -/
theorem IsExtensionSeq.exists_dratDerivation {Γ Λ : ClauseSet V}
    {extSteps : List (ExtensionStep V)} (hext : IsExtensionSeq Γ extSteps Λ) :
    ∃ steps : List (RedundancyStep V),
      ValidDeletionDerivation IsDRATStep Γ steps ∧
      RedundancyStep.applyList Γ steps = Γ ∪ Λ ∧
      steps.length = 3 * extSteps.length := by
  induction hext with
  | nil =>
    exact ⟨[], validDeletionDerivation_nil _ _, by simp, rfl⟩
  | @cons Λ extSteps step _ hfresh hxp hxq hpq ih =>
    obtain ⟨steps₁, hd₁, happ₁, hlen₁⟩ := ih
    obtain ⟨hd₂, happ₂⟩ := extensionStep_drat_derivation hfresh hxp hxq hpq
    refine ⟨steps₁ ++ [.add {(step.var, false), step.lit₁}, .add {(step.var, false), step.lit₂},
        .add {(step.var, true), step.lit₁.negate, step.lit₂.negate}],
      ValidDeletionDerivation.append.mpr ⟨hd₁, happ₁ ▸ hd₂⟩, ?_, ?_⟩
    · rw [RedundancyStep.applyList_append, happ₁, happ₂, union_assoc]
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- Every extended-resolution (`ER`) proof is simulated by a `DRAT` proof. -/
theorem IsERProof.exists_isDRATProof {Γ Λ : ClauseSet V} {pf : List (ClauseSet V)}
    (h : IsERProof Γ Λ pf) :
    ∃ steps : List (RedundancyStep V), IsDRATProof Γ steps := by
  obtain ⟨hext, hres⟩ := isERProof_iff.mp h
  obtain ⟨extSteps, hseq⟩ := isExtension_iff.mp hext
  obtain ⟨steps₁, hd₁, happ₁, -⟩ := hseq.exists_dratDerivation
  obtain ⟨steps₂, hpf₂, -, -⟩ :=
    ((isResProof_iff.mp hres).mono_step fun _ _ => IsResStep.isDRATStep).exists_validDeletionProof
  obtain ⟨hd₂, hbot₂⟩ := validDeletionProof_iff.mp hpf₂
  refine ⟨steps₁ ++ steps₂, isDRATProof_iff.mpr (validDeletionProof_iff.mpr
    ⟨ValidDeletionDerivation.append.mpr ⟨hd₁, happ₁ ▸ hd₂⟩, ?_⟩)⟩
  rw [RedundancyStep.applyList_append, happ₁]
  exact hbot₂

/-- Every extended-resolution (`ER`) proof is simulated by a `DPR` proof. -/
theorem IsERProof.exists_isDPRProof {Γ Λ : ClauseSet V} {pf : List (ClauseSet V)}
    (h : IsERProof Γ Λ pf) :
    ∃ steps : List (RedundancyStep V), IsDPRProof Γ steps :=
  let ⟨steps, hsteps⟩ := h.exists_isDRATProof
  ⟨steps, hsteps.isDPRProof⟩

/-- Every extended-resolution (`ER`) proof is simulated by a `DSR` proof. -/
theorem IsERProof.exists_isDSRProof {Γ Λ : ClauseSet V} {pf : List (ClauseSet V)}
    (h : IsERProof Γ Λ pf) :
    ∃ steps : List (RedundancyStep V), IsDSRProof Γ steps :=
  let ⟨steps, hsteps⟩ := h.exists_isDPRProof
  ⟨steps, hsteps.isDSRProof⟩

/-! #### Proof-Size Hierarchy (`ℕ∞`) -/

theorem sizeDSR_le_sizeDPR (Γ : ClauseSet V) : sizeDSR Γ ≤ sizeDPR Γ :=
  le_sizeDPR_of_forall fun _ h => sizeDSR_le_of_proof h.isDSRProof

theorem sizeDPR_le_sizeDRAT (Γ : ClauseSet V) : sizeDPR Γ ≤ sizeDRAT Γ :=
  le_sizeDRAT_of_forall fun _ h => sizeDPR_le_of_proof h.isDPRProof

theorem sizeDSRMinus_le_sizeDPRMinus (Γ : ClauseSet V) : sizeDSRMinus Γ ≤ sizeDPRMinus Γ :=
  le_sizeDPRMinus_of_forall fun _ h => sizeDSRMinus_le_of_proof h.isDSRMinusProof

theorem sizeDPRMinus_le_sizeDRATMinus (Γ : ClauseSet V) : sizeDPRMinus Γ ≤ sizeDRATMinus Γ :=
  le_sizeDRATMinus_of_forall fun _ h => sizeDPRMinus_le_of_proof h.isDPRMinusProof

theorem sizeDRAT_le_sizeDRATMinus (Γ : ClauseSet V) : sizeDRAT Γ ≤ sizeDRATMinus Γ :=
  le_sizeDRATMinus_of_forall fun _ h => sizeDRAT_le_of_proof h.isDRATProof

theorem sizeDPR_le_sizeDPRMinus (Γ : ClauseSet V) : sizeDPR Γ ≤ sizeDPRMinus Γ :=
  le_sizeDPRMinus_of_forall fun _ h => sizeDPR_le_of_proof h.isDPRProof

theorem sizeDSR_le_sizeDSRMinus (Γ : ClauseSet V) : sizeDSR Γ ≤ sizeDSRMinus Γ :=
  le_sizeDSRMinus_of_forall fun _ h => sizeDSR_le_of_proof h.isDSRProof

theorem sizeDRATMinus_le_sizeRes (Γ : ClauseSet V) : sizeDRATMinus Γ ≤ sizeRes Γ :=
  le_sizeRes_of_forall fun _ hpf =>
    let ⟨_, hsteps, hlen⟩ := hpf.exists_isDRATMinusProof
    (sizeDRATMinus_le_of_proof hsteps).trans (ENat.natCast_le_natCast.mpr hlen)

theorem sizeDRAT_le_sizeRes (Γ : ClauseSet V) : sizeDRAT Γ ≤ sizeRes Γ :=
  (sizeDRAT_le_sizeDRATMinus Γ).trans (sizeDRATMinus_le_sizeRes Γ)

theorem sizeDPRMinus_le_sizeSBCNoNew (Γ : ClauseSet V) : sizeDPRMinus Γ ≤ sizeSBCNoNew Γ :=
  le_sizeSBCNoNew_of_forall fun _ hpf =>
    let ⟨_, hsteps, hlen⟩ := hpf.exists_isDPRMinusProof
    (sizeDPRMinus_le_of_proof hsteps).trans (ENat.natCast_le_natCast.mpr hlen)

end SoundnessAndHierarchy

end Cslib.Logic.PL.Redundancy
