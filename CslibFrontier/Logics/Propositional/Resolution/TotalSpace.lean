/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.Space
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.Resolution.PigeonholeSpace
public import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total space and variable space in resolution

This file formalizes **variable space**, **total space**, and **bounded wide-clause configuration
space** for configuration-style resolution (`Cslib.Logic.PL.CNF.ConfigStep`), together with their
width-based lower bounds:

* **Variable space** (`Cslib.Logic.PL.CNF.varSpace`, `Cslib.Logic.PL.CNF.RefutableInVarSpace`)
  counts the number of distinct propositional variables occurring across all clauses simultaneously
  held in memory [Buss and Nordström][BussNordstrom2021].
* **Total space** (`Cslib.Logic.PL.CNF.totalSpace`, `Cslib.Logic.PL.CNF.RefutableInTotalSpace`)
  sums the widths `c.width` of the distinct clauses held in memory — the literal-occurrence
  measure originally called variable space in [Alekhnovich, Ben-Sasson, Razborov and
  Wigderson][AlekhnovichBenSassonRazborovWigderson2002] and standardized as total space in
  [Bonacina][Bonacina2016], [Buss and Nordström][BussNordstrom2021], and [Galesi, Kołodziejczyk
  and Thapen, Section 2][GalesiKolodziejczykThapen2025].
* **Wide-clause space** (`Cslib.Logic.PL.CNF.RefutableInWideSpace`) bounds the number of clauses of
  width strictly greater than `m` held simultaneously in memory [Galesi, Kołodziejczyk and Thapen,
  Theorem 3.4][GalesiKolodziejczykThapen2025].

Variable space is always bounded above by total space (`CNF.varSpace_le_totalSpace`,
`CNF.RefutableInTotalSpace.refutableInVarSpace`), and clause space is at most `totalSpace + 1`
(`CNF.card_le_totalSpace_add_one`, `CNF.RefutableInTotalSpace.refutableInSpace`). All bounded-space
variants are sound (`CNF.RefutableInVarSpace.not_satisfiable`,
`CNF.RefutableInTotalSpace.not_satisfiable`).

## Variable space vs. width

Every `p`-pebble Duplicator strategy `S : CNF.DuplicatorStrategy φ p` yields `p + 1 ≤ s` for any
variable-space-`s` refutation (`CNF.DuplicatorStrategy.add_one_le_of_refutableInVarSpace`), without
any clause-width bound on `φ`: along the refutation, `S` maintains a partial assignment on exactly
the variables currently in memory satisfying every clause in memory. For `k`-CNFs this gives
`φ.RefutableInWidth (max (s - 1) k)` (`CNF.RefutableInVarSpace.refutableInWidth`), yielding
linear `Ω(n)` variable-space lower bounds for extended pigeonhole `EPHP^m_n` (`n ≤ s`, and
`n + 1 ≤ s` for `n ≥ 1`) and `120`-regular expander Tseitin formulas (`n ≤ 18000 * s`).

## Total space vs. width squared

Following [Galesi, Kołodziejczyk and Thapen, Section 3][GalesiKolodziejczykThapen2025], Theorem 3.4
shows that if `φ` is a `k`-CNF (`k ≤ m`) refutable while keeping at most `s` clauses of width
greater than `m` in memory, then `φ.RefutableInWidth (2 * m + s)`
(`CNF.RefutableInWideSpace.refutableInWidth`, proved via
`CNF.DuplicatorStrategy.le_two_mul_add_of_refutableInWideSpace`). Applying this with total-space
Markov counting (`#(Big M) ≤ t / (m + 1)`) establishes Bonacina's quadratic lower bound
[Bonacina][Bonacina2016] [Galesi, Kołodziejczyk and Thapen,
Corollary 3.5][GalesiKolodziejczykThapen2025]:

* `CNF.DuplicatorStrategy.sub_two_mul_sq_le_eight_mul_totalSpace`: `(p - 2 * k) ^ 2 ≤ 8 * t` for
  every `k`-CNF `φ` with a `p`-pebble Duplicator strategy and total-space-`t` refutation.
* `CNF.DuplicatorStrategy.sq_le_eight_mul_totalSpace`: `p ^ 2 ≤ 8 * t` when `4 * k ≤ p`.
* `CNF.RefutableInTotalSpace.refutableInWidth`: unconditional width bound `2 * k + Nat.sqrt (8 * t)`
  (and `4 * k ≤ w + 1 → ¬ φ.RefutableInWidth w → (w + 1) ^ 2 ≤ 8 * t`).
* `CNF.sq_le_eight_mul_refutableInTotalSpace_pigeonholeExt`,
  `CNF.exists_forall_refutableInTotalSpace_le`: `Ω(n²)` total-space lower bounds for `EPHP^m_n`
  (`n ^ 2 ≤ 8 * t` for `n ≥ 12`, and `(n - 6) ^ 2 ≤ 8 * t` unconditionally) and `120`-regular
  expander Tseitin formulas (`n ^ 2 ≤ 2592000000 * t` for `n ≥ 8640000`).

## Main definitions

* `Cslib.Logic.PL.CNF.clauseVars`, `Cslib.Logic.PL.CNF.varSpace`,
  `Cslib.Logic.PL.CNF.totalSpace`: distinct variables of a clause, variable space, and total
  space of a configuration.
* `Cslib.Logic.PL.CNF.varConfigLTS`, `Cslib.Logic.PL.CNF.totalConfigLTS`,
  `Cslib.Logic.PL.CNF.wideClauseConfigLTS`: bounded-space resolution LTSs.
* `Cslib.Logic.PL.CNF.RefutableInVarSpace`, `Cslib.Logic.PL.CNF.RefutableInTotalSpace`,
  `Cslib.Logic.PL.CNF.RefutableInWideSpace`: configurational refutability measures.

## Main results

* `Cslib.Logic.PL.CNF.varSpace_le_totalSpace`,
  `Cslib.Logic.PL.CNF.RefutableInTotalSpace.refutableInVarSpace`: variable space is at most total
  space.
* `Cslib.Logic.PL.CNF.DuplicatorStrategy.add_one_le_of_refutableInVarSpace`,
  `Cslib.Logic.PL.CNF.RefutableInVarSpace.refutableInWidth`: variable-space lower bounds from
  Duplicator strategies and resolution width.
* `Cslib.Logic.PL.CNF.RefutableInWideSpace.refutableInWidth`: GKT Theorem 3.4 (`2 * m + s`).
* `Cslib.Logic.PL.CNF.DuplicatorStrategy.sq_le_eight_mul_totalSpace`,
  `Cslib.Logic.PL.CNF.RefutableInTotalSpace.refutableInWidth`: Bonacina's `Ω(w²)` total-space
  lower bound.
* `Cslib.Logic.PL.CNF.le_refutableInVarSpace_pigeonholeExt`,
  `Cslib.Logic.PL.CNF.sq_le_eight_mul_refutableInTotalSpace_pigeonholeExt`,
  `Cslib.Logic.PL.CNF.exists_forall_refutableInVarSpace_le`,
  `Cslib.Logic.PL.CNF.exists_forall_refutableInTotalSpace_le`: `Ω(n)` variable-space and
  `Ω(n²)` total-space lower bounds for `EPHP^m_n` and Tseitin expanders.

## References

* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space Complexity in Propositional
  Calculus*][AlekhnovichBenSassonRazborovWigderson2002]
* [A. Atserias, V. Dalmau, *A Combinatorial Characterization of Resolution
  Width*][AtseriasDalmau2008]
* [I. Bonacina, *Total Space in Resolution Is at Least Width Squared*][Bonacina2016]
* [S. Buss, J. Nordström, *Proof Complexity and SAT Solving*][BussNordstrom2021]
* [N. Galesi, L. A. Kołodziejczyk, N. Thapen, *Polynomial Calculus Space and Resolution
  Width*][GalesiKolodziejczykThapen2025]
-/

@[expose] public section

namespace Cslib.Logic.PL

open Finset

namespace CNF

section SpaceMeasures

variable {V : Type*} [DecidableEq V]

/-- The finite set of propositional variables occurring in a clause `c`. -/
def clauseVars (c : Clause V) : Finset V :=
  c.toFinset.image Prod.fst

/-- The variables occurring in a clause are bounded in number by the clause's width. -/
theorem card_clauseVars_le_width (c : Clause V) : (clauseVars c).card ≤ c.width :=
  Finset.card_image_le

/-- Every literal of a clause has its variable in `clauseVars c`. -/
theorem fst_mem_clauseVars {c : Clause V} {l : Literal V} (hl : l ∈ c) : l.1 ∈ clauseVars c :=
  Finset.mem_image_of_mem Prod.fst (List.mem_toFinset.2 hl)

/-- The variables of a resolvent occur in one of the two premises. -/
theorem clauseVars_resolvent_subset (c₁ c₂ : Clause V) (v : V) :
    clauseVars (c₁.resolvent c₂ v) ⊆ clauseVars c₁ ∪ clauseVars c₂ := by
  intro x hx
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
  rcases Clause.mem_resolvent.1 (List.mem_toFinset.1 hl) with ⟨hl₁, -⟩ | ⟨hl₂, -⟩
  · exact Finset.mem_union_left _ (fst_mem_clauseVars hl₁)
  · exact Finset.mem_union_right _ (fst_mem_clauseVars hl₂)

/-- The finite set of distinct propositional variables occurring across a configuration `M`. -/
def configVars (M : Finset (Clause V)) : Finset V :=
  M.biUnion clauseVars

/-- The **variable space** of a configuration `M`: the number of distinct propositional variables
occurring across all clauses in `M`. -/
def varSpace (M : Finset (Clause V)) : ℕ :=
  (configVars M).card

/-- The **total space** of a configuration `M`: the sum of distinct-literal widths of all
distinct clauses held simultaneously in `M`. -/
def totalSpace (M : Finset (Clause V)) : ℕ :=
  ∑ c ∈ M, c.width

/-- Every clause in `M` has its variables inside `configVars M`. -/
theorem clauseVars_subset_configVars {M : Finset (Clause V)} {c : Clause V} (hc : c ∈ M) :
    clauseVars c ⊆ configVars M :=
  Finset.subset_biUnion_of_mem clauseVars hc

/-- The empty configuration has variable space `0`. -/
@[simp] theorem varSpace_empty : varSpace (∅ : Finset (Clause V)) = 0 := by
  simp [varSpace, configVars]

/-- The empty configuration has total space `0`. -/
@[simp] theorem totalSpace_empty : totalSpace (∅ : Finset (Clause V)) = 0 := by
  simp [totalSpace]

/-- Variable space is monotone under configuration inclusion. -/
theorem varSpace_mono {M N : Finset (Clause V)} (h : M ⊆ N) : varSpace M ≤ varSpace N :=
  Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ h)

/-- Total space is monotone under configuration inclusion. -/
theorem totalSpace_mono {M N : Finset (Clause V)} (h : M ⊆ N) : totalSpace M ≤ totalSpace N :=
  Finset.sum_le_sum_of_subset h

/-- Variable space is bounded above by total space. -/
theorem varSpace_le_totalSpace (M : Finset (Clause V)) : varSpace M ≤ totalSpace M :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => card_clauseVars_le_width c)

/-- Clause count is at most `totalSpace M + 1` (since only the empty clause has width `0`). -/
theorem card_le_totalSpace_add_one (M : Finset (Clause V)) : M.card ≤ totalSpace M + 1 := by
  let nz : Finset (Clause V) := M.filter fun c : Clause V => c ≠ []
  have hle : M.card ≤ nz.card + 1 := by
    by_cases hnil : [] ∈ M
    · have hun : M = insert [] nz := by
        ext c
        simp only [nz, Finset.mem_insert, Finset.mem_filter]
        constructor
        · intro hc
          by_cases h : c = []
          · exact Or.inl h
          · exact Or.inr ⟨hc, h⟩
        · rintro (rfl | ⟨hc, -⟩) <;> assumption
      rw [hun]
      exact Finset.card_insert_le _ _
    · have heq : M = nz := by
        ext c
        simp only [nz, Finset.mem_filter]
        exact ⟨fun hc => ⟨hc, fun h => hnil (h ▸ hc)⟩, And.left⟩
      rw [heq]
      exact Nat.le_succ _
  have hnz : nz.card ≤ totalSpace M := by
    calc nz.card = ∑ _ ∈ nz, 1 := by simp
      _ ≤ ∑ c ∈ nz, Clause.width c := Finset.sum_le_sum fun c hc => by
        obtain ⟨_, hne⟩ := Finset.mem_filter.1 hc
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c hne
        exact Finset.one_le_card.2 ⟨l, List.mem_toFinset.2 hl⟩
      _ ≤ ∑ c ∈ M, Clause.width c := Finset.sum_le_sum_of_subset (Finset.filter_subset _ M)
  omega

/-- Configuration-style resolution from `φ` in variable space at most `s`. -/
def varConfigLTS (φ : CNF V) (s : ℕ) : LTS (Finset (Clause V)) (ConfigMove V) where
  Tr M m M' := φ.ConfigStep M m M' ∧ varSpace M' ≤ s

/-- Configuration-style resolution from `φ` in total space at most `s`. -/
def totalConfigLTS (φ : CNF V) (s : ℕ) : LTS (Finset (Clause V)) (ConfigMove V) where
  Tr M m M' := φ.ConfigStep M m M' ∧ totalSpace M' ≤ s

/-- Configuration-style resolution from `φ` holding at most `s` clauses of width greater than
`m` in any configuration. -/
def wideClauseConfigLTS (φ : CNF V) (m s : ℕ) : LTS (Finset (Clause V)) (ConfigMove V) where
  Tr M mv M' := φ.ConfigStep M mv M' ∧ #{c ∈ M' | m < c.width} ≤ s

/-- `φ` is **refutable in variable space `s`** [Buss and Nordström][BussNordstrom2021]. -/
def RefutableInVarSpace (φ : CNF V) (s : ℕ) : Prop :=
  ∃ (ms : List (ConfigMove V)) (M : Finset (Clause V)), (φ.varConfigLTS s).MTr ∅ ms M ∧ [] ∈ M

/-- `φ` is **refutable in total space `s`** [Bonacina][Bonacina2016]
[Galesi, Kołodziejczyk and Thapen, Section 2][GalesiKolodziejczykThapen2025]. -/
def RefutableInTotalSpace (φ : CNF V) (s : ℕ) : Prop :=
  ∃ (ms : List (ConfigMove V)) (M : Finset (Clause V)), (φ.totalConfigLTS s).MTr ∅ ms M ∧ [] ∈ M

/-- `φ` is **refutable with at most `s` wide clauses above width `m`** [Galesi, Kołodziejczyk and
Thapen, Theorem 3.4][GalesiKolodziejczykThapen2025]. -/
def RefutableInWideSpace (φ : CNF V) (m s : ℕ) : Prop :=
  ∃ (ms : List (ConfigMove V)) (M : Finset (Clause V)),
    (φ.wideClauseConfigLTS m s).MTr ∅ ms M ∧ [] ∈ M

/-- Unfolding helper for transitions of `wideClauseConfigLTS`. -/
private theorem wideClauseConfigLTS_tr {φ : CNF V} {m s : ℕ} {M M' : Finset (Clause V)}
    {mv : ConfigMove V} :
    (φ.wideClauseConfigLTS m s).Tr M mv M' ↔ φ.ConfigStep M mv M' ∧ #{c ∈ M' | m < c.width} ≤ s :=
  Iff.rfl

end SpaceMeasures

section LTSProperties

variable {V : Type*} [DecidableEq V] {φ : CNF V} {s t m : ℕ}

private theorem derives_of_configStep_mTr {P : Finset (Clause V) → Prop}
    {M M' : Finset (Clause V)} {ms : List (ConfigMove V)}
    (h : ({ Tr := fun A mv B => φ.ConfigStep A mv B ∧ P B } :
      LTS (Finset (Clause V)) (ConfigMove V)).MTr M ms M')
    (hM : ∀ c ∈ M, φ.Derives c) : ∀ c ∈ M', φ.Derives c := by
  induction h with
  | refl => exact hM
  | stepL hstep _ ih =>
    refine ih fun c hc => ?_
    cases hstep.1 with
    | download hc' => exact (Finset.mem_insert.1 hc).elim (· ▸ .mem hc') (hM c)
    | infer v h₁ h₂ hv₁ hv₂ =>
      exact (Finset.mem_insert.1 hc).elim
        (· ▸ .resolvent v (hM _ h₁) (hM _ h₂) hv₁ hv₂) (hM c)
    | erase _ => exact hM c (Finset.mem_of_mem_erase hc)

/-- A generic transport along `P ≤ Q` on `ConfigStep`-based LTSs. -/
private theorem mTr_mono_of_imp {P Q : Finset (Clause V) → Prop} (hPQ : ∀ A, P A → Q A)
    {M M' : Finset (Clause V)} {ms : List (ConfigMove V)}
    (h : ({ Tr := fun A mv B => φ.ConfigStep A mv B ∧ P B } :
      LTS (Finset (Clause V)) (ConfigMove V)).MTr M ms M') :
    ({ Tr := fun A mv B => φ.ConfigStep A mv B ∧ Q B } :
      LTS (Finset (Clause V)) (ConfigMove V)).MTr M ms M' := by
  induction h with
  | refl => exact .refl
  | stepL hstep _ ih => exact .stepL ⟨hstep.1, hPQ _ hstep.2⟩ ih

/-- **Soundness** of bounded-variable-space refutations. -/
theorem RefutableInVarSpace.not_satisfiable (h : φ.RefutableInVarSpace s) : ¬ φ.Satisfiable :=
  let ⟨_, _, hM, hnil⟩ := h
  (derives_of_configStep_mTr hM (by simp) [] hnil).not_satisfiable

/-- **Soundness** of bounded-total-space refutations. -/
theorem RefutableInTotalSpace.not_satisfiable (h : φ.RefutableInTotalSpace s) :
    ¬ φ.Satisfiable :=
  let ⟨_, _, hM, hnil⟩ := h
  (derives_of_configStep_mTr hM (by simp) [] hnil).not_satisfiable

/-- **Soundness** of bounded-wide-clause refutations. -/
theorem RefutableInWideSpace.not_satisfiable (h : φ.RefutableInWideSpace m s) :
    ¬ φ.Satisfiable :=
  let ⟨_, _, hM, hnil⟩ := h
  (derives_of_configStep_mTr hM (by simp) [] hnil).not_satisfiable

/-- Monotonicity of variable-space refutability. -/
theorem RefutableInVarSpace.mono (h : φ.RefutableInVarSpace s) (hst : s ≤ t) :
    φ.RefutableInVarSpace t :=
  let ⟨ms, M, hM, hnil⟩ := h
  ⟨ms, M, mTr_mono_of_imp (fun _ hle => hle.trans hst) hM, hnil⟩

/-- Monotonicity of total-space refutability. -/
theorem RefutableInTotalSpace.mono (h : φ.RefutableInTotalSpace s) (hst : s ≤ t) :
    φ.RefutableInTotalSpace t :=
  let ⟨ms, M, hM, hnil⟩ := h
  ⟨ms, M, mTr_mono_of_imp (fun _ hle => hle.trans hst) hM, hnil⟩

/-- Monotonicity of wide-clause refutability in the wide-clause count. -/
theorem RefutableInWideSpace.mono (h : φ.RefutableInWideSpace m s) (hst : s ≤ t) :
    φ.RefutableInWideSpace m t :=
  let ⟨ms, M, hM, hnil⟩ := h
  ⟨ms, M, mTr_mono_of_imp (fun _ hle => hle.trans hst) hM, hnil⟩

/-- Every total-space-`s` refutation is a variable-space-`s` refutation. -/
theorem RefutableInTotalSpace.refutableInVarSpace (h : φ.RefutableInTotalSpace s) :
    φ.RefutableInVarSpace s :=
  let ⟨ms, M, hM, hnil⟩ := h
  ⟨ms, M, mTr_mono_of_imp (fun A hle => (varSpace_le_totalSpace A).trans hle) hM, hnil⟩

/-- Every total-space-`s` refutation is a clause-space-`(s + 1)` refutation. -/
theorem RefutableInTotalSpace.refutableInSpace (h : φ.RefutableInTotalSpace s) :
    φ.RefutableInSpace (s + 1) :=
  let ⟨ms, M, hM, hnil⟩ := h
  ⟨ms, M, mTr_mono_of_imp (fun A hle => (card_le_totalSpace_add_one A).trans (by omega)) hM, hnil⟩

/-- Every clause-space-`s` refutation is a wide-clause-`s` refutation for every width cutoff `m`. -/
theorem RefutableInSpace.refutableInWideSpace (h : φ.RefutableInSpace s) (m : ℕ) :
    φ.RefutableInWideSpace m s :=
  let ⟨ms, M, hM, hnil⟩ := h
  ⟨ms, M, mTr_mono_of_imp (fun _A hle => (Finset.card_filter_le _ _).trans hle) hM, hnil⟩

/-- **Markov counting for total space**: a total-space-`t` refutation holds at most `t / (m + 1)`
clauses of width strictly greater than `m`. -/
theorem RefutableInTotalSpace.refutableInWideSpace (h : φ.RefutableInTotalSpace t) (m : ℕ) :
    φ.RefutableInWideSpace m (t / (m + 1)) := by
  obtain ⟨ms, M, hM, hnil⟩ := h
  refine ⟨ms, M, mTr_mono_of_imp (fun A hA => ?_) hM, hnil⟩
  have hmul : (m + 1) * #{c ∈ A | m < c.width} ≤ totalSpace A := by
    calc (m + 1) * #{c ∈ A | m < c.width}
        = ∑ _ ∈ {c ∈ A | m < c.width}, (m + 1) := by simp [mul_comm]
      _ ≤ ∑ c ∈ {c ∈ A | m < c.width}, c.width :=
          Finset.sum_le_sum fun c hc => (Finset.mem_filter.1 hc).2
      _ ≤ totalSpace A := Finset.sum_le_sum_of_subset (Finset.filter_subset _ A)
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos m)).2 (by rw [mul_comm]; exact hmul.trans hA)

/-- Helper: replaying a proof `ls` reaches `ls.toFinset` while preserving variable-space and
total-space bounds `varSpace ls.toFinset` and `totalSpace ls.toFinset`. -/
private theorem exists_totalConfigLTS_mTr_toFinset {ls : List (Clause V)} (h : φ.IsProof ls) :
    ∃ ms, (φ.totalConfigLTS (totalSpace ls.toFinset)).MTr ∅ ms ls.toFinset := by
  induction h with
  | nil => exact ⟨[], .refl⟩
  | @mem ls' c _ hc ih =>
    obtain ⟨ms, hms⟩ := ih
    have hmono := mTr_mono_of_imp (Q := fun A => totalSpace A ≤ totalSpace (c :: ls').toFinset)
      (fun _ hA => hA.trans (totalSpace_mono (by
        rw [List.toFinset_cons]; exact Finset.subset_insert _ _))) hms
    exact ⟨ms ++ [.download c], hmono.stepR _
      ⟨List.toFinset_cons (a := c) ▸ ConfigStep.download hc, le_rfl⟩⟩
  | @resolvent ls' c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    obtain ⟨ms, hms⟩ := ih
    have hmono := mTr_mono_of_imp
      (Q := fun A => totalSpace A ≤ totalSpace (c₁.resolvent c₂ v :: ls').toFinset)
      (fun _ hA => hA.trans (totalSpace_mono (by
        rw [List.toFinset_cons]; exact Finset.subset_insert _ _))) hms
    exact ⟨ms ++ [.infer c₁ c₂ v], hmono.stepR _
      ⟨List.toFinset_cons (a := c₁.resolvent c₂ v) ▸
        ConfigStep.infer v (List.mem_toFinset.2 h₁) (List.mem_toFinset.2 h₂) hv₁ hv₂, le_rfl⟩⟩

/-- **Completeness of total space**: every unsatisfiable formula is refutable in some total space
(bounded by `w * s` for any width-`w`, size-`s` refutation). -/
theorem IsProof.refutableInTotalSpace {ls : List (Clause V)} (h : φ.IsProof ls)
    (hnil : [] ∈ ls) {w : ℕ} (hw : ∀ c ∈ ls, c.width ≤ w) :
    φ.RefutableInTotalSpace (w * ls.length) := by
  obtain ⟨ms, hms⟩ := exists_totalConfigLTS_mTr_toFinset h
  have hle : totalSpace ls.toFinset ≤ w * ls.length := by
    calc totalSpace ls.toFinset
        ≤ ∑ _ ∈ ls.toFinset, w := Finset.sum_le_sum fun c hc => hw c (List.mem_toFinset.1 hc)
      _ = ls.toFinset.card * w := by simp
      _ ≤ ls.length * w := Nat.mul_le_mul_right _ (List.toFinset_card_le _)
      _ = w * ls.length := Nat.mul_comm _ _
  exact ⟨ms, ls.toFinset, mTr_mono_of_imp (fun _ hA => hA.trans hle) hms,
    List.mem_toFinset.2 hnil⟩

/-- **Resolution refutes exactly the unsatisfiable formulas**, in some total space. -/
theorem exists_refutableInTotalSpace_iff_not_satisfiable :
    (∃ t, φ.RefutableInTotalSpace t) ↔ ¬ φ.Satisfiable := by
  refine ⟨fun ⟨_, h⟩ => h.not_satisfiable, fun h => ?_⟩
  obtain ⟨s, ls, hls, hnil, -⟩ := exists_refutableInSize_iff_not_satisfiable.2 h
  exact ⟨_, hls.refutableInTotalSpace hnil fun c hc => hls.width_le hc⟩

/-- **Resolution refutes exactly the unsatisfiable formulas**, in some variable space. -/
theorem exists_refutableInVarSpace_iff_not_satisfiable :
    (∃ s, φ.RefutableInVarSpace s) ↔ ¬ φ.Satisfiable :=
  ⟨fun ⟨_, h⟩ => h.not_satisfiable, fun h =>
    let ⟨t, ht⟩ := exists_refutableInTotalSpace_iff_not_satisfiable.2 h
    ⟨t, ht.refutableInVarSpace⟩⟩

end LTSProperties

section VarSpaceLowerBounds

variable {V : Type*} [DecidableEq V] {φ : CNF V}

/-- Every clause in `M` has some true literal under `σ` with variable in `configVars M`,
equivalently `c.eval σ = true` for `c ∈ M`. -/
private def AllEvalTrue (σ : V → Bool) (M : Finset (Clause V)) : Prop :=
  ∀ c ∈ M, c.eval σ = true

/-- **Duplicator strategies give variable-space lower bounds**: if Duplicator wins the
`p`-pebble game on `φ` and `φ` is refutable in variable space `s`, then `p + 1 ≤ s`. This holds
for arbitrary CNFs without any clause-width restriction. -/
theorem DuplicatorStrategy.add_one_le_of_refutableInVarSpace {p s : ℕ}
    (S : DuplicatorStrategy φ p) (h : φ.RefutableInVarSpace s) : p + 1 ≤ s := by
  by_contra! hle
  obtain ⟨ms, M, hM, hnil⟩ := h
  have hinv : ∀ {A B : Finset (Clause V)} {ns : List (ConfigMove V)},
      (φ.varConfigLTS s).MTr A ns B →
      (∃ σ, S.Mem σ (configVars A) ∧ AllEvalTrue σ A) →
      ∃ σ', S.Mem σ' (configVars B) ∧ AllEvalTrue σ' B := by
    intro A B ns htr hA
    induction htr with
    | refl => exact hA
    | @stepL A mv A' ns B hstep _hrest ih =>
      apply ih
      obtain ⟨hstep, hvs⟩ := hstep
      obtain ⟨σ, hσ, hsat⟩ := hA
      cases hstep with
      | download hc =>
        rename_i c
        have hexp : configVars (insert c A) = configVars A ∪ (clauseVars c \ configVars A) := by
          ext v
          simp only [configVars, Finset.biUnion_insert, Finset.mem_union, Finset.mem_sdiff]
          tauto
        have hdisj : #(configVars A) + #(clauseVars c \ configVars A) ≤ p := by
          have hcard : #(configVars (insert c A)) =
              #(configVars A) + #(clauseVars c \ configVars A) := by
            rw [hexp, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
          dsimp only [varSpace] at hvs
          omega
        obtain ⟨τ, hτ, hag⟩ := S.exists_extend_union hσ (clauseVars c \ configVars A) hdisj
        rw [← hexp] at hτ
        refine ⟨τ, hτ, fun d hd => ?_⟩
        rcases Finset.mem_insert.1 hd with rfl | hd
        · by_contra hf
          have hbf : d.eval τ = false := Bool.eq_false_iff.2 hf
          refine S.not_falsifies hτ d hc fun l hl => ⟨clauseVars_subset_configVars
            (Finset.mem_insert_self d A) (fst_mem_clauseVars hl), fun he => ?_⟩
          exact Bool.noConfusion (hbf.symm.trans ((Clause.eval_eq_true_iff τ d).2 ⟨l, hl, he⟩))
        · obtain ⟨l, hl, htl⟩ := (Clause.eval_eq_true_iff σ d).1 (hsat d hd)
          exact (Clause.eval_eq_true_iff τ d).2
            ⟨l, hl, (hag l.1 (clauseVars_subset_configVars hd (fst_mem_clauseVars hl))).trans htl⟩
      | infer v h₁ h₂ _hv₁ _hv₂ =>
        rename_i c₁ c₂
        have heq : configVars (insert (c₁.resolvent c₂ v) A) = configVars A := by
          apply Finset.Subset.antisymm
          · refine Finset.biUnion_subset.2 fun d hd => ?_
            rcases Finset.mem_insert.1 hd with rfl | hd
            · exact (clauseVars_resolvent_subset c₁ c₂ v).trans (Finset.union_subset
                (clauseVars_subset_configVars h₁) (clauseVars_subset_configVars h₂))
            · exact clauseVars_subset_configVars hd
          · exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_insert _ _)
        refine ⟨σ, by rwa [heq], fun d hd => ?_⟩
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact Clause.eval_resolvent v (hsat c₁ h₁) (hsat c₂ h₂)
        · exact hsat d hd
      | erase c =>
        have hsub : configVars (A.erase c) ⊆ configVars A :=
          Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)
        exact ⟨σ, S.restrict hσ hsub, fun d hd => hsat d (Finset.mem_of_mem_erase hd)⟩
  obtain ⟨σ₀, d₀, hσ₀⟩ := S.nonempty
  obtain ⟨σ, -, hsat⟩ := hinv hM
    ⟨σ₀, by simpa [configVars] using S.restrict hσ₀ (Finset.empty_subset _), by simp [AllEvalTrue]⟩
  simpa using hsat [] hnil

/-- If `[] ∉ φ`, any variable-space refutation uses variable space at least `1`. -/
private theorem RefutableInVarSpace.one_le (hφ : [] ∉ φ) {s : ℕ}
    (h : φ.RefutableInVarSpace s) : 1 ≤ s := by
  obtain ⟨ms, M, hM, hnil⟩ := h
  have hstep : ∀ {A B : Finset (Clause V)} {ns : List (ConfigMove V)},
      (φ.varConfigLTS s).MTr A ns B → [] ∉ A → [] ∈ B → 1 ≤ s := by
    intro A B ns htr
    induction htr with
    | refl => exact fun hA hB => absurd hB hA
    | @stepL A mv A' ns B htr_step _hrest ih =>
      intro hA hB
      by_cases hA' : [] ∈ A'
      · cases htr_step.1 with
        | download hc =>
          rcases Finset.mem_insert.1 hA' with rfl | hcA
          exacts [absurd hc hφ, absurd hcA hA]
        | infer v h₁ _h₂ hv₁ _hv₂ =>
          rename_i c₁ c₂
          rcases Finset.mem_insert.1 hA' with heq | hcA
          · have hv_mem : v ∈ configVars A :=
              clauseVars_subset_configVars h₁ (fst_mem_clauseVars hv₁)
            have hA1 : 1 ≤ varSpace A := Finset.one_le_card.2 ⟨v, hv_mem⟩
            have hsub : configVars A ⊆ configVars (insert (c₁.resolvent c₂ v) A) :=
              Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_insert _ _)
            have hle : varSpace A ≤ varSpace (insert (c₁.resolvent c₂ v) A) :=
              Finset.card_le_card hsub
            exact (hA1.trans hle).trans htr_step.2
          · exact absurd hcA hA
        | erase _ => exact absurd (Finset.mem_of_mem_erase hA') hA
      · exact ih hA' hB
  exact hstep hM (by simp) hnil

/-- **Variable space bounds resolution width** (proved via the existential pebble game
characterization of width [Atserias and Dalmau][AtseriasDalmau2008]): if `φ` is a `k`-CNF
refutable in variable space `s`, then `φ` has a resolution refutation of width at most
`max (s - 1) k` (in fact `s - 1` whenever `s ≥ k + 1`). -/
theorem RefutableInVarSpace.refutableInWidth {k s : ℕ} (hk : ∀ c ∈ φ, c.width ≤ k)
    (h : φ.RefutableInVarSpace s) : φ.RefutableInWidth (max (s - 1) k) := by
  by_cases hnil : [] ∈ φ
  · exact ⟨[[]], IsProof.nil.mem hnil, List.mem_singleton_self _, by simp⟩
  · have hs1 : 1 ≤ s := h.one_le hnil
    by_contra hw
    have hnow : ∀ c ∈ φ, c.width ≠ max (s - 1) k + 1 := fun c hc => by
      have hcw := hk c hc
      omega
    have hstrat := DuplicatorStrategy.ofNotRefutableInWidth hnow hw
    have hle := hstrat.add_one_le_of_refutableInVarSpace h
    omega

end VarSpaceLowerBounds

section TotalSpaceLowerBounds

variable {V : Type*} [DecidableEq V] {φ : CNF V}

/-- Partial assignment extension `(σ, d) ⊆ (τ, e)`. -/
private def Extends (σ : V → Bool) (d : Finset V) (τ : V → Bool) (e : Finset V) : Prop :=
  d ⊆ e ∧ ∀ x ∈ d, τ x = σ x

omit [DecidableEq V] in
private theorem Extends.refl (σ : V → Bool) (d : Finset V) : Extends σ d σ d :=
  ⟨Finset.Subset.refl d, fun _ _ => rfl⟩

omit [DecidableEq V] in
private theorem Extends.trans {σ₁ σ₂ σ₃ : V → Bool} {d₁ d₂ d₃ : Finset V}
    (h₁ : Extends σ₁ d₁ σ₂ d₂) (h₂ : Extends σ₂ d₂ σ₃ d₃) : Extends σ₁ d₁ σ₃ d₃ :=
  ⟨h₁.1.trans h₂.1, fun x hx => (h₂.2 x (h₁.1 hx)).trans (h₁.2 x hx)⟩

/-- Satisfaction of a clause on `d`. -/
private def Satisfies (σ : V → Bool) (d : Finset V) (c : Clause V) : Prop :=
  ∃ l ∈ c, l.1 ∈ d ∧ σ l.1 = l.2

omit [DecidableEq V] in
private theorem Satisfies.mono {σ τ : V → Bool} {d e : Finset V} {c : Clause V}
    (hext : Extends σ d τ e) (h : Satisfies σ d c) : Satisfies τ e c :=
  let ⟨l, hl, hld, hσl⟩ := h
  ⟨l, hl, hext.1 hld, (hext.2 l.1 hld).trans hσl⟩

/-- The clauses of `M` whose width exceeds `m`. -/
private def bigClauses (M : Finset (Clause V)) (m : ℕ) : Finset (Clause V) :=
  M.filter fun c => m < c.width

/-- The clauses of `M` whose width is at most `m`. -/
private def smallClauses (M : Finset (Clause V)) (m : ℕ) : Finset (Clause V) :=
  M.filter fun c => c.width ≤ m

/-- Convert an LTS run into an indexed sequence of configurations. -/
private theorem mTr_to_path {State Label : Type*} {L : LTS State Label}
    {a b : State} {ms : List Label} (h : L.MTr a ms b) :
    ∃ (T : ℕ) (cs : Fin (T + 1) → State),
      cs 0 = a ∧ cs (Fin.last T) = b ∧ ∀ i : Fin T, ∃ m, L.Tr (cs i.castSucc) m (cs i.succ) := by
  induction h with
  | refl => exact ⟨0, fun _ => _, rfl, rfl, fun i => Fin.elim0 i⟩
  | @stepL a m a' ms b hstep _ ih =>
    obtain ⟨T, cs, h0, hlast, htr⟩ := ih
    refine ⟨T + 1, Fin.cons a cs, rfl, ?_, fun i => ?_⟩
    · have hfl : Fin.last (T + 1) = (Fin.last T).succ := Fin.ext rfl
      rw [hfl, Fin.cons_succ, hlast]
    · refine Fin.cases ?_ ?_ i
      · refine ⟨m, ?_⟩
        have h0c : (0 : Fin (T + 1)).castSucc = 0 := Fin.ext rfl
        rw [h0c, Fin.cons_zero, Fin.cons_succ, h0]
        exact hstep
      · intro j
        have hcs : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
        rw [hcs, Fin.cons_succ, Fin.cons_succ]
        exact htr j

/-- Case split on `ConfigStep` preserving arbitrary configuration expressions without dependent
elimination on indices. -/
private theorem configStep_cases {φ : CNF V} {M₁ M₂ : Finset (Clause V)} {mv : ConfigMove V}
    (h : φ.ConfigStep M₁ mv M₂) :
    (∃ c ∈ φ, M₂ = insert c M₁) ∨
    (∃ c₁ ∈ M₁, ∃ c₂ ∈ M₁, ∃ v, (v, true) ∈ c₁ ∧ (v, false) ∈ c₂ ∧
      M₂ = insert (c₁.resolvent c₂ v) M₁) ∨
    (∃ c, M₂ = M₁.erase c) := by
  cases h with
  | download hc => exact Or.inl ⟨_, hc, rfl⟩
  | infer v h₁ h₂ hv₁ hv₂ => exact Or.inr (Or.inl ⟨_, h₁, _, h₂, v, hv₁, hv₂, rfl⟩)
  | erase c => exact Or.inr (Or.inr ⟨c, rfl⟩)

/-- **Galesi–Kołodziejczyk–Thapen Theorem 3.4 (Duplicator strategy form)**
[GalesiKolodziejczykThapen2025]: if Duplicator has a winning `p`-pebble strategy on a formula `φ`
whose clauses all have width at most `m`, and `φ` has a configuration-style resolution refutation
holding at most `s` clauses of width strictly greater than `m` at any step, then `p ≤ 2 * m + s`.
-/
theorem DuplicatorStrategy.le_two_mul_add_of_refutableInWideSpace {p m s : ℕ}
    (S : DuplicatorStrategy φ p) (hm : ∀ c ∈ φ, c.width ≤ m)
    (h : φ.RefutableInWideSpace m s) : p ≤ 2 * m + s := by
  by_contra! hp
  obtain ⟨ms, M, hM, hnil⟩ := h
  obtain ⟨T, cs, hcs0, hcsLast, htr⟩ := mTr_to_path hM
  have hwide : ∀ i : Fin (T + 1), (bigClauses (cs i) m).card ≤ s := fun i => by
    refine Fin.cases ?_ ?_ i
    · rw [hcs0, bigClauses, Finset.filter_empty]
      simp
    · intro k
      obtain ⟨_, hstep⟩ := htr k
      exact (wideClauseConfigLTS_tr.1 hstep).2
  -- Predicate at step `j`: some narrow clause in `cs j` is falsified on its own variables.
  let Bad (j : ℕ) : Prop :=
    ∃ (hj : j ≤ T) (c₀ : Clause V), c₀ ∈ smallClauses (cs ⟨j, Nat.lt_succ_of_le hj⟩) m ∧
      ∃ σ₀ : V → Bool, S.Mem σ₀ (clauseVars c₀) ∧ Falsifies σ₀ (clauseVars c₀) c₀
  have hstep_down : ∀ (j : ℕ), 0 < j → Bad j → ∃ j' < j, Bad j' := by
    rintro j hjpos ⟨hjT, c₀, hc₀, σ₀, hσ₀, hfal₀⟩
    have hc₀M : c₀ ∈ cs ⟨j, Nat.lt_succ_of_le hjT⟩ := (Finset.mem_filter.1 hc₀).1
    have hc₀w : c₀.width ≤ m := (Finset.mem_filter.1 hc₀).2
    let idxPrev : Fin T := ⟨j - 1, by omega⟩
    let iPrev : Fin (T + 1) := idxPrev.castSucc
    let iCur : Fin (T + 1) := idxPrev.succ
    have hcur_eq : iCur = ⟨j, Nat.lt_succ_of_le hjT⟩ := Fin.ext (by simp [iCur, idxPrev]; omega)
    by_cases hprev_mem : c₀ ∈ cs iPrev
    · refine ⟨j - 1, by omega, by omega, c₀, Finset.mem_filter.2 ⟨hprev_mem, hc₀w⟩, σ₀, hσ₀,
        hfal₀⟩
    obtain ⟨mv, htr_last⟩ := htr idxPrev
    have hstep_last := (wideClauseConfigLTS_tr.1 htr_last).1
    change φ.ConfigStep (cs iPrev) mv (cs iCur) at hstep_last
    rw [hcur_eq] at hstep_last
    rcases configStep_cases hstep_last with
      ⟨A, hA, heq_last⟩ | ⟨c₁, hp₁, c₂, hp₂, pv, hpv₁, hpv₂, heq_last⟩ | ⟨_, heq_last⟩
    · rw [heq_last] at hc₀M
      rcases Finset.mem_insert.1 hc₀M with rfl | hc₀A
      · exact absurd hfal₀ (S.not_falsifies hσ₀ _ hA)
      · exact absurd hc₀A hprev_mem
    · rw [heq_last] at hc₀M
      rcases Finset.mem_insert.1 hc₀M with hres | hc₀A
      · -- `c₀ = c₁.resolvent c₂ pv` was just inferred at step `j - 1 → j`.
        -- Run the forward invariant across `0, …, j - 1`:
        have hfwd : ∀ i : ℕ, i ≤ j - 1 →
            (∃ i' < j, Bad i') ∨
            ∃ (hi : i ≤ T) (σ : V → Bool) (d W : Finset V),
              S.Mem σ d ∧ Extends σ₀ (clauseVars c₀) σ d ∧
              W.card ≤ (bigClauses (cs ⟨i, Nat.lt_succ_of_le hi⟩) m).card ∧
              d = clauseVars c₀ ∪ W ∧
              ∀ B ∈ bigClauses (cs ⟨i, Nat.lt_succ_of_le hi⟩) m, Satisfies σ d B := by
          intro i
          induction i with
          | zero =>
            intro _
            refine Or.inr ⟨Nat.zero_le T, σ₀, clauseVars c₀, ∅, hσ₀, Extends.refl _ _, ?_, ?_, ?_⟩
            · simp
            · simp
            · intro B hB
              have : B ∈ cs 0 := (Finset.mem_filter.1 hB).1
              rw [hcs0] at this
              simp at this
          | succ i ih =>
            intro hi
            obtain (hbad | ⟨hiT, σ, d, W, hσ, hext, hW, hd_eq, hsatBig⟩) := ih (by omega)
            · exact Or.inl hbad
            have hi_lt_T : i < T := by omega
            let k : Fin T := ⟨i, hi_lt_T⟩
            have hki : k.castSucc = ⟨i, Nat.lt_succ_of_le hiT⟩ := Fin.ext rfl
            have hks : k.succ = ⟨i + 1, Nat.lt_succ_of_le (by omega)⟩ := Fin.ext rfl
            obtain ⟨mv', htr'⟩ := htr k
            obtain ⟨hstep', hwide'⟩ := wideClauseConfigLTS_tr.1 htr'
            have hcard_d : d.card ≤ m + (bigClauses (cs k.castSucc) m).card := by
              rw [hd_eq]
              exact (Finset.card_union_le _ _).trans
                (Nat.add_le_add ((card_clauseVars_le_width c₀).trans hc₀w) (hki ▸ hW))
            rcases configStep_cases hstep' with
              ⟨A, hA, heq'⟩ | ⟨a₁, ha₁, a₂, ha₂, v, _hav₁, hav₂, heq'⟩ | ⟨_B_er, heq'⟩
            · -- `download`: `bigClauses` is unchanged since `A.width ≤ m`.
              have hbig_eq : bigClauses (cs k.succ) m = bigClauses (cs k.castSucc) m := by
                ext B
                simp only [bigClauses, heq', Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨(rfl | hB), hBm⟩
                  · exact absurd (hm B hA) (not_le.2 hBm)
                  · exact ⟨hB, hBm⟩
                · rintro ⟨hB, hBm⟩
                  exact ⟨Or.inr hB, hBm⟩
              refine Or.inr ⟨by omega, σ, d, W, hσ, hext, ?_, hd_eq, fun B hB => ?_⟩
              · rw [← hks, hbig_eq, hki]; exact hW
              · rw [← hks, hbig_eq, hki] at hB; exact hsatBig B hB
            · -- `infer`: either a new wide clause `R` is created or `bigClauses` is unchanged.
              let R := a₁.resolvent a₂ v
              by_cases hRbig : m < R.width ∧ R ∉ cs k.castSucc
              · -- New wide clause `R`: satisfy `a₁`, `a₂` sequentially within `2 * m + s` pebbles.
                have hbig_ins :
                    bigClauses (cs k.succ) m = insert R (bigClauses (cs k.castSucc) m) := by
                  ext B
                  dsimp only [R]
                  simp only [bigClauses, heq', Finset.mem_filter, Finset.mem_insert]
                  constructor
                  · rintro ⟨(rfl | hB), hBm⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hB, hBm⟩
                  · rintro (rfl | ⟨hB, hBm⟩)
                    · exact ⟨Or.inl rfl, hRbig.1⟩
                    · exact ⟨Or.inr hB, hBm⟩
                have hRnmem : R ∉ bigClauses (cs k.castSucc) m := fun hR =>
                  hRbig.2 (Finset.mem_filter.1 hR).1
                have hbig_card : (bigClauses (cs k.castSucc) m).card + 1 ≤ s := by
                  have hlt := (hwide k.succ)
                  rw [hbig_ins, Finset.card_insert_of_notMem hRnmem] at hlt
                  exact hlt
                have hd_budget : d.card ≤ m + (s - 1) := by omega
                -- Extend by a satisfying witness or obtain a falsified clause from `a₁` or `a₂`.
                have check_small : ∀ {a : Clause V} (haM : a ∈ cs k.castSucc)
                    (haw : a.width ≤ m) {σ' : V → Bool} {d' : Finset V},
                    S.Mem σ' d' → Extends σ d σ' d' → d'.card + (clauseVars a).card ≤ p →
                    (∃ i' < j, Bad i') ∨
                    ∃ (τ : V → Bool), S.Mem τ (d' ∪ clauseVars a) ∧
                      Extends σ' d' τ (d' ∪ clauseVars a) ∧
                      ∃ l ∈ a, l.1 ∈ d' ∪ clauseVars a ∧ τ l.1 = l.2 := by
                  intro a haM haw σ' d' hσ' hext' hbud
                  obtain ⟨τ, hτ, hag⟩ := S.exists_extend_union hσ' (clauseVars a) hbud
                  by_cases hfal : Falsifies τ (clauseVars a) a
                  · exact Or.inl ⟨i, by omega, by omega, a,
                      hki ▸ Finset.mem_filter.2 ⟨haM, haw⟩, τ,
                      S.restrict hτ Finset.subset_union_right, hfal⟩
                  · simp only [Falsifies, not_forall, not_and, not_not] at hfal
                    obtain ⟨l, hl, hτl⟩ := hfal
                    exact Or.inr ⟨τ, hτ, ⟨Finset.subset_union_left, hag⟩, l, hl,
                      Finset.mem_union_right _ (fst_mem_clauseVars hl),
                      hτl (fst_mem_clauseVars hl)⟩
                have finish_with_lit : ∀ {τ : V → Bool} {e : Finset V} (hτ : S.Mem τ e)
                    (hext_τ : Extends σ d τ e) {l : Literal V} (hlR : l ∈ R) (hle : l.1 ∈ e)
                    (hτl : τ l.1 = l.2),
                    ∃ (hi : i + 1 ≤ T) (σ' : V → Bool) (d' W' : Finset V),
                      S.Mem σ' d' ∧ Extends σ₀ (clauseVars c₀) σ' d' ∧
                      W'.card ≤ (bigClauses (cs ⟨i + 1, Nat.lt_succ_of_le hi⟩) m).card ∧
                      d' = clauseVars c₀ ∪ W' ∧
                      ∀ B ∈ bigClauses (cs ⟨i + 1, Nat.lt_succ_of_le hi⟩) m, Satisfies σ' d' B := by
                  intro τ e hτ hext_τ l hlR hle hτl
                  let W' := insert l.1 W
                  have hW'_sub : W' ⊆ e := Finset.insert_subset hle
                    ((Finset.subset_union_right.trans_eq hd_eq.symm).trans hext_τ.1)
                  have hd'_sub : clauseVars c₀ ∪ W' ⊆ e :=
                    Finset.union_subset (hext.1.trans hext_τ.1) hW'_sub
                  refine ⟨by omega, τ, clauseVars c₀ ∪ W', W', S.restrict hτ hd'_sub,
                    ⟨Finset.subset_union_left, fun x hx =>
                      (hext_τ.2 x (hext.1 hx)).trans (hext.2 x hx)⟩,
                    ?_, rfl, fun B hB => ?_⟩
                  · rw [← hks, hbig_ins, Finset.card_insert_of_notMem hRnmem]
                    exact (Finset.card_insert_le _ _).trans
                      (by rw [hki]; exact Nat.add_le_add_right hW 1)
                  · rw [← hks, hbig_ins, Finset.mem_insert] at hB
                    rcases hB with rfl | hB
                    · exact ⟨l, hlR, Finset.mem_union_right _ (Finset.mem_insert_self _ _), hτl⟩
                    · have hsatB := hsatBig B (hki ▸ hB)
                      have hmono : Extends σ d τ (clauseVars c₀ ∪ W') := by
                        refine ⟨?_, fun x hx => hext_τ.2 x hx⟩
                        rw [hd_eq]
                        exact Finset.union_subset_union_right (Finset.subset_insert _ _)
                      exact hsatB.mono hmono
                -- Now analyze `a₁`:
                by_cases ha₁w : a₁.width ≤ m
                · obtain (hbad | ⟨τ₁, hτ₁, hext₁, l₁, hl₁, hl₁e, hτ₁l⟩) :=
                    check_small ha₁ ha₁w hσ (Extends.refl σ d)
                      ((Nat.add_le_add hd_budget (card_clauseVars_le_width a₁)).trans
                        (by omega))
                  · exact Or.inl hbad
                  by_cases hl₁v : l₁ = (v, true)
                  · -- `τ₁ v = true`: discard all vars of `a₁` except `v` and check `a₂`.
                    subst hl₁v
                    let d₁ : Finset V := insert v d
                    have hd₁_sub : d₁ ⊆ d ∪ clauseVars a₁ :=
                      Finset.insert_subset (Finset.mem_union_right _ (fst_mem_clauseVars hl₁))
                        Finset.subset_union_left
                    have hτ₁' : S.Mem τ₁ d₁ := S.restrict hτ₁ hd₁_sub
                    have hext_σd₁ : Extends σ d τ₁ d₁ :=
                      ⟨Finset.subset_insert _ _, fun x hx => hext₁.2 x hx⟩
                    have hτ₁v : τ₁ v = true := hτ₁l
                    by_cases ha₂w : a₂.width ≤ m
                    · let rest := (clauseVars a₂).erase v
                      have hv_in : v ∈ clauseVars a₂ := fst_mem_clauseVars hav₂
                      have hrest_card : rest.card ≤ m - 1 := by
                        have hcard : (clauseVars a₂).card ≤ m :=
                          (card_clauseVars_le_width a₂).trans ha₂w
                        rw [Finset.card_erase_of_mem hv_in]
                        omega
                      have hd₁_card : d₁.card ≤ m + (s - 1) + 1 :=
                        (Finset.card_insert_le _ _).trans (by omega)
                      obtain ⟨τ₂, hτ₂, hag₂⟩ := S.exists_extend_union hτ₁' rest (by omega)
                      by_cases hfal₂ : Falsifies τ₂ (clauseVars a₂) a₂
                      · have hsub₂ : clauseVars a₂ ⊆ d₁ ∪ rest := fun x hx => by
                          by_cases hxv : x = v
                          · exact hxv ▸ Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                          · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hxv, hx⟩)
                        exact Or.inl ⟨i, by omega, by omega, a₂,
                          hki ▸ Finset.mem_filter.2 ⟨ha₂, ha₂w⟩, τ₂, S.restrict hτ₂ hsub₂, hfal₂⟩
                      · simp only [Falsifies, not_forall, not_and, not_not] at hfal₂
                        obtain ⟨l₂, hl₂, hτl₂⟩ := hfal₂
                        have hτ₂l : τ₂ l₂.1 = l₂.2 := hτl₂ (fst_mem_clauseVars hl₂)
                        have hl₂_ne : l₂ ≠ (v, false) := by
                          rintro rfl
                          have htv : τ₂ v = τ₁ v := hag₂ v (Finset.mem_insert_self _ _)
                          rw [hτ₁v] at htv
                          exact Bool.noConfusion (htv.symm.trans hτ₂l : true = false)
                        have hl₂_mem : l₂.1 ∈ d₁ ∪ rest := by
                          by_cases hlv : l₂.1 = v
                          · exact hlv ▸ Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                          · exact Finset.mem_union_right _
                              (Finset.mem_erase.2 ⟨hlv, fst_mem_clauseVars hl₂⟩)
                        have hext_τ₂ : Extends σ d τ₂ (d₁ ∪ rest) :=
                          hext_σd₁.trans ⟨Finset.subset_union_left, hag₂⟩
                        exact Or.inr (finish_with_lit hτ₂ hext_τ₂
                          (Clause.mem_resolvent.2 (.inr ⟨hl₂, hl₂_ne⟩)) hl₂_mem hτ₂l)
                    · -- `a₂ ∈ Big`: already satisfied by `(σ, d)`.
                      obtain ⟨l₂, hl₂, hl₂d, hσl₂⟩ :=
                        hsatBig a₂ (hki ▸ Finset.mem_filter.2 ⟨ha₂, not_le.1 ha₂w⟩)
                      have hl₂_ne : l₂ ≠ (v, false) := by
                        rintro rfl
                        have htv : τ₁ v = σ v := hext_σd₁.2 v hl₂d
                        rw [hτ₁v] at htv
                        dsimp only at hσl₂
                        exact Bool.noConfusion (htv.trans hσl₂ : true = false)
                      exact Or.inr (finish_with_lit hσ (Extends.refl σ d)
                        (Clause.mem_resolvent.2 (.inr ⟨hl₂, hl₂_ne⟩)) hl₂d hσl₂)
                  · exact Or.inr (finish_with_lit hτ₁ hext₁
                      (Clause.mem_resolvent.2 (.inl ⟨hl₁, hl₁v⟩)) hl₁e hτ₁l)
                · -- `a₁ ∈ Big`: already satisfied by `(σ, d)`.
                  obtain ⟨l₁, hl₁, hl₁d, hσl₁⟩ :=
                    hsatBig a₁ (hki ▸ Finset.mem_filter.2 ⟨ha₁, not_le.1 ha₁w⟩)
                  by_cases hl₁v : l₁ = (v, true)
                  · subst hl₁v
                    by_cases ha₂w : a₂.width ≤ m
                    · obtain (hbad | ⟨τ₂, hτ₂, hext₂, l₂, hl₂, hl₂e, hτ₂l⟩) :=
                        check_small ha₂ ha₂w hσ (Extends.refl σ d)
                          ((Nat.add_le_add hd_budget (card_clauseVars_le_width a₂)).trans
                            (by omega))
                      · exact Or.inl hbad
                      have hl₂_ne : l₂ ≠ (v, false) := by
                        rintro rfl
                        have htv : τ₂ v = σ v := hext₂.2 v hl₁d
                        rw [hσl₁] at htv
                        exact Bool.noConfusion (htv.symm.trans hτ₂l : true = false)
                      exact Or.inr (finish_with_lit hτ₂ hext₂
                        (Clause.mem_resolvent.2 (.inr ⟨hl₂, hl₂_ne⟩)) hl₂e hτ₂l)
                    · obtain ⟨l₂, hl₂, hl₂d, hσl₂⟩ :=
                        hsatBig a₂ (hki ▸ Finset.mem_filter.2 ⟨ha₂, not_le.1 ha₂w⟩)
                      have hl₂_ne : l₂ ≠ (v, false) := by
                        rintro rfl
                        dsimp only at hσl₁ hσl₂
                        exact Bool.noConfusion (hσl₁.symm.trans hσl₂ : true = false)
                      exact Or.inr (finish_with_lit hσ (Extends.refl σ d)
                        (Clause.mem_resolvent.2 (.inr ⟨hl₂, hl₂_ne⟩)) hl₂d hσl₂)
                  · exact Or.inr (finish_with_lit hσ (Extends.refl σ d)
                      (Clause.mem_resolvent.2 (.inl ⟨hl₁, hl₁v⟩)) hl₁d hσl₁)
              · -- `R` is narrow or already in `cs k.castSucc`: `bigClauses` is unchanged.
                have hbig_eq : bigClauses (cs k.succ) m = bigClauses (cs k.castSucc) m := by
                  ext B
                  simp only [bigClauses, heq', Finset.mem_filter, Finset.mem_insert]
                  constructor
                  · rintro ⟨(rfl | hB), hBm⟩
                    · exact ⟨of_not_not fun hn => hRbig ⟨hBm, hn⟩, hBm⟩
                    · exact ⟨hB, hBm⟩
                  · rintro ⟨hB, hBm⟩
                    exact ⟨Or.inr hB, hBm⟩
                refine Or.inr ⟨by omega, σ, d, W, hσ, hext, ?_, hd_eq, fun B hB => ?_⟩
                · rw [← hks, hbig_eq, hki]; exact hW
                · rw [← hks, hbig_eq, hki] at hB; exact hsatBig B hB
            · -- `erase`: shrink `W` to one witness variable per remaining wide clause.
              have hsub_big : bigClauses (cs k.succ) m ⊆ bigClauses (cs k.castSucc) m := by
                intro B hB
                simp only [bigClauses, heq', Finset.mem_filter] at hB ⊢
                exact ⟨Finset.mem_of_mem_erase hB.1, hB.2⟩
              have hsat' : ∀ B ∈ bigClauses (cs k.succ) m, Satisfies σ d B :=
                fun B hB => hsatBig B (hki ▸ hsub_big hB)
              choose l hlB hl_in hl_eq using fun B : {B // B ∈ bigClauses (cs k.succ) m} =>
                hsat' B.val B.property
              let W' : Finset V := (bigClauses (cs k.succ) m).attach.image fun B => (l B).1
              have hW'_sub : W' ⊆ d := Finset.image_subset_iff.2 fun B _ => hl_in B
              have hd'_sub : clauseVars c₀ ∪ W' ⊆ d := Finset.union_subset hext.1 hW'_sub
              have hW'_card : W'.card ≤ (bigClauses (cs k.succ) m).card :=
                Finset.card_image_le.trans_eq Finset.card_attach
              refine Or.inr ⟨by omega, σ, clauseVars c₀ ∪ W', W', S.restrict hσ hd'_sub,
                ⟨Finset.subset_union_left, fun x hx => hext.2 x hx⟩, hks ▸ hW'_card, rfl,
                fun B hB => ?_⟩
              let B' : {B // B ∈ bigClauses (cs k.succ) m} := ⟨B, hks.symm ▸ hB⟩
              exact ⟨l B', hlB B', Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_attach _ B')), hl_eq B'⟩
        obtain (hbad | ⟨hiT, σ, d, W, hσ, hext, hW, hd_eq, hsatBig⟩) := hfwd (j - 1) le_rfl
        · exact hbad
        have hd_lt : d.card < p := by
          rw [hd_eq]
          have h1 := (Finset.card_union_le (clauseVars c₀) W).trans
            (Nat.add_le_add ((card_clauseVars_le_width c₀).trans hc₀w) hW)
          have h2 := hwide ⟨j - 1, Nat.lt_succ_of_le hiT⟩
          omega
        obtain ⟨τ, hag, hτ⟩ := S.extend hσ hd_lt pv
        have hext_τ : Extends σ₀ (clauseVars c₀) τ (insert pv d) :=
          hext.trans ⟨Finset.subset_insert _ _, hag⟩
        have hsat_big_τ : ∀ B ∈ bigClauses (cs iPrev) m, Satisfies τ (insert pv d) B :=
          fun B hB => (hsatBig B hB).mono ⟨Finset.subset_insert _ _, hag⟩
        have hstep_branch {a : Clause V} (haM : a ∈ cs iPrev) (b : Bool) (hτb : τ pv = !b)
            (hmem : ∀ l ∈ a, l ≠ (pv, b) → l ∈ c₀) : Bad (j - 1) := by
          have haw : a.width ≤ m := by
            by_contra! hbig
            obtain ⟨l, hl, hld, hτl⟩ := hsat_big_τ a (Finset.mem_filter.2 ⟨haM, hbig⟩)
            by_cases hlpv : l = (pv, b)
            · subst hlpv
              rw [hτb] at hτl
              cases b <;> simp at hτl
            · have hlc₀ := hmem l hl hlpv
              have hl_in : l.1 ∈ clauseVars c₀ := fst_mem_clauseVars hlc₀
              have hfal_l := (hfal₀ l hlc₀).2
              rw [← hext_τ.2 l.1 hl_in] at hfal_l
              exact hfal_l hτl
          have hsub_a : clauseVars a ⊆ insert pv d := by
            intro x hx
            obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
            by_cases hlpv : l = (pv, b)
            · subst hlpv; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (hext.1 (fst_mem_clauseVars (hmem l (List.mem_toFinset.1 hl) hlpv)))
          refine ⟨by omega, a, Finset.mem_filter.2 ⟨haM, haw⟩, τ, S.restrict hτ hsub_a,
            fun l hl => ⟨fst_mem_clauseVars hl, ?_⟩⟩
          by_cases hlpv : l = (pv, b)
          · subst hlpv
            simp [hτb]
          · have hlc₀ := hmem l hl hlpv
            have hfal_l := (hfal₀ l hlc₀).2
            rwa [← hext.2 l.1 (fst_mem_clauseVars hlc₀),
              ← hag l.1 (hext.1 (fst_mem_clauseVars hlc₀))] at hfal_l
        cases hτpv : τ pv
        · refine ⟨j - 1, by omega, hstep_branch hp₁ true hτpv ?_⟩
          intro l hl hne
          rw [hres]
          exact Clause.mem_resolvent.2 (.inl ⟨hl, hne⟩)
        · refine ⟨j - 1, by omega, hstep_branch hp₂ false hτpv ?_⟩
          intro l hl hne
          rw [hres]
          exact Clause.mem_resolvent.2 (.inr ⟨hl, hne⟩)
      · exact absurd hc₀A hprev_mem
    · rw [heq_last] at hc₀M
      exact absurd (Finset.mem_of_mem_erase hc₀M) hprev_mem
  have hno_bad : ∀ j : ℕ, Bad j → False := fun j =>
    Nat.strong_induction_on j fun j ih hbad => by
      obtain _ | j' := j
      · obtain ⟨_, c₀, hc₀, -⟩ := hbad
        have hc₀0 : c₀ ∈ cs 0 := (Finset.mem_filter.1 hc₀).1
        rw [hcs0] at hc₀0
        simp at hc₀0
      · obtain ⟨k', hk', hbad'⟩ := hstep_down (j' + 1) (Nat.succ_pos j') hbad
        exact ih k' hk' hbad'
  obtain ⟨σ_init, d_init, hσ_init⟩ := S.nonempty
  refine hno_bad T ⟨le_rfl, [], Finset.mem_filter.2 ⟨hcsLast ▸ hnil, by simp⟩,
    σ_init, by simpa [clauseVars] using S.restrict hσ_init (Finset.empty_subset _),
    falsifies_nil _ _⟩

/-- **Galesi–Kołodziejczyk–Thapen Theorem 3.4** [GalesiKolodziejczykThapen2025]: if `φ` is a
`k`-CNF (`k ≤ m`) that admits a configuration-style resolution refutation keeping at most `s`
clauses of width strictly greater than `m` in memory at any step, then `φ` has a resolution
refutation of width at most `2 * m + s`. -/
theorem RefutableInWideSpace.refutableInWidth {k m s : ℕ} (hk : ∀ c ∈ φ, c.width ≤ k)
    (hkm : k ≤ m) (h : φ.RefutableInWideSpace m s) : φ.RefutableInWidth (2 * m + s) := by
  by_contra hw
  have hnow : ∀ c ∈ φ, c.width ≠ 2 * m + s + 1 := fun c hc => by
    have hcw := hk c hc
    omega
  have hstrat := DuplicatorStrategy.ofNotRefutableInWidth hnow hw
  have hle := hstrat.le_two_mul_add_of_refutableInWideSpace
    (fun c hc => (hk c hc).trans hkm) h
  omega

/-- **Bonacina's quadratic total-space lower bound (Duplicator strategy form)** [Bonacina2016]
[Galesi, Kołodziejczyk and Thapen, Corollary 3.5][GalesiKolodziejczykThapen2025]:
for every `k`-CNF `φ` with a `p`-pebble Duplicator strategy and every resolution refutation of
`φ` in total space `t`, `(p - 2 * k) ^ 2 ≤ 8 * t`. -/
theorem DuplicatorStrategy.sub_two_mul_sq_le_eight_mul_totalSpace {k p t : ℕ}
    (S : DuplicatorStrategy φ p) (hk : ∀ c ∈ φ, c.width ≤ k)
    (h : φ.RefutableInTotalSpace t) : (p - 2 * k) ^ 2 ≤ 8 * t := by
  by_cases hle : p ≤ 2 * k
  · have : p - 2 * k = 0 := Nat.sub_eq_zero_of_le hle
    simp [this]
  have hrem_pos : 0 < p - 2 * k := by omega
  let q := (p - 2 * k) / 4
  let r := (p - 2 * k) % 4
  have hqr : p - 2 * k = 4 * q + r := by omega
  have hr : r < 4 := Nat.mod_lt _ (by omega)
  let m := k + q
  have hwide := S.le_two_mul_add_of_refutableInWideSpace
    (fun c hc => (hk c hc).trans (Nat.le_add_right k q)) (h.refutableInWideSpace m)
  have hdiv : p - 2 * m ≤ t / (m + 1) := by
    have : 2 * m + t / (m + 1) = 2 * k + 2 * q + t / (m + 1) := by omega
    omega
  have hmul : (m + 1) * (p - 2 * m) ≤ t := by
    have := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).1 hdiv
    rw [mul_comm] at this
    exact this
  have hqm : q + 1 ≤ m + 1 := by omega
  have hpm : p - 2 * m = 2 * q + r := by omega
  have hprod : (q + 1) * (2 * q + r) ≤ t :=
    (Nat.mul_le_mul_right _ hqm).trans (hpm ▸ hmul)
  have hr_cases : (p - 2 * k) ^ 2 ≤ 8 * ((q + 1) * (2 * q + r)) := by
    rw [hqr]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with h | h | h | h <;>
      · rw [h]; nlinarith
  exact hr_cases.trans (Nat.mul_le_mul_left 8 hprod)

/-- **Bonacina's quadratic total-space lower bound (`p ^ 2 ≤ 8 * t` for `4 * k ≤ p`)**
[Bonacina2016] [Galesi, Kołodziejczyk and Thapen, Corollary 3.5][GalesiKolodziejczykThapen2025]. -/
theorem DuplicatorStrategy.sq_le_eight_mul_totalSpace {k p t : ℕ}
    (S : DuplicatorStrategy φ p) (hk : ∀ c ∈ φ, c.width ≤ k) (hpk : 4 * k ≤ p)
    (h : φ.RefutableInTotalSpace t) : p ^ 2 ≤ 8 * t := by
  let q := p / 4
  let r := p % 4
  have hqr : p = 4 * q + r := by omega
  have hr : r < 4 := Nat.mod_lt _ (by omega)
  have hkq : k ≤ q := by omega
  have hwide := S.le_two_mul_add_of_refutableInWideSpace
    (fun c hc => (hk c hc).trans hkq) (h.refutableInWideSpace q)
  have hmul : (q + 1) * (p - 2 * q) ≤ t := by
    have := (Nat.le_div_iff_mul_le (Nat.succ_pos q)).1 (by omega : p - 2 * q ≤ t / (q + 1))
    rw [mul_comm] at this
    exact this
  have hr_cases : p ^ 2 ≤ 8 * ((q + 1) * (2 * q + r)) := by
    rw [hqr]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with h | h | h | h <;>
      · rw [h]; nlinarith
  have hpm : p - 2 * q = 2 * q + r := by omega
  rw [← hpm] at hr_cases
  exact hr_cases.trans (Nat.mul_le_mul_left 8 hmul)

/-- **Total space bounds resolution width (`Ω(w²)` total space)** [Bonacina][Bonacina2016]
[Galesi, Kołodziejczyk and Thapen, Corollary 3.5][GalesiKolodziejczykThapen2025]: a `k`-CNF
refutable in total space `t` is refutable in width at most `2 * k + Nat.sqrt (8 * t)`. -/
theorem RefutableInTotalSpace.refutableInWidth {k t : ℕ} (hk : ∀ c ∈ φ, c.width ≤ k)
    (h : φ.RefutableInTotalSpace t) : φ.RefutableInWidth (2 * k + Nat.sqrt (8 * t)) := by
  by_contra hw
  have hnow : ∀ c ∈ φ, c.width ≠ 2 * k + Nat.sqrt (8 * t) + 1 := fun c hc => by
    have hcw := hk c hc
    omega
  have hstrat := DuplicatorStrategy.ofNotRefutableInWidth hnow hw
  have hsq := hstrat.sub_two_mul_sq_le_eight_mul_totalSpace hk h
  have heq : 2 * k + Nat.sqrt (8 * t) + 1 - 2 * k = Nat.sqrt (8 * t) + 1 := by omega
  rw [heq] at hsq
  have hlt := Nat.lt_succ_sqrt' (8 * t)
  rw [Nat.succ_eq_add_one] at hlt
  omega

/-- Contrapositive form of [Galesi, Kołodziejczyk and Thapen, Corollary
3.5][GalesiKolodziejczykThapen2025]: if a `k`-CNF `φ` has no width-`w` refutation and
`4 * k ≤ w + 1`, any total-space-`t` refutation satisfies `(w + 1) ^ 2 ≤ 8 * t`. -/
theorem RefutableInTotalSpace.sq_le_eight_mul_of_not_refutableInWidth {k w t : ℕ}
    (hk : ∀ c ∈ φ, c.width ≤ k) (hwk : 4 * k ≤ w + 1) (hw : ¬ φ.RefutableInWidth w)
    (h : φ.RefutableInTotalSpace t) : (w + 1) ^ 2 ≤ 8 * t := by
  have hnow : ∀ c ∈ φ, c.width ≠ w + 1 := fun c hc => by
    have hcw := hk c hc
    omega
  exact (DuplicatorStrategy.ofNotRefutableInWidth hnow hw).sq_le_eight_mul_totalSpace hk hwk h

end TotalSpaceLowerBounds

section PigeonholeAndTseitin

/-- **Extended pigeonhole needs linear variable space**: if `EPHP^m_n` is refutable in variable
space `s`, then `n ≤ s` (and `n + 1 ≤ s` when `1 ≤ n`). -/
theorem le_refutableInVarSpace_pigeonholeExt {m n s : ℕ}
    (h : (pigeonholeExt m n).RefutableInVarSpace s) : n ≤ s := by
  obtain _ | n := n
  · exact Nat.zero_le _
  · exact le_trans (Nat.le_succ _)
      ((pigeonholeExtStrategy m n).add_one_le_of_refutableInVarSpace h)

/-- **Extended pigeonhole needs `Ω(n²)` total space** [Bonacina][Bonacina2016]
[Galesi, Kołodziejczyk and Thapen, Corollary 3.5][GalesiKolodziejczykThapen2025]: unconditionally
`(n - 6) ^ 2 ≤ 8 * t`, and `n ^ 2 ≤ 8 * t` whenever `12 ≤ n`. -/
theorem sub_six_sq_le_eight_mul_refutableInTotalSpace_pigeonholeExt {m n t : ℕ}
    (h : (pigeonholeExt m n).RefutableInTotalSpace t) : (n - 6) ^ 2 ≤ 8 * t := by
  obtain _ | n := n
  · simp
  · simpa using (pigeonholeExtStrategy m n).sub_two_mul_sq_le_eight_mul_totalSpace
      (fun _ hc => width_le_three_of_mem_pigeonholeExt hc) h

/-- **Extended pigeonhole needs `n ^ 2 / 8` total space for `n ≥ 12`** [Bonacina][Bonacina2016]
[Galesi, Kołodziejczyk and Thapen, Corollary 3.5][GalesiKolodziejczykThapen2025]. -/
theorem sq_le_eight_mul_refutableInTotalSpace_pigeonholeExt {m n t : ℕ} (hn : 12 ≤ n)
    (h : (pigeonholeExt m n).RefutableInTotalSpace t) : n ^ 2 ≤ 8 * t := by
  obtain _ | n := n
  · omega
  · exact (pigeonholeExtStrategy m n).sq_le_eight_mul_totalSpace
      (fun _ hc => width_le_three_of_mem_pigeonholeExt hc) (by omega) h

end PigeonholeAndTseitin

end CNF

namespace Tseitin

section Multigraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {ends : E → Sym2 V} {χ : V → Bool}

/-- **Variable-space lower bound for Tseitin formulas on multigraphs**. -/
theorem minBalancedCut_le_of_refutableInVarSpace (hG : (Multigraph.toSimpleGraph ends).Connected)
    {k s : ℕ} (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k)
    (h : (CNF.tseitinFormula ends χ).RefutableInVarSpace s) :
    Multigraph.minBalancedCut ends ≤ max (s - 1) k :=
  minBalancedCut_le_of_refutableInWidth hG <| h.refutableInWidth fun _ hc =>
    (List.toFinset_card_le _).trans (CNF.length_le_of_mem_tseitinFormula hk hc)

/-- **Total-space lower bound for Tseitin formulas on multigraphs**: on a connected multigraph
with max non-loop vertex incidence `k`, `minBalancedCut ends ≤ 2 * k + Nat.sqrt (8 * t)`. -/
theorem minBalancedCut_le_of_refutableInTotalSpace (hG : (Multigraph.toSimpleGraph ends).Connected)
    {k t : ℕ} (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k)
    (h : (CNF.tseitinFormula ends χ).RefutableInTotalSpace t) :
    Multigraph.minBalancedCut ends ≤ 2 * k + Nat.sqrt (8 * t) :=
  minBalancedCut_le_of_refutableInWidth hG <| h.refutableInWidth fun _ hc =>
    (List.toFinset_card_le _).trans (CNF.length_le_of_mem_tseitinFormula hk hc)

end Multigraph

end Tseitin

namespace CNF

/-- **Expander Tseitin formulas need `Ω(n)` variable space**
[Atserias and Dalmau][AtseriasDalmau2008] [Ben-Sasson and Wigderson][BenSassonWigderson2001]: for
every `n ≥ 4392000`, there is an unsatisfiable `120`-CNF on at most `120 n` variables with at most
`2 ^ 120 · n` clauses whose resolution refutations in variable space `s` all satisfy
`n ≤ 18000 * s`. -/
theorem exists_forall_refutableInVarSpace_le :
    ∀ n ≥ 4392000, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
      ∀ s, φ.RefutableInVarSpace s → n ≤ 18000 * s := by
  intro n hn
  obtain ⟨m, hm, ends, χ, hdeg, hG, he, hlen, -, hw, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  refine ⟨m, hm, tseitinFormula ends χ, hlen, hw, hunsat, fun s hs => ?_⟩
  have he' : n ≤ 18000 * Multigraph.minBalancedCut ends := by
    exact_mod_cast (show (n : ℝ) ≤ 18000 * Multigraph.minBalancedCut ends by linarith)
  have hcut := Tseitin.minBalancedCut_le_of_refutableInVarSpace hG hdeg hs
  have hpos : 244 ≤ Multigraph.minBalancedCut ends := by omega
  omega

/-- **Expander Tseitin formulas need `Ω(n²)` total space** [Bonacina][Bonacina2016]
[Galesi, Kołodziejczyk and Thapen, Corollary 3.5][GalesiKolodziejczykThapen2025]
[Ben-Sasson and Wigderson][BenSassonWigderson2001]: for every `n ≥ 8640000`, there is an
unsatisfiable `120`-CNF on at most `120 n` variables with at most `2 ^ 120 · n` clauses whose
resolution refutations in total space `t` all satisfy `n ^ 2 ≤ 2592000000 * t`. -/
theorem exists_forall_refutableInTotalSpace_le :
    ∀ n ≥ 8640000, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
      ∀ t, φ.RefutableInTotalSpace t → n ^ 2 ≤ 2592000000 * t := by
  intro n hn
  obtain ⟨m, hm, ends, χ, hdeg, hG, he, hlen, -, hw, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  refine ⟨m, hm, tseitinFormula ends χ, hlen, hw, hunsat, fun t ht => ?_⟩
  have he' : n ≤ 18000 * Multigraph.minBalancedCut ends := by
    exact_mod_cast (show (n : ℝ) ≤ 18000 * Multigraph.minBalancedCut ends by linarith)
  have hm_ge : 480 ≤ Multigraph.minBalancedCut ends := by omega
  have hnow : ¬ (tseitinFormula ends χ).RefutableInWidth (Multigraph.minBalancedCut ends - 1) := by
    intro hw'
    have hmc := Tseitin.minBalancedCut_le_of_refutableInWidth hG hw'
    omega
  have htsq := ht.sq_le_eight_mul_of_not_refutableInWidth hw (by omega) hnow
  have hmc_eq : Multigraph.minBalancedCut ends - 1 + 1 = Multigraph.minBalancedCut ends := by
    omega
  rw [hmc_eq] at htsq
  calc n ^ 2 ≤ (18000 * Multigraph.minBalancedCut ends) ^ 2 := Nat.pow_le_pow_left he' 2
    _ = 18000 ^ 2 * (Multigraph.minBalancedCut ends) ^ 2 := by ring
    _ ≤ 18000 ^ 2 * (8 * t) := Nat.mul_le_mul_left _ htsq
    _ = 2592000000 * t := by ring

end CNF

end Cslib.Logic.PL
