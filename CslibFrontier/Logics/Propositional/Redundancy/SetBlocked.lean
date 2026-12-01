/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Redundancy.Basic
import Mathlib.Data.List.TakeDrop

/-!
# Soundness, Preprocessing Normal Form, and Projection Theorems for Set-Blocked Clauses

Soundness of resolution, unit propagation, blocked clauses (`BC`), resolution asymmetric
tautologies (`RAT`), set-blocked clauses (`SBC`), extended resolution (`ER`), and generalized
extended resolution (`GER`), together with the preprocessing normal form for `SBC⁻` and the
projection characterizations of blocked and set-blocked clauses on nontautological formulas.

Soundness holds for arbitrary clause sets `Γ : ClauseSet V` without requiring `Γ` to be
nontautological, because every total assignment already satisfies any tautological clause.
By contrast, the projection characterizations (`isBC_iff_satisfiesFormula_proj`,
`IsSBC.satisfiesFormula_proj`, `IsSBC.not_mem_of_unsat_proj`) require `IsNontautFormula Γ`.

## Main results

* `IsResProof.not_formulaSat`, `IsUnitPropProof.not_formulaSat`, `IsBCProof.not_formulaSat`,
  `IsRATProof.not_formulaSat`, `IsSBCProof.not_formulaSat`, `IsERProof.not_formulaSat`,
  `IsGERProof.not_formulaSat`: refutation soundness for resolution, unit propagation, `BC`, `RAT`,
  `SBC`, `ER`, and `GER`.
* `IsRAT.formulaSat_insert`, `IsSBC.formulaSat_insert`, `IsBC.formulaSat_insert`,
  `IsExtensionSeq.equisatisfiable`, `IsBlockedExtension.equisatisfiable`: satisfiability
  preservation for single redundancy additions and extensions.
* `wlog_sbc_preprocesses`: preprocessing normal form for `SBC⁻` — in any set-blocked clauses proof
  without new variables, all set-blocked clause additions can be moved ahead of all resolution and
  weakening steps without increasing proof size or introducing new variables.
* `isBC_iff_satisfiesFormula_proj`, `IsSBC.satisfiesFormula_proj`, `IsSBC.not_mem_of_unsat_proj`:
  projection characterizations of blocked and set-blocked clauses on nontautological formulas.

## References

* [G. S. Tseitin, *On the Complexity of Derivation in Propositional Calculus*][Tseitin1983]
* [O. Kullmann, *On a Generalization of Extended Resolution*][Kullmann1999]
* [M. Järvisalo, M. J. H. Heule, A. Biere, *Inprocessing Rules*][JarvisaloHeuleBiere2012]
* [B. Kiesl, M. Seidl, H. Tompits, A. Biere, *Local Redundancy in SAT: Generalizations of Blocked
  Clauses*][KieslSeidlTompitsBiere2018]
* [S. Buss, N. Thapen, *DRAT and Propagation Redundancy Proofs Without New
  Variables*][BussThapen2021]
* [E. Yolcu, *Lower Bounds for Set-Blocked Clauses Proofs*][Yolcu2024]
-/

public section

namespace Cslib.Logic.PL.Redundancy

open Finset

section ClauseTraces

variable {V : Type*} [DecidableEq V]

private lemma toFinset_append_singleton {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    (l ++ [a]).toFinset = insert a l.toFinset := by
  simp [Finset.union_singleton]

/-- Cumulative sequence of formulas `[Γ, insert c₁ Γ, ..., Γ ∪ cs.toFinset]`. -/
def traceOfClauses (Γ : ClauseSet V) : List (Finset (Literal V)) → List (ClauseSet V)
  | [] => [Γ]
  | c :: cs => Γ :: traceOfClauses (insert c Γ) cs

/-- A list of derived clauses `cs` is a valid `step`-derivation from `Γ`. -/
def IsClauseDerivation (step : ClauseSet V → Finset (Literal V) → Prop)
    (Γ : ClauseSet V) (cs : List (Finset (Literal V))) : Prop :=
  ∀ (i : ℕ) (hi : i < cs.length), step (Γ ∪ (cs.take i).toFinset) cs[i]

lemma isClauseDerivation_iff {step : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {cs : List (Finset (Literal V))} :
    IsClauseDerivation step Γ cs ↔
      ∀ (i : ℕ) (hi : i < cs.length), step (Γ ∪ (cs.take i).toFinset) cs[i] := Iff.rfl

@[simp] lemma traceOfClauses_length (Γ : ClauseSet V) (cs : List (Finset (Literal V))) :
    (traceOfClauses Γ cs).length = cs.length + 1 := by
  induction cs generalizing Γ with
  | nil => rfl
  | cons c cs ih => simp [traceOfClauses, ih]

lemma traceOfClauses_ne_nil (Γ : ClauseSet V) (cs : List (Finset (Literal V))) :
    traceOfClauses Γ cs ≠ [] := by
  cases cs <;> simp [traceOfClauses]

@[simp] lemma traceOfClauses_head (Γ : ClauseSet V) (cs : List (Finset (Literal V))) :
    (traceOfClauses Γ cs).head (traceOfClauses_ne_nil Γ cs) = Γ := by
  cases cs <;> rfl

lemma traceOfClauses_getLast (Γ : ClauseSet V) (cs : List (Finset (Literal V))) :
    (traceOfClauses Γ cs).getLast (traceOfClauses_ne_nil Γ cs) = Γ ∪ cs.toFinset := by
  induction cs generalizing Γ with
  | nil => simp [traceOfClauses]
  | cons c cs ih =>
    simp [traceOfClauses, List.getLast_cons (traceOfClauses_ne_nil (insert c Γ) cs),
      ih (insert c Γ), insert_union, union_insert]

lemma traceOfClauses_getElem (Γ : ClauseSet V) (cs : List (Finset (Literal V)))
    {i : ℕ} (hi : i < (traceOfClauses Γ cs).length) :
    (traceOfClauses Γ cs)[i] = Γ ∪ (cs.take i).toFinset := by
  induction cs generalizing Γ i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp [traceOfClauses]
  | cons c cs ih =>
    cases i with
    | zero => simp [traceOfClauses]
    | succ j =>
      have hj : j < (traceOfClauses (insert c Γ) cs).length := by
        simpa [traceOfClauses] using hi
      simp [traceOfClauses, ih (insert c Γ) hj, List.take_succ_cons, insert_union, union_insert]

lemma union_toFinset_take_succ (Γ : ClauseSet V) (cs : List (Finset (Literal V)))
    {i : ℕ} (hi : i < cs.length) :
    Γ ∪ (cs.take (i + 1)).toFinset = insert cs[i] (Γ ∪ (cs.take i).toFinset) := by
  rw [List.take_succ_eq_append_getElem hi, toFinset_append_singleton, union_insert]

lemma mem_traceOfClauses_iff {Γ : ClauseSet V} {cs : List (Finset (Literal V))} {Φ : ClauseSet V} :
    Φ ∈ traceOfClauses Γ cs ↔ ∃ i ≤ cs.length, Φ = Γ ∪ (cs.take i).toFinset := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, ?_, traceOfClauses_getElem Γ cs hi⟩
    rw [traceOfClauses_length] at hi
    omega
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < (traceOfClauses Γ cs).length := by rw [traceOfClauses_length]; omega
    exact ⟨i, hi', traceOfClauses_getElem Γ cs hi'⟩

lemma isClauseProof_traceOfClauses {step : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {cs : List (Finset (Literal V))}
    (hderiv : IsClauseDerivation step Γ cs)
    (hbot : (∅ : Finset (Literal V)) ∈ Γ ∪ cs.toFinset) :
    IsClauseProof step Γ (traceOfClauses Γ cs) := by
  rw [isClauseProof_iff]
  refine ⟨traceOfClauses_ne_nil Γ cs, traceOfClauses_head Γ cs,
    by rw [traceOfClauses_getLast]; exact hbot, fun i hi => ?_⟩
  have hi' : i < cs.length := by rw [traceOfClauses_length] at hi; omega
  refine ⟨cs[i], ?_, ?_⟩
  · rw [traceOfClauses_getElem Γ cs hi,
      traceOfClauses_getElem Γ cs (Nat.lt_of_succ_lt hi),
      union_toFinset_take_succ Γ cs hi']
  · rw [traceOfClauses_getElem Γ cs (Nat.lt_of_succ_lt hi)]
    exact hderiv i hi'

private lemma proofNoNewVars_traceOfClauses {Γ : ClauseSet V} {cs : List (Finset (Literal V))}
    (hvars : ∀ C ∈ cs, varsClause C ⊆ varsFormula Γ) :
    ProofNoNewVars Γ (traceOfClauses Γ cs) := by
  rw [proofNoNewVars_iff]
  intro Φ hΦ
  obtain ⟨i, -, rfl⟩ := mem_traceOfClauses_iff.mp hΦ
  rw [varsFormula_union]
  refine union_subset Subset.rfl ?_
  intro v hv
  obtain ⟨C, hC, hvC⟩ := mem_varsFormula.mp hv
  have hCcs : C ∈ cs := List.mem_of_mem_take (List.mem_toFinset.mp hC)
  exact hvars C hCcs hvC

lemma IsClauseProof.exists_trace {step : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {pf : List (ClauseSet V)} (h : IsClauseProof step Γ pf) :
    ∃ cs : List (Finset (Literal V)),
      pf = traceOfClauses Γ cs ∧
      cs.length + 1 = pf.length ∧
      IsClauseDerivation step Γ cs ∧
      (∅ : Finset (Literal V)) ∈ Γ ∪ cs.toFinset := by
  induction pf generalizing Γ with
  | nil => exact absurd rfl h.ne_nil
  | cons Φ rest ih =>
    obtain ⟨hne, hhead, hbot, hstep⟩ := isClauseProof_iff.mp h
    simp only [List.head_cons] at hhead
    subst hhead
    cases rest with
    | nil =>
      exact ⟨[], rfl, rfl, fun _ hi => by simp at hi, by simpa using hbot⟩
    | cons Ψ tail =>
      obtain ⟨C, hΨ, hCstep⟩ := hstep 0 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hΨ hCstep
      have htail : IsClauseProof step (insert C Φ) (Ψ :: tail) := by
        refine isClauseProof_iff.mpr ⟨List.cons_ne_nil _ _, by simpa using hΨ,
          by simpa [List.getLast_cons (List.cons_ne_nil Ψ tail)] using hbot, fun i hi => ?_⟩
        have hi' : i + 1 + 1 < (Φ :: Ψ :: tail).length := by simpa using hi
        simpa using hstep (i + 1) hi'
      obtain ⟨cs, htrace, hlen, hderiv, hbot'⟩ := ih htail
      refine ⟨C :: cs, by simp [traceOfClauses, htrace], by simp [hlen], ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa using hCstep
        | succ j =>
          have hj : j < cs.length := by simpa using hi
          simpa [List.take_succ_cons, List.toFinset_cons, union_insert, insert_union] using
            hderiv j hj
      · simpa [List.toFinset_cons, union_insert, insert_union] using hbot'

lemma IsClauseDerivation.nil (step : ClauseSet V → Finset (Literal V) → Prop) (Γ : ClauseSet V) :
    IsClauseDerivation step Γ [] :=
  fun _ hi => by simp at hi

lemma IsClauseDerivation.append {step : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {cs₁ cs₂ : List (Finset (Literal V))}
    (h₁ : IsClauseDerivation step Γ cs₁)
    (h₂ : IsClauseDerivation step (Γ ∪ cs₁.toFinset) cs₂) :
    IsClauseDerivation step Γ (cs₁ ++ cs₂) := by
  intro i hi
  by_cases hlt : i < cs₁.length
  · rw [List.take_append_of_le_length (Nat.le_of_lt hlt), List.getElem_append_left hlt]
    exact h₁ i hlt
  · have hge : cs₁.length ≤ i := Nat.le_of_not_lt hlt
    have hi₂ : i - cs₁.length < cs₂.length := by simp at hi; omega
    rw [List.getElem_append_right hge, List.take_append,
      List.take_of_length_le hge, List.toFinset_append, ← union_assoc]
    exact h₂ (i - cs₁.length) hi₂

lemma IsClauseDerivation.mono_axioms {step : ClauseSet V → Finset (Literal V) → Prop}
    (hmono : ∀ {Φ Ψ C}, Φ ⊆ Ψ → step Φ C → step Ψ C)
    {Γ Δ : ClauseSet V} (hsub : Γ ⊆ Δ) {cs : List (Finset (Literal V))}
    (h : IsClauseDerivation step Γ cs) : IsClauseDerivation step Δ cs :=
  fun i hi => hmono (union_subset_union_left hsub) (h i hi)

lemma IsClauseDerivation.singleton {step : ClauseSet V → Finset (Literal V) → Prop}
    {Γ : ClauseSet V} {C : Finset (Literal V)} (h : step Γ C) :
    IsClauseDerivation step Γ [C] := by
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  simpa using h

end ClauseTraces

/-! ### Soundness of all proof systems -/

section Soundness

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private lemma clause_sat_of_isTautology {D : Finset (Literal V)} (htaut : IsTautology D)
    (σ : V → Bool) : ∃ l ∈ D, σ l.1 = l.2 := by
  obtain ⟨⟨v, b⟩, hl, hln⟩ := isTautology_iff.mp htaut
  cases hσv : σ v <;> cases b
  · exact ⟨(v, false), hl, hσv⟩
  · exact ⟨(v, false), hln, hσv⟩
  · exact ⟨(v, true), hln, hσv⟩
  · exact ⟨(v, true), hl, hσv⟩

omit [DecidableEq V] in
private lemma var_ne_of_ne_of_ne_negate {l p : Literal V}
    (hne : l ≠ p) (hnen : l ≠ p.negate) : l.1 ≠ p.1 := by
  rcases l with ⟨v, b⟩
  rcases p with ⟨v', b'⟩
  rintro rfl
  cases b <;> cases b' <;> simp_all [Std.Sat.Literal.negate]

private lemma not_mem_varsClause_of_not_mem {L : Finset (Literal V)} {l : Literal V}
    (hl : l ∉ L) (hln : l.negate ∉ L) : l.1 ∉ varsClause L := by
  intro hv
  obtain ⟨b, hb⟩ := mem_varsClause.mp hv
  rcases l with ⟨v, b'⟩
  cases b <;> cases b' <;> simp_all [Std.Sat.Literal.negate]

private lemma clause_sat_of_isResolvent {σ : V → Bool} {D₁ D₂ R : Finset (Literal V)} {x : V}
    (hR : IsResolvent D₁ D₂ R x)
    (h₁ : ∃ l ∈ D₁, σ l.1 = l.2) (h₂ : ∃ l ∈ D₂, σ l.1 = l.2) :
    ∃ l ∈ R, σ l.1 = l.2 := by
  obtain ⟨-, -, -, rfl⟩ := isResolvent_iff.mp hR
  cases hx : σ x
  · obtain ⟨l, hl, hsat⟩ := h₁
    refine ⟨l, mem_union_left _ (mem_erase.mpr ⟨?_, hl⟩), hsat⟩
    rintro rfl
    simp [hx] at hsat
  · obtain ⟨l, hl, hsat⟩ := h₂
    refine ⟨l, mem_union_right _ (mem_erase.mpr ⟨?_, hl⟩), hsat⟩
    rintro rfl
    simp [hx] at hsat

lemma IsResStep.sat_insert {Φ : ClauseSet V} {C : Finset (Literal V)} (h : IsResStep Φ C)
    {σ : V → Bool} (hσ : Φ.Sat σ) : (insert C Φ).Sat σ := by
  intro D hD
  rcases mem_insert.mp hD with rfl | hDΦ
  · rcases isResStep_iff.mp h with ⟨D₁, hD₁, D₂, hD₂, x, hR⟩ | ⟨E, hE, hW⟩
    · exact clause_sat_of_isResolvent hR (hσ D₁ hD₁) (hσ D₂ hD₂)
    · obtain ⟨hsub, -⟩ := isWeakening_iff.mp hW
      obtain ⟨l, hl, hsat⟩ := hσ E hE
      exact ⟨l, hsub hl, hsat⟩
  · exact hσ D hDΦ

lemma IsUnitResStep.to_isResStep {Φ : ClauseSet V} {C : Finset (Literal V)}
    (h : IsUnitResStep Φ C) : IsResStep Φ C := by
  rw [isResStep_iff]
  rcases isUnitResStep_iff.mp h with ⟨D₁, hD₁, D₂, hD₂, x, -, hR⟩ | hW
  · exact Or.inl ⟨D₁, hD₁, D₂, hD₂, x, hR⟩
  · exact Or.inr hW

private lemma clauseDerivation_invariant
    {step : ClauseSet V → Finset (Literal V) → Prop} {P : ClauseSet V → Prop}
    {Γ : ClauseSet V} {cs : List (Finset (Literal V))}
    (hderiv : IsClauseDerivation step Γ cs)
    (h0 : P Γ)
    (hstep : ∀ Φ C, step Φ C → P Φ → P (insert C Φ)) :
    P (Γ ∪ cs.toFinset) := by
  have hall : ∀ k ≤ cs.length, P (Γ ∪ (cs.take k).toFinset) := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      have hlt : k < cs.length := Nat.lt_of_succ_le hk
      have hnext := hstep _ _ (hderiv k hlt) (ih (Nat.le_of_lt hlt))
      rwa [(union_toFinset_take_succ Γ cs hlt).symm] at hnext
  simpa [List.take_length] using hall cs.length le_rfl

lemma IsClauseProof.not_formulaSat_of_step {step : ClauseSet V → Finset (Literal V) → Prop}
    (hsound : ∀ Φ C, step Φ C → ClauseSet.Satisfiable Φ → ClauseSet.Satisfiable (insert C Φ))
    {Γ : ClauseSet V} {pf : List (ClauseSet V)} (hpf : IsClauseProof step Γ pf) :
    ¬ ClauseSet.Satisfiable Γ := by
  obtain ⟨cs, rfl, -, hderiv, hbot⟩ := hpf.exists_trace
  intro hsat
  obtain ⟨σ, hσ⟩ := clauseDerivation_invariant hderiv hsat hsound
  obtain ⟨l, hl, -⟩ := hσ ∅ hbot
  simp at hl

/-- Soundness of resolution proofs. -/
theorem IsResProof.not_formulaSat {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsResProof Γ pf) : ¬ ClauseSet.Satisfiable Γ :=
  (isResProof_iff.mp hpf).not_formulaSat_of_step fun _ _ h hsat => by
    obtain ⟨σ, hσ⟩ := hsat
    exact ⟨σ, h.sat_insert hσ⟩

/-- Soundness of unit propagation proofs. -/
theorem IsUnitPropProof.not_formulaSat {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsUnitPropProof Γ pf) : ¬ ClauseSet.Satisfiable Γ :=
  (isResProof_iff.mpr ((isUnitPropProof_iff.mp hpf).mono_step
    fun _ _ => IsUnitResStep.to_isResStep)).not_formulaSat

/-- Soundness of unit propagation derivations `Γ ⊢₁ L`. -/
lemma UnitPropDerives.sat_of_sat {Γ : ClauseSet V} {L : Finset (Literal V)}
    (h : UnitPropDerives Γ L) {σ : V → Bool} (hσ : Γ.Sat σ) :
    ∃ l ∈ L, σ l.1 = l.2 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨pf, hpf⟩ := unitPropDerives_iff.mp h
  refine hpf.not_formulaSat (⟨σ, fun D hD => ?_⟩)
  rcases mem_union.mp hD with hDΓ | hDL
  · exact hσ D hDΓ
  · obtain ⟨l, hlL, rfl⟩ := mem_image.mp hDL
    refine ⟨l.negate, mem_singleton_self _, ?_⟩
    have hne := hnone l hlL
    rcases l with ⟨v, b⟩
    simp only [Std.Sat.Literal.negate] at hne ⊢
    cases hσv : σ v <;> cases b <;> simp_all

/-- Soundness of adding a RAT clause. -/
lemma IsRAT.formulaSat_insert {Γ : ClauseSet V} {C : Finset (Literal V)} {p : Literal V}
    (hRAT : IsRAT C p Γ) (hsat : ClauseSet.Satisfiable Γ) :
    ClauseSet.Satisfiable (insert C Γ) := by
  obtain ⟨-, hpC, hrat⟩ := isRAT_iff.mp hRAT
  obtain ⟨σ, hσ⟩ := hsat
  by_cases hσC : ∃ l ∈ C, σ l.1 = l.2
  · exact ⟨σ, fun D hD => (mem_insert.mp hD).elim (fun h => h ▸ hσC) (hσ D)⟩
  · push Not at hσC
    let σ' : V → Bool := Function.update σ p.1 p.2
    refine ⟨σ', fun D hD => ?_⟩
    rcases mem_insert.mp hD with rfl | hDΓ
    · exact ⟨p, hpC, by simp [σ']⟩
    · by_cases hDtaut : IsTautology D
      · exact clause_sat_of_isTautology hDtaut σ'
      · by_cases hnp : p.negate ∈ D
        · obtain ⟨l, hlU, hsatl⟩ := (hrat D hDΓ hnp).sat_of_sat hσ
          rcases mem_union.mp hlU with hlC' | hlD'
          · exact absurd hsatl (hσC l (mem_of_mem_erase hlC'))
          · have hlD : l ∈ D := mem_of_mem_erase hlD'
            have hne_var : l.1 ≠ p.1 := var_ne_of_ne_of_ne_negate
              (fun hlp => hDtaut (isTautology_iff.mpr ⟨p, hlp ▸ hlD, hnp⟩))
              (mem_erase.mp hlD').1
            exact ⟨l, hlD, by simpa [σ', Function.update_of_ne hne_var] using hsatl⟩
        · obtain ⟨l, hlD, hsatl⟩ := hσ D hDΓ
          have hne_var : l.1 ≠ p.1 := var_ne_of_ne_of_ne_negate
            (fun hlp => hσC p hpC (hlp ▸ hsatl))
            (fun hlnp => hnp (hlnp ▸ hlD))
          exact ⟨l, hlD, by simpa [σ', Function.update_of_ne hne_var] using hsatl⟩

/-- Soundness of adding an SBC clause. -/
lemma IsSBC.formulaSat_insert {Γ : ClauseSet V} {C L : Finset (Literal V)}
    (hSBC : IsSBC C L Γ) (hsat : ClauseSet.Satisfiable Γ) :
    ClauseSet.Satisfiable (insert C Γ) := by
  obtain ⟨hCnt, ⟨l₀, hl₀⟩, hLC, hblock⟩ := isSBC_iff.mp hSBC
  obtain ⟨σ, hσ⟩ := hsat
  by_cases hσC : ∃ l ∈ C, σ l.1 = l.2
  · exact ⟨σ, fun D hD => (mem_insert.mp hD).elim (fun h => h ▸ hσC) (hσ D)⟩
  · push Not at hσC
    let σ' : V → Bool := fun v => (assignOfLitSet L v).getD (σ v)
    have hσ'L : ∀ l ∈ L, σ' l.1 = l.2 := by
      intro l hl
      have hsatL : assignOfLitSet L l.1 = some l.2 :=
        satisfiesLit_iff.mp ((satisfiesLit_assignOfLitSet_iff (hCnt.subset hLC)).mpr hl)
      simp [σ', hsatL]
    have hσ'_other : ∀ v, v ∉ varsClause L → σ' v = σ v := by
      intro v hv
      simp [σ', assignOfLitSet_eq_none hv]
    refine ⟨σ', fun D hD => ?_⟩
    rcases mem_insert.mp hD with rfl | hDΓ
    · exact ⟨l₀, hLC hl₀, hσ'L l₀ hl₀⟩
    · by_cases hDtaut : IsTautology D
      · exact clause_sat_of_isTautology hDtaut σ'
      · have hDnt : IsNontaut D :=
          isNontaut_iff.mpr fun l hl hln => hDtaut (isTautology_iff.mpr ⟨l, hl, hln⟩)
        by_cases hDL : ¬ Disjoint D L
        · rw [Finset.not_disjoint_iff] at hDL
          obtain ⟨l, hlD, hlL⟩ := hDL
          exact ⟨l, hlD, hσ'L l hlL⟩
        · push Not at hDL
          by_cases hDnL : (D ∩ negLitSet L).Nonempty
          · have htaut := hblock D hDΓ hDnL hDL
            rw [isTautology_union_iff (hCnt.subset sdiff_subset)
              (hDnt.subset sdiff_subset)] at htaut
            obtain ⟨l, hlCL, hlnDnL⟩ := htaut
            have hlC : l ∈ C := (mem_sdiff.mp hlCL).1
            have hlnD : l.negate ∈ D := (mem_sdiff.mp hlnDnL).1
            have hv_not_L : l.negate.1 ∉ varsClause L :=
              not_mem_varsClause_of_not_mem (Finset.disjoint_left.mp hDL hlnD)
                (by simpa [negate_negate] using (mem_sdiff.mp hlCL).2)
            refine ⟨l.negate, hlnD, ?_⟩
            rw [hσ'_other _ hv_not_L]
            have hσl := hσC l hlC
            rcases l with ⟨v, b⟩
            simp only [Std.Sat.Literal.negate] at hσl ⊢
            cases hσv : σ v <;> cases b <;> simp_all
          · rw [Finset.not_nonempty_iff_eq_empty] at hDnL
            obtain ⟨l, hlD, hsatl⟩ := hσ D hDΓ
            have hl_not_nL : l.negate ∉ L := fun h => by
              have hmem : l ∈ D ∩ negLitSet L := mem_inter.mpr ⟨hlD, mem_negLitSet.mpr h⟩
              rw [hDnL] at hmem
              simp at hmem
            have hv_not_L : l.1 ∉ varsClause L :=
              not_mem_varsClause_of_not_mem (Finset.disjoint_left.mp hDL hlD) hl_not_nL
            exact ⟨l, hlD, by rw [hσ'_other _ hv_not_L]; exact hsatl⟩

/-- Soundness of adding a blocked clause, derived from SBC soundness for `{p}`. -/
lemma IsBC.formulaSat_insert {Γ : ClauseSet V} {C : Finset (Literal V)} {p : Literal V}
    (hBC : IsBC C p Γ) (hsat : ClauseSet.Satisfiable Γ) :
    ClauseSet.Satisfiable (insert C Γ) :=
  hBC.isSBC.formulaSat_insert hsat

/-- Soundness of `BC` proofs. -/
theorem IsBCProof.not_formulaSat {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsBCProof Γ pf) : ¬ ClauseSet.Satisfiable Γ :=
  (isBCProof_iff.mp hpf).not_formulaSat_of_step fun _ _ h hsat =>
    (isBCStep_iff.mp h).elim
      (fun hr => let ⟨σ, hσ⟩ := hsat; ⟨σ, hr.sat_insert hσ⟩)
      fun hbc => let ⟨_, h⟩ := isBlockedClause_iff.mp hbc; h.formulaSat_insert hsat

/-- Soundness of `RAT` proofs. -/
theorem IsRATProof.not_formulaSat {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsRATProof Γ pf) : ¬ ClauseSet.Satisfiable Γ :=
  (isRATProof_iff.mp hpf).not_formulaSat_of_step fun _ _ h hsat =>
    (isRATStep_iff.mp h).elim
      (fun hr => let ⟨σ, hσ⟩ := hsat; ⟨σ, hr.sat_insert hσ⟩)
      fun hrat => let ⟨_, h⟩ := isRATClause_iff.mp hrat; h.formulaSat_insert hsat

/-- Soundness of `SBC` proofs. -/
theorem IsSBCProof.not_formulaSat {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsSBCProof Γ pf) : ¬ ClauseSet.Satisfiable Γ :=
  (isSBCProof_iff.mp hpf).not_formulaSat_of_step fun _ _ h hsat =>
    (isSBCStep_iff.mp h).elim
      (fun hr => let ⟨σ, hσ⟩ := hsat; ⟨σ, hr.sat_insert hσ⟩)
      fun hsbc => let ⟨_, h⟩ := isSBCClause_iff.mp hsbc; h.formulaSat_insert hsat

/-- Extension clauses preserve satisfiability. -/
lemma IsExtensionSeq.equisatisfiable {Γ Λ : ClauseSet V}
    {steps : List (ExtensionStep V)} (hext : IsExtensionSeq Γ steps Λ) :
    Equisatisfiable Γ (Γ ∪ Λ) := by
  induction hext with
  | nil =>
    rw [union_empty]
    exact equisatisfiable_refl _
  | @cons Λ steps step _ hfresh hxp hxq _ ih =>
    rcases step with ⟨x, p, q⟩
    dsimp only at hfresh hxp hxq ⊢
    rw [equisatisfiable_iff] at ih ⊢
    constructor
    · intro hsat
      obtain ⟨σ, hσ⟩ := ih.mp hsat
      let bval : Bool := (σ p.1 == p.2) && (σ q.1 == q.2)
      refine ⟨Function.update σ x bval, fun D hD => ?_⟩
      rw [← union_assoc] at hD
      rcases mem_union.mp hD with hDold | hDnew
      · obtain ⟨l, hlD, hsatl⟩ := hσ D hDold
        have hne : l.1 ≠ x := fun h =>
          hfresh (mem_varsFormula.mpr ⟨D, hDold, mem_varsClause.mpr ⟨l.2, h ▸ hlD⟩⟩)
        exact ⟨l, hlD, by simpa [Function.update_of_ne hne] using hsatl⟩
      · rw [mem_extensionClauses] at hDnew
        have hσp : Function.update σ x bval p.1 = σ p.1 := Function.update_of_ne hxp.symm _ _
        have hσq : Function.update σ x bval q.1 = σ q.1 := Function.update_of_ne hxq.symm _ _
        rcases hDnew with rfl | rfl | rfl
        · by_cases hp : σ p.1 = p.2
          · exact ⟨p, by simp, by simp [hσp, hp]⟩
          · refine ⟨(x, false), by simp, ?_⟩
            simp [bval, hp]
        · by_cases hq : σ q.1 = q.2
          · exact ⟨q, by simp, by simp [hσq, hq]⟩
          · refine ⟨(x, false), by simp, ?_⟩
            simp [bval, hq]
        · by_cases hpq' : σ p.1 = p.2 ∧ σ q.1 = q.2
          · refine ⟨(x, true), by simp, ?_⟩
            simp [bval, hpq'.1, hpq'.2]
          · by_cases hp : σ p.1 = p.2
            · have hq : σ q.1 ≠ q.2 := fun h => hpq' ⟨hp, h⟩
              refine ⟨q.negate, by simp, ?_⟩
              rcases q with ⟨vq, bq⟩
              simp only [Std.Sat.Literal.negate] at hσq hq ⊢
              rw [hσq]
              cases hσv : σ vq <;> cases bq <;> simp_all
            · refine ⟨p.negate, by simp, ?_⟩
              rcases p with ⟨vp, bp⟩
              simp only [Std.Sat.Literal.negate] at hσp hp ⊢
              rw [hσp]
              cases hσv : σ vp <;> cases bp <;> simp_all
    · intro hsat
      obtain ⟨σ, hσ⟩ := hsat
      exact ⟨σ, fun D hD => hσ D (mem_union_left _ hD)⟩

/-- Soundness of extended resolution (`ER`). -/
theorem IsERProof.not_formulaSat {Γ Λ : ClauseSet V} {pf : List (ClauseSet V)}
    (h : IsERProof Γ Λ pf) : ¬ ClauseSet.Satisfiable Γ := by
  obtain ⟨hext, hres⟩ := isERProof_iff.mp h
  obtain ⟨steps, hseq⟩ := isExtension_iff.mp hext
  intro hsat
  exact hres.not_formulaSat ((equisatisfiable_iff.mp hseq.equisatisfiable).mp hsat)

/-- Blocked extensions preserve satisfiability. -/
lemma IsBlockedExtension.equisatisfiable {Γ Λ : ClauseSet V}
    (hbe : IsBlockedExtension Γ Λ) : Equisatisfiable Γ (Γ ∪ Λ) := by
  obtain ⟨Γ', hΓ'Γ, cs, -, hcs_set, hblock⟩ := isBlockedExtension_iff.mp hbe
  rw [equisatisfiable_iff]
  constructor
  · intro hsat
    obtain ⟨σ, hσ⟩ := hsat
    have hsat' : ClauseSet.Satisfiable Γ' := ⟨σ, fun D hD => hσ D (hΓ'Γ hD)⟩
    have hfinal := clauseDerivation_invariant
      (step := fun Φ C => IsBlockedClause C Φ) (P := ClauseSet.Satisfiable) hblock hsat'
      fun _ _ hbl hs => let ⟨_, hbc⟩ := isBlockedClause_iff.mp hbl; hbc.formulaSat_insert hs
    rwa [hcs_set, Finset.union_comm Λ (Γ \ Γ'), ← Finset.union_assoc,
      Finset.union_sdiff_of_subset hΓ'Γ] at hfinal
  · intro hsat
    obtain ⟨σ, hσ⟩ := hsat
    exact ⟨σ, fun D hD => hσ D (mem_union_left _ hD)⟩

/-- Soundness of generalized extended resolution (`GER`). -/
theorem IsGERProof.not_formulaSat {Γ Λ : ClauseSet V}
    {pf : List (ClauseSet V)} (h : IsGERProof Γ Λ pf) : ¬ ClauseSet.Satisfiable Γ := by
  obtain ⟨hbe, hres⟩ := isGERProof_iff.mp h
  intro hsat
  exact hres.not_formulaSat ((equisatisfiable_iff.mp hbe.equisatisfiable).mp hsat)

lemma sizeRes_eq_top_of_sat {Γ : ClauseSet V} (hsat : ClauseSet.Satisfiable Γ) : sizeRes Γ = ⊤ :=
  sizeRes_eq_top_of_not_exists fun ⟨_, hpf⟩ => hpf.not_formulaSat hsat

lemma sizeSBCNoNew_eq_top_of_sat {Γ : ClauseSet V}
    (hsat : ClauseSet.Satisfiable Γ) : sizeSBCNoNew Γ = ⊤ :=
  sizeSBCNoNew_eq_top_of_not_exists fun ⟨_, hpf⟩ =>
    (isSBCNoNewVarProof_iff.mp hpf).1.not_formulaSat hsat

end Soundness

/-! ### Preprocessing normal form for `SBC⁻` -/

section SBCPreprocessing

variable {V : Type*} [DecidableEq V]

/-- Preprocessing normal form for `SBC⁻` proofs:
In any `SBC⁻` proof of `Γ` of size `N`, all set-blocked clause additions can be moved before all
resolution and weakening steps without increasing the size or introducing new variables. -/
theorem wlog_sbc_preprocesses {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsSBCNoNewVarProof Γ pf) :
    ∃ (sbcCs : List (Finset (Literal V))) (pfRes : List (ClauseSet V)),
      IsClauseDerivation (fun Φ C => IsSBCClause C Φ) Γ sbcCs ∧
      (∀ C ∈ sbcCs, varsClause C ⊆ varsFormula Γ) ∧
      IsResProof (Γ ∪ sbcCs.toFinset) pfRes ∧
      ProofNoNewVars Γ pfRes ∧
      sbcCs.length + pfRes.length = pf.length := by
  classical
  obtain ⟨hproof, hnovars⟩ := isSBCNoNewVarProof_iff.mp hpf
  obtain ⟨cs, rfl, hlen, hderiv, hbot⟩ := (isSBCProof_iff.mp hproof).exists_trace
  have hcs_vars : ∀ C ∈ cs, varsClause C ⊆ varsFormula Γ := by
    intro C hC
    have hΦmem : Γ ∪ cs.toFinset ∈ traceOfClauses Γ cs :=
      mem_traceOfClauses_iff.mpr ⟨cs.length, le_rfl, by simp⟩
    intro v hv
    exact proofNoNewVars_iff.mp hnovars _ hΦmem
      (mem_varsFormula.mpr ⟨C, mem_union_right _ (List.mem_toFinset.mpr hC), hv⟩)
  have hpart : ∀ k (hk : k ≤ cs.length),
      ∃ (sbcCs resCs : List (Finset (Literal V))),
        sbcCs.length + resCs.length = k ∧
        sbcCs.toFinset ∪ resCs.toFinset = (cs.take k).toFinset ∧
        IsClauseDerivation (fun Φ C => IsSBCClause C Φ) Γ sbcCs ∧
        IsClauseDerivation IsResStep (Γ ∪ sbcCs.toFinset) resCs := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], [], rfl, by simp, IsClauseDerivation.nil _ _, IsClauseDerivation.nil _ _⟩
    | succ k ih =>
      intro hk
      have hlt : k < cs.length := Nat.lt_of_succ_le hk
      obtain ⟨sbcCs, resCs, hsum, hunion, hsbc, hres⟩ := ih (Nat.le_of_lt hlt)
      have hstepk := isSBCStep_iff.mp (hderiv k hlt)
      have htake_eq : (cs.take (k + 1)).toFinset = insert cs[k] (cs.take k).toFinset := by
        rw [List.take_succ_eq_append_getElem hlt, toFinset_append_singleton]
      by_cases hresk : IsResStep (Γ ∪ (cs.take k).toFinset) cs[k]
      · refine ⟨sbcCs, resCs ++ [cs[k]], by simp; omega, ?_, hsbc, ?_⟩
        · rw [toFinset_append_singleton, union_insert, hunion, htake_eq]
        · refine hres.append (IsClauseDerivation.singleton ?_)
          have hsub : Γ ∪ (cs.take k).toFinset ⊆ (Γ ∪ sbcCs.toFinset) ∪ resCs.toFinset := by
            rw [← hunion, union_assoc]
          exact hresk.mono hsub
      · have hsbck : IsSBCClause cs[k] (Γ ∪ (cs.take k).toFinset) :=
          hstepk.resolve_left hresk
        have hsub_sbc : Γ ∪ sbcCs.toFinset ⊆ Γ ∪ (cs.take k).toFinset :=
          union_subset_union_right (hunion ▸ subset_union_left)
        have hsbck' : IsSBCClause cs[k] (Γ ∪ sbcCs.toFinset) := hsbck.anti hsub_sbc
        refine ⟨sbcCs ++ [cs[k]], resCs, by simp; omega, ?_,
          hsbc.append (IsClauseDerivation.singleton hsbck'), ?_⟩
        · rw [toFinset_append_singleton, insert_union, hunion, htake_eq]
        · exact hres.mono_axioms (fun hsub h => h.mono hsub)
            (union_subset_union_right (by intro D hD; simp [hD]))
  obtain ⟨sbcCs, resCs, hsum, hunion, hsbc, hres⟩ := hpart cs.length le_rfl
  rw [List.take_length] at hunion
  have hsbc_vars : ∀ C ∈ sbcCs, varsClause C ⊆ varsFormula Γ := fun C hC =>
    hcs_vars C (List.mem_toFinset.mp (hunion ▸ mem_union_left _ (List.mem_toFinset.mpr hC)))
  have hres_vars : ∀ C ∈ resCs, varsClause C ⊆ varsFormula Γ := fun C hC =>
    hcs_vars C (List.mem_toFinset.mp (hunion ▸ mem_union_right _ (List.mem_toFinset.mpr hC)))
  have hbot' : (∅ : Finset (Literal V)) ∈ (Γ ∪ sbcCs.toFinset) ∪ resCs.toFinset := by
    rw [union_assoc, hunion]
    exact hbot
  have hvars_Γsbc : varsFormula (Γ ∪ sbcCs.toFinset) ⊆ varsFormula Γ := by
    rw [varsFormula_union]
    refine union_subset Subset.rfl ?_
    intro v hv
    obtain ⟨C, hC, hvC⟩ := mem_varsFormula.mp hv
    exact hsbc_vars C (List.mem_toFinset.mp hC) hvC
  refine ⟨sbcCs, traceOfClauses (Γ ∪ sbcCs.toFinset) resCs, hsbc, hsbc_vars,
    isResProof_iff.mpr (isClauseProof_traceOfClauses hres hbot'), ?_, ?_⟩
  · rw [proofNoNewVars_iff]
    intro Φ hΦ
    have h1 := proofNoNewVars_iff.mp (proofNoNewVars_traceOfClauses (Γ := Γ ∪ sbcCs.toFinset)
      (cs := resCs) (fun C hC => (hres_vars C hC).trans (varsFormula_mono subset_union_left)))
      Φ hΦ
    exact h1.trans hvars_Γsbc
  · rw [traceOfClauses_length, traceOfClauses_length]
    omega

end SBCPreprocessing

/-! ### Projection characterizations -/

section ProjectionLemmas

variable {V : Type*} [DecidableEq V]

/-- Projection characterization of blocked clauses:
A clause `C = p ⊔ C'` is a blocked clause for `p` with respect to a nontautological formula `Γ`
if and only if the assignment `¬C'` satisfies `proj_{¬p}(Γ)`. -/
theorem isBC_iff_satisfiesFormula_proj {Γ : ClauseSet V} (hΓ : IsNontautFormula Γ)
    {C : Finset (Literal V)} (hC : IsNontaut C) {p : Literal V} (hp : p ∈ C) :
    IsBC C p Γ ↔ SatisfiesFormula (negAssign (C.erase p)) (proj p.negate Γ) := by
  have hC' : IsNontaut (C.erase p) := hC.subset (erase_subset p C)
  rw [isBC_iff, satisfiesFormula_iff]
  constructor
  · rintro ⟨-, -, hblock⟩ D' hD'
    obtain ⟨D, hDΓ, hnpD, rfl⟩ := mem_proj.mp hD'
    have htaut := hblock D hDΓ hnpD
    rw [isTautology_union_iff hC'
      ((isNontautFormula_iff.mp hΓ D hDΓ).subset (erase_subset _ _))] at htaut
    obtain ⟨l, hlC', hlnD'⟩ := htaut
    exact satisfiesClause_iff.mpr ⟨l.negate, hlnD',
      (satisfiesLit_negAssign_iff hC').mpr (by simpa [negate_negate] using hlC')⟩
  · intro hsat
    refine ⟨hC, hp, fun D hDΓ hnpD => ?_⟩
    have hD'mem : D.erase p.negate ∈ proj p.negate Γ := mem_proj.mpr ⟨D, hDΓ, hnpD, rfl⟩
    obtain ⟨l, hlD', hlsat⟩ := satisfiesClause_iff.mp (hsat _ hD'mem)
    have hlnC' : l.negate ∈ C.erase p := (satisfiesLit_negAssign_iff hC').mp hlsat
    rw [isTautology_union_iff hC'
      ((isNontautFormula_iff.mp hΓ D hDΓ).subset (erase_subset _ _))]
    exact ⟨l.negate, hlnC', by simpa [negate_negate] using hlD'⟩

/-- Projection satisfaction property of set-blocked clauses:
If a clause `C = L ⊔ C'` is a set-blocked clause for `L` with respect to a nontautological formula
`Γ`, then for every `p ∈ L`, the assignment `L ∪ ¬C'` satisfies `proj_{¬p}(Γ)`. -/
theorem IsSBC.satisfiesFormula_proj {Γ : ClauseSet V} (hΓ : IsNontautFormula Γ)
    {C L : Finset (Literal V)} (hSBC : IsSBC C L Γ) {p : Literal V} (hp : p ∈ L) :
    SatisfiesFormula (sbcAssign L (C \ L)) (proj p.negate Γ) := by
  obtain ⟨hCnt, -, hLC, hblock⟩ := isSBC_iff.mp hSBC
  rw [satisfiesFormula_iff]
  intro D' hD'
  obtain ⟨D, hDΓ, hnpD, rfl⟩ := mem_proj.mp hD'
  have hDnL : (D ∩ negLitSet L).Nonempty :=
    ⟨p.negate, mem_inter.mpr ⟨hnpD, mem_negLitSet.mpr (by simpa [negate_negate] using hp)⟩⟩
  by_cases hDL : Disjoint D L
  · have htaut := hblock D hDΓ hDnL hDL
    rw [isTautology_union_iff (hCnt.subset sdiff_subset)
      ((isNontautFormula_iff.mp hΓ D hDΓ).subset sdiff_subset)] at htaut
    obtain ⟨l, hlCL, hlnDnL⟩ := htaut
    have hlnD : l.negate ∈ D := (mem_sdiff.mp hlnDnL).1
    have hln_ne : l.negate ≠ p.negate := by
      intro heq
      have hnp_in : p.negate ∈ negLitSet L :=
        mem_negLitSet.mpr (by simpa [negate_negate] using hp)
      exact (mem_sdiff.mp hlnDnL).2 (heq ▸ hnp_in)
    refine satisfiesClause_iff.mpr ⟨l.negate, mem_erase.mpr ⟨hln_ne, hlnD⟩, ?_⟩
    rw [satisfiesLit_sbcAssign_iff hCnt hLC]
    exact Or.inr (by simpa [negate_negate] using hlCL)
  · rw [Finset.not_disjoint_iff] at hDL
    obtain ⟨q, hqD, hqL⟩ := hDL
    have hq_ne : q ≠ p.negate := by
      intro heq
      exact (isNontaut_iff.mp hCnt) p (hLC hp) (heq ▸ hLC hqL)
    refine satisfiesClause_iff.mpr ⟨q, mem_erase.mpr ⟨hq_ne, hqD⟩, ?_⟩
    rw [satisfiesLit_sbcAssign_iff hCnt hLC]
    exact Or.inl hqL

/-- Unsatisfiable-projection exclusion for set-blocked clauses: if `proj_{p}(Γ)` is unsatisfiable,
then no clause is set-blocked for any set `L` containing `¬p` with respect to `Γ`. -/
lemma IsSBC.not_mem_of_unsat_proj {Γ : ClauseSet V} (hΓ : IsNontautFormula Γ)
    {C L : Finset (Literal V)} (hSBC : IsSBC C L Γ) {p : Literal V}
    (hunsat : ¬ ClauseSet.Satisfiable (proj p Γ)) : p.negate ∉ L := by
  intro hnpL
  have hsat := hSBC.satisfiesFormula_proj hΓ hnpL
  rw [negate_negate] at hsat
  exact hunsat (formulaSat_iff_exists_partialAssign.mpr ⟨_, hsat⟩)

end ProjectionLemmas

end Cslib.Logic.PL.Redundancy
