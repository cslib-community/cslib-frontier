/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Redundancy.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop

/-!
# Soundness, Preprocessing Normal Form, and Projection Theorems for Set-Blocked Clauses

Soundness of resolution, unit propagation, blocked clauses (`BC`), resolution asymmetric
tautologies (`RAT`), set-blocked clauses (`SBC`), extended resolution (`ER`), and generalized
extended resolution (`GER`), together with two structural theorems on redundancy proof systems:

* **Preprocessing normal form for `SBC⁻`** (`wlog_sbc_preprocesses`, `wlog_sbc_preprocesses_proof`):
  in any set-blocked clauses proof without new variables, all set-blocked clause additions may be
  moved ahead of all resolution and weakening steps without increasing proof size or introducing
  new variables.
* **Projection characterizations** (`isBC_iff_satisfiesFormula_proj`, `IsSBC.satisfiesFormula_proj`,
  `IsSBC.not_mem_of_unsat_proj`): a nontautological clause `C` containing `p` is blocked for `p`
  with respect to `Γ` iff `¬(C \ {p})` satisfies `proj_{¬p}(Γ)`; if `C` is set-blocked for
  `L ⊆ C` with respect to `Γ`, then `L ∪ ¬(C \ L)` satisfies `proj_{¬p}(Γ)` for every `p ∈ L`,
  so no literal whose negation has an unsatisfiable projection can belong to `L`.
-/

public section

namespace Cslib.Logics.Propositional.Redundancy

open Cslib.Logic.PL Finset

section ClauseTraces

variable {V : Type*} [DecidableEq V]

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
    simp only [traceOfClauses, List.getLast_cons (traceOfClauses_ne_nil (insert c Γ) cs),
      ih (insert c Γ), List.toFinset_cons]
    ext D
    simp only [mem_union, mem_insert]
    tauto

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
      simp only [traceOfClauses, List.getElem_cons_succ, ih (insert c Γ) hj, List.take_succ_cons,
        List.toFinset_cons]
      ext D
      simp only [mem_union, mem_insert]
      tauto

lemma union_toFinset_take_succ (Γ : ClauseSet V) (cs : List (Finset (Literal V)))
    {i : ℕ} (hi : i < cs.length) :
    Γ ∪ (cs.take (i + 1)).toFinset = insert cs[i] (Γ ∪ (cs.take i).toFinset) := by
  rw [List.take_succ_eq_append_getElem hi, List.toFinset_append, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq]
  ext D
  simp only [mem_union, mem_insert, mem_singleton]
  tauto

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

lemma proofNoNewVars_traceOfClauses {Γ : ClauseSet V} {cs : List (Finset (Literal V))}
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
  obtain ⟨hne, hhead, hbot, hstep⟩ := isClauseProof_iff.mp h
  have hchain : ∀ k (hk : k < pf.length),
      ∃ cs : List (Finset (Literal V)),
        cs.length = k ∧
        (∀ j (hj : j ≤ k), pf[j]'(Nat.lt_of_le_of_lt hj hk) = Γ ∪ (cs.take j).toFinset) ∧
        IsClauseDerivation step Γ cs := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨[], rfl, fun j hj => ?_, fun i hi => by simp at hi⟩
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      simpa [List.head_eq_getElem_zero] using hhead
    | succ k ih =>
      intro hk
      obtain ⟨cs, hlen, hpf, hderiv⟩ := ih (Nat.lt_of_succ_lt hk)
      obtain ⟨C, hCeq, hCstep⟩ := hstep k hk
      refine ⟨cs ++ [C], by simp [hlen], fun j hj => ?_, fun i hi => ?_⟩
      · rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · rw [hCeq, hpf k le_rfl]
          have htake1 : (cs ++ [C]).take (k + 1) = cs ++ [C] := by
            rw [List.take_of_length_le]; simp [hlen]
          have htake0 : cs.take k = cs := by rw [List.take_of_length_le]; omega
          rw [htake1, htake0, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq]
          ext D
          simp only [mem_insert, mem_union, mem_singleton]
          tauto
        · have hj' : j ≤ k := Nat.lt_succ_iff.mp hlt
          rw [hpf j hj', List.take_append_of_le_length (by omega)]
      · have hi' : i < k + 1 := by simp [hlen] at hi; omega
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi') with hlt | heqi
        · have hlt' : i < cs.length := by omega
          rw [List.take_append_of_le_length (by omega), List.getElem_append_left hlt']
          exact hderiv i hlt'
        · subst heqi
          have htake : (cs ++ [C]).take i = cs := by
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          have hget : (cs ++ [C])[i]'hi = C := by
            simp [hlen]
          rw [htake, hget]
          have hk_eq : pf[i]'(Nat.lt_of_succ_lt hk) = Γ ∪ cs.toFinset := by
            have := hpf i le_rfl
            rwa [List.take_of_length_le (by omega)] at this
          simpa [hk_eq] using hCstep
  have hpos : 0 < pf.length := List.length_pos_of_ne_nil hne
  obtain ⟨cs, hlen, hpf, hderiv⟩ := hchain (pf.length - 1) (Nat.sub_lt hpos Nat.one_pos)
  have hlen1 : cs.length + 1 = pf.length := by omega
  have hpf_eq : pf = traceOfClauses Γ cs := by
    apply List.ext_getElem (by rw [traceOfClauses_length, hlen1])
    intro i hi₁ hi₂
    rw [traceOfClauses_getElem Γ cs hi₂]
    exact hpf i (by omega)
  refine ⟨cs, hpf_eq, hlen1, hderiv, ?_⟩
  have hlast : pf.getLast hne = Γ ∪ cs.toFinset := by
    rw [List.getLast_eq_getElem, hpf (pf.length - 1) le_rfl,
      List.take_of_length_le (by omega)]
  rwa [hlast] at hbot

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

lemma IsClauseDerivation.mono_step {s₁ s₂ : ClauseSet V → Finset (Literal V) → Prop}
    (hs : ∀ Φ C, s₁ Φ C → s₂ Φ C) {Γ : ClauseSet V} {cs : List (Finset (Literal V))}
    (h : IsClauseDerivation s₁ Γ cs) : IsClauseDerivation s₂ Γ cs :=
  fun i hi => hs _ _ (h i hi)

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

lemma IsClauseProof.not_formulaSat_of_step {step : ClauseSet V → Finset (Literal V) → Prop}
    (hsound : ∀ Φ C, step Φ C → FormulaSat Φ → FormulaSat (insert C Φ))
    {Γ : ClauseSet V} {pf : List (ClauseSet V)} (hpf : IsClauseProof step Γ pf) :
    ¬ FormulaSat Γ := by
  obtain ⟨cs, rfl, -, hderiv, hbot⟩ := hpf.exists_trace
  intro hsat
  have hsat_all : ∀ k ≤ cs.length, FormulaSat (Γ ∪ (cs.take k).toFinset) := by
    intro k
    induction k with
    | zero => intro _; simpa using hsat
    | succ k ih =>
      intro hk
      have hlt : k < cs.length := Nat.lt_of_succ_le hk
      have hprev := ih (Nat.le_of_lt hlt)
      have hnext := hsound _ _ (hderiv k hlt) hprev
      have heq : insert cs[k] (Γ ∪ (cs.take k).toFinset) =
          Γ ∪ (cs.take (k + 1)).toFinset :=
        (union_toFinset_take_succ Γ cs hlt).symm
      rwa [heq] at hnext
  have hfinal := hsat_all cs.length le_rfl
  rw [List.take_length] at hfinal
  obtain ⟨σ, hσ⟩ := formulaSat_iff.mp hfinal
  obtain ⟨l, hl, -⟩ := hσ ∅ hbot
  simp at hl

/-- Soundness of resolution proofs. -/
theorem IsResProof.not_formulaSat {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsResProof Γ pf) : ¬ FormulaSat Γ :=
  (isResProof_iff.mp hpf).not_formulaSat_of_step fun _ _ h hsat => by
    obtain ⟨σ, hσ⟩ := formulaSat_iff.mp hsat
    exact formulaSat_iff.mpr ⟨σ, h.sat_insert hσ⟩

/-- Soundness of unit propagation proofs. -/
theorem IsUnitPropProof.not_formulaSat {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsUnitPropProof Γ pf) : ¬ FormulaSat Γ :=
  (isResProof_iff.mpr ((isUnitPropProof_iff.mp hpf).mono_step
    fun _ _ => IsUnitResStep.to_isResStep)).not_formulaSat

/-- Soundness of unit propagation derivations `Γ ⊢₁ L`. -/
lemma UnitPropDerives.sat_of_sat {Γ : ClauseSet V} {L : Finset (Literal V)}
    (h : UnitPropDerives Γ L) {σ : V → Bool} (hσ : Γ.Sat σ) :
    ∃ l ∈ L, σ l.1 = l.2 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨pf, hpf⟩ := unitPropDerives_iff.mp h
  refine hpf.not_formulaSat (formulaSat_iff.mpr ⟨σ, fun D hD => ?_⟩)
  rcases mem_union.mp hD with hDΓ | hDL
  · exact hσ D hDΓ
  · obtain ⟨l, hlL, rfl⟩ := mem_image.mp hDL
    refine ⟨l.negate, mem_singleton_self _, ?_⟩
    have hne := hnone l hlL
    rcases l with ⟨v, b⟩
    simp only [Std.Sat.Literal.negate] at hne ⊢
    cases hσv : σ v <;> cases b <;> simp_all

/-- Soundness of adding a blocked clause. -/
lemma IsBC.formulaSat_insert {Γ : ClauseSet V} {C : Finset (Literal V)} {p : Literal V}
    (hΓ : IsNontautFormula Γ) (hBC : IsBC C p Γ) (hsat : FormulaSat Γ) :
    FormulaSat (insert C Γ) := by
  obtain ⟨hCnt, hpC, hblock⟩ := isBC_iff.mp hBC
  obtain ⟨σ, hσ⟩ := formulaSat_iff.mp hsat
  by_cases hσC : ∃ l ∈ C, σ l.1 = l.2
  · exact formulaSat_iff.mpr ⟨σ, fun D hD => (mem_insert.mp hD).elim (fun h => h ▸ hσC) (hσ D)⟩
  · push Not at hσC
    let σ' : V → Bool := Function.update σ p.1 p.2
    refine formulaSat_iff.mpr ⟨σ', fun D hD => ?_⟩
    rcases mem_insert.mp hD with rfl | hDΓ
    · exact ⟨p, hpC, by simp [σ']⟩
    · by_cases hnp : p.negate ∈ D
      · have htaut := hblock D hDΓ hnp
        rw [isTautology_union_iff (hCnt.subset (erase_subset _ _))
          ((isNontautFormula_iff.mp hΓ D hDΓ).subset (erase_subset _ _))] at htaut
        obtain ⟨l, hlC', hlnD'⟩ := htaut
        have hlC : l ∈ C := mem_of_mem_erase hlC'
        have hlnD : l.negate ∈ D := mem_of_mem_erase hlnD'
        have hne_var : l.1 ≠ p.1 := by
          intro hvar
          rcases l with ⟨v, b⟩
          rcases p with ⟨v', b'⟩
          dsimp at hvar
          subst hvar
          by_cases hb : b = b'
          · subst hb; exact (mem_erase.mp hlC').1 rfl
          · have hneg : (v, b) = Std.Sat.Literal.negate (v, b') := by
              cases b <;> cases b' <;> simp_all [Std.Sat.Literal.negate]
            exact (isNontaut_iff.mp hCnt) (v, b') hpC (hneg ▸ hlC)
        refine ⟨l.negate, hlnD, ?_⟩
        have hσl := hσC l hlC
        have hσ' : σ' l.negate.1 = σ l.1 := by
          simpa [σ', Std.Sat.Literal.negate] using Function.update_of_ne hne_var p.2 σ
        rw [hσ']
        cases hσv : σ l.1 <;> cases hb : l.2 <;> simp_all [Std.Sat.Literal.negate]
      · obtain ⟨l, hlD, hsatl⟩ := hσ D hDΓ
        have hne_var : l.1 ≠ p.1 := by
          intro hvar
          rcases l with ⟨v, b⟩
          rcases p with ⟨v', b'⟩
          dsimp at hvar
          subst hvar
          by_cases hb : b = b'
          · subst hb; exact hσC (v, b) hpC hsatl
          · have hneg : (v, b) = Std.Sat.Literal.negate (v, b') := by
              cases b <;> cases b' <;> simp_all [Std.Sat.Literal.negate]
            exact hnp (hneg ▸ hlD)
        exact ⟨l, hlD, by simpa [σ', Function.update_of_ne hne_var] using hsatl⟩

/-- Soundness of adding a RAT clause. -/
lemma IsRAT.formulaSat_insert {Γ : ClauseSet V} {C : Finset (Literal V)} {p : Literal V}
    (hΓ : IsNontautFormula Γ) (hRAT : IsRAT C p Γ) (hsat : FormulaSat Γ) :
    FormulaSat (insert C Γ) := by
  obtain ⟨hCnt, hpC, hrat⟩ := isRAT_iff.mp hRAT
  obtain ⟨σ, hσ⟩ := formulaSat_iff.mp hsat
  by_cases hσC : ∃ l ∈ C, σ l.1 = l.2
  · exact formulaSat_iff.mpr ⟨σ, fun D hD => (mem_insert.mp hD).elim (fun h => h ▸ hσC) (hσ D)⟩
  · push Not at hσC
    let σ' : V → Bool := Function.update σ p.1 p.2
    refine formulaSat_iff.mpr ⟨σ', fun D hD => ?_⟩
    rcases mem_insert.mp hD with rfl | hDΓ
    · exact ⟨p, hpC, by simp [σ']⟩
    · by_cases hnp : p.negate ∈ D
      · obtain ⟨l, hlU, hsatl⟩ := (hrat D hDΓ hnp).sat_of_sat hσ
        rcases mem_union.mp hlU with hlC' | hlD'
        · exact absurd hsatl (hσC l (mem_of_mem_erase hlC'))
        · have hlD : l ∈ D := mem_of_mem_erase hlD'
          have hne_var : l.1 ≠ p.1 := by
            intro hvar
            rcases l with ⟨v, b⟩
            rcases p with ⟨v', b'⟩
            dsimp at hvar
            subst hvar
            by_cases hb : b = b'
            · subst hb
              exact (isNontaut_iff.mp (isNontautFormula_iff.mp hΓ D hDΓ)) (v, b) hlD hnp
            · have hneg : (v, b) = Std.Sat.Literal.negate (v, b') := by
                cases b <;> cases b' <;> simp_all [Std.Sat.Literal.negate]
              exact (mem_erase.mp hlD').1 hneg
          exact ⟨l, hlD, by simpa [σ', Function.update_of_ne hne_var] using hsatl⟩
      · obtain ⟨l, hlD, hsatl⟩ := hσ D hDΓ
        have hne_var : l.1 ≠ p.1 := by
          intro hvar
          rcases l with ⟨v, b⟩
          rcases p with ⟨v', b'⟩
          dsimp at hvar
          subst hvar
          by_cases hb : b = b'
          · subst hb; exact hσC (v, b) hpC hsatl
          · have hneg : (v, b) = Std.Sat.Literal.negate (v, b') := by
              cases b <;> cases b' <;> simp_all [Std.Sat.Literal.negate]
            exact hnp (hneg ▸ hlD)
        exact ⟨l, hlD, by simpa [σ', Function.update_of_ne hne_var] using hsatl⟩

/-- Soundness of adding an SBC clause. -/
lemma IsSBC.formulaSat_insert {Γ : ClauseSet V} {C L : Finset (Literal V)}
    (hΓ : IsNontautFormula Γ) (hSBC : IsSBC C L Γ) (hsat : FormulaSat Γ) :
    FormulaSat (insert C Γ) := by
  obtain ⟨hCnt, ⟨l₀, hl₀⟩, hLC, hblock⟩ := isSBC_iff.mp hSBC
  obtain ⟨σ, hσ⟩ := formulaSat_iff.mp hsat
  by_cases hσC : ∃ l ∈ C, σ l.1 = l.2
  · exact formulaSat_iff.mpr ⟨σ, fun D hD => (mem_insert.mp hD).elim (fun h => h ▸ hσC) (hσ D)⟩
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
    refine formulaSat_iff.mpr ⟨σ', fun D hD => ?_⟩
    rcases mem_insert.mp hD with rfl | hDΓ
    · exact ⟨l₀, hLC hl₀, hσ'L l₀ hl₀⟩
    · by_cases hDL : ¬ Disjoint D L
      · rw [Finset.not_disjoint_iff] at hDL
        obtain ⟨l, hlD, hlL⟩ := hDL
        exact ⟨l, hlD, hσ'L l hlL⟩
      · push Not at hDL
        by_cases hDnL : (D ∩ negLitSet L).Nonempty
        · have htaut := hblock D hDΓ hDnL hDL
          rw [isTautology_union_iff (hCnt.subset sdiff_subset)
            ((isNontautFormula_iff.mp hΓ D hDΓ).subset sdiff_subset)] at htaut
          obtain ⟨l, hlCL, hlnDnL⟩ := htaut
          have hlC : l ∈ C := (mem_sdiff.mp hlCL).1
          have hlnD : l.negate ∈ D := (mem_sdiff.mp hlnDnL).1
          have hln_not_nL : l.negate ∉ negLitSet L := (mem_sdiff.mp hlnDnL).2
          have hl_not_L : l ∉ L := (mem_sdiff.mp hlCL).2
          have hln_not_L : l.negate ∉ L := Finset.disjoint_left.mp hDL hlnD
          have hv_not_L : l.negate.1 ∉ varsClause L := by
            intro hv
            obtain ⟨b, hb⟩ := mem_varsClause.mp hv
            rcases l with ⟨v, b'⟩
            simp only [Std.Sat.Literal.negate] at hl_not_L hln_not_L hb
            cases b <;> cases b' <;> simp_all
          refine ⟨l.negate, hlnD, ?_⟩
          rw [hσ'_other _ hv_not_L]
          have hσl := hσC l hlC
          rcases l with ⟨v, b⟩
          simp only [Std.Sat.Literal.negate] at hσl ⊢
          cases hσv : σ v <;> cases b <;> simp_all
        · rw [Finset.not_nonempty_iff_eq_empty] at hDnL
          obtain ⟨l, hlD, hsatl⟩ := hσ D hDΓ
          have hl_not_L : l ∉ L := Finset.disjoint_left.mp hDL hlD
          have hl_not_nL : l ∉ negLitSet L := fun h => by
            have : l ∈ D ∩ negLitSet L := mem_inter.mpr ⟨hlD, h⟩
            rw [hDnL] at this
            simp at this
          have hv_not_L : l.1 ∉ varsClause L := by
            intro hv
            obtain ⟨b, hb⟩ := mem_varsClause.mp hv
            rcases l with ⟨v, b'⟩
            rw [mem_negLitSet] at hl_not_nL
            simp only [Std.Sat.Literal.negate] at hl_not_nL
            cases b <;> cases b' <;> simp_all
          exact ⟨l, hlD, by rw [hσ'_other _ hv_not_L]; exact hsatl⟩

private lemma isClauseProof_not_formulaSat_nontaut
    {step : ClauseSet V → Finset (Literal V) → Prop}
    (hnt_step : ∀ Φ C, step Φ C → IsNontaut C)
    (hsound : ∀ Φ C, IsNontautFormula Φ → step Φ C → FormulaSat Φ → FormulaSat (insert C Φ))
    {Γ : ClauseSet V} (hΓ : IsNontautFormula Γ) {pf : List (ClauseSet V)}
    (hpf : IsClauseProof step Γ pf) : ¬ FormulaSat Γ := by
  obtain ⟨cs, rfl, -, hderiv, hbot⟩ := hpf.exists_trace
  intro hsat
  have hinv : ∀ k ≤ cs.length,
      IsNontautFormula (Γ ∪ (cs.take k).toFinset) ∧ FormulaSat (Γ ∪ (cs.take k).toFinset) := by
    intro k
    induction k with
    | zero => intro _; simpa using ⟨hΓ, hsat⟩
    | succ k ih =>
      intro hk
      have hlt : k < cs.length := Nat.lt_of_succ_le hk
      obtain ⟨hnt_prev, hsat_prev⟩ := ih (Nat.le_of_lt hlt)
      have hst := hderiv k hlt
      have heq : insert cs[k] (Γ ∪ (cs.take k).toFinset) =
          Γ ∪ (cs.take (k + 1)).toFinset :=
        (union_toFinset_take_succ Γ cs hlt).symm
      rw [← heq]
      refine ⟨isNontautFormula_iff.mpr fun D hD => ?_, hsound _ _ hnt_prev hst hsat_prev⟩
      rcases mem_insert.mp hD with rfl | hD'
      · exact hnt_step _ _ hst
      · exact isNontautFormula_iff.mp hnt_prev D hD'
  obtain ⟨-, hfinal⟩ := hinv cs.length le_rfl
  rw [List.take_length] at hfinal
  obtain ⟨σ, hσ⟩ := formulaSat_iff.mp hfinal
  obtain ⟨l, hl, -⟩ := hσ ∅ hbot
  simp at hl

/-- Soundness of `BC` proofs on nontautological formulas. -/
theorem IsBCProof.not_formulaSat {Γ : ClauseSet V} (hΓ : IsNontautFormula Γ)
    {pf : List (ClauseSet V)} (hpf : IsBCProof Γ pf) : ¬ FormulaSat Γ :=
  isClauseProof_not_formulaSat_nontaut
    (fun _ _ h => (isBCStep_iff.mp h).elim IsResStep.isNontaut fun hbc =>
      let ⟨_, h⟩ := isBlockedClause_iff.mp hbc; (isBC_iff.mp h).1)
    (fun _ _ hnt h hsat => (isBCStep_iff.mp h).elim
      (fun hr => let ⟨σ, hσ⟩ := formulaSat_iff.mp hsat; formulaSat_iff.mpr ⟨σ, hr.sat_insert hσ⟩)
      fun hbc => let ⟨_, h⟩ := isBlockedClause_iff.mp hbc; h.formulaSat_insert hnt hsat)
    hΓ (isBCProof_iff.mp hpf)

/-- Soundness of `RAT` proofs on nontautological formulas. -/
theorem IsRATProof.not_formulaSat {Γ : ClauseSet V} (hΓ : IsNontautFormula Γ)
    {pf : List (ClauseSet V)} (hpf : IsRATProof Γ pf) : ¬ FormulaSat Γ :=
  isClauseProof_not_formulaSat_nontaut
    (fun _ _ h => (isRATStep_iff.mp h).elim IsResStep.isNontaut fun hrat =>
      let ⟨_, h⟩ := isRATClause_iff.mp hrat; (isRAT_iff.mp h).1)
    (fun _ _ hnt h hsat => (isRATStep_iff.mp h).elim
      (fun hr => let ⟨σ, hσ⟩ := formulaSat_iff.mp hsat; formulaSat_iff.mpr ⟨σ, hr.sat_insert hσ⟩)
      fun hrat => let ⟨_, h⟩ := isRATClause_iff.mp hrat; h.formulaSat_insert hnt hsat)
    hΓ (isRATProof_iff.mp hpf)

/-- Soundness of `SBC` proofs on nontautological formulas. -/
theorem IsSBCProof.not_formulaSat {Γ : ClauseSet V} (hΓ : IsNontautFormula Γ)
    {pf : List (ClauseSet V)} (hpf : IsSBCProof Γ pf) : ¬ FormulaSat Γ :=
  isClauseProof_not_formulaSat_nontaut
    (fun _ _ => IsSBCStep.isNontaut)
    (fun _ _ hnt h hsat => (isSBCStep_iff.mp h).elim
      (fun hr => let ⟨σ, hσ⟩ := formulaSat_iff.mp hsat; formulaSat_iff.mpr ⟨σ, hr.sat_insert hσ⟩)
      fun hsbc => let ⟨_, h⟩ := isSBCClause_iff.mp hsbc; h.formulaSat_insert hnt hsat)
    hΓ (isSBCProof_iff.mp hpf)

/-- Extension clauses preserve satisfiability. -/
lemma IsExtensionSeq.equisatisfiable {Γ Λ : ClauseSet V}
    {steps : List (V × Literal V × Literal V)} (hext : IsExtensionSeq Γ steps Λ) :
    Equisatisfiable Γ (Γ ∪ Λ) := by
  induction hext with
  | nil =>
    rw [union_empty]
    exact equisatisfiable_refl _
  | @cons Λ steps x p q _ hfresh hxp hxq _ ih =>
    rw [equisatisfiable_iff] at ih ⊢
    constructor
    · intro hsat
      obtain ⟨σ, hσ⟩ := formulaSat_iff.mp (ih.mp hsat)
      let bval : Bool := (σ p.1 == p.2) && (σ q.1 == q.2)
      refine formulaSat_iff.mpr ⟨Function.update σ x bval, fun D hD => ?_⟩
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
      obtain ⟨σ, hσ⟩ := formulaSat_iff.mp hsat
      exact formulaSat_iff.mpr ⟨σ, fun D hD => hσ D (mem_union_left _ hD)⟩

/-- Soundness of extended resolution (`ER`). -/
theorem IsERProof.not_formulaSat {Γ Λ : ClauseSet V} {pf : List (ClauseSet V)}
    (h : IsERProof Γ Λ pf) : ¬ FormulaSat Γ := by
  obtain ⟨hext, hres⟩ := isERProof_iff.mp h
  obtain ⟨steps, hseq⟩ := isExtension_iff.mp hext
  intro hsat
  exact hres.not_formulaSat ((equisatisfiable_iff.mp hseq.equisatisfiable).mp hsat)

/-- Blocked extensions preserve satisfiability on nontautological formulas. -/
lemma IsBlockedExtension.equisatisfiable {Γ Λ : ClauseSet V} (hΓ : IsNontautFormula Γ)
    (hbe : IsBlockedExtension Γ Λ) : Equisatisfiable Γ (Γ ∪ Λ) := by
  obtain ⟨Γ', hΓ'Γ, cs, -, hcs_set, hblock⟩ := isBlockedExtension_iff.mp hbe
  rw [equisatisfiable_iff]
  constructor
  · intro hsat
    obtain ⟨σ, hσ⟩ := formulaSat_iff.mp hsat
    have hsat' : FormulaSat Γ' := formulaSat_iff.mpr ⟨σ, fun D hD => hσ D (hΓ'Γ hD)⟩
    have hnt' : IsNontautFormula Γ' :=
      isNontautFormula_iff.mpr fun D hD => isNontautFormula_iff.mp hΓ D (hΓ'Γ hD)
    have hinv : ∀ k ≤ cs.length,
        IsNontautFormula (Γ' ∪ (cs.take k).toFinset) ∧
        FormulaSat (Γ' ∪ (cs.take k).toFinset) := by
      intro k
      induction k with
      | zero => intro _; simpa using ⟨hnt', hsat'⟩
      | succ k ih =>
        intro hk
        have hlt : k < cs.length := Nat.lt_of_succ_le hk
        obtain ⟨hnt_prev, hsat_prev⟩ := ih (Nat.le_of_lt hlt)
        obtain ⟨p, hbc⟩ := isBlockedClause_iff.mp (hblock k hlt)
        have heq : insert cs[k] (Γ' ∪ (cs.take k).toFinset) =
            Γ' ∪ (cs.take (k + 1)).toFinset :=
          (union_toFinset_take_succ Γ' cs hlt).symm
        rw [← heq]
        refine ⟨isNontautFormula_iff.mpr fun D hD => ?_, hbc.formulaSat_insert hnt_prev hsat_prev⟩
        rcases mem_insert.mp hD with rfl | hD'
        · exact (isBC_iff.mp hbc).1
        · exact isNontautFormula_iff.mp hnt_prev D hD'
    have hfinal := (hinv cs.length le_rfl).2
    rw [List.take_length, hcs_set] at hfinal
    have heq_union : Γ' ∪ (Λ ∪ (Γ \ Γ')) = Γ ∪ Λ := by
      ext D
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro (h | h | ⟨h, -⟩)
        · exact Or.inl (hΓ'Γ h)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · by_cases h' : D ∈ Γ'
          · exact Or.inl h'
          · exact Or.inr (Or.inr ⟨h, h'⟩)
        · exact Or.inr (Or.inl h)
    rwa [heq_union] at hfinal
  · intro hsat
    obtain ⟨σ, hσ⟩ := formulaSat_iff.mp hsat
    exact formulaSat_iff.mpr ⟨σ, fun D hD => hσ D (mem_union_left _ hD)⟩

/-- Soundness of generalized extended resolution (`GER`). -/
theorem IsGERProof.not_formulaSat {Γ Λ : ClauseSet V} (hΓ : IsNontautFormula Γ)
    {pf : List (ClauseSet V)} (h : IsGERProof Γ Λ pf) : ¬ FormulaSat Γ := by
  obtain ⟨hbe, hres⟩ := isGERProof_iff.mp h
  intro hsat
  exact hres.not_formulaSat ((equisatisfiable_iff.mp (hbe.equisatisfiable hΓ)).mp hsat)

lemma sizeRes_eq_top_of_sat {Γ : ClauseSet V} (hsat : FormulaSat Γ) : sizeRes Γ = ⊤ :=
  sizeRes_eq_top_of_not_exists fun ⟨_, hpf⟩ => hpf.not_formulaSat hsat

lemma sizeER_eq_top_of_sat {Γ : ClauseSet V} (hsat : FormulaSat Γ) : sizeER Γ = ⊤ :=
  sizeER_eq_top_of_not_exists fun ⟨_, _, hpf⟩ => hpf.not_formulaSat hsat

lemma sizeSBCNoNew_eq_top_of_sat {Γ : ClauseSet V} (hΓ : IsNontautFormula Γ)
    (hsat : FormulaSat Γ) : sizeSBCNoNew Γ = ⊤ :=
  sizeSBCNoNew_eq_top_of_not_exists fun ⟨_, hpf⟩ =>
    (isSBCNoNewVarProof_iff.mp hpf).1.not_formulaSat hΓ hsat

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
        rw [List.take_succ_eq_append_getElem hlt, List.toFinset_append, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq]
        ext D; simp only [mem_union, mem_insert, mem_singleton]; tauto
      by_cases hresk : IsResStep (Γ ∪ (cs.take k).toFinset) cs[k]
      · refine ⟨sbcCs, resCs ++ [cs[k]], by simp; omega, ?_, hsbc, ?_⟩
        · rw [htake_eq, ← hunion, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq]
          ext D; simp only [mem_union, mem_insert, mem_singleton]; tauto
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
        · rw [htake_eq, ← hunion, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq]
          ext D; simp only [mem_union, mem_insert, mem_singleton]; tauto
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

/-- Reordered-proof form of `SBC⁻` preprocessing: every `SBC⁻`
proof of `Γ` yields an `SBC⁻` proof of `Γ` of the same length in which all set-blocked clause
additions precede all resolution and weakening steps. -/
theorem wlog_sbc_preprocesses_proof {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsSBCNoNewVarProof Γ pf) :
    ∃ (k : ℕ) (pf' : List (ClauseSet V)),
      IsSBCNoNewVarProof Γ pf' ∧
      pf'.length = pf.length ∧
      k < pf'.length ∧
      (∀ (i : ℕ) (hi : i + 1 < pf'.length), i < k →
        ∃ C, pf'[i + 1] = insert C pf'[i] ∧ IsSBCClause C pf'[i]) ∧
      (∀ (i : ℕ) (hi : i + 1 < pf'.length), k ≤ i →
        ∃ C, pf'[i + 1] = insert C pf'[i] ∧ IsResStep pf'[i] C) := by
  obtain ⟨sbcCs, pfRes, hsbc, hsbc_vars, hres, hres_vars, hlen⟩ := wlog_sbc_preprocesses hpf
  obtain ⟨resCs, rfl, -, hres_deriv, hbot⟩ := (isResProof_iff.mp hres).exists_trace
  have hres_cs_vars : ∀ C ∈ resCs, varsClause C ⊆ varsFormula Γ := by
    intro C hC
    have hΦmem : (Γ ∪ sbcCs.toFinset) ∪ resCs.toFinset ∈
        traceOfClauses (Γ ∪ sbcCs.toFinset) resCs :=
      mem_traceOfClauses_iff.mpr ⟨resCs.length, le_rfl, by simp⟩
    intro v hv
    exact proofNoNewVars_iff.mp hres_vars _ hΦmem
      (mem_varsFormula.mpr ⟨C, mem_union_right _ (List.mem_toFinset.mpr hC), hv⟩)
  have hderiv_all : IsClauseDerivation IsSBCStep Γ (sbcCs ++ resCs) :=
    (hsbc.mono_step fun _ _ h => isSBCStep_iff.mpr (Or.inr h)).append
      (hres_deriv.mono_step fun _ _ h => isSBCStep_iff.mpr (Or.inl h))
  have hbot_all : (∅ : Finset (Literal V)) ∈ Γ ∪ (sbcCs ++ resCs).toFinset := by
    rw [List.toFinset_append, ← union_assoc]
    exact hbot
  let pf' := traceOfClauses Γ (sbcCs ++ resCs)
  have hpf'_len : pf'.length = pf.length := by
    simp only [pf', traceOfClauses_length, List.length_append]
    rw [traceOfClauses_length] at hlen
    omega
  refine ⟨sbcCs.length, pf',
    isSBCNoNewVarProof_iff.mpr
      ⟨isSBCProof_iff.mpr (isClauseProof_traceOfClauses hderiv_all hbot_all),
        proofNoNewVars_traceOfClauses fun C hC =>
          (List.mem_append.mp hC).elim (hsbc_vars C) (hres_cs_vars C)⟩,
    hpf'_len, by simp [pf'], ?_, ?_⟩
  · intro i hi hik
    have hlt : i < (sbcCs ++ resCs).length := by
      simp only [pf', traceOfClauses_length] at hi; omega
    refine ⟨sbcCs[i], ?_, ?_⟩
    · simp only [pf']
      rw [traceOfClauses_getElem Γ (sbcCs ++ resCs) hi,
        traceOfClauses_getElem Γ (sbcCs ++ resCs) (Nat.lt_of_succ_lt hi),
        union_toFinset_take_succ Γ (sbcCs ++ resCs) hlt,
        List.getElem_append_left hik]
    · simp only [pf']
      rw [traceOfClauses_getElem Γ (sbcCs ++ resCs) (Nat.lt_of_succ_lt hi),
        List.take_append_of_le_length (Nat.le_of_lt hik)]
      exact hsbc i hik
  · intro i hi hki
    have hlt : i < (sbcCs ++ resCs).length := by
      simp only [pf', traceOfClauses_length] at hi; omega
    have hi₂ : i - sbcCs.length < resCs.length := by
      simp only [pf', traceOfClauses_length, List.length_append] at hi; omega
    refine ⟨resCs[i - sbcCs.length], ?_, ?_⟩
    · simp only [pf']
      rw [traceOfClauses_getElem Γ (sbcCs ++ resCs) hi,
        traceOfClauses_getElem Γ (sbcCs ++ resCs) (Nat.lt_of_succ_lt hi),
        union_toFinset_take_succ Γ (sbcCs ++ resCs) hlt,
        List.getElem_append_right hki]
    · simp only [pf']
      rw [traceOfClauses_getElem Γ (sbcCs ++ resCs) (Nat.lt_of_succ_lt hi),
        List.take_append, List.take_of_length_le hki, List.toFinset_append, ← union_assoc]
      exact hres_deriv (i - sbcCs.length) hi₂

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
    (hunsat : ¬ FormulaSat (proj p Γ)) : p.negate ∉ L := by
  intro hnpL
  have hsat := hSBC.satisfiesFormula_proj hΓ hnpL
  rw [negate_negate] at hsat
  exact hunsat (formulaSat_iff_exists_partialAssign.mpr ⟨_, hsat⟩)

end ProjectionLemmas

end Cslib.Logics.Propositional.Redundancy
