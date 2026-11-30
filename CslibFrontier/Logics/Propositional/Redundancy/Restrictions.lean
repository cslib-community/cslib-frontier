/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Redundancy.SetBlocked
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resolution Under Restrictions and Refutation Completeness

Structural restriction of resolution proofs under partial assignments (`IsResProof.restrict`,
`resolution_under_restrictions`), variable-restricted proof normalization
(`IsResProof.restrict_to_vars`), and refutation completeness with the explicit `2^(|var(Γ)| + 1)`
size upper bound for resolution and `SBC⁻` (`exists_isResProof_le_two_pow`,
`sizeRes_le_two_pow_vars`, `sizeSBCNoNew_le_two_pow_vars`).
-/

public section

namespace Cslib.Logics.Propositional.Redundancy

open Cslib.Logic.PL Finset

section ResolutionRestrictions

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private lemma restrictClause_mono {α : PartialAssign V} {C D : Finset (Literal V)} (h : C ⊆ D) :
    restrictClause α C ⊆ restrictClause α D := by
  intro l hl
  obtain ⟨hlC, hne⟩ := mem_restrictClause.mp hl
  exact mem_restrictClause.mpr ⟨h hlC, hne⟩

omit [DecidableEq V] in
private lemma not_satisfiesClause_of_subset {α : PartialAssign V} {C D : Finset (Literal V)}
    (h : C ⊆ D) (hD : ¬ SatisfiesClause α D) : ¬ SatisfiesClause α C := fun hC => by
  obtain ⟨l, hl, hsat⟩ := satisfiesClause_iff.mp hC
  exact hD (satisfiesClause_iff.mpr ⟨l, h hl, hsat⟩)

/-- Structural restriction of a resolution proof under a partial assignment `α`: produces a
resolution proof of `Γ|_α` of size at most `|pf|` such that every clause in the new proof is a
subset of `C|_α` for some clause `C` in `pf.getLast` not satisfied by `α`. -/
theorem IsResProof.restrict {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsResProof Γ pf) (α : PartialAssign V) :
    ∃ pf', IsResProof (restrictFormula α Γ) pf' ∧
      pf'.length ≤ pf.length ∧
      ∀ Φ ∈ pf', ∀ D ∈ Φ,
        ∃ C ∈ pf.getLast (isResProof_iff.mp hpf).ne_nil,
          ¬ SatisfiesClause α C ∧ D ⊆ restrictClause α C := by
  obtain ⟨cs, rfl, -, hderiv, hbot⟩ := (isResProof_iff.mp hpf).exists_trace
  have hbuild : ∀ k (hk : k ≤ cs.length),
      ∃ ds : List (Finset (Literal V)),
        ds.length ≤ k ∧
        IsClauseDerivation IsResStep (restrictFormula α Γ) ds ∧
        (∀ C ∈ Γ ∪ (cs.take k).toFinset, ¬ SatisfiesClause α C →
          ∃ D ∈ restrictFormula α Γ ∪ ds.toFinset, D ⊆ restrictClause α C) ∧
        (∀ D ∈ restrictFormula α Γ ∪ ds.toFinset,
          ∃ C ∈ Γ ∪ (cs.take k).toFinset, ¬ SatisfiesClause α C ∧ D ⊆ restrictClause α C) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], le_rfl, IsClauseDerivation.nil _ _, ?_, ?_⟩
      · intro C hC hunsat
        simp only [List.take_zero, List.toFinset_nil, union_empty] at hC ⊢
        exact ⟨restrictClause α C, mem_restrictFormula.mpr ⟨C, hC, hunsat, rfl⟩, Subset.rfl⟩
      · intro D hD
        simp only [List.take_zero, List.toFinset_nil, union_empty] at hD ⊢
        obtain ⟨C, hC, hunsat, rfl⟩ := mem_restrictFormula.mp hD
        exact ⟨C, hC, hunsat, Subset.rfl⟩
    | succ k ih =>
      intro hk
      have hlt : k < cs.length := Nat.lt_of_succ_le hk
      obtain ⟨ds, hdslen, hdderiv, hdown, hup⟩ := ih (Nat.le_of_lt hlt)
      set Φk : ClauseSet V := Γ ∪ (cs.take k).toFinset
      set Φk1 : ClauseSet V := Γ ∪ (cs.take (k + 1)).toFinset
      have hΦk1 : Φk1 = insert cs[k] Φk := union_toFinset_take_succ Γ cs hlt
      have hstepk : IsResStep Φk cs[k] := isClauseDerivation_iff.mp hderiv k hlt
      by_cases hsatk : SatisfiesClause α cs[k]
      · refine ⟨ds, hdslen.trans (Nat.le_succ k), hdderiv, ?_, ?_⟩
        · intro C hC hunsat
          rw [hΦk1] at hC
          rcases mem_insert.mp hC with rfl | hC'
          · exact absurd hsatk hunsat
          · exact hdown C hC' hunsat
        · intro D hD
          obtain ⟨C, hC, hunsat, hsub⟩ := hup D hD
          exact ⟨C, hΦk1 ▸ mem_insert_of_mem hC, hunsat, hsub⟩
      · have hcase : ∃ ds' : List (Finset (Literal V)),
            ds'.length ≤ k + 1 ∧
            IsClauseDerivation IsResStep (restrictFormula α Γ) ds' ∧
            ds.toFinset ⊆ ds'.toFinset ∧
            (∃ D ∈ restrictFormula α Γ ∪ ds'.toFinset, D ⊆ restrictClause α cs[k]) ∧
            (∀ D ∈ ds'.toFinset, D ∈ ds.toFinset ∨ D ⊆ restrictClause α cs[k]) := by
          rcases isResStep_iff.mp hstepk with ⟨D₁, hD₁, D₂, hD₂, x, hRes⟩ | ⟨E, hE, hW⟩
          · obtain ⟨hpos, hneg, hnt, hReq⟩ := isResolvent_iff.mp hRes
            by_cases hsat₁ : SatisfiesClause α D₁
            · obtain ⟨l, hl, hlsat⟩ := satisfiesClause_iff.mp hsat₁
              have hlx : l = (x, true) := by
                by_contra hne
                have hlR : l ∈ cs[k] := by
                  rw [hReq]
                  exact mem_union_left _ (mem_erase.mpr ⟨hne, hl⟩)
                exact hsatk (satisfiesClause_iff.mpr ⟨l, hlR, hlsat⟩)
              have hαx : α x = some true := by
                simpa [hlx, satisfiesLit_iff] using hlsat
              have hunsat₂ : ¬ SatisfiesClause α D₂ := fun hsat₂ => by
                obtain ⟨m, hm, hmsat⟩ := satisfiesClause_iff.mp hsat₂
                by_cases hmx : m = (x, false)
                · rw [hmx, satisfiesLit_iff] at hmsat
                  simp [hαx] at hmsat
                · exact hsatk (satisfiesClause_iff.mpr
                    ⟨m, hReq ▸ mem_union_right _ (mem_erase.mpr ⟨hmx, hm⟩), hmsat⟩)
              obtain ⟨D₂', hD₂', hsub₂⟩ := hdown D₂ hD₂ hunsat₂
              have hsubR : restrictClause α D₂ ⊆ restrictClause α cs[k] := by
                intro m hm
                obtain ⟨hmD₂, hmne⟩ := mem_restrictClause.mp hm
                have hmx : m ≠ (x, false) := by
                  rintro rfl
                  simp [hαx] at hmne
                exact mem_restrictClause.mpr
                  ⟨hReq ▸ mem_union_right _ (mem_erase.mpr ⟨hmx, hmD₂⟩), hmne⟩
              exact ⟨ds, hdslen.trans (Nat.le_succ k), hdderiv, Subset.rfl,
                ⟨D₂', hD₂', hsub₂.trans hsubR⟩, fun D hD => Or.inl hD⟩
            · by_cases hsat₂ : SatisfiesClause α D₂
              · obtain ⟨l, hl, hlsat⟩ := satisfiesClause_iff.mp hsat₂
                have hlx : l = (x, false) := by
                  by_contra hne
                  have hlR : l ∈ cs[k] := by
                    rw [hReq]
                    exact mem_union_right _ (mem_erase.mpr ⟨hne, hl⟩)
                  exact hsatk (satisfiesClause_iff.mpr ⟨l, hlR, hlsat⟩)
                have hαx : α x = some false := by
                  simpa [hlx, satisfiesLit_iff] using hlsat
                obtain ⟨D₁', hD₁', hsub₁⟩ := hdown D₁ hD₁ hsat₁
                have hsubR : restrictClause α D₁ ⊆ restrictClause α cs[k] := by
                  intro m hm
                  obtain ⟨hmD₁, hmne⟩ := mem_restrictClause.mp hm
                  have hmx : m ≠ (x, true) := by
                    rintro rfl
                    simp [hαx] at hmne
                  exact mem_restrictClause.mpr
                    ⟨hReq ▸ mem_union_left _ (mem_erase.mpr ⟨hmx, hmD₁⟩), hmne⟩
                exact ⟨ds, hdslen.trans (Nat.le_succ k), hdderiv, Subset.rfl,
                  ⟨D₁', hD₁', hsub₁.trans hsubR⟩, fun D hD => Or.inl hD⟩
              · obtain ⟨D₁', hD₁', hsub₁⟩ := hdown D₁ hD₁ hsat₁
                obtain ⟨D₂', hD₂', hsub₂⟩ := hdown D₂ hD₂ hsat₂
                by_cases hx₁ : (x, true) ∈ D₁'
                · by_cases hx₂ : (x, false) ∈ D₂'
                  · let R' := D₁'.erase (x, true) ∪ D₂'.erase (x, false)
                    have hR'sub : R' ⊆ restrictClause α cs[k] := by
                      intro m hm
                      rcases mem_union.mp hm with hm₁ | hm₂
                      · obtain ⟨hne, hm₁'⟩ := mem_erase.mp hm₁
                        obtain ⟨hmD₁, hmf⟩ := mem_restrictClause.mp (hsub₁ hm₁')
                        exact mem_restrictClause.mpr
                          ⟨hReq ▸ mem_union_left _ (mem_erase.mpr ⟨hne, hmD₁⟩), hmf⟩
                      · obtain ⟨hne, hm₂'⟩ := mem_erase.mp hm₂
                        obtain ⟨hmD₂, hmf⟩ := mem_restrictClause.mp (hsub₂ hm₂')
                        exact mem_restrictClause.mpr
                          ⟨hReq ▸ mem_union_right _ (mem_erase.mpr ⟨hne, hmD₂⟩), hmf⟩
                    have hR'nt : IsNontaut R' :=
                      ((hReq ▸ hnt).subset (restrictClause_subset α cs[k])).subset hR'sub
                    have hstepR' : IsResStep (restrictFormula α Γ ∪ ds.toFinset) R' :=
                      isResStep_iff.mpr (Or.inl ⟨D₁', hD₁', D₂', hD₂', x,
                        isResolvent_iff.mpr ⟨hx₁, hx₂, hR'nt, rfl⟩⟩)
                    refine ⟨ds ++ [R'], by simp; omega,
                      hdderiv.append (IsClauseDerivation.singleton hstepR'),
                      by intro D hD; simp [hD],
                      ⟨R', by simp, hR'sub⟩,
                      fun D hD => by
                        simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                          insert_empty_eq, mem_union, mem_singleton] at hD
                        rcases hD with h | rfl
                        · exact Or.inl h
                        · exact Or.inr hR'sub⟩
                  · have hsubR : D₂' ⊆ restrictClause α cs[k] := by
                      intro m hm
                      obtain ⟨hmD₂, hmf⟩ := mem_restrictClause.mp (hsub₂ hm)
                      have hne : m ≠ (x, false) := fun h => hx₂ (h ▸ hm)
                      exact mem_restrictClause.mpr
                        ⟨hReq ▸ mem_union_right _ (mem_erase.mpr ⟨hne, hmD₂⟩), hmf⟩
                    exact ⟨ds, hdslen.trans (Nat.le_succ k), hdderiv, Subset.rfl,
                      ⟨D₂', hD₂', hsubR⟩, fun D hD => Or.inl hD⟩
                · have hsubR : D₁' ⊆ restrictClause α cs[k] := by
                    intro m hm
                    obtain ⟨hmD₁, hmf⟩ := mem_restrictClause.mp (hsub₁ hm)
                    have hne : m ≠ (x, true) := fun h => hx₁ (h ▸ hm)
                    exact mem_restrictClause.mpr
                      ⟨hReq ▸ mem_union_left _ (mem_erase.mpr ⟨hne, hmD₁⟩), hmf⟩
                  exact ⟨ds, hdslen.trans (Nat.le_succ k), hdderiv, Subset.rfl,
                    ⟨D₁', hD₁', hsubR⟩, fun D hD => Or.inl hD⟩
          · obtain ⟨hEsub, -⟩ := isWeakening_iff.mp hW
            have hunsatE : ¬ SatisfiesClause α E := not_satisfiesClause_of_subset hEsub hsatk
            obtain ⟨E', hE', hsubE⟩ := hdown E hE hunsatE
            exact ⟨ds, hdslen.trans (Nat.le_succ k), hdderiv, Subset.rfl,
              ⟨E', hE', hsubE.trans (restrictClause_mono hEsub)⟩, fun D hD => Or.inl hD⟩
        obtain ⟨ds', hds'len, hds'deriv, hds_sub, hnew, hup'⟩ := hcase
        refine ⟨ds', hds'len, hds'deriv, ?_, ?_⟩
        · intro C hC hunsat
          rw [hΦk1] at hC
          rcases mem_insert.mp hC with rfl | hC'
          · exact hnew
          · obtain ⟨D, hD, hsubD⟩ := hdown C hC' hunsat
            exact ⟨D, union_subset_union_right hds_sub hD, hsubD⟩
        · intro D hD
          rcases mem_union.mp hD with hDΓ | hDds'
          · obtain ⟨C, hC, hunsat, hsubC⟩ := hup D (mem_union_left _ hDΓ)
            exact ⟨C, hΦk1 ▸ mem_insert_of_mem hC, hunsat, hsubC⟩
          · rcases hup' D hDds' with hDds | hsubk
            · obtain ⟨C, hC, hunsat, hsubC⟩ := hup D (mem_union_right _ hDds)
              exact ⟨C, hΦk1 ▸ mem_insert_of_mem hC, hunsat, hsubC⟩
            · exact ⟨cs[k], hΦk1 ▸ mem_insert_self _ _, hsatk, hsubk⟩
  obtain ⟨ds, hdslen, hdderiv, hdown, hup⟩ := hbuild cs.length le_rfl
  have hbot_unsat : ¬ SatisfiesClause α (∅ : Finset (Literal V)) := fun h => by
    obtain ⟨l, hl, -⟩ := satisfiesClause_iff.mp h; simp at hl
  have hbot' : (∅ : Finset (Literal V)) ∈ restrictFormula α Γ ∪ ds.toFinset := by
    obtain ⟨D, hD, hsub⟩ := hdown ∅ (by simpa using hbot) hbot_unsat
    have hDempty : D = ∅ := by
      have hem : restrictClause α (∅ : Finset (Literal V)) = ∅ :=
        Finset.subset_empty.mp (restrictClause_subset α ∅)
      rw [hem] at hsub
      exact Finset.subset_empty.mp hsub
    rwa [hDempty] at hD
  refine ⟨traceOfClauses (restrictFormula α Γ) ds,
    isResProof_iff.mpr (isClauseProof_traceOfClauses hdderiv hbot'),
    by simp; omega, ?_⟩
  intro Φ hΦ D hD
  obtain ⟨i, -, rfl⟩ := mem_traceOfClauses_iff.mp hΦ
  have hD_in : D ∈ restrictFormula α Γ ∪ ds.toFinset := by
    rcases mem_union.mp hD with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _
        (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp h)))
  obtain ⟨C, hC, hunsat, hsub⟩ := hup D hD_in
  rw [List.take_length] at hC
  refine ⟨C, ?_, hunsat, hsub⟩
  rw [traceOfClauses_getLast]
  exact hC

/-- Resolution proof size is nonincreasing under partial-assignment restrictions:
For every formula `Γ` and every partial assignment `α`, `size_Res(Γ|_α) ≤ size_Res(Γ)`. -/
theorem resolution_under_restrictions (Γ : ClauseSet V) (α : PartialAssign V) :
    sizeRes (restrictFormula α Γ) ≤ sizeRes Γ := by
  refine le_sizeRes_of_forall fun pf hpf => ?_
  obtain ⟨pf', hpf', hlen, -⟩ := hpf.restrict α
  exact (sizeRes_le_of_proof hpf').trans (ENat.natCast_le_natCast.mpr hlen)

/-- Every resolution proof of `Γ` can be restricted without increasing size so that all variables
in the proof belong to `varsFormula Γ`. -/
lemma IsResProof.restrict_to_vars {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsResProof Γ pf) :
    ∃ pf', IsResProof Γ pf' ∧ pf'.length ≤ pf.length ∧ ProofNoNewVars Γ pf' := by
  let α : PartialAssign V := fun v => if v ∈ varsFormula Γ then none else some true
  have hΓeq : restrictFormula α Γ = Γ :=
    restrictFormula_eq_self fun v hv => by simp only [α, hv, ↓reduceIte]
  obtain ⟨pf', hpf', hlen, hsub⟩ := hpf.restrict α
  rw [hΓeq] at hpf'
  refine ⟨pf', hpf', hlen, proofNoNewVars_iff.mpr fun Φ hΦ v hv => ?_⟩
  obtain ⟨D, hD, hvD⟩ := mem_varsFormula.mp hv
  obtain ⟨C, -, hunsat, hDC⟩ := hsub Φ hΦ D hD
  obtain ⟨b, hvb⟩ := mem_varsClause.mp hvD
  obtain ⟨hvbC, hne⟩ := mem_restrictClause.mp (hDC hvb)
  by_contra hvΓ
  have hαv : α v = some true := by simp only [α, hvΓ, ↓reduceIte]
  cases b
  · simp [hαv] at hne
  · exact hunsat (satisfiesClause_iff.mpr ⟨(v, true), hvbC, satisfiesLit_iff.mpr hαv⟩)

/-- Every `SBC⁻` proof size is bounded above by the resolution proof size. -/
lemma sizeSBCNoNew_le_sizeRes (Γ : ClauseSet V) : sizeSBCNoNew Γ ≤ sizeRes Γ := by
  refine le_sizeRes_of_forall fun pf hpf => ?_
  obtain ⟨pf', hpf', hlen, hvars⟩ := hpf.restrict_to_vars
  have hsbc : IsSBCNoNewVarProof Γ pf' :=
    isSBCNoNewVarProof_iff.mpr
      ⟨isSBCProof_iff.mpr ((isResProof_iff.mp hpf').mono_step fun _ _ h =>
        isSBCStep_iff.mpr (Or.inl h)), hvars⟩
  exact (sizeSBCNoNew_le_of_proof hsbc).trans (ENat.natCast_le_natCast.mpr hlen)

end ResolutionRestrictions

/-! ### Completeness and `2^(|var(Γ)| + 1)` size upper bound for Resolution -/

section ResolutionCompleteness

variable {V : Type*} [DecidableEq V]

private lemma varsFormula_restrictFormula_single {Γ : ClauseSet V} {v : V} {b : Bool} :
    varsFormula (restrictFormula (fun u => if u = v then some b else none) Γ) ⊆
      (varsFormula Γ).erase v := by
  intro u hu
  obtain ⟨D, hD, huD⟩ := mem_varsFormula.mp hu
  obtain ⟨C, hC, hunsat, rfl⟩ := mem_restrictFormula.mp hD
  obtain ⟨b', hb'⟩ := mem_varsClause.mp huD
  obtain ⟨hb'C, hne⟩ := mem_restrictClause.mp hb'
  refine mem_erase.mpr ⟨?_, mem_varsFormula.mpr ⟨C, hC, mem_varsClause.mpr ⟨b', hb'C⟩⟩⟩
  rintro rfl
  cases b' <;> cases b
  · exact hunsat (satisfiesClause_iff.mpr ⟨(u, false), hb'C, by simp [satisfiesLit_iff]⟩)
  · simp at hne
  · simp at hne
  · exact hunsat (satisfiesClause_iff.mpr ⟨(u, true), hb'C, by simp [satisfiesLit_iff]⟩)

private lemma not_formulaSat_restrict_single {Γ : ClauseSet V} {v : V} {b : Bool}
    (hunsat : ¬ ClauseSet.Satisfiable Γ) :
    ¬ ClauseSet.Satisfiable
      (restrictFormula (fun u => if u = v then some b else none) Γ) := fun hsat => by
  obtain ⟨σ, hσ⟩ := hsat
  refine hunsat (⟨Function.update σ v b, fun C hC => ?_⟩)
  by_cases hvb : (v, b) ∈ C
  · exact ⟨(v, b), hvb, by simp⟩
  · have hnot : ¬ SatisfiesClause (fun u => if u = v then some b else none) C := fun hsatC => by
      obtain ⟨⟨u, b'⟩, huC, hsat'⟩ := satisfiesClause_iff.mp hsatC
      rw [satisfiesLit_iff] at hsat'
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, Option.some.injEq] at hsat'
        subst hsat'
        exact hvb huC
      · simp [huv] at hsat'
    have hmem : restrictClause (fun u => if u = v then some b else none) C ∈
        restrictFormula (fun u => if u = v then some b else none) Γ :=
      mem_restrictFormula.mpr ⟨C, hC, hnot, rfl⟩
    obtain ⟨⟨u, b'⟩, huR, hsat'⟩ := hσ _ hmem
    obtain ⟨huC, hne⟩ := mem_restrictClause.mp huR
    have huv : u ≠ v := by
      rintro rfl
      cases b' <;> cases b <;> simp_all
    exact ⟨(u, b'), huC, by simpa [Function.update_of_ne huv] using hsat'⟩

/-- Inserting a literal of a variable not occurring in a nontautological clause preserves
nontautologicality. -/
lemma isNontaut_insert_fresh {C : Finset (Literal V)} {l : Literal V}
    (hC : IsNontaut C) (hfresh : l.1 ∉ varsClause C) : IsNontaut (insert l C) := by
  rw [isNontaut_iff]
  intro m hm hmn
  rcases mem_insert.mp hm with rfl | hmC <;> rcases mem_insert.mp hmn with hmnl | hmnC
  · rcases m with ⟨v, b⟩
    simp [Std.Sat.Literal.negate] at hmnl
  · exact hfresh (mem_varsClause.mpr ⟨!m.2, hmnC⟩)
  · have hm_eq : m = l.negate := by
      have := congrArg Std.Sat.Literal.negate hmnl
      simpa [negate_negate] using this
    have hneg_eq : l.negate = (l.1, !l.2) := rfl
    exact hfresh (mem_varsClause.mpr ⟨!l.2, hneg_eq ▸ hm_eq ▸ hmC⟩)
  · exact isNontaut_iff.mp hC m hmC hmnC

private lemma lift_res_derivation {Γ : ClauseSet V} {v : V} {b : Bool}
    {ds : List (Finset (Literal V))}
    (hderiv : IsClauseDerivation IsResStep
      (restrictFormula (fun u => if u = v then some b else none) Γ) ds)
    (hv_ds : ∀ D ∈ ds, v ∉ varsClause D) :
    ∃ cs : List (Finset (Literal V)),
      cs.length ≤ ds.length ∧
      IsClauseDerivation IsResStep Γ cs ∧
      ∀ D ∈ restrictFormula (fun u => if u = v then some b else none) Γ ∪ ds.toFinset,
        ∃ C ∈ Γ ∪ cs.toFinset, D ⊆ C ∧ C ⊆ insert (v, !b) D := by
  set α : PartialAssign V := fun u => if u = v then some b else none
  have hv_all : ∀ D ∈ restrictFormula α Γ ∪ ds.toFinset, v ∉ varsClause D := by
    intro D hD hvD
    rcases mem_union.mp hD with hDΓ | hDds
    · have := varsFormula_restrictFormula_single (mem_varsFormula.mpr ⟨D, hDΓ, hvD⟩)
      exact (mem_erase.mp this).1 rfl
    · exact hv_ds D (List.mem_toFinset.mp hDds) hvD
  have hbuild : ∀ k (hk : k ≤ ds.length),
      ∃ cs : List (Finset (Literal V)),
        cs.length ≤ k ∧
        IsClauseDerivation IsResStep Γ cs ∧
        ∀ D ∈ restrictFormula α Γ ∪ (ds.take k).toFinset,
          ∃ C ∈ Γ ∪ cs.toFinset, D ⊆ C ∧ C ⊆ insert (v, !b) D := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], le_rfl, IsClauseDerivation.nil _ _, ?_⟩
      intro D hD
      simp only [List.take_zero, List.toFinset_nil, union_empty] at hD
      obtain ⟨C, hC, -, rfl⟩ := mem_restrictFormula.mp hD
      refine ⟨C, mem_union_left _ hC, restrictClause_subset α C, fun l hl => ?_⟩
      by_cases hl' : l ∈ restrictClause α C
      · exact mem_insert_of_mem hl'
      · have hfal : α l.1 = some (!l.2) := by
          by_contra hne
          exact hl' (mem_restrictClause.mpr ⟨hl, hne⟩)
        by_cases hlv : l.1 = v
        · rcases l with ⟨u, b'⟩
          dsimp at hlv
          subst hlv
          simp only [α, ↓reduceIte, Option.some.injEq] at hfal
          have hb' : b' = !b := by cases b <;> cases b' <;> first | rfl | cases hfal
          subst hb'
          exact mem_insert_self _ _
        · simp only [α, hlv, ↓reduceIte] at hfal
          cases hfal
    | succ k ih =>
      intro hk
      have hlt : k < ds.length := Nat.lt_of_succ_le hk
      obtain ⟨cs, hcslen, hcsderiv, hlift⟩ := ih (Nat.le_of_lt hlt)
      set Ψk := restrictFormula α Γ ∪ (ds.take k).toFinset
      have hstepk : IsResStep Ψk ds[k] := isClauseDerivation_iff.mp hderiv k hlt
      have hv_k : v ∉ varsClause ds[k] := hv_ds ds[k] (List.getElem_mem hlt)
      have hstep_lift : ∃ C, IsResStep (Γ ∪ cs.toFinset) C ∧
          ds[k] ⊆ C ∧ C ⊆ insert (v, !b) ds[k] := by
        rcases isResStep_iff.mp hstepk with ⟨D₁, hD₁, D₂, hD₂, x, hRes⟩ | ⟨E, hE, hW⟩
        · obtain ⟨hx₁, hx₂, hnt, hReq⟩ := isResolvent_iff.mp hRes
          obtain ⟨C₁, hC₁, hD₁C₁, hC₁sub⟩ := hlift D₁ hD₁
          obtain ⟨C₂, hC₂, hD₂C₂, hC₂sub⟩ := hlift D₂ hD₂
          have hxv : x ≠ v := by
            intro hxv
            subst hxv
            have hD₁in : D₁ ∈ restrictFormula α Γ ∪ ds.toFinset := by
              rcases mem_union.mp hD₁ with h | h
              · exact mem_union_left _ h
              · exact mem_union_right _
                  (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp h)))
            exact hv_all D₁ hD₁in (mem_varsClause.mpr ⟨true, hx₁⟩)
          let R' := C₁.erase (x, true) ∪ C₂.erase (x, false)
          have hsub₁ : ds[k] ⊆ R' := by
            rw [hReq]
            intro l hl
            rcases mem_union.mp hl with hl₁ | hl₂
            · obtain ⟨hne, hlD₁⟩ := mem_erase.mp hl₁
              exact mem_union_left _ (mem_erase.mpr ⟨hne, hD₁C₁ hlD₁⟩)
            · obtain ⟨hne, hlD₂⟩ := mem_erase.mp hl₂
              exact mem_union_right _ (mem_erase.mpr ⟨hne, hD₂C₂ hlD₂⟩)
          have hsub₂ : R' ⊆ insert (v, !b) ds[k] := by
            intro l hl
            rcases mem_union.mp hl with hl₁ | hl₂
            · obtain ⟨hne, hlC₁⟩ := mem_erase.mp hl₁
              rcases mem_insert.mp (hC₁sub hlC₁) with rfl | hlD₁
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (hReq ▸ mem_union_left _ (mem_erase.mpr ⟨hne, hlD₁⟩))
            · obtain ⟨hne, hlC₂⟩ := mem_erase.mp hl₂
              rcases mem_insert.mp (hC₂sub hlC₂) with rfl | hlD₂
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (hReq ▸ mem_union_right _ (mem_erase.mpr ⟨hne, hlD₂⟩))
          have hR'nt : IsNontaut R' :=
            (isNontaut_insert_fresh (hReq ▸ hnt) hv_k).subset hsub₂
          exact ⟨R', isResStep_iff.mpr (Or.inl ⟨C₁, hC₁, C₂, hC₂, x,
            isResolvent_iff.mpr ⟨hD₁C₁ hx₁, hD₂C₂ hx₂, hR'nt, rfl⟩⟩),
            hsub₁, hsub₂⟩
        · obtain ⟨hEsub, hnt⟩ := isWeakening_iff.mp hW
          obtain ⟨CE, hCE, -, hCEsub⟩ := hlift E hE
          let R' := insert (v, !b) ds[k]
          have hR'nt : IsNontaut R' := isNontaut_insert_fresh hnt hv_k
          have hCER' : CE ⊆ R' := hCEsub.trans (insert_subset_insert _ hEsub)
          exact ⟨R', isResStep_iff.mpr (Or.inr ⟨CE, hCE, isWeakening_iff.mpr ⟨hCER', hR'nt⟩⟩),
            subset_insert _ _, Subset.rfl⟩
      obtain ⟨C, hCstep, hsub₁, hsub₂⟩ := hstep_lift
      refine ⟨cs ++ [C], by simp; omega,
        hcsderiv.append (IsClauseDerivation.singleton hCstep), fun D hD => ?_⟩
      have hD' : D = ds[k] ∨ D ∈ Ψk := by
        rw [union_toFinset_take_succ (restrictFormula α Γ) ds hlt] at hD
        exact mem_insert.mp hD
      rcases hD' with rfl | hDold
      · exact ⟨C, by simp, hsub₁, hsub₂⟩
      · obtain ⟨C', hC', h1, h2⟩ := hlift D hDold
        exact ⟨C', by
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            ← union_assoc]
          exact mem_union_left _ hC', h1, h2⟩
  obtain ⟨cs, hcslen, hcsderiv, hlift⟩ := hbuild ds.length le_rfl
  rw [List.take_length] at hlift
  exact ⟨cs, hcslen, hcsderiv, hlift⟩

/-- Refutation completeness of resolution with explicit exponential size upper bound
`size_Res(Γ) ≤ 2^(|var(Γ)| + 1) - 1`. -/
theorem exists_isResProof_le_two_pow :
    ∀ (n : ℕ) {Γ : ClauseSet V}, (varsFormula Γ).card ≤ n → ¬ ClauseSet.Satisfiable Γ →
      ∃ pf, IsResProof Γ pf ∧ pf.length ≤ 2 ^ (n + 1) - 1 := by
  intro n
  induction n with
  | zero =>
    intro Γ hcard hunsat
    have hempty_vars : varsFormula Γ = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hbot : (∅ : Finset (Literal V)) ∈ Γ := by
      by_contra hnbot
      refine hunsat (⟨fun _ => false, fun C hC => ?_⟩)
      have hCne : C.Nonempty := Finset.ne_empty_iff_nonempty.symm.mpr fun h => hnbot (h ▸ hC)
      obtain ⟨l, hl⟩ := hCne
      have hv : l.1 ∈ varsFormula Γ := mem_varsFormula.mpr ⟨C, hC, mem_varsClause.mpr ⟨l.2, hl⟩⟩
      rw [hempty_vars] at hv
      simp at hv
    exact ⟨[Γ], isResProof_singleton_of_empty_mem hbot, by norm_num⟩
  | succ n ih =>
    intro Γ hcard hunsat
    by_cases hle : (varsFormula Γ).card ≤ n
    · obtain ⟨pf, hpf, hlen⟩ := ih hle hunsat
      have hpow : 2 ^ (n + 1) ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact ⟨pf, hpf, hlen.trans (Nat.sub_le_sub_right hpow 1)⟩
    · have hne : (varsFormula Γ).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      have hlift_branch (b : Bool) :
          ∃ cs : List (Finset (Literal V)),
            cs.length + 1 ≤ 2 ^ (n + 1) - 1 ∧
            IsClauseDerivation IsResStep Γ cs ∧
            ((∅ : Finset (Literal V)) ∈ Γ ∪ cs.toFinset ∨
              ({(v, !b)} : Finset (Literal V)) ∈ Γ ∪ cs.toFinset) := by
        set Γb := restrictFormula (fun u => if u = v then some b else none) Γ
        have hkb : (varsFormula Γb).card ≤ n := by
          have hle1 : (varsFormula Γb).card ≤ ((varsFormula Γ).erase v).card :=
            Finset.card_le_card varsFormula_restrictFormula_single
          rw [Finset.card_erase_of_mem hv] at hle1
          omega
        obtain ⟨pf₀, hpf₀, hlen₀⟩ := ih hkb (not_formulaSat_restrict_single hunsat)
        obtain ⟨pf₁, hpf₁, hlen₁, hvars₁⟩ := hpf₀.restrict_to_vars
        obtain ⟨ds, rfl, hdslen, hdderiv, hbot⟩ := (isResProof_iff.mp hpf₁).exists_trace
        have hv_ds : ∀ D ∈ ds, v ∉ varsClause D := by
          intro D hD hvD
          have hΦmem : Γb ∪ ds.toFinset ∈ traceOfClauses Γb ds :=
            mem_traceOfClauses_iff.mpr ⟨ds.length, le_rfl, by simp⟩
          have hvΓb : v ∈ varsFormula Γb :=
            proofNoNewVars_iff.mp hvars₁ _ hΦmem
              (mem_varsFormula.mpr ⟨D, mem_union_right _ (List.mem_toFinset.mpr hD), hvD⟩)
          exact (mem_erase.mp (varsFormula_restrictFormula_single hvΓb)).1 rfl
        obtain ⟨cs, hcslen, hcsderiv, hlift⟩ := lift_res_derivation hdderiv hv_ds
        obtain ⟨C, hCmem, -, hCsub⟩ := hlift ∅ hbot
        have hC_cases : C = ∅ ∨ C = {(v, !b)} := by
          have hsub' : C ⊆ {(v, !b)} := by simpa using hCsub
          rw [Finset.subset_singleton_iff] at hsub'
          exact hsub'
        refine ⟨cs, by omega, hcsderiv, ?_⟩
        rcases hC_cases with rfl | rfl
        · exact Or.inl hCmem
        · exact Or.inr hCmem
      obtain ⟨cs₀, hlen₀, hderiv₀, hres₀⟩ := hlift_branch false
      obtain ⟨cs₁, hlen₁, hderiv₁, hres₁⟩ := hlift_branch true
      have hpow2 : 2 ^ (n + 1) ≥ 2 := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow_step : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
      rcases hres₀ with hbot₀ | hunit₀
      · refine ⟨traceOfClauses Γ cs₀,
          isResProof_iff.mpr (isClauseProof_traceOfClauses hderiv₀ hbot₀), ?_⟩
        rw [traceOfClauses_length]; omega
      · rcases hres₁ with hbot₁ | hunit₁
        · refine ⟨traceOfClauses Γ cs₁,
            isResProof_iff.mpr (isClauseProof_traceOfClauses hderiv₁ hbot₁), ?_⟩
          rw [traceOfClauses_length]; omega
        · have hderiv₁' : IsClauseDerivation IsResStep (Γ ∪ cs₀.toFinset) cs₁ :=
            hderiv₁.mono_axioms (fun hsub h => h.mono hsub) subset_union_left
          have hstep_bot : IsResStep (Γ ∪ (cs₀ ++ cs₁).toFinset) ∅ := by
            refine isResStep_iff.mpr (Or.inl ⟨{(v, true)}, ?_, {(v, false)}, ?_, v,
              isResolvent_iff.mpr ⟨mem_singleton_self _, mem_singleton_self _,
                by simp [isNontaut_empty], by simp⟩⟩)
            · rw [List.toFinset_append, ← union_assoc]
              exact mem_union_left _ (by simpa using hunit₀)
            · rw [List.toFinset_append]
              have hunit₁' : ({(v, false)} : Finset (Literal V)) ∈ Γ ∪ cs₁.toFinset := by
                simpa using hunit₁
              rcases mem_union.mp hunit₁' with h | h
              · exact mem_union_left _ h
              · exact mem_union_right _ (mem_union_right _ h)
          have hderiv_all : IsClauseDerivation IsResStep Γ ((cs₀ ++ cs₁) ++ [∅]) :=
            (hderiv₀.append hderiv₁').append (IsClauseDerivation.singleton hstep_bot)
          refine ⟨traceOfClauses Γ ((cs₀ ++ cs₁) ++ [∅]),
            isResProof_iff.mpr (isClauseProof_traceOfClauses hderiv_all (by simp)), ?_⟩
          rw [traceOfClauses_length]
          simp only [List.length_append, List.length_singleton]
          omega

/-- For every unsatisfiable formula `Γ`, `size_Res(Γ) ≤ 2^(|var(Γ)| + 1)`. -/
theorem sizeRes_le_two_pow_vars {Γ : ClauseSet V} (hunsat : ¬ ClauseSet.Satisfiable Γ) :
    sizeRes Γ ≤ ((2 ^ ((varsFormula Γ).card + 1) : ℕ) : ℕ∞) := by
  obtain ⟨pf, hpf, hlen⟩ := exists_isResProof_le_two_pow (varsFormula Γ).card le_rfl hunsat
  exact (sizeRes_le_of_proof hpf).trans (ENat.natCast_le_natCast.mpr (hlen.trans (Nat.sub_le _ _)))

/-- Every unsatisfiable formula has finite `SBC⁻` proof size at most `2^(|var(Γ)| + 1)`. -/
theorem sizeSBCNoNew_le_two_pow_vars {Γ : ClauseSet V} (hunsat : ¬ ClauseSet.Satisfiable Γ) :
    sizeSBCNoNew Γ ≤ ((2 ^ ((varsFormula Γ).card + 1) : ℕ) : ℕ∞) :=
  (sizeSBCNoNew_le_sizeRes Γ).trans (sizeRes_le_two_pow_vars hunsat)

end ResolutionCompleteness

end Cslib.Logics.Propositional.Redundancy
