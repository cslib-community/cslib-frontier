/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph.BridgeCycleRank
public import CslibFrontier.Logics.Propositional.Resolution.Regular
public import CslibFrontier.Logics.Propositional.Resolution.TotalSpace
public import CslibFrontier.Logics.Propositional.Resolution.TseitinAutomatability.SingleDefect
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Tactic.Linarith

/-!
# Regular Resolution DAG reachability and single-defect charge transitions

Internal reachability, regularity, residual-charge update, and non-bridge coset-halving lemmas
supporting the bridgeless `2 ^ Ω(tw(G))` regular Resolution lower bound.

## Main definitions

* `Cslib.Logic.PL.Tseitin.DAGReach`: reachability along steps of a `CNF.ResolutionDAG` recording
  resolved pivot variables.
* `Cslib.Logic.PL.Tseitin.vertsBelow`: vertices whose Tseitin parity axioms appear at leaves
  reachable below a node of a regular refutation DAG.

## References

* [D. Itsykson, P. Smirnov, *Resolution Is Automatable on Tseitin Formulas*,
  ECCC TR26-332][ItsyksonSmirnov2026]
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset Cslib.Multigraph

section RegularDAGHelpers

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Reachability of node `j` below node `i` along the DAG steps of `P`, tracking resolved pivots. -/
inductive DAGReach {φ : CNF E} (P : CNF.ResolutionDAG φ) :
    Fin P.size → Fin P.size → List E → Prop
  | refl (i : Fin P.size) : DAGReach P i i []
  | left {i j : Fin P.size} {e : E} {l r : Fin i.val} {vs : List E} :
      P.step i = .resolve e l r →
      DAGReach P ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ j vs →
      DAGReach P i j (e :: vs)
  | right {i j : Fin P.size} {e : E} {l r : Fin i.val} {vs : List E} :
      P.step i = .resolve e l r →
      DAGReach P ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ j vs →
      DAGReach P i j (e :: vs)

omit [Fintype E] in
/-- Concatenate a `DAGReach` prefix from `i` to `j` with a `DAGPath` from `j`. -/
theorem dagReach_append_path {φ : CNF E} {P : CNF.ResolutionDAG φ}
    {i j : Fin P.size} {us vs : List E}
    (hr : DAGReach P i j us) (hp : P.DAGPath j vs) : P.DAGPath i (us ++ vs) := by
  induction hr with
  | refl _ => exact hp
  | left hm _ ih => exact .resolve_left hm (ih hp)
  | right hm _ ih => exact .resolve_right hm (ih hp)

omit [Fintype E] in
/-- Extend a `DAGReach` prefix from `r` to `i` into `i`'s left child along a `resolve` step. -/
theorem dagReach_append_left {φ : CNF E} {P : CNF.ResolutionDAG φ}
    {r i : Fin P.size} {e : E} {l' r' : Fin i.val} {pre : List E}
    (hpre : DAGReach P r i pre) (hm : P.step i = .resolve e l' r') :
    DAGReach P r ⟨l'.val, Nat.lt_trans l'.isLt i.isLt⟩ (pre ++ [e]) := by
  induction hpre with
  | refl _ => exact .left hm (.refl _)
  | left hm' _ ih => exact .left hm' (ih hm)
  | right hm' _ ih => exact .right hm' (ih hm)

omit [Fintype E] in
/-- Extend a `DAGReach` prefix from `r` to `i` into `i`'s right child along a `resolve` step. -/
theorem dagReach_append_right {φ : CNF E} {P : CNF.ResolutionDAG φ}
    {r i : Fin P.size} {e : E} {l' r' : Fin i.val} {pre : List E}
    (hpre : DAGReach P r i pre) (hm : P.step i = .resolve e l' r') :
    DAGReach P r ⟨r'.val, Nat.lt_trans r'.isLt i.isLt⟩ (pre ++ [e]) := by
  induction hpre with
  | refl _ => exact .right hm (.refl _)
  | left hm' _ ih => exact .left hm' (ih hm)
  | right hm' _ ih => exact .right hm' (ih hm)

omit [Fintype E] in
/-- Every node in a `ResolutionDAG` admits at least one `DAGPath` to an axiom leaf. -/
theorem exists_dagPath_from {φ : CNF E} (P : CNF.ResolutionDAG φ) (i : Fin P.size) :
    ∃ vs, P.DAGPath i vs := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    cases hst : P.step i with
    | mem c => exact ⟨[], .mem hst⟩
    | resolve e l r =>
      obtain ⟨vs, hvs⟩ := ih ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ l.isLt
      exact ⟨e :: vs, .resolve_left hst hvs⟩

omit [Fintype E] in
/-- In a regular DAG, the variable resolved at node `u` cannot appear in any prefix reaching `u`. -/
theorem not_mem_pre_of_step_resolve {φ : CNF E} {P : CNF.ResolutionDAG φ}
    (hreg : P.IsRegular) {u : Fin P.size} {pre : List E}
    (hpre : DAGReach P P.root u pre) {e : E} {l r : Fin u.val}
    (hm : P.step u = .resolve e l r) : e ∉ pre := by
  intro he
  obtain ⟨tail, htail⟩ := exists_dagPath_from P ⟨l.val, Nat.lt_trans l.isLt u.isLt⟩
  have hnd := List.nodup_append.1 (hreg _ (dagReach_append_path hpre (.resolve_left hm htail)))
  exact hnd.2.2 e he e List.mem_cons_self rfl

omit [Fintype E] in
/-- Regularity invariant: if `P` is regular and a prefix from `P.root` to `u` resolves edge set `F`,
then no edge in `F` is ever resolved below `u`, and consequently every literal `(f, b)` with
`f ∈ F` appearing in any clause reachable below `u` must survive in `P.clause u`. -/
theorem mem_clause_of_dagReach_regular {φ : CNF E} {P : CNF.ResolutionDAG φ}
    (hreg : P.IsRegular) {u w : Fin P.size} {pre mid : List E}
    (hpre : DAGReach P P.root u pre) (hmid : DAGReach P u w mid)
    {l : Literal E} (hl : l ∈ P.clause w) (hlF : l.1 ∈ pre) : l ∈ P.clause u := by
  have hstep : ∀ {i : Fin P.size} {e : E} {l' r' : Fin i.val} {pre' : List E},
      DAGReach P P.root i pre' → P.step i = .resolve e l' r' → l.1 ∈ pre' →
      (l ∈ P.clause ⟨l'.val, Nat.lt_trans l'.isLt i.isLt⟩ ∨
        l ∈ P.clause ⟨r'.val, Nat.lt_trans r'.isLt i.isLt⟩) → l ∈ P.clause i := by
    intro i e l' r' pre' hpre' hm hlF' hlr
    have hne : l.1 ≠ e := fun heq => not_mem_pre_of_step_resolve hreg hpre' hm (heq ▸ hlF')
    rw [CNF.ResolutionDAG.clause, dagClause_resolve _ hm, Clause.mem_resolvent]
    exact hlr.elim (fun h => Or.inl ⟨h, fun he => hne (congrArg Prod.fst he)⟩)
      (fun h => Or.inr ⟨h, fun he => hne (congrArg Prod.fst he)⟩)
  induction hmid generalizing pre with
  | refl _ => exact hl
  | @left _ _ _ _ _ _ hm _ ih =>
    exact hstep hpre hm hlF
      (Or.inl (ih (dagReach_append_left hpre hm) hl (List.mem_append_left _ hlF)))
  | @right _ _ _ _ _ _ hm _ ih =>
    exact hstep hpre hm hlF
      (Or.inr (ih (dagReach_append_right hpre hm) hl (List.mem_append_left _ hlF)))

open scoped Classical in
/-- Vertices whose axioms appear as leaves reachable below node `u` in `P`. -/
noncomputable def vertsBelow {ends : E → Sym2 V} {χ : V → Bool}
    (P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)) (u : Fin P.size) : Finset V :=
  Finset.univ.filter fun v =>
    ∃ (w : Fin P.size) (mid : List E) (c : Clause E),
      DAGReach P u w mid ∧ P.step w = .mem c ∧ c ∈ CNF.parityOnEq (incidence ends v) (χ v)

/-- The constraints of `vertsBelow P u` semantically imply `P.clause u`. -/
theorem implies_vertsBelow {ends : E → Sym2 V} {χ : V → Bool}
    (P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)) (u : Fin P.size) :
    Implies ends χ (vertsBelow P u) (P.clause u) := by
  induction u using WellFoundedLT.induction with
  | _ u ih =>
    have hval := P.valid u
    cases hst : P.step u with
    | mem c =>
      simp only [DAGStepValid, hst] at hval
      obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hval
      have hv_mem : v ∈ vertsBelow P u := by
        classical
        exact Finset.mem_filter.2 ⟨Finset.mem_univ v, u, [], c, .refl u, hst, hv⟩
      intro σ hσ
      rw [CNF.ResolutionDAG.clause, dagClause_mem _ hst]
      exact (CNF.eval_eq_true_iff σ _).1
        ((CNF.eval_parityOnEq_eq_true_iff _ _ σ).2 (hσ v hv_mem)) c hv
    | resolve e l r =>
      let il : Fin P.size := ⟨l.val, Nat.lt_trans l.isLt u.isLt⟩
      let ir : Fin P.size := ⟨r.val, Nat.lt_trans r.isLt u.isLt⟩
      have hsubL : vertsBelow P il ⊆ vertsBelow P u := fun v hv => by
        classical
        obtain ⟨-, w, mid, c, hr, hsw, hc⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_filter.2 ⟨Finset.mem_univ v, w, e :: mid, c, .left hst hr, hsw, hc⟩
      have hsubR : vertsBelow P ir ⊆ vertsBelow P u := fun v hv => by
        classical
        obtain ⟨-, w, mid, c, hr, hsw, hc⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_filter.2 ⟨Finset.mem_univ v, w, e :: mid, c, .right hst hr, hsw, hc⟩
      rw [CNF.ResolutionDAG.clause, dagClause_resolve _ hst]
      exact ((ih il l.isLt).mono hsubL).resolvent ((ih ir r.isLt).mono hsubR) e |>.mono
        (Finset.union_subset Finset.Subset.rfl Finset.Subset.rfl)

/-- Every clause falsified by an assignment `σ` matches its literal polarity on `clauseVars c`. -/
theorem singleDefectExt_subset_of_eval_false {ends : E → Sym2 V} {χ : V → Bool}
    (v₀ : V) (c : Clause E) :
    ((singleDefectSet ends χ v₀).filter fun σ => c.eval σ = false).card ≤
      (cycleSpace ends (CNF.clauseVars c)).card := by
  classical
  rcases ((singleDefectSet ends χ v₀).filter fun σ => c.eval σ = false).eq_empty_or_nonempty with
    hemp | ⟨σ₀, hσ₀⟩
  · simp [hemp]
  · have hσ₀_f : c.eval σ₀ = false := (Finset.mem_filter.1 hσ₀).2
    have hsub : ((singleDefectSet ends χ v₀).filter fun σ => c.eval σ = false) ⊆
        singleDefectExt ends χ v₀ (CNF.clauseVars c) σ₀ := by
      intro σ hσ
      obtain ⟨hσ_set, hσ_f⟩ := Finset.mem_filter.1 hσ
      rw [singleDefectExt, Finset.mem_filter]
      refine ⟨hσ_set, fun e he => ?_⟩
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 he
      have hl' : l ∈ c := List.mem_toFinset.1 hl
      have h1 := (Clause.eval_eq_false_iff σ c).1 hσ_f l hl'
      have h0 := (Clause.eval_eq_false_iff σ₀ c).1 hσ₀_f l hl'
      exact h1.trans h0.symm
    exact (Finset.card_le_card hsub).trans (card_singleDefectExt_le ends χ v₀ _ σ₀)

/-- Restricting a `singleDefectExt` coset filtered by `hitsHeavy` from `insert e F` to `F` drops the
assignment constraint on `e` when `e ∉ F`. -/
theorem singleDefectExt_filter_insert_subset {ends : E → Sym2 V} {χ : V → Bool}
    {v₀ : V} {F : Finset E} {α : E → Bool} {e : E} (heF : e ∉ F) (bit : Bool)
    {hitsHeavy : (E → Bool) → Prop} [DecidablePred hitsHeavy] :
    (singleDefectExt ends χ v₀ (insert e F) (Function.update α e bit)).filter hitsHeavy ⊆
      (singleDefectExt ends χ v₀ F α).filter hitsHeavy := by
  intro σ hσ
  obtain ⟨hext, hhit⟩ := Finset.mem_filter.1 hσ
  obtain ⟨hset, hag⟩ := Finset.mem_filter.1 hext
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hset, fun f hf => ?_⟩, hhit⟩
  have hne : f ≠ e := fun h => heF (h ▸ hf)
  simpa [hne] using hag f (Finset.mem_insert_of_mem hf)

/-- Lifting lemma for walks in `graphWithout ends (insert e Fc)` starting inside a component
`Ubig ∈ components ends F`: when every edge of `F` incident to `Ubig` lies in `Fc`, any walk
starting in `Ubig` stays in `Ubig` and avoids `insert e F`. -/
theorem walk_lift_insert_of_inc_sub {ends : E → Sym2 V} {F Fc : Finset E} {e : E}
    {Ubig : Finset V} (hUbig : Ubig ∈ components ends F)
    (hF_inc_sub : ∀ x ∈ Ubig, ∀ f ∈ incidence ends x, f ∈ F → f ∈ Fc)
    {r s : V} (q : (graphWithout ends (insert e Fc)).Walk r s) (hr : r ∈ Ubig) :
    (graphWithout ends (insert e F)).Reachable r s ∧ s ∈ Ubig := by
  induction q with
  | nil => exact ⟨SimpleGraph.Reachable.refl _, hr⟩
  | @cons r' s' t' hrs' q' ihq =>
    obtain ⟨hner, f, hfNot, hfends⟩ := hrs'
    have hfNotF : f ∉ F := fun hfF =>
      hfNot (Finset.mem_insert_of_mem
        (hF_inc_sub r' hr f ((mem_incidence_of_ends_eq hfends).2 ⟨Or.inl rfl, hner⟩) hfF))
    have hfNotIns : f ∉ insert e F := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hfNot (h ▸ Finset.mem_insert_self e Fc), hfNotF⟩
    have hs'U : s' ∈ Ubig := by
      obtain ⟨u₀, -, hu₀⟩ := Finset.mem_image.1 hUbig
      rw [← hu₀] at hr ⊢
      exact mem_compOf.2 ((mem_compOf.1 hr).trans
        (SimpleGraph.Adj.reachable (G := graphWithout ends F) ⟨hner, f, hfNotF, hfends⟩))
    obtain ⟨hreach', ht'U⟩ := ihq hs'U
    exact ⟨(SimpleGraph.Adj.reachable (G := graphWithout ends (insert e F))
      ⟨hner, f, hfNotIns, hfends⟩).trans hreach', ht'U⟩

/-- At an axiom leaf `u` of a regular refutation DAG, the invariant of a large odd component
`Ubig` with `2 * k < (Ubig ∩ W).card` cannot hold when all other components are evenly charged. -/
theorem not_step_mem_of_big_odd_comp {ends : E → Sym2 V} {χ : V → Bool}
    {W Ubig : Finset V} {k : ℕ} (hk1 : 1 ≤ k)
    {P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)} {u : Fin P.size}
    {F : Finset E} {α : E → Bool} {c : Clause E} (hst : P.step u = .mem c)
    (hfals : ∀ l ∈ P.clause u, l.1 ∈ F ∧ α l.1 = !l.2)
    (hUcard : 2 * k < (Ubig ∩ W).card)
    (hUeven : ∀ U ∈ components ends F, U ≠ Ubig → residualCharge ends χ U α = false) : False := by
  have hval := P.valid u
  simp only [DAGStepValid, hst] at hval
  obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hval
  have hinc_sub : incidence ends v ⊆ F := fun e he => by
    obtain ⟨y, hy⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hv
    have hl : (e, !y e) ∈ P.clause u := by
      rw [CNF.ResolutionDAG.clause, dagClause_mem _ hst, hy]
      exact Clause.mem_exclude.2 ⟨he, rfl⟩
    exact (hfals _ hl).1
  have hcomp_v : compOf ends F v = {v} := by
    ext x
    rw [mem_compOf, Finset.mem_singleton]
    refine ⟨fun ⟨p⟩ => ?_, ?_⟩
    · cases p with
      | nil => rfl
      | @cons _ y _ hvy _ =>
        obtain ⟨hne, e, heF, hab⟩ := hvy
        exact absurd (hinc_sub ((mem_incidence_of_ends_eq hab).2 ⟨Or.inl rfl, hne⟩)) heF
    · rintro rfl
      exact SimpleGraph.Reachable.refl _
  have hne_big : compOf ends F v ≠ Ubig := fun heq => by
    have h1 : (Ubig ∩ W).card ≤ 1 := by
      rw [← heq, hcomp_v]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_singleton v).le
    omega
  have heven_v : residualCharge ends χ {v} α = false := by
    rw [← hcomp_v]
    exact hUeven _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)) hne_big
  have hc_f : c.eval α = false := by
    rw [Clause.eval_eq_false_iff]
    intro l hl
    have hl' : l ∈ P.clause u := by
      rw [CNF.ResolutionDAG.clause, dagClause_mem _ hst]
      exact hl
    exact (hfals l hl').2
  have hneq : Cslib.parityOn (incidence ends v) α ≠ χ v := fun heq => by
    have ht := (CNF.eval_eq_true_iff α _).1
      ((CNF.eval_parityOnEq_eq_true_iff _ _ α).2 heq) c hv
    rw [ht] at hc_f
    exact Bool.false_ne_true hc_f.symm
  have hodd_v : residualCharge ends χ {v} α = true := by
    rw [residualCharge, edgeCut_singleton, Cslib.parityOn_singleton]
    cases h1 : χ v <;> cases h2 : Cslib.parityOn (incidence ends v) α <;> simp_all
  rw [heven_v] at hodd_v
  exact Bool.false_ne_true hodd_v

/-- Under the unique-odd-component invariant at a regular DAG node `u`, every vertex of `Ubig` lies
in `vertsBelow P u`, and therefore every `F`-edge incident to `Ubig` appears in
`CNF.clauseVars (P.clause u)`. -/
theorem inc_F_subset_clauseVars_of_big_odd_comp {ends : E → Sym2 V} {χ : V → Bool}
    {P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)} (hreg : P.IsRegular)
    {u : Fin P.size} {pre : List E} {α : E → Bool} {Ubig : Finset V}
    (hpre : DAGReach P P.root u pre)
    (hfals : ∀ l ∈ P.clause u, l.1 ∈ pre.toFinset ∧ α l.1 = !l.2)
    (hUbig : Ubig ∈ components ends pre.toFinset)
    (hUodd : residualCharge ends χ Ubig α = true)
    (hUeven : ∀ U ∈ components ends pre.toFinset, U ≠ Ubig → residualCharge ends χ U α = false) :
    ∀ x ∈ Ubig, ∀ f ∈ incidence ends x, f ∈ pre.toFinset → f ∈ CNF.clauseVars (P.clause u) := by
  classical
  let F : Finset E := pre.toFinset
  have hUbig_below : Ubig ⊆ vertsBelow P u := by
    intro x hx
    have hcx : compOf ends F x = Ubig := by
      obtain ⟨u₀, -, hu₀⟩ := Finset.mem_image.1 hUbig
      exact hu₀ ▸ compOf_eq_of_mem (hu₀ ▸ hx)
    obtain ⟨σx, hσx⟩ := singleDefectExt_nonempty_of_residualCharge
      (ends := ends) (χ := χ) (v₀ := x) (F := F) (α := α)
      (hcx ▸ hUodd) (fun U hU hne => hUeven U hU (hcx ▸ hne))
    obtain ⟨hσx_set, hσx_ag⟩ := Finset.mem_filter.1 hσx
    have hσx_par := (Finset.mem_filter.1 hσx_set).2
    have hcu_false : (P.clause u).eval σx = false := by
      rw [Clause.eval_eq_false_iff]
      intro lit hlit
      have hfl := hfals lit hlit
      rw [hσx_ag lit.1 hfl.1]
      exact hfl.2
    by_contra hxnot
    have hsat : ∀ v ∈ vertsBelow P u, Cslib.parityOn (incidence ends v) σx = χ v := fun v hv => by
      have hne : v ≠ x := fun h => hxnot (h ▸ hv)
      simpa [hne] using hσx_par v
    have ht := implies_vertsBelow P u σx hsat
    rw [ht] at hcu_false
    exact Bool.false_ne_true hcu_false.symm
  intro x hx f hf hfF
  obtain ⟨-, w, mid, c, hreach_w, hstep_w, hc_par⟩ := Finset.mem_filter.1 (hUbig_below hx)
  obtain ⟨y, rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hc_par
  have hlit_w : (f, !y f) ∈ P.clause w := by
    rw [CNF.ResolutionDAG.clause, dagClause_mem _ hstep_w]
    exact Clause.mem_exclude.2 ⟨hf, rfl⟩
  exact CNF.fst_mem_clauseVars
    (mem_clause_of_dagReach_regular hreg hpre hreach_w hlit_w (List.mem_toFinset.1 hfF))

omit [Fintype E] in
/-- Falsification invariant transfers from a `resolve e l r` node `u` to the child selected by
`side : Bool` under `Function.update α e side`. -/
theorem falsified_child_of_resolve {φ : CNF E} {P : CNF.ResolutionDAG φ}
    {u : Fin P.size} {e : E} {l r : Fin u.val} (hst : P.step u = .resolve e l r)
    {pre : List E} {α : E → Bool} (heNot : e ∉ pre.toFinset)
    (hfals : ∀ lit ∈ P.clause u, lit.1 ∈ pre.toFinset ∧ α lit.1 = !lit.2)
    (side : Bool) :
    let child : Fin P.size := if side then ⟨r.val, Nat.lt_trans r.isLt u.isLt⟩
      else ⟨l.val, Nat.lt_trans l.isLt u.isLt⟩
    ∀ lit ∈ P.clause child,
      lit.1 ∈ (pre ++ [e]).toFinset ∧ Function.update α e side lit.1 = !lit.2 := by
  intro child lit hlit
  have hFins : (pre ++ [e]).toFinset = insert e pre.toFinset := by
    ext x
    simp
  rw [hFins]
  by_cases hle : lit = (e, !side)
  · subst hle
    exact ⟨Finset.mem_insert_self e _, by simp⟩
  · have hlitU : lit ∈ P.clause u := by
      rw [CNF.ResolutionDAG.clause, dagClause_resolve _ hst, Clause.mem_resolvent]
      cases side
      · exact Or.inl ⟨hlit, hle⟩
      · exact Or.inr ⟨hlit, hle⟩
    have h1 := hfals lit hlitU
    have hne : lit.1 ≠ e := fun h => heNot (h ▸ h1.1)
    exact ⟨Finset.mem_insert_of_mem h1.1, by simp [hne, h1.2]⟩

/-- Updating an edge outside `edgeCut ends U` leaves `residualCharge ends χ U α` unchanged. -/
theorem residualCharge_update_of_notMem_edgeCut {ends : E → Sym2 V} {χ : V → Bool}
    {U : Finset V} {α : E → Bool} {e : E} (b : Bool) (heU : e ∉ edgeCut ends U) :
    residualCharge ends χ U (Function.update α e b) = residualCharge ends χ U α := by
  simp only [residualCharge]
  congr 1
  exact Cslib.parityOn_congr fun f hf => by
    have hne : f ≠ e := fun h => heU (h ▸ hf)
    simp [hne]

/-- Updating an edge in `edgeCut ends U` to `bit` flips `residualCharge` relative to `false` by
`bit`. -/
theorem residualCharge_update_of_mem_edgeCut {ends : E → Sym2 V} {χ : V → Bool}
    {U : Finset V} {α : E → Bool} {e : E} (heU : e ∈ edgeCut ends U) (bit : Bool) :
    residualCharge ends χ U (Function.update α e bit) =
      (residualCharge ends χ U (Function.update α e false) ^^ bit) := by
  simp only [residualCharge]
  rw [← Finset.insert_erase heU, Cslib.parityOn_insert (Finset.notMem_erase e _),
    Cslib.parityOn_insert (Finset.notMem_erase e _)]
  have her : Cslib.parityOn ((edgeCut ends U).erase e) (Function.update α e bit) =
      Cslib.parityOn ((edgeCut ends U).erase e) (Function.update α e false) :=
    Cslib.parityOn_congr fun f hf => by
      have hne : f ≠ e := (Finset.mem_erase.1 hf).1
      simp [hne]
  rw [her, Function.update_self, Function.update_self]
  cases Cslib.parityOn U χ <;> cases bit <;>
    cases Cslib.parityOn ((edgeCut ends U).erase e) (Function.update α e false) <;> rfl

/-- When `Cab` is the disjoint union `Ca ∪ Cb` and `e ∉ edgeCut ends Cab`, the residual charges of
`Ca` and `Cb` under `Function.update α e bit` XOR to `residualCharge ends χ Cab α`. -/
theorem residualCharge_union_bridge {ends : E → Sym2 V} {χ : V → Bool}
    {Ca Cb Cab : Finset V} {α : E → Bool} {e : E}
    (hdisj : Disjoint Ca Cb) (hunion : Ca ∪ Cb = Cab) (heNotCab : e ∉ edgeCut ends Cab)
    (bit : Bool) :
    (residualCharge ends χ Ca (Function.update α e bit) ^^
      residualCharge ends χ Cb (Function.update α e bit)) =
      residualCharge ends χ Cab α := by
  have hsd : Cab = symmDiff Ca Cb := by
    rw [← hunion]
    ext x
    simp only [Finset.mem_union, Finset.mem_symmDiff]
    exact ⟨fun h => h.elim (fun h1 => Or.inl ⟨h1, Finset.disjoint_left.1 hdisj h1⟩)
        (fun h2 => Or.inr ⟨h2, Finset.disjoint_right.1 hdisj h2⟩),
      fun h => h.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1)⟩
  have hcut_sd : edgeCut ends Cab = symmDiff (edgeCut ends Ca) (edgeCut ends Cb) := by
    rw [hsd, edgeCut_symmDiff]
  rw [← residualCharge_update_of_notMem_edgeCut bit heNotCab, residualCharge, residualCharge,
    residualCharge, ← hunion, Cslib.parityOn_union hdisj, hunion, hcut_sd,
    Cslib.parityOn_symmDiff]
  cases Cslib.parityOn Ca χ <;> cases Cslib.parityOn Cb χ <;>
    cases Cslib.parityOn (edgeCut ends Ca) (Function.update α e bit) <;>
    cases Cslib.parityOn (edgeCut ends Cb) (Function.update α e bit) <;> rfl

/-- Non-bridge induction step for the heavy-clause counting lower bound: both `bit = false` and
`bit = true` branches contribute disjoint subsets summing to the parent `singleDefectExt` count. -/
theorem count_step_nonBridge {ends : E → Sym2 V} {χ : V → Bool} {W Ubig : Finset V}
    {F : Finset E} {α : E → Bool} {e : E} {a b : V} {k : ℕ}
    {hitsHeavy : (E → Bool) → Prop} [DecidablePred hitsHeavy]
    (heF : e ∉ F) (hab : ends e = s(a, b))
    (hreach : (graphWithout ends (insert e F)).Reachable a b)
    (h0 : (2 * k + 1) * (cycleSpace ends (insert e F)).card ≤
      ∑ v₀ ∈ Ubig ∩ W,
        ((singleDefectExt ends χ v₀ (insert e F) (Function.update α e false)).filter
          hitsHeavy).card)
    (h1 : (2 * k + 1) * (cycleSpace ends (insert e F)).card ≤
      ∑ v₀ ∈ Ubig ∩ W,
        ((singleDefectExt ends χ v₀ (insert e F) (Function.update α e true)).filter
          hitsHeavy).card) :
    (2 * k + 1) * (cycleSpace ends F).card ≤
      ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card := by
  have hstep_cs : (cycleSpace ends F).card = 2 * (cycleSpace ends (insert e F)).card :=
    (insert_edge_of_reachable heF hab hreach).2
  have hsum_le :
      (∑ v₀ ∈ Ubig ∩ W,
        ((singleDefectExt ends χ v₀ (insert e F) (Function.update α e false)).filter
          hitsHeavy).card) +
      (∑ v₀ ∈ Ubig ∩ W,
        ((singleDefectExt ends χ v₀ (insert e F) (Function.update α e true)).filter
          hitsHeavy).card) ≤
      ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v₀ _ => ?_
    have hdisj : Disjoint
        ((singleDefectExt ends χ v₀ (insert e F) (Function.update α e false)).filter hitsHeavy)
        ((singleDefectExt ends χ v₀ (insert e F) (Function.update α e true)).filter hitsHeavy) := by
      rw [Finset.disjoint_left]
      intro σ hL hR
      have hL0 : σ e = false := by
        simpa using
          (Finset.mem_filter.1 (Finset.mem_filter.1 hL).1).2 e (Finset.mem_insert_self e F)
      have hR1 : σ e = true := by
        simpa using
          (Finset.mem_filter.1 (Finset.mem_filter.1 hR).1).2 e (Finset.mem_insert_self e F)
      rw [hL0] at hR1
      exact Bool.false_ne_true hR1
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset
      (singleDefectExt_filter_insert_subset heF false)
      (singleDefectExt_filter_insert_subset heF true))
  rw [hstep_cs]
  linarith

end RegularDAGHelpers

end Cslib.Logic.PL.Tseitin
