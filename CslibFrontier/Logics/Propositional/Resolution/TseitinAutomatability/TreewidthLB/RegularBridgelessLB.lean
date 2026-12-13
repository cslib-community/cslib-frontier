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
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.Resolution.TseitinAutomatability.TreewidthLB.RegularDAG
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Ring

/-!
# Bridgeless `2 ^ Ω(tw(G))` regular Resolution size lower bound

Top-down single-defect coset counting on connected bridgeless multigraphs for regular Resolution
refutations of Tseitin formulas.

## Main results

* `Cslib.Logic.PL.Tseitin.two_pow_le_of_bridgeless_regular`: unconditional `2 ^ (k / 3) ≤ P.size`
  regular Resolution size lower bound on connected bridgeless multigraphs with `4 * k < tw(G)`.

## References

* [D. Itsykson, P. Smirnov, *Resolution Is Automatable on Tseitin Formulas*,
  ECCC TR26-332][ItsyksonSmirnov2026]
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset Cslib.Multigraph

section RegularBridgelessLowerBound

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private theorem isHeavy_of_bridge_shatter {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) (hbr : IsBridgeless ends) {χ : V → Bool}
    {k : ℕ} {W Ubig : Finset V} (hW : (toSimpleGraph ends).IsInseparable k W)
    {P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)} (hreg : P.IsRegular)
    {u : Fin P.size} {pre : List E} {α : E → Bool} {e : E} {a b : V}
    (hpre : DAGReach P P.root u pre) (heF : e ∉ pre.toFinset) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e pre.toFinset)).Reachable a b)
    (hfals : ∀ l ∈ P.clause u, l.1 ∈ pre.toFinset ∧ α l.1 = !l.2)
    (hUbig : Ubig ∈ components ends pre.toFinset) (hCab_eq : compOf ends pre.toFinset a = Ubig)
    (hUcard : 2 * k < (Ubig ∩ W).card) (hUodd : residualCharge ends χ Ubig α = true)
    (hUeven : ∀ U ∈ components ends pre.toFinset, U ≠ Ubig → residualCharge ends χ U α = false)
    (hCa_big : (compOf ends (insert e pre.toFinset) a ∩ W).card ≤ 2 * k)
    (hCb_big : (compOf ends (insert e pre.toFinset) b ∩ W).card ≤ 2 * k) :
    k < 3 * cycleRank ends (CNF.clauseVars (P.clause u)) := by
  classical
  let F : Finset E := pre.toFinset
  let Ca := compOf ends (insert e F) a
  let Cb := compOf ends (insert e F) b
  obtain ⟨hCa_union_Cb, -⟩ := compOf_insert_union_of_not_reachable hab heF hreach
  have hF_inc_sub :=
    inc_F_subset_clauseVars_of_big_odd_comp hreg hpre hfals hUbig hUodd hUeven
  let Fc := CNF.clauseVars (P.clause u)
  have hFc_sub_F : Fc ⊆ F := fun f hf => by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hf
    exact (hfals l (List.mem_toFinset.1 hl)).1
  have hshat_c : ∀ x : V, (compOf ends (insert e Fc) x ∩ W).card ≤ 2 * k := by
    intro x
    by_cases hxU : x ∈ Ubig
    · have hsub_in : compOf ends (insert e Fc) x ⊆ compOf ends (insert e F) x := fun y hy => by
        obtain ⟨p⟩ := mem_compOf.1 hy
        exact mem_compOf.2 (walk_lift_insert_of_inc_sub hUbig hF_inc_sub p hxU).1
      rw [← hCab_eq, ← hCa_union_Cb] at hxU
      rcases Finset.mem_union.1 hxU with hxa | hxb
      · exact (Finset.card_le_card
          (Finset.inter_subset_inter_right (compOf_eq_of_mem hxa ▸ hsub_in))).trans hCa_big
      · exact (Finset.card_le_card
          (Finset.inter_subset_inter_right (compOf_eq_of_mem hxb ▸ hsub_in))).trans hCb_big
    · have hdisj_U : Disjoint (compOf ends (insert e Fc) x) Ubig := by
        rw [Finset.disjoint_left]
        intro y hy hyU
        obtain ⟨p⟩ := (mem_compOf.1 hy).symm
        exact hxU (walk_lift_insert_of_inc_sub hUbig hF_inc_sub p hyU).2
      have hsubW : compOf ends (insert e Fc) x ∩ W ⊆ W \ (Ubig ∩ W) := fun y hy =>
        Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hy).2, fun h =>
          Finset.disjoint_left.1 hdisj_U (Finset.mem_inter.1 hy).1 (Finset.mem_inter.1 h).1⟩
      have hWcard : W.card = 3 * k + 1 := hW.1
      finset_card
  have hrk_ins : k < 3 * cycleRank ends (insert e Fc) :=
    lt_three_mul_cycleRank_of_bridgeless hbr hW hshat_c
  have heNotFc : e ∉ Fc := fun h => heF (hFc_sub_F h)
  have hreach_ab_Fc : ¬ (graphWithout ends (insert e Fc)).Reachable a b := by
    intro ⟨p⟩
    exact hreach (walk_lift_insert_of_inc_sub hUbig hF_inc_sub p
      (hCab_eq ▸ self_mem_compOf ends F a)).1
  have hrk_eq_Fc : cycleRank ends Fc = cycleRank ends (insert e Fc) := by
    have hle := numComponents_le_card_add_one hG Fc
    have h0 := numComponents_empty hG
    have hnc := (insert_edge_of_not_reachable heNotFc hab hreach_ab_Fc).1
    simp only [cycleRank, Finset.card_insert_of_notMem heNotFc, hnc, h0]
    omega
  rwa [hrk_eq_Fc]

private theorem card_hitsHeavy_of_stopping_node {ends : E → Sym2 V} {χ : V → Bool}
    {k : ℕ} {W Ubig : Finset V} {P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)}
    {u : Fin P.size} {F : Finset E} {α : E → Bool}
    {hitsHeavy : (E → Bool) → Prop} [DecidablePred hitsHeavy]
    (hfals : ∀ l ∈ P.clause u, l.1 ∈ F ∧ α l.1 = !l.2)
    (hUbig : Ubig ∈ components ends F) (hUcard : 2 * k < (Ubig ∩ W).card)
    (hUodd : residualCharge ends χ Ubig α = true)
    (hUeven : ∀ U ∈ components ends F, U ≠ Ubig → residualCharge ends χ U α = false)
    (hHeavy : ∀ σ, (P.clause u).eval σ = false → hitsHeavy σ) :
    (2 * k + 1) * (cycleSpace ends F).card ≤
      ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card := by
  have hterm : ∀ v₀ ∈ Ubig ∩ W,
      ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card = (cycleSpace ends F).card := by
    intro v₀ hv₀
    have hceqv : compOf ends F v₀ = Ubig := by
      obtain ⟨u₀, -, hu₀⟩ := Finset.mem_image.1 hUbig
      exact hu₀ ▸ compOf_eq_of_mem (hu₀ ▸ (Finset.mem_inter.1 hv₀).1)
    have hne_ext : (singleDefectExt ends χ v₀ F α).Nonempty :=
      singleDefectExt_nonempty_of_residualCharge (hceqv ▸ hUodd)
        (fun U hU hne => hUeven U hU (hceqv ▸ hne))
    have hfilt_eq : (singleDefectExt ends χ v₀ F α).filter hitsHeavy =
        singleDefectExt ends χ v₀ F α := by
      rw [Finset.filter_eq_self]
      intro σ hσ
      apply hHeavy σ
      rw [Clause.eval_eq_false_iff]
      intro lit hlit
      have hfl := hfals lit hlit
      rw [(Finset.mem_filter.1 hσ).2 lit.1 hfl.1]
      exact hfl.2
    rw [hfilt_eq, card_singleDefectExt_eq_of_nonempty hne_ext]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hUcard

private theorem bridge_other_component_eq {ends : E → Sym2 V} {F : Finset E} {e : E} {a b : V}
    (heF : e ∉ F) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e F)).Reachable a b)
    {U : Finset V} (hU : U ∈ components ends (insert e F))
    (hneA : U ≠ compOf ends (insert e F) a) (hneB : U ≠ compOf ends (insert e F) b) :
    U ∈ components ends F ∧ U ≠ compOf ends F a ∧ e ∉ edgeCut ends U := by
  obtain ⟨hunion, -⟩ := compOf_insert_union_of_not_reachable hab heF hreach
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hU
  have hxNot : x ∉ compOf ends F a := fun hx => by
    rw [← hunion] at hx
    rcases Finset.mem_union.1 hx with hxa | hxb
    · exact hneA (compOf_eq_of_mem hxa)
    · exact hneB (compOf_eq_of_mem hxb)
  have hceq := compOf_insert_eq_of_not_mem_compOf hab hxNot
  exact ⟨hceq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x),
    fun heq => hxNot (heq ▸ self_mem_compOf ends (insert e F) x),
    fun heU => heF (edgeCut_compOf_subset ends F x (hceq ▸ heU))⟩

/-- Across a bridge `e` splitting `Cab = Ca ∪ Cb`, setting `e` appropriately achieves any prescribed
residual charge `targetCa` on `Ca` and fixes `Cb`'s charge to `targetCa ^^ residualCharge Cab α`. -/
private theorem exists_bit_residualCharge_bridge {ends : E → Sym2 V} {χ : V → Bool}
    {F : Finset E} {α : E → Bool} {e : E} {a b : V}
    (heF : e ∉ F) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e F)).Reachable a b) (targetCa : Bool) :
    let Ca := compOf ends (insert e F) a
    let Cb := compOf ends (insert e F) b
    let Cab := compOf ends F a
    ∃ bit : Bool,
      residualCharge ends χ Ca (Function.update α e bit) = targetCa ∧
      residualCharge ends χ Cb (Function.update α e bit) =
        (targetCa ^^ residualCharge ends χ Cab α) := by
  intro Ca Cb Cab
  obtain ⟨hunion, hdisj⟩ := compOf_insert_union_of_not_reachable hab heF hreach
  have he_in_Ca : e ∈ edgeCut ends Ca :=
    (mem_edgeCut_of_ends_eq hab).2 ⟨fun _ hb => hreach (mem_compOf.1 hb),
      fun _ => self_mem_compOf ends (insert e F) a⟩
  let bit : Bool := Bool.xor targetCa (residualCharge ends χ Ca (Function.update α e false))
  have hCa_val : residualCharge ends χ Ca (Function.update α e bit) = targetCa := by
    dsimp only [bit]
    rw [residualCharge_update_of_mem_edgeCut he_in_Ca]
    cases targetCa <;> cases residualCharge ends χ Ca (Function.update α e false) <;> rfl
  have hCb_val : residualCharge ends χ Cb (Function.update α e bit) =
      (targetCa ^^ residualCharge ends χ Cab α) := by
    have hs := residualCharge_union_bridge (χ := χ) (α := α) hdisj hunion
      (fun heCab => heF (edgeCut_compOf_subset ends F a heCab)) bit
    rw [hCa_val] at hs
    revert hs
    cases targetCa <;> cases residualCharge ends χ Cb (Function.update α e bit) <;>
      cases residualCharge ends χ Cab α <;> decide
  exact ⟨bit, hCa_val, hCb_val⟩

private theorem count_step_bridge_small {ends : E → Sym2 V} {χ : V → Bool}
    {k : ℕ} {W Ubig : Finset V} {F : Finset E} {α : E → Bool} {e : E} {a b : V}
    (heF : e ∉ F) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e F)).Reachable a b)
    (hUbig : Ubig ∈ components ends F) (hCab_ne : compOf ends F a ≠ Ubig)
    (hUcard : 2 * k < (Ubig ∩ W).card) (hUodd : residualCharge ends χ Ubig α = true)
    (hUeven : ∀ U ∈ components ends F, U ≠ Ubig → residualCharge ends χ U α = false)
    {hitsHeavy : (E → Bool) → Prop} [DecidablePred hitsHeavy]
    (hstep_branch : ∀ (bit : Bool) (U' : Finset V),
      U' ⊆ Ubig → U' ∈ components ends (insert e F) → 2 * k < (U' ∩ W).card →
      residualCharge ends χ U' (Function.update α e bit) = true →
      (∀ U ∈ components ends (insert e F), U ≠ U' →
        residualCharge ends χ U (Function.update α e bit) = false) →
      (2 * k + 1) * (cycleSpace ends F).card ≤
        ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card) :
    (2 * k + 1) * (cycleSpace ends F).card ≤
      ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card := by
  let Ca := compOf ends (insert e F) a
  let Cb := compOf ends (insert e F) b
  let Cab := compOf ends F a
  obtain ⟨bit, hCa_even, hCb_raw⟩ :=
    exists_bit_residualCharge_bridge (χ := χ) (α := α) heF hab hreach false
  have hCb_even : residualCharge ends χ Cb (Function.update α e bit) = false := by
    have hCab_ev := hUeven Cab (Finset.mem_image_of_mem _ (Finset.mem_univ a)) hCab_ne
    dsimp only [Cb]
    rw [hCb_raw]
    dsimp only [Cab] at hCab_ev
    rw [hCab_ev]
    rfl
  obtain ⟨u₀, -, hu₀⟩ := Finset.mem_image.1 hUbig
  have hu₀Not : u₀ ∉ Cab := fun h => hCab_ne (hu₀ ▸ (compOf_eq_of_mem h).symm)
  have hUbig_ins : Ubig ∈ components ends (insert e F) :=
    ((compOf_insert_eq_of_not_mem_compOf hab hu₀Not).trans hu₀) ▸
      Finset.mem_image_of_mem _ (Finset.mem_univ u₀)
  have heNotUbig : e ∉ edgeCut ends Ubig := fun heU =>
    heF (edgeCut_compOf_subset ends F u₀ (hu₀.symm ▸ heU))
  refine hstep_branch bit Ubig Finset.Subset.rfl hUbig_ins hUcard ?_ fun U hU hneU => ?_
  · rw [residualCharge_update_of_notMem_edgeCut bit heNotUbig]
    exact hUodd
  · by_cases hU_Ca : U = Ca
    · exact hU_Ca ▸ hCa_even
    · by_cases hU_Cb : U = Cb
      · exact hU_Cb ▸ hCb_even
      · obtain ⟨hUF, _, heNotU⟩ := bridge_other_component_eq heF hab hreach hU hU_Ca hU_Cb
        rw [residualCharge_update_of_notMem_edgeCut bit heNotU]
        exact hUeven U hUF hneU

private theorem count_step_bridge {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) (hbr : IsBridgeless ends) {χ : V → Bool}
    {k : ℕ} {W Ubig : Finset V} (hW : (toSimpleGraph ends).IsInseparable k W)
    {P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)} (hreg : P.IsRegular)
    {u : Fin P.size} {pre : List E} {α : E → Bool} {e : E} {a b : V}
    (hpre : DAGReach P P.root u pre) (heF : e ∉ pre.toFinset) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e pre.toFinset)).Reachable a b)
    (hfals : ∀ l ∈ P.clause u, l.1 ∈ pre.toFinset ∧ α l.1 = !l.2)
    (hUbig : Ubig ∈ components ends pre.toFinset) (hUcard : 2 * k < (Ubig ∩ W).card)
    (hUodd : residualCharge ends χ Ubig α = true)
    (hUeven : ∀ U ∈ components ends pre.toFinset, U ≠ Ubig → residualCharge ends χ U α = false)
    {hitsHeavy : (E → Bool) → Prop} [DecidablePred hitsHeavy]
    (hHeavy : ∀ σ, k < 3 * cycleRank ends (CNF.clauseVars (P.clause u)) →
      (P.clause u).eval σ = false → hitsHeavy σ)
    (hih_branch : ∀ (bit : Bool) (U' : Finset V),
      U' ∈ components ends (insert e pre.toFinset) →
      2 * k < (U' ∩ W).card →
      residualCharge ends χ U' (Function.update α e bit) = true →
      (∀ U ∈ components ends (insert e pre.toFinset), U ≠ U' →
        residualCharge ends χ U (Function.update α e bit) = false) →
      (2 * k + 1) * (cycleSpace ends (insert e pre.toFinset)).card ≤
        ∑ v₀ ∈ U' ∩ W,
          ((singleDefectExt ends χ v₀ (insert e pre.toFinset)
            (Function.update α e bit)).filter hitsHeavy).card) :
    (2 * k + 1) * (cycleSpace ends pre.toFinset).card ≤
      ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ pre.toFinset α).filter hitsHeavy).card := by
  let F : Finset E := pre.toFinset
  let Ca := compOf ends (insert e F) a
  let Cb := compOf ends (insert e F) b
  let Cab := compOf ends F a
  have hstep_cs : (cycleSpace ends F).card = (cycleSpace ends (insert e F)).card :=
    (insert_edge_of_not_reachable heF hab hreach).2
  obtain ⟨hCa_union_Cb, -⟩ := compOf_insert_union_of_not_reachable hab heF hreach
  have hstep_branch : ∀ (bit : Bool) (U' : Finset V),
      U' ⊆ Ubig → U' ∈ components ends (insert e F) → 2 * k < (U' ∩ W).card →
      residualCharge ends χ U' (Function.update α e bit) = true →
      (∀ U ∈ components ends (insert e F), U ≠ U' →
        residualCharge ends χ U (Function.update α e bit) = false) →
      (2 * k + 1) * (cycleSpace ends F).card ≤
        ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card := by
    intro bit U' hU'sub hU'mem hU'card hU'odd hU'even
    rw [hstep_cs]
    refine (hih_branch bit U' hU'mem hU'card hU'odd hU'even).trans ?_
    refine (Finset.sum_le_sum fun v₀ _ =>
      Finset.card_le_card (singleDefectExt_filter_insert_subset heF bit)).trans
      (Finset.sum_le_sum_of_subset (Finset.inter_subset_inter_right hU'sub))
  by_cases hCab_eq : Cab = Ubig
  · have hsplit_big : ∀ (side : Bool),
        let Ckeep := if side then Cb else Ca
        let Cdrop := if side then Ca else Cb
        2 * k < (Ckeep ∩ W).card →
        (2 * k + 1) * (cycleSpace ends F).card ≤
          ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card := by
      intro side Ckeep Cdrop hbig
      obtain ⟨bit, hCa_val, hCb_raw⟩ :=
        exists_bit_residualCharge_bridge (χ := χ) (α := α) heF hab hreach (!side)
      have hCb_val : residualCharge ends χ Cb (Function.update α e bit) = side := by
        rw [show compOf ends pre.toFinset a = Ubig from hCab_eq, hUodd] at hCb_raw
        cases side <;> exact hCb_raw
      refine hstep_branch bit Ckeep ?_ ?_ hbig ?_ fun U hU hneK => ?_
      · cases side with
        | false => exact Finset.subset_union_left.trans (hCa_union_Cb.trans hCab_eq).le
        | true => exact Finset.subset_union_right.trans (hCa_union_Cb.trans hCab_eq).le
      · cases side <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · cases side <;> first | exact hCa_val | exact hCb_val
      · by_cases hneD : U = Cdrop
        · subst hneD
          cases side <;> first | exact hCb_val | exact hCa_val
        · have hneA : U ≠ Ca := by cases side <;> assumption
          have hneB : U ≠ Cb := by cases side <;> assumption
          obtain ⟨hUF, hneCab, heNotU⟩ :=
            bridge_other_component_eq heF hab hreach hU hneA hneB
          rw [residualCharge_update_of_notMem_edgeCut bit heNotU]
          exact hUeven U hUF (hCab_eq ▸ hneCab)
    by_cases hCa_big : 2 * k < (Ca ∩ W).card
    · exact hsplit_big false hCa_big
    · by_cases hCb_big : 2 * k < (Cb ∩ W).card
      · exact hsplit_big true hCb_big
      · push Not at hCa_big hCb_big
        have hHeavyU := isHeavy_of_bridge_shatter hG hbr hW hreg hpre heF hab hreach hfals
          hUbig hCab_eq hUcard hUodd hUeven hCa_big hCb_big
        exact card_hitsHeavy_of_stopping_node hfals hUbig hUcard hUodd hUeven
          fun σ hσ => hHeavy σ hHeavyU hσ
  · exact count_step_bridge_small heF hab hreach hUbig hCab_eq hUcard hUodd hUeven hstep_branch

private theorem heavy_union_bound {ends : E → Sym2 V} {χ : V → Bool} {k : ℕ} {W : Finset V}
    (hWcard : W.card = 3 * k + 1) (P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)) :
    let IsHeavy (w : Fin P.size) : Prop := k < 3 * cycleRank ends (CNF.clauseVars (P.clause w))
    let hitsHeavy (σ : E → Bool) : Prop := ∃ w : Fin P.size, IsHeavy w ∧ (P.clause w).eval σ = false
    2 ^ (k / 3 + 1) *
      (∑ v₀ ∈ W, ((singleDefectExt ends χ v₀ ∅ (fun _ => false)).filter hitsHeavy).card) ≤
      (3 * k + 1) * P.size * (cycleSpace ends ∅).card := by
  intro IsHeavy hitsHeavy
  rw [Finset.mul_sum]
  calc ∑ v₀ ∈ W, 2 ^ (k / 3 + 1) *
          ((singleDefectExt ends χ v₀ ∅ (fun _ => false)).filter hitsHeavy).card
      ≤ ∑ _v₀ ∈ W, P.size * (cycleSpace ends ∅).card := by
        refine Finset.sum_le_sum fun v₀ _ => ?_
        have hsub_union : (singleDefectExt ends χ v₀ ∅ (fun _ => false)).filter hitsHeavy ⊆
            (Finset.univ.filter IsHeavy).biUnion fun w =>
              (singleDefectSet ends χ v₀).filter fun σ => (P.clause w).eval σ = false := by
          intro σ hσ
          obtain ⟨hext, w, hwH, hwF⟩ := Finset.mem_filter.1 hσ
          exact Finset.mem_biUnion.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hwH⟩,
            Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hext).1, hwF⟩⟩
        calc 2 ^ (k / 3 + 1) *
              ((singleDefectExt ends χ v₀ ∅ (fun _ => false)).filter hitsHeavy).card
            ≤ 2 ^ (k / 3 + 1) *
                ((Finset.univ.filter IsHeavy).biUnion fun w =>
                  (singleDefectSet ends χ v₀).filter fun σ =>
                    (P.clause w).eval σ = false).card :=
              Nat.mul_le_mul_left _ (Finset.card_le_card hsub_union)
          _ ≤ 2 ^ (k / 3 + 1) * ∑ w ∈ Finset.univ.filter IsHeavy,
                ((singleDefectSet ends χ v₀).filter fun σ =>
                  (P.clause w).eval σ = false).card :=
              Nat.mul_le_mul_left _ Finset.card_biUnion_le
          _ = ∑ w ∈ Finset.univ.filter IsHeavy,
                2 ^ (k / 3 + 1) *
                  ((singleDefectSet ends χ v₀).filter fun σ =>
                    (P.clause w).eval σ = false).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _w ∈ Finset.univ.filter IsHeavy, (cycleSpace ends ∅).card := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hHeavy : k < 3 * cycleRank ends (CNF.clauseVars (P.clause w)) :=
                (Finset.mem_filter.1 hw).2
              calc 2 ^ (k / 3 + 1) *
                    ((singleDefectSet ends χ v₀).filter fun σ =>
                      (P.clause w).eval σ = false).card
                  ≤ 2 ^ (cycleRank ends (CNF.clauseVars (P.clause w))) *
                      (cycleSpace ends (CNF.clauseVars (P.clause w))).card :=
                    Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega))
                      (singleDefectExt_subset_of_eval_false v₀ (P.clause w))
                _ = (cycleSpace ends ∅).card := two_pow_cycleRank_mul_card_cycleSpace _
          _ = (Finset.univ.filter IsHeavy).card * (cycleSpace ends ∅).card := by simp
          _ ≤ P.size * (cycleSpace ends ∅).card :=
              Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
    _ = W.card * (P.size * (cycleSpace ends ∅).card) := by simp
    _ = (3 * k + 1) * P.size * (cycleSpace ends ∅).card := by rw [hWcard, mul_assoc]

open scoped Classical in
private theorem count_hitsHeavy_ge {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) (hbr : IsBridgeless ends) {χ : V → Bool}
    {k : ℕ} (hk1 : 1 ≤ k) {W : Finset V} (hW : (toSimpleGraph ends).IsInseparable k W)
    (P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)) (hreg : P.IsRegular)
    (u : Fin P.size) (pre : List E) (α : E → Bool) (Ubig : Finset V)
    (hpre : DAGReach P P.root u pre)
    (hfals : ∀ l ∈ P.clause u, l.1 ∈ pre.toFinset ∧ α l.1 = !l.2)
    (hUbig : Ubig ∈ components ends pre.toFinset)
    (hUcard : 2 * k < (Ubig ∩ W).card)
    (hUodd : residualCharge ends χ Ubig α = true)
    (hUeven : ∀ U ∈ components ends pre.toFinset, U ≠ Ubig → residualCharge ends χ U α = false) :
    let hitsHeavy (σ : E → Bool) : Prop :=
      ∃ w : Fin P.size, k < 3 * cycleRank ends (CNF.clauseVars (P.clause w)) ∧
        (P.clause w).eval σ = false
    (2 * k + 1) * (cycleSpace ends pre.toFinset).card ≤
      ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ pre.toFinset α).filter hitsHeavy).card := by
  intro hitsHeavy
  induction u using WellFoundedLT.induction generalizing pre α Ubig with
  | _ u ih =>
    let F : Finset E := pre.toFinset
    cases hst : P.step u with
    | mem c => exact absurd (not_step_mem_of_big_odd_comp hk1 hst hfals hUcard hUeven) id
    | resolve e l r =>
      have heF : e ∉ F := by
        simpa [F] using not_mem_pre_of_step_resolve hreg hpre hst
      have hFins : (pre ++ [e]).toFinset = insert e F := by
        ext x
        simp [F]
      have hih_side : ∀ (side : Bool) (U' : Finset V),
          U' ∈ components ends (insert e F) → 2 * k < (U' ∩ W).card →
          residualCharge ends χ U' (Function.update α e side) = true →
          (∀ U ∈ components ends (insert e F), U ≠ U' →
            residualCharge ends χ U (Function.update α e side) = false) →
          (2 * k + 1) * (cycleSpace ends (insert e F)).card ≤
            ∑ v₀ ∈ U' ∩ W,
              ((singleDefectExt ends χ v₀ (insert e F)
                (Function.update α e side)).filter hitsHeavy).card := by
        intro side U' hU'mem hU'card hU'odd hU'even
        have hfals' := falsified_child_of_resolve hst heF hfals side
        cases side with
        | false =>
          simpa only [hFins] using
            ih ⟨l.val, Nat.lt_trans l.isLt u.isLt⟩ l.isLt (pre ++ [e])
              (Function.update α e false) U' (dagReach_append_left hpre hst) hfals'
              (hFins ▸ hU'mem) hU'card hU'odd (fun U hU hne => hU'even U (hFins ▸ hU) hne)
        | true =>
          simpa only [hFins] using
            ih ⟨r.val, Nat.lt_trans r.isLt u.isLt⟩ r.isLt (pre ++ [e])
              (Function.update α e true) U' (dagReach_append_right hpre hst) hfals'
              (hFins ▸ hU'mem) hU'card hU'odd (fun U hU hne => hU'even U (hFins ▸ hU) hne)
      obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
        Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
      by_cases hreach : (graphWithout ends (insert e F)).Reachable a b
      · have hcomps_eq : components ends (insert e F) = components ends F := by
          ext U
          simp [components, compOf_insert_of_reachable hab hreach]
        have heNotCut : ∀ U ∈ components ends F, e ∉ edgeCut ends U := fun U hU heU => by
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hU
          exact heF (edgeCut_compOf_subset ends F x heU)
        have hside : ∀ bit : Bool,
            (2 * k + 1) * (cycleSpace ends (insert e F)).card ≤
              ∑ v₀ ∈ Ubig ∩ W,
                ((singleDefectExt ends χ v₀ (insert e F)
                  (Function.update α e bit)).filter hitsHeavy).card := by
          intro bit
          refine hih_side bit Ubig (hcomps_eq ▸ hUbig) hUcard ?_ fun U hU hne => ?_
          · rw [residualCharge_update_of_notMem_edgeCut bit (heNotCut Ubig hUbig)]
            exact hUodd
          · rw [hcomps_eq] at hU
            rw [residualCharge_update_of_notMem_edgeCut bit (heNotCut U hU)]
            exact hUeven U hU hne
        exact count_step_nonBridge heF hab hreach (hside false) (hside true)
      · exact count_step_bridge hG hbr hW hreg hpre heF hab hreach hfals hUbig hUcard hUodd
          hUeven (fun _ hH hF => ⟨u, hH, hF⟩) hih_side

/-- **Bridgeless `2 ^ Ω(tw(G))` regular Resolution size lower bound**: on every connected
bridgeless multigraph `ends` with `4 * k < (toSimpleGraph ends).treewidth` and `1 ≤ k`, every
regular Resolution refutation `P` of `CNF.tseitinFormula ends χ` satisfies
`2 ^ (k / 3) ≤ P.size`. -/
theorem two_pow_le_of_bridgeless_regular {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) (hbr : IsBridgeless ends) {χ : V → Bool}
    (hodd : Cslib.parityOn Finset.univ χ = true) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : 4 * k < (toSimpleGraph ends).treewidth)
    (P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)) (hreg : P.IsRegular) :
    2 ^ (k / 3) ≤ P.size := by
  classical
  obtain ⟨W, hW⟩ := SimpleGraph.exists_isInseparable_of_lt_treewidth hk
  obtain ⟨v₀⟩ := hG.nonempty
  have huniv_comp : ∀ x : V, compOf ends ∅ x = Finset.univ := fun x => by
    ext w
    simp only [mem_compOf, graphWithout_empty, Finset.mem_univ, iff_true]
    exact hG.preconnected x w
  have hcut_univ : edgeCut ends Finset.univ = ∅ := by
    ext f
    obtain ⟨a, b, hab⟩ : ∃ a b, ends f = s(a, b) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends f)
    simp [mem_edgeCut_of_ends_eq hab]
  have hUcard : 2 * k < (Finset.univ ∩ W).card := by
    rw [Finset.univ_inter, hW.1]
    omega
  have hlow := count_hitsHeavy_ge hG hbr hk1 hW P hreg P.root [] (fun _ => false) Finset.univ
    (.refl P.root)
    (fun l hl => by
      rw [CNF.ResolutionDAG.clause, P.root_eq_nil] at hl
      cases hl)
    (by simpa using (huniv_comp v₀ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v₀)))
    hUcard
    (by simp [residualCharge, hodd, hcut_univ])
    (fun U hU hne => by
      simp only [List.toFinset_nil] at hU
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hU
      exact absurd (huniv_comp x) hne)
  simp only [List.toFinset_nil, Finset.univ_inter] at hlow
  have hup := heavy_union_bound hW.1 P
  have hcomb : (2 * k + 1) * 2 ^ (k / 3 + 1) * (cycleSpace ends ∅).card ≤
      (3 * k + 1) * P.size * (cycleSpace ends ∅).card := by
    calc (2 * k + 1) * 2 ^ (k / 3 + 1) * (cycleSpace ends ∅).card
        = 2 ^ (k / 3 + 1) * ((2 * k + 1) * (cycleSpace ends ∅).card) := by ring
      _ ≤ 2 ^ (k / 3 + 1) * (∑ v₀ ∈ W,
            ((singleDefectExt ends χ v₀ ∅ (fun _ => false)).filter fun σ =>
              ∃ w : Fin P.size, k < 3 * cycleRank ends (CNF.clauseVars (P.clause w)) ∧
                (P.clause w).eval σ = false).card) :=
          Nat.mul_le_mul_left _ (by convert hlow)
      _ ≤ (3 * k + 1) * P.size * (cycleSpace ends ∅).card := by convert hup
  have hcancel : (2 * k + 1) * 2 ^ (k / 3 + 1) ≤ (3 * k + 1) * P.size :=
    Nat.le_of_mul_le_mul_right hcomb (card_cycleSpace_pos ends ∅)
  rw [pow_succ] at hcancel
  have hlt_coef : (3 * k + 1) * 2 ^ (k / 3) ≤ (2 * k + 1) * (2 ^ (k / 3) * 2) := by
    calc (3 * k + 1) * 2 ^ (k / 3)
        ≤ ((2 * k + 1) * 2) * 2 ^ (k / 3) := Nat.mul_le_mul_right _ (by omega)
      _ = (2 * k + 1) * (2 ^ (k / 3) * 2) := by ring
  exact Nat.le_of_mul_le_mul_left (hlt_coef.trans hcancel) (by omega)

end RegularBridgelessLowerBound

end Cslib.Logic.PL.Tseitin
