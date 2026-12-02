/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.CellProbe.LowerBound.PoolSymmetry
import CslibFrontier.DataStructure.Dictionary.CellProbe.LowerBound.TargetFiber
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Foundations.Data.Finset.OrderEmb
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.Coding.PrefixFreeEntropy
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Section 8.1 Six-Piece Prefix-Free Message Proof

Implements the 6-piece prefix-free encoding argument of Lemma 8.1 ([LiLiangYuZhou2023], pp. 28–30)
bounding `Pr[IsModeSeedConsistent]` over an equivariant candidate pool context `PoolCtx`.

## Main results

* `Cslib.DataStructure.Dictionary.CellProbe.prob_queryFreePool_eq_le`: Shannon/prefix-free upper
  bound on the consistency probability under `innerPoolDist`.
-/

public section

open scoped BigOperators ENNReal

namespace Cslib.DataStructure.Dictionary.CellProbe

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.BitString Cslib.Probability Cslib.Probability.Coding InformationTheory
open Finset (orderSubset orderSubset_apply image_orderSubset)

private theorem modeCandidateOps_congr (withQueries : Bool) {U V n t₀ m : ℕ}
    {s₁ s₂ : HardKeyValSeed U V n} (ht₀ : t₀ + m ≤ n) {B₁ B₂ : Finset (Fin U)}
    (hB₁ : B₁.card = m) (hB₂ : B₂.card = m)
    (ha : (fun r => segInsertedKeys s₁.keys t₀ m ht₀ r) =
      fun r => segInsertedKeys s₂.keys t₀ m ht₀ r)
    (hB : B₁ = B₂)
    (hd : (fun r => segDeletedKeys s₁.keys s₁.delPerm t₀ m ht₀ r) =
      fun r => segDeletedKeys s₂.keys s₂.delPerm t₀ m ht₀ r)
    (hkv : ∀ x ∈ B₁, s₁.kv x = s₂.kv x) :
    s₁.modeCandidateOps withQueries t₀ m ht₀ B₁ hB₁ =
      s₂.modeCandidateOps withQueries t₀ m ht₀ B₂ hB₂ := by
  subst hB
  have ha_emb : segInsertedKeys s₁.keys t₀ m ht₀ = segInsertedKeys s₂.keys t₀ m ht₀ :=
    Function.Embedding.ext (congrFun ha)
  have hd_emb : segDeletedKeys s₁.keys s₁.delPerm t₀ m ht₀ =
      segDeletedKeys s₂.keys s₂.delPerm t₀ m ht₀ :=
    Function.Embedding.ext (congrFun hd)
  rw [HardKeyValSeed.modeCandidateOps_eq, HardKeyValSeed.modeCandidateOps_eq]
  cases withQueries
  · simp only [Bool.false_eq_true, ↓reduceIte, HardKeyValSeed.candidateUpdateOps_eq,
      ha_emb, hd_emb, candidateDeleteInsertOps]
    refine List.flatMap_congr fun r _ => ?_
    rw [hkv _ (by rw [orderSubset_apply]; exact Finset.orderEmbOfFin_mem B₁ hB₁ _)]
  · simp only [↓reduceIte, HardKeyValSeed.candidateOps_eq, ha_emb, hd_emb]
    exact candidateQueryDeleteInsertOps_congr _ hB₁ _ hkv

private theorem decodeDict_modeCandidateOps_eq (withQueries : Bool) {U V n t₀ m cells w : ℕ}
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (modeHorizon withQueries n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (s : HardKeyValSeed U V n) (ht₀ : t₀ + m ≤ n) {B : Finset (Fin U)} (hB : B.card = m)
    (hdisj : Disjoint B (s.activeKeys t₀ (Nat.le_of_add_right_le ht₀))) :
    let stride := modeStride withQueries
    let step₀ := n + stride * t₀
    let C_bef := memAt D_det (s.modeOps withQueries) step₀
    let C_post := (D_det.runInterval step₀ C_bef (s.modeCandidateOps withQueries t₀ m ht₀ B hB)).2
    decodeDict D_det (n + stride * (t₀ + m)) C_post =
      (fun u => if u ∈ (s.activeKeys t₀ (Nat.le_of_add_right_le ht₀) \
          Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)) ∪ B
        then some (s.kv u).val else none) := by
  dsimp only
  let stride := modeStride withQueries
  let step₀ := n + stride * t₀
  let pref_bef := (s.modeOps withQueries).take step₀
  obtain ⟨hvh, hlen, hst⟩ := validHistory_and_run_modeCandidateOps withQueries s ht₀ hB hdisj
  have hpost_eq : (D_det.runSeq (pref_bef ++ s.modeCandidateOps withQueries t₀ m ht₀ B hB)).2 =
      (D_det.runInterval step₀ (memAt D_det (s.modeOps withQueries) step₀)
        (s.modeCandidateOps withQueries t₀ m ht₀ B hB)).2 := by
    rw [IndexedScheme.runSeq, IndexedScheme.runInterval_append, Nat.zero_add,
      s.length_take_modeOps withQueries (Nat.le_of_add_right_le ht₀)]
    rfl
  have hdec := decodeDict_runSeq_eq hcorr hvh
    (hlen.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht₀) n))
  rw [hlen, hpost_eq] at hdec
  exact hdec.trans hst

private theorem dom_eq_of_ite_some_eq {α β : Type*} [DecidableEq α] {S₁ S₂ : Finset α}
    {f₁ f₂ : α → β}
    (h : (fun u => if u ∈ S₁ then some (f₁ u) else none) =
      fun u => if u ∈ S₂ then some (f₂ u) else none) :
    S₁ = S₂ ∧ ∀ u ∈ S₁, f₁ u = f₂ u := by
  have hS : S₁ = S₂ := Finset.ext fun u => by
    have hu := congrFun h u
    by_cases h1 : u ∈ S₁ <;> by_cases h2 : u ∈ S₂ <;> simp [h1, h2] at hu ⊢
  exact ⟨hS, fun u hu => by simpa [hu, hS ▸ hu] using congrFun h u⟩

private theorem ite_mem_congr {α β : Type*} [DecidableEq α] {S₁ S₂ : Finset α}
    {f₁ f₂ : α → β} (z : β) (hS : S₁ = S₂) (hf : ∀ u ∈ S₁, f₁ u = f₂ u) :
    (fun u => if u ∈ S₁ then f₁ u else z) = fun u => if u ∈ S₂ then f₂ u else z := by
  subst hS
  exact funext fun u => if_ctx_congr Iff.rfl (hf u) fun _ => rfl

open Classical in
theorem prob_queryFreePool_eq_le (withQueries : Bool) {U V n t₀ m g P_size cells w : ℕ}
    {γ R t : ℝ} (hU : 3 * n ≤ U) (hV : 1 ≤ V) (hm : 2 ≤ m) (hm_n : 2 * m ≤ n)
    (hg : g < m / 2) {ht₀ : t₀ + m ≤ n}
    (hspace : ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + R)
    (hbudget : 2 * R + 7 * (m : ℝ) + 2 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) +
      2 * γ * (m : ℝ) * Real.logb 2 U ≤
      ((m : ℝ) / 2) * Real.logb 2 V - (m : ℝ) * Real.logb 2 ((U : ℝ) / (n : ℝ)))
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (modeHorizon withQueries n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (ctx : PoolCtx U V n t₀ m g P_size ht₀) :
    (((innerPoolDist (by omega) hV ctx.Fg ctx.hne).map fun sb =>
      decide (IsModeSeedConsistent withQueries D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal ≤
      (U : ℝ) ^ (-γ * (m : ℝ)) := by
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
  let Ω := HardKeyValSeed U V n × Finset (Fin U)
  let μ_g : PMF Ω := innerPoolDist (by omega : 2 * n ≤ U) hV ctx.Fg ctx.hne
  let stride := modeStride withQueries
  let step₀ := n + stride * t₀
  let step_end := n + stride * (t₀ + m)
  let M_cap : ℝ := (2 : ℝ) ^ (R + 1) * (U : ℝ) ^ (γ * (m : ℝ))
  let K_cap : ℕ := Nat.floor M_cap
  have hU_pos_nat : 1 ≤ U := by omega
  have hU_pos : (0 : ℝ) < (U : ℝ) := by positivity
  by_contra hgt
  push Not at hgt
  -- Sub-condition on stateFiber.card ≤ M_cap using prob_gt_cap_stateFiber_le
  let W_cons (sb : Ω) : Bool :=
    decide (IsModeSeedConsistent withQueries D_det t₀ m ht₀ γ t sb.1 sb.2)
  let W_bad (sb : Ω) : Bool :=
    decide (M_cap < ((stateFiber D_det step_end (pairBOf t₀ m ht₀ sb).val).card : ℝ))
  let W (sb : Ω) : Bool :=
    decide (IsModeSeedConsistent withQueries D_det t₀ m ht₀ γ t sb.1 sb.2 ∧
      ((stateFiber D_det step_end (pairBOf t₀ m ht₀ sb).val).card : ℝ) ≤ M_cap)
  have hbad_le : ((μ_g.map W_bad) true).toReal ≤ (1 / 2) * (U : ℝ) ^ (-γ * (m : ℝ)) :=
    prob_gt_cap_stateFiber_le (by omega) hU_pos_nat hV hspace ctx D_det step_end
  have hunion : ((μ_g.map W_cons) true).toReal ≤
      ((μ_g.map W) true).toReal + ((μ_g.map W_bad) true).toReal := by
    rw [PMF.map_apply_toReal, PMF.map_apply_toReal, PMF.map_apply_toReal, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun sb _ => ?_
    dsimp only [W_cons, W, W_bad]
    by_cases hc : IsModeSeedConsistent withQueries D_det t₀ m ht₀ γ t sb.1 sb.2 <;>
      by_cases hle : ((stateFiber D_det step_end (pairBOf t₀ m ht₀ sb).val).card : ℝ) ≤ M_cap <;>
      simp [hc, hle, not_lt.2, lt_of_not_ge]
  have hpW_gt : (1 / 2) * (U : ℝ) ^ (-γ * (m : ℝ)) < ((μ_g.map W) true).toReal := by
    change (U : ℝ) ^ (-γ * (m : ℝ)) < ((μ_g.map W_cons) true).toReal at hgt; linarith
  have hpW_pos : 0 < ((μ_g.map W) true).toReal := lt_trans (by positivity) hpW_gt
  have hW0 : (μ_g.map W) true ≠ 0 := fun h0 => by simp [h0] at hpW_pos
  have hlog_pW : -γ * (m : ℝ) * Real.logb 2 U - 1 < Real.logb 2 (((μ_g.map W) true).toReal) := by
    have hlog := Real.logb_lt_logb one_lt_two (by positivity) hpW_gt
    rw [Real.logb_mul (by norm_num) (Real.rpow_pos_of_pos hU_pos _).ne', one_div, Real.logb_inv,
      Real.logb_self_eq_one one_lt_two, Real.logb_rpow_eq_mul_logb_of_pos hU_pos] at hlog
    linarith
  let p : PMF Ω := PMF.conditionalSnd (μ_g.map fun sb => (W sb, sb)) true
  have hp_supp (sb : Ω) (hsb : sb ∈ p.support) :
      sb.2 ∈ ctx.Fg sb.1 ∧ IsModeSeedConsistent withQueries D_det t₀ m ht₀ γ t sb.1 sb.2 ∧
        ((stateFiber D_det step_end (pairBOf t₀ m ht₀ sb).val).card : ℝ) ≤ M_cap := by
    have hW_mem : true ∈ ((μ_g.map fun x => (W x, x)).map Prod.fst).support := by
      rw [_root_.PMF.map_comp]; exact (_root_.PMF.mem_support_iff _ _).mpr hW0
    obtain ⟨x, hx_supp, hx_eq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp
      ((PMF.mem_support_conditionalSnd_iff _ true hW_mem sb).mp hsb)
    obtain ⟨hWx, rfl⟩ := Prod.mk.inj hx_eq
    have hW_true := of_decide_eq_true hWx
    have hx_Fg : x.2 ∈ ctx.Fg x.1 := of_not_not fun hnFg =>
      (ENNReal.toReal_pos ((_root_.PMF.mem_support_iff μ_g x).mp hx_supp)
        (PMF.apply_ne_top μ_g x)).ne' (by rw [toReal_innerPoolDist_apply, ite_eq_right hnFg])
    exact ⟨hx_Fg, hW_true.1, hW_true.2⟩
  -- Define execution objects and 6-piece codeword on Ω
  let ht₀_n : t₀ ≤ n := Nat.le_of_add_right_le ht₀
  let C_bef (sb : Ω) := memAt D_det (sb.1.modeOps withQueries) step₀
  let ops_A (sb : Ω) := elemSlice n stride (sb.1.modeOps withQueries) t₀ (t₀ + m)
  let ops_B (sb : Ω) : List (Dynamic.Op U) :=
    if hB : sb.2.card = m then sb.1.modeCandidateOps withQueries t₀ m ht₀ sb.2 hB else []
  let C_A (sb : Ω) := (D_det.runInterval step₀ (C_bef sb) (ops_A sb)).2
  let S_B (sb : Ω) := D_det.probedCellsInterval step₀ (C_bef sb) (ops_B sb)
  let C_B (sb : Ω) := (D_det.runInterval step₀ (C_bef sb) (ops_B sb)).2
  let C_mix (sb : Ω) := mixMem (C_bef sb) (C_A sb) (S_B sb)
  let dict_B (sb : Ω) := (pairBOf t₀ m ht₀ sb).val
  let m₁ (sb : Ω) := encodeRestr sb.2 sb.1.kv
  let m₂ (sb : Ω) := encodeFintype (C_mix sb)
  let m_diff (sb : Ω) := postMemDiffCode D_det step₀ (C_bef sb) (S_B sb) (ops_A sb) (ops_B sb)
  let m₆ (sb : Ω) := encodeMemFinset (stateFiber D_det step_end (dict_B sb)) K_cap (C_B sb)
  let msg (sb : Ω) := m₁ sb ++ (m₂ sb ++ (m_diff sb ++ m₆ sb))
  -- Decoded state facts for any sb with sb.2 ∈ ctx.Fg sb.1
  have hstate (sb : Ω) (hFg_sb : sb.2 ∈ ctx.Fg sb.1) :
      let K := sb.1.activeKeys t₀ ht₀_n
      let D := Finset.univ.image (segDeletedKeys sb.1.keys sb.1.delPerm t₀ m ht₀)
      let A := sb.1.insertedSet t₀ m ht₀
      sb.2.card = m ∧ Disjoint sb.2 K ∧ Disjoint A K ∧
        decodeDict D_det step₀ (C_bef sb) =
          (fun u => if u ∈ K then some (sb.1.kv u).val else none) ∧
        decodeDict D_det step_end (C_A sb) =
          (fun u => if u ∈ (K \ D) ∪ A then some (sb.1.kv u).val else none) ∧
        C_B sb ∈ stateFiber D_det step_end (dict_B sb) := by
    dsimp only
    obtain ⟨hB_sub, hB_card⟩ :=
      Finset.mem_powersetCard.mp (Finset.mem_filter.mp (ctx.hFg sb.1 ▸ hFg_sb)).1
    have hdisj_B : Disjoint sb.2 (sb.1.activeKeys t₀ ht₀_n) := (ctx.hdisj sb.1).mono_left hB_sub
    have hdisj_A : Disjoint (sb.1.insertedSet t₀ m ht₀) (sb.1.activeKeys t₀ ht₀_n) :=
      (ctx.hdisj sb.1).mono_left (ctx.hA sb.1)
    have hdec_A : decodeDict D_det step_end (C_A sb) =
        fun u => if u ∈ (sb.1.activeKeys t₀ ht₀_n \
            Finset.univ.image (segDeletedKeys sb.1.keys sb.1.delPerm t₀ m ht₀)) ∪
            sb.1.insertedSet t₀ m ht₀
          then some (sb.1.kv u).val else none := by
      dsimp only [C_A, ops_A]
      rw [sb.1.elemSlice_modeOps_eq_trueCandidate withQueries ht₀]
      exact decodeDict_modeCandidateOps_eq withQueries hcorr sb.1 ht₀ _ hdisj_A
    have hCB_mem : C_B sb ∈ stateFiber D_det step_end (dict_B sb) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [C_B, ops_B, dict_B]
        rw [dite_eq_left hB_card, val_pairBOf_eq sb.1 ht₀ hB_card hdisj_B]
        exact decodeDict_modeCandidateOps_eq withQueries hcorr sb.1 ht₀ hB_card hdisj_B⟩
    exact ⟨hB_card, hdisj_B, hdisj_A,
      sb.1.decodeDict_memAt_modeOps withQueries hcorr ht₀_n, hdec_A, hCB_mem⟩
  -- Prefix-freeness and target8 injectivity on each obs8 fiber of p.support
  have hdecode (sb₁ : Ω) (hsb₁ : sb₁ ∈ p.support) (sb₂ : Ω) (hsb₂ : sb₂ ∈ p.support)
      (hobs : obs8 t₀ m ht₀ sb₁ = obs8 t₀ m ht₀ sb₂) (hpref : msg sb₁ <+: msg sb₂) :
      msg sb₁ = msg sb₂ ∧ target8 t₀ m ht₀ sb₁ = target8 t₀ m ht₀ sb₂ := by
    obtain ⟨hFg₁, _, hcap₁⟩ := hp_supp sb₁ hsb₁
    obtain ⟨hFg₂, _, _⟩ := hp_supp sb₂ hsb₂
    obtain ⟨hBc₁, hdisjB₁, hdisjA₁, hdec_bef₁, hdec_A₁, hCB_mem₁⟩ := hstate sb₁ hFg₁
    obtain ⟨hBc₂, hdisjB₂, hdisjA₂, hdec_bef₂, hdec_A₂, hCB_mem₂⟩ := hstate sb₂ hFg₂
    obtain ⟨ha, hB, hd⟩ := Prod.mk.inj hobs |>.imp id Prod.mk.inj
    have hA_eq : sb₁.1.insertedSet t₀ m ht₀ = sb₂.1.insertedSet t₀ m ht₀ := by
      simp only [HardKeyValSeed.insertedSet, Function.Embedding.ext (congrFun ha)]
    obtain ⟨hm₁, hp2⟩ := prefix_append_of_length_eq
      (by simp only [m₁, length_encodeRestr, hB]) hpref
    have hkvB : ∀ x ∈ sb₁.2, sb₁.1.kv x = sb₂.1.kv x := encodeRestr_inj hB hm₁
    have hopsB : ops_B sb₁ = ops_B sb₂ := by
      dsimp only [ops_B]; rw [dite_eq_left hBc₁, dite_eq_left hBc₂]
      exact modeCandidateOps_congr withQueries ht₀ hBc₁ hBc₂ ha hB hd hkvB
    obtain ⟨hm₂, hp3⟩ := prefix_append_of_length_eq
      (by simp only [m₂, length_encodeFintype]) hp2
    have hcm : C_mix sb₁ = C_mix sb₂ := encodeFintype_injective hm₂
    obtain ⟨hmdiff, hp6, (hSB : S_B sb₁ = S_B sb₂), hCA⟩ :=
      postMemDiffCode_prefix_imp D_det step₀ hcm hopsB
        subset_rfl subset_rfl Finset.sdiff_disjoint Finset.sdiff_disjoint hp3
    have hm₆ : m₆ sb₁ = m₆ sb₂ := (prefix_append_of_length_eq (v₁ := []) (v₂ := [])
      (by simp only [m₆, length_encodeMemFinset]) (by simpa only [List.append_nil] using hp6)).1
    -- Recover K \ D and kv on (K \ D) ∪ A from C_A
    let KD₁ := sb₁.1.activeKeys t₀ ht₀_n \
      Finset.univ.image (segDeletedKeys sb₁.1.keys sb₁.1.delPerm t₀ m ht₀)
    let KD₂ := sb₂.1.activeKeys t₀ ht₀_n \
      Finset.univ.image (segDeletedKeys sb₂.1.keys sb₂.1.delPerm t₀ m ht₀)
    obtain ⟨hKDA_eq, hkv_KDA_val⟩ := dom_eq_of_ite_some_eq
      (hdec_A₁ ▸ hdec_A₂ ▸ congrArg (decodeDict D_det step_end) hCA)
    have hKD_eq : KD₁ = KD₂ := by
      dsimp only [KD₁, KD₂]
      rw [← Finset.union_sdiff_cancel_right
            (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisjA₁.symm),
          ← Finset.union_sdiff_cancel_right
            (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisjA₂.symm),
          hKDA_eq, hA_eq]
    have hkv_KDA (u : Fin U) (hu : u ∈ KD₁ ∪ sb₁.1.insertedSet t₀ m ht₀) :
        sb₁.1.kv u = sb₂.1.kv u := Fin.ext (hkv_KDA_val u hu)
    -- Recover dict_B, C_B, and C_bef
    have hdictB : dict_B sb₁ = dict_B sb₂ := by
      dsimp only [dict_B]
      rw [val_pairBOf_eq sb₁.1 ht₀ hBc₁ hdisjB₁, val_pairBOf_eq sb₂.1 ht₀ hBc₂ hdisjB₂]
      refine ite_mem_congr none (congrArg₂ (· ∪ ·) hKD_eq hB) fun u hu => ?_
      rcases Finset.mem_union.mp hu with huKD | huB
      · rw [hkv_KDA u (Finset.mem_union_left _ huKD)]
      · rw [hkvB u huB]
    have hCB : C_B sb₁ = C_B sb₂ :=
      encodeMemFinset_inj hCB_mem₁ (hdictB ▸ hCB_mem₂) (Nat.le_floor hcap₁)
        (by simpa only [m₆, hdictB] using hm₆)
    have hCbef : C_bef sb₁ = C_bef sb₂ := funext fun j => by
      by_cases hj : j ∈ S_B sb₁
      · exact (mixMem_of_mem hj : C_mix sb₁ j = C_bef sb₁ j).symm.trans
          ((congrFun hcm j).trans (mixMem_of_mem (hSB ▸ hj) : C_mix sb₂ j = C_bef sb₂ j))
      · exact (D_det.nextMem_runInterval_eq_of_notMem_probedCellsInterval step₀ (C_bef sb₁)
          (ops_B sb₁) hj).symm.trans ((congrFun hCB j).trans
            (D_det.nextMem_runInterval_eq_of_notMem_probedCellsInterval step₀ (C_bef sb₂)
              (ops_B sb₂) (hSB ▸ hj : j ∉ S_B sb₂)))
    obtain ⟨hK_eq, hkv_K_val⟩ := dom_eq_of_ite_some_eq
      (hdec_bef₁ ▸ hdec_bef₂ ▸ congrArg (decodeDict D_det step₀) hCbef)
    refine ⟨by simp only [msg, hm₁, hm₂, show m_diff sb₁ = m_diff sb₂ from hmdiff, hm₆],
      Prod.ext hKD_eq ?_⟩
    dsimp only [target8]
    refine ite_mem_congr _
      (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) hK_eq hA_eq) hB) fun u hu => ?_
    rcases Finset.mem_union.mp hu with huKA | huB
    · rcases Finset.mem_union.mp huKA with huK | huA
      · rw [Fin.ext (hkv_K_val u huK)]
      · rw [hkv_KDA u (Finset.mem_union_right _ huA)]
    · rw [hkvB u huB]
  -- Prefix-free entropy compression vs conditioned fiber entropy lower bound
  let joint_ot := p.map fun sb => (obs8 t₀ m ht₀ sb, target8 t₀ m ht₀ sb)
  have hcomp_bound : PMF.conditionalEntropy joint_ot ≤
      ∑ sb : Ω, (p sb).toReal * ((msg sb).length : ℝ) :=
    conditionalEntropy_map_le_expected_length_of_isPrefixFree p (obs8 t₀ m ht₀) (target8 t₀ m ht₀)
      msg (fun _ _ ⟨sb₁, ⟨h₁, ho₁⟩, hy₁⟩ _ ⟨sb₂, ⟨h₂, ho₂⟩, hy₂⟩ hp => by
        subst hy₁; subst hy₂; exact (hdecode sb₁ h₁ sb₂ h₂ (ho₁.trans ho₂.symm) hp).1)
      (fun sb₁ h₁ sb₂ h₂ hobs heq =>
        (hdecode sb₁ h₁ sb₂ h₂ hobs ⟨[], by simpa only [List.append_nil] using heq⟩).2)
  let M_nat := (U - 3 * m).choose (n - m) * V ^ (n + 2 * m - g)
  have hM_pos : (0 : ℝ) < (M_nat : ℝ) := by
    dsimp only [M_nat]; exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.pow_pos hV)
  have hent_lo : Real.logb 2 (((μ_g.map W) true).toReal) + Real.logb 2 (M_nat : ℝ) ≤
      PMF.conditionalEntropy joint_ot :=
    logb_prob_add_logb_le_conditionalEntropy_of_fiber_le μ_g W (obs8 t₀ m ht₀) (target8 t₀ m ht₀)
      hM_pos hW0 (fiber_le_queryFreePoolDist hU hV hm_n hg ctx)
  -- Lower bound Real.logb 2 M_nat
  have hlog_M : benchmarkBits U V n + (3 / 2) * (m : ℝ) * Real.logb 2 V -
      (m : ℝ) * Real.logb 2 ((U : ℝ) / (n : ℝ)) - 5 * (m : ℝ) ≤ Real.logb 2 (M_nat : ℝ) := by
    have hc_pos : (0 : ℝ) < ((U - 3 * m).choose (n - m) : ℝ) := mod_cast Nat.choose_pos (by omega)
    have hv_pos : (0 : ℝ) < ((V ^ (n + 2 * m - g) : ℕ) : ℝ) := mod_cast Nat.pow_pos hV
    have hchoose_gap := logb_choose_sub_logb_sub_three_mul_choose_sub_le hU
      (by omega : 1 ≤ m) (by omega : m ≤ n)
    have hg_le : 2 * (g : ℝ) ≤ (m : ℝ) := mod_cast (by omega : 2 * g ≤ m)
    have hexp_ge : (n : ℝ) + (3 / 2) * (m : ℝ) ≤ ((n + 2 * m - g : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
    have hv_gap := mul_le_mul_of_nonneg_right hexp_ge
      (Real.logb_nonneg (b := 2) (x := V) (by norm_num) (by exact_mod_cast hV))
    dsimp only [M_nat]
    rw [benchmarkBits_eq, Nat.cast_mul, Real.logb_mul hc_pos.ne' hv_pos.ne',
      Nat.cast_pow, Real.logb_pow]
    linarith
  -- Pointwise length bound on p.support
  let C_upper := benchmarkBits U V n + (m : ℝ) * Real.logb 2 V + 2 * R +
    2 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) + γ * (m : ℝ) * Real.logb 2 U + 3
  have hexp_msg : (∑ sb : Ω, (p sb).toReal * ((msg sb).length : ℝ)) ≤ C_upper := by
    refine (PMF.sum_toReal_mul_mono_support p (g := fun _ => C_upper) fun sb hsb => ?_).trans_eq
      (by rw [← Finset.sum_mul, PMF.sum_toReal p, one_mul])
    obtain ⟨hFg_sb, ⟨hBc', hcons'⟩, hcap⟩ := hp_supp sb hsb
    obtain ⟨hBc, _, _, _, _, hCB_mem⟩ := hstate sb hFg_sb
    have hopsB_eq : ops_B sb = sb.1.modeCandidateOps withQueries t₀ m ht₀ sb.2 hBc' :=
      dite_eq_left hBc'
    have hm1 : ((m₁ sb).length : ℝ) ≤ (m : ℝ) * Real.logb 2 V + 1 := by
      simpa only [m₁, length_encodeRestr, Fintype.card_fin, hBc, Nat.cast_pow, Real.logb_pow]
        using (clog_two_lt_logb_add_one (pow_pos (by omega : 0 < V) m)).le
    have hm2 : ((m₂ sb).length : ℝ) ≤ benchmarkBits U V n + R := by
      simpa only [m₂, length_encodeFintype, card_mem, ← pow_mul, Nat.clog_pow _ _ Nat.one_lt_two,
        mul_comm] using hspace
    have hmdiff := length_postMemDiffCode_le D_det step₀ (C_bef sb) (S_B sb) (ops_A sb) (ops_B sb)
      (hopsB_eq ▸ hcons') subset_rfl
    have hm6 : ((m₆ sb).length : ℝ) ≤ R + 2 + γ * (m : ℝ) * Real.logb 2 U := by
      dsimp only [m₆]; rw [length_encodeMemFinset]
      have hK_pos : 1 ≤ K_cap :=
        (Finset.card_pos.mpr ⟨C_B sb, hCB_mem⟩).trans_le (Nat.le_floor hcap)
      have hlogK : Real.logb 2 (K_cap : ℝ) ≤ R + 1 + γ * (m : ℝ) * Real.logb 2 U := by
        refine (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hK_pos)
          (Nat.floor_le (by dsimp only [M_cap]; positivity))).trans_eq ?_
        dsimp only [M_cap]
        rw [Real.logb_mul (by positivity) (by positivity),
          Real.logb_rpow (by norm_num) (by norm_num),
          Real.logb_rpow_eq_mul_logb_of_pos hU_pos]
      linarith [(clog_two_lt_logb_add_one hK_pos).le]
    simp only [msg, List.length_append, Nat.cast_add]; dsimp only [C_upper]; linarith
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := mod_cast hm
  linarith

end Cslib.DataStructure.Dictionary.CellProbe
