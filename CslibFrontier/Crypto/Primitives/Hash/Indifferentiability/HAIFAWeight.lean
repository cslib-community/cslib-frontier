/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HAIFAInv

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Probability.PMF.WeightedCoupling
import CslibFrontier.Tactic.SuppCases

/-!
# HAIFA Indifferentiability: Weighted Consistency Tower

This module proves the weight-accounting lemmas for each transition of `haifaPhase1Handler`,
the single-step weighted consistency bounds (`haifaWeighted_P_step`, `haifaWeighted_H_step`),
the Phase 2 weighted completion bounds (`haifaPhase2EncodeBlocks_weighted`,
`haifaPhase2Encode_weighted`, `haifaPhase2All_weighted`), and the full coupled weighted
consistency bound (`haifaCoupled_weighted_init`).

It is imported privately by `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HAIFA` so
internal weighted-coupling lemmas are not re-exported.

## Scope

* **Information-theoretic / query-bounded model:** Weighted consistency holds for arbitrary
  probabilistic distinguishers without runtime bounds.

## Main results

* `Cslib.Crypto.haifaStepBlockOnPath_weight_eq`, `Cslib.Crypto.haifaStepOffPath_weight_eq`,
  `Cslib.Crypto.haifaStepLeafMiss_weight_eq`: table-plus-pending weight invariants.
* `Cslib.Crypto.haifaWeighted_P_step`, `Cslib.Crypto.haifaWeighted_H_step`: Phase 1 step bounds.
* `Cslib.Crypto.haifaPhase2EncodeBlocks_weighted`, `Cslib.Crypto.haifaPhase2Encode_weighted`,
  `Cslib.Crypto.haifaPhase2All_weighted`: Phase 2 weighted completion bounds.
* `Cslib.Crypto.haifaCoupled_weighted_init`: full coupled weighted consistency bound.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Weight accounting for single transitions -/

theorem haifaStepBlockOnPath_weight_eq {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {p : HAIFAQuery H B S K} {i : Fin K} {pref : List B} {y : H}
    {st : HAIFACoupledState H B S K} (hinv : HAIFAGoodInv iv finalBlock st)
    (hs : st.bad = false) (hlu : st.table.lookup p = none) (hctr : p.ctr = .block i)
    (htp : st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = some pref)
    (hb : (haifaStepBlockOnPath st p i pref y).bad = false) :
    (haifaStepBlockOnPath st p i pref y).table.length +
        haifaPending iv finalBlock (haifaStepBlockOnPath st p i pref y) =
      st.table.length + haifaPending iv finalBlock st + 1 := by
  have hfr : ¬haifaTouched st.table p.salt i y := by
    rw [← haifaTouchedBool_eq_true_iff]
    simp only [haifaStepBlockOnPath, hs, Bool.false_or] at hb
    simp [hb]
  have hp : haifaPending iv finalBlock (haifaStepBlockOnPath st p i pref y) =
      haifaPending iv finalBlock st := by
    unfold haifaPending haifaStepBlockOnPath
    exact congrArg List.length (List.filter_congr fun ⟨⟨s, m⟩, _⟩ _ => by
      dsimp only
      rw [haifaWalk_cons_onpath_eq hinv hlu hctr htp hfr s m])
  rw [hp]
  simp only [haifaStepBlockOnPath, List.length_cons]
  omega

theorem haifaStepOffPath_weight_eq {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {p : HAIFAQuery H B S K} {y : H}
    {st : HAIFACoupledState H B S K} (hinv : HAIFAGoodInv iv finalBlock st)
    (hoff : (∃ i, p.ctr = .block i ∧
        st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = none) ∨
      (∃ len, p.ctr = .final len ∧
        (p.block ≠ finalBlock ∨ st.tree (p.salt, p.cv, len) = none ∨
          ∃ pref, st.tree (p.salt, p.cv, len) = some pref ∧ ¬pref.length ≤ K))) :
    (haifaStepOffPath st p y).table.length +
        haifaPending iv finalBlock (haifaStepOffPath st p y) =
      st.table.length + haifaPending iv finalBlock st + 1 := by
  have hp : haifaPending iv finalBlock (haifaStepOffPath st p y) =
      haifaPending iv finalBlock st := by
    unfold haifaPending haifaStepOffPath
    exact congrArg List.length (List.filter_congr fun ⟨⟨s, m⟩, _⟩ _ => by
      dsimp only
      rw [haifaWalk_cons_offpath_eq hinv (y := y) hoff s m])
  rw [hp]
  simp only [haifaStepOffPath, List.length_cons]
  omega

theorem haifaStepLeafMiss_weight_eq {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {p : HAIFAQuery H B S K} {len : Fin (K + 1)}
    {pref : List B} {hlen : pref.length ≤ K} {y : H} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st) (hlu : st.table.lookup p = none)
    (hctr : p.ctr = .final len) (hfb : p.block = finalBlock)
    (htr : st.tree (p.salt, p.cv, len) = some pref)
    (hcm : st.cacheF.lookup (p.salt, ⟨pref, hlen⟩) = none) :
    (haifaStepLeafMiss st p (p.salt, ⟨pref, hlen⟩) y).table.length +
        haifaPending iv finalBlock (haifaStepLeafMiss st p (p.salt, ⟨pref, hlen⟩) y) =
      st.table.length + haifaPending iv finalBlock st + 1 := by
  have hleaf := haifaGoodInv_cons_leaf hinv (hlen := hlen) (y := y) hlu hctr hfb htr
    (cf' := ((p.salt, ⟨pref, hlen⟩), y) :: st.cacheF)
    (List.pairwise_cons.mpr ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hcm q hq),
      hinv.cacheF_nodup⟩)
    (by simp) (fun _ hne => List.lookup_cons_of_ne hne)
  have hp : haifaPending iv finalBlock (haifaStepLeafMiss st p (p.salt, ⟨pref, hlen⟩) y) =
      haifaPending iv finalBlock st := by
    unfold haifaPending haifaStepLeafMiss
    simp only [List.filter_cons, hleaf.2.1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    exact congrArg List.length (List.filter_congr fun ⟨⟨s, m⟩, _⟩ hq => by
      dsimp only
      rw [hleaf.2.2.2 (s, m) (Ne.symm (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hcm _ hq)))])
  rw [hp]
  simp only [haifaStepLeafMiss, List.length_cons]
  omega

/-! ### Phase 1 single-step weighted bounds -/

private theorem haifaWeighted_P_step_map {H B S : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} (f : HAIFAQuery H B S K → H) (p : HAIFAQuery H B S K)
    (st : HAIFACoupledState H B S K) (R : ℝ≥0∞)
    (g : H × HAIFACoupledState H B S K → ℝ≥0∞)
    {F : H → HAIFACoupledState H B S K}
    (heq : haifaPhase1Handler finalBlock (.inr (.inr p)) st =
      (PMF.uniformOfFintype H).map fun v => (v, F v))
    (hcons_eq : haifaConsistent iv finalBlock f (F (f p)) →
      (F (f p)).table.length + haifaPending iv finalBlock (F (f p)) =
        st.table.length + haifaPending iv finalBlock st + 1)
    (hg : ∀ y ∈ (haifaPhase1Handler finalBlock (.inr (.inr p)) st).support,
      haifaConsistent iv finalBlock f y.2 → y.1 = f p →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + haifaPending iv finalBlock y.2)) :
    weightedSupportSum (haifaPhase1Handler finalBlock (.inr (.inr p)) st)
        (fun y => haifaConsistent iv finalBlock f y.2 ∧ y.1 = f p) g ≤
      R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + haifaPending iv finalBlock st) := by
  rw [heq]
  refine weightedSupportSum_uniformOfFintype_map_le _ _ g (f p) _
    (fun v hv hq => hv hq.2) fun hq => ?_
  have hs1 := hg (f p, F (f p)) (heq ▸ by simp) hq.1 hq.2
  rwa [hcons_eq hq.1, pow_succ, ← mul_assoc] at hs1

-- game-spelling: exempt[ennreal-in-signature] (internal helper; privately imported by HAIFA.lean)
theorem haifaWeighted_P_step {H B S : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} (f : HAIFAQuery H B S K → H) (p : HAIFAQuery H B S K)
    (st : HAIFACoupledState H B S K) (hc : haifaConsistent iv finalBlock f st) (R : ℝ≥0∞)
    (g : H × HAIFACoupledState H B S K → ℝ≥0∞)
    (hg : ∀ y ∈ (haifaPhase1Handler finalBlock (.inr (.inr p)) st).support,
      haifaConsistent iv finalBlock f y.2 → y.1 = f p →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + haifaPending iv finalBlock y.2)) :
    weightedSupportSum (haifaPhase1Handler finalBlock (.inr (.inr p)) st)
        (fun y => haifaConsistent iv finalBlock f y.2 ∧ y.1 = f p) g ≤
      R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + haifaPending iv finalBlock st) := by
  cases hlu : st.table.lookup p with
  | some y =>
    have heq : haifaPhase1Handler finalBlock (.inr (.inr p)) st = PMF.pure (y, st) := by
      simp [haifaPhase1Handler, hlu]
    rw [heq, weightedSupportSum_pure]
    split_ifs with h
    · exact hg _ (heq ▸ by simp) h.1 h.2
    · exact zero_le
  | none =>
    cases hctr : p.ctr with
    | block i =>
      cases htr : st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
      | some pref =>
        refine haifaWeighted_P_step_map f p st R g
          (by simp [haifaPhase1Handler, hlu, hctr, htr])
          (fun hc' => haifaStepBlockOnPath_weight_eq hc.2.1 hc.1 hlu hctr htr hc'.1) hg
      | none =>
        refine haifaWeighted_P_step_map f p st R g
          (by simp [haifaPhase1Handler, hlu, hctr, htr])
          (fun _ => haifaStepOffPath_weight_eq hc.2.1 (Or.inl ⟨i, hctr, htr⟩)) hg
    | final len =>
      by_cases hfb : p.block = finalBlock
      · cases htr : st.tree (p.salt, p.cv, len) with
        | none =>
          refine haifaWeighted_P_step_map f p st R g
            (by simp [haifaPhase1Handler, hlu, hctr, hfb, htr])
            (fun _ => haifaStepOffPath_weight_eq hc.2.1
              (Or.inr ⟨len, hctr, Or.inr (Or.inl htr)⟩)) hg
        | some pref =>
          by_cases hlen : pref.length ≤ K
          · cases hcm : st.cacheF.lookup (p.salt, ⟨pref, hlen⟩) with
            | some y =>
              have heq : haifaPhase1Handler finalBlock (.inr (.inr p)) st =
                  PMF.pure (y, { st with table := (p, y) :: st.table }) := by
                simp [haifaPhase1Handler, hlu, hctr, hfb, htr, hlen, hcm]
              rw [heq, weightedSupportSum_pure]
              split_ifs with h
              · have hleaf := haifaGoodInv_cons_leaf hc.2.1 hlu hctr hfb htr
                  hc.2.1.cacheF_nodup hcm (fun _ _ => rfl)
                have hpend := haifaPending_leaf_hit (st := st)
                  (st' := { st with table := (p, y) :: st.table })
                  rfl hc.2.1.cacheF_nodup (by simp [hcm]) hleaf.2.1 hleaf.2.2.1 hleaf.2.2.2
                have hlen_eq : ({ st with table := (p, y) :: st.table }).table.length +
                    haifaPending iv finalBlock { st with table := (p, y) :: st.table } =
                    st.table.length + haifaPending iv finalBlock st := by
                  simp only [List.length_cons]; omega
                rw [← hlen_eq]
                exact hg _ (heq ▸ by simp) h.1 h.2
              · exact zero_le
            | none =>
              refine haifaWeighted_P_step_map f p st R g
                (by simp [haifaPhase1Handler, hlu, hctr, hfb, htr, hlen, hcm])
                (fun _ => haifaStepLeafMiss_weight_eq hc.2.1 hlu hctr hfb htr hcm) hg
          · refine haifaWeighted_P_step_map f p st R g
              (by simp [haifaPhase1Handler, hlu, hctr, hfb, htr, hlen])
              (fun _ => haifaStepOffPath_weight_eq hc.2.1
                (Or.inr ⟨len, hctr, Or.inr (Or.inr ⟨pref, htr, hlen⟩)⟩)) hg
      · refine haifaWeighted_P_step_map f p st R g
          (by simp [haifaPhase1Handler, hlu, hctr, hfb])
          (fun _ => haifaStepOffPath_weight_eq hc.2.1 (Or.inr ⟨len, hctr, Or.inl hfb⟩)) hg

-- game-spelling: exempt[ennreal-in-signature] (internal helper; privately imported by HAIFA.lean)
theorem haifaWeighted_H_step {H B S : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} (f : HAIFAQuery H B S K → H) (sm : S × HAIFAMsg B K)
    (st : HAIFACoupledState H B S K) (hc : haifaConsistent iv finalBlock f st) (R : ℝ≥0∞)
    (g : H × HAIFACoupledState H B S K → ℝ≥0∞)
    (hg : ∀ y ∈ (haifaPhase1Handler finalBlock (.inr (.inl sm)) st).support,
      haifaConsistent iv finalBlock f y.2 → y.1 = haifaEval f iv finalBlock sm.1 sm.2 →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + haifaPending iv finalBlock y.2)) :
    weightedSupportSum (haifaPhase1Handler finalBlock (.inr (.inl sm)) st)
        (fun y => haifaConsistent iv finalBlock f y.2 ∧
          y.1 = haifaEval f iv finalBlock sm.1 sm.2) g ≤
      R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + haifaPending iv finalBlock st) := by
  cases hcm : st.cacheF.lookup sm with
  | some z =>
    have heq : haifaPhase1Handler finalBlock (.inr (.inl sm)) st =
        PMF.pure (z, { st with hQueries := sm :: st.hQueries }) := by
      simp [haifaPhase1Handler, hcm]
    rw [heq, weightedSupportSum_pure]
    split_ifs with h
    · exact hg _ (heq ▸ by simp) h.1 h.2
    · exact zero_le
  | none =>
    have heq : haifaPhase1Handler finalBlock (.inr (.inl sm)) st =
        (PMF.uniformOfFintype H).map fun z => (z, haifaStepHMiss st sm z) := by
      simp [haifaPhase1Handler, hcm]
    rw [heq]
    refine weightedSupportSum_uniformOfFintype_map_le _ _ g
      (haifaEval f iv finalBlock sm.1 sm.2) _ (fun v hv hq => hv hq.2) fun hq => ?_
    have hnone : haifaWalk st.table finalBlock sm.1 iv sm.2 = none := by
      cases hw : haifaWalk st.table finalBlock sm.1 iv sm.2 with
      | none => rfl
      | some v => have := hc.2.1.completed_eq_cache sm.1 sm.2 v hw; simp [hcm] at this
    have hs1 := hg _ (heq ▸ by simp) hq.1 hq.2
    have hp : haifaPending iv finalBlock
        (haifaStepHMiss st sm (haifaEval f iv finalBlock sm.1 sm.2)) =
        haifaPending iv finalBlock st + 1 := by
      simp [haifaStepHMiss, haifaPending, hnone]
    rwa [hp, ← add_assoc, pow_succ, ← mul_assoc] at hs1

/-! ### Phase 2 and full coupled weighted consistency -/

open scoped Classical in
-- game-spelling: exempt[ennreal-in-signature] (internal helper; privately imported by HAIFA.lean)
theorem haifaPhase2EncodeBlocks_weighted {H B S : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} (f : HAIFAQuery H B S K → H)
    {s : S} {pref bs : List B} {i : ℕ} (hpl : pref.length = i) (hle : i + bs.length ≤ K)
    (h : H) (st : HAIFACoupledState H B S K) (hc : haifaConsistent iv finalBlock f st)
    (hpref : haifaWalkBlocks st.table s iv 0 pref = some h)
    (g : H × HAIFACoupledState H B S K → ℝ≥0∞)
    (hg : ∀ x ∈ ((haifaPhase2Steps finalBlock s h (haifaEncodeBlocks i bs hle)).run st).support,
      haifaConsistent iv finalBlock f x.2 →
      g x ≤ (Fintype.card H : ℝ≥0∞) ^ (x.2.table.length + haifaPending iv finalBlock x.2)) :
    weightedSupportSum ((haifaPhase2Steps finalBlock s h (haifaEncodeBlocks i bs hle)).run st)
        (fun x => haifaConsistent iv finalBlock f x.2) g ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + haifaPending iv finalBlock st) := by
  induction bs generalizing pref i h st with
  | nil =>
    simp only [haifaEncodeBlocks, haifaPhase2Steps, StateT.run_pure, PMF.monad_pure_eq_pure,
      weightedSupportSum_pure, ite_eq_left_iff.mpr fun h' => absurd hc h']
    exact hg (h, st) (by simp [haifaEncodeBlocks, haifaPhase2Steps, StateT.run_pure]) hc
  | cons b rest ih =>
    have hi : i < K := by simp only [List.length_cons] at hle; omega
    simp only [haifaEncodeBlocks, haifaPhase2Steps, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine (weightedSupportSum_bind_le _ _
      (fun y : H × HAIFACoupledState H B S K =>
        haifaConsistent iv finalBlock f y.2 ∧ y.1 = f ⟨h, b, s, .block ⟨i, hi⟩⟩)
      (fun x : H × HAIFACoupledState H B S K => haifaConsistent iv finalBlock f x.2) g
      (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + haifaPending iv finalBlock y.2))
      (fun y hy1 x hx2 hxcons => by
        have hmon2 := haifaPhase2Steps_mono finalBlock s y.1 _ y.2 x hx2
        have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
          Bool.noConfusion ((hmon2.1 hb).symm.trans hxcons.1)
        exact ⟨⟨hybad,
            (haifaPhase2BlockStep_preserves_goodInv hi hpl hc.2.1 hpref hy1 hybad).1,
            fun e he => hxcons.2.2.1 e (hmon2.2.1 e he),
            fun s m v he => hxcons.2.2.2 s m v (hmon2.2.2.1 _ he)⟩,
          (hxcons.2.2.1 _ (hmon2.2.1 _
            (haifaPhase1_P_mem_table finalBlock ⟨h, b, s, .block ⟨i, hi⟩⟩ st hy1))).symm⟩)
      (fun y hy1 ⟨hycons, _⟩ => by
        obtain ⟨_, hywalk, _⟩ := haifaPhase2BlockStep_preserves_goodInv hi hpl hc.2.1
          hpref hy1 hycons.1
        exact ih (by simp [hpl]) (by simp only [List.length_cons] at hle; omega)
          y.1 y.2 hycons hywalk
          fun x hx2 hxcons =>
            hg x ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy1, hx2⟩) hxcons)).trans ?_
    simpa only [StateT.run, one_mul] using
      haifaWeighted_P_step f ⟨h, b, s, .block ⟨i, hi⟩⟩ st hc 1
        (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + haifaPending iv finalBlock y.2))
        (fun _ _ _ _ => by rw [one_mul])

open scoped Classical in
-- game-spelling: exempt[ennreal-in-signature] (internal helper; privately imported by HAIFA.lean)
theorem haifaPhase2Encode_weighted {H B S : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} (f : HAIFAQuery H B S K → H)
    (sm : S × HAIFAMsg B K) (st : HAIFACoupledState H B S K)
    (hc : haifaConsistent iv finalBlock f st) :
    weightedSupportSum ((haifaPhase2Steps finalBlock sm.1 iv (haifaEncode finalBlock sm.2)).run st)
        (fun x => haifaConsistent iv finalBlock f x.2)
        (fun x => (Fintype.card H : ℝ≥0∞) ^ (x.2.table.length + haifaPending iv finalBlock x.2)) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + haifaPending iv finalBlock st) := by
  rw [haifaEncode, haifaPhase2Steps_append]
  refine (weightedSupportSum_bind_le _ _
    (fun y => haifaConsistent iv finalBlock f y.2) _ _
    (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + haifaPending iv finalBlock y.2))
    (fun y hy1 x hx2 hxcons => by
      have hmon2 := haifaPhase2Steps_mono finalBlock sm.1 y.1 _ y.2 x hx2
      have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
        Bool.noConfusion ((hmon2.1 hb).symm.trans hxcons.1)
      exact ⟨hybad,
        (haifaPhase2EncodeBlocks_preserves_goodInv (pref := []) (i := 0) rfl
          (by simpa using sm.2.property) hc.2.1 rfl hy1 hybad).1,
        fun e he => hxcons.2.2.1 e (hmon2.2.1 e he),
        fun s m v he => hxcons.2.2.2 s m v (hmon2.2.2.1 _ he)⟩)
    (fun y _ hycons => by
      let p : HAIFAQuery H B S K :=
        ⟨y.1, finalBlock, sm.1, .final ⟨sm.2.val.length, Nat.lt_succ_of_le sm.2.property⟩⟩
      simp only [haifaPhase2Steps, bind_pure]
      have hwp := haifaWeighted_P_step f p y.2 hycons 1
        (fun x => (Fintype.card H : ℝ≥0∞) ^ (x.2.table.length + haifaPending iv finalBlock x.2))
        (fun _ _ _ _ => by rw [one_mul])
      rw [one_mul] at hwp
      refine (weightedSupportSum_mono (fun x hx_supp hx => ⟨hx, ?_⟩) (fun _ _ _ => le_rfl)).trans
        hwp
      exact (hx.2.2.1 _ (haifaPhase1_P_mem_table finalBlock p y.2 hx_supp)).symm)).trans ?_
  exact haifaPhase2EncodeBlocks_weighted f (pref := []) (i := 0) rfl
    (by simpa using sm.2.property) iv st hc rfl _ fun _ _ _ => le_rfl

-- game-spelling: exempt[ennreal-in-signature] (internal helper; privately imported by HAIFA.lean)
theorem haifaPhase2All_weighted {H B S : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} (f : HAIFAQuery H B S K → H)
    (ms : List (S × HAIFAMsg B K)) (st : HAIFACoupledState H B S K)
    (hc : haifaConsistent iv finalBlock f st)
    (hmc : ∀ q ∈ ms, (st.cacheF.lookup q).isSome)
    (hpend : ∀ q, (st.cacheF.lookup q).isSome →
      (haifaWalk st.table finalBlock q.1 iv q.2).isNone → q ∈ ms) :
    weightedSupportSum ((haifaPhase2All iv finalBlock ms).run st)
        (fun x => haifaConsistent iv finalBlock f x.2)
        (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + haifaPending iv finalBlock st) := by
  induction ms generalizing st with
  | nil =>
    have hp0 : haifaPending iv finalBlock st = 0 := by
      unfold haifaPending
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro ⟨⟨s, m⟩, v⟩ hp hnone
      have hlu := (List.lookup_eq_some_iff_mem
        (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hc.2.1.cacheF_nodup))).mpr hp
      exact List.not_mem_nil (hpend (s, m) (by simp [hlu]) hnone)
    simp [haifaPhase2All, StateT.run_pure, hc, hp0]
  | cons sm rest ih =>
    simp only [haifaPhase2All, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine (weightedSupportSum_bind_le _ _
      (fun y : H × HAIFACoupledState H B S K => haifaConsistent iv finalBlock f y.2)
      (fun x : Unit × HAIFACoupledState H B S K => haifaConsistent iv finalBlock f x.2)
      (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length)
      (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + haifaPending iv finalBlock y.2))
      (fun y hy1 x hx2 hxcons => by
        have hmon2 := haifaPhase2All_mono iv finalBlock rest y.2 x hx2
        have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
          Bool.noConfusion ((hmon2.1 hb).symm.trans hxcons.1)
        exact ⟨hybad,
          (haifaPhase2Encode_preserves_goodInv hc.2.1 (hmc sm List.mem_cons_self) hy1 hybad).1,
          fun e he => hxcons.2.2.1 e (hmon2.2.1 e he),
          fun s m v he => hxcons.2.2.2 s m v (hmon2.2.2.1 _ he)⟩)
      (fun y hy1 hycons => by
        have hmon1 := haifaPhase2Steps_mono finalBlock sm.1 iv (haifaEncode finalBlock sm.2)
          st y hy1
        obtain ⟨_, hym, hycf⟩ := haifaPhase2Encode_preserves_goodInv hc.2.1
          (hmc sm List.mem_cons_self) hy1 hycons.1
        refine ih y.2 hycons (fun q hq => hycf ▸ hmc q (List.mem_cons_of_mem _ hq))
          fun q hq hnone => ?_
        have hne : q ≠ sm := fun heq => by
          subst heq
          cases hw : haifaWalk y.2.table finalBlock q.1 iv q.2 <;> simp [hw] at hym hnone
        have hold : (haifaWalk st.table finalBlock q.1 iv q.2).isNone := by
          cases hw : haifaWalk st.table finalBlock q.1 iv q.2 with
          | none => rfl
          | some v => simp [haifaWalk_mono_of_sub hmon1.2.1 hycons.2.1.table_nodup hw] at hnone
        exact (List.mem_cons.mp (hpend q (hycf ▸ hq) hold)).resolve_left hne)).trans ?_
    exact haifaPhase2Encode_weighted f sm st hc

open scoped Classical in
-- game-spelling: exempt[ennreal-in-signature] (internal helper; privately imported by HAIFA.lean)
theorem haifaCoupled_weighted_init {H B S : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    (iv : H) (finalBlock : B)
    (D : IndiffDistinguisher (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H)
    (f : HAIFAQuery H B S K → H) (b : Bool) :
    weightedSupportSum (haifaCoupledRun iv finalBlock D)
        (fun x => x.1 = b ∧ haifaConsistent iv finalBlock f x.2)
        (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length) ≤
      indiffRealFixed (haifaConstruction iv finalBlock) f D b := by
  have hc0 : haifaConsistent iv finalBlock f (haifaCoupledInit iv) :=
    ⟨rfl, haifaGoodInv_init iv finalBlock,
      fun _ h => by simp [haifaCoupledInit] at h,
      fun _ _ _ h => by simp [haifaCoupledInit] at h⟩
  have hw := indiffCoupled_weighted (haifaConstruction iv finalBlock) f
    (fun sm => haifaEval f iv finalBlock sm.1 sm.2)
    (fun sm => interpret_haifaConstruction_pure f iv finalBlock sm)
    (haifaPhase1Handler finalBlock)
    (fun st => (haifaPhase2All iv finalBlock st.hQueries).run st)
    (haifaConsistent iv finalBlock f)
    (fun s => (Fintype.card H : ℝ≥0∞) ^ s.table.length)
    (fun s => (Fintype.card H : ℝ≥0∞) ^ (s.table.length + haifaPending iv finalBlock s))
    (fun _ => True) (fun _ => rfl)
    (fun st hc => haifaPhase2All_weighted f st.hQueries st hc
      hc.2.1.hQueries_in_cache (fun q => hc.2.1.pending_in_hQueries q.1 q.2))
    (fun q' st hc _ y1 y2 hy cont b' x2 hx hxcons => by
      have hmon := haifaCoupled_run_mono iv finalBlock (cont y1) y2 x2 b' hx
      have hybad : y2.bad = false := Bool.eq_false_iff.mpr fun hb =>
        Bool.noConfusion ((hmon.1 hb).symm.trans hxcons.1)
      refine ⟨⟨hybad, haifaPhase1_preserves_goodInv (.inr q') st hc.2.1 y1 y2 hy hybad,
        fun e he => hxcons.2.2.1 e (hmon.2.1 e he),
        fun s m v he => hxcons.2.2.2 s m v (hmon.2.2 _ he)⟩, ?_⟩
      rcases q' with sm | p
      · unfold haifaPhase1Handler at hy
        cases hcm : st.cacheF.lookup sm <;> simp only [hcm] at hy
        · supp_cases hy
          exact (hxcons.2.2.2 _ _ _ (hmon.2.2 _ List.mem_cons_self)).symm
        · supp_cases hy
          exact (hc.2.2.2 _ _ _ (List.mem_of_lookup_eq_some hcm)).symm
      · exact (hxcons.2.2.1 _ (hmon.2.1 _ (haifaPhase1_P_mem_table finalBlock p st hy))).symm)
    (fun q' st hc _ c g hg => by
      rcases q' with sm | p
      · exact haifaWeighted_H_step f sm st hc c g hg
      · exact haifaWeighted_P_step f p st hc c g hg)
    D (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) D)
    b (haifaCoupledInit iv) hc0
  simpa only [haifaCoupledRun, haifaCoupledFrom, haifaCoupledInit, haifaPending,
    List.length_nil, List.filter_nil, add_zero, pow_zero, mul_one] using hw

end Cslib.Crypto
