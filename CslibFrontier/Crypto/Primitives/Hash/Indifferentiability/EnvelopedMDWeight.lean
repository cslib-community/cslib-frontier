/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.EnvelopedMDSim

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.SuppCases

/-!
# Enveloped Merkle-Damgard: Weighted Consistency Tower

This module proves the per-step and Phase 2 weighted consistency inequalities for Enveloped
Merkle-Damgard (EMD) over the two-phase coupling defined in
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.EnvelopedMDSim`, together with the
`Q * (Q + 1) / card` coupling advantage adapter `Internal.emdAdvantage_le_of_coupled`.

It is imported privately by `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.EnvelopedMD`
so internal weighted-consistency lemmas are not re-exported.

## Main results

* `Cslib.Crypto.Internal.emdWeighted_P_outer`, `Cslib.Crypto.Internal.emdWeighted_P_step`,
  `Cslib.Crypto.Internal.emdWeighted_H_step`: single-step weighted consistency bounds for `P` and
  `H`.
* `Cslib.Crypto.Internal.emdPhase2Blocks_weighted`, `Cslib.Crypto.Internal.emdPhase2Msg_weighted`,
  `Cslib.Crypto.Internal.emdPhase2All_weighted`: Phase 2 weighted consistency bounds.
* `Cslib.Crypto.Internal.emdAdvantage_le_of_coupled`: derive `Q * (Q + 1) / card`
  indifferentiability advantage from a coupled execution.

## References

* M. Bellare and T. Ristenpart, *Multi-Property-Preserving Hash Domain Extension and the EMD
  Transform*, ASIACRYPT 2006 (background credit only; no primary-PDF locator claimed).
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section EMDWeighted

variable {M H B T : Type} [DecidableEq M] [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]

private theorem emdWeight_step_map {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (f : H × B → H) (p : H × B) (st : EMDCoupledState M H B) (R : ℝ≥0∞)
    (g : H × EMDCoupledState M H B → ℝ≥0∞)
    (hg : ∀ y ∈ (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st).support,
      emdConsistent iv₁ iv₂ env enc f y.2 → y.1 = f p →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + emdPending iv₁ iv₂ env enc y.2))
    (F : H → EMDCoupledState M H B)
    (heq : emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st =
      (PMF.uniformOfFintype H).map fun v => (v, F v))
    (hcons_eq : emdConsistent iv₁ iv₂ env enc f (F (f p)) →
      (F (f p)).table.length + emdPending iv₁ iv₂ env enc (F (f p)) =
        st.table.length + emdPending iv₁ iv₂ env enc st + 1) :
    weightedSupportSum (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st)
        (fun y => emdConsistent iv₁ iv₂ env enc f y.2 ∧ y.1 = f p) g ≤
      R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + emdPending iv₁ iv₂ env enc st) := by
  rw [heq]
  refine weightedSupportSum_uniformOfFintype_map_le _ _ g (f p) _
    (fun v hv hq => hv hq.2) fun hq => ?_
  have hs1 := hg (f p, F (f p)) (heq ▸ by simp) hq.1 hq.2
  rwa [hcons_eq hq.1, pow_succ, ← mul_assoc] at hs1

/-- Weighted consistency bound for a fresh outer primitive query `(iv2, b)`. -/
theorem Internal.emdWeighted_P_outer {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    (f : H × B → H) (p : H × B) (st : EMDCoupledState M H B)
    (hc : emdConsistent iv₁ iv₂ env enc f st) (hlu : st.table.lookup p = none) (hp2 : p.1 = iv₂)
    (R : ℝ≥0∞) (g : H × EMDCoupledState M H B → ℝ≥0∞)
    (hg : ∀ y ∈ (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st).support,
      emdConsistent iv₁ iv₂ env enc f y.2 → y.1 = f p →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + emdPending iv₁ iv₂ env enc y.2)) :
    weightedSupportSum (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st)
        (fun y => emdConsistent iv₁ iv₂ env enc f y.2 ∧ y.1 = f p) g ≤
      R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + emdPending iv₁ iv₂ env enc st) := by
  have hplain (houter : ∀ pref, st.tree (env p.2).1 = some pref →
      encInv (pref, (env p.2).2) = none)
      (heq : emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st =
        (PMF.uniformOfFintype H).map fun y => (y, { st with table := (p, y) :: st.table })) :=
    emdWeight_step_map f p st R g hg _ heq fun _ => by
      have hw := (emdGoodInv_cons_plain hencInv hc.2.1 hlu (fun _ => houter)
        (fun h => absurd hp2 h) (y := f p)).2
      have hp : emdPending iv₁ iv₂ env enc { st with table := (p, f p) :: st.table } =
          emdPending iv₁ iv₂ env enc st :=
        congrArg List.length (List.filter_congr fun q _ => by rw [hw q.1])
      simp only [hp, List.length_cons]; omega
  cases htr : st.tree (env p.2).1 with
  | none =>
    exact hplain (fun _ h => by simp [htr] at h) (by simp [emdPhase1Handler, hlu, hp2, htr])
  | some pref =>
    cases hdec : encInv (pref, (env p.2).2) with
    | none =>
      exact hplain (fun _ h => by rw [htr] at h; cases h; exact hdec)
        (by simp [emdPhase1Handler, hlu, hp2, htr, hdec])
    | some m =>
      cases hcm : st.cacheF.lookup m with
      | some y =>
        have heq : emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st =
            PMF.pure (y, { st with table := (p, y) :: st.table }) := by
          simp [emdPhase1Handler, hlu, hp2, htr, hdec, hcm]
        rw [heq, weightedSupportSum_pure]
        split_ifs with h
        · have hleaf := emdGoodInv_cons_leaf hencInv hc.2.1 hlu hp2 htr hdec hc.2.1.cacheF_nodup
            hcm (fun _ _ => rfl)
          have hpend := emdPending_leaf_hit (st := st)
            (st' := { st with table := (p, y) :: st.table })
            rfl hc.2.1.cacheF_nodup (by simp [hcm]) hleaf.2.1 hleaf.2.2.1 hleaf.2.2.2
          have hlen : ({ st with table := (p, y) :: st.table }).table.length +
              emdPending iv₁ iv₂ env enc { st with table := (p, y) :: st.table } =
              st.table.length + emdPending iv₁ iv₂ env enc st := by
            simp only [List.length_cons]; omega
          rw [← hlen]; exact hg _ (heq ▸ by simp) h.1 h.2
        · exact zero_le
      | none =>
        refine emdWeight_step_map f p st R g hg (fun y => emdStepLeafMiss st p m y)
          (by simp [emdPhase1Handler, hlu, hp2, htr, hdec, hcm]) fun _ => ?_
        have hleaf := emdGoodInv_cons_leaf hencInv hc.2.1 hlu hp2 htr hdec (y := f p)
          (cf' := (m, f p) :: st.cacheF)
          (List.pairwise_cons.mpr ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hcm q hq),
            hc.2.1.cacheF_nodup⟩)
          (by simp) (fun _ hne => List.lookup_cons_of_ne hne)
        have hp : emdPending iv₁ iv₂ env enc (emdStepLeafMiss st p m (f p)) =
            emdPending iv₁ iv₂ env enc st := by
          unfold emdPending emdStepLeafMiss
          simp only [List.filter_cons, hleaf.2.1, Option.isNone_some, Bool.false_eq_true,
            ↓reduceIte]
          exact congrArg List.length (List.filter_congr fun q hq => by
            rw [hleaf.2.2.2 q.1 (Ne.symm (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hcm q hq)))])
        rw [hp]
        simp only [emdStepLeafMiss, List.length_cons]
        omega

/-- Weighted consistency bound for any Phase 1 primitive query `P(p)`. -/
theorem Internal.emdWeighted_P_step {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    (f : H × B → H) (p : H × B) (st : EMDCoupledState M H B)
    (hc : emdConsistent iv₁ iv₂ env enc f st) (R : ℝ≥0∞)
    (g : H × EMDCoupledState M H B → ℝ≥0∞)
    (hg : ∀ y ∈ (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st).support,
      emdConsistent iv₁ iv₂ env enc f y.2 → y.1 = f p →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + emdPending iv₁ iv₂ env enc y.2)) :
    weightedSupportSum (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st)
        (fun y => emdConsistent iv₁ iv₂ env enc f y.2 ∧ y.1 = f p) g ≤
      R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + emdPending iv₁ iv₂ env enc st) := by
  cases hlu : st.table.lookup p with
  | some y =>
    have heq : emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st = PMF.pure (y, st) := by
      simp [emdPhase1Handler, hlu]
    rw [heq, weightedSupportSum_pure]
    split_ifs with h
    · exact hg _ (heq ▸ by simp) h.1 h.2
    · exact zero_le
  | none =>
    by_cases hp2 : p.1 = iv₂
    · exact Internal.emdWeighted_P_outer hencInv f p st hc hlu hp2 R g hg
    · cases htr : st.tree p.1 with
      | some pref =>
        refine emdWeight_step_map f p st R g hg (fun y => emdStepInner iv₁ iv₂ env st p y)
          (by simp [emdPhase1Handler, hlu, hp2, htr]) fun hc' => ?_
        have hfr : ¬emdTouched iv₁ iv₂ env st.table (f p) := by
          rw [← emdTouchedBool_eq_true_iff]
          have hb := hc'.1
          simp only [emdStepInner, hc.1, Bool.false_or] at hb; simp [hb]
        have hw := emdWalk_cons_inner_eq hc.2.1 hlu hp2 hfr
        have hp : emdPending iv₁ iv₂ env enc (emdStepInner iv₁ iv₂ env st p (f p)) =
            emdPending iv₁ iv₂ env enc st := by
          unfold emdPending emdStepInner
          dsimp only
          exact congrArg List.length (List.filter_congr fun q _ => by rw [hw (enc q.1)])
        rw [hp]
        simp only [emdStepInner, List.length_cons]
        omega
      | none =>
        refine emdWeight_step_map f p st R g hg (fun y => { st with table := (p, y) :: st.table })
          (by simp [emdPhase1Handler, hlu, hp2, htr]) fun _ => ?_
        have hw := (emdGoodInv_cons_plain hencInv hc.2.1 hlu (fun h => absurd h hp2)
          (fun _ => htr) (y := f p)).2
        have hp : emdPending iv₁ iv₂ env enc { st with table := (p, f p) :: st.table } =
            emdPending iv₁ iv₂ env enc st :=
          congrArg List.length (List.filter_congr fun q _ => by rw [hw q.1])
        simp only [hp, List.length_cons]; omega

/-- Weighted consistency bound for any Phase 1 hash query `H(m)`. -/
theorem Internal.emdWeighted_H_step {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (f : H × B → H) (m : M) (st : EMDCoupledState M H B)
    (hc : emdConsistent iv₁ iv₂ env enc f st) (R : ℝ≥0∞)
    (g : H × EMDCoupledState M H B → ℝ≥0∞)
    (hg : ∀ y ∈ (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inl m)) st).support,
      emdConsistent iv₁ iv₂ env enc f y.2 → y.1 = emdEval f iv₁ iv₂ env enc m →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + emdPending iv₁ iv₂ env enc y.2)) :
    weightedSupportSum (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inl m)) st)
        (fun y => emdConsistent iv₁ iv₂ env enc f y.2 ∧ y.1 = emdEval f iv₁ iv₂ env enc m) g ≤
      R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + emdPending iv₁ iv₂ env enc st) := by
  cases hcm : st.cacheF.lookup m with
  | some z =>
    have heq : emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inl m)) st =
        PMF.pure (z, { st with hQueries := m :: st.hQueries }) := by
      simp [emdPhase1Handler, hcm]
    rw [heq, weightedSupportSum_pure]
    split_ifs with h
    · exact hg _ (heq ▸ by simp) h.1 h.2
    · exact zero_le
  | none =>
    have heq : emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inl m)) st =
        (PMF.uniformOfFintype H).map fun z => (z, emdStepHMiss st m z) := by
      simp [emdPhase1Handler, hcm]
    rw [heq]
    refine weightedSupportSum_uniformOfFintype_map_le _ _ g (emdEval f iv₁ iv₂ env enc m) _
      (fun v hv hq => hv hq.2) fun hq => ?_
    have hnone_m : emdWalk st.table iv₁ iv₂ env (enc m) = none := by
      cases hw : emdWalk st.table iv₁ iv₂ env (enc m) with
      | none => rfl
      | some v => have := hc.2.1.completed_eq_cache m v hw; simp [hcm] at this
    have hs1 := hg _ (heq ▸ by simp) hq.1 hq.2
    have hp : emdPending iv₁ iv₂ env enc (emdStepHMiss st m (emdEval f iv₁ iv₂ env enc m)) =
        emdPending iv₁ iv₂ env enc st + 1 := by
      simp [emdStepHMiss, emdPending, hnone_m]
    rwa [hp, ← add_assoc, pow_succ, ← mul_assoc] at hs1

open scoped Classical in
/-- Weighted consistency bound for Phase 2 inner block completion. -/
theorem Internal.emdPhase2Blocks_weighted {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    (f : H × B → H) {pref suf : List B} (h : H) (st : EMDCoupledState M H B)
    (hc : emdConsistent iv₁ iv₂ env enc f st)
    (hpref : emdInnerWalk st.table iv₁ pref = some h)
    (g : H × EMDCoupledState M H B → ℝ≥0∞)
    (hg : ∀ x ∈ ((emdPhase2Blocks iv₁ iv₂ env encInv h suf).run st).support,
      emdConsistent iv₁ iv₂ env enc f x.2 →
      g x ≤ (Fintype.card H : ℝ≥0∞) ^ (x.2.table.length + emdPending iv₁ iv₂ env enc x.2)) :
    weightedSupportSum ((emdPhase2Blocks iv₁ iv₂ env encInv h suf).run st)
        (fun x => emdConsistent iv₁ iv₂ env enc f x.2) g ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + emdPending iv₁ iv₂ env enc st) := by
  induction suf generalizing pref h st with
  | nil =>
    simp only [emdPhase2Blocks, rhl_inline, weightedSupportSum_pure, ite_eq_left hc]
    exact hg (h, st) (by simp only [emdPhase2Blocks, rhl_inline, PMF.mem_support_pure_iff]) hc
  | cons b bs ih =>
    simp only [emdPhase2Blocks, rhl_inline]
    refine (weightedSupportSum_bind_le _ _
      (fun y : H × EMDCoupledState M H B => emdConsistent iv₁ iv₂ env enc f y.2 ∧ y.1 = f (h, b))
      (fun x : H × EMDCoupledState M H B => emdConsistent iv₁ iv₂ env enc f x.2) g
      (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + emdPending iv₁ iv₂ env enc y.2))
      (fun y hy1 x hx2 hxcons => by
        have hgrow2 := emdPhase2Blocks_grow iv₁ iv₂ env encInv y.1 bs y.2 x hx2
        have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
          Bool.noConfusion ((hgrow2.2.1 hb).symm.trans hxcons.1)
        exact ⟨⟨hybad, emdPhase1_preserves_goodInv hencInv (.inr (.inr (h, b))) st hc.2.1
            y.1 y.2 hy1 hybad, fun e he => hxcons.2.2.1 e (hgrow2.2.2.1 e he),
            fun e he => hxcons.2.2.2 e (hgrow2.2.2.2.1 e he)⟩,
          (hxcons.2.2.1 _ (hgrow2.2.2.1 _
            (emdPhase1_P_mem_table iv₁ iv₂ env encInv (h, b) st hy1))).symm⟩)
      (fun y hy1 ⟨hycons, _⟩ => by
        have hsub := (emdPhase1_step_mono iv₁ iv₂ env encInv
          (.inr (.inr (h, b))) st y.1 y.2 hy1).2.1
        have hywalk : emdInnerWalk y.2.table iv₁ (pref ++ [b]) = some y.1 := by
          rw [emdInnerWalk_concat, emdInnerWalk_mono_of_sub hsub hycons.2.1.table_nodup hpref]
          exact (List.lookup_eq_some_iff_mem
            (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hycons.2.1.table_nodup))).mpr
            (emdPhase1_P_mem_table iv₁ iv₂ env encInv (h, b) st hy1)
        exact ih (pref := pref ++ [b]) y.1 y.2 hycons hywalk fun x hx2 hxcons =>
          hg x ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy1, hx2⟩) hxcons)).trans ?_
    simpa only [StateT.run, one_mul] using Internal.emdWeighted_P_step hencInv f (h, b) st hc 1
      (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + emdPending iv₁ iv₂ env enc y.2))
      (fun _ _ _ _ => by rw [one_mul])

open scoped Classical in
/-- Weighted consistency bound for Phase 2 completion of a single message `m`. -/
theorem Internal.emdPhase2Msg_weighted {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    (f : H × B → H) (m : M) (st : EMDCoupledState M H B)
    (hc : emdConsistent iv₁ iv₂ env enc f st) :
    weightedSupportSum ((emdPhase2Msg iv₁ iv₂ env enc encInv m).run st)
        (fun x => emdConsistent iv₁ iv₂ env enc f x.2)
        (fun x => (Fintype.card H : ℝ≥0∞) ^ (x.2.table.length + emdPending iv₁ iv₂ env enc x.2)) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + emdPending iv₁ iv₂ env enc st) := by
  have heq : (emdPhase2Msg iv₁ iv₂ env enc encInv m).run st =
      ((emdPhase2Blocks iv₁ iv₂ env encInv iv₁ (enc m).1).run st).bind fun y =>
        (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr (iv₂, env.symm (y.1, (enc m).2)))) y.2).map
          fun z => ((), z.2) := by
    simp only [emdPhase2Msg, rhl_inline]; rfl
  rw [heq]
  refine (weightedSupportSum_bind_le _ _
    (fun y : H × EMDCoupledState M H B => emdConsistent iv₁ iv₂ env enc f y.2)
    (fun x : Unit × EMDCoupledState M H B => emdConsistent iv₁ iv₂ env enc f x.2) _
    (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + emdPending iv₁ iv₂ env enc y.2))
    (fun y hy1 x hx2 hxcons => by
      supp_cases hx2 with ⟨z, hz, rfl⟩
      have hmon := emdPhase1_step_mono iv₁ iv₂ env encInv
        (.inr (.inr (iv₂, env.symm (y.1, (enc m).2)))) y.2 z.1 z.2 hz
      have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
        Bool.noConfusion ((hmon.1 hb).symm.trans hxcons.1)
      have hyinv := (emdPhase2Blocks_preserves_goodInv hencInv (pref := []) hc.2.1 rfl hy1 hybad).1
      exact ⟨hybad, hyinv, fun e he => hxcons.2.2.1 e (hmon.2.1 e he),
        fun e he => hxcons.2.2.2 e (hmon.2.2 e he)⟩)
    (fun y _ hycons => by
      have hstep := Internal.emdWeighted_P_step hencInv f
        (iv₂, env.symm (y.1, (enc m).2)) y.2 hycons 1
        (fun z => (Fintype.card H : ℝ≥0∞) ^ (z.2.table.length + emdPending iv₁ iv₂ env enc z.2))
        (fun _ _ _ _ => by rw [one_mul])
      rw [weightedSupportSum_map]
      refine le_trans ?_ (by simpa [one_mul] using hstep)
      exact weightedSupportSum_mono
        (fun z hz hcons => ⟨hcons, (hcons.2.2.1 _ (emdPhase1_P_mem_table iv₁ iv₂ env encInv
          (iv₂, env.symm (y.1, (enc m).2)) y.2 hz)).symm⟩)
        fun _ _ _ => le_rfl)).trans ?_
  exact Internal.emdPhase2Blocks_weighted hencInv f (pref := []) iv₁ st hc rfl _
    fun _ _ _ => le_rfl

/-- Weighted consistency bound for Phase 2 completion of all recorded `H`-queries. -/
theorem Internal.emdPhase2All_weighted {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    (f : H × B → H) (ms : List M) (st : EMDCoupledState M H B)
    (hc : emdConsistent iv₁ iv₂ env enc f st) (hmc : ∀ m ∈ ms, (st.cacheF.lookup m).isSome)
    (hpend : ∀ m, (st.cacheF.lookup m).isSome →
      (emdWalk st.table iv₁ iv₂ env (enc m)).isNone → m ∈ ms) :
    weightedSupportSum ((emdPhase2All iv₁ iv₂ env enc encInv ms).run st)
        (fun x => emdConsistent iv₁ iv₂ env enc f x.2)
        (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + emdPending iv₁ iv₂ env enc st) := by
  induction ms generalizing st with
  | nil =>
    have hp0 : emdPending iv₁ iv₂ env enc st = 0 :=
      List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun p hp hnone =>
        List.not_mem_nil (hpend p.1 (Option.isSome_iff_exists.mpr ⟨p.2,
          (List.lookup_eq_some_iff_mem (List.nodup_iff_pairwise_ne.mpr
            (List.pairwise_map.mpr hc.2.1.cacheF_nodup))).mpr hp⟩) hnone))
    simp only [emdPhase2All, rhl_inline, weightedSupportSum_pure, hc, ↓reduceIte, hp0,
      add_zero, le_refl]
  | cons m ms ih =>
    simp only [emdPhase2All, rhl_inline]
    refine (weightedSupportSum_bind_le _ _
      (fun y : Unit × EMDCoupledState M H B => emdConsistent iv₁ iv₂ env enc f y.2)
      (fun x : Unit × EMDCoupledState M H B => emdConsistent iv₁ iv₂ env enc f x.2)
      (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length)
      (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + emdPending iv₁ iv₂ env enc y.2))
      (fun y hy1 x hx2 hxcons => by
        have hmon2 := emdPhase2All_mono iv₁ iv₂ env enc encInv ms y.2 x hx2
        have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
          Bool.noConfusion ((hmon2.1 hb).symm.trans hxcons.1)
        exact ⟨hybad, (emdPhase2Msg_preserves_goodInv hencInv hc.2.1
            (hmc m List.mem_cons_self) hy1 hybad).1,
          fun e he => hxcons.2.2.1 e (hmon2.2.1 e he),
          fun e he => hxcons.2.2.2 e (hmon2.2.2.1 e he)⟩)
      (fun y hy1 hycons => by
        have hgrow := emdPhase2Msg_grow iv₁ iv₂ env enc encInv m st y hy1
        obtain ⟨_, hym, hycf⟩ :=
          emdPhase2Msg_preserves_goodInv hencInv hc.2.1 (hmc m List.mem_cons_self) hy1 hycons.1
        refine ih y.2 hycons (fun m' hm' => hycf ▸ hmc m' (List.mem_cons_of_mem _ hm'))
          fun m' hm' hnone => ?_
        have hne : m' ≠ m := fun heq => by
          subst heq; cases hw : emdWalk y.2.table iv₁ iv₂ env (enc m') <;> simp [hw] at hym hnone
        have hold : (emdWalk st.table iv₁ iv₂ env (enc m')).isNone := by
          cases hw : emdWalk st.table iv₁ iv₂ env (enc m') with
          | none => rfl
          | some v =>
            rw [emdWalk_mono_of_sub hgrow.2.2.1 hycons.2.1.table_nodup hw] at hnone
            cases hnone
        exact (List.mem_cons.mp (hpend m' (hycf ▸ hm') hold)).resolve_left hne)).trans ?_
    exact Internal.emdPhase2Msg_weighted hencInv f m st hc

open scoped Classical in
omit [DecidableEq M] [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] in
/-- Derive the `Q * (Q + 1) / card` indifferentiability bound from a coupled execution. -/
theorem Internal.emdAdvantage_le_of_coupled {Impl σ : Type}
    (C : IndiffConstruction M H (H × B) H)
    (μ : PMF Impl) (eval : Impl → H × B → H)
    (F : IndiffOracle M H) (S : IndiffSimulator M H (H × B) H)
    (D : IndiffDistinguisher M H (H × B) H)
    (pCoupled : PMF (Bool × σ)) (bad : σ → Prop) (agrees Consistent : Impl → σ → Prop)
    (w : σ → ℝ≥0∞) {Q card : ℕ} (hcard : 0 < card)
    (hmarg : pCoupled.map Prod.fst = indiffIdealGame F S D)
    (hext : ∀ b s, (b, s) ∈ pCoupled.support → ¬bad s →
      1 ≤ w s * μ.toOuterMeasure {f | agrees f s})
    (hcons : ∀ b s f, (b, s) ∈ pCoupled.support → ¬bad s → agrees f s → Consistent f s)
    (hweight : ∀ f b,
      weightedSupportSum pCoupled (fun x => x.1 = b ∧ Consistent f x.2)
        (fun x => w x.2) ≤ indiffRealFixed C (eval f) D b)
    (hbad : pCoupled.toOuterMeasure {x | bad x.2} ≤ ((Q * (Q + 1) : ℕ) : ℝ≥0∞) * (card : ℝ≥0∞)⁻¹) :
    indiffAdvantage C (indiffEagerOracle μ eval) F S D ≤ ((Q * (Q + 1) : ℕ) : ℝ) / card := by
  rw [indiffAdvantage_eq, indiffRealGame_eagerOracle]
  have hdom (b : Bool) :
      pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} ≤
        (μ.bind fun f => indiffRealFixed C (eval f) D) b := by
    refine toOuterMeasure_good_le_of_weighted μ
      (fun f => indiffRealFixed C (eval f) D) pCoupled bad agrees w b (hext b) fun f => ?_
    refine le_trans ?_ (hweight f b)
    unfold weightedSupportSum
    rw [tsum_prod', tsum_eq_single b]
    · refine tsum_le_tsum fun s => ?_
      by_cases hsupp : (b, s) ∈ pCoupled.support
      · split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ⟨rfl, hcons b s f hsupp h1.1 h1.2⟩ h2
        · exact zero_le
        · exact zero_le
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp]; simp
    · intro c hc; exact tsum_eq_zero_iff.mpr fun s => by simp [hc]
  have hdiff := abs_sub_le_of_good_le _ _ pCoupled bad hmarg hdom
  have hc0 : (card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  ennreal_to_real at hbad
  rw [← div_eq_mul_inv] at hbad
  exact hdiff.trans hbad

end EMDWeighted

end Cslib.Crypto
