/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.EnvelopedMDSim

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.SuppCases

/-!
# Enveloped Merkle-Damgard: Weighted Consistency Tower

This module proves the per-step and Phase 2 weighted consistency inequalities for Enveloped
Merkle-Damgard (EMD) over the two-phase coupling defined in
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.EnvelopedMDSim`.

It is imported privately by `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.EnvelopedMD`
so internal weighted-consistency lemmas are not re-exported.

## Main results

* `Cslib.Crypto.Internal.emdWeighted_P_step`, `Cslib.Crypto.Internal.emdWeighted_H_step`:
  single-step weighted consistency bounds for `P` and `H`.
* `Cslib.Crypto.Internal.emdPhase2All_weighted`: Phase 2 weighted consistency bound for all
  recorded `H`-queries.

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
    (f : H × B → H) (p : H × B) (st : MDIndiffCoupledState M H B) (R : ℝ≥0∞)
    (g : H × MDIndiffCoupledState M H B → ℝ≥0∞)
    (hg : ∀ y ∈ (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st).support,
      emdConsistent iv₁ iv₂ env enc f y.2 → y.1 = f p →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + emdPending iv₁ iv₂ env enc y.2))
    (F : H → MDIndiffCoupledState M H B)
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

omit [DecidableEq M] [Fintype H] [Nonempty H] in
private theorem emdWeight_add_one_of_walk_eq {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {st st' : MDIndiffCoupledState M H B}
    (hcf : st'.cacheF = st.cacheF) (hlen : st'.table.length = st.table.length + 1)
    (hwalk : ∀ m, emdWalk st'.table iv₁ iv₂ env (enc m) = emdWalk st.table iv₁ iv₂ env (enc m)) :
    st'.table.length + emdPending iv₁ iv₂ env enc st' =
      st.table.length + emdPending iv₁ iv₂ env enc st + 1 := by
  have hp : emdPending iv₁ iv₂ env enc st' = emdPending iv₁ iv₂ env enc st := by
    unfold emdPending mdIndiffPendingCount
    dsimp only
    rw [hcf]
    exact congrArg List.length (List.filter_congr fun q _ => by rw [hwalk q.1])
  omega

omit [Fintype H] [Nonempty H] in
private theorem emdStepLeafHit_weight_eq {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    {p : H × B} {pref : List B} {m : M} {y : H} {st : MDIndiffCoupledState M H B}
    (hinv : EMDGoodInv iv₁ iv₂ env enc st) (hlu : st.table.lookup p = none) (hp2 : p.1 = iv₂)
    (htr : st.tree (env p.2).1 = some pref) (hdec : encInv (pref, (env p.2).2) = some m)
    (hcm : st.cacheF.lookup m = some y) :
    ({ st with table := (p, y) :: st.table }).table.length +
        emdPending iv₁ iv₂ env enc { st with table := (p, y) :: st.table } =
      st.table.length + emdPending iv₁ iv₂ env enc st := by
  have hleaf := emdGoodInv_cons_leaf hencInv hinv hlu hp2 htr hdec hinv.cacheF_nodup hcm
    (fun _ _ => rfl)
  have hpend := mdIndiffPendingCount_leaf_hit (walk := fun T m => emdWalk T iv₁ iv₂ env (enc m))
    (st := st) (st' := { st with table := (p, y) :: st.table })
    rfl hinv.cacheF_nodup (by simp [hcm]) hleaf.2.1 hleaf.2.2.1 hleaf.2.2.2
  rw [emdPending, emdPending, hpend, List.length_cons]
  omega

omit [Fintype H] [Nonempty H] in
private theorem emdStepLeafMiss_weight_eq {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    {p : H × B} {pref : List B} {m : M} {y : H} {st : MDIndiffCoupledState M H B}
    (hinv : EMDGoodInv iv₁ iv₂ env enc st) (hlu : st.table.lookup p = none) (hp2 : p.1 = iv₂)
    (htr : st.tree (env p.2).1 = some pref) (hdec : encInv (pref, (env p.2).2) = some m)
    (hcm : st.cacheF.lookup m = none) :
    (mdIndiffStepLeafMiss st p m y).table.length +
        emdPending iv₁ iv₂ env enc (mdIndiffStepLeafMiss st p m y) =
      st.table.length + emdPending iv₁ iv₂ env enc st + 1 := by
  have hleaf := emdGoodInv_cons_leaf hencInv hinv hlu hp2 htr hdec (y := y)
    (cf' := (m, y) :: st.cacheF)
    (List.pairwise_cons.mpr
      ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hcm q hq), hinv.cacheF_nodup⟩)
    (by simp) (fun _ hne => List.lookup_cons_of_ne hne)
  have hp : emdPending iv₁ iv₂ env enc (mdIndiffStepLeafMiss st p m y) =
      emdPending iv₁ iv₂ env enc st := by
    unfold emdPending mdIndiffPendingCount mdIndiffStepLeafMiss
    dsimp only
    simp only [List.filter_cons, hleaf.2.1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    exact congrArg List.length (List.filter_congr fun q hq => by
      rw [hleaf.2.2.2 q.1 (Ne.symm (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hcm q hq)))])
  rw [hp, mdIndiffStepLeafMiss, List.length_cons, Nat.add_right_comm]

/-- Weighted consistency bound for any Phase 1 primitive query `P(p)`. -/
theorem Internal.emdWeighted_P_step {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    (f : H × B → H) (p : H × B) (st : MDIndiffCoupledState M H B)
    (hc : emdConsistent iv₁ iv₂ env enc f st) (R : ℝ≥0∞)
    (g : H × MDIndiffCoupledState M H B → ℝ≥0∞)
    (hg : ∀ y ∈ (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st).support,
      emdConsistent iv₁ iv₂ env enc f y.2 → y.1 = f p →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + emdPending iv₁ iv₂ env enc y.2)) :
    weightedSupportSum (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st)
        (fun y => emdConsistent iv₁ iv₂ env enc f y.2 ∧ y.1 = f p) g ≤
      R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + emdPending iv₁ iv₂ env enc st) := by
  have hplain (hlu : st.table.lookup p = none)
      (houter : p.1 = iv₂ → ∀ pref, st.tree (env p.2).1 = some pref →
        encInv (pref, (env p.2).2) = none)
      (hinner : p.1 ≠ iv₂ → st.tree p.1 = none)
      (heq : emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st =
        (PMF.uniformOfFintype H).map fun y => (y, { st with table := (p, y) :: st.table })) :=
    emdWeight_step_map f p st R g hg _ heq fun _ =>
      emdWeight_add_one_of_walk_eq rfl List.length_cons
        (emdGoodInv_cons_plain hencInv hc.2.1 hlu houter hinner).2
  cases hlu : st.table.lookup p with
  | some y =>
    have heq : emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st = PMF.pure (y, st) := by
      simp [emdPhase1Handler, hlu]
    rw [heq, weightedSupportSum_pure]
    exact Set.indicator_apply_le' (fun h => hg _ (heq ▸ by simp) h.1 h.2) (fun _ => zero_le)
  | none =>
    by_cases hp2 : p.1 = iv₂
    · cases htr : st.tree (env p.2).1 with
      | none =>
        exact hplain hlu (fun _ _ h => by simp [htr] at h) (fun h => absurd hp2 h)
          (by simp [emdPhase1Handler, hlu, hp2, htr])
      | some pref =>
        cases hdec : encInv (pref, (env p.2).2) with
        | none =>
          exact hplain hlu (fun _ _ h => by rw [htr] at h; cases h; exact hdec)
            (fun h => absurd hp2 h) (by simp [emdPhase1Handler, hlu, hp2, htr, hdec])
        | some m =>
          cases hcm : st.cacheF.lookup m with
          | some y =>
            have heq : emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st =
                PMF.pure (y, { st with table := (p, y) :: st.table }) := by
              simp [emdPhase1Handler, hlu, hp2, htr, hdec, hcm]
            rw [heq, weightedSupportSum_pure]
            exact Set.indicator_apply_le' (fun h => by
              rw [← emdStepLeafHit_weight_eq hencInv hc.2.1 hlu hp2 htr hdec hcm]
              exact hg _ (heq ▸ by simp) h.1 h.2) (fun _ => zero_le)
          | none =>
            exact emdWeight_step_map f p st R g hg (fun y => mdIndiffStepLeafMiss st p m y)
              (by simp [emdPhase1Handler, hlu, hp2, htr, hdec, hcm]) fun _ =>
              emdStepLeafMiss_weight_eq hencInv hc.2.1 hlu hp2 htr hdec hcm
    · cases htr : st.tree p.1 with
      | none =>
        exact hplain hlu (fun h => absurd h hp2) (fun _ => htr)
          (by simp [emdPhase1Handler, hlu, hp2, htr])
      | some pref =>
        refine emdWeight_step_map f p st R g hg (fun y => emdStepInner iv₁ iv₂ env st p y)
          (by simp [emdPhase1Handler, hlu, hp2, htr]) fun hc' =>
          emdWeight_add_one_of_walk_eq rfl List.length_cons fun m =>
            emdWalk_cons_inner_eq hc.2.1 hlu hp2 (by
              rw [← emdTouchedBool_eq_true_iff]
              have hb := hc'.1
              simp only [emdStepInner, hc.1, Bool.false_or] at hb
              simp [hb]) (enc m)

/-- Weighted consistency bound for any Phase 1 hash query `H(m)`. -/
theorem Internal.emdWeighted_H_step {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (f : H × B → H) (m : M) (st : MDIndiffCoupledState M H B)
    (hc : emdConsistent iv₁ iv₂ env enc f st) (R : ℝ≥0∞)
    (g : H × MDIndiffCoupledState M H B → ℝ≥0∞)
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
    exact Set.indicator_apply_le' (fun h => hg _ (heq ▸ by simp) h.1 h.2) (fun _ => zero_le)
  | none =>
    have heq : emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inl m)) st =
        (PMF.uniformOfFintype H).map fun z => (z, mdIndiffStepHMiss st m z) := by
      simp [emdPhase1Handler, hcm]
    rw [heq]
    refine weightedSupportSum_uniformOfFintype_map_le _ _ g (emdEval f iv₁ iv₂ env enc m) _
      (fun v hv hq => hv hq.2) fun hq => ?_
    have hnone_m : emdWalk st.table iv₁ iv₂ env (enc m) = none := by
      cases hw : emdWalk st.table iv₁ iv₂ env (enc m) with
      | none => rfl
      | some v => have := hc.2.1.completed_eq_cache m v hw; simp [hcm] at this
    have hs1 := hg _ (heq ▸ by simp) hq.1 hq.2
    have hp : emdPending iv₁ iv₂ env enc (mdIndiffStepHMiss st m (emdEval f iv₁ iv₂ env enc m)) =
        emdPending iv₁ iv₂ env enc st + 1 := by
      simp [mdIndiffStepHMiss, emdPending, mdIndiffPendingCount, hnone_m]
    rwa [hp, ← add_assoc, pow_succ, ← mul_assoc] at hs1

omit [Fintype H] [Nonempty H] in
private theorem emdConsistent_of_mono {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {f : H × B → H} {st st' : MDIndiffCoupledState M H B}
    (hmono : (st.bad = true → st'.bad = true) ∧ (∀ e ∈ st.table, e ∈ st'.table) ∧
      (∀ e ∈ st.cacheF, e ∈ st'.cacheF))
    (hcons' : emdConsistent iv₁ iv₂ env enc f st')
    (hinv : st.bad = false → EMDGoodInv iv₁ iv₂ env enc st) :
    emdConsistent iv₁ iv₂ env enc f st := by
  have hb : st.bad = false := Bool.eq_false_iff.mpr fun h =>
    Bool.noConfusion ((hmono.1 h).symm.trans hcons'.1)
  exact ⟨hb, hinv hb, fun e he => hcons'.2.2.1 e (hmono.2.1 e he),
    fun e he => hcons'.2.2.2 e (hmono.2.2 e he)⟩

private theorem emdWeighted_P_step_one {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    (f : H × B → H) (p : H × B) (st : MDIndiffCoupledState M H B)
    (hc : emdConsistent iv₁ iv₂ env enc f st) :
    weightedSupportSum (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st)
        (fun y => emdConsistent iv₁ iv₂ env enc f y.2 ∧ y.1 = f p)
        (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + emdPending iv₁ iv₂ env enc y.2)) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + emdPending iv₁ iv₂ env enc st) := by
  simpa only [one_mul] using Internal.emdWeighted_P_step hencInv f p st hc 1
    (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + emdPending iv₁ iv₂ env enc y.2))
    (fun _ _ _ _ => by rw [one_mul])

private theorem emdPhase2Blocks_weighted {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    (f : H × B → H) (h : H) (suf : List B) (st : MDIndiffCoupledState M H B)
    (hc : emdConsistent iv₁ iv₂ env enc f st) :
    weightedSupportSum ((emdPhase2Blocks iv₁ iv₂ env encInv h suf).run st)
        (fun x => emdConsistent iv₁ iv₂ env enc f x.2)
        (fun x => (Fintype.card H : ℝ≥0∞) ^ (x.2.table.length + emdPending iv₁ iv₂ env enc x.2)) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + emdPending iv₁ iv₂ env enc st) := by
  induction suf generalizing h st with
  | nil =>
    simp only [emdPhase2Blocks, rhl_inline, weightedSupportSum_pure]
    exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le)
  | cons b bs ih =>
    simp only [emdPhase2Blocks, rhl_inline]
    refine (weightedSupportSum_bind_le _ _
      (fun y : H × _ => emdConsistent iv₁ iv₂ env enc f y.2 ∧ y.1 = f (h, b))
      (fun x : H × _ => emdConsistent iv₁ iv₂ env enc f x.2) _ _
      (fun y hy1 x hx2 hxcons =>
        let hg := emdPhase2Blocks_grow iv₁ iv₂ env encInv y.1 bs y.2 x hx2
        ⟨emdConsistent_of_mono ⟨hg.2.1, hg.2.2.1, hg.2.2.2.1⟩ hxcons
            (emdPhase1_preserves_goodInv hencInv (.inr (.inr (h, b))) st hc.2.1 y.1 y.2 hy1),
          (hxcons.2.2.1 _ (hg.2.2.1 _
            (emdPhase1_P_mem_table iv₁ iv₂ env encInv (h, b) st hy1))).symm⟩)
      (fun y _ hy => ih y.1 y.2 hy.1)).trans (emdWeighted_P_step_one hencInv f (h, b) st hc)

private theorem emdPhase2Msg_weighted {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    (f : H × B → H) (m : M) (st : MDIndiffCoupledState M H B)
    (hc : emdConsistent iv₁ iv₂ env enc f st) :
    weightedSupportSum ((emdPhase2Msg iv₁ iv₂ env enc encInv m).run st)
        (fun x => emdConsistent iv₁ iv₂ env enc f x.2)
        (fun x => (Fintype.card H : ℝ≥0∞) ^ (x.2.table.length + emdPending iv₁ iv₂ env enc x.2)) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + emdPending iv₁ iv₂ env enc st) := by
  simp only [emdPhase2Msg, rhl_inline]
  refine (weightedSupportSum_bind_le _ _ (fun y => emdConsistent iv₁ iv₂ env enc f y.2) _ _ _
    (fun y hy1 x hx2 hxcons => by
      supp_cases hx2 with ⟨z, hz, rfl⟩
      exact emdConsistent_of_mono (emdPhase1_step_mono iv₁ iv₂ env encInv
          (.inr (.inr (iv₂, env.symm (y.1, (enc m).2)))) y.2 z.1 z.2 hz) hxcons
        fun hyb => (emdPhase2Blocks_preserves_goodInv hencInv (pref := []) hc.2.1 rfl hy1 hyb).1)
    (fun y _ hycons => by
      change weightedSupportSum (PMF.map (fun z : H × _ => ((), z.2)) _) _ _ ≤ _
      rw [weightedSupportSum_map]
      exact (weightedSupportSum_mono (fun z hz hcons => ⟨hcons, (hcons.2.2.1 _
        (emdPhase1_P_mem_table iv₁ iv₂ env encInv (iv₂, env.symm (y.1, (enc m).2)) y.2 hz)).symm⟩)
        fun _ _ _ => le_rfl).trans
          (emdWeighted_P_step_one hencInv f (iv₂, env.symm (y.1, (enc m).2)) y.2 hycons))).trans
    (emdPhase2Blocks_weighted hencInv f iv₁ (enc m).1 st hc)

/-- Weighted consistency bound for Phase 2 completion of all recorded `H`-queries. -/
theorem Internal.emdPhase2All_weighted {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    (f : H × B → H) (ms : List M) (st : MDIndiffCoupledState M H B)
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
    simp only [emdPhase2All, rhl_inline, weightedSupportSum_pure, hp0, add_zero]
    exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le)
  | cons m ms ih =>
    simp only [emdPhase2All, rhl_inline]
    refine (weightedSupportSum_bind_le _ _
      (fun y : Unit × MDIndiffCoupledState M H B => emdConsistent iv₁ iv₂ env enc f y.2)
      (fun x : Unit × MDIndiffCoupledState M H B => emdConsistent iv₁ iv₂ env enc f x.2)
      (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length)
      (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + emdPending iv₁ iv₂ env enc y.2))
      (fun y hy1 x hx2 hxcons => by
        have hm2 := emdPhase2All_mono iv₁ iv₂ env enc encInv ms y.2 x hx2
        exact emdConsistent_of_mono ⟨hm2.1, hm2.2.1, hm2.2.2.1⟩ hxcons
          fun hyb => (emdPhase2Msg_preserves_goodInv hencInv hc.2.1
            (hmc m List.mem_cons_self) hy1 hyb).1)
      (fun y hy1 hycons => by
        have hgrow := emdPhase2Msg_grow iv₁ iv₂ env enc encInv m st y hy1
        obtain ⟨_, hym, hycf⟩ :=
          emdPhase2Msg_preserves_goodInv hencInv hc.2.1 (hmc m List.mem_cons_self) hy1 hycons.1
        refine ih y.2 hycons (fun m' hm' => hycf ▸ hmc m' (List.mem_cons_of_mem _ hm'))
          fun m' hm' hnone => ?_
        have hne : m' ≠ m := fun heq => by
          subst heq
          cases hw : emdWalk y.2.table iv₁ iv₂ env (enc m') <;> simp [hw] at hym hnone
        have hold : (emdWalk st.table iv₁ iv₂ env (enc m')).isNone := by
          cases hw : emdWalk st.table iv₁ iv₂ env (enc m') with
          | none => rfl
          | some v =>
            rw [emdWalk_mono_of_sub hgrow.2.2.1 hycons.2.1.table_nodup hw] at hnone
            cases hnone
        exact (List.mem_cons.mp (hpend m' (hycf ▸ hm') hold)).resolve_left hne)).trans ?_
    exact emdPhase2Msg_weighted hencInv f m st hc

end EMDWeighted

end Cslib.Crypto
