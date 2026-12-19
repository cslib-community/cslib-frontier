/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition.Defs
import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition.CheckInternal
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bool

/-!
# Single-session adaptive UC composition: regrouping and composition theorems

Proves execution regrouping for the adaptive dummy adversary (`adaptiveExec_compose_dummy`),
`CorruptSync` characterizations (`corruptSync_adaptiveDummyAdversary`, `corruptSync_static_iff`),
pointwise and exact advantage regrouping (`adaptiveAdvantage_compose_dummy_le_at`,
`eval_adaptiveExec_compose_sim_of_corruptSync`, `adaptiveAdvantage_compose_of_corruptSync`), and
the quantitative and asymptotic adaptive composition theorems
(`AdaptiveEmulatesDummyWithin.compose`, `AdaptiveEmulatesWithin.compose`,
`AdaptiveEmulates.compose`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Machine (closeEval closeEval_bind_le mem_support_closeEval_runFrom_invariant)
open AdaptiveCompositionInternal
open scoped ENNReal NNReal

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
  {NQ NR NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ AdvQ AdvR α β : Type}

/-! ### Execution regrouping: dummy adversary -/

/-- Running `composeAdaptive ρ π` with `adaptiveDummyAdversary C₀` equals running `π` with
`adaptiveDummyAdversary C₀` and `absorbAdaptiveHybrid mode C₀ ρ Z` (for `ViewStableOnCorrupt`
protocols; vacuously satisfied for `.erasing` protocols). -/
theorem adaptiveExec_compose_dummy (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (π : AdaptiveProtocol n SubIn SubOut NQ NR View₁)
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁)))
    (κ : ℕ) (z : List Bool) :
    adaptiveExec mode (composeAdaptive ρ π) (adaptiveDummyAdversary C₀ _ _) Z κ z =
      adaptiveExec mode π (adaptiveDummyAdversary C₀ _ _)
        (absorbAdaptiveHybrid mode C₀ ρ Z) κ z := by
  rw [adaptiveExec_dummyAdversary, adaptiveExec_dummyAdversary, absorbAdaptiveHybrid,
    ← Machine.run_comp]
  simp only [Machine.run, Machine.link]
  refine congrArg Machine.closeProgram ?_
  rw [adaptiveRouter_composeAdaptive_init]
  uc_norm [Machine.comp, absorbAdaptiveMachine, adaptiveRouter]
  refine bind_congr fun sπ => bind_congr fun sρ => ?_
  rw [← bind_pure_comp, ← bind_pure_comp]
  have hinitRel := routerStateRel_composeInit hρ_view hπ_view κ (C₀ κ) sρ sπ
  refine Machine.runFrom_intertwine (adaptiveRouter mode (composeAdaptive ρ π) κ (C₀ κ))
    ((absorbAdaptiveMachine (NQ := NQ) (NR := NR) (View₁ := View₁) mode (C₀ κ) ρ κ).comp
      (adaptiveRouter mode π κ (C₀ κ)))
    (fun _ => True) (DummyComposeRel ρ π κ) (Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    _ _ ⟨hinitRel.1, hinitRel.2, rfl, rfl⟩
    (fun x => pure x.1) (fun x => pure x.1) (fun _ _ _ _ => rfl)
    fun q s₁ ⟨rρ, rπ⟩ k₁ k₂ _ hRel hcont => ?_
  have ⟨hO, hS, hcO, hcS⟩ := hRel
  have hcorO : s₁.corrupted = rρ.corrupted := hcO.trans hO.2.1
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (q | q))
  · dsimp only [adaptiveRouter, Machine.comp, absorbAdaptiveMachine, composeAdaptive, StateT.run]
    by_cases hi : i ∈ s₁.corrupted <;> simp only [hi, hcorO ▸ hi, ↓reduceIte]
    · uc_norm
      exact hcont none s₁ (rρ, rπ) hRel
    · rw [hO.1]
      exact dummyCompose_outer_step mode (C₀ κ) ρ π κ s₁ rρ rπ hRel k₁ k₂ hcont _ id id
  · uc_norm [adaptiveRouter, Machine.comp, absorbAdaptiveMachine, StateT.run, ← hcorO,
      Equiv.prodAssoc_apply]
    exact hcont s₁.corrupted s₁ (rρ, rπ) hRel
  · dsimp only [adaptiveRouter, Machine.comp, absorbAdaptiveMachine, composeAdaptive, StateT.run]
    by_cases hi : i ∈ s₁.corrupted <;> simp only [hi, hcorO ▸ hi, ↓reduceIte]
    · rw [hO.1]
      exact dummyCompose_outer_step mode (C₀ κ) ρ π κ s₁ rρ rπ hRel k₁ k₂ hcont _ id
        AdaptiveNetR.party
    · uc_norm
      exact hcont (.party none) s₁ (rρ, rπ) hRel
  · exact dummyCompose_corrupt_step mode (C₀ κ) ρ π κ i s₁ rρ rπ hRel k₁ k₂ hcont
  · dsimp only [adaptiveRouter, Machine.comp, absorbAdaptiveMachine, composeAdaptive, StateT.run]
    rw [hO.1]
    exact dummyCompose_outer_step mode (C₀ κ) ρ π κ s₁ rρ rπ hRel k₁ k₂ hcont _ Sum.inl
      AdaptiveNetR.net
  · rcases q with ⟨j, subX⟩ | nq <;>
      uc_norm [composeAdaptive, routedToAdaptiveNetQ, adaptiveRouter, Machine.comp,
        absorbAdaptiveMachine, StateT.lift, StateT.run, Equiv.prodAssoc_apply]
    on_goal 1 =>
      by_cases hj : j ∈ s₁.inner.sub.corrupted <;>
        uc_norm [hj, hS.2.1 ▸ hj, ↓reduceIte, AdaptiveNetR.toRoutedNetR]
      on_goal 2 => exact hcont (.net (.inr (.inl none))) _ (rρ, rπ) hRel
    all_goals
      rw [hS.1]
      refine bind_congr fun ⟨out, s'⟩ => ?_
      uc_norm [AdaptiveNetR.toRoutedNetR]
      exact hcont _ _ (rρ, _) ⟨hO, hS.recordSnapshot s' (fun j => π.view κ j s'), hcO, hcS⟩

/-! ### `CorruptSync` characterizations and status-checked regrouping -/

/-- The adaptive dummy adversary always satisfies `CorruptSync` against any `φ` in either
corruption mode. -/
theorem corruptSync_adaptiveDummyAdversary (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n)) (φ : AdaptiveProtocol n SubIn SubOut NQ NR View₁) :
    (adaptiveDummyAdversary C₀ NQ NR :
      AdaptiveAdversary n SubIn SubOut NQ NR View₁
        (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁)).CorruptSync mode C₀ φ := by
  refine ⟨rfl, fun κ q sS rφ _ x hx => ?_⟩
  uc_norm [adaptiveDummyAdversary, Machine.id, liftAdaptiveNet] at hx
  rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨⟨_, r1⟩, hr1, rfl⟩
  have hcor := corrupted_of_mem_support_adaptiveRouter_handle mode φ κ (C₀ κ) (.inr q) rφ hr1
  cases q <;> exact hcor

/-- In `.static` corruption mode, `S.CorruptSync .static C₀ φ` holds iff `S.initial = C₀`, since
static `adaptiveRouter` steps never alter `corrupted`. -/
theorem corruptSync_static_iff (C₀ : ℕ → Finset (Fin n))
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (S : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)) :
    S.CorruptSync .static C₀ φ ↔ S.initial = C₀ := by
  refine ⟨fun h => h.1, fun hInit => ⟨hInit, fun κ q _ rφ _ x hx => ?_⟩⟩
  have hcor : x.2.corrupted = rφ.corrupted :=
    mem_support_closeEval_runFrom_invariant (adaptiveRouter .static φ κ (C₀ κ)) (fun _ => True)
      (fun r₁ r₂ => r₂.corrupted = r₁.corrupted) (fun _ => rfl) (fun h₁ h₂ => h₂.trans h₁)
      _ (OracleComp.QueriesSatisfy.of_forall (fun q' => by cases q' <;> trivial) _) rφ hx
      fun q' r₁ y _ hy => by
        have hstep := corrupted_of_mem_support_adaptiveRouter_handle .static φ κ (C₀ κ) q' r₁ hy
        rcases q' with _ | (_ | _ | _) <;> exact hstep
  cases q <;> simp [hcor]

section PrivateBridges
variable (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))

open Classical in
private theorem eval_absorbAdaptiveHybrid_eq_check
    (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ) (φ : SubP n SubIn SubOut NQ₂ NR₂ View₂)
    (S_D : SubSim n SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁) (hSync : S_D.CorruptSync mode C₀ φ)
    (Z : CompEnv n In Out NetQ NetR SubIn SubOut NQ₁ NR₁ Viewρ View₁)
    (target : Bool) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode φ S_D (absorbAdaptiveHybrid mode C₀ ρ Z) κ z).eval target =
      (adaptiveExec mode φ S_D (absorbAdaptiveHybridCheck mode C₀ ρ Z target) κ z).eval true := by
  have hinit : S_D.initial κ = C₀ κ := congrFun hSync.1 κ
  change closeEval ((adaptiveExecMachine mode φ S_D κ).link _) target =
    closeEval ((adaptiveExecMachine mode φ S_D κ).link _) true
  rw [closeEval_apply_eq_beq _ target, adaptiveExecMachine_link, adaptiveExecMachine_link, hinit]
  simp only [bind_assoc]
  refine closeEval_bind_congr_of_mem_support _ _ _ _ fun sφ₀ _ =>
    closeEval_bind_congr_of_mem_support _ _ _ _ fun sS₀ _ => ?_
  have hst := adaptiveExecMachine_handle_inl_status mode φ S_D κ sS₀ (routerInit φ κ (C₀ κ) sφ₀)
  conv_lhs =>
    enter [1, 1]
    tactic => uc_norm! [absorbAdaptiveHybrid, runFrom_link, absorbAdaptiveMachine]
  conv_rhs =>
    enter [1, 1]
    tactic => uc_norm! [runFrom_absorbAdaptiveHybridCheck mode C₀ ρ Z target κ z _ _ hst]
  refine closeEval_bind_congr_of_mem_support _ _ _ _ fun sρ₀ _ => ?_
  refine closeEval_runFrom_eq_intertwine
    ((absorbAdaptiveMachine (NQ := NQ₁) (NR := NR₁) (View₁ := View₁) mode (C₀ κ) ρ κ).comp
      (adaptiveExecMachine mode φ S_D κ))
    (CheckCompMachine mode C₀ ρ φ S_D κ)
    (AbsorbSyncRel ρ φ S_D κ (C₀ κ)) (Z κ z) _ _ ⟨rfl, rfl, rfl, rfl, Finset.Subset.rfl⟩
    (fun x => pure (x.1 == target)) (fun x => pure (!x.2.1.desynced && (x.1 == target))) true
    (fun _ ⟨_, _, _⟩ ⟨_, _, _⟩ hR => by simp [hR.2.1]) ?_
  rintro q ⟨rρ₁, ⟨sS₁, rφ₁⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ k₁ k₂ ⟨rfl, rfl, hs, hc, hsub⟩ hcont
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
  dsimp only [CheckCompMachine, Machine.comp, StateT.run] at hc hsub ⊢
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (q | q))
  · dsimp only [absorbAdaptiveMachine, absorbAdaptiveCheckMachine, StateT.run]
    by_cases hi : i ∈ rρ₁.corrupted <;> simp only [hi, ↓reduceIte]
    · uc_norm
      exact hcont none _ _ ⟨rfl, rfl, rfl, hc, hsub⟩
    · exact absorbHybridCheck_outer_step mode ρ φ S_D κ (C₀ κ) rρ₁ sS₁ rφ₁ hc hsub k₁ k₂ hcont _ id
  · uc_norm [absorbAdaptiveMachine, absorbAdaptiveCheckMachine, StateT.run]
    exact hcont rρ₁.corrupted _ _ ⟨rfl, rfl, rfl, hc, hsub⟩
  · dsimp only [absorbAdaptiveMachine, absorbAdaptiveCheckMachine, StateT.run]
    by_cases hi : i ∈ rρ₁.corrupted <;> simp only [hi, ↓reduceIte]
    · exact absorbHybridCheck_outer_step mode ρ φ S_D κ (C₀ κ) rρ₁ sS₁ rφ₁ hc hsub k₁ k₂ hcont _
        AdaptiveNetR.party
    · uc_norm
      exact hcont (.party none) _ _ ⟨rfl, rfl, rfl, hc, hsub⟩
  · exact absorbHybridCheck_corrupt_step mode ρ φ S_D κ C₀ hSync i rρ₁ sS₁ rφ₁ hc hsub k₁ k₂ hcont
  · exact absorbHybridCheck_outer_step mode ρ φ S_D κ (C₀ κ) rρ₁ sS₁ rφ₁ hc hsub k₁ k₂ hcont
      (((ρ.machine κ).handle (.inr q)).run rρ₁.inner) (fun r => .net (.inl r))
  · conv_lhs =>
      enter [1, 1, 1, 2, 2]
      tactic => uc_norm [absorbAdaptiveMachine, StateT.lift]
    refine closeEval_forward_eq_checkStatusStep mode φ S_D κ (routedToAdaptiveNetQ q) sS₁ rφ₁ _ _
      k₁ k₂ true fun rSub sS' rφ' hmem => ?_
    have hC : rφ'.corrupted = rφ₁.corrupted := by
      have h := hSync.2 κ (routedToAdaptiveNetQ q) sS₁ rφ₁ hsub _ (hinit ▸ hmem)
      cases q <;> simpa [routedToAdaptiveNetQ] using h
    exact hcont (.net (.inr (AdaptiveNetR.toRoutedNetR rSub))) _ _
      ⟨rfl, by simp [hC, hc], rfl, hC.trans hc, hC ▸ hsub⟩

open Classical in
private theorem eval_absorbAdaptiveHybridCheck_dummy
    (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ) (π : SubP n SubIn SubOut NQ NR View₁)
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (Z : CompEnv n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View₁)
    (target : Bool) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode π (adaptiveDummyAdversary C₀ _ _)
        (absorbAdaptiveHybridCheck mode C₀ ρ Z target) κ z).eval true =
      (adaptiveExec mode (composeAdaptive ρ π) (adaptiveDummyAdversary C₀ _ _) Z κ z).eval
        target := by
  rw [adaptiveExec_compose_dummy mode C₀ ρ π hρ_view hπ_view Z κ z]
  exact (eval_absorbAdaptiveHybrid_eq_check mode C₀ ρ π (adaptiveDummyAdversary C₀ _ _)
    (corruptSync_adaptiveDummyAdversary mode C₀ π) Z target κ z).symm

open Classical in
private theorem closeEval_absorbAdaptiveHybridCheck_le
    (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ) (φ : SubP n SubIn SubOut NQ₂ NR₂ View₂)
    (hρ_view : ρ.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (S_D : SubSim n SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁)
    (Z : CompEnv n In Out NetQ NetR SubIn SubOut NQ₁ NR₁ Viewρ View₁)
    (target : Bool) (κ : ℕ) (z : List Bool) (hinit : S_D.initial κ = C₀ κ) :
    (adaptiveExec mode φ S_D (absorbAdaptiveHybridCheck mode C₀ ρ Z target) κ z).eval true ≤
      (adaptiveExec mode (composeAdaptive ρ φ) (adaptiveHybridSim mode C₀ S_D) Z κ z).eval
        target := by
  change closeEval ((adaptiveExecMachine mode φ S_D κ).link _) true ≤
    closeEval ((CompSimMachine mode C₀ ρ φ S_D κ).link _) target
  rw [closeEval_apply_eq_beq _ target, adaptiveExecMachine_link,
    adaptiveExecMachine_composeAdaptive_link, hinit]
  simp only [adaptiveHybridSim, adaptiveHybridSimMachine, ProbOracleComp.sample_bind, bind_assoc,
    bind_map_left]
  refine closeEval_bind_le _ _ _ _ fun sφ₀ => ?_
  rw [closeEval_sample_comm (ρ.machine κ).init]
  refine closeEval_bind_le _ _ _ _ fun sS₀ => ?_
  have hst := adaptiveExecMachine_handle_inl_status mode φ S_D κ sS₀ (routerInit φ κ (C₀ κ) sφ₀)
  conv_lhs =>
    enter [1, 1]
    tactic => uc_norm! [runFrom_absorbAdaptiveHybridCheck mode C₀ ρ Z target κ z _ _ hst]
  refine closeEval_bind_le _ _ _ _ fun sρ₀ => ?_
  conv_rhs =>
    enter [1, 1]
    tactic => uc_norm
  have hinitRel := routerStateRel_composeInit hρ_view hφ_view κ (C₀ κ) sρ₀ sφ₀
  refine Machine.closeEval_runFrom_le_intertwine
    (CheckCompMachine mode C₀ ρ φ S_D κ) (CompSimMachine mode C₀ ρ φ S_D κ)
    (fun _ => True) (CheckSimRel ρ φ S_D κ) (fun s₁ => s₁.1.desynced = true) (Z κ z)
    (.of_forall (fun q => by cases q <;> trivial) _)
    _ _ ⟨rfl, hinitRel.1.symm, hinitRel.2.symm, rfl, rfl, rfl, rfl⟩
    (fun x => pure (!x.2.1.desynced && (x.1 == target))) (fun x => pure (x.1 == target)) true
    (fun _ ⟨_, _, _⟩ ⟨⟨_, _⟩, _⟩ hR => by simp [hR.1]) (fun _ _ hT => by simp [hT])
    (fun q s₁ ⟨_, _, _⟩ _ hT hz =>
      absorbAdaptiveCheckMachine_desynced_preserved _ mode (C₀ κ) ρ κ q s₁ hT hz) ?_
  rintro q ⟨⟨rρ, _⟩, ⟨sS₁, rφ⟩⟩ ⟨⟨_, expC⟩, rComp⟩ k₁ k₂ _ hRel hcont htrap
  have ⟨hdes, hO, _, hsEq, _, hcComp, _⟩ := hRel
  dsimp only at hdes hO hsEq hcComp
  subst hdes hsEq
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (q | q))
  · by_cases hi : i ∈ rρ.corrupted
    · uc_norm! [adaptiveExecMachine_compose_inl_party, hcComp ▸ hi, ↓reduceIte]
      uc_norm [CheckCompMachine, Machine.comp, absorbAdaptiveCheckMachine, StateT.run, hi,
        ↓reduceIte, Equiv.prodAssoc_apply]
      exact hcont none _ _ hRel
    · exact checkSim_outer_step mode C₀ ρ φ S_D κ (.inl (.party i x)) rρ sS₁ expC rφ rComp hRel
        k₁ k₂ hcont (((ρ.machine κ).handle (.inl (i, x))).run rComp.inner.outer.inner) id
        (by simp [absorbAdaptiveCheckMachine, StateT.run, hi, hO.1])
        ((adaptiveExecMachine_compose_inl_party ..).trans (ite_eq_right (hcComp ▸ hi)))
  · uc_norm! [adaptiveExecMachine_handle_inl_status]
    uc_norm [CheckCompMachine, Machine.comp, absorbAdaptiveCheckMachine, StateT.run,
      Equiv.prodAssoc_apply, hcComp]
    exact hcont rρ.corrupted _ _ hRel
  · by_cases hi : i ∈ rρ.corrupted
    · exact checkSim_outer_step mode C₀ ρ φ S_D κ (.inr (.party i x)) rρ sS₁ expC rφ rComp hRel
        k₁ k₂ hcont (((ρ.machine κ).handle (.inl (i, x))).run rComp.inner.outer.inner)
        AdaptiveNetR.party (by simp [absorbAdaptiveCheckMachine, StateT.run, hi, hO.1])
        ((adaptiveExecMachine_hybridSim_party ..).trans (ite_eq_left (hcComp ▸ hi)))
    · uc_norm! [adaptiveExecMachine_hybridSim_party, hcComp ▸ hi, ↓reduceIte]
      uc_norm [CheckCompMachine, Machine.comp, absorbAdaptiveCheckMachine, StateT.run, hi,
        ↓reduceIte, Equiv.prodAssoc_apply]
      exact hcont (.party none) _ _ hRel
  · exact checkSim_corrupt_step mode C₀ ρ φ S_D κ hinit i rρ sS₁ expC rφ rComp hRel k₁ k₂
      hcont htrap
  · exact checkSim_outer_step mode C₀ ρ φ S_D κ (.inr (.net (.inl q))) rρ sS₁ expC rφ rComp hRel
      k₁ k₂ hcont (((ρ.machine κ).handle (.inr q)).run rComp.inner.outer.inner)
      (fun r => .net (.inl r)) (by simp [absorbAdaptiveCheckMachine, StateT.run, hO.1])
      (adaptiveExecMachine_hybridSim_net_inl ..)
  · exact checkSim_subNet_step mode C₀ ρ φ S_D κ hinit q rρ sS₁ expC rφ rComp hRel k₁ k₂
      hcont htrap

open Classical in
private theorem adaptiveAdvantage_compose_dummy_bound_check
    {ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : SubP n SubIn SubOut NQ₁ NR₁ View₁} {φ : SubP n SubIn SubOut NQ₂ NR₂ View₂}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (S_D : SubSim n SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁)
    (Z : CompEnv n In Out NetQ NetR SubIn SubOut NQ₁ NR₁ Viewρ View₁)
    (κ : ℕ) (z : List Bool) (hinit : S_D.initial κ = C₀ κ) :
    ∃ target : Bool,
      adaptiveAdvantage mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
        (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D) Z κ z ≤
        adaptiveAdvantage mode π φ (adaptiveDummyAdversary C₀ _ _) S_D
          (absorbAdaptiveHybridCheck mode C₀ ρ Z target) κ z := by
  let g₁ := (adaptiveExec mode (composeAdaptive ρ π) (adaptiveDummyAdversary C₀ _ _) Z κ z).eval
  let g₂ := (adaptiveExec mode (composeAdaptive ρ φ) (adaptiveHybridSim mode C₀ S_D) Z κ z).eval
  let adv (target : Bool) := adaptiveAdvantage mode π φ (adaptiveDummyAdversary C₀ _ _) S_D
    (absorbAdaptiveHybridCheck mode C₀ ρ Z target) κ z
  have hbound (target : Bool) : (g₁ target).toReal - (g₂ target).toReal ≤ (adv target : ℝ) := by
    have h1 := eval_absorbAdaptiveHybridCheck_dummy mode C₀ ρ π hρ_view hπ_view Z target κ z
    have h2r := ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (closeEval_absorbAdaptiveHybridCheck_le mode C₀ ρ φ hρ_view hφ_view S_D Z target κ z hinit)
    have hadv : (adv target : ℝ) = |(g₁ target).toReal - ((adaptiveExec mode φ S_D
        (absorbAdaptiveHybridCheck mode C₀ ρ Z target) κ z).eval true).toReal| := by
      simp only [adv, g₁, adaptiveAdvantage, Game.coe_advantage, Game.coe_succProbability, h1]
    linarith [(abs_sub_le_iff.mp hadv.symm.le).1]
  have hmax : Game.advantage g₁ g₂ ≤ max (adv true) (adv false) := by
    rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability,
      Game.coe_succProbability, NNReal.coe_max]
    refine abs_sub_le_iff.mpr ⟨(hbound true).trans (le_max_left _ _), ?_⟩
    linarith [hbound false, le_max_right (adv true : ℝ) (adv false : ℝ),
      Probability.PMF.toReal_true_add_toReal_false g₁,
      Probability.PMF.toReal_true_add_toReal_false g₂]
  rcases le_total (adv true) (adv false) with hTF | hFT
  · exact ⟨false, hmax.trans (max_le hTF le_rfl)⟩
  · exact ⟨true, hmax.trans (max_le le_rfl hFT)⟩

open Classical in
private theorem adaptiveAdvantage_compose_dummy_bound_mismatch
    {ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : SubP n SubIn SubOut NQ₁ NR₁ View₁} {φ : SubP n SubIn SubOut NQ₂ NR₂ View₂}
    (S_D : SubSim n SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁)
    (Z : CompEnv n In Out NetQ NetR SubIn SubOut NQ₁ NR₁ Viewρ View₁)
    (κ : ℕ) (z : List Bool) (hinit : S_D.initial κ ≠ C₀ κ) :
    adaptiveAdvantage mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
      (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D) Z κ z ≤
      adaptiveAdvantage mode π φ (adaptiveDummyAdversary C₀ _ _) S_D (initCheckEnv C₀) κ z := by
  have hadv1 : adaptiveAdvantage mode π φ (adaptiveDummyAdversary C₀ _ _) S_D
      (initCheckEnv C₀) κ z = 1 := by
    rw [adaptiveAdvantage, eval_exec_initCheckEnv, eval_exec_initCheckEnv]
    simp only [adaptiveDummyAdversary, decide_true, hinit, decide_false]
    rw [Game.advantage_pure_true_left]
    simp [Game.failProbability]
  rw [hadv1]
  exact Game.advantage_le_one _ _

open Classical in
private theorem adaptiveAdvantage_compose_dummy_le
    {ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : SubP n SubIn SubOut NQ₁ NR₁ View₁} {φ : SubP n SubIn SubOut NQ₂ NR₂ View₂}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (S_D : SubSim n SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁)
    (Z : CompEnv n In Out NetQ NetR SubIn SubOut NQ₁ NR₁ Viewρ View₁)
    {pρ pZ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hZ : Z.PolyBounded pZ)
    (κ : ℕ) (z : List Bool) :
    ∃ Z' : AdaptiveEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn NQ₁)
        (AdaptiveNetR SubOut NR₁ View₁),
      Z'.PolyBounded (absorbAdaptiveCheckPoly pZ pρ) ∧
      adaptiveAdvantage mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
        (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D) Z κ z ≤
        adaptiveAdvantage mode π φ (adaptiveDummyAdversary C₀ _ _) S_D Z' κ z := by
  by_cases hinit : S_D.initial κ = C₀ κ
  · obtain ⟨target, hle⟩ := adaptiveAdvantage_compose_dummy_bound_check mode C₀ hρ_view hπ_view
      hφ_view S_D Z κ z hinit
    exact ⟨absorbAdaptiveHybridCheck mode C₀ ρ Z target,
      absorbAdaptiveHybridCheck_polyBounded mode C₀ hρ hZ target, hle⟩
  · exact ⟨initCheckEnv C₀, query_status_polyBounded pZ pρ C₀,
      adaptiveAdvantage_compose_dummy_bound_mismatch mode C₀ S_D Z κ z hinit⟩

end PrivateBridges

/-! ### Adaptive composition theorems -/

open Classical in
/-- Pointwise-at-`(κ, z)` adaptive composition advantage reduction against the dummy adversary:
without `CorruptSync`, distinguishing `composeAdaptive ρ π` (dummy adversary `C₀`) from
`composeAdaptive ρ φ` (`adaptiveHybridSim mode C₀ S_D`) by a `qZ`-bounded environment reduces
at `(κ, z)` to distinguishing `π` from `φ` (`S_D`) by an environment `Z'` with total-call bound
`qρ + 1 + qZ * (qρ + 3)`. -/
theorem adaptiveAdvantage_compose_dummy_le_at (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁)))
    (κ : ℕ) (z : List Bool) {qρ qZ : ℕ}
    (hρ : (ρ.machine κ).IsBounded qρ) (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    ∃ Z' : AdaptiveEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn NQ₁)
        (AdaptiveNetR SubOut NR₁ View₁),
      OracleComp.IsQueryBounded (Z' κ z) (qρ + 1 + qZ * (qρ + 3)) ∧
      adaptiveAdvantage mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
        (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D) Z κ z ≤
        adaptiveAdvantage mode π φ (adaptiveDummyAdversary C₀ _ _) S_D Z' κ z := by
  by_cases hinit : S_D.initial κ = C₀ κ
  · obtain ⟨target, hle⟩ := adaptiveAdvantage_compose_dummy_bound_check mode C₀ hρ_view hπ_view
      hφ_view S_D Z κ z hinit
    exact ⟨absorbAdaptiveHybridCheck mode C₀ ρ Z target,
      absorbAdaptiveHybridCheck_isQueryBounded_at mode C₀ hρ hZ target, hle⟩
  · exact ⟨initCheckEnv C₀,
      ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega),
      adaptiveAdvantage_compose_dummy_bound_mismatch mode C₀ S_D Z κ z hinit⟩

/-! ### Exact composition regrouping under `CorruptSync` -/

/-- Execution regrouping for the composed simulator under `CorruptSync` in the snapshot adaptive
model: running `composeAdaptive ρ φ` against `adaptiveHybridSim mode C₀ S_D` and `Z` induces the
same Boolean distribution as running `φ` against `S_D` and `absorbAdaptiveHybrid mode C₀ ρ Z`. -/
theorem eval_adaptiveExec_compose_sim_of_corruptSync (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (hρ_view : ρ.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (hSync : S_D.CorruptSync mode C₀ φ)
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁)))
    (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode (composeAdaptive ρ φ) (adaptiveHybridSim mode C₀ S_D) Z κ z).eval =
      (adaptiveExec mode φ S_D (absorbAdaptiveHybrid mode C₀ ρ Z) κ z).eval := by
  have hle : ∀ b : Bool,
      (adaptiveExec mode φ S_D (absorbAdaptiveHybrid mode C₀ ρ Z) κ z).eval b ≤
        (adaptiveExec mode (composeAdaptive ρ φ) (adaptiveHybridSim mode C₀ S_D) Z κ z).eval b :=
    fun b => (eval_absorbAdaptiveHybrid_eq_check mode C₀ ρ φ S_D hSync Z b κ z).le.trans
      (closeEval_absorbAdaptiveHybridCheck_le mode C₀ ρ φ hρ_view hφ_view S_D Z b κ z
        (congrFun hSync.1 κ))
  refine Probability.PMF.ext_bool ?_
  have hp1 := Probability.PMF.toReal_true_add_toReal_false
    (adaptiveExec mode φ S_D (absorbAdaptiveHybrid mode C₀ ρ Z) κ z).eval
  have hq1 := Probability.PMF.toReal_true_add_toReal_false
    (adaptiveExec mode (composeAdaptive ρ φ) (adaptiveHybridSim mode C₀ S_D) Z κ z).eval
  have ht := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hle true)
  have hf := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hle false)
  exact ((ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    (by linarith)).symm

/-- Advantage regrouping under `CorruptSync` in the snapshot adaptive model. -/
theorem adaptiveAdvantage_compose_of_corruptSync (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁)
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (hSync : S_D.CorruptSync mode C₀ φ)
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁)))
    (κ : ℕ) (z : List Bool) :
    adaptiveAdvantage mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
      (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D) Z κ z =
      adaptiveAdvantage mode π φ (adaptiveDummyAdversary C₀ _ _) S_D
        (absorbAdaptiveHybrid mode C₀ ρ Z) κ z := by
  rw [adaptiveAdvantage, adaptiveExec_compose_dummy mode C₀ ρ π hρ_view hπ_view Z κ z,
    eval_adaptiveExec_compose_sim_of_corruptSync mode C₀ ρ φ hρ_view hφ_view S_D hSync Z κ z,
    adaptiveAdvantage]

/-- Concrete composition for `AdaptiveEmulatesDummyWithin`, this library's snapshot, call-bounded,
fixed-`n`-party, adaptive-corruption dummy-adversary emulation notion (a step toward
[Canetti2020]-style adaptive composition, not [Canetti2020] Theorem 3 or §7.1.1's write-once
storage and coin-exposure model; #6043). Requires `ViewStableOnCorrupt` on all three protocols
(vacuous when `.memory = .erasing`) and evaluates `ε` at `absorbAdaptiveCheckPoly pZ pρ`, whose
extra status queries rule out simulator initial-corruption and runtime-corruption desynchronization
without assuming an explicit `CorruptSync` condition. -/
theorem AdaptiveEmulatesDummyWithin.compose {mode : CorruptionMode}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {pρ pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ) (h : AdaptiveEmulatesDummyWithin mode π φ pD ε) :
    AdaptiveEmulatesDummyWithin mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
      (pD + 1) (fun pZ => ε (absorbAdaptiveCheckPoly pZ pρ)) := by
  intro C₀
  obtain ⟨S_D, hS, hadv⟩ := h C₀
  refine ⟨adaptiveHybridSim mode C₀ S_D, adaptiveHybridSim_polyBounded mode C₀ hS,
    fun Z pZ hZ κ z => ?_⟩
  obtain ⟨Z', hZ', hle⟩ := adaptiveAdvantage_compose_dummy_le mode C₀ hρ_view hπ_view hφ_view S_D Z
    hρ hZ κ z
  exact hle.trans (hadv Z' (absorbAdaptiveCheckPoly pZ pρ) hZ' κ z)

/-- Concrete composition for `AdaptiveEmulatesWithin`, this library's snapshot, call-bounded,
fixed-`n`-party, adaptive-corruption port-model emulation notion (not [Canetti2020] Theorem 3 or
§7.1.1's write-once non-erasing storage and PPT ITMs; #6043). Requires `ViewStableOnCorrupt` on
`ρ`, `π`, and `φ` (vacuous under `.erasing`) and `ρ.PolyBounded pρ`, evaluating the error at
`absorbAdaptiveCheckPoly (absorbPoly pZ pA) pρ` without assuming `CorruptSync`. -/
theorem AdaptiveEmulatesWithin.compose {mode : CorruptionMode}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {pρ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ) (h : AdaptiveEmulatesWithin mode π φ g ε) :
    AdaptiveEmulatesWithin mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
      (Polynomial.X * (g.comp (Polynomial.X + 1) + 1 + 1) + (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbAdaptiveCheckPoly (absorbPoly pZ pA) pρ)) :=
  (h.emulatesDummyWithin.compose hρ_view hπ_view hφ_view hρ).emulatesWithin

/-- Asymptotic composition for `AdaptiveEmulates`, this library's snapshot, call-bounded,
fixed-`n`-party, adaptive-corruption port-model emulation notion (not [Canetti2020] Theorem 3 or
§7.1.1's write-once non-erasing storage and PPT ITMs; #6043). Requires `ViewStableOnCorrupt` on
`ρ`, `π`, and `φ` (vacuous under `.erasing`) and `ρ.PolyBounded pρ`, without assuming
`CorruptSync`. -/
theorem AdaptiveEmulates.compose {mode : CorruptionMode}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {pρ : Polynomial ℕ}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ) (h : AdaptiveEmulates mode π φ) :
    AdaptiveEmulates mode (composeAdaptive ρ π) (composeAdaptive ρ φ) := by
  rw [adaptiveEmulates_iff_adaptiveEmulatesDummy] at h ⊢
  intro C₀
  obtain ⟨S_D, pD, hS, hadv⟩ := h C₀
  refine ⟨adaptiveHybridSim mode C₀ S_D, pD + 1, adaptiveHybridSim_polyBounded mode C₀ hS,
    fun pZ => ?_⟩
  obtain ⟨ν, hν, hbound⟩ := hadv (absorbAdaptiveCheckPoly pZ pρ)
  refine ⟨ν, hν, fun Z hZ κ z => ?_⟩
  obtain ⟨Z', hZ', hle⟩ := adaptiveAdvantage_compose_dummy_le mode C₀ hρ_view hπ_view hφ_view S_D Z
    hρ hZ κ z
  exact hle.trans (hbound Z' hZ' κ z)

end Cslib.Crypto.Protocols.UC
