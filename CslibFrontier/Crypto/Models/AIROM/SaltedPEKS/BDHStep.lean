/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.BDHBounds
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Per-Index Target-Planting Steps for Salted PEKS

Internal helper module proving the per-index queried (`hit_queried_k_le_sim`), unqueried
(`hit_unqueried_le_sim`), and clean-slice union (`hit_clean_slice_le_sum_sim`) steps of the
BDOP04 target-planting reduction.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp Cslib.RandomOracle
open scoped ENNReal Probability

section PlantingSteps

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [DecidableEq Salt] [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag]

/-- Simulator hitting distribution for fixed `(H0, v1, f2, c, k)`. -/
@[expose] public noncomputable def simHitPMF (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (q : ℕ) (c : F) (k : ℕ) : PMF Bool :=
  (uniformOracle W F).bind fun α =>
    (ProbComp.eval (saltedPEKSSimLoop g ((sk : F) • g) ((r : F) • g) forbid a H0 α v1 f2
      (c • g) k B q [] none ⟨[], 0, none, []⟩)).map fun out =>
        match out with
        | none => false
        | some log2 => decide ((r : F) • pair (c • g) ((sk : F) • g) ∈ log2)

/-- Clean-salt hitting distribution for fixed oracle `H`. -/
@[expose] public noncomputable def sliceHitPMF (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W) (a : Salt) (sk r : Fˣ)
    (H : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (q : ℕ) : PMF Bool :=
  ProbComp.eval (((simulateState logHandler (saltedPEKSTrackLoop g forbid
    (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ) (Salt := Salt) (W := W) (Tag := Tag) (Req := Req))
    a (sk : F) (r : F) B q [] none)).run []).run fun d => pure (H d)) >>=
    fun ((_, chal), log) => match chal with
      | none => PMF.pure false
      | some req => PMF.pure (log.any fun p =>
          decide (p.1 = (a, Sum.inr ((r : F) • pair (peksH1 H a (sel req)) ((sk : F) • g)))))

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [DecidableEq Salt] [Fintype W] [Fintype Tag] [Nonempty Tag] in
/-- Any planted value under `lazyHandler (PMF.pure c) k` equals `c`. -/
public theorem lazyHandler_pure_val_inv {β : Type} [Nonempty F] (c : F) (k : ℕ)
    (prog : ProbOracleComp (fun _ : W ⊕ W => F) β) :
    ∀ x st, (x, st) ∈ (ProbOracleComp.runWith (lazyHandler (PMF.pure c) k) prog
        ⟨fun _ => none, 0, none, false⟩).support →
      ∀ wp val, st.planted = some (wp, val) → val = c := by
  refine runWith_invariant (lazyHandler (PMF.pure c) k)
    (fun st => ∀ wp val, st.planted = some (wp, val) → val = c) (fun q s hs v s' hm' => ?_)
    prog ⟨fun _ => none, 0, none, false⟩ (fun _ _ h => by simp at h)
  cases q with
  | inl w =>
    dsimp only [lazyHandler] at hm'
    cases hw : s.cache w with
    | some _ =>
      simp only [hw, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm'
      intro wp val hpl
      rw [hm'.2] at hpl
      exact hs wp val hpl
    | none =>
      simp only [hw] at hm'
      by_cases hp : s.planted = none ∧ s.roCount = k
      · simp only [hp, and_self, ↓reduceIte, PMF.pure_map, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hm'
        intro wp val hpl
        rw [hm'.2] at hpl
        exact (Prod.mk.inj (Option.some.inj hpl)).2.symm
      · simp only [hp, ↓reduceIte, PMF.mem_support_map_iff, Prod.mk.injEq] at hm'
        obtain ⟨_, _, _, hst⟩ := hm'
        intro wp val hpl
        rw [← hst] at hpl
        exact hs wp val hpl
  | inr w =>
    dsimp only [lazyHandler] at hm'
    cases hw : s.cache w with
    | some _ =>
      simp only [hw, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm'
      intro wp val hpl
      rw [hm'.2] at hpl
      exact hs wp val hpl
    | none =>
      simp only [hw, PMF.mem_support_map_iff, Prod.mk.injEq] at hm'
      obtain ⟨_, _, _, hst⟩ := hm'
      intro wp val hpl
      rw [← hst] at hpl
      exact hs wp val hpl

/-- Coupling 3 combined: `simHitPMF` equals the non-aborted hitting projection of `lazyHandler`. -/
public theorem sim_bind_eq_lazy_noAbort {q : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (c : F) (k : ℕ) :
    simHitPMF pair g forbid a sk r H0 v1 f2 B q c k =
      (ProbOracleComp.runWith (lazyHandler (PMF.pure c) k)
        (peksWProg g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1 f2 B q [] none [])
        ⟨fun _ => none, 0, none, false⟩).map fun ((_, log2), st) =>
          if st.aborted then false else decide ((r : F) • pair (c • g) ((sk : F) • g) ∈ log2) := by
  unfold simHitPMF
  simp_rw [← runWith_eagerSim_eq_saltedPEKSSimLoop (sel := sel), PMF.map_comp, ← PMF.map_bind,
    ← runWith_lazySim_eq_eager, ← runWith_lazyHandler_pure_eq_lazySim, PMF.map_comp]
  refine congrArg (fun fn => PMF.map fn _) (funext fun ⟨⟨_, log2⟩, st⟩ => ?_)
  dsimp only [Function.comp_def, lazyToSim]
  cases st.aborted <;> simp

private def queriedPredLazy (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (sk r : Fˣ) :
    (Option W × List Gₜ) × LazySt W F → Bool
  | ((none, _), _) => false
  | ((some wStar, log2), st) => match st.planted with
    | none => false
    | some (wp, val) =>
      decide (wp = wStar ∧ st.aborted = false ∧ (r : F) • pair (val • g) ((sk : F) • g) ∈ log2)

omit [Fintype F] [Fintype W] in
private theorem hit_queried_k_step1 {q T : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W)
    (hforbid : ∀ req, forbid req (sel req) = true) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T)
    (k : ℕ) (α : W → F) :
    let prog := peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1 f2 B q []
      none []
    ((ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).map fun
      | ((none, _), _) => false
      | ((some wStar, log2), ls) =>
        decide (ls.roList[k]? = some wStar ∧ (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2))
      true ≤
      ((ProbOracleComp.runWith (eagerTrackHandler α k) prog
        ⟨fun _ => none, 0, none, false⟩).map (queriedPredLazy pair g sk r)) true := by
  intro prog
  rw [← runWith_eagerList_map_toLazy α k prog, PMF.map_comp]
  simp only [PMF.map, PMF.bind_apply]
  refine tsum_le_tsum fun ⟨⟨chal, log2⟩, ls⟩ => ?_
  by_cases hm : ((chal, log2), ls) ∈
      (ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).support
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    cases chal with
    | none => simp [queriedPredLazy]
    | some wStar =>
      have hno := (runWith_peksWProg_inv g ((sk : F) • g) ((r : F) • g) forbid sel hforbid a H0 α
        v1 f2 hB q [] none [] ⟨fun _ => none, [], []⟩ (some wStar) log2 ls
        (by simp) hm).2 wStar rfl
      dsimp only [Function.comp_def, queriedPredLazy, listToLazy]
      cases ls.roList[k]? with
      | none => simp
      | some wp =>
        by_cases hww : wp = wStar
        · subst hww
          simp [hno]
        · simp [hww]
  · have h0 : ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩
        ((chal, log2), ls) = 0 := by simpa [PMF.mem_support_iff] using hm
    simp [h0]

private theorem hit_queried_k_rhs_le {q : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (k : ℕ) (c : F) :
    let prog := peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1 f2 B q []
      none []
    ((ProbOracleComp.runWith (lazyHandler (PMF.pure c) k) prog
      ⟨fun _ => none, 0, none, false⟩).map (queriedPredLazy pair g sk r)) true ≤
      simHitPMF pair g forbid a sk r H0 v1 f2 B q c k true := by
  intro prog
  rw [sim_bind_eq_lazy_noAbort pair g forbid sel a sk r H0 v1 f2 B c k,
    PMF.map, PMF.map, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun ⟨⟨chal, log2⟩, st⟩ => ?_
  by_cases hm : ((chal, log2), st) ∈
      (ProbOracleComp.runWith (lazyHandler (PMF.pure c) k) prog
        ⟨fun _ => none, 0, none, false⟩).support
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hinv := lazyHandler_pure_val_inv c k prog (chal, log2) st hm
    dsimp only [Function.comp_def, queriedPredLazy]
    cases chal with
    | none => simp
    | some wStar =>
      dsimp only [queriedPredLazy]
      cases hpl : st.planted with
      | none => simp
      | some p =>
        rcases p with ⟨wp, val⟩
        obtain rfl : val = c := hinv wp val hpl
        cases st.aborted with
        | true => simp
        | false => by_cases hww : wp = wStar <;> simp [hww]
  · have h0 : ProbOracleComp.runWith (lazyHandler (PMF.pure c) k) prog
        ⟨fun _ => none, 0, none, false⟩ ((chal, log2), st) = 0 := by
      simpa [PMF.mem_support_iff] using hm
    simp [h0]

/-- Per-index queried challenge-keyword hitting bound via `simHitPMF` at target index `k`. -/
public theorem hit_queried_k_le_sim {q T : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W)
    (hforbid : ∀ req, forbid req (sel req) = true) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T) (k : ℕ) :
    let prog := peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1 f2 B q []
      none []
    let hitK (α : W → F) : PMF Bool :=
      (ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).map fun
        | ((none, _), _) => false
        | ((some wStar, log2), ls) =>
          decide (ls.roList[k]? = some wStar ∧ (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)
    (((uniformOracle W F).bind hitK) true).toReal ≤
      (((PMF.uniformOfFintype F).bind fun c =>
        simHitPMF pair g forbid a sk r H0 v1 f2 B q c k) true).toReal := by
  intro prog hitK
  have hcompl := congrArg (PMF.map fun x : (Option W × List Gₜ) × LazySt W F × (W → F) =>
      queriedPredLazy pair g sk r (x.1, x.2.1)) (runWith_lazyHandler_complete k prog)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hcompl
  have hconst (p : (Option W × List Gₜ) × LazySt W F) :
      (complete (fun _ : W => PMF.uniformOfFintype F) p.2.cache).map
        (fun _ => queriedPredLazy pair g sk r (p.1, p.2)) =
        PMF.pure (queriedPredLazy pair g sk r (p.1, p.2)) := PMF.map_const _ _
  simp_rw [hconst] at hcompl
  have hpres := congrArg (PMF.map (queriedPredLazy pair g sk r))
    (runWith_lazyHandler_presample k prog)
  rw [PMF.map_bind] at hpres
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  calc ((uniformOracle W F).bind hitK) true
      ≤ ((uniformOracle W F).bind fun α =>
          (ProbOracleComp.runWith (eagerTrackHandler α k) prog
            ⟨fun _ => none, 0, none, false⟩).map (queriedPredLazy pair g sk r)) true := by
        rw [PMF.bind_apply, PMF.bind_apply]
        exact tsum_le_tsum fun α => mul_le_mul_of_nonneg_left
          (hit_queried_k_step1 pair g forbid sel hforbid a sk r H0 v1 f2 hB k α) zero_le
    _ = ((PMF.uniformOfFintype F).bind fun c =>
          (ProbOracleComp.runWith (lazyHandler (PMF.pure c) k) prog
            ⟨fun _ => none, 0, none, false⟩).map (queriedPredLazy pair g sk r)) true := by
        rw [← hpres]
        exact congrArg (fun ν : PMF Bool => ν true) hcompl.symm
    _ ≤ _ := by
        rw [PMF.bind_apply, PMF.bind_apply]
        exact tsum_le_tsum fun c => mul_le_mul_of_nonneg_left
          (hit_queried_k_rhs_le pair g forbid sel a sk r H0 v1 f2 B k c) zero_le

/-- Unqueried challenge-keyword hitting bound via `simHitPMF` at unreachable index `N`. -/
public theorem hit_unqueried_le_sim {q T : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T) :
    let N := (q + 2) * T
    let prog := peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1 f2 B q []
      none []
    let hitU (α : W → F) : PMF Bool :=
      (ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).map fun
        | ((none, _), _) => false
        | ((some wStar, log2), ls) =>
          decide (ls.cache wStar = none ∧ (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)
    (((uniformOracle W F).bind hitU) true).toReal ≤
      (((PMF.uniformOfFintype F).bind fun c =>
        simHitPMF pair g forbid a sk r H0 v1 f2 B q c N) true).toReal := by
  intro N prog hitU
  have hcost := isCostBounded_peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1
    f2 hB q [] none []
  let predU : (Option W × List Gₜ) × LazySt W F × (W → F) → Bool
    | ((none, _), _) => false
    | ((some wStar, log2), (st, α)) =>
      decide (st.cache wStar = none ∧ (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)
  have hstep1 (α : W → F) : hitU α =
      ((ProbOracleComp.runWith (eagerTrackHandler α N) prog
        ⟨fun _ => none, 0, none, false⟩).map fun p => predU (p.1, p.2, α)) := by
    rw [← runWith_eagerList_map_toLazy α N prog, PMF.map_comp]
    exact congrArg (fun fn => PMF.map fn _) (funext fun ⟨⟨chal, _⟩, _⟩ => by cases chal <;> rfl)
  have hcompl := congrArg (PMF.map predU) (runWith_lazyHandler_complete N prog)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hcompl
  have heval_none : ((ProbOracleComp.runWith (lazyHandler (PMF.uniformOfFintype F) N) prog
      ⟨fun _ => none, 0, none, false⟩).bind fun p =>
        (complete (fun _ : W => PMF.uniformOfFintype F) p.2.cache).map fun α =>
          predU (p.1, p.2, α)) true ≤
      ((PMF.uniformOfFintype F).bind fun c =>
        (ProbOracleComp.runWith (lazyHandler (PMF.uniformOfFintype F) N) prog
          ⟨fun _ => none, 0, none, false⟩).map fun ((_, log2), _) =>
            decide ((r : F) • pair (c • g) ((sk : F) • g) ∈ log2)) true := by
    simp_rw [PMF.map]
    rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun ⟨⟨chal, log2⟩, st⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
    dsimp only [Function.comp_def]
    cases chal with
    | none => simp [predU]
    | some wStar =>
      by_cases hcw : st.cache wStar = none
      · have heq : (complete (fun _ : W => PMF.uniformOfFintype F) st.cache).map
            (fun α => predU ((some wStar, log2), st, α)) =
            (PMF.uniformOfFintype F).map fun c =>
              decide ((r : F) • pair (c • g) ((sk : F) • g) ∈ log2) := by
          conv_rhs => rw [← complete_map_eval_of_none st.cache wStar hcw, PMF.map_comp]
          exact congrArg (fun fn => PMF.map fn _) (funext fun α => by simp [predU, hcw])
        exact (congrArg (fun ν : PMF Bool => ν true) heq).le
      · simp [predU, hcw]
  have hrhs_eq (c : F) :
      ((ProbOracleComp.runWith (lazyHandler (PMF.uniformOfFintype F) N) prog
        ⟨fun _ => none, 0, none, false⟩).map fun ((_, log2), _) =>
          decide ((r : F) • pair (c • g) ((sk : F) • g) ∈ log2)) =
      simHitPMF pair g forbid a sk r H0 v1 f2 B q c N := by
    rw [sim_bind_eq_lazy_noAbort pair g forbid sel a sk r H0 v1 f2 B c N,
      runWith_lazyHandler_unreached c hcost ⟨fun _ => none, 0, none, false⟩ (by simp [N]),
      PMF.map, PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨chal, log2⟩, st⟩ hm => ?_
    have hab := (runWith_lazyHandler_unreached_noAbort c hcost ⟨fun _ => none, 0, none, false⟩
      (by simp [N]) rfl rfl (chal, log2) st hm).2
    dsimp only [Function.comp_def]
    simp [hab]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [show hitU = fun α => (ProbOracleComp.runWith (eagerTrackHandler α N) prog
      ⟨fun _ => none, 0, none, false⟩).map fun p => predU (p.1, p.2, α) from funext hstep1,
    ← congrArg (fun ν : PMF Bool => ν true) hcompl]
  exact heval_none.trans_eq (congrArg (fun ν : PMF Bool => ν true)
    (congrArg ((PMF.uniformOfFintype F).bind ·) (funext hrhs_eq)))

omit [Fintype F] [Fintype W] in
private theorem hit_clean_slice_partition {q T : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W)
    (hforbid : ∀ req, forbid req (sel req) = true) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T)
    (α : W → F) :
    let N := (q + 2) * T
    let prog := peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1 f2 B q []
      none []
    ((ProbComp.eval (prog.run (Sum.elim (fun w => pure (α w)) (fun w => pure (α w))))).map
      fun p => match p.1 with
        | none => false
        | some wStar => decide ((r : F) • pair (α wStar • g) ((sk : F) • g) ∈ p.2)) true ≤
      ((ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).map fun
        | ((none, _), _) => false
        | ((some wStar, log2), ls) =>
          decide (ls.cache wStar = none ∧ (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2))
        true +
      ∑ k : Fin N,
        ((ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).map fun
          | ((none, _), _) => false
          | ((some wStar, log2), ls) =>
            decide (ls.roList[k.val]? = some wStar ∧
              (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)) true := by
  intro N prog
  have hcost := isCostBounded_peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1
    f2 hB q [] none []
  rw [← runWith_eagerList_map_fst α prog, PMF.map_comp]
  simp only [PMF.map, PMF.bind_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  refine tsum_le_tsum fun ⟨⟨chal, log2⟩, ls⟩ => ?_
  rw [← Finset.mul_sum, ← mul_add]
  by_cases hm : ((chal, log2), ls) ∈
      (ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).support
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    cases chal with
    | none => simp
    | some wStar =>
      by_cases ht : (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2
      · by_cases hcw : ls.cache wStar = none
        · simp [hcw]
        · have hinv := runWith_invariant (eagerListHandler α) listInv (eagerListHandler_inv α)
            prog ⟨fun _ => none, [], []⟩ ⟨by simp, by simp, by simp⟩ (some wStar, log2) ls hm
          have hno := (runWith_peksWProg_inv g ((sk : F) • g) ((r : F) • g) forbid sel hforbid a
            H0 α v1 f2 hB q [] none [] ⟨fun _ => none, [], []⟩ (some wStar) log2 ls
            (by simp) hm).2 wStar rfl
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp
            ((hinv.1 wStar (Option.isSome_iff_ne_none.mpr hcw)).resolve_right hno)
          have hlen := runWith_eagerList_roList_le α hcost ⟨fun _ => none, [], []⟩
            (some wStar, log2) ls hm
          let k0 : Fin N := ⟨idx, lt_of_lt_of_le hidx (by simpa using hlen)⟩
          have hk0 : (PMF.pure (decide (ls.roList[k0.val]? = some wStar ∧
              (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)) true : ℝ≥0∞) = 1 := by
            simp only [k0, List.getElem?_eq_getElem hidx, hget, ht, and_self, decide_true,
              PMF.pure_apply_self]
          have hle1 : (1 : ℝ≥0∞) ≤ ∑ k : Fin N, PMF.pure (decide (ls.roList[k.val]? = some wStar ∧
              (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)) true :=
            hk0 ▸ Finset.single_le_sum (f := fun k : Fin N => PMF.pure (decide
              (ls.roList[k.val]? = some wStar ∧ (r : F) • pair (α wStar • g) ((sk : F) • g) ∈
                log2)) true) (fun _ _ => zero_le) (Finset.mem_univ k0)
          simpa only [Function.comp_def, ht, decide_true, PMF.pure_apply_self] using
            hle1.trans le_add_self
      · simp only [Function.comp_def, ht, decide_false, PMF.pure_apply, Bool.true_eq_false,
          ↓reduceIte, zero_le]
  · have h0 : ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩
        ((chal, log2), ls) = 0 := by simpa [PMF.mem_support_iff] using hm
    simp [h0]

/-- Clean-slice union bound summing over all `N + 1` candidate target indices `0, ..., N`. -/
public theorem hit_clean_slice_le_sum_sim {q T : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W)
    (hforbid : ∀ req, forbid req (sel req) = true) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T) :
    let N := (q + 2) * T
    (((uniformOracle W F).bind fun α =>
      sliceHitPMF pair g forbid sel a sk r (saltPlant a H0 g α v1 f2) B q) true).toReal ≤
      ∑ i : Fin (N + 1), (((PMF.uniformOfFintype F).bind fun c =>
        simHitPMF pair g forbid a sk r H0 v1 f2 B q c i.val) true).toReal := by
  intro N
  let prog := peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1 f2 B q [] none []
  let hitU (α : W → F) : PMF Bool :=
    (ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).map fun
      | ((none, _), _) => false
      | ((some wStar, log2), ls) =>
        decide (ls.cache wStar = none ∧ (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)
  let hitK (k : Fin N) (α : W → F) : PMF Bool :=
    (ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).map fun
      | ((none, _), _) => false
      | ((some wStar, log2), ls) =>
        decide (ls.roList[k.val]? = some wStar ∧ (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)
  have hsum_enn : (((uniformOracle W F).bind fun α =>
      sliceHitPMF pair g forbid sel a sk r (saltPlant a H0 g α v1 f2) B q) true) ≤
      ((uniformOracle W F).bind hitU) true +
        ∑ k : Fin N, ((uniformOracle W F).bind (hitK k)) true := by
    have hrew := congrArg ((uniformOracle W F).bind ·) (funext fun α =>
      hit_saltPlant_eq_peksWProg pair g forbid sel a (sk : F) (r : F) q H0 α v1 f2 B)
    rw [show ((uniformOracle W F).bind fun α =>
        sliceHitPMF pair g forbid sel a sk r (saltPlant a H0 g α v1 f2) B q) = _ from hrew]
    simp only [PMF.bind_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    refine tsum_le_tsum fun α => ?_
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (hit_clean_slice_partition pair g forbid sel hforbid a sk r H0 v1 f2 hB α) zero_le
  have hsum_real : (((uniformOracle W F).bind fun α =>
      sliceHitPMF pair g forbid sel a sk r (saltPlant a H0 g α v1 f2) B q) true).toReal ≤
      (((uniformOracle W F).bind hitU) true).toReal +
        ∑ k : Fin N, (((uniformOracle W F).bind (hitK k)) true).toReal := by
    ennreal_to_real using hsum_enn
  rw [Fin.sum_univ_castSucc, add_comm]
  exact hsum_real.trans (add_le_add
    (hit_unqueried_le_sim pair g forbid sel a sk r H0 v1 f2 hB)
    (Finset.sum_le_sum fun k _ => hit_queried_k_le_sim pair g forbid sel hforbid a sk r H0 v1 f2 hB
      k.val))

end PlantingSteps

end Cslib.Crypto.AIROM.SaltedPEKS
