/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.BDHBounds
import CslibFrontier.Probability.PMF.Bind

/-!
# Per-Index Challenge-Keyword Planting Steps for Salted PEKS

Internal helper module proving the per-index queried (`hit_queried_k_le_sim`) and unqueried
(`hit_unqueried_le_sim`) challenge-keyword bounds at the `Game.succProbability` level.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp Cslib.RandomOracle

section QueriedStep

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [DecidableEq Salt] [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag]

/-- Game checking whether the `k`-th fresh `H1` query equals `wStar` and the BDH pairing was
queried. -/
@[expose] public noncomputable def Internal.hitKGame
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (a : Salt) (sk r : Fˣ) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (q k : ℕ) : Game :=
  let prog := peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1 f2 B q [] none []
  (uniformOracle W F).bind fun α =>
    (ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).map fun
      | ((none, _), _) => false
      | ((some wStar, log2), ls) =>
        decide (ls.roList[k]? = some wStar ∧ (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)

private theorem complete_map_apply_of_none {Query : Type} [Fintype Query]
    {Response : Query → Type} [∀ q, Finite (Response q)]
    (distribution : (q : Query) → PMF (Response q))
    (cache : Cache Response) (q : Query) (h : cache q = none) :
    (complete distribution cache).map (fun table => table q) = distribution q := by
  classical
  have hac := congrArg (PMF.map Prod.fst) (answer_complete distribution cache q)
  rw [answer_of_none distribution cache q h] at hac
  simp only [PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def] at hac
  change (distribution q).bind (fun a =>
    (complete distribution (Function.update cache q (some a))).bind fun _ =>
      PMF.pure a) = PMF.map (fun x => x q) (complete distribution cache) at hac
  simp only [PMF.bind_const, PMF.bind_pure] at hac
  exact hac.symm

/-- Coupling 3 combined: `Internal.simHitGame` at fixed `c` equals the non-aborted hitting
projection of `lazyHandler (PMF.pure c) k`. -/
private theorem simHitAt_eq_lazy_noAbort {q : ℕ}
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (a : Salt) (sk r : Fˣ) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (c : F) (k : ℕ) :
    (uniformOracle W F).bind (fun α =>
      (ProbComp.eval (saltedPEKSSimLoop g ((sk : F) • g) ((r : F) • g) forbid a H0 α v1 f2
        (c • g) k B q [] none ⟨[], 0, none, []⟩)).map fun out =>
          match out with
          | none => false
          | some log2 => decide ((r : F) • pair (c • g) ((sk : F) • g) ∈ log2)) =
      (ProbOracleComp.runWith (lazyHandler (PMF.pure c) k)
        (peksWProg g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1 f2 B q [] none [])
        ⟨fun _ => none, 0, none, false⟩).map fun ((_, log2), st) =>
          if st.aborted then false else decide ((r : F) • pair (c • g) ((sk : F) • g) ∈ log2) := by
  simp_rw [← runWith_eagerSim_eq_saltedPEKSSimLoop (sel := sel), PMF.map_comp, ← PMF.map_bind,
    ← runWith_lazySim_eq_eager, ← runWith_lazyHandler_pure_eq_lazySim, PMF.map_comp]
  refine congrArg (fun fn => PMF.map fn _) (funext fun ⟨⟨_, _⟩, st⟩ => ?_)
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
      | some wp => by_cases hww : wp = wStar <;> simp [hww, hno]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hm, zero_mul, zero_mul]

private theorem hit_queried_k_rhs_le {q : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (k : ℕ) (c : F) :
    let prog := peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1 f2 B q []
      none []
    ((ProbOracleComp.runWith (lazyHandler (PMF.pure c) k) prog
      ⟨fun _ => none, 0, none, false⟩).map (queriedPredLazy pair g sk r)) true ≤
      ((uniformOracle W F).bind fun α =>
        (ProbComp.eval (saltedPEKSSimLoop g ((sk : F) • g) ((r : F) • g) forbid a H0 α v1 f2
          (c • g) k B q [] none ⟨[], 0, none, []⟩)).map fun out =>
            match out with
            | none => false
            | some log2 => decide ((r : F) • pair (c • g) ((sk : F) • g) ∈ log2)) true := by
  intro prog
  rw [simHitAt_eq_lazy_noAbort pair g forbid sel a sk r H0 v1 f2 B c k,
    PMF.map, PMF.map, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun ⟨⟨chal, log2⟩, st⟩ => ?_
  by_cases hm : ((chal, log2), st) ∈
      (ProbOracleComp.runWith (lazyHandler (PMF.pure c) k) prog
        ⟨fun _ => none, 0, none, false⟩).support
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    dsimp only [Function.comp_def, queriedPredLazy]
    cases chal with
    | none => simp
    | some wStar =>
      cases hpl : st.planted with
      | none => simp [hpl]
      | some p =>
        rcases p with ⟨wp, val⟩
        obtain rfl : val = c := runWith_lazyHandler_pure_val_inv c k prog (some wStar, log2) st hm
          wp val hpl
        cases hab : st.aborted
        · by_cases hww : wp = wStar <;> simp [hpl, hab, hww]
        · simp [hpl, hab]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hm, zero_mul]
    exact zero_le

/-- Per-index queried challenge-keyword hitting bound at the `Game.succProbability` level. -/
public theorem hit_queried_k_le_sim {q T : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W)
    (hforbid : ∀ req, forbid req (sel req) = true) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T) (k : ℕ) :
    (Game.succProbability (Internal.hitKGame pair g forbid sel a sk r H0 v1 f2 B q k) : ℝ) ≤
      (Game.succProbability (Internal.simHitGame pair g forbid a sk r H0 v1 f2 B q k) : ℝ) := by
  let prog := peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1 f2 B q [] none []
  have hcompl := congrArg (PMF.map fun (out, st, _) => queriedPredLazy pair g sk r (out, st))
    (runWith_lazyHandler_complete k prog)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hcompl
  change (runWith (lazyHandler (PMF.uniformOfFintype F) k) prog
      ⟨fun _ => none, 0, none, false⟩).bind (fun a =>
        (complete (fun _ : W => PMF.uniformOfFintype F) a.2.cache).bind fun _ =>
          PMF.pure (queriedPredLazy pair g sk r (a.1, a.2))) = _ at hcompl
  simp only [PMF.bind_const] at hcompl
  have hpres := congrArg (PMF.map (queriedPredLazy pair g sk r))
    (runWith_lazyHandler_presample k prog)
  rw [PMF.map_bind] at hpres
  simp only [Game.coe_succProbability, Internal.hitKGame, Internal.simHitGame]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  calc ((uniformOracle W F).bind _) true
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

/-- Game checking whether `wStar` was never queried to `H1` before challenge and the BDH pairing
was queried. -/
@[expose] public noncomputable def Internal.hitUnqueriedGame
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (a : Salt) (sk r : Fˣ) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (q : ℕ) : Game :=
  let prog := peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1 f2 B q [] none []
  (uniformOracle W F).bind fun α =>
    (ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).map fun
      | ((none, _), _) => false
      | ((some wStar, log2), ls) =>
        decide (ls.cache wStar = none ∧ (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)

private theorem hit_unqueried_complete_le {q : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (N : ℕ) :
    let prog := peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1 f2 B q []
      none []
    ((ProbOracleComp.runWith (lazyHandler (PMF.uniformOfFintype F) N) prog
      ⟨fun _ => none, 0, none, false⟩).bind fun a =>
        (complete (fun _ : W => PMF.uniformOfFintype F) a.2.cache).map fun α =>
          match a.1 with
          | (none, _) => false
          | (some wStar, log2) =>
            decide (a.2.cache wStar = none ∧ (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2))
        true ≤
      ((PMF.uniformOfFintype F).bind fun c =>
        (ProbOracleComp.runWith (lazyHandler (PMF.uniformOfFintype F) N) prog
          ⟨fun _ => none, 0, none, false⟩).map fun ((_, log2), _) =>
            decide ((r : F) • pair (c • g) ((sk : F) • g) ∈ log2)) true := by
  intro prog
  simp_rw [PMF.map]
  rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun ⟨⟨chal, log2⟩, st⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
  dsimp only [Function.comp_def]
  cases chal with
  | none => simp
  | some wStar =>
    by_cases hcw : st.cache wStar = none
    · have heq : (complete (fun _ : W => PMF.uniformOfFintype F) st.cache).map
          (fun α => decide (st.cache wStar = none ∧
            (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)) =
          (PMF.uniformOfFintype F).map fun c =>
            decide ((r : F) • pair (c • g) ((sk : F) • g) ∈ log2) := by
        conv_rhs => rw [← complete_map_apply_of_none (fun _ : W => PMF.uniformOfFintype F)
          st.cache wStar hcw, PMF.map_comp]
        exact congrArg (fun fn => PMF.map fn _) (funext fun α => by simp [hcw])
      exact (congrArg (fun ν : PMF Bool => ν true) heq).le
    · simp [hcw]

/-- Unqueried challenge-keyword hitting bound at the `Game.succProbability` level. -/
public theorem hit_unqueried_le_sim {q T : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (Internal.hitUnqueriedGame pair g forbid sel a sk r H0 v1 f2 B q) : ℝ) ≤
      (Game.succProbability
        (Internal.simHitGame pair g forbid a sk r H0 v1 f2 B q ((q + 2) * T)) : ℝ) := by
  let N := (q + 2) * T
  let prog := peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1 f2 B q []
    none []
  have hcost := isCostBounded_peksWProg (F := F) g ((sk : F) • g) ((r : F) • g) forbid sel a H0 v1
    f2 hB q [] none []
  let predU : (Option W × List Gₜ) × LazySt W F × (W → F) → Bool := fun p =>
    match p.1 with
    | (none, _) => false
    | (some wStar, log2) =>
      decide (p.2.1.cache wStar = none ∧ (r : F) • pair (p.2.2 wStar • g) ((sk : F) • g) ∈ log2)
  have hcompl := congrArg (PMF.map predU) (runWith_lazyHandler_complete N prog)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hcompl
  simp only [Game.coe_succProbability, Internal.hitUnqueriedGame, Internal.simHitGame]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have hstep : ((uniformOracle W F).bind fun α =>
      (ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).map fun
        | ((none, _), _) => false
        | ((some wStar, log2), ls) =>
          decide (ls.cache wStar = none ∧ (r : F) • pair (α wStar • g) ((sk : F) • g) ∈ log2)) =
      (uniformOracle W F).bind fun α =>
        (ProbOracleComp.runWith (eagerTrackHandler α N) prog
          ⟨fun _ => none, 0, none, false⟩).map fun (out, st) => predU (out, st, α) :=
    congrArg _ (funext fun α => by
      rw [← runWith_eagerList_map_toLazy α N prog, PMF.map_comp]
      exact congrArg (fun fn => PMF.map fn _) (funext fun ⟨⟨chal, _⟩, _⟩ => by
        cases chal <;> rfl))
  refine (congrArg (fun ν : PMF Bool => ν true) (hstep.trans hcompl.symm)).trans_le ?_
  refine (hit_unqueried_complete_le (q := q) pair g forbid sel a sk r H0 v1 f2 B N).trans_eq ?_
  refine congrArg (fun ν : PMF Bool => ν true)
    (congrArg ((PMF.uniformOfFintype F).bind ·) (funext fun c => ?_))
  refine Eq.trans ?_
    (simHitAt_eq_lazy_noAbort (q := q) pair g forbid sel a sk r H0 v1 f2 B c N).symm
  rw [runWith_lazyHandler_unreached c hcost ⟨fun _ => none, 0, none, false⟩ (by simp [N]),
    PMF.map, PMF.map]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨chal, log2⟩, st⟩ hm => by
    simp [(runWith_lazyHandler_unreached_noAbort c hcost ⟨fun _ => none, 0, none, false⟩
      (by simp [N]) rfl rfl (chal, log2) st hm).2]

end QueriedStep

end Cslib.Crypto.AIROM.SaltedPEKS
