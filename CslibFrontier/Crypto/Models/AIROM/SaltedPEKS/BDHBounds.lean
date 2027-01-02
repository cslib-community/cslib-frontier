/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.BDHList
public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.InternalGames
import Mathlib.Tactic.Linarith

/-!
# Log-Length, Trapdoor-Freshness, and Index-Extraction Bounds for Salted PEKS

Internal helper module proving:
* `Cslib.Crypto.AIROM.SaltedPEKS.runWith_peksWProg_inv`: `log2.length <= (q + 2) * T` and
  `chal = some wStar -> wStar not in traps` under `eagerListHandler`.
* `Cslib.Crypto.AIROM.SaltedPEKS.simHitGame_le_extractGame`: clean `Game`-level uniform
  `idx2 : Fin ((q + 2) * T)` extraction bound for `Internal.simHitGame`.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal

/-! ### `log2` Length and Trapdoor-Freshness under `eagerListHandler` -/

section ListInvariants

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [AddCommGroup G₁] [Module F G₁]
  [DecidableEq Salt] [DecidableEq W]

omit [DecidableEq W] in
private theorem runWith_wSimHandler_inv {σ β : Type} {T : ℕ}
    (g : G₁) (a : Salt) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (h : (W ⊕ W) → StateT σ PMF F) (mem : W → σ → Prop)
    (hinl : ∀ w s v s' u, (v, s') ∈ (h (Sum.inl w) s).support → mem u s' → mem u s)
    {p : ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) β}
    (hp : p.IsQueryBounded T) :
    ∀ (log2 : List Gₜ) (st : σ) (res : β) (log2' : List Gₜ) (st' : σ),
      ((res, log2'), st') ∈ (ProbOracleComp.runWith h
        ((simulateState (wSimHandler g a H0 v1 f2) p).run log2) st).support →
      log2'.length ≤ log2.length + T ∧ ∀ u, mem u st' → mem u st := by
  induction hp with
  | pure _ _ =>
    intro log2 st res log2' st' hm
    simp only [simulateState_pure, StateT.run_pure, runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hm
    rcases hm with ⟨⟨_, rfl⟩, rfl⟩
    exact ⟨Nat.le_add_right _ _, fun _ hu => hu⟩
  | liftBind q cont n _ ih =>
    intro log2 st res log2' st' hm
    cases q with
    | inl m =>
      change ((res, log2'), st') ∈ (ProbOracleComp.runWith h
        ((simulateState (wSimHandler g a H0 v1 f2)
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).run log2) st).support at hm
      rw [simulateState_bind, StateT.run_bind, simulateState_sample, StateT.run_lift,
        runWith_bind, runWith_bind, runWith_sample, ProbComp.eval_unifFin, PMF.bind_bind] at hm
      simp only [runWith_pure, PMF.pure_bind, PMF.bind_map, Function.comp_def,
        PMF.mem_support_bind_iff] at hm
      obtain ⟨c, _, hc⟩ := hm
      simpa using ih c log2 st res log2' st' hc
    | inr d =>
      change ((res, log2'), st') ∈ (ProbOracleComp.runWith h
        ((simulateState (wSimHandler g a H0 v1 f2) (ProbOracleComp.query d >>= cont)).run log2)
        st).support at hm
      rw [simulateState_bind, simulateState_query, StateT.run_bind] at hm
      dsimp only [StateT.run, wSimHandler, Sum.elim] at hm ⊢
      rcases d with ⟨a', w | t⟩ <;> by_cases ha : a' = a
      · subst ha
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, bind_assoc, pure_bind, runWith_bind,
          runWith_query, PMF.mem_support_bind_iff] at hm
        obtain ⟨⟨r, st1⟩, h1, h2⟩ := hm
        obtain ⟨hl, htr⟩ := ih (r • g, v1 w) log2 st1 res log2' st' h2
        exact ⟨by omega, fun u hu => hinl w st r st1 u h1 (htr u hu)⟩
      · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte, pure_bind] at hm
        obtain ⟨hl, htr⟩ := ih (H0 (a', Sum.inl w)) log2 st res log2' st' hm
        exact ⟨by omega, htr⟩
      · subst ha
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, pure_bind] at hm
        obtain ⟨hl, htr⟩ := ih (f2 t) (t :: log2) st res log2' st' hm
        exact ⟨by
          simp only [List.length_cons] at hl
          omega, htr⟩
      · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte, pure_bind] at hm
        obtain ⟨hl, htr⟩ := ih (H0 (a', Sum.inr t)) log2 st res log2' st' hm
        exact ⟨by omega, htr⟩

omit [DecidableEq W] in
private theorem runWith_peksWPostProg_inv {σ : Type} {T : ℕ} (g pk : G₁)
    (forbid : Req → W → Bool) (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (h : (W ⊕ W) → StateT σ PMF F) (mem : W → σ → Prop)
    (hinl : ∀ w s v s' u, (v, s') ∈ (h (Sum.inl w) s).support → mem u s' → mem u s)
    (hinr : ∀ w s v s' u, (v, s') ∈ (h (Sum.inr w) s).support → mem u s' → u = w ∨ mem u s)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T)
    (req : Req) :
    ∀ (rem : ℕ) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)))
      (log2 : List Gₜ) (ls : σ) (log2' : List Gₜ) (ls' : σ),
      (log2', ls') ∈ (ProbOracleComp.runWith h
        (peksWPostProg g pk forbid a H0 v1 f2 B req rem st log2) ls).support →
      log2'.length ≤ log2.length + (rem + 1) * T ∧
        ∀ u, mem u ls' → mem u ls ∨ forbid req u = false
  | 0, _, log2, ls, log2', ls', hm => by
    rw [peksWPostProg, runWith_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨⟨resp0, _⟩, _⟩, h1, h2⟩ := hm
    simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl⟩
    obtain ⟨hl, ht⟩ :=
      runWith_wSimHandler_inv g a H0 v1 f2 h mem hinl (hB _) log2 ls resp0 log2' ls' h1
    exact ⟨by simpa using hl, fun u hu => Or.inl (ht u hu)⟩
  | rem' + 1, _, log2, ls, log2', ls', hm => by
    rw [peksWPostProg, runWith_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨⟨resp, l1⟩, ls1⟩, h1, h2⟩ := hm
    obtain ⟨hl1, ht1⟩ :=
      runWith_wSimHandler_inv g a H0 v1 f2 h mem hinl (hB _) log2 ls resp l1 ls1 h1
    cases resp with
    | guess _ | challenge _ _ =>
      simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      exact ⟨hl1.trans (by nlinarith), fun u hu => Or.inl (ht1 u hu)⟩
    | trapdoor w st' =>
      by_cases hf : forbid req w
      · simp only [hf, ↓reduceIte, runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨hl1.trans (by nlinarith), fun u hu => Or.inl (ht1 u hu)⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, runWith_bind, runWith_query,
          PMF.mem_support_bind_iff] at h2
        obtain ⟨⟨r, ls2⟩, hq, h3⟩ := h2
        obtain ⟨hl2, htr⟩ := runWith_peksWPostProg_inv g pk forbid a H0 v1 f2 h mem hinl hinr hB
          req rem' _ l1 ls2 log2' ls' h3
        refine ⟨by linarith, fun u hu => (htr u hu).elim (fun hu2 => ?_) Or.inr⟩
        exact (hinr w ls1 r ls2 u hq hu2).elim
          (fun heq => heq ▸ Or.inr (Bool.eq_false_iff.mpr hf)) (fun hm1 => Or.inl (ht1 u hm1))

omit [DecidableEq W] in
private theorem runWith_peksWProg_inv_param [Fintype Tag] [Nonempty Tag] {σ : Type} {T : ℕ}
    (g pk u : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (hforbid : ∀ req, forbid req (sel req) = true) (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (h : (W ⊕ W) → StateT σ PMF F) (mem : W → σ → Prop)
    (hinl : ∀ w s v s' x, (v, s') ∈ (h (Sum.inl w) s).support → mem x s' → mem x s)
    (hinr : ∀ w s v s' x, (v, s') ∈ (h (Sum.inr w) s).support → mem x s' → x = w ∨ mem x s)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (wlog : List W) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)))
      (log2 : List Gₜ) (ls : σ) (chal : Option W) (log2' : List Gₜ) (ls' : σ),
      (∀ w, mem w ls → w ∈ wlog) →
      ((chal, log2'), ls') ∈ (ProbOracleComp.runWith h
        (peksWProg g pk u forbid sel a H0 v1 f2 B rem wlog st log2) ls).support →
      log2'.length ≤ log2.length + (rem + 2) * T ∧
        ∀ wStar, chal = some wStar → ¬ mem wStar ls'
  | rem, wlog, _, log2, ls, chal, log2', ls', htr, hm => by
    rw [peksWProg, runWith_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨⟨resp, l1⟩, ls1⟩, h1, h2⟩ := hm
    obtain ⟨hl1, ht1⟩ :=
      runWith_wSimHandler_inv g a H0 v1 f2 h mem hinl (hB _) log2 ls resp l1 ls1 h1
    cases resp with
    | guess _ =>
      simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h2
      rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨hl1.trans (by nlinarith), fun _ h => by simp at h⟩
    | challenge req _ =>
      by_cases hok : wlog.all (fun w => !forbid req w)
      · simp only [hok, ↓reduceIte, runWith_bind, runWith_sample, PMF.mem_support_bind_iff,
          PMF.mem_support_map_iff] at h2
        obtain ⟨⟨_, ls_s⟩, ⟨_, _, heq_s⟩, h3⟩ := h2
        rcases Prod.mk.inj heq_s with ⟨rfl, rfl⟩
        obtain ⟨⟨_, _⟩, h4, h5⟩ := h3
        simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h5
        rcases h5 with ⟨⟨rfl, rfl⟩, rfl⟩
        obtain ⟨hl2, htr2⟩ := runWith_peksWPostProg_inv g pk forbid a H0 v1 f2 h mem hinl hinr hB
          req rem _ l1 ls1 log2' ls' h4
        refine ⟨by linarith, fun wStar hw hmem => ?_⟩
        simp only [Option.some.injEq] at hw
        subst hw
        rcases htr2 (sel req) hmem with hpre | hf
        · have hall := List.all_eq_true.mp hok (sel req) (htr _ (ht1 _ hpre))
          simp [hforbid req] at hall
        · simp [hforbid req] at hf
      · simp only [hok, Bool.false_eq_true, ↓reduceIte, runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at h2
        rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨hl1.trans (by nlinarith), fun _ h => by simp at h⟩
    | trapdoor w st' =>
      cases rem with
      | zero =>
        simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h2
        rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨hl1.trans (by nlinarith), fun _ h => by simp at h⟩
      | succ rem' =>
        rw [runWith_bind, runWith_query, PMF.mem_support_bind_iff] at h2
        obtain ⟨⟨r, ls2⟩, hq, h3⟩ := h2
        have htr2 : ∀ x, mem x ls2 → x ∈ w :: wlog := fun x hx =>
          (hinr w ls1 r ls2 x hq hx).elim (fun h => h ▸ List.mem_cons_self)
            (fun hm1 => List.mem_cons_of_mem w (htr x (ht1 x hm1)))
        obtain ⟨hl2, hno⟩ := runWith_peksWProg_inv_param g pk u forbid sel hforbid a H0 v1 f2 h mem
          hinl hinr hB rem' (w :: wlog) _ l1 ls2 chal log2' ls' htr2 h3
        exact ⟨by linarith, hno⟩

/-- Support invariant for `peksWProg` under `eagerListHandler`: `log2.length <= (rem + 2) * T` and
any valid challenge keyword `wStar = sel req` is never queried to `Sum.inr` (`trapdoor`). -/
public theorem runWith_peksWProg_inv [Fintype Tag] [Nonempty Tag] {T : ℕ} (g pk u : G₁)
    (forbid : Req → W → Bool) (sel : Req → W)
    (hforbid : ∀ req, forbid req (sel req) = true) (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (wlog : List W) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)))
      (log2 : List Gₜ) (ls : ListSt W F) (chal : Option W) (log2' : List Gₜ) (ls' : ListSt W F),
      (∀ w ∈ ls.traps, w ∈ wlog) →
      ((chal, log2'), ls') ∈ (ProbOracleComp.runWith (eagerListHandler α)
        (peksWProg g pk u forbid sel a H0 v1 f2 B rem wlog st log2) ls).support →
      log2'.length ≤ log2.length + (rem + 2) * T ∧
        ∀ wStar, chal = some wStar → wStar ∉ ls'.traps :=
  runWith_peksWProg_inv_param g pk u forbid sel hforbid a H0 v1 f2 (eagerListHandler α)
    (fun w ls => w ∈ ls.traps)
    (fun w ls _ ls' u h1 hu => by
      dsimp only [eagerListHandler] at h1
      cases hcw : ls.cache w <;>
        simp only [hcw, PMF.mem_support_pure_iff, Prod.mk.injEq] at h1 <;> rw [h1.2] at hu <;>
        exact hu)
    (fun w ls _ ls' u h1 hu => by
      dsimp only [eagerListHandler] at h1
      cases hcw : ls.cache w <;>
        simp only [hcw, PMF.mem_support_pure_iff, Prod.mk.injEq] at h1 <;>
        simp only [h1.2, List.mem_cons] at hu <;> exact hu)
    hB

end ListInvariants

/-! ### `saltedPEKSSimLoop` Log Length and `idx2` Extraction -/

section SimExtract

private theorem log2_extract_le {Gₜ : Type} [DecidableEq Gₜ] {N : ℕ} (hN : 0 < N) (tStar : Gₜ)
    (μ : PMF (Option (List Gₜ))) (hlen : ∀ log2, some log2 ∈ μ.support → log2.length ≤ N) :
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    (((μ.map fun out => match out with | none => false | some log2 => decide (tStar ∈ log2))
      true).toReal) ≤
      (N : ℝ) * (((PMF.uniformOfFintype (Fin N)).bind fun idx2 =>
        μ.map fun out => match out with
          | none => false
          | some log2 => match log2[idx2.val]? with
            | none => false
            | some t => decide (t = tStar)) true).toReal := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have henn :
      ((μ.map fun | none => false | some log2 => decide (tStar ∈ log2)) true) ≤
      (N : ℝ≥0∞) * (((PMF.uniformOfFintype (Fin N)).bind fun idx2 =>
        μ.map fun
          | none => false
          | some log2 => match log2[idx2.val]? with | none => false | some t => decide (t = tStar))
        true) := by
    simp_rw [PMF.map]
    rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun out => ?_
    dsimp only [Function.comp_def]
    by_cases hm : out ∈ μ.support
    · rw [← mul_assoc, mul_comm (N : ℝ≥0∞), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      cases out with
      | none => simp
      | some log2 =>
        by_cases ht : tStar ∈ log2
        · obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp ht
          let j0 : Fin N := ⟨j, lt_of_lt_of_le hj (hlen log2 hm)⟩
          have hge : (N : ℝ≥0∞)⁻¹ ≤ ((PMF.uniformOfFintype (Fin N)).bind fun idx2 =>
              PMF.pure (match log2[idx2.val]? with
                | none => false | some t => decide (t = tStar))) true := by
            rw [PMF.bind_apply, tsum_fintype]
            have hterm : (PMF.uniformOfFintype (Fin N)) j0 *
                PMF.pure (match log2[j0.val]? with
                  | none => false | some t => decide (t = tStar)) true = (N : ℝ≥0∞)⁻¹ := by
              simp [j0, PMF.uniformOfFintype_apply, List.getElem?_eq_getElem hj, hget]
            exact hterm ▸ Finset.single_le_sum (f := fun b : Fin N =>
              (PMF.uniformOfFintype (Fin N)) b * PMF.pure (match log2[b.val]? with
                | none => false | some t => decide (t = tStar)) true)
              (fun _ _ => zero_le) (Finset.mem_univ j0)
          have hmul := mul_le_mul_of_nonneg_left hge (zero_le : (0 : ℝ≥0∞) ≤ N)
          rw [ENNReal.mul_inv_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N)] at hmul
          simpa only [decide_eq_true ht, PMF.pure_apply_self] using hmul
        · simp [ht]
    · simp [show μ out = 0 by simpa [PMF.mem_support_iff] using hm]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
    (PMF.apply_ne_top _ _)) henn
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using hr

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [DecidableEq Salt]
  [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag]

omit [Fintype G₁] [Fintype Gₜ] [Fintype Salt] in
/-- Uniform `idx2 : Fin ((q + 2) * T)` extraction bound for `Internal.simHitGame`. -/
public theorem simHitGame_le_extractGame {q T : ℕ} (hT : 0 < T)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (hforbid : ∀ req, forbid req (sel req) = true) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T)
    (idx1 : ℕ) :
    (Game.succProbability (Internal.simHitGame pair g forbid a sk r H0 v1 f2 B q idx1) : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) *
        (Game.succProbability
          (Internal.simExtractGame pair g forbid a sk r H0 v1 f2 B q T hT idx1) : ℝ) := by
  let N := (q + 2) * T
  have hN : 0 < N := Nat.mul_pos (Nat.succ_pos _) hT
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [Game.coe_succProbability, Game.coe_succProbability, Internal.simHitGame,
    Internal.simExtractGame, Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [mul_left_comm (N : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [mul_left_comm (N : ℝ)]
  refine mul_le_mul_of_nonneg_left (log2_extract_le hN _ _ fun log2 hm => ?_) ENNReal.toReal_nonneg
  rw [← runWith_eagerSim_eq_saltedPEKSSimLoop (sel := sel), PMF.mem_support_map_iff] at hm
  obtain ⟨⟨⟨chal, log2'⟩, st⟩, hsup, hproj⟩ := hm
  have hlog : log2' = log2 := by
    dsimp only at hproj
    split_ifs at hproj
    exact Option.some.inj hproj
  subst hlog
  have hinv := (runWith_peksWProg_inv_param g ((sk : F) • g) ((r : F) • g)
    forbid sel hforbid a H0 v1 f2 (eagerSimHandler α c idx1) (fun _ _ => False)
    (fun _ _ _ _ _ _ hf => hf) (fun _ _ _ _ _ _ hf => hf.elim) hB q [] none []
    ⟨fun _ => none, 0, none, false⟩ chal log2' st (fun _ hf => hf.elim) hsup).1
  simpa [N] using hinv

end SimExtract

end Cslib.Crypto.AIROM.SaltedPEKS
