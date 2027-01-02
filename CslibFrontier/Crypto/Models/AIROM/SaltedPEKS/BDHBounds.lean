/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.BDHList
import Mathlib.Tactic.Linarith

/-!
# Log-Length, Trapdoor-Freshness, and Index-Extraction Bounds for Salted PEKS

Internal helper module proving:
* `Cslib.Crypto.AIROM.SaltedPEKS.runWith_peksWProg_inv`: `log2.length <= (q + 2) * T` and
  `chal = some wStar -> wStar not in traps` under `eagerListHandler`.
* `Cslib.Crypto.AIROM.SaltedPEKS.saltedPEKSSimLoop_log2_le`: `log2.length <= (q + 2) * T` on every
  supported output `some log2` of `saltedPEKSSimLoop`.
* `Cslib.Crypto.AIROM.SaltedPEKS.complete_map_eval_of_none`: unqueried cache coordinates remain
  uniform in `F` under `RandomOracle.complete`.
* `Cslib.Crypto.AIROM.SaltedPEKS.log2_extract_le`: uniform `idx2 : Fin N` extraction bound.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp Cslib.RandomOracle
open scoped ENNReal Probability

/-! ### `log2` Length and Trapdoor-Freshness under `eagerListHandler` -/

section ListInvariants

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [AddCommGroup G₁] [Module F G₁]
  [DecidableEq Salt] [DecidableEq W]

private theorem runWith_wSimHandler_log2_traps {β : Type} {T : ℕ}
    (g : G₁) (a : Salt) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {p : ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) β}
    (hp : p.IsQueryBounded T) :
    ∀ (log2 : List Gₜ) (st : ListSt W F) (res : β) (log2' : List Gₜ) (st' : ListSt W F),
      ((res, log2'), st') ∈ (ProbOracleComp.runWith (eagerListHandler α)
        ((simulateState (wSimHandler g a H0 v1 f2) p).run log2) st).support →
      log2'.length ≤ log2.length + T ∧ st'.traps = st.traps := by
  induction hp with
  | pure v n =>
    intro log2 st res log2' st' hm
    simp only [simulateState_pure, StateT.run_pure, runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hm
    rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨Nat.le_add_right _ _, rfl⟩
  | liftBind q cont n hcont ih =>
    intro log2 st res log2' st' hm
    cases q with
    | inl m =>
      change ((res, log2'), st') ∈ (ProbOracleComp.runWith (eagerListHandler α)
        ((simulateState (wSimHandler g a H0 v1 f2)
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).run log2) st).support at hm
      rw [simulateState_bind, StateT.run_bind, simulateState_sample, StateT.run_lift,
        runWith_bind, runWith_bind, runWith_sample, ProbComp.eval_unifFin, PMF.bind_bind] at hm
      simp only [runWith_pure, PMF.pure_bind, PMF.bind_map, Function.comp_def,
        PMF.mem_support_bind_iff] at hm
      obtain ⟨c, _, hc⟩ := hm
      simpa using ih c log2 st res log2' st' hc
    | inr d =>
      change ((res, log2'), st') ∈ (ProbOracleComp.runWith (eagerListHandler α)
        ((simulateState (wSimHandler g a H0 v1 f2) (ProbOracleComp.query d >>= cont)).run log2)
        st).support at hm
      rw [simulateState_bind, simulateState_query, StateT.run_bind] at hm
      dsimp only [StateT.run, wSimHandler] at hm
      rcases d with ⟨a', w | t⟩
      · by_cases ha : a' = a
        · subst ha
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, bind_assoc, pure_bind, runWith_bind,
            runWith_query, PMF.mem_support_bind_iff] at hm
          obtain ⟨⟨r, st1⟩, h1, h2⟩ := hm
          dsimp only [eagerListHandler] at h1
          have hht : st1.traps = st.traps := by
            cases hcw : st.cache w <;>
              simp only [hcw, PMF.mem_support_pure_iff, Prod.mk.injEq] at h1 <;>
              rw [h1.2]
          obtain ⟨hl, ht⟩ := ih (r • g, v1 w) log2 st1 res log2' st' h2
          exact ⟨by dsimp only [Sum.elim]; omega, ht.trans hht⟩
        · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte, pure_bind] at hm
          obtain ⟨hl, ht⟩ := ih (H0 (a', Sum.inl w)) log2 st res log2' st' hm
          exact ⟨by dsimp only [Sum.elim]; omega, ht⟩
      · by_cases ha : a' = a
        · subst ha
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, pure_bind] at hm
          obtain ⟨hl, ht⟩ := ih (f2 t) (t :: log2) st res log2' st' hm
          exact ⟨by simp only [List.length_cons] at hl; dsimp only [Sum.elim]; omega, ht⟩
        · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte, pure_bind] at hm
          obtain ⟨hl, ht⟩ := ih (H0 (a', Sum.inr t)) log2 st res log2' st' hm
          exact ⟨by dsimp only [Sum.elim]; omega, ht⟩

private theorem runWith_peksWPostProg_inv {T : ℕ} (g pk : G₁) (forbid : Req → W → Bool)
    (a : Salt) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T)
    (req : Req) :
    ∀ (rem : ℕ) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)))
      (log2 : List Gₜ) (ls : ListSt W F) (log2' : List Gₜ) (ls' : ListSt W F),
      (log2', ls') ∈ (ProbOracleComp.runWith (eagerListHandler α)
        (peksWPostProg g pk forbid a H0 v1 f2 B req rem st log2) ls).support →
      log2'.length ≤ log2.length + (rem + 1) * T ∧
        ∀ w ∈ ls'.traps, w ∈ ls.traps ∨ forbid req w = false
  | 0, st, log2, ls, log2', ls', hm => by
    rw [peksWPostProg, runWith_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨⟨resp0, l1⟩, ls1⟩, h1, h2⟩ := hm
    simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl⟩
    obtain ⟨hl, ht⟩ := runWith_wSimHandler_log2_traps g a H0 α v1 f2 (hB _) log2 ls resp0 log2' ls'
      h1
    exact ⟨by simpa using hl, fun w hw => Or.inl (ht ▸ hw)⟩
  | rem' + 1, st, log2, ls, log2', ls', hm => by
    rw [peksWPostProg, runWith_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨⟨resp, l1⟩, ls1⟩, h1, h2⟩ := hm
    obtain ⟨hl1, ht1⟩ := runWith_wSimHandler_log2_traps g a H0 α v1 f2 (hB _) log2 ls resp l1 ls1 h1
    cases resp with
    | guess _ =>
      simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      exact ⟨hl1.trans (by nlinarith), fun w hw => Or.inl (ht1 ▸ hw)⟩
    | challenge _ _ =>
      simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      exact ⟨hl1.trans (by nlinarith), fun w hw => Or.inl (ht1 ▸ hw)⟩
    | trapdoor w st' =>
      by_cases hf : forbid req w
      · simp only [hf, ↓reduceIte, runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨hl1.trans (by nlinarith), fun u hu => Or.inl (ht1 ▸ hu)⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, runWith_bind, runWith_query,
          PMF.mem_support_bind_iff] at h2
        obtain ⟨⟨r, ls2⟩, hq, h3⟩ := h2
        dsimp only [eagerListHandler] at hq
        have ht2 : ls2.traps = w :: ls1.traps := by
          cases hcw : ls1.cache w <;>
            simp only [hcw, PMF.mem_support_pure_iff, Prod.mk.injEq] at hq <;>
            simp [hq.2]
        obtain ⟨hl2, htr⟩ := runWith_peksWPostProg_inv g pk forbid a H0 α v1 f2 hB req rem' _ l1 ls2
          log2' ls' h3
        refine ⟨by linarith, fun u hu => ?_⟩
        rcases htr u hu with hu2 | huf
        · rw [ht2, ht1] at hu2
          rcases List.mem_cons.mp hu2 with rfl | hu1
          · exact Or.inr (Bool.eq_false_iff.mpr hf)
          · exact Or.inl hu1
        · exact Or.inr huf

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
        ∀ wStar, chal = some wStar → wStar ∉ ls'.traps
  | rem, wlog, st, log2, ls, chal, log2', ls', htr, hm => by
    rw [peksWProg, runWith_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨⟨resp, l1⟩, ls1⟩, h1, h2⟩ := hm
    obtain ⟨hl1, ht1⟩ := runWith_wSimHandler_log2_traps g a H0 α v1 f2 (hB _) log2 ls resp l1 ls1 h1
    cases resp with
    | guess _ =>
      simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h2
      rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨hl1.trans (by nlinarith), fun _ h => by simp at h⟩
    | challenge req stStar =>
      by_cases hok : wlog.all (fun w => !forbid req w)
      · simp only [hok, ↓reduceIte, runWith_bind, runWith_sample, PMF.mem_support_bind_iff,
          PMF.mem_support_map_iff] at h2
        obtain ⟨⟨tagStar, ls_s⟩, ⟨t0, _, heq_s⟩, h3⟩ := h2
        rcases Prod.mk.inj heq_s with ⟨rfl, rfl⟩
        obtain ⟨⟨l2, ls2⟩, h4, h5⟩ := h3
        simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h5
        rcases h5 with ⟨⟨rfl, rfl⟩, rfl⟩
        obtain ⟨hl2, htr2⟩ := runWith_peksWPostProg_inv g pk forbid a H0 α v1 f2 hB req rem _ l1
          ls1 log2' ls' h4
        refine ⟨by linarith, fun wStar hw => ?_⟩
        simp only [Option.some.injEq] at hw
        subst hw
        intro hmem
        rcases htr2 (sel req) hmem with hpre | hf
        · have hall := List.all_eq_true.mp hok (sel req) (htr _ (ht1 ▸ hpre))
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
        dsimp only [eagerListHandler] at hq
        have ht2 : ls2.traps = w :: ls1.traps := by
          cases hcw : ls1.cache w <;>
            simp only [hcw, PMF.mem_support_pure_iff, Prod.mk.injEq] at hq <;>
            simp [hq.2]
        have htr2 : ∀ u ∈ ls2.traps, u ∈ w :: wlog := fun u hu => by
          rw [ht2, ht1] at hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem w (htr u hu')
        obtain ⟨hl2, hno⟩ := runWith_peksWProg_inv g pk u forbid sel hforbid a H0 α v1 f2 hB rem'
          (w :: wlog) _ l1 ls2 chal log2' ls' htr2 h3
        exact ⟨by linarith, hno⟩

end ListInvariants

/-! ### `saltedPEKSSimLoop` Log Length, Complete Evaluation, and `idx2` Extraction -/

section SimLogBounds

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [AddCommGroup G₁] [Module F G₁]
  [DecidableEq Salt] [DecidableEq W]

private theorem runState_simOracle_log2_le {β : Type} {T : ℕ}
    (g : G₁) (a : Salt) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag) (y : G₁) (idx1 : ℕ)
    {p : ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) β}
    (hp : p.IsQueryBounded T) :
    ∀ (sim : SaltedPEKSSimState W Gₜ) (v : β) (sim' : SaltedPEKSSimState W Gₜ),
      (v, sim') ∈ (ProbComp.eval ((ProbOracleComp.runState p
        (saltedPEKSSimOracle g a H0 α v1 f2 y idx1)).run sim)).support →
      sim'.log2.length ≤ sim.log2.length + T := by
  induction hp with
  | pure a0 n =>
    intro sim v sim' hm
    simp only [runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hm
    rw [hm.2]
    omega
  | liftBind q cont n hcont ih =>
    intro sim v sim' hm
    cases q with
    | inl m =>
      change (v, sim') ∈ (ProbComp.eval ((ProbOracleComp.runState
        (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) _).run sim)).support at hm
      rw [runState_bind, StateT.run_bind, runState_sample, StateT.run_lift, ProbComp.eval_bind,
        ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_bind] at hm
      simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.mem_support_bind_iff] at hm
      obtain ⟨c, _, hc⟩ := hm
      simpa using ih c sim v sim' hc
    | inr d =>
      change (v, sim') ∈ (ProbComp.eval ((ProbOracleComp.runState (ProbOracleComp.query d >>= cont)
        (saltedPEKSSimOracle g a H0 α v1 f2 y idx1)).run sim)).support at hm
      rw [runState_bind, StateT.run_bind, runState_query, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hm
      obtain ⟨⟨r, sim1⟩, h1, h2⟩ := hm
      have hlen1 : sim1.log2.length ≤ sim.log2.length + 1 := by
        dsimp only [StateT.run, saltedPEKSSimOracle] at h1
        rcases d with ⟨a', w | t⟩
        · by_cases ha : a' = a
          · subst ha
            simp only [ne_eq, not_true_eq_false, ↓reduceIte] at h1
            split_ifs at h1 <;>
              (simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h1;
               rw [h1.2]; simp)
          · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte, ProbComp.eval_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
            rw [h1.2]
            omega
        · by_cases ha : a' = a
          · subst ha
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, ProbComp.eval_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
            rw [h1.2]
            simp
          · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte, ProbComp.eval_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
            rw [h1.2]
            omega
      have hrec := ih r sim1 v sim' h2
      dsimp only [Sum.elim]
      omega

private theorem saltedPEKSSimPostLoop_log2_le {T : ℕ} (g pk : G₁) (forbid : Req → W → Bool)
    (a : Salt) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag) (y : G₁) (idx1 : ℕ)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ x, (B x).IsQueryBounded T)
    (req : Req) :
    ∀ (rem : ℕ) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)))
      (sim : SaltedPEKSSimState W Gₜ) (log2 : List Gₜ),
      some log2 ∈ (ProbComp.eval (saltedPEKSSimPostLoop g pk forbid a H0 α v1 f2 y idx1 B req rem
        st sim)).support →
      log2.length ≤ sim.log2.length + (rem + 1) * T
  | 0, st, sim, log2, hm => by
    rw [saltedPEKSSimPostLoop, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨v, sim'⟩, h1, h2⟩ := hm
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at h2
    rw [h2]
    simpa using runState_simOracle_log2_le g a H0 α v1 f2 y idx1 (hB _) sim v sim' h1
  | rem' + 1, st, sim, log2, hm => by
    rw [saltedPEKSSimPostLoop, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨resp, sim'⟩, h1, h2⟩ := hm
    have hl1 := runState_simOracle_log2_le g a H0 α v1 f2 y idx1 (hB _) sim resp sim' h1
    cases resp with
    | guess _ =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at h2
      rw [h2]
      nlinarith
    | challenge _ _ =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at h2
      rw [h2]
      nlinarith
    | trapdoor w st' =>
      by_cases hf : forbid req w
      · simp only [hf, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
          Option.some.injEq] at h2
        rw [h2]
        nlinarith
      · by_cases hpl : sim'.planted = some w
        · simp [hf, hpl, ProbComp.eval_pure] at h2
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, hpl] at h2
          have hl2 := saltedPEKSSimPostLoop_log2_le g pk forbid a H0 α v1 f2 y idx1 hB req rem'
            _ ⟨if w ∈ sim'.seen then sim'.seen else w :: sim'.seen, sim'.roCount, sim'.planted,
              sim'.log2⟩ log2 h2
          dsimp only at hl2
          linarith

/-- Every supported `some log2` returned by `saltedPEKSSimLoop` has length `<= (rem + 2) * T`. -/
public theorem saltedPEKSSimLoop_log2_le [Fintype Tag] [Nonempty Tag] {T : ℕ} (g pk u : G₁)
    (forbid : Req → W → Bool) (a : Salt) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag) (y : G₁) (idx1 : ℕ)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ x, (B x).IsQueryBounded T) :
    ∀ (rem : ℕ) (wlog : List W) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)))
      (sim : SaltedPEKSSimState W Gₜ) (log2 : List Gₜ),
      some log2 ∈ (ProbComp.eval (saltedPEKSSimLoop g pk u forbid a H0 α v1 f2 y idx1 B rem wlog
        st sim)).support →
      log2.length ≤ sim.log2.length + (rem + 2) * T
  | rem, wlog, st, sim, log2, hm => by
    rw [saltedPEKSSimLoop, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨resp, sim'⟩, h1, h2⟩ := hm
    have hl1 := runState_simOracle_log2_le g a H0 α v1 f2 y idx1 (hB _) sim resp sim' h1
    cases resp with
    | guess _ =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at h2
      rw [h2]
      nlinarith
    | challenge req stStar =>
      by_cases hok : wlog.all (fun w => !forbid req w)
      · simp only [hok, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h2
        obtain ⟨tagStar, _, h3⟩ := h2
        have hl2 := saltedPEKSSimPostLoop_log2_le g pk forbid a H0 α v1 f2 y idx1 hB req rem
          _ sim' log2 h3
        linarith
      · simp only [hok, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
          PMF.mem_support_pure_iff, Option.some.injEq] at h2
        rw [h2]
        nlinarith
    | trapdoor w st' =>
      cases rem with
      | zero =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at h2
        rw [h2]
        nlinarith
      | succ rem' =>
        by_cases hpl : sim'.planted = some w
        · simp [hpl, ProbComp.eval_pure] at h2
        · simp only [hpl, ↓reduceIte] at h2
          have hl2 := saltedPEKSSimLoop_log2_le g pk u forbid a H0 α v1 f2 y idx1 hB rem'
            (w :: wlog) _ ⟨if w ∈ sim'.seen then sim'.seen else w :: sim'.seen, sim'.roCount,
              sim'.planted, sim'.log2⟩ log2 h2
          dsimp only at hl2
          linarith

end SimLogBounds

section Extraction

variable {F W Gₜ : Type}

/-- Unqueried cache coordinates remain uniformly distributed under `RandomOracle.complete`. -/
public theorem complete_map_eval_of_none [Fintype F] [Nonempty F] [Fintype W]
    (cache : Cache (fun _ : W => F)) (w : W) (hw : cache w = none) :
    (complete (fun _ : W => PMF.uniformOfFintype F) cache).map (fun α => α w) =
      PMF.uniformOfFintype F := by
  classical
  let d : W → PMF F := fun _ => PMF.uniformOfFintype F
  have hac := congrArg (PMF.map Prod.fst) (answer_complete d cache w)
  rw [answer, hw] at hac
  simp only [PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def] at hac
  have hconst (v : F) : (complete d (Function.update cache w (some v))).map (fun _ => v) =
      PMF.pure v := PMF.map_const _ v
  simp_rw [hconst] at hac
  simpa only [PMF.bind_pure] using hac.symm

/-- Uniform `idx2 : Fin N` extraction from a list `log2` of length `<= N`. -/
public theorem log2_extract_le [DecidableEq Gₜ] {N : ℕ} (hN : 0 < N) (tStar : Gₜ)
    (μ : PMF (Option (List Gₜ)))
    (hlen : ∀ log2, some log2 ∈ μ.support → log2.length ≤ N) :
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
      ((μ.map fun out => match out with | none => false | some log2 => decide (tStar ∈ log2))
        true) ≤
      (N : ℝ≥0∞) * (((PMF.uniformOfFintype (Fin N)).bind fun idx2 =>
        μ.map fun out => match out with
          | none => false
          | some log2 => match log2[idx2.val]? with
            | none => false
            | some t => decide (t = tStar)) true) := by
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
          have hterm : (PMF.uniformOfFintype (Fin N)) j0 *
              PMF.pure (match log2[j0.val]? with | none => false | some t => decide (t = tStar))
                true = (N : ℝ≥0∞)⁻¹ := by
            simp [j0, PMF.uniformOfFintype_apply, List.getElem?_eq_getElem hj, hget]
          have hge : (N : ℝ≥0∞)⁻¹ ≤ ((PMF.uniformOfFintype (Fin N)).bind fun idx2 =>
              PMF.pure (match log2[idx2.val]? with | none => false | some t => decide (t = tStar)))
                true := by
            rw [PMF.bind_apply, tsum_fintype]
            refine hterm ▸ Finset.single_le_sum (f := fun b : Fin N =>
              (PMF.uniformOfFintype (Fin N)) b * PMF.pure (match log2[b.val]? with
                | none => false | some t => decide (t = tStar)) true)
              (fun _ _ => zero_le) (Finset.mem_univ j0)
          have hmul := mul_le_mul_of_nonneg_left hge (zero_le : (0 : ℝ≥0∞) ≤ N)
          rw [ENNReal.mul_inv_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N)] at hmul
          simpa only [decide_eq_true ht, PMF.pure_apply_self] using hmul
        · simp [ht]
    · have h0 : μ out = 0 := by simpa [PMF.mem_support_iff] using hm
      simp [h0]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
    (PMF.apply_ne_top _ _)) henn
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using hr

end Extraction

end Cslib.Crypto.AIROM.SaltedPEKS
