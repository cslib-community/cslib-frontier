/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Reductions
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.ForgeProof
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.TwoChan
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Positivity

/-!
# Adaptive Unforgeability of Salted Traceable Ring Signatures in `BF-ROM` and `AI-ROM`

This module proves concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` adaptive `qSign`-signing-query
`EUF-CMA` unforgeability reduction steps for the salted Fujisaki-Suzuki traceable ring signature,
together with an unconditional zero-query key-only bound (`bfrom_saltedTrsForge_zero_le`):

* `saltedTrsForgeDLogGame`: transparently exposed (`@[expose]`) trapdoor-free single-key forking
  discrete-logarithm game over the shared `Reductions` body `forgeDLogOfSalt`, receiving
  only `pkStar = xStar * g` (never `xStar`), re-randomizing the ring as `ring j = pkStar + r j * g`,
  programming `H_1(a, tag) = h1 tag * g`, simulating all `qSign` signing queries via special-HVZK
  without secret keys, forking the `H_3` challenge oracle, and extracting `x_k - r k` via
  2-special soundness (`saltedTrs_specialSoundness`).
* `bfrom_saltedTrsForge_zero_le`: unconditional `P / |Salt| + 1 / q` bound for `qSign = 0, T = 0`
  (used in `Separation.lean`).
* `bfrom_saltedTrsForge_le`: for cyclic prime-order `(G, g)` (`Bijective (w => w * g)`), `n < q`,
  `Pr[bfromGame O (saltedTrsForgeExperiment q n g qSign) B] <=`
  `  P / |Salt| + (qSign * (qSign + Qro) + (Qro + 1)) / q +`
  `  sqrt ((Qro + 1) * Pr[saltedTrsForgeDLogGame q n g qSign T O B])`,
  where `Qro = (qSign + 1) * T`.
* `airom_saltedTrsForge_le_of_dlog_le`, `airom_saltedTrsForge_le_two_of_dlog_le`,
  `airom_saltedTrsForge_zero_le_of_dlog_le`, `negligible_airom_saltedTrsForge_of_dlog_le`: concrete
  `(S, T)`-`AI-ROM` reduction steps (`1 <= P`, `0 < slack`), junk-free `S = 0` pure-ROM corollary,
  and sharp `Filter.Eventually` `Negligible` lift at the single balanced budget
  `trsSearchBudget (S k) ((qSign k + 1) * (T k + 3)) k`.

## Scope disclosure (intermediate reduction steps)

These conditional `AI-ROM` and asymptotic bounds are reduction steps, not standalone computational
discrete-logarithm security theorems: `AIROMAdversary` is computationally unbounded (query-bounded
only, without an adversary efficiency class or reduction efficiency certificate), and each
conditional theorem assumes a uniform bound directly on the proof-built `saltedTrsForgeDLogGame`.
Standalone computational DLog security for salted TRS in `AI-ROM` remains open (tracked in #25914).
Moreover, for general `T >= 1` online adversaries, a non-trivial `hDLog` bound requires `P < q`
(when `P >= q`, a bit-fixing oracle `O` can encode a discrete-log table on an auxiliary salt).
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Trapdoor-Free Forking DLog Game -/

/-- Transparently exposed (`@[expose]`), trapdoor-free single-key forking DLog game for adaptive
`EUF-CMA` salted TRS over the shared `Reductions` body `forgeDLogOfSalt`. Samples a fresh
`xStar <- ZMod q`, passes only `pkStar = xStar * g` to the reduction, re-randomizes the ring as
`ring j = pkStar + r j * g`, programs `H_1(a, tag) = h1 tag * g`, simulates up to `qSign` signing
queries via special-HVZK, forks the `H_3` challenge oracle, and accepts iff the extracted scalar
equals `xStar`. Returns `PMF.pure false` when `Issue` or `M` is empty. Carries no adversary or
extractor efficiency certificate; bounding it directly is a reduction step (#25914). -/
@[expose] public noncomputable def saltedTrsForgeDLogGame {Salt Issue M G State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Issue] [DecidableEq Issue]
    [Fintype M] [DecidableEq M] [AddCommGroup G] [Fintype G] [DecidableEq G] {P : ℕ}
    (q n : ℕ) [Module (ZMod q) G] [Fact q.Prime] (g : G) (qSign T : ℕ)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSForgeOnline Salt Issue M G State q n) : Game :=
  letI := Classical.propDecidable (Nonempty Issue ∧ Nonempty M)
  if hIM : Nonempty Issue ∧ Nonempty M then
    (PMF.uniformOfFintype Salt).bind
      (forgeDLogOfSalt (Classical.choice hIM.1) (Classical.choice hIM.2) g qSign T O B)
  else PMF.pure false

/-! ### Unconditional Zero-Query Key-Only Bound (`qSign = 0, T = 0`) -/

section ZeroQuery

variable {Salt Issue M G State : Type} {q n : ℕ}
  [DecidableEq Salt] [Fintype Issue] [Fintype M] [AddCommGroup G] [Fintype G]
  [Module (ZMod q) G] [Fact q.Prime]

private theorem verify_zero_query_le [DecidableEq Issue] [DecidableEq M] [DecidableEq G]
    {g : G} (a : Salt) (tag : SaltedTRSTag Issue G n)
    (m : M) (sig : SaltedTRSSig G q n)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) :
    Pr[(uniformOracle (SaltedTRSChalQuery Issue M G n) (ZMod q)).bind fun f₂ =>
      PMF.pure (saltedTrsVerify g (plantChal a H₀ f₁ f₂) a tag m sig)] ≤ 1 / (q : ℝ) := by
  let ch : SaltedTRSChalQuery Issue M G n :=
    ⟨tag, m, sig.a1, trsCommitG g tag sig,
      trsCommitH (trsTagBase H₀ a tag) (trsMsgBase H₀ a tag m) sig⟩
  let target : ZMod q := ∑ i : Fin n, sig.chal i
  have heq : (fun f₂ => PMF.pure (saltedTrsVerify g (plantChal a H₀ f₁ f₂) a tag m sig)) =
      PMF.pure ∘ fun f₂ => decide (f₂ ch = target) := by
    funext f₂
    simp only [Function.comp_def, saltedTrsVerify, trsTagBase, trsMsgBase, trsChal, plantChal,
      ↓reduceIte, ch, target]
    exact congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl)
  rw [heq, PMF.bind_pure_comp,
    show (fun f₂ : SaltedTRSChalQuery Issue M G n → ZMod q => decide (f₂ ch = target)) =
      (fun c => decide (c = target)) ∘ (fun f₂ => f₂ ch) from rfl, ← PMF.map_comp,
    uniformOracle, Probability.PMF.uniformOfFintype_pi_map_eval]
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, ZMod.card]
  rw [tsum_eq_single target fun c hc => by simp [hc]]
  simp [one_div]

private theorem run_eq_of_isQueryBounded_zero {D R α : Type} :
    ∀ {p : ProbOracleComp (fun _ : D => R) α} {k : ℕ}, p.IsQueryBounded k → k = 0 →
      ∀ H₁ H₂ : D → R, p.run (fun d => pure (H₁ d)) = p.run (fun d => pure (H₂ d))
  | _, _, .pure _ _, _, _, _ => rfl
  | _, _, .liftBind (.inl m) cont _ hcont, hk, H₁, H₂ => by
    simp only [Sum.elim_inl, Nat.add_zero] at hk
    have hbind : (OracleComp.query (Sum.inl m) >>= cont : ProbOracleComp (fun _ : D => R) α) =
        ProbOracleComp.sample (ProbComp.unifFin m) >>= cont := rfl
    rw [hbind, run_bind, run_bind]
    exact congrArg _ (funext fun i => run_eq_of_isQueryBounded_zero (hcont i) hk H₁ H₂)
  | _, _, .liftBind (.inr _) _ _ _, hk, _, _ => by
    simp only [Sum.elim_inr] at hk
    omega

/-- **Unconditional zero-query key-only unforgeability (`qSign = 0, T = 0`).** Every zero-query
online adversary forges against any `P`-bit-fixing oracle with probability at most
`P / |Salt| + 1 / q`. -/
public theorem bfrom_saltedTrsForge_zero_le [Fintype Salt] [Nonempty Salt]
    [DecidableEq Issue] [DecidableEq M] [DecidableEq G] {P : ℕ} (g : G)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSForgeOnline Salt Issue M G State q n) (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (saltedTrsForgeExperiment q n g 0) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (q : ℝ) := by
  rw [Game.coe_succProbability, bfromGame, saltedTrsForgeExperiment]
  refine bfrom_trs_search_le O _ (by positivity) fun a ha => ?_
  rw [evalAgainstOracle, bind_resample_chal O ha, Probability.PMF.bind_apply_toReal]
  refine Probability.PMF.sum_mul_le _ _ _ fun H₀ => ?_
  rw [Probability.PMF.bind_apply_toReal]
  refine Probability.PMF.sum_mul_le _ _ _ fun f₁ => ?_
  let f₀ : SaltedTRSChalQuery Issue M G n → ZMod q := fun _ => 0
  have hrun (f₂ : SaltedTRSChalQuery Issue M G n → ZMod q) :
      ProbComp.eval ((saltedTrsForgeBody g 0 B a).run fun d => pure (plantChal a H₀ f₁ f₂ d)) =
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun sk =>
          (ProbComp.eval ((B ⟨a, fun j => sk j • g, none⟩).run
            fun d => pure (plantChal a H₀ f₁ f₀ d))).bind fun
              | .sign _ _ _ _ => PMF.pure false
              | .forge issue m sig =>
                PMF.pure (saltedTrsVerify g (plantChal a H₀ f₁ f₂) a
                  ⟨issue, fun j => sk j • g⟩ m sig) := by
    simp only [saltedTrsForgeBody, saltedTrsForgeLoop, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine congrArg _ (funext fun sk => ?_)
    rw [run_eq_of_isQueryBounded_zero (hB _) rfl (plantChal a H₀ f₁ f₂) (plantChal a H₀ f₁ f₀)]
    refine congrArg _ (funext fun act => ?_)
    cases act <;> simp [run_saltedTrsVerifyComp, ProbComp.eval_pure]
  simp_rw [hrun]
  rw [PMF.bind_comm, Probability.PMF.bind_apply_toReal]
  refine Probability.PMF.sum_mul_le _ _ _ fun sk => ?_
  rw [PMF.bind_comm]
  simpa only [zero_mul, Real.sqrt_zero, add_zero] using
    Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ (fun _ => PMF.pure true) true true le_rfl
      (c := 1 / (q : ℝ)) fun act _ => by
        rw [zero_mul, Real.sqrt_zero, add_zero]
        cases act with
        | sign => simp [PMF.bind_const]
        | forge issue m sig => exact verify_zero_query_le a ⟨issue, fun j => sk j • g⟩ m sig H₀ f₁

end ZeroQuery

/-! ### Public Adaptive `BF-ROM`, `AI-ROM`, and Asymptotic Theorems -/

section AdaptiveBounds

variable {Salt Issue M G State : Type} {q n : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Issue] [DecidableEq Issue] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

/-- **Concrete `(P, T)`-`BF-ROM` adaptive unforgeability reduction step.** For cyclic prime-order
`(G, g)` (`Bijective (w => w * g)`), `n < q`, any `T`-query online adversary making at most `qSign`
adaptive signing queries succeeds with probability at most
`P / |Salt| + (qSign * (qSign + Qro) + (Qro + 1)) / q + sqrt ((Qro + 1) * Pr[DLog])`
where `Qro = (qSign + 1) * T`. -/
public theorem bfrom_saltedTrsForge_le {P qSign T : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSForgeOnline Salt Issue M G State q n) (hB : ∀ c, (B c).IsQueryBounded T) :
    let Qro := (qSign + 1) * T
    (Game.succProbability (bfromGame O (saltedTrsForgeExperiment q n g qSign) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ((qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) / (q : ℝ) +
        Real.sqrt (((Qro + 1 : ℕ) : ℝ) *
          (Game.succProbability (saltedTrsForgeDLogGame q n g qSign T O B) : ℝ)) := by
  intro Qro
  by_cases hIM : Nonempty Issue ∧ Nonempty M
  · let i₀ := Classical.choice hIM.1
    let m₀ := Classical.choice hIM.2
    rw [Game.coe_succProbability, Game.coe_succProbability, bfromGame, saltedTrsForgeExperiment,
      saltedTrsForgeDLogGame]
    simp only [hIM]
    refine bfrom_trs_search_sqrt_le O _ (forgeDLogOfSalt i₀ m₀ g qSign T O B)
      (by positivity) (by positivity) fun a ha => ?_
    simp only [evalAgainstOracle, saltedTrsForgeBody, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, forgeDLogOfSalt]
    rw [PMF.bind_comm, bind_uniform_sk_shift]
    refine Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun xStar _ =>
      Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun r _ => ?_
    rw [bind_resample_tag_chal hg O ha]
    exact Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun H₀ _ =>
      Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun h1 _ =>
        Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun h1s _ =>
          Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun f₁ _ =>
            forge_pointwise_le i₀ m₀ hnq hg qSign T B hB a xStar r H₀ h1 h1s f₁
  · exact eval_succProb_le_of_pure_false O _ (fun a sk =>
      saltedTrsForgeLoop g a sk B qSign [] none) rfl (by positivity) fun _ _ _ => by
        cases qSign <;> (
          simp only [saltedTrsForgeLoop, run_bind, ProbComp.eval_bind]
          exact (congrArg _ (funext fun
            | SaltedTRSForgeAction.sign i _ m _
            | SaltedTRSForgeAction.forge i m _ => False.elim (hIM ⟨⟨i⟩, ⟨m⟩⟩))).trans
            (PMF.bind_const _ _))

/-- **Concrete `(S, T)`-`AI-ROM` adaptive unforgeability reduction step** (multiplicative search
form, `1 <= P`, `0 < slack`). Conditioned on a uniform DLog bound `epsDLog` over all
`P`-bit-fixing oracles and advice strings. This is an intermediate reduction step, not a standalone
computational security theorem (#25914). -/
public theorem airom_saltedTrsForge_le_of_dlog_le {S T P qSign : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (A : SaltedTRSForgeAdversary Salt Issue M G State q n S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) {epsDLog : ℝ}
    (hDLog : ∀ (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
      (σ : BitString S),
      (Game.succProbability (saltedTrsForgeDLogGame q n g qSign T O (A.online σ)) : ℝ) ≤ epsDLog) :
    let Qro := (qSign + 1) * T
    (Game.succProbability (saltedTrsForgeGame q n g qSign A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((qSign + 1) * (T + 3) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) / (q : ℝ) +
            Real.sqrt (((Qro + 1 : ℕ) : ℝ) * epsDLog)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedTrsForgeExperiment q n g qSign)
    (fun _ hB => isQueryBounded_saltedTrsForgeExperiment g hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      refine (bfrom_saltedTrsForge_le hnq hg O (A.online σ) (hA.online_bounded σ)).trans ?_
      exact add_le_add le_rfl (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (hDLog O σ) (by positivity)))

/-- **Concrete `(S, T)`-`AI-ROM` adaptive unforgeability reduction step** (factor-2 specialization
when `(S + slack) * ((qSign + 1) * (T + 3)) <= P`). Intermediate reduction step (#25914). -/
public theorem airom_saltedTrsForge_le_two_of_dlog_le {S T P qSign : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (A : SaltedTRSForgeAdversary Salt Issue M G State q n S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((qSign + 1) * (T + 3) : ℕ) : ℝ) ≤ (P : ℝ))
    {epsDLog : ℝ}
    (hDLog : ∀ (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
      (σ : BitString S),
      (Game.succProbability (saltedTrsForgeDLogGame q n g qSign T O (A.online σ)) : ℝ) ≤ epsDLog) :
    let Qro := (qSign + 1) * T
    (Game.succProbability (saltedTrsForgeGame q n g qSign A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
          ((qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) / (q : ℝ) +
          Real.sqrt (((Qro + 1 : ℕ) : ℝ) * epsDLog)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (saltedTrsForgeExperiment q n g qSign)
    (fun _ hB => isQueryBounded_saltedTrsForgeExperiment g hB) A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      refine (bfrom_saltedTrsForge_le hnq hg O (A.online σ) (hA.online_bounded σ)).trans ?_
      exact add_le_add le_rfl (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (hDLog O σ) (by positivity)))

/-- **Pure-ROM (`S = 0`) adaptive unforgeability reduction step.** Junk-free bound without `P` or
`slack`. Intermediate reduction step (#25914). -/
public theorem airom_saltedTrsForge_zero_le_of_dlog_le {T qSign : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (A : SaltedTRSForgeAdversary Salt Issue M G State q n 0) (hA : A.IsQueryBounded T)
    {epsDLog : ℝ}
    (hDLog : ∀ O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) 0,
      (Game.succProbability (saltedTrsForgeDLogGame q n g qSign T O (A.online Fin.elim0)) : ℝ) ≤
        epsDLog) :
    let Qro := (qSign + 1) * T
    (Game.succProbability (saltedTrsForgeGame q n g qSign A) : ℝ) ≤
      ((qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) / (q : ℝ) +
        Real.sqrt (((Qro + 1 : ℕ) : ℝ) * epsDLog) := by
  let O₀ : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) 0 :=
    ⟨∅, le_rfl, fun _ => (0, 0)⟩
  rw [saltedTrsForgeGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => (0, 0)) Fin.elim0]
  have h0 := bfrom_saltedTrsForge_le (qSign := qSign) hnq hg O₀ (A.online Fin.elim0)
    (hA.online_bounded Fin.elim0)
  simp only [Nat.cast_zero, zero_div, zero_add] at h0
  exact h0.trans (add_le_add le_rfl
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hDLog O₀) (by positivity))))

private theorem forge_zero_advice_lift {s T P qSign : ℕ} (hs : s = 0) (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (A : SaltedTRSForgeAdversary Salt Issue M G State q n s) (hA : A.IsQueryBounded T)
    {b : ℝ≥0}
    (hd : ∀ (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
      (σ : BitString s),
      Game.succProbability (saltedTrsForgeDLogGame q n g qSign T O (A.online σ)) ≤ b) :
    let Qro := (qSign + 1) * T
    (Game.succProbability (saltedTrsForgeGame q n g qSign A) : ℝ) ≤
      ((qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) / (q : ℝ) +
        Real.sqrt (((Qro + 1 : ℕ) : ℝ) * (b : ℝ)) := by
  subst hs
  exact airom_saltedTrsForge_zero_le_of_dlog_le hnq hg A hA
    (succProb_zero_of_widen (fun _ => (0, 0))
      (fun O => saltedTrsForgeDLogGame q n g qSign T O (A.online Fin.elim0))
      (fun O₁ O₂ hp =>
        letI := Classical.propDecidable
        dite_congr rfl (fun _ => congrArg (PMF.bind _) (funext fun _ => by
          simp only [forgeDLogOfSalt, hp])) (fun _ => rfl))
      fun O => hd O Fin.elim0)

end AdaptiveBounds

/-- **Asymptotic `AI-ROM` adaptive unforgeability reduction step** at the single balanced budget
`P* k = trsSearchBudget (S k) ((qSign k + 1) * (T k + 3)) k`. Assumes a negligible uniform bound
`dlogBound` on `saltedTrsForgeDLogGame` against `P* k`-bit-fixing oracles. Intermediate reduction
step, not a standalone computational DLog theorem (#25914). -/
public theorem negligible_airom_saltedTrsForge_of_dlog_le
    {Salt Issue M G State : ℕ → Type} {q n S T qSign : ℕ → ℕ}
    [∀ k, Fintype (Salt k)] [∀ k, Nonempty (Salt k)] [∀ k, DecidableEq (Salt k)]
    [∀ k, Fintype (Issue k)] [∀ k, DecidableEq (Issue k)]
    [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    [∀ k, AddCommGroup (G k)] [∀ k, Fintype (G k)] [∀ k, DecidableEq (G k)]
    [∀ k, Module (ZMod (q k)) (G k)] [∀ k, Fact (q k).Prime]
    (g : ∀ k, G k) (hnq : ∀ᶠ k in Filter.atTop, n k < q k)
    (hg : ∀ᶠ k in Filter.atTop, Function.Bijective fun w : ZMod (q k) => w • g k)
    (hqSign : PolynomiallyBounded qSign) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun k => (S k : ℝ≥0) / (Fintype.card (Salt k) : ℝ≥0))
    (hq : Negligible fun k => (1 : ℝ≥0) / (q k : ℝ≥0))
    (A : ∀ k, SaltedTRSForgeAdversary (Salt k) (Issue k) (M k) (G k) (State k) (q k) (n k) (S k))
    (hA : ∀ᶠ k in Filter.atTop, (A k).IsQueryBounded (T k))
    {dlogBound : ℕ → ℝ≥0} (hdlogNeg : Negligible dlogBound)
    (hDLog : ∀ᶠ k in Filter.atTop,
      let P := trsSearchBudget (S k) ((qSign k + 1) * (T k + 3)) k
      ∀ (O : BitFixingOracle (SaltedTRSDomain (Salt k) (Issue k) (M k) (G k) (n k))
          (SaltedTRSOut (G k) (q k)) P) (σ : BitString (S k)),
        Game.succProbability (saltedTrsForgeDLogGame (q k) (n k) (g k) (qSign k) (T k) O
          ((A k).online σ)) ≤ dlogBound k) :
    Negligible fun k =>
      Game.succProbability (saltedTrsForgeGame (q k) (n k) (g k) (qSign k) (A k)) := by
  let Qro : ℕ → ℕ := fun k => (qSign k + 1) * T k
  let polyQ : ℕ → ℕ := fun k => qSign k * (qSign k + Qro k) + (Qro k + 1)
  refine negligible_trs_search_sqrt (q := q) (S := S) (T_exp := fun k => (qSign k + 1) * (T k + 3))
    (Qro := Qro) (polyQ := polyQ) (saltCard := fun k => Fintype.card (Salt k))
    (by fun_prop) (by fun_prop) (by fun_prop) hSalt hq hdlogNeg ?_ ?_
  · filter_upwards [hnq, hg, hA, hDLog] with k hnqk hgk hAk hdk hS0
    exact forge_zero_advice_lift hS0 hnqk hgk (A k) hAk hdk
  · filter_upwards [hnq, hg, hA, hDLog] with k hnqk hgk hAk hdk _
    exact airom_saltedTrsForge_le_two_of_dlog_le (qSign := qSign k)
      (P := trsSearchBudget (S k) ((qSign k + 1) * (T k + 3)) k) hnqk hgk (A k) hAk
      (slack := ((k + 1 : ℕ) : ℝ)) (by positivity) (by simp [trsSearchBudget])
      fun O σ => by exact_mod_cast hdk O σ

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
