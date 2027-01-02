/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Defs
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.OutSlice
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunLog
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Positivity

/-!
# Concrete `BF-ROM` Pseudorandomness Reduction to Evaluation-Hitting for Salted Threshold OPRFs

Proves the unconditional concrete `(P, T)`-`BF-ROM` adaptive pseudorandomness reduction for the
salted `t`-out-of-`n` threshold OPRF defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Defs`: against any `P`-bit-fixing oracle
`O` and any adaptive `q`-partial-evaluation-query adversary `B` (making pre- and post-challenge
queries on `x != xStar` with static corrupt coalition `I`),

`Adv_BFROM(Real, Ideal) <= P / |Salt| + Pr[Hit]`,

where `Hit` (`saltedThreshOPRFHitExperiment`) is the probability that `B` submits a fresh challenge
`xStar` and queries `(a, .hashOut xStar (sk * H_in(a, xStar)))` during the ideal execution.

All bounds hold at every boundary `P = 0`, `q = 0`, `T = 0`, and `|Salt| = 1`. In particular, any
`0`-RO-query online adversary (`T = 0`) has zero hitting probability even with arbitrarily many
adaptive partial-evaluation queries `q`, yielding `Adv_BFROM(Real, Ideal) <= P / |Salt|`.

**Scope disclosure:** For `T >= 1`, `bfrom_saltedThreshOPRF_hit_le` is conditioned on the
target-hitting probability `Pr[Hit]`; the resulting conditional CDH / `AI-ROM` / pure-ROM /
asymptotic bounds are intermediate reduction steps without an adversary efficiency class, and
standalone computational CDH hardness is tracked separately in `#25914`.

## Main results

* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.bfrom_saltedThreshOPRF_hit_le`: concrete `(P, T)`-`BF-ROM`
  bound `P / |Salt| + Pr[Hit]`.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.succProbability_saltedThreshOPRFHit_zero_queries`:
  zero-RO-query hitting probability is identically `0` for every `q : Nat`.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.bfrom_saltedThreshOPRF_zero_le`: unconditional `T = 0`
  `BF-ROM` bound `P / |Salt|`.
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdOPRF

open Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

private theorem noHashOut_append_hashIn {Salt X G Out : Type}
    {l : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)}
    (hl : ∀ entry ∈ l, ∀ a' x' N', entry.1 ≠ (a', OPRFORequest.hashOut x' N'))
    (a : Salt) (x : X) (rep : OPRFOReply G Out) :
    ∀ entry ∈ l ++ [((a, OPRFORequest.hashIn x), rep)],
      ∀ a' x' N', entry.1 ≠ (a', OPRFORequest.hashOut x' N') := fun entry h a' x' N' =>
  (List.mem_append.mp h).elim (fun h1 => hl entry h1 a' x' N') fun h2 => by
    simp only [List.mem_singleton] at h2
    simp [h2]

section MainBFROM

variable {F Party G Salt X Out State : Type}
  [Field F] [Fintype F] [DecidableEq F] [Fintype Party]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out]

private noncomputable def oprfHitRun
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (q : ℕ)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) : Game :=
  ProbComp.eval (((simulateState logHandler
    (saltedThreshOPRFTrackLoop params I g false sk r a B q [] none)).run []).run
      fun d => pure (H d)) >>= fun ⟨⟨_, chal⟩, log⟩ =>
    match chal with
    | none => PMF.pure false
    | some xStar => PMF.pure (log.any fun entry =>
        decide (entry.1 = (a, OPRFORequest.hashOut xStar (sk • hashIn H a xStar))))

omit [Fintype F] [DecidableEq F] [Nonempty Salt] in
private theorem adv_unfixed_salt_le {P : ℕ}
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (q : ℕ)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (hfree : ∀ p : X × G, (a, OPRFORequest.hashOut p.1 p.2) ∉ O.fixed) :
    (Game.advantage
      (O.toPMF.bind fun H => ProbComp.eval
        ((Prod.fst <$> saltedThreshOPRFTrackLoop params I g true sk r a B q [] none).run
          fun d => pure (H d)))
      (O.toPMF.bind fun H => ProbComp.eval
        ((Prod.fst <$> saltedThreshOPRFTrackLoop params I g false sk r a B q [] none).run
          fun d => pure (H d))) : ℝ) ≤
      (Game.succProbability (O.toPMF.bind (oprfHitRun params I g q B sk r a)) : ℝ) := by
  have hhit_eq (H₀) (f) :
      Pr[(hitOutSliceLoop params I g sk r a H₀ B q [] [] none).run fun p => pure (f p)] =
        (oprfHitRun params I g q B sk r a (plantOutSlice a H₀ f) true).toReal :=
    congrArg (fun ν : Game => (ν true).toReal) <| by
      rw [oprfHitRun, run_hitOutSliceLoop_eq_runState params I g sk r a H₀ f B q [] none [] []
        (by simp), ProbComp.eval_bind, run_simulateState]
      refine congrArg (PMF.bind _) (funext fun ⟨⟨_, chal⟩, _⟩ => ?_)
      cases chal with
      | none => simp [ProbComp.eval_pure]
      | some xStar =>
        simp only [hashIn, plantOutSlice, ProbComp.eval_pure]
        rfl
  simp only [Game.coe_advantage, Game.coe_succProbability, Probability.PMF.bind_apply_toReal]
  have hrw (b : Bool) := sum_toReal_plantOutSlice_eq O a hfree fun H =>
    Pr[(Prod.fst <$> saltedThreshOPRFTrackLoop params I g b sk r a B q [] none).run
      fun d => pure (H d)]
  rw [hrw true, hrw false,
    sum_toReal_plantOutSlice_eq O a hfree fun H => (oprfHitRun params I g q B sk r a H true).toReal,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H₀ _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (by
    classical
    simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
      run_simulate_outSliceHandler, hhit_eq] using
      abs_cylinderAcc_oprfLoop_sub_le params I g sk r a H₀ B q [] none ∅
        (fun _ => ⟨0, Classical.choice ‹Nonempty Out›⟩) []
        (fun _ hm => absurd hm (Finset.notMem_empty _))) ENNReal.toReal_nonneg

private theorem bind_comm_triple_pmf {α β γ δ ε : Type} (μ : PMF α) (ν₁ : PMF β) (ν₂ : PMF γ)
    (ν₃ : PMF δ) (k : α → β → γ → δ → PMF ε) :
    (μ.bind fun h => ν₁.bind fun a => ν₂.bind fun b => ν₃.bind fun c => k h a b c) =
      (ν₁.bind fun a => ν₂.bind fun b => ν₃.bind fun c => PMF.pure (a, b, c)).bind
        fun ⟨a, b, c⟩ => μ.bind fun h => k h a b c := by
  simp only [PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind ν₁) (funext fun _ => ?_)
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind ν₂) (funext fun _ => PMF.bind_comm ..)

omit [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out] in
private theorem bad_salts_mass_le {P : ℕ}
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P) :
    (((Probability.PMF.uniformOfFintype Salt).bind fun a =>
        PMF.pure (decide (a ∈ O.fixed.image Prod.fst))) true).toReal ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
  rw [PMF.bind_apply, tsum_fintype]
  simp only [Probability.PMF.uniformOfFintype_apply, PMF.pure_apply, eq_comm (a := true),
    decide_eq_true_eq, mul_comm ((Fintype.card Salt : ℝ≥0∞)⁻¹), ← Finset.sum_mul,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le) (by positivity)

/-- **BF-ROM Salted Threshold OPRF Adaptive Pseudorandomness Bound (Evaluation-Hitting Form).**
Supports both pre-challenge and post-challenge honest partial-evaluation queries on `x != xStar`
with static corrupt coalition `I`, holding unconditionally at all boundaries `P = 0`, `q = 0`,
`T = 0`, and `|Salt| = 1`. -/
public theorem bfrom_saltedThreshOPRF_hit_le {P q : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    (Game.advantage (bfromGame O (saltedThreshOPRFRealExperiment params I g q) B)
      (bfromGame O (saltedThreshOPRFIdealExperiment params I g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability
          (bfromGame O (saltedThreshOPRFHitExperiment params I g q) B) : ℝ) := by
  let bad := O.fixed.image Prod.fst
  let μ : PMF (Fˣ × Shamir.Randomness params × Salt) :=
    (Probability.PMF.uniformOfFintype Fˣ).bind fun sk =>
      (Probability.PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r =>
        (Probability.PMF.uniformOfFintype Salt).bind fun a => PMF.pure (sk, r, a)
  let expAt (b : Bool) : Fˣ × Shamir.Randomness params × Salt → Game := fun ⟨sk, r, a⟩ =>
    O.toPMF.bind fun H => ProbComp.eval ((Prod.fst <$>
      saltedThreshOPRFTrackLoop params I g b (sk : F) r a B q [] none).run fun d => pure (H d))
  let hitAt : Fˣ × Shamir.Randomness params × Salt → Game :=
    fun ⟨sk, r, a⟩ => O.toPMF.bind (oprfHitRun params I g q B (sk : F) r a)
  have hpt : ∀ p : Fˣ × Shamir.Randomness params × Salt,
      (Game.advantage (expAt true p) (expAt false p) : ℝ≥0∞) ≤
        PMF.pure (decide (p.2.2 ∈ bad)) true + hitAt p true := by
    rintro ⟨sk, r, a⟩
    by_cases hp : a ∈ bad
    · simpa only [hp, decide_true, PMF.pure_apply_self] using
        (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans le_self_add
    · simpa only [hp, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add] using
        (ENNReal.toReal_le_toReal ENNReal.coe_ne_top (PMF.apply_ne_top _ _)).mp
          (by simpa only [ENNReal.coe_toReal, Game.coe_succProbability] using
            adv_unfixed_salt_le O params I g q B (sk : F) r a fun x hx =>
              hp (Finset.mem_image.mpr ⟨(a, OPRFORequest.hashOut x.1 x.2), hx, rfl⟩))
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
    ((Game.coe_advantage_bind_le_tsum μ (expAt true) (expAt false)).trans <|
      (tsum_le_tsum fun p => (mul_le_mul_of_nonneg_left (hpt p) zero_le).trans_eq
        (mul_add ..)).trans (by rw [tsum_add, ← PMF.bind_apply, ← PMF.bind_apply]))
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.coe_toReal] at hr
  have hbad : (μ.bind fun p => PMF.pure (decide (p.2.2 ∈ bad))) true =
      ((Probability.PMF.uniformOfFintype Salt).bind fun a => PMF.pure (decide (a ∈ bad))) true := by
    simp only [μ, PMF.bind_bind, PMF.pure_bind]
    exact Probability.PMF.bind_apply_of_forall _ fun _ =>
      Probability.PMF.bind_apply_of_forall _ fun _ => rfl
  have hexp (b : Bool) : (O.toPMF.bind fun H => ProbComp.eval
      ((do
        let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
        let r ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        Prod.fst <$> saltedThreshOPRFTrackLoop params I g b (sk : F) r a B q [] none).run
          fun d => pure (H d))) = μ.bind (expAt b) := by
    simpa only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform] using
      bind_comm_triple_pmf O.toPMF _ _ _ _
  rw [show bfromGame O (saltedThreshOPRFRealExperiment params I g q) B = μ.bind (expAt true) from
      hexp true,
    show bfromGame O (saltedThreshOPRFIdealExperiment params I g q) B = μ.bind (expAt false) from
      hexp false,
    show bfromGame O (saltedThreshOPRFHitExperiment params I g q) B = μ.bind hitAt by
      simp only [bfromGame, evalAgainstOracle, saltedThreshOPRFHitExperiment, run_bind, run_sample,
        ProbComp.eval_bind, ProbComp.eval_uniform]
      rw [bind_comm_triple_pmf O.toPMF]
      refine congrArg (PMF.bind μ) (funext fun ⟨sk, r, a⟩ => congrArg (PMF.bind O.toPMF)
        (funext fun H => congrArg (PMF.bind _) (funext fun ⟨⟨_, chal⟩, _⟩ => by
          cases chal with
          | none => simp [run_pure, ProbComp.eval_pure]
          | some _ =>
            simp only [hashIn]
            congr 2))),
    Game.coe_succProbability]
  exact hr.trans (add_le_add (hbad ▸ bad_salts_mass_le O) le_rfl)

private theorem runState_log_eq_of_zero {Q R α : Type} (H : Q → R)
    {p : ProbOracleComp (fun _ : Q => R) α} (hp : p.IsQueryBounded 0)
    (l : List (Q × R)) {z : α × List (Q × R)}
    (hz : z ∈ (ProbComp.eval ((p.runState fun q m => pure (H q, m ++ [(q, H q)])).run l)).support) :
    z.2 = l := by
  change z ∈ (ProbComp.eval ((p.runState fun q m =>
    (fun r => (r, m ++ [(q, r)])) <$> pure (H q)).run l)).support at hz
  rw [runState_log_append, ProbComp.eval_map, PMF.mem_support_map_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hp.length_runLog_le _ w hw))
  simp [hnil]

omit [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt]
  [DecidableEq Salt] [Fintype X] [Fintype Out] [Nonempty Out] in
private theorem runState_postLoop_no_hashOut
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded 0) (xStar : X)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) :
    ∀ (rem : ℕ) (st : Option (State × (G ⊕ Out)))
      (l : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out))
      (z : Bool × List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)),
      (∀ entry ∈ l, ∀ a' x' N', entry.1 ≠ (a', OPRFORequest.hashOut x' N')) →
      z ∈ (ProbComp.eval (((saltedThreshOPRFPostLoop params I g sk r a B xStar rem st).runState
        fun d m => pure (H d, m ++ [(d, H d)])).run l)).support →
      ∀ entry ∈ z.2, ∀ a' x' N', entry.1 ≠ (a', OPRFORequest.hashOut x' N')
  | rem, st, l, z, hl, hz => by
    rw [saltedThreshOPRFPostLoop_eq, runState_bind, StateT.run_bind, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hz
    obtain ⟨w, hw, hzw⟩ := hz
    have hwl : w.2 = l := runState_log_eq_of_zero H (hB _) l hw
    have hpure (v : Bool)
        (h : z ∈ (ProbComp.eval (((pure v : ProbOracleComp _ Bool).runState
          fun d m => pure (H d, m ++ [(d, H d)])).run w.2)).support) := by
      simp only [runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at h
      exact (Prod.mk.inj h).2 ▸ hwl ▸ hl
    cases hresp : w.1 with
    | guess b => exact hpure b (by simpa [hresp] using hzw)
    | challenge _ _ => exact hpure false (by simpa [hresp] using hzw)
    | eval server x blind st' =>
      cases rem with
      | zero => exact hpure false (by simpa [hresp] using hzw)
      | succ rem' =>
        by_cases hx : x = xStar
        · exact hpure false (by simpa [hresp, hx] using hzw)
        · simp only [hresp, hx, ↓reduceIte, runState_bind, runState_query, StateT.run] at hzw
          exact runState_postLoop_no_hashOut params I g sk r a hB xStar H rem' _ _ z
            (noHashOut_append_hashIn (hwl ▸ hl) a x (H (a, .hashIn x))) hzw

omit [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt]
  [DecidableEq Salt] [Fintype X] in
private theorem runState_trackLoop_no_hashOut
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (sk : F) (r : Shamir.Randomness params) (a : Salt)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded 0)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) :
    ∀ (rem : ℕ) (evalLog : List X) (st : Option (State × (G ⊕ Out)))
      (l : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out))
      (z : (Bool × Option X) × List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)),
      (∀ entry ∈ l, ∀ a' x' N', entry.1 ≠ (a', OPRFORequest.hashOut x' N')) →
      z ∈ (ProbComp.eval (((saltedThreshOPRFTrackLoop params I g false sk r a B rem evalLog
        st).runState fun d m => pure (H d, m ++ [(d, H d)])).run l)).support →
      ∀ entry ∈ z.2, ∀ a' x' N', entry.1 ≠ (a', OPRFORequest.hashOut x' N')
  | rem, evalLog, st, l, z, hl, hz => by
    rw [saltedThreshOPRFTrackLoop_eq, runState_bind, StateT.run_bind, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hz
    obtain ⟨w, hw, hzw⟩ := hz
    have hwl : w.2 = l := runState_log_eq_of_zero H (hB _) l hw
    have hpure (v : Bool × Option X)
        (h : z ∈ (ProbComp.eval (((pure v : ProbOracleComp _ _).runState
          fun d m => pure (H d, m ++ [(d, H d)])).run w.2)).support) := by
      simp only [runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at h
      exact (Prod.mk.inj h).2 ▸ hwl ▸ hl
    dsimp only [oprfTrackBody] at hzw
    cases hresp : w.1 with
    | guess b => exact hpure (b, none) (by simpa [hresp] using hzw)
    | challenge xStar stStar =>
      by_cases hm : xStar ∈ evalLog
      · exact hpure (false, none) (by simpa [hresp, hm] using hzw)
      · simp only [hresp, hm, ↓reduceIte, Bool.false_eq_true, runState_bind, runState_sample,
          StateT.run_bind, StateT.run_lift, runState_pure, StateT.run_pure, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure,
          Set.mem_singleton_iff] at hzw
        obtain ⟨_, ⟨_, -, rfl⟩, u, hu, hzu⟩ := hzw
        rw [(Prod.mk.inj hzu).2]
        exact runState_postLoop_no_hashOut params I g sk r a hB xStar H rem _ w.2 u (hwl ▸ hl) hu
    | eval server x blind st' =>
      cases rem with
      | zero => exact hpure (false, none) (by simpa [hresp] using hzw)
      | succ rem' =>
        simp only [hresp, runState_bind, runState_query, StateT.run] at hzw
        exact runState_trackLoop_no_hashOut params I g sk r a hB H rem' (x :: evalLog) _ _ z
          (noHashOut_append_hashIn (hwl ▸ hl) a x (H (a, .hashIn x))) hzw

/-- Any `0`-RO-query online adversary has zero hitting probability in
`saltedThreshOPRFHitExperiment`, even with arbitrarily many adaptive pre- and post-challenge
partial-evaluation queries `q`. -/
public theorem succProbability_saltedThreshOPRFHit_zero_queries {P q : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (saltedThreshOPRFHitExperiment params I g q) B) = 0 := by
  have hgame : bfromGame O (saltedThreshOPRFHitExperiment params I g q) B = PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedThreshOPRFHitExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support O.toPMF _ (fun _ => PMF.pure false) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun sk _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun r _ =>
          (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ =>
            ?_).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
          (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun ⟨⟨b, chal⟩, log⟩ hz => ?_).trans (PMF.bind_const _ _)
    cases chal with
    | none => simp [run_pure, ProbComp.eval_pure]
    | some xStar =>
      simp only [run_bind, run_query, run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind]
      rw [run_simulateState] at hz
      have hno := runState_trackLoop_no_hashOut params I g (sk : F) r a hB H q [] none []
        ((b, some xStar), log) (by simp) hz
      let target : SaltedThreshOPRFDomain Salt X G :=
        (a, OPRFORequest.hashOut xStar ((sk : F) • (H (a, .hashIn xStar)).groupElem))
      have hfalse : (log.any fun entry => decide (entry.1 = target)) = false :=
        List.any_eq_false.mpr fun entry hentry h =>
          hno entry hentry a xStar ((sk : F) • (H (a, .hashIn xStar)).groupElem)
            (of_decide_eq_true h)
      rw [hfalse]
  simp [hgame, Game.succProbability]

/-- **Unconditional `T = 0` BF-ROM Salted Threshold OPRF Pseudorandomness Bound.** Any `0`-RO-query
adaptive `q`-partial-evaluation-query adversary has distinguishing advantage at most `P / |Salt|`
against any `P`-bit-fixing oracle `O`. -/
public theorem bfrom_saltedThreshOPRF_zero_le {P q : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (saltedThreshOPRFRealExperiment params I g q) B)
      (bfromGame O (saltedThreshOPRFIdealExperiment params I g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
  have h := bfrom_saltedThreshOPRF_hit_le (q := q) params I g O B
  rw [succProbability_saltedThreshOPRFHit_zero_queries params I g O hB] at h
  simpa using h

end MainBFROM

end Cslib.Crypto.AIROM.SaltedThresholdOPRF
