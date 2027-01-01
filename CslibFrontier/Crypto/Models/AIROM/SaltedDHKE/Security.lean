/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDHKE.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Hashed-Diffie-Hellman Key Exchange Security in `BF-ROM` and `AI-ROM`

Concrete `BF-ROM` and `AI-ROM` session-key indistinguishability bounds for salted hashed-DH key
exchange (`K = H(a, x * g, y * g, (x * y) * g)`) from
`CslibFrontier.Crypto.Models.AIROM.SaltedDHKE.Defs`.

When `c |-> c * g` is injective on `ZMod q`, each fixed point in a `P`-bit-fixing oracle `O`
matches at most one triple `(a, x, y) in Salt x ZMod q x ZMod q`, giving the bad-tuple term
`P / (|Salt| * q ^ 2)`. On remaining triples, resampling `(a, (x * g, y * g), (x * y) * g)`
preserves `O.toPMF`, and `ProbOracleComp.identicalUntilBad_latchHandler` bounds the distinguishing
gap by `saltedDhkeHitExp`, or by `T` times `saltedDhkeCdhExp` / averaged
`Cslib.Crypto.cdhAdvantage`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedDhke_le_hit`: `P / (|Salt| * q ^ 2) + Pr[saltedDhkeHitExp]`.
* `Cslib.Crypto.AIROM.saltedDhkeHit_le_mul_cdh`: `Pr[hit] <= T * Pr[CDH]` via `saltedDhkeToCdh`.
* `Cslib.Crypto.AIROM.bfrom_saltedDhke_le_cdh`,
  `Cslib.Crypto.AIROM.bfrom_saltedDhke_le_finiteCdh`: `BF-ROM` bounds via CDH.
* `Cslib.Crypto.AIROM.airom_saltedDhke_le_hit`, `Cslib.Crypto.AIROM.airom_saltedDhke_le_cdh`,
  `Cslib.Crypto.AIROM.airom_saltedDhke_le_hit_sqrt`,
  `Cslib.Crypto.AIROM.airom_saltedDhke_le_cdh_sqrt`,
  `Cslib.Crypto.AIROM.airom_saltedDhke_le_zero_query`: linear, square-root, and zero-query
  `(S, T)`-`AI-ROM` bounds.
* `Cslib.Crypto.AIROM.negligible_airom_saltedDhke`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedDhke_of_cdh`: asymptotic `Negligible` corollaries
  without any lower-bound hypothesis on `|Salt n|`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

/-- Optimal bit-fixing parameter balancing `P / (|Salt| * q ^ 2)` and
`(S + slack) * (T + 1) / P`. -/
@[expose] public noncomputable def saltedDhkeOptP (S T saltCard q slack : ℕ) : ℕ :=
  max 1 (Nat.ceil (Real.sqrt
    (((S : ℝ) + (slack : ℝ)) * ((T + 1 : ℕ) : ℝ) * ((saltCard : ℝ) * (q : ℝ) ^ 2))))

/-! ### `BF-ROM` Reductions to DH-Hitting and CDH -/

section BFROM

variable {Salt G R : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype R] [Nonempty R]
  {q P T : ℕ} [NeZero q] [Module (ZMod q) G] (g : G)

omit [Nonempty Salt] [NeZero q] in
private theorem adv_dhke_good_tuple_le (O : BitFixingOracle (SaltedDhkeDomain Salt G) R P)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool)
    (a : Salt) (x y : ZMod q) (hfree : (a, (x • g, y • g), (x * y) • g) ∉ O.fixed) :
    (Game.advantage
      (O.toPMF.bind fun H =>
        ProbComp.eval ((B ((a, x • g, y • g), saltedDhkeKey g H a x y)).run fun p => pure (H p)))
      (O.toPMF.bind fun H => (PMF.uniformOfFintype R).bind fun k =>
        ProbComp.eval ((B ((a, x • g, y • g), k)).run fun p => pure (H p))) : ℝ≥0∞) ≤
    (O.toPMF.bind fun H => (PMF.uniformOfFintype R).bind fun k =>
      ProbComp.eval ((captureQueries (B ((a, x • g, y • g), k))).run (fun p => pure (H p)) >>=
        fun z => pure (decide ((a, (x • g, y • g), (x * y) • g) ∈ z.2)))) true := by
  let pt : SaltedDhkeDomain Salt G := (a, (x • g, y • g), (x * y) • g)
  have hreal : (O.toPMF.bind fun H =>
        ProbComp.eval ((B ((a, x • g, y • g), saltedDhkeKey g H a x y)).run fun p => pure (H p))) =
      O.toPMF.bind fun H => (PMF.uniformOfFintype R).bind fun k =>
        ProbComp.eval ((B ((a, x • g, y • g), k)).run (pure ∘ Function.update H pt k)) := by
    conv_lhs => rw [← O.toPMF_bind_update_uniform hfree]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, saltedDhkeKey]
    exact congrArg (PMF.bind _) (funext fun H => congrArg (PMF.bind _) (funext fun k =>
      congrArg (fun r => ProbComp.eval ((B ((a, x • g, y • g), r)).run _))
        (Function.update_self pt k H)))
  rw [hreal, PMF.bind_apply]
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans (tsum_le_tsum fun H =>
    mul_le_mul_of_nonneg_left ?_ zero_le)
  rw [PMF.bind_apply]
  refine (Game.coe_advantage_bind_le_tsum (PMF.uniformOfFintype R) _ _).trans (tsum_le_tsum fun k =>
    mul_le_mul_of_nonneg_left ?_ zero_le)
  have hclose := ((ProbOracleComp.identicalUntilBad_latchHandler (fun p => PMF.pure (H p))
    (fun p => PMF.pure (Function.update H pt k p)) (fun p _ => decide (p = pt)) fun p _ hp => by
      rw [Function.update_of_ne (by simpa using hp)]).closeTo_run
        (B ((a, x • g, y • g), k)) false).map Prod.fst
  rw [runWith_latchHandler_map_fst, runWith_latchHandler_map_fst, interpret_pure_eq_eval_run,
    interpret_pure_eq_eval_run, Game.closeTo_iff_coe_advantage_le, Game.advantage_comm,
    show (fun p => PMF.pure (H p)) = fun p => ProbComp.eval (pure (H p)) from rfl,
    runWith_latchHandler_eq_eval_runLog (fun p => pure (H p))] at hclose
  rw [PMF.toOuterMeasure_map_apply] at hclose
  rw [ProbComp.eval_bind, eval_captureQueries_run, PMF.bind_map]
  exact hclose.trans_eq <| ((PMF.toOuterMeasure_map_apply
    (fun z : Bool × List (SaltedDhkeDomain Salt G × R) => z.2.any fun p => decide (p.1 = pt)) _
    {true}).symm.trans (PMF.toOuterMeasure_apply_singleton _ true)).trans <|
    congrArg (fun μ : PMF Bool => μ true) (congrArg (PMF.bind _) (funext fun _ =>
      congrArg PMF.pure (Bool.eq_iff_iff.mpr (by simp [pt]))))

/-- **Tight `(P, T)`-`BF-ROM` Salted Hashed-DH Bound (DH-hitting form).** -/
public theorem bfrom_saltedDhke_le_hit (hg : Function.Injective fun c : ZMod q => c • g)
    (O : BitFixingOracle (SaltedDhkeDomain Salt G) R P)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    (Game.advantage (bfromGame O (saltedDhkeRealExp q g) B)
      (bfromGame O (saltedDhkeIdealExp q g) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (Game.succProbability (bfromGame O (saltedDhkeHitExp q g) B) : ℝ) := by
  let uT := PMF.uniformOfFintype (Salt × ZMod q × ZMod q)
  let φ : Salt × ZMod q × ZMod q → SaltedDhkeDomain Salt G :=
    fun t => (t.1, (t.2.1 • g, t.2.2 • g), (t.2.1 * t.2.2) • g)
  have hswap (F : (SaltedDhkeDomain Salt G → R) → Salt → ZMod q → ZMod q → Game) :
      (O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y => F H a x y) =
      uT.bind fun t => O.toPMF.bind fun H => F H t.1 t.2.1 t.2.2 := by
    rw [PMF.bind_comm]
    conv_rhs => simp only [uT, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind,
      PMF.bind_map, Function.comp_def]
    exact congrArg _ (funext fun _ => (PMF.bind_comm ..).trans
      (congrArg _ (funext fun _ => PMF.bind_comm ..)))
  have hbad : (Finset.univ.filter fun t => φ t ∈ O.fixed).card ≤ P := by
    rw [← Finset.card_image_of_injective _ (f := φ) fun _ _ h => by
      simp only [φ, Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext (hg h.2.1.1) (hg h.2.1.2))]
    exact (Finset.card_le_card (Finset.image_subset_iff.mpr fun _ ht =>
      (Finset.mem_filter.mp ht).2)).trans O.card_le
  have hdiv : (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (q : ℝ≥0∞) ^ 2) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (mul_ne_zero
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne q))))
  have henn : (Game.advantage (bfromGame O (saltedDhkeRealExp q g) B)
      (bfromGame O (saltedDhkeIdealExp q g) B) : ℝ≥0∞) ≤
      (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (q : ℝ≥0∞) ^ 2) +
        bfromGame O (saltedDhkeHitExp q g) B true := by
    simp only [bfromGame, evalAgainstOracle, eval_saltedDhkeRealExp_run,
      eval_saltedDhkeIdealExp_run, eval_saltedDhkeHitExp_run, hswap]
    refine (Game.coe_advantage_bind_le_tsum uT _ _).trans ?_
    rw [tsum_fintype, PMF.bind_apply, tsum_fintype,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t => φ t ∈ O.fixed)]
    refine add_le_add ?_ ((Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
      (adv_dhke_good_tuple_le g O B t.1 t.2.1 t.2.2 (Finset.mem_filter.mp ht).2) zero_le).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le))
    refine (Finset.sum_le_sum
      (g := fun _ => (Fintype.card (Salt × ZMod q × ZMod q) : ℝ≥0∞)⁻¹) fun _ _ =>
        (mul_le_mul_of_nonneg_left (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _))
          zero_le).trans_eq (by simp [uT, PMF.uniformOfFintype_apply])).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, Fintype.card_prod, Fintype.card_prod,
      ZMod.card, Nat.cast_mul, Nat.cast_mul, ← sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbad) zero_le
  simpa only [ENNReal.coe_toReal, Game.coe_succProbability,
    ENNReal.toReal_add hdiv (PMF.apply_ne_top _ _), ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdiv, PMF.apply_ne_top _ _⟩) henn

private theorem length_captureQueries_le {D R α : Type} {n : ℕ}
    {p : ProbOracleComp (fun _ : D => R) α} (hp : p.IsQueryBounded n) (H : D → R) :
    ∀ z ∈ (ProbComp.eval ((captureQueries p).run fun x => pure (H x))).support,
      z.2.length ≤ n := by
  intro z hz
  rw [eval_captureQueries_run, PMF.mem_support_map_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  simpa using hp.length_runLog_le (fun x => pure (H x)) w hw

omit [Fintype Salt] [Nonempty Salt] [Fintype G] [Fintype R] [Nonempty R] [NeZero q] in
private theorem saltedDhkeHit_point_le_mul_cdh {T' : ℕ}
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool)
    (hB : ∀ c, (B c).IsQueryBounded (T' + 1))
    (H : SaltedDhkeDomain Salt G → R) (a : Salt) (x y : ZMod q) (k : R) :
    (ProbComp.eval (((captureQueries (B ((a, x • g, y • g), k))).run
      fun pt => pure (H pt)) >>= fun z =>
        pure (decide ((a, (x • g, y • g), (x * y) • g) ∈ z.2)))) true ≤
    ((T' + 1 : ℕ) : ℝ≥0∞) *
      (ProbComp.eval (((captureQueries (B ((a, x • g, y • g), k))).run
        fun pt => pure (H pt)) >>= fun z =>
          $ᵗ Fin (T' + 1) >>= fun i =>
            pure (decide ((z.2.getD i.val (a, (x • g, y • g), 0)).2.2 = (x * y) • g)))) true := by
  let ν := ProbComp.eval ((captureQueries (B ((a, x • g, y • g), k))).run
    fun pt => pure (H pt))
  let tgt : SaltedDhkeDomain Salt G := (a, (x • g, y • g), (x * y) • g)
  rw [ProbComp.eval_bind, ProbComp.eval_bind]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  change (ν.bind fun z => PMF.pure (decide (tgt ∈ z.2))) true ≤
    ((T' + 1 : ℕ) : ℝ≥0∞) *
      (ν.bind fun z => (PMF.uniformOfFintype (Fin (T' + 1))).bind fun i =>
        PMF.pure (decide ((z.2.getD i.val (a, (x • g, y • g), 0)).2.2 = (x * y) • g))) true
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ ν.support
  · rw [← mul_assoc, mul_comm ((T' + 1 : ℕ) : ℝ≥0∞), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases hmem : tgt ∈ z.2
    · obtain ⟨j, hjlt, hj⟩ := List.mem_iff_getElem.mp hmem
      have hjb : j < T' + 1 :=
        hjlt.trans_le (length_captureQueries_le (hB ((a, x • g, y • g), k)) H z hz)
      have hterm : ((T' + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤
          ∑ i : Fin (T' + 1), PMF.uniformOfFintype (Fin (T' + 1)) i *
            PMF.pure (decide ((z.2.getD i.val (a, (x • g, y • g), 0)).2.2 = (x * y) • g))
              true :=
        (by rw [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some, hj]
            simp [tgt] : _ = _).trans_le
          (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (⟨j, hjb⟩ : Fin (T' + 1))))
      rw [PMF.bind_apply, tsum_fintype]
      simp only [hmem, decide_true, PMF.pure_apply, ↓reduceIte]
      exact (ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero T'))
        (ENNReal.natCast_ne_top _)).symm.le.trans (mul_le_mul_of_nonneg_left hterm zero_le)
    · simp [hmem]
  · simp [(PMF.apply_eq_zero_iff ν z).mpr hz]

omit [Fintype G] in
private theorem saltedDhkeHit_zero_eq_zero
    (μ : PMF (SaltedDhkeDomain Salt G → R))
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool)
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (evalAgainstOracle μ (saltedDhkeHitExp q g B)) = 0 := by
  have henn : evalAgainstOracle μ (saltedDhkeHitExp q g B) true = 0 := by
    rw [evalAgainstOracle, PMF.bind_apply, tsum_eq_zero_iff]
    intro H
    refine mul_eq_zero_of_right _ ?_
    rw [eval_saltedDhkeHitExp_run, PMF.bind_apply, tsum_eq_zero_iff]
    intro a
    refine mul_eq_zero_of_right _ ?_
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro x
    refine mul_eq_zero_of_right _ ?_
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro y
    refine mul_eq_zero_of_right _ ?_
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro k
    refine mul_eq_zero_of_right _ ?_
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
    rw [tsum_eq_zero_iff]
    intro z
    by_cases hz : z ∈ (ProbComp.eval ((captureQueries (B ((a, x • g, y • g), k))).run
        fun pt => pure (H pt))).support
    · have hlen := length_captureQueries_le (hB ((a, x • g, y • g), k)) H z hz
      simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)]
    · simp [(PMF.apply_eq_zero_iff _ z).mpr hz]
  rw [← NNReal.coe_eq_zero, Game.coe_succProbability, henn, ENNReal.toReal_zero]

omit [Fintype G] in
/-- Query-extraction bound: the DH-hitting probability under any oracle distribution `mu` is at most
`T` times the CDH success probability of `saltedDhkeToCdh T B`. -/
public theorem saltedDhkeHit_le_mul_cdh
    (μ : PMF (SaltedDhkeDomain Salt G → R))
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (evalAgainstOracle μ (saltedDhkeHitExp q g B)) : ℝ) ≤
      (T : ℝ) * (Game.succProbability
        (evalAgainstOracle μ (saltedDhkeCdhExp q g (saltedDhkeToCdh T B))) : ℝ) := by
  cases T with
  | zero => simp [saltedDhkeHit_zero_eq_zero g μ B hB]
  | succ T' =>
    have henn :
        evalAgainstOracle μ (saltedDhkeHitExp q g B) true ≤
        ((T' + 1 : ℕ) : ℝ≥0∞) *
          evalAgainstOracle μ (saltedDhkeCdhExp q g (saltedDhkeToCdh (T' + 1) B)) true := by
      rw [evalAgainstOracle, evalAgainstOracle, PMF.bind_apply, PMF.bind_apply,
        ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun H => ?_
      rw [← mul_assoc, mul_comm ((T' + 1 : ℕ) : ℝ≥0∞), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [eval_saltedDhkeHitExp_run, eval_saltedDhkeCdhExp_run, PMF.bind_apply, PMF.bind_apply,
        ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun a => ?_
      rw [← mul_assoc, mul_comm ((T' + 1 : ℕ) : ℝ≥0∞), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun x => ?_
      rw [← mul_assoc, mul_comm ((T' + 1 : ℕ) : ℝ≥0∞), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun y => ?_
      rw [← mul_assoc, mul_comm ((T' + 1 : ℕ) : ℝ≥0∞), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hcdh :
          (ProbComp.eval ((saltedDhkeToCdh (T' + 1) B (a, x • g, y • g)).run
            (fun pt => pure (H pt)) >>= fun z => pure (decide (z = (x * y) • g)))) true =
          ((PMF.uniformOfFintype R).bind fun k =>
            ProbComp.eval ((captureQueries (B ((a, x • g, y • g), k))).run
              (fun pt => pure (H pt)) >>= fun z => $ᵗ Fin (T' + 1) >>= fun i =>
                pure (decide ((z.2.getD i.val (a, (x • g, y • g), 0)).2.2 =
                  (x * y) • g)))) true := by
        simp only [saltedDhkeToCdh, run_bind, run_sample, run_pure, bind_assoc,
          ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
      rw [hcdh, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k => ?_
      rw [← mul_assoc, mul_comm ((T' + 1 : ℕ) : ℝ≥0∞), mul_assoc]
      exact mul_le_mul_of_nonneg_left (saltedDhkeHit_point_le_mul_cdh g B hB H a x y k) zero_le
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (PMF.apply_ne_top _ _)) henn
    simpa only [Game.coe_succProbability, ENNReal.toReal_mul, ENNReal.toReal_natCast] using hr

/-- **Concrete `(P, T)`-`BF-ROM` Salted Hashed-DH Bound (CDH form).** -/
public theorem bfrom_saltedDhke_le_cdh
    (hg : Function.Injective fun c : ZMod q => c • g)
    (O : BitFixingOracle (SaltedDhkeDomain Salt G) R P)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedDhkeRealExp q g) B)
      (bfromGame O (saltedDhkeIdealExp q g) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (T : ℝ) * (Game.succProbability
          (bfromGame O (saltedDhkeCdhExp q g) (saltedDhkeToCdh T B)) : ℝ) :=
  (bfrom_saltedDhke_le_hit g hg O B).trans
    (add_le_add (le_refl _) (saltedDhkeHit_le_mul_cdh (q := q) g O.toPMF B hB))

/-- **Concrete `(P, T)`-`BF-ROM` Salted Hashed-DH Bound (oracle-free `cdhAdvantage` form).** -/
public theorem bfrom_saltedDhke_le_finiteCdh
    (hg : Function.Injective fun c : ZMod q => c • g)
    (O : BitFixingOracle (SaltedDhkeDomain Salt G) R P)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedDhkeRealExp q g) B)
      (bfromGame O (saltedDhkeIdealExp q g) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (T : ℝ) * ∑ H : SaltedDhkeDomain Salt G → R, (O.toPMF H).toReal *
          ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card R : ℝ)⁻¹ * ∑ k : R,
            (cdhAdvantage q g (saltedDhkeToFiniteCdh T B H a k) : ℝ)) := by
  refine (bfrom_saltedDhke_le_cdh g hg O B hB).trans_eq ?_
  congr 2
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  refine Finset.sum_congr rfl fun H _ => congrArg _ ?_
  rw [eval_saltedDhkeCdhExp_toCdh_eq_finite]
  simp_rw [Probability.PMF.bind_apply_toReal,
    Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  rfl

end BFROM

/-! ### `AI-ROM` Linear and Balanced Square-Root Bounds -/

section AIROM

variable {Salt G R : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype R] [Nonempty R]
  {q S T P : ℕ} [NeZero q] [Module (ZMod q) G] (g : G)

/-- **Exponential-Form `(S, T)`-`AI-ROM` Salted Hashed-DH Bound (DH-hitting form).** -/
public theorem airom_saltedDhke_le_hit_exp
    (hg : Function.Injective fun c : ZMod q => c • g)
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedDhkeRealGame q g A) (saltedDhkeIdealGame q g A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (bfromMaxSucc (SaltedDhkeDomain Salt G) R P T (saltedDhkeHitExp q g) : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedDhkeRealExp q g) (saltedDhkeIdealExp q g)
    (fun _ hB => isQueryBounded_saltedDhkeRealExp hB)
    (fun _ hB => (isQueryBounded_saltedDhkeIdealExp hB).mono (Nat.le_succ T))
    A hA hP hslack fun O σ =>
      (bfrom_saltedDhke_le_hit g hg O (A.online σ)).trans <|
        add_le_add (le_refl _) (NNReal.coe_le_coe.mpr
          (le_bfromMaxSucc O (saltedDhkeHitExp q g) (A.online σ) (hA.online_bounded σ)))

/-- **Linear `(S, T)`-`AI-ROM` Salted Hashed-DH Bound (DH-hitting form).** -/
public theorem airom_saltedDhke_le_hit
    (hg : Function.Injective fun c : ZMod q => c • g)
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedDhkeRealGame q g A) (saltedDhkeIdealGame q g A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      (bfromMaxSucc (SaltedDhkeDomain Salt G) R P T (saltedDhkeHitExp q g) : ℝ) +
      2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) := by
  have h1 := airom_saltedDhke_le_hit_exp g hg A hA hP hslack
  have h2 := Real.add_one_le_exp
    (-(Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)))
  linarith [show 2 * (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) =
    2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) by ring]

private theorem bfromMaxSucc_hit_le_cdh (q P T : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) :
    (bfromMaxSucc (SaltedDhkeDomain Salt G) R P T (saltedDhkeHitExp q g) : ℝ) ≤
      (T : ℝ) * (bfromMaxSucc (SaltedDhkeDomain Salt G) R P T (saltedDhkeCdhExp q g) : ℝ) := by
  have hmax : bfromMaxSucc (SaltedDhkeDomain Salt G) R P T (saltedDhkeHitExp q g) ≤
      (T : ℝ≥0) * bfromMaxSucc (SaltedDhkeDomain Salt G) R P T (saltedDhkeCdhExp q g) :=
    bfromMaxSucc_le fun O B hB => by
      rw [← NNReal.coe_le_coe]
      have h1 := saltedDhkeHit_le_mul_cdh (q := q) g O.toPMF B hB
      have h2 : (Game.succProbability
          (evalAgainstOracle O.toPMF (saltedDhkeCdhExp q g (saltedDhkeToCdh T B))) : ℝ) ≤
          (bfromMaxSucc (SaltedDhkeDomain Salt G) R P T (saltedDhkeCdhExp q g) : ℝ) :=
        NNReal.coe_le_coe.mpr (le_bfromMaxSucc O (saltedDhkeCdhExp q g)
          (saltedDhkeToCdh T B) (isQueryBounded_saltedDhkeToCdh hB))
      exact h1.trans (by simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg T))
  exact_mod_cast hmax

/-- **Linear `(S, T)`-`AI-ROM` Salted Hashed-DH Bound (CDH form).** -/
public theorem airom_saltedDhke_le_cdh
    (hg : Function.Injective fun c : ZMod q => c • g)
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedDhkeRealGame q g A) (saltedDhkeIdealGame q g A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      (T : ℝ) * (bfromMaxSucc (SaltedDhkeDomain Salt G) R P T (saltedDhkeCdhExp q g) : ℝ) +
      2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  (airom_saltedDhke_le_hit g hg A hA hP hslack).trans
    (by linarith [bfromMaxSucc_hit_le_cdh (Salt := Salt) (G := G) (R := R) q P T g])

private theorem sqrt_balance_ineq {num D : ℝ} (hnum : 0 < num) (hD : 0 < D) :
    let P : ℕ := max 1 (Nat.ceil (Real.sqrt (num * D)))
    (P : ℝ) / D + 2 * Real.log 2 * num / (P : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (num / D) + 1 / D := by
  intro P
  have hP_ge : Real.sqrt (num * D) ≤ (P : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hP_le : (P : ℝ) ≤ Real.sqrt (num * D) + 1 := by
    rw [show (P : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (num * D)) : ℝ) by simp [P]]
    exact max_le (by linarith [Real.sqrt_nonneg (num * D)])
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have ht1 : (P : ℝ) / D ≤ Real.sqrt (num / D) + 1 / D := by
    refine (div_le_div_of_nonneg_right hP_le hD.le).trans_eq ?_
    rw [add_div, Real.sqrt_div hnum.le, Real.sqrt_mul hnum.le]
    have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
    have hq : Real.sqrt num * Real.sqrt D / D = Real.sqrt num / Real.sqrt D := by
      field_simp [hs.ne', hD.ne']
      rw [Real.sq_sqrt hD.le]
    rw [hq]
  have ht2 : 2 * Real.log 2 * num / (P : ℝ) ≤ 2 * Real.log 2 * Real.sqrt (num / D) := by
    have hdiv : num / (P : ℝ) ≤ Real.sqrt (num / D) :=
      (div_le_div_of_nonneg_left hnum.le (Real.sqrt_pos.mpr (mul_pos hnum hD)) hP_ge).trans_eq <| by
        rw [Real.sqrt_mul hnum.le, Real.sqrt_div hnum.le]
        have hs1 := Real.sqrt_pos.mpr hnum
        have hs2 := Real.sqrt_pos.mpr hD
        field_simp [hs1.ne', hs2.ne']
        rw [Real.sq_sqrt hnum.le]
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc 2 * Real.log 2 * num / (P : ℝ) = 2 * Real.log 2 * (num / (P : ℝ)) := by ring
      _ ≤ 2 * Real.log 2 * Real.sqrt (num / D) := by gcongr
  linarith

/-- **Balanced Square-Root `(S, T)`-`AI-ROM` Salted Hashed-DH Bound (DH-hitting form).** -/
public theorem airom_saltedDhke_le_hit_sqrt
    (hg : Function.Injective fun c : ZMod q => c • g)
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let D : ℝ := (Fintype.card Salt : ℝ) * (q : ℝ) ^ 2
    let P : ℕ := max 1 (Nat.ceil (Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) * D)))
    (Game.advantage (saltedDhkeRealGame q g A) (saltedDhkeIdealGame q g A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / D) +
        1 / D + (bfromMaxSucc (SaltedDhkeDomain Salt G) R P T (saltedDhkeHitExp q g) : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  intro D P
  have hD : 0 < D := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    positivity
  have hlin := airom_saltedDhke_le_hit g hg A hA (P := P) (le_max_left _ _) hslack
  have hbal := sqrt_balance_ineq (by positivity : 0 < ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ)) hD
  have harg : 2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) =
      2 * Real.log 2 * (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ)) / (P : ℝ) := by ring
  linarith

/-- **Balanced Square-Root `(S, T)`-`AI-ROM` Salted Hashed-DH Bound (CDH form).** -/
public theorem airom_saltedDhke_le_cdh_sqrt
    (hg : Function.Injective fun c : ZMod q => c • g)
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let D : ℝ := (Fintype.card Salt : ℝ) * (q : ℝ) ^ 2
    let P : ℕ := max 1 (Nat.ceil (Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) * D)))
    (Game.advantage (saltedDhkeRealGame q g A) (saltedDhkeIdealGame q g A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / D) +
        1 / D +
        (T : ℝ) * (bfromMaxSucc (SaltedDhkeDomain Salt G) R P T (saltedDhkeCdhExp q g) : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  intro D P
  linarith [airom_saltedDhke_le_hit_sqrt g hg A hA hslack,
    bfromMaxSucc_hit_le_cdh (Salt := Salt) (G := G) (R := R) q P T g]

/-- Zero-query `bfromMaxSucc` for `saltedDhkeHitExp` is identically `0`. -/
public theorem bfromMaxSucc_saltedDhkeHitExp_zero (P : ℕ) :
    bfromMaxSucc (SaltedDhkeDomain Salt G) R P 0 (saltedDhkeHitExp q g) = 0 := by
  refine le_antisymm (bfromMaxSucc_le fun O B hB => ?_) (by positivity)
  rw [← NNReal.coe_le_coe, NNReal.coe_zero, bfromGame_eq]
  simpa using saltedDhkeHit_le_mul_cdh (q := q) g O.toPMF B hB

/-- **Unconditional Zero-RO-Query `(S, 0)`-`AI-ROM` Salted Hashed-DH Bound.** -/
public theorem airom_saltedDhke_le_zero_query
    (hg : Function.Injective fun c : ZMod q => c • g)
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedDhkeRealGame q g A) (saltedDhkeIdealGame q g A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      2 * Real.log 2 * ((S : ℝ) + slack) / (P : ℝ) + (2 : ℝ) ^ (-slack) := by
  have h := airom_saltedDhke_le_hit g hg A hA hP hslack
  rw [bfromMaxSucc_saltedDhkeHitExp_zero g P] at h
  simpa using h

end AIROM

/-! ### Asymptotic `AI-ROM` Security -/

section Asymptotic

variable {Salt G R : ℕ → Type} {q S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
  [∀ n, NeZero (q n)] [∀ n, Module (ZMod (q n)) (G n)] (g : ∀ n, G n)

private theorem inv_salt_q_sq_le {saltCard qn n : ℕ} (hS : 1 ≤ saltCard) (hq : 2 ^ n ≤ qn) :
    (2 : ℝ) ^ n ≤ (saltCard : ℝ) * (qn : ℝ) ^ 2 := by
  have hqsq : 2 ^ n ≤ qn ^ 2 := by
    calc 2 ^ n ≤ qn := hq
      _ = qn * 1 := (mul_one qn).symm
      _ ≤ qn * qn := Nat.mul_le_mul_left qn (Nat.one_le_iff_ne_zero.mpr fun h0 => by
          have : 0 < 2 ^ n := by positivity
          omega)
      _ = qn ^ 2 := (sq qn).symm
  exact_mod_cast hqsq.trans (Nat.le_mul_of_pos_left _ hS)

/-- **Asymptotic `AI-ROM` Salted Hashed-DH Security (DH-hitting hypothesis).**
No lower-bound hypothesis on `|Salt n|` is required: splitting `S n = 0` vs `1 <= S n` uses only
`Nonempty (Salt n)` and `2 ^ n <= q n` to absorb the slack and `1 / (|Salt n| * q n ^ 2)` terms. -/
public theorem negligible_airom_saltedDhke
    (hg : ∀ᶠ n in Filter.atTop, Function.Injective fun c : ZMod (q n) => c • g n)
    (hT : PolynomiallyBounded T)
    (hSQ : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ 2)))
    (hQ : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ q n)
    (hHit : Negligible (fun n =>
      bfromMaxSucc (SaltedDhkeDomain (Salt n) (G n)) (R n)
        (saltedDhkeOptP (S n) (T n) (Fintype.card (Salt n)) (q n) (n + 1))
        (T n) (saltedDhkeHitExp (q n) (g n))))
    (A : ∀ n, AIROMAdversary (SaltedDhkeDomain (Salt n) (G n)) (R n) (S n)
      (SaltedDhkeChallenge (Salt n) (G n) (R n)) Bool)
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n =>
      Game.advantage (saltedDhkeRealGame (q n) (g n) (A n))
        (saltedDhkeIdealGame (q n) (g n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => T n + 1
  have hpoly1 : PolynomiallyBounded poly1 := hT.add (.const 1)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedDhkeRealGame (q n) (g n) (A n))
        (saltedDhkeIdealGame (q n) (g n) (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ 2) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
        1 / (2 : ℝ) ^ n +
        (bfromMaxSucc (SaltedDhkeDomain (Salt n) (G n)) (R n)
          (saltedDhkeOptP (S n) (T n) (Fintype.card (Salt n)) (q n) (n + 1))
          (T n) (saltedDhkeHitExp (q n) (g n)) : ℝ) +
        ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hg, hQ, hA] with n hgn hQn hAn
    have hsqrt := airom_saltedDhke_le_hit_sqrt (g n) hgn (A n) hAn
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    dsimp only at hsqrt
    have hD_ge : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ 2 :=
      inv_salt_q_sq_le (Fintype.card_pos (α := Salt n)) hQn
    have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hrad : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) /
        ((Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ 2) ≤
        ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ 2) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ) := by
      have hslack_div : ((n + 1 : ℕ) : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ 2) ≤
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
      rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul]
      dsimp only [poly1]
      gcongr
    have ht_sqrt := mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
    have h1_le : 1 / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ 2) ≤ 1 / (2 : ℝ) ^ n := by gcongr
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
    have hPeq : max 1 (Nat.ceil (Real.sqrt (((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        ((T n + 1 : ℕ) : ℝ) * ((Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ 2)))) =
        saltedDhkeOptP (S n) (T n) (Fintype.card (Salt n)) (q n) (n + 1) := by
      simp [saltedDhkeOptP]
    rw [hPeq] at hsqrt
    linarith
  have hSQ' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * q n ^ 2 : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hSQ
  negligible eventually hle

/-- **Asymptotic `AI-ROM` Salted Hashed-DH Security (CDH hypothesis).**
No lower-bound hypothesis on `|Salt n|` is required. -/
public theorem negligible_airom_saltedDhke_of_cdh
    (hg : ∀ᶠ n in Filter.atTop, Function.Injective fun c : ZMod (q n) => c • g n)
    (hT : PolynomiallyBounded T)
    (hSQ : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ 2)))
    (hQ : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ q n)
    (hCdh : Negligible (fun n =>
      bfromMaxSucc (SaltedDhkeDomain (Salt n) (G n)) (R n)
        (saltedDhkeOptP (S n) (T n) (Fintype.card (Salt n)) (q n) (n + 1))
        (T n) (saltedDhkeCdhExp (q n) (g n))))
    (A : ∀ n, AIROMAdversary (SaltedDhkeDomain (Salt n) (G n)) (R n) (S n)
      (SaltedDhkeChallenge (Salt n) (G n) (R n)) Bool)
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n =>
      Game.advantage (saltedDhkeRealGame (q n) (g n) (A n))
        (saltedDhkeIdealGame (q n) (g n) (A n))) := by
  have hHit : Negligible (fun n =>
      bfromMaxSucc (SaltedDhkeDomain (Salt n) (G n)) (R n)
        (saltedDhkeOptP (S n) (T n) (Fintype.card (Salt n)) (q n) (n + 1))
        (T n) (saltedDhkeHitExp (q n) (g n))) := by
    have hle : ∀ᶠ n in Filter.atTop,
        (bfromMaxSucc (SaltedDhkeDomain (Salt n) (G n)) (R n)
          (saltedDhkeOptP (S n) (T n) (Fintype.card (Salt n)) (q n) (n + 1))
          (T n) (saltedDhkeHitExp (q n) (g n)) : ℝ) ≤
        (T n : ℝ) * (bfromMaxSucc (SaltedDhkeDomain (Salt n) (G n)) (R n)
          (saltedDhkeOptP (S n) (T n) (Fintype.card (Salt n)) (q n) (n + 1))
          (T n) (saltedDhkeCdhExp (q n) (g n)) : ℝ) :=
      .of_forall fun n =>
        bfromMaxSucc_hit_le_cdh (Salt := Salt n) (G := G n) (R := R n) (q n) _ (T n) (g n)
    negligible eventually hle
  exact negligible_airom_saltedDhke g hg hT hSQ hQ hHit A hA

end Asymptotic

end Cslib.Crypto.AIROM
