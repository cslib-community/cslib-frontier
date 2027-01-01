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
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Hashed-Diffie-Hellman Key Exchange Security in `BF-ROM` and `AI-ROM`

Concrete `BF-ROM` and conditional per-adversary `AI-ROM` session-key indistinguishability bounds
for salted hashed-DH key exchange (`K = H(a, x * g, y * g, (x * y) * g)`) from
`CslibFrontier.Crypto.Models.AIROM.SaltedDHKE.Defs`.

When `c |-> c * g` is injective on `ZMod q`, each fixed point in a `P`-bit-fixing oracle `O`
matches at most one triple `(a, x, y) in Salt x ZMod q x ZMod q`, giving the bad-tuple term
`P / (|Salt| * q ^ 2)`. On remaining triples, resampling `(a, (x * g, y * g), (x * y) * g)`
preserves `O.toPMF`, and `ProbOracleComp.identicalUntilBad_latchHandler` bounds the distinguishing
gap by `saltedDhkeHitExp`, or by `T` times `saltedDhkeCdhExperiment q g (saltedDhkeToCdh T B)` /
averaged `Cslib.Crypto.cdhAdvantage q g (saltedDhkeToFiniteCdh T B H a k)`.

Because `AIROMAdversary` is computationally unbounded (and `bfromMaxSucc` ranges over
computationally unbounded adversaries), positive-query `AI-ROM` bounds are stated as conditional
per-adversary reductions taking an explicit uniform `(O, σ)` upper bound `ε` on `A.online σ` (for
`saltedDhkeHitExp` or for the proof-built reduction `saltedDhkeToCdh`, which carries no efficiency
certificate). The asymptotic `Negligible` lifts reuse `Cslib.Crypto.AIROM.negligible_of_airom_poly`
over the polynomial-factor bit-fixing budget family
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)`,
handling `S n = 0` via the empty oracle (`BitFixingOracle.toPMF_empty_eq_uniformOracle`,
`airomGame_zero_advice_eq_bfromGame`)
and `1 ≤ S n` via `airom_saltedDhke_le_hit_of_le`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedDhke_le_hit`: `P / (|Salt| * q ^ 2) + Pr[saltedDhkeHitExp]`.
* `Cslib.Crypto.AIROM.saltedDhkeHit_le_mul_cdh`: `Pr[hit] <= T * Pr[CDH]` via `saltedDhkeToCdh`.
* `Cslib.Crypto.AIROM.bfrom_saltedDhke_le_cdh`,
  `Cslib.Crypto.AIROM.bfrom_saltedDhke_le_finiteCdh`: `BF-ROM` bounds via CDH.
* `Cslib.Crypto.AIROM.airom_saltedDhke_le_hit_exp_of_le`,
  `Cslib.Crypto.AIROM.airom_saltedDhke_le_hit_of_le`,
  `Cslib.Crypto.AIROM.airom_saltedDhke_le_cdh_of_le`,
  `Cslib.Crypto.AIROM.airom_saltedDhke_le_hit_sqrt_of_le`,
  `Cslib.Crypto.AIROM.airom_saltedDhke_le_cdh_sqrt_of_le`: conditional per-adversary linear,
  exponential, and balanced square-root `(S, T)`-`AI-ROM` bounds.
* `Cslib.Crypto.AIROM.airom_saltedDhke_le_zero_query`: unconditional zero-RO-query `(S, 0)`-`AI-ROM`
  bound.
* `Cslib.Crypto.AIROM.negligible_airom_saltedDhke_of_hit_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedDhke_of_cdh_le`: conditional asymptotic `Negligible`
  lifts without any lower-bound hypothesis on `|Salt n|`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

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
      ProbComp.eval ((B ((a, x • g, y • g), k)).runLog (fun p => pure (H p)) >>=
        fun z => pure (z.2.any fun p =>
          decide (p.1 = (a, (x • g, y • g), (x * y) • g))))) true := by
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
  rw [ProbComp.eval_bind]
  refine hclose.trans_eq <| ((PMF.toOuterMeasure_map_apply
    (fun z : Bool × List (SaltedDhkeDomain Salt G × R) => z.2.any fun p => decide (p.1 = pt)) _
    {true}).symm.trans (PMF.toOuterMeasure_apply_singleton _ true)).trans ?_
  change _ = ((ProbComp.eval ((B ((a, x • g, y • g), k)).runLog (fun p => pure (H p)))).bind
    fun z => ProbComp.eval (pure (z.2.any fun p => decide (p.1 = pt)))) true
  simp [PMF.map, ProbComp.eval_pure, pt]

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

omit [Fintype G] in
/-- Query-extraction bound: the DH-hitting probability under any oracle distribution `μ` is at most
`T` times the CDH success probability of `saltedDhkeCdhExperiment q g (saltedDhkeToCdh T B)`. -/
public theorem saltedDhkeHit_le_mul_cdh
    (μ : PMF (SaltedDhkeDomain Salt G → R))
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (evalAgainstOracle μ (saltedDhkeHitExp q g B)) : ℝ) ≤
      (T : ℝ) * (Game.succProbability
        (evalAgainstOracle μ (saltedDhkeCdhExperiment q g (saltedDhkeToCdh T B))) : ℝ) := by
  have henn : evalAgainstOracle μ (saltedDhkeHitExp q g B) true ≤
      (T : ℝ≥0∞) *
        evalAgainstOracle μ (saltedDhkeCdhExperiment q g (saltedDhkeToCdh T B)) true := by
    rw [evalAgainstOracle, evalAgainstOracle]
    refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support μ fun H _ => ?_
    rw [eval_saltedDhkeHitExp_run, eval_saltedDhkeCdhExperiment_run]
    refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun a _ =>
      Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun x _ =>
      Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun y _ => ?_
    cases T with
    | zero =>
      refine (Probability.PMF.bind_apply_le_mul_bind_apply_on_support _
        (g := fun _ => PMF.pure false) (c := 0) fun k _ => ?_).trans (by simp)
      simp only [ProbComp.eval_bind, ProbComp.eval_pure]
      refine (Probability.PMF.bind_apply_le_mul_bind_apply_on_support _
        (g := fun _ => PMF.pure false) (c := 0) fun z hz => ?_).trans (by simp)
      have hlen := (hB ((a, x • g, y • g), k)).length_runLog_le (fun pt => pure (H pt)) z hz
      simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (by simpa using hlen))]
    | succ T' =>
      have hcdh : ProbComp.eval ((saltedDhkeToCdh (T' + 1) B (a, x • g, y • g)).run
            (fun pt => pure (H pt)) >>= fun z => pure (decide (z = (x * y) • g))) =
          (PMF.uniformOfFintype R).bind fun k =>
            ProbComp.eval ((B ((a, x • g, y • g), k)).runLog
              (fun pt => pure (H pt)) >>= fun z => $ᵗ Fin (T' + 1) >>= fun i =>
                match z.2.getD i.val ((a, (x • g, y • g), 0), k) with
                | ((_, _, w), _) => pure (decide (w = (x * y) • g))) := by
        simp only [saltedDhkeToCdh, run_bind, run_sample, run_pure, run_simulateState,
          bind_assoc, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
        simp only [StateT.run, run_map, run_query, runLog]
      rw [hcdh]
      refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun k _ => ?_
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
      refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun z hz => ?_
      by_cases hhit : (z.2.any fun p => decide (p.1 = (a, (x • g, y • g), (x * y) • g))) = true
      · obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.mp hhit
        obtain ⟨j, hjlt, hj⟩ := List.mem_iff_getElem.mp hp
        have hlen := (hB ((a, x • g, y • g), k)).length_runLog_le (fun pt => pure (H pt)) z hz
        have hjb : j < T' + 1 := hjlt.trans_le (by simpa using hlen)
        rw [PMF.bind_apply, tsum_fintype]
        simp only [hhit, PMF.pure_apply, ↓reduceIte]
        refine (ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero T'))
          (ENNReal.natCast_ne_top _)).symm.le.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
        refine (?_ : ((T' + 1 : ℕ) : ℝ≥0∞)⁻¹ = _).trans_le
          (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (⟨j, hjb⟩ : Fin (T' + 1))))
        rw [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some, hj]
        have hp1 : p.1 = (a, (x • g, y • g), (x * y) • g) := of_decide_eq_true hpeq
        rcases p with ⟨⟨_, _, w⟩, _⟩
        simp only [Prod.mk.injEq] at hp1
        simp [hp1.2.2]
      · simp [Bool.eq_false_iff.mpr hhit]
  simpa only [Game.coe_succProbability, ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) henn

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
          (evalAgainstOracle O.toPMF (saltedDhkeCdhExperiment q g (saltedDhkeToCdh T B))) : ℝ) :=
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
            (Cslib.Crypto.cdhAdvantage q g (saltedDhkeToFiniteCdh T B H a k) : ℝ)) := by
  refine (bfrom_saltedDhke_le_cdh g hg O B hB).trans_eq ?_
  congr 2
  rw [Game.coe_succProbability, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  refine Finset.sum_congr rfl fun H _ => congrArg _ ?_
  rw [eval_saltedDhkeCdhExperiment_toCdh_eq_finite]
  simp_rw [Probability.PMF.bind_apply_toReal,
    Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  rfl

end BFROM

/-! ### Conditional Per-Adversary `AI-ROM` Bounds -/

section AIROM

variable {Salt G R : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype R] [Nonempty R]
  {q S T P : ℕ} [NeZero q] [Module (ZMod q) G] (g : G)

/-- **Exponential-Form Conditional `(S, T)`-`AI-ROM` Salted Hashed-DH Bound (DH-hitting form).**
Given a uniform upper bound `ε` on `saltedDhkeHitExp q g (A.online σ)` across all `P`-bit-fixing
oracles `O` and advice strings `σ`, lifts `bfrom_saltedDhke_le_hit` via
`airom_to_bfrom_distinguish_exp_of_le`. -/
public theorem airom_saltedDhke_le_hit_exp_of_le
    (hg : Function.Injective fun c : ZMod q => c • g)
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedDhkeDomain Salt G) R P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedDhkeHitExp q g) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedDhkeRealGame q g A) (saltedDhkeIdealGame q g A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + ε) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedDhkeRealExp q g) (saltedDhkeIdealExp q g)
    (fun _ hB => isQueryBounded_saltedDhkeRealExp hB)
    (fun _ hB => (isQueryBounded_saltedDhkeIdealExp hB).mono (Nat.le_succ T))
    A hA hP hslack fun O σ =>
      (bfrom_saltedDhke_le_hit g hg O (A.online σ)).trans (add_le_add le_rfl (hHit O σ))

/-- **Linear Conditional `(S, T)`-`AI-ROM` Salted Hashed-DH Bound (DH-hitting form).** -/
public theorem airom_saltedDhke_le_hit_of_le
    (hg : Function.Injective fun c : ZMod q => c • g)
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedDhkeDomain Salt G) R P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedDhkeHitExp q g) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedDhkeRealGame q g A) (saltedDhkeIdealGame q g A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + ε +
      2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedDhkeRealExp q g) (saltedDhkeIdealExp q g)
    (fun _ hB => isQueryBounded_saltedDhkeRealExp hB)
    (fun _ hB => (isQueryBounded_saltedDhkeIdealExp hB).mono (Nat.le_succ T))
    A hA hP hslack fun O σ =>
      (bfrom_saltedDhke_le_hit g hg O (A.online σ)).trans (add_le_add le_rfl (hHit O σ))

/-- **Linear Conditional `(S, T)`-`AI-ROM` Salted Hashed-DH Bound (CDH form).**
`AIROMAdversary` is computationally unbounded, and `hCdh` bounds the proof-built reduction
`saltedDhkeToCdh` without an efficiency certificate. -/
public theorem airom_saltedDhke_le_cdh_of_le
    (hg : Function.Injective fun c : ZMod q => c • g)
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (SaltedDhkeDomain Salt G) R P) (σ : BitString S),
      (Game.succProbability
        (evalAgainstOracle O.toPMF
          (saltedDhkeCdhExperiment q g (saltedDhkeToCdh T (A.online σ)))) : ℝ) ≤ ε) :
    (Game.advantage (saltedDhkeRealGame q g A) (saltedDhkeIdealGame q g A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + (T : ℝ) * ε +
      2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_saltedDhke_le_hit_of_le g hg A hA hP hslack fun O σ =>
    (saltedDhkeHit_le_mul_cdh (q := q) g O.toPMF (A.online σ) (hA.online_bounded σ)).trans
      (mul_le_mul_of_nonneg_left (hCdh O σ) (Nat.cast_nonneg T))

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

/-- **Balanced Square-Root Conditional `(S, T)`-`AI-ROM` Salted Hashed-DH Bound
(DH-hitting form).** -/
public theorem airom_saltedDhke_le_hit_sqrt_of_le
    (hg : Function.Injective fun c : ZMod q => c • g)
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool)
    (hA : A.IsQueryBounded T) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit :
      let D : ℝ := (Fintype.card Salt : ℝ) * (q : ℝ) ^ 2
      let P : ℕ := max 1 (Nat.ceil (Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) * D)))
      ∀ (O : BitFixingOracle (SaltedDhkeDomain Salt G) R P) (σ : BitString S),
        (Game.succProbability (bfromGame O (saltedDhkeHitExp q g) (A.online σ)) : ℝ) ≤ ε) :
    let D : ℝ := (Fintype.card Salt : ℝ) * (q : ℝ) ^ 2
    (Game.advantage (saltedDhkeRealGame q g A) (saltedDhkeIdealGame q g A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / D) +
        1 / D + ε + (2 : ℝ) ^ (-slack) := by
  intro D
  let P : ℕ := max 1 (Nat.ceil (Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) * D)))
  have hD : 0 < D := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    positivity
  have hlin := airom_saltedDhke_le_hit_of_le g hg A hA (P := P) (le_max_left _ _) hslack hHit
  have hbal := sqrt_balance_ineq (by positivity : 0 < ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ)) hD
  have harg : 2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) =
      2 * Real.log 2 * (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ)) / (P : ℝ) := by ring
  linarith

/-- **Balanced Square-Root Conditional `(S, T)`-`AI-ROM` Salted Hashed-DH Bound (CDH form).**
`AIROMAdversary` is computationally unbounded, and `hCdh` bounds the proof-built reduction
`saltedDhkeToCdh` without an efficiency certificate. -/
public theorem airom_saltedDhke_le_cdh_sqrt_of_le
    (hg : Function.Injective fun c : ZMod q => c • g)
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool)
    (hA : A.IsQueryBounded T) {slack ε : ℝ} (hslack : 0 < slack)
    (hCdh :
      let D : ℝ := (Fintype.card Salt : ℝ) * (q : ℝ) ^ 2
      let P : ℕ := max 1 (Nat.ceil (Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) * D)))
      ∀ (O : BitFixingOracle (SaltedDhkeDomain Salt G) R P) (σ : BitString S),
        (Game.succProbability
          (evalAgainstOracle O.toPMF
            (saltedDhkeCdhExperiment q g (saltedDhkeToCdh T (A.online σ)))) : ℝ) ≤ ε) :
    let D : ℝ := (Fintype.card Salt : ℝ) * (q : ℝ) ^ 2
    (Game.advantage (saltedDhkeRealGame q g A) (saltedDhkeIdealGame q g A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / D) +
        1 / D + (T : ℝ) * ε + (2 : ℝ) ^ (-slack) := by
  intro D
  refine airom_saltedDhke_le_hit_sqrt_of_le g hg A hA hslack fun O σ => ?_
  exact (saltedDhkeHit_le_mul_cdh (q := q) g O.toPMF (A.online σ) (hA.online_bounded σ)).trans
    (mul_le_mul_of_nonneg_left (hCdh O σ) (Nat.cast_nonneg T))

/-- **Unconditional Zero-RO-Query `(S, 0)`-`AI-ROM` Salted Hashed-DH Bound.** -/
public theorem airom_saltedDhke_le_zero_query
    (hg : Function.Injective fun c : ZMod q => c • g)
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedDhkeRealGame q g A) (saltedDhkeIdealGame q g A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      2 * Real.log 2 * ((S : ℝ) + slack) / (P : ℝ) + (2 : ℝ) ^ (-slack) := by
  have h := airom_saltedDhke_le_hit_of_le g hg A hA hP hslack (ε := 0) fun O σ => by
    rw [bfromGame_eq]
    simpa using saltedDhkeHit_le_mul_cdh (q := q) g O.toPMF (A.online σ) (hA.online_bounded σ)
  simpa using h

end AIROM

/-! ### Conditional Asymptotic `AI-ROM` Security -/

section Asymptotic

variable {Salt G R : ℕ → Type} {q S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
  [∀ n, NeZero (q n)] [∀ n, Module (ZMod (q n)) (G n)] (g : ∀ n, G n)

/-- **Conditional Asymptotic `AI-ROM` Salted Hashed-DH Security (DH-hitting hypothesis).**
No lower-bound hypothesis on `|Salt n|` is required; the polynomial-factor bit-fixing budget
family is `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)`. -/
public theorem negligible_airom_saltedDhke_of_hit_le
    (hg : ∀ᶠ n in Filter.atTop, Function.Injective fun c : ZMod (q n) => c • g n)
    (hT : PolynomiallyBounded T)
    (hSQ : Negligible fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ 2))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, AIROMAdversary (SaltedDhkeDomain (Salt n) (G n)) (R n) (S n)
      (SaltedDhkeChallenge (Salt n) (G n) (R n)) Bool)
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedDhkeDomain (Salt n) (G n)) (R n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedDhkeHitExp (q n) (g n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedDhkeRealGame (q n) (g n) (A n))
        (saltedDhkeIdealGame (q n) (g n) (A n)) := by
  refine negligible_of_airom_poly (T_exp := fun n => T n + 1) (c := 1)
    (by fun_prop) (fun _ => Nat.succ_pos _) hSQ hε
    (fun d => ?_) (fun d => ?_)
  · filter_upwards [hg, hHit d] with n hgn hHitn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : AIROMAdversary (SaltedDhkeDomain (Salt n) (G n)) (R n) s
          (SaltedDhkeChallenge (Salt n) (G n) (R n)) Bool)
        (hH : ∀ (O : BitFixingOracle (SaltedDhkeDomain (Salt n) (G n)) (R n)
            ((n + 1) ^ (d + 1) * (s + n + 1) * (T n + 1))) (σ : BitString s),
          Game.succProbability (bfromGame O (saltedDhkeHitExp (q n) (g n))
            (An.online σ)) ≤ ε d n) :
        (Game.advantage (saltedDhkeRealGame (q n) (g n) An)
          (saltedDhkeIdealGame (q n) (g n) An) : ℝ) ≤ (1 : ℝ≥0) * (ε d n : ℝ) := by
      subst hs
      let v₀ : SaltedDhkeDomain (Salt n) (G n) → R n := fun _ => Classical.choice inferInstance
      let O₀ : BitFixingOracle (SaltedDhkeDomain (Salt n) (G n)) (R n) 0 := ⟨∅, le_rfl, v₀⟩
      have hb := bfrom_saltedDhke_le_hit (g n) hgn O₀ (An.online fun _ => false)
      rw [saltedDhkeRealGame, saltedDhkeIdealGame,
        airomGame_zero_advice_eq_bfromGame (P := 0) _ An v₀ (fun _ => false),
        airomGame_zero_advice_eq_bfromGame (P := 0) _ An v₀ (fun _ => false)]
      have hh := NNReal.coe_le_coe.mpr (hH ⟨∅, Nat.zero_le _, v₀⟩ fun _ => false)
      simp only [O₀, bfromGame, evalAgainstOracle, BitFixingOracle.toPMF_empty_eq_uniformOracle,
        Nat.cast_zero, zero_div, zero_add] at hb hh ⊢
      simpa only [NNReal.coe_one, one_mul] using hb.trans hh
    exact hstep hS0 (A n) hHitn
  · filter_upwards [hg, hA, hHit d] with n hgn hAn hHitn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [Nat.cast_pow, NNReal.coe_one, one_mul, NNReal.coe_mul, NNReal.coe_pow,
        NNReal.coe_natCast] using
      airom_saltedDhke_le_hit_of_le (g n) hgn (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hHitn O σ)

/-- **Conditional Asymptotic `AI-ROM` Salted Hashed-DH Security (CDH hypothesis).**
`AIROMAdversary` is computationally unbounded, and `hCdh` bounds the proof-built reduction
`saltedDhkeToCdh` without an efficiency certificate. No lower-bound hypothesis on `|Salt n|` is
required; the polynomial-factor bit-fixing budget family is
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)`. -/
public theorem negligible_airom_saltedDhke_of_cdh_le
    (hg : ∀ᶠ n in Filter.atTop, Function.Injective fun c : ZMod (q n) => c • g n)
    (hT : PolynomiallyBounded T)
    (hSQ : Negligible fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ 2))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, AIROMAdversary (SaltedDhkeDomain (Salt n) (G n)) (R n) (S n)
      (SaltedDhkeChallenge (Salt n) (G n) (R n)) Bool)
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hCdh : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedDhkeDomain (Salt n) (G n)) (R n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability (evalAgainstOracle O.toPMF
          (saltedDhkeCdhExperiment (q n) (g n) (saltedDhkeToCdh (T n) ((A n).online σ)))) ≤
          ε d n) :
    Negligible fun n =>
      Game.advantage (saltedDhkeRealGame (q n) (g n) (A n))
        (saltedDhkeIdealGame (q n) (g n) (A n)) :=
  negligible_airom_saltedDhke_of_hit_le g hg hT hSQ
    (ε := fun d n => (T n : ℝ≥0) * ε d n)
    (fun d => (hε d).polynomiallyBounded_mul hT) A hA fun d => by
    filter_upwards [hA, hCdh d] with n hAn hCn O σ
    exact NNReal.coe_le_coe.mp <| by
      have h1 := saltedDhkeHit_le_mul_cdh (q := q n) (g n) O.toPMF ((A n).online σ)
        (hAn.online_bounded σ)
      have h2 := NNReal.coe_le_coe.mpr (hCn O σ)
      rw [bfromGame_eq]
      simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
        h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

end Asymptotic

end Cslib.Crypto.AIROM
