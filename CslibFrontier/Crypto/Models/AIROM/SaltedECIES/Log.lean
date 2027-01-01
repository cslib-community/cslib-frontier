/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Internal Oracle-Query Logging Helper for Salted Hashed-ElGamal / ECIES

Defines `logExec`, which executes a `ProbOracleComp (fun _ : D => R) α` while prepending every
external oracle query to a `List D` inside `ProbOracleComp` (without changing oracle replies or
query counts). Proves exact length bounds and equality with the sticky-latch hit probability of
`Cslib.OracleComp.latchHandler`. Internal helper module for
`CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Security`.
-/

namespace Cslib.Crypto.AIROM.SaltedECIES

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal

/-- Execute `p` while prepending each external oracle query to `init`. -/
@[expose] public def logExec {D R α : Type} (p : ProbOracleComp (fun _ : D => R) α)
    (init : List D) : ProbOracleComp (fun _ : D => R) (α × List D) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (OracleComp.query (Sum.inl m)))
      (fun d log => (fun r => (r, d :: log)) <$> OracleComp.query (Sum.inr d))) p).run init

/-- `logExec` leaves `pure a` and the log unchanged. -/
@[simp] public theorem logExec_pure {D R α : Type} (a : α) (init : List D) :
    logExec (D := D) (R := R) (pure a) init = pure (a, init) := rfl

/-- `logExec` threads the accumulated log across `bind`. -/
@[simp] public theorem logExec_bind {D R α β : Type} (p : ProbOracleComp (fun _ : D => R) α)
    (cont : α → ProbOracleComp (fun _ : D => R) β) (init : List D) :
    logExec (p >>= cont) init = logExec p init >>= fun z => logExec (cont z.1) z.2 := by
  simp only [logExec, OracleComp.interpret_bind]
  rfl

/-- `logExec` forwards a private coin-flip query `Sum.inl m` without logging it. -/
public theorem logExec_query_inl {D R α : Type} (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : D => R) α) (init : List D) :
    logExec (OracleComp.query (Sum.inl m) >>= cont) init =
      OracleComp.query (Sum.inl m) >>= fun a => logExec (cont a) init := by
  rw [logExec_bind]
  unfold logExec
  simp only [OracleComp.interpret_query, OracleComp.sumHandler, StateT.lift, StateT.run,
    bind_assoc, pure_bind]

/-- `logExec` forwards an external query `Sum.inr d` and prepends `d` to the log. -/
public theorem logExec_query_inr {D R α : Type} (d : D)
    (cont : R → ProbOracleComp (fun _ : D => R) α) (init : List D) :
    logExec (OracleComp.query (Sum.inr d) >>= cont) init =
      OracleComp.query (Sum.inr d) >>= fun r => logExec (cont r) (d :: init) := by
  rw [logExec_bind]
  unfold logExec
  simp only [OracleComp.interpret_query, OracleComp.sumHandler, StateT.run,
    bind_assoc, pure_bind, map_eq_pure_bind]

/-- `logExec` preserves the external query budget of `p`. -/
public theorem isQueryBounded_logExec {D R α : Type} {p : ProbOracleComp (fun _ : D => R) α}
    {k : ℕ} (hp : p.IsQueryBounded k) (init : List D) :
    (logExec p init).IsQueryBounded k := by
  induction hp generalizing init with
  | pure a n => exact .pure (a, init) n
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      rw [logExec_query_inl]
      exact ((OracleComp.IsCostBounded.query (Sum.inl m)).bind fun a => ih a init).mono (by simp)
    | inr d =>
      rw [logExec_query_inr]
      exact ((OracleComp.IsCostBounded.query (Sum.inr d)).bind fun r =>
        ih r (d :: init)).mono (by simp [Nat.add_comm])

/-- Every supported run of `logExec p init` appends at most `k` entries when `p` is `k`-bounded. -/
public theorem length_logExec_le {D R α : Type} (H : D → R)
    {p : ProbOracleComp (fun _ : D => R) α} {k : ℕ} (hp : p.IsQueryBounded k)
    (init : List D) {z : α × List D}
    (hz : z ∈ (ProbComp.eval ((logExec p init).run fun x => pure (H x))).support) :
    z.2.length ≤ init.length + k := by
  induction hp generalizing init with
  | pure a n =>
    simp only [logExec_pure, run_pure, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    simp
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      rw [logExec_query_inl, run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨a, _, ha⟩ := hz
      simpa only [Sum.elim_inl, add_zero] using ih a init ha
    | inr d =>
      rw [logExec_query_inr, run_bind,
        show OracleComp.query (Sum.inr d) = ProbOracleComp.query d from rfl,
        run_query, pure_bind] at hz
      have h := ih (H d) (d :: init) hz
      simp only [List.length_cons, Sum.elim_inr] at h ⊢
      omega

/-- The probability that `qStar` appears in the `logExec` log equals the sticky-latch hit
probability of `OracleComp.latchHandler`. -/
public theorem prob_mem_logExec_eq_latch {D R α : Type} [DecidableEq D]
    (H : D → R) (qStar : D) (p : ProbOracleComp (fun _ : D => R) α) (init : List D) :
    ((ProbComp.eval ((logExec p init).run fun x => pure (H x))).toOuterMeasure
        {z | qStar ∈ z.2}).toReal =
      ((runWith (OracleComp.latchHandler (fun x => PMF.pure (H x))
          (fun x _ => decide (x = qStar))) p (decide (qStar ∈ init))).toOuterMeasure
        {x | x.2 = true}).toReal := by
  congr 1
  induction p using OracleComp.induction generalizing init with
  | pure a =>
    by_cases h : qStar ∈ init <;> simp [logExec_pure, h, runWith_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      have hl := logExec_query_inl m cont init
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
          OracleComp.query (Sum.inl m) >>= cont from rfl, hl,
        run_bind, ProbComp.eval_bind, PMF.toOuterMeasure_bind_apply,
        runWith_bind,
        show OracleComp.query (Sum.inl m) =
          ProbOracleComp.sample (spec := fun _ : D => R) (ProbComp.unifFin m) from rfl,
        runWith_sample, PMF.bind_map, PMF.toOuterMeasure_bind_apply, run_sample]
      exact tsum_congr fun a => congrArg (_ * ·) (ih a init)
    | inr d =>
      have hl := logExec_query_inr d cont init
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr d)) cont =
          OracleComp.query (Sum.inr d) >>= cont from rfl, hl,
        run_bind, show OracleComp.query (Sum.inr d) = ProbOracleComp.query d from rfl,
        run_query, pure_bind, runWith_bind, runWith_query]
      have hb : (decide (qStar ∈ init) || decide (d = qStar)) = decide (qStar ∈ d :: init) := by
        simp [eq_comm, Bool.or_comm]
      simp only [OracleComp.latchHandler, hb, pmf_norm]
      exact ih (H d) (d :: init)

/-- Replacing an oracle `H` with `Function.update H qStar y` (averaged over `H ~ ν` and `y ~ U`)
shifts the output distribution of `post <$> loop y` by at most
`c * Game.succProbability (ν.bind bound)` whenever each `H`-slice query-log hit probability is at
most `c * Game.succProbability (bound H)`. -/
public theorem advantage_bind_update_le_of_logExec {D R α : Type} [DecidableEq D]
    (ν : PMF (D → R)) (U : PMF R) (qStar : D)
    (loop : R → ProbOracleComp (fun _ : D => R) α) (post : α → Bool)
    (bound : (D → R) → PMF Bool) (c : ℝ) (hc : 0 ≤ c)
    (hbd : ∀ H, ((U.bind fun y =>
      (ProbComp.eval ((logExec (loop y) []).run fun d => pure (H d))).map Prod.snd
      ).toOuterMeasure {l | qStar ∈ l}).toReal ≤ c * (Game.succProbability (bound H) : ℝ)) :
    (Game.advantage
      (ν.bind fun H => U.bind fun y =>
        (ProbComp.eval ((loop y).run fun d => pure (Function.update H qStar y d))).map post)
      (ν.bind fun H => U.bind fun y =>
        (ProbComp.eval ((loop y).run fun d => pure (H d))).map post) : ℝ) ≤
    c * (Game.succProbability (ν.bind bound) : ℝ) := by
  have hslice (H : D → R) :
      (U.bind fun y =>
        (ProbComp.eval ((logExec (loop y) []).run fun d => pure (H d))).map Prod.snd
        ).toOuterMeasure {l | qStar ∈ l} ≤ ENNReal.ofReal c * bound H true := by
    have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c))
      (PMF.apply_ne_top (bound H) true)
    refine (ENNReal.toReal_le_toReal (PMF.toOuterMeasure_ne_top _ _) hfin).mp ?_
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← Game.coe_succProbability]
      using hbd H
  have hle : (Game.advantage
      (ν.bind fun H => U.bind fun y =>
        (ProbComp.eval ((loop y).run fun d => pure (Function.update H qStar y d))).map post)
      (ν.bind fun H => U.bind fun y =>
        (ProbComp.eval ((loop y).run fun d => pure (H d))).map post) : ℝ≥0∞) ≤
      ENNReal.ofReal c * (ν.bind bound) true := by
    refine (Game.coe_advantage_bind_le_tsum ν _ _).trans <|
      (tsum_le_tsum fun H => mul_le_mul_right ?_ _).trans_eq (by
        simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun _ => mul_left_comm _ _ _)
    refine (Game.coe_advantage_bind_le_tsum U _ _).trans <|
      (tsum_le_tsum (g := fun y => U y * (ProbComp.eval ((logExec (loop y) []).run
        fun d => pure (H d))).toOuterMeasure {z | qStar ∈ z.2}) fun y =>
          mul_le_mul_right ?_ _).trans ?_
    · have hc' := ((ProbOracleComp.identicalUntilBad_latchHandler (fun d => PMF.pure (H d))
        (fun d => PMF.pure (Function.update H qStar y d)) (fun d _ => decide (d = qStar))
        fun d _ hd => by simp [Function.update_of_ne (show d ≠ qStar by simpa using hd)]
        ).closeTo_run (loop y) false).map Prod.fst
      rw [runWith_latchHandler_map_fst, runWith_latchHandler_map_fst, interpret_pure_eq_eval_run,
        interpret_pure_eq_eval_run] at hc'
      exact (Game.coe_advantage_map_le_of_closeTo hc'.symm post).trans_eq <|
        (ENNReal.toReal_eq_toReal_iff' (PMF.toOuterMeasure_ne_top _ _)
          (PMF.toOuterMeasure_ne_top _ _)).mp <| by
          simpa only [List.not_mem_nil, decide_false] using
            (prob_mem_logExec_eq_latch H qStar (loop y) []).symm
    · refine (le_of_eq ?_).trans (hslice H)
      rw [PMF.toOuterMeasure_bind_apply]
      simp only [PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.coe_toReal,
    ← Game.coe_succProbability] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) (PMF.apply_ne_top _ _))
      hle

/-- Sampling a uniformly random index in `Fin (m + 1)` from a list distribution supported on lists
of length at most `m + 1` recovers `proj qStar` with probability at least
`(m + 1)⁻¹ * Pr[qStar ∈ l]`. -/
public theorem prob_mem_le_mul_pickLog {D W : Type} [DecidableEq W]
    {m : ℕ} (μ : PMF (List D)) (hsupp : ∀ l ∈ μ.support, l.length ≤ m + 1)
    (qStar : D) (proj : D → W) (d0 : W) :
    (μ.toOuterMeasure {l | qStar ∈ l}).toReal ≤ ((m + 1 : ℕ) : ℝ) *
      (Game.succProbability ((μ.bind fun l => (PMF.uniformOfFintype (Fin (m + 1))).bind fun i =>
        PMF.pure (if hi : i.val < l.length then proj l[i.val] else d0)).map
        (fun w => decide (w = proj qStar))) : ℝ) := by
  have h : μ.toOuterMeasure {l | qStar ∈ l} ≤ ((m + 1 : ℕ) : ℝ≥0∞) *
      (μ.bind fun l => (PMF.uniformOfFintype (Fin (m + 1))).bind fun i =>
        PMF.pure (if hi : i.val < l.length then proj l[i.val] else d0)).map
        (fun w => decide (w = proj qStar)) true := by
    rw [PMF.toOuterMeasure_apply, PMF.map_bind, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun l => ?_
    by_cases hs : l ∈ μ.support
    · by_cases hm : qStar ∈ l
      · have hlen := hsupp l hs
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hm
        rw [Set.indicator_of_mem hm, mul_left_comm]
        refine (mul_one (μ l)).symm.le.trans (mul_le_mul_right ?_ _)
        rw [PMF.map_bind, show ((m + 1 : ℕ) : ℝ≥0∞) * _ = ∑ a : Fin (m + 1),
            (PMF.map (fun w => decide (w = proj qStar))
              (PMF.pure (if hi : a.val < l.length then proj l[a.val] else d0))) true by
          simpa only [Fintype.card_fin] using Probability.PMF.card_mul_uniformOfFintype_bind_apply
            (fun a : Fin (m + 1) => PMF.map (fun w => decide (w = proj qStar))
              (PMF.pure (if hi : a.val < l.length then proj l[a.val] else d0))) true]
        exact (by simp [hj, hget] : (1 : ℝ≥0∞) ≤ _).trans
          (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ (⟨j, by omega⟩ : Fin _)))
      · simp [hm]
    · rw [Set.indicator_apply_eq_zero.mpr fun _ => (PMF.apply_eq_zero_iff μ l).mpr hs]
      exact bot_le
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Game.coe_succProbability] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) h

end Cslib.Crypto.AIROM.SaltedECIES
