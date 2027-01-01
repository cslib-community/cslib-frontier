/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Event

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
open scoped ENNReal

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

end Cslib.Crypto.AIROM.SaltedECIES
