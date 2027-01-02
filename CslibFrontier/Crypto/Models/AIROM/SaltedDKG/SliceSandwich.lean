/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDKG.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Slice-Planting Sandwich Helpers for Salted DKG (`Internal`)

Provides the two-sided `evalNoHit`/`evalFlag` sandwich over `SaltedSlice.plantOracle` and
`SimulateState.logHandler` used by `CslibFrontier.Crypto.Models.AIROM.SaltedDKG.BFROM` to prove
`bfrom_saltedDKG_le_hit` without a factor-of-2 loss.
-/

namespace Cslib.Crypto.AIROM.SaltedDKG.Internal

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open scoped Probability

variable {Salt F Info Out : Type} [DecidableEq Salt] [DecidableEq F]

/-- Run `p` against `flagKeyOracle H a sk` from `s`, returning `false` on hit and `next` else. -/
public def evalNoHit {α : Type} (H : SaltedDKGDomain Salt F Info → Out) (a : Salt) (sk : F)
    (s : Bool) (p : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α)
    (next : α → ProbComp Bool) : ProbComp Bool :=
  (ProbOracleComp.runState p (flagKeyOracle H a sk)).run s >>=
    fun vh => if vh.2 then pure false else next vh.1

private theorem evalNoHit_query_inr {α : Type} (H : SaltedDKGDomain Salt F Info → Out) (a : Salt)
    (sk : F) (s : Bool) (q : SaltedDKGDomain Salt F Info)
    (cont : Out → ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α)
    (next : α → ProbComp Bool) :
    evalNoHit H a sk s (OracleComp.query (Sum.inr q) >>= cont) next =
      evalNoHit H a sk (s || decide (q.1 = a ∧ q.2.1 = sk)) (cont (H q)) next := by
  change evalNoHit H a sk s (ProbOracleComp.query q >>= cont) next = _
  rw [evalNoHit, runState_bind, runState_query, evalNoHit]
  congr 1

private theorem evalFlag_query_inr' {α : Type} (H : SaltedDKGDomain Salt F Info → Out) (a : Salt)
    (sk : F) (s : Bool) (q : SaltedDKGDomain Salt F Info)
    (cont : Out → ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α)
    (next : α → ProbComp Bool) :
    evalFlag H a sk s (OracleComp.query (Sum.inr q) >>= cont) next =
      evalFlag H a sk (s || decide (q.1 = a ∧ q.2.1 = sk)) (cont (H q)) next := by
  change evalFlag H a sk s (ProbOracleComp.query q >>= cont) next = _
  rw [evalFlag, runState_bind, runState_query, evalFlag]
  congr 1

private theorem prob_evalNoHit_inl {α : Type} (H : SaltedDKGDomain Salt F Info → Out) (a : Salt)
    (sk : F) (s : Bool) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α)
    (next : α → ProbComp Bool) :
    Pr[evalNoHit H a sk s (OracleComp.query (Sum.inl m) >>= cont) next] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[evalNoHit H a sk s (cont c) next] := by
  have heq : evalNoHit H a sk s (OracleComp.query (Sum.inl m) >>= cont) next =
      ProbComp.unifFin m >>= fun c => evalNoHit H a sk s (cont c) next := by
    simp only [evalNoHit, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]

private theorem evalNoHit_true {α : Type} (H : SaltedDKGDomain Salt F Info → Out) (a : Salt)
    (sk : F) (p : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α)
    (next : α → ProbComp Bool) :
    Pr[evalNoHit H a sk true p next] = 0 := by
  induction p using OracleComp.induction with
  | pure v => simp [evalNoHit, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[evalNoHit H a sk true (OracleComp.query (Sum.inl m) >>= cont) next] = 0
      rw [prob_evalNoHit_inl]
      simp_rw [ih]
      simp
    | inr q =>
      change Pr[evalNoHit H a sk true (OracleComp.query (Sum.inr q) >>= cont) next] = 0
      rw [evalNoHit_query_inr, Bool.true_or]
      exact ih (H q)

private theorem prob_evalNoHit_inr {α : Type} (H : SaltedDKGDomain Salt F Info → Out) (a : Salt)
    (sk : F) (qa : Salt) (qk : F) (qx : Info)
    (cont : Out → ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α)
    (next : α → ProbComp Bool) :
    Pr[evalNoHit H a sk false (OracleComp.query (Sum.inr (qa, qk, qx)) >>= cont) next] =
      if qa = a ∧ qk = sk then 0 else Pr[evalNoHit H a sk false (cont (H (qa, qk, qx))) next] := by
  rw [evalNoHit_query_inr, Bool.false_or]
  by_cases h : qa = a ∧ qk = sk <;> simp [h, evalNoHit_true]

private theorem evalNoHit_sandwich {α : Type} (H : SaltedDKGDomain Salt F Info → Out)
    (f : Info → Out) (a : Salt) (sk : F)
    {p : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α}
    (c : α → ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool)
    (nextNo nextHit : α → ProbComp Bool)
    (hlo : ∀ v, Pr[nextNo v] ≤ Pr[(c v).run fun x => pure (plantOracle a sk H f x)])
    (hhi : ∀ v, Pr[(c v).run fun x => pure (plantOracle a sk H f x)] ≤
      Pr[nextNo v] + Pr[nextHit v]) :
    Pr[evalNoHit H a sk false p nextNo] ≤
        Pr[(p >>= c).run fun x => pure (plantOracle a sk H f x)] ∧
      Pr[(p >>= c).run fun x => pure (plantOracle a sk H f x)] ≤
        Pr[evalNoHit H a sk false p nextNo] + Pr[evalFlag H a sk false p nextHit] := by
  induction p using OracleComp.induction with
  | pure v =>
    simpa [evalNoHit, evalFlag, runState_pure, pure_bind] using ⟨hlo v, hhi v⟩
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[evalNoHit H a sk false (OracleComp.query (Sum.inl m) >>= cont) nextNo] ≤
          Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= fun v => cont v >>= c) _] ∧
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= fun v => cont v >>= c) _] ≤
          Pr[evalNoHit H a sk false (OracleComp.query (Sum.inl m) >>= cont) nextNo] +
            Pr[evalFlag H a sk false (OracleComp.query (Sum.inl m) >>= cont) nextHit]
      rw [prob_evalNoHit_inl, prob_evalFlag_inl, prob_run_query_inl,
        ← mul_add, ← Finset.sum_add_distrib]
      exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (ih i).1) (by positivity),
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (ih i).2) (by positivity)⟩
    | inr q =>
      rcases q with ⟨qa, qk, qx⟩
      change Pr[evalNoHit H a sk false
            (OracleComp.query (Sum.inr (qa, qk, qx)) >>= cont) nextNo] ≤
          Pr[ProbOracleComp.run
            (OracleComp.query (Sum.inr (qa, qk, qx)) >>= fun v => cont v >>= c) _] ∧
        Pr[ProbOracleComp.run
            (OracleComp.query (Sum.inr (qa, qk, qx)) >>= fun v => cont v >>= c) _] ≤
          Pr[evalNoHit H a sk false
            (OracleComp.query (Sum.inr (qa, qk, qx)) >>= cont) nextNo] +
          Pr[evalFlag H a sk false
            (OracleComp.query (Sum.inr (qa, qk, qx)) >>= cont) nextHit]
      rw [prob_evalNoHit_inr, prob_evalFlag_inr, prob_run_query_inr]
      by_cases hqk : qa = a ∧ qk = sk
      · rw [ite_eq_left hqk, ite_eq_left hqk, zero_add]
        exact ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩
      · rw [ite_eq_right hqk, ite_eq_right hqk,
          show plantOracle a sk H f (qa, qk, qx) = H (qa, qk, qx) by simp [plantOracle, hqk]]
        exact ih (H (qa, qk, qx))

private theorem prob_log_eq_evalFlag {α : Type}
    (H : SaltedDKGDomain Salt F Info → Out) (a : Salt) (sk : F)
    (p : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α)
    (log : List (SaltedDKGDomain Salt F Info × Out))
    (next : α → List (SaltedDKGDomain Salt F Info × Out) →
      ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool)
    (nextFlag : α → ProbComp Bool)
    (hnextT : ∀ v l, l.any (fun (q, _) => decide (q.1 = a ∧ q.2.1 = sk)) = true →
      Pr[(next v l).run fun x => pure (H x)] = 1)
    (hnextF : ∀ v l, l.any (fun (q, _) => decide (q.1 = a ∧ q.2.1 = sk)) = false →
      Pr[(next v l).run fun x => pure (H x)] = Pr[nextFlag v]) :
    Pr[((simulateState logHandler p).run log >>= fun (v, l) => next v l).run fun x => pure (H x)] =
      Pr[evalFlag H a sk (log.any fun (q, _) => decide (q.1 = a ∧ q.2.1 = sk)) p nextFlag] := by
  induction p using OracleComp.induction generalizing log with
  | pure v =>
    simp only [simulateState_pure, StateT.run_pure, pure_bind, evalFlag, runState_pure]
    cases hl : log.any (fun (q, _) => decide (q.1 = a ∧ q.2.1 = sk))
    · simpa [hl] using hnextF v log hl
    · simpa [evalFlag_true] using hnextT v log hl
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      have hL : ((simulateState logHandler (OracleComp.query (Sum.inl m) >>= cont)).run log >>=
          fun (v, l) => next v l) =
          OracleComp.query (Sum.inl m) >>= fun c =>
            (simulateState logHandler (cont c)).run log >>= fun (v, l) => next v l := by
        simp only [simulateState_bind, StateT.run_bind, bind_assoc]
        rfl
      change Pr[ProbOracleComp.run ((simulateState logHandler
          (OracleComp.query (Sum.inl m) >>= cont)).run log >>= fun (v, l) => next v l) _] =
        Pr[evalFlag H a sk _ (OracleComp.query (Sum.inl m) >>= cont) nextFlag]
      rw [hL, prob_run_query_inl, prob_evalFlag_inl]
      exact congrArg _ (Finset.sum_congr rfl fun c _ => ih c log)
    | inr q =>
      change Pr[ProbOracleComp.run ((simulateState logHandler
          (OracleComp.query (Sum.inr q) >>= cont)).run log >>= fun (v, l) => next v l) _] =
        Pr[evalFlag H a sk _ (OracleComp.query (Sum.inr q) >>= cont) nextFlag]
      have hstep : (simulateState logHandler (OracleComp.query (Sum.inr q) >>= cont)).run log =
          OracleComp.query (Sum.inr q) >>= fun r =>
            (simulateState logHandler (cont r)).run (log ++ [(q, r)]) := by
        simp only [simulateState_bind, StateT.run_bind]
        change (ProbOracleComp.query q >>= fun r => pure (r, log ++ [(q, r)])) >>= _ = _
        simp only [bind_assoc, pure_bind]
        rfl
      rw [hstep, bind_assoc, prob_run_query_inr, evalFlag_query_inr']
      have hupd : (log ++ [(q, H q)]).any (fun (q', _) => decide (q'.1 = a ∧ q'.2.1 = sk)) =
          (log.any (fun (q', _) => decide (q'.1 = a ∧ q'.2.1 = sk)) ||
            decide (q.1 = a ∧ q.2.1 = sk)) := by
        simp [List.any_append]
      rw [← hupd]
      exact ih (H q) (log ++ [(q, H q)])

private theorem prob_log_any_eq_evalFlag {α : Type}
    (H : SaltedDKGDomain Salt F Info → Out) (a : Salt) (sk : F)
    (p : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α)
    (log : List (SaltedDKGDomain Salt F Info × Out)) :
    Pr[((simulateState logHandler p).run log >>= fun (_, l) =>
        pure (l.any fun (q, _) => decide (q.1 = a ∧ q.2.1 = sk))).run fun x => pure (H x)] =
      Pr[evalFlag H a sk (log.any fun (q, _) => decide (q.1 = a ∧ q.2.1 = sk)) p
        (fun _ => pure false)] :=
  prob_log_eq_evalFlag H a sk p log
    (fun _ l => pure (l.any fun (q, _) => decide (q.1 = a ∧ q.2.1 = sk)))
    (fun _ => pure false)
    (fun _ _ hl => by simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply, hl, ↓reduceIte,
      ENNReal.toReal_one])
    (fun _ _ hl => by simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply, hl,
      Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero])

private theorem sum_uniformOracle_eval [Fintype Info] [DecidableEq Info]
    [Fintype Out] [Nonempty Out] (info : Info) (g : Out → ℝ) :
    ∑ f : Info → Out, (uniformOracle Info Out f).toReal * g (f info) =
      ∑ u : Out, (PMF.uniformOfFintype Out u).toReal * g u := by
  have hm := Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Info => Out) info
  rw [← Probability.PMF.sum_map_mul (uniformOracle Info Out) (fun f => f info) g,
    show uniformOracle Info Out = PMF.uniformOfFintype (Info → Out) from rfl, hm]

private theorem sum_evalNoHit_avg [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out]
    {α : Type} (H : SaltedDKGDomain Salt F Info → Out) (a : Salt) (sk : F)
    (p : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α) (s : Bool)
    (gF : (Info → Out) → α → ProbComp Bool) (g : α → ProbComp Bool)
    (hg : ∀ v, ∑ f, (uniformOracle Info Out f).toReal * Pr[gF f v] = Pr[g v]) :
    ∑ f, (uniformOracle Info Out f).toReal * Pr[evalNoHit H a sk s p (gF f)] =
      Pr[evalNoHit H a sk s p g] := by
  induction p using OracleComp.induction generalizing s with
  | pure v =>
    cases s
    · simpa [evalNoHit, runState_pure, pure_bind] using hg v
    · simp [evalNoHit, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change ∑ f, _ * Pr[evalNoHit H a sk s (OracleComp.query (Sum.inl m) >>= cont) (gF f)] =
        Pr[evalNoHit H a sk s (OracleComp.query (Sum.inl m) >>= cont) g]
      rw [prob_evalNoHit_inl H a sk s m cont g]
      simp_rw [prob_evalNoHit_inl H a sk s m cont, mul_left_comm _ ((m + 1 : ℕ) : ℝ)⁻¹,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum, ih c s]
    | inr q =>
      change ∑ f, _ * Pr[evalNoHit H a sk s (OracleComp.query (Sum.inr q) >>= cont) (gF f)] =
        Pr[evalNoHit H a sk s (OracleComp.query (Sum.inr q) >>= cont) g]
      rw [evalNoHit_query_inr H a sk s q cont g]
      simp_rw [evalNoHit_query_inr H a sk s q cont]
      exact ih (H q) _

private theorem sum_evalFlag_avg [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out]
    {α : Type} (H : SaltedDKGDomain Salt F Info → Out) (a : Salt) (sk : F)
    (p : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α) (s : Bool)
    (gF : (Info → Out) → α → ProbComp Bool) (g : α → ProbComp Bool)
    (hg : ∀ v, ∑ f, (uniformOracle Info Out f).toReal * Pr[gF f v] = Pr[g v]) :
    ∑ f, (uniformOracle Info Out f).toReal * Pr[evalFlag H a sk s p (gF f)] =
      Pr[evalFlag H a sk s p g] := by
  induction p using OracleComp.induction generalizing s with
  | pure v =>
    cases s
    · simpa [evalFlag, runState_pure, pure_bind] using hg v
    · simp [evalFlag, runState_pure, Probability.PMF.sum_toReal]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change ∑ f, _ * Pr[evalFlag H a sk s (OracleComp.query (Sum.inl m) >>= cont) (gF f)] =
        Pr[evalFlag H a sk s (OracleComp.query (Sum.inl m) >>= cont) g]
      rw [prob_evalFlag_inl H a sk s m cont g]
      simp_rw [prob_evalFlag_inl H a sk s m cont, mul_left_comm _ ((m + 1 : ℕ) : ℝ)⁻¹,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum, ih c s]
    | inr q =>
      change ∑ f, _ * Pr[evalFlag H a sk s (OracleComp.query (Sum.inr q) >>= cont) (gF f)] =
        Pr[evalFlag H a sk s (OracleComp.query (Sum.inr q) >>= cont) g]
      rw [evalFlag_query_inr' H a sk s q cont g]
      simp_rw [evalFlag_query_inr' H a sk s q cont]
      exact ih (H q) _

private theorem prob_saltedDKGLogBody_eq_evalFlag {Party G State : Type}
    [Field F] [Fintype Party]
    [Fintype Out] [Nonempty Out]
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (H : SaltedDKGDomain Salt F Info → Out) :
    Pr[(saltedDKGLogBody params I view (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B).run
        fun x => pure (H x)] =
      Pr[evalFlag H a sk false (B ⟨view, none⟩) fun
        | .guess _ => pure false
        | .derive _ st' =>
          ($ᵗ Out) >>= fun u =>
            evalFlag H a sk false (B ⟨view, some (st', u)⟩) (fun _ => pure false)] := by
  let nextL : SaltedDKGQuery Info State → List (SaltedDKGDomain Salt F Info × Out) →
      ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool
    | .guess _, l => pure (l.any fun (q, _) => decide (q.1 = a ∧ q.2.1 = sk))
    | .derive _ st', l => ProbOracleComp.sample ($ᵗ Out) >>= fun u =>
        (simulateState logHandler (B ⟨view, some (st', u)⟩)).run l >>= fun (_, l₂) =>
          pure (l₂.any fun (q, _) => decide (q.1 = a ∧ q.2.1 = sk))
  let nextF : SaltedDKGQuery Info State → ProbComp Bool
    | .guess _ => pure false
    | .derive _ st' => ($ᵗ Out) >>= fun u =>
        evalFlag H a sk false (B ⟨view, some (st', u)⟩) (fun _ => pure false)
  have heq : saltedDKGLogBody params I view (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B =
      ((simulateState logHandler (B ⟨view, none⟩)).run [] >>= fun (v, l) => nextL v l) := by
    unfold saltedDKGLogBody
    exact congrArg (_ >>= ·) (funext fun (v, l) => by cases v <;> rfl)
  have heqF : (fun q : SaltedDKGQuery Info State =>
      match q with
      | .guess _ => pure false
      | .derive _ st' => ($ᵗ Out) >>= fun u =>
          evalFlag H a sk false (B ⟨view, some (st', u)⟩) (fun _ => pure false)) = nextF :=
    funext fun q => by cases q <;> rfl
  rw [heq, heqF]
  refine prob_log_eq_evalFlag H a sk (B ⟨view, none⟩) [] nextL nextF ?_ ?_
  · rintro (⟨_, st'⟩ | ⟨_⟩) l hl
    · simp only [nextL, run_bind, run_sample, ProbComp.probability_bind]
      refine (Finset.sum_congr rfl fun u _ => mul_eq_mul_left_iff.mpr (Or.inl ?_)).trans
        (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
      rw [← run_bind]
      exact (prob_log_any_eq_evalFlag H a sk (B ⟨view, some (st', u)⟩) l).trans
        (by rw [hl, evalFlag_true])
    · simp only [nextL, run_pure, ProbComp.eval_pure, PMF.pure_apply, hl, ↓reduceIte,
        ENNReal.toReal_one]
  · rintro (⟨_, st'⟩ | ⟨_⟩) l hl
    · simp only [nextL, nextF, run_bind, run_sample, ProbComp.probability_bind]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← run_bind]
      exact congrArg _ ((prob_log_any_eq_evalFlag H a sk (B ⟨view, some (st', u)⟩) l).trans
        (by rw [hl]))
    · simp only [nextL, nextF, run_pure, ProbComp.eval_pure, PMF.pure_apply, hl,
        Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]

private theorem sandwich_round2 {Party G State : Type}
    [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (H : SaltedDKGDomain Salt F Info → Out) (f : Info → Out) (st' : State) (u : Out) :
    Pr[evalNoHit H a sk false (B ⟨view, some (st', u)⟩)
          fun | .guess b => pure b | .derive _ _ => pure false] ≤
        Pr[(B ⟨view, some (st', u)⟩ >>= fun
          | .guess b => pure b | .derive _ _ => pure false).run
          fun x => pure (plantOracle a sk H f x)] ∧
      Pr[(B ⟨view, some (st', u)⟩ >>= fun
          | .guess b => pure b | .derive _ _ => pure false).run
          fun x => pure (plantOracle a sk H f x)] ≤
        Pr[evalNoHit H a sk false (B ⟨view, some (st', u)⟩)
            fun | .guess b => pure b | .derive _ _ => pure false] +
          Pr[evalFlag H a sk false (B ⟨view, some (st', u)⟩) (fun _ => pure false)] :=
  evalNoHit_sandwich H f a sk _ _ _
    (fun r => by cases r <;> simp [run_pure])
    (fun r => by cases r <;> simp [run_pure])

private noncomputable abbrev dkgNextNo {Party G State : Type}
    [Field F] [Fintype Party]
    [Fintype Out] [Nonempty Out]
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (H : SaltedDKGDomain Salt F Info → Out) : SaltedDKGQuery Info State → ProbComp Bool
  | .guess b => pure b
  | .derive _ st' => ($ᵗ Out) >>= fun u => evalNoHit H a sk false (B ⟨view, some (st', u)⟩)
      fun | .guess b => pure b | .derive _ _ => pure false

private abbrev dkgNextNoF {Party G State : Type}
    [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (H : SaltedDKGDomain Salt F Info → Out) (f : Info → Out) :
    SaltedDKGQuery Info State → ProbComp Bool
  | .guess b => pure b
  | .derive info st' => evalNoHit H a sk false (B ⟨view, some (st', f info)⟩)
      fun | .guess b => pure b | .derive _ _ => pure false

private noncomputable abbrev dkgNextHit {Party G State : Type}
    [Field F] [Fintype Party]
    [Fintype Out] [Nonempty Out]
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (H : SaltedDKGDomain Salt F Info → Out) : SaltedDKGQuery Info State → ProbComp Bool
  | .guess _ => pure false
  | .derive _ st' => ($ᵗ Out) >>= fun u =>
      evalFlag H a sk false (B ⟨view, some (st', u)⟩) (fun _ => pure false)

private abbrev dkgNextHitF {Party G State : Type}
    [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (H : SaltedDKGDomain Salt F Info → Out) (f : Info → Out) :
    SaltedDKGQuery Info State → ProbComp Bool
  | .guess _ => pure false
  | .derive info st' => evalFlag H a sk false (B ⟨view, some (st', f info)⟩) (fun _ => pure false)

private theorem sandwich_real_body {Party G State : Type}
    [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (H : SaltedDKGDomain Salt F Info → Out) (f : Info → Out) :
    Pr[evalNoHit H a sk false (B ⟨view, none⟩) (dkgNextNoF params I a sk view B H f)] ≤
        Pr[(saltedDKGRealBody params I a sk view B).run fun x => pure (plantOracle a sk H f x)] ∧
      Pr[(saltedDKGRealBody params I a sk view B).run fun x => pure (plantOracle a sk H f x)] ≤
        Pr[evalNoHit H a sk false (B ⟨view, none⟩) (dkgNextNoF params I a sk view B H f)] +
          Pr[evalFlag H a sk false (B ⟨view, none⟩) (dkgNextHitF params I a sk view B H f)] := by
  unfold saltedDKGRealBody
  refine evalNoHit_sandwich H f a sk (p := B ⟨view, none⟩) _ _ _ ?_ ?_
  · rintro (⟨info, st'⟩ | b)
    · change Pr[evalNoHit H a sk false (B ⟨view, some (st', f info)⟩) _] ≤
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inr (a, sk, info)) >>= fun key =>
          B ⟨view, some (st', key)⟩ >>= fun
            | .guess b => pure b | .derive _ _ => pure false)
          fun x => pure (plantOracle a sk H f x)]
      rw [prob_run_query_inr, show plantOracle a sk H f (a, sk, info) = f info by
        simp [plantOracle]]
      exact (sandwich_round2 params I a sk view B H f st' (f info)).1
    · simp [dkgNextNoF, run_pure]
  · rintro (⟨info, st'⟩ | b)
    · change Pr[ProbOracleComp.run (OracleComp.query (Sum.inr (a, sk, info)) >>= fun key =>
          B ⟨view, some (st', key)⟩ >>= fun
            | .guess b => pure b | .derive _ _ => pure false)
          fun x => pure (plantOracle a sk H f x)] ≤
        Pr[evalNoHit H a sk false (B ⟨view, some (st', f info)⟩) _] +
          Pr[evalFlag H a sk false (B ⟨view, some (st', f info)⟩) _]
      rw [prob_run_query_inr, show plantOracle a sk H f (a, sk, info) = f info by
        simp [plantOracle]]
      exact (sandwich_round2 params I a sk view B H f st' (f info)).2
    · simp [dkgNextNoF, dkgNextHitF, run_pure]

private theorem sandwich_ideal_body {Party G State : Type}
    [Field F] [Fintype Party]
    [Fintype Out] [Nonempty Out]
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (H : SaltedDKGDomain Salt F Info → Out) (f : Info → Out) :
    Pr[evalNoHit H a sk false (B ⟨view, none⟩) (dkgNextNo params I a sk view B H)] ≤
        Pr[(saltedDKGIdealBody params I view B).run fun x => pure (plantOracle a sk H f x)] ∧
      Pr[(saltedDKGIdealBody params I view B).run fun x => pure (plantOracle a sk H f x)] ≤
        Pr[evalNoHit H a sk false (B ⟨view, none⟩) (dkgNextNo params I a sk view B H)] +
          Pr[evalFlag H a sk false (B ⟨view, none⟩) (dkgNextHit params I a sk view B H)] := by
  unfold saltedDKGIdealBody
  refine evalNoHit_sandwich H f a sk (p := B ⟨view, none⟩) _ _ _ ?_ ?_
  · rintro (⟨_, st'⟩ | b)
    · simp only [dkgNextNo, run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform]
      refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [← run_bind]
      exact (sandwich_round2 params I a sk view B H f st' u).1
    · simp [dkgNextNo, run_pure]
  · rintro (⟨_, st'⟩ | b)
    · simp only [dkgNextNo, dkgNextHit, run_bind, run_sample, ProbComp.probability_bind,
        ProbComp.eval_uniform, ← Finset.sum_add_distrib, ← mul_add]
      refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [← run_bind]
      exact (sandwich_round2 params I a sk view B H f st' u).2
    · simp [dkgNextNo, dkgNextHit, run_pure]

/-- Tight slice-averaging bound comparing real and ideal DKG continuations on a planted
`(a, sk, ·)` slice without a factor-of-2 loss. -/
public theorem abs_avg_real_sub_ideal_le_hit {Party G State : Type}
    [Field F] [Fintype Party]
    [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out]
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (H : SaltedDKGDomain Salt F Info → Out) :
    |∑ f : Info → Out, (uniformOracle Info Out f).toReal *
        (Pr[(saltedDKGRealBody params I a sk view B).run fun x => pure (plantOracle a sk H f x)] -
         Pr[(saltedDKGIdealBody params I view B).run fun x => pure (plantOracle a sk H f x)])| ≤
      Pr[(saltedDKGLogBody params I view (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B).run
        fun x => pure (H x)] := by
  have havgNo := sum_evalNoHit_avg H a sk (B ⟨view, none⟩) false
    (dkgNextNoF params I a sk view B H) (dkgNextNo params I a sk view B H) fun
    | .guess _ => by simp [dkgNextNo, dkgNextNoF, ← Finset.sum_mul, Probability.PMF.sum_toReal]
    | .derive info st' => by
      dsimp only [dkgNextNo, dkgNextNoF]
      rw [ProbComp.probability_bind, ProbComp.eval_uniform]
      exact sum_uniformOracle_eval info fun u => Pr[evalNoHit H a sk false
        (B ⟨view, some (st', u)⟩) fun | .guess b => pure b | .derive _ _ => pure false]
  have havgHit := sum_evalFlag_avg H a sk (B ⟨view, none⟩) false
    (dkgNextHitF params I a sk view B H) (dkgNextHit params I a sk view B H) fun
    | .guess _ => by simp [dkgNextHit, dkgNextHitF]
    | .derive info st' => by
      dsimp only [dkgNextHit, dkgNextHitF]
      rw [ProbComp.probability_bind, ProbComp.eval_uniform]
      exact sum_uniformOracle_eval info fun u => Pr[evalFlag H a sk false
        (B ⟨view, some (st', u)⟩) (fun _ => pure false)]
  have hR (f : Info → Out) := sandwich_real_body params I a sk view B H f
  have hI (f : Info → Out) := sandwich_ideal_body params I a sk view B H f
  rw [prob_saltedDKGLogBody_eq_evalFlag params I a sk view B H]
  have hRlo : Pr[evalNoHit H a sk false (B ⟨view, none⟩) (dkgNextNo params I a sk view B H)] ≤
      ∑ f, (uniformOracle Info Out f).toReal *
        Pr[(saltedDKGRealBody params I a sk view B).run fun x => pure (plantOracle a sk H f x)] :=
    havgNo ▸ Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hR f).1 ENNReal.toReal_nonneg
  have hRhi : ∑ f, (uniformOracle Info Out f).toReal *
        Pr[(saltedDKGRealBody params I a sk view B).run fun x => pure (plantOracle a sk H f x)] ≤
      Pr[evalNoHit H a sk false (B ⟨view, none⟩) (dkgNextNo params I a sk view B H)] +
        Pr[evalFlag H a sk false (B ⟨view, none⟩) (dkgNextHit params I a sk view B H)] := by
    calc _ ≤ ∑ f, (uniformOracle Info Out f).toReal *
            (Pr[evalNoHit H a sk false (B ⟨view, none⟩) (dkgNextNoF params I a sk view B H f)] +
             Pr[evalFlag H a sk false (B ⟨view, none⟩) (dkgNextHitF params I a sk view B H f)]) :=
          Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hR f).2 ENNReal.toReal_nonneg
      _ = _ := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, havgNo, havgHit]
  have hIlo : Pr[evalNoHit H a sk false (B ⟨view, none⟩) (dkgNextNo params I a sk view B H)] ≤
      ∑ f, (uniformOracle Info Out f).toReal *
        Pr[(saltedDKGIdealBody params I view B).run fun x => pure (plantOracle a sk H f x)] := by
    calc _ = (∑ f, (uniformOracle Info Out f).toReal) *
            Pr[evalNoHit H a sk false (B ⟨view, none⟩) (dkgNextNo params I a sk view B H)] := by
          rw [Probability.PMF.sum_toReal, one_mul]
      _ = ∑ f, (uniformOracle Info Out f).toReal *
            Pr[evalNoHit H a sk false (B ⟨view, none⟩) (dkgNextNo params I a sk view B H)] :=
          Finset.sum_mul ..
      _ ≤ _ := Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hI f).1 ENNReal.toReal_nonneg
  have hIhi : ∑ f, (uniformOracle Info Out f).toReal *
        Pr[(saltedDKGIdealBody params I view B).run fun x => pure (plantOracle a sk H f x)] ≤
      Pr[evalNoHit H a sk false (B ⟨view, none⟩) (dkgNextNo params I a sk view B H)] +
        Pr[evalFlag H a sk false (B ⟨view, none⟩) (dkgNextHit params I a sk view B H)] :=
    (Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hI f).2 ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [DecidableEq Salt] [DecidableEq F] in
/-- A `0`-query computation run with `logHandler` from `[]` always leaves `[]` logged. -/
public theorem prob_simulateState_log_nil_of_zero {α : Type}
    {p : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α}
    (hp : p.IsQueryBounded 0) (H : SaltedDKGDomain Salt F Info → Out)
    (next : α → List (SaltedDKGDomain Salt F Info × Out) →
      ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool)
    (hnext : ∀ v, Pr[(next v []).run fun x => pure (H x)] = 0) :
    Pr[((simulateState logHandler p).run [] >>= fun (v, l) => next v l).run
        fun x => pure (H x)] = 0 := by
  have hgen {n : ℕ} {q : ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) α}
      (hq : q.IsQueryBounded n) (hn : n = 0)
      (l : List (SaltedDKGDomain Salt F Info × Out))
      (k : α → List (SaltedDKGDomain Salt F Info × Out) →
        ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool)
      (hk : ∀ v, Pr[(k v l).run fun x => pure (H x)] = 0) :
      Pr[((simulateState logHandler q).run l >>= fun (v, l') => k v l').run
          fun x => pure (H x)] = 0 := by
    induction hq generalizing l k with
    | pure v _ => simpa [simulateState_pure, StateT.run_pure] using hk v
    | liftBind spec cont m hle ih =>
      obtain ⟨hm, hspec⟩ := Nat.add_eq_zero_iff.mp hn
      cases spec with
      | inl d =>
        have hL : ((simulateState logHandler (OracleComp.query (Sum.inl d) >>= cont)).run l >>=
            fun (v, l') => k v l') =
            OracleComp.query (Sum.inl d) >>= fun c =>
              (simulateState logHandler (cont c)).run l >>= fun (v, l') => k v l' := by
          simp only [simulateState_bind, StateT.run_bind, bind_assoc]
          rfl
        rw [hL, prob_run_query_inl]
        simp_rw [ih _ hm l k hk]
        simp
      | inr _ => simp at hspec
  exact hgen hp rfl [] next hnext

end Cslib.Crypto.AIROM.SaltedDKG.Internal
