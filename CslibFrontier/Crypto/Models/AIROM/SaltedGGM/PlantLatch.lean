/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two-Point Oracle Planting and Latch Hit-Sum Bounds

Helper lemmas for `CslibFrontier.Crypto.Models.AIROM.SaltedGGM`: overwriting the two branch
coordinates `(a, false, u)` and `(a, true, u)` of a salted PRG oracle preserves `BitFixingOracle`
distributions when unfixed, differs from the original oracle by at most the sticky-latch hit
probability (`ProbOracleComp.identicalUntilBad_latchHandler`), and sums over `u : Seed` to at most
the program's query budget.
-/

namespace Cslib.Crypto.AIROM.SaltedGGM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

variable {Salt Seed : Type}

/-- Overwrite `(a, false, u) |-> v0` and `(a, true, u) |-> v1` in oracle `H`. -/
@[expose] public def plant2 [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (u : Seed) (H : Salt × Bool × Seed → Seed) (v0 v1 : Seed) :
    Salt × Bool × Seed → Seed :=
  Function.update (Function.update H (a, false, u) v0) (a, true, u) v1

/-- `plant2` reads `v0` at `(a, false, u)`. -/
@[simp] public theorem plant2_false [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (u : Seed) (H : Salt × Bool × Seed → Seed) (v0 v1 : Seed) :
    plant2 a u H v0 v1 (a, false, u) = v0 := by
  simp [plant2]

/-- `plant2` reads `v1` at `(a, true, u)`. -/
@[simp] public theorem plant2_true [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (u : Seed) (H : Salt × Bool × Seed → Seed) (v0 v1 : Seed) :
    plant2 a u H v0 v1 (a, true, u) = v1 := by
  simp [plant2]

private theorem plant2_of_not_hit [DecidableEq Salt] [DecidableEq Seed]
    (a : Salt) (u : Seed) (H : Salt × Bool × Seed → Seed) (v0 v1 : Seed)
    {q : Salt × Bool × Seed} (hq : ¬ (q.1 = a ∧ q.2.2 = u)) :
    plant2 a u H v0 v1 q = H q := by
  have h1 : q ≠ (a, true, u) := fun h => hq (by rw [h]; exact ⟨rfl, rfl⟩)
  have h0 : q ≠ (a, false, u) := fun h => hq (by rw [h]; exact ⟨rfl, rfl⟩)
  simp [plant2, Function.update_of_ne h1, Function.update_of_ne h0]

/-- Planting independent uniform values at unfixed `(a, false, u)` and `(a, true, u)` preserves
`O.toPMF`. -/
public theorem toPMF_bind_plant2
    [Fintype Salt] [DecidableEq Salt] [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    {P : ℕ} (O : BitFixingOracle (Salt × Bool × Seed) Seed P) (a : Salt) (u : Seed)
    (h0 : (a, false, u) ∉ O.fixed) (h1 : (a, true, u) ∉ O.fixed) :
    (O.toPMF.bind fun H => (PMF.uniformOfFintype Seed).bind fun v0 =>
      (PMF.uniformOfFintype Seed).map fun v1 => plant2 a u H v0 v1) = O.toPMF := by
  calc (O.toPMF.bind fun H => (PMF.uniformOfFintype Seed).bind fun v0 =>
          (PMF.uniformOfFintype Seed).map fun v1 => plant2 a u H v0 v1)
      = ((O.toPMF.bind fun H => (PMF.uniformOfFintype Seed).map fun v0 =>
          Function.update H (a, false, u) v0).bind fun H =>
            (PMF.uniformOfFintype Seed).map fun v1 => Function.update H (a, true, u) v1) := by
          simp only [plant2, pmf_norm, Function.comp_def]
    _ = O.toPMF := by
          rw [O.toPMF_bind_update_uniform h0, O.toPMF_bind_update_uniform h1]

private def badSeedQuery [DecidableEq Salt] [DecidableEq Seed] (a : Salt) (u : Seed)
    (q : Salt × Bool × Seed) (_ : Seed) : Bool :=
  decide (q.1 = a ∧ q.2.2 = u)

private def flagStep [DecidableEq Salt] [DecidableEq Seed]
    (H : Salt × Bool × Seed → Seed) (a : Salt) (u : Seed) :
    (Salt × Bool × Seed) → StateT Bool ProbComp Seed :=
  fun q b => pure (H q, b || badSeedQuery a u q (H q))

/-- Probability that `p` run against `H` ever queries `(a, _, u)`. -/
public noncomputable def latchHitProb [DecidableEq Salt] [DecidableEq Seed]
    (H : Salt × Bool × Seed → Seed) (a : Salt) (u : Seed)
    (p : ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool) : ℝ :=
  ((runWith (OracleComp.latchHandler (fun q => PMF.pure (H q)) (badSeedQuery a u)) p
    false).toOuterMeasure {x | x.2 = true}).toReal

private noncomputable def hitFlagRec [DecidableEq Salt] [DecidableEq Seed]
    (H : Salt × Bool × Seed → Seed) (a : Salt) (u : Seed) (s : Bool)
    (p : ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool) : ℝ :=
  Pr[Prod.snd <$> (p.runState (flagStep H a u)).run s]

private theorem latchHitProb_eq_hitFlagRec [DecidableEq Salt] [DecidableEq Seed]
    (H : Salt × Bool × Seed → Seed) (a : Salt) (u : Seed)
    (p : ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool) :
    latchHitProb H a u p = hitFlagRec H a u false p := by
  have hmap : (fun q s => ProbComp.eval (flagStep H a u q s)) =
      OracleComp.latchHandler (fun q => PMF.pure (H q)) (badSeedQuery a u) := by
    funext q s
    simp [flagStep, OracleComp.latchHandler_apply, ProbComp.eval_pure, PMF.monad_map_eq_map]
  rw [latchHitProb, hitFlagRec, ← hmap, ← eval_runState]
  change ((ProbComp.eval ((p.runState (flagStep H a u)).run false)).toOuterMeasure
    (Prod.snd ⁻¹' {true})).toReal = _
  rw [← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
  have h : (ProbComp.eval ((p.runState (flagStep H a u)).run false)).map Prod.snd =
      ProbComp.eval (((p.runState (flagStep H a u)).run false).map Prod.snd) :=
    (ProbComp.eval_map _ _).symm
  exact congrArg (fun ν : PMF Bool => (ν true).toReal) h

/-- Difference bound for `plant2` via `ProbOracleComp.identicalUntilBad_latchHandler`. -/
public theorem abs_prob_plant2_sub_le [DecidableEq Salt] [DecidableEq Seed]
    (H : Salt × Bool × Seed → Seed) (a : Salt) (u v0 v1 : Seed)
    (p : ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool) :
    |Pr[p.run fun q => pure (plant2 a u H v0 v1 q)] - Pr[p.run fun q => pure (H q)]| ≤
      latchHitProb H a u p := by
  have hiub := ProbOracleComp.identicalUntilBad_latchHandler
    (fun q => PMF.pure (plant2 a u H v0 v1 q)) (fun q => PMF.pure (H q)) (badSeedQuery a u)
    fun q _ hr => by
      have hnh : ¬ (q.1 = a ∧ q.2.2 = u) := by simpa [badSeedQuery] using hr
      rw [plant2_of_not_hit a u H v0 v1 hnh]
  have hdiff := hiub.abs_sub_le p false (fun x => PMF.pure x.1) true
  have hfst (K : Salt × Bool × Seed → Seed) :
      ((runWith (OracleComp.latchHandler (fun q => PMF.pure (K q)) (badSeedQuery a u)) p
        false).bind fun x => PMF.pure x.1) = ProbComp.eval (p.run fun q => pure (K q)) := by
    rw [show ((runWith (OracleComp.latchHandler (fun q => PMF.pure (K q)) (badSeedQuery a u)) p
        false).bind fun x => PMF.pure x.1) =
        (runWith (OracleComp.latchHandler (fun q => PMF.pure (K q)) (badSeedQuery a u)) p
        false).map Prod.fst from rfl,
      runWith_latchHandler_map_fst, eval_run]
    simp [OracleComp.interpret]
  rw [hfst, hfst, hiub.bad_eq p false] at hdiff
  exact hdiff

private theorem hitFlagRec_inl [DecidableEq Salt] [DecidableEq Seed]
    (H : Salt × Bool × Seed → Seed) (a : Salt) (u : Seed) (s : Bool) (d : ℕ)
    (cont : Fin (d + 1) → ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool) :
    hitFlagRec H a u s (OracleComp.query (Sum.inl d) >>= cont) =
      ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1), hitFlagRec H a u s (cont c) := by
  have h1 : (ProbOracleComp.runState (OracleComp.query (Sum.inl d) >>= cont)
      (flagStep H a u)).run s =
      ProbComp.unifFin d >>= fun c => ((cont c).runState (flagStep H a u)).run s := by
    rw [runState_bind]
    rfl
  change Pr[Prod.snd <$> (ProbOracleComp.runState (OracleComp.query (Sum.inl d) >>= cont)
    (flagStep H a u)).run s] = _
  rw [h1, map_eq_bind_pure_comp, bind_assoc, ProbComp.probability_bind]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal,
    Fintype.card_fin, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by
    unfold hitFlagRec
    rw [map_eq_bind_pure_comp]

private theorem hitFlagRec_true [DecidableEq Salt] [DecidableEq Seed]
    (H : Salt × Bool × Seed → Seed) (a : Salt) (u : Seed)
    (p : ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool) :
    hitFlagRec H a u true p = 1 := by
  induction p using OracleComp.induction with
  | pure _ => simp [hitFlagRec, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      have hrew : (OracleComp.query (Sum.inl m) >>= cont :
          ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool) =
          PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont := rfl
      rw [← hrew, hitFlagRec_inl]
      simp_rw [ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by positivity)
    | inr q =>
      have hstep : (ProbOracleComp.runState
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont) (flagStep H a u)).run true =
          (ProbOracleComp.runState (cont (H q)) (flagStep H a u)).run true := by
        change (ProbOracleComp.runState (ProbOracleComp.query q >>= cont)
          (flagStep H a u)).run true = _
        rw [runState_bind, runState_query]
        change (pure (H q, true || badSeedQuery a u q (H q)) : ProbComp (Seed × Bool)) >>=
          (fun p => (ProbOracleComp.runState (cont p.1) (flagStep H a u)).run p.2) = _
        rw [pure_bind, Bool.true_or]
      change Pr[((ProbOracleComp.runState
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont)
        (flagStep H a u)).run true).map Prod.snd] = 1
      rw [hstep]
      exact ih (H q)

private theorem hitFlagRec_inr_false [DecidableEq Salt] [DecidableEq Seed]
    (H : Salt × Bool × Seed → Seed) (a : Salt) (u : Seed) (q : Salt × Bool × Seed)
    (cont : Seed → ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool) :
    hitFlagRec H a u false (ProbOracleComp.query q >>= cont) =
      if q.1 = a ∧ q.2.2 = u then 1 else hitFlagRec H a u false (cont (H q)) := by
  have hstep : (ProbOracleComp.runState (ProbOracleComp.query q >>= cont)
      (flagStep H a u)).run false =
      ((cont (H q)).runState (flagStep H a u)).run (badSeedQuery a u q (H q)) := by
    rw [runState_bind, runState_query]
    change (pure (H q, false || badSeedQuery a u q (H q)) : ProbComp (Seed × Bool)) >>=
      (fun p => ((cont p.1).runState (flagStep H a u)).run p.2) = _
    rw [pure_bind, Bool.false_or]
  rw [hitFlagRec, hstep]
  change hitFlagRec H a u (badSeedQuery a u q (H q)) (cont (H q)) = _
  by_cases h : q.1 = a ∧ q.2.2 = u <;> simp [badSeedQuery, h, hitFlagRec_true]

/-- Summing `latchHitProb H a u p` over all seeds `u : Seed` is bounded by `p`'s query count. -/
public theorem sum_latchHitProb_le [Fintype Seed] [DecidableEq Salt] [DecidableEq Seed]
    (H : Salt × Bool × Seed → Seed) (a : Salt)
    {p : ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool} {n : ℕ}
    (hp : p.IsQueryBounded n) :
    ∑ u : Seed, latchHitProb H a u p ≤ (n : ℝ) := by
  simp_rw [latchHitProb_eq_hitFlagRec]
  induction hp with
  | pure b m =>
    have h0 (u : Seed) : hitFlagRec H a u false (pure b) = 0 := by simp [hitFlagRec, runState_pure]
    simp_rw [h0, Finset.sum_const_zero]
    positivity
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      have hrew (u : Seed) :
          hitFlagRec H a u false (PFunctor.FreeM.liftBind (Sum.inl d) cont) =
            ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1), hitFlagRec H a u false (cont c) :=
        hitFlagRec_inl H a u false d cont
      change ∑ u : Seed, hitFlagRec H a u false (PFunctor.FreeM.liftBind (Sum.inl d) cont) ≤ _
      simp_rw [hrew]
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      simp only [Sum.elim_inr]
      have hrew (u : Seed) :
          hitFlagRec H a u false (PFunctor.FreeM.liftBind (Sum.inr q) cont) =
            if q.1 = a ∧ q.2.2 = u then 1 else hitFlagRec H a u false (cont (H q)) :=
        hitFlagRec_inr_false H a u q cont
      change ∑ u : Seed, hitFlagRec H a u false (PFunctor.FreeM.liftBind (Sum.inr q) cont) ≤ _
      simp_rw [hrew]
      by_cases ha : q.1 = a
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q.2.2), ite_eq_left ⟨ha, rfl⟩]
        have hrest : ∑ u ∈ Finset.univ.erase q.2.2,
            (if q.1 = a ∧ q.2.2 = u then (1 : ℝ) else hitFlagRec H a u false (cont (H q))) ≤
            (m : ℝ) := by
          have heq : ∑ u ∈ Finset.univ.erase q.2.2,
              (if q.1 = a ∧ q.2.2 = u then (1 : ℝ) else hitFlagRec H a u false (cont (H q))) =
              ∑ u ∈ Finset.univ.erase q.2.2, hitFlagRec H a u false (cont (H q)) :=
            Finset.sum_congr rfl fun u hu => by
              have hne : q.2.2 ≠ u := (Finset.ne_of_mem_erase hu).symm
              simp [hne]
          rw [heq]
          exact (Finset.sum_le_univ_sum_of_nonneg
            (f := fun u => hitFlagRec H a u false (cont (H q)))
            fun _ => ENNReal.toReal_nonneg).trans (ih (H q))
        push_cast
        linarith
      · exact (Finset.sum_congr rfl fun u _ => by simp [ha]).trans_le
          ((ih (H q)).trans (by push_cast; linarith))

end Cslib.Crypto.AIROM.SaltedGGM
