/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.LazyUnlock
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Endpoint Unpredictability Under `stubNoYStep` for `T < d`

Proves that any `T`-query algorithm (`T < d`) running against `plantChain` outputs the final chain
value `x_d` with probability at most `(T + 1) / |X|`.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

section EndpointGuess

variable {Salt X : Type} {mLen d : ℕ}

private theorem stubGuessLastMass_le [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) (hd : 1 ≤ d)
    {T : ℕ} {p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) X}
    (hp : p.IsQueryBounded T) (hTd : T < d) :
    (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
        (((runWith (stubNoYStep H a (chainVec x0 tail)) p 0).map Prod.fst)
          (tail ⟨d - 1, by omega⟩)).toReal ≤ (Fintype.card X : ℝ)⁻¹ := by
  let last : Fin d := ⟨d - 1, by omega⟩
  let eval : (Fin d → X) → PMF (X × ℕ × Bool) → ℝ :=
    fun rest μ => ((μ.map Prod.fst) (rest last)).toReal
  have hproj (x : Fin (d + 1) → X) (u : ℕ) (b : Bool)
      (q : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) X) :
      (runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x)) q (u, b)).map Prod.fst =
        (runWith (stubNoYStep H a x) q u).map Prod.fst := by
    have hm : (runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x)) q
          (u, b)).map Prod.fst =
        ((runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x)) q (u, b)).map
          (Prod.map id Prod.fst)).map Prod.fst := by rw [PMF.map_comp]; rfl
    rw [hm, runWith_withLatch_map_fst]
  have h := stubLatchAvg_le H a x0 eval (guard := d - 1) (by omega)
    (Fintype.card X : ℝ)⁻¹ 0 le_rfl
    (fun u' _ v _ => by
      have hsimp : ∀ rest : Fin d → X, eval rest (PMF.pure (v, u', false)) =
          if v = rest last then (1 : ℝ) else 0 := fun _ => by
        simp only [eval, PMF.pure_map, PMF.pure_apply, eq_comm]
        split_ifs <;> simp
      simp_rw [hsimp]
      exact (avg_eq_coord_eq last v).le)
    (fun rest _ μ => by
      dsimp only [eval]
      rw [PMF.map_bind, Probability.PMF.bind_apply_toReal,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul])
    (fun u' hu' _ _ _ => by
      have hne : last ≠ ⟨u', by omega⟩ := fun he => by
        have := congrArg Fin.val he
        simp [last] at this
        omega
      simp only [eval, Function.update_of_ne hne])
    (fun u' pref' _ _ q B _ hB => by
      rw [zero_add]
      refine (congrArg ((Fintype.card (Fin d → X) : ℝ)⁻¹ * ·)
        (Finset.sum_congr rfl fun rest _ => by simp only [eval, hproj])).le.trans hB)
    (fun _ => x0) (u := 0) hp (by omega)
  simpa only [stubLatchAvg, eval, mergeTail_zero, hproj, mul_zero, add_zero] using h

/-- **Endpoint unpredictability for `T < d`.** Averaged over uniform `tail : Fin d -> X`, any
`T`-query algorithm (`T < d`) running against `plantChain H a (chainVec x0 tail) y` outputs the
final chain value `tail (d - 1)` with probability at most `(T + 1) / |X|`. -/
public theorem prob_plantChain_eq_last_le [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq X] {T : ℕ}
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) (y : BitString mLen)
    (p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) X)
    (hp : p.IsQueryBounded T) (hTd : T < d) :
    (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
        Pr[(do
          let x' ← p
          return decide (x' = chainVec x0 tail ⟨d, Nat.lt_succ_self d⟩)).run
            fun q => pure (plantChain H a (chainVec x0 tail) y q)] ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  have hd : 1 ≤ d := by omega
  have hpoint : ∀ tail : Fin d → X,
      Pr[(do let x' ← p; return decide (x' = chainVec x0 tail ⟨d, Nat.lt_succ_self d⟩)).run
            fun q => pure (plantChain H a (chainVec x0 tail) y q)] -
        (((runWith (stubNoYStep H a (chainVec x0 tail)) p 0).map Prod.fst)
          (tail ⟨d - 1, by omega⟩)).toReal ≤
      ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 tail))
          (chainBad a (chainVec x0 tail))) p (0, false)).toOuterMeasure
        {z | z.2.2 = true}).toReal := fun tail => by
    let last : X := tail ⟨d - 1, by omega⟩
    have hlast : chainVec x0 tail ⟨d, Nat.lt_succ_self d⟩ = last := by
      simpa only [last, mergeTail_zero] using chainVec_last_eq_rest_of_lt x0 0 (fun _ => x0) tail hd
    have hdiff := abs_plantChain_bind_sub_stubNoY_le H a (chainVec x0 tail) y p
      (fun v => PMF.pure (decide (v = last))) hp (by omega)
    have hstub : (((runWith (stubNoYStep H a (chainVec x0 tail)) p 0).map Prod.fst).bind
        fun v => PMF.pure (decide (v = last))) true =
        ((runWith (stubNoYStep H a (chainVec x0 tail)) p 0).map Prod.fst) last := by
      rw [PMF.bind_apply, tsum_eq_single last]
      · simp [PMF.pure_apply]
      · intro v hv; simp [PMF.pure_apply, hv]
    rw [hlast]
    have hreal : Pr[(do let x' ← p; return decide (x' = last)).run
          fun q => pure (plantChain H a (chainVec x0 tail) y q)] =
        (((ProbComp.eval (p.run fun q => pure (plantChain H a (chainVec x0 tail) y q))).bind
          fun v => PMF.pure (decide (v = last))) true).toReal := by
      simp only [run_bind, ProbComp.eval_bind, run_pure, ProbComp.eval_pure]
    change _ - (((runWith (stubNoYStep H a (chainVec x0 tail)) p 0).map Prod.fst) last).toReal ≤ _
    rw [hreal, ← hstub]
    exact (le_abs_self _).trans hdiff
  have hsum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun tail _ => hpoint tail)
    (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin d → X) : ℝ)⁻¹)
  rw [Finset.sum_sub_distrib, mul_sub] at hsum
  have hbad : (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
      ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 tail))
          (chainBad a (chainVec x0 tail))) p (0, false)).toOuterMeasure
        {z | z.2.2 = true}).toReal ≤ (T : ℝ) / (Fintype.card X : ℝ) := by
    have heq : (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
        ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 tail))
            (chainBad a (chainVec x0 tail))) p (0, false)).toOuterMeasure
          {z | z.2.2 = true}).toReal = stubBadMass H a x0 0 (fun _ => x0) p := by
      unfold stubBadMass
      simp_rw [mergeTail_zero]
    exact heq.le.trans (stubBadMass_le H a x0 (fun _ => x0) hp (by omega))
  have hguess := stubGuessLastMass_le H a x0 hd hp hTd
  have hcomb : (T : ℝ) / (Fintype.card X : ℝ) + (Fintype.card X : ℝ)⁻¹ =
      ((T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) := by rw [inv_eq_one_div, ← add_div]; push_cast; rfl
  linarith

end EndpointGuess

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
