/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.LazyUnlock
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.RunProb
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

private theorem runWith_inl_bind {Q R σ α : Type}
    (h : (q : Q) → StateT σ PMF R) (m : ℕ)
    (cont : unifSpec m → ProbOracleComp (fun _ : Q => R) α) (s : σ) :
    runWith h (OracleComp.query (Sum.inl m) >>= cont) s =
      (PMF.uniformOfFintype (unifSpec m)).bind fun r => runWith h (cont r) s := by
  rw [runWith, OracleComp.runWith_bind, OracleComp.runWith_query]
  simp only [OracleComp.sumHandler, ProbComp.unifOracle, PMF.bind_map, Function.comp_def]
  rfl

private theorem runWith_inr_bind {Q R σ α : Type}
    (h : (q : Q) → StateT σ PMF R) (q : Q)
    (cont : R → ProbOracleComp (fun _ : Q => R) α) (s : σ) :
    runWith h (OracleComp.query (Sum.inr q) >>= cont) s =
      (h q s).bind fun p => runWith h (cont p.1) p.2 := by
  rw [runWith, OracleComp.runWith_bind, OracleComp.runWith_query]
  rfl

private noncomputable def stubGuessLastMass [Fintype X] [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) (hd : 1 ≤ d)
    (u : ℕ) (pref : Fin d → X)
    (p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) X) : ℝ :=
  (Fintype.card (Fin d → X) : ℝ)⁻¹ *
    ∑ rest : Fin d → X,
      (((runWith (stubNoYStep H a (chainVec x0 (mergeTail u pref rest))) p u).map Prod.fst)
        (rest ⟨d - 1, by omega⟩)).toReal

private theorem stubGuessLastMass_le [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) (hd : 1 ≤ d)
    {T u : ℕ} (pref : Fin d → X)
    {p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) X}
    (hp : p.IsQueryBounded T) (hu : u + T < d) :
    stubGuessLastMass H a x0 hd u pref p ≤ (Fintype.card X : ℝ)⁻¹ := by
  induction hp generalizing u pref with
  | pure v n =>
    unfold stubGuessLastMass
    have hsimp : ∀ rest : Fin d → X,
        (((runWith (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
            (pure v) u).map Prod.fst) (rest ⟨d - 1, by omega⟩)).toReal =
        if v = rest ⟨d - 1, by omega⟩ then (1 : ℝ) else 0 := fun rest => by
      simp only [runWith_pure, PMF.pure_map, PMF.pure_apply, eq_comm]
      split_ifs <;> simp
    simp_rw [hsimp]
    exact (avg_eq_coord_eq ⟨d - 1, by omega⟩ v).le
  | liftBind q cont n hcont ih =>
    cases q with
    | inl m =>
      have hcard : (0 : ℝ) < Fintype.card (unifSpec m) := by
        exact_mod_cast Fintype.card_pos (α := unifSpec m)
      have hrew : stubGuessLastMass H a x0 hd u pref (OracleComp.query (Sum.inl m) >>= cont) =
          (Fintype.card (unifSpec m) : ℝ)⁻¹ * ∑ r : unifSpec m,
            stubGuessLastMass H a x0 hd u pref (cont r) := by
        unfold stubGuessLastMass
        have hterm : ∀ rest : Fin d → X,
            (((runWith (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
                (OracleComp.query (Sum.inl m) >>= cont) u).map Prod.fst)
              (rest ⟨d - 1, by omega⟩)).toReal =
            (Fintype.card (unifSpec m) : ℝ)⁻¹ * ∑ r : unifSpec m,
              (((runWith (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
                  (cont r) u).map Prod.fst) (rest ⟨d - 1, by omega⟩)).toReal := fun rest => by
          rw [runWith_inl_bind, PMF.map_bind, Probability.PMF.bind_apply_toReal,
            Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
        simp_rw [hterm, ← Finset.mul_sum, mul_left_comm (Fintype.card (Fin d → X) : ℝ)⁻¹]
        rw [Finset.sum_comm]
      rw [hrew]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
        ih r pref (by simpa using hu)) (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne']
    | inr dq =>
      simp only [Sum.elim_inr] at hu
      have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
      rcases dq with ⟨a', body⟩
      cases body with
      | inr xd =>
        have heq : stubGuessLastMass H a x0 hd u pref
            (OracleComp.query (Sum.inr (a', Sum.inr xd)) >>= cont) =
            stubGuessLastMass H a x0 hd u pref (cont (H (a', Sum.inr xd))) := by
          unfold stubGuessLastMass
          congr 1
          refine Finset.sum_congr rfl fun rest _ => ?_
          rw [runWith_inr_bind]
          simp only [stubNoYStep, PMF.pure_bind]
        exact heq.le.trans (ih _ pref (by omega))
      | inl ip =>
        rcases ip with ⟨i, xi⟩
        by_cases h : a' = a ∧ i.val ≤ u ∧ xi = chainVec x0 pref i.castSucc
        · rcases h with ⟨rfl, hle, hxi⟩
          have hci := fun rest => chainVec_castSucc_eq_of_le x0 u pref rest hle
          by_cases hlt : i.val < u
          · have hmax : max u (i.val + 1) = u := max_eq_left (by omega)
            have heq : stubGuessLastMass H a' x0 hd u pref
                (OracleComp.query (Sum.inr (a', Sum.inl (i, xi))) >>= cont) =
                stubGuessLastMass H a' x0 hd u pref
                  (cont (chainVec x0 pref i.succ, (H (a', Sum.inl (i, xi))).2)) := by
              unfold stubGuessLastMass
              congr 1
              refine Finset.sum_congr rfl fun rest _ => ?_
              have hsucc : chainVec x0 (mergeTail u pref rest) i.succ =
                  chainVec x0 pref i.succ := by
                simp [chainVec, mergeTail, hlt]
              rw [runWith_inr_bind]
              simp only [stubNoYStep, hci, hxi, hle, hsucc, hmax, and_self,
                ↓reduceIte, PMF.pure_bind]
            exact heq.le.trans (ih _ pref (by omega))
          · have hne : i.val = u := by omega
            have hi_eq : i = ⟨u, by omega⟩ := Fin.ext hne
            have hmax : max u (i.val + 1) = u + 1 := by omega
            have hne_last : (⟨d - 1, by omega⟩ : Fin d) ≠ ⟨u, by omega⟩ := fun he => by
              have := congrArg Fin.val he; simp only at this; omega
            unfold stubGuessLastMass
            have hrew : ∀ rest : Fin d → X,
                (((runWith (stubNoYStep H a' (chainVec x0 (mergeTail u pref rest)))
                    (OracleComp.query (Sum.inr (a', Sum.inl (i, xi))) >>= cont) u).map
                      Prod.fst) (rest ⟨d - 1, by omega⟩)).toReal =
                (((runWith (stubNoYStep H a' (chainVec x0 (mergeTail (u + 1)
                      (Function.update pref ⟨u, by omega⟩ (rest ⟨u, by omega⟩)) rest)))
                    (cont (rest ⟨u, by omega⟩, (H (a', Sum.inl (i, xi))).2)) (u + 1)).map
                      Prod.fst) (rest ⟨d - 1, by omega⟩)).toReal := fun rest => by
              have hsucc : chainVec x0 (mergeTail u pref rest) i.succ = rest ⟨u, by omega⟩ := by
                change mergeTail u pref rest i = rest ⟨u, by omega⟩
                simp [mergeTail, hi_eq]
              have hstep' := runWith_inr_bind
                (stubNoYStep H a' (chainVec x0 (mergeTail u pref rest)))
                (a', Sum.inl (i, xi)) cont u
              rw [show stubNoYStep H a' (chainVec x0 (mergeTail u pref rest))
                  (a', Sum.inl (i, xi)) u =
                  PMF.pure ((rest ⟨u, by omega⟩, (H (a', Sum.inl (i, xi))).2), u + 1) by
                simp [stubNoYStep, hci, hxi, hle, hsucc, hmax], PMF.pure_bind] at hstep'
              rw [show runWith (stubNoYStep H a' (chainVec x0 (mergeTail u pref rest)))
                  (OracleComp.query (Sum.inr (a', Sum.inl (i, xi))) >>= cont) u = _ from hstep',
                mergeTail_succ_update (by omega) pref rest]
            simp_rw [hrew]
            rw [sum_pi_eq_avg_update ⟨u, by omega⟩]
            have hsimp : ∀ r : X,
                (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ rest : Fin d → X,
                  (((runWith (stubNoYStep H a' (chainVec x0 (mergeTail (u + 1)
                        (Function.update pref ⟨u, by omega⟩ (Function.update rest ⟨u, by omega⟩ r
                          ⟨u, by omega⟩)) (Function.update rest ⟨u, by omega⟩ r))))
                      (cont (Function.update rest ⟨u, by omega⟩ r ⟨u, by omega⟩,
                        (H (a', Sum.inl (i, xi))).2)) (u + 1)).map
                        Prod.fst) (Function.update rest ⟨u, by omega⟩ r ⟨d - 1, by omega⟩)).toReal =
                stubGuessLastMass H a' x0 hd (u + 1) (Function.update pref ⟨u, by omega⟩ r)
                  (cont (r, (H (a', Sum.inl (i, xi))).2)) := fun r => by
              unfold stubGuessLastMass
              refine congrArg ((Fintype.card (Fin d → X) : ℝ)⁻¹ * ·)
                (Finset.sum_congr rfl fun rest _ => ?_)
              have hmt : mergeTail (u + 1) (Function.update pref ⟨u, by omega⟩ r)
                  (Function.update rest ⟨u, by omega⟩ r) =
                  mergeTail (u + 1) (Function.update pref ⟨u, by omega⟩ r) rest := by
                funext j
                by_cases hj : j.val < u + 1
                · simp [mergeTail, hj]
                · have hne' : j ≠ ⟨u, by omega⟩ := fun he => by
                    have := congrArg Fin.val he; simp only at this; omega
                  simp [mergeTail, hj, Function.update_of_ne hne']
              rw [Function.update_self, Function.update_of_ne hne_last, hmt]
            simp_rw [hsimp]
            refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
              ih _ _ (by omega)) (by positivity)).trans_eq ?_
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hX.ne']
        · have heq : stubGuessLastMass H a x0 hd u pref
              (OracleComp.query (Sum.inr (a', Sum.inl (i, xi))) >>= cont) =
              stubGuessLastMass H a x0 hd u pref (cont (H (a', Sum.inl (i, xi)))) := by
            unfold stubGuessLastMass
            congr 1
            refine Finset.sum_congr rfl fun rest _ => ?_
            have hnot : ¬(a' = a ∧ i.val ≤ u ∧
                xi = chainVec x0 (mergeTail u pref rest) i.castSucc) :=
              fun ⟨h1, h2, h3⟩ =>
                h ⟨h1, h2, h3.trans (chainVec_castSucc_eq_of_le x0 u pref rest h2)⟩
            have hstep' := runWith_inr_bind
              (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
              (a', Sum.inl (i, xi)) cont u
            rw [show stubNoYStep H a (chainVec x0 (mergeTail u pref rest))
                (a', Sum.inl (i, xi)) u = PMF.pure (H (a', Sum.inl (i, xi)), u) by
              simp [stubNoYStep, hnot], PMF.pure_bind] at hstep'
            exact congrArg (fun μ => ((μ.map Prod.fst) (rest ⟨d - 1, by omega⟩)).toReal) hstep'
          exact heq.le.trans (ih _ pref (by omega))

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
      Pr[(do
          let x' ← p
          return decide (x' = chainVec x0 tail ⟨d, Nat.lt_succ_self d⟩)).run
            fun q => pure (plantChain H a (chainVec x0 tail) y q)] -
        (((runWith (stubNoYStep H a (chainVec x0 tail)) p 0).map Prod.fst)
          (tail ⟨d - 1, by omega⟩)).toReal ≤
      ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 tail))
          (chainBad a (chainVec x0 tail))) p (0, false)).toOuterMeasure
        {z | z.2.2 = true}).toReal := fun tail => by
    let x := chainVec x0 tail
    let last : X := tail ⟨d - 1, by omega⟩
    have hlast : x ⟨d, Nat.lt_succ_self d⟩ = last := by
      have h := chainVec_last_eq_rest_of_lt x0 0 (fun _ => x0) tail hd
      simpa only [x, last, mergeTail_zero] using h
    have hiub := identicalUntilBad_realStep_stubStep H a x y
    have hdiff := hiub.abs_sub_le p (0, false) (fun z => PMF.pure (decide (z.1 = last))) true
    have hreal : ((runWith (OracleComp.withLatch (realStep H a x y) (chainBad a x)) p
          (0, false)).bind fun z => PMF.pure (decide (z.1 = last))) true =
        ProbComp.eval ((do let x' ← p; return decide (x' = last)).run
          fun q => pure (plantChain H a x y q)) true := by
      have hm : ((runWith (OracleComp.withLatch (realStep H a x y) (chainBad a x)) p
          (0, false)).bind fun z => PMF.pure (decide (z.1 = last))) =
          (((runWith (OracleComp.withLatch (realStep H a x y) (chainBad a x)) p (0, false)).map
            (Prod.map id Prod.fst)).map Prod.fst).bind fun v => PMF.pure (decide (v = last)) := by
        rw [PMF.map_comp, PMF.bind_map]
        rfl
      rw [hm, runWith_withLatch_map_fst, runWith_realStep_map_fst, run_bind, ProbComp.eval_bind]
      simp only [run_pure, ProbComp.eval_pure]
    have hstub : ((runWith (OracleComp.withLatch (stubStep H a x y) (chainBad a x)) p
          (0, false)).bind fun z => PMF.pure (decide (z.1 = last))) true =
        ((runWith (stubNoYStep H a x) p 0).map Prod.fst) last := by
      rw [runWith_stubStep_eq_noY H a x y hp (by omega) false]
      have hm : ((runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x)) p
          (0, false)).bind fun z => PMF.pure (decide (z.1 = last))) =
          (((runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x)) p (0, false)).map
            (Prod.map id Prod.fst)).map Prod.fst).bind fun v => PMF.pure (decide (v = last)) := by
        rw [PMF.map_comp, PMF.bind_map]
        rfl
      rw [hm, runWith_withLatch_map_fst, PMF.bind_apply, tsum_eq_single last]
      · simp [PMF.pure_apply]
      · intro v hv; simp [PMF.pure_apply, hv]
    rw [hreal, hstub, hiub.bad_eq p (0, false),
      runWith_stubStep_eq_noY H a x y hp (by omega) false] at hdiff
    rw [show chainVec x0 tail ⟨d, Nat.lt_succ_self d⟩ = last from hlast]
    exact (le_abs_self _).trans hdiff
  have hsum :
      (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
          (Pr[(do
              let x' ← p
              return decide (x' = chainVec x0 tail ⟨d, Nat.lt_succ_self d⟩)).run
                fun q => pure (plantChain H a (chainVec x0 tail) y q)] -
            (((runWith (stubNoYStep H a (chainVec x0 tail)) p 0).map Prod.fst)
              (tail ⟨d - 1, by omega⟩)).toReal) ≤
        (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
          ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 tail))
              (chainBad a (chainVec x0 tail))) p (0, false)).toOuterMeasure
            {z | z.2.2 = true}).toReal :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun tail _ => hpoint tail) (by positivity)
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
  have hguess : (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
      (((runWith (stubNoYStep H a (chainVec x0 tail)) p 0).map Prod.fst)
        (tail ⟨d - 1, by omega⟩)).toReal ≤ (Fintype.card X : ℝ)⁻¹ := by
    have heq : (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
          (((runWith (stubNoYStep H a (chainVec x0 tail)) p 0).map Prod.fst)
            (tail ⟨d - 1, by omega⟩)).toReal = stubGuessLastMass H a x0 hd 0 (fun _ => x0) p := by
      unfold stubGuessLastMass
      simp_rw [mergeTail_zero]
    exact heq.le.trans (stubGuessLastMass_le H a x0 hd (fun _ => x0) hp (by omega))
  have hcomb : (T : ℝ) / (Fintype.card X : ℝ) + (Fintype.card X : ℝ)⁻¹ =
      ((T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
    rw [inv_eq_one_div, ← add_div]
    push_cast
    rfl
  linarith

end EndpointGuess

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
