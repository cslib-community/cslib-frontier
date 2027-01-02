/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Positivity

/-!
# Internal Fixed-Slice and Hit-Probability Helpers for Salted `EwH`

Proof-internal helpers supporting `CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.BFROM`
(not re-exported by the public umbrella `SaltedDetPKE.lean`).
-/

namespace Cslib.Crypto.AIROM.SaltedDetPKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal

/-! ### Fixed-Slice and Query-Hit Probability Helpers -/

section Helpers

variable {Salt PK M R : Type} {q P T : ℕ}
  [Fintype Salt] [DecidableEq Salt]
  [DecidableEq PK]
  [Fintype M] [DecidableEq M]

private theorem card_fixed_slice_le
    (O : BitFixingOracle (EwHDomain Salt PK M) R P) (pk : PK) :
    ∑ a : Salt, ∑ m : M, (if (a, pk, m) ∈ O.fixed then (1 : ℝ) else 0) ≤ (P : ℝ) := by
  let s := (O.fixed.filter fun (_, pk', _) => pk' = pk).image fun (a', _, m') => (a', m')
  have heq :
      ∑ a : Salt, ∑ m : M, (if (a, pk, m) ∈ O.fixed then (1 : ℝ) else 0) = (s.card : ℝ) := by
    rw [← Fintype.sum_prod_type',
      show (s.card : ℝ) = ∑ p : Salt × M, if p ∈ s then (1 : ℝ) else 0 by simp]
    refine Finset.sum_congr rfl fun ⟨a, m⟩ _ => ?_
    have hm : (a, pk, m) ∈ O.fixed ↔ (a, m) ∈ s := by simp [s]
    simp [hm]
  rw [heq]
  exact_mod_cast Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans O.card_le)

/-- Union bound on the probability that a random salt and message tuple hit `O.fixed`. -/
public theorem fixed_hit_mass_le
    (O : BitFixingOracle (EwHDomain Salt PK M) R P) (pk : PK)
    (msgSamp : ProbComp (Fin q → M)) {mu : ℝ} (hmax : HasMaxMarginalProb msgSamp mu) :
    (∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
      ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
        (if ∃ i : Fin q, (a, pk, ms i) ∈ O.fixed then (1 : ℝ) else 0)) ≤
      (q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) := by
  have hcoord (i : Fin q) :
      (∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
        ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
          (if (a, pk, ms i) ∈ O.fixed then (1 : ℝ) else 0)) ≤
        (P : ℝ) * mu / (Fintype.card Salt : ℝ) := by
    have hinner (a : Salt) :
        (∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
            (if (a, pk, ms i) ∈ O.fixed then (1 : ℝ) else 0)) ≤
          mu * ∑ m : M, (if (a, pk, m) ∈ O.fixed then (1 : ℝ) else 0) := by
      rw [← Probability.PMF.sum_map_mul (ProbComp.eval msgSamp) (fun ms => ms i)
          (fun m => if (a, pk, m) ∈ O.fixed then (1 : ℝ) else 0),
        Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ =>
        mul_le_mul_of_nonneg_right (hmax i m) (by split_ifs <;> norm_num)
    have hstep1 :
        ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
          ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
            (if (a, pk, ms i) ∈ O.fixed then (1 : ℝ) else 0) ≤
        (Fintype.card Salt : ℝ)⁻¹ *
          (mu * ∑ a : Salt, ∑ m : M, (if (a, pk, m) ∈ O.fixed then (1 : ℝ) else 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hinner a) (by positivity)
    have hmu_nn : 0 ≤ mu :=
      ENNReal.toReal_nonneg.trans (hmax i (Classical.choice (by
        obtain ⟨ms, _⟩ := (ProbComp.eval msgSamp).support_nonempty
        exact ⟨ms i⟩)))
    refine hstep1.trans ?_
    have hcard := mul_le_mul_of_nonneg_left (card_fixed_slice_le O pk) hmu_nn
    exact (mul_le_mul_of_nonneg_left hcard (by positivity)).trans_eq (by ring)
  calc _ ≤ ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
          ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
            ∑ i : Fin q, (if (a, pk, ms i) ∈ O.fixed then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ms _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
          (by positivity)
        split_ifs with h
        · obtain ⟨i, hi⟩ := h
          calc (1 : ℝ) = if (a, pk, ms i) ∈ O.fixed then 1 else 0 := by simp [hi]
            _ ≤ ∑ j : Fin q, if (a, pk, ms j) ∈ O.fixed then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun j : Fin q =>
                  if (a, pk, ms j) ∈ O.fixed then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    _ = ∑ i : Fin q, ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
          ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
            (if (a, pk, ms i) ∈ O.fixed then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        conv_lhs =>
          arg 2
          ext a
          rw [Finset.sum_comm]
        exact Finset.sum_comm
    _ ≤ ∑ _i : Fin q, (P : ℝ) * mu / (Fintype.card Salt : ℝ) :=
        Finset.sum_le_sum fun i _ => hcoord i
    _ = (q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

omit [Fintype Salt] [DecidableEq Salt] [DecidableEq PK] [Fintype M] [DecidableEq M] in
/-- Express `predHitProb` as the probability that the latch flag equals `true`. -/
public theorem predHitProb_eq_map_snd
    (H : EwHDomain Salt PK M → R) (pred : EwHDomain Salt PK M → Bool)
    (prog : ProbOracleComp (fun _ : EwHDomain Salt PK M => R) Bool) :
    predHitProb H pred prog =
      (((runWith (OracleComp.latchHandler (fun x => PMF.pure (H x)) (fun x _ => pred x))
        prog false).map Prod.snd) true).toReal := by
  rw [predHitProb, PMF.map_apply, PMF.toOuterMeasure_apply]
  congr 1
  refine tsum_congr fun ⟨_, flag⟩ => ?_
  cases flag <;> simp

omit [Fintype Salt] [Fintype M] in
private theorem predHitProb_exists_le_sum
    (H : EwHDomain Salt PK M → R) (a : Salt) (pk : PK) (ms : Fin q → M)
    (prog : ProbOracleComp (fun _ : EwHDomain Salt PK M => R) Bool) :
    predHitProb H (fun x => decide (∃ i : Fin q, x = (a, pk, ms i))) prog ≤
      ∑ i : Fin q, predHitProb H (fun x => decide (x = (a, pk, ms i))) prog := by
  let O : EwHDomain Salt PK M → ProbComp R := fun x => pure (H x)
  let μ := ProbComp.eval (prog.runLog O)
  have hterm (pred : EwHDomain Salt PK M → Bool) :
      (runWith (OracleComp.latchHandler (fun x => PMF.pure (H x)) (fun x _ => pred x))
        prog false).toOuterMeasure {x | x.2 = true} =
      ∑' z, μ z * if z.2.any (fun e => pred e.1) then 1 else 0 := by
    have hlog := runWith_latchHandler_eq_eval_runLog O (fun x _ => pred x) prog
    simp only [O, ProbComp.eval_pure] at hlog
    rw [hlog, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun z => ?_
    by_cases h : z.2.any (fun e => pred e.1) = true
    · rw [Set.indicator_of_mem (by simpa using h), ite_eq_left h, mul_one]
    · rw [Set.indicator_of_notMem (by simpa using h), ite_eq_right h, mul_zero]
  have hfin (pred : EwHDomain Salt PK M → Bool) :
      (runWith (OracleComp.latchHandler (fun x => PMF.pure (H x)) (fun x _ => pred x))
        prog false).toOuterMeasure {x | x.2 = true} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <| by
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum fun z => Set.indicator_le_self _ _ z).trans_eq (PMF.tsum_coe _)
  simp_rw [predHitProb]
  rw [← ENNReal.toReal_sum fun _ _ => hfin _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => hfin _) ?_
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun z => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases h : z.2.any (fun e => decide (∃ i : Fin q, e.1 = (a, pk, ms i))) = true
  · rw [ite_eq_left h]
    obtain ⟨e, he, hpred⟩ := List.any_eq_true.mp h
    obtain ⟨i, hi⟩ := of_decide_eq_true hpred
    have hi' : z.2.any (fun e => decide (e.1 = (a, pk, ms i))) = true :=
      List.any_eq_true.mpr ⟨e, he, decide_eq_true hi⟩
    calc (1 : ℝ≥0∞) = if z.2.any (fun e => decide (e.1 = (a, pk, ms i))) then 1 else 0 := by
          simp [hi']
      _ ≤ _ := Finset.single_le_sum (f := fun j : Fin q =>
          if z.2.any (fun e => decide (e.1 = (a, pk, ms j))) then (1 : ℝ≥0∞) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ i)
  · simp [h]

omit [Fintype Salt] in
/-- For any `T`-query program independent of `ms`, the expected probability of querying some
`(a, pk, ms i)` is at most `q * T * mu`. -/
public theorem avg_dummy_hit_le
    (H : EwHDomain Salt PK M → R) (a : Salt) (pk : PK)
    (msgSamp : ProbComp (Fin q → M)) {mu : ℝ} (hmax : HasMaxMarginalProb msgSamp mu)
    {prog : ProbOracleComp (fun _ : EwHDomain Salt PK M => R) Bool} (hp : prog.IsQueryBounded T) :
    (∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
      predHitProb H (fun x => decide (∃ i : Fin q, x = (a, pk, ms i))) prog) ≤
      (q : ℝ) * (T : ℝ) * mu := by
  by_cases hq : q = 0
  · subst hq
    refine (Finset.sum_le_sum fun ms _ => mul_le_mul_of_nonneg_left
      (by simpa using predHitProb_exists_le_sum H a pk ms prog :
        predHitProb H (fun x => decide (∃ i : Fin 0, x = (a, pk, ms i))) prog ≤ 0)
      ENNReal.toReal_nonneg).trans (by simp)
  have hmu_nn : 0 ≤ mu := by
    obtain ⟨ms, _⟩ := (ProbComp.eval msgSamp).support_nonempty
    exact ENNReal.toReal_nonneg.trans
      (hmax ⟨0, Nat.pos_of_ne_zero hq⟩ (ms ⟨0, Nat.pos_of_ne_zero hq⟩))
  let proj (x : EwHDomain Salt PK M) : Option M :=
    match x with | (a', pk', m') => if a' = a ∧ pk' = pk then some m' else none
  have hpred_eq (m : M) :
      (fun x : EwHDomain Salt PK M => decide (x = (a, pk, m))) =
        fun x => decide (proj x = some m) := by
    funext ⟨a', pk', m'⟩
    simp [proj, Bool.and_assoc]
  calc _ ≤ ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
          ∑ i : Fin q, predHitProb H (fun x => decide (x = (a, pk, ms i))) prog :=
        Finset.sum_le_sum fun ms _ => mul_le_mul_of_nonneg_left
          (predHitProb_exists_le_sum H a pk ms prog) ENNReal.toReal_nonneg
    _ = ∑ i : Fin q, ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
          predHitProb H (fun x => decide (x = (a, pk, ms i))) prog := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ _i : Fin q, mu * (T : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Probability.PMF.sum_map_mul (ProbComp.eval msgSamp) (fun ms => ms i)
          fun m => predHitProb H (fun x => decide (x = (a, pk, m))) prog]
        calc _ ≤ ∑ m : M, mu * predHitProb H (fun x => decide (x = (a, pk, m))) prog :=
              Finset.sum_le_sum fun m _ =>
                mul_le_mul_of_nonneg_right (hmax i m) ENNReal.toReal_nonneg
          _ = mu * ∑ m : M, predHitProb H (fun x => decide (proj x = some m)) prog := by
              rw [← Finset.mul_sum]
              simp_rw [hpred_eq]
          _ ≤ mu * (T : ℝ) :=
              mul_le_mul_of_nonneg_left (sum_predHitProb_le H proj hp) hmu_nn
    _ = (q : ℝ) * (T : ℝ) * mu := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Helpers

end Cslib.Crypto.AIROM.SaltedDetPKE
