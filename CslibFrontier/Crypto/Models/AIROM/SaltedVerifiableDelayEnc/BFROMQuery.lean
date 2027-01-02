/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.BFROMStage
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.EndpointGuess
import CslibFrontier.Languages.Probabilistic.Oracle.RunProb
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconditional `(P, T)`-`BF-ROM` `Solve` and `Key` Bounds

Proves unconditional `(P, T)`-`BF-ROM` chain-endpoint recovery (`Solve`, `T < d`) and mask
recovery (`Key`, `T <= d`) bounds for salted random-oracle verifiable delay encryption.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.bfrom_saltedVdeSolve_le`
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.bfrom_saltedVdeKey_le`
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc

open Cslib.Probability Cslib.ProbOracleComp Cslib.OracleComp
open scoped NNReal Probability

section QueryHelpers

private theorem sum_plantChain_swap {Salt X : Type} {mLen d P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (a : Salt) (x0 : X)
    (ψ : (Fin (d + 1) → X) → BitString mLen → (VdeDomain Salt X d → VdeRange X mLen) → ℝ) :
    ((Fintype.card X ^ d * Fintype.card (BitString mLen) : ℝ)⁻¹) *
        ∑ tail : Fin d → X, ∑ y : BitString mLen, ∑ H, (O.toPMF H).toReal *
          ψ (chainVec x0 tail) y (plantChain H a (chainVec x0 tail) y) =
      ∑ H, (O.toPMF H).toReal * ((Fintype.card (BitString mLen) : ℝ)⁻¹ *
        ∑ y : BitString mLen, (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
          ψ (chainVec x0 tail) y (plantChain H a (chainVec x0 tail) y)) := by
  have hcast : ((Fintype.card X ^ d * Fintype.card (BitString mLen) : ℝ)⁻¹) =
      (Fintype.card (BitString mLen) : ℝ)⁻¹ * (Fintype.card (Fin d → X) : ℝ)⁻¹ := by
    simp [mul_inv_rev]
  have hswap : ∑ tail : Fin d → X, ∑ y : BitString mLen, ∑ H, (O.toPMF H).toReal *
        ψ (chainVec x0 tail) y (plantChain H a (chainVec x0 tail) y) =
      ∑ H, (O.toPMF H).toReal * ∑ y : BitString mLen, ∑ tail : Fin d → X,
        ψ (chainVec x0 tail) y (plantChain H a (chainVec x0 tail) y) := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d → X)))]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun H _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
  rw [hcast, hswap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun H _ => by simp_rw [← Finset.mul_sum]; ring

private theorem avg_bad_good_le {Salt X : Type} {mLen d P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (f : Salt → ℝ) (c : ℝ) (hbad : ∀ a ∈ badSalts O, f a ≤ 1)
    (hgood : ∀ a, a ∉ badSalts O → f a ≤ c) (hc : 0 ≤ c) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, f a ≤ (P : ℝ) / (Fintype.card Salt : ℝ) + c := by
  have hS : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hsum : ∑ a : Salt, f a ≤ ∑ a : Salt, ((if a ∈ badSalts O then (1 : ℝ) else 0) + c) :=
    Finset.sum_le_sum fun a _ => by
      by_cases ha : a ∈ badSalts O
      · simp only [ha, ↓reduceIte]; linarith [hbad a ha]
      · simp only [ha, ↓reduceIte, zero_add]; exact hgood a ha
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_add,
    inv_mul_cancel_left₀ hS.ne']
  have hbc : ((badSalts O).card : ℝ) ≤ (P : ℝ) := by exact_mod_cast card_badSalts_le O
  have hmul := mul_le_mul_of_nonneg_left hbc (by positivity : (0 : ℝ) ≤ (Fintype.card Salt : ℝ)⁻¹)
  exact add_le_add (by simpa [div_eq_inv_mul] using hmul) le_rfl

private theorem solve_good_salt_le {Salt X : Type} {mLen d P T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : Salt × X → ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) X)
    (hB : ∀ c, (B c).IsQueryBounded T) (hTd : T < d) {a : Salt} (ha : a ∉ badSalts O) :
    (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X, ∑ H, (O.toPMF H).toReal *
        Pr[(do let x' ← B (a, x0); return decide (x' = vdeChain H a x0 d le_rfl)).run
          fun q => pure (H q)] ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hB' : (0 : ℝ) < Fintype.card (BitString mLen) := by exact_mod_cast Fintype.card_pos
  have hfree := not_mem_badSalts_free O ha
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_card_nsmul Finset.univ _ (((T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ))
      fun x0 _ => ?_)
    (by positivity)).trans_eq ?_
  · let ψ : (Fin (d + 1) → X) → BitString mLen → (VdeDomain Salt X d → VdeRange X mLen) → ℝ :=
      fun x _ H' => Pr[(do let x' ← B (a, x0); return decide (x' = x ⟨d, Nat.lt_succ_self d⟩)).run
        fun q => pure (H' q)]
    change (∑ H, (O.toPMF H).toReal *
        ψ (vdeEvalProof H a x0) (vdeH2 H a (vdeChain H a x0 d le_rfl)) H) ≤ _
    rw [sum_toReal_plantChain_eq O hfree x0 ψ, sum_plantChain_swap O a x0 ψ]
    refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
        prob_plantChain_eq_last_le H a x0 y (B (a, x0)) (hB (a, x0)) hTd)
        (by positivity)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ hB'.ne'])) ENNReal.toReal_nonneg).trans_eq ?_
    rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul]
  · rw [nsmul_eq_mul, Finset.card_univ, inv_mul_cancel_left₀ hX.ne']

private theorem key_stub_avg_eq {Salt X : Type} {mLen d : ℕ}
    [DecidableEq Salt] [Fintype X] [Nonempty X] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X)
    (p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) (BitString mLen)) :
    (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ y : BitString mLen,
        (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
          (((ProbOracleComp.runWith (stubNoYStep H a (chainVec x0 tail))
            (do let y' ← p; return decide (y' = y)) 0).map Prod.fst) true).toReal =
      (Fintype.card (BitString mLen) : ℝ)⁻¹ := by
  have hM : (0 : ℝ) < Fintype.card (BitString mLen) := by exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < Fintype.card (Fin d → X) := by exact_mod_cast Fintype.card_pos
  have hinner : ∀ tail : Fin d → X,
      ∑ y : BitString mLen,
        (((ProbOracleComp.runWith (stubNoYStep H a (chainVec x0 tail))
          (do let y' ← p; return decide (y' = y)) 0).map Prod.fst) true).toReal = 1 :=
    fun tail => by
      let μ := (ProbOracleComp.runWith (stubNoYStep H a (chainVec x0 tail)) p 0).map Prod.fst
      have heq_y : ∀ y : BitString mLen,
          (((ProbOracleComp.runWith (stubNoYStep H a (chainVec x0 tail))
            (do let y' ← p; return decide (y' = y)) 0).map Prod.fst) true).toReal =
          (μ y).toReal := fun y => by
        have hm : (ProbOracleComp.runWith (stubNoYStep H a (chainVec x0 tail))
            (do let y' ← p; return decide (y' = y)) 0).map Prod.fst =
            μ.bind fun y' => PMF.pure (decide (y' = y)) := by
          rw [ProbOracleComp.runWith_bind, PMF.map_bind]
          simp only [ProbOracleComp.runWith_pure, μ, PMF.bind_map, Function.comp_def]
          exact congrArg (PMF.bind _) (funext fun x => by
            ext b; simp [PMF.pure_apply])
        rw [hm, PMF.bind_apply, tsum_eq_single y]
        · simp [PMF.pure_apply]
        · intro y' hy'
          have hne : decide (y' = y) = false := decide_eq_false hy'
          simp [PMF.pure_apply, hne]
      simp_rw [heq_y]
      exact Probability.PMF.sum_toReal μ
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp [hT.ne', hM.ne']

private theorem key_good_salt_le {Salt X : Type} {mLen d P T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : Salt × X →
      ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) (BitString mLen))
    (hB : ∀ c, (B c).IsQueryBounded T) (hTd : T ≤ d) {a : Salt} (ha : a ∉ badSalts O) :
    (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X, ∑ H, (O.toPMF H).toReal *
        Pr[(B (a, x0) >>= fun y' =>
            pure (decide (y' = vdeH2 H a (vdeChain H a x0 d le_rfl)))).run
          fun q => pure (H q)] ≤
      (T : ℝ) / (Fintype.card X : ℝ) + (Fintype.card (BitString mLen) : ℝ)⁻¹ := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hM : (0 : ℝ) < Fintype.card (BitString mLen) := by exact_mod_cast Fintype.card_pos
  have hfree := not_mem_badSalts_free O ha
  let c : ℝ := (T : ℝ) / (Fintype.card X : ℝ) + (Fintype.card (BitString mLen) : ℝ)⁻¹
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_card_nsmul Finset.univ _ c fun x0 _ => ?_) (by positivity)).trans_eq ?_
  · let ψ : (Fin (d + 1) → X) → BitString mLen → (VdeDomain Salt X d → VdeRange X mLen) → ℝ :=
      fun _ y H' => Pr[(do let y' ← B (a, x0); return decide (y' = y)).run fun q => pure (H' q)]
    change (∑ H, (O.toPMF H).toReal *
        ψ (vdeEvalProof H a x0) (vdeH2 H a (vdeChain H a x0 d le_rfl)) H) ≤ _
    rw [sum_toReal_plantChain_eq O hfree x0 ψ, sum_plantChain_swap O a x0 ψ]
    have hHbd : ∀ H : VdeDomain Salt X d → VdeRange X mLen,
        (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ y : BitString mLen,
          (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
            ψ (chainVec x0 tail) y (plantChain H a (chainVec x0 tail) y) ≤ c := fun H => by
      let st : BitString mLen → ℝ := fun y => (Fintype.card (Fin d → X) : ℝ)⁻¹ *
        ∑ tail : Fin d → X,
          (((ProbOracleComp.runWith (stubNoYStep H a (chainVec x0 tail))
            (do let y' ← B (a, x0); return decide (y' = y)) 0).map Prod.fst) true).toReal
      have hstep : ∀ y, (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
            ψ (chainVec x0 tail) y (plantChain H a (chainVec x0 tail) y) ≤
          st y + (T : ℝ) / (Fintype.card X : ℝ) := fun y => by
        have hq : (do let y' ← B (a, x0); return decide (y' = y)).IsQueryBounded T :=
          ((hB (a, x0)).bind fun _ => .pure _ 0).mono (by omega)
        linarith [(le_abs_self _).trans (abs_plantChain_sub_stubNoY_le H a x0 y _ hq hTd)]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hstep y)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_add_distrib, mul_add, key_stub_avg_eq H a x0 (B (a, x0)),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hM.ne', add_comm]
    refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hHbd H)
      ENNReal.toReal_nonneg).trans_eq ?_
    rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul]
  · rw [nsmul_eq_mul, Finset.card_univ, inv_mul_cancel_left₀ hX.ne']

end QueryHelpers

/-! ### Public `(P, T)`-`BF-ROM` `Solve` and `Key` Theorems -/

/-- **Unconditional `(P, T)`-`BF-ROM` chain-endpoint recovery (`Solve`) bound.** For any `T < d`,
no `T`-query adversary recovers `x_d` with probability exceeding `P / |Salt| + (T + 1) / |X|`. -/
public theorem bfrom_saltedVdeSolve_le {Salt X : Type} {mLen d P T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : Salt × X → ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) X)
    (hB : ∀ c, (B c).IsQueryBounded T) (hTd : T < d) :
    (Game.succProbability (bfromGame O (saltedVdeSolveExp d) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  have hrew : (Game.succProbability (bfromGame O (saltedVdeSolveExp d) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
        ∑ H, (O.toPMF H).toReal *
          Pr[(do let x' ← B (a, x0); return decide (x' = vdeChain H a x0 d le_rfl)).run
            fun q => pure (H q)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    unfold saltedVdeSolveExp
    simp_rw [run_bind, run_sample, run_vdeChainM, pure_bind, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
      div_eq_inv_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun H _ =>
      Finset.sum_congr rfl fun _ _ => by
        simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq, decide_eq_true_eq]
        split_ifs <;> simp_all
        ring
  rw [hrew]
  exact avg_bad_good_le O _ _
    (fun _ _ => (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
      (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (pmf_toReal_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _))
      (by positivity)).trans_eq (by simp))
    (fun _ ha => solve_good_salt_le O B hB hTd ha) (by positivity)

/-- **Unconditional `(P, T)`-`BF-ROM` mask recovery (`Key`) bound.** For any `T <= d`, no
`T`-query adversary recovers `H2(a, x_d)` with probability exceeding
`P / |Salt| + T / |X| + 1 / |BitString mLen|`. -/
public theorem bfrom_saltedVdeKey_le {Salt X : Type} {mLen d P T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : Salt × X →
      ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) (BitString mLen))
    (hB : ∀ c, (B c).IsQueryBounded T) (hTd : T ≤ d) :
    (Game.succProbability (bfromGame O (saltedVdeKeyExp d) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + (T : ℝ) / (Fintype.card X : ℝ) +
        (Fintype.card (BitString mLen) : ℝ)⁻¹ := by
  have hrew : (Game.succProbability (bfromGame O (saltedVdeKeyExp d) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
        ∑ H, (O.toPMF H).toReal *
          Pr[(do
              let y' ← B (a, x0)
              return decide (y' = vdeH2 H a (vdeChain H a x0 d le_rfl))).run
            fun q => pure (H q)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    unfold saltedVdeKeyExp
    simp_rw [run_bind, run_sample, run_vdeChainM, run_query, pure_bind, vdeH2,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun H _ =>
      Finset.sum_congr rfl fun _ _ => by
        simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq, decide_eq_true_eq]
        split_ifs <;> simp_all
        ring
  rw [hrew, add_assoc]
  exact avg_bad_good_le O _ _
    (fun _ _ => (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
      (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (pmf_toReal_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _))
      (by positivity)).trans_eq (by simp))
    (fun _ ha => key_good_salt_le O B hB hTd ha) (by positivity)

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
