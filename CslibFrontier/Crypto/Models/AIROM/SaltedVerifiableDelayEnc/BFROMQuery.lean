/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.BFROMHelpers
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.EndpointGuess
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.LazyUnlock
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.UniformEval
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
      · simp only [ha, ↓reduceIte]
        linarith [hbad a ha]
      · simp only [ha, ↓reduceIte, zero_add]
        exact hgood a ha
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_add,
    inv_mul_cancel_left₀ hS.ne']
  have hbc : ((badSalts O).card : ℝ) ≤ (P : ℝ) := by exact_mod_cast card_badSalts_le O
  have hmul := mul_le_mul_of_nonneg_left hbc (by positivity : (0 : ℝ) ≤ (Fintype.card Salt : ℝ)⁻¹)
  exact add_le_add (by simpa [div_eq_inv_mul] using hmul) le_rfl

private theorem avg_sum_pmf_le_one {α X : Type} [Fintype α] [Fintype X] [Nonempty X]
    (μ : PMF α) (p : X → α → ℝ) (hp : ∀ x0 H, p x0 H ≤ 1) :
    (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X, ∑ H : α, (μ H).toReal * p x0 H ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x0 _ =>
    (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
      (hp x0 H)).trans_eq (Probability.PMF.sum_toReal μ))
    (by positivity)).trans_eq (avg_const 1)

private theorem solve_good_salt_le {Salt X : Type} {mLen d P T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : Salt × X → ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) X)
    (hB : ∀ c, (B c).IsQueryBounded T) (hTd : T < d) {a : Salt} (ha : a ∉ badSalts O) :
    (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X, ∑ H, (O.toPMF H).toReal *
        Pr[(B (a, x0) >>= fun x' => pure (decide (x' = vdeChain H a x0 d le_rfl))).run
          fun q => pure (H q)] ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_card_nsmul Finset.univ _ (((T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ))
      fun x0 _ => ?_)
    (by positivity)).trans_eq ?_
  · let ψ : (Fin (d + 1) → X) → BitString mLen → (VdeDomain Salt X d → VdeRange X mLen) → ℝ :=
      fun x _ H' => Pr[(B (a, x0) >>= fun x' => pure (decide (x' = x ⟨d, Nat.lt_succ_self d⟩))).run
        fun q => pure (H' q)]
    change (∑ H, (O.toPMF H).toReal *
        ψ (vdeEvalProof H a x0) (vdeH2 H a (vdeChain H a x0 d le_rfl)) H) ≤ _
    rw [sum_toReal_plantChain_avg_eq O ha x0 ψ]
    refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
        prob_plantChain_eq_last_le H a x0 y (B (a, x0)) (hB (a, x0)) hTd)
        (by positivity)).trans_eq (avg_const _)) ENNReal.toReal_nonneg).trans_eq ?_
    rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul]
  · rw [nsmul_eq_mul, Finset.card_univ, inv_mul_cancel_left₀ hX.ne']

private theorem bfrom_saltedVdeQuery_eq {Salt X α : Type} {mLen d P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq α]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (exp : (Salt × X → ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α) →
      ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) Bool)
    (B : Salt × X → ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α)
    (f : (VdeDomain Salt X d → VdeRange X mLen) → Salt → X → α)
    (hexp : ∀ H, (exp B).run (fun q => pure (H q)) =
      ($ᵗ Salt) >>= fun a => ($ᵗ X) >>= fun x0 =>
        (B (a, x0) >>= fun y => pure (decide (y = f H a x0))).run fun q => pure (H q)) :
    (Game.succProbability (bfromGame O exp B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
        ∑ H, (O.toPMF H).toReal *
          Pr[(B (a, x0) >>= fun y => pure (decide (y = f H a x0))).run fun q => pure (H q)] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [hexp, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem key_stub_avg_eq {Salt X : Type} {mLen d : ℕ}
    [DecidableEq Salt] [Fintype X] [Nonempty X] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X)
    (p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) (BitString mLen)) :
    (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ y : BitString mLen,
        (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
          (((ProbOracleComp.runWith (stubNoYStep H a (chainVec x0 tail))
            (p >>= fun y' => pure (decide (y' = y))) 0).map Prod.fst) true).toReal =
      (Fintype.card (BitString mLen) : ℝ)⁻¹ := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [show ∀ tail : Fin d → X, ∑ y : BitString mLen,
      (((ProbOracleComp.runWith (stubNoYStep H a (chainVec x0 tail))
        (p >>= fun y' => pure (decide (y' = y))) 0).map Prod.fst) true).toReal = 1 from
    fun tail => by
      let μ := (ProbOracleComp.runWith (stubNoYStep H a (chainVec x0 tail)) p 0).map Prod.fst
      refine (Finset.sum_congr rfl fun y _ => show _ = (μ y).toReal by
        rw [show (ProbOracleComp.runWith (stubNoYStep H a (chainVec x0 tail))
            (p >>= fun y' => pure (decide (y' = y))) 0).map Prod.fst =
            μ.bind fun y' => PMF.pure (decide (y' = y)) by
          rw [ProbOracleComp.runWith_bind, PMF.map_bind]
          simp only [ProbOracleComp.runWith_pure, μ, PMF.bind_map, Function.comp_def]
          exact congrArg (PMF.bind _) (funext fun _ => PMF.ext fun _ => by simp [PMF.pure_apply]),
          PMF.bind_apply, tsum_eq_single y]
        · simp [PMF.pure_apply]
        · exact fun y' hy' => by simp [PMF.pure_apply, decide_eq_false hy']).trans
        (Probability.PMF.sum_toReal μ)]
  rw [avg_const, mul_one]

private theorem key_good_salt_le {Salt X : Type} {mLen d P T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : Salt × X →
      ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) (BitString mLen))
    (hB : ∀ c, (B c).IsQueryBounded T) (hTd : T ≤ d) {a : Salt} (ha : a ∉ badSalts O) :
    (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X, ∑ H, (O.toPMF H).toReal *
        Pr[(B (a, x0) >>= fun y' =>
            pure (decide (y' = vdeH2 H a (vdeChain H a x0 d le_rfl)))).run fun q => pure (H q)] ≤
      (T : ℝ) / (Fintype.card X : ℝ) + (Fintype.card (BitString mLen) : ℝ)⁻¹ := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hM : (0 : ℝ) < Fintype.card (BitString mLen) := by exact_mod_cast Fintype.card_pos
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_card_nsmul Finset.univ _ _ fun x0 _ => ?_) (by positivity)).trans_eq
    (by rw [nsmul_eq_mul, Finset.card_univ, inv_mul_cancel_left₀ hX.ne'])
  rw [sum_toReal_plantChain_avg_eq O ha x0 fun _ y H' =>
    Pr[(B (a, x0) >>= fun y' => pure (decide (y' = y))).run fun q => pure (H' q)]]
  refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul])
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => by
    have hq : (B (a, x0) >>= fun y' => pure (decide (y' = y))).IsQueryBounded T :=
      ((hB (a, x0)).bind fun _ => .pure _ 0).mono (by omega)
    exact (sub_le_iff_le_add.mp ((le_abs_self _).trans
      (abs_plantChain_sub_stubNoY_le H a x0 y _ hq hTd)))) (by positivity)).trans_eq ?_
  rw [Finset.sum_add_distrib, mul_add, key_stub_avg_eq H a x0 (B (a, x0)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hM.ne', add_comm]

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
  rw [bfrom_saltedVdeQuery_eq O (saltedVdeSolveExp d) B (fun H a x0 => vdeChain H a x0 d le_rfl)
    fun H => by
      simp only [saltedVdeSolveExp, run_bind, run_sample, run_vdeChainM, pure_bind]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
        congrArg pure (by simp [decide_eq_decide]))))]
  exact avg_bad_good_le O _ _
    (fun _ _ => avg_sum_pmf_le_one O.toPMF _ fun _ _ => Probability.PMF.toReal_apply_le_one _ _)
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
  rw [bfrom_saltedVdeQuery_eq O (saltedVdeKeyExp d) B
    (fun H a x0 => vdeH2 H a (vdeChain H a x0 d le_rfl))
    fun H => by
      simp only [saltedVdeKeyExp, run_bind, run_sample, run_vdeChainM, run_query,
        pure_bind, vdeH2]
      rfl, add_assoc]
  exact avg_bad_good_le O _ _
    (fun _ _ => avg_sum_pmf_le_one O.toPMF _ fun _ _ => Probability.PMF.toReal_apply_le_one _ _)
    (fun _ ha => key_good_salt_le O B hB hTd ha) (by positivity)

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
