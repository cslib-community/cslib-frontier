/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.Coupling
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Two-Stage HKDF `AI-ROM` and Asymptotic Security Bounds

This module lifts the two-hop concrete `(P, T)`-`BF-ROM` bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.BFROM` to `(S, T)`-`AI-ROM` distinguishing bounds
(averaged over an arbitrary source distribution `ikmDist : PMF IKM`) by extending the bit-fixing
presampling decomposition from `CslibFrontier.Crypto.Models.AIROM.Core` to `PMF`-mixed
experiments.

It provides a direct `S = 0` bound with no salt or slack overhead, exponential, linear, and
balanced square-root `(S, T)`-`AI-ROM` bounds, uniform-`IKM` specializations, and a sharp
asymptotic `Negligible` corollary requiring no lower bound on `|Salt n|` (splitting `S n = 0`
from `1 <= S n`).

## Main results

* `Cslib.Crypto.AIROM.airom_saltedHkdf_zero_advice_le`: direct `S = 0` `AI-ROM` bound.
* `Cslib.Crypto.AIROM.airom_saltedHkdf_exp_le`: exponential-form `(S, T)`-`AI-ROM` bound.
* `Cslib.Crypto.AIROM.airom_saltedHkdf_le`: linear `(S, T)`-`AI-ROM` bound.
* `Cslib.Crypto.AIROM.airom_saltedHkdf_le_sqrt`: balanced square-root `(S, T)`-`AI-ROM` bound.
* `Cslib.Crypto.AIROM.airom_saltedHkdf_uniform_le`: linear `(S, T)`-`AI-ROM` bound for uniform
  `IKM`.
* `Cslib.Crypto.AIROM.negligible_airom_saltedHkdf`: sharp asymptotic `Negligible` corollary without
  a salt-size lower bound.
* `Cslib.Crypto.AIROM.negligible_airom_saltedHkdf_uniform`: specialization to uniform `IKM`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### `PMF`-Mixed Bit-Fixing Presampling Helper -/

section PMFPresampling

private theorem card_bitString_rpow_hkdf (S : ℕ) :
    (Fintype.card (BitString S) : ℝ) = (2 : ℝ) ^ (S : ℝ) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_cast

private theorem pmf_cond_uniformOracle_le {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S : ℕ} (preprocess : (D → R) → BitString S) (σ : BitString S)
    (hσ : 0 < ((((uniformOracle D R).map fun H => (preprocess H, H)).map Prod.fst) σ).toReal)
    (H : D → R) :
    (Probability.PMF.conditionalSnd
        ((uniformOracle D R).map fun H => (preprocess H, H)) σ H).toReal ≤
      ((((uniformOracle D R).map fun H => (preprocess H, H)).map Prod.fst) σ).toReal⁻¹ /
        (Fintype.card R : ℝ) ^ Fintype.card D := by
  let joint := (uniformOracle D R).map fun H => (preprocess H, H)
  have hmulR : ((joint.map Prod.fst) σ).toReal *
      (Probability.PMF.conditionalSnd joint σ H).toReal = (joint (σ, H)).toReal := by
    rw [← ENNReal.toReal_mul, Probability.PMF.marginal_mul_conditionalSnd]
  have hjoint_le : (joint (σ, H)).toReal ≤ 1 / (Fintype.card R : ℝ) ^ Fintype.card D := by
    have hcard : (Fintype.card (D → R) : ℝ) = (Fintype.card R : ℝ) ^ Fintype.card D := by simp
    have hle : joint (σ, H) ≤ (Fintype.card (D → R) : ℝ≥0∞)⁻¹ := by
      simp only [joint, PMF.map_apply, uniformOracle, PMF.uniformOfFintype_apply]
      rw [tsum_fintype, Finset.sum_eq_single H]
      · split_ifs
        · exact le_rfl
        · exact bot_le
      · intro H' _ hne
        have : (σ, H) ≠ (preprocess H', H') := fun h => hne (Prod.mk.inj h).2.symm
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simpa [hcard, one_div] using ENNReal.toReal_mono (by simp) hle
  refine ((le_div_iff₀ hσ).mpr (by linarith)).trans_eq ?_
  ring

private theorem pmf_eval_of_decomp {D R ι : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Fintype ι] {P : ℕ} {δ : ℝ} (X : PMF (D → R)) (w : PMF ι)
    (pieces : List (DenseComponent D R P δ)) (rem : (D → R) → ℝ)
    (hdecomp : ∀ H, (X H).toReal = (pieces.map fun c => c.weight * (c.dist H).toReal).sum + rem H)
    (prog : ι → ProbOracleComp (fun _ : D => R) Bool) :
    ∑ i : ι, (w i).toReal * Pr[evalAgainstOracle X (prog i)] =
      (pieces.map fun c => c.weight *
        ∑ i : ι, (w i).toReal * Pr[evalAgainstOracle c.dist (prog i)]).sum +
        ∑ H : D → R, rem H * ∑ i : ι, (w i).toReal * Pr[(prog i).run fun x => pure (H x)] := by
  have hsingle (i : ι) : Pr[evalAgainstOracle X (prog i)] =
      (pieces.map fun c => c.weight * Pr[evalAgainstOracle c.dist (prog i)]).sum +
        ∑ H : D → R, rem H * Pr[(prog i).run fun x => pure (H x)] := by
    simp only [evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    calc ∑ H : D → R, (X H).toReal * Pr[(prog i).run fun x => pure (H x)]
        = (∑ H : D → R, (pieces.map fun c => c.weight * (c.dist H).toReal).sum *
            Pr[(prog i).run fun x => pure (H x)]) +
          ∑ H : D → R, rem H * Pr[(prog i).run fun x => pure (H x)] := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun H _ => by rw [hdecomp H, add_mul]
      _ = (pieces.map fun c => c.weight *
            ∑ H : D → R, (c.dist H).toReal * Pr[(prog i).run fun x => pure (H x)]).sum +
          ∑ H : D → R, rem H * Pr[(prog i).run fun x => pure (H x)] := by
          congr 1
          clear hdecomp
          induction pieces with
          | nil => simp
          | cons c cs ih =>
            simp only [List.map_cons, List.sum_cons, add_mul]
            rw [Finset.sum_add_distrib, ih, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun H _ => by ring
  simp_rw [hsingle, mul_add, Finset.sum_add_distrib]
  congr 1
  · clear hdecomp hsingle
    induction pieces with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun i _ => by ring

private theorem list_sum_weighted_diff_le {ι : Type*} (l : List ι) (w f g : ι → ℝ) {B : ℝ}
    (hw : ∀ x ∈ l, 0 ≤ w x) (hdiff : ∀ x ∈ l, |f x - g x| ≤ B) :
    |(l.map fun x => w x * f x).sum - (l.map fun x => w x * g x).sum| ≤ (l.map w).sum * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, add_sub_add_comm, add_mul]
    have h1 := abs_add_le (w x * f x - w x * g x)
      ((xs.map fun y => w y * f y).sum - (xs.map fun y => w y * g y).sum)
    have h2 : |w x * f x - w x * g x| ≤ w x * B := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw x List.mem_cons_self)]
      exact mul_le_mul_of_nonneg_left (hdiff x List.mem_cons_self) (hw x List.mem_cons_self)
    exact h1.trans (add_le_add h2
      (ih (fun y hy => hw y (List.mem_cons_of_mem x hy))
        (fun y hy => hdiff y (List.mem_cons_of_mem x hy))))

private theorem list_weights_sum_le_one {D R : Type} [Finite D] [Fintype R] {P : ℕ} {δ : ℝ}
    (X : PMF (D → R)) (pieces : List (DenseComponent D R P δ)) (rem : (D → R) → ℝ)
    (hrem0 : ∀ H, 0 ≤ rem H)
    (hdecomp : ∀ H, (X H).toReal = (pieces.map fun c => c.weight * (c.dist H).toReal).sum + rem H) :
    (pieces.map (·.weight)).sum ≤ 1 := by
  have : Fintype D := Fintype.ofFinite D
  classical
  have hsum : (∑ H : D → R, (X H).toReal) =
      (pieces.map (·.weight)).sum + ∑ H : D → R, rem H := by
    calc ∑ H : D → R, (X H).toReal
        = (∑ H : D → R, (pieces.map fun c => c.weight * (c.dist H).toReal).sum) +
            ∑ H : D → R, rem H := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun H _ => hdecomp H
      _ = (pieces.map (·.weight)).sum + ∑ H : D → R, rem H := by
          congr 1
          clear hdecomp
          induction pieces with
          | nil => simp
          | cons c cs ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Probability.PMF.sum_toReal c.dist,
              mul_one, ih]
  rw [Probability.PMF.sum_toReal X] at hsum
  have hrem_nn : 0 ≤ ∑ H : D → R, rem H := Finset.sum_nonneg fun H _ => hrem0 H
  linarith

private theorem airom_pmf_cond_eq {D R ι γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [Fintype ι] {S : ℕ} (w : PMF ι)
    (exp : ι → (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R S γ α) :
    let joint := (uniformOracle D R).map fun H => (A.preprocess H, H)
    Pr[w.bind fun i => airomGame (exp i) A] =
      ∑ σ : BitString S, ((joint.map Prod.fst) σ).toReal *
        ∑ i : ι, (w i).toReal *
          Pr[evalAgainstOracle (Probability.PMF.conditionalSnd joint σ) (exp i (A.online σ))] := by
  intro joint
  have h1 (i : ι) : Pr[airomGame (exp i) A] =
      ∑ σ : BitString S, ((joint.map Prod.fst) σ).toReal *
        Pr[evalAgainstOracle (Probability.PMF.conditionalSnd joint σ) (exp i (A.online σ))] := by
    have hcond := Probability.PMF.sum_conditionalSnd_map (uniformOracle D R) A.preprocess
      (fun σ H => Pr[(exp i (A.online σ)).run fun x => pure (H x)])
    have hmap := (Probability.PMF.sum_map_mul (uniformOracle D R) A.preprocess (fun σ =>
      ∑ H' : D → R, (Probability.PMF.conditionalSnd joint σ H').toReal *
        Pr[(exp i (A.online σ)).run fun x => pure (H' x)])).symm
    have hfst : joint.map Prod.fst = (uniformOracle D R).map A.preprocess := by
      simp only [joint, PMF.map_comp, Function.comp_def]
    simp only [airomGame, Probability.PMF.bind_apply_toReal]
    rw [← hcond, hmap, hfst]
    exact Finset.sum_congr rfl fun σ _ => by
      simp only [evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  rw [Probability.PMF.bind_apply_toReal]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem airom_pmf_comp_diff_le {D R ι γ α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [Fintype ι]
    {S T T_exp P : ℕ} {slack ε : ℝ} (w : PMF ι)
    (exp₀ : ι → (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (exp₁ : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (hexp₀ : ∀ i B, (∀ c, (B c).IsQueryBounded T) → (exp₀ i B).IsQueryBounded T_exp)
    (hexp₁ : ∀ B, (∀ c, (B c).IsQueryBounded T) → (exp₁ B).IsQueryBounded T_exp)
    (A : AIROMAdversary D R S γ α) (hA : A.IsQueryBounded T) (hP : 1 ≤ P)
    (hbf : ∀ (O : BitFixingOracle D R P) (σ : BitString S),
      (Game.advantage (w.bind fun i => bfromGame O (exp₀ i) (A.online σ))
        (bfromGame O exp₁ (A.online σ)) : ℝ) ≤ ε)
    (σ : BitString S) (hslack : 0 < slack)
    (c : DenseComponent D R P (((S : ℝ) + slack) / (P : ℝ))) :
    let η : ℝ := 1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)))
    |(∑ i : ι, (w i).toReal * Pr[evalAgainstOracle c.dist (exp₀ i (A.online σ))]) -
      Pr[evalAgainstOracle c.dist (exp₁ (A.online σ))]| ≤ ε + 2 * η := by
  classical
  intro η
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP
  have hδ_nn : 0 ≤ ((S : ℝ) + slack) / (P : ℝ) := div_nonneg (by positivity) hP_pos.le
  have hη_eq : Real.log 2 * (T_exp : ℝ) * (((S : ℝ) + slack) / (P : ℝ)) =
      Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ) := by ring
  have h0 : |(∑ i : ι, (w i).toReal * Pr[evalAgainstOracle c.dist (exp₀ i (A.online σ))]) -
      (∑ i : ι, (w i).toReal * Pr[evalAgainstOracle c.oracle.toPMF (exp₀ i (A.online σ))])| ≤
      η := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i : ι, (w i).toReal * η := Finset.sum_le_sum fun i _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hd := dense_to_bitFixing_distinguish c.oracle hδ_nn c.dense
            (hexp₀ i (A.online σ) (hA.online_bounded σ))
          rwa [hη_eq, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at hd
      _ = η := by rw [← Finset.sum_mul, Probability.PMF.sum_toReal w, one_mul]
  have h1 : |(∑ i : ι, (w i).toReal * Pr[evalAgainstOracle c.oracle.toPMF (exp₀ i (A.online σ))]) -
      Pr[evalAgainstOracle c.oracle.toPMF (exp₁ (A.online σ))]| ≤ ε := by
    have hb := hbf c.oracle σ
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      Probability.PMF.bind_apply_toReal] at hb
    simpa only [bfromGame] using hb
  have h2 : |Pr[evalAgainstOracle c.oracle.toPMF (exp₁ (A.online σ))] -
      Pr[evalAgainstOracle c.dist (exp₁ (A.online σ))]| ≤ η := by
    have hd := dense_to_bitFixing_distinguish c.oracle hδ_nn c.dense
      (hexp₁ (A.online σ) (hA.online_bounded σ))
    rwa [hη_eq, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      abs_sub_comm] at hd
  linarith [abs_sub_le
    (∑ i : ι, (w i).toReal * Pr[evalAgainstOracle c.dist (exp₀ i (A.online σ))])
    (∑ i : ι, (w i).toReal * Pr[evalAgainstOracle c.oracle.toPMF (exp₀ i (A.online σ))])
    (Pr[evalAgainstOracle c.dist (exp₁ (A.online σ))]),
    abs_sub_le
    (∑ i : ι, (w i).toReal * Pr[evalAgainstOracle c.oracle.toPMF (exp₀ i (A.online σ))])
    (Pr[evalAgainstOracle c.oracle.toPMF (exp₁ (A.online σ))])
    (Pr[evalAgainstOracle c.dist (exp₁ (A.online σ))])]

private theorem airom_pmf_fiber_diff_le {D R ι γ α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [Fintype ι]
    {S T T_exp P : ℕ} {slack ε : ℝ} (w : PMF ι)
    (exp₀ : ι → (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (exp₁ : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (hexp₀ : ∀ i B, (∀ c, (B c).IsQueryBounded T) → (exp₀ i B).IsQueryBounded T_exp)
    (hexp₁ : ∀ B, (∀ c, (B c).IsQueryBounded T) → (exp₁ B).IsQueryBounded T_exp)
    (A : AIROMAdversary D R S γ α) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) (hslack : 0 < slack)
    (hbf : ∀ (O : BitFixingOracle D R P) (σ : BitString S),
      (Game.advantage (w.bind fun i => bfromGame O (exp₀ i) (A.online σ))
        (bfromGame O exp₁ (A.online σ)) : ℝ) ≤ ε)
    (σ : BitString S)
    (pieces : List (DenseComponent D R P (((S : ℝ) + slack) / (P : ℝ))))
    (rem : (D → R) → ℝ) (hrem0 : ∀ H, 0 ≤ rem H)
    (hdecomp : ∀ H,
      (Probability.PMF.conditionalSnd ((uniformOracle D R).map fun H => (A.preprocess H, H)) σ
        H).toReal = (pieces.map fun c => c.weight * (c.dist H).toReal).sum + rem H) :
    let X := Probability.PMF.conditionalSnd ((uniformOracle D R).map fun H => (A.preprocess H, H)) σ
    let η : ℝ := 1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)))
    |(∑ i : ι, (w i).toReal * Pr[evalAgainstOracle X (exp₀ i (A.online σ))]) -
        Pr[evalAgainstOracle X (exp₁ (A.online σ))]| ≤ ε + 2 * η + ∑ H : D → R, rem H := by
  classical
  intro X η
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP
  have hε : 0 ≤ ε := (NNReal.coe_nonneg _).trans
    (hbf ⟨∅, Nat.zero_le P, fun _ => Classical.choice ‹Nonempty R›⟩ (fun _ => false))
  have hη_nn : 0 ≤ η := by
    have : 0 ≤ Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
        (by positivity)) hP_pos.le
    dsimp only [η]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr this)]
  have hpieces := list_sum_weighted_diff_le pieces (·.weight)
    (fun c => ∑ i : ι, (w i).toReal * Pr[evalAgainstOracle c.dist (exp₀ i (A.online σ))])
    (fun c => Pr[evalAgainstOracle c.dist (exp₁ (A.online σ))])
    (fun c _ => c.weight_pos.le)
    (fun c _ => airom_pmf_comp_diff_le w exp₀ exp₁ hexp₀ hexp₁ A hA hP hbf σ hslack c)
  have hrem_le :
      |(∑ H : D → R, rem H * ∑ i : ι, (w i).toReal *
          Pr[(exp₀ i (A.online σ)).run fun x => pure (H x)]) -
        (∑ H : D → R, rem H * Pr[(exp₁ (A.online σ)).run fun x => pure (H x)])| ≤
      ∑ H : D → R, rem H := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hrem0 H)]
    refine mul_le_of_le_one_right (hrem0 H) (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
    · have h0_le : ∑ i : ι, (w i).toReal * Pr[(exp₀ i (A.online σ)).run fun x => pure (H x)] ≤ 1 :=
        (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal w)
      linarith [ENNReal.toReal_nonneg (a := ProbComp.eval ((exp₁ (A.online σ)).run fun x =>
        pure (H x)) true)]
    · have h0_nn : 0 ≤ ∑ i : ι, (w i).toReal *
          Pr[(exp₀ i (A.online σ)).run fun x => pure (H x)] :=
        Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      linarith [Probability.PMF.toReal_apply_le_one (ProbComp.eval ((exp₁ (A.online σ)).run fun x =>
        pure (H x))) true]
  have hdec0 := pmf_eval_of_decomp X w pieces rem hdecomp (fun i => exp₀ i (A.online σ))
  have hdec1 := pmf_eval_of_decomp X (PMF.pure ()) pieces rem hdecomp (fun _ => exp₁ (A.online σ))
  simp only [Fintype.sum_unique, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul] at hdec1
  rw [hdec0, hdec1, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add
    (hpieces.trans (mul_le_of_le_one_left (by positivity)
      (list_weights_sum_le_one X pieces rem hrem0 hdecomp))) hrem_le)

private theorem airom_to_bfrom_pmf_distinguish_exp_of_le {D R ι γ α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [Finite ι]
    {S T T_exp P : ℕ} (w : PMF ι)
    (exp₀ : ι → (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (exp₁ : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (hexp₀ : ∀ i B, (∀ c, (B c).IsQueryBounded T) → (exp₀ i B).IsQueryBounded T_exp)
    (hexp₁ : ∀ B, (∀ c, (B c).IsQueryBounded T) → (exp₁ B).IsQueryBounded T_exp)
    (A : AIROMAdversary D R S γ α) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hbf : ∀ (O : BitFixingOracle D R P) (σ : BitString S),
      (Game.advantage (w.bind fun i => bfromGame O (exp₀ i) (A.online σ))
        (bfromGame O exp₁ (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (w.bind fun i => airomGame (exp₀ i) A) (airomGame exp₁ A) : ℝ) ≤
      ε + 2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  let joint := (uniformOracle D R).map fun H => (A.preprocess H, H)
  set η : ℝ := 1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)))
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP
  have hδ_pos : 0 < ((S : ℝ) + slack) / (P : ℝ) := div_pos (by positivity) hP_pos
  have hPδ : (P : ℝ) * (((S : ℝ) + slack) / (P : ℝ)) = (S : ℝ) + slack :=
    mul_div_cancel₀ _ hP_pos.ne'
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    airom_pmf_cond_eq w exp₀ A]
  have h1 := airom_pmf_cond_eq (PMF.pure ()) (fun _ => exp₁) A
  simp only [PMF.pure_bind, Fintype.sum_unique, PMF.pure_apply, ↓reduceIte,
    ENNReal.toReal_one, one_mul] at h1
  rw [h1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ σ : BitString S, |((joint.map Prod.fst) σ).toReal * _ -
          ((joint.map Prod.fst) σ).toReal * _|
      ≤ ∑ σ : BitString S, (((joint.map Prod.fst) σ).toReal * (ε + 2 * η) +
          (2 : ℝ) ^ (-((S : ℝ) + slack))) := Finset.sum_le_sum fun σ _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        by_cases hp : ((joint.map Prod.fst) σ).toReal = 0
        · rw [hp, zero_mul, zero_mul, zero_add]
          positivity
        · have hp_pos : 0 < ((joint.map Prod.fst) σ).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
          let X := Probability.PMF.conditionalSnd joint σ
          obtain ⟨pieces, rem, hrem0, hremSum, hdecomp⟩ :=
            exists_dense_decomposition_of_mass_le X
              (K := ((joint.map Prod.fst) σ).toReal⁻¹) (inv_pos.mpr hp_pos) hδ_pos P
              (pmf_cond_uniformOracle_le A.preprocess σ hp_pos)
          rw [hPδ] at hremSum
          have hfib := airom_pmf_fiber_diff_le w exp₀ exp₁ hexp₀ hexp₁ A hA hP hslack hbf σ
            pieces rem hrem0 hdecomp
          have hmul := mul_le_mul_of_nonneg_left (hfib.trans (add_le_add le_rfl hremSum)) hp_pos.le
          rwa [mul_add, mul_inv_cancel_left₀ hp_pos.ne'] at hmul
    _ = ε + 2 * η + (2 : ℝ) ^ (-slack) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_bitString_rpow_hkdf,
          ← Real.rpow_add two_pos]
        congr 2
        ring

end PMFPresampling

/-! ### `AI-ROM` Bounds (Zero-Advice, Linear, Exponential, and Balanced Square-Root) -/

section AIROMBounds

variable {Salt IKM Info Key : Type} {S L P T : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype IKM] [Nonempty IKM] [DecidableEq IKM]
  [Fintype Info] [DecidableEq Info]
  [Fintype Key] [Nonempty Key] [DecidableEq Key]

/-- Direct `S = 0` `AI-ROM` salted HKDF bound with zero salt or presampling overhead. -/
public theorem airom_saltedHkdf_zero_advice_le
    (ikmDist : PMF IKM) {pmax : ℝ} (hmax : ∀ x : IKM, Pr[ikmDist, {x}] ≤ pmax)
    (info : Info)
    (A : AIROMAdversary (SaltedHKDFDomain Salt IKM Info Key L) Key 0
      (Salt × (Fin L → Key)) Bool)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedHkdfRealGame ikmDist info A) (saltedHkdfIdealGame A) : ℝ) ≤
      (T : ℝ) * pmax + (T : ℝ) / (Fintype.card Key : ℝ) := by
  let O0 : BitFixingOracle (SaltedHKDFDomain Salt IKM Info Key L) Key 0 :=
    ⟨∅, le_rfl, fun _ => Classical.choice ‹Nonempty Key›⟩
  let σ0 : BitString 0 := fun i => Fin.elim0 i
  have hO0 := emptyOracle_toPMF_eq_uniform
    (D := SaltedHKDFDomain Salt IKM Info Key L) (fun _ => Classical.choice ‹Nonempty Key›)
  have hσ (H : SaltedHKDFDomain Salt IKM Info Key L → Key) : A.preprocess H = σ0 := by
    funext i
    exact Fin.elim0 i
  have hreal : saltedHkdfRealGame ikmDist info A =
      bfromSaltedHkdfRealGame O0 ikmDist info (A.online σ0) := by
    simp only [saltedHkdfRealGame, bfromSaltedHkdfRealGame, airomGame, hσ, bfromGame,
      evalAgainstOracle]
    rw [hO0]
  have hideal : saltedHkdfIdealGame A = bfromGame O0 saltedHkdfIdealExp (A.online σ0) := by
    simp only [saltedHkdfIdealGame, airomGame, hσ, bfromGame, evalAgainstOracle]
    rw [hO0]
  rw [hreal, hideal]
  simpa using bfrom_saltedHkdf_le O0 ikmDist hmax info (A.online σ0) (hA.online_bounded σ0)

/-- Exponential-form `(S, T)`-`AI-ROM` salted HKDF distinguishing bound. -/
public theorem airom_saltedHkdf_exp_le
    (ikmDist : PMF IKM) {pmax : ℝ} (hmax : ∀ x : IKM, Pr[ikmDist, {x}] ≤ pmax)
    (info : Info)
    (A : AIROMAdversary (SaltedHKDFDomain Salt IKM Info Key L) Key S
      (Salt × (Fin L → Key)) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedHkdfRealGame ikmDist info A) (saltedHkdfIdealGame A) : ℝ) ≤
      ((P : ℝ) * pmax / (Fintype.card Salt : ℝ) + (T : ℝ) * pmax +
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)) +
          (T : ℝ) / (Fintype.card Key : ℝ)) +
        2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) *
          ((T + L + 1 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_pmf_distinguish_exp_of_le ikmDist (fun ikm => saltedHkdfRealExp ikm info)
    saltedHkdfIdealExp
    (fun ikm _ hB => isQueryBounded_saltedHkdfRealExp ikm info hB)
    (fun _ hB => (isQueryBounded_saltedHkdfIdealExp hB).mono (by omega))
    A hA hP hslack fun O σ => bfrom_saltedHkdf_le O ikmDist hmax info (A.online σ)
      (hA.online_bounded σ)

/-- Linear `(S, T)`-`AI-ROM` salted HKDF distinguishing bound. -/
public theorem airom_saltedHkdf_le
    (ikmDist : PMF IKM) {pmax : ℝ} (hmax : ∀ x : IKM, Pr[ikmDist, {x}] ≤ pmax)
    (info : Info)
    (A : AIROMAdversary (SaltedHKDFDomain Salt IKM Info Key L) Key S
      (Salt × (Fin L → Key)) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedHkdfRealGame ikmDist info A) (saltedHkdfIdealGame A) : ℝ) ≤
      ((P : ℝ) * pmax / (Fintype.card Salt : ℝ) + (T : ℝ) * pmax +
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)) +
          (T : ℝ) / (Fintype.card Key : ℝ)) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + L + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  have h1 := airom_saltedHkdf_exp_le ikmDist hmax info A hA hP hslack
  have h2 := Real.add_one_le_exp
    (-(Real.log 2 * ((S : ℝ) + slack) * ((T + L + 1 : ℕ) : ℝ) / (P : ℝ)))
  have h3 : 2 * (Real.log 2 * ((S : ℝ) + slack) * ((T + L + 1 : ℕ) : ℝ) / (P : ℝ)) =
      2 * Real.log 2 * ((S : ℝ) + slack) * ((T + L + 1 : ℕ) : ℝ) / (P : ℝ) := by ring
  linarith

/-- Balanced square-root `(S, T)`-`AI-ROM` salted HKDF distinguishing bound, optimizing `P` to
balance `P * (pmax + 1 / |Key|) / |Salt|` against `2 * log 2 * (S + slack) * (T + L + 1) / P`. -/
public theorem airom_saltedHkdf_le_sqrt
    (ikmDist : PMF IKM) {pmax : ℝ} (hmax : ∀ x : IKM, Pr[ikmDist, {x}] ≤ pmax)
    (info : Info)
    (A : AIROMAdversary (SaltedHKDFDomain Salt IKM Info Key L) Key S
      (Salt × (Fin L → Key)) Bool)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let q : ℝ := pmax + 1 / (Fintype.card Key : ℝ)
    let T_exp : ℝ := ((T + L + 1 : ℕ) : ℝ)
    (Game.advantage (saltedHkdfRealGame ikmDist info A) (saltedHkdfIdealGame A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp * q / (Fintype.card Salt : ℝ)) +
        q / (Fintype.card Salt : ℝ) + (T : ℝ) * q + (2 : ℝ) ^ (-slack) := by
  intro q T_exp
  have hpmax_nn : 0 ≤ pmax := by
    have h0 := hmax (Classical.choice ‹Nonempty IKM›)
    change (ikmDist.toOuterMeasure {Classical.choice ‹Nonempty IKM›}).toReal ≤ pmax at h0
    rw [PMF.toOuterMeasure_apply_singleton] at h0
    exact ENNReal.toReal_nonneg.trans h0
  have hSalt_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hKey_pos : (0 : ℝ) < Fintype.card Key := by exact_mod_cast Fintype.card_pos (α := Key)
  have hq_pos : 0 < q := by
    dsimp only [q]
    positivity
  set num : ℝ := ((S : ℝ) + slack) * T_exp
  set α : ℝ := q / (Fintype.card Salt : ℝ)
  have hα_pos : 0 < α := by positivity
  have hnum_pos : 0 < num := by positivity
  set P₀ : ℕ := max 1 (Nat.ceil (Real.sqrt (num / α)))
  have h1 := airom_saltedHkdf_le ikmDist hmax info A hA (P := P₀) (le_max_left _ _) hslack
  have hP_ge : Real.sqrt (num / α) ≤ (P₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hP_le : (P₀ : ℝ) ≤ Real.sqrt (num / α) + 1 := by
    have hcast : (P₀ : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (num / α)) : ℝ) := by simp [P₀]
    rw [hcast]
    exact max_le (by linarith [Real.sqrt_nonneg (num / α)])
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have hrad_eq : num * α = ((S : ℝ) + slack) * T_exp * q / (Fintype.card Salt : ℝ) := by
    dsimp only [num, α]
    ring
  have ht1 : (P₀ : ℝ) * α ≤ Real.sqrt (num * α) + α := by
    refine (mul_le_mul_of_nonneg_right hP_le hα_pos.le).trans_eq ?_
    rw [add_mul, one_mul, Real.sqrt_div hnum_pos.le, Real.sqrt_mul hnum_pos.le]
    have hs := Real.sqrt_pos.mpr hα_pos
    field_simp [hs.ne']
    nlinarith [Real.sq_sqrt hα_pos.le, Real.sqrt_nonneg num]
  have ht2 : num / (P₀ : ℝ) ≤ Real.sqrt (num * α) := by
    refine (div_le_div_of_nonneg_left hnum_pos.le
      (Real.sqrt_pos.mpr (div_pos hnum_pos hα_pos)) hP_ge).trans_eq ?_
    rw [Real.sqrt_div hnum_pos.le, Real.sqrt_mul hnum_pos.le]
    have hs1 := Real.sqrt_pos.mpr hnum_pos
    have hs2 := Real.sqrt_pos.mpr hα_pos
    field_simp [hs1.ne', hs2.ne']
    rw [Real.sq_sqrt hnum_pos.le]
  have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hrew : (P₀ : ℝ) * pmax / (Fintype.card Salt : ℝ) + (T : ℝ) * pmax +
      (P₀ : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)) +
      (T : ℝ) / (Fintype.card Key : ℝ) = (P₀ : ℝ) * α + (T : ℝ) * q := by
    dsimp only [α, q]
    ring
  have hrew2 : 2 * Real.log 2 * ((S : ℝ) + slack) * ((T + L + 1 : ℕ) : ℝ) / (P₀ : ℝ) =
      2 * Real.log 2 * (num / (P₀ : ℝ)) := by
    dsimp only [num, T_exp]
    ring
  rw [← hrad_eq]
  linarith [mul_le_mul_of_nonneg_left ht2 (by linarith : 0 ≤ 2 * Real.log 2)]

/-- Linear `(S, T)`-`AI-ROM` bound specialized to uniformly random `IKM`. -/
public theorem airom_saltedHkdf_uniform_le (info : Info)
    (A : AIROMAdversary (SaltedHKDFDomain Salt IKM Info Key L) Key S
      (Salt × (Fin L → Key)) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedHkdfRealGame (PMF.uniformOfFintype IKM) info A)
      (saltedHkdfIdealGame A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ)) +
          (T : ℝ) / (Fintype.card IKM : ℝ) +
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)) +
          (T : ℝ) / (Fintype.card Key : ℝ)) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + L + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  have h := airom_saltedHkdf_le (PMF.uniformOfFintype IKM)
    (pmax := (Fintype.card IKM : ℝ)⁻¹)
    (fun x => by
      rw [PMF.toOuterMeasure_apply_singleton, Probability.PMF.uniformOfFintype_apply_toReal])
    info A hA hP hslack
  refine h.trans_eq ?_
  ring

end AIROMBounds

/-! ### Sharp Asymptotic `AI-ROM` Security -/

private theorem airom_hkdf_asymp_step {Salt IKM Info Key : Type} {S T L n : ℕ} {pmax : ℝ≥0}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype IKM] [Nonempty IKM] [DecidableEq IKM]
    [Fintype Info] [DecidableEq Info]
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    (ikmDist : PMF IKM) (info : Info)
    (hmax : ∀ x : IKM, Pr[ikmDist, {x}] ≤ (pmax : ℝ))
    (hKey : 2 ^ n ≤ Fintype.card Key)
    (A : AIROMAdversary (SaltedHKDFDomain Salt IKM Info Key L) Key S
      (Salt × (Fin L → Key)) Bool)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedHkdfRealGame ikmDist info A) (saltedHkdfIdealGame A) : ℝ) ≤
      3 * Real.sqrt ((((n + 2) * (T + L + 1) : ℕ) : ℝ) *
          ((S : ℝ) * (pmax : ℝ) / (Fintype.card Salt : ℝ) +
            (S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)))) +
        ((T + 1 : ℕ) : ℝ) * ((pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹) +
        ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hK_le : 1 / (Fintype.card Key : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast hKey)
  have hSalt_ge : (1 : ℝ) ≤ (Fintype.card Salt : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Salt)
  by_cases hS0 : S = 0
  · subst hS0
    have hb := airom_saltedHkdf_zero_advice_le ikmDist hmax info A hA
    have h1 : (T : ℝ) / (Fintype.card Key : ℝ) ≤ (T : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hK_le (by positivity)
    have h2 : (T : ℝ) * ((pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹) ≤
        ((T + 1 : ℕ) : ℝ) * ((pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹) := by
      gcongr
      linarith
    have hnn1 : 0 ≤ 3 * Real.sqrt ((((n + 2) * (T + L + 1) : ℕ) : ℝ) *
        ((0 : ℝ) * (pmax : ℝ) / (Fintype.card Salt : ℝ) +
          (0 : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)))) := by positivity
    have hnn2 : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
    simpa only [Nat.cast_zero] using show _ ≤ _ by linarith
  · have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
    have hb := airom_saltedHkdf_le_sqrt ikmDist hmax info A hA
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    dsimp only at hb
    have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hslack_le : (S : ℝ) + ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * (S : ℝ) := by
      push_cast
      nlinarith
    have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + L + 1 : ℕ) : ℝ) *
          ((pmax : ℝ) + 1 / (Fintype.card Key : ℝ)) / (Fintype.card Salt : ℝ) ≤
        (((n + 2) * (T + L + 1) : ℕ) : ℝ) *
          ((S : ℝ) * (pmax : ℝ) / (Fintype.card Salt : ℝ) +
            (S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ))) := by
      calc _ ≤ (((n + 2 : ℕ) : ℝ) * (S : ℝ)) * ((T + L + 1 : ℕ) : ℝ) *
              ((pmax : ℝ) + 1 / (Fintype.card Key : ℝ)) / (Fintype.card Salt : ℝ) := by gcongr
        _ = _ := by
            push_cast
            ring
    have ht_sqrt := mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
    have hq_le : (pmax : ℝ) + 1 / (Fintype.card Key : ℝ) ≤ (pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹ := by
      linarith
    have ht_div : ((pmax : ℝ) + 1 / (Fintype.card Key : ℝ)) / (Fintype.card Salt : ℝ) ≤
        (pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹ := (div_le_self (by positivity) hSalt_ge).trans hq_le
    have ht_T : (T : ℝ) * ((pmax : ℝ) + 1 / (Fintype.card Key : ℝ)) ≤
        (T : ℝ) * ((pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹) := mul_le_mul_of_nonneg_left hq_le (by positivity)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hcomb : (pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹ + (T : ℝ) * ((pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹) =
        ((T + 1 : ℕ) : ℝ) * ((pmax : ℝ) + ((2 : ℝ) ^ n)⁻¹) := by
      push_cast
      ring
    linarith

/-- **Asymptotic `AI-ROM` Salted HKDF Security.** For polynomially bounded adversary queries `T`
and block count `L`, negligible source max-weight `pmax`, `2 ^ n <= |Key n|`, and negligible
`S n * pmax n / |Salt n|` and `S n / (|Salt n| * |Key n|)`, every `(S n, T n)`-`AI-ROM` adversary
has negligible distinguishing advantage between real two-stage HKDF and uniform `Fin (L n) -> Key`.
No lower bound on `|Salt n|` is required: the proof splits `S n = 0` (direct `P = 0` bound) from
`1 <= S n` (absorbing `slack = n + 1` into `(n + 2) * S n`). -/
public theorem negligible_airom_saltedHkdf
    {Salt IKM Info Key : ℕ → Type} {S T L : ℕ → ℕ} {pmax : ℕ → ℝ≥0}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (IKM n)] [∀ n, Nonempty (IKM n)] [∀ n, DecidableEq (IKM n)]
    [∀ n, Fintype (Info n)] [∀ n, DecidableEq (Info n)]
    [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)] [∀ n, DecidableEq (Key n)]
    (ikmDist : ∀ n, PMF (IKM n)) (info : ∀ n, Info n)
    (hmax : ∀ᶠ n in Filter.atTop, ∀ x : IKM n, Pr[ikmDist n, {x}] ≤ (pmax n : ℝ))
    (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hpmax : Negligible pmax)
    (hKey : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Key n))
    (hSpmax : Negligible (fun n => (S n : ℝ≥0) * pmax n / (Fintype.card (Salt n) : ℝ≥0)))
    (hSKey : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Key n) : ℝ≥0))))
    (A : ∀ n, AIROMAdversary (SaltedHKDFDomain (Salt n) (IKM n) (Info n) (Key n) (L n))
      (Key n) (S n) (Salt n × (Fin (L n) → Key n)) Bool)
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage
      (saltedHkdfRealGame (ikmDist n) (info n) (A n))
      (saltedHkdfIdealGame (A n))) := by
  let poly : ℕ → ℕ := fun n => (n + 2) * (T n + L n + 1)
  let polyT : ℕ → ℕ := fun n => T n + 1
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.id.add (.const 2)).mul ((hT.add hL).add (.const 1))
  have hpolyT : PolynomiallyBounded polyT := hT.add (.const 1)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedHkdfRealGame (ikmDist n) (info n) (A n))
        (saltedHkdfIdealGame (A n)) : ℝ) ≤
      3 * Real.sqrt ((poly n : ℝ) *
          ((S n : ℝ) * (pmax n : ℝ) / (Fintype.card (Salt n) : ℝ) +
            (S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Key n) : ℝ)))) +
        (polyT n : ℝ) * ((pmax n : ℝ) + ((2 : ℝ) ^ n)⁻¹) +
        ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hmax, hKey] with n hmaxn hKeyn
    exact airom_hkdf_asymp_step (ikmDist n) (info n) hmaxn hKeyn (A n) (hA n)
  have hSKey' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (Key n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSKey
  negligible eventually hle

/-- Asymptotic `AI-ROM` salted HKDF security specialized to uniformly random `IKM`. -/
public theorem negligible_airom_saltedHkdf_uniform
    {Salt IKM Info Key : ℕ → Type} {S T L : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (IKM n)] [∀ n, Nonempty (IKM n)] [∀ n, DecidableEq (IKM n)]
    [∀ n, Fintype (Info n)] [∀ n, DecidableEq (Info n)]
    [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)] [∀ n, DecidableEq (Key n)]
    (info : ∀ n, Info n)
    (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hIKM : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (IKM n))
    (hKey : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Key n))
    (hSIKM : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (IKM n) : ℝ≥0))))
    (hSKey : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Key n) : ℝ≥0))))
    (A : ∀ n, AIROMAdversary (SaltedHKDFDomain (Salt n) (IKM n) (Info n) (Key n) (L n))
      (Key n) (S n) (Salt n × (Fin (L n) → Key n)) Bool)
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage
      (saltedHkdfRealGame (PMF.uniformOfFintype (IKM n)) (info n) (A n))
      (saltedHkdfIdealGame (A n))) := by
  have hpmax : Negligible (fun n => (Fintype.card (IKM n) : ℝ≥0)⁻¹) := by
    have hle : ∀ᶠ n in Filter.atTop,
        ((Fintype.card (IKM n) : ℝ≥0)⁻¹ : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by
      filter_upwards [hIKM] with n hn
      exact_mod_cast inv_anti₀ (by positivity : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n)
        (by exact_mod_cast hn : (2 : ℝ≥0) ^ n ≤ (Fintype.card (IKM n) : ℝ≥0))
    negligible eventually hle
  have hSpmax : Negligible (fun n => (S n : ℝ≥0) * (Fintype.card (IKM n) : ℝ≥0)⁻¹ /
      (Fintype.card (Salt n) : ℝ≥0)) := by
    convert hSIKM using 1
    funext n
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, mul_assoc,
      mul_comm (Fintype.card (IKM n) : ℝ≥0)⁻¹]
  exact negligible_airom_saltedHkdf (fun n => PMF.uniformOfFintype (IKM n)) info
    (.of_forall fun n x => by
      rw [PMF.toOuterMeasure_apply_singleton, Probability.PMF.uniformOfFintype_apply_toReal,
        NNReal.coe_inv, NNReal.coe_natCast])
    hT hL hpmax hKey hSpmax hSKey A hA

end Cslib.Crypto.AIROM
