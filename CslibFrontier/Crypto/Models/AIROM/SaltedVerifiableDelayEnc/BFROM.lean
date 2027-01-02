/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.BFROMStage
import CslibFrontier.Languages.Probabilistic.Oracle.RunProb
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Unconditional `(P, T)`-`BF-ROM` Pre-Depth-`d` Security for Salted Verifiable Delay Encryption

Proves unconditional `(P, T)`-`BF-ROM` bounds (zero computational assumptions, no collision term,
no factor of `d`) for salted random-oracle verifiable delay encryption.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.bfrom_saltedVdeLR_le`
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.bfrom_saltedVdeRealIdeal_le`
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc

open Cslib.Probability Cslib.ProbOracleComp Cslib.OracleComp
open scoped NNReal Probability

section IdealHelpers

variable {Salt X State : Type} {mLen d : ℕ}

private theorem idealSaltProb_eq_avg [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] {P : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : VdeOnline Salt X State mLen d) {a : Salt} (ha : a ∉ badSalts O) :
    ∑ H, (O.toPMF H).toReal * idealSaltProb B H a =
      ∑ H, (O.toPMF H).toReal *
        ((Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
          (Fintype.card (Fin d → X) : ℝ)⁻¹ * (Fintype.card (BitString mLen) : ℝ)⁻¹ *
            ∑ tail : Fin d → X, ∑ y : BitString mLen,
              (((ProbComp.eval ((B none).run fun q =>
                  pure (plantChain H a (chainVec x0 tail) y q))).bind fun r =>
                match r with
                | .inr b => PMF.pure b
                | .inl (_, st) =>
                  (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
                    ProbComp.eval ((saltedVdeStage2 B st ⟨a, x0, c⟩).run fun q =>
                      pure (plantChain H a (chainVec x0 tail) y q))) true).toReal) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hfree := not_mem_badSalts_free O ha
  have hinner : ∀ H, idealSaltProb B H a =
      (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
        (((ProbComp.eval ((B none).run fun q => pure (H q))).bind fun r =>
          match r with
          | .inr b => PMF.pure b
          | .inl (_, st) =>
            (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
              ProbComp.eval ((saltedVdeStage2 B st ⟨a, x0, c⟩).run fun q =>
                pure (H q))) true).toReal := by
    intro H
    unfold idealSaltProb
    rw [run_bind, ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
    have hrew : ∀ r : ((BitString mLen × BitString mLen) × State) ⊕ Bool,
        (((match r with
            | Sum.inr b => pure b
            | Sum.inl (_, st) => do
              let x0 ← ProbOracleComp.sample ($ᵗ X)
              let r ← ProbOracleComp.sample ($ᵗ BitString mLen)
              saltedVdeStage2 B st ⟨a, x0, r⟩).run fun q => pure (H q)).eval true).toReal =
          (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
            ((match r with
              | Sum.inr b => PMF.pure b
              | Sum.inl (_, st) =>
                (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
                  ProbComp.eval ((saltedVdeStage2 B st ⟨a, x0, c⟩).run fun q =>
                    pure (H q))) true).toReal := fun r => by
      cases r with
      | inr b =>
        simp only [run_pure, ProbComp.eval_pure, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ hX.ne']
      | inl p =>
        simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
          Probability.PMF.bind_apply_toReal, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
          div_eq_inv_mul]
    refine (tsum_congr fun r => congrArg ((((B none).run fun q => pure (H q)).eval r).toReal * ·)
      (hrew r)).trans ?_
    rw [show (∑' r, _ * ((Fintype.card X : ℝ)⁻¹ * _)) =
        (Fintype.card X : ℝ)⁻¹ * ∑' r, _ * ∑ x0 : X, _ from by
      rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring]
    rw [← tsum_pmf_mul_sum (C := 1) _ _ fun _ _ => ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => (Probability.PMF.bind_apply_toReal_tsum _ _ _).symm
  conv_lhs => arg 2; ext H; rw [hinner H, Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => arg 2; ext H; rw [← mul_assoc, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  simp_rw [show ∀ (a b c : ℝ), a * (b * c) = b * (a * c) from fun _ _ _ => by ring,
    ← Finset.mul_sum]
  conv_rhs =>
    rw [Finset.mul_sum]
    arg 2; ext i
    rw [show ∀ (u v w z : ℝ), u * (v * w * z) = w * (u * (v * z)) from fun _ _ _ _ => by ring]
  rw [← Finset.mul_sum]
  refine congrArg ((Fintype.card X : ℝ)⁻¹ * ·) ?_
  let ψ : (Fin (d + 1) → X) → BitString mLen → (VdeDomain Salt X d → VdeRange X mLen) → ℝ :=
    fun _ _ H' =>
      (((ProbComp.eval ((B none).run fun q => pure (H' q))).bind fun r =>
        match r with
        | .inr b => PMF.pure b
        | .inl (_, st) =>
          (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
            ProbComp.eval ((saltedVdeStage2 B st ⟨a, x0, c⟩).run fun q =>
              pure (H' q))) true).toReal
  refine (sum_toReal_plantChain_eq O hfree x0 ψ).trans ?_
  have hcast : ((Fintype.card X ^ d * Fintype.card (BitString mLen) : ℝ)⁻¹) =
      (Fintype.card (Fin d → X) : ℝ)⁻¹ * (Fintype.card (BitString mLen) : ℝ)⁻¹ := by
    simp [mul_inv_rev, mul_comm]
  rw [hcast]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext tail; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem abs_avg_idealSalt_sub_stubMid_le [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] {P T₂ : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : VdeOnline Salt X State mLen d)
    (hT₂ : ∀ st ct, (B (some (st, ct))).IsQueryBounded T₂) (hTd : T₂ ≤ d)
    {a : Salt} (ha : a ∉ badSalts O) :
    |∑ H, (O.toPMF H).toReal * (idealSaltProb B H a - stubMidProb B H a)| ≤
      ∑ H, (O.toPMF H).toReal *
        (stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ)) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hB : (0 : ℝ) < Fintype.card (BitString mLen) := by exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < Fintype.card (Fin d → X) := by exact_mod_cast Fintype.card_pos
  have hsub : ∑ H, (O.toPMF H).toReal * (idealSaltProb B H a - stubMidProb B H a) =
      (∑ H, (O.toPMF H).toReal * idealSaltProb B H a) -
      (∑ H, (O.toPMF H).toReal * stubMidProb B H a) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsub, idealSaltProb_eq_avg O B ha, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  let μ₁ := ProbComp.eval ((B none).run fun q => pure (H q))
  have hstub_rew : stubMidProb B H a =
      (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X, (Fintype.card (BitString mLen) : ℝ)⁻¹ *
        ∑ _y : BitString mLen,
          ((μ₁.bind fun r =>
            match r with
            | .inr b => PMF.pure b
            | .inl (_, st) =>
              (PMF.uniformOfFintype (Fin d → X)).bind fun tail =>
                (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
                  (runWith (stubNoYStep H a (chainVec x0 tail))
                    (saltedVdeStage2 B st ⟨a, x0, c⟩) 0).map Prod.fst) true).toReal := by
    unfold stubMidProb
    simp_rw [Probability.PMF.bind_apply_toReal_tsum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, inv_mul_cancel_left₀ hB.ne']
    rw [show (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X, ∑' r, (μ₁ r).toReal * _ =
        (Fintype.card X : ℝ)⁻¹ * ∑' r, (μ₁ r).toReal * ∑ x0 : X, _ by
      congr 1
      exact tsum_pmf_mul_sum μ₁ _ fun _ _ => ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩,
      ← tsum_mul_left]
    refine tsum_congr fun r => ?_
    cases r with
    | inr b =>
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hX.ne']
      exact mul_comm _ _
    | inl p =>
      simp_rw [Probability.PMF.bind_apply_toReal,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
      ring
  have hpt : ∀ x0 : X,
      |((Fintype.card (Fin d → X) : ℝ)⁻¹ * (Fintype.card (BitString mLen) : ℝ)⁻¹ *
          ∑ tail : Fin d → X, ∑ y : BitString mLen,
            (((ProbComp.eval ((B none).run fun q =>
                pure (plantChain H a (chainVec x0 tail) y q))).bind fun r =>
              match r with
              | .inr b => PMF.pure b
              | .inl (_, st) =>
                (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
                  ProbComp.eval ((saltedVdeStage2 B st ⟨a, x0, c⟩).run fun q =>
                    pure (plantChain H a (chainVec x0 tail) y q))) true).toReal) -
        ((Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ _y : BitString mLen,
          ((μ₁.bind fun r =>
            match r with
            | .inr b => PMF.pure b
            | .inl (_, st) =>
              (PMF.uniformOfFintype (Fin d → X)).bind fun tail =>
                (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
                  (runWith (stubNoYStep H a (chainVec x0 tail))
                    (saltedVdeStage2 B st ⟨a, x0, c⟩) 0).map Prod.fst) true).toReal)| ≤
      stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ) := by
    intro x0
    let mid : ℝ := (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ y : BitString mLen,
      (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
        ((μ₁.bind fun r =>
          match r with
          | .inr b => PMF.pure b
          | .inl (_, st) =>
            (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
              ProbComp.eval ((saltedVdeStage2 B st ⟨a, x0, c⟩).run fun q =>
                pure (plantChain H a (chainVec x0 tail) y q))) true).toReal
    have h1 : |((Fintype.card (Fin d → X) : ℝ)⁻¹ * (Fintype.card (BitString mLen) : ℝ)⁻¹ *
          ∑ tail : Fin d → X, ∑ y : BitString mLen,
            (((ProbComp.eval ((B none).run fun q =>
                pure (plantChain H a (chainVec x0 tail) y q))).bind fun r =>
              match r with
              | .inr b => PMF.pure b
              | .inl (_, st) =>
                (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
                  ProbComp.eval ((saltedVdeStage2 B st ⟨a, x0, c⟩).run fun q =>
                    pure (plantChain H a (chainVec x0 tail) y q))) true).toReal) - mid| ≤
        stage1HitProb H a B := by
      have hm : mid = (Fintype.card (Fin d → X) : ℝ)⁻¹ * (Fintype.card (BitString mLen) : ℝ)⁻¹ *
          ∑ tail : Fin d → X, ∑ y : BitString mLen,
            ((μ₁.bind fun r =>
              match r with
              | .inr b => PMF.pure b
              | .inl (_, st) =>
                (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
                  ProbComp.eval ((saltedVdeStage2 B st ⟨a, x0, c⟩).run fun q =>
                    pure (plantChain H a (chainVec x0 tail) y q))) true).toReal := by
        dsimp only [mid]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hm, ← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin d → X) : ℝ)⁻¹ *
        (Fintype.card (BitString mLen) : ℝ)⁻¹)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ Finset.univ).trans <|
        Finset.sum_le_sum fun tail _ => (Finset.abs_sum_le_sum_abs _ Finset.univ).trans <|
          Finset.sum_le_sum fun y _ =>
            abs_run_stage1_plantChain_sub_le H a (chainVec x0 tail) y B _)
        (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin d → X) : ℝ)⁻¹ *
          (Fintype.card (BitString mLen) : ℝ)⁻¹)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hT.ne', hB.ne']
    have h2 : |mid - ((Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ _y : BitString mLen,
        ((μ₁.bind fun r =>
          match r with
          | .inr b => PMF.pure b
          | .inl (_, st) =>
            (PMF.uniformOfFintype (Fin d → X)).bind fun tail =>
              (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
                (runWith (stubNoYStep H a (chainVec x0 tail))
                  (saltedVdeStage2 B st ⟨a, x0, c⟩) 0).map Prod.fst) true).toReal)| ≤
        (T₂ : ℝ) / (Fintype.card X : ℝ) := by
      dsimp only [mid]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ Finset.univ).trans <|
        Finset.sum_le_card_nsmul Finset.univ _ ((T₂ : ℝ) / (Fintype.card X : ℝ)) fun y _ => ?_)
        (by positivity : (0 : ℝ) ≤ (Fintype.card (BitString mLen) : ℝ)⁻¹)).trans_eq ?_
      · simp_rw [Probability.PMF.bind_apply_toReal_tsum]
        let fL : ((BitString mLen × BitString mLen) × State) ⊕ Bool → (Fin d → X) → ℝ :=
          fun r tail => ((match r with
            | .inr b => PMF.pure b
            | .inl (_, st) =>
              (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
                ProbComp.eval ((saltedVdeStage2 B st ⟨a, x0, c⟩).run fun q =>
                  pure (plantChain H a (chainVec x0 tail) y q))) true).toReal
        have hswap : (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
              ∑' r, (μ₁ r).toReal * fL r tail =
            ∑' r, (μ₁ r).toReal *
              ((Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X, fL r tail) := by
          rw [tsum_pmf_mul_sum (C := 1) μ₁ fL
              (fun _ _ => ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩),
            ← tsum_mul_left]
          exact tsum_congr fun _ => by ring
        change |(Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
            ∑' r, (μ₁ r).toReal * fL r tail - _| ≤ _
        rw [hswap]
        refine abs_tsum_pmf_sub_le μ₁ _ _ ?_ ?_ ?_
        · intro r
          exact ⟨by positivity, (mul_le_mul_of_nonneg_left
            (Finset.sum_le_card_nsmul Finset.univ _ 1 fun _ _ => pmf_toReal_le_one _ _)
            (by positivity)).trans_eq (by simp)⟩
        · intro r
          exact ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩
        · intro r
          cases r with
          | inr b =>
            simp only [fL, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              inv_mul_cancel_left₀ hT.ne', sub_self, abs_zero]
            positivity
          | inl p =>
            rcases p with ⟨_, st⟩
            dsimp only [fL]
            simp_rw [Probability.PMF.bind_apply_toReal,
              Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
            rw [show (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
                  (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ c : BitString mLen,
                    Pr[(saltedVdeStage2 B st ⟨a, x0, c⟩).run fun q =>
                      pure (plantChain H a (chainVec x0 tail) y q)] =
                (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ c : BitString mLen,
                  (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
                    Pr[(saltedVdeStage2 B st ⟨a, x0, c⟩).run fun q =>
                      pure (plantChain H a (chainVec x0 tail) y q)] by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
            rw [show (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
                  (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ c : BitString mLen,
                    (((runWith (stubNoYStep H a (chainVec x0 tail))
                      (saltedVdeStage2 B st ⟨a, x0, c⟩) 0).map Prod.fst) true).toReal =
                (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ c : BitString mLen,
                  (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
                    (((runWith (stubNoYStep H a (chainVec x0 tail))
                      (saltedVdeStage2 B st ⟨a, x0, c⟩) 0).map Prod.fst) true).toReal by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
            rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
            refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
              Finset.sum_le_sum fun c _ =>
                abs_plantChain_sub_stubNoY_le H a x0 y (saltedVdeStage2 B st ⟨a, x0, c⟩)
                  (isQueryBounded_saltedVdeStage2 (hT₂ st ⟨a, x0, c⟩)) hTd)
              (by positivity)).trans_eq ?_
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hB.ne',
              div_eq_inv_mul]
      · rw [nsmul_eq_mul, Finset.card_univ, inv_mul_cancel_left₀ hB.ne']
    exact (abs_sub_le _ mid _).trans (add_le_add h1 h2)
  rw [hstub_rew, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x0 _ => hpt x0)) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hX.ne']

private theorem prob_bfrom_real_eq {Salt X State : Type} {mLen d P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (side : Bool) (B : VdeOnline Salt X State mLen d) :
    Pr[bfromGame O (saltedVdeLRExp side d) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
        realSaltProb side B H a := by
  have hS : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  unfold saltedVdeLRExp realSaltProb
  rw [run_bind, ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
  have hrew : ∀ r : ((BitString mLen × BitString mLen) × State) ⊕ Bool,
      (((match r with
          | Sum.inr b => pure b
          | Sum.inl ((m0, m1), st) => do
            let a ← ProbOracleComp.sample ($ᵗ Salt)
            let x0 ← ProbOracleComp.sample ($ᵗ X)
            let ct ← vdeEncryptM a x0 (if side then m1 else m0)
            saltedVdeStage2 B st ct).run fun q => pure (H q)).eval true).toReal =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
          (((match r with
              | Sum.inr b => pure b
              | Sum.inl ((m0, m1), st) => do
                let x0 ← ProbOracleComp.sample ($ᵗ X)
                let ct ← vdeEncryptM a x0 (if side then m1 else m0)
                saltedVdeStage2 B st ct).run fun q => pure (H q)).eval true).toReal :=
    fun r => by
    cases r with
    | inr b =>
      simp only [run_pure, ProbComp.eval_pure, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        inv_mul_cancel_left₀ hS.ne']
    | inl p =>
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
        Probability.PMF.bind_apply_toReal, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
        div_eq_inv_mul]
  simp_rw [mul_left_comm (Fintype.card Salt : ℝ)⁻¹ (O.toPMF H).toReal, ← Finset.mul_sum]
  refine congrArg ((O.toPMF H).toReal * ·) ?_
  refine (tsum_congr fun r => congrArg ((((B none).run fun q => pure (H q)).eval r).toReal * ·)
    (hrew r)).trans ?_
  rw [show (∑' r, _ * ((Fintype.card Salt : ℝ)⁻¹ * _)) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑' r, _ * ∑ a : Salt, _ from by
    rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring]
  rw [← tsum_pmf_mul_sum (C := 1) _ _ fun _ _ => ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩]
  exact congrArg ((Fintype.card Salt : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ => by
    rw [run_bind, ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]; rfl)

private theorem prob_bfrom_ideal_eq {Salt X State : Type} {mLen d P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : VdeOnline Salt X State mLen d) :
    Pr[bfromGame O (saltedVdeIdealExp d) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
        idealSaltProb B H a := by
  have hS : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  unfold saltedVdeIdealExp idealSaltProb
  rw [run_bind, ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
  have hrew : ∀ r : ((BitString mLen × BitString mLen) × State) ⊕ Bool,
      (((match r with
          | Sum.inr b => pure b
          | Sum.inl (_, st) => do
            let a ← ProbOracleComp.sample ($ᵗ Salt)
            let x0 ← ProbOracleComp.sample ($ᵗ X)
            let r ← ProbOracleComp.sample ($ᵗ BitString mLen)
            saltedVdeStage2 B st ⟨a, x0, r⟩).run fun q => pure (H q)).eval true).toReal =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
          (((match r with
              | Sum.inr b => pure b
              | Sum.inl (_, st) => do
                let x0 ← ProbOracleComp.sample ($ᵗ X)
                let r ← ProbOracleComp.sample ($ᵗ BitString mLen)
                saltedVdeStage2 B st ⟨a, x0, r⟩).run fun q => pure (H q)).eval true).toReal :=
    fun r => by
      cases r with
      | inr b =>
        simp only [run_pure, ProbComp.eval_pure, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ hS.ne']
      | inl p =>
        simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
          Probability.PMF.bind_apply_toReal, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
          div_eq_inv_mul]
  simp_rw [mul_left_comm (Fintype.card Salt : ℝ)⁻¹ (O.toPMF H).toReal, ← Finset.mul_sum]
  refine congrArg ((O.toPMF H).toReal * ·) ?_
  refine (tsum_congr fun r => congrArg ((((B none).run fun q => pure (H q)).eval r).toReal * ·)
    (hrew r)).trans ?_
  rw [show (∑' r, _ * ((Fintype.card Salt : ℝ)⁻¹ * _)) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑' r, _ * ∑ a : Salt, _ from by
    rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring]
  rw [← tsum_pmf_mul_sum (C := 1) _ _ fun _ _ => ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩]
  exact congrArg ((Fintype.card Salt : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ => by
    rw [run_bind, ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]; rfl)

end IdealHelpers

/-! ### Public `(P, T)`-`BF-ROM` Theorems -/

/-- **Unconditional `(P, T1, T2)`-`BF-ROM` left-vs-right IND-CPA bound.** For any stage-1 budget
`T1` and any stage-2 budget `T2 <= d`, the advantage is at most
`(P + 2 * T1) / |Salt| + 2 * T2 / |X|` with zero computational assumptions. -/
public theorem bfrom_saltedVdeLR_le {Salt X State : Type} {mLen d P T₁ T₂ : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : VdeOnline Salt X State mLen d) (hB : B.IsQueryBoundedTwo T₁ T₂) (hTd : T₂ ≤ d) :
    (Game.advantage (bfromGame O (saltedVdeLRExp false d) B)
        (bfromGame O (saltedVdeLRExp true d) B) : ℝ) ≤
      ((P + 2 * T₁ : ℕ) : ℝ) / (Fintype.card Salt : ℝ) +
        2 * (T₂ : ℝ) / (Fintype.card X : ℝ) := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    prob_bfrom_real_eq O false B, prob_bfrom_real_eq O true B, ← mul_sub, ← Finset.sum_sub_distrib]
  have hcomb : ∀ a : Salt,
      (∑ H, (O.toPMF H).toReal * realSaltProb false B H a) -
        (∑ H, (O.toPMF H).toReal * realSaltProb true B H a) =
      ∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - realSaltProb true B H a) := fun a => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hcomb]
  exact bfrom_saltedVde_avg_bound O B hB hTd (realSaltProb true B)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩)
    (fun _ ha => abs_avg_realSalt_sub_stubMid_le O true B hB.2 hTd ha)

/-- **Unconditional `(P, T1, T2)`-`BF-ROM` real-vs-ideal IND$-CPA bound.** For any stage-1 budget
`T1` and any stage-2 budget `T2 <= d`, the advantage between `saltedVdeLRExp false d` and
`saltedVdeIdealExp d` is at most `(P + 2 * T1) / |Salt| + 2 * T2 / |X|`. -/
public theorem bfrom_saltedVdeRealIdeal_le {Salt X State : Type} {mLen d P T₁ T₂ : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : VdeOnline Salt X State mLen d) (hB : B.IsQueryBoundedTwo T₁ T₂) (hTd : T₂ ≤ d) :
    (Game.advantage (bfromGame O (saltedVdeLRExp false d) B)
        (bfromGame O (saltedVdeIdealExp d) B) : ℝ) ≤
      ((P + 2 * T₁ : ℕ) : ℝ) / (Fintype.card Salt : ℝ) +
        2 * (T₂ : ℝ) / (Fintype.card X : ℝ) := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    prob_bfrom_real_eq O false B, prob_bfrom_ideal_eq O B, ← mul_sub, ← Finset.sum_sub_distrib]
  have hcomb : ∀ a : Salt,
      (∑ H, (O.toPMF H).toReal * realSaltProb false B H a) -
        (∑ H, (O.toPMF H).toReal * idealSaltProb B H a) =
      ∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - idealSaltProb B H a) := fun a => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hcomb]
  exact bfrom_saltedVde_avg_bound O B hB hTd (idealSaltProb B)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩)
    (fun _ ha => abs_avg_idealSalt_sub_stubMid_le O B hB.2 hTd ha)

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
