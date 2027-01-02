/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Defs
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.QueryBounds
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.SliceHybrids
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete `(P, T)`-`BF-ROM` Security Bounds for Salted Key-Insulated PKE

This module proves concrete `(P, T)`-`BF-ROM` IND-CPA and IND$-CPA bounds for the period-indexed
salted key-insulated PKE scheme defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Defs`, under arbitrary adaptive pre- and
post-challenge corruptions of non-challenge periods `t != t*`.

In the left-vs-right bound (`bfrom_kiLR_le`), both bad-event sets (`badKeysOfO` and `badSeedsOfO`)
are charged only once before the triangle inequality through `kiIdealExp`, yielding
`P / (|Salt| * |K|) + P / (|Salt| * |R|) + 2 * ((q + 2) * T) / |K| + 2 * Pr[kiSeedHitExp]`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Helpers

private theorem sum_toReal_prob_mem_unit {α : Type} [Fintype α] (μ : PMF α) (p : α → ℝ)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) : 0 ≤ ∑ x, (μ x).toReal * p x ∧ ∑ x, (μ x).toReal * p x ≤ 1 :=
  ⟨Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hp x).1,
   Probability.PMF.sum_mul_le μ p 1 fun x => (hp x).2⟩

private theorem abs_avg_toReal_sub_le_one {α : Type} [Fintype α] (μ : PMF α) {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1) :
    |(∑ x, (μ x).toReal * p x) - ∑ x, (μ x).toReal * q x| ≤ 1 := by
  have h1 := sum_toReal_prob_mem_unit μ p hp
  have h2 := sum_toReal_prob_mem_unit μ q hq
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem toReal_prob_mem_unit (μ : PMF Bool) : 0 ≤ Pr[μ] ∧ Pr[μ] ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one μ true⟩

private theorem abs_avg_le {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ x, |f x| ≤ g x) :
    |(Fintype.card α : ℝ)⁻¹ * ∑ x, f x| ≤ (Fintype.card α : ℝ)⁻¹ * ∑ x, g x := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => h x)) (by positivity)

private theorem sum_avg_bad_le {Salt α : Type} [Fintype Salt] [Nonempty Salt]
    [Fintype α] [Nonempty α] {P : ℕ} (bad : Salt → Finset α)
    (hbad : ∑ a : Salt, ((bad a).card : ℝ) ≤ (P : ℝ)) :
    (Fintype.card Salt : ℝ)⁻¹ * ((Fintype.card α : ℝ)⁻¹ * ∑ a : Salt, ((bad a).card : ℝ)) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card α : ℝ)) := by
  have hS : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hA : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
  calc (Fintype.card Salt : ℝ)⁻¹ * ((Fintype.card α : ℝ)⁻¹ * ∑ a : Salt, ((bad a).card : ℝ))
      = (∑ a : Salt, ((bad a).card : ℝ)) /
          ((Fintype.card Salt : ℝ) * (Fintype.card α : ℝ)) := by field_simp [hS.ne', hA.ne']
    _ ≤ (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card α : ℝ)) := by gcongr

private theorem sum_sub_three_avg {Salt K R : Type} [Fintype Salt] [Fintype K] [Fintype R]
    (f g : Salt → K → R → ℝ) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ sk : K,
        (Fintype.card R : ℝ)⁻¹ * ∑ r : R, f a sk r -
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ sk : K,
        (Fintype.card R : ℝ)⁻¹ * ∑ r : R, g a sk r =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ sk : K,
        (Fintype.card R : ℝ)⁻¹ * ∑ r : R, (f a sk r - g a sk r) := by
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun _ _ => ?_)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun _ _ => ?_)
  rw [← mul_sub, ← Finset.sum_sub_distrib]

end Helpers

section MainBFROM

variable {Salt K Period PKt R C State Req : Type} {kLen mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype Period] [DecidableEq Period]
  [Fintype PKt] [DecidableEq PKt]
  [Fintype R] [Nonempty R] [DecidableEq R]

private noncomputable abbrev realAvg {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (sk : K) (r : R) : ℝ :=
  ∑ H, (O.toPMF H).toReal *
    Pr[(kiPublicKeyM derivePK a sk >>= fun pk =>
      kiRealBody f hm sel (kiCorruptM a sk) B q a pk r).run fun x => pure (H x)]

private noncomputable abbrev indepAvg {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (g : Period → BitString kLen) (r : R) : ℝ :=
  ∑ H, (O.toPMF H).toReal *
    Pr[(kiRealBody f hm sel (fun t => pure (g t)) B q a (fun t => derivePK (g t)) r).run
      fun x => pure (H x)]

private noncomputable abbrev idealAvg {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (g : Period → BitString kLen) (r : R) : ℝ :=
  ∑ H, (O.toPMF H).toReal * ∑ u : BitString mLen,
    (PMF.uniformOfFintype (BitString mLen) u).toReal *
      Pr[(kiBlindBody f (fun t => pure (g t)) B q a (fun t => derivePK (g t)) r u).run
        fun x => pure (H x)]

private noncomputable abbrev kHitTerm {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (sk : K) (r : R) : ℝ :=
  ∑ H, (O.toPMF H).toReal * ∑ g : Period → BitString kLen,
    (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
      predHitProb H (keyPred a sk)
        (kiFixedPadBody f hm sel (fun t pk' => H (Sum.inr (a, t, pk', r))) g B q a
          (fun t => derivePK (g t)) r)

private noncomputable abbrev pHitTerm {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (g : Period → BitString kLen) (r : R) : ℝ :=
  ∑ H, (O.toPMF H).toReal * ∑ u : BitString mLen,
    (PMF.uniformOfFintype (BitString mLen) u).toReal *
      (((ProbComp.eval ((kiBlindBody f (fun t => pure (g t)) B q a
        (fun t => derivePK (g t)) r u).runLog fun x => pure (H x))).map
        fun z => z.2.any fun e => padPred a r e.1) true).toReal

omit [Nonempty Salt] [Nonempty K] [Nonempty R] in
private theorem kHitTerm_nonneg {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (sk : K) (r : R) :
    0 ≤ kHitTerm O derivePK f hm sel B q a sk r :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

omit [Nonempty Salt] [Nonempty K] [Nonempty R] in
private theorem pHitTerm_nonneg {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (g : Period → BitString kLen) (r : R) :
    0 ≤ pHitTerm O derivePK f B q a g r :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

omit [Nonempty Salt] [Nonempty K] [Nonempty R] in
private theorem sum_kHit_le {P T : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) (q : ℕ) (a : Salt) (r : R) :
    ∑ sk : K, kHitTerm O derivePK f hm sel B q a sk r ≤ (((q + 2) * T : ℕ) : ℝ) := by
  have hinner (H : KIDomain Salt K Period PKt R → BitString kLen) :
      ∑ sk : K, ∑ g : Period → BitString kLen,
        (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          predHitProb H (keyPred a sk)
            (kiFixedPadBody f hm sel (fun t pk' => H (Sum.inr (a, t, pk', r))) g B q a
              (fun t => derivePK (g t)) r) ≤ (((q + 2) * T : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun g _ => (Finset.mul_sum Finset.univ _ _).symm).trans_le ?_
    exact Probability.PMF.sum_mul_le (PMF.uniformOfFintype (Period → BitString kLen)) _ _ fun g =>
      sum_predHitProb_le H (keyProj a)
        (isQueryBounded_kiFixedPadBody f hm sel (fun t pk' => H (Sum.inr (a, t, pk', r))) g hB q a
          (fun t => derivePK (g t)) r)
  dsimp only [kHitTerm]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun H _ => (Finset.mul_sum Finset.univ _ _).symm).trans_le ?_
  exact Probability.PMF.sum_mul_le O.toPMF _ _ hinner

omit [Nonempty Salt] in
private theorem kHit_avg_le {P T : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) (q : ℕ) (a : Salt) :
    (Fintype.card K : ℝ)⁻¹ * ∑ sk : K, (Fintype.card R : ℝ)⁻¹ * ∑ r : R,
      kHitTerm O derivePK f hm sel B q a sk r ≤
      (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
    sum_kHit_le O derivePK f hm sel hB q a r) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hR.ne']

omit [Nonempty Salt] [Nonempty K] [Nonempty R] in
private theorem swap_O_g_indep {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (r : R) :
    ∑ H, (O.toPMF H).toReal * ∑ g : Period → BitString kLen,
        (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          Pr[(kiRealBody f hm sel (fun t => pure (g t)) B q a (fun t => derivePK (g t)) r).run
            fun x => pure (H x)] =
      ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
        indepAvg O derivePK f hm sel B q a g r := by
  dsimp only [indepAvg]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring)

omit [Nonempty Salt] [Nonempty K] [Nonempty R] in
private theorem step1_pointwise_bad_le {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (sk : K) (r : R) :
    |realAvg O derivePK f hm sel B q a sk r -
      ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
        indepAvg O derivePK f hm sel B q a g r| ≤
      (if sk ∈ badKeysOfO O a then (1 : ℝ) else 0) +
        kHitTerm O derivePK f hm sel B q a sk r := by
  rw [← swap_O_g_indep]
  by_cases hbad : sk ∈ badKeysOfO O a
  · rw [ite_eq_left hbad]
    refine (abs_avg_toReal_sub_le_one O.toPMF (fun _ => toReal_prob_mem_unit _)
      (fun _ => sum_toReal_prob_mem_unit (PMF.uniformOfFintype (Period → BitString kLen)) _
        fun _ => toReal_prob_mem_unit _)).trans ?_
    linarith [kHitTerm_nonneg O derivePK f hm sel B q a sk r]
  · rw [ite_eq_right hbad, zero_add]
    exact step1_pointwise_le O derivePK f hm sel B q a sk r hbad

private theorem step1_avg_le {P T : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) (q : ℕ) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ sk : K,
        (Fintype.card R : ℝ)⁻¹ * ∑ r : R,
          (realAvg O derivePK f hm sel B q a sk r -
            ∑ g : Period → BitString kLen,
              (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
                indepAvg O derivePK f hm sel B q a g r)| ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hbad : ∑ a : Salt, ((badKeysOfO O a).card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast sum_card_badKeys_le O
  refine (abs_avg_le fun a => abs_avg_le fun sk => abs_avg_le fun r =>
    step1_pointwise_bad_le O derivePK f hm sel B q a sk r).trans ?_
  have hinner (a : Salt) :
      (Fintype.card K : ℝ)⁻¹ * ∑ sk : K, (Fintype.card R : ℝ)⁻¹ * ∑ r : R,
        ((if sk ∈ badKeysOfO O a then (1 : ℝ) else 0) +
          kHitTerm O derivePK f hm sel B q a sk r) ≤
      (Fintype.card K : ℝ)⁻¹ * ((badKeysOfO O a).card : ℝ) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hR.ne',
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith [kHit_avg_le O derivePK f hm sel hB q a]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hinner a)
    (by positivity)).trans ?_
  simp_rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hSalt.ne']
  linarith [sum_avg_bad_le (badKeysOfO O) hbad]

omit [Nonempty Salt] [Nonempty K] [Nonempty R] in
private theorem step2_pointwise_bad_le {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (g : Period → BitString kLen) (r : R) :
    |indepAvg O derivePK f hm sel B q a g r - idealAvg O derivePK f B q a g r| ≤
      (if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) + pHitTerm O derivePK f B q a g r := by
  by_cases hbad : r ∈ badSeedsOfO O a
  · rw [ite_eq_left hbad]
    refine (abs_avg_toReal_sub_le_one O.toPMF (fun _ => toReal_prob_mem_unit _)
      (fun _ => sum_toReal_prob_mem_unit (PMF.uniformOfFintype (BitString mLen)) _
        fun _ => toReal_prob_mem_unit _)).trans ?_
    linarith [pHitTerm_nonneg O derivePK f B q a g r]
  · rw [ite_eq_right hbad, zero_add]
    exact step2_pointwise_le O derivePK f hm sel B q a g r hbad

omit [Nonempty K] in
private theorem step2_avg_le {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          (Fintype.card R : ℝ)⁻¹ * ∑ r : R,
            (indepAvg O derivePK f hm sel B q a g r - idealAvg O derivePK f B q a g r)| ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (Game.succProbability (bfromGame O (kiSeedHitExp derivePK f q) B) : ℝ) := by
  have hbad : ∑ a : Salt, ((badSeedsOfO O a).card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast sum_card_badSeeds_le O
  rw [prob_kiSeedHit_eq_avg]
  have hstep (a : Salt) (g : Period → BitString kLen) :
      |(PMF.uniformOfFintype (Period → BitString kLen) g).toReal * (Fintype.card R : ℝ)⁻¹ *
          ∑ r : R, (indepAvg O derivePK f hm sel B q a g r - idealAvg O derivePK f B q a g r)| ≤
        (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          ((Fintype.card R : ℝ)⁻¹ * ∑ r : R,
            ((if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) +
              pHitTerm O derivePK f B q a g r)) := by
    rw [mul_assoc, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (abs_avg_le fun r => step2_pointwise_bad_le O derivePK f hm sel B q a g r)
      ENNReal.toReal_nonneg
  refine (abs_avg_le fun a => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun g _ => hstep a g)).trans ?_
  have hg_sum (a : Salt) :
      ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
        ((Fintype.card R : ℝ)⁻¹ * ∑ r : R,
          ((if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) + pHitTerm O derivePK f B q a g r)) =
      (Fintype.card R : ℝ)⁻¹ * ((badSeedsOfO O a).card : ℝ) +
        ∑ g, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          (Fintype.card R : ℝ)⁻¹ * ∑ r : R, pHitTerm O derivePK f B q a g r := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      Probability.PMF.sum_toReal, one_mul, ← mul_assoc]
  simp_rw [hg_sum]
  have houter : (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
      ((Fintype.card R : ℝ)⁻¹ * ((badSeedsOfO O a).card : ℝ) +
        ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          (Fintype.card R : ℝ)⁻¹ * ∑ r : R, pHitTerm O derivePK f B q a g r) =
      (Fintype.card Salt : ℝ)⁻¹ * ((Fintype.card R : ℝ)⁻¹ * ∑ a, ((badSeedsOfO O a).card : ℝ)) +
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a, ∑ g : Period → BitString kLen,
          (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
            (Fintype.card R : ℝ)⁻¹ * ∑ r : R, pHitTerm O derivePK f B q a g r := by
    simp_rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
  rw [houter]
  linarith [sum_avg_bad_le (badSeedsOfO O) hbad]

/-! ### Main Concrete `(P, T)`-`BF-ROM` Theorems -/

omit [Nonempty K] in
/-- When `f (derivePK s)` is bijective for every epoch key `s`, `kiIdealExp` and `kiUniformExp`
induce identical `BF-ROM` games. -/
public theorem bfrom_kiIdeal_eq_uniform_of_bijective [Fintype C] [Nonempty C] {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) {f : PKt → R → C}
    (hbij : ∀ s : BitString kLen, Function.Bijective (f (derivePK s))) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    bfromGame O (kiIdealExp derivePK f q) B = bfromGame O (kiUniformExp derivePK q) B := by
  simp only [bfromGame, evalAgainstOracle, kiIdealExp, kiUniformExp, kiBlindBody,
    run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind O.toPMF) (funext fun H => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun g => ?_)))
  rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype C)]
  refine congrArg (PMF.bind _) (funext fun u => ?_)
  rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype C)]
  refine congrArg (PMF.bind _) (funext fun res => ?_)
  cases res with
  | inl b => simp [PMF.bind_const]
  | inr w =>
    rcases w with ⟨qRem, tStar, _, st⟩
    have hm := Probability.PMF.uniformOfFintype_map_equiv
      (Equiv.ofBijective (f (derivePK (g tStar))) (hbij (g tStar)))
    let cont (y : C) : Game := ProbComp.eval
      ((kiPostLoop (fun t => pure (g t)) B a (fun t => derivePK (g t)) tStar qRem
        (some (st, Sum.inr ⟨tStar, y, u⟩))).run fun x => pure (H x))
    simpa only [cont, PMF.bind_map, Function.comp_def, Equiv.ofBijective_apply] using
      congrArg (fun ν => ν.bind cont) hm

/-- **BF-ROM Real-vs-Ideal Bound (general message selector).** -/
public theorem bfrom_kiRealSel_le {P T : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (Game.advantage (bfromGame O (kiRealSelExp derivePK f hm sel q) B)
      (bfromGame O (kiIdealExp derivePK f q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (Game.succProbability (bfromGame O (kiSeedHitExp derivePK f q) B) : ℝ) := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have h1 := step1_avg_le O derivePK f hm sel hB q
  have h2 := step2_avg_le O derivePK f hm sel q B
  let mid : ℝ := (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ g : Period → BitString kLen,
    (PMF.uniformOfFintype (Period → BitString kLen) g).toReal * (Fintype.card R : ℝ)⁻¹ *
      ∑ r : R, indepAvg O derivePK f hm sel B q a g r
  have hmid (a : Salt) :
      (Fintype.card K : ℝ)⁻¹ * ∑ _sk : K, (Fintype.card R : ℝ)⁻¹ * ∑ r : R,
        ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          indepAvg O derivePK f hm sel B q a g r =
      ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
        (Fintype.card R : ℝ)⁻¹ * ∑ r : R, indepAvg O derivePK f hm sel B q a g r := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK.ne']
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ac_rfl)
  have hs1 : (Game.succProbability (bfromGame O (kiRealSelExp derivePK f hm sel q) B) : ℝ) - mid =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ sk : K,
        (Fintype.card R : ℝ)⁻¹ * ∑ r : R,
          (realAvg O derivePK f hm sel B q a sk r -
            ∑ g : Period → BitString kLen,
              (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
                indepAvg O derivePK f hm sel B q a g r) := by
    rw [prob_kiRealSel_eq_avg]
    have hmid' : mid = (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ _sk : K,
        (Fintype.card R : ℝ)⁻¹ * ∑ _r : R, ∑ g : Period → BitString kLen,
          (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
            indepAvg O derivePK f hm sel B q a g _r :=
      congrArg _ (Finset.sum_congr rfl fun a _ => (hmid a).symm)
    rw [hmid']
    exact sum_sub_three_avg _ _
  have hs2 : mid - (Game.succProbability (bfromGame O (kiIdealExp derivePK f q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ g : Period → BitString kLen,
        (PMF.uniformOfFintype (Period → BitString kLen) g).toReal * (Fintype.card R : ℝ)⁻¹ *
          ∑ r : R, (indepAvg O derivePK f hm sel B q a g r -
            idealAvg O derivePK f B q a g r) := by
    rw [prob_kiIdeal_eq_avg]
    dsimp only [mid]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [Game.coe_advantage]
  have htri := abs_sub_le
    (Game.succProbability (bfromGame O (kiRealSelExp derivePK f hm sel q) B) : ℝ) mid
    (Game.succProbability (bfromGame O (kiIdealExp derivePK f q) B) : ℝ)
  rw [hs1, hs2] at htri
  linarith

/-- **BF-ROM Real-vs-Ideal IND-CPA Bound** under adaptive period compromise. -/
public theorem bfrom_kiRealIdeal_le {P T : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State (BitString mLen) kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (Game.advantage (bfromGame O (kiRealExp derivePK f hm q) B)
      (bfromGame O (kiIdealExp derivePK f q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (Game.succProbability (bfromGame O (kiSeedHitExp derivePK f q) B) : ℝ) :=
  bfrom_kiRealSel_le O derivePK f hm id q hB

/-- **BF-ROM IND$-CPA Bound** (real vs. uniform ciphertext) for bijective `f (derivePK s)`. -/
public theorem bfrom_kiRealUniform_le [Fintype C] [Nonempty C] {P T : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) {f : PKt → R → C}
    (hbij : ∀ s : BitString kLen, Function.Bijective (f (derivePK s))) (hm : mLen ≤ kLen) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State (BitString mLen) kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (Game.advantage (bfromGame O (kiRealExp derivePK f hm q) B)
      (bfromGame O (kiUniformExp derivePK q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (Game.succProbability (bfromGame O (kiSeedHitExp derivePK f q) B) : ℝ) := by
  rw [← bfrom_kiIdeal_eq_uniform_of_bijective O derivePK hbij q B]
  exact bfrom_kiRealIdeal_le O derivePK f hm q hB

omit [Nonempty Salt] [Nonempty K] [Nonempty R] in
private theorem lr_indep_diff_le {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State (BitString mLen × BitString mLen) kLen mLen)
    (a : Salt) (g : Period → BitString kLen) (r : R) :
    |indepAvg O derivePK f hm Prod.fst B q a g r -
      indepAvg O derivePK f hm Prod.snd B q a g r| ≤
      (if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) + 2 * pHitTerm O derivePK f B q a g r := by
  by_cases hbr : r ∈ badSeedsOfO O a
  · rw [ite_eq_left hbr]
    refine (abs_avg_toReal_sub_le_one O.toPMF (fun _ => toReal_prob_mem_unit _)
      (fun _ => toReal_prob_mem_unit _)).trans ?_
    linarith [pHitTerm_nonneg O derivePK f B q a g r]
  · rw [ite_eq_right hbr, zero_add]
    have hL := step2_pointwise_le O derivePK f hm Prod.fst B q a g r hbr
    have hR := step2_pointwise_le O derivePK f hm Prod.snd B q a g r hbr
    have htri := abs_sub_le (indepAvg O derivePK f hm Prod.fst B q a g r)
      (idealAvg O derivePK f B q a g r) (indepAvg O derivePK f hm Prod.snd B q a g r)
    rw [abs_sub_comm (idealAvg O derivePK f B q a g r)] at htri
    linarith

omit [Nonempty Salt] [Nonempty K] [Nonempty R] in
private theorem lr_pointwise_le {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State (BitString mLen × BitString mLen) kLen mLen)
    (a : Salt) (sk : K) (r : R) :
    |realAvg O derivePK f hm Prod.fst B q a sk r -
      realAvg O derivePK f hm Prod.snd B q a sk r| ≤
      (if sk ∈ badKeysOfO O a then (1 : ℝ) else 0) +
        kHitTerm O derivePK f hm Prod.fst B q a sk r +
        kHitTerm O derivePK f hm Prod.snd B q a sk r +
        ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          ((if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) + 2 * pHitTerm O derivePK f B q a g r) := by
  by_cases hbk : sk ∈ badKeysOfO O a
  · rw [ite_eq_left hbk]
    have hgi : 0 ≤ ∑ g : Period → BitString kLen,
        (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          ((if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) + 2 * pHitTerm O derivePK f B q a g r) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (add_nonneg
        (by split_ifs <;> norm_num)
        (mul_nonneg zero_le_two (pHitTerm_nonneg O derivePK f B q a _ r)))
    refine (abs_avg_toReal_sub_le_one O.toPMF (fun _ => toReal_prob_mem_unit _)
      (fun _ => toReal_prob_mem_unit _)).trans ?_
    linarith [kHitTerm_nonneg O derivePK f hm Prod.fst B q a sk r,
      kHitTerm_nonneg O derivePK f hm Prod.snd B q a sk r]
  · rw [ite_eq_right hbk, zero_add]
    have hL := step1_pointwise_le O derivePK f hm Prod.fst B q a sk r hbk
    have hR := step1_pointwise_le O derivePK f hm Prod.snd B q a sk r hbk
    rw [swap_O_g_indep] at hL hR
    let m (sel : BitString mLen × BitString mLen → BitString mLen) : ℝ :=
      ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
        indepAvg O derivePK f hm sel B q a g r
    have hM : |m Prod.fst - m Prod.snd| ≤ ∑ g : Period → BitString kLen,
        (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          ((if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) + 2 * pHitTerm O derivePK f B q a g r) := by
      dsimp only [m]
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (lr_indep_diff_le O derivePK f hm q B a g r)
          ENNReal.toReal_nonneg)
    have t1 := abs_sub_le (realAvg O derivePK f hm Prod.fst B q a sk r) (m Prod.fst)
      (realAvg O derivePK f hm Prod.snd B q a sk r)
    have t2 := abs_sub_le (m Prod.fst) (m Prod.snd) (realAvg O derivePK f hm Prod.snd B q a sk r)
    rw [abs_sub_comm (m Prod.snd)] at t2
    linarith

omit [Nonempty Salt] [Nonempty K] [Nonempty R] in
private theorem lr_seed_term_eq {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State (BitString mLen × BitString mLen) kLen mLen)
    (a : Salt) :
    (Fintype.card R : ℝ)⁻¹ * ∑ r : R, ∑ g : Period → BitString kLen,
      (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
        ((if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) + 2 * pHitTerm O derivePK f B q a g r) =
      (Fintype.card R : ℝ)⁻¹ * ((badSeedsOfO O a).card : ℝ) +
        2 * ∑ g : Period → BitString kLen,
          (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
            (Fintype.card R : ℝ)⁻¹ * ∑ r : R, pHitTerm O derivePK f B q a g r := by
  let u (g : Period → BitString kLen) := (PMF.uniformOfFintype (Period → BitString kLen) g).toReal
  let p (g : Period → BitString kLen) (r : R) := pHitTerm O derivePK f B q a g r
  change (Fintype.card R : ℝ)⁻¹ * ∑ r : R, ∑ g, u g *
      ((if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) + 2 * p g r) =
    (Fintype.card R : ℝ)⁻¹ * ((badSeedsOfO O a).card : ℝ) +
      2 * ∑ g, u g * (Fintype.card R : ℝ)⁻¹ * ∑ r : R, p g r
  have h1 : ∑ r : R, ∑ g, u g * ((if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) + 2 * p g r) =
      (∑ g, u g) * ((badSeedsOfO O a).card : ℝ) + ∑ g, u g * (2 * ∑ r : R, p g r) := by
    rw [Finset.sum_comm]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
  rw [h1, Probability.PMF.sum_toReal, one_mul, mul_add]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

omit [Nonempty Salt] in
private theorem lr_salt_sum_le {P T : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State (BitString mLen × BitString mLen) kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) (a : Salt) :
    let seedTerm (r : R) := ∑ g : Period → BitString kLen,
      (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
        ((if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) + 2 * pHitTerm O derivePK f B q a g r)
    (Fintype.card K : ℝ)⁻¹ * ∑ sk : K, (Fintype.card R : ℝ)⁻¹ * ∑ r : R,
      ((if sk ∈ badKeysOfO O a then (1 : ℝ) else 0) +
        kHitTerm O derivePK f hm Prod.fst B q a sk r +
        kHitTerm O derivePK f hm Prod.snd B q a sk r + seedTerm r) ≤
      (Fintype.card K : ℝ)⁻¹ * ((badKeysOfO O a).card : ℝ) +
        (Fintype.card R : ℝ)⁻¹ * ((badSeedsOfO O a).card : ℝ) +
        2 * ((((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ)) +
        2 * ∑ g : Period → BitString kLen,
          (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
            (Fintype.card R : ℝ)⁻¹ * ∑ r : R, pHitTerm O derivePK f B q a g r := by
  intro seedTerm
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hsk (sk : K) : (Fintype.card R : ℝ)⁻¹ * ∑ r : R,
      ((if sk ∈ badKeysOfO O a then (1 : ℝ) else 0) +
        kHitTerm O derivePK f hm Prod.fst B q a sk r +
        kHitTerm O derivePK f hm Prod.snd B q a sk r + seedTerm r) =
      (if sk ∈ badKeysOfO O a then (1 : ℝ) else 0) +
        (Fintype.card R : ℝ)⁻¹ * ∑ r : R, kHitTerm O derivePK f hm Prod.fst B q a sk r +
        (Fintype.card R : ℝ)⁻¹ * ∑ r : R, kHitTerm O derivePK f hm Prod.snd B q a sk r +
        (Fintype.card R : ℝ)⁻¹ * ∑ r : R, seedTerm r := by
    simp_rw [Finset.sum_add_distrib, mul_add]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hR.ne']
  simp_rw [hsk, Finset.sum_add_distrib, mul_add, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel_left₀ hK.ne']
  rw [lr_seed_term_eq O derivePK f q B a]
  linarith [kHit_avg_le O derivePK f hm Prod.fst hB q a,
    kHit_avg_le O derivePK f hm Prod.snd hB q a]

/-- **BF-ROM Adaptive Left-vs-Right IND-CPA Bound.** Both bad-event sets (`badKeysOfO` and
`badSeedsOfO`) are charged only once before the triangle inequality through `kiIdealExp`. -/
public theorem bfrom_kiLR_le {P T : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State (BitString mLen × BitString mLen) kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (Game.advantage (bfromGame O (kiLRExp derivePK f hm false q) B)
      (bfromGame O (kiLRExp derivePK f hm true q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        2 * ((((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ)) +
        2 * (Game.succProbability (bfromGame O (kiSeedHitExp derivePK f q) B) : ℝ) := by
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hbk_sum : ∑ a : Salt, ((badKeysOfO O a).card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast sum_card_badKeys_le O
  have hbs_sum : ∑ a : Salt, ((badSeedsOfO O a).card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast sum_card_badSeeds_le O
  rw [Game.coe_advantage,
    show kiLRExp derivePK f hm false q = kiRealSelExp derivePK f hm Prod.fst q from rfl,
    show kiLRExp derivePK f hm true q = kiRealSelExp derivePK f hm Prod.snd q from rfl,
    prob_kiRealSel_eq_avg, prob_kiRealSel_eq_avg, sum_sub_three_avg]
  refine (abs_avg_le fun a => abs_avg_le fun sk => abs_avg_le fun r =>
    lr_pointwise_le O derivePK f hm q B a sk r).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    lr_salt_sum_le O derivePK f hm q hB a) (by positivity)).trans ?_
  rw [prob_kiSeedHit_eq_avg]
  simp_rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_left_comm (Fintype.card Salt : ℝ)⁻¹ 2, inv_mul_cancel_left₀ hSalt.ne',
    mul_left_comm (Fintype.card Salt : ℝ)⁻¹ 2]
  linarith [sum_avg_bad_le (badKeysOfO O) hbk_sum, sum_avg_bad_le (badSeedsOfO O) hbs_sum]

end MainBFROM

end Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE
