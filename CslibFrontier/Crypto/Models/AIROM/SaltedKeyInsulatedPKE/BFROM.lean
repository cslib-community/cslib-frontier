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
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete `(P, T)`-`BF-ROM` Security Bounds for Salted Key-Insulated PKE

This module proves concrete `(P, T)`-`BF-ROM` IND-CPA and IND$-CPA bounds for the period-indexed
salted key-insulated PKE scheme defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Defs`, under arbitrary adaptive pre- and
post-challenge corruptions of non-challenge periods `t != t*` with total corruption budget `q`.

In the left-vs-right bound (`bfrom_kiLR_le`), both bad-event sets (`badKeysOfO` and `badSeedsOfO`)
are charged only once before the triangle inequality through `kiIdealExp`, yielding
`P / (|Salt| * |K|) + P / (|Salt| * |R|) + 2 * ((q + 2) * T) / |K| + 2 * Pr[kiSeedHitExp]`.

**Scope disclosure (#25914):** All bounds in this module are in the `(P, T)`-`BF-ROM` (prior to
presampling to `(S, T)`-`AI-ROM`), with no decryption oracle (CPA, not CCA) and no helper
master-key compromise. `T` is a per-invocation online RO query bound
(`forall obs, (B obs).IsQueryBounded T`), yielding `(q + 2) * T` total RO queries across `q`
adaptive corruptions plus pre- and post-challenge steps (not `T` total queries). `Pr[kiSeedHitExp]`
as an unreduced `BF-ROM` seed-hitting probability against `f` (not reduced here to a standalone
OWF or trapdoor-OWF assumption), and for `T >= 1` no adversary efficiency class or reduction
efficiency certificate is formalized.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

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
      predHitProb H (padPred a r)
        (kiBlindBody f (fun t => pure (g t)) B q a (fun t => derivePK (g t)) r u)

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

private theorem prob_kiRealSel_eq_avg {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    (Game.succProbability (bfromGame O (kiRealSelExp derivePK f hm sel q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ sk : K,
        (Fintype.card R : ℝ)⁻¹ * ∑ r : R, ∑ H, (O.toPMF H).toReal *
          Pr[(kiPublicKeyM derivePK a sk >>= fun pk =>
            kiRealBody f hm sel (kiCorruptM a sk) B q a pk r).run fun x => pure (H x)] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal]
  have hrun (H : KIDomain Salt K Period PKt R → BitString kLen) :
      Pr[(kiRealSelExp derivePK f hm sel q B).run fun x => pure (H x)] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ sk : K,
          (Fintype.card R : ℝ)⁻¹ * ∑ r : R,
            Pr[(kiPublicKeyM derivePK a sk >>= fun pk =>
              kiRealBody f hm sel (kiCorruptM a sk) B q a pk r).run fun x => pure (H x)] := by
    rw [kiRealSelExp]
    rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun sk _ => ?_
    rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  simp_rw [hrun, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)))

omit [Nonempty K] in
private theorem prob_kiIdeal_eq_avg {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    (Game.succProbability (bfromGame O (kiIdealExp derivePK f q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          (Fintype.card R : ℝ)⁻¹ * ∑ r : R, ∑ H, (O.toPMF H).toReal *
            ∑ u : BitString mLen, (PMF.uniformOfFintype (BitString mLen) u).toReal *
              Pr[(kiBlindBody f (fun t => pure (g t)) B q a (fun t => derivePK (g t)) r u).run
                fun x => pure (H x)] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, kiIdealExp,
    Probability.PMF.bind_apply_toReal]
  simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
    PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring)))

omit [Nonempty K] in
private theorem prob_kiSeedHit_eq_avg {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    (Game.succProbability (bfromGame O (kiSeedHitExp derivePK f q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          (Fintype.card R : ℝ)⁻¹ * ∑ r : R, ∑ H, (O.toPMF H).toReal *
            ∑ u : BitString mLen, (PMF.uniformOfFintype (BitString mLen) u).toReal *
              predHitProb H (padPred a r)
                (kiBlindBody f (fun t => pure (g t)) B q a (fun t => derivePK (g t)) r u) := by
  have hrun (H : KIDomain Salt K Period PKt R → BitString kLen) :
      ((ProbComp.eval ((kiSeedHitExp derivePK f q B).run fun x => pure (H x))) true).toReal =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
          ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
            (Fintype.card R : ℝ)⁻¹ * ∑ r : R, ∑ u : BitString mLen,
              (PMF.uniformOfFintype (BitString mLen) u).toReal *
                predHitProb H (padPred a r)
                  (kiBlindBody f (fun t => pure (g t)) B q a (fun t => derivePK (g t)) r u) := by
    rw [kiSeedHitExp]
    simp only [run_bind, run_sample, run_pure, run_simulateState_log, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    simp only [Probability.PMF.bind_apply_toReal, PMF.uniformOfFintype_apply_toReal,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => ?_
    have hpmf : ∀ (p : ProbComp (Bool × List (KIDomain Salt K Period PKt R × BitString kLen)))
        (d : ∀ (a' : Salt) (r' : R), Decidable (a' = a ∧ r' = r)),
        ((ProbComp.eval p).bind fun z => PMF.pure (z.2.any fun e => match e.1 with
          | Sum.inr (a', _, _, r') => @decide (a' = a ∧ r' = r) (d a' r')
          | Sum.inl _ => false)) =
        (ProbComp.eval p).map fun z => z.2.any fun e => padPred a r e.1 := fun p d => by
      rw [PMF.map]
      refine congrArg (PMF.bind _) (funext fun z => congrArg PMF.pure ?_)
      refine congrArg (fun p => z.2.any p) (funext fun e => ?_)
      cases e.1 with
      | inl _ => rfl
      | inr _ =>
        dsimp only [padPred]
        congr 1
    simp only [mul_assoc, predHitProb_eq_runLog_toReal H (padPred a r)]
    congr 4
    exact congrArg (fun ν : PMF Bool => Pr[ν]) (hpmf _ _)
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [hrun, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring)))

private theorem avg_bad_k_p_le {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (fB : PKt → R → C) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (f g : Salt → K → R → ℝ) (kTerm : Salt → K → R → ℝ) {kBound c : ℝ}
    (hk : ∀ a r, ∑ sk : K, kTerm a sk r ≤ kBound)
    (hpt : ∀ a sk r, |f a sk r - g a sk r| ≤
      (if sk ∈ badKeysOfO O a then (1 : ℝ) else 0) + kTerm a sk r +
        ∑ g' : Period → BitString kLen,
          (PMF.uniformOfFintype (Period → BitString kLen) g').toReal *
            ((if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) +
              c * pHitTerm O derivePK fB B q a g' r)) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ sk : K,
        (Fintype.card R : ℝ)⁻¹ * ∑ r : R, (f a sk r - g a sk r)| ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        kBound / (Fintype.card K : ℝ) +
        c * (Game.succProbability (bfromGame O (kiSeedHitExp derivePK fB q) B) : ℝ) := by
  have hS : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hbk : ∑ a : Salt, ((badKeysOfO O a).card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast sum_card_badKeys_le O
  have hbs : ∑ a : Salt, ((badSeedsOfO O a).card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast sum_card_badSeeds_le O
  refine (abs_avg_le fun a => abs_avg_le fun sk => abs_avg_le fun r => hpt a sk r).trans ?_
  have hsalt (a : Salt) :
      (Fintype.card K : ℝ)⁻¹ * ∑ sk : K, (Fintype.card R : ℝ)⁻¹ * ∑ r : R,
        ((if sk ∈ badKeysOfO O a then (1 : ℝ) else 0) + kTerm a sk r +
          ∑ g' : Period → BitString kLen,
            (PMF.uniformOfFintype (Period → BitString kLen) g').toReal *
              ((if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) +
                c * pHitTerm O derivePK fB B q a g' r)) ≤
      (Fintype.card K : ℝ)⁻¹ * ((badKeysOfO O a).card : ℝ) + kBound / (Fintype.card K : ℝ) +
        (Fintype.card R : ℝ)⁻¹ * ((badSeedsOfO O a).card : ℝ) +
        c * ∑ g' : Period → BitString kLen,
          (PMF.uniformOfFintype (Period → BitString kLen) g').toReal *
            (Fintype.card R : ℝ)⁻¹ * ∑ r : R, pHitTerm O derivePK fB B q a g' r := by
    have hseed : (Fintype.card R : ℝ)⁻¹ * ∑ r : R, ∑ g' : Period → BitString kLen,
        (PMF.uniformOfFintype (Period → BitString kLen) g').toReal *
          ((if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) +
            c * pHitTerm O derivePK fB B q a g' r) =
        (Fintype.card R : ℝ)⁻¹ * ((badSeedsOfO O a).card : ℝ) +
          c * ∑ g' : Period → BitString kLen,
            (PMF.uniformOfFintype (Period → BitString kLen) g').toReal *
              (Fintype.card R : ℝ)⁻¹ * ∑ r : R, pHitTerm O derivePK fB B q a g' r := by
      rw [Finset.sum_comm]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul,
        Probability.PMF.sum_toReal, one_mul, mul_add]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hk_avg : (Fintype.card K : ℝ)⁻¹ * ∑ sk : K, (Fintype.card R : ℝ)⁻¹ * ∑ r : R,
        kTerm a sk r ≤ kBound / (Fintype.card K : ℝ) := by
      rw [div_eq_inv_mul, ← Finset.mul_sum, Finset.sum_comm]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun r _ => hk a r) (by positivity)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hR.ne']))
        (by positivity)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sk _ => le_of_eq <| by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hR.ne', hseed])
      (by positivity)).trans ?_
    simp_rw [Finset.sum_add_distrib, mul_add]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK.ne']
    linarith
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hsalt a) (by positivity)).trans ?_
  rw [prob_kiSeedHit_eq_avg]
  simp_rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hS.ne',
    mul_left_comm (Fintype.card Salt : ℝ)⁻¹ c]
  linarith [sum_avg_bad_le (badKeysOfO O) hbk, sum_avg_bad_le (badSeedsOfO O) hbs]

omit [Nonempty Salt] [Nonempty K] [Nonempty R] in
private theorem realSel_pointwise_le {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (sk : K) (r : R) :
    |realAvg O derivePK f hm sel B q a sk r -
      ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
        idealAvg O derivePK f B q a g r| ≤
      (if sk ∈ badKeysOfO O a then (1 : ℝ) else 0) + kHitTerm O derivePK f hm sel B q a sk r +
        ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          ((if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) + 1 * pHitTerm O derivePK f B q a g r) := by
  by_cases hbk : sk ∈ badKeysOfO O a
  · rw [ite_eq_left hbk]
    have hgi : 0 ≤ ∑ g, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
        ((if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) + 1 * pHitTerm O derivePK f B q a g r) :=
      Finset.sum_nonneg fun g _ => mul_nonneg ENNReal.toReal_nonneg (add_nonneg
        (by split_ifs <;> norm_num) (by linarith [pHitTerm_nonneg O derivePK f B q a g r]))
    have h1 : 0 ≤ realAvg O derivePK f hm sel B q a sk r ∧
        realAvg O derivePK f hm sel B q a sk r ≤ 1 :=
      sum_toReal_prob_mem_unit O.toPMF _ fun _ => toReal_prob_mem_unit _
    have h2 := sum_toReal_prob_mem_unit (PMF.uniformOfFintype (Period → BitString kLen))
      (fun g => idealAvg O derivePK f B q a g r) fun _ =>
      sum_toReal_prob_mem_unit O.toPMF _ fun _ =>
        sum_toReal_prob_mem_unit (PMF.uniformOfFintype (BitString mLen)) _ fun _ =>
          toReal_prob_mem_unit _
    have habs : |realAvg O derivePK f hm sel B q a sk r - ∑ g : Period → BitString kLen,
        (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          idealAvg O derivePK f B q a g r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [habs, kHitTerm_nonneg O derivePK f hm sel B q a sk r]
  · rw [ite_eq_right hbk, zero_add]
    have h1 := step1_pointwise_le O derivePK f hm sel B q a sk r hbk
    rw [swap_O_g_indep] at h1
    have h2 : |∑ g : Period → BitString kLen,
        (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          (indepAvg O derivePK f hm sel B q a g r - idealAvg O derivePK f B q a g r)| ≤
        ∑ g : Period → BitString kLen,
          (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
            ((if r ∈ badSeedsOfO O a then (1 : ℝ) else 0) +
              1 * pHitTerm O derivePK f B q a g r) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases hbr : r ∈ badSeedsOfO O a
        · rw [ite_eq_left hbr]
          refine (abs_avg_toReal_sub_le_one O.toPMF (fun _ => toReal_prob_mem_unit _)
            (fun _ => sum_toReal_prob_mem_unit (PMF.uniformOfFintype (BitString mLen)) _
              fun _ => toReal_prob_mem_unit _)).trans ?_
          linarith [pHitTerm_nonneg O derivePK f B q a g r]
        · rw [ite_eq_right hbr, zero_add, one_mul]
          exact step2_pointwise_le O derivePK f hm sel B q a g r hbr)
    have htri := abs_sub_le (realAvg O derivePK f hm sel B q a sk r)
      (∑ g, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
        indepAvg O derivePK f hm sel B q a g r)
      (∑ g, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
        idealAvg O derivePK f B q a g r)
    rw [← Finset.sum_sub_distrib] at htri
    simp_rw [← mul_sub] at htri
    linarith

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
  have hideal : (Game.succProbability (bfromGame O (kiIdealExp derivePK f q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ _sk : K,
        (Fintype.card R : ℝ)⁻¹ * ∑ r : R, ∑ g : Period → BitString kLen,
          (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
            idealAvg O derivePK f B q a g r := by
    rw [prob_kiIdeal_eq_avg]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK.ne']
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ac_rfl)
  rw [Game.coe_advantage, prob_kiRealSel_eq_avg, hideal, sum_sub_three_avg]
  simpa only [one_mul] using avg_bad_k_p_le O derivePK f q B
    (realAvg O derivePK f hm sel B q)
    (fun a _ r => ∑ g, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
      idealAvg O derivePK f B q a g r)
    (kHitTerm O derivePK f hm sel B q) (c := 1)
    (fun a r => sum_kHit_le O derivePK f hm sel hB q a r)
    (realSel_pointwise_le O derivePK f hm sel B q)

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
private theorem lr_pointwise_le {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State (BitString mLen × BitString mLen) kLen mLen)
    (a : Salt) (sk : K) (r : R) :
    |realAvg O derivePK f hm Prod.fst B q a sk r -
      realAvg O derivePK f hm Prod.snd B q a sk r| ≤
      (if sk ∈ badKeysOfO O a then (1 : ℝ) else 0) +
        (kHitTerm O derivePK f hm Prod.fst B q a sk r +
          kHitTerm O derivePK f hm Prod.snd B q a sk r) +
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
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hbr : r ∈ badSeedsOfO O a
      · rw [ite_eq_left hbr]
        exact (abs_avg_toReal_sub_le_one O.toPMF (fun _ => toReal_prob_mem_unit _)
          (fun _ => toReal_prob_mem_unit _)).trans
          (by linarith [pHitTerm_nonneg O derivePK f B q a g r])
      · rw [ite_eq_right hbr, zero_add]
        have sL := step2_pointwise_le O derivePK f hm Prod.fst B q a g r hbr
        have sR := step2_pointwise_le O derivePK f hm Prod.snd B q a g r hbr
        have tri := abs_sub_le (indepAvg O derivePK f hm Prod.fst B q a g r)
          (idealAvg O derivePK f B q a g r) (indepAvg O derivePK f hm Prod.snd B q a g r)
        rw [abs_sub_comm (idealAvg O derivePK f B q a g r)] at tri
        linarith
    have t1 := abs_sub_le (realAvg O derivePK f hm Prod.fst B q a sk r) (m Prod.fst)
      (realAvg O derivePK f hm Prod.snd B q a sk r)
    have t2 := abs_sub_le (m Prod.fst) (m Prod.snd) (realAvg O derivePK f hm Prod.snd B q a sk r)
    rw [abs_sub_comm (m Prod.snd)] at t2
    linarith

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
  rw [Game.coe_advantage,
    show kiLRExp derivePK f hm false q = kiRealSelExp derivePK f hm Prod.fst q from rfl,
    show kiLRExp derivePK f hm true q = kiRealSelExp derivePK f hm Prod.snd q from rfl,
    prob_kiRealSel_eq_avg, prob_kiRealSel_eq_avg, sum_sub_three_avg]
  simpa only [mul_div_assoc] using avg_bad_k_p_le O derivePK f q B
    (realAvg O derivePK f hm Prod.fst B q) (realAvg O derivePK f hm Prod.snd B q)
    (fun a sk r => kHitTerm O derivePK f hm Prod.fst B q a sk r +
      kHitTerm O derivePK f hm Prod.snd B q a sk r)
    (kBound := 2 * (((q + 2) * T : ℕ) : ℝ)) (c := 2)
    (fun a r => by
      rw [Finset.sum_add_distrib]
      linarith [sum_kHit_le O derivePK f hm Prod.fst hB q a r,
        sum_kHit_le O derivePK f hm Prod.snd hB q a r])
    (lr_pointwise_le O derivePK f hm q B)

end MainBFROM

end Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE
