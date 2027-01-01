/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Games
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.SecrecyTrace
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Concrete `BF-ROM` Secrecy Bounds for Salted Verifiable Encryption

This module proves concrete `(P, T)`-`BF-ROM` ciphertext secrecy bounds (`IND$-CPA` real-vs-random
and `IND-CPA` left-vs-right) for the salted verifiable encryption scheme defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Defs`, reducing to the explicit `2 * T`-query
random-self-reducible `CDH` extraction game `saltedVEncExtractCDHGame`.

Key structural features of the proof:

* **Zero `kappa` and `|Lbl|` loss**: all `2 * kappa` branch ephemeral keys are coupled to a single
  `CDH` challenge `rStar * g` via independent uniform shifts `(a0, a1)`. Every fixed oracle entry
  `d in O.fixed` constrains `(a, skT, rStar + a_b i)` uniquely on its single branch `(i, b)`, so a
  union bound over `O.fixed` bounds the fixed-coordinate bad event by `P / (|Salt| * q ^ 2)`
  independently of `kappa` and `|Lbl|`.
* **Single fixed-set charge in `IND-CPA`**: fixed coordinates are split before the left-vs-right
  triangle inequality, so `bfrom_saltedVEncLR_le` pays `P / (|Salt| * q ^ 2)` once rather than
  twice.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.bfrom_saltedVEncRealSelRand_le`: general-selector
  `(P, T)`-`BF-ROM` real-vs-random bound.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.bfrom_saltedVEncRealRand_le`: `(P, T)`-`BF-ROM`
  `IND$-CPA` secrecy bound.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.bfrom_saltedVEncLR_le`: `(P, T)`-`BF-ROM` left-vs-right
  `IND-CPA` secrecy bound.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Fixed-Set Union Bound (Zero `kappa` and `|Lbl|` Loss) -/

section FixedUnion

variable {Salt G Lbl State Req : Type} {q κ : ℕ} [AddCommGroup G] [Module (ZMod q) G]

private theorem prob_smul_eq_le [DecidableEq G] [NeZero q] (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g)) (target : G) :
    ((PMF.uniformOfFintype (ZMod q)).map fun k => decide (k • g = target)) true ≤ (q : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_fintype]
  by_cases h : ∃ k0 : ZMod q, k0 • g = target
  · obtain ⟨k0, rfl⟩ := h
    rw [Finset.sum_eq_single k0]
    · simp [PMF.uniformOfFintype_apply, ZMod.card]
    · intro k _ hne
      simp [hg.ne hne]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · push Not at h
    rw [Finset.sum_eq_zero fun k _ => by simp [h k]]
    exact zero_le

private theorem prob_shift_coord_eq_le [DecidableEq G] [NeZero q] (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g)) (rStar : ZMod q)
    (i' : Fin κ) (b' : Bool) (eph' : G) :
    ((PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun a0 =>
      (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun a1 =>
        PMF.pure (decide ((rStar + (if b' then a1 i' else a0 i')) • g = eph'))) true ≤
      (q : ℝ≥0∞)⁻¹ := by
  have hcoord : (PMF.uniformOfFintype (Fin κ → ZMod q)).map (fun v => rStar + v i') =
      PMF.uniformOfFintype (ZMod q) := by
    rw [show (fun v : Fin κ → ZMod q => rStar + v i') = Equiv.addLeft rStar ∘ (· i') from rfl,
      ← PMF.map_comp, Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ => ZMod q) i',
      Probability.PMF.uniformOfFintype_map_equiv]
  have h := prob_smul_eq_le g hg eph'
  rw [← hcoord, PMF.map_comp, PMF.map] at h
  cases b' with
  | false =>
    simpa only [Bool.false_eq_true, ↓reduceIte, PMF.bind_const, Function.comp_def] using h
  | true =>
    simpa only [↓reduceIte, PMF.bind_const, Function.comp_def] using h

private theorem prob_single_fixed_hit_le [Fintype Salt] [Nonempty Salt] [NeZero q] (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (d : VEncDomain Salt G Lbl q κ) :
    ((PMF.uniformOfFintype (VEncSecSample Salt q κ)).map fun s =>
      @decide (∃ x : Lbl × Fin κ × Bool,
        branchKey g s.salt s.skT (fun i => s.rStar + s.a0 i) (fun i => s.rStar + s.a1 i) x = d)
        (Classical.propDecidable _)) true ≤
    ((Fintype.card Salt : ℝ≥0∞) * ((q : ℝ≥0∞) * (q : ℝ≥0∞)))⁻¹ := by
  classical
  rcases d with ⟨a', tag⟩
  cases tag with
  | proof pk' lbl' stmt' com' =>
    have hne : ∀ s : VEncSecSample Salt q κ, ¬ ∃ x : Lbl × Fin κ × Bool,
        branchKey g s.salt s.skT (fun i => s.rStar + s.a0 i) (fun i => s.rStar + s.a1 i) x =
          (a', .proof pk' lbl' stmt' com') :=
      fun _ ⟨⟨_, _, _⟩, h⟩ => by simp [branchKey] at h
    simp [hne]
  | enc pk' eph' dh' lbl' i' b' =>
    let hit (s : VEncSecSample Salt q κ) : Bool :=
      decide (s.salt = a' ∧ s.skT • g = pk' ∧
        (s.rStar + (if b' then s.a1 i' else s.a0 i')) • g = eph')
    refine (Probability.PMF.map_true_mono _ (F := hit) fun s _ hs => ?_).trans ?_
    · obtain ⟨⟨lbl, i, b⟩, h⟩ := of_decide_eq_true hs
      simp only [branchKey, Prod.mk.injEq, VEncTag.enc.injEq] at h
      obtain ⟨ha, hpk, heph, -, -, rfl, rfl⟩ := h
      exact decide_eq_true ⟨ha, hpk, by simpa only [apply_ite (s.rStar + ·)] using heph⟩
    · rw [PMF.map, uniformOfFintype_vencSecSample_bind]
      simp only [Function.comp_def, hit, PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply]
      rw [Finset.sum_eq_single a' (fun a _ hne => by simp [hne])
        (fun hm => absurd (Finset.mem_univ _) hm)]
      rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
          (Or.inl (ENNReal.natCast_ne_top _))]
      refine mul_le_mul_right ((Finset.sum_le_sum fun skT _ => mul_le_mul_right (by
        change _ ≤ (if skT • g = pk' then (1 : ℝ≥0∞) else 0) * (q : ℝ≥0∞)⁻¹
        by_cases hpk : skT • g = pk'
        · refine (Finset.sum_le_sum fun rStar _ => mul_le_mul_right (by
            simpa only [true_and, hpk, PMF.bind_apply, tsum_fintype,
              PMF.uniformOfFintype_apply] using
                prob_shift_coord_eq_le g hg rStar i' b' eph') _).trans_eq ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
              (ENNReal.natCast_ne_top _), one_mul, ite_eq_left hpk, one_mul]
        · simp [hpk]) _).trans ?_) _
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      exact mul_le_mul_left (by
        simpa only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, decide_eq_true_eq,
          Bool.true_eq, mul_ite, mul_one, mul_zero] using prob_smul_eq_le g hg pk') _

private theorem prob_any_fixed_hit_le [Fintype Salt] [Nonempty Salt] [NeZero q] {P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P) :
    ((PMF.uniformOfFintype (VEncSecSample Salt q κ)).map fun s =>
      @decide (∃ x : Lbl × Fin κ × Bool,
        branchKey g s.salt s.skT (fun i => s.rStar + s.a0 i) (fun i => s.rStar + s.a1 i) x ∈
          O.fixed)
        (Classical.propDecidable _)) true ≤
    (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * ((q : ℝ≥0∞) * (q : ℝ≥0∞))) := by
  classical
  refine (Probability.PMF.map_true_le_sum (PMF.uniformOfFintype (VEncSecSample Salt q κ)) O.fixed
    (F := fun d s => @decide (∃ x : Lbl × Fin κ × Bool,
      branchKey g s.salt s.skT (fun i => s.rStar + s.a0 i) (fun i => s.rStar + s.a1 i) x = d)
      (Classical.propDecidable _)) fun s _ hs => by
      obtain ⟨x, hx⟩ := of_decide_eq_true hs
      exact ⟨_, hx, @decide_eq_true _ (Classical.propDecidable _) ⟨x, rfl⟩⟩).trans <|
    (Finset.sum_le_sum fun d _ => prob_single_fixed_hit_le g hg d).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  exact mul_le_mul_left (Nat.cast_le.mpr O.card_le) _

/-! ### Averaging and Reparametrization -/

private theorem eval_realExp_eq_avg [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [Fintype Lbl] [DecidableEq Lbl] [NeZero q] {P : ℕ}
    (g : G) (selLbl : Req → Lbl) (selWitness : Req → ZMod q)
    (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
    (B : VEncOnline Salt G Lbl State Req q κ) :
    evalAgainstOracle O.toPMF (saltedVEncRealExp g selLbl selWitness B) =
      (PMF.uniformOfFintype (VEncSecSample Salt q κ)).bind fun s =>
        (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun w0 =>
          evalAgainstOracle O.toPMF (saltedVEncRealLoop g selLbl selWitness s.salt s.skT w0
            (fun i => s.rStar + s.a0 i) (fun i => s.rStar + s.a1 i) B) := by
  simp only [evalAgainstOracle, saltedVEncRealExp, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  have hinner (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) :
      ((PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun skT =>
          (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun w0 =>
            (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun r0 =>
              (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun r1 =>
                ProbComp.eval ((saltedVEncRealLoop g selLbl selWitness a skT w0 r0 r1 B).run
                  fun d => pure (H d))) =
      (PMF.uniformOfFintype (VEncSecSample Salt q κ)).bind fun s =>
        (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun w0 =>
          ProbComp.eval ((saltedVEncRealLoop g selLbl selWitness s.salt s.skT w0
            (fun i => s.rStar + s.a0 i) (fun i => s.rStar + s.a1 i) B).run
              fun d => pure (H d)) := by
    rw [uniformOfFintype_vencSecSample_bind]
    refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun skT => ?_))
    refine (PMF.bind_const (PMF.uniformOfFintype (ZMod q)) _).symm.trans ?_
    refine congrArg (PMF.bind _) (funext fun rStar => ?_)
    rw [PMF.bind_comm]
    refine (Probability.PMF.uniformOfFintype_bind_equiv
      (Equiv.addLeft (fun _ => rStar)) _).symm.trans ?_
    refine congrArg (PMF.bind _) (funext fun a0 => ?_)
    rw [PMF.bind_comm]
    exact (Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (fun _ => rStar)) _).symm
  refine (congrArg (O.toPMF.bind ·) (funext hinner)).trans ?_
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm ..)

private theorem eval_randExp_eq_avg [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [Fintype Lbl] [DecidableEq Lbl] [NeZero q] {P : ℕ}
    (g : G) (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
    (B : VEncOnline Salt G Lbl State Req q κ) :
    evalAgainstOracle O.toPMF (saltedVEncRandExp g B) =
      (PMF.uniformOfFintype (VEncSecSample Salt q κ)).bind fun s =>
        (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun _ =>
          evalAgainstOracle O.toPMF (saltedVEncRandLoop g s.salt s.skT
            (fun i => s.rStar + s.a0 i) (fun i => s.rStar + s.a1 i) B) := by
  simp only [evalAgainstOracle, saltedVEncRandExp, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform, PMF.bind_const]
  have hinner (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) :
      ((PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun skT =>
          (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun r0 =>
            (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun r1 =>
              ProbComp.eval ((saltedVEncRandLoop g a skT r0 r1 B).run fun d => pure (H d))) =
      (PMF.uniformOfFintype (VEncSecSample Salt q κ)).bind fun s =>
        ProbComp.eval ((saltedVEncRandLoop g s.salt s.skT
          (fun i => s.rStar + s.a0 i) (fun i => s.rStar + s.a1 i) B).run fun d => pure (H d)) := by
    rw [uniformOfFintype_vencSecSample_bind]
    refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun skT => ?_))
    refine (PMF.bind_const (PMF.uniformOfFintype (ZMod q)) _).symm.trans ?_
    refine congrArg (PMF.bind _) (funext fun rStar => ?_)
    refine (Probability.PMF.uniformOfFintype_bind_equiv
      (Equiv.addLeft (fun _ => rStar)) _).symm.trans ?_
    refine congrArg (PMF.bind _) (funext fun a0 => ?_)
    exact (Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (fun _ => rStar)) _).symm
  exact (congrArg (O.toPMF.bind ·) (funext hinner)).trans (PMF.bind_comm ..)

private theorem bfrom_avg_split_fixed [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [Fintype Lbl] [DecidableEq Lbl] [NeZero q] {P T : ℕ}
    (g : G) (hg : Function.Injective (fun k : ZMod q => k • g))
    (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
    (G0 G1 : VEncSecSample Salt q κ → (Fin κ → ZMod q) → Game)
    (B : VEncOnline Salt G Lbl State Req q κ) (c : ℕ)
    (hunfixed : ∀ (s : VEncSecSample Salt q κ) (w0 : Fin κ → ZMod q),
      (∀ x : Lbl × Fin κ × Bool,
        branchKey g s.salt s.skT (fun i => s.rStar + s.a0 i) (fun i => s.rStar + s.a1 i) x ∉
          O.fixed) →
      (Game.advantage (G0 s w0) (G1 s w0) : ℝ) ≤
      (c : ℝ) * (T : ℝ) *
        Pr[evalAgainstOracle O.toPMF
          ((fun w => decide (w = (s.rStar * s.skT) • g)) <$> cdhShiftExperiment g T B s)]) :
    (Game.advantage
      ((PMF.uniformOfFintype (VEncSecSample Salt q κ)).bind fun s =>
        (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun w0 => G0 s w0)
      ((PMF.uniformOfFintype (VEncSecSample Salt q κ)).bind fun s =>
        (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun w0 => G1 s w0) : ℝ) ≤
    (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      (c : ℝ) * (T : ℝ) * (Game.succProbability (saltedVEncExtractCDHGame g T O B) : ℝ) := by
  classical
  let bad (s : VEncSecSample Salt q κ) : Bool :=
    @decide (∃ x : Lbl × Fin κ × Bool,
      branchKey g s.salt s.skT (fun i => s.rStar + s.a0 i) (fun i => s.rStar + s.a1 i) x ∈ O.fixed)
      (Classical.propDecidable _)
  let μ := PMF.uniformOfFintype (VEncSecSample Salt q κ)
  refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg _ _)).trans ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (g := fun s =>
      (if bad s then (1 : ℝ) else 0) + (c : ℝ) * (T : ℝ) *
        Pr[evalAgainstOracle O.toPMF
          ((fun w => decide (w = (s.rStar * s.skT) • g)) <$> cdhShiftExperiment g T B s)])
    fun s _ => by
      by_cases hb : bad s = true
      · rw [ite_eq_left hb]
        exact le_add_of_le_of_nonneg (NNReal.coe_le_one.mpr (Game.advantage_le_one _ _))
          (by positivity)
      · rw [ite_eq_right hb, zero_add]
        refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg _ _)).trans ?_
        rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum]
        refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun w0 _ =>
          hunfixed s w0 fun x hx => hb (@decide_eq_true _ (Classical.propDecidable _) ⟨x, hx⟩))
          (by positivity)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)])
    (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  refine add_le_add ?_ ?_
  · rw [show (∑ s : VEncSecSample Salt q κ, if bad s then (1 : ℝ) else 0) /
        (Fintype.card (VEncSecSample Salt q κ) : ℝ) = ((μ.map bad) true).toReal by
      rw [PMF.map, Probability.PMF.uniformOfFintype_bind_apply_toReal]
      refine congrArg (· / _) (Finset.sum_congr rfl fun s _ => ?_)
      cases h : bad s with
      | false => simp [h]
      | true => simp [h]]
    exact (ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
        (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q)) (Nat.cast_ne_zero.mpr (NeZero.ne q)))))
      (prob_any_fixed_hit_le g hg O)).trans_eq (by
        rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← sq])
  · cases T with
    | zero => simp
    | succ t =>
      rw [Game.coe_succProbability, eval_extractCDH_eq_avg g O B,
        Probability.PMF.uniformOfFintype_bind_apply_toReal]

end FixedUnion

/-! ### Public `(P, T)`-`BF-ROM` Secrecy Bounds -/

section MainBFROM

variable {Salt G Lbl State Req : Type} {q κ : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]
  [Fintype Lbl] [DecidableEq Lbl]

/-- **BF-ROM Salted Verifiable Encryption Real-vs-Random Bound (general selector).**
Holds unconditionally for all `P, T, kappa : Nat` with zero `kappa` or `|Lbl|` loss. -/
public theorem bfrom_saltedVEncRealSelRand_le {P T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (selLbl : Req → Lbl) (selWitness : Req → ZMod q)
    (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
    (B : VEncOnline Salt G Lbl State Req q κ)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedVEncRealExp g selLbl selWitness) B)
      (bfromGame O (saltedVEncRandExp g) B) : ℝ) ≤
    (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      2 * (T : ℝ) * (Game.succProbability (saltedVEncExtractCDHGame g T O B) : ℝ) := by
  rw [bfromGame_eq, bfromGame_eq, eval_realExp_eq_avg, eval_randExp_eq_avg]
  simpa only [Nat.cast_ofNat] using bfrom_avg_split_fixed g hg O _ _ B 2
    fun s w0 hfree => bfrom_unfixed_sel_rand_le g selLbl selWitness O hB s w0 hfree

/-- **BF-ROM Salted Verifiable Encryption `IND$-CPA` Bound.** -/
public theorem bfrom_saltedVEncRealRand_le {P T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
    (B : VEncOnline Salt G Lbl State (Lbl × ZMod q) q κ)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedVEncRealExp g Prod.fst Prod.snd) B)
      (bfromGame O (saltedVEncRandExp g) B) : ℝ) ≤
    (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      2 * (T : ℝ) * (Game.succProbability (saltedVEncExtractCDHGame g T O B) : ℝ) :=
  bfrom_saltedVEncRealSelRand_le g hg Prod.fst Prod.snd O B hB

/-- **BF-ROM Salted Verifiable Encryption Left-vs-Right `IND-CPA` Bound.**
Splits fixed challenge coordinates before the triangle inequality so `P / (|Salt| * q ^ 2)` is
charged once rather than twice. -/
public theorem bfrom_saltedVEncLR_le {P T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
    (B : VEncOnline Salt G Lbl State (VEncLRReq Lbl q) q κ)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedVEncLRExp g false) B)
      (bfromGame O (saltedVEncLRExp g true) B) : ℝ) ≤
    (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      4 * (T : ℝ) * (Game.succProbability (saltedVEncExtractCDHGame g T O B) : ℝ) := by
  simp only [bfromGame_eq, saltedVEncLRExp, Bool.false_eq_true, ↓reduceIte]
  rw [eval_realExp_eq_avg, eval_realExp_eq_avg]
  simpa only [Nat.cast_ofNat] using bfrom_avg_split_fixed g hg O _ _ B 4 fun s w0 hfree => by
    have hL := bfrom_unfixed_sel_rand_le g VEncLRReq.lbl VEncLRReq.left O hB s w0 hfree
    have hR := bfrom_unfixed_sel_rand_le g VEncLRReq.lbl VEncLRReq.right O hB s w0 hfree
    rw [Game.advantage_comm] at hR
    let mid : Game := evalAgainstOracle O.toPMF (saltedVEncRandLoop g s.salt s.skT
      (fun i => s.rStar + s.a0 i) (fun i => s.rStar + s.a1 i) B)
    refine (NNReal.coe_le_coe.mpr (Game.advantage_triangle _ mid _)).trans ?_
    rw [NNReal.coe_add]
    exact (add_le_add hL hR).trans_eq (by
      push_cast
      ring)

end MainBFROM

end Cslib.Crypto.AIROM.SaltedVerifiableEnc
