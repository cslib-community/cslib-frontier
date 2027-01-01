/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Hybrids
import CslibFrontier.Crypto.Models.AIROM.SaltedGGM.PlantLatch
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted GGM Tree PRF Multi-Leaf Security Bounds in `BF-ROM` and `AI-ROM`

This module proves concrete adaptive multi-query PRF distinguishing bounds for the salted depth-`d`
GGM tree `ggmEval` in the bit-fixing random oracle model (`BF-ROM`) and the auxiliary-input random
oracle model (`AI-ROM`), building on the lazy prefix-table hybrid infrastructure in
`CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Hybrids`.

## Main results

* `Cslib.Crypto.AIROM.SaltedGGM.bfrom_saltedGgm_le`: concrete `(P, T)`-`BF-ROM` distinguishing
  bound `q * d * P / (|Salt| * |Seed|) + q * d * ((q + 1) * T + q * (d + 1)) / |Seed|`.
* `Cslib.Crypto.AIROM.SaltedGGM.airom_saltedGgm_le`: general `(S, T)`-`AI-ROM` bound for any
  `1 <= P` and `0 < slack` via `airom_to_bfrom_distinguish_of_le`.
* `Cslib.Crypto.AIROM.SaltedGGM.airom_saltedGgm_sqrt_le`: balanced square-root `(S, T)`-`AI-ROM`
  bound valid for all `S, q, T, d` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedGGM.negligible_airom_saltedGgm`: asymptotic `Negligible` corollary
  under `Filter.Eventually` cardinality bounds and
  `Negligible (fun n => S n / (|Salt n| * |Seed n|))`.
-/

namespace Cslib.Crypto.AIROM.SaltedGGM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Per-Step and Per-Level Hybrid Inequalities -/

section StepBounds

variable {Salt Seed State : Type}
  [Fintype Salt] [DecidableEq Salt]
  [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]

private theorem abs_ggmHybrid_u_term_le {P d q : ℕ}
    (O : BitFixingOracle (Salt × Bool × Seed) Seed P)
    (a : Salt) (i : ℕ) (hi : i < d) (j : ℕ)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool))
    (u : Seed) :
    let badSeeds := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.2
    |Pr[O.toPMF.bind fun H => ProbComp.eval ((ggmStepLoop a i hi j
        (some (H (a, false, u), H (a, true, u))) B 0 (fun _ => none) q none).run
        fun x => pure (H x))] -
      Pr[O.toPMF.bind fun H => (PMF.uniformOfFintype Seed).bind fun v0 =>
        (PMF.uniformOfFintype Seed).bind fun v1 =>
          ProbComp.eval ((ggmStepLoop a i hi j (some (v0, v1)) B 0 (fun _ => none) q none).run
            fun x => pure (H x))]| ≤
      (if u ∈ badSeeds then (1 : ℝ) else 0) +
        ∑ H, (O.toPMF H).toReal * (Fintype.card Seed : ℝ)⁻¹ * ∑ v0 : Seed,
          (Fintype.card Seed : ℝ)⁻¹ * ∑ v1 : Seed,
            latchHitProb H a u
              (ggmStepLoop a i hi j (some (v0, v1)) B 0 (fun _ => none) q none) := by
  intro badSeeds
  have hS_pos : (0 : ℝ) < Fintype.card Seed := by exact_mod_cast Fintype.card_pos (α := Seed)
  by_cases hu : u ∈ badSeeds
  · rw [ite_eq_left hu]
    have hle (g₁ g₂ : Game) : |Pr[g₁] - Pr[g₂]| ≤ 1 := by
      simpa only [Game.coe_advantage, Game.coe_succProbability] using
        NNReal.coe_le_one.mpr (Game.advantage_le_one g₁ g₂)
    exact (hle _ _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun H _ =>
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (by positivity))
        (Finset.sum_nonneg fun v0 _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun v1 _ =>
            (abs_nonneg _).trans (abs_prob_plant2_sub_le H a u v0 v1 _)))))
  · rw [ite_eq_right hu, zero_add]
    have h0 : (a, false, u) ∉ O.fixed := fun h =>
      hu (Finset.mem_image.mpr ⟨(a, false, u), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
    have h1 : (a, true, u) ∉ O.fixed := fun h =>
      hu (Finset.mem_image.mpr ⟨(a, true, u), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
    have hplant := congrArg (fun ν : PMF (Salt × Bool × Seed → Seed) =>
      Pr[ν.bind fun H => ProbComp.eval ((ggmStepLoop a i hi j
        (some (H (a, false, u), H (a, true, u))) B 0 (fun _ => none) q none).run
        fun x => pure (H x))]) (toPMF_bind_plant2 O a u h0 h1).symm
    simp only [pmf_norm, Function.comp_def, plant2_false, plant2_true] at hplant
    rw [hplant]
    simp only [Probability.PMF.bind_apply_toReal,
      Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [abs_mul, abs_of_pos (inv_pos.mpr hS_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hS_pos)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun v0 _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun v1 _ => abs_prob_plant2_sub_le H a u v0 v1 _))) (by positivity)

private theorem sum_latchHitProb_avg_le {P d q T : ℕ}
    (O : BitFixingOracle (Salt × Bool × Seed) Seed P)
    (a : Salt) (i : ℕ) (hi : i < d) (j : ℕ)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∑ u : Seed, ∑ H, (O.toPMF H).toReal * (Fintype.card Seed : ℝ)⁻¹ * ∑ v0 : Seed,
      (Fintype.card Seed : ℝ)⁻¹ * ∑ v1 : Seed,
        latchHitProb H a u
          (ggmStepLoop a i hi j (some (v0, v1)) B 0 (fun _ => none) q none) ≤
      (((q + 1) * T + q * (d + 1) : ℕ) : ℝ) := by
  have hS_pos : (0 : ℝ) < Fintype.card Seed := by exact_mod_cast Fintype.card_pos (α := Seed)
  rw [Finset.sum_comm]
  calc ∑ H, ∑ u : Seed, (O.toPMF H).toReal * (Fintype.card Seed : ℝ)⁻¹ * ∑ v0 : Seed,
        (Fintype.card Seed : ℝ)⁻¹ * ∑ v1 : Seed,
          latchHitProb H a u
            (ggmStepLoop a i hi j (some (v0, v1)) B 0 (fun _ => none) q none)
      ≤ ∑ H, (O.toPMF H).toReal * (((q + 1) * T + q * (d + 1) : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun H _ => ?_
        have hrew : ∑ u : Seed, (O.toPMF H).toReal * (Fintype.card Seed : ℝ)⁻¹ * ∑ v0 : Seed,
            (Fintype.card Seed : ℝ)⁻¹ * ∑ v1 : Seed,
              latchHitProb H a u
                (ggmStepLoop a i hi j (some (v0, v1)) B 0 (fun _ => none) q none) =
            (O.toPMF H).toReal * ((Fintype.card Seed : ℝ)⁻¹ * ∑ v0 : Seed,
              (Fintype.card Seed : ℝ)⁻¹ * ∑ v1 : Seed, ∑ u : Seed,
                latchHitProb H a u
                  (ggmStepLoop a i hi j (some (v0, v1)) B 0 (fun _ => none) q none)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v0 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun u _ => by ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        calc _ ≤ (Fintype.card Seed : ℝ)⁻¹ * ∑ _v0 : Seed,
                (Fintype.card Seed : ℝ)⁻¹ * ∑ _v1 : Seed,
                  (((q + 1) * T + q * (d + 1) : ℕ) : ℝ) := by
              gcongr with v0 v1
              exact sum_latchHitProb_le H a (isQueryBounded_ggmStepLoop a i hi j _ hB 0 _ q none)
          _ = (((q + 1) * T + q * (d + 1) : ℕ) : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                inv_mul_cancel_left₀ hS_pos.ne']
    _ = (((q + 1) * T + q * (d + 1) : ℕ) : ℝ) := by
        rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

private theorem abs_ggmHybrid_step_le {P d q T : ℕ}
    (O : BitFixingOracle (Salt × Bool × Seed) Seed P)
    (a : Salt) (i : ℕ) (hi : i < d) (j : ℕ)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    let badSeeds := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.2
    |Pr[evalAgainstOracle O.toPMF (ggmStepLoop a i hi j none B 0 (fun _ => none) q none)] -
      Pr[evalAgainstOracle O.toPMF (ggmStepLoop a i hi (j + 1) none B 0 (fun _ => none) q none)]| ≤
      (badSeeds.card : ℝ) / (Fintype.card Seed : ℝ) +
        (((q + 1) * T + q * (d + 1) : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  intro badSeeds
  have hS_pos : (0 : ℝ) < Fintype.card Seed := by exact_mod_cast Fintype.card_pos (α := Seed)
  have hrewL :
      Pr[evalAgainstOracle O.toPMF (ggmStepLoop a i hi j none B 0 (fun _ => none) q none)] =
        (Fintype.card Seed : ℝ)⁻¹ * ∑ u : Seed,
          Pr[O.toPMF.bind fun H => ProbComp.eval ((ggmStepLoop a i hi j
            (some (H (a, false, u), H (a, true, u))) B 0 (fun _ => none) q none).run
            fun x => pure (H x))] := by
    rw [evalAgainstOracle]
    simp_rw [eval_ggmHybrid_eq_bind_u _ a i hi j B q 0 (Nat.zero_le j)]
    rw [PMF.bind_comm, Probability.PMF.uniformOfFintype_bind_apply_toReal, div_eq_inv_mul]
  have hrewR :
      Pr[evalAgainstOracle O.toPMF (ggmStepLoop a i hi (j + 1) none B 0 (fun _ => none) q none)] =
        (Fintype.card Seed : ℝ)⁻¹ * ∑ _u : Seed,
          Pr[O.toPMF.bind fun H => (PMF.uniformOfFintype Seed).bind fun v0 =>
            (PMF.uniformOfFintype Seed).bind fun v1 =>
              ProbComp.eval ((ggmStepLoop a i hi j (some (v0, v1)) B 0 (fun _ => none) q none).run
                fun x => pure (H x))] := by
    rw [evalAgainstOracle]
    simp_rw [eval_ggmHybrid_succ_eq_bind_v _ a i hi j B q 0 (Nat.zero_le j)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hS_pos.ne']
  rw [hrewL, hrewR, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hS_pos), ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ =>
      abs_ggmHybrid_u_term_le O a i hi j B u))
    (inv_nonneg.mpr hS_pos.le)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one, mul_add, inv_mul_eq_div, inv_mul_eq_div]
  gcongr
  exact sum_latchHitProb_avg_le O a i hi j B hB

private theorem abs_ggmLevel_step_le {P d q T : ℕ}
    (O : BitFixingOracle (Salt × Bool × Seed) Seed P)
    (a : Salt) (i : ℕ) (hi : i < d)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    let badSeeds := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.2
    |Pr[evalAgainstOracle O.toPMF (ggmLevelLoop a i hi.le B (fun _ => none) q none)] -
      Pr[evalAgainstOracle O.toPMF (ggmLevelLoop a (i + 1) hi B (fun _ => none) q none)]| ≤
      (q : ℝ) * ((badSeeds.card : ℝ) / (Fintype.card Seed : ℝ) +
        (((q + 1) * T + q * (d + 1) : ℕ) : ℝ) / (Fintype.card Seed : ℝ)) := by
  intro badSeeds
  let g (j : ℕ) : ℝ :=
    Pr[evalAgainstOracle O.toPMF (ggmStepLoop a i hi j none B 0 (fun _ => none) q none)]
  have hg0 : g 0 =
      Pr[evalAgainstOracle O.toPMF (ggmLevelLoop a i hi.le B (fun _ => none) q none)] := by
    simp only [g, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    exact Finset.sum_congr rfl fun H _ => by
      congr 1
      exact congrArg (fun ν : PMF Bool => (ν true).toReal)
        (eval_ggmStepLoop_zero_eq_level H a i hi B q 0 (fun _ => none) none)
  have hgq : g q =
      Pr[evalAgainstOracle O.toPMF (ggmLevelLoop a (i + 1) hi B (fun _ => none) q none)] := by
    simp only [g, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    exact Finset.sum_congr rfl fun H _ => by
      congr 1
      exact congrArg (fun ν : PMF Bool => (ν true).toReal)
        (eval_ggmStepLoop_full_eq_level_succ H a i hi B q)
  rw [← hg0, ← hgq]
  have htel : ∀ m : ℕ, |g 0 - g m| ≤
      (m : ℝ) * ((badSeeds.card : ℝ) / (Fintype.card Seed : ℝ) +
        (((q + 1) * T + q * (d + 1) : ℕ) : ℝ) / (Fintype.card Seed : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m' ih =>
      have htri : |g 0 - g (m' + 1)| ≤ |g 0 - g m'| + |g m' - g (m' + 1)| := by
        simpa [sub_add_sub_cancel] using abs_add_le (g 0 - g m') (g m' - g (m' + 1))
      have hstep := abs_ggmHybrid_step_le (q := q) O a i hi m' B hB
      dsimp only at hstep
      dsimp only [badSeeds] at ih ⊢
      push_cast at ih hstep ⊢
      exact htri.trans (by linarith)
  exact htel q

private theorem abs_ggmLevels_le {P d q T : ℕ}
    (O : BitFixingOracle (Salt × Bool × Seed) Seed P) (a : Salt)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    |Pr[evalAgainstOracle O.toPMF (ggmLevelLoop a 0 (Nat.zero_le d) B (fun _ => none) q none)] -
      Pr[evalAgainstOracle O.toPMF (ggmLevelLoop a d le_rfl B (fun _ => none) q none)]| ≤
      (q * d : ℕ) * (((O.fixed.filter fun x => x.1 = a).image fun x => x.2.2).card : ℝ) /
          (Fintype.card Seed : ℝ) +
        ((q * d * ((q + 1) * T + q * (d + 1)) : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  let badSeeds := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.2
  have htel : ∀ (m : ℕ) (hm : m ≤ d),
      |Pr[evalAgainstOracle O.toPMF (ggmLevelLoop a 0 (Nat.zero_le d) B (fun _ => none) q none)] -
        Pr[evalAgainstOracle O.toPMF (ggmLevelLoop a m hm B (fun _ => none) q none)]| ≤
        (m : ℝ) * ((q : ℝ) * ((badSeeds.card : ℝ) / (Fintype.card Seed : ℝ) +
          (((q + 1) * T + q * (d + 1) : ℕ) : ℝ) / (Fintype.card Seed : ℝ))) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m' ih =>
      have htri := abs_add_le
        (Pr[evalAgainstOracle O.toPMF (ggmLevelLoop a 0 (Nat.zero_le d) B (fun _ => none) q none)]
          - Pr[evalAgainstOracle O.toPMF
            (ggmLevelLoop a m' (Nat.le_of_succ_le hm) B (fun _ => none) q none)])
        (Pr[evalAgainstOracle O.toPMF
            (ggmLevelLoop a m' (Nat.le_of_succ_le hm) B (fun _ => none) q none)]
          - Pr[evalAgainstOracle O.toPMF (ggmLevelLoop a (m' + 1) hm B (fun _ => none) q none)])
      rw [sub_add_sub_cancel] at htri
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := abs_ggmLevel_step_le (q := q) O a m' hm B hB
      dsimp only at h2
      dsimp only [badSeeds] at h1 ⊢
      push_cast at h1 h2 ⊢
      exact htri.trans (by linarith)
  exact (htel d le_rfl).trans_eq (by push_cast; ring)

end StepBounds

/-! ### Main `BF-ROM`, `AI-ROM`, and Asymptotic Security Bounds -/

/-- **BF-ROM Salted GGM Multi-Leaf PRF Bound.** Against any `P`-bit-fixing oracle `O` on
`Salt x Bool x Seed -> Seed`, every adaptive `q`-PRF-query adversary making at most `T`
random-oracle queries per round distinguishes the depth-`d` salted GGM tree from a uniform random
function `BitString d -> Seed` with advantage at most
`q * d * P / (|Salt| * |Seed|) + q * d * ((q + 1) * T + q * (d + 1)) / |Seed|`. -/
public theorem bfrom_saltedGgm_le {Salt Seed State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    {P d q T : ℕ} (O : BitFixingOracle (Salt × Bool × Seed) Seed P)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedGgmRealExp d q) B)
      (bfromGame O (saltedGgmIdealExp d q) B) : ℝ) ≤
      ((q * d : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        ((q * d * ((q + 1) * T + q * (d + 1)) : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  have hSalt_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hbad_sum : ∑ a : Salt, ((O.fixed.filter fun x => x.1 = a).image fun x => x.2.2).card ≤ P :=
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm |>.trans O.card_le
  have hsplit (e : (Salt × Option (State × Seed) →
        ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) →
        ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool)
      (L : Salt → ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool)
      (hL : ∀ H : Salt × Bool × Seed → Seed, ProbComp.eval ((e B).run fun x => pure (H x)) =
        (PMF.uniformOfFintype Salt).bind fun a => ProbComp.eval ((L a).run fun x => pure (H x))) :
      Pr[bfromGame O e B] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, Pr[evalAgainstOracle O.toPMF (L a)] := by
    rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [hL, Probability.PMF.uniformOfFintype_bind_apply_toReal, div_eq_inv_mul,
      evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by ring
  have hR := hsplit (saltedGgmRealExp d q)
    (fun a => ggmLevelLoop a 0 (Nat.zero_le d) B (fun _ => none) q none) fun H => by
      simp only [saltedGgmRealExp, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      exact congrArg ((PMF.uniformOfFintype Salt).bind ·) (funext fun a =>
        (eval_ggmLevelLoop_zero H a B q).symm)
  have hI := hsplit (saltedGgmIdealExp d q)
    (fun a => ggmLevelLoop a d le_rfl B (fun _ => none) q none) fun H => by
      simp only [saltedGgmIdealExp, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      exact congrArg ((PMF.uniformOfFintype Salt).bind ·) (funext fun a =>
        (eval_ggmLevelLoop_depth H a B q).symm)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hR, hI,
    ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hSalt_pos), ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
      abs_ggmLevels_le O a B hB))
    (inv_nonneg.mpr hSalt_pos.le)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hSalt_pos.ne',
    mul_div_assoc', inv_mul_eq_div, div_div]
  gcongr
  exact_mod_cast hbad_sum

/-- **AI-ROM Salted GGM Multi-Leaf PRF Bound (general `P >= 1`).** For every `(S, T)`-`AI-ROM`
adversary `A`, every `P >= 1`, and every `slack > 0`, lifts `bfrom_saltedGgm_le` through
`airom_to_bfrom_distinguish_of_le`. -/
public theorem airom_saltedGgm_le {Salt Seed State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    {S d q T P : ℕ}
    (A : AIROMAdversary (Salt × Bool × Seed) Seed S
      (Salt × Option (State × Seed)) ((BitString d × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedGgmRealGame d q A) (saltedGgmIdealGame d q A) : ℝ) ≤
      ((q * d : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        ((q * d * ((q + 1) * T + q * (d + 1)) : ℕ) : ℝ) / (Fintype.card Seed : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * d : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedGgmRealExp d q) (saltedGgmIdealExp d q)
    (fun _ hB => isQueryBounded_saltedGgmRealExp hB)
    (fun _ hB => isQueryBounded_saltedGgmIdealExp hB) A hA hP hslack fun O σ =>
      bfrom_saltedGgm_le O (A.online σ) (hA.online_bounded σ)

private theorem airom_saltedGgm_eq_zero_of_mul_zero {Salt Seed State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    {S d q : ℕ} (hqd : q * d = 0)
    (A : AIROMAdversary (Salt × Bool × Seed) Seed S
      (Salt × Option (State × Seed)) ((BitString d × State) ⊕ Bool)) :
    (Game.advantage (saltedGgmRealGame d q A) (saltedGgmIdealGame d q A) : ℝ) = 0 := by
  rcases Nat.mul_eq_zero.mp hqd with rfl | rfl
  · simp only [saltedGgmRealGame, saltedGgmIdealGame, airomGame, Game.coe_advantage,
      Game.coe_succProbability, Probability.PMF.bind_apply_toReal]
    have heq (H : Salt × Bool × Seed → Seed) :
        Pr[(saltedGgmRealExp d 0 (A.online (A.preprocess H))).run fun x => pure (H x)] =
          Pr[(saltedGgmIdealExp d 0 (A.online (A.preprocess H))).run fun x => pure (H x)] := by
      unfold saltedGgmRealExp saltedGgmIdealExp saltedGgmLoop
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_const]
    simp_rw [heq, sub_self, abs_zero]
  · simp only [saltedGgmRealGame, saltedGgmIdealGame, airomGame, Game.coe_advantage,
      Game.coe_succProbability, Probability.PMF.bind_apply_toReal]
    have heq (H : Salt × Bool × Seed → Seed) :
        Pr[(saltedGgmRealExp 0 q (A.online (A.preprocess H))).run fun x => pure (H x)] =
          Pr[(saltedGgmIdealExp 0 q (A.online (A.preprocess H))).run fun x => pure (H x)] := by
      have hz := congrArg NNReal.toReal
        (saltedGgm_advantage_eq_zero_of_depth_zero (PMF.pure H) q (A.online (A.preprocess H)))
      rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
        NNReal.coe_zero, abs_eq_zero, sub_eq_zero] at hz
      simpa [evalAgainstOracle] using hz
    simp_rw [heq, sub_self, abs_zero]

private theorem balance_ceil_sqrt {aC bC : ℝ} (ha : 0 < aC) (hb : 0 < bC) :
    let P : ℕ := ⌈Real.sqrt (bC / aC)⌉₊
    1 ≤ P ∧ aC * (P : ℝ) + bC / (P : ℝ) ≤ 2 * Real.sqrt (aC * bC) + aC := by
  intro P
  set x : ℝ := Real.sqrt (bC / aC)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (div_pos hb ha)
  have hx_le : x ≤ (P : ℝ) := Nat.le_ceil x
  have hP_le : (P : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_pos.le).le
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx_pos).ne', ?_⟩
  have h1 : aC * (P : ℝ) ≤ Real.sqrt (aC * bC) + aC := by
    have heq : aC * x = Real.sqrt (aC * bC) := calc
      aC * x = Real.sqrt (aC ^ 2) * Real.sqrt (bC / aC) := by rw [Real.sqrt_sq ha.le]
      _ = Real.sqrt (aC ^ 2 * (bC / aC)) := (Real.sqrt_mul (sq_nonneg aC) _).symm
      _ = Real.sqrt (aC * bC) := by congr 1; field_simp [ha.ne']
    nlinarith
  have h2 : bC / (P : ℝ) ≤ Real.sqrt (aC * bC) := by
    have heq : bC / x = Real.sqrt (aC * bC) := calc
      bC / x = Real.sqrt (bC ^ 2) / Real.sqrt (bC / aC) := by rw [Real.sqrt_sq hb.le]
      _ = Real.sqrt (bC ^ 2 / (bC / aC)) := (Real.sqrt_div (sq_nonneg bC) _).symm
      _ = Real.sqrt (aC * bC) := by congr 1; field_simp [ha.ne', hb.ne']
    exact (div_le_div_of_nonneg_left hb.le hx_pos hx_le).trans_eq heq
  linarith

/-- **AI-ROM Salted GGM Multi-Leaf PRF Bound (balanced square-root form).** Optimizes `P` over
`Nat` to balance the bit-fixing term and the presampling term, handling `d = 0`, `q = 0`, and
`T = 0` unconditionally for all `slack > 0`. -/
public theorem airom_saltedGgm_sqrt_le {Salt Seed State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    {S d q T : ℕ}
    (A : AIROMAdversary (Salt × Bool × Seed) Seed S
      (Salt × Option (State × Seed)) ((BitString d × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedGgmRealGame d q A) (saltedGgmIdealGame d q A) : ℝ) ≤
      2 * Real.sqrt (2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * d : ℕ) : ℝ) *
          ((q * d : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ))) +
        ((q * d : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        ((q * d * ((q + 1) * T + q * (d + 1)) : ℕ) : ℝ) / (Fintype.card Seed : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hqd : q * d = 0
  · rw [airom_saltedGgm_eq_zero_of_mul_zero hqd A]
    positivity
  · have hqd_pos : (0 : ℝ) < ((q * d : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hqd
    have hTexp_pos : (0 : ℝ) < (((q + 1) * T + q * d : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < (q + 1) * T + q * d by omega)
    have hN_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ) := by
      exact_mod_cast Nat.mul_pos (Fintype.card_pos (α := Salt)) (Fintype.card_pos (α := Seed))
    set aC : ℝ := ((q * d : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ))
    set bC : ℝ := 2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * d : ℕ) : ℝ)
    have haC_pos : 0 < aC := div_pos hqd_pos hN_pos
    have hbC_pos : 0 < bC := mul_pos (mul_pos (mul_pos two_pos (Real.log_pos (by norm_num)))
      (by positivity)) hTexp_pos
    obtain ⟨hP, hbal⟩ := balance_ceil_sqrt haC_pos hbC_pos
    have hb := airom_saltedGgm_le (q := q) A hA hP hslack
    have hprod : aC * bC =
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * d : ℕ) : ℝ) *
          ((q * d : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) := by
      dsimp only [aC, bC]; ring
    rw [show ((q * d : ℕ) : ℝ) * (⌈Real.sqrt (bC / aC)⌉₊ : ℝ) /
        ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) = aC * ⌈Real.sqrt (bC / aC)⌉₊ by
      dsimp only [aC]; ring] at hb
    rw [← hprod]
    linarith

private theorem negligible_sqrt {ε : ℕ → ℝ≥0} (hε : Negligible ε) :
    Negligible (fun n => NNReal.sqrt (ε n)) := by
  rw [negligible_iff] at hε ⊢
  intro k δ hδ
  obtain ⟨m, hm⟩ := hε (2 * k) (δ ^ 2) (pow_pos hδ 2)
  refine ⟨m, fun n hn => ?_⟩
  have hsq : ((n : ℝ≥0) ^ k * NNReal.sqrt (ε n)) ^ 2 < δ ^ 2 := by
    rw [mul_pow, NNReal.sq_sqrt, ← pow_mul, mul_comm k 2]
    exact hm n hn
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le hsq

private theorem saltedGgm_step_bound_le {Salt Seed : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Seed] [Nonempty Seed]
    {S q T d n : ℕ} (hSeedn : 2 ^ n ≤ Fintype.card Seed) :
    let tExp := (q + 1) * T + q * d
    let polyA := 2 * tExp * (q * d)
    let polyB := 2 * (n + 1) * tExp * (q * d) + q * d + q * d * ((q + 1) * T + q * (d + 1))
    2 * Real.sqrt (2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (tExp : ℝ) *
        ((q * d : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ))) +
      ((q * d : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
      ((q * d * ((q + 1) * T + q * (d + 1)) : ℕ) : ℝ) / (Fintype.card Seed : ℝ) +
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) ≤
      2 * Real.sqrt ((polyA : ℝ) * ((S : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ))) +
        ((2 * (n + 1) * tExp * (q * d) : ℕ) : ℝ) / (2 : ℝ) ^ n) +
      (polyB : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  intro tExp polyA polyB
  have hSalt1 : (1 : ℝ) ≤ (Fintype.card Salt : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Salt)
  have hSeed' : (2 : ℝ) ^ n ≤ (Fintype.card Seed : ℝ) := by exact_mod_cast hSeedn
  have hN' : (2 : ℝ) ^ n ≤ (Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ) := by nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hrad : 2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (tExp : ℝ) *
      ((q * d : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) ≤
      (polyA : ℝ) * ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ))) +
        ((2 * (n + 1) * tExp * (q * d) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    have h1 : 2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (tExp : ℝ) *
        ((q * d : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) ≤
        2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (tExp : ℝ) * ((q * d : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) := by
      have h2l : 2 * Real.log 2 ≤ 2 := by linarith
      gcongr
    have h2 : 2 * ((n + 1 : ℕ) : ℝ) * (tExp : ℝ) * ((q * d : ℕ) : ℝ) /
        ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) ≤
        ((2 * (n + 1) * tExp * (q * d) : ℕ) : ℝ) / (2 : ℝ) ^ n :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hN').trans_eq
        (by push_cast; ring)
    have hsplit : 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (tExp : ℝ) * ((q * d : ℕ) : ℝ) /
        ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) =
        (polyA : ℝ) * ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ))) +
        2 * ((n + 1 : ℕ) : ℝ) * (tExp : ℝ) * ((q * d : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) := by
      dsimp only [polyA]; push_cast; ring
    linarith
  have hrem : ((q * d : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
      ((q * d * ((q + 1) * T + q * (d + 1)) : ℕ) : ℝ) / (Fintype.card Seed : ℝ) ≤
      (polyB : ℝ) / (2 : ℝ) ^ n := by
    have hadd : ((q * d : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        ((q * d * ((q + 1) * T + q * (d + 1)) : ℕ) : ℝ) / (Fintype.card Seed : ℝ) ≤
        (((q * d : ℕ) : ℝ) + ((q * d * ((q + 1) * T + q * (d + 1)) : ℕ) : ℝ)) / (2 : ℝ) ^ n := by
      rw [add_div]; gcongr
    refine hadd.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    dsimp only [polyB]; push_cast
    have hnn : (0 : ℝ) ≤ 2 * (↑n + 1) * ↑tExp * (↑q * ↑d) := by positivity
    linarith
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
  linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Asymptotic `AI-ROM` Salted GGM Multi-Leaf PRF Security.** For polynomially bounded
`(q, T, d)`, arbitrary advice schedule `S` with `Negligible (fun n => S n / (|Salt n| * |Seed n|))`,
and eventually `2 ^ n <= |Seed n|`, every `(S n, T n)`-`AI-ROM` adversary family has negligible
distinguishing advantage. In particular, canonical `n`-bit parameters
`Salt n = Seed n = BitString n` with `S n <= 2 ^ n` satisfy both hypotheses. -/
public theorem negligible_airom_saltedGgm
    {Salt Seed State : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (Seed n)] [∀ n, Nonempty (Seed n)] [∀ n, DecidableEq (Seed n)]
    {S q T d : ℕ → ℕ}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T) (hd : PolynomiallyBounded d)
    (hSaltSeed : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Seed n) : ℝ≥0))))
    (hSeed : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Seed n))
    (A : ∀ n, AIROMAdversary (Salt n × Bool × Seed n) (Seed n) (S n)
      (Salt n × Option (State n × Seed n)) ((BitString (d n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage
      (saltedGgmRealGame (d n) (q n) (A n))
      (saltedGgmIdealGame (d n) (q n) (A n))) := by
  let tExp : ℕ → ℕ := fun n => (q n + 1) * T n + q n * d n
  let polyA : ℕ → ℕ := fun n => 2 * tExp n * (q n * d n)
  let polyC : ℕ → ℕ := fun n => 2 * (n + 1) * tExp n * (q n * d n)
  let polyB : ℕ → ℕ := fun n =>
    polyC n + q n * d n + q n * d n * ((q n + 1) * T n + q n * (d n + 1))
  have htExp : PolynomiallyBounded tExp := ((hq.add (.const 1)).mul hT).add (hq.mul hd)
  have hpolyA : PolynomiallyBounded polyA :=
    ((PolynomiallyBounded.const 2).mul htExp).mul (hq.mul hd)
  have hpolyC : PolynomiallyBounded polyC :=
    (((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add (.const 1))).mul htExp).mul
      (hq.mul hd)
  have hpolyB : PolynomiallyBounded polyB :=
    (hpolyC.add (hq.mul hd)).add
      ((hq.mul hd).mul (((hq.add (.const 1)).mul hT).add (hq.mul (hd.add (.const 1)))))
  have hrad_neg : Negligible (fun n =>
      (polyA n : ℝ≥0) * ((S n : ℝ≥0) /
          ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Seed n) : ℝ≥0))) +
        (polyC n : ℝ≥0) / (2 : ℝ≥0) ^ n) :=
    (hSaltSeed.polynomiallyBounded_mul hpolyA).add (by negligible)
  have hbound_neg : Negligible (fun n =>
      2 * NNReal.sqrt ((polyA n : ℝ≥0) * ((S n : ℝ≥0) /
          ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Seed n) : ℝ≥0))) +
        (polyC n : ℝ≥0) / (2 : ℝ≥0) ^ n) +
      (polyB n : ℝ≥0) / (2 : ℝ≥0) ^ n + ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
    (((negligible_sqrt hrad_neg).const_mul 2).add (by negligible)).add (by negligible)
  refine negligible_of_eventually_le hbound_neg ?_
  filter_upwards [hSeed] with n hSeedn
  have hb := (airom_saltedGgm_sqrt_le (q := q n) (A n) (hA n)
    (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)).trans (saltedGgm_step_bound_le hSeedn)
  have hsqrt (x : ℝ≥0) : ((NNReal.sqrt x : ℝ≥0) : ℝ) = Real.sqrt (x : ℝ) := by
    rw [← Real.sqrt_sq (NNReal.coe_nonneg (NNReal.sqrt x)), ← NNReal.coe_pow, NNReal.sq_sqrt]
  rw [← NNReal.coe_le_coe]
  push_cast [hsqrt]
  exact hb

end Cslib.Crypto.AIROM.SaltedGGM
