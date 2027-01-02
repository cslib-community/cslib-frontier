/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Defs
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Reprogram
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete `(P, T)`-`BF-ROM` Bounds for Salted Encrypt-with-Hash

Proves concrete `(P, T)`-`BF-ROM` security bounds for the salted Bellare-Boldyreva-O'Neill
Encrypt-with-Hash construction (`CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Defs`):

1. **Unconditional `T = 0` bound**: `q * P * mu / |Salt|` (`P * mu / |Salt|` for `q = 1`).
2. **General `(P, T)` real-vs-rand reduction step**:
   `q * P * mu / |Salt| + q * T * mu + Adv(basePkeMultiIndCpaGame E (ewhHitAdv ...) false, true)`.
3. **Multi-message distinct-tuple `PRIV-CDA` and single-message `PRIV1-CDA` bounds**:
   `2 * (q * P * mu / |Salt| + q * T * mu) + 3 * epsPke`.

**Scope disclosure (tracking issue #25914):** The conditional `*_of_pke_le` theorems assume an
upper bound `epsPke` directly on `basePkeMultiIndCpaGame` instantiated with the proof-built
reductions `ewhHitAdv` and `ewhFwdAdv` (which sample the full oracle table `H` from `O.toPMF` and
pass it to an unbounded online program `B`), without an adversary efficiency class or reduction
efficiency certificate. Standalone computational `IND-CPA` -> `PRIV-CDA` security remains open.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDetPKE.ewhHitAdv`: explicit query-hit `IND-CPA` reduction.
* `Cslib.Crypto.AIROM.SaltedDetPKE.ewhFwdAdv`: explicit forwarding `IND-CPA` reduction.

## Main results

* `Cslib.Crypto.AIROM.SaltedDetPKE.bfrom_saltedEwH_real_rand_zero_le`,
  `bfrom_saltedEwH_priv1_real_rand_zero_le`: unconditional `T = 0` `BF-ROM` bounds.
* `Cslib.Crypto.AIROM.SaltedDetPKE.bfrom_saltedEwH_real_rand_le`,
  `bfrom_saltedEwH_real_rand_le_of_pke_le`: general `(P, T)`-`BF-ROM` real-vs-rand bounds.
* `Cslib.Crypto.AIROM.SaltedDetPKE.bfrom_saltedEwH_priv_le`,
  `bfrom_saltedEwH_priv_le_of_pke_le`: multi-message distinct-tuple `(P, T)`-`BF-ROM` `PRIV-CDA`.
* `Cslib.Crypto.AIROM.SaltedDetPKE.bfrom_saltedEwH_priv1_real_rand_le_of_pke_le`,
  `bfrom_saltedEwH_priv1_le_of_pke_le`: single-message `PRIV1-CDA` corollaries.
-/

namespace Cslib.Crypto.AIROM.SaltedDetPKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Explicit Underlying-PKE Reductions -/

/-- Query-hit reduction against the underlying `q`-message randomized PKE `IND-CPA` game: samples
`a`, `O.toPMF`, and two independent message tuples `ms, ms' <- msgSamp`, sends `(ms, ms')`, and
accepts iff running `B` on the returned ciphertexts queries some `(a, pk, ms i)`. -/
public noncomputable def ewhHitAdv
    {Salt PK M R C : Type} {q P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype PK] [DecidableEq PK]
    [Fintype M] [DecidableEq M]
    [Fintype R] [Nonempty R]
    (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (msgSamp : ProbComp (Fin q → M))
    (B : SaltedEwHOnline Salt PK M R C q) :
    BasePkeMultiIndCpaAdv PK M C (Salt × PK × (Fin q → M) × (EwHDomain Salt PK M → R)) q where
  choose pk := do
    let a ← PMF.uniformOfFintype Salt
    let ms ← ProbComp.eval msgSamp
    let ms' ← ProbComp.eval msgSamp
    let H ← O.toPMF
    pure ⟨ms, ms', (a, pk, ms, H)⟩
  guess st cts :=
    let (a, pk, ms, H) := st
    let pred (x : EwHDomain Salt PK M) : Bool := decide (∃ i : Fin q, x = (a, pk, ms i))
    (runWith (OracleComp.latchHandler (fun x => PMF.pure (H x)) (fun x _ => pred x))
      (B ⟨a, pk, cts⟩) false).map Prod.snd

/-- Forwarding reduction against the underlying `q`-message randomized PKE `IND-CPA` game:
simulates `saltedEwHRandExp` on the challenge ciphertexts returned by the challenger. -/
public noncomputable def ewhFwdAdv
    {Salt PK M R C : Type} {q P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype PK] [DecidableEq PK]
    [Fintype M] [DecidableEq M]
    [Fintype R] [Nonempty R]
    (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (msgSamp₀ msgSamp₁ : ProbComp (Fin q → M))
    (B : SaltedEwHOnline Salt PK M R C q) :
    BasePkeMultiIndCpaAdv PK M C (Salt × PK × (EwHDomain Salt PK M → R)) q where
  choose pk := do
    let a ← PMF.uniformOfFintype Salt
    let ms₀ ← ProbComp.eval msgSamp₀
    let ms₁ ← ProbComp.eval msgSamp₁
    let H ← O.toPMF
    pure ⟨ms₀, ms₁, (a, pk, H)⟩
  guess st cts :=
    let (a, pk, H) := st
    ProbComp.eval ((B ⟨a, pk, cts⟩).run fun x => pure (H x))

/-! ### Key-Conditioned Decomposition Helpers -/

section Helpers

variable {Salt PK SK M R C : Type} {q P T : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK]
  [Fintype M] [DecidableEq M]
  [Fintype R] [Nonempty R]

private noncomputable def realKeyGame (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M))
    (B : SaltedEwHOnline Salt PK M R C q) (pk : PK) : Game :=
  (PMF.uniformOfFintype Salt).bind fun a =>
    (ProbComp.eval msgSamp).bind fun ms =>
      O.toPMF.bind fun H =>
        ProbComp.eval ((B ⟨a, pk, fun i => E.enc pk (ms i) (H (a, pk, ms i))⟩).run
          fun x => pure (H x))

private noncomputable def randKeyGame (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M))
    (B : SaltedEwHOnline Salt PK M R C q) (pk : PK) : Game :=
  (PMF.uniformOfFintype Salt).bind fun a =>
    (ProbComp.eval msgSamp).bind fun ms =>
      O.toPMF.bind fun H =>
        (PMF.uniformOfFintype (Fin q → R)).bind fun rs =>
          ProbComp.eval ((B ⟨a, pk, fun i => E.enc pk (ms i) (rs i)⟩).run fun x => pure (H x))

private noncomputable def hitKeyGame (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M))
    (B : SaltedEwHOnline Salt PK M R C q) (pk : PK) (side : Bool) : Game :=
  (PMF.uniformOfFintype Salt).bind fun a =>
    (ProbComp.eval msgSamp).bind fun ms =>
      (ProbComp.eval msgSamp).bind fun ms' =>
        O.toPMF.bind fun H =>
          (PMF.uniformOfFintype (Fin q → R)).bind fun rs =>
            let target := if side then ms' else ms
            let pred (x : EwHDomain Salt PK M) : Bool := decide (∃ i : Fin q, x = (a, pk, ms i))
            (runWith (OracleComp.latchHandler (fun x => PMF.pure (H x)) (fun x _ => pred x))
              (B ⟨a, pk, fun i => E.enc pk (target i) (rs i)⟩) false).map Prod.snd

private theorem bfrom_real_eq_bind_key (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M))
    (B : SaltedEwHOnline Salt PK M R C q) :
    bfromGame O (saltedEwHPrivExp E msgSamp) B =
      (ProbComp.eval E.gen).bind fun keys => realKeyGame O E msgSamp B keys.1 := by
  unfold bfromGame evalAgainstOracle saltedEwHPrivExp realKeyGame
  simp only [run_bind, run_sample, run_queryVec, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  conv_lhs => arg 2; ext H; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun _ => ?_)
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)

private theorem bfrom_rand_eq_bind_key (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M))
    (B : SaltedEwHOnline Salt PK M R C q) :
    bfromGame O (saltedEwHRandExp E msgSamp) B =
      (ProbComp.eval E.gen).bind fun keys => randKeyGame O E msgSamp B keys.1 := by
  unfold bfromGame evalAgainstOracle saltedEwHRandExp randKeyGame
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  conv_lhs => arg 2; ext H; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun _ => ?_)
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)

private theorem hitAdv_eq_bind_key (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M))
    (B : SaltedEwHOnline Salt PK M R C q) (side : Bool) :
    basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp B) side =
      (ProbComp.eval E.gen).bind fun keys => hitKeyGame O E msgSamp B keys.1 side := by
  unfold basePkeMultiIndCpaGame ewhHitAdv hitKeyGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]

omit [Nonempty Salt] in
private theorem abs_real_rand_pt_le (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (a : Salt) (pk : PK) (ms : Fin q → M)
    (hms : Function.Injective ms) (B : SaltedEwHOnline Salt PK M R C q) :
    |Pr[O.toPMF.bind fun H =>
        ProbComp.eval ((B ⟨a, pk, fun i => E.enc pk (ms i) (H (a, pk, ms i))⟩).run
          fun x => pure (H x))] -
      Pr[O.toPMF.bind fun H =>
        (PMF.uniformOfFintype (Fin q → R)).bind fun rs =>
          ProbComp.eval ((B ⟨a, pk, fun i => E.enc pk (ms i) (rs i)⟩).run
            fun x => pure (H x))]| ≤
    (if ∃ i : Fin q, (a, pk, ms i) ∈ O.fixed then (1 : ℝ) else 0) +
      ∑ H : EwHDomain Salt PK M → R, (O.toPMF H).toReal *
        ∑ rs : Fin q → R, (PMF.uniformOfFintype (Fin q → R) rs).toReal *
          predHitProb H (fun x => decide (∃ i : Fin q, x = (a, pk, ms i)))
            (B ⟨a, pk, fun i => E.enc pk (ms i) (rs i)⟩) := by
  by_cases hfix : ∃ i : Fin q, (a, pk, ms i) ∈ O.fixed
  · rw [ite_eq_left hfix]
    have h1 : |Pr[O.toPMF.bind fun H =>
        ProbComp.eval ((B ⟨a, pk, fun i => E.enc pk (ms i) (H (a, pk, ms i))⟩).run
          fun x => pure (H x))] -
      Pr[O.toPMF.bind fun H =>
        (PMF.uniformOfFintype (Fin q → R)).bind fun rs =>
          ProbComp.eval ((B ⟨a, pk, fun i => E.enc pk (ms i) (rs i)⟩).run
            fun x => pure (H x))]| ≤ 1 := by
      simpa only [Game.coe_advantage, Game.coe_succProbability] using
        NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)
    have hnn : 0 ≤ ∑ H : EwHDomain Salt PK M → R, (O.toPMF H).toReal *
        ∑ rs : Fin q → R, (PMF.uniformOfFintype (Fin q → R) rs).toReal *
          predHitProb H (fun x => decide (∃ i : Fin q, x = (a, pk, ms i)))
            (B ⟨a, pk, fun i => E.enc pk (ms i) (rs i)⟩) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
        Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    linarith
  · push Not at hfix
    rw [ite_eq_right (by push Not; exact hfix), zero_add]
    have hrep :
        (O.toPMF.bind fun H =>
          ProbComp.eval ((B ⟨a, pk, fun i => E.enc pk (ms i) (H (a, pk, ms i))⟩).run
            fun x => pure (H x))) =
        O.toPMF.bind fun H0 =>
          (PMF.uniformOfFintype (Fin q → R)).bind fun rs =>
            ProbComp.eval ((B ⟨a, pk, fun i => E.enc pk (ms i) (rs i)⟩).run
              fun x => pure (updateMany H0 (fun i => (a, pk, ms i)) rs x)) := by
      conv_lhs => rw [← toPMF_bind_updateMany_uniform O (fun i => (a, pk, ms i)) hfix]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun H0 => congrArg (PMF.bind _) (funext fun rs => ?_))
      have hxs_inj : Function.Injective (fun i => (a, pk, ms i)) :=
        fun _ _ h => hms (by simpa using h)
      simp only [updateMany_apply_self H0 hxs_inj rs]
    rw [hrep]
    simp only [Probability.PMF.bind_apply_toReal, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H0 _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun rs _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact abs_run_agree_sub_le
      (updateMany H0 (fun i => (a, pk, ms i)) rs) H0
      (fun x => decide (∃ i : Fin q, x = (a, pk, ms i)))
      (fun x hx => updateMany_apply_of_ne H0 _ rs fun i heq => by simp [heq] at hx)
      (B ⟨a, pk, fun i => E.enc pk (ms i) (rs i)⟩)

private theorem real_rand_key_le (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M)) {mu : ℝ}
    (huniq : IsDistinctTupleSampler msgSamp) (hmax : HasMaxMarginalProb msgSamp mu)
    (B : SaltedEwHOnline Salt PK M R C q) (pk : PK) :
    (Game.advantage (realKeyGame O E msgSamp B pk) (randKeyGame O E msgSamp B pk) : ℝ) ≤
      (q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) +
        (Game.succProbability (hitKeyGame O E msgSamp B pk false) : ℝ) := by
  let hitTerm (a : Salt) (ms : Fin q → M) : ℝ :=
    ∑ H : EwHDomain Salt PK M → R, (O.toPMF H).toReal * ∑ rs : Fin q → R,
      (Fintype.card (Fin q → R) : ℝ)⁻¹ *
        predHitProb H (fun x => decide (∃ i : Fin q, x = (a, pk, ms i)))
          (B ⟨a, pk, fun i => E.enc pk (ms i) (rs i)⟩)
  have hhit : (Game.succProbability (hitKeyGame O E msgSamp B pk false) : ℝ) =
      ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
        ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal * hitTerm a ms := by
    rw [Game.coe_succProbability, hitKeyGame]
    simp only [Bool.false_eq_true, ↓reduceIte, Probability.PMF.bind_apply_toReal,
      Probability.PMF.uniformOfFintype_apply_toReal]
    simp_rw [← predHitProb_eq_map_snd]
    exact Finset.sum_congr rfl fun _ _ => congrArg _ <| Finset.sum_congr rfl fun _ _ =>
      congrArg _ <| Probability.PMF.sum_toReal_mul_const (ProbComp.eval msgSamp) _
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hhit]
  simp only [realKeyGame, randKeyGame, Probability.PMF.bind_apply_toReal,
    Probability.PMF.uniformOfFintype_apply_toReal]
  calc _ ≤ ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
          ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
            ((if ∃ i : Fin q, (a, pk, ms i) ∈ O.fixed then (1 : ℝ) else 0) + hitTerm a ms) := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
        refine mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ms _ => ?_)) (by positivity)
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        by_cases hms : ms ∈ (ProbComp.eval msgSamp).support
        · have hpt := abs_real_rand_pt_le O E a pk ms (huniq ms hms) B
          simp only [Probability.PMF.bind_apply_toReal,
            Probability.PMF.uniformOfFintype_apply_toReal] at hpt
          exact mul_le_mul_of_nonneg_left hpt ENNReal.toReal_nonneg
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hms]
    _ = (∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
          ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
            (if ∃ i : Fin q, (a, pk, ms i) ∈ O.fixed then (1 : ℝ) else 0)) +
        ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
          ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal * hitTerm a ms := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by
          rw [← mul_add, ← Finset.sum_add_distrib]
          exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_add _ _ _)
    _ ≤ _ := add_le_add (fixed_hit_mass_le O pk msgSamp hmax) le_rfl

omit [Fintype M] [DecidableEq M] in
private theorem mul_mu_nonneg (msgSamp : ProbComp (Fin q → M)) {mu c : ℝ} (hc : 0 ≤ c)
    (hmax : HasMaxMarginalProb msgSamp mu) : 0 ≤ (q : ℝ) * c * mu := by
  by_cases hq : q = 0
  · simp [hq]
  · obtain ⟨ms, _⟩ := (ProbComp.eval msgSamp).support_nonempty
    have hm : 0 ≤ mu := ENNReal.toReal_nonneg.trans
      (hmax ⟨0, Nat.pos_of_ne_zero hq⟩ (ms ⟨0, Nat.pos_of_ne_zero hq⟩))
    positivity

private theorem hit_key_true_le (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M)) {mu : ℝ}
    (hmax : HasMaxMarginalProb msgSamp mu)
    {B : SaltedEwHOnline Salt PK M R C q} (hB : ∀ ch, (B ch).IsQueryBounded T) (pk : PK) :
    (Game.succProbability (hitKeyGame O E msgSamp B pk true) : ℝ) ≤
      (q : ℝ) * (T : ℝ) * mu := by
  have hreord : hitKeyGame O E msgSamp B pk true =
      (PMF.uniformOfFintype Salt).bind fun a =>
        (ProbComp.eval msgSamp).bind fun ms' =>
          O.toPMF.bind fun H =>
            (PMF.uniformOfFintype (Fin q → R)).bind fun rs =>
              (ProbComp.eval msgSamp).bind fun ms =>
                let pred (x : EwHDomain Salt PK M) : Bool := decide (∃ i : Fin q, x = (a, pk, ms i))
                (runWith (OracleComp.latchHandler (fun x => PMF.pure (H x)) (fun x _ => pred x))
                  (B ⟨a, pk, fun i => E.enc pk (ms' i) (rs i)⟩) false).map Prod.snd := by
    unfold hitKeyGame
    simp only [↓reduceIte]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    rw [PMF.bind_comm]
    exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)
  rw [hreord, Game.coe_succProbability]
  have hmu_nn : 0 ≤ (q : ℝ) * (T : ℝ) * mu := mul_mu_nonneg msgSamp (Nat.cast_nonneg T) hmax
  have hpt (a : Salt) (ms' : Fin q → M) (H : EwHDomain Salt PK M → R) (rs : Fin q → R) :
      ((ProbComp.eval msgSamp).bind fun ms =>
        let pred (x : EwHDomain Salt PK M) : Bool := decide (∃ i : Fin q, x = (a, pk, ms i))
        (runWith (OracleComp.latchHandler (fun x => PMF.pure (H x)) (fun x _ => pred x))
          (B ⟨a, pk, fun i => E.enc pk (ms' i) (rs i)⟩) false).map Prod.snd) true ≤
      ((Real.toNNReal ((q : ℝ) * (T : ℝ) * mu) : ℝ≥0) : ENNReal) := by
    rw [← Game.succProbability_le_iff_apply_true_le]
    refine NNReal.coe_le_coe.mp ?_
    rw [Game.coe_succProbability, Probability.PMF.bind_apply_toReal, Real.coe_toNNReal _ hmu_nn]
    simpa only [← predHitProb_eq_map_snd] using avg_dummy_hit_le H a pk msgSamp hmax (hB _)
  have hbd :
      ((PMF.uniformOfFintype Salt).bind fun a =>
        (ProbComp.eval msgSamp).bind fun ms' =>
          O.toPMF.bind fun H =>
            (PMF.uniformOfFintype (Fin q → R)).bind fun rs =>
              (ProbComp.eval msgSamp).bind fun ms =>
                let pred (x : EwHDomain Salt PK M) : Bool := decide (∃ i : Fin q, x = (a, pk, ms i))
                (runWith (OracleComp.latchHandler (fun x => PMF.pure (H x)) (fun x _ => pred x))
                  (B ⟨a, pk, fun i => E.enc pk (ms' i) (rs i)⟩) false).map Prod.snd) true ≤
      ((Real.toNNReal ((q : ℝ) * (T : ℝ) * mu) : ℝ≥0) : ENNReal) :=
    Probability.PMF.bind_apply_le_on_support _ fun a _ =>
      Probability.PMF.bind_apply_le_on_support _ fun ms' _ =>
        Probability.PMF.bind_apply_le_on_support _ fun H _ =>
          Probability.PMF.bind_apply_le_on_support _ fun rs _ => hpt a ms' H rs
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top hbd).trans_eq
    (by rw [ENNReal.coe_toReal, Real.coe_toNNReal _ hmu_nn])

private theorem bfrom_real_rand_diff_le (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M)) {mu : ℝ}
    (huniq : IsDistinctTupleSampler msgSamp) (hmax : HasMaxMarginalProb msgSamp mu)
    (B : SaltedEwHOnline Salt PK M R C q) :
    (Game.advantage (bfromGame O (saltedEwHPrivExp E msgSamp) B)
      (bfromGame O (saltedEwHRandExp E msgSamp) B) : ℝ) ≤
      (q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) +
        (Game.succProbability (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp B) false) : ℝ) := by
  have hmu_nn : 0 ≤ (q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) :=
    div_nonneg (mul_mu_nonneg msgSamp (Nat.cast_nonneg P) hmax) (Nat.cast_nonneg _)
  let c : ℝ≥0 := Real.toNNReal ((q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ))
  have hc : (c : ℝ) = (q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) :=
    Real.coe_toNNReal _ hmu_nn
  rw [bfrom_real_eq_bind_key, bfrom_rand_eq_bind_key, hitAdv_eq_bind_key]
  have hsucc_enn (g : Game) : (Game.succProbability g : ENNReal) = g true :=
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)
  have hbind : Game.advantage
      ((ProbComp.eval E.gen).bind fun keys => realKeyGame O E msgSamp B keys.1)
      ((ProbComp.eval E.gen).bind fun keys => randKeyGame O E msgSamp B keys.1) ≤
      c + Game.succProbability
        ((ProbComp.eval E.gen).bind fun keys => hitKeyGame O E msgSamp B keys.1 false) := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_add, hsucc_enn, PMF.bind_apply]
    simpa only [one_mul, hsucc_enn] using
      Game.coe_advantage_bind_le_affine_tsum (ProbComp.eval E.gen)
        (fun keys => realKeyGame O E msgSamp B keys.1)
        (fun keys => randKeyGame O E msgSamp B keys.1)
        (b := (c : ENNReal)) (c := 1)
        (err := fun keys => hitKeyGame O E msgSamp B keys.1 false true) fun keys _ => by
          rw [one_mul, ← hsucc_enn, ← ENNReal.coe_add, ENNReal.coe_le_coe]
          exact NNReal.coe_le_coe.mp (by
            simpa [hc] using real_rand_key_le O E msgSamp huniq hmax B keys.1)
  simpa [hc] using NNReal.coe_le_coe.mpr hbind

end Helpers

/-! ### `BF-ROM` Security Theorems -/

section BFROMTheorems

variable {Salt PK SK M R C : Type} {q P T : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK]
  [Fintype M] [DecidableEq M]
  [Fintype R] [Nonempty R]

/-- **Unconditional `T = 0` `BF-ROM` Real-vs-Rand Bound.** Against any `P`-bit-fixing oracle `O`,
every zero-RO-query algorithm distinguishes real `q`-message salted `EwH` from independent
randomized encryption with advantage at most `q * P * mu / |Salt|`. -/
public theorem bfrom_saltedEwH_real_rand_zero_le
    (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M)) {mu : ℝ}
    (huniq : IsDistinctTupleSampler msgSamp) (hmax : HasMaxMarginalProb msgSamp mu)
    {B : SaltedEwHOnline Salt PK M R C q} (hB : ∀ ch, (B ch).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (saltedEwHPrivExp E msgSamp) B)
      (bfromGame O (saltedEwHRandExp E msgSamp) B) : ℝ) ≤
      (q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) := by
  have hzero :
      Game.succProbability (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp B) false) = 0 := by
    rw [hitAdv_eq_bind_key]
    refine le_antisymm ?_ zero_le
    rw [Game.succProbability_le_iff_apply_true_le, ENNReal.coe_zero, nonpos_iff_eq_zero,
      PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun keys => mul_eq_zero_of_right _ ?_
    rw [hitKeyGame]
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun a => mul_eq_zero_of_right _ <|
      tsum_eq_zero_iff.mpr fun ms => mul_eq_zero_of_right _ <|
        tsum_eq_zero_iff.mpr fun _ => mul_eq_zero_of_right _ <|
          tsum_eq_zero_iff.mpr fun H => mul_eq_zero_of_right _ <|
            tsum_eq_zero_iff.mpr fun rs => mul_eq_zero_of_right _ ?_
    rw [PMF.apply_eq_zero_iff]
    intro hmem
    obtain ⟨_, hz, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    have hsnd := snd_eq_of_mem_support_runWith_zero
      (OracleComp.latchHandler (fun x => PMF.pure (H x))
        (fun x _ => decide (∃ i : Fin q, x = (a, keys.1, ms i))))
      (hB ⟨a, keys.1, fun i => E.enc keys.1 (ms i) (rs i)⟩) false hz
    exact Bool.false_ne_true (hsnd.symm.trans heq)
  simpa [hzero] using bfrom_real_rand_diff_le O E msgSamp huniq hmax B

/-- **Unconditional `T = 0` `BF-ROM` `PRIV1-CDA` Real-vs-Rand Bound.** -/
public theorem bfrom_saltedEwH_priv1_real_rand_zero_le
    (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp M) {mu : ℝ}
    (hmax : ∀ m : M, (ProbComp.eval msgSamp m).toReal ≤ mu)
    {B : SaltedEwH1Online Salt PK M R C} (hB : ∀ ch, (B ch).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (saltedEwHPriv1Exp E msgSamp) B)
      (bfromGame O (saltedEwHRand1Exp E msgSamp) B) : ℝ) ≤
      (P : ℝ) * mu / (Fintype.card Salt : ℝ) := by
  change (Game.advantage (bfromGame O (saltedEwHPrivExp E (lift1Msg msgSamp)) (lift1Online B))
      (bfromGame O (saltedEwHRandExp E (lift1Msg msgSamp)) (lift1Online B)) : ℝ) ≤ _
  simpa using bfrom_saltedEwH_real_rand_zero_le O E (lift1Msg msgSamp)
    (isDistinctTupleSampler_fin_one _) (hasMaxMarginalProb_of_maxProb msgSamp hmax)
    (B := lift1Online B) fun ch => hB ⟨ch.salt, ch.pk, ch.cts 0⟩

/-- **Concrete `(P, T)`-`BF-ROM` Real-vs-Rand Reduction Step.** Bounds the distinguishing
advantage between real `q`-message salted `EwH` and idealized randomized encryption by
`q * P * mu / |Salt| + q * T * mu` plus the `IND-CPA` advantage of `ewhHitAdv`. -/
public theorem bfrom_saltedEwH_real_rand_le
    (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M)) {mu : ℝ}
    (huniq : IsDistinctTupleSampler msgSamp) (hmax : HasMaxMarginalProb msgSamp mu)
    {B : SaltedEwHOnline Salt PK M R C q} (hB : ∀ ch, (B ch).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedEwHPrivExp E msgSamp) B)
      (bfromGame O (saltedEwHRandExp E msgSamp) B) : ℝ) ≤
      (q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) +
        (q : ℝ) * (T : ℝ) * mu +
        (Game.advantage (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp B) false)
          (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp B) true) : ℝ) := by
  have hmu_nn : 0 ≤ (q : ℝ) * (T : ℝ) * mu := mul_mu_nonneg msgSamp (Nat.cast_nonneg T) hmax
  have ht : (Game.succProbability (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp B) true) : ℝ) ≤
      (q : ℝ) * (T : ℝ) * mu := by
    rw [hitAdv_eq_bind_key]
    have hle : Game.succProbability
        ((ProbComp.eval E.gen).bind fun keys => hitKeyGame O E msgSamp B keys.1 true) ≤
        Real.toNNReal ((q : ℝ) * (T : ℝ) * mu) := by
      rw [Game.succProbability_le_iff_apply_true_le]
      exact Probability.PMF.bind_apply_le_on_support (ProbComp.eval E.gen) fun keys _ => by
        rw [← Game.succProbability_le_iff_apply_true_le]
        exact NNReal.coe_le_coe.mp (by
          simpa [Real.coe_toNNReal _ hmu_nn] using hit_key_true_le O E msgSamp hmax hB keys.1)
    exact (NNReal.coe_le_coe.mpr hle).trans_eq (Real.coe_toNNReal _ hmu_nn)
  have hd := bfrom_real_rand_diff_le O E msgSamp huniq hmax B
  have hdiff := le_abs_self
    ((Game.succProbability (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp B) false) : ℝ) -
      (Game.succProbability (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp B) true) : ℝ))
  rw [← Game.coe_advantage] at hdiff
  linarith

/-- Conditional `(P, T)`-`BF-ROM` real-vs-rand bound assuming `epsPke` on `ewhHitAdv`
(tracking issue #25914; no adversary efficiency class or reduction efficiency certificate). -/
public theorem bfrom_saltedEwH_real_rand_le_of_pke_le
    (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M)) {mu epsPke : ℝ}
    (huniq : IsDistinctTupleSampler msgSamp) (hmax : HasMaxMarginalProb msgSamp mu)
    {B : SaltedEwHOnline Salt PK M R C q} (hB : ∀ ch, (B ch).IsQueryBounded T)
    (hPke : (Game.advantage (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp B) false)
      (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp B) true) : ℝ) ≤ epsPke) :
    (Game.advantage (bfromGame O (saltedEwHPrivExp E msgSamp) B)
      (bfromGame O (saltedEwHRandExp E msgSamp) B) : ℝ) ≤
      (q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) + (q : ℝ) * (T : ℝ) * mu + epsPke :=
  (bfrom_saltedEwH_real_rand_le O E msgSamp huniq hmax hB).trans (add_le_add_right hPke _)

private theorem bfrom_rand_eq_fwdAdv_side
    (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp₀ msgSamp₁ : ProbComp (Fin q → M))
    (B : SaltedEwHOnline Salt PK M R C q) (side : Bool) :
    bfromGame O (saltedEwHRandExp E (if side then msgSamp₁ else msgSamp₀)) B =
      basePkeMultiIndCpaGame E (ewhFwdAdv O msgSamp₀ msgSamp₁ B) side := by
  rw [bfrom_rand_eq_bind_key]
  unfold randKeyGame basePkeMultiIndCpaGame ewhFwdAdv
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ => ?_))
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine congrArg (PMF.bind _) (funext fun ms₀ => ?_)
    conv_rhs => rw [PMF.bind_const]
  · simp only [↓reduceIte]
    conv_rhs => rw [PMF.bind_const]

/-- **Concrete `(P, T)`-`BF-ROM` Multi-Message `PRIV-CDA` Reduction Step.** Combines two
real-vs-rand hops with one forwarding hop through `basePkeMultiIndCpaGame`. -/
public theorem bfrom_saltedEwH_priv_le
    (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp₀ msgSamp₁ : ProbComp (Fin q → M)) {mu : ℝ}
    (huniq₀ : IsDistinctTupleSampler msgSamp₀) (huniq₁ : IsDistinctTupleSampler msgSamp₁)
    (hmax₀ : HasMaxMarginalProb msgSamp₀ mu) (hmax₁ : HasMaxMarginalProb msgSamp₁ mu)
    {B : SaltedEwHOnline Salt PK M R C q} (hB : ∀ ch, (B ch).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedEwHPrivExp E msgSamp₀) B)
      (bfromGame O (saltedEwHPrivExp E msgSamp₁) B) : ℝ) ≤
      2 * ((q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) + (q : ℝ) * (T : ℝ) * mu) +
        (Game.advantage (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp₀ B) false)
          (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp₀ B) true) : ℝ) +
        (Game.advantage (basePkeMultiIndCpaGame E (ewhFwdAdv O msgSamp₀ msgSamp₁ B) false)
          (basePkeMultiIndCpaGame E (ewhFwdAdv O msgSamp₀ msgSamp₁ B) true) : ℝ) +
        (Game.advantage (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp₁ B) false)
          (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp₁ B) true) : ℝ) := by
  have htri₁ := Game.advantage_triangle
    (bfromGame O (saltedEwHPrivExp E msgSamp₀) B)
    (bfromGame O (saltedEwHRandExp E msgSamp₀) B)
    (bfromGame O (saltedEwHPrivExp E msgSamp₁) B)
  have htri₂ := Game.advantage_triangle
    (bfromGame O (saltedEwHRandExp E msgSamp₀) B)
    (bfromGame O (saltedEwHRandExp E msgSamp₁) B)
    (bfromGame O (saltedEwHPrivExp E msgSamp₁) B)
  have hf0 : bfromGame O (saltedEwHRandExp E msgSamp₀) B =
      basePkeMultiIndCpaGame E (ewhFwdAdv O msgSamp₀ msgSamp₁ B) false := by
    simpa using bfrom_rand_eq_fwdAdv_side O E msgSamp₀ msgSamp₁ B false
  have hf1 : bfromGame O (saltedEwHRandExp E msgSamp₁) B =
      basePkeMultiIndCpaGame E (ewhFwdAdv O msgSamp₀ msgSamp₁ B) true := by
    simpa using bfrom_rand_eq_fwdAdv_side O E msgSamp₀ msgSamp₁ B true
  have h0 := bfrom_saltedEwH_real_rand_le O E msgSamp₀ huniq₀ hmax₀ hB
  have h1 := bfrom_saltedEwH_real_rand_le O E msgSamp₁ huniq₁ hmax₁ hB
  have htri_r :
      (Game.advantage (bfromGame O (saltedEwHPrivExp E msgSamp₀) B)
        (bfromGame O (saltedEwHPrivExp E msgSamp₁) B) : ℝ) ≤
      (Game.advantage (bfromGame O (saltedEwHPrivExp E msgSamp₀) B)
        (bfromGame O (saltedEwHRandExp E msgSamp₀) B) : ℝ) +
      (Game.advantage (bfromGame O (saltedEwHRandExp E msgSamp₀) B)
        (bfromGame O (saltedEwHRandExp E msgSamp₁) B) : ℝ) +
      (Game.advantage (bfromGame O (saltedEwHPrivExp E msgSamp₁) B)
        (bfromGame O (saltedEwHRandExp E msgSamp₁) B) : ℝ) := by
    have h := NNReal.coe_le_coe.mpr (htri₁.trans (add_le_add_right
      (htri₂.trans_eq (congrArg _ (Game.advantage_comm _ _))) _))
    rw [NNReal.coe_add, NNReal.coe_add] at h
    linarith
  rw [hf0, hf1] at htri_r
  rw [hf0] at h0
  rw [hf1] at h1
  linarith

/-- Conditional `(P, T)`-`BF-ROM` multi-message `PRIV-CDA` bound assuming `epsPke` on each of the
three `basePkeMultiIndCpaGame` reductions (tracking issue #25914; no adversary efficiency class or
reduction efficiency certificate). -/
public theorem bfrom_saltedEwH_priv_le_of_pke_le
    (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp₀ msgSamp₁ : ProbComp (Fin q → M)) {mu epsPke : ℝ}
    (huniq₀ : IsDistinctTupleSampler msgSamp₀) (huniq₁ : IsDistinctTupleSampler msgSamp₁)
    (hmax₀ : HasMaxMarginalProb msgSamp₀ mu) (hmax₁ : HasMaxMarginalProb msgSamp₁ mu)
    {B : SaltedEwHOnline Salt PK M R C q} (hB : ∀ ch, (B ch).IsQueryBounded T)
    (hHit₀ : (Game.advantage (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp₀ B) false)
      (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp₀ B) true) : ℝ) ≤ epsPke)
    (hFwd : (Game.advantage (basePkeMultiIndCpaGame E (ewhFwdAdv O msgSamp₀ msgSamp₁ B) false)
      (basePkeMultiIndCpaGame E (ewhFwdAdv O msgSamp₀ msgSamp₁ B) true) : ℝ) ≤ epsPke)
    (hHit₁ : (Game.advantage (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp₁ B) false)
      (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp₁ B) true) : ℝ) ≤ epsPke) :
    (Game.advantage (bfromGame O (saltedEwHPrivExp E msgSamp₀) B)
      (bfromGame O (saltedEwHPrivExp E msgSamp₁) B) : ℝ) ≤
      2 * ((q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) + (q : ℝ) * (T : ℝ) * mu) +
        3 * epsPke := by
  linarith [bfrom_saltedEwH_priv_le O E msgSamp₀ msgSamp₁ huniq₀ huniq₁ hmax₀ hmax₁ hB]

/-- Conditional `(P, T)`-`BF-ROM` `PRIV1-CDA` real-vs-rand bound (`q = 1` corollary; tracking
issue #25914). -/
public theorem bfrom_saltedEwH_priv1_real_rand_le_of_pke_le
    (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp M) {mu epsPke : ℝ}
    (hmax : ∀ m : M, (ProbComp.eval msgSamp m).toReal ≤ mu)
    {B : SaltedEwH1Online Salt PK M R C} (hB : ∀ ch, (B ch).IsQueryBounded T)
    (hPke : (Game.advantage (basePkeIndCpaGame E (ewhHitAdv O (lift1Msg msgSamp) (lift1Online B))
        false)
      (basePkeIndCpaGame E (ewhHitAdv O (lift1Msg msgSamp) (lift1Online B)) true) : ℝ) ≤ epsPke) :
    (Game.advantage (bfromGame O (saltedEwHPriv1Exp E msgSamp) B)
      (bfromGame O (saltedEwHRand1Exp E msgSamp) B) : ℝ) ≤
      (P : ℝ) * mu / (Fintype.card Salt : ℝ) + (T : ℝ) * mu + epsPke := by
  change (Game.advantage (bfromGame O (saltedEwHPrivExp E (lift1Msg msgSamp)) (lift1Online B))
      (bfromGame O (saltedEwHRandExp E (lift1Msg msgSamp)) (lift1Online B)) : ℝ) ≤ _
  simpa using bfrom_saltedEwH_real_rand_le_of_pke_le O E (lift1Msg msgSamp)
    (isDistinctTupleSampler_fin_one _) (hasMaxMarginalProb_of_maxProb msgSamp hmax)
    (B := lift1Online B) (fun ch => hB ⟨ch.salt, ch.pk, ch.cts 0⟩) hPke

/-- Conditional `(P, T)`-`BF-ROM` `PRIV1-CDA` left-vs-right bound (`q = 1` corollary; tracking
issue #25914). -/
public theorem bfrom_saltedEwH_priv1_le_of_pke_le
    (O : BitFixingOracle (EwHDomain Salt PK M) R P)
    (E : BasePKE PK SK M R C) (msgSamp₀ msgSamp₁ : ProbComp M) {mu epsPke : ℝ}
    (hmax₀ : ∀ m : M, (ProbComp.eval msgSamp₀ m).toReal ≤ mu)
    (hmax₁ : ∀ m : M, (ProbComp.eval msgSamp₁ m).toReal ≤ mu)
    {B : SaltedEwH1Online Salt PK M R C} (hB : ∀ ch, (B ch).IsQueryBounded T)
    (hHit₀ : (Game.advantage (basePkeIndCpaGame E (ewhHitAdv O (lift1Msg msgSamp₀) (lift1Online B))
        false)
      (basePkeIndCpaGame E (ewhHitAdv O (lift1Msg msgSamp₀) (lift1Online B)) true) : ℝ) ≤ epsPke)
    (hFwd : (Game.advantage (basePkeIndCpaGame E
        (ewhFwdAdv O (lift1Msg msgSamp₀) (lift1Msg msgSamp₁) (lift1Online B)) false)
      (basePkeIndCpaGame E
        (ewhFwdAdv O (lift1Msg msgSamp₀) (lift1Msg msgSamp₁) (lift1Online B)) true) : ℝ) ≤ epsPke)
    (hHit₁ : (Game.advantage (basePkeIndCpaGame E (ewhHitAdv O (lift1Msg msgSamp₁) (lift1Online B))
        false)
      (basePkeIndCpaGame E (ewhHitAdv O (lift1Msg msgSamp₁) (lift1Online B)) true) : ℝ) ≤ epsPke) :
    (Game.advantage (bfromGame O (saltedEwHPriv1Exp E msgSamp₀) B)
      (bfromGame O (saltedEwHPriv1Exp E msgSamp₁) B) : ℝ) ≤
      2 * ((P : ℝ) * mu / (Fintype.card Salt : ℝ) + (T : ℝ) * mu) + 3 * epsPke := by
  change (Game.advantage (bfromGame O (saltedEwHPrivExp E (lift1Msg msgSamp₀)) (lift1Online B))
      (bfromGame O (saltedEwHPrivExp E (lift1Msg msgSamp₁)) (lift1Online B)) : ℝ) ≤ _
  simpa using bfrom_saltedEwH_priv_le_of_pke_le O E (lift1Msg msgSamp₀) (lift1Msg msgSamp₁)
    (isDistinctTupleSampler_fin_one _) (isDistinctTupleSampler_fin_one _)
    (hasMaxMarginalProb_of_maxProb msgSamp₀ hmax₀) (hasMaxMarginalProb_of_maxProb msgSamp₁ hmax₁)
    (B := lift1Online B) (fun ch => hB ⟨ch.salt, ch.pk, ch.cts 0⟩) hHit₀ hFwd hHit₁

end BFROMTheorems

end Cslib.Crypto.AIROM.SaltedDetPKE
