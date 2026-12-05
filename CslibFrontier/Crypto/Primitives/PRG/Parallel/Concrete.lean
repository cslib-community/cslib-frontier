/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.Game
public import CslibFrontier.Crypto.Primitives.PRG.Parallel

import CslibFrontier.Crypto.Primitives.PRG.Deterministic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Concrete security reductions and amplification attacks for parallel PRG composition

This module lifts the finite parallel composition of
`CslibFrontier/Crypto/Primitives/PRG/Parallel.lean` (`G.parallel n`, [BonehShoup2023], §3.4.1)
into `Cslib.Crypto.Game.IndistinguishableWithin` and pairs it with concrete multi-coordinate
sharpness and projection results:

* **`n = 0` boundary**: `parallel_zero_indistinguishableWithin` establishes zero distinguishing
  advantage for `G.parallel 0` against unrestricted adversaries.
* **Concrete hybrid transfer (`#5285`, `#11120`)**:
  `parallel_indistinguishableWithin_of_reduction_le` transfers `(SrcWithin, ε)`-security of a
  generator family `G` into `(Within, n k * ε)`-security of `G.parallel (n k)` via
  `parallelFamilyReduction`, using caller-supplied `Within`, `SrcWithin`, `mapRes`, and
  admissibility transport `hwithin` (no TM running-time certificates are proved here; see
  `CslibFrontier/Crypto/Computational/PseudorandomGenerator/Parallel.lean` for the uniform
  strict-PPT asymptotic theorem).
* **Coordinate projection**: `advantage_parallel_proj_eq` proves that embedding a single-copy test
  into coordinate `0` preserves its exact distinguishing advantage (`(G.parallel n).advantage
  (parallelProjAdv n B) = G.advantage B`).
* **Multi-coordinate conjunction amplification**: `advantage_parallel_allPass_eq` computes the
  exact advantage `|p_r ^ n - p_u ^ n|` of the `n`-fold conjunction distinguisher
  `parallelAllPassAdv n T`, yielding `1 - (1 - δ) ^ n` amplification when `T` always accepts
  real outputs and refuting `Game.IndistinguishableWithin` below `1 - (1 - δ) ^ n`
  (`not_parallel_indistinguishableWithin_of_allPass`).

## Main definitions

* `Cslib.Crypto.PRG.Generator.parallelFamilyRealGame`,
  `Cslib.Crypto.PRG.Generator.parallelFamilyIdealGame`: real and ideal experiments for a family of
  parallel generators.
* `Cslib.Crypto.PRG.Generator.parallelFamilyReduction`: hybrid single-coordinate reduction over a
  generator family.
* `Cslib.Crypto.PRG.Generator.parallelProjAdv`: coordinate-`0` projection distinguisher.
* `Cslib.Crypto.PRG.Generator.parallelAllPassAdv`: `n`-coordinate deterministic conjunction test.

## Main results

* `Cslib.Crypto.PRG.Generator.parallel_zero_indistinguishableWithin`: `n = 0` gives `0` advantage.
* `Cslib.Crypto.PRG.Generator.parallel_indistinguishableWithin_of_reduction_le`: conditional
  concrete hybrid transfer step helper (`adv ≤ n k * ε k (mapRes k r)`).
* `Cslib.Crypto.PRG.Generator.advantage_parallel_proj_eq`: single-copy advantage preservation.
* `Cslib.Crypto.PRG.Generator.advantage_parallel_allPass_eq`,
  `Cslib.Crypto.PRG.Generator.advantage_parallel_allPass_of_support`,
  `Cslib.Crypto.PRG.Generator.not_parallel_indistinguishableWithin_of_allPass`: exact `|p_r ^ n -
  p_u ^ n|` and `1 - (1 - δ) ^ n` amplification formulas and concrete refutation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, v0.6][BonehShoup2023], §3.4.1,
  Theorem 3.2 (pp. 54–59).
-/

public section

namespace Cslib.Crypto.PRG.Generator

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### `n = 0` boundary and concrete hybrid transfer -/

/-- Zero-fold parallel composition outputs on the subsingleton `Fin 0 → Output`, so every
unrestricted adversary has zero distinguishing advantage. -/
theorem parallel_zero_indistinguishableWithin {Seed Output : ℕ → Type*}
    [∀ k, Fintype (Seed k)] [∀ k, Nonempty (Seed k)]
    [∀ k, Fintype (Output k)] [∀ k, Nonempty (Output k)]
    (G : ∀ k, Generator (Seed k) (Output k)) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, Adversary (Fin 0 → Output k)) k => ((G k).parallel 0).realExperiment (A k))
      (fun (A : ∀ k, Adversary (Fin 0 → Output k)) k => Generator.idealExperiment (A k))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro k _ A _
  have hsingle : ∀ p : PMF (Fin 0 → Output k), p = PMF.pure default := fun p => by
    ext y
    rw [Subsingleton.elim y default]
    have ht := p.tsum_coe
    rw [tsum_fintype, Finset.sum_eq_single default
      (fun a _ ha => absurd (Subsingleton.elim a default) ha)
      (fun h => absurd (Finset.mem_univ default) h)] at ht
    simpa [PMF.pure_apply] using ht
  have hdist : ((G k).parallel 0).outputDist = PMF.uniformOfFintype (Fin 0 → Output k) :=
    (hsingle _).trans (hsingle _).symm
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game, Generator.advantage,
    Generator.realExperiment, hdist]
  simp only [Generator.idealExperiment, sub_self, abs_zero, NNReal.coe_zero, le_rfl]

/-- Real experiment family for `(G k).parallel (n k)`. -/
noncomputable def parallelFamilyRealGame {Seed Output : ℕ → Type*}
    [∀ k, Fintype (Seed k)] [∀ k, Nonempty (Seed k)]
    (G : ∀ k, Generator (Seed k) (Output k)) (n : ℕ → ℕ)
    (A : ∀ k, Adversary (Fin (n k) → Output k)) (k : ℕ) : Game :=
  ((G k).parallel (n k)).realExperiment (A k)

/-- Ideal uniform experiment family for `Fin (n k) → Output k`. -/
noncomputable def parallelFamilyIdealGame {Output : ℕ → Type*}
    [∀ k, Fintype (Output k)] [∀ k, Nonempty (Output k)]
    (n : ℕ → ℕ) (A : ∀ k, Adversary (Fin (n k) → Output k)) (k : ℕ) : Game :=
  Generator.idealExperiment (A k)

/-- Single-coordinate hybrid reduction over a generator family `(G k).parallel (n k)`. -/
noncomputable def parallelFamilyReduction {Seed Output : ℕ → Type*}
    [∀ k, Fintype (Seed k)] [∀ k, Nonempty (Seed k)]
    [∀ k, Fintype (Output k)] [∀ k, Nonempty (Output k)]
    (G : ∀ k, Generator (Seed k) (Output k)) (n : ℕ → ℕ) [∀ k, NeZero (n k)]
    (A : ∀ k, Adversary (Fin (n k) → Output k)) (k : ℕ) : Adversary (Output k) :=
  (G k).parallelReduction (n k) (A k)

/-- Conditional concrete hybrid reduction step helper (`#5285`, `#11120`): if each `G k` is
`(SrcWithin, ε)`-indistinguishable and `mapRes` / `hwithin` transports admissibility of `A` to
`parallelFamilyReduction G n A`, then `G.parallel` is `(Within, n k * ε k (mapRes k r))`-secure.
Because `Within` and `SrcWithin` are abstract predicates over `PMF`-kernel adversaries, this helper
records the finite-instance hybrid factor `n k` without certifying TM running times. -/
theorem parallel_indistinguishableWithin_of_reduction_le
    {Seed Output : ℕ → Type*} {Resource SrcResource : Type*}
    [∀ k, Fintype (Seed k)] [∀ k, Nonempty (Seed k)]
    [∀ k, Fintype (Output k)] [∀ k, Nonempty (Output k)]
    (G : ∀ k, Generator (Seed k) (Output k)) (n : ℕ → ℕ) [∀ k, NeZero (n k)]
    (Within : ℕ → Resource → (∀ k, Adversary (Fin (n k) → Output k)) → Prop)
    (SrcWithin : ℕ → SrcResource → (∀ k, Adversary (Output k)) → Prop)
    {ε : ℕ → SrcResource → ℝ≥0}
    (hsrc : Game.IndistinguishableWithin
      (fun (B : ∀ k, Adversary (Output k)) k => (G k).realExperiment (B k))
      (fun (B : ∀ k, Adversary (Output k)) k => Generator.idealExperiment (B k))
      SrcWithin ε)
    (mapRes : ℕ → Resource → SrcResource)
    (hwithin : ∀ k r A, Within k r A → SrcWithin k (mapRes k r) (parallelFamilyReduction G n A)) :
    Game.IndistinguishableWithin
      (parallelFamilyRealGame G n) (parallelFamilyIdealGame n) Within
      (fun k r => (n k : ℝ≥0) * ε k (mapRes k r)) := by
  have hred := hsrc.of_reduction (parallelFamilyReduction G n) mapRes
    (fun k _ => (n k : ℝ≥0)) (fun _ _ => 0) hwithin fun k r A _ => by
      simp only [← Generator.advantage_eq_game, ← NNReal.coe_le_coe, add_zero, NNReal.coe_mul,
        NNReal.coe_natCast]
      exact ((G k).advantage_parallel_eq (n k) (A k)).le
  exact hred.mono (fun _ _ => by simp only [add_zero, le_rfl])

/-! ### Coordinate projection and `n`-fold conjunction amplification -/

/-- Lift a single-copy adversary `B : Adversary Output` to `Fin n → Output` by inspecting
coordinate `0`. -/
noncomputable def parallelProjAdv {Output : Type*} (n : ℕ) [NeZero n]
    (B : Adversary Output) : Adversary (Fin n → Output) :=
  fun y => B (y 0)

/-- Embedding a single-copy test into coordinate `0` of `G.parallel n` preserves its exact
distinguishing advantage. -/
theorem advantage_parallel_proj_eq {Seed Output : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output] (G : Generator Seed Output) (n : ℕ) [NeZero n]
    (B : Adversary Output) :
    (G.parallel n).advantage (parallelProjAdv n B) = G.advantage B := by
  classical
  have hreal : ((G.parallel n).realExperiment (parallelProjAdv n B)) = G.realExperiment B := by
    rw [Generator.realExperiment, outputDist_parallel]
    unfold parallelProjAdv
    rw [show ((PMF.pi fun _ : Fin n => G.outputDist).bind fun y => B (y 0)) =
        ((PMF.pi fun _ : Fin n => G.outputDist).map fun y => y 0).bind B from
          (PMF.bind_map _ _ _).symm,
      PMF.pi_map_eval]
    rfl
  have hideal :
      (Generator.idealExperiment (parallelProjAdv n B)) = Generator.idealExperiment B := by
    rw [Generator.idealExperiment, ← PMF.pi_uniformOfFintype]
    unfold parallelProjAdv
    rw [show ((PMF.pi fun _ : Fin n => PMF.uniformOfFintype Output).bind fun y => B (y 0)) =
        ((PMF.pi fun _ : Fin n => PMF.uniformOfFintype Output).map fun y => y 0).bind B from
          (PMF.bind_map _ _ _).symm,
      PMF.pi_map_eval]
    rfl
  rw [Generator.advantage, Generator.advantage, hreal, hideal]

/-- Deterministic `n`-fold conjunction distinguisher: accepts `y : Fin n → Output` when every
coordinate satisfies `T (y i) = true`. -/
noncomputable def parallelAllPassAdv {Output : Type*} (n : ℕ)
    (T : Output → Bool) : Adversary (Fin n → Output) :=
  fun y => PMF.pure (decide (∀ i : Fin n, T (y i) = true))

private theorem toReal_bind_pure_eq_sum {β : Type*} [Fintype β] (q : PMF β)
    (P : β → Bool) :
    ((q.bind fun x => PMF.pure (P x)) true).toReal =
      ∑ x : β, (q x).toReal * (if P x = true then (1 : ℝ) else 0) := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top q x) (by simp only [PMF.pure_apply]; split_ifs <;> simp))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.toReal_mul, PMF.pure_apply]
  by_cases h : P x = true <;> simp [h]

private theorem prob_pi_all_eq_pow {α : Type*} [Finite α] (n : ℕ) (p : PMF α)
    (T : α → Bool) :
    (((PMF.pi fun _ : Fin n => p).bind
        fun y => PMF.pure (decide (∀ i : Fin n, T (y i) = true))) true).toReal =
      (((p.bind fun x => PMF.pure (T x)) true).toReal) ^ n := by
  let _ := Fintype.ofFinite α
  classical
  have hprod_ind : ∀ y : Fin n → α,
      (if decide (∀ i : Fin n, T (y i) = true) = true then (1 : ℝ) else 0) =
        ∏ i : Fin n, if T (y i) = true then (1 : ℝ) else 0 := fun y => by
    by_cases h : ∀ i : Fin n, T (y i) = true
    · simp [h]
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp h
      have h0 : ∏ i : Fin n, (if T (y i) = true then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      simp [h, h0]
  calc (((PMF.pi fun _ : Fin n => p).bind
        fun y => PMF.pure (decide (∀ i : Fin n, T (y i) = true))) true).toReal
      = ∑ y : Fin n → α, ((PMF.pi fun _ : Fin n => p) y).toReal *
          (if decide (∀ i : Fin n, T (y i) = true) = true then (1 : ℝ) else 0) :=
        toReal_bind_pure_eq_sum _ _
    _ = ∑ y : Fin n → α, ∏ i : Fin n,
          (p (y i)).toReal * (if T (y i) = true then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hprod_ind, PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
    _ = ∏ _i : Fin n, ∑ x : α, (p x).toReal * (if T x = true then (1 : ℝ) else 0) :=
        (Fintype.prod_sum fun (_ : Fin n) (x : α) =>
          (p x).toReal * (if T x = true then (1 : ℝ) else 0)).symm
    _ = (∑ x : α, (p x).toReal * (if T x = true then (1 : ℝ) else 0)) ^ n := by
        rw [Finset.prod_const, Finset.card_fin]
    _ = (((p.bind fun x => PMF.pure (T x)) true).toReal) ^ n := by
        rw [← toReal_bind_pure_eq_sum]

/-- **Exact conjunction advantage for `G.parallel n`**: running a deterministic test `T` on all
`n` coordinates and accepting when all pass achieves exact advantage `|p_r ^ n - p_u ^ n|`, where
`p_r` and `p_u` are the single-copy real and uniform acceptance probabilities of `T`. -/
theorem advantage_parallel_allPass_eq {Seed Output : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output] (G : Generator Seed Output) (n : ℕ) (T : Output → Bool) :
    (G.parallel n).advantage (parallelAllPassAdv n T) =
      |(G.realExperiment (fun x => PMF.pure (T x)) true).toReal ^ n -
        (Generator.idealExperiment (fun x => PMF.pure (T x)) true).toReal ^ n| := by
  classical
  rw [Generator.advantage, Generator.realExperiment, outputDist_parallel, Generator.idealExperiment,
    ← PMF.pi_uniformOfFintype]
  unfold parallelAllPassAdv
  rw [prob_pi_all_eq_pow n G.outputDist T,
    prob_pi_all_eq_pow n (PMF.uniformOfFintype Output) T]
  rfl

/-- **Exact `1 - (1 - δ) ^ n` amplification**: if `T` accepts every output of `G` and accepts a
uniform output with probability `1 - δ`, then `parallelAllPassAdv n T` distinguishes `G.parallel n`
from uniform with exact advantage `1 - (1 - δ) ^ n`. -/
theorem advantage_parallel_allPass_of_support {Seed Output : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output] (G : Generator Seed Output) (n : ℕ) (T : Output → Bool)
    {δ : ℝ} (hreal : ∀ s, T (G s) = true)
    (hideal : (Generator.idealExperiment (fun x => PMF.pure (T x)) true).toReal = 1 - δ)
    (hδ1 : δ ≤ 1) :
    (G.parallel n).advantage (parallelAllPassAdv n T) = 1 - (1 - δ) ^ n := by
  have hr : (G.realExperiment (fun x => PMF.pure (T x)) true).toReal = 1 := by
    rw [Generator.toReal_realExperiment_pure]
    simp [Finset.dens, Finset.filter_true_of_mem fun s _ => hreal s]
  rw [advantage_parallel_allPass_eq, hr, hideal, one_pow]
  have hpow : (1 - δ) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hδ1) (sub_le_self _ (by
    have hnn := hideal ▸ ENNReal.toReal_nonneg
      (a := Generator.idealExperiment (fun x => PMF.pure (T x)) true)
    have hle1 : (Generator.idealExperiment (fun x => PMF.pure (T x)) true).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ true)).trans_eq ENNReal.toReal_one
    linarith))
  exact abs_of_nonneg (sub_nonneg.mpr hpow)

/-- Concrete non-vacuity refutation of `G.parallel`: if `Within` admits `parallelAllPassAdv` at
parameter `k`, `T` accepts all real outputs of `G k` and uniform outputs with probability `1 - δ`,
and `ε k r < 1 - (1 - δ) ^ (n k)`, then `(G, n)` is not `Game.IndistinguishableWithin`-secure. -/
theorem not_parallel_indistinguishableWithin_of_allPass
    {Seed Output : ℕ → Type*} {Resource : Type*}
    [∀ k, Fintype (Seed k)] [∀ k, Nonempty (Seed k)]
    [∀ k, Fintype (Output k)] [∀ k, Nonempty (Output k)]
    (G : ∀ k, Generator (Seed k) (Output k)) (n : ℕ → ℕ)
    (Within : ℕ → Resource → (∀ k, Adversary (Fin (n k) → Output k)) → Prop)
    (T : ∀ k, Output k → Bool) {k : ℕ} {r : Resource} {ε : ℕ → Resource → ℝ≥0}
    {δ : ℝ} (hreal : ∀ s, T k (G k s) = true)
    (hideal : (Generator.idealExperiment (fun x => PMF.pure (T k x)) true).toReal = 1 - δ)
    (hδ1 : δ ≤ 1)
    (hw : Within k r (fun j => parallelAllPassAdv (n j) (T j)))
    (hε : (ε k r : ℝ) < 1 - (1 - δ) ^ (n k)) :
    ¬ Game.IndistinguishableWithin
      (parallelFamilyRealGame G n) (parallelFamilyIdealGame n) Within ε := by
  intro hsec
  have hle := hsec k r (fun j => parallelAllPassAdv (n j) (T j)) hw
  rw [← NNReal.coe_le_coe] at hle
  rw [parallelFamilyRealGame, parallelFamilyIdealGame, ← Generator.advantage_eq_game] at hle
  have hadv := advantage_parallel_allPass_of_support (G k) (n k) (T k) hreal hideal hδ1
  exact absurd (hadv.symm.trans_le hle) (not_le_of_gt hε)

end Cslib.Crypto.PRG.Generator
