/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.Parallel

import CslibFrontier.Crypto.Primitives.PRG.Deterministic
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product.Event

/-!
# Concrete bounds and amplification attacks for parallel PRG composition

This module supplements `CslibFrontier/Crypto/Primitives/PRG/Parallel.lean` (`G.parallel n`,
[BonehShoup2023], §3.4.1) with a subsingleton-output zero-advantage lemma, the concrete `n = 0`
boundary, single-coordinate projection preservation, and multi-coordinate conjunction
amplification:

* **`Subsingleton` and `n = 0` boundaries**: `advantage_eq_zero_of_subsingleton` derives zero
  distinguishing advantage on any `[Subsingleton Output]` type directly from
  `Cslib.Crypto.PRG.Generator.advantage_const`, and `parallel_zero_indistinguishableWithin`
  specializes it to `G.parallel 0` against any `Within` predicate. (For the uniform strict-PPT
  asymptotic hybrid theorem, see
  `CslibFrontier/Crypto/Computational/PseudorandomGenerator/Parallel.lean`.)
* **Coordinate projection**: `advantage_parallel_proj_eq` proves that embedding a single-copy test
  into any coordinate `i : Fin n` preserves its exact distinguishing advantage
  (`(G.parallel n).advantage (parallelProjAdv i B) = G.advantage B`).
* **Multi-coordinate conjunction amplification**: `advantage_parallel_allPass_eq` computes the
  exact advantage `|p_r ^ n - p_u ^ n|` of the `n`-fold conjunction distinguisher
  `parallelAllPassAdv n T`, yielding exact `1 - (1 - δ) ^ n` amplification when `T` accepts
  every output of `G` (`advantage_parallel_allPass_of_support`). Together with
  `Cslib.Crypto.Game.IndistinguishableWithin.not_of_lt`, this refutes
  `Game.IndistinguishableWithin` below `1 - (1 - δ) ^ n`.

## Main definitions

* `Cslib.Crypto.PRG.Generator.parallelProjAdv`: coordinate-`i` projection distinguisher.
* `Cslib.Crypto.PRG.Generator.parallelAllPassAdv`: `n`-coordinate deterministic conjunction test.

## Main results

* `Cslib.Crypto.PRG.Generator.advantage_eq_zero_of_subsingleton`: zero advantage on any subsingleton
  output type (via `Cslib.Crypto.PRG.Generator.advantage_const`).
* `Cslib.Crypto.PRG.Generator.parallel_zero_indistinguishableWithin`: `n = 0` gives `0` advantage.
* `Cslib.Crypto.PRG.Generator.advantage_parallel_proj_eq`: single-copy advantage preservation.
* `Cslib.Crypto.PRG.Generator.advantage_parallel_allPass_eq`,
  `Cslib.Crypto.PRG.Generator.advantage_parallel_allPass_of_support`: exact `|p_r ^ n - p_u ^ n|`
  and `1 - (1 - δ) ^ n` amplification formulas.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, v0.6][BonehShoup2023], §3.4.1,
  Theorem 3.2 (pp. 54–59).
-/

public section

namespace Cslib.Crypto.PRG.Generator

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Subsingleton output and `n = 0` boundaries -/

/-- On a subsingleton output type every adversary is constant, so its distinguishing advantage is
`0` (via `Cslib.Crypto.PRG.Generator.advantage_const`). -/
theorem advantage_eq_zero_of_subsingleton {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] [Subsingleton Output]
    (G : Generator Seed Output) (A : Adversary Output) :
    G.advantage A = 0 := by
  have hA : A = fun _ => A (Classical.arbitrary Output) :=
    funext fun y => congrArg A (Subsingleton.elim y _)
  rw [hA, Generator.advantage_const]

/-- Zero-fold parallel composition outputs on the subsingleton `Fin 0 → Output`, so every
adversary admissible under `Within` has zero distinguishing advantage. -/
theorem parallel_zero_indistinguishableWithin {Seed Output : ℕ → Type*} {Resource : Type*}
    [∀ k, Fintype (Seed k)] [∀ k, Nonempty (Seed k)]
    [∀ k, Fintype (Output k)] [∀ k, Nonempty (Output k)]
    (G : ∀ k, Generator (Seed k) (Output k))
    (Within : ℕ → Resource → (∀ k, Adversary (Fin 0 → Output k)) → Prop) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, Adversary (Fin 0 → Output k)) k => ((G k).parallel 0).realExperiment (A k))
      (fun (A : ∀ k, Adversary (Fin 0 → Output k)) k => Generator.idealExperiment (A k))
      Within (fun _ _ => 0) := by
  intro k _ A _
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game,
    ((G k).parallel 0).advantage_eq_zero_of_subsingleton (A k)]
  exact NNReal.coe_nonneg _

/-! ### Coordinate projection and `n`-fold conjunction amplification -/

/-- Lift a single-copy adversary `B : Adversary Output` to `Fin n → Output` by inspecting
coordinate `i`. -/
@[expose] noncomputable def parallelProjAdv {Output : Type*} {n : ℕ} (i : Fin n)
    (B : Adversary Output) : Adversary (Fin n → Output) :=
  fun y => B (y i)

/-- Evaluation formula for `parallelProjAdv`. -/
@[simp] theorem parallelProjAdv_apply {Output : Type*} {n : ℕ} (i : Fin n)
    (B : Adversary Output) (y : Fin n → Output) :
    parallelProjAdv i B y = B (y i) :=
  rfl

/-- Embedding a single-copy test into any coordinate `i : Fin n` of `G.parallel n` preserves its
exact distinguishing advantage. -/
theorem advantage_parallel_proj_eq {Seed Output : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output] (G : Generator Seed Output) {n : ℕ} (i : Fin n)
    (B : Adversary Output) :
    (G.parallel n).advantage (parallelProjAdv i B) = G.advantage B := by
  classical
  have hreal : ((G.parallel n).realExperiment (parallelProjAdv i B)) = G.realExperiment B := by
    rw [Generator.realExperiment, outputDist_parallel]
    unfold parallelProjAdv
    rw [show ((PMF.pi fun _ : Fin n => G.outputDist).bind fun y => B (y i)) =
        ((PMF.pi fun _ : Fin n => G.outputDist).map fun y => y i).bind B from
          (PMF.bind_map _ _ _).symm,
      PMF.pi_map_eval]
    rfl
  have hideal :
      (Generator.idealExperiment (parallelProjAdv i B)) = Generator.idealExperiment B := by
    rw [Generator.idealExperiment, ← PMF.pi_uniformOfFintype]
    unfold parallelProjAdv
    rw [show ((PMF.pi fun _ : Fin n => PMF.uniformOfFintype Output).bind fun y => B (y i)) =
        ((PMF.pi fun _ : Fin n => PMF.uniformOfFintype Output).map fun y => y i).bind B from
          (PMF.bind_map _ _ _).symm,
      PMF.pi_map_eval]
    rfl
  rw [Generator.advantage, Generator.advantage, hreal, hideal]

/-- Deterministic `n`-fold conjunction distinguisher: accepts `y : Fin n → Output` when every
coordinate satisfies `T (y i) = true`. -/
@[expose] noncomputable def parallelAllPassAdv {Output : Type*} (n : ℕ)
    (T : Output → Bool) : Adversary (Fin n → Output) :=
  fun y => PMF.pure (decide (∀ i : Fin n, T (y i) = true))

/-- Evaluation formula for `parallelAllPassAdv`. -/
@[simp] theorem parallelAllPassAdv_apply {Output : Type*} (n : ℕ) (T : Output → Bool)
    (y : Fin n → Output) :
    parallelAllPassAdv n T y = PMF.pure (decide (∀ i : Fin n, T (y i) = true)) :=
  rfl

private theorem prob_pi_all_eq_pow {α : Type*} [Finite α] (n : ℕ) (p : PMF α)
    (T : α → Bool) :
    (((PMF.pi fun _ : Fin n => p).bind
        fun y => PMF.pure (decide (∀ i : Fin n, T (y i) = true))) true).toReal =
      (((p.bind fun x => PMF.pure (T x)) true).toReal) ^ n := by
  classical
  rw [PMF.bind_pure_decide_apply_true,
    show {u : Fin n → α | ∀ i : Fin n, T (u i) = true} = {u | ∀ i, u i ∈ {x | T x = true}} by
      rfl,
    PMF.toOuterMeasure_pi_forall, ENNReal.toReal_prod, Finset.prod_const, Finset.card_fin]
  have hsingle : (p.toOuterMeasure {x | T x = true}).toReal =
      ((p.bind fun x => PMF.pure (T x)) true).toReal := by
    have hdec : (fun x => PMF.pure (decide (T x = true))) = fun x => PMF.pure (T x) :=
      funext fun x => congrArg PMF.pure (by simp)
    rw [← PMF.bind_pure_decide_apply_true p (fun x => T x = true), hdec]
  rw [hsingle]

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
    (hideal : (Generator.idealExperiment (fun x => PMF.pure (T x)) true).toReal = 1 - δ) :
    (G.parallel n).advantage (parallelAllPassAdv n T) = 1 - (1 - δ) ^ n := by
  have hr : (G.realExperiment (fun x => PMF.pure (T x)) true).toReal = 1 := by
    rw [Generator.toReal_realExperiment_pure]
    simp [Finset.dens, Finset.filter_true_of_mem fun s _ => hreal s]
  rw [advantage_parallel_allPass_eq, hr, hideal, one_pow]
  have h01 : 0 ≤ 1 - δ ∧ 1 - δ ≤ 1 := by
    rw [← hideal]
    exact ⟨ENNReal.toReal_nonneg,
      (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ true)).trans_eq ENNReal.toReal_one⟩
  exact abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ h01.1 h01.2))

end Cslib.Crypto.PRG.Generator
