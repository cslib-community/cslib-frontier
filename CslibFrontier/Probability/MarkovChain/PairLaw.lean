/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MarkovChain.PathLaw
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.PMF.Expect

/-!
# Pair laws, and the entropy of paths

The marginal of a symmetric pair law `μ` on `V × V` is stationary for the conditional law of the
second coordinate given the first
(`Cslib.Probability.MarkovChain.bind_conditionalSnd_of_symm`). The entropy of a stationary path is
the entropy of its start plus the mean entropy of a step per step
(`Cslib.Probability.MarkovChain.entropy_pathLaw`).

## Main results

* `Cslib.Probability.MarkovChain.entropy_pathLaw`.
* `Cslib.Probability.MarkovChain.blockEntropy_le`.
-/

public section

open Finset Real
open scoped BigOperators

namespace Cslib.Probability.MarkovChain

open Cslib.Probability.PMF

variable {V : Type*}

/-- **The marginal of a symmetric pair law is stationary for its conditional kernel.** -/
theorem bind_conditionalSnd_of_symm (μ : PMF (V × V))
    (hμ : ∀ x y, μ (x, y) = μ (y, x)) :
    (μ.map Prod.fst).bind (conditionalSnd μ) = μ.map Prod.fst := by
  ext y
  rw [PMF.bind_apply, map_fst_apply]
  exact tsum_congr fun x => (marginal_mul_conditionalSnd μ x y).trans (hμ x y)

/-! ### The entropy of stationary paths -/

/-- **The entropy of a stationary path** is the entropy of its start plus, per step, the mean
entropy of a step. -/
theorem entropy_pathLaw [Fintype V] (ρ : PMF V) (P : V → PMF V) (hP : ρ.bind P = ρ) (n : ℕ) :
    entropy (pathLaw ρ P n) = entropy ρ + n * ∑ v, (ρ v).toReal * entropy (P v) := by
  induction n with
  | zero =>
    simp only [pathLaw, CharP.cast_eq_zero, zero_mul, add_zero]
    exact entropy_map_of_injective ρ fun a b h => congrFun h 0
  | succ n ih =>
    have hpair : pathLaw ρ P (n + 1) =
        ((pathLaw ρ P n).bind fun y => (P (y (Fin.last n))).map (y, ·)).map
          fun p => (Fin.snoc p.1 p.2 : Fin (n + 2) → V) := by
      rw [pathLaw_succ, PMF.map_bind]
      congr 1
      funext y
      rw [PMF.map_comp]
      rfl
    rw [hpair, entropy_map_of_injective _ (fun a b h =>
      Prod.ext (Fin.snoc_inj.mp h).1 (Fin.snoc_inj.mp h).2), entropy_bind_pair, ih]
    have hlast := sum_map_mul (pathLaw ρ P n) (fun y => y (Fin.last n)) fun v => entropy (P v)
    rw [pathLaw_map_last ρ P hP n] at hlast
    rw [← hlast]
    push_cast
    ring

/-- **Block entropies grow at most linearly**: at most `log₂ |V|` plus `n` times the mean entropy of
a step. -/
theorem blockEntropy_le [Fintype V] {Lab : Type*} [Finite Lab] (ρ : PMF V) (P : V → PMF V)
    (hP : ρ.bind P = ρ) (L : V → Lab) (n : ℕ) :
    blockEntropy ρ P L n ≤ logb 2 (Fintype.card V) + n * ∑ v, (ρ v).toReal * entropy (P v) := by
  calc blockEntropy ρ P L n ≤ entropy (pathLaw ρ P n) := entropy_map_le _ _
    _ = _ := entropy_pathLaw ρ P hP n
    _ ≤ _ := by gcongr; exact entropy_le_log_card ρ

end Cslib.Probability.MarkovChain
