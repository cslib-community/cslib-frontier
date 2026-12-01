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
(`Cslib.Probability.MarkovChain.entropy_pathLaw`), and a sub-probability weighting bounds the
entropy of a law by the mean of the negative logarithms of the weights
(`Cslib.Probability.PMF.entropy_le_of_kraft`, the Gibbs inequality).

## Main results

* `Cslib.Probability.PMF.entropy_le_of_kraft`.
* `Cslib.Probability.MarkovChain.entropy_pathLaw`.
* `Cslib.Probability.MarkovChain.blockEntropy_le`.
-/

public section

open Finset Real
open scoped BigOperators

namespace Cslib.Probability.PMF

/-- **Gibbs inequality with a sub-probability weighting**: if `q ≥ 0` has total at most one and is
positive on the support of `p`, then `H(p) ≤ ∑ p(a) (-log₂ q(a))`. -/
theorem entropy_le_of_kraft {α : Type*} [Fintype α] (p : PMF α) (q : α → ℝ) (hq0 : ∀ a, 0 ≤ q a)
    (hq1 : ∑ a, q a ≤ 1) (hsupp : ∀ a, p a ≠ 0 → 0 < q a) :
    entropy p ≤ ∑ a, (p a).toReal * -logb 2 (q a) := by
  rw [entropy_eq_sum]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2, sum_mul]
  have hterm : ∀ a, Real.negMulLog (p a).toReal ≤
      (p a).toReal * -logb 2 (q a) * Real.log 2 + (q a - (p a).toReal) := by
    intro a
    by_cases hpa : p a = 0
    · simp [hpa, hq0 a]
    have hp0 : 0 < (p a).toReal := ENNReal.toReal_pos hpa (PMF.apply_ne_top _ _)
    have hqa := hsupp a hpa
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqa hp0)
    rw [Real.log_div hqa.ne' hp0.ne'] at hlog
    rw [Real.negMulLog, Real.logb, div_eq_mul_inv]
    have h1 : (p a).toReal * (Real.log (q a) - Real.log (p a).toReal) ≤
        (p a).toReal * (q a / (p a).toReal - 1) := mul_le_mul_of_nonneg_left hlog hp0.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp0.ne', mul_one] at h1
    have h2 : (p a).toReal * -(Real.log (q a) * (Real.log 2)⁻¹) * Real.log 2 =
        -((p a).toReal * Real.log (q a)) := by field_simp
    rw [h2]
    linarith
  calc ∑ a, Real.negMulLog (p a).toReal
      ≤ ∑ a, ((p a).toReal * -logb 2 (q a) * Real.log 2 + (q a - (p a).toReal)) :=
        sum_le_sum fun a _ => hterm a
    _ = ∑ a, (p a).toReal * -logb 2 (q a) * Real.log 2 + (∑ a, q a - 1) := by
        rw [sum_add_distrib, sum_sub_distrib, sum_toReal]
    _ ≤ ∑ a, (p a).toReal * -logb 2 (q a) * Real.log 2 := by linarith

end Cslib.Probability.PMF

namespace Cslib.Probability.MarkovChain

open Cslib.Probability.PMF

variable {V : Type*}

theorem toReal_marginal_mul_conditionalSnd (μ : PMF (V × V)) (x y : V) :
    ((μ.map Prod.fst) x).toReal * (conditionalSnd μ x y).toReal = (μ (x, y)).toReal := by
  rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]

/-- **The marginal of a symmetric pair law is stationary for its conditional kernel.** -/
theorem bind_conditionalSnd_of_symm [Finite V] (μ : PMF (V × V))
    (hμ : ∀ x y, μ (x, y) = μ (y, x)) :
    (μ.map Prod.fst).bind (conditionalSnd μ) = μ.map Prod.fst := by
  classical
  let := Fintype.ofFinite V
  ext y
  rw [PMF.bind_apply, tsum_fintype]
  simp only [marginal_mul_conditionalSnd]
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [eq_comm (a := y)]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true, hμ]

/-! ### The entropy of stationary paths -/

theorem snoc_injective2 {n : ℕ} :
    Function.Injective fun p : (Fin (n + 1) → V) × V => (Fin.snoc p.1 p.2 : Fin (n + 2) → V) := by
  rintro ⟨y, v⟩ ⟨y', v'⟩ h
  simp only at h
  have h1 := congrArg Fin.init h
  have h2 := congrFun h (Fin.last _)
  simp only [Fin.init_snoc, Fin.snoc_last] at h1 h2
  rw [h1, h2]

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
    rw [hpair, entropy_map_of_injective _ snoc_injective2, entropy_bind_pair, ih]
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
