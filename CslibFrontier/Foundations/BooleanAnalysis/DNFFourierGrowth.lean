/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.IteratedDeriv
public import CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.WidthBounds
public import CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.SizeBounds
public import CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.TribesLowerBound
public import CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.TotalL1PhaseTransition

/-!
# Sharp level-`k` and total Fourier `L₁` bounds for width-`w` and size-`s` DNFs

This umbrella module re-exports the complete formalization of exact sharp level-`k` Fourier `L₁`
growth and total Fourier `L₁` phase transitions for DNFs (and CNFs by De Morgan duality), bypassing
random restrictions and Håstad's Switching Lemma via a direct one-step term-deletion recurrence on
iterated discrete derivatives:

1. **Master one-step recurrence**
   (`CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.IteratedDeriv`):
   for `g = (1 - T) g'` where `T = 1_{x_Y = σ₀}` is a consistent conjunction of `t` literals,
   `Φ(g; z) ≤ Φ(g'; z) + 2 ^ (-t) ((1 + z) ^ t - 2) Φ(g'_{Y ← σ₀}; z)`
   (`Cslib.BitString.derivGenFun_subcube_mul_le`), together with the level-by-level recurrence
   (`Cslib.BitString.orderTotalInfluence_subcube_mul_le`) and the `p`-biased generalization
   (`Cslib.BitString.biasedDerivGenFun_subcube_mul_le`).
2. **Sharp width-`w` DNF bounds**
   (`CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.WidthBounds`):
   for every width-`w` DNF `φ` (`w ≥ 1`, `g = 1 - φ`),
   `Φ(g; 2 ^ (1 / w) - 1) ≤ 1` (`Cslib.BitString.derivGenFun_dnf_le_one_of_width_le`), and for
   every `k ≥ 1`,
   `L_{1,k}(g) ≤ Λ_k(g) ≤ b_k(w) · Pr[φ = 1] ≤ (2 ^ (1 / w) - 1) ^ (-k) · Pr[φ = 1] ≤
   (w / ln 2) ^ k · Pr[φ = 1]` (strictly `<` whenever `Pr[φ = 1] > 0`), with `p`-biased extensions
   for monotone and general width-`w` DNFs
   (`Cslib.BitString.biasedDerivGenFun_dnf_le_one_of_width_le`,
   `Cslib.BitString.biasedFourierLevelL1_dnf_le_dnfGrowthCoeff_of_monotone`) and the exact
   size-width derivative-norm bound `‖ĝ‖₁ ≤ Φ(g; 1) ≤ (2 (1 - 2 ^ (-w))) ^ s`
   (`Cslib.BitString.derivGenFun_one_dnf_le_of_width_le`).
3. **Sharp size-`s` DNF bounds**
   (`CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.SizeBounds`):
   for every size-`s` DNF `φ` (arbitrary width) and every `β > 1`,
   `Φ(g; 2 ^ (1 / β) - 1) ≤ (1 + M(β)) ^ s` (`Cslib.BitString.derivGenFun_dnf_le_of_size`),
   yielding `L_{1,k}(g) ≤ Λ_k(g) ≤ (log₂(4 s / k) / ln 2) ^ k` for `1 ≤ k ≤ s`
   (`Cslib.BitString.fourierLevelL1_dnf_le_of_size_ge`), `≤ 2 ^ s` universally
   (`Cslib.BitString.fourierLevelL1_dnf_le_two_pow_size`), and
   `L_{1,k}(g) ≤ (log₂(2 s) / ln 2) ^ k` for all `s, k ≥ 1`
   (`Cslib.BitString.fourierLevelL1_dnf_le_log_two_mul_size`).
4. **Matching `Tribes` lower bounds & refutation of `‖f̂‖₁ ≤ 2 ^ O(w)`**
   (`CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.TribesLowerBound`):
   exact equality `‖ĝ_{w,s}‖₁ = (2 (1 - 2 ^ (-w))) ^ s` and `∑_k L_{1,k}(g_{w,s}) z_w ^ k = 1`
   on `tribes w s` (`Cslib.BitString.sum_abs_fourierCoeff_one_sub_bitVal_tribes`,
   `Cslib.BitString.sum_fourierLevelL1_tribes_at_opt`); matching level-`k` lower bounds
   `L_{1,k}(g_{w, r* 2^w}) ≥ (1 / (100 k)) (2 ^ (1 / w) - 1) ^ (-k)`
   (`Cslib.BitString.exists_tribes_fourierLevelL1_ge`) and
   `L_{1,k}(g_{w, s*}) ≥ (1 / (100 k)) ((log₂(s / k) - 1) / ln 2 - 1 / 2) ^ k` for `s ≥ 4 k`
   (`Cslib.BitString.exists_dnf_size_le_fourierLevelL1_ge`), pinning down the exact exponential
   base `(2 ^ (1 / w) - 1)⁻¹` and exact leading constants `c_{log₂} = 1 / ln 2`,
   `c_{ln} = 1 / (ln 2)²`; plus the doubly exponential total `L₁` norm
   `‖ĝ_{w, tribesSize w}‖₁ ≥ 2 ^ (tribesSize w - 1)` and degree-`w` truncation lower bound
   `L_{1,w}(g_{w, tribesSize w}) ≥ (1 / 2) (w / (2 e (2 ln w + 1))) ^ w` for `w ≥ 6`
   (`Cslib.BitString.fourierLevelL1_balanced_tribes_ge`).
5. **Double phase transition for total `L₁` norm**
   (`CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.TotalL1PhaseTransition`):
   at `w = 1`, `‖ĝ‖₁ ≤ 1` and `‖F̂‖₁ ≤ 3 - 4 · 2 ^ (-n)` for `n ≥ 1`; at `w = 2`, every width-`2`
   DNF with `δ = Pr[φ = 0] > 0` satisfies `‖ĝ‖₁ ≤ 3 ^ ⌊log_{4/3}(1 / δ)⌋₊`
   (`Cslib.BitString.sum_abs_fourierCoeff_twoDNF_le_of_bias`), giving universal bounds `‖ĝ‖₁ ≤ 9`
   and `‖F̂‖₁ ≤ 17` whenever `Pr[φ = 0] ≥ 1 / 2`, tight in the minimum maximal matching size `k` via
   `k` disjoint star-edge 2-DNFs (`Cslib.BitString.sum_abs_fourierCoeff_starEdgeTwoDNFProd`); while
   at `w = 3`, the asymptotically balanced monotone DNF `x₀ ∧ Tribes_{2, s}` satisfies
   `Pr[f_s = 0] = (1 + (3 / 4) ^ s) / 2 > 1 / 2` yet `‖ĝ_s‖₁ = (3 / 2) ^ s + 1 - (3 / 4) ^ s` and
   `‖F̂_s‖₁ = 2 (3 / 2) ^ s + 1 - 2 (3 / 4) ^ s`
   (`Cslib.BitString.sum_abs_fourierCoeff_balancedThreeDNF`,
   `Cslib.BitString.sum_abs_fourierCoeff_signVal_balancedThreeDNF`).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [A. Tal, *Tight bounds on the Fourier spectrum of AC⁰*][Tal2017]
* [R. B. Boppana, *The average sensitivity of bounded-depth circuits*][Boppana1997]
* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
-/

public section
