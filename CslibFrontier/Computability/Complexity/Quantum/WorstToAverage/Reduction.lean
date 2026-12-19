/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Quantum.WorstToAverage.ImplicitQGL
public import CslibFrontier.Computability.Complexity.Quantum.WorstToAverage.QuadraticVerification
public import CslibFrontier.Computability.Complexity.Quantum.WorstToAverage.Tessellation
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.Bogolyubov
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Worst-Case to Average-Case Reductions and Classical Separation (TR26-360)

This module is **Part 2 (Layer B) of Issue #18399**, combining Layer A
(`CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov`) with Layer B
(`Tessellation`, `QuadraticVerification`, `ImplicitQGL`) to formalize the quantum worst-case to
average-case reduction components and classical companions of Castro-Silva, Golovnev, Gur, and
Wolf (*A Quadratic Bogolyubov Theorem and Quantum Worst-Case to Average-Case Reductions*, ECCC
TR26-360 / arXiv:2612.09000):

> **Scope & quantitative-bound disclosure (`#18399` remains open):**
> * The unconditional `𝔽₂ⁿ` sampler (`algorithmic_quad_bogolyubov_sampler_f2_exp`) and reduction
>   (`quantum_wc_to_ac_reduction_f2_exp`) are restricted to `p = 2` and consume Layer A's
>   `robust_quadratic_bogolyubov_f2_exp` (via Ruzsa's torsion Freiman bound), so the variety
>   complexity `quadBogolyubovExpComplexity (α / 2)` is **exponential** (`2 ^ (Ω(α ^ (-4480)))`),
>   not `poly(1 / α)`.
> * The conditional §4/§7 polynomial-codimension sampler
>   (`algorithmic_quad_bogolyubov_sampler_of_relative_u3_inverse`) and reduction
>   (`quantum_wc_to_ac_reduction_of_relative_u3_inverse`) achieve `poly(1 / α)` codimension
>   assuming Layer A's centered-indicator `RelativeU3InverseHypothesis C₀ k₀`. Upgrading the
>   unconditional complexity to `poly(1 / α)` (via Tulsiani–Wolf or proving
>   `RelativeU3InverseHypothesis`) and generalizing to odd primes `p` remain tracked in `#18399`.

1. **Good-set threshold density and quality (`verifiedGoodSet`,
   `verified_goodSet_density_and_quality`, §7.2):**
   if `p(z) ≤ a(z) ≤ p(z) + α / 8`, `𝔼_z a(z) ≥ α`, and `r_z ∈ [α / 4, α / 2]`, then
   `A_r = {z | r_z ≤ a(z)}` has density `|A_r| / 2^n ≥ α / 2` and every `z ∈ A_r` satisfies
   `p(z) ≥ α / 8`.
2. **Algorithmic Quadratic Bogolyubov 7-point samplers
   (`algorithmic_quad_bogolyubov_sampler_f2_exp`,
   `algorithmic_quad_bogolyubov_sampler_of_relative_u3_inverse`, §4.3 / Theorem 4.8):**
   both the unconditional exponential-complexity `𝔽₂ⁿ` instantiation and the conditional
   polynomial-codimension §4 instantiation produce a nonempty quadratic variety `W` where every
   `w ∈ W` has positive punctured-3-cube density in `A⁷` and simultaneously recovers
   `Q(w) = ∑_{j=1}^7 Q(a_j)` for every `Q : QuadMap (ZMod 2) n`.
3. **Quantum Worst-Case to Average-Case Reductions (`wc_to_ac_amplification_err_le`,
   `quantum_wc_to_ac_reduction_f2_exp`, `quantum_wc_to_ac_reduction_of_relative_u3_inverse`,
   §7.2 / Theorem 7.1, Algorithm 4):**
   combining verified good-set density/quality, Layer A Quadratic Bogolyubov, 7-point local
   correction, `QuadMap.shiftRecover`, amplification error `(1 - κ/2)^R + R · (δ/(2R)) ≤ δ`, and
   one-sided sub-cubic `Q_verify` completeness/soundness (`QuadraticVerification`).
4. **Classical non-uniform WC→AC for degree-`d` maps (Appendix A.1):**
   `from_tv_advice_to_nonuniform` (Lemma A.2 / `lem:fromTVtoNU`),
   `freivalds_poly_verification` (Lemma A.3 / `lem:verification`),
   `tv_advice_amplification` (Lemma A.4 / `lem:TV`),
   `poly_degree_inclusion_exclusion` (Eq. `eq:incl-excl`), and
   `classical_nonuniform_wc_to_ac` (Theorem A.1 / `thm:nonuniform`).
5. **Unconditional `Ω(n^{d+1})` impossibility of uniform classical RSRs (Appendix A.2):**
   `singleMonomialEval`, `zero_oracle_valid_for_singleMonomial`, `AdaptiveQueryTree`,
   `card_singleMonomial_tree_wins_le`, and `no_uniform_classical_rsr_degree_d` (Theorem A.5).

## References

* D. Castro-Silva, A. Golovnev, T. Gur, and J. Wolf, *A Quadratic Bogolyubov Theorem and Quantum
  Worst-Case to Average-Case Reductions*, ECCC TR26-360 / arXiv:2612.09000 (Dec 2026), §4.3, §7.2,
  and Appendix A.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Complexity.Quantum.WorstToAverage

open Finset Module
open Cslib.BooleanAnalysis.DicksonBent Cslib.BooleanAnalysis.QuadraticBogolyubov
open scoped BigOperators

/-! ### Part 1: Good-Set Density, Algorithmic Bogolyubov Sampler, and Theorem 7.1 (`thm:WCAC`) -/

/-- Good-set `A_r = {z ∈ 𝔽₂ⁿ | r z ≤ a z}` selected by threshold profile `r` (TR26-360 §7.2). -/
noncomputable def verifiedGoodSet {n : ℕ} (a r : (Fin n → ZMod 2) → ℝ) :
    Finset (Fin n → ZMod 2) :=
  open Classical in univ.filter fun z => r z ≤ a z

/-- Membership characterization for `verifiedGoodSet`. -/
@[simp, scoped grind =]
theorem mem_verifiedGoodSet {n : ℕ} (a r : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) :
    z ∈ verifiedGoodSet a r ↔ r z ≤ a z := by
  classical simp [verifiedGoodSet]

/-- **Good-set density and quality guarantee (TR26-360 §7.2)**:
if `p(z) ≤ a(z) ≤ p(z) + α / 8`, `a(z) ≤ 1`, `𝔼_z p(z) ≥ α`, and `r(z) ∈ [α / 4, α / 2]` for
every `z ∈ 𝔽₂ⁿ`, then `|A_r| / 2^n ≥ α / 2` and every `z ∈ A_r` satisfies `p(z) ≥ α / 8`. -/
theorem verified_goodSet_density_and_quality {n : ℕ} (p a r : (Fin n → ZMod 2) → ℝ)
    {α : ℝ} (hα0 : 0 < α)
    (ha_lo : ∀ z, p z ≤ a z) (ha_hi : ∀ z, a z ≤ p z + α / 8)
    (ha_le1 : ∀ z, a z ≤ 1) (hp_avg : α ≤ 𝔼 z : Fin n → ZMod 2, p z)
    (hr_lo : ∀ z, α / 4 ≤ r z) (hr_hi : ∀ z, r z ≤ α / 2) :
    α / 2 ≤ ((verifiedGoodSet a r).card : ℝ) / (2 : ℝ) ^ n ∧
    ∀ z ∈ verifiedGoodSet a r, α / 8 ≤ p z := by
  classical
  have ha_avg : α ≤ 𝔼 z : Fin n → ZMod 2, a z :=
    hp_avg.trans (Finset.expect_le_expect fun z _ => ha_lo z)
  have hqual : ∀ z ∈ verifiedGoodSet a r, α / 8 ≤ p z := fun z hz => by
    have hrz : r z ≤ a z := (mem_verifiedGoodSet a r z).mp hz
    linarith [hr_lo z, ha_hi z]
  have hmarkov : (𝔼 z : Fin n → ZMod 2, a z) ≤
      α / 2 + ((verifiedGoodSet a r).card : ℝ) / (2 : ℝ) ^ n := by
    have hpt : ∀ z : Fin n → ZMod 2,
        a z ≤ α / 2 + if z ∈ verifiedGoodSet a r then (1 : ℝ) else 0 := fun z => by
      by_cases hz : z ∈ verifiedGoodSet a r
      · rw [ite_eq_left hz]; linarith [ha_le1 z]
      · rw [ite_eq_right hz, add_zero]
        have hlt : a z < r z := lt_of_not_ge (fun h => hz ((mem_verifiedGoodSet a r z).mpr h))
        linarith [hr_hi z]
    refine (Finset.expect_le_expect fun z _ => hpt z).trans_eq ?_
    rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
      Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Finset.sum_boole]
    push_cast
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact ⟨by linarith, hqual⟩

/-- Helper: seven lower bounds `c ≤ p_i` (`0 ≤ c`) multiply to `c ^ 7 ≤ p₁ ⋯ p₇`. -/
private theorem pow_seven_le_mul_seven {c p₁ p₂ p₃ p₄ p₅ p₆ p₇ : ℝ} (hc : 0 ≤ c)
    (h1 : c ≤ p₁) (h2 : c ≤ p₂) (h3 : c ≤ p₃) (h4 : c ≤ p₄) (h5 : c ≤ p₅) (h6 : c ≤ p₆)
    (h7 : c ≤ p₇) :
    c ^ 7 ≤ p₁ * p₂ * p₃ * p₄ * p₅ * p₆ * p₇ := by
  have hm : ∀ {u v a b : ℝ}, 0 ≤ u → 0 ≤ a → u ≤ v → a ≤ b → u * a ≤ v * b :=
    fun hu ha huv hab => mul_le_mul huv hab ha (hu.trans huv)
  calc c ^ 7 = c * c * c * c * c * c * c := by ring
    _ ≤ p₁ * p₂ * p₃ * p₄ * p₅ * p₆ * p₇ :=
      hm (by positivity) hc (hm (by positivity) hc (hm (by positivity) hc
        (hm (by positivity) hc (hm (by positivity) hc (hm hc hc h1 h2) h3) h4) h5) h6) h7

/-- **Unconditional Exponential-Complexity `𝔽₂ⁿ` 7-Point Cube Sampler** (weakening of TR26-360
Theorem 4.8 / `thm:QBogoAlgo`): restricted to `p = 2` (`𝔽₂ⁿ`) and consuming Layer A's
`robust_quadratic_bogolyubov_f2_exp`, the complexity bound `quadBogolyubovExpComplexity α` is
exponential (`2 ^ (Ω(α ^ (-4480)))`) rather than `poly(1 / α)` (tracked in `#18399`). For every
dense `A ⊆ 𝔽₂ⁿ` (`|A| / 2^n ≥ α > 0`), produces a nonempty quadratic variety `W` of complexity
`≤ quadBogolyubovExpComplexity α` and size `≥ 2 ^ (n - D(α) - 1)` where every `w ∈ W` has local
punctured-cube density `≥ α⁷ / 256` on `W.dir³` and admits a 7-point cube in `A⁷` simultaneously
recovering `Q.eval w = ∑_{ω ≠ 0} Q.eval (w + ω · x)` for every `Q : QuadMap (ZMod 2) n`. -/
theorem algorithmic_quad_bogolyubov_sampler_f2_exp {n : ℕ} (A : Finset (Fin n → ZMod 2))
    {α : ℝ} (hα0 : 0 < α) (hdens : α ≤ (A.card : ℝ) / (2 : ℝ) ^ n) :
    ∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      W.complexity ≤ quadBogolyubovExpComplexity α ∧
      (2 : ℝ) ^ ((n : ℝ) - (quadBogolyubovExpComplexity α : ℝ) - 1) ≤ (W.carrier.card : ℝ) ∧
      ∀ w ∈ W.carrier,
        let _ : Fintype W.dir := Fintype.ofFinite W.dir
        α ^ 7 / 256 ≤ (cubeDualDiagOn W.dir (indicatorC A) w).re ∧
        ∃ x₁ x₂ x₃ : Fin n → ZMod 2,
          w + x₁ ∈ A ∧ w + x₂ ∈ A ∧ w + x₃ ∈ A ∧
          w + x₁ + x₂ ∈ A ∧ w + x₁ + x₃ ∈ A ∧ w + x₂ + x₃ ∈ A ∧
          w + x₁ + x₂ + x₃ ∈ A ∧
          ∀ Q : QuadMap (ZMod 2) n,
            Q.eval w =
              Q.eval (w + x₁) + Q.eval (w + x₂) + Q.eval (w + x₃) +
              Q.eval (w + x₁ + x₂) + Q.eval (w + x₁ + x₃) + Q.eval (w + x₂ + x₃) +
              Q.eval (w + x₁ + x₂ + x₃) := by
  classical
  obtain ⟨W, hW_ne, _, hW_comp, hW_card, hW_rob⟩ :=
    robust_quadratic_bogolyubov_f2_exp A hα0 hdens
  refine ⟨W, hW_ne, hW_comp, hW_card, fun w hw => ?_⟩
  let _ : Fintype W.dir := Fintype.ofFinite W.dir
  have hre : α ^ 7 / 256 ≤ (cubeDualDiagOn W.dir (indicatorC A) w).re := by
    convert (hW_rob w hw).1
  refine ⟨hre, ?_⟩
  have hpos : (0 : ℝ) < (cubeDualDiagOn W.dir (indicatorC A) w).re :=
    lt_of_lt_of_le (by positivity) hre
  have hne : (∑ x : Fin 3 → W.dir,
      indicatorC A (w + (x 0).val) * indicatorC A (w + (x 1).val) *
      indicatorC A (w + (x 2).val) * indicatorC A (w + (x 0).val + (x 1).val) *
      indicatorC A (w + (x 0).val + (x 2).val) * indicatorC A (w + (x 1).val + (x 2).val) *
      indicatorC A (w + (x 0).val + (x 1).val + (x 2).val)) ≠ 0 := by
    intro h0
    have hcz : cubeDualDiagOn W.dir (indicatorC A) w = 0 := by
      unfold cubeDualDiagOn cubeDualOn
      rw [Fintype.expect_eq_sum_div_card, h0, zero_div]
    rw [hcz, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, _, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hmem : ∀ z : Fin n → ZMod 2, indicatorC A z ≠ 0 → z ∈ A := fun z hz => by
    by_contra hnot
    exact hz (by simp [indicatorC, hnot])
  simp only [mul_ne_zero_iff] at hxne
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h12⟩, h13⟩, h23⟩, h123⟩ := hxne
  exact ⟨(x 0).val, (x 1).val, (x 2).val, hmem _ h0, hmem _ h1, hmem _ h2,
    hmem _ h12, hmem _ h13, hmem _ h23, hmem _ h123,
    fun Q => Q.seven_point_recovery w (x 0).val (x 1).val (x 2).val⟩

/-- **Conditional §4 Polynomial-Codimension 7-Point Cube Sampler** (conditional reduction for
TR26-360 Theorem 4.8 / `thm:QBogoAlgo` over `𝔽₂ⁿ`): assuming `RelativeU3InverseHypothesis C₀ k₀`
(whose unconditional proof is tracked in `#18399`), produces a nonempty quadratic variety `W` of
polynomial codimension `W.quadCount ≤ T`, `W.linCodim ≤ C * T * (T + K)` where every `w ∈ W` has
punctured-cube density `≥ (α⁷ / 4) · 2 ^ (-3 d₁ - 6 d₂)` in `(A ∩ W)⁷` and admits a 7-point cube
in `(A ∩ W)⁷` recovering `Q.eval w` for every `Q : QuadMap (ZMod 2) n`. -/
theorem algorithmic_quad_bogolyubov_sampler_of_relative_u3_inverse {C₀ k₀ n : ℕ}
    (hInv : RelativeU3InverseHypothesis C₀ k₀) (A : Finset (Fin n → ZMod 2))
    {α : ℝ} (hα0 : 0 < α) (hdens : α ≤ (A.card : ℝ) / (2 : ℝ) ^ n) :
    let ε := α ^ 7 / 112
    let C := max C₀ 40
    let K := Nat.clog 2 (Nat.ceil (1 / ε) + 1)
    let T := Nat.floor (4 / ε ^ k₀) + 1
    ∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      W.RankAtLeast (C * (W.quadCount + K)) ∧
      W.quadCount ≤ T ∧
      W.linCodim ≤ C * T * (T + K) ∧
      ∀ w ∈ W.carrier,
        (α ^ 7 / 4) * (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) ≤
          (puncturedCubeExpectDiag
            (fun x => indicatorC A (x + w) * indicatorC (W.translate w).carrier x)).re ∧
        ∃ x₁ x₂ x₃ : Fin n → ZMod 2,
          w + x₁ ∈ A ∩ W.carrier ∧ w + x₂ ∈ A ∩ W.carrier ∧ w + x₃ ∈ A ∩ W.carrier ∧
          w + x₁ + x₂ ∈ A ∩ W.carrier ∧ w + x₁ + x₃ ∈ A ∩ W.carrier ∧
          w + x₂ + x₃ ∈ A ∩ W.carrier ∧ w + x₁ + x₂ + x₃ ∈ A ∩ W.carrier ∧
          ∀ Q : QuadMap (ZMod 2) n,
            Q.eval w =
              Q.eval (w + x₁) + Q.eval (w + x₂) + Q.eval (w + x₃) +
              Q.eval (w + x₁ + x₂) + Q.eval (w + x₁ + x₃) + Q.eval (w + x₂ + x₃) +
              Q.eval (w + x₁ + x₂ + x₃) := by
  classical
  intro ε C K T
  obtain ⟨W, hW_ne, hW_r, hW_q, hW_l, hW_rob⟩ :=
    robust_quadratic_bogolyubov_of_relative_u3_inverse hInv A hα0 hdens
  refine ⟨W, hW_ne, hW_r, hW_q, hW_l, fun w hw => ⟨hW_rob w hw, ?_⟩⟩
  have hpos : (0 : ℝ) < (puncturedCubeExpectDiag
      (fun x => indicatorC A (x + w) * indicatorC (W.translate w).carrier x)).re :=
    lt_of_lt_of_le (by positivity) (hW_rob w hw)
  let g : (Fin n → ZMod 2) → ℂ :=
    fun x => indicatorC A (x + w) * indicatorC (W.translate w).carrier x
  have hne : (∑ x : Fin 3 → (Fin n → ZMod 2),
      g (x 0) * g (x 1) * g (x 2) * g (x 0 + x 1) * g (x 0 + x 2) *
      g (x 1 + x 2) * g (x 0 + x 1 + x 2)) ≠ 0 := by
    intro h0
    have hcz : puncturedCubeExpectDiag g = 0 := by
      unfold puncturedCubeExpectDiag puncturedCubeExpect
      rw [Fintype.expect_eq_sum_div_card, h0, zero_div]
    rw [hcz, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, _, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hmem : ∀ y : Fin n → ZMod 2, g y ≠ 0 → w + y ∈ A ∩ W.carrier := fun y hy => by
    dsimp only [g] at hy
    rw [mul_ne_zero_iff] at hy
    have hA : w + y ∈ A := by
      by_contra hnot
      exact hy.1 (by simp [indicatorC, add_comm y w, hnot])
    have hW : w + y ∈ W.carrier := by
      by_contra hnot
      have hnt : y ∉ (W.translate w).carrier := by
        rw [QuadraticVariety.mem_carrier_translate, add_comm]
        exact hnot
      exact hy.2 (by simp [indicatorC, hnt])
    exact mem_inter.mpr ⟨hA, hW⟩
  simp only [mul_ne_zero_iff] at hxne
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h12⟩, h13⟩, h23⟩, h123⟩ := hxne
  have e12 : w + (x 0 + x 1) = w + x 0 + x 1 := by abel
  have e13 : w + (x 0 + x 2) = w + x 0 + x 2 := by abel
  have e23 : w + (x 1 + x 2) = w + x 1 + x 2 := by abel
  have e123 : w + (x 0 + x 1 + x 2) = w + x 0 + x 1 + x 2 := by abel
  exact ⟨x 0, x 1, x 2, hmem _ h0, hmem _ h1, hmem _ h2, e12 ▸ hmem _ h12, e13 ▸ hmem _ h13,
    e23 ▸ hmem _ h23, e123 ▸ hmem _ h123,
    fun Q => Q.seven_point_recovery w (x 0) (x 1) (x 2)⟩

/-- **Amplification error bound for Algorithm 4 (TR26-360 §7.2)**:
if each iteration succeeds with probability at least `κ / 2` (`0 < κ ≤ 1`) and the one-sided
verifier accepts any wrong candidate with probability at most `δ / (2 R)`, then for
`R ≥ 1` with `(2 / κ) * log (2 / δ) ≤ R`, the total failure probability satisfies
`(1 - κ / 2) ^ R + R * (δ / (2 * R)) ≤ δ`. -/
theorem wc_to_ac_amplification_err_le {κ δ : ℝ} {R : ℕ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hδ0 : 0 < δ) (hR1 : 1 ≤ R) (hR : (2 / κ) * Real.log (2 / δ) ≤ (R : ℝ)) :
    (1 - κ / 2) ^ R + (R : ℝ) * (δ / (2 * (R : ℝ))) ≤ δ := by
  have hR0 : (0 : ℝ) < R := by positivity
  have h1 : (1 - κ / 2) ^ R ≤ Real.exp (-((R : ℝ) * (κ / 2))) := by
    calc (1 - κ / 2) ^ R ≤ (Real.exp (-(κ / 2))) ^ R := by
            refine pow_le_pow_left₀ (by linarith) ?_ R
            simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(κ / 2))
      _ = Real.exp (-((R : ℝ) * (κ / 2))) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have h2 : Real.exp (-((R : ℝ) * (κ / 2))) ≤ δ / 2 := by
    have h2δ : (0 : ℝ) < 2 / δ := by positivity
    have hlog : Real.log (2 / δ) ≤ (R : ℝ) * (κ / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hR (show 0 ≤ κ / 2 by positivity)
      have hL : (κ / 2) * ((2 / κ) * Real.log (2 / δ)) = Real.log (2 / δ) := by field_simp
      linarith
    have hinv : δ / 2 = (2 / δ)⁻¹ := by field_simp
    rw [hinv, ← Real.exp_log h2δ, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have h3 : (R : ℝ) * (δ / (2 * (R : ℝ))) = δ / 2 := by field_simp
  linarith

/-- Single-iteration exact-oracle success constant `κ_α = (2 / 5) * (α / 8) ^ 7` from
Algorithm 4 (`(2/3) * (2/3) * (9/10) * (α/8)^7`, TR26-360 §7.2). -/
noncomputable def wcToAcIterSuccess (α : ℝ) : ℝ :=
  (2 / 5 : ℝ) * (α / 8) ^ 7

/-- Shared reduction core assembling verified good-set bounds, 7-point cube shift recovery,
amplification error `≤ δ`, and one-sided `Q_verify` completeness/soundness from any Bogolyubov
punctured-cube witness on `W`. -/
private theorem wc_to_ac_reduction_of_cube_witness {n : ℕ} (hn : 0 < n) (Q : QuadMap (ZMod 2) n)
    (p a r : (Fin n → ZMod 2) → ℝ) {α δ : ℝ}
    (hα0 : 0 < α) (hδ0 : 0 < δ)
    (ha_lo : ∀ z, p z ≤ a z) (ha_hi : ∀ z, a z ≤ p z + α / 8)
    (ha_le1 : ∀ z, a z ≤ 1) (hp_avg : α ≤ 𝔼 z : Fin n → ZMod 2, p z)
    (hr_lo : ∀ z, α / 4 ≤ r z) (hr_hi : ∀ z, r z ≤ α / 2)
    (W : QuadraticVariety n)
    (hW_samp : ∀ y ∈ W.carrier,
      ∃ x₁ x₂ x₃ : Fin n → ZMod 2,
        y + x₁ ∈ verifiedGoodSet a r ∧ y + x₂ ∈ verifiedGoodSet a r ∧
        y + x₃ ∈ verifiedGoodSet a r ∧ y + x₁ + x₂ ∈ verifiedGoodSet a r ∧
        y + x₁ + x₃ ∈ verifiedGoodSet a r ∧ y + x₂ + x₃ ∈ verifiedGoodSet a r ∧
        y + x₁ + x₂ + x₃ ∈ verifiedGoodSet a r ∧
        ∀ Q' : QuadMap (ZMod 2) n,
          Q'.eval y =
            Q'.eval (y + x₁) + Q'.eval (y + x₂) + Q'.eval (y + x₃) +
            Q'.eval (y + x₁ + x₂) + Q'.eval (y + x₁ + x₃) + Q'.eval (y + x₂ + x₃) +
            Q'.eval (y + x₁ + x₂ + x₃)) :
    let κ := wcToAcIterSuccess α
    let R := max 1 (Nat.ceil ((2 / κ) * Real.log (2 / δ)))
    let A := verifiedGoodSet a r
    α / 2 ≤ (A.card : ℝ) / (2 : ℝ) ^ n ∧
    (∀ z ∈ A, α / 8 ≤ p z) ∧
    (∀ x : Fin n → ZMod 2, ∀ s : Fin n → ZMod 2, x + s ∈ W.carrier →
      ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : Fin n → ZMod 2,
        a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧ a₄ ∈ A ∧ a₅ ∈ A ∧ a₆ ∈ A ∧ a₇ ∈ A ∧
        (α / 8) ^ 7 ≤ p a₁ * p a₂ * p a₃ * p a₄ * p a₅ * p a₆ * p a₇ ∧
        Q.shiftRecover x
          (Q.eval a₁ + Q.eval a₂ + Q.eval a₃ + Q.eval a₄ + Q.eval a₅ + Q.eval a₆ + Q.eval a₇)
          s = Q.eval x) ∧
    (1 - κ / 2) ^ R + (R : ℝ) * (δ / (2 * (R : ℝ))) ≤ δ ∧
    (∀ x b : Fin n → ZMod 2,
      (Q.eval x = b → quadVerifyRejectProb Q x b (quadVerifyReps (δ / (2 * (R : ℝ)))) = 0) ∧
      (Q.eval x ≠ b →
        1 - δ / (2 * (R : ℝ)) ≤
          quadVerifyRejectProb Q x b (quadVerifyReps (δ / (2 * (R : ℝ)))))) := by
  intro κ R A
  obtain ⟨hdens, hqual⟩ :=
    verified_goodSet_density_and_quality p a r hα0 ha_lo ha_hi ha_le1 hp_avg hr_lo hr_hi
  have hα1 : α ≤ 1 := by
    have ha_avg : α ≤ 𝔼 z : Fin n → ZMod 2, a z :=
      hp_avg.trans (Finset.expect_le_expect fun z _ => ha_lo z)
    have ha_le : 𝔼 z : Fin n → ZMod 2, a z ≤ 1 :=
      (Finset.expect_le_expect fun z _ => ha_le1 z).trans_eq
        (Finset.expect_const Finset.univ_nonempty (1 : ℝ))
    linarith
  have hκ0 : 0 < κ := by unfold κ wcToAcIterSuccess; positivity
  have hκ1 : κ ≤ 1 := by
    unfold κ wcToAcIterSuccess
    have h1 : (α / 8) ^ 7 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    nlinarith
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_ge : (2 / κ) * Real.log (2 / δ) ≤ (R : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hR0 : (0 : ℝ) < R := by positivity
  refine ⟨hdens, hqual, fun x s hxs => ?_,
    wc_to_ac_amplification_err_le hκ0 hκ1 hδ0 hR1 hR_ge,
    fun x b => ⟨fun heq => quadVerify_completeness hn Q x b _ heq,
      fun hne => quadVerify_soundness hn Q x b (by positivity) hne⟩⟩
  obtain ⟨x₁, x₂, x₃, h1, h2, h3, h12, h13, h23, h123, hrec⟩ := hW_samp (x + s) hxs
  refine ⟨x + s + x₁, x + s + x₂, x + s + x₃, x + s + x₁ + x₂, x + s + x₁ + x₃,
    x + s + x₂ + x₃, x + s + x₁ + x₂ + x₃, h1, h2, h3, h12, h13, h23, h123,
    pow_seven_le_mul_seven (by positivity) (hqual _ h1) (hqual _ h2) (hqual _ h3)
      (hqual _ h12) (hqual _ h13) (hqual _ h23) (hqual _ h123), ?_⟩
  rw [← hrec Q, QuadMap.shiftRecover_eq]

/-- **Unconditional Exponential-Complexity `𝔽₂ⁿ` Quantum WC→AC Reduction Core** (weakening of
TR26-360 Theorem 7.1 / `thm:WCAC`): restricted to `p = 2` (`𝔽₂ⁿ`) and consuming Layer A's
`robust_quadratic_bogolyubov_f2_exp`, the variety complexity bound
`quadBogolyubovExpComplexity (α / 2)` is **exponential** (`2 ^ (Ω(α ^ (-4480)))`) rather than
`poly(1 / α)` (upgrading to `poly(1 / α)` and general `p` is tracked in `#18399`; see
`quantum_wc_to_ac_reduction_of_relative_u3_inverse` for the conditional polynomial-codimension
version). Bundles the verified good-set density/quality, Bogolyubov 7-point recovery, sparse-shift
recovery, amplification error bound `≤ δ`, and one-sided `Q_verify` completeness/soundness. -/
theorem quantum_wc_to_ac_reduction_f2_exp {n : ℕ} (hn : 0 < n) (Q : QuadMap (ZMod 2) n)
    (p a r : (Fin n → ZMod 2) → ℝ) {α δ : ℝ}
    (hα0 : 0 < α) (hδ0 : 0 < δ)
    (ha_lo : ∀ z, p z ≤ a z) (ha_hi : ∀ z, a z ≤ p z + α / 8)
    (ha_le1 : ∀ z, a z ≤ 1) (hp_avg : α ≤ 𝔼 z : Fin n → ZMod 2, p z)
    (hr_lo : ∀ z, α / 4 ≤ r z) (hr_hi : ∀ z, r z ≤ α / 2) :
    let κ := wcToAcIterSuccess α
    let R := max 1 (Nat.ceil ((2 / κ) * Real.log (2 / δ)))
    let A := verifiedGoodSet a r
    α / 2 ≤ (A.card : ℝ) / (2 : ℝ) ^ n ∧
    (∀ z ∈ A, α / 8 ≤ p z) ∧
    (∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      W.complexity ≤ quadBogolyubovExpComplexity (α / 2) ∧
      ∀ x : Fin n → ZMod 2, ∀ s : Fin n → ZMod 2, x + s ∈ W.carrier →
        ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : Fin n → ZMod 2,
          a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧ a₄ ∈ A ∧ a₅ ∈ A ∧ a₆ ∈ A ∧ a₇ ∈ A ∧
          (α / 8) ^ 7 ≤ p a₁ * p a₂ * p a₃ * p a₄ * p a₅ * p a₆ * p a₇ ∧
          Q.shiftRecover x
            (Q.eval a₁ + Q.eval a₂ + Q.eval a₃ + Q.eval a₄ + Q.eval a₅ + Q.eval a₆ + Q.eval a₇)
            s = Q.eval x) ∧
    (1 - κ / 2) ^ R + (R : ℝ) * (δ / (2 * (R : ℝ))) ≤ δ ∧
    (∀ x b : Fin n → ZMod 2,
      (Q.eval x = b → quadVerifyRejectProb Q x b (quadVerifyReps (δ / (2 * (R : ℝ)))) = 0) ∧
      (Q.eval x ≠ b →
        1 - δ / (2 * (R : ℝ)) ≤
          quadVerifyRejectProb Q x b (quadVerifyReps (δ / (2 * (R : ℝ)))))) := by
  have hdens := (verified_goodSet_density_and_quality p a r hα0 ha_lo ha_hi ha_le1
    hp_avg hr_lo hr_hi).1
  obtain ⟨W, hW_ne, hW_comp, _, hW_samp⟩ :=
    algorithmic_quad_bogolyubov_sampler_f2_exp (verifiedGoodSet a r) (by positivity) hdens
  obtain ⟨hd, hq, hrec, hamp, hver⟩ := wc_to_ac_reduction_of_cube_witness hn Q p a r hα0 hδ0
    ha_lo ha_hi ha_le1 hp_avg hr_lo hr_hi W fun y hy => by
      obtain ⟨_, rest⟩ := hW_samp y hy; exact rest
  exact ⟨hd, hq, ⟨W, hW_ne, hW_comp, hrec⟩, hamp, hver⟩

/-- **Conditional §7 Polynomial-Codimension `𝔽₂ⁿ` Quantum WC→AC Reduction Core** (conditional
reduction for TR26-360 Theorem 7.1 / `thm:WCAC`): assuming `RelativeU3InverseHypothesis C₀ k₀`
(whose unconditional proof is tracked in `#18399`), delivers the exact same reduction guarantees as
`quantum_wc_to_ac_reduction_f2_exp` with polynomial variety codimension
`W.quadCount ≤ T`, `W.linCodim ≤ C * T * (T + K)` (`d₁ + d₂ = O(C · poly(1 / α))`). -/
theorem quantum_wc_to_ac_reduction_of_relative_u3_inverse {C₀ k₀ n : ℕ}
    (hInv : RelativeU3InverseHypothesis C₀ k₀) (hn : 0 < n) (Q : QuadMap (ZMod 2) n)
    (p a r : (Fin n → ZMod 2) → ℝ) {α δ : ℝ}
    (hα0 : 0 < α) (hδ0 : 0 < δ)
    (ha_lo : ∀ z, p z ≤ a z) (ha_hi : ∀ z, a z ≤ p z + α / 8)
    (ha_le1 : ∀ z, a z ≤ 1) (hp_avg : α ≤ 𝔼 z : Fin n → ZMod 2, p z)
    (hr_lo : ∀ z, α / 4 ≤ r z) (hr_hi : ∀ z, r z ≤ α / 2) :
    let κ := wcToAcIterSuccess α
    let R := max 1 (Nat.ceil ((2 / κ) * Real.log (2 / δ)))
    let A := verifiedGoodSet a r
    let ε := (α / 2) ^ 7 / 112
    let C := max C₀ 40
    let K := Nat.clog 2 (Nat.ceil (1 / ε) + 1)
    let T := Nat.floor (4 / ε ^ k₀) + 1
    α / 2 ≤ (A.card : ℝ) / (2 : ℝ) ^ n ∧
    (∀ z ∈ A, α / 8 ≤ p z) ∧
    (∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      W.RankAtLeast (C * (W.quadCount + K)) ∧
      W.quadCount ≤ T ∧
      W.linCodim ≤ C * T * (T + K) ∧
      ∀ x : Fin n → ZMod 2, ∀ s : Fin n → ZMod 2, x + s ∈ W.carrier →
        ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : Fin n → ZMod 2,
          a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧ a₄ ∈ A ∧ a₅ ∈ A ∧ a₆ ∈ A ∧ a₇ ∈ A ∧
          (α / 8) ^ 7 ≤ p a₁ * p a₂ * p a₃ * p a₄ * p a₅ * p a₆ * p a₇ ∧
          Q.shiftRecover x
            (Q.eval a₁ + Q.eval a₂ + Q.eval a₃ + Q.eval a₄ + Q.eval a₅ + Q.eval a₆ + Q.eval a₇)
            s = Q.eval x) ∧
    (1 - κ / 2) ^ R + (R : ℝ) * (δ / (2 * (R : ℝ))) ≤ δ ∧
    (∀ x b : Fin n → ZMod 2,
      (Q.eval x = b → quadVerifyRejectProb Q x b (quadVerifyReps (δ / (2 * (R : ℝ)))) = 0) ∧
      (Q.eval x ≠ b →
        1 - δ / (2 * (R : ℝ)) ≤
          quadVerifyRejectProb Q x b (quadVerifyReps (δ / (2 * (R : ℝ)))))) := by
  have hdens := (verified_goodSet_density_and_quality p a r hα0 ha_lo ha_hi ha_le1
    hp_avg hr_lo hr_hi).1
  obtain ⟨W, hW_ne, hW_r, hW_q, hW_l, hW_samp⟩ :=
    algorithmic_quad_bogolyubov_sampler_of_relative_u3_inverse hInv (verifiedGoodSet a r)
      (by positivity) hdens
  obtain ⟨hd, hq, hrec, hamp, hver⟩ := wc_to_ac_reduction_of_cube_witness hn Q p a r hα0 hδ0
    ha_lo ha_hi ha_le1 hp_avg hr_lo hr_hi W fun y hy => by
      obtain ⟨_, x₁, x₂, x₃, h1, h2, h3, h12, h13, h23, h123, hrec⟩ := hW_samp y hy
      exact ⟨x₁, x₂, x₃, (mem_inter.mp h1).1, (mem_inter.mp h2).1, (mem_inter.mp h3).1,
        (mem_inter.mp h12).1, (mem_inter.mp h13).1, (mem_inter.mp h23).1,
        (mem_inter.mp h123).1, hrec⟩
  exact ⟨hd, hq, ⟨W, hW_ne, hW_r, hW_q, hW_l, hrec⟩, hamp, hver⟩

/-! ### Part 2: Classical Non-Uniform WC→AC for Degree-`d` Maps (TR26-360 Appendix A.1) -/

/-- **Lemma A.2 (`lem:fromTVtoNU`) of TR26-360**: fixing the best randomness string `r*` turns a
randomized algorithm `B(x, r)` (with Trevisan–Vadhan advice determined by `r`) into a
deterministic non-uniform algorithm `C(x) = B(x, r*)` with at least the same average-case success
probability. -/
theorem from_tv_advice_to_nonuniform {X R Y : Type*} [Fintype X] [Fintype R] [Nonempty R]
    [DecidableEq Y] (f : X → Y) (B : X → R → Y) :
    ∃ r₀ : R,
      (𝔼 r : R, 𝔼 x : X, if B x r = f x then (1 : ℝ) else 0) ≤
        𝔼 x : X, if B x r₀ = f x then (1 : ℝ) else 0 := by
  let g : R → ℝ := fun r => 𝔼 x : X, if B x r = f x then (1 : ℝ) else 0
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image (univ : Finset R) g Finset.univ_nonempty
  refine ⟨r₀, ?_⟩
  exact (Finset.expect_le_expect fun r _ => hr₀ r (mem_univ r)).trans_eq
    (Finset.expect_const Finset.univ_nonempty (g r₀))

/-- **Freivalds dot-product collision probability over any finite field `F`**: if `v ≠ y` in
`Fin n → F`, then `|{r | r ⬝ᵥ v = r ⬝ᵥ y}| = |F| ^ (n - 1)`, i.e., collision probability is
exactly `1 / |F|`. -/
private theorem card_dotProduct_eq_of_ne {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {v y : Fin n → F} (hne : v ≠ y) :
    ((univ.filter fun r : Fin n → F => dotProduct r v = dotProduct r y).card : ℝ) /
      (Fintype.card F : ℝ) ^ n = 1 / (Fintype.card F : ℝ) := by
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v i₀ - y i₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hne (funext fun i => sub_eq_zero.mp (h i))
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i₀))
  let φ : (Fin n → F) →ₗ[F] F :=
    { toFun := fun r => dotProduct r (v - y)
      map_add' := fun r₁ r₂ => add_dotProduct r₁ r₂ (v - y)
      map_smul' := fun c r => smul_dotProduct c r (v - y) }
  have hsurj : Function.Surjective φ := fun c =>
    ⟨Pi.single i₀ (c * (v i₀ - y i₀)⁻¹), by
      simp [φ, dotProduct, Pi.single_apply, mul_assoc, inv_mul_cancel₀ hi₀]⟩
  have hker_dim : Module.finrank F (LinearMap.ker φ) = n - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    omega
  have hker_card : (univ.filter fun r : Fin n → F => dotProduct r v = dotProduct r y).card =
      Fintype.card F ^ (n - 1) := by
    let _ : Fintype (LinearMap.ker φ) := Fintype.ofFinite (LinearMap.ker φ)
    have hset : (univ.filter fun r : Fin n → F => dotProduct r v = dotProduct r y).card =
        Fintype.card (LinearMap.ker φ) := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨r, hr⟩ => ⟨r, by
            rw [LinearMap.mem_ker]
            change dotProduct r (v - y) = 0
            rw [dotProduct_sub, sub_eq_zero]
            exact hr⟩
          invFun := fun ⟨r, hr⟩ => ⟨r, by
            rw [LinearMap.mem_ker] at hr
            change dotProduct r (v - y) = 0 at hr
            rw [dotProduct_sub, sub_eq_zero] at hr
            exact hr⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hset, Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker φ), hker_dim]
  rw [hker_card, Nat.cast_pow]
  have hF0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpow : (Fintype.card F : ℝ) ^ n =
      (Fintype.card F : ℝ) ^ (n - 1) * (Fintype.card F : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow]; field_simp

/-- **Lemma A.3 (`lem:verification`) of TR26-360 — Verification of polynomial map evaluation with
Trevisan–Vadhan advice**: repeating the random linear-combination check `k = ⌈log_{|F|}(1 / ε)⌉`
times accepts every valid evaluation `y = p(x)` with probability `1` and rejects every invalid
`y ≠ p(x)` with probability at least `1 - ε`. -/
theorem freivalds_poly_verification {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (v y : Fin n → F) {ε : ℝ} (hε : 0 < ε) :
    let k := Nat.clog (Fintype.card F) (Nat.ceil (1 / ε))
    let acceptOne : ℝ :=
      ((univ.filter fun r : Fin n → F => dotProduct r v = dotProduct r y).card : ℝ) /
        (Fintype.card F : ℝ) ^ n
    (y = v → acceptOne ^ k = 1) ∧
    (y ≠ v → acceptOne ^ k ≤ ε) := by
  intro k acceptOne
  have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hF0 : (0 : ℝ) < Fintype.card F := by positivity
  refine ⟨fun heq => ?_, fun hne => ?_⟩
  · subst heq
    have h1 : acceptOne = 1 := by
      dsimp only [acceptOne]
      simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow]
      exact div_self (by positivity)
    rw [h1, one_pow]
  · have h1 : acceptOne = 1 / (Fintype.card F : ℝ) := card_dotProduct_eq_of_ne hne.symm
    rw [h1, one_div, inv_pow, inv_le_comm₀ (by positivity) hε]
    have hclog : Nat.ceil (1 / ε) ≤ Fintype.card F ^ k := Nat.le_pow_clog hF2 _
    simpa [one_div] using (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hclog)

/-- **Lemma A.4 (`lem:TV`) of TR26-360 — Amplifying average-case success via Trevisan–Vadhan
advice**: repeating `t` shifted evaluations `A(x + r_j) - Δ_{r_j} p(x)` with verification error
`β / (2 t)` achieves total error at most `(1 - α) ^ t + t * (β / (2 t)) ≤ β` whenever
`t ≥ 1` and `Real.log (2 / β) ≤ t * α`. -/
theorem tv_advice_amplification {α β : ℝ} {t : ℕ} (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (ht1 : 1 ≤ t) (ht : Real.log (2 / β) ≤ (t : ℝ) * α) :
    (1 - α) ^ t + (t : ℝ) * (β / (2 * (t : ℝ))) ≤ β := by
  have ht0 : (0 : ℝ) < t := by positivity
  have h1 : (1 - α) ^ t ≤ Real.exp (-((t : ℝ) * α)) := by
    calc (1 - α) ^ t ≤ (Real.exp (-α)) ^ t := by
            refine pow_le_pow_left₀ (by linarith) ?_ t
            simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-α)
      _ = Real.exp (-((t : ℝ) * α)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have h2 : Real.exp (-((t : ℝ) * α)) ≤ β / 2 := by
    have h2β : (0 : ℝ) < 2 / β := by positivity
    have hinv : β / 2 = (2 / β)⁻¹ := by field_simp
    rw [hinv, ← Real.exp_log h2β, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have h3 : (t : ℝ) * (β / (2 * (t : ℝ))) = β / 2 := by field_simp
  linarith

/-- Splitting a sum over subsets `S : Finset (Fin (d + 2))` according to membership of
`Fin.last (d + 1)` via `Fin.castSuccEmb`. -/
private theorem sum_finset_fin_succ_split {d : ℕ} {R : Type*} [AddCommMonoid R]
    (f : Finset (Fin (d + 2)) → R) :
    (∑ S : Finset (Fin (d + 2)), f S) =
      (∑ T : Finset (Fin (d + 1)), f (T.map Fin.castSuccEmb)) +
      ∑ T : Finset (Fin (d + 1)), f (insert (Fin.last (d + 1)) (T.map Fin.castSuccEmb)) := by
  classical
  let last : Fin (d + 2) := Fin.last (d + 1)
  let e : Finset (Fin (d + 1)) × Bool ≃ Finset (Fin (d + 2)) :=
    { toFun := fun p =>
        if p.2 then insert last (p.1.map Fin.castSuccEmb) else p.1.map Fin.castSuccEmb
      invFun := fun S => (S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h),
        decide (last ∈ S))
      left_inv := fun ⟨T, b⟩ => Prod.ext
        (by ext i; cases b <;> simp [last, Fin.castSucc_ne_last])
        (by cases b <;> simp [last, Fin.castSucc_ne_last])
      right_inv := fun S => by
        ext j; by_cases hmem : last ∈ S
        · simp only [hmem, decide_true, ↓reduceIte, mem_insert, mem_map]
          exact ⟨fun h => h.elim (· ▸ hmem) (fun ⟨a, ha, e⟩ => e ▸ Finset.mem_preimage.mp ha),
            fun hj => by
              by_cases hjl : j = last
              · exact Or.inl hjl
              · exact Or.inr ⟨j.castPred hjl, Finset.mem_preimage.mpr (by
                  simpa [Fin.castSucc_castPred] using hj), Fin.castSucc_castPred j hjl⟩⟩
        · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, mem_map]
          exact ⟨fun ⟨a, ha, e⟩ => e ▸ Finset.mem_preimage.mp ha, fun hj => by
            have hne : j ≠ last := fun h => hmem (h ▸ hj)
            exact ⟨j.castPred hne, Finset.mem_preimage.mpr (by
              simpa [Fin.castSucc_castPred] using hj), Fin.castSucc_castPred j hne⟩⟩ }
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true,
    Finset.sum_add_distrib, add_comm]
  rfl

/-- **Equation `eq:incl-excl` of TR26-360 (Appendix A.1)**: for any commutative ring `R`, any
polynomial `p : MvPolynomial (Fin n) R` of total degree at most `d`, and any `x, r_0, …, r_d ∈ R^n`,
`∑_{S ⊆ Fin (d + 1)} (-1)^|S| · p(x + ∑_{i ∈ S} r_i) = 0`. -/
theorem poly_degree_inclusion_exclusion {n : ℕ} {R : Type*} [CommRing R] :
    ∀ (d : ℕ) (p : MvPolynomial (Fin n) R), p.totalDegree ≤ d →
      ∀ (x : Fin n → R) (r : Fin (d + 1) → (Fin n → R)),
        ∑ S : Finset (Fin (d + 1)),
          (-1 : R) ^ S.card * MvPolynomial.eval (x + ∑ i ∈ S, r i) p = 0
  | 0, p, hp, x, r => by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp),
      show (univ : Finset (Finset (Fin 1))) = {∅, {0}} by decide,
      Finset.sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0})]
    simp
  | d + 1, p, hp, x, r => by
    let last : Fin (d + 2) := Fin.last (d + 1)
    let r' : Fin (d + 1) → (Fin n → R) := fun i => r i.castSucc
    have hsplit : (∑ S : Finset (Fin (d + 2)),
          (-1 : R) ^ S.card * MvPolynomial.eval (x + ∑ i ∈ S, r i) p) =
        - ∑ T : Finset (Fin (d + 1)), (-1 : R) ^ T.card *
            MvPolynomial.eval (x + ∑ i ∈ T, r' i) (translatePoly (r last) p - p) := by
      rw [sum_finset_fin_succ_split, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hnot : last ∉ T.map Fin.castSuccEmb := by simp [last, Fin.castSucc_ne_last]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.sum_insert hnot,
        Finset.sum_map, pow_succ, map_sub, eval_translatePoly,
        show r last + (x + ∑ i ∈ T, r' i) = x + (r last + ∑ i ∈ T, r i.castSucc) by
          dsimp only [r']; abel]
      simp only [Fin.coe_castSuccEmb, r']; ring
    rw [hsplit, poly_degree_inclusion_exclusion d (translatePoly (r last) p - p)
      (totalDegree_translatePoly_sub_le (r last) p hp) x r', neg_zero]

/-- Uniformity of a nonempty random subset sum `x + ∑_{i ∈ S} r_i` over `r : Fin m → Fin n → F`:
for any nonempty `S : Finset (Fin m)` and any `f : (Fin n → F) → ℝ`,
`𝔼_r f (x + ∑_{i ∈ S} r_i) = 𝔼_y f y`. -/
private theorem expect_add_sum_subset_eq {n m : ℕ} {F : Type*} [AddCommGroup F] [Fintype F]
    {S : Finset (Fin m)} (hS : S.Nonempty) (x : Fin n → F) (f : (Fin n → F) → ℝ) :
    (𝔼 r : Fin m → (Fin n → F), f (x + ∑ i ∈ S, r i)) = 𝔼 y : Fin n → F, f y := by
  classical
  obtain ⟨i₀, hi₀⟩ := hS
  have her : ∀ (r : Fin m → Fin n → F) (v : Fin n → F),
      ∑ i ∈ S.erase i₀, Function.update r i₀ v i = ∑ i ∈ S.erase i₀, r i := fun r v =>
    Finset.sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 v r
  let e : (Fin m → (Fin n → F)) ≃ (Fin m → (Fin n → F)) :=
    { toFun := fun r => Function.update r i₀ (x + ∑ i ∈ S, r i)
      invFun := fun r => Function.update r i₀ (r i₀ - (x + ∑ i ∈ S.erase i₀, r i))
      left_inv := fun r => funext fun j => by
        dsimp only; by_cases hj : j = i₀
        · subst hj; rw [Function.update_self, Function.update_self, her,
            ← Finset.add_sum_erase S r hi₀]; abel
        · simp [hj]
      right_inv := fun r => funext fun j => by
        dsimp only; by_cases hj : j = i₀
        · subst hj; rw [Function.update_self, ← Finset.add_sum_erase S _ hi₀,
            Function.update_self, her]; abel
        · simp [hj] }
  rw [Fintype.expect_equiv e _ (fun r => f (r i₀)) (fun _ => by simp [e])]
  let split := Equiv.piSplitAt i₀ (fun _ : Fin m => Fin n → F)
  rw [Fintype.expect_equiv split (fun r => f (r i₀)) (fun p => f p.1) (fun _ => rfl)]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hc : (Fintype.card (∀ j : {j : Fin m // j ≠ i₀}, Fin n → F) : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Theorem A.1 (`thm:nonuniform`) of TR26-360 — Classical non-uniform WC→AC reduction for
degree-`d` polynomial maps**:
given a degree-`≤ d` polynomial map `P : Fin n → MvPolynomial (Fin n) F` over a finite field `F`
and a deterministic non-uniform solver `C : (Fin n → F) → (Fin n → F)` with average-case error
at most `δ / 2 ^ (d + 1)` (obtained via `tv_advice_amplification` + `from_tv_advice_to_nonuniform`),
the randomized self-corrector `x ↦ - ∑_{S ≠ ∅} (-1)^|S| · C(x + ∑_{i ∈ S} r_i)` computes `P(x)`
with probability at least `1 - δ` on EVERY worst-case input `x ∈ F^n`. -/
theorem classical_nonuniform_wc_to_ac {n d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Fin n → MvPolynomial (Fin n) F) (hdeg : ∀ j, (P j).totalDegree ≤ d)
    (C : (Fin n → F) → (Fin n → F)) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hC : ((univ.filter fun y : Fin n → F => C y ≠ fun j => MvPolynomial.eval y (P j)).card : ℝ) /
        (Fintype.card F : ℝ) ^ n ≤ δ / (2 : ℝ) ^ (d + 1))
    (x : Fin n → F) :
    let selfCorrect (r : Fin (d + 1) → (Fin n → F)) : Fin n → F :=
      fun j => - ∑ S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅,
        (-1 : F) ^ S.card * C (x + ∑ i ∈ S, r i) j
    1 - δ ≤
      𝔼 r : Fin (d + 1) → (Fin n → F),
        if selfCorrect r = (fun j => MvPolynomial.eval x (P j)) then (1 : ℝ) else 0 := by
  intro selfCorrect
  let evalP : (Fin n → F) → (Fin n → F) := fun y j => MvPolynomial.eval y (P j)
  let errInd : (Fin n → F) → ℝ := fun y => if C y ≠ evalP y then (1 : ℝ) else 0
  have hcorrect : ∀ r : Fin (d + 1) → (Fin n → F),
      (∀ S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅,
        C (x + ∑ i ∈ S, r i) = evalP (x + ∑ i ∈ S, r i)) →
      selfCorrect r = evalP x := fun r hgood => funext fun j => by
    have hsplit := Finset.add_sum_erase (univ : Finset (Finset (Fin (d + 1))))
      (fun S => (-1 : F) ^ S.card * MvPolynomial.eval (x + ∑ i ∈ S, r i) (P j)) (mem_univ ∅)
    rw [poly_degree_inclusion_exclusion d (P j) (hdeg j) x r] at hsplit
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.sum_empty, add_zero] at hsplit
    dsimp only [selfCorrect, evalP]
    rw [Finset.sum_congr rfl fun S hS => by rw [hgood S hS]]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hsplit)
  have herr_S : ∀ S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅,
      (𝔼 r : Fin (d + 1) → (Fin n → F), errInd (x + ∑ i ∈ S, r i)) ≤
      δ / (2 : ℝ) ^ (d + 1) := fun S hS => by
    rw [expect_add_sum_subset_eq (Finset.nonempty_of_ne_empty (mem_erase.mp hS).1) x errInd,
      Fintype.expect_eq_sum_div_card]
    dsimp only [errInd]
    rw [Finset.sum_boole, Fintype.card_fun, Fintype.card_fin]
    simpa [Nat.cast_pow] using hC
  have hbad : (𝔼 r : Fin (d + 1) → (Fin n → F),
        if selfCorrect r ≠ evalP x then (1 : ℝ) else 0) ≤ δ := by
    have hpt : ∀ r : Fin (d + 1) → (Fin n → F),
        (if selfCorrect r ≠ evalP x then (1 : ℝ) else 0) ≤
          ∑ S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅,
            errInd (x + ∑ i ∈ S, r i) := fun r => by
      by_cases hne : selfCorrect r ≠ evalP x
      · rw [ite_eq_left hne]
        have hex : ∃ S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅,
            C (x + ∑ i ∈ S, r i) ≠ evalP (x + ∑ i ∈ S, r i) := by
          by_contra hall; push Not at hall; exact hne (hcorrect r hall)
        obtain ⟨S₀, hS₀, hneS₀⟩ := hex
        have hle := Finset.single_le_sum (f := fun S => errInd (x + ∑ i ∈ S, r i))
          (fun _ _ => by dsimp only [errInd]; split_ifs <;> norm_num) hS₀
        dsimp only [errInd] at hle; rwa [ite_eq_left hneS₀] at hle
      · rw [ite_eq_right hne]
        exact Finset.sum_nonneg fun _ _ => by dsimp only [errInd]; split_ifs <;> norm_num
    calc (𝔼 r : Fin (d + 1) → (Fin n → F), if selfCorrect r ≠ evalP x then (1 : ℝ) else 0)
        ≤ 𝔼 r : Fin (d + 1) → (Fin n → F), ∑ S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅,
              errInd (x + ∑ i ∈ S, r i) := Finset.expect_le_expect fun r _ => hpt r
      _ = ∑ S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅,
            𝔼 r : Fin (d + 1) → (Fin n → F), errInd (x + ∑ i ∈ S, r i) :=
          Finset.expect_sum_comm _ _ _
      _ ≤ ∑ _S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅, (δ / (2 : ℝ) ^ (d + 1)) :=
          Finset.sum_le_sum fun S hS => herr_S S hS
      _ ≤ (2 : ℝ) ^ (d + 1) * (δ / (2 : ℝ) ^ (d + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_erase_le.trans_eq (by simp :
            (univ : Finset (Finset (Fin (d + 1)))).card = 2 ^ (d + 1)))
      _ = δ := by field_simp
  have hsum1 : (𝔼 r : Fin (d + 1) → (Fin n → F),
        if selfCorrect r = evalP x then (1 : ℝ) else 0) +
      (𝔼 r : Fin (d + 1) → (Fin n → F),
        if selfCorrect r ≠ evalP x then (1 : ℝ) else 0) = 1 := by
    rw [← Finset.expect_add_distrib]
    exact (Finset.expect_congr rfl fun r _ => by
      by_cases h : selfCorrect r = evalP x <;> simp [h]).trans
      (Finset.expect_const Finset.univ_nonempty (1 : ℝ))
  linarith

/-! ### Part 3: Unconditional Impossibility of Uniform Classical RSRs (Appendix A.2, Thm. A.5) -/

/-- Index type `(i, S)` of single-monomial degree-`d` polynomial maps `p_{i,S} : F^n → F^n`
(`p_i(x) = ∏_{s ∈ S} x_s`, `p_j = 0` for `j ≠ i`, TR26-360 §A.2). -/
abbrev MonomialIdx (n d : ℕ) := Fin n × {S : Finset (Fin n) // S.card = d}

/-- Cardinality of `MonomialIdx n d` is `n * Nat.choose n d`. -/
private theorem card_monomialIdx (n d : ℕ) :
    Fintype.card (MonomialIdx n d) = n * Nat.choose n d := by
  rw [Fintype.card_prod, Fintype.card_fin]
  congr 1
  have h : Fintype.card {S : Finset (Fin n) // S.card = d} =
      (Finset.powersetCard d (univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩
        invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Evaluation of the single-monomial polynomial map `p_{i,S} : F^n → F^n`. -/
def singleMonomialEval {n : ℕ} {F : Type*} [CommRing F]
    (i : Fin n) (S : Finset (Fin n)) (x : Fin n → F) : Fin n → F :=
  fun j => if j = i then ∏ s ∈ S, x s else 0

/-- At the all-ones vector `1^n`, `p_{i,S}(1^n) = e_i` (standard basis vector). -/
@[local simp]
private theorem singleMonomialEval_ones {n : ℕ} {F : Type*} [CommRing F]
    (i : Fin n) (S : Finset (Fin n)) :
    singleMonomialEval i S (fun _ => 1) = Pi.single i (1 : F) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [singleMonomialEval]
  · simp [singleMonomialEval, hji]

/-- **Validity of the constant-zero oracle `𝒪_0` for every `p_{i,S}` (TR26-360 §A.2)**:
for any finite field `F` and `d ≥ 1` with `|S| = d`,
`Pr_x[p_{i,S}(x) = 0] = 1 - (1 - 1 / |F|)^d ≥ 1 / |F|`. -/
theorem zero_oracle_valid_for_singleMonomial {n d : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hd : 1 ≤ d) (i : Fin n) {S : Finset (Fin n)} (hS : S.card = d) :
    (1 : ℝ) / (Fintype.card F : ℝ) ≤
      ((univ.filter fun x : Fin n → F => singleMonomialEval i S x = 0).card : ℝ) /
        (Fintype.card F : ℝ) ^ n := by
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  -- Nonzero evaluations occur iff `∀ s ∈ S, x s ≠ 0`.
  have hnz_eq : (univ.filter fun x : Fin n → F => singleMonomialEval i S x ≠ 0) =
      univ.filter fun x : Fin n → F => ∀ s ∈ S, x s ≠ 0 := by
    ext x
    simp only [mem_filter, mem_univ, true_and, ne_eq, funext_iff, Pi.zero_apply,
      singleMonomialEval]
    constructor
    · intro hne s hs hx0
      apply hne
      intro j
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left rfl]
        exact Finset.prod_eq_zero hs hx0
      · rw [ite_eq_right hji]
    · intro hall h0
      have hi := h0 i
      rw [ite_eq_left rfl] at hi
      exact (Finset.prod_ne_zero_iff.mpr hall) hi
  have hnz_card : (univ.filter fun x : Fin n → F => ∀ s ∈ S, x s ≠ 0).card =
      (Fintype.card F - 1) ^ d * Fintype.card F ^ (n - d) := by
    have hbij : (univ.filter fun x : Fin n → F => ∀ s ∈ S, x s ≠ 0).card =
        Fintype.card ((S → {a : F // a ≠ 0}) × (↥Sᶜ → F)) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ =>
            (fun s => ⟨x s.val, (mem_filter.mp hx).2 s.val s.property⟩,
             fun s => x s.val)
          invFun := fun (f, g) =>
            ⟨fun j => if h : j ∈ S then (f ⟨j, h⟩).val else g ⟨j, mem_compl.mpr h⟩,
             mem_filter.mpr ⟨mem_univ _, fun s hs => by
               dsimp only
               rw [dite_eq_left hs]
               exact (f ⟨s, hs⟩).property⟩⟩
          left_inv := fun ⟨x, _⟩ => by
            apply Subtype.ext
            ext j
            by_cases hj : j ∈ S <;> simp [hj]
          right_inv := fun (f, g) => by
            apply Prod.ext
            · ext s
              simp [s.property]
            · ext s
              have hns : s.val ∉ S := mem_compl.mp s.property
              simp [hns] }
    rw [hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hS]
    have hsub : Fintype.card {a : F // a ≠ 0} = Fintype.card F - 1 := by
      rw [Fintype.card_subtype]
      have hfilt : (univ.filter fun a : F => a ≠ 0) = univ.erase 0 := by
        ext a
        simp
      rw [hfilt, Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ]
    rw [hsub]
  have hpart : (univ.filter fun x : Fin n → F => singleMonomialEval i S x = 0).card +
      (univ.filter fun x : Fin n → F => singleMonomialEval i S x ≠ 0).card =
      Fintype.card F ^ n := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → F)))
      (p := fun x => singleMonomialEval i S x = 0)
    simpa [Fintype.card_fun, Fintype.card_fin] using h
  have hd_le_n : d ≤ n := hS ▸ (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hnz_div : ((univ.filter fun x : Fin n → F => singleMonomialEval i S x ≠ 0).card : ℝ) /
      (Fintype.card F : ℝ) ^ n = (1 - 1 / (Fintype.card F : ℝ)) ^ d := by
    rw [hnz_eq, hnz_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hpow : (Fintype.card F : ℝ) ^ n =
        (Fintype.card F : ℝ) ^ d * (Fintype.card F : ℝ) ^ (n - d) := by
      rw [← pow_add, Nat.add_sub_cancel' hd_le_n]
    rw [hpow, show (Fintype.card F : ℝ) - 1 = (1 - 1 / (Fintype.card F : ℝ)) * Fintype.card F by
      field_simp, mul_pow]
    field_simp
  have hzero_div : ((univ.filter fun x : Fin n → F => singleMonomialEval i S x = 0).card : ℝ) /
      (Fintype.card F : ℝ) ^ n = 1 - (1 - 1 / (Fintype.card F : ℝ)) ^ d := by
    have hpartR : ((univ.filter fun x : Fin n → F => singleMonomialEval i S x = 0).card : ℝ) +
        ((univ.filter fun x : Fin n → F => singleMonomialEval i S x ≠ 0).card : ℝ) =
        (Fintype.card F : ℝ) ^ n := by exact_mod_cast hpart
    have hdiv := congrArg (fun t => t / (Fintype.card F : ℝ) ^ n) hpartR
    rw [add_div, div_self (by positivity), hnz_div] at hdiv
    linarith
  rw [hzero_div]
  have hbase : 0 ≤ 1 - 1 / (Fintype.card F : ℝ) := by
    have : 1 / (Fintype.card F : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hq_ge1
    linarith
  have hle1 : 1 - 1 / (Fintype.card F : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (Fintype.card F : ℝ) := by positivity
    linarith
  have hpow_le : (1 - 1 / (Fintype.card F : ℝ)) ^ d ≤ 1 - 1 / (Fintype.card F : ℝ) := by
    simpa using pow_le_pow_of_le_one hbase hle1 hd
  linarith

/-- Adaptive deterministic query decision tree querying an oracle `α → β` and outputting `γ`. -/
inductive AdaptiveQueryTree (α β γ : Type*) where
  /-- Leaf outputting a value in `γ` with 0 further queries. -/
  | leaf (out : γ) : AdaptiveQueryTree α β γ
  /-- Internal node querying coordinate `q : α` and branching on the answer `β`. -/
  | node (q : α) (branch : β → AdaptiveQueryTree α β γ) : AdaptiveQueryTree α β γ

namespace AdaptiveQueryTree

/-- Evaluation of an adaptive query tree on an oracle `o : α → β`. -/
@[expose] def eval {α β γ : Type*} : AdaptiveQueryTree α β γ → (α → β) → γ
  | .leaf out, _ => out
  | .node q branch, o => (branch (o q)).eval o

/-- Predicate that every root-to-leaf path of `T` makes at most `t` queries. -/
@[expose] def DepthLe {α β γ : Type*} : AdaptiveQueryTree α β γ → ℕ → Prop
  | .leaf _, _ => True
  | .node _ branch, t => ∃ t', t' + 1 ≤ t ∧ ∀ b, (branch b).DepthLe t'

/-- Coefficient oracle of the single-monomial map `p_{i,S}`: returns `1` at `idx = (i, S)` and
`0` everywhere else. -/
def singleMonomialOracle {n d : ℕ} {F : Type*} [Zero F] [One F]
    [DecidableEq (MonomialIdx n d)] (idx : MonomialIdx n d) : MonomialIdx n d → F :=
  fun q => if q = idx then 1 else 0

/-- **Deterministic winning-instance bound (TR26-360 §A.2)**: any adaptive coefficient-query tree
of depth `≤ t` correctly identifies `e_i = p_{i,S}(1^n)` on at most `t + Nat.choose n d` pairs
`(i, S) ∈ MonomialIdx n d`. -/
theorem card_singleMonomial_tree_wins_le {n d : ℕ} {F : Type*} [Field F] [DecidableEq F] :
    ∀ (t : ℕ) (T : AdaptiveQueryTree (MonomialIdx n d) F (Fin n → F)),
      T.DepthLe t →
      (univ.filter fun idx : MonomialIdx n d =>
        T.eval (singleMonomialOracle idx) = Pi.single idx.fst (1 : F)).card ≤
        t + Nat.choose n d
  | t, .leaf out, _ => by
    -- At most one coordinate `i` satisfies `out = Pi.single i 1`, giving `≤ C(n, d)` pairs.
    by_cases hex : ∃ i₀ : Fin n, out = Pi.single i₀ (1 : F)
    · obtain ⟨i₀, hi₀⟩ := hex
      have hsub : (univ.filter fun idx : MonomialIdx n d =>
          out = Pi.single idx.fst (1 : F)) ⊆
          ({i₀} : Finset (Fin n)) ×ˢ (univ : Finset {S : Finset (Fin n) // S.card = d}) := by
        intro idx hidx
        have hidx' : out = Pi.single idx.fst (1 : F) := (mem_filter.mp hidx).2
        have heq : (Pi.single i₀ (1 : F) : Fin n → F) = Pi.single idx.fst (1 : F) :=
          hi₀.symm.trans hidx'
        have h1 : (Pi.single i₀ (1 : F) : Fin n → F) i₀ =
            (Pi.single idx.fst (1 : F) : Fin n → F) i₀ :=
          congrFun heq i₀
        have hi_eq : idx.fst = i₀ := by
          by_contra hne
          simp [Ne.symm hne] at h1
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hi_eq, mem_univ _⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ] at hcard
      have hch : Fintype.card {S : Finset (Fin n) // S.card = d} = Nat.choose n d := by
        have h1 := card_monomialIdx n d
        rw [Fintype.card_prod, Fintype.card_fin] at h1
        have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ i₀)
        exact Nat.eq_of_mul_eq_mul_left hn h1
      rw [hch] at hcard
      simp only [eval]
      exact hcard.trans (Nat.le_add_left _ t)
    · have hemp : (univ.filter fun idx : MonomialIdx n d =>
          (AdaptiveQueryTree.leaf out).eval (singleMonomialOracle (F := F) idx) =
            Pi.single idx.fst (1 : F)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro idx _ hEq; exact hex ⟨idx.fst, hEq⟩
      rw [hemp, card_empty]
      exact Nat.zero_le _
  | t, .node q branch, hdepth => by
    obtain ⟨t', ht', hbr⟩ := hdepth
    have hsub : (univ.filter fun idx : MonomialIdx n d =>
        (AdaptiveQueryTree.node q branch).eval (singleMonomialOracle idx) =
          Pi.single idx.fst (1 : F)) ⊆
        insert q (univ.filter fun idx : MonomialIdx n d =>
          (branch 0).eval (singleMonomialOracle idx) = Pi.single idx.fst (1 : F)) := by
      intro idx hidx
      by_cases hq : idx = q
      · subst hq; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        have h0 : singleMonomialOracle idx q = (0 : F) := by
          simp [singleMonomialOracle, Ne.symm hq]
        have hev := (mem_filter.mp hidx).2
        simpa [eval, h0] using hev
    have hih := card_singleMonomial_tree_wins_le t' (branch 0) (hbr 0)
    finset_card [hsub, hih, ht']

end AdaptiveQueryTree

/-- **Theorem A.5 of TR26-360 — Impossibility of `o(n^{d+1})`-query uniform classical random
self-reductions for degree-`d` polynomial maps**:
for any finite field `F`, any `n, d ≥ 1` with `d ≤ n`, and any randomized uniform adaptive
coefficient-query algorithm (a family `alg : Ω → AdaptiveQueryTree (MonomialIdx n d) F (Fin n → F)`
of depth `≤ t` over a nonempty finite coin space `Ω`), its average success probability over
uniform `p_{i,S}` at `x = 1^n` with the valid `ε`-average-case zero oracle `𝒪_0` (`ε ≤ 1 / |F|`)
is at most `t / (n * C(n, d)) + 1 / n`.
Consequently, NO uniform `ε`-tolerant classical RSR with `t / (n * C(n, d)) + 1 / n < 2 / 3`
can achieve worst-case success `≥ 2 / 3` across all degree-`d` polynomial maps. -/
theorem no_uniform_classical_rsr_degree_d {n d t : ℕ} {F Ω : Type*}
    [Field F] [DecidableEq F] [Fintype Ω] [Nonempty Ω]
    (hn : 1 ≤ n) (hdn : d ≤ n)
    (alg : Ω → AdaptiveQueryTree (MonomialIdx n d) F (Fin n → F))
    (hdepth : ∀ ω, (alg ω).DepthLe t) :
    (𝔼 idx : MonomialIdx n d, 𝔼 ω : Ω,
      let (i, S) := idx
      if (alg ω).eval (AdaptiveQueryTree.singleMonomialOracle (i, S)) =
          singleMonomialEval i S.val (fun _ => 1)
      then (1 : ℝ) else 0) ≤
    (t : ℝ) / ((n * Nat.choose n d : ℕ) : ℝ) + 1 / (n : ℝ) := by
  have hch_pos : 0 < Nat.choose n d := Nat.choose_pos hdn
  have hN_pos : (0 : ℝ) < ((n * Nat.choose n d : ℕ) : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [Finset.expect_comm]
  refine (Finset.expect_le_expect fun ω _ => ?_).trans_eq
    (Finset.expect_const Finset.univ_nonempty
      ((t : ℝ) / ((n * Nat.choose n d : ℕ) : ℝ) + 1 / (n : ℝ)))
  have hω : (𝔼 idx : MonomialIdx n d,
      let (i, S) := idx
      if (alg ω).eval (AdaptiveQueryTree.singleMonomialOracle (i, S)) =
          singleMonomialEval i S.val (fun _ => 1)
      then (1 : ℝ) else 0) ≤
      (t : ℝ) / ((n * Nat.choose n d : ℕ) : ℝ) + 1 / (n : ℝ) := by
    have hrew : (𝔼 idx : MonomialIdx n d,
        let (i, S) := idx
        if (alg ω).eval (AdaptiveQueryTree.singleMonomialOracle (i, S)) =
            singleMonomialEval i S.val (fun _ => 1)
        then (1 : ℝ) else 0) =
      𝔼 idx : MonomialIdx n d,
        if (alg ω).eval (AdaptiveQueryTree.singleMonomialOracle idx) =
            Pi.single idx.fst (1 : F)
        then (1 : ℝ) else 0 :=
      Finset.expect_congr rfl fun ⟨i, S⟩ _ => by simp [singleMonomialEval_ones]
    rw [hrew, Fintype.expect_eq_sum_div_card, Finset.sum_boole, card_monomialIdx]
    have hwin := AdaptiveQueryTree.card_singleMonomial_tree_wins_le t (alg ω) (hdepth ω)
    have hwinR : (((univ.filter fun idx : MonomialIdx n d =>
        (alg ω).eval (AdaptiveQueryTree.singleMonomialOracle idx) =
          Pi.single idx.fst (1 : F)).card : ℕ) : ℝ) ≤
        (t : ℝ) + (Nat.choose n d : ℝ) := by cast_linarith [hwin]
    calc _ ≤ ((t : ℝ) + (Nat.choose n d : ℝ)) / ((n * Nat.choose n d : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hwinR hN_pos.le
      _ = (t : ℝ) / ((n * Nat.choose n d : ℕ) : ℝ) + 1 / (n : ℝ) := by
          rw [add_div, Nat.cast_mul]
          congr 1
          have hchR : (Nat.choose n d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hch_pos.ne'
          field_simp
  exact hω

end Cslib.Complexity.Quantum.WorstToAverage
