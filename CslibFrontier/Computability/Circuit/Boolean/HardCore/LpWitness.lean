/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.HardCore
public import CslibFrontier.Computability.Circuit.Boolean.XorLemma
public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Topology.MetricSpace.Lipschitz
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Holder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import CslibFrontier.Probability.Concentration
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Generalized `ℓ_p`-Norm Hardcore Lemma and `ℓ_1`-Witness XOR Lemma (Chen–Lyu)

This module formalizes the generalized `ℓ_p`-norm hardcore framework of Chen and Lyu
[ChenLyu2021], unifying Impagliazzo's hardcore lemma (`p = ∞` / `q = 1`) [Impagliazzo1995],
an `ℓ_1`-witness proof of Yao's XOR lemma (`p = 1` / `q = ∞`) [Yao1982], and the
`ℓ_{4/3}`-norm witness regime (`p = 4/3` / `q = 4`) used in Chen and Lyu's derandomized XOR
lemma [ChenLyu2021].

## Mathematical summary and source mapping ([ChenLyu2021])

Fix a finite nonempty domain `X` equipped with the uniform expectation inner product
`expectInner u v = 𝔼 x, u x * v x` and the extended normalized `L^p` norm `extLpNorm p u`
for `p ∈ [1, ∞]` (agreeing with `Cslib.lpNorm p.toReal u` for finite `p` and `max_x |u x|`
for `p = ⊤`).

1. **Finite `L^p` duality (`1 ≤ p ≤ ∞`):**
   - Minkowski's triangle inequality (`extLpNorm_add_le`), exponent monotonicity
     (`extLpNorm_le_of_le`), tensor-power multiplicativity (`extLpNorm_tensorPow`),
     compactness and convexity of closed `L^p` balls (`isCompact_extLpNorm_le`,
     `convex_extLpNorm_le`),
   - Hölder's inequality (`abs_expectInner_le_mul_extLpNorm`) for any Hölder conjugate pair
     `p.HolderConjugate q`, and exact dual-norm attainment
     (`exists_extLpNorm_eq_one_expectInner_eq`).

2. **`(δ, ε)`-`ℓ_p`-witnesses and exact convex duality:**
   A function `h : X → ℝ` is a `(δ, ε)`-`ℓ_p`-witness (`IsLpWitness p f F δ ε h`) for `f`
   against a function class `F` if `extLpNorm p h ≤ 1 - δ` and `|expectInner (f - h) g| ≤ ε`
   for every `g ∈ F`.
   - **Weak duality (`expectInner_sub_le_of_isLpWitness`):** any witness forces
     `expectInner f C.eval - ε * C.weightL1 ≤ 1 - δ` for every `Sum ∘ F` function `C` with
     `extLpNorm q C.eval ≤ 1`.
   - **Strong convex duality (`exists_isLpWitness_or_exists_nonneg_linearSum`):** for any
     finite negation-closed `F` and `δ ≤ 1`, `ε > 0`, combining Hahn–Banach compact-closed
     separation (`geometric_hahn_banach_compact_closed`) with the Affine Farkas lemma
     (`Matrix.exists_dual_le_of_forall_le`) shows that either a `(δ, ε)`-`ℓ_p`-witness exists
     or there is a nonnegative linear combination `C` of `F` with `extLpNorm q C = 1` and
     `1 - δ + ε * ∑ w < expectInner f C` (hence `∑ w < δ / ε` whenever `extLpNorm p f ≤ 1`).

3. **Inapproximability-to-Witness Lemma ([ChenLyu2021]):**
   `exists_isLpWitness_of_forall_sumComplexity_lt` sparsifies the dual linear combination via
   finite-PMF Hoeffding sampling (`Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le`, for
   `n ≥ 2`) and Carathéodory's theorem (`convexHull_eq_union`, for `n = 1`): for every `n ≥ 1`,
   finite negation-closed family `F` of `[-1, 1]`-bounded functions on `BitString n`, Hölder
   conjugates `p, q ∈ [1, ∞]`, `[-1, 1]`-bounded `f`, `δ : ℝ`, and `ε > 0`, if every `Sum ∘ F`
   function `C` with at most `⌊10 * (n : ℝ) / ε ^ 2⌋₊` terms and `extLpNorm q C.eval ≤ 1` satisfies
   `expectInner f C.eval < 1 - δ`, then `f` admits a `(δ, ε)`-`ℓ_p`-witness against `F`.

4. **`ℓ_1`-witness XOR Lemma and unifying specializations (`p = 1`, `p = ∞`, `p = 4/3`):**
   - **`p = 1, q = ∞` (`ℓ_1`-witness XOR lemma):**
     `abs_expectInner_tensorPow_le_of_isL1Witness` proves by block induction that any
     `(δ, ε)`-`ℓ_1`-witness bounds `|expectInner (tensorPow f k) G|` by
     `ε * (1 - (1 - δ) ^ k) / δ + (1 - δ) ^ k` whenever every single-block restriction of `G`
     lies in `F`. Pairing with `exists_isLpWitness_of_forall_sumComplexity_lt` at `(1, ⊤)` gives
     the class-generic XOR lemma on `Cslib.Circuits.Boolean.xorPower`
     (`abs_expectInner_xorPower_le_of_forall_sumLinf_lt`,
     `card_eq_xorPower_div_le_of_forall_sumLinf_lt`), requiring no closure of `F` under majority.
   - **`p = ∞, q = 1` (Impagliazzo hardcore bridge):**
     `isHardCoreMeasure_of_isLinfWitness` produces a canonical
     `Cslib.Circuits.Boolean.IsHardCoreMeasure` of density `δ / 2` and advantage `ε / (2 * δ)`.
   - **`p = 4/3, q = 4`:**
     `exists_isL43Witness_of_forall_sumL4_lt` instantiates the witness lemma for the
     `ℓ_{4/3}`-norm regime of [ChenLyu2021].

## Main definitions

* `Cslib.Circuits.Boolean.expectInner`: uniform expectation inner product `𝔼 x, u x * v x`.
* `Cslib.Circuits.Boolean.extLpNorm`: normalized `L^p` norm for `p : ℝ≥0∞` (`1 ≤ p ≤ ⊤`).
* `Cslib.Circuits.Boolean.tensorPow`: `k`-fold tensor product `∏ i, h (t i)`.
* `Cslib.Circuits.Boolean.LinearSum`: `T`-term weighted linear combination `∑ i, w i * g i`.
* `Cslib.Circuits.Boolean.IsLpWitness`: `(δ, ε)`-`ℓ_p`-witness for `f` against `F`.

## Main results

* `Cslib.Circuits.Boolean.abs_expectInner_le_mul_extLpNorm`: finite `L^p`–`L^q` Hölder inequality.
* `Cslib.Circuits.Boolean.exists_extLpNorm_eq_one_expectInner_eq`: dual norm attainment.
* `Cslib.Circuits.Boolean.expectInner_sub_le_of_isLpWitness`: weak duality for `IsLpWitness`.
* `Cslib.Circuits.Boolean.exists_isLpWitness_or_exists_nonneg_linearSum`: exact convex duality.
* `Cslib.Circuits.Boolean.exists_isLpWitness_of_forall_sumComplexity_lt`: inapproximability-to-
  witness lemma [ChenLyu2021].
* `Cslib.Circuits.Boolean.abs_expectInner_tensorPow_le_of_isL1Witness`,
  `Cslib.Circuits.Boolean.abs_expectInner_xorPower_le_of_forall_sumLinf_lt`,
  `Cslib.Circuits.Boolean.card_eq_xorPower_div_le_of_forall_sumLinf_lt`: `ℓ_1`-witness XOR lemma
  for arbitrary function classes [ChenLyu2021, Yao1982].
* `Cslib.Circuits.Boolean.isHardCoreMeasure_of_isLinfWitness`,
  `Cslib.Circuits.Boolean.exists_isL43Witness_of_forall_sumL4_lt`: Impagliazzo hardcore bridge
  [Impagliazzo1995] and `ℓ_{4/3}` specialization [ChenLyu2021].

## References

* [L. Chen, X. Lyu, *Inverse-Exponential Correlation Bounds and Extremely Rigid Matrices from a
  New Derandomized XOR Lemma*][ChenLyu2021]
* [R. Impagliazzo, *Hard-core distributions for somewhat hard problems*][Impagliazzo1995]
* [A. C. Yao, *Theory and applications of trapdoor functions*][Yao1982]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Function
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Uniform expectation inner product and extended `L^p` norms (`1 ≤ p ≤ ∞`) -/

section ExpectInner

variable {X : Type*} [Fintype X]

/-- The uniform expectation inner product `⟨u, v⟩ = 𝔼_{x ∈ X} [u x * v x]`. -/
@[expose] noncomputable def expectInner (u v : X → ℝ) : ℝ :=
  𝔼 x, u x * v x

theorem expectInner_comm (u v : X → ℝ) : expectInner u v = expectInner v u :=
  expect_congr rfl fun _ _ => mul_comm _ _

theorem expectInner_add_left (u₁ u₂ v : X → ℝ) :
    expectInner (u₁ + u₂) v = expectInner u₁ v + expectInner u₂ v := by
  simp only [expectInner, Pi.add_apply, add_mul, expect_add_distrib]

theorem expectInner_add_right (u v₁ v₂ : X → ℝ) :
    expectInner u (v₁ + v₂) = expectInner u v₁ + expectInner u v₂ := by
  simp only [expectInner, Pi.add_apply, mul_add, expect_add_distrib]

theorem expectInner_sub_left (u₁ u₂ v : X → ℝ) :
    expectInner (u₁ - u₂) v = expectInner u₁ v - expectInner u₂ v := by
  simp only [expectInner, Pi.sub_apply, sub_mul, expect_sub_distrib]

theorem expectInner_sub_right (u v₁ v₂ : X → ℝ) :
    expectInner u (v₁ - v₂) = expectInner u v₁ - expectInner u v₂ := by
  simp only [expectInner, Pi.sub_apply, mul_sub, expect_sub_distrib]

theorem expectInner_smul_left (c : ℝ) (u v : X → ℝ) :
    expectInner (c • u) v = c * expectInner u v := by
  simp only [expectInner, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_expect]

theorem expectInner_smul_right (c : ℝ) (u v : X → ℝ) :
    expectInner u (c • v) = c * expectInner u v := by
  rw [expectInner_comm, expectInner_smul_left, expectInner_comm]

theorem expectInner_neg_left (u v : X → ℝ) :
    expectInner (-u) v = -expectInner u v := by
  simp only [expectInner, Pi.neg_apply, neg_mul, expect_neg_distrib]

theorem expectInner_neg_right (u v : X → ℝ) :
    expectInner u (-v) = -expectInner u v := by
  simp only [expectInner, Pi.neg_apply, mul_neg, expect_neg_distrib]

theorem expectInner_zero_left (v : X → ℝ) : expectInner 0 v = 0 := by
  simp only [expectInner, Pi.zero_apply, zero_mul, expect_const_zero]

theorem expectInner_zero_right (u : X → ℝ) : expectInner u 0 = 0 := by
  simp only [expectInner, Pi.zero_apply, mul_zero, expect_const_zero]

theorem expectInner_sum_left {ι : Type*} (s : Finset ι) (u : ι → X → ℝ) (v : X → ℝ) :
    expectInner (fun x => ∑ i ∈ s, u i x) v = ∑ i ∈ s, expectInner (u i) v := by
  simp only [expectInner, sum_mul, expect_sum_comm]

theorem expectInner_sum_right {ι : Type*} (s : Finset ι) (u : X → ℝ) (v : ι → X → ℝ) :
    expectInner u (fun x => ∑ i ∈ s, v i x) = ∑ i ∈ s, expectInner u (v i) := by
  simp only [expectInner, mul_sum, expect_sum_comm]

end ExpectInner

section ExpectInnerAndLp

variable {X : Type*} [Fintype X] [Nonempty X]

/-- The extended normalized `L^p` norm on a finite nonempty domain `X`, for `p ∈ [1, ∞]`:
`max_{x ∈ X} |u x|` when `p = ⊤`, and `Cslib.lpNorm p.toReal u` when `p ≠ ⊤`. -/
@[expose] noncomputable def extLpNorm (p : ℝ≥0∞) (u : X → ℝ) : ℝ :=
  if p = ⊤ then Finset.univ.sup' Finset.univ_nonempty (fun x => |u x|)
  else Cslib.lpNorm p.toReal u

theorem extLpNorm_top (u : X → ℝ) :
    extLpNorm ⊤ u = Finset.univ.sup' Finset.univ_nonempty (fun x => |u x|) := by
  simp only [extLpNorm, ↓reduceIte]

theorem extLpNorm_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (u : X → ℝ) :
    extLpNorm p u = Cslib.lpNorm p.toReal u := by
  simp only [extLpNorm, hp, ↓reduceIte]

theorem extLpNorm_one (u : X → ℝ) : extLpNorm 1 u = 𝔼 x, |u x| := by
  rw [extLpNorm_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one, Cslib.lpNorm_one]

theorem extLpNorm_nonneg (p : ℝ≥0∞) (u : X → ℝ) : 0 ≤ extLpNorm p u := by
  by_cases hp : p = ⊤
  · rw [hp, extLpNorm_top]
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact (abs_nonneg (u x₀)).trans (le_sup' (fun x => |u x|) (mem_univ x₀))
  · rw [extLpNorm_of_ne_top hp]
    exact Cslib.lpNorm_nonneg _ _

theorem abs_apply_le_extLpNorm_top (u : X → ℝ) (x : X) : |u x| ≤ extLpNorm ⊤ u := by
  rw [extLpNorm_top]
  exact le_sup' (fun y => |u y|) (mem_univ x)

theorem extLpNorm_top_le_iff {u : X → ℝ} {c : ℝ} :
    extLpNorm ⊤ u ≤ c ↔ ∀ x, |u x| ≤ c := by
  rw [extLpNorm_top, sup'_le_iff]
  simp only [mem_univ, true_implies]

theorem extLpNorm_zero {p : ℝ≥0∞} (hp : p ≠ 0) : extLpNorm p (0 : X → ℝ) = 0 := by
  by_cases htop : p = ⊤
  · rw [htop, extLpNorm_top]
    refine le_antisymm (sup'_le _ _ fun _ _ => by simp only [Pi.zero_apply, abs_zero, le_rfl]) ?_
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact (le_sup' (fun x : X => |(0 : X → ℝ) x|) (mem_univ x₀)).trans_eq' (by simp)
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp htop
    rw [extLpNorm_of_ne_top htop, Cslib.lpNorm]
    have hz : (𝔼 _x : X, |(0 : X → ℝ) _x| ^ p.toReal) = 0 := by
      simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hpos.ne', expect_const_zero]
    rw [hz, Real.zero_rpow (inv_ne_zero hpos.ne')]

theorem extLpNorm_const {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ) :
    extLpNorm p (fun _ : X => c) = |c| := by
  by_cases htop : p = ⊤
  · rw [htop, extLpNorm_top]
    refine le_antisymm (sup'_le _ _ fun _ _ => le_rfl) ?_
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact le_sup' (fun _ : X => |c|) (mem_univ x₀)
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp htop
    rw [extLpNorm_of_ne_top htop, Cslib.lpNorm, Fintype.expect_const,
      Real.rpow_rpow_inv (abs_nonneg c) hpos.ne']

theorem extLpNorm_smul {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ) (u : X → ℝ) :
    extLpNorm p (c • u) = |c| * extLpNorm p u := by
  by_cases htop : p = ⊤
  · rw [htop, extLpNorm_top, extLpNorm_top]
    refine le_antisymm ?_ ?_
    · refine sup'_le _ _ fun x _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (le_sup' (fun y => |u y|) (mem_univ x)) (abs_nonneg c)
    · obtain ⟨x₀, _, hx₀⟩ := exists_mem_eq_sup' Finset.univ_nonempty (fun y => |u y|)
      rw [hx₀]
      calc |c| * |u x₀| = |(c • u) x₀| := by simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
        _ ≤ _ := le_sup' (fun y => |(c • u) y|) (mem_univ x₀)
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp htop
    rw [extLpNorm_of_ne_top htop, extLpNorm_of_ne_top htop]
    exact Cslib.lpNorm_const_mul hpos.ne' c u

theorem extLpNorm_neg (p : ℝ≥0∞) (u : X → ℝ) : extLpNorm p (-u) = extLpNorm p u := by
  by_cases htop : p = ⊤
  · simp only [htop, extLpNorm_top, Pi.neg_apply, abs_neg]
  · simp only [extLpNorm_of_ne_top htop, Cslib.lpNorm, Pi.neg_apply, abs_neg]

theorem extLpNorm_le_extLpNorm_top {p : ℝ≥0∞} (hp : p ≠ 0) (u : X → ℝ) :
    extLpNorm p u ≤ extLpNorm ⊤ u := by
  by_cases htop : p = ⊤
  · rw [htop]
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp htop
    rw [extLpNorm_of_ne_top htop, Cslib.lpNorm]
    have hM : 0 ≤ extLpNorm ⊤ u := extLpNorm_nonneg ⊤ u
    calc (𝔼 x, |u x| ^ p.toReal) ^ p.toReal⁻¹
        ≤ (𝔼 _x : X, extLpNorm ⊤ u ^ p.toReal) ^ p.toReal⁻¹ := by
          refine Real.rpow_le_rpow (Cslib.expect_abs_rpow_nonneg _ _) ?_ (inv_nonneg.2 hpos.le)
          exact expect_le_expect fun x _ =>
            Real.rpow_le_rpow (abs_nonneg _) (abs_apply_le_extLpNorm_top u x) hpos.le
      _ = extLpNorm ⊤ u := by
          rw [Fintype.expect_const, Real.rpow_rpow_inv hM hpos.ne']

/-- Monotonicity of `extLpNorm` in the exponent `p ∈ (0, ∞]`. -/
theorem extLpNorm_le_of_le {p₁ p₂ : ℝ≥0∞} (hp₁ : p₁ ≠ 0) (hle : p₁ ≤ p₂) (u : X → ℝ) :
    extLpNorm p₁ u ≤ extLpNorm p₂ u := by
  by_cases htop₂ : p₂ = ⊤
  · rw [htop₂]
    exact extLpNorm_le_extLpNorm_top hp₁ u
  · have htop₁ : p₁ ≠ ⊤ := fun h => htop₂ (top_unique (h ▸ hle))
    rw [extLpNorm_of_ne_top htop₁, extLpNorm_of_ne_top htop₂]
    exact Cslib.lpNorm_le_lpNorm_of_exponent_le (ENNReal.toReal_pos hp₁ htop₁)
      (ENNReal.toReal_mono htop₂ hle) u

theorem extLpNorm_eq_zero_iff {p : ℝ≥0∞} (hp : p ≠ 0) (u : X → ℝ) :
    extLpNorm p u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ extLpNorm_zero hp⟩
  by_cases htop : p = ⊤
  · rw [htop] at h
    funext x
    exact abs_nonpos_iff.1 ((abs_apply_le_extLpNorm_top u x).trans_eq h)
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp htop
    rw [extLpNorm_of_ne_top htop] at h
    have hpow : (𝔼 x, |u x| ^ p.toReal) = 0 := by
      rw [← Cslib.lpNorm_rpow hpos.ne' u, h, Real.zero_rpow hpos.ne']
    rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hpow
    have hsum : ∑ x, |u x| ^ p.toReal = 0 :=
      hpow.resolve_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    have hpt := (sum_eq_zero_iff_of_nonneg fun x _ =>
      Real.rpow_nonneg (abs_nonneg (u x)) p.toReal).1 hsum
    funext x
    have hx := hpt x (mem_univ x)
    exact abs_eq_zero.1 ((Real.rpow_eq_zero (abs_nonneg (u x)) hpos.ne').1 hx)

/-- **Minkowski's triangle inequality** for `extLpNorm p` (`1 ≤ p ≤ ∞`). -/
theorem extLpNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (u v : X → ℝ) :
    extLpNorm p (u + v) ≤ extLpNorm p u + extLpNorm p v := by
  by_cases htop : p = ⊤
  · rw [htop, extLpNorm_top_le_iff]
    intro x
    calc |u x + v x| ≤ |u x| + |v x| := abs_add_le _ _
      _ ≤ extLpNorm ⊤ u + extLpNorm ⊤ v :=
          add_le_add (abs_apply_le_extLpNorm_top u x) (abs_apply_le_extLpNorm_top v x)
  · have hp1 : 1 ≤ p.toReal := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono htop hp
    have hpos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
    have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
    have hmink := Real.Lp_add_le (Finset.univ : Finset X) u v hp1
    have hlp (w : X → ℝ) :
        extLpNorm p w = (∑ x, |w x| ^ p.toReal) ^ (1 / p.toReal) /
          (Fintype.card X : ℝ) ^ (1 / p.toReal) := by
      rw [extLpNorm_of_ne_top htop, Cslib.lpNorm, Fintype.expect_eq_sum_div_card, ← one_div,
        Real.div_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hN.le]
    rw [hlp (u + v), hlp u, hlp v, ← add_div]
    exact div_le_div_of_nonneg_right hmink (Real.rpow_nonneg hN.le _)

/-- Closed `L^p` balls are convex for `1 ≤ p ≤ ∞`. -/
theorem convex_extLpNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    Convex ℝ {h : X → ℝ | extLpNorm p h ≤ r} := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  intro u hu v hv a b ha hb hab
  calc extLpNorm p (a • u + b • v)
      ≤ extLpNorm p (a • u) + extLpNorm p (b • v) := extLpNorm_add_le hp _ _
    _ = |a| * extLpNorm p u + |b| * extLpNorm p v := by
        rw [extLpNorm_smul hp0, extLpNorm_smul hp0]
    _ = a * extLpNorm p u + b * extLpNorm p v := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hu ha)
        (mul_le_mul_of_nonneg_left hv hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- `extLpNorm p` is `1`-Lipschitz on `X → ℝ` (under the sup norm) for `1 ≤ p ≤ ∞`. -/
theorem lipschitzWith_extLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) :
    LipschitzWith 1 (extLpNorm p : (X → ℝ) → ℝ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 : extLpNorm p u - extLpNorm p v ≤ extLpNorm p (u - v) := by
    have := extLpNorm_add_le hp (u - v) v
    rw [sub_add_cancel] at this
    linarith
  have h2 : extLpNorm p v - extLpNorm p u ≤ extLpNorm p (u - v) := by
    have := extLpNorm_add_le hp (v - u) u
    rw [sub_add_cancel, ← neg_sub u v, extLpNorm_neg] at this
    linarith
  have htop : extLpNorm ⊤ (u - v) ≤ dist u v := by
    rw [extLpNorm_top_le_iff]
    intro x
    simpa only [Pi.sub_apply, Real.dist_eq] using dist_le_pi_dist u v x
  exact (abs_sub_le_iff.2 ⟨h1, h2⟩).trans ((extLpNorm_le_extLpNorm_top hp0 (u - v)).trans htop)

/-- Closed `L^p` balls in `X → ℝ` are compact for `1 ≤ p ≤ ∞`. -/
theorem isCompact_extLpNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    IsCompact {h : X → ℝ | extLpNorm p h ≤ r} := by
  have hclosed : IsClosed {h : X → ℝ | extLpNorm p h ≤ r} :=
    isClosed_le (lipschitzWith_extLpNorm hp).continuous continuous_const
  refine (isCompact_closedBall (0 : X → ℝ) (max r 0 * Fintype.card X)).of_isClosed_subset hclosed
    fun h hh => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro x
  have h1 : |h x| ≤ (Fintype.card X : ℝ) * extLpNorm 1 h := by
    rw [extLpNorm_one, Fintype.expect_eq_sum_div_card]
    have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
    rw [mul_div_cancel₀ _ hN.ne']
    exact single_le_sum (fun y _ => abs_nonneg (h y)) (mem_univ x)
  calc ‖h x‖ = |h x| := Real.norm_eq_abs _
    _ ≤ (Fintype.card X : ℝ) * extLpNorm 1 h := h1
    _ ≤ (Fintype.card X : ℝ) * extLpNorm p h :=
        mul_le_mul_of_nonneg_left (extLpNorm_le_of_le one_ne_zero hp h) (Nat.cast_nonneg _)
    _ ≤ (Fintype.card X : ℝ) * max r 0 :=
        mul_le_mul_of_nonneg_left (hh.trans (le_max_left _ _)) (Nat.cast_nonneg _)
    _ = max r 0 * Fintype.card X := mul_comm _ _

private theorem holderConjugate_eq_top_of_eq_one {q : ℝ≥0∞}
    (hpq : (1 : ℝ≥0∞).HolderConjugate q) : q = ⊤ := by
  have h := hpq.inv_add_inv_eq_inv
  rw [inv_one] at h
  refine ENNReal.inv_eq_zero.1 ?_
  by_contra hne
  exact (ENNReal.lt_add_right ENNReal.one_ne_top hne).ne h.symm

private theorem holderConjugate_eq_one_of_eq_top {q : ℝ≥0∞}
    (hpq : (⊤ : ℝ≥0∞).HolderConjugate q) : q = 1 := by
  have h := hpq.inv_add_inv_eq_inv
  rw [ENNReal.inv_top, zero_add, inv_one] at h
  exact ENNReal.inv_eq_one.1 h

private theorem holderConjugate_one_top : (1 : ℝ≥0∞).HolderConjugate ⊤ := by
  rw [ENNReal.holderConjugate_iff]
  simp

/-- **Hölder's inequality** for `expectInner` and `extLpNorm` across all Hölder conjugate
exponents `p, q ∈ [1, ∞]`. -/
theorem abs_expectInner_le_mul_extLpNorm {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (u v : X → ℝ) :
    |expectInner u v| ≤ extLpNorm p u * extLpNorm q v := by
  have habs : |expectInner u v| ≤ 𝔼 x, |u x| * |v x| := by
    simpa only [expectInner, abs_mul] using
      (abs_expect_le (s := (Finset.univ : Finset X)) (f := fun x => u x * v x))
  refine habs.trans ?_
  by_cases hp1 : p = 1
  · have hqtop : q = ⊤ := holderConjugate_eq_top_of_eq_one (hp1 ▸ hpq)
    rw [hp1, hqtop, extLpNorm_one]
    calc 𝔼 x, |u x| * |v x|
        ≤ 𝔼 x, |u x| * extLpNorm ⊤ v :=
          expect_le_expect fun x _ =>
            mul_le_mul_of_nonneg_left (abs_apply_le_extLpNorm_top v x) (abs_nonneg _)
      _ = (𝔼 x, |u x|) * extLpNorm ⊤ v := by rw [expect_mul]
  · by_cases hptop : p = ⊤
    · have hq1 : q = 1 := holderConjugate_eq_one_of_eq_top (hptop ▸ hpq)
      rw [hptop, hq1, extLpNorm_one]
      calc 𝔼 x, |u x| * |v x|
          ≤ 𝔼 x, extLpNorm ⊤ u * |v x| :=
            expect_le_expect fun x _ =>
              mul_le_mul_of_nonneg_right (abs_apply_le_extLpNorm_top u x) (abs_nonneg _)
        _ = extLpNorm ⊤ u * (𝔼 x, |v x|) := by rw [mul_expect]
    · have hqtop : q ≠ ⊤ := fun hq => hp1 (holderConjugate_eq_one_of_eq_top (hq ▸ hpq.symm))
      have hreal : p.toReal.HolderConjugate q.toReal :=
        ENNReal.HolderConjugate.toReal_of_ne_top hptop hqtop
      rw [extLpNorm_of_ne_top hptop, extLpNorm_of_ne_top hqtop, Cslib.lpNorm, Cslib.lpNorm,
        ← one_div, ← one_div]
      exact Fintype.expect_mul_le_rpow_mul_rpow (fun _ => abs_nonneg _)
        (fun _ => abs_nonneg _) hreal

private theorem mul_sign_eq_abs (a : ℝ) : a * (if 0 ≤ a then (1 : ℝ) else -1) = |a| := by
  split_ifs with h0
  · rw [mul_one, abs_of_nonneg h0]
  · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h0)]

private theorem abs_sign_eq_one (a : ℝ) : |if 0 ≤ a then (1 : ℝ) else -1| = 1 := by
  split_ifs <;> norm_num

private theorem exists_extLpNorm_eq_one_expectInner_eq_one (C : X → ℝ) :
    ∃ h : X → ℝ, extLpNorm 1 h = 1 ∧ expectInner C h = extLpNorm ⊤ C := by
  classical
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨x₀, _, hx₀⟩ := exists_mem_eq_sup' Finset.univ_nonempty (fun x => |C x|)
  let sgn : ℝ := if 0 ≤ C x₀ then 1 else -1
  let h : X → ℝ := fun x => if x = x₀ then sgn * (Fintype.card X : ℝ) else 0
  have hsgn_abs : |sgn| = 1 := abs_sign_eq_one (C x₀)
  have hsgn_mul : C x₀ * sgn = |C x₀| := mul_sign_eq_abs (C x₀)
  refine ⟨h, ?_, ?_⟩
  · rw [extLpNorm_one, Fintype.expect_eq_sum_div_card]
    have hsum : ∑ x, |h x| = (Fintype.card X : ℝ) := by
      simp only [h, apply_ite abs, abs_zero, sum_ite_eq', mem_univ, ↓reduceIte, abs_mul,
        hsgn_abs, one_mul, abs_of_pos hN]
    rw [hsum, div_self hN.ne']
  · rw [extLpNorm_top, hx₀, expectInner, Fintype.expect_eq_sum_div_card]
    have hsum : ∑ x, C x * h x = |C x₀| * (Fintype.card X : ℝ) := by
      simp only [h, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, ← mul_assoc, hsgn_mul]
    rw [hsum, mul_div_cancel_right₀ _ hN.ne']

private theorem exists_extLpNorm_eq_one_expectInner_eq_top (C : X → ℝ) :
    ∃ h : X → ℝ, extLpNorm ⊤ h = 1 ∧ expectInner C h = extLpNorm 1 C := by
  let h : X → ℝ := fun x => if 0 ≤ C x then 1 else -1
  refine ⟨h, ?_, ?_⟩
  · rw [extLpNorm_top]
    refine le_antisymm (sup'_le _ _ fun x _ => (abs_sign_eq_one (C x)).le) ?_
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact (abs_sign_eq_one (C x₀)).symm.le.trans (le_sup' (fun y => |h y|) (mem_univ x₀))
  · rw [extLpNorm_one, expectInner]
    exact expect_congr rfl fun x _ => mul_sign_eq_abs (C x)

private theorem exists_extLpNorm_eq_one_expectInner_eq_finite {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (hp1 : p ≠ 1) (hptop : p ≠ ⊤) {C : X → ℝ} (hC : C ≠ 0) :
    ∃ h : X → ℝ, extLpNorm p h = 1 ∧ expectInner C h = extLpNorm q C := by
  have hqtop : q ≠ ⊤ := fun hq => hp1 (holderConjugate_eq_one_of_eq_top (hq ▸ hpq.symm))
  have hreal : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hptop hqtop
  have hq0 : q ≠ 0 := by
    intro h
    have := hreal.symm.pos
    simp [h] at this
  set M : ℝ := extLpNorm q C
  have hM_pos : 0 < M := lt_of_le_of_ne (extLpNorm_nonneg q C)
    (Ne.symm (mt (extLpNorm_eq_zero_iff hq0 C).1 hC))
  have hq1_pos : 0 < q.toReal - 1 := sub_pos.2 hreal.symm.lt
  have hqp_eq : (q.toReal - 1) * p.toReal = q.toReal := by
    have hinv := hreal.inv_add_inv_eq_one
    have hppos : p.toReal ≠ 0 := hreal.pos.ne'
    have hqpos : q.toReal ≠ 0 := hreal.symm.pos.ne'
    field_simp at hinv ⊢
    linarith
  let h : X → ℝ := fun x =>
    (if 0 ≤ C x then (1 : ℝ) else -1) * (|C x| / M) ^ (q.toReal - 1)
  have hM_rpow : (𝔼 x, |C x| ^ q.toReal) = M ^ q.toReal := by
    rw [← Cslib.lpNorm_rpow hreal.symm.pos.ne' C, ← extLpNorm_of_ne_top hqtop]
  refine ⟨h, ?_, ?_⟩
  · rw [extLpNorm_of_ne_top hptop, Cslib.lpNorm]
    have hpt (x : X) : |h x| ^ p.toReal = |C x| ^ q.toReal / M ^ q.toReal := by
      have hdiv0 : 0 ≤ |C x| / M := div_nonneg (abs_nonneg _) hM_pos.le
      have hrpow0 : 0 ≤ (|C x| / M) ^ (q.toReal - 1) := Real.rpow_nonneg hdiv0 _
      calc |h x| ^ p.toReal
          = ((|C x| / M) ^ (q.toReal - 1)) ^ p.toReal := by
              simp only [h, abs_mul, abs_sign_eq_one, one_mul, abs_of_nonneg hrpow0]
        _ = (|C x| / M) ^ ((q.toReal - 1) * p.toReal) := (Real.rpow_mul hdiv0 _ _).symm
        _ = (|C x| / M) ^ q.toReal := by rw [hqp_eq]
        _ = |C x| ^ q.toReal / M ^ q.toReal := Real.div_rpow (abs_nonneg _) hM_pos.le _
    simp_rw [hpt, ← expect_div, hM_rpow, div_self (Real.rpow_pos_of_pos hM_pos _).ne',
      Real.one_rpow]
  · rw [expectInner]
    have hpt (x : X) : C x * h x = |C x| ^ q.toReal / M ^ (q.toReal - 1) := by
      simp only [h, ← mul_assoc, mul_sign_eq_abs, Real.div_rpow (abs_nonneg _) hM_pos.le]
      rw [mul_div_assoc',
        ← Real.rpow_one_add' (abs_nonneg (C x)) (by linarith : 1 + (q.toReal - 1) ≠ 0)]
      ring_nf
    simp_rw [hpt, ← expect_div, hM_rpow]
    rw [← Real.rpow_sub hM_pos, sub_sub_cancel, Real.rpow_one]

/-- **Dual norm attainment:** for every Hölder conjugate pair `p, q ∈ [1, ∞]` and every nonzero
`C : X → ℝ`, there exists `h : X → ℝ` with `extLpNorm p h = 1` and
`expectInner C h = extLpNorm q C`. -/
theorem exists_extLpNorm_eq_one_expectInner_eq {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    {C : X → ℝ} (hC : C ≠ 0) :
    ∃ h : X → ℝ, extLpNorm p h = 1 ∧ expectInner C h = extLpNorm q C := by
  by_cases hp1 : p = 1
  · have hqtop : q = ⊤ := holderConjugate_eq_top_of_eq_one (hp1 ▸ hpq)
    rw [hp1, hqtop]
    exact exists_extLpNorm_eq_one_expectInner_eq_one C
  · by_cases hptop : p = ⊤
    · have hq1 : q = 1 := holderConjugate_eq_one_of_eq_top (hptop ▸ hpq)
      rw [hptop, hq1]
      exact exists_extLpNorm_eq_one_expectInner_eq_top C
    · exact exists_extLpNorm_eq_one_expectInner_eq_finite hpq hp1 hptop hC

/-- The `k`-fold tensor product `h^{\otimes k}(t) = ∏ i, h (t i)`. -/
@[expose] def tensorPow (h : X → ℝ) (k : ℕ) : (Fin k → X) → ℝ :=
  fun t => ∏ i, h (t i)

/-- The `L^p` norm of a `k`-fold tensor product is the `k`-th power of the `L^p` norm, for every
`p ∈ (0, ∞]`. -/
theorem extLpNorm_tensorPow {p : ℝ≥0∞} (hp : p ≠ 0) (h : X → ℝ) :
    ∀ k : ℕ, extLpNorm p (tensorPow h k) = extLpNorm p h ^ k
  | 0 => by
    have hconst : tensorPow h 0 = fun _ : Fin 0 → X => (1 : ℝ) := by
      funext _
      simp only [tensorPow, Fin.prod_univ_zero]
    rw [hconst, extLpNorm_const hp, abs_one, pow_zero]
  | k + 1 => by
    by_cases htop : p = ⊤
    · rw [htop]
      refine le_antisymm ?_ ?_
      · rw [extLpNorm_top_le_iff]
        intro t
        simp only [tensorPow, abs_prod]
        calc ∏ i : Fin (k + 1), |h (t i)|
            ≤ ∏ _i : Fin (k + 1), extLpNorm ⊤ h :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
                abs_apply_le_extLpNorm_top h (t i)
          _ = extLpNorm ⊤ h ^ (k + 1) := by rw [prod_const, card_univ, Fintype.card_fin]
      · obtain ⟨x₀, _, hx₀⟩ := exists_mem_eq_sup' Finset.univ_nonempty (fun x => |h x|)
        rw [extLpNorm_top, hx₀]
        calc |h x₀| ^ (k + 1) = |tensorPow h (k + 1) (fun _ => x₀)| := by
              simp only [tensorPow, prod_const, card_univ, Fintype.card_fin, abs_pow]
          _ ≤ extLpNorm ⊤ (tensorPow h (k + 1)) := abs_apply_le_extLpNorm_top _ _
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp htop
      rw [extLpNorm_of_ne_top htop, extLpNorm_of_ne_top htop]
      have heq : tensorPow h (k + 1) =
          (fun p : X × (Fin k → X) => h p.1 * tensorPow h k p.2) ∘
            (Fin.consEquiv fun _ : Fin (k + 1) => X).symm := by
        funext t
        simp only [Function.comp_apply, tensorPow, Fin.prod_univ_succ]
        rfl
      rw [heq, Cslib.lpNorm_equiv, Cslib.lpNorm_prod]
      have hinner (a : X) :
          Cslib.lpNorm p.toReal (fun b : Fin k → X => h a * tensorPow h k b) =
            |h a| * Cslib.lpNorm p.toReal (tensorPow h k) :=
        Cslib.lpNorm_const_mul hpos.ne' (h a) (tensorPow h k)
      simp_rw [hinner]
      have hcomm : (fun a : X => |h a| * Cslib.lpNorm p.toReal (tensorPow h k)) =
          fun a : X => Cslib.lpNorm p.toReal (tensorPow h k) * |h a| :=
        funext fun a => mul_comm _ _
      rw [hcomm, Cslib.lpNorm_const_mul hpos.ne',
        abs_of_nonneg (Cslib.lpNorm_nonneg _ _)]
      have h_abs : Cslib.lpNorm p.toReal (fun a => |h a|) = Cslib.lpNorm p.toReal h := by
        simp only [Cslib.lpNorm, abs_abs]
      rw [h_abs, ← extLpNorm_of_ne_top htop, extLpNorm_tensorPow hp h k,
        extLpNorm_of_ne_top htop, pow_succ]

end ExpectInnerAndLp

/-! ### Section 2: `Sum ∘ F` linear sums and `(δ, ε)`-`ℓ_p`-witnesses ([ChenLyu2021]) -/

section WitnessDefs

variable {X : Type*} [Fintype X] [Nonempty X]

/-- A `T`-term weighted linear combination `∑ i : Fin T, weight i * term i` (`Sum ∘ F`). -/
structure LinearSum (X : Type*) (T : ℕ) where
  /-- The real weights of the linear combination. -/
  weight : Fin T → ℝ
  /-- The summand functions from the base class. -/
  term : Fin T → (X → ℝ)

/-- Pointwise evaluation of a `LinearSum`. -/
@[expose] def LinearSum.eval {T : ℕ} (C : LinearSum X T) (x : X) : ℝ :=
  ∑ i : Fin T, C.weight i * C.term i x

/-- The `ℓ₁` weight `∑ i, |weight i|` of a `LinearSum`. -/
@[expose] def LinearSum.weightL1 {T : ℕ} (C : LinearSum X T) : ℝ :=
  ∑ i : Fin T, |C.weight i|

/-- All summands of `C` belong to the function family `F`. -/
@[expose] def LinearSum.AllMem {T : ℕ} (C : LinearSum X T) (F : Set (X → ℝ)) : Prop :=
  ∀ i : Fin T, C.term i ∈ F

/-- A **`(δ, ε)`-`ℓ_p`-witness** for `f : X → ℝ` against a class `F` [ChenLyu2021]: a function
`h : X → ℝ` satisfying `‖h‖_p ≤ 1 - δ` that is `ε`-indistinguishable from `f` by every test
function `g ∈ F`, i.e. `|⟨f - h, g⟩| ≤ ε`. -/
@[expose] def IsLpWitness (p : ℝ≥0∞) (f : X → ℝ) (F : Set (X → ℝ)) (δ ε : ℝ)
    (h : X → ℝ) : Prop :=
  extLpNorm p h ≤ 1 - δ ∧ ∀ g ∈ F, |expectInner (f - h) g| ≤ ε

/-- **Weak duality (soundness of `IsLpWitness`):** if `h` is a `(δ, ε)`-`ℓ_p`-witness for `f`
against `F` and `p, q` are Hölder conjugates, then every `Sum ∘ F` linear combination `C` with
`‖C‖_q ≤ 1` satisfies `⟨f, C⟩ - ε * weightL1(C) ≤ 1 - δ`. -/
theorem expectInner_sub_le_of_isLpWitness {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    {f : X → ℝ} {F : Set (X → ℝ)} {δ ε : ℝ} {h : X → ℝ}
    (hh : IsLpWitness p f F δ ε h) {T : ℕ} (C : LinearSum X T)
    (hmem : C.AllMem F) (hnorm : extLpNorm q C.eval ≤ 1) :
    expectInner f C.eval - ε * C.weightL1 ≤ 1 - δ := by
  have hsplit : expectInner f C.eval = expectInner h C.eval + expectInner (f - h) C.eval := by
    rw [expectInner_sub_left]
    ring
  have h1 : expectInner h C.eval ≤ 1 - δ := by
    calc expectInner h C.eval ≤ |expectInner h C.eval| := le_abs_self _
      _ ≤ extLpNorm p h * extLpNorm q C.eval := abs_expectInner_le_mul_extLpNorm hpq h C.eval
      _ ≤ extLpNorm p h * 1 :=
          mul_le_mul_of_nonneg_left hnorm (extLpNorm_nonneg p h)
      _ = extLpNorm p h := mul_one _
      _ ≤ 1 - δ := hh.1
  have h2 : expectInner (f - h) C.eval ≤ ε * C.weightL1 := by
    change expectInner (f - h) (fun x => ∑ i : Fin T, C.weight i * C.term i x) ≤ _
    rw [expectInner_sum_right, LinearSum.weightL1, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hsmul : expectInner (f - h) (fun x => C.weight i * C.term i x) =
        C.weight i * expectInner (f - h) (C.term i) :=
      expectInner_smul_right (C.weight i) (f - h) (C.term i)
    rw [hsmul]
    calc C.weight i * expectInner (f - h) (C.term i)
        ≤ |C.weight i * expectInner (f - h) (C.term i)| := le_abs_self _
      _ = |C.weight i| * |expectInner (f - h) (C.term i)| := abs_mul _ _
      _ ≤ |C.weight i| * ε := mul_le_mul_of_nonneg_left (hh.2 _ (hmem i)) (abs_nonneg _)
      _ = ε * |C.weight i| := mul_comm _ _
  linarith

end WitnessDefs

/-! ### Section 3: Strong Convex Duality, Sparsification, and Inapproximability-to-Witness -/

section StrongDualityAndWitnessLemma

variable {X : Type*} [Fintype X] [Nonempty X]

omit [Nonempty X] in
private theorem convex_and_isClosed_indistSet (f : X → ℝ) (F : Finset (X → ℝ)) (ε : ℝ) :
    Convex ℝ {h : X → ℝ | ∀ g ∈ F, expectInner (f - h) g ≤ ε} ∧
      IsClosed {h : X → ℝ | ∀ g ∈ F, expectInner (f - h) g ≤ ε} := by
  constructor
  · intro h₁ hh₁ h₂ hh₂ a b ha hb hab g hg
    have hlin : f - (a • h₁ + b • h₂) = a • (f - h₁) + b • (f - h₂) := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc f x - (a * h₁ x + b * h₂ x) = (a + b) * f x - (a * h₁ x + b * h₂ x) := by
            rw [hab, one_mul]
        _ = a * (f x - h₁ x) + b * (f x - h₂ x) := by ring
    rw [hlin, expectInner_add_left, expectInner_smul_left, expectInner_smul_left]
    calc a * expectInner (f - h₁) g + b * expectInner (f - h₂) g
        ≤ a * ε + b * ε := add_le_add (mul_le_mul_of_nonneg_left (hh₁ g hg) ha)
            (mul_le_mul_of_nonneg_left (hh₂ g hg) hb)
      _ = ε := by rw [← add_mul, hab, one_mul]
  · have heq : {h : X → ℝ | ∀ g ∈ F, expectInner (f - h) g ≤ ε} =
        ⋂ g ∈ F, {h : X → ℝ | expectInner (f - h) g ≤ ε} := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    refine isClosed_biInter fun g _ => isClosed_le ?_ continuous_const
    simp only [expectInner, Fintype.expect_eq_sum_div_card]
    fun_prop

private theorem continuousLinearMap_eq_expectInner [DecidableEq X] (L : (X → ℝ) →L[ℝ] ℝ)
    (v : X → ℝ) :
    L v = expectInner (fun x => (Fintype.card X : ℝ) * L (Pi.single x 1)) v := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hv : v = ∑ x : X, v x • Pi.single x (1 : ℝ) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul]
  rw [expectInner, Fintype.expect_eq_sum_div_card]
  have hsum : ∑ x : X, (Fintype.card X : ℝ) * L (Pi.single x 1) * v x =
      (Fintype.card X : ℝ) * ∑ x : X, v x * L (Pi.single x 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => by ring
  rw [hsum, mul_div_cancel_left₀ _ hN.ne']

private theorem hahn_banach_witness_separation
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (f : X → ℝ) (F : Finset (X → ℝ))
    (hneg : ∀ g ∈ F, -g ∈ F) {δ ε : ℝ} (hδ : δ ≤ 1) (hε : 0 < ε)
    (hwit : ¬ ∃ h : X → ℝ, IsLpWitness p f (F : Set (X → ℝ)) δ ε h) :
    ∃ (C : X → ℝ) (b : ℝ), C ≠ 0 ∧ (1 - δ) * extLpNorm q C < b ∧
      ∀ u : X → ℝ, (∀ g ∈ F, expectInner g u ≤ ε) → expectInner C u ≤ expectInner C f - b := by
  classical
  have hp1 : 1 ≤ p := hpq.one_le
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  let K₁ : Set (X → ℝ) := {h | extLpNorm p h ≤ 1 - δ}
  let K₂ : Set (X → ℝ) := {h | ∀ g ∈ F, expectInner (f - h) g ≤ ε}
  obtain ⟨hK₂_conv, hK₂_closed⟩ := convex_and_isClosed_indistSet f F ε
  have hdisj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_left]
    intro h hh₁ hh₂
    apply hwit
    refine ⟨h, hh₁, fun g hg => abs_le.2 ⟨?_, hh₂ g hg⟩⟩
    have hng := hh₂ (-g) (hneg g hg)
    rw [expectInner_neg_right] at hng
    linarith
  obtain ⟨L, a, b, hLa, hab, hbL⟩ := geometric_hahn_banach_compact_closed
    (convex_extLpNorm_le hp1 (1 - δ)) (isCompact_extLpNorm_le hp1 (1 - δ))
    hK₂_conv hK₂_closed hdisj
  let C : X → ℝ := fun x => (Fintype.card X : ℝ) * L (Pi.single x 1)
  have hL_eq (v : X → ℝ) : L v = expectInner C v := continuousLinearMap_eq_expectInner L v
  have h0K₁ : (0 : X → ℝ) ∈ K₁ := by
    change extLpNorm p (0 : X → ℝ) ≤ 1 - δ
    rw [extLpNorm_zero hp0]
    linarith
  have hfK₂ : f ∈ K₂ := fun g _ => by
    rw [sub_self, expectInner_zero_left]
    exact hε.le
  have hb_pos : 0 < b := (by simpa only [map_zero] using hLa 0 h0K₁ : 0 < a).trans hab
  have hC_ne : C ≠ 0 := by
    intro hC0
    have hbf := hbL f hfK₂
    rw [hL_eq f, hC0, expectInner_zero_left] at hbf
    linarith
  have hdual_lt : (1 - δ) * extLpNorm q C < b := by
    obtain ⟨h₀, hh₀_norm, hh₀_inner⟩ := exists_extLpNorm_eq_one_expectInner_eq hpq hC_ne
    have hmem : ((1 - δ) • h₀) ∈ K₁ := by
      change extLpNorm p ((1 - δ) • h₀) ≤ 1 - δ
      rw [extLpNorm_smul hp0, abs_of_nonneg (sub_nonneg.2 hδ), hh₀_norm, mul_one]
    have hlt := (hLa _ hmem).trans hab
    rwa [hL_eq, expectInner_smul_right, hh₀_inner] at hlt
  refine ⟨C, b, hC_ne, hdual_lt, fun u hu => ?_⟩
  have hfu : f - u ∈ K₂ := fun g hg => by
    have hgu := hu g hg
    rw [expectInner_comm] at hgu
    simpa only [sub_sub_cancel] using hgu
  have hlt := hbL (f - u) hfu
  rw [hL_eq, expectInner_sub_right] at hlt
  linarith

private theorem exists_nonneg_weights_of_separation
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (f : X → ℝ) (F : Finset (X → ℝ))
    {δ ε b : ℝ} (hε : 0 < ε) {C : X → ℝ} (hC_ne : C ≠ 0)
    (hdual_lt : (1 - δ) * extLpNorm q C < b)
    (hsep : ∀ u : X → ℝ, (∀ g ∈ F, expectInner g u ≤ ε) →
      expectInner C u ≤ expectInner C f - b) :
    ∃ w : F → ℝ, (∀ g, 0 ≤ w g) ∧
      extLpNorm q (fun x => ∑ g : F, w g * g.val x) = 1 ∧
      1 - δ + ε * (∑ g : F, w g) < expectInner f (fun x => ∑ g : F, w g * g.val x) := by
  classical
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hCq_pos : 0 < extLpNorm q C := lt_of_le_of_ne (extLpNorm_nonneg q C)
    (Ne.symm (mt (extLpNorm_eq_zero_iff hq0 C).1 hC_ne))
  let A : Matrix F X ℝ := Matrix.of fun g x => g.val x / (Fintype.card X : ℝ)
  let brhs : F → ℝ := fun _ => ε
  let cobj : X → ℝ := fun x => C x / (Fintype.card X : ℝ)
  have hAu (u : X → ℝ) (g : F) : (Matrix.mulVec A u) g = expectInner g.val u := by
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, expectInner,
      Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, sum_div]
  have hcu (u : X → ℝ) : dotProduct cobj u = expectInner C u := by
    simp only [dotProduct, cobj, expectInner, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div,
      sum_div]
  have hP : ∃ u : X → ℝ, Matrix.mulVec A u ≤ brhs := by
    refine ⟨0, fun g => ?_⟩
    rw [hAu 0 g, expectInner_zero_right]
    exact hε.le
  have hforall : ∀ u : X → ℝ, Matrix.mulVec A u ≤ brhs →
      dotProduct cobj u ≤ expectInner C f - b := fun u hu => by
    rw [hcu u]
    exact hsep u fun g hg => by simpa only [hAu u ⟨g, hg⟩] using hu ⟨g, hg⟩
  obtain ⟨α, hα_nonneg, hαA, hαb⟩ :=
    Matrix.exists_dual_le_of_forall_le A brhs cobj (expectInner C f - b) hP hforall
  have hC_repr (x : X) : C x = ∑ g : F, α g * g.val x := by
    have hx := congrFun hαA x
    simp only [Matrix.vecMul, dotProduct, A, Matrix.of_apply, cobj, mul_div_assoc', ← sum_div] at hx
    exact ((div_left_inj₀ hN.ne').1 hx).symm
  have hα_sum : ε * (∑ g : F, α g) ≤ expectInner C f - b := by
    rw [dotProduct, ← sum_mul, mul_comm] at hαb
    exact hαb
  let w : F → ℝ := fun g => α g / extLpNorm q C
  have hCw : (fun x => ∑ g : F, w g * g.val x) = (extLpNorm q C)⁻¹ • C := by
    funext x
    simp only [w, Pi.smul_apply, smul_eq_mul, hC_repr x, div_eq_inv_mul, mul_assoc, ← mul_sum]
  refine ⟨w, fun g => div_nonneg (hα_nonneg g) hCq_pos.le, ?_, ?_⟩
  · rw [hCw, extLpNorm_smul hq0, abs_of_pos (inv_pos.2 hCq_pos), inv_mul_cancel₀ hCq_pos.ne']
  · rw [hCw, expectInner_smul_right, expectInner_comm]
    have hw_sum : ∑ g : F, w g = (∑ g : F, α g) / extLpNorm q C := by
      simp only [w, ← sum_div]
    rw [hw_sum]
    have hstep : (1 - δ) * extLpNorm q C + ε * (∑ g : F, α g) < expectInner C f := by linarith
    have hdiv := div_lt_div_of_pos_right hstep hCq_pos
    rw [add_div, mul_div_cancel_right₀ _ hCq_pos.ne', mul_div_assoc] at hdiv
    rwa [← div_eq_inv_mul]

/-- **Exact convex duality for `(δ, ε)`-`ℓ_p`-witnesses:** for any finite negation-closed family
`F`, Hölder conjugates `p, q ∈ [1, ∞]`, `δ ≤ 1`, and `ε > 0`, either `f` has a
`(δ, ε)`-`ℓ_p`-witness against `F`, or there exist nonnegative weights `w : F → ℝ` such that
`C(x) = ∑ g : F, w g * g(x)` satisfies `‖C‖_q = 1` and `1 - δ + ε * ∑ g, w g < ⟨f, C⟩`. -/
theorem exists_isLpWitness_or_exists_nonneg_linearSum
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (f : X → ℝ) (F : Finset (X → ℝ))
    (hneg : ∀ g ∈ F, -g ∈ F) {δ ε : ℝ} (hδ : δ ≤ 1) (hε : 0 < ε) :
    (∃ h : X → ℝ, IsLpWitness p f (F : Set (X → ℝ)) δ ε h) ∨
      ∃ w : F → ℝ, (∀ g, 0 ≤ w g) ∧
        extLpNorm q (fun x => ∑ g : F, w g * g.val x) = 1 ∧
        1 - δ + ε * (∑ g : F, w g) < expectInner f (fun x => ∑ g : F, w g * g.val x) := by
  by_cases hwit : ∃ h : X → ℝ, IsLpWitness p f (F : Set (X → ℝ)) δ ε h
  · exact Or.inl hwit
  · right
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hpq.symm.one_le).ne'
    obtain ⟨C, b, hC_ne, hdual_lt, hsep⟩ :=
      hahn_banach_witness_separation hpq f F hneg hδ hε hwit
    exact exists_nonneg_weights_of_separation hq0 f F hε hC_ne hdual_lt hsep

omit [Nonempty X] in
/-- **Finite-domain Hoeffding / Maurey sparsification:** given a probability distribution `μ` on
`ι` and `[-1, 1]`-bounded functions `g : ι → X → ℝ`, if `2 * |X| * exp (-T * η² / 2) < 1`, then
there exist `T` samples whose uniform average approximates `∑ i, μ i * g i` within `η`
everywhere on `X`. -/
private theorem exists_hoeffding_sample {ι : Type*} [Fintype ι]
    (g : ι → X → ℝ) (hg : ∀ i x, |g i x| ≤ 1)
    (μ : ι → ℝ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    {T : ℕ} {η : ℝ} (hη : 0 < η)
    (hprob : 2 * (Fintype.card X : ℝ) * Real.exp (-(T : ℝ) * η ^ 2 / 2) < 1) :
    ∃ idx : Fin T → ι, ∀ x : X,
      |(∑ t : Fin T, g (idx t) x) / T - ∑ i, μ i * g i x| ≤ η := by
  classical
  have htsum : HasSum (fun i : ι => ENNReal.ofReal (μ i)) 1 := by
    have hs := hasSum_fintype (fun i : ι => ENNReal.ofReal (μ i))
    rwa [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hμ0 i), hμ1, ENNReal.ofReal_one] at hs
  let q : PMF ι := ⟨fun i => ENNReal.ofReal (μ i), htsum⟩
  have hq_toReal (i : ι) : (q i).toReal = μ i := ENNReal.toReal_ofReal (hμ0 i)
  let P : PMF (Fin T → ι) := Cslib.Probability.PMF.pi fun _ : Fin T => q
  let bad (x : X) : Set (Fin T → ι) :=
    {idx | η < |(∑ t : Fin T, g (idx t) x) / T - ∑ i, μ i * g i x|}
  have hbad (x : X) :
      P.toOuterMeasure (bad x) ≤ ENNReal.ofReal (2 * Real.exp (-(T : ℝ) * η ^ 2 / 2)) := by
    have hsub : bad x ⊆ {idx | η ≤ |(∑ t : Fin T, g (idx t) x) / T -
        ∑ i, (q i).toReal * g i x|} := by
      intro idx hidx
      simp only [bad, Set.mem_ofPred_eq, hq_toReal] at hidx ⊢
      exact hidx.le
    refine (P.toOuterMeasure.mono hsub).trans ?_
    refine (Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := T) q
      (fun i => g i x) (fun i => hg i x) hη.le).trans_eq ?_
    congr 3
    ring
  have hunion : P.toOuterMeasure (⋃ x : X, bad x) < 1 := by
    calc P.toOuterMeasure (⋃ x : X, bad x)
        ≤ ∑' x : X, P.toOuterMeasure (bad x) := MeasureTheory.measure_iUnion_le bad
      _ = ∑ x : X, P.toOuterMeasure (bad x) := tsum_fintype _
      _ ≤ ∑ _x : X, ENNReal.ofReal (2 * Real.exp (-(T : ℝ) * η ^ 2 / 2)) :=
          Finset.sum_le_sum fun x _ => hbad x
      _ = ENNReal.ofReal (2 * (Fintype.card X : ℝ) * Real.exp (-(T : ℝ) * η ^ 2 / 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          ring
      _ < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hprob
      _ = 1 := ENNReal.ofReal_one
  have hne : (⋃ x : X, bad x) ≠ Set.univ := by
    intro huniv
    have huniv_eq : P.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply]
      simpa only [Set.indicator_univ] using P.tsum_coe
    rw [huniv, huniv_eq] at hunion
    exact lt_irrefl 1 hunion
  obtain ⟨idx, hidx⟩ : ∃ idx, idx ∉ ⋃ x : X, bad x := by
    by_contra hall
    push Not at hall
    exact hne (Set.eq_univ_iff_forall.2 hall)
  exact ⟨idx, fun x => not_lt.1 fun hlt => hidx (Set.mem_iUnion.2 ⟨x, hlt⟩)⟩

omit [Nonempty X] in
/-- Carathéodory reduction for nonnegative linear combinations in `X → ℝ`: any nonnegative
linear combination of `F` with total weight `W > 0` equals a nonnegative combination of at most
`Fintype.card X + 1` elements of `F` with the same total weight `W`. -/
private theorem exists_caratheodory_linearSum (F : Finset (X → ℝ)) (w : F → ℝ)
    (hw0 : ∀ g, 0 ≤ w g) {W : ℝ} (hW : W = ∑ g : F, w g) (hWpos : 0 < W) :
    ∃ T : ℕ, T ≤ Fintype.card X + 1 ∧
      ∃ C : LinearSum X T, C.AllMem (F : Set (X → ℝ)) ∧ (∀ i, 0 ≤ C.weight i) ∧
        C.weightL1 = W ∧ C.eval = fun x => ∑ g : F, w g * g.val x := by
  classical
  let avg : X → ℝ := fun x => ∑ g : F, (w g / W) * g.val x
  have hmem_hull : avg ∈ convexHull ℝ (F : Set (X → ℝ)) := by
    rw [Finset.mem_convexHull']
    refine ⟨fun g => if hg : g ∈ F then w ⟨g, hg⟩ / W else 0, ?_, ?_, ?_⟩
    · intro g hg
      simp only [hg, ↓reduceDIte]
      exact div_nonneg (hw0 _) hWpos.le
    · have hsum : ∑ g ∈ F, (if hg : g ∈ F then w ⟨g, hg⟩ / W else 0) =
          ∑ g : F, w g / W := by
        rw [← Finset.sum_attach F (fun g => if hg : g ∈ F then w ⟨g, hg⟩ / W else 0)]
        refine sum_congr rfl fun g _ => by simp only [g.property, ↓reduceDIte]
      rw [hsum, ← sum_div, ← hW, div_self hWpos.ne']
    · funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, avg]
      rw [← Finset.sum_attach F (fun g => (if hg : g ∈ F then w ⟨g, hg⟩ / W else 0) * g x)]
      refine sum_congr rfl fun g _ => by simp only [g.property, ↓reduceDIte]
  have hunion := convexHull_eq_union (𝕜 := ℝ) (s := (F : Set (X → ℝ)))
  rw [hunion, Set.mem_iUnion] at hmem_hull
  obtain ⟨t, ht⟩ := hmem_hull
  simp only [Set.mem_iUnion, exists_prop] at ht
  obtain ⟨ht_sub, ht_indep, havg_t⟩ := ht
  have ht_card : t.card ≤ Fintype.card X + 1 := by
    have hcard :
        Fintype.card t ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → X → ℝ))) + 1 :=
      AffineIndependent.card_le_finrank_succ ht_indep
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → X → ℝ))) ≤
        Module.finrank ℝ (X → ℝ) := Submodule.finrank_le _
    rw [Fintype.card_coe] at hcard
    rw [Module.finrank_pi] at hle
    omega
  rw [Finset.mem_convexHull'] at havg_t
  obtain ⟨μ, hμ0, hμ1, hμ_eq⟩ := havg_t
  let e : Fin t.card ≃ t := t.equivFin.symm
  let C : LinearSum X t.card :=
    { weight := fun i => W * μ (e i).val
      term := fun i => (e i).val }
  refine ⟨t.card, ht_card, C, fun i => ht_sub (e i).property,
    fun i => mul_nonneg hWpos.le (hμ0 _ (e i).property), ?_, ?_⟩
  · simp only [LinearSum.weightL1, C]
    have habs (i : Fin t.card) : |W * μ (e i).val| = W * μ (e i).val :=
      abs_of_nonneg (mul_nonneg hWpos.le (hμ0 _ (e i).property))
    simp_rw [habs, ← mul_sum]
    have hsum : ∑ i : Fin t.card, μ (e i).val = ∑ g ∈ t, μ g := by
      rw [Equiv.sum_comp e (fun g : t => μ g.val), Finset.sum_coe_sort t μ]
    rw [hsum, hμ1, mul_one]
  · funext x
    simp only [LinearSum.eval, C]
    have h1 : ∑ i : Fin t.card, W * μ (e i).val * (e i).val x =
        W * ∑ g ∈ t, μ g * g x := by
      simp_rw [mul_assoc, ← mul_sum]
      congr 1
      rw [Equiv.sum_comp e (fun g : t => μ g.val * g.val x),
        Finset.sum_coe_sort t (fun g => μ g * g x)]
    have h2 : ∑ g ∈ t, μ g * g x = avg x := by
      have := congrFun hμ_eq x
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [h1, h2]
    simp only [avg, mul_sum]
    refine sum_congr rfl fun g _ => by field_simp [hWpos.ne']

private theorem le_one_of_forall_zero_linearSum_lt {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (f : X → ℝ) (F : Set (X → ℝ)) {δ : ℝ} {B : ℕ}
    (hno : ∀ (T : ℕ), T ≤ B → ∀ (C : LinearSum X T),
      C.AllMem F → extLpNorm q C.eval ≤ 1 → expectInner f C.eval < 1 - δ) :
    δ ≤ 1 := by
  let C0 : LinearSum X 0 := ⟨Fin.elim0, Fin.elim0⟩
  have h0eval : C0.eval = 0 := by
    funext x
    simp only [LinearSum.eval, Fin.sum_univ_zero, Pi.zero_apply]
  have h0norm : extLpNorm q C0.eval ≤ 1 := by
    rw [h0eval, extLpNorm_zero hq0]
    exact zero_le_one
  have hlt := hno 0 (Nat.zero_le B) C0 (fun i => Fin.elim0 i) h0norm
  rw [h0eval, expectInner_zero_right] at hlt
  linarith

private theorem abs_expectInner_le_of_abs_le_one {f w : X → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hw : ∀ x, |w x| ≤ M) :
    |expectInner f w| ≤ M := by
  calc |expectInner f w|
      ≤ extLpNorm 1 f * extLpNorm ⊤ w :=
        abs_expectInner_le_mul_extLpNorm holderConjugate_one_top f w
    _ ≤ extLpNorm ⊤ f * extLpNorm ⊤ w :=
        mul_le_mul_of_nonneg_right (extLpNorm_le_extLpNorm_top one_ne_zero f)
          (extLpNorm_nonneg ⊤ w)
    _ ≤ 1 * M := mul_le_mul (extLpNorm_top_le_iff.2 hf)
        (extLpNorm_top_le_iff.2 hw) (extLpNorm_nonneg ⊤ w) zero_le_one
    _ = M := one_mul M

private theorem isLpWitness_zero_of_one_le_eps {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) (F : Finset (X → ℝ)) (hFbdd : ∀ g ∈ F, ∀ x, |g x| ≤ 1)
    {δ ε : ℝ} (hδ1 : δ ≤ 1) (hε1 : 1 ≤ ε) :
    IsLpWitness p f (F : Set (X → ℝ)) δ ε 0 := by
  refine ⟨?_, fun g hg => ?_⟩
  · rw [extLpNorm_zero hp0]
    linarith
  · rw [sub_zero]
    exact (abs_expectInner_le_of_abs_le_one hf (hFbdd g hg)).trans hε1

private theorem exists_sparse_linearSum_of_hoeffding {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (F : Finset (X → ℝ)) (hFbdd : ∀ g ∈ F, ∀ x, |g x| ≤ 1)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hε : 0 < ε) {B : ℕ} (hBpos : 0 < B)
    (hBprob : 2 * (Fintype.card X : ℝ) * Real.exp (-(B : ℝ) * ε ^ 2 / 8) < 1)
    (w : F → ℝ) (hw0 : ∀ g, 0 ≤ w g)
    (hWpos : 0 < ∑ g : F, w g)
    (hCnorm : extLpNorm q (fun x => ∑ g : F, w g * g.val x) = 1)
    (hCcorr : 1 - δ + ε * (∑ g : F, w g) < expectInner f (fun x => ∑ g : F, w g * g.val x)) :
    ∃ Cs : LinearSum X B, Cs.AllMem (F : Set (X → ℝ)) ∧ extLpNorm q Cs.eval ≤ 1 ∧
      1 - δ < expectInner f Cs.eval := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  set C : X → ℝ := fun x => ∑ g : F, w g * g.val x
  set W : ℝ := ∑ g : F, w g
  let μ : F → ℝ := fun g => w g / W
  have hμ1 : ∑ g : F, μ g = 1 := by
    simp only [μ, ← sum_div]
    exact div_self hWpos.ne'
  have hprob' : 2 * (Fintype.card X : ℝ) * Real.exp (-(B : ℝ) * (ε / 2) ^ 2 / 2) < 1 := by
    refine (le_of_eq ?_).trans_lt hBprob
    congr 2
    ring
  obtain ⟨idx, hidx⟩ := exists_hoeffding_sample (fun g : F => g.val)
    (fun g x => hFbdd g.val g.property x) μ (fun g => div_nonneg (hw0 g) hWpos.le) hμ1
    (half_pos hε) hprob'
  let S : X → ℝ := fun x => (W / B) * ∑ t : Fin B, (idx t).val x
  have hdiff (x : X) : |S x - C x| ≤ ε * W / 2 := by
    have hCmean : C x = W * ∑ g : F, μ g * g.val x := by
      simp only [C, μ, mul_sum]
      refine sum_congr rfl fun g _ => by field_simp [hWpos.ne']
    have hSC : S x - C x =
        W * ((∑ t : Fin B, (idx t).val x) / B - ∑ g : F, μ g * g.val x) := by
      simp only [S, hCmean]
      ring
    rw [hSC, abs_mul, abs_of_pos hWpos]
    calc W * |(∑ t : Fin B, (idx t).val x) / B - ∑ g : F, μ g * g.val x|
        ≤ W * (ε / 2) := mul_le_mul_of_nonneg_left (hidx x) hWpos.le
      _ = ε * W / 2 := by ring
  have hdenom_pos : 0 < 1 + ε * W / 2 := by positivity
  let Cs : LinearSum X B :=
    { weight := fun _ => W / (B * (1 + ε * W / 2))
      term := fun t => (idx t).val }
  have hCs_eval : Cs.eval = (1 + ε * W / 2)⁻¹ • S := by
    funext x
    have hBne : (B : ℝ) ≠ 0 := (Nat.cast_pos.2 hBpos).ne'
    simp only [LinearSum.eval, Cs, Pi.smul_apply, smul_eq_mul, S, ← mul_sum]
    field_simp [hdenom_pos.ne', hBne]
  have hS_norm : extLpNorm q S ≤ 1 + ε * W / 2 := by
    have hSC_norm : extLpNorm q (S - C) ≤ ε * W / 2 :=
      (extLpNorm_le_extLpNorm_top hq0 (S - C)).trans (extLpNorm_top_le_iff.2 hdiff)
    calc extLpNorm q S = extLpNorm q (C + (S - C)) := by rw [add_sub_cancel]
      _ ≤ extLpNorm q C + extLpNorm q (S - C) := extLpNorm_add_le hq1 C (S - C)
      _ ≤ 1 + ε * W / 2 := by linarith
  have hCs_norm : extLpNorm q Cs.eval ≤ 1 := by
    rw [hCs_eval, extLpNorm_smul hq0, abs_of_pos (inv_pos.2 hdenom_pos), ← div_eq_inv_mul]
    exact (div_le_one hdenom_pos).2 hS_norm
  have hS_corr : 1 - δ + ε * W / 2 < expectInner f S := by
    have hge := (abs_le.1 (abs_expectInner_le_of_abs_le_one (w := S - C) hf hdiff)).1
    have hsplit : expectInner f S = expectInner f C + expectInner f (S - C) := by
      rw [expectInner_sub_right]
      ring
    linarith
  refine ⟨Cs, fun t => (idx t).property, hCs_norm, ?_⟩
  rw [hCs_eval, expectInner_smul_right, ← div_eq_inv_mul, lt_div_iff₀ hdenom_pos]
  have hεW_pos : 0 < ε * W / 2 := by positivity
  nlinarith

/-- **Generalized `ℓ_p`-Norm Hardcore Lemma (domain-parametric form):** for any finite nonempty
domain `X`, finite negation-closed family `F` of `[-1, 1]`-bounded functions, Hölder conjugates
`p, q ∈ [1, ∞]`, `[-1, 1]`-bounded `f`, `δ : ℝ`, `ε > 0`, and any sparsity budget `B` satisfying
either `Fintype.card X + 1 ≤ B` or (`1 ≤ B` and `2 * |X| * exp (-B * ε² / 8) < 1`), if every
`Sum ∘ F` linear combination `C` with at most `B` terms and `‖C‖_q ≤ 1` has `⟨f, C⟩ < 1 - δ`,
then `f` admits a `(δ, ε)`-`ℓ_p`-witness against `F`. -/
theorem exists_isLpWitness_of_forall_sumComplexity_lt_general
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (F : Finset (X → ℝ)) (hneg : ∀ g ∈ F, -g ∈ F) (hFbdd : ∀ g ∈ F, ∀ x, |g x| ≤ 1)
    {δ ε : ℝ} (hε : 0 < ε) {B : ℕ}
    (hB : Fintype.card X + 1 ≤ B ∨
      (0 < B ∧ 2 * (Fintype.card X : ℝ) * Real.exp (-(B : ℝ) * ε ^ 2 / 8) < 1))
    (hno : ∀ (T : ℕ), T ≤ B → ∀ (C : LinearSum X T),
      C.AllMem (F : Set (X → ℝ)) → extLpNorm q C.eval ≤ 1 →
      expectInner f C.eval < 1 - δ) :
    ∃ h : X → ℝ, IsLpWitness p f (F : Set (X → ℝ)) δ ε h := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hpq.one_le).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hpq.symm.one_le).ne'
  by_cases hδ0 : δ ≤ 0
  · refine ⟨f, ?_, fun g _ => ?_⟩
    · calc extLpNorm p f ≤ extLpNorm ⊤ f := extLpNorm_le_extLpNorm_top hp0 f
        _ ≤ 1 := extLpNorm_top_le_iff.2 hf
        _ ≤ 1 - δ := by linarith
    · rw [sub_self, expectInner_zero_left, abs_zero]
      exact hε.le
  push Not at hδ0
  have hδ1 : δ ≤ 1 := le_one_of_forall_zero_linearSum_lt hq0 f (F : Set (X → ℝ)) hno
  by_cases hε1 : 1 ≤ ε
  · exact ⟨0, isLpWitness_zero_of_one_le_eps hp0 f hf F hFbdd hδ1 hε1⟩
  push Not at hε1
  rcases exists_isLpWitness_or_exists_nonneg_linearSum hpq f F hneg hδ1 hε with hwit | hdual
  · exact hwit
  exfalso
  obtain ⟨w, hw0, hCnorm, hCcorr⟩ := hdual
  set W : ℝ := ∑ g : F, w g
  have hWpos : 0 < W := by
    refine lt_of_le_of_ne (sum_nonneg fun g _ => hw0 g) fun hWeq => ?_
    have hall0 : ∀ g : F, w g = 0 := fun g =>
      (sum_eq_zero_iff_of_nonneg fun g' _ => hw0 g').1 hWeq.symm g (mem_univ g)
    have hC0 : (fun x => ∑ g : F, w g * g.val x) = 0 := by
      funext x
      simp only [hall0, zero_mul, sum_const_zero, Pi.zero_apply]
    rw [hC0, extLpNorm_zero hq0] at hCnorm
    norm_num at hCnorm
  rcases hB with hCar | ⟨hBpos, hBprob⟩
  · obtain ⟨T, hTB, Cs, hmem, _, _, heval⟩ :=
      exists_caratheodory_linearSum F w hw0 rfl hWpos
    have hlt := hno T (hTB.trans hCar) Cs hmem (heval.symm ▸ hCnorm.le)
    rw [heval] at hlt
    have : 0 ≤ ε * W := mul_nonneg hε.le hWpos.le
    linarith
  · obtain ⟨Cs, hmem, hnorm, hcorr⟩ := exists_sparse_linearSum_of_hoeffding hpq.symm.one_le
      f hf F hFbdd hδ0 hε hBpos hBprob w hw0 hWpos hCnorm hCcorr
    linarith [hno B le_rfl Cs hmem hnorm]

/-- **Inapproximability-to-Witness Lemma** [ChenLyu2021]: let `n ≥ 1`, let `F` be a finite
negation-closed collection of `[-1, 1]`-bounded functions on `BitString n`, and let `p, q ∈ [1, ∞]`
be Hölder conjugates. For every `[-1, 1]`-bounded function `f : BitString n → ℝ` and `δ : ℝ`,
`ε > 0`, if `⟨f, C⟩ < 1 - δ` for every `Sum ∘ F` linear combination `C` with at most
`⌊10 * (n : ℝ) / ε ^ 2⌋₊` terms and `‖C‖_q ≤ 1`, then there exists a `(δ, ε)`-`ℓ_p`-witness `h`
for `f` against `F`. -/
theorem exists_isLpWitness_of_forall_sumComplexity_lt {n : ℕ} (hn : 1 ≤ n)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (f : BitString n → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (F : Finset (BitString n → ℝ)) (hneg : ∀ g ∈ F, -g ∈ F) (hFbdd : ∀ g ∈ F, ∀ x, |g x| ≤ 1)
    {δ ε : ℝ} (hε : 0 < ε)
    (hno : ∀ (T : ℕ), T ≤ ⌊10 * (n : ℝ) / ε ^ 2⌋₊ → ∀ (C : LinearSum (BitString n) T),
      C.AllMem (F : Set (BitString n → ℝ)) → extLpNorm q C.eval ≤ 1 →
      expectInner f C.eval < 1 - δ) :
    ∃ h : BitString n → ℝ, IsLpWitness p f (F : Set (BitString n → ℝ)) δ ε h := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hpq.one_le).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hpq.symm.one_le).ne'
  by_cases hε1 : 1 ≤ ε
  · exact ⟨0, isLpWitness_zero_of_one_le_eps hp0 f hf F hFbdd
      (le_one_of_forall_zero_linearSum_lt hq0 f (F : Set (BitString n → ℝ)) hno) hε1⟩
  push Not at hε1
  refine exists_isLpWitness_of_forall_sumComplexity_lt_general hpq f hf F hneg hFbdd hε ?_ hno
  set B : ℕ := ⌊10 * (n : ℝ) / ε ^ 2⌋₊
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
  have hB_ge : 10 * (n : ℝ) / ε ^ 2 - 1 < (B : ℝ) := by
    have := Nat.lt_floor_add_one (10 * (n : ℝ) / ε ^ 2)
    linarith
  by_cases hn1 : n = 1
  · left
    rw [BitString.card, hn1]
    have h3 : ((2 ^ 1 + 1 : ℕ) : ℝ) ≤ 10 * ((1 : ℕ) : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ hε2_pos]
      norm_num
      nlinarith
    have : 2 ^ 1 + 1 ≤ ⌊10 * ((1 : ℕ) : ℝ) / ε ^ 2⌋₊ := Nat.le_floor h3
    simpa only [B, hn1] using this
  · right
    have hn2 : 2 ≤ n := by omega
    have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hBpos : 0 < B := by
      refine Nat.floor_pos.2 ?_
      rw [one_le_div hε2_pos]
      nlinarith
    refine ⟨hBpos, ?_⟩
    rw [BitString.card]
    have hcard_pos : (0 : ℝ) < 2 * (2 ^ n : ℕ) := by positivity
    rw [← Real.log_lt_log_iff (by positivity) zero_lt_one, Real.log_one,
      Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul two_ne_zero (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog2 : Real.log 2 < 7 / 10 := by
      have := Real.log_two_lt_d9
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hBmul : 9.5 * (n : ℝ) < (B : ℝ) * ε ^ 2 := by
      have h1 : 10 * (n : ℝ) - ε ^ 2 < (B : ℝ) * ε ^ 2 := by
        have := mul_lt_mul_of_pos_right hB_ge hε2_pos
        rwa [sub_mul, div_mul_cancel₀ _ hε2_pos.ne', one_mul] at this
      nlinarith
    nlinarith

/-- Boolean-function form of the inapproximability-to-witness lemma [ChenLyu2021] using the
`±1` encoding `Cslib.BitString.signVal`. -/
theorem exists_isLpWitness_signVal_of_forall_sumComplexity_lt {n : ℕ} (hn : 1 ≤ n)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (f : BooleanFunction n)
    (F : Finset (BitString n → ℝ)) (hneg : ∀ g ∈ F, -g ∈ F) (hFbdd : ∀ g ∈ F, ∀ x, |g x| ≤ 1)
    {δ ε : ℝ} (hε : 0 < ε)
    (hno : ∀ (T : ℕ), T ≤ ⌊10 * (n : ℝ) / ε ^ 2⌋₊ → ∀ (C : LinearSum (BitString n) T),
      C.AllMem (F : Set (BitString n → ℝ)) → extLpNorm q C.eval ≤ 1 →
      expectInner (fun x => BitString.signVal (f x)) C.eval < 1 - δ) :
    ∃ h : BitString n → ℝ,
      IsLpWitness p (fun x => BitString.signVal (f x)) (F : Set (BitString n → ℝ)) δ ε h :=
  exists_isLpWitness_of_forall_sumComplexity_lt hn hpq _
    (fun x => by cases f x <;> simp [BitString.signVal]) F hneg hFbdd hε hno

end StrongDualityAndWitnessLemma

/-! ### Section 4: `ℓ_1`-Witness XOR Lemma (`p = 1`) and Specializations (`p = ∞`, `4/3`) -/

section XORLemmaAndSpecializations

private theorem expectInner_tensorPow_succ_split {X : Type*} [Fintype X]
    (f h : X → ℝ) (k : ℕ) (G : (Fin (k + 1) → X) → ℝ) :
    expectInner (tensorPow f (k + 1)) G =
      (𝔼 t : Fin k → X, tensorPow f k t * (𝔼 y : X, (f y - h y) * G (Fin.cons y t))) +
      𝔼 y : X, h y * (𝔼 t : Fin k → X, tensorPow f k t * G (Fin.cons y t)) := by
  rw [expectInner,
    Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (k + 1) => X).symm
      (fun u => tensorPow f (k + 1) u * G u)
      (fun p => f p.1 * tensorPow f k p.2 * G (Fin.cons p.1 p.2))
      (fun u => by
        have hcons : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
        simp only [tensorPow, Fin.prod_univ_succ, Fin.consEquiv_symm_apply]
        change (f (u 0) * ∏ i : Fin k, f (u i.succ)) * G u =
          (f (u 0) * ∏ i : Fin k, f (Fin.tail u i)) * G (Fin.cons (u 0) (Fin.tail u))
        rw [hcons]
        rfl),
    Fintype.expect_prod_type]
  have hcomm : (𝔼 y : X, 𝔼 t : Fin k → X, f y * tensorPow f k t * G (Fin.cons y t)) =
      (𝔼 t : Fin k → X, 𝔼 y : X, tensorPow f k t * ((f y - h y) * G (Fin.cons y t))) +
      (𝔼 y : X, 𝔼 t : Fin k → X, h y * (tensorPow f k t * G (Fin.cons y t))) := by
    rw [expect_comm (s := univ) (t := univ)
      (f := fun (t : Fin k → X) (y : X) => tensorPow f k t * ((f y - h y) * G (Fin.cons y t))),
      ← expect_add_distrib]
    refine expect_congr rfl fun y _ => ?_
    rw [← expect_add_distrib]
    refine expect_congr rfl fun t _ => by ring
  rw [hcomm]
  congr 1
  · refine expect_congr rfl fun t _ => by rw [← mul_expect]
  · refine expect_congr rfl fun y _ => by rw [← mul_expect]

private theorem abs_expect_tensorPow_sub_le {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) {F : Set (X → ℝ)} {δ ε : ℝ}
    {h : X → ℝ} (hh : IsLpWitness 1 f F δ ε h) {k : ℕ} (G : (Fin (k + 1) → X) → ℝ)
    (hF : ∀ (i : Fin (k + 1)) (t : Fin (k + 1) → X), (fun y => G (Function.update t i y)) ∈ F) :
    |𝔼 t : Fin k → X, tensorPow f k t * (𝔼 y : X, (f y - h y) * G (Fin.cons y t))| ≤ ε := by
  obtain ⟨z⟩ := ‹Nonempty X›
  refine (abs_expect_le _ _).trans ?_
  calc 𝔼 t : Fin k → X, |tensorPow f k t * (𝔼 y : X, (f y - h y) * G (Fin.cons y t))|
      ≤ 𝔼 _t : Fin k → X, ε := by
        refine expect_le_expect fun t _ => ?_
        rw [abs_mul]
        have htf : |tensorPow f k t| ≤ 1 := by
          simp only [tensorPow, abs_prod]
          calc ∏ i : Fin k, |f (t i)|
              ≤ ∏ _i : Fin k, (1 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hf (t i)
            _ = 1 := prod_const_one
        have hrest : (fun y => G (Fin.cons y t)) ∈ F := by
          have h0 := hF 0 (Fin.cons z t)
          simpa only [Fin.update_cons_zero] using h0
        have hind : |𝔼 y : X, (f y - h y) * G (Fin.cons y t)| ≤ ε := hh.2 _ hrest
        calc |tensorPow f k t| * |𝔼 y : X, (f y - h y) * G (Fin.cons y t)|
            ≤ 1 * ε := mul_le_mul htf hind (abs_nonneg _) zero_le_one
          _ = ε := one_mul ε
    _ = ε := Fintype.expect_const ε

/-- **`ℓ_1`-witness tensor XOR bound** [ChenLyu2021]: if `h` is a `(δ, ε)`-`ℓ_1`-witness for a
`[-1, 1]`-bounded function `f` against `F`, then every `[-1, 1]`-bounded function `G` on `k`-tuples
whose single-coordinate restrictions lie in `F` has correlation at most
`ε * ∑_{j < k} (1 - δ)^j + (1 - δ)^k` with `f^{\otimes k}`. -/
theorem abs_expectInner_tensorPow_le_sum_of_isL1Witness {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) {F : Set (X → ℝ)} {δ ε : ℝ}
    {h : X → ℝ} (hh : IsLpWitness 1 f F δ ε h) :
    ∀ (k : ℕ) (G : (Fin k → X) → ℝ),
      (∀ t, |G t| ≤ 1) →
      (∀ (i : Fin k) (t : Fin k → X), (fun y => G (Function.update t i y)) ∈ F) →
      |expectInner (tensorPow f k) G| ≤
        ε * (∑ j ∈ Finset.range k, (1 - δ) ^ j) + (1 - δ) ^ k
  | 0, G, hG, _ => by
    have h0 : expectInner (tensorPow f 0) G = G Fin.elim0 := by
      have hfun : (fun t : Fin 0 → X => tensorPow f 0 t * G t) = fun _ => G Fin.elim0 := by
        funext t
        have ht : t = Fin.elim0 := Subsingleton.elim t Fin.elim0
        rw [ht]
        simp only [tensorPow, Fin.prod_univ_zero, one_mul]
      rw [expectInner, hfun, Fintype.expect_const]
    rw [h0, Finset.sum_range_zero, mul_zero, zero_add, pow_zero]
    exact hG Fin.elim0
  | k + 1, G, hG, hF => by
    obtain ⟨z⟩ := ‹Nonempty X›
    have hterm1 := abs_expect_tensorPow_sub_le hf hh G hF
    let B : ℝ := ε * (∑ j ∈ Finset.range k, (1 - δ) ^ j) + (1 - δ) ^ k
    have hB_nonneg : 0 ≤ B := by
      have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hh.2 _ (hF 0 (fun _ => z)))
      have h1δ : 0 ≤ 1 - δ := (extLpNorm_nonneg 1 h).trans hh.1
      dsimp only [B]
      positivity
    have hterm2 : |𝔼 y : X, h y * (𝔼 t : Fin k → X, tensorPow f k t * G (Fin.cons y t))| ≤
        (1 - δ) * B := by
      refine (abs_expect_le _ _).trans ?_
      have hih (y : X) : |𝔼 t : Fin k → X, tensorPow f k t * G (Fin.cons y t)| ≤ B :=
        abs_expectInner_tensorPow_le_sum_of_isL1Witness hf hh k (fun t => G (Fin.cons y t))
          (fun t => hG (Fin.cons y t))
          (fun i t => by
            have := hF i.succ (Fin.cons y t)
            simpa only [Fin.cons_update] using this)
      calc 𝔼 y : X, |h y * (𝔼 t : Fin k → X, tensorPow f k t * G (Fin.cons y t))|
          ≤ 𝔼 y : X, |h y| * B := by
            refine expect_le_expect fun y _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hih y) (abs_nonneg _)
        _ = extLpNorm 1 h * B := by rw [← expect_mul, extLpNorm_one]
        _ ≤ (1 - δ) * B := mul_le_mul_of_nonneg_right hh.1 hB_nonneg
    have hsum_eq :
        ε + (1 - δ) * B = ε * (∑ j ∈ Finset.range (k + 1), (1 - δ) ^ j) + (1 - δ) ^ (k + 1) := by
      dsimp only [B]
      have hgeom : (1 - δ) * ∑ j ∈ Finset.range k, (1 - δ) ^ j =
          ∑ j ∈ Finset.range k, (1 - δ) ^ (j + 1) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => by rw [pow_succ']
      rw [mul_add, ← mul_assoc, mul_comm (1 - δ) ε, mul_assoc, hgeom,
        Finset.sum_range_succ', pow_zero, pow_succ']
      ring
    calc |expectInner (tensorPow f (k + 1)) G|
        ≤ |𝔼 t : Fin k → X, tensorPow f k t * (𝔼 y : X, (f y - h y) * G (Fin.cons y t))| +
          |𝔼 y : X, h y * (𝔼 t : Fin k → X, tensorPow f k t * G (Fin.cons y t))| := by
            rw [expectInner_tensorPow_succ_split f h k G]
            exact abs_add_le _ _
      _ ≤ ε + (1 - δ) * B := add_le_add hterm1 hterm2
      _ = ε * (∑ j ∈ Finset.range (k + 1), (1 - δ) ^ j) + (1 - δ) ^ (k + 1) := hsum_eq

/-- Closed-form geometric-series version of `abs_expectInner_tensorPow_le_sum_of_isL1Witness`:
`|⟨f^{\otimes k}, G⟩| ≤ ε * (1 - (1 - δ)^k) / δ + (1 - δ)^k`. -/
theorem abs_expectInner_tensorPow_le_of_isL1Witness {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) {F : Set (X → ℝ)} {δ ε : ℝ} (hδ0 : 0 < δ)
    {h : X → ℝ} (hh : IsLpWitness 1 f F δ ε h) (k : ℕ) (G : (Fin k → X) → ℝ)
    (hG : ∀ t, |G t| ≤ 1)
    (hF : ∀ (i : Fin k) (t : Fin k → X), (fun y => G (Function.update t i y)) ∈ F) :
    |expectInner (tensorPow f k) G| ≤ ε * (1 - (1 - δ) ^ k) / δ + (1 - δ) ^ k := by
  have h := abs_expectInner_tensorPow_le_sum_of_isL1Witness hf hh k G hG hF
  have hgeom : ∑ j ∈ Finset.range k, (1 - δ) ^ j = (1 - (1 - δ) ^ k) / δ := by
    have := geom_sum_mul_neg (1 - δ) k
    have hsub : 1 - (1 - δ) = δ := by ring
    rw [hsub] at this
    exact eq_div_of_mul_eq hδ0.ne' this
  rw [hgeom, ← mul_div_assoc] at h
  exact h

/-- `signVal (xorPower f k x)` equals the `k`-fold tensor product of `signVal ∘ f` on the
`k` input blocks. -/
theorem signVal_xorPower_eq_tensorPow {n : ℕ} (f : BooleanFunction n) (k : ℕ)
    (x : BitString (k * n)) :
    BitString.signVal (xorPower f k x) =
      tensorPow (fun y => BitString.signVal (f y)) k (BitString.blocksEquiv x) := by
  rw [xorPower_apply, BitString.signVal_sum]
  rfl

/-- **Class-generic XOR Lemma from bounded-`ℓ_∞` linear sums** [ChenLyu2021, Yao1982]:
let `n ≥ 1`, let `F` be a finite negation-closed class of `[-1, 1]`-bounded functions on
`BitString n`, and let `0 < δ`, `ε > 0`. If `signVal ∘ f` has correlation `< 1 - δ` with
every `Sum ∘ F` linear combination `C` of at most `⌊10 * (n : ℝ) / ε ^ 2⌋₊` terms satisfying
`‖C‖_∞ ≤ 1`, then for every `k : ℕ` and every `[-1, 1]`-bounded `G : BitString (k * n) → ℝ`
whose single-block restrictions lie in `F`,
`|⟨signVal ∘ xorPower f k, G⟩| ≤ ε * (1 - (1 - δ)^k) / δ + (1 - δ)^k`. -/
theorem abs_expectInner_xorPower_le_of_forall_sumLinf_lt {n : ℕ} (hn : 1 ≤ n)
    (f : BooleanFunction n) (F : Finset (BitString n → ℝ))
    (hneg : ∀ g ∈ F, -g ∈ F) (hFbdd : ∀ g ∈ F, ∀ x, |g x| ≤ 1)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hε : 0 < ε)
    (hno : ∀ (T : ℕ), T ≤ ⌊10 * (n : ℝ) / ε ^ 2⌋₊ → ∀ (C : LinearSum (BitString n) T),
      C.AllMem (F : Set (BitString n → ℝ)) → extLpNorm ⊤ C.eval ≤ 1 →
      expectInner (fun x => BitString.signVal (f x)) C.eval < 1 - δ)
    (k : ℕ) (G : BitString (k * n) → ℝ) (hG : ∀ x, |G x| ≤ 1)
    (hF : ∀ (i : Fin k) (t : Fin k → BitString n),
      (fun y => G (BitString.blocksEquiv.symm (Function.update t i y))) ∈ F) :
    |expectInner (fun x => BitString.signVal (xorPower f k x)) G| ≤
      ε * (1 - (1 - δ) ^ k) / δ + (1 - δ) ^ k := by
  obtain ⟨h, hh⟩ := exists_isLpWitness_signVal_of_forall_sumComplexity_lt hn holderConjugate_one_top
    f F hneg hFbdd hε hno
  let G' : (Fin k → BitString n) → ℝ := fun t => G (BitString.blocksEquiv.symm t)
  have heq : expectInner (fun x => BitString.signVal (xorPower f k x)) G =
      expectInner (tensorPow (fun y => BitString.signVal (f y)) k) G' := by
    rw [expectInner, expectInner]
    refine Fintype.expect_equiv BitString.blocksEquiv _ _ fun x => ?_
    simp only [signVal_xorPower_eq_tensorPow, G', Equiv.symm_apply_apply]
  rw [heq]
  exact abs_expectInner_tensorPow_le_of_isL1Witness
    (fun x => by cases f x <;> simp [BitString.signVal]) hδ0 hh k G'
    (fun t => hG _) (fun i t => hF i t)

/-- Agreement-fraction form of `abs_expectInner_xorPower_le_of_forall_sumLinf_lt` for a Boolean
predictor `g : BooleanFunction (k * n)`. -/
theorem card_eq_xorPower_div_le_of_forall_sumLinf_lt {n : ℕ} (hn : 1 ≤ n)
    (f : BooleanFunction n) (F : Finset (BitString n → ℝ))
    (hneg : ∀ h ∈ F, -h ∈ F) (hFbdd : ∀ h ∈ F, ∀ x, |h x| ≤ 1)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hε : 0 < ε)
    (hno : ∀ (T : ℕ), T ≤ ⌊10 * (n : ℝ) / ε ^ 2⌋₊ → ∀ (C : LinearSum (BitString n) T),
      C.AllMem (F : Set (BitString n → ℝ)) → extLpNorm ⊤ C.eval ≤ 1 →
      expectInner (fun x => BitString.signVal (f x)) C.eval < 1 - δ)
    (k : ℕ) (g : BooleanFunction (k * n))
    (hF : ∀ (i : Fin k) (t : Fin k → BitString n),
      (fun y => BitString.signVal (g (BitString.blocksEquiv.symm (Function.update t i y)))) ∈ F) :
    (#{x | g x = xorPower f k x} : ℝ) / 2 ^ (k * n) ≤
      1 / 2 + (ε * (1 - (1 - δ) ^ k) / δ + (1 - δ) ^ k) / 2 := by
  have hcorr := abs_expectInner_xorPower_le_of_forall_sumLinf_lt hn f F hneg hFbdd hδ0 hε hno
    k (fun x => BitString.signVal (g x)) (fun x => by cases g x <;> simp [BitString.signVal]) hF
  have hrel : (#{x | g x = xorPower f k x} : ℝ) / 2 ^ (k * n) =
      (1 + expectInner (fun x => BitString.signVal (xorPower f k x))
        (fun x => BitString.signVal (g x))) / 2 := by
    have hpt (x : BitString (k * n)) :
        (if g x = xorPower f k x then (1 : ℝ) else 0) =
          (1 + BitString.signVal (xorPower f k x) * BitString.signVal (g x)) / 2 := by
      cases g x <;> cases xorPower f k x <;> simp [BitString.signVal]
    rw [natCast_card_filter]
    have hN : (2 : ℝ) ^ (k * n) = (Fintype.card (BitString (k * n)) : ℝ) := by
      rw [BitString.card]
      push_cast
      rfl
    rw [hN, ← Fintype.expect_eq_sum_div_card]
    simp_rw [hpt]
    rw [← expect_div, expect_add_distrib, Fintype.expect_const]
    rfl
  rw [hrel]
  have hle := (abs_le.1 hcorr).2
  linarith

/-- **Bridge from `ℓ_∞`-witnesses to Impagliazzo's `IsHardCoreMeasure`** [Impagliazzo1995]:
any `(δ, ε)`-`ℓ_∞`-witness `h` (`0 < δ`) for `signVal ∘ f` against all De Morgan circuits of
size at most `s` produces an explicit hard-core measure `M x = (1 - signVal (f x) * h x) / 2` of
density `δ / 2` and advantage `ε / (2 * δ)`. -/
theorem isHardCoreMeasure_of_isLinfWitness {n s : ℕ} {f : BooleanFunction n}
    {F : Set (BitString n → ℝ)} {δ ε : ℝ} (hδ0 : 0 < δ)
    (hF : ∀ g : BooleanFunction n, complexity interpretation (single g) ≤ s →
      (fun x => BitString.signVal (g x)) ∈ F)
    {h : BitString n → ℝ}
    (hh : IsLpWitness ⊤ (fun x => BitString.signVal (f x)) F δ ε h) :
    IsHardCoreMeasure f s (δ / 2) (ε / (2 * δ))
      (fun x => (1 - BitString.signVal (f x) * h x) / 2) := by
  have hpt (x : BitString n) : |h x| ≤ 1 - δ := extLpNorm_top_le_iff.1 hh.1 x
  have hprod_abs (x : BitString n) : |BitString.signVal (f x) * h x| ≤ 1 - δ := by
    rw [abs_mul]
    have hsf : |BitString.signVal (f x)| = 1 := by cases f x <;> simp [BitString.signVal]
    rw [hsf, one_mul]
    exact hpt x
  have hM_ge (x : BitString n) : δ / 2 ≤ (1 - BitString.signVal (f x) * h x) / 2 := by
    have := (abs_le.1 (hprod_abs x)).2
    linarith
  have hM_le (x : BitString n) : (1 - BitString.signVal (f x) * h x) / 2 ≤ 1 := by
    have := (abs_le.1 (hprod_abs x)).1
    linarith
  have hsum_ge :
      (δ / 2) * (2 : ℝ) ^ n ≤ ∑ x : BitString n, (1 - BitString.signVal (f x) * h x) / 2 := by
    calc (δ / 2) * (2 : ℝ) ^ n = ∑ _x : BitString n, (δ / 2) := by
          rw [sum_const, card_univ, BitString.card, nsmul_eq_mul, mul_comm]
          push_cast
          rfl
      _ ≤ ∑ x : BitString n, (1 - BitString.signVal (f x) * h x) / 2 :=
          sum_le_sum fun x _ => hM_ge x
  refine ⟨fun x => ⟨by linarith [hM_ge x], hM_le x⟩, hsum_ge, fun g hg => ?_⟩
  have hind := (abs_le.1 (hh.2 _ (hF g hg))).2
  have hagree (x : BitString n) :
      (if g x = f x then (1 - BitString.signVal (f x) * h x) / 2 else 0) =
        ((1 - BitString.signVal (f x) * h x) / 2) / 2 +
          ((BitString.signVal (f x) - h x) * BitString.signVal (g x)) / 4 := by
    cases hgx : g x <;> cases hfx : f x <;> simp [BitString.signVal] <;> ring
  rw [sum_filter]
  simp_rw [hagree, sum_add_distrib, ← sum_div]
  have hN : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcorr_sum :
      ∑ x : BitString n, (BitString.signVal (f x) - h x) * BitString.signVal (g x) ≤
        ε * (2 : ℝ) ^ n := by
    rw [expectInner, Fintype.expect_eq_sum_div_card, BitString.card] at hind
    push_cast at hind
    exact (div_le_iff₀ hN).1 hind
  have hsum_div :
      (∑ x : BitString n, (BitString.signVal (f x) - h x) * BitString.signVal (g x)) / 4 ≤
        (ε / (2 * δ)) * ∑ x : BitString n, (1 - BitString.signVal (f x) * h x) / 2 := by
    calc (∑ x : BitString n, (BitString.signVal (f x) - h x) * BitString.signVal (g x)) / 4
        ≤ (ε * (2 : ℝ) ^ n) / 4 := by linarith
      _ = (ε / (2 * δ)) * ((δ / 2) * (2 : ℝ) ^ n) := by
          field_simp [hδ0.ne']
          ring
      _ ≤ (ε / (2 * δ)) * ∑ x : BitString n, (1 - BitString.signVal (f x) * h x) / 2 :=
          mul_le_mul_of_nonneg_left hsum_ge
            (div_nonneg ((abs_nonneg _).trans (hh.2 _ (hF g hg))) (by positivity))
  have hsum_eq : ∑ x : BitString n, (1 - BitString.signVal (f x) * h x) / 2 =
      (∑ x : BitString n, (1 - BitString.signVal (f x) * h x)) / 2 := by
    rw [sum_div]
  rw [hsum_eq] at hsum_div
  linarith

/-- `4 / 3` and `4` are Hölder conjugates in `ℝ≥0∞`. -/
theorem holderConjugate_four_thirds_four : ((4 : ℝ≥0∞) / 3).HolderConjugate 4 := by
  have hreal : ((4 : ℝ) / 3).HolderConjugate 4 := by
    rw [Real.holderConjugate_iff]
    constructor <;> norm_num
  have h := hreal.ennrealOfReal
  have h43 : ENNReal.ofReal ((4 : ℝ) / 3) = (4 : ℝ≥0∞) / 3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have h4 : ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) := by norm_num
  rwa [h43, h4] at h

/-- **`ℓ_{4/3}`-witness specialization (`p = 4/3, q = 4`)** [ChenLyu2021]: from weak
inapproximability against `Sum ∘ F` linear combinations with `‖C‖_4 ≤ 1` and complexity at most
`⌊10 * n / ε²⌋₊`, yields a `(δ, ε)`-`ℓ_{4/3}`-witness `h` (whose `k`-fold tensor power has
`‖h^{\otimes k}‖_{4/3} ≤ (1 - δ)^k`). -/
theorem exists_isL43Witness_of_forall_sumL4_lt {n : ℕ} (hn : 1 ≤ n)
    (f : BitString n → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (F : Finset (BitString n → ℝ)) (hneg : ∀ g ∈ F, -g ∈ F) (hFbdd : ∀ g ∈ F, ∀ x, |g x| ≤ 1)
    {δ ε : ℝ} (hε : 0 < ε)
    (hno : ∀ (T : ℕ), T ≤ ⌊10 * (n : ℝ) / ε ^ 2⌋₊ → ∀ (C : LinearSum (BitString n) T),
      C.AllMem (F : Set (BitString n → ℝ)) → extLpNorm 4 C.eval ≤ 1 →
      expectInner f C.eval < 1 - δ) :
    ∃ h : BitString n → ℝ,
      IsLpWitness ((4 : ℝ≥0∞) / 3) f (F : Set (BitString n → ℝ)) δ ε h :=
  exists_isLpWitness_of_forall_sumComplexity_lt hn holderConjugate_four_thirds_four
    f hf F hneg hFbdd hε hno

end XORLemmaAndSpecializations

end Cslib.Circuits.Boolean
