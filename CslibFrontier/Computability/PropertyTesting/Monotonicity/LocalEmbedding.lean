/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.LocalTest
public import CslibFrontier.Computability.PCP.LocalTest.Repetition
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.Basic
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.EdgeTester
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Probability.StatisticalDistance.Product
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Hypercube Embeddings for Monotonicity Testing and Negative Sensitivity

This module formalizes local embeddings and relaxed local embeddings of finite product
distributions `([m]^n, μ₁^(⊗ n))` into the Boolean hypercube `({0, 1}^(n · r), U)`, together
with monotonicity-distance preservation, expected square-root negative sensitivity pullbacks,
statistical-distance stability, generic `Cslib.PCP.LocalTest` pullback and repetition
amplification, and concrete instantiation with `Cslib.BitString.edgeTest`.

## Main definitions

* `Cslib.BitString.probDist`, `distToMonotone`: disagreement probability
  and distance to monotonicity under an arbitrary finite probability mass function.
* `Cslib.BitString.negSensitivity`, `cubeNegSensitivity`: negative
  sensitivity on hypergrids `[m]^n` and Boolean hypercubes `{0, 1}^n`.
* `Cslib.BitString.RelaxedLocalEmbedding`, `LocalEmbedding`,
  `CanRelaxedLocallyEmbed`, `CanLocallyEmbed`: randomized monotone local embeddings.
* `Cslib.BitString.liftedFunction`, `liftedFunctionFlat`,
  `pullbackLocalTest`: lifted Boolean functions and pulled-back local testers.

## Main results

* `Cslib.BitString.distToMonotone_uniformCube_eq_relDistMonotone`:
  compatibility with `Cslib.BitString.relDistMonotone`.
* `Cslib.BitString.monotone_liftedFunction`,
  `distToMonotone_le_liftedFunction`, `distToMonotone_le_liftedFunctionFlat`: monotonicity and
  distance-to-monotonicity preservation under local embeddings.
* `Cslib.BitString.cubeNegSensitivity_liftedFunctionFlat_le`,
  `expect_sqrt_cubeNegSensitivity_le`, `localEmbedding_dist_and_sqrt_negSensitivity`:
  pointwise and expected square-root negative sensitivity pullbacks.
* `Cslib.BitString.abs_distToMonotone_sub_le_dist`,
  `abs_expect_sub_le_mul_dist`, `dist_bernoulliProdPMF_le`: statistical-distance stability.
* `Cslib.BitString.pullbackLocalTest_sound_and_complete`,
  `repeatAll_pullbackLocalTest_sound_and_complete`, `pullback_edgeTest_sound_and_complete`:
  one-sided local-tester lifting and amplification.
-/

public section

namespace Cslib.BitString

open Finset Function Cslib.PCP
open scoped Cslib.Probability.PMF

/-- The `p`-biased Bernoulli probability mass function on `Bool`, assigning mass `p` to `true` and
`1 - p` to `false`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]
    norm_num)

theorem bernoulliPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp0 hp1 b = ENNReal.ofReal (if b then p else 1 - p) := by
  simp [bernoulliPMF]

@[simp]
theorem bernoulliPMF_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p := by
  rw [bernoulliPMF_apply]
  simp [hp0]

@[simp]
theorem bernoulliPMF_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 false).toReal = 1 - p := by
  rw [bernoulliPMF_apply]
  simp [show 0 ≤ 1 - p by linarith]

/-- The `n`-fold product `p`-biased measure `μ_p^{⊗ n}` on `{0, 1}^n = Fin n → Bool`. -/
noncomputable def bernoulliProdPMF (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin n → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin n ↦ bernoulliPMF p hp0 hp1)

theorem bernoulliProdPMF_eq_pi (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliProdPMF n p hp0 hp1 =
      Cslib.Probability.PMF.pi (fun _ : Fin n ↦ bernoulliPMF p hp0 hp1) := by
  unfold bernoulliProdPMF; rfl

/-- The `n`-fold product distribution `μ^{⊗ n}` on `Fin n → α`. -/
noncomputable def prodPMF {α : Type*} [Finite α] (n : ℕ) (μ : PMF α) : PMF (Fin n → α) :=
  Cslib.Probability.PMF.pi (fun _ : Fin n ↦ μ)

theorem prodPMF_eq_pi {α : Type*} [Finite α] (n : ℕ) (μ : PMF α) :
    prodPMF n μ = Cslib.Probability.PMF.pi (fun _ : Fin n ↦ μ) := by
  unfold prodPMF; rfl

theorem prodPMF_apply {α : Type*} [Finite α] (n : ℕ) (μ : PMF α) (x : Fin n → α) :
    prodPMF n μ x = ∏ i : Fin n, μ (x i) :=
  Cslib.Probability.PMF.pi_apply (fun _ : Fin n ↦ μ) x

theorem prodPMF_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α] (n : ℕ) :
    prodPMF n (Cslib.Probability.PMF.uniformOfFintype α) =
      Cslib.Probability.PMF.uniformOfFintype (Fin n → α) :=
  Cslib.Probability.PMF.pi_uniformOfFintype

/-- The uniform distribution `U_m` over `[m] = Fin m` (for `m > 0`). -/
noncomputable def uniformFin (m : ℕ) [NeZero m] : PMF (Fin m) :=
  Cslib.Probability.PMF.uniformOfFintype (Fin m)

theorem uniformFin_apply (m : ℕ) [NeZero m] (a : Fin m) :
    uniformFin m a = (m : ENNReal)⁻¹ := by
  simp [uniformFin, Cslib.Probability.PMF.uniformOfFintype_apply]

/-- The uniform distribution over the `r`-dimensional Boolean hypercube `Fin r → Bool`. -/
noncomputable def uniformCube (r : ℕ) : PMF (Fin r → Bool) :=
  Cslib.Probability.PMF.uniformOfFintype (Fin r → Bool)

theorem uniformCube_eq (r : ℕ) :
    uniformCube r = Cslib.Probability.PMF.uniformOfFintype (Fin r → Bool) := by
  unfold uniformCube; rfl

theorem uniformCube_apply (r : ℕ) (x : Fin r → Bool) :
    uniformCube r x = ((2 ^ r : ℕ) : ENNReal)⁻¹ := by
  simp [uniformCube, Cslib.Probability.PMF.uniformOfFintype_apply]

theorem uniformCube_toReal (r : ℕ) (x : Fin r → Bool) :
    (uniformCube r x).toReal = ((2 : ℝ) ^ r)⁻¹ := by
  rw [uniformCube_apply]
  simp

/-! ### Distance to monotonicity and negative sensitivity -/

/-- The disagreement probability `Δ(f, g; μ) = μ({x | f x ≠ g x})` between two Boolean functions
with respect to a probability mass function `μ` on a finite type `α`. -/
noncomputable def probDist {α : Type*} [Fintype α] (f g : α → Bool) (μ : PMF α) : ℝ :=
  ∑ x : α, if f x ≠ g x then (μ x).toReal else 0

theorem probDist_eq_sum {α : Type*} [Fintype α] (f g : α → Bool) (μ : PMF α) :
    probDist f g μ = ∑ x : α, if f x ≠ g x then (μ x).toReal else 0 := by
  unfold probDist; rfl

theorem probDist_nonneg {α : Type*} [Fintype α] (f g : α → Bool) (μ : PMF α) :
    0 ≤ probDist f g μ :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

theorem probDist_le_one {α : Type*} [Fintype α] (f g : α → Bool) (μ : PMF α) :
    probDist f g μ ≤ 1 := by
  calc
    probDist f g μ ≤ ∑ x : α, (μ x).toReal :=
      Finset.sum_le_sum fun x _ ↦ by split_ifs <;> simp
    _ = 1 := by
      have h := PMF.tsum_coe μ
      rw [tsum_fintype] at h
      have hne : ∀ x ∈ (Finset.univ : Finset α), μ x ≠ ⊤ := fun x _ ↦ PMF.apply_ne_top μ x
      have hreal := congr_arg ENNReal.toReal h
      rw [ENNReal.toReal_sum hne, ENNReal.toReal_one] at hreal
      exact hreal

theorem probDist_self {α : Type*} [Fintype α] (f : α → Bool) (μ : PMF α) :
    probDist f f μ = 0 := by
  simp [probDist]

theorem probDist_comm {α : Type*} [Fintype α] (f g : α → Bool) (μ : PMF α) :
    probDist f g μ = probDist g f μ := by
  unfold probDist
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : f x = g x <;> simp [h, eq_comm]

theorem probDist_triangle {α : Type*} [Fintype α] (f g h : α → Bool) (μ : PMF α) :
    probDist f h μ ≤ probDist f g μ + probDist g h μ := by
  unfold probDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  cases f x <;> cases g x <;> cases h x <;> simp

/-- The distance to monotonicity `ε(f; μ) = min_{g monotone} Δ(f, g; μ)` of a Boolean function
`f : α → Bool` on a finite partial order `α` under `μ`. -/
noncomputable def distToMonotone {α : Type*} [Fintype α] [PartialOrder α]
    (f : α → Bool) (μ : PMF α) : ℝ :=
  sInf {d : ℝ | ∃ g : α → Bool, Monotone g ∧ d = probDist f g μ}

theorem distToMonotone_le {α : Type*} [Fintype α] [PartialOrder α]
    {f g : α → Bool} (hg : Monotone g) (μ : PMF α) :
    distToMonotone f μ ≤ probDist f g μ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro d ⟨g', -, rfl⟩
    exact probDist_nonneg f g' μ
  · exact ⟨g, hg, rfl⟩

theorem exists_monotone_probDist_eq_distToMonotone {α : Type*} [Fintype α] [PartialOrder α]
    (f : α → Bool) (μ : PMF α) :
    ∃ g : α → Bool, Monotone g ∧ probDist f g μ = distToMonotone f μ := by
  classical
  let S : Finset (α → Bool) := Finset.univ.filter Monotone
  have hS : S.Nonempty := ⟨fun _ ↦ false, Finset.mem_filter.2 ⟨Finset.mem_univ _, monotone_const⟩⟩
  obtain ⟨g, hgS, hgmin⟩ := Finset.exists_min_image S (fun h ↦ probDist f h μ) hS
  have hg : Monotone g := (Finset.mem_filter.1 hgS).2
  refine ⟨g, hg, le_antisymm ?_ (distToMonotone_le hg μ)⟩
  apply le_csInf
  · exact ⟨probDist f g μ, g, hg, rfl⟩
  · rintro d ⟨h, hh, rfl⟩
    exact hgmin h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩)

theorem distToMonotone_nonneg {α : Type*} [Fintype α] [PartialOrder α]
    (f : α → Bool) (μ : PMF α) : 0 ≤ distToMonotone f μ := by
  obtain ⟨g, -, hEq⟩ := exists_monotone_probDist_eq_distToMonotone f μ
  rw [← hEq]
  exact probDist_nonneg f g μ

theorem distToMonotone_of_monotone {α : Type*} [Fintype α] [PartialOrder α]
    {f : α → Bool} (hf : Monotone f) (μ : PMF α) : distToMonotone f μ = 0 := by
  refine le_antisymm ?_ (distToMonotone_nonneg f μ)
  have h := distToMonotone_le (f := f) hf μ
  rwa [probDist_self] at h

/-- Bridge to `Cslib.BitString.relDistMonotone` on the uniform Boolean hypercube. -/
theorem distToMonotone_uniformCube_eq_relDistMonotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    distToMonotone f (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) =
      Cslib.BitString.relDistMonotone f := by
  classical
  have hprob : ∀ g : (ι → Bool) → Bool,
      probDist f g (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) =
        (hammingDist f g : ℝ) / 2 ^ Fintype.card ι := by
    intro g
    unfold probDist
    have hval : ∀ x : ι → Bool,
        ((Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) x).toReal =
          (2 ^ Fintype.card ι : ℝ)⁻¹ := by
      intro x
      simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    simp only [hval, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, div_eq_mul_inv, hammingDist]
  apply le_antisymm
  · obtain ⟨g, hg, hEq⟩ := Cslib.BitString.exists_monotone_hammingDist_eq_distMonotone f
    calc
      distToMonotone f (Cslib.Probability.PMF.uniformOfFintype (ι → Bool))
          ≤ probDist f g (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) :=
            distToMonotone_le hg _
      _ = (hammingDist f g : ℝ) / 2 ^ Fintype.card ι := hprob g
      _ = Cslib.BitString.relDistMonotone f := by
        rw [hEq, Cslib.BitString.relDistMonotone_eq]
  · obtain ⟨g, hg, hEq⟩ := exists_monotone_probDist_eq_distToMonotone f
      (Cslib.Probability.PMF.uniformOfFintype (ι → Bool))
    rw [← hEq, hprob g, Cslib.BitString.relDistMonotone_eq]
    gcongr
    exact Cslib.BitString.distMonotone_le hg

/-- The set of negatively sensitive coordinates of `f : [m]^n → {0, 1}` at `x`. -/
noncomputable def negSensCoords {n m : ℕ} (f : (Fin n → Fin m) → Bool)
    (x : Fin n → Fin m) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦
    ∃ v : Fin m,
      (x i < v ∧ f x = true ∧ f (Function.update x i v) = false) ∨
      (v < x i ∧ f x = false ∧ f (Function.update x i v) = true)

theorem mem_negSensCoords {n m : ℕ} {f : (Fin n → Fin m) → Bool}
    {x : Fin n → Fin m} {i : Fin n} :
    i ∈ negSensCoords f x ↔
      ∃ v : Fin m,
        (x i < v ∧ f x = true ∧ f (Function.update x i v) = false) ∨
        (v < x i ∧ f x = false ∧ f (Function.update x i v) = true) := by
  classical
  simp [negSensCoords]

/-- The set of negatively sensitive coordinates of `f : {0, 1}^n → {0, 1}` at `x`. -/
noncomputable def cubeNegSensCoords {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦
    (x i = false ∧ f x = true ∧ f (Function.update x i true) = false) ∨
    (x i = true ∧ f x = false ∧ f (Function.update x i false) = true)

theorem mem_cubeNegSensCoords {n : ℕ} {f : (Fin n → Bool) → Bool}
    {x : Fin n → Bool} {i : Fin n} :
    i ∈ cubeNegSensCoords f x ↔
      (x i = false ∧ f x = true ∧ f (Function.update x i true) = false) ∨
      (x i = true ∧ f x = false ∧ f (Function.update x i false) = true) := by
  classical
  simp [cubeNegSensCoords]

/-- The negative sensitivity `s_f^-(x)` of `f : [m]^n → {0, 1}` at `x`: the number of
coordinates `i : Fin n` for which there exists `y` differing from `x` only on coordinate `i` such
that `(x, y)` violates monotonicity (`x < y` and `f x > f y`, or `y < x` and `f y > f x`). -/
noncomputable def negSensitivity {n m : ℕ} (f : (Fin n → Fin m) → Bool)
    (x : Fin n → Fin m) : ℕ :=
  (negSensCoords f x).card

theorem negSensitivity_eq_card {n m : ℕ} (f : (Fin n → Fin m) → Bool) (x : Fin n → Fin m) :
    negSensitivity f x = (negSensCoords f x).card := by
  unfold negSensitivity; rfl

/-- The negative sensitivity `s_f^-(x)` on the Boolean hypercube `Fin n → Bool`. -/
noncomputable def cubeNegSensitivity {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : ℕ :=
  (cubeNegSensCoords f x).card

theorem cubeNegSensitivity_eq_card {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    cubeNegSensitivity f x = (cubeNegSensCoords f x).card := by
  unfold cubeNegSensitivity; rfl

theorem negSensitivity_le_dim {n m : ℕ} (f : (Fin n → Fin m) → Bool) (x : Fin n → Fin m) :
    negSensitivity f x ≤ n := by
  classical
  simpa [negSensitivity, negSensCoords] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

theorem cubeNegSensitivity_le_dim {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    cubeNegSensitivity f x ≤ n := by
  classical
  simpa [cubeNegSensitivity, cubeNegSensCoords] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

/-! ### Local embeddings and relaxed local embeddings -/

/-- A probability distribution `([m], μ₁)` can be `r`-locally
embedded in `({0, 1}^r, μ₂)` via a monotone map `φ : {0, 1}^r → [m]`, a finite probability space
`(Ω, P)`, and monotone maps `Ψ_ω : [m] → {0, 1}^r` satisfying the pushforward, inverse-sampling,
and right-inverse (`φ ∘ Ψ_ω = id`) conditions. -/
structure RelaxedLocalEmbedding (m r : ℕ) (μ₁ : PMF (Fin m)) (μ₂ : PMF (Fin r → Bool)) where
  /-- The underlying finite randomness space `Ω`. -/
  Ω : Type
  /-- Finiteness of `Ω`. -/
  [instFintypeΩ : Fintype Ω]
  /-- The probability distribution `P` on `Ω`. -/
  P : PMF Ω
  /-- The monotone map `φ : {0, 1}^r → [m]`. -/
  φ : (Fin r → Bool) → Fin m
  /-- The family of monotone maps `Ψ_ω : [m] → {0, 1}^r`. -/
  Ψ : Ω → Fin m → (Fin r → Bool)
  /-- `φ` is monotone. -/
  φ_mono : Monotone φ
  /-- Each `Ψ ω` is monotone. -/
  Ψ_mono : ∀ ω, Monotone (Ψ ω)
  /-- Sampling `x ~ μ₂`, `φ x` is distributed as `μ₁`. -/
  map_φ : μ₂.map φ = μ₁
  /-- Sampling `y ~ μ₁` and `ω ~ P`, `Ψ ω y` is distributed as `μ₂`. -/
  bind_Ψ : (μ₁.bind fun y ↦ P.map fun ω ↦ Ψ ω y) = μ₂
  /-- For every `ω ∈ Ω`, `φ ∘ Ψ ω = id` on `[m]`. -/
  left_inv : ∀ ω y, φ (Ψ ω y) = y

/-- Scoped `Fintype` instance on the randomness space `E.Ω` of a relaxed local embedding. -/
scoped instance instFintypeRelaxedLocalEmbeddingΩ {m r : ℕ} {μ₁ : PMF (Fin m)}
    {μ₂ : PMF (Fin r → Bool)} (E : RelaxedLocalEmbedding m r μ₁ μ₂) : Fintype E.Ω :=
  E.instFintypeΩ

/-- `([m], μ₁)` can be `r`-locally embedded (into the uniform
hypercube `({0, 1}^r, U)`). -/
abbrev LocalEmbedding (m r : ℕ) (μ₁ : PMF (Fin m)) :=
  RelaxedLocalEmbedding m r μ₁ (uniformCube r)

/-- Predicate asserting that `([m], μ₁)` can be `r`-locally embedded in `({0, 1}^r, μ₂)`. -/
@[expose] def CanRelaxedLocallyEmbed (m r : ℕ) (μ₁ : PMF (Fin m))
    (μ₂ : PMF (Fin r → Bool)) : Prop :=
  Nonempty (RelaxedLocalEmbedding m r μ₁ μ₂)

/-- Predicate asserting that `([m], μ₁)` can be `r`-locally embedded in `({0, 1}^r, U)`. -/
@[expose] def CanLocallyEmbed (m r : ℕ) (μ₁ : PMF (Fin m)) : Prop :=
  Nonempty (LocalEmbedding m r μ₁)



/-! ### Lifted functions on `{0, 1}^{n × r}` and `{0, 1}^{n · r}` -/

/-- Blockwise coordinate map `Φ : ({0, 1}^r)^n → [m]^n` applying `φ` to each `r`-bit block. -/
def blockMap {m r n : ℕ} (φ : (Fin r → Bool) → Fin m) (x : Fin n → Fin r → Bool) :
    Fin n → Fin m :=
  fun i ↦ φ (x i)

/-- Flattened blockwise map `{0, 1}^{n · r} → [m]^n` using `finProdFinEquiv`. -/
def flatBlockMap {m r n : ℕ} (φ : (Fin r → Bool) → Fin m) (x : Fin (n * r) → Bool) :
    Fin n → Fin m :=
  fun i ↦ φ (fun j ↦ x (finProdFinEquiv (i, j)))

/-- Equivalence between `Fin (n * r) → Bool` and `Fin n → Fin r → Bool`. -/
def flatEquivBlocks (n r : ℕ) : (Fin (n * r) → Bool) ≃ (Fin n → Fin r → Bool) where
  toFun x i j := x (finProdFinEquiv (i, j))
  invFun y k := y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := by
    funext k
    exact congr_arg x (finProdFinEquiv.apply_symm_apply k)
  right_inv y := by
    funext i j
    simp

theorem flatEquivBlocks_apply (n r : ℕ) (x : Fin (n * r) → Bool) (i : Fin n) (j : Fin r) :
    flatEquivBlocks n r x i j = x (finProdFinEquiv (i, j)) := by rfl

theorem flatEquivBlocks_symm_apply (n r : ℕ) (y : Fin n → Fin r → Bool) (k : Fin (n * r)) :
    (flatEquivBlocks n r).symm y k = y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rfl

/-- The lifted Boolean function `g(x(1), …, x(n)) = f(φ(x(1)), …, φ(x(n)))` on `({0, 1}^r)^n`. -/
def liftedFunction {m r n : ℕ} (φ : (Fin r → Bool) → Fin m)
    (f : (Fin n → Fin m) → Bool) : (Fin n → Fin r → Bool) → Bool :=
  f ∘ blockMap φ

theorem liftedFunction_apply {m r n : ℕ} (φ : (Fin r → Bool) → Fin m)
    (f : (Fin n → Fin m) → Bool) (x : Fin n → Fin r → Bool) :
    liftedFunction φ f x = f (fun i ↦ φ (x i)) := by rfl

/-- The lifted Boolean function on `Fin (n * r) → Bool`. -/
def liftedFunctionFlat {m r n : ℕ} (φ : (Fin r → Bool) → Fin m)
    (f : (Fin n → Fin m) → Bool) : (Fin (n * r) → Bool) → Bool :=
  f ∘ flatBlockMap φ

theorem liftedFunctionFlat_apply {m r n : ℕ} (φ : (Fin r → Bool) → Fin m)
    (f : (Fin n → Fin m) → Bool) (x : Fin (n * r) → Bool) :
    liftedFunctionFlat φ f x = f (fun i ↦ φ (fun j ↦ x (finProdFinEquiv (i, j)))) := by rfl

theorem blockMap_mono {m r n : ℕ} {φ : (Fin r → Bool) → Fin m} (hφ : Monotone φ) :
    Monotone (blockMap (n := n) φ) :=
  fun _ _ h i ↦ hφ (h i)

theorem flatBlockMap_mono {m r n : ℕ} {φ : (Fin r → Bool) → Fin m} (hφ : Monotone φ) :
    Monotone (flatBlockMap (n := n) φ) :=
  fun _ _ h i ↦ hφ fun j ↦ h (finProdFinEquiv (i, j))

/-- If `f` is monotone and `φ` is monotone, then the
lifted function `g` is monotone. -/
theorem monotone_liftedFunction {m r n : ℕ} {φ : (Fin r → Bool) → Fin m}
    {f : (Fin n → Fin m) → Bool} (hφ : Monotone φ) (hf : Monotone f) :
    Monotone (liftedFunction φ f) :=
  hf.comp (blockMap_mono hφ)

/-- Flattened version of monotonicity preservation. -/
theorem monotone_liftedFunctionFlat {m r n : ℕ} {φ : (Fin r → Bool) → Fin m}
    {f : (Fin n → Fin m) → Bool} (hφ : Monotone φ) (hf : Monotone f) :
    Monotone (liftedFunctionFlat φ f) :=
  hf.comp (flatBlockMap_mono hφ)

/-! ### Distance preservation -/

private theorem prodPMF_bind_embedding {m r n : ℕ} {μ₁ : PMF (Fin m)}
    {μ₂ : PMF (Fin r → Bool)} (E : RelaxedLocalEmbedding m r μ₁ μ₂) :
    ((prodPMF n μ₁).bind fun y ↦
      (prodPMF n E.P).map fun ω i ↦ E.Ψ (ω i) (y i)) = prodPMF n μ₂ := by
  have hmap : ∀ y : Fin n → Fin m,
      ((prodPMF n E.P).map fun ω i ↦ E.Ψ (ω i) (y i)) =
        Cslib.Probability.PMF.pi (fun i ↦ E.P.map fun ω ↦ E.Ψ ω (y i)) := by
    intro y
    rw [prodPMF_eq_pi]
    exact (Cslib.Probability.PMF.pi_map (fun _ : Fin n ↦ E.P)
      (fun i ω ↦ E.Ψ ω (y i))).symm
  simp_rw [hmap]
  rw [prodPMF_eq_pi, prodPMF_eq_pi]
  rw [← Cslib.Probability.PMF.pi_bind (fun _ : Fin n ↦ μ₁)
    (fun _ y ↦ E.P.map fun ω ↦ E.Ψ ω y)]
  congr 1
  funext i
  exact E.bind_Ψ

/-- Under any relaxed `r`-local embedding
of `([m], μ₁)` in `({0, 1}^r, μ₂)`, the lifted function `g` satisfies
`ε(f; μ₁^{⊗ n}) ≤ ε(g; μ₂^{⊗ n})`. -/
theorem distToMonotone_le_liftedFunction {m r n : ℕ} {μ₁ : PMF (Fin m)}
    {μ₂ : PMF (Fin r → Bool)} (E : RelaxedLocalEmbedding m r μ₁ μ₂)
    (f : (Fin n → Fin m) → Bool) :
    distToMonotone f (prodPMF n μ₁) ≤
      distToMonotone (liftedFunction E.φ f) (prodPMF n μ₂) := by
  classical
  let g := liftedFunction E.φ f
  obtain ⟨g', hg'mono, hg'eq⟩ := exists_monotone_probDist_eq_distToMonotone g (prodPMF n μ₂)
  rw [← hg'eq]
  have hmono : ∀ ω : Fin n → E.Ω,
      Monotone (fun y : Fin n → Fin m ↦ g' (fun i ↦ E.Ψ (ω i) (y i))) := by
    intro ω y₁ y₂ hy
    exact hg'mono fun i ↦ E.Ψ_mono (ω i) (hy i)
  have hle : ∀ ω : Fin n → E.Ω,
      distToMonotone f (prodPMF n μ₁) ≤
        probDist f (fun y ↦ g' (fun i ↦ E.Ψ (ω i) (y i))) (prodPMF n μ₁) :=
    fun ω ↦ distToMonotone_le (hmono ω) (prodPMF n μ₁)
  have hsumP : ∑ ω : Fin n → E.Ω, (prodPMF n E.P ω).toReal = 1 :=
    Cslib.Probability.PMF.sum_toReal (prodPMF n E.P)
  have havg :
      distToMonotone f (prodPMF n μ₁) ≤
        ∑ ω : Fin n → E.Ω, (prodPMF n E.P ω).toReal *
          probDist f (fun y ↦ g' (fun i ↦ E.Ψ (ω i) (y i))) (prodPMF n μ₁) := by
    calc
      distToMonotone f (prodPMF n μ₁)
          = (∑ ω : Fin n → E.Ω, (prodPMF n E.P ω).toReal) *
              distToMonotone f (prodPMF n μ₁) := by rw [hsumP, one_mul]
      _ = ∑ ω : Fin n → E.Ω, (prodPMF n E.P ω).toReal *
            distToMonotone f (prodPMF n μ₁) := Finset.sum_mul _ _ _
      _ ≤ ∑ ω : Fin n → E.Ω, (prodPMF n E.P ω).toReal *
            probDist f (fun y ↦ g' (fun i ↦ E.Ψ (ω i) (y i))) (prodPMF n μ₁) := by
          refine Finset.sum_le_sum fun ω _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hle ω) ENNReal.toReal_nonneg
  have hEq :
      (∑ ω : Fin n → E.Ω, (prodPMF n E.P ω).toReal *
        probDist f (fun y ↦ g' (fun i ↦ E.Ψ (ω i) (y i))) (prodPMF n μ₁)) =
      probDist g g' (prodPMF n μ₂) := by
    have hlaw := prodPMF_bind_embedding (n := n) E
    have hpt : ∀ x : Fin n → Fin r → Bool,
        (prodPMF n μ₂ x).toReal =
          ∑ y : Fin n → Fin m, (prodPMF n μ₁ y).toReal *
            ∑ ω : Fin n → E.Ω,
              if (fun i ↦ E.Ψ (ω i) (y i)) = x then (prodPMF n E.P ω).toReal else 0 := by
      intro x
      rw [← hlaw, Cslib.Probability.PMF.bind_apply_toReal]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      congr 1
      rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun ω ↦ by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top)]
      rw [tsum_fintype]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h : (fun i ↦ E.Ψ (ω i) (y i)) = x
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [probDist_eq_sum]
    have hfg : ∀ (ω : Fin n → E.Ω) (y : Fin n → Fin m),
        f y = g (fun i ↦ E.Ψ (ω i) (y i)) := by
      intro ω y
      change f y = f (fun i ↦ E.φ (E.Ψ (ω i) (y i)))
      congr 1
      funext i
      exact (E.left_inv (ω i) (y i)).symm
    calc
      ∑ ω : Fin n → E.Ω, (prodPMF n E.P ω).toReal *
          ∑ y : Fin n → Fin m,
            (if f y ≠ g' (fun i ↦ E.Ψ (ω i) (y i)) then (prodPMF n μ₁ y).toReal else 0)
          = ∑ ω : Fin n → E.Ω, ∑ y : Fin n → Fin m,
              if g (fun i ↦ E.Ψ (ω i) (y i)) ≠ g' (fun i ↦ E.Ψ (ω i) (y i))
              then (prodPMF n μ₁ y).toReal * (prodPMF n E.P ω).toReal else 0 := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [hfg ω y]
            split_ifs <;> ring
      _ = ∑ y : Fin n → Fin m, ∑ ω : Fin n → E.Ω,
            if g (fun i ↦ E.Ψ (ω i) (y i)) ≠ g' (fun i ↦ E.Ψ (ω i) (y i))
            then (prodPMF n μ₁ y).toReal * (prodPMF n E.P ω).toReal else 0 := Finset.sum_comm
      _ = ∑ x : Fin n → Fin r → Bool,
            if g x ≠ g' x then (prodPMF n μ₂ x).toReal else 0 := by
            simp_rw [hpt]
            have hrhs :
                ∑ x : Fin n → Fin r → Bool,
                  (if g x ≠ g' x then
                    ∑ y : Fin n → Fin m, (prodPMF n μ₁ y).toReal *
                      ∑ ω : Fin n → E.Ω,
                        if (fun i ↦ E.Ψ (ω i) (y i)) = x then (prodPMF n E.P ω).toReal else 0
                  else 0) =
                ∑ y : Fin n → Fin m, ∑ ω : Fin n → E.Ω, ∑ x : Fin n → Fin r → Bool,
                  if (fun i ↦ E.Ψ (ω i) (y i)) = x then
                    (if g x ≠ g' x then (prodPMF n μ₁ y).toReal * (prodPMF n E.P ω).toReal else 0)
                  else 0 := by
              trans ∑ x : Fin n → Fin r → Bool, ∑ y : Fin n → Fin m, ∑ ω : Fin n → E.Ω,
                  if (fun i ↦ E.Ψ (ω i) (y i)) = x then
                    (if g x ≠ g' x then (prodPMF n μ₁ y).toReal * (prodPMF n E.P ω).toReal else 0)
                  else 0
              · refine Finset.sum_congr rfl fun x _ ↦ ?_
                split_ifs with hgx
                · refine Finset.sum_congr rfl fun y _ ↦ ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun ω _ ↦ ?_
                  split_ifs <;> ring
                · simp
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
            rw [hrhs]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
            rw [Finset.sum_ite_eq Finset.univ (fun i ↦ E.Ψ (ω i) (y i))]
            simp
  exact havg.trans_eq hEq

/-- Flattened uniform-cube distance preservation: if `([m], μ₁)` is `r`-locally
embedded, then `ε(f; μ₁^{⊗ n}) ≤ ε(g; U^{⊗ (n·r)})`. -/
theorem distToMonotone_le_liftedFunctionFlat {m r n : ℕ} {μ₁ : PMF (Fin m)}
    (E : LocalEmbedding m r μ₁) (f : (Fin n → Fin m) → Bool) :
    distToMonotone f (prodPMF n μ₁) ≤
      distToMonotone (liftedFunctionFlat E.φ f) (uniformCube (n * r)) := by
  have h1 := distToMonotone_le_liftedFunction E f
  have heq : distToMonotone (liftedFunction E.φ f) (prodPMF n (uniformCube r)) =
      distToMonotone (liftedFunctionFlat E.φ f) (uniformCube (n * r)) := by
    classical
    let e := flatEquivBlocks n r
    have hprob : ∀ h : (Fin (n * r) → Bool) → Bool,
        probDist (liftedFunctionFlat E.φ f) h (uniformCube (n * r)) =
          probDist (liftedFunction E.φ f) (h ∘ e.symm) (prodPMF n (uniformCube r)) := by
      intro h
      rw [probDist_eq_sum, probDist_eq_sum]
      refine Fintype.sum_equiv e _ _ fun x ↦ ?_
      have hfg : liftedFunctionFlat E.φ f x = liftedFunction E.φ f (e x) := rfl
      have hh : h x = (h ∘ e.symm) (e x) := by simp
      have hmass :
          ((uniformCube (n * r)) x).toReal = ((prodPMF n (uniformCube r)) (e x)).toReal := by
        rw [uniformCube_toReal, prodPMF_apply, ENNReal.toReal_prod]
        simp_rw [uniformCube_toReal]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
        congr 1
        rw [← pow_mul, mul_comm]
      rw [hfg, hh, hmass]
    have he_mono : Monotone e := fun _ _ h i j ↦ h (finProdFinEquiv (i, j))
    have hes_mono : Monotone e.symm := fun _ _ h k ↦
      h (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    apply le_antisymm
    · obtain ⟨h, hh, hEq⟩ :=
        exists_monotone_probDist_eq_distToMonotone (liftedFunctionFlat E.φ f) (uniformCube (n * r))
      rw [← hEq, hprob h]
      exact distToMonotone_le (hh.comp hes_mono) _
    · obtain ⟨h, hh, hEq⟩ :=
        exists_monotone_probDist_eq_distToMonotone (liftedFunction E.φ f)
          (prodPMF n (uniformCube r))
      rw [← hEq]
      have hcomp : (h ∘ e) ∘ e.symm = h := by funext y; simp
      have hle := distToMonotone_le (f := liftedFunctionFlat E.φ f) (hh.comp he_mono)
        (uniformCube (n * r))
      rwa [hprob (h ∘ e), hcomp] at hle
  rwa [← heq]

/-! ### Negative sensitivity pullback -/

/-- Pointwise negative-sensitivity bound: for any monotone
`φ : {0, 1}^r → [m]` and `f : [m]^n → {0, 1}`, `s_g^-(x) ≤ r · s_f^-(Φ(x))`. -/
theorem cubeNegSensitivity_liftedFunctionFlat_le {m r n : ℕ}
    {φ : (Fin r → Bool) → Fin m} (hφ : Monotone φ)
    (f : (Fin n → Fin m) → Bool) (x : Fin (n * r) → Bool) :
    cubeNegSensitivity (liftedFunctionFlat φ f) x ≤ r * negSensitivity f (flatBlockMap φ x) := by
  classical
  rw [cubeNegSensitivity_eq_card, negSensitivity_eq_card]
  let Sg := cubeNegSensCoords (liftedFunctionFlat φ f) x
  let Sf := negSensCoords f (flatBlockMap φ x)
  change Sg.card ≤ r * Sf.card
  have hsub : Sg.image finProdFinEquiv.symm ⊆ Sf ×ˢ (Finset.univ : Finset (Fin r)) := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨k, hk, rfl⟩
    have hk' := mem_cubeNegSensCoords.1 hk
    rw [Finset.mem_product]
    refine ⟨mem_negSensCoords.2 ?_, Finset.mem_univ _⟩
    set i := (finProdFinEquiv.symm k).1
    set j := (finProdFinEquiv.symm k).2
    have hk_eq : finProdFinEquiv (i, j) = k := finProdFinEquiv.apply_symm_apply k
    have hupd : ∀ b : Bool,
        flatBlockMap φ (Function.update x k b) =
          Function.update (flatBlockMap φ x) i
            (φ (Function.update (fun j' ↦ x (finProdFinEquiv (i, j'))) j b)) := by
      intro b
      funext i'
      by_cases hi : i' = i
      · subst hi
        simp only [flatBlockMap, Function.update_self]
        congr 1
        funext j'
        by_cases hj : j' = j
        · subst hj
          simp [hk_eq]
        · have hne : finProdFinEquiv (i, j') ≠ k := by
            intro heq
            apply hj
            have := finProdFinEquiv.injective (heq.trans hk_eq.symm)
            exact congr_arg Prod.snd this
          simp [Function.update_of_ne hj, Function.update_of_ne hne]
      · simp only [flatBlockMap, Function.update_of_ne hi]
        congr 1
        funext j'
        have hne : finProdFinEquiv (i', j') ≠ k := by
          intro heq
          apply hi
          have := finProdFinEquiv.injective (heq.trans hk_eq.symm)
          exact congr_arg Prod.fst this
        simp [Function.update_of_ne hne]
    rcases hk' with ⟨hxk, hgx, hgupd⟩ | ⟨hxk, hgx, hgupd⟩
    · let v := φ (Function.update (fun j' ↦ x (finProdFinEquiv (i, j'))) j true)
      refine ⟨v, Or.inl ⟨?_, hgx, ?_⟩⟩
      · have hle : flatBlockMap φ x i ≤ v := by
          apply hφ
          intro j'
          by_cases hj : j' = j
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        have hne : flatBlockMap φ x i ≠ v := by
          intro heq
          have heq' : flatBlockMap φ x i =
              φ (Function.update (fun j' ↦ x (finProdFinEquiv (i, j'))) j true) := heq
          have h1 : flatBlockMap φ (Function.update x k true) = flatBlockMap φ x := by
            rw [hupd true, ← heq', Function.update_eq_self]
          have h2 : liftedFunctionFlat φ f (Function.update x k true) =
              liftedFunctionFlat φ f x := congr_arg f h1
          rw [hgx, hgupd] at h2
          exact Bool.false_ne_true h2
        exact lt_of_le_of_ne hle hne
      · simpa [liftedFunctionFlat, hupd true] using hgupd
    · let v := φ (Function.update (fun j' ↦ x (finProdFinEquiv (i, j'))) j false)
      refine ⟨v, Or.inr ⟨?_, hgx, ?_⟩⟩
      · have hle : v ≤ flatBlockMap φ x i := by
          apply hφ
          intro j'
          by_cases hj : j' = j
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        have hne : v ≠ flatBlockMap φ x i := by
          intro heq
          have heq' : φ (Function.update (fun j' ↦ x (finProdFinEquiv (i, j'))) j false) =
              flatBlockMap φ x i := heq
          have h1 : flatBlockMap φ (Function.update x k false) = flatBlockMap φ x := by
            rw [hupd false, heq', Function.update_eq_self]
          have h2 : liftedFunctionFlat φ f (Function.update x k false) =
              liftedFunctionFlat φ f x := congr_arg f h1
          rw [hgx, hgupd] at h2
          exact Bool.false_ne_true h2.symm
        exact lt_of_le_of_ne hle hne
      · simpa [liftedFunctionFlat, hupd false] using hgupd
  calc
    Sg.card = (Sg.image finProdFinEquiv.symm).card :=
      (Finset.card_image_of_injective Sg finProdFinEquiv.symm.injective).symm
    _ ≤ (Sf ×ˢ (Finset.univ : Finset (Fin r))).card := Finset.card_le_card hsub
    _ = r * Sf.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- Expected square-root negative sensitivity pullback under a relaxed local embedding:
under any relaxed `r`-local embedding (`r > 0`),
`E_{x ~ μ₂^{⊗ n}}[√s_g^-(x)] ≤ √r · E_{y ~ μ₁^{⊗ n}}[√s_f^-(y)]`. -/
theorem expect_sqrt_cubeNegSensitivity_le {m r n : ℕ} {μ₁ : PMF (Fin m)}
    {μ₂ : PMF (Fin r → Bool)} (E : RelaxedLocalEmbedding m r μ₁ μ₂)
    (f : (Fin n → Fin m) → Bool) :
    ∑ x : Fin (n * r) → Bool,
      ((prodPMF n μ₂) (flatEquivBlocks n r x)).toReal *
        Real.sqrt (cubeNegSensitivity (liftedFunctionFlat E.φ f) x) ≤
    Real.sqrt r * ∑ y : Fin n → Fin m,
      (prodPMF n μ₁ y).toReal * Real.sqrt (negSensitivity f y) := by
  classical
  have hpush : (prodPMF n μ₂).map (blockMap E.φ) = prodPMF n μ₁ := by
    rw [prodPMF_eq_pi, prodPMF_eq_pi]
    change (Cslib.Probability.PMF.pi fun _ : Fin n ↦ μ₂).map (fun outcome i ↦ E.φ (outcome i)) =
      Cslib.Probability.PMF.pi fun _ : Fin n ↦ μ₁
    rw [← Cslib.Probability.PMF.pi_map]
    congr 1
    funext i
    exact E.map_φ
  have hsum_push :
      ∑ y : Fin n → Fin m, (prodPMF n μ₁ y).toReal * Real.sqrt (negSensitivity f y) =
      ∑ x : Fin (n * r) → Bool,
        ((prodPMF n μ₂) (flatEquivBlocks n r x)).toReal *
          Real.sqrt (negSensitivity f (flatBlockMap E.φ x)) := by
    have hpt : ∀ y : Fin n → Fin m,
        (prodPMF n μ₁ y).toReal =
          ∑ z : Fin n → Fin r → Bool,
            if blockMap E.φ z = y then (prodPMF n μ₂ z).toReal else 0 := by
      intro y
      rw [← hpush, PMF.map_apply, ENNReal.tsum_toReal_eq (fun z ↦ by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top), tsum_fintype]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases h : blockMap E.φ z = y
      · simp [h]
      · simp [h, Ne.symm h]
    calc
      ∑ y : Fin n → Fin m, (prodPMF n μ₁ y).toReal * Real.sqrt (negSensitivity f y)
          = ∑ y : Fin n → Fin m, ∑ z : Fin n → Fin r → Bool,
              if blockMap E.φ z = y then
                (prodPMF n μ₂ z).toReal * Real.sqrt (negSensitivity f y)
              else 0 := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [hpt y, Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            split_ifs <;> ring
      _ = ∑ z : Fin n → Fin r → Bool, ∑ y : Fin n → Fin m,
            if blockMap E.φ z = y then
              (prodPMF n μ₂ z).toReal * Real.sqrt (negSensitivity f y)
            else 0 := Finset.sum_comm
      _ = ∑ z : Fin n → Fin r → Bool,
            (prodPMF n μ₂ z).toReal * Real.sqrt (negSensitivity f (blockMap E.φ z)) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.sum_ite_eq Finset.univ (blockMap E.φ z)]
            simp
      _ = ∑ x : Fin (n * r) → Bool,
            ((prodPMF n μ₂) (flatEquivBlocks n r x)).toReal *
              Real.sqrt (negSensitivity f (flatBlockMap E.φ x)) := by
            refine (Fintype.sum_equiv (flatEquivBlocks n r) _ _ fun x ↦ ?_).symm
            rfl
  rw [hsum_push, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hsens : (cubeNegSensitivity (liftedFunctionFlat E.φ f) x : ℝ) ≤
      (r : ℝ) * (negSensitivity f (flatBlockMap E.φ x) : ℝ) := by
    exact_mod_cast cubeNegSensitivity_liftedFunctionFlat_le E.φ_mono f x
  have hsqrt : Real.sqrt (cubeNegSensitivity (liftedFunctionFlat E.φ f) x) ≤
      Real.sqrt r * Real.sqrt (negSensitivity f (flatBlockMap E.φ x)) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg r)]
    exact Real.sqrt_le_sqrt hsens
  calc
    ((prodPMF n μ₂) (flatEquivBlocks n r x)).toReal *
        Real.sqrt (cubeNegSensitivity (liftedFunctionFlat E.φ f) x)
        ≤ ((prodPMF n μ₂) (flatEquivBlocks n r x)).toReal *
          (Real.sqrt r * Real.sqrt (negSensitivity f (flatBlockMap E.φ x))) :=
          mul_le_mul_of_nonneg_left hsqrt ENNReal.toReal_nonneg
    _ = Real.sqrt r * (((prodPMF n μ₂) (flatEquivBlocks n r x)).toReal *
          Real.sqrt (negSensitivity f (flatBlockMap E.φ x))) := by ring

/-! ### Statistical-distance perturbation lemmas -/

/-- Changing the distribution from `μ` to `ν` changes the expectation of any `[0, B]`-valued
function by at most `B · dist μ ν`. -/
theorem abs_expect_sub_le_mul_dist {α : Type*} [Fintype α] (μ ν : PMF α) (h : α → ℝ)
    {B : ℝ} (h0 : ∀ x, 0 ≤ h x) (hB : ∀ x, h x ≤ B) :
    |(∑ x : α, (μ x).toReal * h x) - ∑ x : α, (ν x).toReal * h x| ≤ B * dist μ ν := by
  have hsub :
      (∑ x : α, (μ x).toReal * h x) - ∑ x : α, (ν x).toReal * h x =
        (∑ x : α, (μ x).toReal * (h x - B / 2)) - ∑ x : α, (ν x).toReal * (h x - B / 2) := by
    have hsumμ : ∑ x : α, (μ x).toReal = 1 := Cslib.Probability.PMF.sum_toReal μ
    have hsumν : ∑ x : α, (ν x).toReal = 1 := Cslib.Probability.PMF.sum_toReal ν
    have h1 : ∑ x : α, (μ x).toReal * (h x - B / 2) =
        (∑ x : α, (μ x).toReal * h x) - B / 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumμ, one_mul]
    have h2 : ∑ x : α, (ν x).toReal * (h x - B / 2) =
        (∑ x : α, (ν x).toReal * h x) - B / 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumν, one_mul]
    linarith
  have hbound : ∀ x : α, |h x - B / 2| ≤ B / 2 := fun x ↦
    abs_le.2 ⟨by linarith [h0 x], by linarith [hB x]⟩
  have hstep := Cslib.Probability.PMF.abs_sum_mul_sub_le μ ν (fun x ↦ h x - B / 2) hbound
  rw [← hsub] at hstep
  linarith

/-- Changing the distribution from `μ` to `ν` changes `probDist f g` by at most `dist μ ν`. -/
theorem abs_probDist_sub_le_dist {α : Type*} [Fintype α] (f g : α → Bool) (μ ν : PMF α) :
    |probDist f g μ - probDist f g ν| ≤ dist μ ν := by
  have hrew : ∀ ρ : PMF α, probDist f g ρ =
      ∑ x : α, (ρ x).toReal * (if f x ≠ g x then (1 : ℝ) else 0) := by
    intro ρ
    rw [probDist_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  rw [hrew μ, hrew ν]
  have h := abs_expect_sub_le_mul_dist μ ν (fun x ↦ if f x ≠ g x then (1 : ℝ) else 0) (B := 1)
    (fun x ↦ by split_ifs <;> norm_num) (fun x ↦ by split_ifs <;> norm_num)
  linarith

/-- Changing the distribution from `μ` to `ν` changes `distToMonotone f` by at most `dist μ ν`. -/
theorem abs_distToMonotone_sub_le_dist {α : Type*} [Fintype α] [PartialOrder α]
    (f : α → Bool) (μ ν : PMF α) :
    |distToMonotone f μ - distToMonotone f ν| ≤ dist μ ν := by
  have hone : ∀ (ρ₁ ρ₂ : PMF α), distToMonotone f ρ₁ - distToMonotone f ρ₂ ≤ dist ρ₁ ρ₂ := by
    intro ρ₁ ρ₂
    obtain ⟨g, hg, hEq⟩ := exists_monotone_probDist_eq_distToMonotone f ρ₂
    have h1 := distToMonotone_le (f := f) hg ρ₁
    have h2 := (abs_le.1 (abs_probDist_sub_le_dist f g ρ₁ ρ₂)).2
    linarith
  exact abs_le.2 ⟨by linarith [hone ν μ, dist_comm ν μ], hone μ ν⟩

/-- Statistical distance between two `p`-biased Bernoulli PMFs equals `|p - p'|`. -/
theorem dist_bernoulliPMF {p p' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    dist (bernoulliPMF p hp0 hp1) (bernoulliPMF p' hp'0 hp'1) = |p - p'| := by
  rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_bool]
  simp only [bernoulliPMF_true, bernoulliPMF_false]
  have habs : |(1 - p) - (1 - p')| = |p - p'| := by
    rw [show (1 - p) - (1 - p') = -(p - p') by ring, abs_neg]
  rw [habs]
  ring

/-- Statistical distance between `n`-fold `p`-biased product cubes is at most `n · |p - p'|`. -/
theorem dist_bernoulliProdPMF_le (n : ℕ) {p p' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    dist (bernoulliProdPMF n p hp0 hp1) (bernoulliProdPMF n p' hp'0 hp'1) ≤ n * |p - p'| := by
  rw [bernoulliProdPMF_eq_pi, bernoulliProdPMF_eq_pi]
  calc
    dist (Cslib.Probability.PMF.pi (fun _ : Fin n ↦ bernoulliPMF p hp0 hp1))
        (Cslib.Probability.PMF.pi (fun _ : Fin n ↦ bernoulliPMF p' hp'0 hp'1))
        ≤ ∑ _ : Fin n, dist (bernoulliPMF p hp0 hp1) (bernoulliPMF p' hp'0 hp'1) :=
          Cslib.Probability.PMF.dist_pi_le_sum _ _
    _ = n * |p - p'| := by simp [dist_bernoulliPMF]

/-! ### Generic `LocalTest` pullback and concrete edge-tester instantiation -/

/-- Pull back a `LocalTest` on the Boolean hypercube `{0, 1}^{n · r}` along `φ^{⊗ n}` to a
`LocalTest` on `[m]^n` with the exact same randomness space `R` and query index type `Q`. -/
def pullbackLocalTest {m r n : ℕ} {R Q : Type*} (φ : (Fin r → Bool) → Fin m)
    (T : LocalTest (Fin (n * r) → Bool) R Q Bool) :
    LocalTest (Fin n → Fin m) R Q Bool :=
  T.map (flatBlockMap φ)

/-- Pulling back a `LocalTest` preserves acceptance probability on `f` vs the lifted function
`liftedFunctionFlat φ f`. -/
theorem acceptProb_pullbackLocalTest {m r n : ℕ} {R Q : Type*} [Fintype R]
    (φ : (Fin r → Bool) → Fin m) (T : LocalTest (Fin (n * r) → Bool) R Q Bool)
    (f : (Fin n → Fin m) → Bool) :
    (pullbackLocalTest φ T).acceptProb f = T.acceptProb (liftedFunctionFlat φ f) :=
  T.acceptProb_map (flatBlockMap φ) f

/-- Given any local
monotonicity tester `T` on the uniform hypercube `{0, 1}^{n · r}` that always accepts monotone
functions and rejects `ε`-far functions with probability at least `ρ`, an `r`-local embedding of
`([m], μ₁)` yields a local tester on `[m]^n` with the exact same query type `Q` that always
accepts monotone functions and rejects functions `ε`-far under `μ₁^{⊗ n}` with probability at
least `ρ`. -/
theorem pullbackLocalTest_sound_and_complete {m r n : ℕ} {R Q : Type*} [Fintype R]
    {μ₁ : PMF (Fin m)} (E : LocalEmbedding m r μ₁)
    (T : LocalTest (Fin (n * r) → Bool) R Q Bool) {ε ρ : ℝ}
    (hcomp : ∀ g : (Fin (n * r) → Bool) → Bool, Monotone g → T.acceptProb g = 1)
    (hsound : ∀ g : (Fin (n * r) → Bool) → Bool,
      ε ≤ distToMonotone g (uniformCube (n * r)) → 1 - T.acceptProb g ≥ ρ) :
    (∀ f : (Fin n → Fin m) → Bool, Monotone f →
      (pullbackLocalTest E.φ T).acceptProb f = 1) ∧
    (∀ f : (Fin n → Fin m) → Bool,
      ε ≤ distToMonotone f (prodPMF n μ₁) →
      1 - (pullbackLocalTest E.φ T).acceptProb f ≥ ρ) := by
  refine ⟨fun f hf ↦ ?_, fun f hfar ↦ ?_⟩
  · rw [acceptProb_pullbackLocalTest]
    exact hcomp _ (monotone_liftedFunctionFlat E.φ_mono hf)
  · rw [acceptProb_pullbackLocalTest]
    exact hsound _ (hfar.trans (distToMonotone_le_liftedFunctionFlat E f))

/-- Concrete unconditional instantiation of `pullbackLocalTest_sound_and_complete` with the
`Cslib.BitString.edgeTest` (`2`-query edge tester), proving non-vacuity and yielding a `2`-query
monotonicity tester over `([m]^n, μ₁^{⊗ n})` with rejection probability at least `ε / (n · r)`. -/
theorem pullback_edgeTest_sound_and_complete {m r n : ℕ} (hn : 0 < n) (hr : 0 < r)
    {μ₁ : PMF (Fin m)} (E : LocalEmbedding m r μ₁) {ε : ℝ} :
    (∀ f : (Fin n → Fin m) → Bool, Monotone f →
      (pullbackLocalTest E.φ (Cslib.BitString.edgeTest (Fin (n * r)))).acceptProb f = 1) ∧
    (∀ f : (Fin n → Fin m) → Bool,
      ε ≤ distToMonotone f (prodPMF n μ₁) →
      1 - (pullbackLocalTest E.φ (Cslib.BitString.edgeTest (Fin (n * r)))).acceptProb f ≥
        ε / (n * r : ℕ)) := by
  have : Nonempty (Fin (n * r)) := ⟨⟨0, Nat.mul_pos hn hr⟩⟩
  refine pullbackLocalTest_sound_and_complete E (Cslib.BitString.edgeTest (Fin (n * r)))
    (fun g hg ↦ Cslib.BitString.acceptProb_edgeTest_of_monotone hg) (fun g hfar ↦ ?_)
  have hrel : ε ≤ Cslib.BitString.relDistMonotone g := by
    rwa [← distToMonotone_uniformCube_eq_relDistMonotone, ← uniformCube_eq]
  have hle := Cslib.BitString.acceptProb_edgeTest_le hrel
  simp only [Fintype.card_fin] at hle
  linarith




/-- Repeating a pulled-back local tester `k` times (`k ≥ 2 / ρ`) preserves one-sided completeness
and boosts rejection probability on `ε`-far functions to at least `2 / 3`. -/
theorem repeatAll_pullbackLocalTest_sound_and_complete {m r n : ℕ} {R Q : Type*} [Fintype R]
    {μ₁ : PMF (Fin m)} (E : LocalEmbedding m r μ₁)
    (T : LocalTest (Fin (n * r) → Bool) R Q Bool) {ε ρ : ℝ} (hρ0 : 0 < ρ)
    {k : ℕ} (hk : 2 ≤ (k : ℝ) * ρ)
    (hcomp : ∀ g : (Fin (n * r) → Bool) → Bool, Monotone g → T.acceptProb g = 1)
    (hsound : ∀ g : (Fin (n * r) → Bool) → Bool,
      ε ≤ distToMonotone g (uniformCube (n * r)) → 1 - T.acceptProb g ≥ ρ) :
    (∀ f : (Fin n → Fin m) → Bool, Monotone f →
      ((pullbackLocalTest E.φ T).repeatAll k).acceptProb f = 1) ∧
    (∀ f : (Fin n → Fin m) → Bool,
      ε ≤ distToMonotone f (prodPMF n μ₁) →
      1 - ((pullbackLocalTest E.φ T).repeatAll k).acceptProb f ≥ 2 / 3) := by
  have hbase := pullbackLocalTest_sound_and_complete E T hcomp hsound
  refine ⟨fun f hf ↦ ?_, fun f hfar ↦ ?_⟩
  · rw [LocalTest.acceptProb_repeatAll, hbase.1 f hf, one_pow]
  · rw [LocalTest.acceptProb_repeatAll]
    have hacc0 : 0 ≤ (pullbackLocalTest E.φ T).acceptProb f :=
      LocalTest.acceptProb_nonneg _ _
    have hrej := hbase.2 f hfar
    have hacc_le : (pullbackLocalTest E.φ T).acceptProb f ≤ 1 - ρ := by linarith only [hrej]
    have hρ1 : ρ ≤ 1 := by linarith only [hacc0, hacc_le]
    have hpow : (pullbackLocalTest E.φ T).acceptProb f ^ k ≤ (1 - ρ) ^ k :=
      pow_le_pow_left₀ hacc0 hacc_le k
    have hbern : (1 - ρ) ^ k ≤ 1 / (1 + (k : ℝ) * ρ) :=
      Real.one_sub_pow_le_one_div_one_add_mul hρ0.le hρ1 k
    have h13 : 1 / (1 + (k : ℝ) * ρ) ≤ 1 / 3 := by
      rw [one_div_le_one_div (by linarith only [hk]) (by norm_num)]
      linarith only [hk]
    linarith only [hpow, hbern, h13]

private theorem prodPMF_uniformCube_flatEquivBlocks (n r : ℕ) (x : Fin (n * r) → Bool) :
    ((prodPMF n (uniformCube r)) (flatEquivBlocks n r x)).toReal =
      ((uniformCube (n * r)) x).toReal := by
  rw [uniformCube_toReal, prodPMF_apply, ENNReal.toReal_prod]
  simp_rw [uniformCube_toReal]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  congr 1
  rw [← pow_mul, mul_comm]

/-- Given an `r`-local embedding (`r > 0`)
of `([m], μ₁)` into `({0, 1}^r, U)`, the lifted function `g = liftedFunctionFlat E.φ f` satisfies
both `ε(f; μ₁^{⊗ n}) ≤ ε(g; U^{⊗ (nr)})` and
`(1 / √r) · E_{U^{⊗ (nr)}}[√s_g^-] ≤ E_{μ₁^{⊗ n}}[√s_f^-]`. -/
theorem localEmbedding_dist_and_sqrt_negSensitivity {m r n : ℕ} (hr : 0 < r)
    {μ₁ : PMF (Fin m)} (E : LocalEmbedding m r μ₁) (f : (Fin n → Fin m) → Bool) :
    distToMonotone f (prodPMF n μ₁) ≤
      distToMonotone (liftedFunctionFlat E.φ f) (uniformCube (n * r)) ∧
    (Real.sqrt r)⁻¹ *
      (∑ x : Fin (n * r) → Bool,
        ((uniformCube (n * r)) x).toReal *
          Real.sqrt (cubeNegSensitivity (liftedFunctionFlat E.φ f) x)) ≤
      ∑ y : Fin n → Fin m, (prodPMF n μ₁ y).toReal * Real.sqrt (negSensitivity f y) := by
  refine ⟨distToMonotone_le_liftedFunctionFlat E f, ?_⟩
  have hsens := expect_sqrt_cubeNegSensitivity_le (n := n) E f
  simp_rw [prodPMF_uniformCube_flatEquivBlocks n r] at hsens
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.2 (Nat.cast_pos.2 hr)
  rw [inv_mul_le_iff₀ hsr_pos]
  exact hsens



end Cslib.BitString
