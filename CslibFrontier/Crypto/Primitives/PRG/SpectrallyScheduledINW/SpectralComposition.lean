/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Width-free permutation expander-mixing composition on `1^⊥`

This module develops the doubly-stochastic spectral algebra and width-free expander-mixing
composition step used by the spectrally-scheduled Impagliazzo–Nisan–Wigderson (INW) generator:

1. **Doubly-stochastic matrices and `1^⊥`-operator norm bounds (`IsDoublyStochastic`,
   `BilinearBoundOnZeroSum`, `PreservesLeftZeroSum`)**:
   Basic closure properties (bijective indicator matrices `fnMat`, products `matMul`, differences
   `matSub`), submultiplicativity on the mean-zero subspace `1^⊥`
   (`bilinearBoundOnZeroSum_matMul`), and conversion of a `1^⊥`-operator error bound `c` into an
   acceptance-probability error bound `(√w / 2) * c` (`abs_acceptProb_sub_le_of_bilinearBound`).
2. **Width-free permutation expander-mixing composition**:
   For any `D`-regular rotation map `G : RotationMap V D` and any two families of bijective state
   transitions `f, g : V → Fin w → Fin w`, the expander-coupled composition
   `inwStepMat G (fnMat ∘ f) (fnMat ∘ g)` differs from the independent product
   `(expectMat (fnMat ∘ f)) * (expectMat (fnMat ∘ g))` by at most `G.spectralExpansion` in
   `1^⊥`-operator norm (`bilinearBound_inwStepMat_sub_expectMat_perm`), eliminating the `√w`
   factor present in general-ROBP INW analyses. Combining this with triangle inequality and
   submultiplicativity gives the quadratic error recursion `λ + 2 α η + η ^ 2`
   (`bilinearBound_inwStepMat_sub_target_perm`).

## Main definitions

* `Cslib.Crypto.PRG.INW.IsDoublyStochastic`: `Prop`-valued structure asserting nonnegativity and
  unit row and column sums for a `w × w` real transition matrix.
* `Cslib.Crypto.PRG.INW.matMul`, `Cslib.Crypto.PRG.INW.matSub`, `Cslib.Crypto.PRG.INW.fnMat`:
  matrix multiplication, entrywise subtraction, and indicator transition matrix of a state map.
* `Cslib.Crypto.PRG.INW.BilinearBoundOnZeroSum`, `Cslib.Crypto.PRG.INW.PreservesLeftZeroSum`:
  `1^⊥`-operator norm bound and left-invariance of `1^⊥`.
* `Cslib.Crypto.PRG.INW.inwStepMat`, `Cslib.Crypto.PRG.INW.expectMat`: expander-coupled
  composition and uniform average of transition-matrix families.

## Main results

* `Cslib.Crypto.PRG.INW.bilinearBoundOnZeroSum_matMul`: submultiplicativity of
  `BilinearBoundOnZeroSum` on `1^⊥`.
* `Cslib.Crypto.PRG.INW.abs_acceptProb_sub_le_of_bilinearBound`: spectral-to-fooling conversion
  yielding acceptance error at most `(√w / 2) * c`.
* `Cslib.Crypto.PRG.INW.bilinearBound_inwStepMat_sub_expectMat_perm`: width-free single-step
  permutation expander-mixing composition bound.
* `Cslib.Crypto.PRG.INW.bilinearBound_inwStepMat_sub_target_perm`: quadratic error recursion
  `G.spectralExpansion + 2 * α * η + η ^ 2` on `1^⊥`.

## Implementation notes

* Transition matrices are represented directly as functions `Fin w → Fin w → ℝ` rather than
  `Matrix (Fin w) (Fin w) ℝ` so that `sum_ring`, `Finset.expect`, and `RotationMap.walk` apply
  without matrix-coercion boilerplate.
* `IsDoublyStochastic` is a `Prop`-valued `structure` with named fields `nonneg`, `row_sum`, and
  `col_sum`, avoiding nested conjunction projections across callers.
* Bijectivity enters `bilinearBound_inwStepMat_sub_expectMat_perm` exclusively through the two
  `ℓ²`-isometry identities `sum_sq_vecMul_fnMat` and `sum_sq_mulVec_fnMat`, which allow
  Cauchy–Schwarz over the `w` intermediate states without incurring a `√w` blowup.

## References

* [R. Impagliazzo, N. Nisan, A. Wigderson, *Pseudorandomness for network
  algorithms*][ImpagliazzoNisanWigderson1994]
* [M. Koucký, P. Nimbhorkar, P. Pudlák, *Pseudorandom Generators for Group Products*][KNP2011]
-/

@[expose] public section

namespace Cslib.Crypto.PRG.INW

open Cslib.RotationMap Finset
open scoped BigOperators

section MatrixOps

variable {w : ℕ}

/-- A real `w × w` matrix (represented as a function `Fin w → Fin w → ℝ`) is doubly stochastic
if all entries are nonnegative and every row and column sums to `1`. -/
structure IsDoublyStochastic (M : Fin w → Fin w → ℝ) : Prop where
  /-- Every entry is nonnegative. -/
  nonneg : ∀ i j, 0 ≤ M i j
  /-- Every row sums to `1`. -/
  row_sum : ∀ i, ∑ j, M i j = 1
  /-- Every column sums to `1`. -/
  col_sum : ∀ j, ∑ i, M i j = 1

/-- Matrix multiplication on `Fin w → Fin w → ℝ`. -/
def matMul (A B : Fin w → Fin w → ℝ) : Fin w → Fin w → ℝ :=
  fun i j => ∑ m, A i m * B m j

/-- Entrywise matrix subtraction on `Fin w → Fin w → ℝ`. -/
def matSub (A B : Fin w → Fin w → ℝ) : Fin w → Fin w → ℝ :=
  fun i j => A i j - B i j

/-- Operator-norm bound `‖M|_{1^⊥}‖_{2→2} ≤ c` expressed directly via the bilinear form on
mean-zero vectors `u, v ∈ 1^⊥`. -/
def BilinearBoundOnZeroSum (M : Fin w → Fin w → ℝ) (c : ℝ) : Prop :=
  ∀ u v : Fin w → ℝ, (∑ i, u i = 0) → (∑ j, v j = 0) →
    |∑ i, ∑ j, u i * M i j * v j| ≤ c * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2)

/-- Predicate stating that left-multiplication `u ↦ uᵀ M` preserves mean-zero vectors. -/
def PreservesLeftZeroSum (M : Fin w → Fin w → ℝ) : Prop :=
  ∀ u : Fin w → ℝ, (∑ i, u i = 0) → ∑ j, (∑ i, u i * M i j) = 0

/-- The indicator transition matrix of a state map `h : Fin w → Fin w`. -/
def fnMat (h : Fin w → Fin w) : Fin w → Fin w → ℝ :=
  fun i j => if h i = j then 1 else 0

theorem isDoublyStochastic_fnMat {h : Fin w → Fin w} (hh : Function.Bijective h) :
    IsDoublyStochastic (fnMat h) where
  nonneg i j := by
    dsimp only [fnMat]
    split_ifs <;> norm_num
  row_sum i := by simp [fnMat]
  col_sum j := by
    obtain ⟨i₀, hi₀⟩ := hh.2 j
    rw [Finset.sum_eq_single i₀]
    · simp [fnMat, hi₀]
    · intro i _ hi
      have hne : h i ≠ j := fun heq => hi (hh.1 (heq.trans hi₀.symm))
      simp [fnMat, hne]
    · intro hmem
      exact absurd (mem_univ i₀) hmem

theorem isDoublyStochastic_matMul {A B : Fin w → Fin w → ℝ}
    (hA : IsDoublyStochastic A) (hB : IsDoublyStochastic B) :
    IsDoublyStochastic (matMul A B) where
  nonneg i j := sum_nonneg fun m _ => mul_nonneg (hA.nonneg i m) (hB.nonneg m j)
  row_sum i := by
    simp only [matMul]
    rw [sum_comm]
    simp only [← mul_sum, hB.row_sum, mul_one, hA.row_sum]
  col_sum j := by
    simp only [matMul]
    rw [sum_comm]
    simp only [← sum_mul, hA.col_sum, one_mul, hB.col_sum]

theorem preservesLeftZeroSum_of_isDoublyStochastic {M : Fin w → Fin w → ℝ}
    (hM : IsDoublyStochastic M) : PreservesLeftZeroSum M := by
  intro u hu
  rw [sum_comm]
  simp only [← mul_sum, hM.row_sum, mul_one, hu]

theorem preservesLeftZeroSum_matSub {A B : Fin w → Fin w → ℝ}
    (hA : PreservesLeftZeroSum A) (hB : PreservesLeftZeroSum B) :
    PreservesLeftZeroSum (matSub A B) := by
  intro u hu
  have hrew : ∑ j, ∑ i, u i * matSub A B i j =
      (∑ j, ∑ i, u i * A i j) - (∑ j, ∑ i, u i * B i j) := by
    sum_ring [matSub]
  rw [hrew, hA u hu, hB u hu, sub_self]

theorem bilinearBoundOnZeroSum_mono {M : Fin w → Fin w → ℝ} {c₁ c₂ : ℝ}
    (hle : c₁ ≤ c₂) (hM : BilinearBoundOnZeroSum M c₁) : BilinearBoundOnZeroSum M c₂ := by
  intro u v hu hv
  have h1 := hM u v hu hv
  have hs : 0 ≤ Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2) := by positivity
  calc |∑ i, ∑ j, u i * M i j * v j|
      ≤ c₁ * (Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2)) := by
        linarith [mul_assoc c₁ (Real.sqrt (∑ i, u i ^ 2)) (Real.sqrt (∑ j, v j ^ 2))]
    _ ≤ c₂ * (Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2)) :=
        mul_le_mul_of_nonneg_right hle hs
    _ = c₂ * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2) := by ring

theorem bilinearBoundOnZeroSum_zero :
    BilinearBoundOnZeroSum (fun (_ _ : Fin w) => (0 : ℝ)) 0 := by
  intro u v _ _
  simp

theorem bilinearBoundOnZeroSum_add {A B : Fin w → Fin w → ℝ} {c₁ c₂ : ℝ}
    (hA : BilinearBoundOnZeroSum A c₁) (hB : BilinearBoundOnZeroSum B c₂) :
    BilinearBoundOnZeroSum (fun i j => A i j + B i j) (c₁ + c₂) := by
  intro u v hu hv
  have hrew : ∑ i, ∑ j, u i * (A i j + B i j) * v j =
      (∑ i, ∑ j, u i * A i j * v j) + (∑ i, ∑ j, u i * B i j * v j) := by
    simp only [mul_add, add_mul, sum_add_distrib]
  rw [hrew]
  calc |(∑ i, ∑ j, u i * A i j * v j) + (∑ i, ∑ j, u i * B i j * v j)|
      ≤ |∑ i, ∑ j, u i * A i j * v j| + |∑ i, ∑ j, u i * B i j * v j| := abs_add_le _ _
    _ ≤ c₁ * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2) +
        c₂ * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2) :=
        add_le_add (hA u v hu hv) (hB u v hu hv)
    _ = (c₁ + c₂) * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2) := by ring

theorem sqrt_sum_vecMul_sq_le_of_bilinearBound {M : Fin w → Fin w → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hpres : PreservesLeftZeroSum M) (hM : BilinearBoundOnZeroSum M c)
    {u : Fin w → ℝ} (hu : ∑ i, u i = 0) :
    Real.sqrt (∑ j, (∑ i, u i * M i j) ^ 2) ≤ c * Real.sqrt (∑ i, u i ^ 2) := by
  let y : Fin w → ℝ := fun j => ∑ i, u i * M i j
  have hy0 : ∑ j, y j = 0 := hpres u hu
  have hnn : 0 ≤ ∑ j, y j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have hform : ∑ j, y j ^ 2 = ∑ i, ∑ j, u i * M i j * y j := by
    calc ∑ j, y j ^ 2 = ∑ j, (∑ i, u i * M i j) * y j :=
          sum_congr rfl fun j _ => sq (y j)
      _ = ∑ i, ∑ j, u i * M i j * y j := by sum_ring
  have hle : ∑ j, y j ^ 2 ≤ c * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, y j ^ 2) :=
    hform.le.trans ((le_abs_self _).trans (hM u y hu hy0))
  by_cases hzero : Real.sqrt (∑ j, y j ^ 2) = 0
  · rw [hzero]
    positivity
  · have hpos : 0 < Real.sqrt (∑ j, y j ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    have hsq : Real.sqrt (∑ j, y j ^ 2) * Real.sqrt (∑ j, y j ^ 2) ≤
        (c * Real.sqrt (∑ i, u i ^ 2)) * Real.sqrt (∑ j, y j ^ 2) := by
      rwa [Real.mul_self_sqrt hnn]
    exact le_of_mul_le_mul_right hsq hpos

/-- Submultiplicativity of `BilinearBoundOnZeroSum` on `1^⊥`. -/
theorem bilinearBoundOnZeroSum_matMul {A B : Fin w → Fin w → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hpres : PreservesLeftZeroSum A)
    (hA : BilinearBoundOnZeroSum A c₁) (hB : BilinearBoundOnZeroSum B c₂) :
    BilinearBoundOnZeroSum (matMul A B) (c₁ * c₂) := by
  intro u v hu hv
  let y : Fin w → ℝ := fun m => ∑ i, u i * A i m
  have hy0 : ∑ m, y m = 0 := hpres u hu
  have hrew : ∑ i, ∑ j, u i * matMul A B i j * v j = ∑ m, ∑ j, y m * B m j * v j := by
    calc ∑ i, ∑ j, u i * (∑ m, A i m * B m j) * v j
        = ∑ i, ∑ j, ∑ m, u i * A i m * B m j * v j := by sum_ring
      _ = ∑ m, ∑ i, ∑ j, u i * A i m * B m j * v j := by
          calc _ = ∑ i, ∑ m, ∑ j, u i * A i m * B m j * v j :=
                sum_congr rfl fun _ _ => sum_comm
            _ = _ := sum_comm
      _ = ∑ m, ∑ j, (∑ i, u i * A i m) * B m j * v j := by sum_ring
  rw [hrew]
  have h1 := hB y v hy0 hv
  have h2 := sqrt_sum_vecMul_sq_le_of_bilinearBound hc₁ hpres hA hu
  have hv_nn : 0 ≤ Real.sqrt (∑ j, v j ^ 2) := Real.sqrt_nonneg _
  calc |∑ m, ∑ j, y m * B m j * v j|
      ≤ c₂ * Real.sqrt (∑ m, y m ^ 2) * Real.sqrt (∑ j, v j ^ 2) := h1
    _ ≤ c₂ * (c₁ * Real.sqrt (∑ i, u i ^ 2)) * Real.sqrt (∑ j, v j ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc₂) hv_nn
    _ = (c₁ * c₂) * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2) := by ring

/-- Centered indicator of a single state `s₀ : Fin w` has squared `ℓ²` norm `1 - 1 / w ≤ 1`. -/
private theorem sum_sq_centered_single_le_one (s₀ : Fin w) :
    ∑ i : Fin w, ((if i = s₀ then (1 : ℝ) else 0) - 1 / w) ^ 2 ≤ 1 := by
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (Fin.pos s₀)
  have hterm (i : Fin w) :
      ((if i = s₀ then (1 : ℝ) else 0) - 1 / w) ^ 2 =
        (if i = s₀ then (1 : ℝ) else 0) - 2 * (1 / w) * (if i = s₀ then (1 : ℝ) else 0) +
          (1 / w) ^ 2 := by
    split_ifs <;> ring
  have heq : ∑ i : Fin w, ((if i = s₀ then (1 : ℝ) else 0) - 1 / w) ^ 2 = 1 - 1 / (w : ℝ) := by
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [heq]
  have hinv : 0 ≤ (1 : ℝ) / w := by positivity
  linarith

/-- Centered indicator of any Boolean predicate on `Fin w` has squared `ℓ²` norm at most `w / 4`. -/
private theorem sum_sq_centered_indicator_le (hw : 0 < w) (acc : Fin w → Bool) :
    ∑ j : Fin w,
        ((if acc j = true then (1 : ℝ) else 0) - (#{j : Fin w | acc j = true} : ℝ) / w) ^ 2 ≤
      (w : ℝ) / 4 := by
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hw_ne : (w : ℝ) ≠ 0 := hw_pos.ne'
  let a : ℝ := #{j : Fin w | acc j = true}
  have hterm (j : Fin w) :
      ((if acc j = true then (1 : ℝ) else 0) - a / w) ^ 2 =
        (if acc j = true then (1 : ℝ) else 0) -
          2 * (a / w) * (if acc j = true then (1 : ℝ) else 0) + (a / w) ^ 2 := by
    split_ifs <;> ring
  have heq : ∑ j : Fin w, ((if acc j = true then (1 : ℝ) else 0) - a / w) ^ 2 =
      a - a ^ 2 / w := by
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp only [a]
    field_simp
    ring
  change ∑ j : Fin w, ((if acc j = true then (1 : ℝ) else 0) - a / w) ^ 2 ≤ (w : ℝ) / 4
  rw [heq, sub_le_iff_le_add]
  have hmul : a * w ≤ (w : ℝ) / 4 * w + a ^ 2 := by nlinarith [sq_nonneg (a - (w : ℝ) / 2)]
  have hdiv := (div_le_div_iff_of_pos_right hw_pos).mpr hmul
  rw [mul_div_cancel_right₀ _ hw_ne, add_div, mul_div_cancel_right₀ _ hw_ne] at hdiv
  exact hdiv

/-- Spectral-to-fooling conversion: for two doubly-stochastic matrices `M₁, M₂` whose difference
has `1^⊥`-operator norm at most `c`, any start state `s₀` and accepting predicate `acc` have
acceptance probabilities differing by at most `(√w / 2) * c`. -/
theorem abs_acceptProb_sub_le_of_bilinearBound {M₁ M₂ : Fin w → Fin w → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hM₁ : IsDoublyStochastic M₁) (hM₂ : IsDoublyStochastic M₂)
    (hbound : BilinearBoundOnZeroSum (matSub M₁ M₂) c) (s₀ : Fin w) (acc : Fin w → Bool) :
    |∑ j, (M₁ s₀ j - M₂ s₀ j) * (if acc j = true then (1 : ℝ) else 0)| ≤
      Real.sqrt w / 2 * c := by
  -- Center the start-state and acceptance indicators into `1^⊥`.
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (Fin.pos s₀)
  let a : ℝ := #{j : Fin w | acc j = true}
  let u : Fin w → ℝ := fun i => (if i = s₀ then (1 : ℝ) else 0) - 1 / w
  let v : Fin w → ℝ := fun j => (if acc j = true then (1 : ℝ) else 0) - a / w
  have hu0 : ∑ i, u i = 0 := by
    simp only [u, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hv0 : ∑ j, v j = 0 := by
    simp only [v, sum_sub_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, a]
    field_simp
    ring
  -- Row and column sums of `M₁ - M₂` vanish, so centering leaves the bilinear form unchanged.
  have hrow (i : Fin w) : ∑ j, matSub M₁ M₂ i j = 0 := by
    simp only [matSub, sum_sub_distrib, hM₁.row_sum, hM₂.row_sum, sub_self]
  have hcol (j : Fin w) : ∑ i, matSub M₁ M₂ i j = 0 := by
    simp only [matSub, sum_sub_distrib, hM₁.col_sum, hM₂.col_sum, sub_self]
  have hform : ∑ i, ∑ j, u i * matSub M₁ M₂ i j * v j =
      ∑ j, (M₁ s₀ j - M₂ s₀ j) * (if acc j = true then (1 : ℝ) else 0) := by
    have h1 (i : Fin w) : ∑ j, matSub M₁ M₂ i j * v j =
        ∑ j, matSub M₁ M₂ i j * (if acc j = true then (1 : ℝ) else 0) := by
      simp only [v, mul_sub, sum_sub_distrib, ← sum_mul, hrow i, zero_mul, sub_zero]
    calc ∑ i, ∑ j, u i * matSub M₁ M₂ i j * v j
        = ∑ i, u i * ∑ j, matSub M₁ M₂ i j * v j := by sum_ring
      _ = ∑ i, u i * ∑ j, matSub M₁ M₂ i j * (if acc j = true then (1 : ℝ) else 0) :=
          sum_congr rfl fun i _ => by rw [h1 i]
      _ = ∑ j, (∑ i, u i * matSub M₁ M₂ i j) * (if acc j = true then (1 : ℝ) else 0) := by
          sum_ring
      _ = ∑ j, (M₁ s₀ j - M₂ s₀ j) * (if acc j = true then (1 : ℝ) else 0) := by
          refine sum_congr rfl fun j _ => congrArg (· * _) ?_
          simp only [u, sub_mul, sum_sub_distrib, ← mul_sum, hcol j, mul_zero, sub_zero]
          simp [matSub]
  -- Combine the `1^⊥`-operator bound with the centered-indicator `ℓ²` norm bounds.
  have hmain := hbound u v hu0 hv0
  rw [hform] at hmain
  have hsu : Real.sqrt (∑ i, u i ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (sum_sq_centered_single_le_one s₀)).trans_eq Real.sqrt_one
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsv : Real.sqrt (∑ j, v j ^ 2) ≤ Real.sqrt w / 2 :=
    calc Real.sqrt (∑ j, v j ^ 2)
        ≤ Real.sqrt ((w : ℝ) / 4) :=
          Real.sqrt_le_sqrt (sum_sq_centered_indicator_le (Fin.pos s₀) acc)
      _ = Real.sqrt w / 2 := by
          rw [Real.sqrt_div (Nat.cast_nonneg w), hsqrt4]
  calc |∑ j, (M₁ s₀ j - M₂ s₀ j) * (if acc j = true then (1 : ℝ) else 0)|
      ≤ c * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2) := hmain
    _ ≤ c * 1 * (Real.sqrt w / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsu hc) hsv (Real.sqrt_nonneg _) (by positivity)
    _ = Real.sqrt w / 2 * c := by ring

end MatrixOps

section ExpanderComposition

variable {V D : Type*} [Fintype V] [Fintype D] {w : ℕ}

/-- Expander-coupled single-step composition of two transition-matrix families along `G`. -/
noncomputable def inwStepMat (G : RotationMap V D) (A B : V → Fin w → Fin w → ℝ) :
    Fin w → Fin w → ℝ :=
  fun i j => 𝔼 v, 𝔼 d, ∑ m, A v i m * B (G.neighbor v d) m j

/-- Uniform average of a family of transition matrices over `V`. -/
noncomputable def expectMat (A : V → Fin w → Fin w → ℝ) : Fin w → Fin w → ℝ :=
  fun i j => 𝔼 v, A v i j

theorem isDoublyStochastic_expectMat [Nonempty V] {A : V → Fin w → Fin w → ℝ}
    (hA : ∀ v, IsDoublyStochastic (A v)) :
    IsDoublyStochastic (expectMat A) where
  nonneg i j := expect_nonneg fun v _ => (hA v).nonneg i j
  row_sum i := by
    simp only [expectMat, ← expect_sum_comm, (hA _).row_sum, Fintype.expect_const]
  col_sum j := by
    simp only [expectMat, ← expect_sum_comm, (hA _).col_sum, Fintype.expect_const]

theorem isDoublyStochastic_inwStepMat [Nonempty V] [Nonempty D]
    (G : RotationMap V D) {A B : V → Fin w → Fin w → ℝ}
    (hA : ∀ v, IsDoublyStochastic (A v)) (hB : ∀ v, IsDoublyStochastic (B v)) :
    IsDoublyStochastic (inwStepMat G A B) where
  nonneg i j := expect_nonneg fun v _ => expect_nonneg fun d _ =>
    sum_nonneg fun m _ => mul_nonneg ((hA v).nonneg i m) ((hB _).nonneg m j)
  row_sum i := by
    simp only [inwStepMat, ← expect_sum_comm]
    have hin (v : V) (d : D) : ∑ j, ∑ m, A v i m * B (G.neighbor v d) m j = 1 := by
      rw [sum_comm]
      simp only [← mul_sum, (hB _).row_sum, mul_one, (hA v).row_sum]
    simp [hin]
  col_sum j := by
    simp only [inwStepMat, ← expect_sum_comm]
    have hin (v : V) (d : D) : ∑ i, ∑ m, A v i m * B (G.neighbor v d) m j = 1 := by
      rw [sum_comm]
      simp only [← sum_mul, (hA v).col_sum, one_mul, (hB _).col_sum]
    simp [hin]

private theorem variance_nonneg_local (h : V → ℝ) :
    0 ≤ 𝔼 v, h v ^ 2 - (𝔼 v, h v) ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hcs := expect_mul_sq_le_sq_mul_sq univ h (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Fintype.expect_const] at hcs
    linarith

/-- One-step expander mixing inequality in absolute-value form for arbitrary real functions. -/
private theorem abs_expect_mul_walk_sub_le [Nonempty D]
    (G : RotationMap V D) (f h : V → ℝ) :
    |𝔼 x, f x * G.walk h x - (𝔼 x, f x) * (𝔼 y, h y)| ≤
      G.spectralExpansion *
        (Real.sqrt (𝔼 x, f x ^ 2 - (𝔼 x, f x) ^ 2) *
          Real.sqrt (𝔼 y, h y ^ 2 - (𝔼 y, h y) ^ 2)) := by
  have hsq := G.sq_expect_mul_walk_pow_sub_le 1 f h
  simp only [pow_one, mul_one] at hsq
  have hlam := G.spectralExpansion_nonneg
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (variance_nonneg_local f),
    Real.sq_sqrt (variance_nonneg_local h), ← mul_assoc]
  exact hsq

/-- Left multiplication by a permutation indicator matrix preserves `ℓ²` norm. -/
private theorem sum_sq_vecMul_fnMat {f : Fin w → Fin w} (hf : Function.Bijective f)
    (u : Fin w → ℝ) :
    ∑ m, (∑ i, u i * fnMat f i m) ^ 2 = ∑ i, u i ^ 2 := by
  set e := Equiv.ofBijective f hf
  have hval (m : Fin w) : ∑ i, u i * fnMat f i m = u (e.symm m) := by
    dsimp only [fnMat]
    rw [Finset.sum_eq_single (e.symm m)]
    · have he : f (e.symm m) = m := e.apply_symm_apply m
      simp [he]
    · intro i _ hi
      have hne : f i ≠ m := fun h => hi (by
        have he : e i = m := h
        simpa only [Equiv.symm_apply_apply] using congrArg e.symm he)
      simp [hne]
    · intro hmem
      exact absurd (mem_univ _) hmem
  simp_rw [hval]
  exact Equiv.sum_comp e.symm (fun i => u i ^ 2)

/-- Right multiplication by a permutation indicator matrix preserves `ℓ²` norm. -/
private theorem sum_sq_mulVec_fnMat {g : Fin w → Fin w} (hg : Function.Bijective g)
    (v : Fin w → ℝ) :
    ∑ m, (∑ j, fnMat g m j * v j) ^ 2 = ∑ j, v j ^ 2 := by
  set e := Equiv.ofBijective g hg
  have hval (m : Fin w) : ∑ j, fnMat g m j * v j = v (e m) := by
    dsimp only [fnMat]
    simp [e]
  simp_rw [hval]
  exact Equiv.sum_comp e (fun j => v j ^ 2)

/-- Expresses the bilinear form of `inwStepMat G A B - expectMat A * expectMat B` as a sum over
intermediate states `m : Fin w` of expander walk covariances. -/
private theorem bilinear_inwStepMat_sub_expectMat (G : RotationMap V D)
    (A B : V → Fin w → Fin w → ℝ) (u v : Fin w → ℝ) :
    ∑ i, ∑ j, u i * matSub (inwStepMat G A B) (matMul (expectMat A) (expectMat B)) i j * v j =
      ∑ m, (𝔼 x, (∑ i, u i * A x i m) * G.walk (fun y => ∑ j, B y m j * v j) x -
        (𝔼 x, ∑ i, u i * A x i m) * (𝔼 y, ∑ j, B y m j * v j)) := by
  let F : Fin w → V → ℝ := fun m x => ∑ i, u i * A x i m
  let H : Fin w → V → ℝ := fun m y => ∑ j, B y m j * v j
  -- Rewrite the expander-coupled bilinear term using `G.walk`.
  have h1 : (∑ i, ∑ j, u i * inwStepMat G A B i j * v j) =
      ∑ m, 𝔼 x, F m x * G.walk (H m) x := by
    have hL : (∑ i, ∑ j, u i * inwStepMat G A B i j * v j) =
        𝔼 x, 𝔼 d, ∑ m, ∑ i, ∑ j, u i * A x i m * (B (G.neighbor x d) m j * v j) := by
      calc (∑ i, ∑ j, u i * (𝔼 x, 𝔼 d, ∑ m, A x i m * B (G.neighbor x d) m j) * v j)
          = ∑ i, ∑ j, 𝔼 x, 𝔼 d, ∑ m, u i * A x i m * (B (G.neighbor x d) m j * v j) := by
            refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
            rw [mul_expect, expect_mul]
            refine expect_congr rfl fun x _ => ?_
            rw [mul_expect, expect_mul]
            refine expect_congr rfl fun d _ => by sum_ring
        _ = 𝔼 x, 𝔼 d, ∑ i, ∑ j, ∑ m, u i * A x i m * (B (G.neighbor x d) m j * v j) := by
            simp_rw [← expect_sum_comm]
        _ = 𝔼 x, 𝔼 d, ∑ m, ∑ i, ∑ j, u i * A x i m * (B (G.neighbor x d) m j * v j) := by
            refine expect_congr rfl fun x _ => expect_congr rfl fun d _ => ?_
            calc _ = ∑ i, ∑ m, ∑ j, u i * A x i m * (B (G.neighbor x d) m j * v j) :=
                  sum_congr rfl fun _ _ => sum_comm
              _ = _ := sum_comm
    have hR : (∑ m, 𝔼 x, F m x * G.walk (H m) x) =
        𝔼 x, 𝔼 d, ∑ m, ∑ i, ∑ j, u i * A x i m * (B (G.neighbor x d) m j * v j) := by
      rw [← expect_sum_comm]
      refine expect_congr rfl fun x _ => ?_
      calc (∑ m, F m x * G.walk (H m) x)
          = ∑ m, 𝔼 d, ∑ i, ∑ j, u i * A x i m * (B (G.neighbor x d) m j * v j) := by
            refine sum_congr rfl fun m _ => ?_
            rw [walk_apply, mul_expect]
            refine expect_congr rfl fun d _ => by sum_ring [F, H]
        _ = 𝔼 d, ∑ m, ∑ i, ∑ j, u i * A x i m * (B (G.neighbor x d) m j * v j) :=
            (expect_sum_comm ..).symm
    rw [hL, hR]
  -- Rewrite the independent-product bilinear term as a sum of products of expectations.
  have h2 : (∑ i, ∑ j, u i * matMul (expectMat A) (expectMat B) i j * v j) =
      ∑ m, (𝔼 x, F m x) * (𝔼 y, H m y) := by
    have hL : (∑ i, ∑ j, u i * matMul (expectMat A) (expectMat B) i j * v j) =
        ∑ m, ∑ i, ∑ j, (𝔼 x, u i * A x i m) * (𝔼 y, B y m j * v j) := by
      calc (∑ i, ∑ j, u i * (∑ m, (𝔼 x, A x i m) * (𝔼 y, B y m j)) * v j)
          = ∑ i, ∑ j, ∑ m, (𝔼 x, u i * A x i m) * (𝔼 y, B y m j * v j) := by
            refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
            sum_ring [← mul_expect, ← expect_mul]
        _ = ∑ i, ∑ m, ∑ j, (𝔼 x, u i * A x i m) * (𝔼 y, B y m j * v j) :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ m, ∑ i, ∑ j, (𝔼 x, u i * A x i m) * (𝔼 y, B y m j * v j) := sum_comm
    have hR : (∑ m, (𝔼 x, F m x) * (𝔼 y, H m y)) =
        ∑ m, ∑ i, ∑ j, (𝔼 x, u i * A x i m) * (𝔼 y, B y m j * v j) := by
      sum_ring [F, H, expect_sum_comm]
    rw [hL, hR]
  calc ∑ i, ∑ j, u i * matSub (inwStepMat G A B) (matMul (expectMat A) (expectMat B)) i j * v j
      = (∑ i, ∑ j, u i * inwStepMat G A B i j * v j) -
        (∑ i, ∑ j, u i * matMul (expectMat A) (expectMat B) i j * v j) := by
          simp_rw [matSub, mul_sub, sub_mul, sum_sub_distrib]
    _ = (∑ m, 𝔼 x, F m x * G.walk (H m) x) - (∑ m, (𝔼 x, F m x) * (𝔼 y, H m y)) := by
          rw [h1, h2]
    _ = ∑ m, (𝔼 x, F m x * G.walk (H m) x - (𝔼 x, F m x) * (𝔼 y, H m y)) := by
          rw [sum_sub_distrib]

/-- **Width-free single-step permutation expander-mixing bound**:
for any `D`-regular rotation map `G` on `V` and any two families of bijective state maps
`f, g : V → Fin w → Fin w`, the expander-coupled composition `inwStepMat G (fnMat ∘ f) (fnMat ∘ g)`
differs from the independent product `(expectMat (fnMat ∘ f)) * (expectMat (fnMat ∘ g))` by at
most `G.spectralExpansion` in `1^⊥`-operator norm (with zero `√w` factor). -/
theorem bilinearBound_inwStepMat_sub_expectMat_perm [Nonempty D]
    (G : RotationMap V D) (f g : V → Fin w → Fin w)
    (hf : ∀ v, Function.Bijective (f v)) (hg : ∀ v, Function.Bijective (g v)) :
    BilinearBoundOnZeroSum
      (matSub (inwStepMat G (fun v => fnMat (f v)) (fun v => fnMat (g v)))
        (matMul (expectMat (fun v => fnMat (f v))) (expectMat (fun v => fnMat (g v)))))
      G.spectralExpansion := by
  intro u v _ _
  rcases isEmpty_or_nonempty V with hV | hV
  · have hz : ∑ i, ∑ j, u i * matSub
        (inwStepMat G (fun x => fnMat (f x)) (fun x => fnMat (g x)))
        (matMul (expectMat (fun x => fnMat (f x))) (expectMat (fun x => fnMat (g x)))) i j *
        v j = 0 := by
      simp [matSub, inwStepMat, matMul, expectMat]
    rw [hz, abs_zero]
    have hlam := G.spectralExpansion_nonneg
    positivity
  let F : Fin w → V → ℝ := fun m x => ∑ i, u i * fnMat (f x) i m
  let H : Fin w → V → ℝ := fun m y => ∑ j, fnMat (g y) m j * v j
  let vf : Fin w → ℝ := fun m => 𝔼 x, F m x ^ 2 - (𝔼 x, F m x) ^ 2
  let vh : Fin w → ℝ := fun m => 𝔼 y, H m y ^ 2 - (𝔼 y, H m y) ^ 2
  -- Bound the total variance of `F` and `H` via permutation `ℓ²`-isometry.
  have hsum_vf : ∑ m, vf m ≤ ∑ i, u i ^ 2 :=
    calc ∑ m, vf m
        ≤ ∑ m, 𝔼 x, F m x ^ 2 := sum_le_sum fun m _ =>
          sub_le_self _ (sq_nonneg (𝔼 x, F m x))
      _ = 𝔼 x, ∑ m, F m x ^ 2 := (expect_sum_comm _ _ _).symm
      _ = ∑ i, u i ^ 2 := by simp [F, sum_sq_vecMul_fnMat (hf _)]
  have hsum_vh : ∑ m, vh m ≤ ∑ j, v j ^ 2 :=
    calc ∑ m, vh m
        ≤ ∑ m, 𝔼 y, H m y ^ 2 := sum_le_sum fun m _ =>
          sub_le_self _ (sq_nonneg (𝔼 y, H m y))
      _ = 𝔼 y, ∑ m, H m y ^ 2 := (expect_sum_comm _ _ _).symm
      _ = ∑ j, v j ^ 2 := by simp [H, sum_sq_mulVec_fnMat (hg _)]
  -- Apply expander mixing per coordinate `m` and Cauchy–Schwarz across `m : Fin w`.
  rw [bilinear_inwStepMat_sub_expectMat]
  calc |∑ m, (𝔼 x, F m x * G.walk (H m) x - (𝔼 x, F m x) * (𝔼 y, H m y))|
      ≤ ∑ m, |𝔼 x, F m x * G.walk (H m) x - (𝔼 x, F m x) * (𝔼 y, H m y)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ m, G.spectralExpansion * (Real.sqrt (vf m) * Real.sqrt (vh m)) :=
        sum_le_sum fun m _ => abs_expect_mul_walk_sub_le G (F m) (H m)
    _ = G.spectralExpansion * ∑ m, Real.sqrt (vf m) * Real.sqrt (vh m) := (mul_sum ..).symm
    _ ≤ G.spectralExpansion * (Real.sqrt (∑ m, vf m) * Real.sqrt (∑ m, vh m)) :=
        mul_le_mul_of_nonneg_left
          (Real.sum_sqrt_mul_sqrt_le univ (fun m => variance_nonneg_local (F m))
            (fun m => variance_nonneg_local (H m))) G.spectralExpansion_nonneg
    _ ≤ G.spectralExpansion * (Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2)) := by
        have hlam := G.spectralExpansion_nonneg
        gcongr
    _ = G.spectralExpansion * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2) := by ring

/-- **Inductive permutation error recursion on `1^⊥`**: if the left and right ideal transition
matrices `U₁, U₂` contract `1^⊥` by at most `α`, and the child generator averages differ from
`U₁, U₂` by at most `η` on `1^⊥`, then the expander-coupled composition differs from `U₁ U₂` by at
most `G.spectralExpansion + 2 * α * η + η ^ 2`. -/
theorem bilinearBound_inwStepMat_sub_target_perm [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (f g : V → Fin w → Fin w)
    (hf : ∀ v, Function.Bijective (f v)) (hg : ∀ v, Function.Bijective (g v))
    (U₁ U₂ : Fin w → Fin w → ℝ) (hU₁ : IsDoublyStochastic U₁)
    {α η : ℝ} (hα : 0 ≤ α) (hη : 0 ≤ η)
    (hU₁_bd : BilinearBoundOnZeroSum U₁ α) (hU₂_bd : BilinearBoundOnZeroSum U₂ α)
    (hE₁ : BilinearBoundOnZeroSum (matSub (expectMat (fun v => fnMat (f v))) U₁) η)
    (hE₂ : BilinearBoundOnZeroSum (matSub (expectMat (fun v => fnMat (g v))) U₂) η) :
    BilinearBoundOnZeroSum
      (matSub (inwStepMat G (fun v => fnMat (f v)) (fun v => fnMat (g v))) (matMul U₁ U₂))
      (G.spectralExpansion + 2 * α * η + η ^ 2) := by
  set M := inwStepMat G (fun v => fnMat (f v)) (fun v => fnMat (g v))
  set P₁ := expectMat (fun v => fnMat (f v))
  set P₂ := expectMat (fun v => fnMat (g v))
  set E₁ := matSub P₁ U₁
  set E₂ := matSub P₂ U₂
  -- Establish `1^⊥`-invariance and submultiplicative bounds on the four telescoping terms.
  have hP₁ : IsDoublyStochastic P₁ :=
    isDoublyStochastic_expectMat (fun v => isDoublyStochastic_fnMat (hf v))
  have hpresE₁ : PreservesLeftZeroSum E₁ :=
    preservesLeftZeroSum_matSub (preservesLeftZeroSum_of_isDoublyStochastic hP₁)
      (preservesLeftZeroSum_of_isDoublyStochastic hU₁)
  have hpresU₁ : PreservesLeftZeroSum U₁ := preservesLeftZeroSum_of_isDoublyStochastic hU₁
  have hmix : BilinearBoundOnZeroSum (matSub M (matMul P₁ P₂)) G.spectralExpansion :=
    bilinearBound_inwStepMat_sub_expectMat_perm G f g hf hg
  have hE₁E₂ : BilinearBoundOnZeroSum (matMul E₁ E₂) (η * η) :=
    bilinearBoundOnZeroSum_matMul hη hη hpresE₁ hE₁ hE₂
  have hE₁U₂ : BilinearBoundOnZeroSum (matMul E₁ U₂) (η * α) :=
    bilinearBoundOnZeroSum_matMul hη hα hpresE₁ hE₁ hU₂_bd
  have hU₁E₂ : BilinearBoundOnZeroSum (matMul U₁ E₂) (α * η) :=
    bilinearBoundOnZeroSum_matMul hα hη hpresU₁ hU₁_bd hE₂
  -- Decompose `M - U₁ U₂ = (M - P₁ P₂) + E₁ E₂ + E₁ U₂ + U₁ E₂`.
  have hdecomp : matSub M (matMul U₁ U₂) = fun i j =>
      (matSub M (matMul P₁ P₂) i j + matMul E₁ E₂ i j) +
      (matMul E₁ U₂ i j + matMul U₁ E₂ i j) := by
    funext i j
    simp only [matSub, matMul, E₁, E₂]
    have hsum : ∑ m, P₁ i m * P₂ m j - ∑ m, U₁ i m * U₂ m j =
        ∑ m, (P₁ i m - U₁ i m) * (P₂ m j - U₂ m j) +
        (∑ m, (P₁ i m - U₁ i m) * U₂ m j + ∑ m, U₁ i m * (P₂ m j - U₂ m j)) := by
      sum_ring
    linarith
  have hcomb := bilinearBoundOnZeroSum_add
    (bilinearBoundOnZeroSum_add hmix hE₁E₂)
    (bilinearBoundOnZeroSum_add hE₁U₂ hU₁E₂)
  rw [hdecomp]
  refine bilinearBoundOnZeroSum_mono ?_ hcomb
  ring_nf
  exact le_rfl

end ExpanderComposition

end Cslib.Crypto.PRG.INW
