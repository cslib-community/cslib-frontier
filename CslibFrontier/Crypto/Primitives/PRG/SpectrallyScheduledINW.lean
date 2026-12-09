/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Computability.BranchingProgram.Regular
public import CslibFrontier.Crypto.Primitives.PRG.INW
public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
public import CslibFrontier.Foundations.Combinatorics.Expander.Lazy
public import CslibFrontier.Foundations.Combinatorics.Expander.Power
public import CslibFrontier.Foundations.Combinatorics.Expander.Reindex
public import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Sampling
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.List.FoldlIdx
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectrally-scheduled INW generator for mixing permutation ROBPs and regular transpose blowup

This module establishes an unconditional `O(log n)`-seed Impagliazzo–Nisan–Wigderson (INW)
pseudorandom generator (`Cslib.Crypto.PRG.INW.Tower`) for arbitrary-width (`w ≤ n`) spectrally
mixing permutation read-once branching programs (`ReadOnceProgram.IsPermutation`), together with
an exact `w / 2` transpose-energy obstruction separating regular non-permutation ROBPs from
permutation ROBPs:

1. **Permutation expander-mixing composition (without a `√w` factor):**
   For any `D`-regular rotation map `G : RotationMap V D` and any two families of bijective state
   transitions on `Fin w`, the single-step INW composition error on the mean-zero subspace `1^⊥`
   satisfies `BilinearBoundOnZeroSum (M_INW - M_ind) G.spectralExpansion`
   (`bilinearBound_inwStepMat_sub_expectMat_perm`), eliminating the `√w` factor of general-ROBP
   INW analysis (`Cslib.Crypto.PRG.INW.l1_inwStep_sub_le`). Combining with triangle inequality and
   submultiplicativity on `1^⊥` gives the quadratic error recursion `λ + 2 α η + η ^ 2`
   (`bilinearBound_inwStepMat_sub_target_perm`).

2. **Doubly-exponential spectrally-scheduled INW (`SS-INW`):**
   On a `k`-level tower `T : INW.Tower X k V` whose level-`d` (depth from root) expander satisfies
   `λ_d ≤ (1 / 9) * N ^ (-(2 ^ (-(d + 1))))` (`HasDoublyExpSchedule`), every permutation
   `ReadOnceProgram (2 ^ k) (Fin w) X` whose per-step uniform transition matrix contracts `1^⊥` by
   at most `1 / 8` is fooled within spectral error `1 / (3 √N)` on `1^⊥` and acceptance-probability
   error `√w / (6 √N)` (`abs_dens_eval_blocks_sub_le_of_isStepMixing`), hence `≤ 1 / 6` for every
   width `w ≤ N` (`abs_dens_eval_blocks_sub_le_one_sixth_of_isStepMixing`). Regrouping via
   `ReadOnceProgram.blocks` yields the same bound for every `b`-block `(1 / 8)`-mixing binary
   permutation ROBP `ReadOnceProgram (2 ^ k * b) (Fin w) Bool`
   (`abs_dens_eval_blocksEquiv_sub_le_one_sixth_of_isBlockMixing`).

3. **Unconditional `O(log n)`-seed instantiation via powered lazy shear-translation expanders:**
   Instantiating each level of `INW.Tower` with powers of `(shearTranslation M).lazy`
   (`CslibFrontier/Foundations/Combinatorics/Expander/ShearTranslation.lean`, whose spectral
   expansion is unconditionally at most `1 - 1 / 8192` and whose degree is `16 = 2 ^ 4`, keeping
   every vertex count an even power of two) constructs an explicit tower `explicitMixingTower`
   with `T.seedBits ≤ 2 * a + 32768 * (L + 5 * R)` (`seedBits_explicitMixingTower_le`) that
   unconditionally `(1 / 6)`-fools all arbitrary-width (`w ≤ n`) `(2 * a)`-block `(1 / 8)`-mixing
   permutation ROBPs using `O(log n)` seed bits
   (`explicitMixingTower_logSeed_fools_mixingPermROBP`).

4. **Exact `w / 2` regular non-permutation transpose-energy blowup:**
   Every regular ROBP (`ReadOnceProgram.IsRegular`) preserves forward `ℓ²` energy in expectation
   (`expect_normSq_fnMat_mulVec_of_isRegular`). In contrast, the `(k - 1)`-step binary shift
   register on `w = 2 ^ k` states (`shiftRegisterROBP k`, `k ≥ 2`) is regular
   (`shiftRegisterROBP_isRegular`), yet for the unit mean-zero vector `u s = (-1)^s / √(2 ^ k)`,
   every input `z : BitString (k - 1)` satisfies `‖M(z)ᵀ u‖₂² = 2 ^ k / 2`
   (`shiftRegisterROBP_transpose_energy_eq`), obstructing direct extension of the permutation
   spectral-composition lemma to regular non-permutation ROBPs.

## Main definitions

* `Cslib.Crypto.PRG.INW.IsDoublyStochastic`, `Cslib.Crypto.PRG.INW.BilinearBoundOnZeroSum`:
  doubly-stochastic transition matrices and operator-norm bounds on `1^⊥`.
* `Cslib.Crypto.PRG.INW.fnMat`, `Cslib.Crypto.PRG.INW.inwStepMat`,
  `Cslib.Crypto.PRG.INW.expectMat`, `Cslib.Crypto.PRG.INW.stepAvgMat`,
  `Cslib.Crypto.PRG.INW.uniBitMat`.
* `Cslib.Crypto.PRG.INW.IsBlockMixing`, `Cslib.Crypto.PRG.INW.IsBlockMixingPermTest`:
  `b`-block `ρ`-spectral-mixing predicate and adversary class for binary permutation ROBPs.
* `Cslib.Crypto.PRG.INW.HasDoublyExpSchedule`: doubly-exponential spectral schedule on `INW.Tower`.
* `Cslib.Crypto.PRG.INW.Tower.bitGenerator`: `Cslib.Crypto.PRG.Generator` concatenating `2 ^ k`
  blocks of length `b`.
* `Cslib.Crypto.PRG.INW.explicitMixingTower`: unconditional powered lazy shear-translation tower.
* `Cslib.Crypto.PRG.INW.shiftRegisterROBP`: regular non-permutation binary shift-register ROBP.

## Main results

* `Cslib.Crypto.PRG.INW.bilinearBound_inwStepMat_sub_expectMat_perm`,
  `Cslib.Crypto.PRG.INW.bilinearBound_inwStepMat_sub_target_perm`: width-free permutation
  expander-mixing composition and quadratic error recursion on `1^⊥`.
* `Cslib.Crypto.PRG.INW.abs_dens_eval_blocks_sub_le_of_isStepMixing`,
  `Cslib.Crypto.PRG.INW.abs_dens_eval_blocksEquiv_sub_le_one_sixth_of_isBlockMixing`,
  `Cslib.Crypto.PRG.INW.secure_bitGenerator_of_isBlockMixing`:
  doubly-exponential INW fooling and `Generator.Secure` bounds for arbitrary-width mixing
  permutation ROBPs.
* `Cslib.Crypto.PRG.INW.seedBits_explicitMixingTower_le`,
  `Cslib.Crypto.PRG.INW.explicitMixingTower_logSeed_fools_mixingPermROBP`,
  `Cslib.Crypto.PRG.INW.secure_explicitMixingTower`: explicit unconditional `O(log n)`-seed INW
  tower fooling arbitrary-width mixing permutation ROBPs.
* `Cslib.Crypto.PRG.INW.expect_normSq_fnMat_mulVec_of_isRegular`,
  `Cslib.Crypto.PRG.INW.shiftRegisterROBP_isRegular`,
  `Cslib.Crypto.PRG.INW.shiftRegisterROBP_transpose_energy_eq`: exact `w / 2` regular
  non-permutation transpose-energy blowup.

## References

* [R. Impagliazzo, N. Nisan, A. Wigderson, *Pseudorandomness for network
  algorithms*][ImpagliazzoNisanWigderson1994]
* [M. Braverman, A. Rao, R. Raz, A. Yehudayoff, *Pseudorandom Generators for Regular Branching
  Programs*][BRRY2014]
* [M. Koucký, P. Nimbhorkar, P. Pudlák, *Pseudorandom Generators for Group Products*][KNP2011]
-/

@[expose] public section

namespace Cslib.Crypto.PRG.INW

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.RotationMap Finset
open scoped BigOperators NNReal

/-! ### Section 1: Doubly-stochastic matrices and operator norm on `1^⊥` -/

/-- A real `w × w` matrix (represented as a function `Fin w → Fin w → ℝ`) is doubly stochastic
if all entries are nonnegative and every row and column sums to `1`. -/
def IsDoublyStochastic {w : ℕ} (M : Fin w → Fin w → ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = 1) ∧ (∀ j, ∑ i, M i j = 1)

/-- Matrix multiplication on `Fin w → Fin w → ℝ`. -/
def matMul {w : ℕ} (A B : Fin w → Fin w → ℝ) : Fin w → Fin w → ℝ :=
  fun i j => ∑ m, A i m * B m j

/-- Entrywise matrix subtraction on `Fin w → Fin w → ℝ`. -/
def matSub {w : ℕ} (A B : Fin w → Fin w → ℝ) : Fin w → Fin w → ℝ :=
  fun i j => A i j - B i j

/-- Operator-norm bound `‖M|_{1^⊥}‖_{2→2} ≤ c` expressed directly via the bilinear form on
mean-zero vectors `u, v ∈ 1^⊥`. -/
def BilinearBoundOnZeroSum {w : ℕ} (M : Fin w → Fin w → ℝ) (c : ℝ) : Prop :=
  ∀ u v : Fin w → ℝ, (∑ i, u i = 0) → (∑ j, v j = 0) →
    |∑ i, ∑ j, u i * M i j * v j| ≤ c * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2)

/-- Predicate stating that left-multiplication `u ↦ uᵀ M` preserves mean-zero vectors. -/
def PreservesLeftZeroSum {w : ℕ} (M : Fin w → Fin w → ℝ) : Prop :=
  ∀ u : Fin w → ℝ, (∑ i, u i = 0) → ∑ j, (∑ i, u i * M i j) = 0

/-- The indicator transition matrix of a state map `h : Fin w → Fin w`. -/
def fnMat {w : ℕ} (h : Fin w → Fin w) : Fin w → Fin w → ℝ :=
  fun i j => if h i = j then 1 else 0

theorem isDoublyStochastic_fnMat {w : ℕ} {h : Fin w → Fin w} (hh : Function.Bijective h) :
    IsDoublyStochastic (fnMat h) := by
  refine ⟨fun i j => by dsimp only [fnMat]; split_ifs <;> norm_num, fun i => ?_, fun j => ?_⟩
  · simp [fnMat]
  · obtain ⟨i₀, hi₀⟩ := hh.2 j
    rw [Finset.sum_eq_single i₀]
    · simp [fnMat, hi₀]
    · intro i _ hi
      have hne : h i ≠ j := fun heq => hi (hh.1 (heq.trans hi₀.symm))
      simp [fnMat, hne]
    · intro hmem; exact absurd (mem_univ i₀) hmem

theorem isDoublyStochastic_matMul {w : ℕ} {A B : Fin w → Fin w → ℝ}
    (hA : IsDoublyStochastic A) (hB : IsDoublyStochastic B) :
    IsDoublyStochastic (matMul A B) := by
  refine ⟨fun i j => sum_nonneg fun m _ => mul_nonneg (hA.1 i m) (hB.1 m j), fun i => ?_,
    fun j => ?_⟩
  · simp only [matMul]
    rw [sum_comm]
    simp only [← mul_sum, hB.2.1, mul_one, hA.2.1]
  · simp only [matMul]
    rw [sum_comm]
    simp only [← sum_mul, hA.2.2, one_mul, hB.2.2]

theorem preservesLeftZeroSum_of_isDoublyStochastic {w : ℕ} {M : Fin w → Fin w → ℝ}
    (hM : IsDoublyStochastic M) : PreservesLeftZeroSum M := by
  intro u hu
  rw [sum_comm]
  simp only [← mul_sum, hM.2.1, mul_one, hu]

theorem preservesLeftZeroSum_matSub {w : ℕ} {A B : Fin w → Fin w → ℝ}
    (hA : PreservesLeftZeroSum A) (hB : PreservesLeftZeroSum B) :
    PreservesLeftZeroSum (matSub A B) := by
  intro u hu
  have hrew : ∑ j, ∑ i, u i * matSub A B i j =
      (∑ j, ∑ i, u i * A i j) - (∑ j, ∑ i, u i * B i j) := by
    simp only [matSub, mul_sub, sum_sub_distrib]
  rw [hrew, hA u hu, hB u hu, sub_self]

theorem bilinearBoundOnZeroSum_mono {w : ℕ} {M : Fin w → Fin w → ℝ} {c₁ c₂ : ℝ}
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

theorem bilinearBoundOnZeroSum_zero {w : ℕ} :
    BilinearBoundOnZeroSum (fun (_ _ : Fin w) => (0 : ℝ)) 0 := by
  intro u v _ _
  simp

theorem bilinearBoundOnZeroSum_add {w : ℕ} {A B : Fin w → Fin w → ℝ} {c₁ c₂ : ℝ}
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

theorem sqrt_sum_vecMul_sq_le_of_bilinearBound {w : ℕ} {M : Fin w → Fin w → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hpres : PreservesLeftZeroSum M) (hM : BilinearBoundOnZeroSum M c)
    {u : Fin w → ℝ} (hu : ∑ i, u i = 0) :
    Real.sqrt (∑ j, (∑ i, u i * M i j) ^ 2) ≤ c * Real.sqrt (∑ i, u i ^ 2) := by
  let y : Fin w → ℝ := fun j => ∑ i, u i * M i j
  have hy0 : ∑ j, y j = 0 := hpres u hu
  have hnn : 0 ≤ ∑ j, y j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have hform : ∑ j, y j ^ 2 = ∑ i, ∑ j, u i * M i j * y j := by
    calc ∑ j, y j ^ 2 = ∑ j, (∑ i, u i * M i j) * y j :=
          sum_congr rfl fun j _ => sq (y j)
      _ = ∑ j, ∑ i, u i * M i j * y j := sum_congr rfl fun j _ => sum_mul ..
      _ = ∑ i, ∑ j, u i * M i j * y j := sum_comm
  have hle : ∑ j, y j ^ 2 ≤ c * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, y j ^ 2) := by
    calc ∑ j, y j ^ 2 = ∑ i, ∑ j, u i * M i j * y j := hform
      _ ≤ |∑ i, ∑ j, u i * M i j * y j| := le_abs_self _
      _ ≤ c * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, y j ^ 2) := hM u y hu hy0
  by_cases hzero : Real.sqrt (∑ j, y j ^ 2) = 0
  · rw [hzero]; positivity
  · have hpos : 0 < Real.sqrt (∑ j, y j ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    have hsq : Real.sqrt (∑ j, y j ^ 2) * Real.sqrt (∑ j, y j ^ 2) ≤
        (c * Real.sqrt (∑ i, u i ^ 2)) * Real.sqrt (∑ j, y j ^ 2) := by
      rwa [Real.mul_self_sqrt hnn]
    exact le_of_mul_le_mul_right hsq hpos

/-- Submultiplicativity of `BilinearBoundOnZeroSum` on `1^⊥`. -/
theorem bilinearBoundOnZeroSum_matMul {w : ℕ} {A B : Fin w → Fin w → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hpres : PreservesLeftZeroSum A)
    (hA : BilinearBoundOnZeroSum A c₁) (hB : BilinearBoundOnZeroSum B c₂) :
    BilinearBoundOnZeroSum (matMul A B) (c₁ * c₂) := by
  intro u v hu hv
  let y : Fin w → ℝ := fun m => ∑ i, u i * A i m
  have hy0 : ∑ m, y m = 0 := hpres u hu
  have hrew : ∑ i, ∑ j, u i * matMul A B i j * v j = ∑ m, ∑ j, y m * B m j * v j := by
    calc ∑ i, ∑ j, u i * (∑ m, A i m * B m j) * v j
        = ∑ i, ∑ j, ∑ m, u i * A i m * B m j * v j :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
            rw [mul_sum, sum_mul]
            exact sum_congr rfl fun m _ => by ring
      _ = ∑ m, ∑ i, ∑ j, u i * A i m * B m j * v j := by
          calc _ = ∑ i, ∑ m, ∑ j, u i * A i m * B m j * v j :=
                sum_congr rfl fun _ _ => sum_comm
            _ = _ := sum_comm
      _ = ∑ m, ∑ j, ∑ i, u i * A i m * B m j * v j := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ m, ∑ j, (∑ i, u i * A i m) * B m j * v j :=
          sum_congr rfl fun m _ => sum_congr rfl fun j _ => by
            rw [sum_mul, sum_mul]
  rw [hrew]
  have h1 := hB y v hy0 hv
  have h2 := sqrt_sum_vecMul_sq_le_of_bilinearBound hc₁ hpres hA hu
  have hv_nn : 0 ≤ Real.sqrt (∑ j, v j ^ 2) := Real.sqrt_nonneg _
  calc |∑ m, ∑ j, y m * B m j * v j|
      ≤ c₂ * Real.sqrt (∑ m, y m ^ 2) * Real.sqrt (∑ j, v j ^ 2) := h1
    _ ≤ c₂ * (c₁ * Real.sqrt (∑ i, u i ^ 2)) * Real.sqrt (∑ j, v j ^ 2) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc₂) hv_nn
    _ = (c₁ * c₂) * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2) := by ring

/-- Spectral-to-fooling conversion: for two doubly-stochastic matrices `M₁, M₂` whose difference
has `1^⊥`-operator norm at most `c`, any start state `s₀` and accepting predicate `acc` have
acceptance probabilities differing by at most `(√w / 2) * c`. -/
theorem abs_acceptProb_sub_le_of_bilinearBound {w : ℕ} {M₁ M₂ : Fin w → Fin w → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hM₁ : IsDoublyStochastic M₁) (hM₂ : IsDoublyStochastic M₂)
    (hbound : BilinearBoundOnZeroSum (matSub M₁ M₂) c) (s₀ : Fin w) (acc : Fin w → Bool) :
    |∑ j, (M₁ s₀ j - M₂ s₀ j) * (if acc j = true then (1 : ℝ) else 0)| ≤
      Real.sqrt w / 2 * c := by
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (Fin.pos s₀)
  have hw_ne : (w : ℝ) ≠ 0 := ne_of_gt hw_pos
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
  have hrow (i : Fin w) : ∑ j, matSub M₁ M₂ i j = 0 := by
    simp only [matSub, sum_sub_distrib, hM₁.2.1, hM₂.2.1, sub_self]
  have hcol (j : Fin w) : ∑ i, matSub M₁ M₂ i j = 0 := by
    simp only [matSub, sum_sub_distrib, hM₁.2.2, hM₂.2.2, sub_self]
  have hform : ∑ i, ∑ j, u i * matSub M₁ M₂ i j * v j =
      ∑ j, (M₁ s₀ j - M₂ s₀ j) * (if acc j = true then (1 : ℝ) else 0) := by
    have h1 : ∀ i, ∑ j, matSub M₁ M₂ i j * v j =
        ∑ j, matSub M₁ M₂ i j * (if acc j = true then (1 : ℝ) else 0) := fun i => by
      simp only [v, mul_sub, sum_sub_distrib, ← sum_mul, hrow i, zero_mul, sub_zero]
    calc ∑ i, ∑ j, u i * matSub M₁ M₂ i j * v j
        = ∑ i, u i * ∑ j, matSub M₁ M₂ i j * v j :=
          sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = ∑ i, u i * ∑ j, matSub M₁ M₂ i j * (if acc j = true then (1 : ℝ) else 0) :=
          sum_congr rfl fun i _ => by rw [h1 i]
      _ = ∑ j, (∑ i, u i * matSub M₁ M₂ i j) * (if acc j = true then (1 : ℝ) else 0) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_mul]
          exact sum_congr rfl fun i _ => by ring
      _ = ∑ j, (M₁ s₀ j - M₂ s₀ j) * (if acc j = true then (1 : ℝ) else 0) := by
          refine sum_congr rfl fun j _ => ?_
          congr 1
          simp only [u, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq',
            mem_univ, ite_true, ← mul_sum, hcol j, mul_zero, sub_zero]
          rfl
  have hu_sq : ∑ i, u i ^ 2 ≤ 1 := by
    have heq : ∑ i, u i ^ 2 = 1 - 1 / w := by
      have hterm : ∀ i, u i ^ 2 = (if i = s₀ then (1 : ℝ) else 0) -
          2 * (1 / w) * (if i = s₀ then (1 : ℝ) else 0) + (1 / w) ^ 2 := fun i => by
        dsimp only [u]; split_ifs <;> ring
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ,
        ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    rw [heq]
    have : 0 ≤ (1 : ℝ) / w := by positivity
    linarith
  have hv_sq : ∑ j, v j ^ 2 ≤ (w : ℝ) / 4 := by
    have heq : ∑ j, v j ^ 2 = a - a ^ 2 / w := by
      have hterm : ∀ j, v j ^ 2 = (if acc j = true then (1 : ℝ) else 0) -
          2 * (a / w) * (if acc j = true then (1 : ℝ) else 0) + (a / w) ^ 2 := fun j => by
        dsimp only [v]; split_ifs <;> ring
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_boole, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [a]
      field_simp
      ring
    rw [heq]
    have hquad : (a - (w : ℝ) / 2) ^ 2 ≥ 0 := sq_nonneg _
    rw [sub_le_iff_le_add]
    have hmul : a * w ≤ (w : ℝ) / 4 * w + a ^ 2 := by nlinarith
    have hdiv := (div_le_div_iff_of_pos_right hw_pos).mpr hmul
    rw [mul_div_cancel_right₀ _ hw_ne, add_div, mul_div_cancel_right₀ _ hw_ne] at hdiv
    exact hdiv
  have hmain := hbound u v hu0 hv0
  rw [hform] at hmain
  have hsu : Real.sqrt (∑ i, u i ^ 2) ≤ 1 := by
    calc Real.sqrt (∑ i, u i ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hu_sq
      _ = 1 := Real.sqrt_one
  have hsv : Real.sqrt (∑ j, v j ^ 2) ≤ Real.sqrt w / 2 := by
    calc Real.sqrt (∑ j, v j ^ 2) ≤ Real.sqrt ((w : ℝ) / 4) := Real.sqrt_le_sqrt hv_sq
      _ = Real.sqrt w / 2 := by
        rw [Real.sqrt_div (Nat.cast_nonneg w), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  calc |∑ j, (M₁ s₀ j - M₂ s₀ j) * (if acc j = true then (1 : ℝ) else 0)|
      ≤ c * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2) := hmain
    _ ≤ c * 1 * (Real.sqrt w / 2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsu hc) hsv (Real.sqrt_nonneg _) (by positivity)
    _ = Real.sqrt w / 2 * c := by ring

/-! ### Section 2: Width-free permutation expander-mixing composition -/

/-- Expander-coupled single-step composition of two transition-matrix families along `G`. -/
noncomputable def inwStepMat {V D : Type*} [Fintype V] [Fintype D] {w : ℕ}
    (G : RotationMap V D) (A B : V → Fin w → Fin w → ℝ) : Fin w → Fin w → ℝ :=
  fun i j => 𝔼 v, 𝔼 d, ∑ m, A v i m * B (G.neighbor v d) m j

/-- Uniform average of a family of transition matrices over `V`. -/
noncomputable def expectMat {V : Type*} [Fintype V] {w : ℕ}
    (A : V → Fin w → Fin w → ℝ) : Fin w → Fin w → ℝ :=
  fun i j => 𝔼 v, A v i j

theorem isDoublyStochastic_expectMat {V : Type*} [Fintype V] [Nonempty V] {w : ℕ}
    {A : V → Fin w → Fin w → ℝ} (hA : ∀ v, IsDoublyStochastic (A v)) :
    IsDoublyStochastic (expectMat A) := by
  refine ⟨fun i j => expect_nonneg fun v _ => (hA v).1 i j, fun i => ?_, fun j => ?_⟩
  · simp only [expectMat, ← expect_sum_comm, (hA _).2.1, Fintype.expect_const]
  · simp only [expectMat, ← expect_sum_comm, (hA _).2.2, Fintype.expect_const]

theorem isDoublyStochastic_inwStepMat {V D : Type*} [Fintype V] [Nonempty V] [Fintype D]
    [Nonempty D] {w : ℕ} (G : RotationMap V D) {A B : V → Fin w → Fin w → ℝ}
    (hA : ∀ v, IsDoublyStochastic (A v)) (hB : ∀ v, IsDoublyStochastic (B v)) :
    IsDoublyStochastic (inwStepMat G A B) := by
  refine ⟨fun i j => expect_nonneg fun v _ => expect_nonneg fun d _ =>
      sum_nonneg fun m _ => mul_nonneg ((hA v).1 i m) ((hB _).1 m j), fun i => ?_, fun j => ?_⟩
  · simp only [inwStepMat, ← expect_sum_comm]
    have hin (v : V) (d : D) : ∑ j, ∑ m, A v i m * B (G.neighbor v d) m j = 1 := by
      rw [sum_comm]
      simp only [← mul_sum, (hB _).2.1, mul_one, (hA v).2.1]
    simp [hin]
  · simp only [inwStepMat, ← expect_sum_comm]
    have hin (v : V) (d : D) : ∑ i, ∑ m, A v i m * B (G.neighbor v d) m j = 1 := by
      rw [sum_comm]
      simp only [← sum_mul, (hA v).2.2, one_mul, (hB _).2.2]
    simp [hin]

private theorem variance_nonneg_local {V : Type*} [Fintype V] (h : V → ℝ) :
    0 ≤ 𝔼 v, h v ^ 2 - (𝔼 v, h v) ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hcs := expect_mul_sq_le_sq_mul_sq univ h (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Fintype.expect_const] at hcs
    linarith

/-- **Width-free single-step permutation expander-mixing bound**:
for any `D`-regular rotation map `G` on `V` and any two families of bijective state maps
`f, g : V → Fin w → Fin w`, the expander-coupled composition `inwStepMat G (fnMat ∘ f) (fnMat ∘ g)`
differs from the independent product `(expectMat (fnMat ∘ f)) * (expectMat (fnMat ∘ g))` by at
most `G.spectralExpansion` in `1^⊥`-operator norm (with zero `√w` factor). -/
theorem bilinearBound_inwStepMat_sub_expectMat_perm {V D : Type*} [Fintype V] [Fintype D]
    [Nonempty D] {w : ℕ} (G : RotationMap V D) (f g : V → Fin w → Fin w)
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
    have := G.spectralExpansion_nonneg
    positivity
  let A : V → Fin w → Fin w → ℝ := fun x => fnMat (f x)
  let B : V → Fin w → Fin w → ℝ := fun y => fnMat (g y)
  let F : Fin w → V → ℝ := fun m x => ∑ i, u i * A x i m
  let H : Fin w → V → ℝ := fun m y => ∑ j, B y m j * v j
  have hrewrite :
      (∑ i, ∑ j, u i * (inwStepMat G A B i j - matMul (expectMat A) (expectMat B) i j) * v j) =
        ∑ m, (𝔼 x, F m x * G.walk (H m) x - (𝔼 x, F m x) * (𝔼 y, H m y)) := by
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
              refine expect_congr rfl fun d _ => ?_
              rw [mul_sum, sum_mul]
              exact sum_congr rfl fun m _ => by ring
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
              refine expect_congr rfl fun d _ => ?_
              dsimp only [F, H]
              rw [sum_mul]
              exact sum_congr rfl fun i _ => mul_sum ..
          _ = 𝔼 d, ∑ m, ∑ i, ∑ j, u i * A x i m * (B (G.neighbor x d) m j * v j) :=
              (expect_sum_comm ..).symm
      rw [hL, hR]
    have h2 : (∑ i, ∑ j, u i * matMul (expectMat A) (expectMat B) i j * v j) =
        ∑ m, (𝔼 x, F m x) * (𝔼 y, H m y) := by
      have hL : (∑ i, ∑ j, u i * matMul (expectMat A) (expectMat B) i j * v j) =
          ∑ m, ∑ i, ∑ j, (𝔼 x, u i * A x i m) * (𝔼 y, B y m j * v j) := by
        calc (∑ i, ∑ j, u i * (∑ m, (𝔼 x, A x i m) * (𝔼 y, B y m j)) * v j)
            = ∑ i, ∑ j, ∑ m, (𝔼 x, u i * A x i m) * (𝔼 y, B y m j * v j) := by
              refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
              rw [mul_sum, sum_mul]
              refine sum_congr rfl fun m _ => ?_
              rw [← mul_expect, ← expect_mul]
              ring
          _ = ∑ i, ∑ m, ∑ j, (𝔼 x, u i * A x i m) * (𝔼 y, B y m j * v j) :=
              sum_congr rfl fun _ _ => sum_comm
          _ = ∑ m, ∑ i, ∑ j, (𝔼 x, u i * A x i m) * (𝔼 y, B y m j * v j) := sum_comm
      have hR : (∑ m, (𝔼 x, F m x) * (𝔼 y, H m y)) =
          ∑ m, ∑ i, ∑ j, (𝔼 x, u i * A x i m) * (𝔼 y, B y m j * v j) := by
        refine sum_congr rfl fun m _ => ?_
        dsimp only [F, H]
        rw [expect_sum_comm, expect_sum_comm, sum_mul]
        exact sum_congr rfl fun i _ => mul_sum ..
      rw [hL, hR]
    calc (∑ i, ∑ j, u i * (inwStepMat G A B i j - matMul (expectMat A) (expectMat B) i j) * v j)
        = (∑ i, ∑ j, u i * inwStepMat G A B i j * v j) -
          (∑ i, ∑ j, u i * matMul (expectMat A) (expectMat B) i j * v j) := by
            simp_rw [mul_sub, sub_mul, sum_sub_distrib]
      _ = (∑ m, 𝔼 x, F m x * G.walk (H m) x) - (∑ m, (𝔼 x, F m x) * (𝔼 y, H m y)) := by
            rw [h1, h2]
      _ = ∑ m, (𝔼 x, F m x * G.walk (H m) x - (𝔼 x, F m x) * (𝔼 y, H m y)) := by
            rw [sum_sub_distrib]
  have hF_norm (x : V) : ∑ m, F m x ^ 2 = ∑ i, u i ^ 2 := by
    let e := Equiv.ofBijective (f x) (hf x)
    have hval (m : Fin w) : F m x = u (e.symm m) := by
      dsimp only [F, A, fnMat]
      rw [Finset.sum_eq_single (e.symm m)]
      · have he : f x (e.symm m) = m := e.apply_symm_apply m
        simp [he]
      · intro i _ hi
        have hne : f x i ≠ m := fun h => hi (by
          have : e i = m := h
          simpa only [Equiv.symm_apply_apply] using congrArg e.symm this)
        simp [hne]
      · intro hmem; exact absurd (mem_univ _) hmem
    simp_rw [hval]
    exact Equiv.sum_comp e.symm (fun i => u i ^ 2)
  have hH_norm (y : V) : ∑ m, H m y ^ 2 = ∑ j, v j ^ 2 := by
    let e := Equiv.ofBijective (g y) (hg y)
    have hval (m : Fin w) : H m y = v (e m) := by
      dsimp only [H, B, fnMat]
      simp [e]
    simp_rw [hval]
    exact Equiv.sum_comp e (fun j => v j ^ 2)
  let vf : Fin w → ℝ := fun m => 𝔼 x, F m x ^ 2 - (𝔼 x, F m x) ^ 2
  let vh : Fin w → ℝ := fun m => 𝔼 y, H m y ^ 2 - (𝔼 y, H m y) ^ 2
  have hmix (m : Fin w) :
      |𝔼 x, F m x * G.walk (H m) x - (𝔼 x, F m x) * (𝔼 y, H m y)| ≤
        G.spectralExpansion * (Real.sqrt (vf m) * Real.sqrt (vh m)) := by
    have hsq := G.sq_expect_mul_walk_pow_sub_le 1 (F m) (H m)
    simp only [pow_one, mul_one] at hsq
    have hnn : 0 ≤ G.spectralExpansion * (Real.sqrt (vf m) * Real.sqrt (vh m)) := by
      have := G.spectralExpansion_nonneg; positivity
    refine abs_le_of_sq_le_sq ?_ hnn
    rw [mul_pow, mul_pow, Real.sq_sqrt (variance_nonneg_local (F m)),
      Real.sq_sqrt (variance_nonneg_local (H m)), ← mul_assoc]
    exact hsq
  have hsum_vf : ∑ m, vf m ≤ ∑ i, u i ^ 2 := by
    calc ∑ m, vf m ≤ ∑ m, 𝔼 x, F m x ^ 2 := sum_le_sum fun m _ => by
            dsimp only [vf]; linarith [sq_nonneg (𝔼 x, F m x)]
      _ = 𝔼 x, ∑ m, F m x ^ 2 := (expect_sum_comm _ _ _).symm
      _ = ∑ i, u i ^ 2 := by simp [hF_norm]
  have hsum_vh : ∑ m, vh m ≤ ∑ j, v j ^ 2 := by
    calc ∑ m, vh m ≤ ∑ m, 𝔼 y, H m y ^ 2 := sum_le_sum fun m _ => by
            dsimp only [vh]; linarith [sq_nonneg (𝔼 y, H m y)]
      _ = 𝔼 y, ∑ m, H m y ^ 2 := (expect_sum_comm _ _ _).symm
      _ = ∑ j, v j ^ 2 := by simp [hH_norm]
  change |∑ i, ∑ j, u i * (inwStepMat G A B i j - matMul (expectMat A) (expectMat B) i j) * v j| ≤ _
  rw [hrewrite]
  calc |∑ m, (𝔼 x, F m x * G.walk (H m) x - (𝔼 x, F m x) * (𝔼 y, H m y))|
      ≤ ∑ m, |𝔼 x, F m x * G.walk (H m) x - (𝔼 x, F m x) * (𝔼 y, H m y)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ m, G.spectralExpansion * (Real.sqrt (vf m) * Real.sqrt (vh m)) :=
        sum_le_sum fun m _ => hmix m
    _ = G.spectralExpansion * ∑ m, Real.sqrt (vf m) * Real.sqrt (vh m) := (mul_sum ..).symm
    _ ≤ G.spectralExpansion * (Real.sqrt (∑ m, vf m) * Real.sqrt (∑ m, vh m)) :=
        mul_le_mul_of_nonneg_left
          (Real.sum_sqrt_mul_sqrt_le univ (fun m => variance_nonneg_local (F m))
            (fun m => variance_nonneg_local (H m))) G.spectralExpansion_nonneg
    _ ≤ G.spectralExpansion * (Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2)) := by
        have := G.spectralExpansion_nonneg
        gcongr
    _ = G.spectralExpansion * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2) := by ring

/-- **Inductive permutation error recursion on `1^⊥`**: if the left and right ideal transition
matrices `U₁, U₂` contract `1^⊥` by at most `α`, and the child generator averages differ from
`U₁, U₂` by at most `η` on `1^⊥`, then the expander-coupled composition differs from `U₁ U₂` by at
most `G.spectralExpansion + 2 * α * η + η ^ 2`. -/
theorem bilinearBound_inwStepMat_sub_target_perm {V D : Type*} [Fintype V] [Nonempty V]
    [Fintype D] [Nonempty D] {w : ℕ} (G : RotationMap V D) (f g : V → Fin w → Fin w)
    (hf : ∀ v, Function.Bijective (f v)) (hg : ∀ v, Function.Bijective (g v))
    (U₁ U₂ : Fin w → Fin w → ℝ) (hU₁ : IsDoublyStochastic U₁) (_hU₂ : IsDoublyStochastic U₂)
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
  have hdecomp : matSub M (matMul U₁ U₂) = fun i j =>
      (matSub M (matMul P₁ P₂) i j + matMul E₁ E₂ i j) +
      (matMul E₁ U₂ i j + matMul U₁ E₂ i j) := by
    funext i j
    simp only [matSub, matMul, E₁, E₂]
    have hsum : ∑ m, P₁ i m * P₂ m j - ∑ m, U₁ i m * U₂ m j =
        ∑ m, (P₁ i m - U₁ i m) * (P₂ m j - U₂ m j) +
        (∑ m, (P₁ i m - U₁ i m) * U₂ m j + ∑ m, U₁ i m * (P₂ m j - U₂ m j)) := by
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun m _ => by ring
    linarith
  have hcomb := bilinearBoundOnZeroSum_add
    (bilinearBoundOnZeroSum_add hmix hE₁E₂)
    (bilinearBoundOnZeroSum_add hE₁U₂ hU₁E₂)
  rw [hdecomp]
  refine bilinearBoundOnZeroSum_mono ?_ hcomb
  ring_nf
  exact le_rfl

/-! ### Section 3: Doubly-exponential spectrally-scheduled INW (`SS-INW`) -/

/-- The doubly-exponential spectral schedule predicate at depth `d` from the root of an
`INW.Tower`: level `d` (counting `0` at the outermost step) requires expansion at most
`(1 / 9) * N ^ (-(2 ^ (-(d + 1))))`. -/
def HasDoublyExpSchedule (X : Type) (N : ℝ) : ℕ → {k : ℕ} → {V : Type} → Tower X k V → Prop
  | _, _, _, .base => True
  | d, _, _, @Tower.step _ _ _ _ _ _ _ prev G =>
      HasDoublyExpSchedule X N (d + 1) prev ∧
      G.spectralExpansion ≤ (1 / 9 : ℝ) * N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ))))

/-- Uniform transition matrix of `m` independent uniform letters from `X` starting at layer `t`. -/
noncomputable def uniSymMat {X : Type*} [Fintype X] {w : ℕ} (δ : ℕ → Fin w → X → Fin w)
    (t m : ℕ) : Fin w → Fin w → ℝ :=
  fun i j => 𝔼 u : Fin m → X, fnMat (fun s => (List.ofFn u).foldlIdx δ s t) i j

/-- Generator transition matrix of `T : Tower X k V` starting at layer `t`. -/
noncomputable def genSymMat {X : Type} {k : ℕ} {V : Type} [Fintype V] {w : ℕ}
    (T : Tower X k V) (δ : ℕ → Fin w → X → Fin w) (t : ℕ) : Fin w → Fin w → ℝ :=
  fun i j => 𝔼 v : V, fnMat (fun s => (List.ofFn (T.blocks v)).foldlIdx δ s t) i j

/-- Single-layer uniform transition matrix of `P : ReadOnceProgram L (Fin w) X` at layer `i`. -/
noncomputable def stepAvgMat {L w : ℕ} {X : Type*} [Fintype X]
    (P : ReadOnceProgram L (Fin w) X) (i : Fin L) : Fin w → Fin w → ℝ :=
  fun s s' => 𝔼 x : X, fnMat (fun u => P.step i u x) s s'

private theorem bijective_foldlIdx_of_bijective {X : Type*} {w : ℕ} {δ : ℕ → Fin w → X → Fin w}
    (hδ : ∀ t x, Function.Bijective (fun s => δ t s x)) :
    ∀ (l : List X) (t : ℕ), Function.Bijective (fun s => l.foldlIdx δ s t)
  | [], _ => Function.bijective_id
  | a :: l, t => by
    have h1 := bijective_foldlIdx_of_bijective hδ l (t + 1)
    have h2 := hδ t a
    simpa only [List.foldlIdx_cons, Function.comp_def] using h1.comp h2

private theorem bijective_stepAt_of_bijective {L w : ℕ} {X : Type*}
    {P : ReadOnceProgram L (Fin w) X}
    (hP : ∀ (i : Fin L) (x : X), Function.Bijective (fun s => P.step i s x))
    (t : ℕ) (x : X) : Function.Bijective (fun s => P.stepAt t s x) := by
  dsimp only [ReadOnceProgram.stepAt]
  split_ifs with ht
  · exact hP ⟨t, ht⟩ x
  · exact Function.bijective_id

private theorem fnMat_append {X : Type*} {w : ℕ} (δ : ℕ → Fin w → X → Fin w) (t : ℕ)
    (l₁ l₂ : List X) (s s'' : Fin w) :
    fnMat (fun u => (l₁ ++ l₂).foldlIdx δ u t) s s'' =
      ∑ m, fnMat (fun u => l₁.foldlIdx δ u t) s m *
        fnMat (fun u => l₂.foldlIdx δ u (t + l₁.length)) m s'' := by
  simp only [fnMat, List.foldlIdx_append]
  rw [Finset.sum_eq_single (l₁.foldlIdx δ s t)]
  · simp
  · intro m _ hm; simp [Ne.symm hm]
  · intro h; exact absurd (mem_univ _) h

private theorem uniSymMat_add {X : Type*} [Fintype X] {w : ℕ}
    (δ : ℕ → Fin w → X → Fin w) (t a b : ℕ) :
    uniSymMat δ t (a + b) = matMul (uniSymMat δ t a) (uniSymMat δ (t + a) b) := by
  funext s s''
  rw [uniSymMat, ← Fintype.expect_equiv (Fin.appendEquiv a b)
    (fun p => fnMat (fun u => (List.ofFn (Fin.append p.1 p.2)).foldlIdx δ u t) s s'') _
    (fun _ => rfl), Fintype.expect_prod_type]
  simp_rw [List.ofFn_fin_append, fnMat_append, List.length_ofFn, expect_sum_comm,
    ← mul_expect, ← expect_mul]
  rfl

private theorem isDoublyStochastic_uniSymMat {X : Type*} [Fintype X] [Nonempty X] {w : ℕ}
    {δ : ℕ → Fin w → X → Fin w} (hδ : ∀ t x, Function.Bijective (fun s => δ t s x))
    (t m : ℕ) : IsDoublyStochastic (uniSymMat δ t m) :=
  isDoublyStochastic_expectMat (fun u =>
    isDoublyStochastic_fnMat (bijective_foldlIdx_of_bijective hδ (List.ofFn u) t))

private theorem genSymMat_base {X : Type} [Fintype X] {w : ℕ}
    (δ : ℕ → Fin w → X → Fin w) (t : ℕ) :
    genSymMat (Tower.base : Tower X 0 X) δ t = uniSymMat δ t (2 ^ 0) := by
  funext s s'
  let e : X ≃ (Fin (2 ^ 0) → X) :=
    { toFun := fun x _ => x
      invFun := fun u => u ⟨0, Nat.one_pos⟩
      left_inv := fun _ => rfl
      right_inv := fun u => funext fun j => congrArg u (Fin.ext (Nat.lt_one_iff.1 j.isLt).symm) }
  rw [genSymMat, uniSymMat]
  refine Fintype.expect_equiv e _ _ fun x => ?_
  have hfn : (Tower.base : Tower X 0 X).blocks x = e x := by
    funext j; exact Tower.blocks_base x j
  rw [hfn]

private theorem uniSymMat_one_eq_stepAvgMat {L w : ℕ} {X : Type*} [Fintype X]
    (P : ReadOnceProgram L (Fin w) X) {t : ℕ} (ht : t < L) :
    uniSymMat P.stepAt t 1 = stepAvgMat P ⟨t, ht⟩ := by
  funext s s'
  let e : (Fin 1 → X) ≃ X :=
    { toFun := fun u => u 0
      invFun := fun x _ => x
      left_inv := fun u => funext fun j => congrArg u (Fin.eq_zero j).symm
      right_inv := fun _ => rfl }
  rw [uniSymMat, stepAvgMat]
  refine Fintype.expect_equiv e _ _ fun u => ?_
  have h1 : (List.ofFn u).foldlIdx P.stepAt s t = P.step ⟨t, ht⟩ s (u 0) := by
    simp [List.ofFn_succ, ReadOnceProgram.stepAt, ht]
  simp only [fnMat, h1]
  rfl

private theorem bilinearBound_uniSymMat_pow_two {L w : ℕ} {X : Type*} [Fintype X] [Nonempty X]
    (P : ReadOnceProgram L (Fin w) X)
    (hperm : ∀ (i : Fin L) (x : X), Function.Bijective (fun s => P.step i s x))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hmix : ∀ i : Fin L, BilinearBoundOnZeroSum (stepAvgMat P i) ρ) :
    ∀ (k t : ℕ), t + 2 ^ k ≤ L →
      BilinearBoundOnZeroSum (uniSymMat P.stepAt t (2 ^ k)) (ρ ^ (2 ^ k))
  | 0, t, ht => by
    simp only [pow_zero, pow_one]
    rw [uniSymMat_one_eq_stepAvgMat P (by omega)]
    exact hmix ⟨t, by omega⟩
  | k + 1, t, ht => by
    have hsplit : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    rw [hsplit] at ht
    have ht1 : t + 2 ^ k ≤ L := (Nat.add_le_add_left (Nat.le_add_right _ _) t).trans ht
    have ht2 : t + 2 ^ k + 2 ^ k ≤ L := by rwa [Nat.add_assoc]
    rw [hsplit, uniSymMat_add, pow_add]
    have hL := bilinearBound_uniSymMat_pow_two P hperm hρ hmix k t ht1
    have hR := bilinearBound_uniSymMat_pow_two P hperm hρ hmix k (t + 2 ^ k) ht2
    have hds := isDoublyStochastic_uniSymMat (bijective_stepAt_of_bijective hperm) t (2 ^ k)
    exact bilinearBoundOnZeroSum_matMul (pow_nonneg hρ _) (pow_nonneg hρ _)
      (preservesLeftZeroSum_of_isDoublyStochastic hds) hL hR

private theorem tower_nonempty_seed {X : Type} [Nonempty X] :
    {k : ℕ} → {V : Type} → Tower X k V → Nonempty V
  | _, _, .base => inferInstance
  | _, _, @Tower.step _ _ _ _ _ _ _ prev _ =>
      @instNonemptyProd _ _ (tower_nonempty_seed prev) inferInstance

/-- Key arithmetic step of the doubly-exponential schedule: for `r ≥ 1`, `N ≥ 1`, and
`N ^ (2 ^ (-(d + r + 2))) < 2`, we have `6 * (1 / 8) ^ (2 ^ r) ≤ N ^ (-(2 ^ (-(d + 2))))`. -/
private theorem doublyExp_cross_bound {N : ℝ} (hN : 1 ≤ N) {d r : ℕ} (hr : 1 ≤ r)
    (hsmall : N ^ ((2 : ℝ) ^ (-(d + r + 2 : ℤ))) < 2) :
    6 * ((1 / 8 : ℝ) ^ (2 ^ r)) ≤ N ^ (-((2 : ℝ) ^ (-(d + 2 : ℤ)))) := by
  have hNpos : 0 < N := by linarith
  have hexp : ((2 : ℝ) ^ (-(d + r + 2 : ℤ))) * (2 ^ r : ℕ) = (2 : ℝ) ^ (-(d + 2 : ℤ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) r,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    omega
  have hpow : N ^ ((2 : ℝ) ^ (-(d + 2 : ℤ))) < (2 : ℝ) ^ (2 ^ r) := by
    calc N ^ ((2 : ℝ) ^ (-(d + 2 : ℤ)))
        = N ^ (((2 : ℝ) ^ (-(d + r + 2 : ℤ))) * (2 ^ r : ℕ)) := by rw [hexp]
      _ = (N ^ ((2 : ℝ) ^ (-(d + r + 2 : ℤ)))) ^ (2 ^ r) := by
          rw [Real.rpow_mul hNpos.le, Real.rpow_natCast]
      _ < 2 ^ (2 ^ r) := by
          exact pow_lt_pow_left₀ hsmall (Real.rpow_nonneg hNpos.le _) (by positivity)
  have hinv : ((1 / 2 : ℝ) ^ (2 ^ r)) < N ^ (-((2 : ℝ) ^ (-(d + 2 : ℤ)))) := by
    rw [Real.rpow_neg hNpos.le, one_div, inv_pow]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hNpos _) hpow
  have h2r : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have h4pow : (4 : ℝ) ^ 2 ≤ (4 : ℝ) ^ (2 ^ r) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) h2r
  have h6 : 6 * ((1 / 4 : ℝ) ^ (2 ^ r)) ≤ 1 := by
    rw [one_div, inv_pow]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (2 ^ r) := by positivity
    rw [mul_inv_le_iff₀ h4pos, one_mul]
    linarith [show (4 : ℝ) ^ 2 = 16 by norm_num]
  have hsplit : (1 / 8 : ℝ) ^ (2 ^ r) = (1 / 4 : ℝ) ^ (2 ^ r) * (1 / 2 : ℝ) ^ (2 ^ r) := by
    rw [← mul_pow]; norm_num
  rw [hsplit]
  calc 6 * ((1 / 4 : ℝ) ^ (2 ^ r) * (1 / 2 : ℝ) ^ (2 ^ r))
      = (6 * (1 / 4 : ℝ) ^ (2 ^ r)) * (1 / 2 : ℝ) ^ (2 ^ r) := by ring
    _ ≤ 1 * (1 / 2 : ℝ) ^ (2 ^ r) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = (1 / 2 : ℝ) ^ (2 ^ r) := one_mul _
    _ ≤ N ^ (-((2 : ℝ) ^ (-(d + 2 : ℤ)))) := hinv.le

/-- **Doubly-exponential `1^⊥`-spectral induction on `INW.Tower`**:
under `HasDoublyExpSchedule X N d T` with `N ^ (2 ^ (-(d + k + 1))) < 2`, every `(1 / 8)`-mixing
permutation program on `2 ^ k` symbols has `1^⊥`-operator error at most
`(1 / 3) * N ^ (-(2 ^ (-(d + 1))))` (and `0` at `k = 0`). -/
theorem bilinearBound_genSymMat_sub_uniSymMat_of_doublyExp {X : Type} [hFX₀ : Fintype X]
    [Nonempty X] {L w : ℕ} (P : ReadOnceProgram L (Fin w) X)
    (hperm : ∀ (i : Fin L) (x : X), Function.Bijective (fun s => P.step i s x))
    (hmix : ∀ i : Fin L, BilinearBoundOnZeroSum (stepAvgMat P i) (1 / 8))
    {N : ℝ} (hN : 1 ≤ N) :
    ∀ {k : ℕ} {V : Type} [Fintype V] (T : Tower X k V) (d t : ℕ),
      t + 2 ^ k ≤ L →
      N ^ ((2 : ℝ) ^ (-(d + k + 1 : ℤ))) < 2 →
      HasDoublyExpSchedule X N d T →
      BilinearBoundOnZeroSum (matSub (genSymMat T P.stepAt t) (uniSymMat P.stepAt t (2 ^ k)))
        (if k = 0 then 0 else (1 / 3 : ℝ) * N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ))))) := by
  intro k V hFV T
  revert hFV
  induction T with
  | base =>
    intro hFX d t _ _ _
    obtain rfl := Subsingleton.elim hFX hFX₀
    simp only [↓reduceIte, genSymMat_base]
    have hzero : matSub (uniSymMat P.stepAt t (2 ^ 0)) (uniSymMat P.stepAt t (2 ^ 0)) =
        fun _ _ => (0 : ℝ) := by
      funext i j; simp [matSub]
    rw [hzero]
    exact bilinearBoundOnZeroSum_zero
  | @step k V D hFV hFD hND prev G ih =>
    intro hFVD d t ht hsmall hsched
    obtain rfl := Subsingleton.elim hFVD (instFintypeProd V D)
    have hNV : Nonempty V := tower_nonempty_seed prev
    have hNpos : 0 < N := by linarith
    obtain ⟨hsched_prev, hG⟩ := hsched
    have hsmall_prev : N ^ ((2 : ℝ) ^ (-(((d + 1 : ℕ) : ℤ) + k + 1))) < 2 := by
      have hidx : -(((d + 1 : ℕ) : ℤ) + k + 1) = -((d : ℤ) + ((k + 1 : ℕ) : ℤ) + 1) := by
        push_cast; omega
      rw [hidx]
      exact hsmall
    have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    rw [h2k] at ht
    have ht1 : t + 2 ^ k ≤ L := (Nat.add_le_add_left (Nat.le_add_right _ _) t).trans ht
    have ht2 : t + 2 ^ k + 2 ^ k ≤ L := by rwa [Nat.add_assoc]
    let f : V → Fin w → Fin w := fun v s => (List.ofFn (prev.blocks v)).foldlIdx P.stepAt s t
    let g : V → Fin w → Fin w := fun v s =>
      (List.ofFn (prev.blocks v)).foldlIdx P.stepAt s (t + 2 ^ k)
    have hf : ∀ v, Function.Bijective (f v) := fun v =>
      bijective_foldlIdx_of_bijective (bijective_stepAt_of_bijective hperm) _ _
    have hg : ∀ v, Function.Bijective (g v) := fun v =>
      bijective_foldlIdx_of_bijective (bijective_stepAt_of_bijective hperm) _ _
    have hgen_eq : genSymMat (prev.step G) P.stepAt t =
        inwStepMat G (fun v => fnMat (f v)) (fun v => fnMat (g v)) := by
      funext s s''
      rw [genSymMat, inwStepMat, Fintype.expect_prod_type]
      refine expect_congr rfl fun v _ => expect_congr rfl fun i _ => ?_
      rw [Tower.ofFn_blocks_step, fnMat_append, List.length_ofFn]
    have huni_eq : uniSymMat P.stepAt t (2 ^ (k + 1)) =
        matMul (uniSymMat P.stepAt t (2 ^ k)) (uniSymMat P.stepAt (t + 2 ^ k) (2 ^ k)) := by
      rw [h2k, uniSymMat_add]
    have hU₁_ds := isDoublyStochastic_uniSymMat (bijective_stepAt_of_bijective hperm) t (2 ^ k)
    have hU₂_ds := isDoublyStochastic_uniSymMat (bijective_stepAt_of_bijective hperm)
      (t + 2 ^ k) (2 ^ k)
    have hU₁_bd := bilinearBound_uniSymMat_pow_two P hperm (by norm_num : (0 : ℝ) ≤ 1 / 8) hmix
      k t ht1
    have hU₂_bd := bilinearBound_uniSymMat_pow_two P hperm (by norm_num : (0 : ℝ) ≤ 1 / 8) hmix
      k (t + 2 ^ k) ht2
    have hE₁ := ih (d + 1) t ht1 hsmall_prev hsched_prev
    have hE₂ := ih (d + 1) (t + 2 ^ k) ht2 hsmall_prev hsched_prev
    have hη_nn : 0 ≤ if k = 0 then (0 : ℝ) else
        (1 / 3 : ℝ) * N ^ (-((2 : ℝ) ^ (-((d + 1) + 1 : ℤ)))) := by
      split_ifs <;> positivity
    have hrec := bilinearBound_inwStepMat_sub_target_perm G f g hf hg
      (uniSymMat P.stepAt t (2 ^ k)) (uniSymMat P.stepAt (t + 2 ^ k) (2 ^ k))
      hU₁_ds hU₂_ds (by positivity) hη_nn hU₁_bd hU₂_bd hE₁ hE₂
    rw [hgen_eq, huni_eq]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine bilinearBoundOnZeroSum_mono ?_ hrec
    set τ : ℝ := (1 / 3 : ℝ) * N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ))))
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      have hτpos : 0 ≤ N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ)))) := by positivity
      dsimp only [τ]
      linarith
    · simp only [hk0, ↓reduceIte]
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      set τ_prev : ℝ := (1 / 3 : ℝ) * N ^ (-((2 : ℝ) ^ (-((d + 1) + 1 : ℤ))))
      have hsq : τ_prev ^ 2 = (1 / 3 : ℝ) * τ := by
        dsimp only [τ_prev, τ]
        rw [mul_pow, ← Real.rpow_natCast (N ^ _) 2, ← Real.rpow_mul hNpos.le]
        have hexp : -((2 : ℝ) ^ (-((d + 1) + 1 : ℤ))) * (2 : ℕ) = -((2 : ℝ) ^ (-(d + 1 : ℤ))) := by
          rw [Nat.cast_ofNat, neg_mul, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have hz : -((d + 1 : ℤ) + 1) + 1 = -((d : ℤ) + 1) := by omega
          rw [hz]
        rw [hexp]
        ring
      have hratio : τ_prev * N ^ (-((2 : ℝ) ^ (-(d + 2 : ℤ)))) = τ := by
        dsimp only [τ_prev, τ]
        rw [mul_assoc, ← Real.rpow_add hNpos]
        have hexp : -((2 : ℝ) ^ (-((d + 1) + 1 : ℤ))) + -((2 : ℝ) ^ (-(d + 2 : ℤ))) =
            -((2 : ℝ) ^ (-(d + 1 : ℤ))) := by
          have heq1 : (-((d + 1) + 1 : ℤ)) = -(d + 2 : ℤ) := by omega
          rw [heq1, ← neg_add, ← two_mul, mul_comm, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have hz : -((d : ℤ) + 2) + 1 = -((d : ℤ) + 1) := by omega
          rw [hz]
        rw [hexp]
      have hsmall' : N ^ ((2 : ℝ) ^ (-(d + k + 2 : ℤ))) < 2 := by
        have hidx : -((d : ℤ) + k + 2) = -((d : ℤ) + ((k + 1 : ℕ) : ℤ) + 1) := by push_cast; omega
        rw [hidx]
        exact hsmall
      have hcross_raw := doublyExp_cross_bound hN hk1 hsmall'
      have hcross : 2 * ((1 / 8 : ℝ) ^ (2 ^ k)) * τ_prev ≤ (1 / 3 : ℝ) * τ := by
        have hτp_nn : 0 ≤ τ_prev := by dsimp only [τ_prev]; positivity
        calc 2 * ((1 / 8 : ℝ) ^ (2 ^ k)) * τ_prev
            = (1 / 3 : ℝ) * (τ_prev * (6 * ((1 / 8 : ℝ) ^ (2 ^ k)))) := by ring
          _ ≤ (1 / 3 : ℝ) * (τ_prev * N ^ (-((2 : ℝ) ^ (-(d + 2 : ℤ))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcross_raw hτp_nn)
                (by norm_num)
          _ = (1 / 3 : ℝ) * τ := by rw [hratio]
      have hG' : G.spectralExpansion ≤ (1 / 3 : ℝ) * τ := by
        dsimp only [τ]; linarith
      linarith

/-- **Doubly-exponential spectrally-scheduled INW fooling bound (general alphabet `X`)**:
for every `k ≥ 1`, `N ≥ 1` with `N ^ (2 ^ (-(k + 1))) < 2`, every tower `T : Tower X k V`
satisfying `HasDoublyExpSchedule X N 0 T`, and every `(1 / 8)`-step-mixing permutation program
`P : ReadOnceProgram (2 ^ k) (Fin w) X`, `T.blocks` fools `P` within `√w / (6 √N)`. -/
theorem abs_dens_eval_blocks_sub_le_of_isStepMixing {X : Type} [Fintype X] [Nonempty X]
    {k w : ℕ} {V : Type} [Fintype V] (T : Tower X k V) {N : ℝ} (hN : 1 ≤ N)
    (hsmall : N ^ ((2 : ℝ) ^ (-(k + 1 : ℤ))) < 2)
    (hsched : HasDoublyExpSchedule X N 0 T)
    (P : ReadOnceProgram (2 ^ k) (Fin w) X)
    (hperm : ∀ (i : Fin (2 ^ k)) (x : X), Function.Bijective (fun s => P.step i s x))
    (hmix : ∀ i : Fin (2 ^ k), BilinearBoundOnZeroSum (stepAvgMat P i) (1 / 8)) :
    |(dens {v : V | P.eval (T.blocks v) = true} : ℝ) -
        dens {u : Fin (2 ^ k) → X | P.eval u = true}| ≤
      Real.sqrt w / (6 * Real.sqrt N) := by
  have hNV : Nonempty V := tower_nonempty_seed T
  have hNpos : 0 < N := by linarith
  have hsmall0 : N ^ ((2 : ℝ) ^ (-(0 + k + 1 : ℤ))) < 2 := by
    have hidx : -(0 + k + 1 : ℤ) = -(k + 1 : ℤ) := by omega
    simpa only [hidx] using hsmall
  have hbd := bilinearBound_genSymMat_sub_uniSymMat_of_doublyExp P hperm hmix hN T 0 0
    (by simp) hsmall0 hsched
  have hbd_root : BilinearBoundOnZeroSum (matSub (genSymMat T P.stepAt 0)
      (uniSymMat P.stepAt 0 (2 ^ k))) (1 / (3 * Real.sqrt N)) := by
    refine bilinearBoundOnZeroSum_mono ?_ hbd
    split_ifs with hk0
    · positivity
    · have hexp : N ^ (-((2 : ℝ) ^ (-(((0 : ℕ) : ℤ) + 1)))) = (Real.sqrt N)⁻¹ := by
        rw [show -(((0 : ℕ) : ℤ) + 1) = -1 by decide, zpow_neg_one, Real.rpow_neg hNpos.le,
          Real.sqrt_eq_rpow]
        norm_num
      rw [hexp]
      field_simp
      exact le_rfl
  have hgen_ds : IsDoublyStochastic (genSymMat T P.stepAt 0) :=
    isDoublyStochastic_expectMat (fun v =>
      isDoublyStochastic_fnMat (bijective_foldlIdx_of_bijective
        (bijective_stepAt_of_bijective hperm) _ _))
  have huni_ds : IsDoublyStochastic (uniSymMat P.stepAt 0 (2 ^ k)) :=
    isDoublyStochastic_uniSymMat (bijective_stepAt_of_bijective hperm) 0 (2 ^ k)
  have hconv := abs_acceptProb_sub_le_of_bilinearBound (by positivity) hgen_ds huni_ds hbd_root
    P.start P.accept
  have hdens_eq :
      (dens {v : V | P.eval (T.blocks v) = true} : ℝ) -
        dens {u : Fin (2 ^ k) → X | P.eval u = true} =
      ∑ j, (genSymMat T P.stepAt 0 P.start j - uniSymMat P.stepAt 0 (2 ^ k) P.start j) *
        (if P.accept j = true then (1 : ℝ) else 0) := by
    have h1 : (dens {v : V | P.eval (T.blocks v) = true} : ℝ) =
        ∑ j, genSymMat T P.stepAt 0 P.start j * (if P.accept j = true then (1 : ℝ) else 0) := by
      rw [← Fintype.expect_boole]
      symm
      calc ∑ j, genSymMat T P.stepAt 0 P.start j * (if P.accept j = true then (1 : ℝ) else 0)
          = ∑ j, 𝔼 v : V, fnMat (fun s => (List.ofFn (T.blocks v)).foldlIdx P.stepAt s 0)
              P.start j * (if P.accept j = true then (1 : ℝ) else 0) :=
            sum_congr rfl fun j _ => expect_mul ..
        _ = 𝔼 v : V, ∑ j, fnMat (fun s => (List.ofFn (T.blocks v)).foldlIdx P.stepAt s 0)
              P.start j * (if P.accept j = true then (1 : ℝ) else 0) :=
            (expect_sum_comm ..).symm
        _ = 𝔼 v : V, (if P.eval (T.blocks v) = true then (1 : ℝ) else 0) := by
            refine expect_congr rfl fun v _ => ?_
            rw [ReadOnceProgram.eval, ReadOnceProgram.finalState_eq]
            simp only [fnMat, ite_mul, one_mul, zero_mul]
            exact (Finset.sum_ite_eq univ ((List.ofFn (T.blocks v)).foldlIdx P.stepAt P.start 0)
              (fun j => if P.accept j = true then (1 : ℝ) else 0)).trans (by simp)
    have h2 : (dens {u : Fin (2 ^ k) → X | P.eval u = true} : ℝ) =
        ∑ j, uniSymMat P.stepAt 0 (2 ^ k) P.start j *
          (if P.accept j = true then (1 : ℝ) else 0) := by
      rw [← Fintype.expect_boole]
      symm
      calc ∑ j, uniSymMat P.stepAt 0 (2 ^ k) P.start j *
            (if P.accept j = true then (1 : ℝ) else 0)
          = ∑ j, 𝔼 u : Fin (2 ^ k) → X, fnMat (fun s => (List.ofFn u).foldlIdx P.stepAt s 0)
              P.start j * (if P.accept j = true then (1 : ℝ) else 0) :=
            sum_congr rfl fun j _ => expect_mul ..
        _ = 𝔼 u : Fin (2 ^ k) → X, ∑ j, fnMat (fun s => (List.ofFn u).foldlIdx P.stepAt s 0)
              P.start j * (if P.accept j = true then (1 : ℝ) else 0) :=
            (expect_sum_comm ..).symm
        _ = 𝔼 u : Fin (2 ^ k) → X, (if P.eval u = true then (1 : ℝ) else 0) := by
            refine expect_congr rfl fun u _ => ?_
            rw [ReadOnceProgram.eval, ReadOnceProgram.finalState_eq]
            simp only [fnMat, ite_mul, one_mul, zero_mul]
            exact (Finset.sum_ite_eq univ ((List.ofFn u).foldlIdx P.stepAt P.start 0)
              (fun j => if P.accept j = true then (1 : ℝ) else 0)).trans (by simp)
    rw [h1, h2, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hdens_eq]
  calc |∑ j, (genSymMat T P.stepAt 0 P.start j - uniSymMat P.stepAt 0 (2 ^ k) P.start j) *
          (if P.accept j = true then (1 : ℝ) else 0)|
      ≤ Real.sqrt w / 2 * (1 / (3 * Real.sqrt N)) := hconv
    _ = Real.sqrt w / (6 * Real.sqrt N) := by ring

/-- Width-`≤ N` `(1 / 6)`-fooling corollary of `abs_dens_eval_blocks_sub_le_of_isStepMixing`. -/
theorem abs_dens_eval_blocks_sub_le_one_sixth_of_isStepMixing {X : Type} [Fintype X] [Nonempty X]
    {k w : ℕ} {V : Type} [Fintype V] (T : Tower X k V) {N : ℝ} (hN : 1 ≤ N)
    (hw : (w : ℝ) ≤ N)
    (hsmall : N ^ ((2 : ℝ) ^ (-(k + 1 : ℤ))) < 2)
    (hsched : HasDoublyExpSchedule X N 0 T)
    (P : ReadOnceProgram (2 ^ k) (Fin w) X)
    (hperm : ∀ (i : Fin (2 ^ k)) (x : X), Function.Bijective (fun s => P.step i s x))
    (hmix : ∀ i : Fin (2 ^ k), BilinearBoundOnZeroSum (stepAvgMat P i) (1 / 8)) :
    |(dens {v : V | P.eval (T.blocks v) = true} : ℝ) -
        dens {u : Fin (2 ^ k) → X | P.eval u = true}| ≤ (1 : ℝ) / 6 := by
  have h1 := abs_dens_eval_blocks_sub_le_of_isStepMixing T hN hsmall hsched P hperm hmix
  have hsq : Real.sqrt w ≤ Real.sqrt N := Real.sqrt_le_sqrt hw
  have hNsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
  calc |(dens {v : V | P.eval (T.blocks v) = true} : ℝ) -
          dens {u : Fin (2 ^ k) → X | P.eval u = true}|
      ≤ Real.sqrt w / (6 * Real.sqrt N) := h1
    _ ≤ Real.sqrt N / (6 * Real.sqrt N) :=
        div_le_div_of_nonneg_right hsq (by positivity)
    _ = (1 : ℝ) / 6 := by field_simp

/-- Uniform `m`-bit transition matrix of a binary transition function `δ` starting at layer `t`. -/
noncomputable def uniBitMat {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w) (t m : ℕ) :
    Fin w → Fin w → ℝ :=
  uniSymMat δ t m

/-- A binary read-once branching program `P : ReadOnceProgram L (Fin w) Bool` is `b`-block
`ρ`-spectrally-mixing if every contiguous `b`-bit block `[j * b, (j + 1) * b)` has uniform
transition matrix contracting `1^⊥` by at most `ρ`. -/
def IsBlockMixing {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool) (b : ℕ) (ρ : ℝ) : Prop :=
  ∀ j : ℕ, (j + 1) * b ≤ L → BilinearBoundOnZeroSum (uniBitMat P.stepAt (j * b) b) ρ

/-- **Binary `b`-block mixing permutation ROBP fooling theorem**:
for any `b`-block `(1 / 8)`-mixing permutation ROBP `P : ReadOnceProgram (2 ^ k * b) (Fin w) Bool`
of arbitrary width `w ≤ N`, any doubly-exponential INW tower `T : Tower (BitString b) k V`
`1 / 6`-fools `P` (via `blocksEquiv.symm ∘ T.blocks`). -/
theorem abs_dens_eval_blocksEquiv_sub_le_one_sixth_of_isBlockMixing
    {b k w : ℕ} {V : Type} [Fintype V] (T : Tower (BitString b) k V) {N : ℝ} (hN : 1 ≤ N)
    (hw : (w : ℝ) ≤ N) (hsmall : N ^ ((2 : ℝ) ^ (-(k + 1 : ℤ))) < 2)
    (hsched : HasDoublyExpSchedule (BitString b) N 0 T)
    (P : ReadOnceProgram (2 ^ k * b) (Fin w) Bool)
    (hperm : P.IsPermutation) (hmix : IsBlockMixing P b (1 / 8)) :
    |(dens {v : V | P.eval (blocksEquiv.symm (T.blocks v)) = true} : ℝ) -
        dens {u : BitString (2 ^ k * b) | P.eval u = true}| ≤ (1 : ℝ) / 6 := by
  have hperm_blk : ∀ (i : Fin (2 ^ k)) (y : BitString b),
      Function.Bijective (fun s => P.blocks.step i s y) := fun i y => by
    dsimp only [ReadOnceProgram.blocks]
    exact bijective_foldlIdx_of_bijective (bijective_stepAt_of_bijective hperm) (List.ofFn y)
      (b * i)
  have hmix_blk : ∀ i : Fin (2 ^ k), BilinearBoundOnZeroSum (stepAvgMat P.blocks i) (1 / 8) := by
    intro i
    have hi_le : (i.val + 1) * b ≤ 2 ^ k * b := Nat.mul_le_mul_right b i.isLt
    have hmat : stepAvgMat P.blocks i = uniBitMat P.stepAt (i.val * b) b := by
      funext s s'
      simp only [stepAvgMat, uniBitMat, uniSymMat, ReadOnceProgram.blocks, Nat.mul_comm b i.val]
    rw [hmat]
    exact hmix i.val hi_le
  have hmain := abs_dens_eval_blocks_sub_le_one_sixth_of_isStepMixing T hN hw hsmall hsched
    P.blocks hperm_blk hmix_blk
  have h1 : (dens {v : V | P.blocks.eval (T.blocks v) = true} : ℝ) =
      dens {v : V | P.eval (blocksEquiv.symm (T.blocks v)) = true} := by
    simp only [ReadOnceProgram.eval_blocks]
  have h2 : (dens {u : Fin (2 ^ k) → BitString b | P.blocks.eval u = true} : ℝ) =
      dens {u : BitString (2 ^ k * b) | P.eval u = true} := by
    rw [← Fintype.expect_boole, ← Fintype.expect_boole]
    exact Fintype.expect_equiv blocksEquiv.symm _ _ fun u => by
      simp only [ReadOnceProgram.eval_blocks]
  rwa [h1, h2] at hmain

/-! ### Section 4: Explicit unconditional `O(log n)`-seed `INW.Tower` via `shearTranslation` -/

/-- The `16`-element edge-label type of `(shearTranslation M).lazy`. -/
abbrev ShearLazyEdge : Type := (Fin 4 × Bool) ⊕ (Fin 4 × Bool)

/-- Power exponent `8192 * (L / 2 ^ (d + 1) + 5)` at root-depth `d` for parameter `L`. -/
def mixingStepPow (L d : ℕ) : ℕ :=
  8192 * (L / 2 ^ (d + 1) + 5)

/-- Half-exponent tracking `Fintype.card (explicitMixingSeed a L d r) = 2 ^ (2 * halfExp)`. -/
def explicitMixingHalfExp (a L : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => a
  | d, r + 1 => explicitMixingHalfExp a L (d + 1) r + 2 * mixingStepPow L d

/-- Recursive seed type of the explicit shear-translation `SS-INW` tower. -/
def explicitMixingSeed (a L : ℕ) : ℕ → ℕ → Type
  | _, 0 => BitString (2 * a)
  | d, r + 1 => explicitMixingSeed a L (d + 1) r × (Fin (mixingStepPow L d) → ShearLazyEdge)

noncomputable instance instFintypeExplicitMixingSeed (a L : ℕ) :
    (d r : ℕ) → Fintype (explicitMixingSeed a L d r)
  | _, 0 => inferInstanceAs (Fintype (BitString (2 * a)))
  | d, r + 1 =>
      @instFintypeProd _ _ (instFintypeExplicitMixingSeed a L (d + 1) r) inferInstance

instance instNonemptyExplicitMixingSeed (a L : ℕ) :
    (d r : ℕ) → Nonempty (explicitMixingSeed a L d r)
  | _, 0 => inferInstanceAs (Nonempty (BitString (2 * a)))
  | d, r + 1 =>
      @instNonemptyProd _ _ (instNonemptyExplicitMixingSeed a L (d + 1) r) inferInstance

theorem card_explicitMixingSeed (a L d r : ℕ) :
    Fintype.card (explicitMixingSeed a L d r) = 2 ^ (2 * explicitMixingHalfExp a L d r) := by
  induction r generalizing d with
  | zero =>
    have hcongr : Fintype.card (explicitMixingSeed a L d 0) = Fintype.card (BitString (2 * a)) :=
      Fintype.card_congr (Equiv.refl _)
    rw [hcongr, explicitMixingHalfExp]
    simp [BitString]
  | succ r ih =>
    have hcard_prod : Fintype.card (explicitMixingSeed a L d (r + 1)) =
        Fintype.card (explicitMixingSeed a L (d + 1) r) *
          Fintype.card (Fin (mixingStepPow L d) → ShearLazyEdge) :=
      Fintype.card_prod _ _
    rw [hcard_prod, ih (d + 1), Fintype.card_fun, Fintype.card_fin]
    have h16 : Fintype.card ShearLazyEdge = 2 ^ 4 := by
      simp [ShearLazyEdge]
    rw [h16, ← pow_mul, ← pow_add, explicitMixingHalfExp]
    exact congrArg (2 ^ ·) (by omega)

/-- Explicit `INW.Tower` over `BitString (2 * a)` using powered lazy `shearTranslation` graphs
reindexed onto the binary seed spaces. -/
noncomputable def explicitMixingTower (a L : ℕ) :
    (d r : ℕ) → Tower (BitString (2 * a)) r (explicitMixingSeed a L d r)
  | _, 0 => Tower.base
  | d, r + 1 =>
    let prev := explicitMixingTower a L (d + 1) r
    let m := explicitMixingHalfExp a L (d + 1) r
    have hcard : Fintype.card (ZMod (2 ^ m) × ZMod (2 ^ m)) =
        Fintype.card (explicitMixingSeed a L (d + 1) r) := by
      have : NeZero (2 ^ m) := ⟨by positivity⟩
      rw [Fintype.card_prod, ZMod.card, card_explicitMixingSeed, ← pow_add, two_mul]
    let e : (ZMod (2 ^ m) × ZMod (2 ^ m)) ≃ explicitMixingSeed a L (d + 1) r :=
      Fintype.equivOfCardEq hcard
    let G : RotationMap (explicitMixingSeed a L (d + 1) r)
        (Fin (mixingStepPow L d) → ShearLazyEdge) :=
      (((shearTranslation (2 ^ m)).lazy).pow (mixingStepPow L d)).reindex e
    Tower.step prev G

private theorem one_sub_inv_pow_le_half {n : ℕ} (hn : 0 < n) :
    ((1 : ℝ) - 1 / n) ^ n ≤ (1 : ℝ) / 2 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (1 : ℝ) - 1 / n ≤ Real.exp (-(1 / (n : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (n : ℝ)))
    linarith
  have hnn : (0 : ℝ) ≤ 1 - 1 / n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hnR]; linarith
    linarith
  have h2 : ((1 : ℝ) - 1 / n) ^ n ≤ (Real.exp (-(1 / (n : ℝ)))) ^ n :=
    pow_le_pow_left₀ hnn h1 n
  have h3 : (Real.exp (-(1 / (n : ℝ)))) ^ n = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 1
    field_simp [hnR.ne']
  have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h5 : (Real.exp 1)⁻¹ ≤ (1 : ℝ) / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h4
  exact h2.trans (h3.le.trans h5)

private theorem one_sub_inv_8192_pow_le_half :
    ((1 : ℝ) - 1 / 8192) ^ 8192 ≤ (1 : ℝ) / 2 := by
  simpa only [Nat.cast_ofNat] using one_sub_inv_pow_le_half (n := 8192) (by decide)

/-- Every level of `explicitMixingTower a L` unconditionally meets the doubly-exponential spectral
schedule for any `1 ≤ N ≤ 2 ^ L`. -/
theorem hasDoublyExpSchedule_explicitMixingTower (a L : ℕ) {N : ℝ} (hN1 : 1 ≤ N)
    (hNL : N ≤ (2 : ℝ) ^ L) :
    ∀ (d r : ℕ), HasDoublyExpSchedule (BitString (2 * a)) N d (explicitMixingTower a L d r)
  | _, 0 => trivial
  | d, r + 1 => by
    refine ⟨hasDoublyExpSchedule_explicitMixingTower a L hN1 hNL (d + 1) r, ?_⟩
    set m := explicitMixingHalfExp a L (d + 1) r
    have : NeZero (2 ^ m) := ⟨by positivity⟩
    have hre : ((((shearTranslation (2 ^ m)).lazy).pow (mixingStepPow L d)).reindex
        (Fintype.equivOfCardEq (by
          rw [Fintype.card_prod, ZMod.card, card_explicitMixingSeed, ← pow_add, two_mul] :
          Fintype.card (ZMod (2 ^ m) × ZMod (2 ^ m)) =
            Fintype.card (explicitMixingSeed a L (d + 1) r)))).spectralExpansion ≤
        (1 - (1 : ℝ) / 8192) ^ (mixingStepPow L d) := by
      rw [spectralExpansion_reindex]
      refine (spectralExpansion_pow_le _ _).trans ?_
      exact pow_le_pow_left₀ (RotationMap.spectralExpansion_nonneg _)
        (spectralExpansion_lazy_shearTranslation_le (2 ^ m)) _
    have hpow : (1 - (1 : ℝ) / 8192) ^ (mixingStepPow L d) ≤
        ((1 : ℝ) / 2) ^ (L / 2 ^ (d + 1) + 5) := by
      rw [mixingStepPow, pow_mul]
      exact pow_le_pow_left₀ (by positivity) one_sub_inv_8192_pow_le_half _
    have hdiv_le : (L : ℝ) * (2 : ℝ) ^ (-(d + 1 : ℤ)) ≤ (L / 2 ^ (d + 1) + 1 : ℕ) := by
      have hnat : L ≤ (L / 2 ^ (d + 1) + 1) * 2 ^ (d + 1) := by
        have hmod := Nat.div_add_mod L (2 ^ (d + 1))
        have hltm := Nat.mod_lt L (by positivity : 0 < 2 ^ (d + 1))
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      have hcast : (L : ℝ) ≤ ((L / 2 ^ (d + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) := by
        exact_mod_cast hnat
      have hz : -(d + 1 : ℤ) = -((d + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hz, zpow_neg, zpow_natCast]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
      calc (L : ℝ) * ((2 : ℝ) ^ (d + 1))⁻¹
          ≤ (((L / 2 ^ (d + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1)) * ((2 : ℝ) ^ (d + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = ((L / 2 ^ (d + 1) + 1 : ℕ) : ℝ) := by field_simp
    have hNpow : ((1 : ℝ) / 2) ^ (L / 2 ^ (d + 1) + 1) ≤ N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ)))) := by
      have hNpos : 0 < N := by linarith
      have h1 : ((1 : ℝ) / 2) ^ (L / 2 ^ (d + 1) + 1) =
          (2 : ℝ) ^ (-((L / 2 ^ (d + 1) + 1 : ℕ) : ℝ)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      have h2 : (2 : ℝ) ^ (-((L / 2 ^ (d + 1) + 1 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (-((L : ℝ) * (2 : ℝ) ^ (-(d + 1 : ℤ)))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hdiv_le)
      have h3 : (2 : ℝ) ^ (-((L : ℝ) * (2 : ℝ) ^ (-(d + 1 : ℤ)))) =
          ((2 : ℝ) ^ L) ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ)))) := by
        rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num), mul_neg]
      have h4 : ((2 : ℝ) ^ L) ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ)))) ≤
          N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ)))) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hNpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hNpos _)
          (Real.rpow_le_rpow hNpos.le hNL (by positivity))
      linarith
    have hsplit : ((1 : ℝ) / 2) ^ (L / 2 ^ (d + 1) + 5) =
        ((1 : ℝ) / 16) * ((1 : ℝ) / 2) ^ (L / 2 ^ (d + 1) + 1) := by
      rw [show L / 2 ^ (d + 1) + 5 = (L / 2 ^ (d + 1) + 1) + 4 by omega, pow_add]
      ring
    have h16_le : ((1 : ℝ) / 16) * N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ)))) ≤
        ((1 : ℝ) / 9) * N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ)))) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc (explicitMixingTower a L d (r + 1) |> fun _ =>
          ((((shearTranslation (2 ^ m)).lazy).pow (mixingStepPow L d)).reindex
            (Fintype.equivOfCardEq (by
              rw [Fintype.card_prod, ZMod.card, card_explicitMixingSeed, ← pow_add, two_mul] :
              Fintype.card (ZMod (2 ^ m) × ZMod (2 ^ m)) =
                Fintype.card (explicitMixingSeed a L (d + 1) r)))).spectralExpansion)
        ≤ (1 - (1 : ℝ) / 8192) ^ (mixingStepPow L d) := hre
      _ ≤ ((1 : ℝ) / 2) ^ (L / 2 ^ (d + 1) + 5) := hpow
      _ = ((1 : ℝ) / 16) * ((1 : ℝ) / 2) ^ (L / 2 ^ (d + 1) + 1) := hsplit
      _ ≤ ((1 : ℝ) / 16) * N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ)))) :=
          mul_le_mul_of_nonneg_left hNpow (by norm_num)
      _ ≤ ((1 : ℝ) / 9) * N ^ (-((2 : ℝ) ^ (-(d + 1 : ℤ)))) := h16_le

private theorem explicitMixingHalfExp_eq_sum (a L d r : ℕ) :
    explicitMixingHalfExp a L d r = a + ∑ j ∈ range r, 2 * mixingStepPow L (d + j) := by
  induction r generalizing d with
  | zero => simp [explicitMixingHalfExp]
  | succ r ih =>
    rw [explicitMixingHalfExp, ih (d + 1), Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hcongr : ∑ j ∈ range r, 2 * mixingStepPow L (d + 1 + j) =
        ∑ j ∈ range r, 2 * mixingStepPow L (d + (j + 1)) :=
      sum_congr rfl fun j _ => by congr 2; omega
    rw [hcongr]
    omega

private theorem sum_div_two_pow_le (L R : ℕ) :
    ∑ j ∈ range R, ((L / 2 ^ (j + 1) : ℕ) : ℝ) ≤ L := by
  have hgeom : ∀ m : ℕ, ∑ j ∈ range m, ((1 / 2 : ℝ) ^ (j + 1)) = 1 - (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have h1 : ∑ j ∈ range R, ((L / 2 ^ (j + 1) : ℕ) : ℝ) ≤
      ∑ j ∈ range R, (L : ℝ) * ((1 / 2 : ℝ) ^ (j + 1)) := by
    refine sum_le_sum fun j _ => ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_div_le (α := ℝ) (m := L) (n := 2 ^ (j + 1)))
  calc ∑ j ∈ range R, ((L / 2 ^ (j + 1) : ℕ) : ℝ)
      ≤ ∑ j ∈ range R, (L : ℝ) * ((1 / 2 : ℝ) ^ (j + 1)) := h1
    _ = (L : ℝ) * ∑ j ∈ range R, ((1 / 2 : ℝ) ^ (j + 1)) := (mul_sum ..).symm
    _ = (L : ℝ) * (1 - (1 / 2 : ℝ) ^ R) := by rw [hgeom R]
    _ ≤ (L : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left
          (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) R]) (Nat.cast_nonneg L)
    _ = L := mul_one _

/-- **Explicit seed-length bound**: `explicitMixingTower a L 0 R` uses at most
`2 * a + 32768 * (L + 5 * R)` seed bits (`O(log n)` when `a, R, L = O(log n)`). -/
theorem seedBits_explicitMixingTower_le (a L R : ℕ) :
    (explicitMixingTower a L 0 R).seedBits ≤ (2 * a : ℝ) + 32768 * ((L : ℝ) + 5 * R) := by
  rw [Tower.seedBits_eq_logb_card, card_explicitMixingSeed, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    explicitMixingHalfExp_eq_sum]
  push_cast
  have hsum : ∑ j ∈ range R, (2 * (mixingStepPow L (0 + j) : ℝ)) ≤
      16384 * ((L : ℝ) + 5 * R) := by
    have hrew : ∑ j ∈ range R, (2 * (mixingStepPow L (0 + j) : ℝ)) =
        16384 * ((∑ j ∈ range R, ((L / 2 ^ (j + 1) : ℕ) : ℝ)) + 5 * R) := by
      have hterm (j : ℕ) : (2 : ℝ) * (mixingStepPow L (0 + j) : ℝ) =
          16384 * (((L / 2 ^ (j + 1) : ℕ) : ℝ) + 5) := by
        simp only [mixingStepPow, Nat.zero_add]
        push_cast
        ring
      simp_rw [hterm, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      ring
    rw [hrew]
    linarith [sum_div_two_pow_le L R]
  linarith

/-- **Unconditional `O(log n)`-seed INW PRG for arbitrary-width mixing permutation ROBPs**:
for any block-scale constant `c_b ≥ 1`, length scale `n ≥ 1`, `L := Nat.log 2 (n + 1) + 1`,
block length `b := 2 * c_b * L`, and tree depth `R` satisfying `L ≤ 2 ^ (R + 1)` and `R ≤ L`
(e.g., `R = Nat.log 2 (n / b)` whenever `L ≤ n / b`), the explicit tower
`explicitMixingTower (c_b * L) L 0 R` uses at most `(2 * c_b + 196608) * L = O(log n)` seed bits
and unconditionally `(1 / 6)`-fools every `b`-block `(1 / 8)`-mixing permutation ROBP
`P : ReadOnceProgram (2 ^ R * b) (Fin w) Bool` of arbitrary width `w ≤ n`. -/
theorem explicitMixingTower_logSeed_fools_mixingPermROBP
    {c_b n R : ℕ} (hn : 1 ≤ n)
    (hRL : Nat.log 2 (n + 1) + 1 ≤ 2 ^ (R + 1)) (hR_le : R ≤ Nat.log 2 (n + 1) + 1) :
    let L := Nat.log 2 (n + 1) + 1
    let T := explicitMixingTower (c_b * L) L 0 R
    T.seedBits ≤ ((2 * c_b + 196608 : ℕ) : ℝ) * L ∧
    ∀ {w : ℕ}, w ≤ n →
      ∀ P : ReadOnceProgram (2 ^ R * (2 * (c_b * L))) (Fin w) Bool,
        P.IsPermutation → IsBlockMixing P (2 * (c_b * L)) (1 / 8) →
        |(dens {v : explicitMixingSeed (c_b * L) L 0 R |
              P.eval (blocksEquiv.symm (T.blocks v)) = true} : ℝ) -
            dens {u : BitString (2 ^ R * (2 * (c_b * L))) | P.eval u = true}| ≤ (1 : ℝ) / 6 := by
  intro L T
  have hseed : T.seedBits ≤ ((2 * c_b + 196608 : ℕ) : ℝ) * L := by
    have h1 := seedBits_explicitMixingTower_le (c_b * L) L R
    have hRL' : (R : ℝ) ≤ L := Nat.cast_le.mpr hR_le
    push_cast at h1 ⊢
    linarith
  refine ⟨hseed, fun {w} hw P hperm hmix => ?_⟩
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ L := by
    have hlt : n + 1 < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
    have hlt' : n < 2 ^ L := by omega
    exact_mod_cast hlt'
  have hsmall : (n : ℝ) ^ ((2 : ℝ) ^ (-(R + 1 : ℤ))) < 2 := by
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : (n : ℝ) ^ ((2 : ℝ) ^ (-(R + 1 : ℤ))) < ((2 : ℝ) ^ L) ^ ((2 : ℝ) ^ (-(R + 1 : ℤ))) :=
      Real.rpow_lt_rpow hnpos.le hn_lt (by positivity)
    have h2 : ((2 : ℝ) ^ L) ^ ((2 : ℝ) ^ (-(R + 1 : ℤ))) =
        (2 : ℝ) ^ ((L : ℝ) * (2 : ℝ) ^ (-(R + 1 : ℤ))) := by
      rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num)]
    have hexp_le : (L : ℝ) * (2 : ℝ) ^ (-(R + 1 : ℤ)) ≤ 1 := by
      have hz : -(R + 1 : ℤ) = -((R + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hz, zpow_neg, zpow_natCast]
      have hcast : (L : ℝ) ≤ (2 : ℝ) ^ (R + 1) := by exact_mod_cast hRL
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (R + 1) := by positivity
      calc (L : ℝ) * ((2 : ℝ) ^ (R + 1))⁻¹
          ≤ (2 : ℝ) ^ (R + 1) * ((2 : ℝ) ^ (R + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    have h3 : (2 : ℝ) ^ ((L : ℝ) * (2 : ℝ) ^ (-(R + 1 : ℤ))) ≤ 2 := by
      calc (2 : ℝ) ^ ((L : ℝ) * (2 : ℝ) ^ (-(R + 1 : ℤ)))
          ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = 2 := Real.rpow_one 2
    linarith
  exact abs_dens_eval_blocksEquiv_sub_le_one_sixth_of_isBlockMixing T (by exact_mod_cast hn)
    (by exact_mod_cast hw) hsmall
    (hasDoublyExpSchedule_explicitMixingTower (c_b * L) L (by exact_mod_cast hn) hn_lt.le 0 R)
    P hperm hmix

/-- Adversary class of deterministic `b`-block `ρ`-spectrally-mixing width-`w` permutation
read-once branching programs on `BitString L`. -/
def IsBlockMixingPermTest {L : ℕ} (w b : ℕ) (ρ : ℝ) (adversary : Adversary (BitString L)) : Prop :=
  ∃ P : ReadOnceProgram L (Fin w) Bool,
    P.IsPermutation ∧ IsBlockMixing P b ρ ∧ adversary = fun x => PMF.pure (P.eval x)

/-- `Cslib.Crypto.PRG.Generator` wrapper concatenating the `2 ^ k` length-`b` blocks of
`T : Tower (BitString b) k V` into a `BitString (2 ^ k * b)`. -/
def Tower.bitGenerator {b k : ℕ} {V : Type} (T : Tower (BitString b) k V) :
    Generator V (BitString (2 ^ k * b)) :=
  ⟨fun v => blocksEquiv.symm (T.blocks v)⟩

@[simp] theorem Tower.bitGenerator_apply {b k : ℕ} {V : Type} (T : Tower (BitString b) k V)
    (v : V) : T.bitGenerator v = blocksEquiv.symm (T.blocks v) :=
  rfl

/-- `Generator.Secure` formulation of `abs_dens_eval_blocksEquiv_sub_le_one_sixth_of_isBlockMixing`.
-/
theorem secure_bitGenerator_of_isBlockMixing
    {b k w : ℕ} {V : Type} [Fintype V] [Nonempty V] (T : Tower (BitString b) k V) {N : ℝ}
    (hN : 1 ≤ N) (hw : (w : ℝ) ≤ N) (hsmall : N ^ ((2 : ℝ) ^ (-(k + 1 : ℤ))) < 2)
    (hsched : HasDoublyExpSchedule (BitString b) N 0 T) :
    T.bitGenerator.Secure (IsBlockMixingPermTest w b (1 / 8)) ((1 : ℝ≥0) / 6) := by
  rintro _ ⟨P, hperm, hmix, rfl⟩
  rw [Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure]
  have h := abs_dens_eval_blocksEquiv_sub_le_one_sixth_of_isBlockMixing T hN hw hsmall hsched P
    hperm hmix
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  simp only [Tower.bitGenerator_apply]
  convert h using 4
  congr 1

/-- `Generator.Secure` formulation of `explicitMixingTower_logSeed_fools_mixingPermROBP`:
the explicit `O(log n)`-seed tower `explicitMixingTower (c_b * L) L 0 R` is `(1 / 6)`-secure
against all width-`w ≤ n`, `(2 * c_b * L)`-block `(1 / 8)`-mixing permutation ROBPs. -/
theorem secure_explicitMixingTower {c_b n R w : ℕ} (hn : 1 ≤ n) (hw : w ≤ n)
    (hRL : Nat.log 2 (n + 1) + 1 ≤ 2 ^ (R + 1)) (hR_le : R ≤ Nat.log 2 (n + 1) + 1) :
    let L := Nat.log 2 (n + 1) + 1
    (explicitMixingTower (c_b * L) L 0 R).bitGenerator.Secure
      (IsBlockMixingPermTest w (2 * (c_b * L)) (1 / 8)) ((1 : ℝ≥0) / 6) := by
  intro L
  rintro _ ⟨P, hperm, hmix, rfl⟩
  rw [Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure]
  have h := (explicitMixingTower_logSeed_fools_mixingPermROBP (c_b := c_b) hn hRL hR_le).2 hw P
    hperm hmix
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  simp only [Tower.bitGenerator_apply]
  convert h using 4
  congr 1

/-! ### Section 5: Regular non-permutation `w / 2` transpose-energy blowup -/

private theorem sum_uniBitMat_col_of_isRegular {L w : ℕ} {P : ReadOnceProgram L (Fin w) Bool}
    (hreg : P.IsRegular) :
    ∀ (m t : ℕ) (j : Fin w), ∑ i, uniBitMat P.stepAt t m i j = 1
  | 0, t, j => by
    simp [uniBitMat, uniSymMat, fnMat]
  | m + 1, t, j => by
    have h1 : ∀ (s' : Fin w), ∑ s, uniBitMat P.stepAt t 1 s s' = 1 := by
      intro s'
      by_cases ht : t < L
      · rw [uniBitMat, uniSymMat_one_eq_stepAvgMat P ht]
        simp only [stepAvgMat]
        rw [← expect_sum_comm, Fintype.expect_bool]
        simp only [fnMat, sum_boole]
        have hr := hreg ⟨t, ht⟩ s'
        have hr' : (#{u : Fin w | P.step ⟨t, ht⟩ u false = s'} : ℝ) +
            (#{u : Fin w | P.step ⟨t, ht⟩ u true = s'} : ℝ) = 2 := by exact_mod_cast hr
        linarith
      · simp only [uniBitMat, uniSymMat]
        rw [← expect_sum_comm]
        have heq (u : Fin 1 → Bool) :
            ∑ x : Fin w, fnMat (fun r => (List.ofFn u).foldlIdx P.stepAt r t) x s' = 1 := by
          simp [fnMat, List.ofFn_succ, ReadOnceProgram.stepAt, ht]
        exact (expect_congr rfl fun u _ => heq u).trans (Fintype.expect_const _)
    have hsplit : uniBitMat P.stepAt t (1 + m) =
        matMul (uniBitMat P.stepAt t 1) (uniBitMat P.stepAt (t + 1) m) :=
      uniSymMat_add P.stepAt t 1 m
    rw [show m + 1 = 1 + m by omega, hsplit]
    simp only [matMul]
    rw [sum_comm]
    simp only [← sum_mul, h1, one_mul]
    exact sum_uniBitMat_col_of_isRegular hreg m (t + 1) j

/-- **Forward `ℓ²`-energy conservation for all regular ROBPs**:
for every regular ROBP `P : ReadOnceProgram L (Fin w) Bool` and every vector `v : Fin w → ℝ`,
`𝔼 y, ‖M_P(y) v‖₂² = ‖v‖₂²`. -/
theorem expect_normSq_fnMat_mulVec_of_isRegular {L w : ℕ} {P : ReadOnceProgram L (Fin w) Bool}
    (hreg : P.IsRegular) (v : Fin w → ℝ) :
    𝔼 y : BitString L,
        ∑ s, (∑ t, fnMat (fun u => (List.ofFn y).foldlIdx P.stepAt u 0) s t * v t) ^ 2 =
      ∑ s, v s ^ 2 := by
  have hterm (y : BitString L) (s : Fin w) :
      (∑ t, fnMat (fun u => (List.ofFn y).foldlIdx P.stepAt u 0) s t * v t) ^ 2 =
        ∑ t, fnMat (fun u => (List.ofFn y).foldlIdx P.stepAt u 0) s t * v t ^ 2 := by
    simp [fnMat]
  simp_rw [hterm]
  rw [expect_sum_comm]
  calc ∑ s, 𝔼 y : BitString L,
          ∑ t, fnMat (fun u => (List.ofFn y).foldlIdx P.stepAt u 0) s t * v t ^ 2
      = ∑ s, ∑ t, uniBitMat P.stepAt 0 L s t * v t ^ 2 := by
        refine sum_congr rfl fun s _ => ?_
        rw [expect_sum_comm]
        exact sum_congr rfl fun t _ => (expect_mul ..).symm
    _ = ∑ t, (∑ s, uniBitMat P.stepAt 0 L s t) * v t ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun t _ => (sum_mul ..).symm
    _ = ∑ t, v t ^ 2 := by
        simp [sum_uniBitMat_col_of_isRegular hreg L 0]

/-- The `(k - 1)`-step binary shift register on `2 ^ k` states
(`step _ s b = (2 * s + b) mod 2 ^ k`). -/
def shiftRegisterROBP (k : ℕ) : ReadOnceProgram (k - 1) (Fin (2 ^ k)) Bool where
  start := ⟨0, by positivity⟩
  step _ s b := ⟨(2 * s.val + if b then 1 else 0) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
  accept _ := false

/-- For every `k ≥ 1`, the binary shift register on `2 ^ k` states is a regular ROBP. -/
theorem shiftRegisterROBP_isRegular {k : ℕ} (hk : 1 ≤ k) :
    (shiftRegisterROBP k).IsRegular := by
  intro t v
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  let u₀ : Fin (2 ^ k) := ⟨v.val / 2, by omega⟩
  let u₁ : Fin (2 ^ k) := ⟨v.val / 2 + 2 ^ (k - 1), by omega⟩
  have hu_ne : u₀ ≠ u₁ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [u₀, u₁] at hv
    have : 0 < 2 ^ (k - 1) := by positivity
    omega
  have hset_eq (b : Bool) :
      ({u : Fin (2 ^ k) | (shiftRegisterROBP k).step t u b = v} : Finset (Fin (2 ^ k))) =
        if (v.val % 2 = 1) ↔ (b = true) then {u₀, u₁} else ∅ := by
    split_ifs with hb
    · ext u
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, shiftRegisterROBP,
        Fin.ext_iff, u₀, u₁]
      have hbit : (if b = true then 1 else 0) = v.val % 2 := by
        cases b <;> simp only [Bool.false_eq_true, iff_false, iff_true] at hb <;> simp <;> omega
      rw [hbit]
      constructor
      · intro hmod
        have hlt : 2 * u.val + v.val % 2 < 2 * 2 ^ k := by omega
        by_cases h1 : 2 * u.val + v.val % 2 < 2 ^ k
        · rw [Nat.mod_eq_of_lt h1] at hmod; left; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; right; omega
      · rintro (hu | hu) <;> rw [hu]
        · have : 2 * (v.val / 2) + v.val % 2 = v.val := Nat.div_add_mod v.val 2
          rw [this, Nat.mod_eq_of_lt v.isLt]
        · have : 2 * (v.val / 2 + 2 ^ (k - 1)) + v.val % 2 = v.val + 2 ^ k := by
            have := Nat.div_add_mod v.val 2; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    · ext u
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, shiftRegisterROBP,
        Fin.ext_iff]
      intro hmod
      have heven : 2 ∣ 2 ^ k := ⟨2 ^ (k - 1), hpow.symm⟩
      have hpar : ((2 * u.val + if b then 1 else 0) % 2 ^ k) % 2 = v.val % 2 :=
        congrArg (· % 2) hmod
      rw [Nat.mod_mod_of_dvd _ heven] at hpar
      cases b <;> simp only [Bool.false_eq_true, iff_false, iff_true] at hb <;>
        simp at hpar <;> omega
  have hf_eq := hset_eq false
  have ht_eq := hset_eq true
  by_cases hv : v.val % 2 = 1
  · simp only [hv, Bool.false_eq_true, iff_false, not_true_eq_false, ↓reduceIte] at hf_eq
    simp only [hv, iff_self, ↓reduceIte] at ht_eq
    rw [hf_eq, ht_eq, Finset.card_empty, Finset.card_pair hu_ne]
  · simp only [hv, Bool.false_eq_true, iff_self, ↓reduceIte] at hf_eq
    simp only [hv, iff_true, ↓reduceIte] at ht_eq
    rw [hf_eq, ht_eq, Finset.card_pair hu_ne, Finset.card_empty]

private def bitValNat : {m : ℕ} → BitString m → ℕ
  | 0, _ => 0
  | m + 1, z => 2 * bitValNat (Fin.init z) + if z (Fin.last m) then 1 else 0

private theorem bitValNat_lt : ∀ {m : ℕ} (z : BitString m), bitValNat z < 2 ^ m
  | 0, _ => Nat.zero_lt_one
  | m + 1, z => by
    have ih := bitValNat_lt (Fin.init z)
    dsimp only [bitValNat]
    rw [pow_succ']
    split_ifs <;> omega

private theorem shiftRegister_foldlIdx_val {k : ℕ} :
    ∀ (m : ℕ), m ≤ k - 1 → ∀ (z : BitString m) (s : Fin (2 ^ k)),
      ((List.ofFn z).foldlIdx (shiftRegisterROBP k).stepAt s 0).val =
        (2 ^ m * s.val + bitValNat z) % 2 ^ k
  | 0, _, _, s => by simp [bitValNat, Nat.mod_eq_of_lt s.isLt]
  | m + 1, hm, z, s => by
    have hinit : List.ofFn z = List.ofFn (Fin.init z) ++ [z (Fin.last m)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [hinit, List.foldlIdx_append, List.length_ofFn, Nat.zero_add, List.foldlIdx_cons,
      List.foldlIdx_nil]
    have hprev := shiftRegister_foldlIdx_val m (by omega) (Fin.init z) s
    have hmlt : m < k - 1 := by omega
    dsimp only [ReadOnceProgram.stepAt]
    rw [dite_eq_left hmlt]
    change (2 * ((List.ofFn (Fin.init z)).foldlIdx (shiftRegisterROBP k).stepAt s 0).val +
        if z (Fin.last m) then 1 else 0) % 2 ^ k =
      (2 ^ (m + 1) * s.val + (2 * bitValNat (Fin.init z) +
        if z (Fin.last m) then 1 else 0)) % 2 ^ k
    rw [hprev]
    have hmul : (2 * ((2 ^ m * s.val + bitValNat (Fin.init z)) % 2 ^ k) +
          if z (Fin.last m) then 1 else 0) % 2 ^ k =
        (2 ^ (m + 1) * s.val + (2 * bitValNat (Fin.init z) +
          if z (Fin.last m) then 1 else 0)) % 2 ^ k := by
      have h1 : (2 * ((2 ^ m * s.val + bitValNat (Fin.init z)) % 2 ^ k)) % 2 ^ k =
          (2 * (2 ^ m * s.val + bitValNat (Fin.init z))) % 2 ^ k := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.add_mod, h1, ← Nat.add_mod]
      congr 1
      rw [pow_succ']
      ring
    exact hmul

/-- **Exact `w / 2` regular non-permutation transpose-energy blowup**:
for every `k ≥ 2` (`w = 2 ^ k ≥ 4`), let `u s = (-1)^s / √(2 ^ k)`. Then `u` is a unit vector in
`1^⊥`, yet for **every** input `z : BitString (k - 1)` to the regular shift register
`shiftRegisterROBP k`, the transpose transition matrix satisfies `‖M(z)ᵀ u‖₂² = 2 ^ k / 2`. -/
theorem shiftRegisterROBP_transpose_energy_eq {k : ℕ} (hk : 2 ≤ k) (z : BitString (k - 1)) :
    let u : Fin (2 ^ k) → ℝ := fun s => (if s.val % 2 = 0 then 1 else -1) / Real.sqrt (2 ^ k)
    (∑ s, u s = 0) ∧
    (∑ s, u s ^ 2 = 1) ∧
    (∑ t, (∑ s, fnMat (fun r => (List.ofFn z).foldlIdx (shiftRegisterROBP k).stepAt r 0) s t *
        u s) ^ 2 = (2 ^ k : ℝ) / 2) := by
  intro u
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hw_pos : (0 : ℝ) < 2 ^ k := by positivity
  have hsq_pos : (0 : ℝ) < Real.sqrt (2 ^ k) := Real.sqrt_pos.mpr hw_pos
  have heven_card : #{s : Fin (2 ^ k) | s.val % 2 = 0} = 2 ^ (k - 1) := by
    let e : Fin (2 ^ (k - 1)) ↪ Fin (2 ^ k) :=
      ⟨fun i => ⟨2 * i.val, by omega⟩, fun i j h => Fin.ext (by
        have hval := congrArg Fin.val h
        dsimp only at hval
        omega)⟩
    have hmap : ({s : Fin (2 ^ k) | s.val % 2 = 0} : Finset (Fin (2 ^ k))) = univ.map e := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro hs
        refine ⟨⟨s.val / 2, by omega⟩, Fin.ext ?_⟩
        change 2 * (s.val / 2) = s.val
        omega
      · rintro ⟨i, rfl⟩
        change (2 * i.val) % 2 = 0
        omega
    rw [hmap, card_map, card_univ, Fintype.card_fin]
  have hodd_card : #{s : Fin (2 ^ k) | s.val % 2 ≠ 0} = 2 ^ (k - 1) := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ k))))
      (p := fun s : Fin (2 ^ k) => s.val % 2 = 0)
    rw [card_univ, Fintype.card_fin, heven_card] at hadd
    simp only [ne_eq]
    omega
  have hu0 : ∑ s, u s = 0 := by
    have h1 : ∑ s : Fin (2 ^ k), u s =
        (∑ s : Fin (2 ^ k), (if s.val % 2 = 0 then (1 : ℝ) else -1)) / Real.sqrt (2 ^ k) := by
      rw [sum_div]
    rw [h1]
    have h2 : ∑ s : Fin (2 ^ k), (if s.val % 2 = 0 then (1 : ℝ) else -1) = 0 := by
      have hsplit : ∑ s : Fin (2 ^ k), (if s.val % 2 = 0 then (1 : ℝ) else -1) =
          (#{s : Fin (2 ^ k) | s.val % 2 = 0} : ℝ) -
            (#{s : Fin (2 ^ k) | s.val % 2 ≠ 0} : ℝ) := by
        rw [← sum_filter_add_sum_filter_not univ (fun s : Fin (2 ^ k) => s.val % 2 = 0)]
        have ha : ∑ s ∈ univ.filter (fun s : Fin (2 ^ k) => s.val % 2 = 0),
            (if s.val % 2 = 0 then (1 : ℝ) else -1) =
            (#{s : Fin (2 ^ k) | s.val % 2 = 0} : ℝ) := by
          rw [sum_congr rfl fun s hs => ite_eq_left (mem_filter.mp hs).2, sum_const, nsmul_eq_mul,
            mul_one]
        have hb : ∑ s ∈ univ.filter (fun s : Fin (2 ^ k) => ¬ s.val % 2 = 0),
            (if s.val % 2 = 0 then (1 : ℝ) else -1) =
            -(#{s : Fin (2 ^ k) | s.val % 2 ≠ 0} : ℝ) := by
          rw [sum_congr rfl fun s hs => ite_eq_right (mem_filter.mp hs).2, sum_const, nsmul_eq_mul]
          ring
        rw [ha, hb]; ring
      rw [hsplit, heven_card, hodd_card, sub_self]
    rw [h2, zero_div]
  have hu_norm : ∑ s, u s ^ 2 = 1 := by
    have hterm (s : Fin (2 ^ k)) : u s ^ 2 = 1 / (2 ^ k : ℝ) := by
      dsimp only [u]
      rw [div_pow, Real.sq_sqrt hw_pos.le]
      split_ifs <;> norm_num
    simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  refine ⟨hu0, hu_norm, ?_⟩
  let Z : ℕ := bitValNat z
  have hZlt : Z < 2 ^ (k - 1) := bitValNat_lt z
  let t₀ : Fin (2 ^ k) := ⟨Z, by omega⟩
  let t₁ : Fin (2 ^ k) := ⟨Z + 2 ^ (k - 1), by omega⟩
  have ht_ne : t₀ ≠ t₁ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [t₀, t₁] at hv
    have : 0 < 2 ^ (k - 1) := by positivity
    omega
  have hmap_val (s : Fin (2 ^ k)) :
      (List.ofFn z).foldlIdx (shiftRegisterROBP k).stepAt s 0 =
        if s.val % 2 = 0 then t₀ else t₁ := by
    apply Fin.ext
    rw [shiftRegister_foldlIdx_val (k - 1) le_rfl z s]
    by_cases hs : s.val % 2 = 0
    · rw [ite_eq_left hs]
      dsimp only [t₀, Z]
      set q := s.val / 2
      have hq : s.val = 2 * q := by omega
      have hdiv : 2 ^ (k - 1) * s.val = q * 2 ^ k := by
        calc 2 ^ (k - 1) * s.val = 2 ^ (k - 1) * (2 * q) := by rw [hq]
          _ = q * (2 * 2 ^ (k - 1)) := by ring
          _ = q * 2 ^ k := by rw [hpow]
      rw [hdiv, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right hs]
      dsimp only [t₁, Z]
      set q := s.val / 2
      have hq : s.val = 2 * q + 1 := by omega
      have hdiv : 2 ^ (k - 1) * s.val = q * 2 ^ k + 2 ^ (k - 1) := by
        calc 2 ^ (k - 1) * s.val = 2 ^ (k - 1) * (2 * q + 1) := by rw [hq]
          _ = q * (2 * 2 ^ (k - 1)) + 2 ^ (k - 1) := by ring
          _ = q * 2 ^ k + 2 ^ (k - 1) := by rw [hpow]
      rw [hdiv, show q * 2 ^ k + 2 ^ (k - 1) + bitValNat z =
          q * 2 ^ k + (bitValNat z + 2 ^ (k - 1)) by omega,
        Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hcol (t : Fin (2 ^ k)) :
      ∑ s, fnMat (fun r => (List.ofFn z).foldlIdx (shiftRegisterROBP k).stepAt r 0) s t * u s =
        if t = t₀ then (2 ^ (k - 1) : ℝ) / Real.sqrt (2 ^ k)
        else if t = t₁ then -((2 ^ (k - 1) : ℝ) / Real.sqrt (2 ^ k))
        else 0 := by
    simp_rw [fnMat, hmap_val]
    split_ifs with h0 h1
    · subst h0
      have hterm (s : Fin (2 ^ k)) :
          (if (if s.val % 2 = 0 then t₀ else t₁) = t₀ then (1 : ℝ) else 0) * u s =
            if s.val % 2 = 0 then 1 / Real.sqrt (2 ^ k) else 0 := by
        by_cases hs : s.val % 2 = 0 <;> simp [hs, u, ht_ne.symm]
      simp_rw [hterm, ← sum_filter, sum_const, nsmul_eq_mul, heven_card]
      push_cast
      ring
    · subst h1
      have hterm (s : Fin (2 ^ k)) :
          (if (if s.val % 2 = 0 then t₀ else t₁) = t₁ then (1 : ℝ) else 0) * u s =
            if s.val % 2 ≠ 0 then -1 / Real.sqrt (2 ^ k) else 0 := by
        by_cases hs : s.val % 2 = 0 <;> simp [hs, u, ht_ne]
      simp_rw [hterm, ← sum_filter, sum_const, nsmul_eq_mul, hodd_card]
      push_cast
      ring
    · refine sum_eq_zero fun s _ => ?_
      by_cases hs : s.val % 2 = 0 <;> simp [hs, Ne.symm h0, Ne.symm h1]
  simp_rw [hcol]
  have hsum_two : ∑ t : Fin (2 ^ k),
      (if t = t₀ then (2 ^ (k - 1) : ℝ) / Real.sqrt (2 ^ k)
       else if t = t₁ then -((2 ^ (k - 1) : ℝ) / Real.sqrt (2 ^ k))
       else 0) ^ 2 =
      ((2 ^ (k - 1) : ℝ) / Real.sqrt (2 ^ k)) ^ 2 +
        (-((2 ^ (k - 1) : ℝ) / Real.sqrt (2 ^ k))) ^ 2 := by
    rw [Finset.sum_eq_add t₀ t₁ ht_ne]
    · simp [ht_ne.symm]
    · intro t _ ht; simp [ht.1, ht.2]
    · intro h; exact absurd (mem_univ t₀) h
    · intro h; exact absurd (mem_univ t₁) h
  rw [hsum_two, neg_sq, div_pow, Real.sq_sqrt hw_pos.le]
  have hpowR : (2 : ℝ) * (2 ^ (k - 1) : ℝ) = (2 ^ k : ℝ) := by exact_mod_cast hpow
  field_simp
  nlinarith [hpowR]

end Cslib.Crypto.PRG.INW
