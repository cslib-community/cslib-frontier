/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Rank
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Computability.Communication.DistinctRows
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Sheppard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Root-of-rank upper bound for deterministic communication complexity

This file establishes the square-root-of-rank upper bound on deterministic two-party communication
complexity, advancing the log-rank conjecture interface in
`CslibFrontier.Computability.Communication.Rank`.

The proof combines two independent components:

1. **Nisan–Wigderson rank-halving compiler over any field** [NisanWigderson1995, Theorem 2]:
   By `Matrix.rank_submatrix_add_le_of_eq_const`
   (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank`), if a matrix `M` over a field `K` is
   constant on a rectangle `A × B`, then restricting `M` to the horizontal strip `A × Y` and the
   vertical strip `X × B` yields ranks summing to at most `rank M + 1`, so at least one strip has
   rank at most `(rank M + 1) / 2`. `SubmatrixMonoDensity K f Φ` records the single-function
   submatrix-hereditary property that every nonempty submatrix `S × T` of `f` admits a
   monochromatic rectangle of density at least `2 ^ (-Φ r)` for `r = rank_K (M_f|_{S × T})`.
   Deduplicating rows and columns via injective representatives reduces the matrix size to at most
   `2 ^ r × 2 ^ r` while preserving `SubmatrixMonoDensity`, so greedily peeling strips exhausts
   the matrix in at most `2 * r * 2 ^ (Φ r)` steps and compiles `SubmatrixMonoDensity K f Φ` into
   a deterministic protocol via the rank-halving recurrence
   (`ecomplexityFun_le_of_submatrixMonoDensity_rec`) or its flat `⌈log₂ r⌉` corollary
   (`ecomplexityFun_le_of_submatrixMonoDensity`).

2. **Large monochromatic rectangles via SVD and Gaussian hyperplane rounding**:
   For a `{0, 1}` matrix of rank `r` and `1`-density `p ≤ 1 / 2`, the singular value decomposition
   obtained from the spectral theorem on `M * Mᵀ` yields a balanced vector factorization
   `M x y = ⟪a x, b y⟫` with average squared norm at most `√(p * r)`. Discarding the heavy quarter
   of rows and columns by Markov's inequality either forces `M = 0` immediately (when
   `4 √(p * r) < 1`) or embeds the remaining vectors onto the sphere of radius `L = √(4 √(p * r))`.
   Drawing `T = ⌈3 π (ln 2) L²⌉` independent standard Gaussian hyperplanes and applying Sheppard's
   exact formula (`ProbabilityTheory.measureReal_stdGaussian_zero_mem_uIoc_eq_arccos`
   [Sheppard1899]) cuts the `1`-density below `p / 2` while retaining density at least
   `2 ^ (-(2 * T + 5))`. Iterating until termination gives a geometric sum of exponents bounded by
   `323 * Nat.sqrt r` (`exists_monochromatic_rectangle_of_rank`), matching the `2 ^ (-O(√r))`
   density bound of [SudakovTomon2025, Theorem 1.1] and strengthening the `2 ^ (-O(√r log r))`
   bound of [Lovett2016] via a self-contained SVD and Sheppard Gaussian hyperplane rounding proof
   (rather than Sudakov–Tomon's SDP discrepancy proof).

Combining the geometric `O(√r)` monochromatic rectangle density with the Nisan–Wigderson
rank-halving recurrence (`ecomplexityFun_le_of_submatrixMonoDensity_rec`) yields an unconditional
deterministic communication protocol of depth at most `8000 * Nat.sqrt r`
(`ecomplexityFun_le_sqrt_rank`), matching the `O(√r)` bound of [SudakovTomon2025, Theorem 1.1 and
§1] and strengthening the `O(√r log r)` upper bound of [Lovett2016, Theorem 1.1].

## Scope

* Deterministic two-party communication complexity `Protocol.ecomplexityFun` of total Boolean
  functions on finite domains with respect to real rank `(communicationMatrix ℝ f).rank`.
* Explicit, unoptimized constants (`323` for monochromatic rectangle log-density, `8000` for
  protocol depth) chosen for clean algebraic verification rather than tightness.
* Section `LovettSheppard` proves the `2 ^ (-O(√r))` monochromatic rectangle bound by a
  self-contained SVD and Sheppard Gaussian hyperplane rounding argument, rather than the matrix
  discrepancy SDP bound of [SudakovTomon2025, Theorem 1.2].

## Main definitions

* `Cslib.Communication.SubmatrixMonoDensity`: submatrix-hereditary monochromatic rectangle density
  over a field `K`.

## Main results

* `Cslib.Communication.ecomplexityFun_le_of_submatrixMonoDensity_rec`,
  `Cslib.Communication.ecomplexityFun_le_of_submatrixMonoDensity`: submatrix-hereditary
  Nisan–Wigderson rank-halving compilers over any field `K` [NisanWigderson1995, Theorem 2].
* `Cslib.Communication.ecomplexityFun_le_of_rank_area` (original extension) charges each
  branch against the actual rank and area of the remaining submatrix.
* `Cslib.Communication.exists_monochromatic_rectangle_of_rank`: every Boolean function of real
  rank `r` has a monochromatic rectangle of density at least `2 ^ (-(323 * Nat.sqrt r))`
  [SudakovTomon2025, Theorem 1.1].
* `Cslib.Communication.ecomplexityFun_le_sqrt_rank`: every Boolean function of real rank `r` has
  deterministic communication complexity at most `8000 * Nat.sqrt r`
  [SudakovTomon2025, Theorem 1.1][Lovett2016, Theorem 1.1].

## References

* [N. Nisan and A. Wigderson, *On Rank vs. Communication Complexity*][NisanWigderson1995]
* [S. Lovett, *Communication is Bounded by Root of Rank*][Lovett2016]
* [B. Sudakov and I. Tomon, *Matrix Discrepancy and the Log-Rank Conjecture*][SudakovTomon2025]
* [W. F. Sheppard, *On the application of the theory of error to cases of normal distribution
  and normal correlation*][Sheppard1899]
* [L. Lovász and M. Saks, *Communication complexity and combinatorial lattice
  theory*][LovaszSaks1993]
-/

public section

namespace Cslib.Communication

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace Interval

/-! ### Nisan–Wigderson rank-halving compiler -/

section NisanWigderson

/-- A Boolean function `f : X → Y → Bool` satisfies `SubmatrixMonoDensity K f Φ` when every
nonempty submatrix `S × T` admits a monochromatic subrectangle `A × B ⊆ S × T` of density at least
`2 ^ (-Φ r)`, where `r` is the rank over `K` of `f` restricted to `S × T`. -/
@[expose] def SubmatrixMonoDensity (K : Type*) [Field K] {X Y : Type*}
    (f : X → Y → Bool) (Φ : ℕ → ℕ) : Prop :=
  ∀ (S : Finset X) (T : Finset Y), S.Nonempty → T.Nonempty →
    ∃ (A : Finset X) (B : Finset Y) (b : Bool),
      A ⊆ S ∧ B ⊆ T ∧ (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧
      #S * #T ≤
        #A * #B * 2 ^ Φ (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank

/-- Injectively pulling back a submatrix along row and column embeddings preserves `K`-rank. -/
private theorem rank_submatrix_image_eq {K : Type*} [Field K] {X Y X' Y' : Type*}
    {f : X → Y → Bool} {g : X' → Y' → Bool} {repX : X' → X} {repY : Y' → Y}
    (hrepX : Function.Injective repX) (hrepY : Function.Injective repY)
    (hfg : ∀ x' y', g x' y' = f (repX x') (repY y'))
    (S' : Finset X') (T' : Finset Y') [DecidableEq X] [DecidableEq Y] :
    (communicationMatrix K fun (x : S'.image repX) (y : T'.image repY) => f x.val y.val).rank =
      (communicationMatrix K fun (x' : S') (y' : T') => g x'.val y'.val).rank := by
  let toS : S' → S'.image repX := fun x' => ⟨repX x'.val, Finset.mem_image_of_mem repX x'.property⟩
  let toT : T' → T'.image repY := fun y' => ⟨repY y'.val, Finset.mem_image_of_mem repY y'.property⟩
  have htoS : Function.Bijective toS :=
    ⟨fun _ _ h => Subtype.ext (hrepX (congrArg Subtype.val h)), fun x => by
      obtain ⟨x', hx', hxeq⟩ := Finset.mem_image.mp x.property
      exact ⟨⟨x', hx'⟩, Subtype.ext hxeq⟩⟩
  have htoT : Function.Bijective toT :=
    ⟨fun _ _ h => Subtype.ext (hrepY (congrArg Subtype.val h)), fun y => by
      obtain ⟨y', hy', hyeq⟩ := Finset.mem_image.mp y.property
      exact ⟨⟨y', hy'⟩, Subtype.ext hyeq⟩⟩
  let eS : S' ≃ S'.image repX := Equiv.ofBijective toS htoS
  let eT : T' ≃ T'.image repY := Equiv.ofBijective toT htoT
  have h1 : (communicationMatrix K fun (x' : S') (y' : T') => g x'.val y'.val) =
      (communicationMatrix K fun (x : S'.image repX) (y : T'.image repY) =>
        f x.val y.val).submatrix eS eT := by
    ext x' y'
    simp only [communicationMatrix_apply, Matrix.submatrix_apply, eS, eT, Equiv.ofBijective_apply,
      toS, toT, hfg]
  have h2 : (communicationMatrix K fun (x : S'.image repX) (y : T'.image repY) => f x.val y.val) =
      (communicationMatrix K fun (x' : S') (y' : T') => g x'.val y'.val).submatrix
        eS.symm eT.symm := by
    ext x y
    simp only [communicationMatrix_apply, Matrix.submatrix_apply]
    have hx : repX (eS.symm x).val = x.val := congrArg Subtype.val (eS.apply_symm_apply x)
    have hy : repY (eT.symm y).val = y.val := congrArg Subtype.val (eT.apply_symm_apply y)
    rw [hfg, hx, hy]
  exact le_antisymm (h2 ▸ Matrix.rank_submatrix_le _ _ _) (h1 ▸ Matrix.rank_submatrix_le _ _ _)

private theorem card_filter_mem_image_eq {X X' : Type*} [DecidableEq X] {rep : X' → X}
    (hrep : Function.Injective rep) {S' : Finset X'} {A : Finset X} (hA : A ⊆ S'.image rep) :
    #(S'.filter fun x' => rep x' ∈ A) = #A := by
  have him : (S'.filter fun x' => rep x' ∈ A).image rep = A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x', ⟨_, hxA⟩, rfl⟩
      exact hxA
    · intro hxA
      obtain ⟨x', hx'S', rfl⟩ := Finset.mem_image.mp (hA hxA)
      exact ⟨x', ⟨hx'S', hxA⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ hrep, him]

/-- Pulling back a Boolean function along injective row and column maps preserves
`SubmatrixMonoDensity`. -/
private theorem SubmatrixMonoDensity.comap_injective {K : Type*} [Field K]
    {X Y X' Y' : Type*} {f : X → Y → Bool} {g : X' → Y' → Bool} {Φ : ℕ → ℕ}
    (hmono : SubmatrixMonoDensity K f Φ) {repX : X' → X} {repY : Y' → Y}
    (hrepX : Function.Injective repX) (hrepY : Function.Injective repY)
    (hfg : ∀ x' y', g x' y' = f (repX x') (repY y')) :
    SubmatrixMonoDensity K g Φ := by
  classical
  intro S' T' hS' hT'
  obtain ⟨A, B, b, hAS, hBT, hconst, hdens⟩ :=
    hmono (S'.image repX) (T'.image repY) (hS'.image repX) (hT'.image repY)
  refine ⟨S'.filter fun x' => repX x' ∈ A, T'.filter fun y' => repY y' ∈ B, b,
    Finset.filter_subset _ _, Finset.filter_subset _ _, fun x' hx' y' hy' => ?_, ?_⟩
  · rw [hfg]
    exact hconst (repX x') (Finset.mem_filter.mp hx').2 (repY y') (Finset.mem_filter.mp hy').2
  · rw [card_filter_mem_image_eq hrepX hAS, card_filter_mem_image_eq hrepY hBT,
      ← Finset.card_image_of_injective S' hrepX, ← Finset.card_image_of_injective T' hrepY,
      ← rank_submatrix_image_eq hrepX hrepY hfg S' T']
    exact hdens

/-- Deduplicating rows and columns of a Boolean function of `K`-rank `r` produces an injective
submatrix on `Fin m × Fin n` with `m, n ≤ 2 ^ r` and `K`-rank at most `r`. -/
private theorem exists_dedup_injective_field (K : Type*) [Field K]
    {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool) :
    ∃ (m n : ℕ) (a : X → Fin m) (b : Y → Fin n) (repX : Fin m → X) (repY : Fin n → Y)
      (g : Fin m → Fin n → Bool),
      m ≤ 2 ^ (communicationMatrix K f).rank ∧
      n ≤ 2 ^ (communicationMatrix K f).rank ∧
      (communicationMatrix K g).rank ≤ (communicationMatrix K f).rank ∧
      Function.Injective repX ∧ Function.Injective repY ∧
      (∀ x y, f x y = g (a x) (b y)) ∧
      (∀ i j, g i j = f (repX i) (repY j)) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  set r := (communicationMatrix K f).rank
  let Rset : Finset (Y → Bool) := Finset.univ.image f
  have hRcard : #Rset ≤ 2 ^ r := card_image_le_two_pow_rank K f
  have hRpre : ∀ u : Rset, ∃ x : X, f x = u.val := fun u => by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp u.property
    exact ⟨x, hx⟩
  choose repR hrepR using hRpre
  let f₁ : Rset → Y → Bool := fun u y => u.val y
  have hf₁_sub : communicationMatrix K f₁ = (communicationMatrix K f).submatrix repR id := by
    ext u y
    simp only [communicationMatrix_apply, Matrix.submatrix_apply, id_eq, f₁, hrepR u]
  have hf₁_rank : (communicationMatrix K f₁).rank ≤ r := by
    rw [hf₁_sub]
    exact Matrix.rank_submatrix_le _ _ _
  let f₁T : Y → Rset → Bool := fun y u => f₁ u y
  have hf₁T_rank : (communicationMatrix K f₁T).rank ≤ r := by
    have hT : communicationMatrix K f₁T = (communicationMatrix K f₁)ᵀ := rfl
    rw [hT, Matrix.rank_transpose]
    exact hf₁_rank
  let Cset : Finset (Rset → Bool) := Finset.univ.image f₁T
  have hCcard : #Cset ≤ 2 ^ r :=
    (card_image_le_two_pow_rank K f₁T).trans (Nat.pow_le_pow_right (by norm_num) hf₁T_rank)
  have hCpre : ∀ v : Cset, ∃ y : Y, f₁T y = v.val := fun v => by
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp v.property
    exact ⟨y, hy⟩
  choose repC hrepC using hCpre
  let eX : Rset ≃ Fin #Rset := Fintype.equivFinOfCardEq (Fintype.card_coe Rset)
  let eY : Cset ≃ Fin #Cset := Fintype.equivFinOfCardEq (Fintype.card_coe Cset)
  let repX : Fin #Rset → X := fun i => repR (eX.symm i)
  let repY : Fin #Cset → Y := fun j => repC (eY.symm j)
  let g : Fin #Rset → Fin #Cset → Bool := fun i j => (eY.symm j).val (eX.symm i)
  have hfg_rep : ∀ i j, g i j = f (repX i) (repY j) := fun i j => by
    have h1 : f (repX i) (repY j) = f₁T (repY j) (eX.symm i) := by
      simp only [repX, f₁T, f₁, hrepR]
    rw [h1, show repY j = repC (eY.symm j) from rfl, hrepC]
  have hrepX_inj : Function.Injective repX := fun i₁ i₂ h => by
    have hf_eq : f (repX i₁) = f (repX i₂) := congrArg f h
    have hu_eq : (eX.symm i₁).val = (eX.symm i₂).val := by
      simpa only [repX, hrepR] using hf_eq
    exact eX.symm.injective (Subtype.ext hu_eq)
  have hrepY_inj : Function.Injective repY := fun j₁ j₂ h => by
    have hf_eq : f₁T (repY j₁) = f₁T (repY j₂) := congrArg f₁T h
    have hv_eq : (eY.symm j₁).val = (eY.symm j₂).val := by
      simpa only [repY, hrepC] using hf_eq
    exact eY.symm.injective (Subtype.ext hv_eq)
  refine ⟨#Rset, #Cset,
    fun x => eX ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩,
    fun y => eY ⟨f₁T y, Finset.mem_image_of_mem f₁T (Finset.mem_univ y)⟩,
    repX, repY, g, hRcard, hCcard, ?_, hrepX_inj, hrepY_inj, ?_, hfg_rep⟩
  · have hg_sub : communicationMatrix K g = (communicationMatrix K f).submatrix repX repY := by
      ext i j
      simp only [communicationMatrix_apply, Matrix.submatrix_apply, hfg_rep]
    rw [hg_sub]
    exact Matrix.rank_submatrix_le _ _ _
  · intro x y
    simp only [g, Equiv.symm_apply_apply, f₁T, f₁]

/-- Potential-decay step for greedy strip peeling: if `a' * invD ≤ a * (invD - 1)` and
`a * ((invD - 1) / invD) ^ (k + 1) < 1`, then `a' * ((invD - 1) / invD) ^ k < 1`. -/
private theorem peel_pot_lt_one {a a' invD k : ℕ} (hinv : 1 ≤ invD)
    (hdec : a' * invD ≤ a * (invD - 1))
    (hpot : (a : ℝ) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ (k + 1) < 1) :
    (a' : ℝ) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ k < 1 := by
  have hpos : (0 : ℝ) < invD := by positivity
  have hfrac : (0 : ℝ) ≤ ((invD - 1 : ℕ) : ℝ) / (invD : ℝ) := by positivity
  have hstep : (a' : ℝ) ≤ (a : ℝ) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hpos]
    cast_linarith [hdec]
  calc (a' : ℝ) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ k
      ≤ (a : ℝ) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) *
          (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right hstep (pow_nonneg hfrac k)
    _ = (a : ℝ) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ (k + 1) := by rw [pow_succ', mul_assoc]
    _ < 1 := hpot

/-- For any `invD ≥ 1`, `((invD - 1) / invD) ^ invD < 1 / 2`. -/
private theorem div_pow_lt_half {invD : ℕ} (hinv : 1 ≤ invD) :
    (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ invD < 1 / 2 := by
  have hpos : (0 : ℝ) < invD := by positivity
  have hsub : ((invD - 1 : ℕ) : ℝ) / (invD : ℝ) = 1 - (invD : ℝ)⁻¹ := by
    rw [Nat.cast_sub hinv, Nat.cast_one, sub_div, div_self hpos.ne', one_div]
  have hle : ((invD - 1 : ℕ) : ℝ) / (invD : ℝ) ≤ Real.exp (-(invD : ℝ)⁻¹) := by
    rw [hsub, sub_eq_add_neg, add_comm]
    exact Real.add_one_le_exp _
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  exact (pow_le_pow_left₀ (by positivity) hle invD).trans_lt (by real_log [he])

/-- Removing a subset `A ⊆ S` with `#S ≤ #A * invD` shrinks `#S` by `(invD - 1) / invD`. -/
private theorem card_sdiff_mul_le_of_le_mul {α : Type*} [DecidableEq α] {S A : Finset α}
    {invD : ℕ} (hinv : 1 ≤ invD) (hAS : A ⊆ S) (hA : #S ≤ #A * invD) :
    #(S \ A) * invD ≤ #S * (invD - 1) := by
  have hcard : #(S \ A) + #A = #S := Finset.card_sdiff_add_card_eq_card hAS
  have hmul : #(S \ A) * invD + #A * invD = #S * invD := by rw [← add_mul, hcard]
  have hmul2 : #S * (invD - 1) + #S = #S * invD := by
    rw [← mul_add_one, Nat.sub_add_cancel hinv]
  omega

/-- Prepending a horizontal strip `(A, T)` to a strip peeling of `(S \ A) × T`. -/
private theorem strip_peeling_cons_row {m n k : ℕ} {S A : Finset (Fin m)} {T : Finset (Fin n)}
    [DecidableEq (Fin m)] {idxA' : Fin m → Fin (k + 1)} {idxB' : Fin n → Fin (k + 1)}
    {stripA' : Fin k → Finset (Fin m)} {stripB' : Fin k → Finset (Fin n)}
    (hcov : ∀ x ∈ S \ A, ∀ y ∈ T,
      (∃ h : (idxA' x).val < k, (idxA' x).val < (idxB' y).val ∧
        x ∈ stripA' ⟨(idxA' x).val, h⟩ ∧ y ∈ stripB' ⟨(idxA' x).val, h⟩) ∨
      (∃ h : (idxB' y).val < k, (idxB' y).val < (idxA' x).val ∧
        x ∈ stripA' ⟨(idxB' y).val, h⟩ ∧ y ∈ stripB' ⟨(idxB' y).val, h⟩)) :
    let idxA : Fin m → Fin (k + 2) := fun x => if x ∈ A then 0 else (idxA' x).succ
    let idxB : Fin n → Fin (k + 2) := fun y => (idxB' y).succ
    let stripA : Fin (k + 1) → Finset (Fin m) := Fin.cons A stripA'
    let stripB : Fin (k + 1) → Finset (Fin n) := Fin.cons T stripB'
    ∀ x ∈ S, ∀ y ∈ T,
      (∃ h : (idxA x).val < k + 1, (idxA x).val < (idxB y).val ∧
        x ∈ stripA ⟨(idxA x).val, h⟩ ∧ y ∈ stripB ⟨(idxA x).val, h⟩) ∨
      (∃ h : (idxB y).val < k + 1, (idxB y).val < (idxA x).val ∧
        x ∈ stripA ⟨(idxB y).val, h⟩ ∧ y ∈ stripB ⟨(idxB y).val, h⟩) := by
  intro idxA idxB stripA stripB x hx y hy
  by_cases hxA : x ∈ A
  · left
    exact ⟨by simp [idxA, hxA], by simp [idxA, idxB, hxA], by simp [idxA, stripA, hxA],
      by simp [idxA, stripB, hxA, hy]⟩
  · rcases hcov x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩) y hy with
      ⟨hlt, hord, h1, h2⟩ | ⟨hlt, hord, h1, h2⟩
    · left
      refine ⟨by simpa [idxA, hxA] using Nat.succ_lt_succ hlt,
        by simpa [idxA, idxB, hxA] using Nat.succ_lt_succ hord, ?_, ?_⟩
      · simp only [idxA, stripA, hxA, ↓reduceIte, Fin.val_succ]
        exact h1
      · simp only [idxA, stripB, hxA, ↓reduceIte, Fin.val_succ]
        exact h2
    · right
      refine ⟨Nat.succ_lt_succ hlt, by simpa [idxA, idxB, hxA] using Nat.succ_lt_succ hord, ?_, ?_⟩
      · simp only [idxB, stripA, Fin.val_succ]
        exact h1
      · simp only [idxB, stripB, Fin.val_succ]
        exact h2

/-- Prepending a vertical strip `(S, B)` to a strip peeling of `S × (T \ B)`. -/
private theorem strip_peeling_cons_col {m n k : ℕ} {S : Finset (Fin m)} {T B : Finset (Fin n)}
    [DecidableEq (Fin n)] {idxA' : Fin m → Fin (k + 1)} {idxB' : Fin n → Fin (k + 1)}
    {stripA' : Fin k → Finset (Fin m)} {stripB' : Fin k → Finset (Fin n)}
    (hcov : ∀ x ∈ S, ∀ y ∈ T \ B,
      (∃ h : (idxA' x).val < k, (idxA' x).val < (idxB' y).val ∧
        x ∈ stripA' ⟨(idxA' x).val, h⟩ ∧ y ∈ stripB' ⟨(idxA' x).val, h⟩) ∨
      (∃ h : (idxB' y).val < k, (idxB' y).val < (idxA' x).val ∧
        x ∈ stripA' ⟨(idxB' y).val, h⟩ ∧ y ∈ stripB' ⟨(idxB' y).val, h⟩)) :
    let idxA : Fin m → Fin (k + 2) := fun x => (idxA' x).succ
    let idxB : Fin n → Fin (k + 2) := fun y => if y ∈ B then 0 else (idxB' y).succ
    let stripA : Fin (k + 1) → Finset (Fin m) := Fin.cons S stripA'
    let stripB : Fin (k + 1) → Finset (Fin n) := Fin.cons B stripB'
    ∀ x ∈ S, ∀ y ∈ T,
      (∃ h : (idxA x).val < k + 1, (idxA x).val < (idxB y).val ∧
        x ∈ stripA ⟨(idxA x).val, h⟩ ∧ y ∈ stripB ⟨(idxA x).val, h⟩) ∨
      (∃ h : (idxB y).val < k + 1, (idxB y).val < (idxA x).val ∧
        x ∈ stripA ⟨(idxB y).val, h⟩ ∧ y ∈ stripB ⟨(idxB y).val, h⟩) := by
  intro idxA idxB stripA stripB x hx y hy
  by_cases hyB : y ∈ B
  · right
    exact ⟨by simp [idxB, hyB], by simp [idxA, idxB, hyB], by simp [idxB, stripA, hyB, hx],
      by simp [idxB, stripB, hyB]⟩
  · rcases hcov x hx y (Finset.mem_sdiff.mpr ⟨hy, hyB⟩) with
      ⟨hlt, hord, h1, h2⟩ | ⟨hlt, hord, h1, h2⟩
    · left
      refine ⟨Nat.succ_lt_succ hlt, by simpa [idxA, idxB, hyB] using Nat.succ_lt_succ hord, ?_, ?_⟩
      · simp only [idxA, stripA, Fin.val_succ]
        exact h1
      · simp only [idxA, stripB, Fin.val_succ]
        exact h2
    · right
      refine ⟨by simpa [idxB, hyB] using Nat.succ_lt_succ hlt,
        by simpa [idxA, idxB, hyB] using Nat.succ_lt_succ hord, ?_, ?_⟩
      · simp only [idxB, stripA, hyB, ↓reduceIte, Fin.val_succ]
        exact h1
      · simp only [idxB, stripB, hyB, ↓reduceIte, Fin.val_succ]
        exact h2

/-- Constant-block strip rank split specialized to `communicationMatrix K` on `S × T`. -/
private theorem strip_rank_split_comm {K : Type*} [Field K] {m n r : ℕ}
    (f : Fin m → Fin n → Bool) {S A : Finset (Fin m)} {T B : Finset (Fin n)} {b : Bool}
    (hAS : A ⊆ S) (hBT : B ⊆ T) (hconst : ∀ x ∈ A, ∀ y ∈ B, f x y = b)
    (hrank : (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank ≤ r) :
    (communicationMatrix K fun (x : A) (y : T) => f x.val y.val).rank +
      (communicationMatrix K fun (x : S) (y : B) => f x.val y.val).rank ≤ r + 1 := by
  let M_ST : Matrix S T K := communicationMatrix K fun (x : S) (y : T) => f x.val y.val
  let A_S : Set S := {x : S | x.val ∈ A}
  let B_T : Set T := {y : T | y.val ∈ B}
  have hsplit : (M_ST.submatrix (Subtype.val : A_S → S) id).rank +
      (M_ST.submatrix id (Subtype.val : B_T → T)).rank ≤ r + 1 := by
    refine (Matrix.rank_submatrix_add_le_of_eq_const M_ST A_S B_T
      (if b then 1 else 0) ?_).trans (Nat.add_le_add_right hrank 1)
    intro x hx y hy
    simp only [M_ST, communicationMatrix_apply, hconst x.val hx y.val hy]
  have hAT : (communicationMatrix K fun (x : A) (y : T) => f x.val y.val).rank ≤
      (M_ST.submatrix (Subtype.val : A_S → S) id).rank :=
    Matrix.rank_submatrix_le (M_ST.submatrix (Subtype.val : A_S → S) id)
      (fun x : A => (⟨⟨x.val, hAS x.property⟩, x.property⟩ : A_S)) id
  have hSB : (communicationMatrix K fun (x : S) (y : B) => f x.val y.val).rank ≤
      (M_ST.submatrix id (Subtype.val : B_T → T)).rank :=
    Matrix.rank_submatrix_le (M_ST.submatrix id (Subtype.val : B_T → T))
      id (fun y : B => (⟨⟨y.val, hBT y.property⟩, y.property⟩ : B_T))
  omega

/-- Peeling a subset `A ⊆ S` from a dense rectangle `A × B ⊆ S × T` shrinks the peeling potential
by `(invD - 1) / invD`. -/
private theorem peel_pot_sdiff_lt_one {α β : Type*} [DecidableEq α] {A S : Finset α}
    {B T : Finset β} {invD k : ℕ} (hinv : 1 ≤ invD) (hA_sub : A ⊆ S) (hB_sub : B ⊆ T)
    (hTne : T.Nonempty) (hdens : #S * #T ≤ #A * #B * invD)
    (hpot : ((#S * #T : ℕ) : ℝ) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ (k + 1) < 1) :
    ((#(S \ A) * #T : ℕ) : ℝ) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ k < 1 := by
  have hA_ge : #S ≤ #A * invD := Nat.le_of_mul_le_mul_right
    (hdens.trans (by
      calc #A * #B * invD ≤ #A * #T * invD :=
            Nat.mul_le_mul_right invD (Nat.mul_le_mul_left #A (Finset.card_le_card hB_sub))
        _ = (#A * invD) * #T := by ring)) (Finset.card_pos.mpr hTne)
  refine peel_pot_lt_one hinv ?_ hpot
  calc #(S \ A) * #T * invD = (#(S \ A) * invD) * #T := by ring
    _ ≤ (#S * (invD - 1)) * #T :=
        Nat.mul_le_mul_right #T (card_sdiff_mul_le_of_le_mul hinv hA_sub hA_ge)
    _ = #S * #T * (invD - 1) := by ring

/-- Greedy strip-peeling decomposition over any field `K` for a single function `f` whose
submatrices of `K`-rank at most `r` admit monochromatic rectangles of inverse density `≤ invD`. -/
private theorem exists_strip_peeling_field (K : Type*) [Field K] {m n r invD : ℕ}
    (hinv : 1 ≤ invD) (f : Fin m → Fin n → Bool)
    (hmono : ∀ (S : Finset (Fin m)) (T : Finset (Fin n)), S.Nonempty → T.Nonempty →
      (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank ≤ r →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (b : Bool),
        A ⊆ S ∧ B ⊆ T ∧ (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧ #S * #T ≤ #A * #B * invD) :
    ∀ (k : ℕ) (S : Finset (Fin m)) (T : Finset (Fin n)),
      (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank ≤ r →
      ((#S * #T : ℕ) : ℝ) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ k < 1 →
      ∃ (idxA : Fin m → Fin (k + 1)) (idxB : Fin n → Fin (k + 1))
        (stripA : Fin k → Finset (Fin m)) (stripB : Fin k → Finset (Fin n)),
        (∀ i : Fin k,
          (communicationMatrix K fun (x : stripA i) (y : stripB i) => f x.val y.val).rank ≤
            (r + 1) / 2) ∧
        ∀ x ∈ S, ∀ y ∈ T,
          (∃ h : (idxA x).val < k, (idxA x).val < (idxB y).val ∧
            x ∈ stripA ⟨(idxA x).val, h⟩ ∧ y ∈ stripB ⟨(idxA x).val, h⟩) ∨
          (∃ h : (idxB y).val < k, (idxB y).val < (idxA x).val ∧
            x ∈ stripA ⟨(idxB y).val, h⟩ ∧ y ∈ stripB ⟨(idxB y).val, h⟩)
  | 0, S, T, _, hpot => by
    have h0 : #S * #T = 0 := by
      rw [pow_zero, mul_one] at hpot
      have hlt : #S * #T < 1 := by exact_mod_cast hpot
      omega
    refine ⟨fun _ => 0, fun _ => 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun x hx y hy => ?_⟩
    have hpos : 0 < #S * #T :=
      Nat.mul_pos (Finset.card_pos.mpr ⟨x, hx⟩) (Finset.card_pos.mpr ⟨y, hy⟩)
    omega
  | k + 1, S, T, hrank, hpot => by
    classical
    by_cases hST : S.Nonempty ∧ T.Nonempty
    · obtain ⟨hSne, hTne⟩ := hST
      obtain ⟨A, B, b, hA_sub, hB_sub, hconst, hdens⟩ := hmono S T hSne hTne hrank
      have hsplit := strip_rank_split_comm (K := K) f hA_sub hB_sub hconst hrank
      rcases le_or_gt (communicationMatrix K fun (x : A) (y : T) => f x.val y.val).rank
          ((r + 1) / 2) with hrow | hcol
      · let S' := S \ A
        have hS'_rank : (communicationMatrix K fun (x : S') (y : T) => f x.val y.val).rank ≤ r :=
          (Matrix.rank_submatrix_le (communicationMatrix K fun (x : S) (y : T) => f x.val y.val)
            (fun x : S' => ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩) id).trans hrank
        have hpot' := peel_pot_sdiff_lt_one hinv hA_sub hB_sub hTne hdens hpot
        obtain ⟨idxA', idxB', stripA', stripB', hstrip_r, hcov⟩ :=
          exists_strip_peeling_field K hinv f hmono k S' T hS'_rank hpot'
        exact ⟨fun x => if x ∈ A then 0 else (idxA' x).succ, fun y => (idxB' y).succ,
          Fin.cons A stripA', Fin.cons T stripB', Fin.cases hrow hstrip_r,
          strip_peeling_cons_row hcov⟩
      · have hcol' : (communicationMatrix K fun (x : S) (y : B) => f x.val y.val).rank ≤
            (r + 1) / 2 := by omega
        let T' := T \ B
        have hT'_rank : (communicationMatrix K fun (x : S) (y : T') => f x.val y.val).rank ≤ r :=
          (Matrix.rank_submatrix_le (communicationMatrix K fun (x : S) (y : T) => f x.val y.val)
            id (fun y : T' => ⟨y.val, (Finset.mem_sdiff.mp y.property).1⟩)).trans hrank
        have hpot' : ((#S * #T' : ℕ) : ℝ) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ k < 1 := by
          rw [mul_comm #S #T']
          exact peel_pot_sdiff_lt_one hinv hB_sub hA_sub hSne
            (by simpa [mul_comm #T #S, mul_comm #B #A] using hdens)
            (by simpa [mul_comm #T #S] using hpot)
        obtain ⟨idxA', idxB', stripA', stripB', hstrip_r, hcov⟩ :=
          exists_strip_peeling_field K hinv f hmono k S T' hT'_rank hpot'
        exact ⟨fun x => (idxA' x).succ, fun y => if y ∈ B then 0 else (idxB' y).succ,
          Fin.cons S stripA', Fin.cons B stripB', Fin.cases hcol' hstrip_r,
          strip_peeling_cons_col hcov⟩
    · refine ⟨fun _ => 0, fun _ => 0, fun _ => ∅, fun _ => ∅, ?_, fun x hx y hy =>
        (hST ⟨⟨x, hx⟩, ⟨y, hy⟩⟩).elim⟩
      intro _
      have hzero : (communicationMatrix K fun (x : (∅ : Finset (Fin m)))
          (y : (∅ : Finset (Fin n))) => f x.val y.val) = 0 := by
        ext x
        exact (Finset.notMem_empty x.val x.property).elim
      rw [hzero, Matrix.rank_zero]
      exact Nat.zero_le _

/-- Initial potential bound for `k = 2 * r * invD` greedy peeling steps on a `≤ 2^r × 2^r` grid. -/
private theorem peel_pot_univ_lt_one {m n r invD : ℕ} (hr : 1 ≤ r) (hinv : 1 ≤ invD)
    (hm : m ≤ 2 ^ r) (hn : n ≤ 2 ^ r) :
    ((#(Finset.univ : Finset (Fin m)) * #(Finset.univ : Finset (Fin n)) : ℕ) : ℝ) *
      (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ (2 * r * invD) < 1 := by
  simp only [Finset.card_univ, Fintype.card_fin]
  have hmn : ((m * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
    have : m * n ≤ 2 ^ (2 * r) :=
      (Nat.mul_le_mul hm hn).trans (by rw [← pow_add, two_mul])
    exact_mod_cast this
  have hdec : (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ (2 * r * invD) < ((1 / 2 : ℝ) ^ (2 * r)) := by
    rw [show 2 * r * invD = invD * (2 * r) by ring, pow_mul]
    exact pow_lt_pow_left₀ (div_pow_lt_half hinv) (by positivity) (by omega)
  calc ((m * n : ℕ) : ℝ) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ (2 * r * invD)
      ≤ (2 : ℝ) ^ (2 * r) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ (2 * r * invD) :=
        mul_le_mul_of_nonneg_right hmn (by positivity)
    _ < (2 : ℝ) ^ (2 * r) * ((1 / 2 : ℝ) ^ (2 * r)) :=
        mul_lt_mul_of_pos_left hdec (by positivity)
    _ = 1 := by
        rw [← mul_pow]
        norm_num

/-- Compiling a `k`-strip peeling and per-strip protocols of depth `≤ dSub` into a protocol of
depth at most `2 * Nat.clog 2 (k + 1) + dSub`. -/
private theorem ecomplexityFun_le_of_strip_peeling {m n k dSub : ℕ} {g : Fin m → Fin n → Bool}
    (idxA : Fin m → Fin (k + 1)) (idxB : Fin n → Fin (k + 1))
    (stripA : Fin k → Finset (Fin m)) (stripB : Fin k → Finset (Fin n))
    (hcov : ∀ x ∈ (Finset.univ : Finset (Fin m)), ∀ y ∈ (Finset.univ : Finset (Fin n)),
      (∃ h : (idxA x).val < k, (idxA x).val < (idxB y).val ∧
        x ∈ stripA ⟨(idxA x).val, h⟩ ∧ y ∈ stripB ⟨(idxA x).val, h⟩) ∨
      (∃ h : (idxB y).val < k, (idxB y).val < (idxA x).val ∧
        x ∈ stripA ⟨(idxB y).val, h⟩ ∧ y ∈ stripB ⟨(idxB y).val, h⟩))
    (hstrip_prot : ∀ i : Fin k, ∃ p : Protocol (Fin m) (Fin n) Bool,
      (∀ x ∈ stripA i, ∀ y ∈ stripB i, p.run x y = g x y) ∧ p.depth ≤ dSub) :
    Protocol.ecomplexityFun g ≤ ((2 * Nat.clog 2 (k + 1) + dSub : ℕ) : ℕ∞) := by
  classical
  choose stripP hstripP_run hstripP_dep using hstrip_prot
  let bits := Nat.clog 2 (k + 1)
  obtain ⟨enc⟩ : Nonempty (Fin (k + 1) ↪ BitString bits) :=
    Function.Embedding.nonempty_of_card_le
      (by
        rw [Fintype.card_fin, BitString.card]
        exact Nat.le_pow_clog one_lt_two _)
  let dec : BitString bits → Fin (k + 1) := Function.invFun enc
  have hdec : ∀ j : Fin (k + 1), dec (enc j) = j := Function.leftInverse_invFun enc.injective
  let proto : Protocol (Fin m) (Fin n) Bool :=
    Protocol.aliceSend bits (fun x => enc (idxA x)) fun mA =>
      Protocol.bobSend bits (fun y => enc (idxB y)) fun mB =>
        let a' := dec mA
        let b' := dec mB
        if a'.val < b'.val then
          if h : a'.val < k then stripP ⟨a'.val, h⟩ else Protocol.output false
        else
          if h : b'.val < k then stripP ⟨b'.val, h⟩ else Protocol.output false
  have hrun : proto.run = g := by
    funext x y
    simp only [proto, Protocol.run_aliceSend, Protocol.run_bobSend, hdec]
    rcases hcov x (Finset.mem_univ x) y (Finset.mem_univ y) with
      ⟨hlt, hord, h1, h2⟩ | ⟨hlt, hord, h1, h2⟩
    · simp only [hord, ↓reduceIte, hlt, ↓reduceDIte]
      exact hstripP_run ⟨(idxA x).val, hlt⟩ x h1 y h2
    · have hnot : ¬ (idxA x).val < (idxB y).val := by omega
      simp only [hnot, ↓reduceIte, hlt, ↓reduceDIte]
      exact hstripP_run ⟨(idxB y).val, hlt⟩ x h1 y h2
  have hdep : proto.depth ≤ 2 * bits + dSub := by
    refine (Protocol.depth_aliceSend_le (d := bits + dSub) fun mA =>
      Protocol.depth_bobSend_le (d := dSub) fun mB => ?_).trans (by omega)
    dsimp only
    split_ifs with h1 h2 h3
    · exact hstripP_dep ⟨(dec mA).val, h2⟩
    · simp
    · exact hstripP_dep ⟨(dec mB).val, h3⟩
    · simp
  exact (Protocol.ecomplexityFun_le_depth hrun).trans (by exact_mod_cast hdep)

/-- Bit-length bound for the strip index in `2 * r * 2 ^ Φ r` peeling steps. -/
private theorem clog_peel_steps_le {r s : ℕ} (hr : 1 ≤ r) :
    Nat.clog 2 (2 * r * 2 ^ s + 1) ≤ s + Nat.clog 2 r + 2 := by
  refine Nat.clog_le_of_le_pow ?_
  have hpow : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
  have hrpow : r ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog one_lt_two r
  calc 2 * r * 2 ^ s + 1 ≤ 2 * r * 2 ^ s + 2 ^ s := Nat.add_le_add_left hpow _
    _ = (2 * r + 1) * 2 ^ s := by ring
    _ ≤ (4 * r) * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (4 * 2 ^ Nat.clog 2 r) * 2 ^ s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hrpow)
    _ = 2 ^ (s + Nat.clog 2 r + 2) := by
        rw [pow_add, pow_add]
        ring

/-- A rank-`0` communication matrix corresponds to the constant-`false` function and has
`0`-bit deterministic communication complexity. -/
private theorem ecomplexityFun_le_zero_of_rank_zero (K : Type*) [Field K] {X Y : Type*}
    [Finite Y] (f : X → Y → Bool) (hr0 : (communicationMatrix K f).rank = 0) :
    Protocol.ecomplexityFun f ≤ 0 := by
  have := Fintype.ofFinite Y
  have hzero : communicationMatrix K f = 0 := Matrix.rank_eq_zero_iff.mp hr0
  have hf : f = fun _ _ => false := funext fun x => funext fun y => by
    have hxy := congrFun (congrFun hzero x) y
    simp only [communicationMatrix_apply, Matrix.zero_apply] at hxy
    cases h : f x y
    · rfl
    · simp [h] at hxy
  rw [hf]
  exact (Protocol.ecomplexityFun_le_depth (p := Protocol.output false) rfl).trans (by simp)

/-- Lift a bounded-depth protocol on a subrectangle `A × B` to a protocol on `X × Y` agreeing with
`g` on `A × B` (falling back to a constant protocol if `A` or `B` is empty). -/
private theorem exists_protocol_on_strip {X Y : Type*} (g : X → Y → Bool)
    (A : Finset X) (B : Finset Y) (depth : ℕ)
    (hsub : A.Nonempty → B.Nonempty →
      Protocol.ecomplexityFun (fun (x : A) (y : B) => g x.val y.val) ≤ (depth : ℕ∞)) :
    ∃ p : Protocol X Y Bool,
      (∀ x ∈ A, ∀ y ∈ B, p.run x y = g x y) ∧ p.depth ≤ depth := by
  classical
  by_cases hne : A.Nonempty ∧ B.Nonempty
  · obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hne
    obtain ⟨q, hqrun, hqdep⟩ := Protocol.ecomplexityFun_le_iff.mp (hsub ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩)
    refine ⟨q.comap (fun x => if h : x ∈ A then ⟨x, h⟩ else ⟨x₀, hx₀⟩)
      (fun y => if h : y ∈ B then ⟨y, h⟩ else ⟨y₀, hy₀⟩), fun x hx y hy => ?_,
      by simpa using hqdep⟩
    simp only [Protocol.run_comap, hx, hy, ↓reduceDIte]
    exact congrFun (congrFun hqrun ⟨x, hx⟩) ⟨y, hy⟩
  · exact ⟨Protocol.output false, fun x hx y hy => (hne ⟨⟨x, hx⟩, ⟨y, hy⟩⟩).elim, by simp⟩

/-- Strong-induction core on `Type 0` domains for the submatrix-hereditary Nisan–Wigderson
rank-halving compiler over any field `K`. -/
private theorem ecomplexityFun_le_of_submatrixMonoDensity_rec_type0 (K : Type*) [Field K]
    (Φ : ℕ → ℕ) (hΦ : Monotone Φ) (d : ℕ → ℕ) (hd1 : 2 ≤ d 1)
    (hd : ∀ r ≥ 2, 2 * (Φ r + Nat.clog 2 r + 2) + d ((r + 1) / 2) ≤ d r) :
    ∀ (r : ℕ) {X Y : Type} [Finite X] [Finite Y] (f : X → Y → Bool),
      SubmatrixMonoDensity K f Φ →
      (communicationMatrix K f).rank ≤ r →
      Protocol.ecomplexityFun f ≤ (d r : ℕ∞) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro X Y _ _ f hmono hrank
    have := Fintype.ofFinite Y
    by_cases hr0 : r = 0
    · subst hr0
      exact (ecomplexityFun_le_zero_of_rank_zero K f (Nat.eq_zero_of_le_zero hrank)).trans bot_le
    · by_cases hr1 : r = 1
      · subst hr1
        calc Protocol.ecomplexityFun f
            ≤ ((communicationMatrix K f).rank + 1 : ℕ∞) := ecomplexityFun_le_rank_add_one K f
          _ ≤ (2 : ℕ∞) := by exact_mod_cast Nat.add_le_add_right hrank 1
          _ ≤ (d 1 : ℕ∞) := by exact_mod_cast hd1
      · have hr2 : 2 ≤ r := by omega
        classical
        have := Fintype.ofFinite X
        obtain ⟨m, n, a, b, repX, repY, g, hm, hn, hgrank, hrepX, hrepY, hfg, hgrep⟩ :=
          exists_dedup_injective_field K f
        have hg_mono : SubmatrixMonoDensity K g Φ := hmono.comap_injective hrepX hrepY hgrep
        refine (by
            rw [show f = fun x y => g (a x) (b y) from funext₂ hfg]
            exact Protocol.ecomplexityFun_comap_le g a b :
          Protocol.ecomplexityFun f ≤ Protocol.ecomplexityFun g).trans ?_
        set invD := 2 ^ Φ r
        have hinv : 1 ≤ invD := Nat.one_le_pow _ _ (by norm_num)
        have hmono_r : ∀ (S : Finset (Fin m)) (T : Finset (Fin n)), S.Nonempty → T.Nonempty →
            (communicationMatrix K fun (x : S) (y : T) => g x.val y.val).rank ≤ r →
            ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (b : Bool),
              A ⊆ S ∧ B ⊆ T ∧ (∀ x ∈ A, ∀ y ∈ B, g x y = b) ∧ #S * #T ≤ #A * #B * invD := by
          intro S T hS hT hSr
          obtain ⟨A, B, c, hAS, hBT, hmc, hd'⟩ := hg_mono S T hS hT
          exact ⟨A, B, c, hAS, hBT, hmc, hd'.trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by norm_num) (hΦ hSr)))⟩
        have hrank_univ : (communicationMatrix K fun (x : (Finset.univ : Finset (Fin m)))
            (y : (Finset.univ : Finset (Fin n))) => g x.val y.val).rank ≤ r :=
          (Matrix.rank_submatrix_le (communicationMatrix K g) Subtype.val Subtype.val).trans
            (hgrank.trans hrank)
        obtain ⟨idxA, idxB, stripA, stripB, hstrip_r, hcov⟩ :=
          exists_strip_peeling_field K hinv g hmono_r (2 * r * invD) Finset.univ Finset.univ
            hrank_univ (peel_pot_univ_lt_one (by omega) hinv
              (hm.trans (Nat.pow_le_pow_right (by norm_num) hrank))
              (hn.trans (Nat.pow_le_pow_right (by norm_num) hrank)))
        have hstrip_prot : ∀ i : Fin (2 * r * invD), ∃ p : Protocol (Fin m) (Fin n) Bool,
            (∀ x ∈ stripA i, ∀ y ∈ stripB i, p.run x y = g x y) ∧ p.depth ≤ d ((r + 1) / 2) :=
          fun i => exists_protocol_on_strip g (stripA i) (stripB i) (d ((r + 1) / 2)) fun _ _ =>
            ih ((r + 1) / 2) (by omega) (fun (x : stripA i) (y : stripB i) => g x.val y.val)
              (hg_mono.comap_injective Subtype.val_injective Subtype.val_injective fun _ _ => rfl)
              (hstrip_r i)
        refine
          (ecomplexityFun_le_of_strip_peeling idxA idxB stripA stripB hcov hstrip_prot).trans ?_
        have hbits : Nat.clog 2 (2 * r * invD + 1) ≤ Φ r + Nat.clog 2 r + 2 :=
          clog_peel_steps_le (s := Φ r) (by omega)
        have hstep := hd r hr2
        exact_mod_cast
          (by omega : 2 * Nat.clog 2 (2 * r * invD + 1) + d ((r + 1) / 2) ≤ d r)

/-- **Submatrix-hereditary Nisan–Wigderson rank-halving recurrence compiler** (after
[NisanWigderson1995, Theorem 2]) over any field `K`: if every nonempty submatrix of `f` of
`K`-rank `r'` contains a monochromatic rectangle of density at least `2 ^ (-Φ r')` for a monotone
`Φ`, and `d : ℕ → ℕ` satisfies `2 ≤ d 1` and
`2 * (Φ r' + ⌈log₂ r'⌉ + 2) + d ((r' + 1) / 2) ≤ d r'` for all `r' ≥ 2`, then
`Protocol.ecomplexityFun f ≤ d r` whenever `(communicationMatrix K f).rank ≤ r`. -/
theorem ecomplexityFun_le_of_submatrixMonoDensity_rec (K : Type*) [Field K]
    {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool)
    (Φ : ℕ → ℕ) (hΦ : Monotone Φ) (d : ℕ → ℕ) (hd1 : 2 ≤ d 1)
    (hd : ∀ r ≥ 2, 2 * (Φ r + Nat.clog 2 r + 2) + d ((r + 1) / 2) ≤ d r)
    (hmono : SubmatrixMonoDensity K f Φ)
    (r : ℕ) (hrank : (communicationMatrix K f).rank ≤ r) :
    Protocol.ecomplexityFun f ≤ (d r : ℕ∞) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  obtain ⟨m, n, a, b, repX, repY, g, _, _, hgrank, hrepX, hrepY, hfg, hgrep⟩ :=
    exists_dedup_injective_field K f
  have hcomp : Protocol.ecomplexityFun f ≤ Protocol.ecomplexityFun g := by
    have : f = fun x y => g (a x) (b y) := funext₂ hfg
    rw [this]
    exact Protocol.ecomplexityFun_comap_le g a b
  exact hcomp.trans (ecomplexityFun_le_of_submatrixMonoDensity_rec_type0 K Φ hΦ d hd1 hd r g
    (hmono.comap_injective hrepX hrepY hgrep) (hgrank.trans hrank))

/-- **Submatrix-hereditary Nisan–Wigderson protocol bound** (after [NisanWigderson1995, Theorem 2])
over any field `K`: if `f` satisfies `SubmatrixMonoDensity K f Φ` for a monotone `Φ`, then
`D(f) ≤ 2 * ⌈log₂ r⌉ * (Φ r + ⌈log₂ r⌉ + 2) + 2` for `r = rank_K (communicationMatrix K f)`. -/
theorem ecomplexityFun_le_of_submatrixMonoDensity (K : Type*) [Field K]
    {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool)
    (Φ : ℕ → ℕ) (hΦ : Monotone Φ) (hmono : SubmatrixMonoDensity K f Φ) :
    Protocol.ecomplexityFun f ≤
      ((2 * Nat.clog 2 (communicationMatrix K f).rank *
        (Φ (communicationMatrix K f).rank + Nat.clog 2 (communicationMatrix K f).rank + 2) + 2 :
        ℕ) : ℕ∞) := by
  let d : ℕ → ℕ := fun r => 2 * Nat.clog 2 r * (Φ r + Nat.clog 2 r + 2) + 2
  refine ecomplexityFun_le_of_submatrixMonoDensity_rec K f Φ hΦ d (by simp [d]) ?_ hmono
    (communicationMatrix K f).rank le_rfl
  intro r hr
  have hclog_half : Nat.clog 2 ((r + 1) / 2) + 1 ≤ Nat.clog 2 r := by
    have hlt : 1 < r := by omega
    rw [Nat.clog_of_one_lt one_lt_two hlt]
    exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
  have hΦ_half : Φ ((r + 1) / 2) ≤ Φ r := hΦ (by omega)
  have hclog_le : Nat.clog 2 ((r + 1) / 2) ≤ Nat.clog 2 r := Nat.clog_mono_right 2 (by omega)
  have hmul : 2 * Nat.clog 2 ((r + 1) / 2) * (Φ ((r + 1) / 2) + Nat.clog 2 ((r + 1) / 2) + 2) ≤
      2 * Nat.clog 2 ((r + 1) / 2) * (Φ r + Nat.clog 2 r + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hstep : 2 * (Φ r + Nat.clog 2 r + 2) +
      2 * Nat.clog 2 ((r + 1) / 2) * (Φ r + Nat.clog 2 r + 2) ≤
      2 * Nat.clog 2 r * (Φ r + Nat.clog 2 r + 2) := by
    calc 2 * (Φ r + Nat.clog 2 r + 2) +
          2 * Nat.clog 2 ((r + 1) / 2) * (Φ r + Nat.clog 2 r + 2)
        = 2 * (Nat.clog 2 ((r + 1) / 2) + 1) * (Φ r + Nat.clog 2 r + 2) := by ring
      _ ≤ 2 * Nat.clog 2 r * (Φ r + Nat.clog 2 r + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hclog_half)
  dsimp only [d]
  omega

/-- Original rank and area recurrence. Use a rank budget `d` capped at the number of bits
needed to index the remaining cells. A nonconstant rectangle can use the direct rank protocol
if affordable, or pay one bit by cutting rows or columns. Each child must decrease the capped
budget, but the two children can use different reasons for the decrease.

For example, take a 64 by 64 Boolean diagonal with nine ones. With `d r = 2 + ⌈log₂ r⌉`, the
root budget is six. Group one active row with all 55 zero rows. This large branch has rank one
and costs two, while the remaining eight rows have rank eight and cost five. At the other end
of the recursion, a two by two identity costs only two by area. The split condition is a
hypothesis on all restrictions, not a universal rank bound. -/
theorem ecomplexityFun_le_of_rank_area (K : Type*) [Field K] {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (d : ℕ → ℕ) :
    let r := fun (S : Finset X) (T : Finset Y) =>
      (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank
    let cost := fun (S : Finset X) (T : Finset Y) =>
      min (d (r S T)) (Nat.clog 2 (#S * #T))
    (∀ S T, (∃ b, ∀ x ∈ S, ∀ y ∈ T, f x y = b) ∨ r S T + 1 ≤ cost S T ∨
      (∃ A ⊆ S, cost A T < cost S T ∧ cost (S \ A) T < cost S T) ∨
      (∃ B ⊆ T, cost S B < cost S T ∧ cost S (T \ B) < cost S T)) →
    Protocol.ecomplexityFun f ≤ (cost Finset.univ Finset.univ : ℕ∞) := by
  intro r cost hstep
  have build : ∀ b : ℕ, ∀ S T, cost S T = b → ∃ p : Protocol X Y Bool,
      (∀ x ∈ S, ∀ y ∈ T, p.run x y = f x y) ∧ p.depth ≤ b := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro S T heq
      subst b
      rcases hstep S T with ⟨c, hc⟩ | hsmall | ⟨A, _, hA, hAc⟩ | ⟨B, _, hB, hBc⟩
      · exact ⟨.output c, fun x hx y hy => (hc x hx y hy).symm, Nat.zero_le _⟩
      · refine exists_protocol_on_strip f S T (cost S T) fun _ _ => ?_
        refine (ecomplexityFun_le_rank_add_one K
          (fun (x : S) (y : T) => f x.val y.val)).trans ?_
        change (r S T : ℕ∞) + 1 ≤ (cost S T : ℕ∞)
        exact_mod_cast hsmall
      · obtain ⟨p, hp, dp⟩ := ih _ hA A T rfl
        obtain ⟨q, hq, dq⟩ := ih _ hAc (S \ A) T rfl
        refine ⟨.alice (fun x => decide (x ∈ A)) q p, ?_, ?_⟩
        · intro x hx y hy
          by_cases h : x ∈ A
          · simpa [h] using hp x h y hy
          · simpa [h] using hq x (Finset.mem_sdiff.mpr ⟨hx, h⟩) y hy
        · rw [Protocol.depth_alice]
          omega
      · obtain ⟨p, hp, dp⟩ := ih _ hB S B rfl
        obtain ⟨q, hq, dq⟩ := ih _ hBc S (T \ B) rfl
        refine ⟨.bob (fun y => decide (y ∈ B)) q p, ?_, ?_⟩
        · intro x hx y hy
          by_cases h : y ∈ B
          · simpa [h] using hp x hx y h
          · simpa [h] using hq x hx y (Finset.mem_sdiff.mpr ⟨hy, h⟩)
        · rw [Protocol.depth_bob]
          omega
  obtain ⟨p, hp, dp⟩ := build _ Finset.univ Finset.univ rfl
  exact Protocol.ecomplexityFun_le_iff.mpr
    ⟨p, funext₂ fun x y => hp x (Finset.mem_univ x) y (Finset.mem_univ y), dp⟩

end NisanWigderson

/-! ### Singular value decomposition and Sheppard hyperplane rounding -/

section LovettSheppard

/-- Spectral reconstruction helper for real SVD of `M : Matrix X Y ℝ` via `G = M * Mᵀ`. -/
private theorem svd_spectral_recon {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (M : Matrix X Y ℝ) (hG_psd : (M * Mᵀ).PosSemidef) :
    let hG := hG_psd.isHermitian
    let ev := hG.eigenvalues
    let P := Finset.univ.filter fun k => 0 < ev k
    let u : X → X → ℝ := fun k x => (hG.eigenvectorBasis k : EuclideanSpace ℝ X) x
    let σ : X → ℝ := fun k => √(ev k)
    let v : X → Y → ℝ := fun k => (σ k)⁻¹ • (Mᵀ *ᵥ u k)
    (∀ k, ∑ x, u k x ^ 2 = 1) ∧
    (∀ k ∈ P, ∑ y, v k y ^ 2 = 1) ∧
    (∀ x y, M x y = ∑ k ∈ P, σ k * u k x * v k y) := by
  intro hG ev P u σ v
  have hev_nonneg : ∀ k, 0 ≤ ev k := hG_psd.eigenvalues_nonneg
  have hu_norm : ∀ k, ∑ x, u k x ^ 2 = 1 := fun k => by
    have h1 := hG.eigenvectorBasis.orthonormal.1 k
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq] at h1
    simpa [u, Real.norm_eq_abs, sq_abs] using h1
  have hMTu_sq : ∀ k, ∑ y, (Mᵀ *ᵥ u k) y ^ 2 = ev k := fun k => by
    have h1 : ∑ y, (Mᵀ *ᵥ u k) y ^ 2 = (Mᵀ *ᵥ u k) ⬝ᵥ (Mᵀ *ᵥ u k) := by
      simp [dotProduct, sq]
    rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    change ((M * Mᵀ) *ᵥ u k) ⬝ᵥ u k = ev k
    rw [show (M * Mᵀ) *ᵥ u k = ev k • u k from by simpa [u, ev] using hG.mulVec_eigenvectorBasis k,
      smul_dotProduct, smul_eq_mul,
      show u k ⬝ᵥ u k = 1 from by simpa [dotProduct, sq] using hu_norm k, mul_one]
  have hv_norm : ∀ k ∈ P, ∑ y, v k y ^ 2 = 1 := fun k hk => by
    have hpos : 0 < ev k := (Finset.mem_filter.mp hk).2
    have hsum : ∑ y, v k y ^ 2 = (σ k ^ 2)⁻¹ * ∑ y, (Mᵀ *ᵥ u k) y ^ 2 := by
      simp only [v, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, ← Finset.mul_sum]
    rw [hsum, hMTu_sq k, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hMTu_zero : ∀ k ∉ P, ∀ y, (Mᵀ *ᵥ u k) y = 0 := fun k hk y => by
    have h0 : ev k = 0 := by
      have hle : ev k ≤ 0 := by simpa [P] using hk
      linarith [hev_nonneg k]
    have hsq0 : (Mᵀ *ᵥ u k) y ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp ((hMTu_sq k).trans h0) y
        (Finset.mem_univ y)
    exact sq_eq_zero_iff.mp hsq0
  refine ⟨hu_norm, hv_norm, fun x y => ?_⟩
  let cy : EuclideanSpace ℝ X := WithLp.toLp 2 (M.col y)
  have hexp := congrArg (fun w : EuclideanSpace ℝ X => w x)
    (hG.eigenvectorBasis.sum_repr' cy).symm
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hexp
  have hinner : ∀ k, ⟪hG.eigenvectorBasis k, cy⟫ = (Mᵀ *ᵥ u k) y := fun k => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, cy, Matrix.col_apply, Matrix.mulVec,
      Matrix.transpose_apply, u]
  have hMxy : M x y = ∑ k, (Mᵀ *ᵥ u k) y * u k x := by simpa [cy, hinner, u] using hexp
  rw [hMxy, ← Finset.sum_subset (Finset.subset_univ P)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hσne : σ k ≠ 0 := (Real.sqrt_pos.mpr (Finset.mem_filter.mp hk).2).ne'
    simp only [v, Pi.smul_apply, smul_eq_mul]
    field_simp
  · intro k _ hk
    simp [hMTu_zero k hk y]

/-- Real singular value decomposition via `M * Mᵀ` with nuclear-norm Cauchy–Schwarz bound. -/
private theorem exists_svd_factorization {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) :
    ∃ (P : Finset X) (σ : X → ℝ) (u : X → X → ℝ) (v : X → Y → ℝ),
      (∀ k ∈ P, 0 < σ k) ∧
      (∀ k ∈ P, ∑ x, u k x ^ 2 = 1) ∧
      (∀ k ∈ P, ∑ y, v k y ^ 2 = 1) ∧
      (∀ x y, M x y = ∑ k ∈ P, σ k * u k x * v k y) ∧
      (∑ k ∈ P, σ k) ^ 2 ≤ (M.rank : ℝ) * ∑ x, ∑ y, M x y ^ 2 := by
  classical
  have hG_psd : (M * Mᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose M
  let hG := hG_psd.isHermitian
  let ev := hG.eigenvalues
  have hev_nonneg : ∀ k, 0 ≤ ev k := hG_psd.eigenvalues_nonneg
  let P : Finset X := Finset.univ.filter fun k => 0 < ev k
  have hP_eq : P = Finset.univ.filter fun k => ev k ≠ 0 := by
    ext k
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (hev_nonneg k) h.symm⟩
  have hP_card : #P = M.rank := by
    rw [hP_eq, ← Fintype.card_subtype, ← hG.rank_eq_card_non_zero_eigs]
    have : M * Mᵀ = (Mᵀ)ᵀ * Mᵀ := by simp
    rw [this, Matrix.rank_transpose_mul_self, Matrix.rank_transpose]
  let u : X → X → ℝ := fun k x => (hG.eigenvectorBasis k : EuclideanSpace ℝ X) x
  let σ : X → ℝ := fun k => √(ev k)
  let v : X → Y → ℝ := fun k => (σ k)⁻¹ • (Mᵀ *ᵥ u k)
  obtain ⟨hu_norm, hv_norm, hrecon⟩ := svd_spectral_recon M hG_psd
  have htrace : ∑ k ∈ P, σ k ^ 2 = ∑ x, ∑ y, M x y ^ 2 := by
    have hsumP : ∑ k ∈ P, σ k ^ 2 = ∑ k, ev k := by
      rw [← Finset.sum_subset (Finset.subset_univ P)]
      · exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hev_nonneg k)
      · intro k _ hk
        have hle : ev k ≤ 0 := by simpa [P] using hk
        linarith [hev_nonneg k]
    have htr : (M * Mᵀ).trace = ∑ k, ev k := by simpa [ev] using hG.trace_eq_sum_eigenvalues
    rw [hsumP, ← htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hcs : (∑ k ∈ P, σ k) ^ 2 ≤ (M.rank : ℝ) * ∑ x, ∑ y, M x y ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := P) (f := σ)
    rwa [hP_card, htrace] at h
  exact ⟨P, σ, u, v, fun k hk => Real.sqrt_pos.mpr (Finset.mem_filter.mp hk).2,
    fun k _ => hu_norm k, hv_norm, hrecon, hcs⟩

/-- **One-sided Sheppard formula**: for unit vectors `u` and `v` in `EuclideanSpace ℝ ι` and a
standard Gaussian vector `g`, the event `0 ≤ ⟪u, g⟫ ∧ ⟪v, g⟫ < 0` has probability
`arccos ⟪u, v⟫ / (2 * π)`. -/
private theorem measureReal_stdGaussian_nonneg_neg_eq {ι : Type*} [Fintype ι]
    {u v : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ ι)).real {g | 0 ≤ ⟪u, g⟫ ∧ ⟪v, g⟫ < 0} =
      Real.arccos ⟪u, v⟫ / (2 * Real.pi) := by
  set μ := stdGaussian (EuclideanSpace ℝ ι)
  let S₁ : Set (EuclideanSpace ℝ ι) := {g | 0 ≤ ⟪u, g⟫ ∧ ⟪v, g⟫ < 0}
  let S₂ : Set (EuclideanSpace ℝ ι) := {g | ⟪u, g⟫ < 0 ∧ 0 ≤ ⟪v, g⟫}
  have hmeas_u : Measurable (fun g : EuclideanSpace ℝ ι => ⟪u, g⟫) := by fun_prop
  have hmeas_v : Measurable (fun g : EuclideanSpace ℝ ι => ⟪v, g⟫) := by fun_prop
  have hS₁ : MeasurableSet S₁ :=
    (measurableSet_le measurable_const hmeas_u).inter (measurableSet_lt hmeas_v measurable_const)
  have hS₂ : MeasurableSet S₂ :=
    (measurableSet_lt hmeas_u measurable_const).inter (measurableSet_le measurable_const hmeas_v)
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun g h1 h2 => not_lt.mpr h1.1 h2.1
  have hunion : S₁ ∪ S₂ = {g | (0 : ℝ) ∈ Ι ⟪u, g⟫ ⟪v, g⟫} := by
    ext g
    simp only [Set.mem_union, Set.mem_ofPred_eq, S₁, S₂, Set.mem_uIoc]
    tauto
  have hsum : μ.real S₁ + μ.real S₂ = Real.arccos ⟪u, v⟫ / Real.pi := by
    rw [← measureReal_union hdisj hS₂, hunion]
    exact measureReal_stdGaussian_zero_mem_uIoc_eq_arccos hu hv
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by simp [hv])
  have hnull_u : μ {g | ⟪u, g⟫ = 0} = 0 := nonpos_iff_eq_zero.mp <| by
    simpa using stdGaussian_inner_mem_le hu_ne (measurableSet_singleton (0 : ℝ))
  have hnull_v : μ {g | ⟪v, g⟫ = 0} = 0 := nonpos_iff_eq_zero.mp <| by
    simpa using stdGaussian_inner_mem_le hv_ne (measurableSet_singleton (0 : ℝ))
  have hmp_neg : MeasurePreserving (Neg.neg : EuclideanSpace ℝ ι → _) μ μ :=
    ⟨measurable_neg, by
      simpa using ProbabilityTheory.stdGaussian_map
        (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)⟩
  have hneg_eq : μ.real S₁ = μ.real {g | ⟪u, g⟫ ≤ 0 ∧ 0 < ⟪v, g⟫} := by
    have hpre : Neg.neg ⁻¹' S₁ = {g | ⟪u, g⟫ ≤ 0 ∧ 0 < ⟪v, g⟫} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S₁, inner_neg_right, Left.nonneg_neg_iff,
        neg_lt_zero]
    rw [← hpre, hmp_neg.measureReal_preimage hS₁.nullMeasurableSet]
  have hae : ({g | ⟪u, g⟫ ≤ 0 ∧ 0 < ⟪v, g⟫} : Set _) =ᵐ[μ] S₂ := by
    have hnull : μ ({g | ⟪u, g⟫ = 0} ∪ {g | ⟪v, g⟫ = 0}) = 0 :=
      measure_union_null hnull_u hnull_v
    filter_upwards [compl_mem_ae_iff.mpr hnull] with g hg
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hg
    simp only [Set.mem_ofPred_eq, S₂]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨lt_of_le_of_ne h1 hg.1, h2.le⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.le, lt_of_le_of_ne h2 (Ne.symm hg.2)⟩
  have hsym : μ.real S₁ = μ.real S₂ := by
    rw [hneg_eq, measureReal_def, measureReal_def, measure_congr hae]
  change μ.real S₁ = Real.arccos ⟪u, v⟫ / (2 * Real.pi)
  have hdiv : Real.arccos ⟪u, v⟫ / (2 * Real.pi) = (Real.arccos ⟪u, v⟫ / Real.pi) / 2 := by ring
  linarith

/-- On `0 ≤ ρ ≤ 1`, Sheppard's one-sided probability satisfies
`arccos ρ / (2 * π) ≤ (1 / 4) * exp (-2 * ρ / π)`. -/
private theorem arccos_div_two_pi_le_exp {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    Real.arccos ρ / (2 * Real.pi) ≤ (1 / 4) * Real.exp (-2 * ρ / Real.pi) := by
  have hsin : ρ ≤ Real.arcsin ρ := by
    have h := Real.sin_le (Real.arcsin_nonneg.mpr h0)
    rwa [Real.sin_arcsin (by linarith) h1] at h
  have harccos : Real.arccos ρ ≤ Real.pi / 2 - ρ := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    linarith
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlin : Real.arccos ρ / (2 * Real.pi) ≤ (1 / 4) * (1 - 2 * ρ / Real.pi) := by
    have hdiv : Real.arccos ρ / (2 * Real.pi) ≤ (Real.pi / 2 - ρ) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right harccos (by positivity)
    have heq : (Real.pi / 2 - ρ) / (2 * Real.pi) = (1 / 4) * (1 - 2 * ρ / Real.pi) := by
      field_simp
      ring
    linarith
  have hexp : 1 - 2 * ρ / Real.pi ≤ Real.exp (-2 * ρ / Real.pi) := by
    have h := Real.add_one_le_exp (-2 * ρ / Real.pi)
    linarith [show -2 * ρ / Real.pi + 1 = 1 - 2 * ρ / Real.pi by ring]
  exact hlin.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))

/-- Markov's inequality on a finite type: if `g ≥ 0` has sum at most `|α| * μ` with `μ > 0`, then
at least `3 / 4` of the elements satisfy `g x ≤ 4 * μ`. -/
private theorem three_quarters_card_le_filter {α : Type*} [Fintype α]
    (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) {μ : ℝ} (hμ : 0 < μ)
    (hsum : ∑ x : α, g x ≤ (Fintype.card α : ℝ) * μ) :
    (3 / 4 : ℝ) * (Fintype.card α : ℝ) ≤ (#(Finset.univ.filter fun x => g x ≤ 4 * μ) : ℝ) := by
  classical
  let S : Finset α := Finset.univ.filter fun x => g x ≤ 4 * μ
  have hbad : (#(Finset.univ \ S) : ℝ) * (4 * μ) ≤ ∑ x : α, g x := by
    calc (#(Finset.univ \ S) : ℝ) * (4 * μ)
        = ∑ _x ∈ Finset.univ \ S, (4 * μ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Finset.univ \ S, g x := Finset.sum_le_sum fun x hx => by
          have hx' := (Finset.mem_sdiff.mp hx).2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx'
          exact hx'.le
      _ ≤ ∑ x : α, g x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun x _ _ => hg x
  have hbad_le : (#(Finset.univ \ S) : ℝ) ≤ (1 / 4 : ℝ) * (Fintype.card α : ℝ) := by
    nlinarith [hbad.trans hsum]
  have hadd : (#(Finset.univ \ S) : ℝ) + (#S : ℝ) = (Fintype.card α : ℝ) := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ] at h
    exact_mod_cast h
  linarith

/-- Norm-one helper for orthogonally padded vectors in `EuclideanSpace`. -/
private theorem sum_div_sq_add_pad_eq_one {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq Q]
    (w : P → ℝ) (q₀ : Q) {L L2 : ℝ} (hL2 : 0 < L2) (hL_sq : L ^ 2 = L2)
    (hle : ∑ k : P, w k ^ 2 ≤ L2) :
    (∑ k : P, (w k / L) ^ 2) +
      ∑ q : Q, (if q = q₀ then √(L2 - ∑ k : P, w k ^ 2) / L else 0) ^ 2 = 1 := by
  have h1 : ∑ q : Q, (if q = q₀ then √(L2 - ∑ k : P, w k ^ 2) / L else 0) ^ 2 =
      (L2 - ∑ k : P, w k ^ 2) / L2 := by
    rw [Finset.sum_eq_single q₀]
    · simp only [↓reduceIte, div_pow, Real.sq_sqrt (sub_nonneg.mpr hle), hL_sq]
    · intro q _ hne
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ q₀)).elim
  have h2 : ∑ k : P, (w k / L) ^ 2 = (∑ k : P, w k ^ 2) / L2 := by
    simp only [div_pow, hL_sq, ← Finset.sum_div]
  rw [h1, h2, ← add_div, add_sub_cancel, div_self hL2.ne']

/-- Partitioning a product `U ×ˢ V` by a Boolean predicate splits its cardinality into `false` and
`true` entries. -/
private theorem card_product_false_add_true {X Y : Type*} (f : X → Y → Bool)
    (U : Finset X) (V : Finset Y) :
    (#((U ×ˢ V).filter fun q => f q.1 q.2 = false) : ℝ) +
      (#((U ×ˢ V).filter fun q => f q.1 q.2 = true) : ℝ) = (#U : ℝ) * (#V : ℝ) := by
  classical
  have hdisj : Disjoint ((U ×ˢ V).filter fun q => f q.1 q.2 = false)
      ((U ×ˢ V).filter fun q => f q.1 q.2 = true) :=
    Finset.disjoint_filter.mpr fun _ _ h0 h1 => by
      rw [h0] at h1
      cases h1
  have hunion : ((U ×ˢ V).filter fun q => f q.1 q.2 = false) ∪
      ((U ×ˢ V).filter fun q => f q.1 q.2 = true) = U ×ˢ V := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter]
    cases f q.1 q.2 <;> tauto
  have h := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_product] at h
  exact_mod_cast h.symm

/-- Average squared-norm bound for SVD-scaled singular vectors `√(σ k) * s * w k z`. -/
private theorem sum_svd_scaled_sq_le {α ι : Type*} [Fintype α] {P : Finset ι} {σ : ι → ℝ}
    {w : ι → α → ℝ} (hσ : ∀ k ∈ P, 0 < σ k) (hw : ∀ k ∈ P, ∑ x : α, w k x ^ 2 = 1)
    {s n1 n2 p R : ℝ} (hn1 : 0 < n1) (hn2 : 0 < n2)
    (hs : s ^ 2 = √(n1 / n2)) (hsum_σ : ∑ k ∈ P, σ k ≤ √(p * R * n1 * n2)) :
    ∑ x : α, ∑ k : P, (√(σ k.val) * s * w k.val x) ^ 2 ≤ n1 * √(p * R) := by
  have hsum : ∑ x : α, ∑ k : P, (√(σ k.val) * s * w k.val x) ^ 2 = s ^ 2 * ∑ k ∈ P, σ k := by
    rw [Finset.sum_comm, ← Finset.sum_coe_sort P, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hterm : ∀ x : α, (√(σ k.val) * s * w k.val x) ^ 2 = s ^ 2 * σ k.val * w k.val x ^ 2 :=
      fun x => by
        rw [mul_pow, mul_pow, Real.sq_sqrt (hσ k.val k.property).le]
        ring
    simp_rw [hterm, ← Finset.mul_sum, hw k.val k.property, mul_one]
  rw [hsum, hs]
  calc √(n1 / n2) * ∑ k ∈ P, σ k
      ≤ √(n1 / n2) * √(p * R * n1 * n2) := mul_le_mul_of_nonneg_left hsum_σ (Real.sqrt_nonneg _)
    _ = √((n1 / n2) * (p * R * n1 * n2)) := (Real.sqrt_mul (by positivity) _).symm
    _ = √(n1 ^ 2 * (p * R)) := by
        congr 1
        field_simp
    _ = n1 * √(p * R) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn1.le]

/-- Balanced SVD embedding with Markov truncation: for any Boolean function `f` of rank at most `R`
and positive `1`-density `p`, there exist a finite index set `P`, vectors `a : X → P → ℝ` and
`b : Y → P → ℝ` with `∑ k, a x k * b y k = M x y`, and dense subsets `X₁`, `Y₁` of relative size
at least `3 / 4` on which all squared norms are bounded by `4 * √(p * R)`. -/
private theorem exists_balanced_embedding {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) (R : ℕ)
    (hR : (communicationMatrix ℝ f).rank ≤ R)
    (hp0 : 0 < (#{q : X × Y | f q.1 q.2 = true} : ℝ)) :
    let p : ℝ := (#{q : X × Y | f q.1 q.2 = true} : ℝ) /
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
    ∃ (P : Finset X) (a : X → P → ℝ) (b : Y → P → ℝ) (X₁ : Finset X) (Y₁ : Finset Y),
      (∀ x y, ∑ k : P, a x k * b y k = communicationMatrix ℝ f x y) ∧
      (3 / 4 : ℝ) * (Fintype.card X : ℝ) ≤ (#X₁ : ℝ) ∧
      (3 / 4 : ℝ) * (Fintype.card Y : ℝ) ≤ (#Y₁ : ℝ) ∧
      (∀ x ∈ X₁, ∑ k : P, a x k ^ 2 ≤ 4 * √(p * R)) ∧
      (∀ y ∈ Y₁, ∑ k : P, b y k ^ 2 ≤ 4 * √(p * R)) := by
  classical
  set M := communicationMatrix ℝ f
  set nx : ℝ := (Fintype.card X : ℝ)
  set ny : ℝ := (Fintype.card Y : ℝ)
  have hnx : 0 < nx := Nat.cast_pos.mpr Fintype.card_pos
  have hny : 0 < ny := Nat.cast_pos.mpr Fintype.card_pos
  set N1 : ℝ := (#{q : X × Y | f q.1 q.2 = true} : ℝ)
  set p : ℝ := N1 / (nx * ny)
  have hp_pos : 0 < p := div_pos hp0 (mul_pos hnx hny)
  have hR_pos : 0 < (R : ℝ) := Nat.cast_pos.mpr <| Nat.pos_of_ne_zero fun hR0 => by
    have hM0 : M = 0 := Matrix.rank_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hR0 ▸ hR))
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hp0)
    have h0 := congrFun (congrFun hM0 q.1) q.2
    simp [M, (Finset.mem_filter.mp hq).2] at h0
  obtain ⟨P, σ, u, v, hσ_pos, hu_norm, hv_norm, hrecon, hsum_σ_sq⟩ := exists_svd_factorization M
  have hFrob : ∑ x, ∑ y, M x y ^ 2 = N1 := by
    rw [show (∑ x, ∑ y, M x y ^ 2) = ∑ q : X × Y, if f q.1 q.2 = true then (1 : ℝ) else 0 by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [M, communicationMatrix_apply]
      cases f x y <;> norm_num, Finset.sum_boole]
  have hsum_σ' : ∑ k ∈ P, σ k ≤ √(p * R * nx * ny) := by
    refine (Real.le_sqrt_of_sq_le hsum_σ_sq).trans (Real.sqrt_le_sqrt ?_)
    rw [hFrob]
    have hRle : (M.rank : ℝ) ≤ R := by exact_mod_cast hR
    calc (M.rank : ℝ) * N1 ≤ (R : ℝ) * N1 := mul_le_mul_of_nonneg_right hRle hp0.le
      _ = p * (R : ℝ) * nx * ny := by
          rw [← div_mul_cancel₀ N1 (mul_pos hnx hny).ne']
          ring
  set c : ℝ := √(√(nx / ny))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hnx hny))
  have hc_sq : c ^ 2 = √(nx / ny) := Real.sq_sqrt (Real.sqrt_nonneg _)
  let a : X → P → ℝ := fun x k => √(σ k.val) * c * u k.val x
  let b : Y → P → ℝ := fun y k => √(σ k.val) * c⁻¹ * v k.val y
  have hab_dot : ∀ x y, ∑ k : P, a x k * b y k = M x y := fun x y => by
    rw [hrecon x y, ← Finset.sum_coe_sort P]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc a x k * b y k
        = (√(σ k.val) * √(σ k.val)) * (c * c⁻¹) * u k.val x * v k.val y := by ring
      _ = σ k.val * u k.val x * v k.val y := by
          rw [Real.mul_self_sqrt (hσ_pos k.val k.property).le, mul_inv_cancel₀ hc_pos.ne', mul_one]
  have ha_avg : ∑ x : X, ∑ k : P, a x k ^ 2 ≤ nx * √(p * R) :=
    sum_svd_scaled_sq_le hσ_pos hu_norm hnx hny hc_sq hsum_σ'
  have hb_avg : ∑ y : Y, ∑ k : P, b y k ^ 2 ≤ ny * √(p * R) :=
    sum_svd_scaled_sq_le hσ_pos hv_norm hny hnx
      (by rw [inv_pow, hc_sq, ← Real.sqrt_inv, inv_div])
      (by rwa [show p * (R : ℝ) * ny * nx = p * (R : ℝ) * nx * ny by ring])
  let X₁ : Finset X := Finset.univ.filter fun x => ∑ k : P, a x k ^ 2 ≤ 4 * √(p * R)
  let Y₁ : Finset Y := Finset.univ.filter fun y => ∑ k : P, b y k ^ 2 ≤ 4 * √(p * R)
  have hsqrt_pos : 0 < √(p * R) := Real.sqrt_pos.mpr (mul_pos hp_pos hR_pos)
  exact ⟨P, a, b, X₁, Y₁, hab_dot,
    three_quarters_card_le_filter _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      hsqrt_pos ha_avg,
    three_quarters_card_le_filter _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      hsqrt_pos hb_avg,
    fun _ hx => (Finset.mem_filter.mp hx).2, fun _ hy => (Finset.mem_filter.mp hy).2⟩

/-- Orthogonal norm padding of bounded-norm vectors `a`, `b` to unit vectors in
`EuclideanSpace ℝ (P ⊕ X ⊕ Y)` preserving inner products up to `L2⁻¹`. -/
private theorem exists_unit_padded_vectors {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P]
    {M : Matrix X Y ℝ} {a : X → P → ℝ} {b : Y → P → ℝ}
    {X₁ : Finset X} {Y₁ : Finset Y} {L2 : ℝ} (hL2 : 0 < L2)
    (hab : ∀ x y, ∑ k : P, a x k * b y k = M x y)
    (ha : ∀ x ∈ X₁, ∑ k : P, a x k ^ 2 ≤ L2) (hb : ∀ y ∈ Y₁, ∑ k : P, b y k ^ 2 ≤ L2) :
    ∃ (uhat : X → EuclideanSpace ℝ (P ⊕ X ⊕ Y)) (vhat : Y → EuclideanSpace ℝ (P ⊕ X ⊕ Y)),
      (∀ x ∈ X₁, ‖uhat x‖ = 1) ∧
      (∀ y ∈ Y₁, ‖vhat y‖ = 1) ∧
      (∀ x y, ⟪uhat x, vhat y⟫ = M x y / L2) := by
  classical
  set L : ℝ := √L2
  have hL_sq : L ^ 2 = L2 := Real.sq_sqrt hL2.le
  let uhat : X → EuclideanSpace ℝ (P ⊕ X ⊕ Y) := fun x => WithLp.toLp 2 fun z =>
    match z with
    | Sum.inl k => a x k / L
    | Sum.inr (Sum.inl x') => if x' = x then √(L2 - ∑ k : P, a x k ^ 2) / L else 0
    | Sum.inr (Sum.inr _) => 0
  let vhat : Y → EuclideanSpace ℝ (P ⊕ X ⊕ Y) := fun y => WithLp.toLp 2 fun z =>
    match z with
    | Sum.inl k => b y k / L
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr y') => if y' = y then √(L2 - ∑ k : P, b y k ^ 2) / L else 0
  refine ⟨uhat, vhat, fun x hx => ?_, fun y hy => ?_, fun x y => ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, uhat]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
    exact sum_div_sq_add_pad_eq_one (a x) x hL2 hL_sq (ha x hx)
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, vhat]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]
    exact sum_div_sq_add_pad_eq_one (b y) y hL2 hL_sq (hb y hy)
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, uhat, vhat]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    calc ∑ k : P, b y k / L * (a x k / L)
        = (∑ k : P, a x k * b y k) / L ^ 2 := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = M x y / L2 := by rw [hab x y, hL_sq]

/-- Exponential decay bound for `T = ⌈3 * π * log 2 * L2⌉` Gaussian hyperplanes. -/
private theorem exp_neg_two_mul_ceil_le {L2 : ℝ} (hL2 : 0 < L2) :
    Real.exp (-2 * (Nat.ceil (3 * Real.pi * Real.log 2 * L2) : ℝ) / (Real.pi * L2)) ≤ 1 / 64 := by
  real_log [Nat.le_ceil (3 * Real.pi * Real.log 2 * L2)]

/-- Probabilistic averaging over a probability measure: if `target ≤ ∫ W`, some point achieves
`target ≤ W ω`. -/
private theorem exists_ge_of_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Ω → ℝ} (hint : Integrable W μ) {target : ℝ}
    (hle : target ≤ ∫ ω, W ω ∂μ) :
    ∃ ω : Ω, target ≤ W ω := by
  by_contra hnone
  push Not at hnone
  have hpos_int : 0 < ∫ ω, (target - W ω) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun ω => sub_nonneg.mpr (hnone ω).le)
      ((integrable_const target).sub hint)]
    have hsupp : Function.support (fun ω => target - W ω) = Set.univ := by
      ext ω
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      linarith [hnone ω]
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hsub_int : ∫ ω, (target - W ω) ∂μ = target - ∫ ω, W ω ∂μ := by
    rw [integral_sub (integrable_const target) hint, integral_const, probReal_univ, one_smul]
  linarith

/-- Upper bound on the `T`-fold hyperplane survival probability for a `1`-entry with inner product
`1 / L2` when `T = ⌈3 π ln 2 · L2⌉`. -/
private theorem arccos_inv_div_two_pi_pow_le {L2 : ℝ} (hL2_ge : 1 ≤ L2) :
    (Real.arccos (1 / L2) / (2 * Real.pi)) ^ Nat.ceil (3 * Real.pi * Real.log 2 * L2) ≤
      (1 / 4 : ℝ) ^ Nat.ceil (3 * Real.pi * Real.log 2 * L2) * (1 / 64 : ℝ) := by
  have hL2_pos : 0 < L2 := lt_of_lt_of_le zero_lt_one hL2_ge
  set T : ℕ := Nat.ceil (3 * Real.pi * Real.log 2 * L2)
  have hstep := arccos_div_two_pi_le_exp (by positivity) (div_le_one_of_le₀ hL2_ge hL2_pos.le)
  refine (pow_le_pow_left₀ (div_nonneg (Real.arccos_nonneg _) (by positivity)) hstep T).trans ?_
  real_log [T, exp_neg_two_mul_ceil_le hL2_pos]

/-- Expectation lower bound for the `T`-hyperplane linear witness `Z₀ - (2 / p) * Z₁`. -/
private theorem exists_hyperplane_witness {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι]
    (f : X → Y → Bool) {X₁ : Finset X} {Y₁ : Finset Y}
    {uhat : X → EuclideanSpace ℝ ι} {vhat : Y → EuclideanSpace ℝ ι}
    {p L2 : ℝ} (hp_pos : 0 < p) (hL2_ge : 1 ≤ L2)
    (hu : ∀ x ∈ X₁, ‖uhat x‖ = 1) (hv : ∀ y ∈ Y₁, ‖vhat y‖ = 1)
    (huv : ∀ x y, ⟪uhat x, vhat y⟫ = communicationMatrix ℝ f x y / L2)
    (hS₀ : (1 / 16 : ℝ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      (#((X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = false) : ℝ))
    (hS₁ : (#((X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = true) : ℝ) ≤
      p * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :
    let T : ℕ := Nat.ceil (3 * Real.pi * Real.log 2 * L2)
    let Ev : X × Y → Set (Fin T → EuclideanSpace ℝ ι) := fun q =>
      Set.univ.pi fun _ : Fin T => {g | 0 ≤ ⟪uhat q.1, g⟫ ∧ ⟪vhat q.2, g⟫ < 0}
    ∃ ω : Fin T → EuclideanSpace ℝ ι,
      (1 / 32 : ℝ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * (1 / 4 : ℝ) ^ T ≤
        (∑ q ∈ (X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = false,
          (Ev q).indicator (fun _ => (1 : ℝ)) ω) -
        (2 / p) * (∑ q ∈ (X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = true,
          (Ev q).indicator (fun _ => (1 : ℝ)) ω) := by
  classical
  intro T Ev
  let μT : Measure (Fin T → EuclideanSpace ℝ ι) :=
    Measure.pi fun _ : Fin T => stdGaussian (EuclideanSpace ℝ ι)
  have hEv_meas : ∀ q : X × Y, MeasurableSet (Ev q) := fun q => by
    have hmu : Measurable (fun g : EuclideanSpace ℝ ι => ⟪uhat q.1, g⟫) := by fun_prop
    have hmv : Measurable (fun g : EuclideanSpace ℝ ι => ⟪vhat q.2, g⟫) := by fun_prop
    exact MeasurableSet.univ_pi fun _ =>
      (measurableSet_le measurable_const hmu).inter (measurableSet_lt hmv measurable_const)
  have hEv_prob : ∀ q : X × Y, q.1 ∈ X₁ → q.2 ∈ Y₁ →
      μT.real (Ev q) = (Real.arccos (communicationMatrix ℝ f q.1 q.2 / L2) / (2 * Real.pi)) ^ T :=
    fun q hqx hqy => by
      rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow, ← measureReal_def,
        measureReal_stdGaussian_nonneg_neg_eq (hu q.1 hqx) (hv q.2 hqy), huv q.1 q.2]
  let S₀ := (X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = false
  let S₁ := (X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = true
  have hint_sum : ∀ S : Finset (X × Y),
      Integrable (fun ω => ∑ q ∈ S, (Ev q).indicator (fun _ => (1 : ℝ)) ω) μT := fun S =>
    integrable_finsetSum S fun q _ => (integrable_const (1 : ℝ)).indicator (hEv_meas q)
  have hint_sum_eq : ∀ S : Finset (X × Y),
      ∫ ω, (∑ q ∈ S, (Ev q).indicator (fun _ => (1 : ℝ)) ω) ∂μT = ∑ q ∈ S, μT.real (Ev q) :=
    fun S => by
      rw [integral_finsetSum S fun q _ => (integrable_const (1 : ℝ)).indicator (hEv_meas q)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_indicator_const _ (hEv_meas q), smul_eq_mul, mul_one]
  have hZ₀_exp : ∑ q ∈ S₀, μT.real (Ev q) = (#S₀ : ℝ) * (1 / 4 : ℝ) ^ T := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hmem := (Finset.mem_filter.mp hq).1
    rw [hEv_prob q (Finset.mem_product.mp hmem).1 (Finset.mem_product.mp hmem).2]
    simp only [communicationMatrix_apply, (Finset.mem_filter.mp hq).2, Bool.false_eq_true,
      ↓reduceIte, zero_div, Real.arccos_zero]
    congr 1
    field_simp
    ring
  have hZ₁_exp : ∑ q ∈ S₁, μT.real (Ev q) ≤ (#S₁ : ℝ) * ((1 / 4 : ℝ) ^ T * (1 / 64 : ℝ)) := by
    refine (Finset.sum_le_sum fun q hq => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hmem := (Finset.mem_filter.mp hq).1
    rw [hEv_prob q (Finset.mem_product.mp hmem).1 (Finset.mem_product.mp hmem).2]
    simp only [communicationMatrix_apply, (Finset.mem_filter.mp hq).2, ↓reduceIte]
    exact arccos_inv_div_two_pi_pow_le hL2_ge
  refine exists_ge_of_le_integral ((hint_sum S₀).sub ((hint_sum S₁).const_mul (2 / p))) ?_
  dsimp only [Pi.sub_apply]
  rw [integral_sub (hint_sum S₀) ((hint_sum S₁).const_mul (2 / p)), integral_const_mul,
    hint_sum_eq S₀, hint_sum_eq S₁, hZ₀_exp]
  have hZ₁_le : (2 / p) * ∑ q ∈ S₁, μT.real (Ev q) ≤
      (1 / 32 : ℝ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * (1 / 4 : ℝ) ^ T := by
    calc (2 / p) * ∑ q ∈ S₁, μT.real (Ev q)
        ≤ (2 / p) * (p * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
            ((1 / 4 : ℝ) ^ T * (1 / 64 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (hZ₁_exp.trans (mul_le_mul_of_nonneg_right hS₁ (by positivity))) (by positivity)
      _ = (1 / 32 : ℝ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * (1 / 4 : ℝ) ^ T := by
          field_simp
          ring
  have hZ₀_ge := mul_le_mul_of_nonneg_right hS₀ (show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ T by positivity)
  linarith

/-- Converting a hyperplane witness `ω` satisfying `target ≤ Z₀(ω) - (2 / p) Z₁(ω)` into a
nonempty dense subrectangle `A × B` with `1`-density `< p / 2`. -/
private theorem subrectangle_of_hyperplane_witness {X Y ι : Type*} [Fintype X] [Fintype Y]
    [Fintype ι] [Nonempty X] [Nonempty Y] (f : X → Y → Bool) {X₁ : Finset X} {Y₁ : Finset Y}
    {uhat : X → EuclideanSpace ℝ ι} {vhat : Y → EuclideanSpace ℝ ι}
    {T : ℕ} {p : ℝ} (hp_pos : 0 < p) (ω : Fin T → EuclideanSpace ℝ ι)
    (hω : (1 / 32 : ℝ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * (1 / 4 : ℝ) ^ T ≤
      (∑ q ∈ (X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = false,
        (Set.univ.pi fun _ : Fin T => {g | 0 ≤ ⟪uhat q.1, g⟫ ∧ ⟪vhat q.2, g⟫ < 0}).indicator
          (fun _ => (1 : ℝ)) ω) -
      (2 / p) * (∑ q ∈ (X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = true,
        (Set.univ.pi fun _ : Fin T => {g | 0 ≤ ⟪uhat q.1, g⟫ ∧ ⟪vhat q.2, g⟫ < 0}).indicator
          (fun _ => (1 : ℝ)) ω)) :
    ∃ (A : Finset X) (B : Finset Y),
      A.Nonempty ∧ B.Nonempty ∧
      ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤ (#A * #B : ℝ) * (2 : ℝ) ^ (2 * T + 5) ∧
      (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ) < (p / 2) * (#A * #B : ℝ) := by
  classical
  let Ev : X × Y → Set (Fin T → EuclideanSpace ℝ ι) := fun q =>
    Set.univ.pi fun _ : Fin T => {g | 0 ≤ ⟪uhat q.1, g⟫ ∧ ⟪vhat q.2, g⟫ < 0}
  let A : Finset X := X₁.filter fun x => ∀ t : Fin T, 0 ≤ ⟪uhat x, ω t⟫
  let B : Finset Y := Y₁.filter fun y => ∀ t : Fin T, ⟪vhat y, ω t⟫ < 0
  have hZ_eq : ∀ b : Bool,
      ∑ q ∈ (X₁ ×ˢ Y₁).filter (fun q => f q.1 q.2 = b), (Ev q).indicator (fun _ => (1 : ℝ)) ω =
        (#((A ×ˢ B).filter (fun q => f q.1 q.2 = b)) : ℝ) := fun b => by
    have hfilt : ((X₁ ×ˢ Y₁).filter (fun q => f q.1 q.2 = b)).filter (fun q => ω ∈ Ev q) =
        (A ×ˢ B).filter (fun q => f q.1 q.2 = b) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_product, Ev, Set.mem_univ_pi, Set.mem_ofPred_eq,
        A, B, forall_and]
      tauto
    rw [← hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : ω ∈ Ev q <;> simp [Set.indicator, h]
  set target : ℝ := (1 / 32 : ℝ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * (1 / 4 : ℝ) ^ T
  have htarget_pos : 0 < target := by
    have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    have hY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hW_val : target ≤ (#((A ×ˢ B).filter fun q => f q.1 q.2 = false) : ℝ) -
      (2 / p) * (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ) := by
    simpa only [Ev, hZ_eq false, hZ_eq true] using hω
  have hAB_sum := card_product_false_add_true f A B
  have hZ1_nn : (0 : ℝ) ≤ (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ) := Nat.cast_nonneg _
  have h2p_nn : 0 ≤ (2 / p) * (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ) := by positivity
  have hAB_pos : 0 < (#A : ℝ) * (#B : ℝ) := by linarith
  have hAB_nat : 0 < #A * #B := by exact_mod_cast hAB_pos
  refine ⟨A, B, Finset.card_pos.mp (Nat.pos_of_mul_pos_right hAB_nat),
    Finset.card_pos.mp (Nat.pos_of_mul_pos_left hAB_nat), ?_, ?_⟩
  · have hpow : (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ T * (2 : ℝ) ^ (2 * T + 5) = 1 := by
      have h14 : (1 / 4 : ℝ) ^ T * ((2 : ℝ) ^ 2) ^ T = 1 := by
        rw [← mul_pow]
        norm_num
      rw [pow_add, pow_mul]
      linear_combination (1 / 32 : ℝ) * (2 : ℝ) ^ 5 * h14
    calc ((Fintype.card X * Fintype.card Y : ℕ) : ℝ)
        = target * (2 : ℝ) ^ (2 * T + 5) := by
          dsimp only [target]
          rw [Nat.cast_mul]
          linear_combination -((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * hpow
      _ ≤ (#A : ℝ) * (#B : ℝ) * (2 : ℝ) ^ (2 * T + 5) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hlt : (2 / p) * (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ) <
        (#A : ℝ) * (#B : ℝ) := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt (div_pos hp_pos zero_lt_two)
    have hcancel : (p / 2) * ((2 / p) * (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ)) =
        (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ) := by field_simp
    exact hcancel ▸ hmul

/-- Single density-halving step via SVD, Markov truncation, orthogonal norm padding, and `T`
independent Gaussian hyperplanes. -/
private theorem exists_subrectangle_density_halved {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) (R : ℕ)
    (hR : (communicationMatrix ℝ f).rank ≤ R)
    (hp0 : 0 < (#{q : X × Y | f q.1 q.2 = true} : ℝ))
    (hp_half : (#{q : X × Y | f q.1 q.2 = true} : ℝ) /
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ 1 / 2)
    (hL2 : 1 ≤ 4 * √(((#{q : X × Y | f q.1 q.2 = true} : ℝ) /
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) * R)) :
    let p : ℝ := (#{q : X × Y | f q.1 q.2 = true} : ℝ) /
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
    let T : ℕ := Nat.ceil (3 * Real.pi * Real.log 2 * (4 * √(p * R)))
    ∃ (A : Finset X) (B : Finset Y),
      A.Nonempty ∧ B.Nonempty ∧
      ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤ (#A * #B : ℝ) * (2 : ℝ) ^ (2 * T + 5) ∧
      (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ) < (p / 2) * (#A * #B : ℝ) := by
  classical
  intro p T
  set nx : ℝ := (Fintype.card X : ℝ)
  set ny : ℝ := (Fintype.card Y : ℝ)
  have hxy_pos : 0 < nx * ny := mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr Fintype.card_pos)
  have hp_pos : 0 < p := div_pos hp0 hxy_pos
  set L2 : ℝ := 4 * √(p * R)
  obtain ⟨P, a, b, X₁, Y₁, hab_dot, hX₁_card, hY₁_card, ha_le, hb_le⟩ :=
    exists_balanced_embedding f R hR hp0
  obtain ⟨uhat, vhat, hu_norm, hv_norm, huv_inner⟩ :=
    exists_unit_padded_vectors (lt_of_lt_of_le zero_lt_one hL2) hab_dot ha_le hb_le
  have hS₁_le : (#((X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = true) : ℝ) ≤
      (#{q : X × Y | f q.1 q.2 = true} : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun q hq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq.2)
  have hS₀_ge :
      (1 / 16 : ℝ) * (nx * ny) ≤ (#((X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = false) : ℝ) := by
    have hprod := card_product_false_add_true f X₁ Y₁
    have hN1_le : (#{q : X × Y | f q.1 q.2 = true} : ℝ) ≤ (1 / 2 : ℝ) * (nx * ny) :=
      (div_le_iff₀ hxy_pos).mp hp_half
    nlinarith [mul_le_mul hX₁_card hY₁_card (by positivity) (by positivity)]
  have hS₁_card : (#((X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = true) : ℝ) ≤ p * (nx * ny) := by
    rwa [div_mul_cancel₀ _ hxy_pos.ne']
  obtain ⟨ω, hω⟩ := exists_hyperplane_witness f hp_pos hL2 hu_norm hv_norm huv_inner hS₀_ge hS₁_card
  exact subrectangle_of_hyperplane_witness f hp_pos ω hω

/-- Immediate `0`-monochromatic termination when `4 √(p * R) < 1`. -/
private theorem exists_zero_rectangle_of_small_density {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) (R : ℕ)
    (hR : (communicationMatrix ℝ f).rank ≤ R)
    (hp0 : 0 < (#{q : X × Y | f q.1 q.2 = true} : ℝ))
    (hsmall : 4 * √(((#{q : X × Y | f q.1 q.2 = true} : ℝ) /
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) * R) < 1) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, f x y = false) ∧
      Fintype.card X * Fintype.card Y ≤ #A * #B * 2 := by
  classical
  obtain ⟨P, a, b, X₁, Y₁, hab_dot, hX₁_card, hY₁_card, ha_le, hb_le⟩ :=
    exists_balanced_embedding f R hR hp0
  set Bnd : ℝ := 4 * √(((#{q : X × Y | f q.1 q.2 = true} : ℝ) /
    ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) * R)
  refine ⟨X₁, Y₁, fun x hx y hy => ?_, ?_⟩
  · have hcs : (communicationMatrix ℝ f x y) ^ 2 ≤
        (∑ k : P, a x k ^ 2) * (∑ k : P, b y k ^ 2) := by
      rw [← hab_dot x y]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (a x) (b y)
    have hM2 : (communicationMatrix ℝ f x y) ^ 2 < 1 := by
      have hBnd_nonneg : 0 ≤ Bnd := by positivity
      have hprod : (∑ k : P, a x k ^ 2) * (∑ k : P, b y k ^ 2) ≤ Bnd * Bnd :=
        mul_le_mul (ha_le x hx) (hb_le y hy) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hBnd_nonneg
      nlinarith
    cases hf : f x y
    · rfl
    · simp only [communicationMatrix_apply, hf, ↓reduceIte, one_pow] at hM2
      linarith
  · have hreal : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ (#X₁ : ℝ) * (#Y₁ : ℝ) * 2 := by
      have hprod := mul_le_mul hX₁_card hY₁_card (by positivity) (by positivity)
      nlinarith
    exact_mod_cast hreal

/-- Numeric helper: `3 * π * ln 2 < 7`. -/
private theorem three_mul_pi_mul_log_two_lt_seven : 3 * Real.pi * Real.log 2 < 7 := by
  have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  have hlog : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  nlinarith [Real.pi_pos, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

/-- For every `r ≥ 1`, `√(r + 1) ≤ 2 * Nat.sqrt r`. -/
private theorem sqrt_succ_le_two_natSqrt {r : ℕ} (hr : 1 ≤ r) :
    √((r + 1 : ℕ) : ℝ) ≤ 2 * (Nat.sqrt r : ℝ) := by
  have h1 : r + 1 ≤ 4 * (Nat.sqrt r) ^ 2 := by
    have hs1 : 1 ≤ Nat.sqrt r := Nat.sqrt_pos.mpr hr
    have hlt : r < (Nat.sqrt r + 1) ^ 2 := Nat.lt_succ_sqrt' r
    nlinarith
  have hreal : ((r + 1 : ℕ) : ℝ) ≤ (2 * (Nat.sqrt r : ℝ)) ^ 2 := by
    have : ((r + 1 : ℕ) : ℝ) ≤ 4 * (Nat.sqrt r : ℝ) ^ 2 := by cast_linarith [h1]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hreal⟩

/-- Trivial full-matrix `false`-monochromatic witness when `f` has no `true` entries. -/
private theorem exists_zero_rectangle_of_no_true {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (R s : ℕ) (hp0 : #{q : X × Y | f q.1 q.2 = true} = 0) :
    ∃ (A : Finset X) (B : Finset Y) (E : ℕ),
      (∀ x ∈ A, ∀ y ∈ B, f x y = false) ∧
      Fintype.card X * Fintype.card Y ≤ #A * #B * 2 ^ E ∧
      (E : ℝ) ≤ 1 + ∑ i ∈ Finset.Ico s (Nat.log 2 (16 * R)),
        (56 * √(R : ℝ) * (1 / √2) ^ (i + 1) + 7) := by
  refine ⟨Finset.univ, Finset.univ, 0, fun x _ y _ => ?_, by simp, ?_⟩
  · have hnot : (x, y) ∉ Finset.univ.filter (fun q : X × Y => f q.1 q.2 = true) := by
      rw [Finset.card_eq_zero.mp hp0]
      exact Finset.notMem_empty _
    simpa using hnot
  · simp only [Nat.cast_zero]
    have hsum : 0 ≤ ∑ i ∈ Finset.Ico s (Nat.log 2 (16 * R)),
        (56 * √(R : ℝ) * (1 / √2) ^ (i + 1) + 7) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith

/-- Base-case density bound: `p ≤ (1 / 2) ^ (log₂ (16 * R) + 1)` implies `4 * √(p * R) < 1`. -/
private theorem four_mul_sqrt_lt_one_of_log_eq {p : ℝ} {R s : ℕ} (hp : 0 ≤ p)
    (hs : s = Nat.log 2 (16 * R)) (hdens : p ≤ (1 / 2 : ℝ) ^ (s + 1)) :
    4 * √(p * R) < 1 := by
  have hlt : 16 * R < 2 ^ (s + 1) := by
    rw [hs]
    exact Nat.lt_pow_succ_log_self one_lt_two (16 * R)
  have h16 : 16 * (p * R) < 1 := by
    have hpow : (16 * R : ℝ) < (2 : ℝ) ^ (s + 1) := by exact_mod_cast hlt
    calc 16 * (p * R) ≤ 16 * ((1 / 2 : ℝ) ^ (s + 1) * R) := by gcongr
      _ = (16 * R : ℝ) / (2 : ℝ) ^ (s + 1) := by
          rw [one_div_pow]
          ring
      _ < 1 := (div_lt_one (by positivity)).mpr hpow
  have hsq : (4 * √(p * R)) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  nlinarith [Real.sqrt_nonneg (p * R)]

/-- Restricting `f` to `A × B` preserves the `1`-density halving bound on subtype domains. -/
private theorem submatrix_true_density_le {X Y : Type*} (f : X → Y → Bool)
    {A : Finset X} {B : Finset Y} (hAne : A.Nonempty) (hBne : B.Nonempty) {p : ℝ} {s : ℕ}
    (hdens : p ≤ (1 / 2 : ℝ) ^ (s + 1))
    (hdens1 : (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ) < (p / 2) * (#A * #B : ℝ)) :
    (#{q : A × B | f q.1.val q.2.val = true} : ℝ) / (Fintype.card A * Fintype.card B : ℝ) ≤
      (1 / 2 : ℝ) ^ ((s + 1) + 1) := by
  classical
  have hcard_eq : #{q : A × B | f q.1.val q.2.val = true} =
      #((A ×ˢ B).filter fun q => f q.1 q.2 = true) := by
    refine Finset.card_bij (fun q _ => (q.1.val, q.2.val)) (fun q hq => ?_)
      (fun q₁ _ q₂ _ h => by
        rcases q₁ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
        rcases q₂ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
        cases h
        rfl) (fun q hq => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hq ⊢
      exact ⟨⟨q.1.property, q.2.property⟩, hq⟩
    · simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(⟨q.1, hq.1.1⟩, ⟨q.2, hq.1.2⟩), by simp [hq.2], rfl⟩
  rw [hcard_eq, Fintype.card_coe, Fintype.card_coe]
  have hABpos : (0 : ℝ) < (#A : ℝ) * (#B : ℝ) := by
    exact_mod_cast Nat.mul_pos (Finset.card_pos.mpr hAne) (Finset.card_pos.mpr hBne)
  rw [div_le_iff₀ hABpos]
  calc (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ)
      ≤ (p / 2) * (#A * #B : ℝ) := hdens1.le
    _ ≤ ((1 / 2 : ℝ) ^ (s + 1) / 2) * (#A * #B : ℝ) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdens (by norm_num)) hABpos.le
    _ = (1 / 2 : ℝ) ^ (s + 1 + 1) * (#A * #B : ℝ) := by
        rw [pow_succ]
        ring

/-- Per-round hyperplane count bound: `⌈3 π (ln 2) * 4 √(p R)⌉ ≤ 28 √R (1 / √2)^{s+1} + 1`. -/
private theorem ceil_hyperplanes_le_geom {p : ℝ} {R s : ℕ}
    (hdens : p ≤ (1 / 2 : ℝ) ^ (s + 1)) :
    (Nat.ceil (3 * Real.pi * Real.log 2 * (4 * √(p * R))) : ℝ) ≤
      28 * √(R : ℝ) * (1 / √2) ^ (s + 1) + 1 := by
  have hceil : (Nat.ceil (3 * Real.pi * Real.log 2 * (4 * √(p * R))) : ℝ) <
      3 * Real.pi * Real.log 2 * (4 * √(p * R)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hsqrt_pow : √((1 / 2 : ℝ) ^ (s + 1)) = (1 / √2) ^ (s + 1) := by real_log
  have hsqrt_le : √(p * R) ≤ √(R : ℝ) * (1 / √2) ^ (s + 1) := by
    calc √(p * R) ≤ √((1 / 2 : ℝ) ^ (s + 1) * R) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hdens (Nat.cast_nonneg R))
      _ = √(R : ℝ) * √((1 / 2 : ℝ) ^ (s + 1)) := by
          rw [mul_comm, Real.sqrt_mul (Nat.cast_nonneg R)]
      _ = √(R : ℝ) * (1 / √2) ^ (s + 1) := by rw [hsqrt_pow]
  have h4 : 3 * Real.pi * Real.log 2 * (4 * √(p * R)) ≤ 28 * √(R : ℝ) * (1 / √2) ^ (s + 1) := by
    calc 3 * Real.pi * Real.log 2 * (4 * √(p * R))
        ≤ 7 * (4 * √(p * R)) :=
          mul_le_mul_of_nonneg_right three_mul_pi_mul_log_two_lt_seven.le (by positivity)
      _ = 28 * √(p * R) := by ring
      _ ≤ 28 * (√(R : ℝ) * (1 / √2) ^ (s + 1)) := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      _ = 28 * √(R : ℝ) * (1 / √2) ^ (s + 1) := by ring
  linarith

/-- Iterated density halving: if `f` has real rank at most `R ≥ 1` and `1`-density at most
`2 ^ (-(s + 1))`, then `f` contains a `false`-monochromatic rectangle of density at least
`2 ^ (-E)` where `E ≤ 1 + ∑ i ∈ Ico s (log₂ (16 R)), (56 √R (1 / √2) ^ (i + 1) + 7)`. -/
private theorem exists_zero_rectangle_iter (R : ℕ) (hR1 : 1 ≤ R) :
    ∀ (fuel s : ℕ) {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (f : X → Y → Bool),
      (communicationMatrix ℝ f).rank ≤ R →
      s + fuel = Nat.log 2 (16 * R) →
      (#{q : X × Y | f q.1 q.2 = true} : ℝ) / (Fintype.card X * Fintype.card Y : ℝ) ≤
        (1 / 2 : ℝ) ^ (s + 1) →
      ∃ (A : Finset X) (B : Finset Y) (E : ℕ),
        (∀ x ∈ A, ∀ y ∈ B, f x y = false) ∧
        Fintype.card X * Fintype.card Y ≤ #A * #B * 2 ^ E ∧
        (E : ℝ) ≤ 1 + ∑ i ∈ Finset.Ico s (Nat.log 2 (16 * R)),
          (56 * √(R : ℝ) * (1 / √2) ^ (i + 1) + 7) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s X Y _ _ _ _ f hrank hs hdens
    classical
    by_cases hp0 : #{q : X × Y | f q.1 q.2 = true} = 0
    · exact exists_zero_rectangle_of_no_true f R s hp0
    · have hp_pos : (0 : ℝ) < #{q : X × Y | f q.1 q.2 = true} :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
      have hsmall := four_mul_sqrt_lt_one_of_log_eq (by positivity) (by omega) hdens
      obtain ⟨A, B, hmono, harea⟩ := exists_zero_rectangle_of_small_density f R hrank hp_pos hsmall
      refine ⟨A, B, 1, hmono, by simpa using harea, ?_⟩
      simp only [Nat.cast_one, le_add_iff_nonneg_right]
      exact Finset.sum_nonneg fun _ _ => by positivity
  | succ fuel ih =>
    intro s X Y _ _ _ _ f hrank hs hdens
    classical
    by_cases hp0 : #{q : X × Y | f q.1 q.2 = true} = 0
    · exact exists_zero_rectangle_of_no_true f R s hp0
    · have hp_pos : (0 : ℝ) < #{q : X × Y | f q.1 q.2 = true} :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
      set p : ℝ := (#{q : X × Y | f q.1 q.2 = true} : ℝ) / (Fintype.card X * Fintype.card Y : ℝ)
      by_cases hL2 : 1 ≤ 4 * √(p * R)
      · have hp_half : p ≤ 1 / 2 := hdens.trans (by
          calc (1 / 2 : ℝ) ^ (s + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = 1 / 2 := pow_one _)
        obtain ⟨A, B, hAne, hBne, harea1, hdens1⟩ :=
          exists_subrectangle_density_halved f R hrank hp_pos hp_half hL2
        set T : ℕ := Nat.ceil (3 * Real.pi * Real.log 2 * (4 * √(p * R)))
        have : Nonempty A := hAne.to_subtype
        have : Nonempty B := hBne.to_subtype
        have hgrank : (communicationMatrix ℝ fun (x : A) (y : B) => f x.val y.val).rank ≤ R :=
          (Matrix.rank_submatrix_le (communicationMatrix ℝ f) Subtype.val Subtype.val).trans hrank
        obtain ⟨A', B', E', hmono', harea', hE'⟩ :=
          ih (s + 1) (fun (x : A) (y : B) => f x.val y.val) hgrank (by omega)
            (submatrix_true_density_le f hAne hBne hdens hdens1)
        refine ⟨A'.image Subtype.val, B'.image Subtype.val, (2 * T + 5) + E', ?_, ?_, ?_⟩
        · intro x hx y hy
          obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
          exact hmono' x' hx' y' hy'
        · have harea1_nat : Fintype.card X * Fintype.card Y ≤ #A * #B * 2 ^ (2 * T + 5) := by
            exact_mod_cast harea1
          rw [Fintype.card_coe, Fintype.card_coe] at harea'
          rw [Finset.card_image_of_injective _ Subtype.val_injective,
            Finset.card_image_of_injective _ Subtype.val_injective, pow_add]
          calc Fintype.card X * Fintype.card Y
              ≤ (#A * #B) * 2 ^ (2 * T + 5) := harea1_nat
            _ ≤ (#A' * #B' * 2 ^ E') * 2 ^ (2 * T + 5) := Nat.mul_le_mul_right _ harea'
            _ = #A' * #B' * (2 ^ (2 * T + 5) * 2 ^ E') := by ring
        · have hT_bound := ceil_hyperplanes_le_geom (R := R) (s := s) hdens
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : s < Nat.log 2 (16 * R))]
          cast_linarith [hT_bound, hE']
      · obtain ⟨A, B, hmono, harea⟩ :=
          exists_zero_rectangle_of_small_density f R hrank hp_pos (not_le.mp hL2)
        refine ⟨A, B, 1, hmono, by simpa using harea, ?_⟩
        simp only [Nat.cast_one, le_add_iff_nonneg_right]
        exact Finset.sum_nonneg fun _ _ => by positivity

/-- Geometric series bound: `∑ i ∈ range m, (1 / √2) ^ (i + 1) < 5 / 2`. -/
private theorem sum_inv_sqrt_two_pow_lt (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 / √2 : ℝ) ^ (i + 1) < 5 / 2 := by
  have hq_pos : (0 : ℝ) < 1 / √2 := by positivity
  have hq_lt : (1 / √2 : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsum : ∑ i ∈ Finset.range m, (1 / √2 : ℝ) ^ (i + 1) =
      (1 / √2) * ∑ i ∈ Finset.range m, (1 / √2 : ℝ) ^ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ']
  rw [hsum, geom_sum_eq hq_lt.ne]
  have hle : ((1 / √2 : ℝ) ^ m - 1) / (1 / √2 - 1) ≤ 1 / (1 - 1 / √2) := by
    rw [show ((1 / √2 : ℝ) ^ m - 1) / (1 / √2 - 1) = (1 - (1 / √2 : ℝ) ^ m) / (1 - 1 / √2) by
      rw [← neg_div_neg_eq]
      congr 1 <;> ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le m]) (by linarith)
  have hval : (1 / √2 : ℝ) * (1 / (1 - 1 / √2)) < 5 / 2 := by
    have hsqrt2 : (1.4 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h1 : (1 / √2 : ℝ) * (1 / (1 - 1 / √2)) = 1 / (√2 - 1) := by
      have hne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hne2 : √2 - 1 ≠ 0 := by linarith
      field_simp
    rw [h1, div_lt_iff₀ (by linarith)]
    linarith
  exact (mul_le_mul_of_nonneg_left hle hq_pos.le).trans_lt hval

/-- Elementary quadratic-vs-exponential bound: `(s + 1) ^ 2 ≤ 2 ^ (2 * s)` for every `s ≥ 1`. -/
private theorem sq_succ_le_two_pow_two_mul {s : ℕ} (hs : 1 ≤ s) : (s + 1) ^ 2 ≤ 2 ^ (2 * s) := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have h1 : (s + 1 + 1) ^ 2 ≤ 4 * (s + 1) ^ 2 := by nlinarith
    calc (s + 1 + 1) ^ 2 ≤ 4 * (s + 1) ^ 2 := h1
      _ ≤ 4 * 2 ^ (2 * s) := Nat.mul_le_mul_left 4 ih
      _ = 2 ^ (2 * (s + 1)) := by
          rw [show 2 * (s + 1) = 2 * s + 2 by ring, pow_add]
          ring

/-- For every `r ≥ 1`, `Nat.log 2 (r + 1) ≤ 2 * Nat.sqrt r`. -/
private theorem log_succ_le_two_natSqrt {r : ℕ} (hr : 1 ≤ r) :
    Nat.log 2 (r + 1) ≤ 2 * Nat.sqrt r := by
  refine Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) ?_)
  have hs1 : 1 ≤ Nat.sqrt r := Nat.sqrt_pos.mpr hr
  have hlt : r + 1 ≤ (Nat.sqrt r + 1) ^ 2 := Nat.lt_succ_sqrt' r
  have hpow : (Nat.sqrt r + 1) ^ 2 < 2 ^ (2 * Nat.sqrt r + 1) :=
    (sq_succ_le_two_pow_two_mul hs1).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))
  exact lt_of_le_of_lt hlt hpow

/-- Summing the geometric exponent series yields `E ≤ 323 * Nat.sqrt r`. -/
private theorem monochromatic_exponent_le {r E : ℕ} (hr1 : 1 ≤ r)
    (hE : (E : ℝ) ≤ 1 + ∑ i ∈ Finset.Ico 0 (Nat.log 2 (16 * (r + 1))),
      (56 * √((r + 1 : ℕ) : ℝ) * (1 / √2) ^ (i + 1) + 7)) :
    E ≤ 323 * Nat.sqrt r := by
  set R := r + 1
  have hlog16 : Nat.log 2 (16 * R) = Nat.log 2 R + 4 := by
    have h1 : 16 * R = (((R * 2) * 2) * 2) * 2 := by ring
    rw [h1, Nat.log_mul_base one_lt_two (by omega), Nat.log_mul_base one_lt_two (by omega),
      Nat.log_mul_base one_lt_two (by omega), Nat.log_mul_base one_lt_two (by omega)]
  have hsum : ∑ i ∈ Finset.Ico 0 (Nat.log 2 (16 * R)),
      (56 * √(R : ℝ) * (1 / √2) ^ (i + 1) + 7) ≤ 140 * √(R : ℝ) + 7 * (Nat.log 2 R + 4 : ℝ) := by
    rw [Nat.Ico_zero_eq_range, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, hlog16]
    have h1 : 56 * √(R : ℝ) * ∑ i ∈ Finset.range (Nat.log 2 R + 4), (1 / √2 : ℝ) ^ (i + 1) ≤
        56 * √(R : ℝ) * (5 / 2) :=
      mul_le_mul_of_nonneg_left (sum_inv_sqrt_two_pow_lt (Nat.log 2 R + 4)).le (by positivity)
    cast_linarith [h1]
  have hsr1 : 1 ≤ Nat.sqrt r := Nat.sqrt_pos.mpr hr1
  have hsqrtR : √(R : ℝ) ≤ 2 * (Nat.sqrt r : ℝ) := sqrt_succ_le_two_natSqrt hr1
  have hlogR : Nat.log 2 R ≤ 2 * Nat.sqrt r := log_succ_le_two_natSqrt hr1
  have hE_real : (E : ℝ) ≤ (323 * Nat.sqrt r : ℕ) := by
    cast_linarith [hE, hsum, hsqrtR, hlogR, hsr1]
  exact_mod_cast hE_real

/-- Complementing a Boolean matrix increases its real rank by at most `1` and complements its
`true`-density. -/
private theorem rank_and_density_not {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool)
    (hp : ¬(#{q : X × Y | f q.1 q.2 = true} : ℝ) / (Fintype.card X * Fintype.card Y : ℝ) ≤ 1 / 2) :
    (communicationMatrix ℝ fun x y => !f x y).rank ≤ (communicationMatrix ℝ f).rank + 1 ∧
      (#{q : X × Y | (!f q.1 q.2) = true} : ℝ) / (Fintype.card X * Fintype.card Y : ℝ) ≤ 1 / 2 := by
  classical
  constructor
  · have hsub : (communicationMatrix ℝ fun x y => !f x y) =
        (Matrix.of fun (_ : X) (_ : Y) => (1 : ℝ)) - communicationMatrix ℝ f := by
      ext x y
      simp only [communicationMatrix_apply, Matrix.sub_apply, Matrix.of_apply]
      cases f x y <;> norm_num
    rw [hsub]
    have hone : (Matrix.of fun (_ : X) (_ : Y) => (1 : ℝ)).rank ≤ 1 := by
      simpa [Matrix.vecMulVec] using
        Matrix.rank_vecMulVec_le (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ))
    exact (Matrix.rank_sub_le _ _).trans (by omega)
  · have hcomp : #{q : X × Y | (!f q.1 q.2) = true} + #{q : X × Y | f q.1 q.2 = true} =
        Fintype.card X * Fintype.card Y := by
      have hdisj : Disjoint (Finset.univ.filter fun q : X × Y => (!f q.1 q.2) = true)
          (Finset.univ.filter fun q : X × Y => f q.1 q.2 = true) :=
        Finset.disjoint_filter.mpr fun q _ hg hf => by simp [hf] at hg
      have hunion : (Finset.univ.filter fun q : X × Y => (!f q.1 q.2) = true) ∪
          (Finset.univ.filter fun q : X × Y => f q.1 q.2 = true) = Finset.univ := by
        ext q
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases f q.1 q.2 <;> simp
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_prod] at h
      exact h.symm
    have hNpos : (0 : ℝ) < Fintype.card X * Fintype.card Y := by
      exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
    have hgt : (1 / 2 : ℝ) < (#{q : X × Y | f q.1 q.2 = true} : ℝ) /
        (Fintype.card X * Fintype.card Y : ℝ) := not_le.mp hp
    rw [div_le_iff₀ hNpos]
    rw [lt_div_iff₀ hNpos] at hgt
    cast_linarith [hcomp, hgt]

/-- **Large monochromatic rectangles for low-rank Boolean matrices**
[SudakovTomon2025, Theorem 1.1]: every Boolean function `f : X → Y → Bool` on finite sets whose
real communication matrix has rank `r` contains a monochromatic rectangle `A × B` of density at
least `2 ^ (-(323 * Nat.sqrt r))`. This strengthens the `2 ^ (-O(√r log r))` bound of [Lovett2016]
via a self-contained SVD and Sheppard Gaussian hyperplane rounding proof. -/
theorem exists_monochromatic_rectangle_of_rank {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) :
    ∃ (A : Finset X) (B : Finset Y) (b : Bool),
      (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧
      Fintype.card X * Fintype.card Y ≤
        #A * #B * 2 ^ (323 * Nat.sqrt (communicationMatrix ℝ f).rank) := by
  classical
  rcases isEmpty_or_nonempty X with hX | _
  · exact ⟨∅, ∅, false, fun x hx => (Finset.notMem_empty x hx).elim, by simp⟩
  rcases isEmpty_or_nonempty Y with hY | _
  · exact ⟨∅, ∅, false, fun x hx => (Finset.notMem_empty x hx).elim, by simp⟩
  set r := (communicationMatrix ℝ f).rank
  by_cases hr0 : r = 0
  · have hM0 : communicationMatrix ℝ f = 0 := Matrix.rank_eq_zero_iff.mp hr0
    refine ⟨Finset.univ, Finset.univ, false, fun x _ y _ => ?_, by simp [hr0]⟩
    have hxy := congrFun (congrFun hM0 x) y
    simp only [communicationMatrix_apply, Matrix.zero_apply] at hxy
    cases h : f x y
    · rfl
    · simp [h] at hxy
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    by_cases hp : (#{q : X × Y | f q.1 q.2 = true} : ℝ) /
        (Fintype.card X * Fintype.card Y : ℝ) ≤ 1 / 2
    · obtain ⟨A, B, E, hmono, harea, hE⟩ := exists_zero_rectangle_iter (r + 1) (by omega)
        (Nat.log 2 (16 * (r + 1))) 0 f (by omega) (by omega) (by simpa using hp)
      exact ⟨A, B, false, hmono, harea.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by norm_num) (monochromatic_exponent_le hr1 hE)))⟩
    · obtain ⟨hgrank, hgdens⟩ := rank_and_density_not f hp
      obtain ⟨A, B, E, hmono, harea, hE⟩ := exists_zero_rectangle_iter (r + 1) (by omega)
        (Nat.log 2 (16 * (r + 1))) 0 (fun x y => !f x y) hgrank (by omega) (by simpa using hgdens)
      refine ⟨A, B, true, fun x hx y hy => ?_, harea.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by norm_num) (monochromatic_exponent_le hr1 hE)))⟩
      simpa using hmono x hx y hy

end LovettSheppard

/-! ### Main `O(√r)` communication complexity upper bound -/

section MainTheorem

/-- For every `r ≥ 2`, `Nat.clog 2 r ≤ 2 * √r`. -/
private theorem clog_le_two_sqrt {r : ℕ} (hr : 2 ≤ r) : (Nat.clog 2 r : ℝ) ≤ 2 * √(r : ℝ) := by
  have hnat : Nat.clog 2 r ≤ 2 * Nat.sqrt r := by
    refine Nat.clog_le_of_le_pow ?_
    have hs1 : 1 ≤ Nat.sqrt r := Nat.sqrt_pos.mpr (by omega)
    exact le_trans (Nat.lt_succ_sqrt' r).le (sq_succ_le_two_pow_two_mul hs1)
  have hsqrt : (Nat.sqrt r : ℝ) ≤ √(r : ℝ) := Real.le_sqrt_of_sq_le <| by
    rw [sq]
    exact_mod_cast Nat.sqrt_le r
  cast_linarith [hnat, hsqrt]

/-- Every Boolean function satisfies `SubmatrixMonoDensity ℝ f (fun r => 323 * Nat.sqrt r)`. -/
private theorem submatrixMonoDensity_sqrt_rank {X Y : Type*} (f : X → Y → Bool) :
    SubmatrixMonoDensity ℝ f (fun r => 323 * Nat.sqrt r) := by
  classical
  intro S T _ _
  obtain ⟨A₀, B₀, b, hmono, hdens⟩ :=
    exists_monochromatic_rectangle_of_rank fun (x : S) (y : T) => f x.val y.val
  refine ⟨A₀.image Subtype.val, B₀.image Subtype.val, b, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp hx
    exact x'.property
  · intro y hy
    obtain ⟨y', -, rfl⟩ := Finset.mem_image.mp hy
    exact y'.property
  · intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact hmono x' hx' y' hy'
  · rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _ Subtype.val_injective]
    simpa only [Fintype.card_coe] using hdens

/-- **Root-of-rank upper bound on deterministic communication complexity**
[SudakovTomon2025, Theorem 1.1 and §1]: every Boolean function `f : X → Y → Bool` on finite sets
whose real communication matrix has rank `r` has deterministic communication complexity at most
`8000 * Nat.sqrt r`. This strengthens the `O(√r log r)` upper bound of [Lovett2016, Theorem 1.1]. -/
theorem ecomplexityFun_le_sqrt_rank {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool) :
    Protocol.ecomplexityFun f ≤
      ((8000 * Nat.sqrt (communicationMatrix ℝ f).rank : ℕ) : ℕ∞) := by
  let Φ : ℕ → ℕ := fun r => 323 * Nat.sqrt r
  have hΦ : Monotone Φ := fun _ _ h => Nat.mul_le_mul_left 323 (Nat.sqrt_le_sqrt h)
  let d : ℕ → ℕ := fun r => Nat.floor (4000 * √(r : ℝ))
  have hd1 : 2 ≤ d 1 := Nat.le_floor (by norm_num)
  have hd : ∀ r ≥ 2, 2 * (Φ r + Nat.clog 2 r + 2) + d ((r + 1) / 2) ≤ d r := by
    intro r hr
    refine Nat.le_floor ?_
    have hsqrt_le : (Nat.sqrt r : ℝ) ≤ √(r : ℝ) := Real.le_sqrt_of_sq_le <| by
      rw [sq]
      exact_mod_cast Nat.sqrt_le r
    have hclog := clog_le_two_sqrt hr
    have h1_le_sqrt : (1 : ℝ) ≤ √(r : ℝ) := Real.le_sqrt_of_sq_le (by
      rw [one_pow]
      exact_mod_cast (show 1 ≤ r by omega))
    have hhalf : √((((r + 1) / 2 : ℕ) : ℝ)) ≤ (5 / 6 : ℝ) * √(r : ℝ) := by
      have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have h0 : (0 : ℝ) < (((r + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < (r + 1) / 2)
      have hle : (((r + 1) / 2 : ℕ) : ℝ) ≤ (25 / 36 : ℝ) * r := by
        cast_linarith [show 3 * ((r + 1) / 2) ≤ 2 * r by omega]
      real_log [hle]
    have hfloor : (d ((r + 1) / 2) : ℝ) ≤ 4000 * √((((r + 1) / 2 : ℕ) : ℝ)) :=
      Nat.floor_le (by positivity)
    dsimp only [Φ]
    cast_linarith [hsqrt_le, hclog, h1_le_sqrt, hhalf, hfloor]
  have hmain := ecomplexityFun_le_of_submatrixMonoDensity_rec ℝ f Φ hΦ d hd1 hd
    (submatrixMonoDensity_sqrt_rank f) (communicationMatrix ℝ f).rank le_rfl
  refine hmain.trans ?_
  set r := (communicationMatrix ℝ f).rank
  have hle : d r ≤ 8000 * Nat.sqrt r := by
    by_cases hr0 : r = 0
    · simp [d, hr0]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hsqrt_le : √(r : ℝ) ≤ 2 * (Nat.sqrt r : ℝ) :=
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ r)).trans (sqrt_succ_le_two_natSqrt hr1)
      have hfloor : (d r : ℝ) ≤ 4000 * √(r : ℝ) := Nat.floor_le (by positivity)
      have hreal : (d r : ℝ) ≤ (8000 * Nat.sqrt r : ℕ) := by cast_linarith [hsqrt_le, hfloor]
      exact_mod_cast hreal
  exact_mod_cast hle

end MainTheorem

end Cslib.Communication
