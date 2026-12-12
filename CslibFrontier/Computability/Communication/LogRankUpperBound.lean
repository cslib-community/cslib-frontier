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
import CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.GaussianRounding
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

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

open Finset
open scoped Matrix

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

end NisanWigderson

/-! ### Singular value decomposition and Sheppard hyperplane rounding -/

section LovettSheppard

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
  obtain ⟨emb⟩ := exists_balanced_embedding f R rfl hR hp0
  set Bnd : ℝ := 4 * √(((#{q : X × Y | f q.1 q.2 = true} : ℝ) /
    ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) * R)
  refine ⟨emb.rows, emb.cols, fun x hx y hy => ?_, ?_⟩
  · have hcs : (communicationMatrix ℝ f x y) ^ 2 ≤
        (∑ k : emb.index, emb.leftVec x k ^ 2) * (∑ k : emb.index, emb.rightVec y k ^ 2) := by
      rw [← emb.dot_eq x y]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (emb.leftVec x) (emb.rightVec y)
    have hM2 : (communicationMatrix ℝ f x y) ^ 2 < 1 := by
      have hBnd_nonneg : 0 ≤ Bnd := by positivity
      have hprod : (∑ k : emb.index, emb.leftVec x k ^ 2) *
          (∑ k : emb.index, emb.rightVec y k ^ 2) ≤ Bnd * Bnd :=
        mul_le_mul (emb.left_norm_le x hx) (emb.right_norm_le y hy)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) hBnd_nonneg
      nlinarith
    cases hf : f x y
    · rfl
    · simp only [communicationMatrix_apply, hf, ↓reduceIte, one_pow] at hM2
      linarith
  · have hreal :
        (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ (#emb.rows : ℝ) * (#emb.cols : ℝ) * 2 := by
      have hprod := mul_le_mul emb.card_rows emb.card_cols (by positivity) (by positivity)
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
          exists_subrectangle_density_halved f R rfl hrank hp_pos hp_half hL2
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
