/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.Grothendieck
public import CslibFrontier.Computability.Communication.LogRankUpperBound
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Communication.Rank
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Communication.Amplification
import CslibFrontier.Computability.Communication.DirectProductDiscrepancy
import CslibFrontier.Computability.Communication.DistinctRows
import CslibFrontier.Computability.Communication.Distributional
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Sheppard
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-Rank, Discrepancy, Minority Contraction, and Gavinsky–Lovett Protocol Bridges

This module formalizes five interconnected upper-bound and reduction bridges around the log-rank
conjecture (`Cslib.Communication.LogRankConjecture`), working directly on canonical
`Cslib.Communication.Protocol.ecomplexityFun`, `Cslib.Communication.PublicCoin.ecomplexityFun`,
`Cslib.Communication.PrivateCoin.ecomplexityFun`, `Cslib.Communication.discrepancy`,
`Cslib.Communication.gamma2Norm`, `Cslib.Communication.marginComplexity`, and `Matrix.rank` (via
`Matrix.finrank_range_mulVecLin`):

1. **Real-density submatrix Nisan–Wigderson protocol bound over any field `K`:**
   Building on `SubmatrixMonoDensity K f Φ`, `ecomplexityFun_le_of_submatrixMonoDensity_rec`, and
   `ecomplexityFun_le_of_submatrixMonoDensity` from
   `CslibFrontier.Computability.Communication.LogRankUpperBound`, Section 1 provides the
   real-valued antitone density wrapper `ecomplexityFun_le_of_submatrix_real_density` over any
   field `K`.

2. **Exact basis-zeroing lemma and almost-monochromatic-to-monochromatic reduction over any
   field `K`:**
   For any finite matrix `M : Matrix X Y K` over a field `K`, if
   `4 * M.rank * #{(x, y) | M x y ≠ 0} ≤ |X| * |Y|`, discarding rows with more than `|Y| / (2 r)`
   nonzeros and zeroing out the support of a row basis (of size at most `M.rank`) yields a zero
   rectangle `A × B` with `|X| ≤ 2 * #A` and `|Y| ≤ 2 * #B`
   (`exists_zero_rectangle_of_rank_mul_nnz_le`). Applying this to `f` or `!f` turns any
   `1 / (4 (r + 1))`-almost-monochromatic Boolean matrix into a strictly monochromatic rectangle
   of density at least `1 / 4` (`exists_monochromatic_of_almost_monochromatic`).

3. **Spectral, `γ₂`-rank, and universal discrepancy lower bounds plus `c`-heavy rectangles:**
   For every finite real matrix `A` with `|A x y| ≤ 1`, combining strong SDP and bipolar duality
   for `γ₂`/`γ₂*` (`DirectProductDiscrepancy.lean`) with real singular value decomposition proves
   `gamma2Norm A ≤ √(A.rank)` (`gamma2Norm_le_sqrt_rank`), yielding
   `marginComplexity f ≤ √(signMatrix ℝ f).rank` (`marginComplexity_le_sqrt_rank`), the spectral
   bound `|X| * |Y| ≤ (signMatrix ℝ f).rank * ‖signMatrix ℝ f‖ ^ 2`
   (`card_mul_card_le_rank_mul_l2_opNorm_sq`), and the unconditional universal discrepancy lower
   bound `1 ≤ 4 * Matrix.krivineConstant * √(signMatrix ℝ f).rank * discrepancy ν f` (and
   explicit rational form `1 ≤ 8 * √((communicationMatrix ℝ f).rank + 1) * discrepancy ν f`) for
   every distribution `ν` (`one_le_four_mul_krivineConstant_mul_sqrt_rank_mul_discrepancy`,
   `one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy`). This extracts a `c`-heavy, `c`-biased
   rectangle at `c = (8 √(r + 1))⁻¹` (`exists_heavy_biased_rectangle_of_rank`) and, via Yao's
   minimax principle (`Distributional.lean`), an explicit 2-bit public-coin protocol with error at
   most `1 / 2 - (16 √(r + 1))⁻¹` (`PublicCoin.ecomplexityFun_weak_advantage_le_two_of_rank`).

4. **Combinatorial minority-density contraction, non-circular real Gaussian rounding, and `ZMod 2`
   refutation:**
   `SubmatrixMinorityContraction K f c ψ` captures any submatrix-hereditary contraction reducing
   the minority count ratio by `(c - 1) / c` (`2 ≤ c`) at density loss `2 ^ (-ψ r)`. Iterating
   `(c - 1) * ⌈log₂(2 (r + 1))⌉` steps (using the pure-`ℕ` Bernoulli bound
   `2 * k ^ k ≤ (k + 1) ^ k`) reaches the `1 / (4 (r + 1))` basis-zeroing threshold and produces
   `SubmatrixMonoDensity` (`submatrixMonoDensity_of_minorityContraction`). When `ψ r = C * √r`,
   `ecomplexityFun_le_lovett_sqrt_clog_of_minorityContraction` formalizes the abstract outer-loop
   iteration and Nisan–Wigderson compilation step (after [Lovett2016, §2]), compiling a
   caller-supplied `SubmatrixMinorityContraction K f c (fun r => C * Nat.sqrt r)` hypothesis to
   `D(f) ≤ 24 * ((c - 1) * C + 3) * √r * (⌈log₂(2 (r + 1))⌉ + 1)`. Crucially, [Lovett2016,
   Theorem 1.1] holds strictly over `ℝ`: `submatrixMinorityContraction_real` discharges
   `SubmatrixMinorityContraction ℝ f 2 (fun r => 117 * √r)` non-circularly from a single Sheppard
   Gaussian hyperplane-rounding step (`exists_subrectangle_minority_halved_of_rank`), while
   `LogRankUpperBound.ecomplexityFun_le_sqrt_rank` already proves the stronger unconditional
   `8000 * √r` bound of [SudakovTomon2025] by summing the geometric series across iterations. Over
   positive characteristic (`ZMod 2`), `O(√r)`-cost minority contraction is asymptotically false:
   the inner product `IP_n` on `BitString n` satisfies `rank_{𝔽₂}(M_{IP_n}) ≤ n`
   (`rank_communicationMatrix_zmod_two_dotProduct_le`) yet requires `Ω(n)` communication, refuting
   universal `O(√r)` minority contraction over `ZMod 2`
   (`not_forall_submatrixMinorityContraction_zmod_two`).

5. **Gavinsky–Lovett randomized-vs-rank bridge and exact Log-Rank Conjecture equivalences:**
   Amplifying a `1 / 3`-error public-coin protocol (`Amplification.lean`) to error
   `≤ 1 / (8 (r + 1))`, extracting a large low-error leaf rectangle via averaging, and applying
   basis-zeroing proves `SubmatrixMonoDensity K f (fun r => 12 * c * (⌈log₂(r + 1)⌉ + 3) + 3)`
   over any field `K` (`submatrixMonoDensity_of_publicCoin_ecomplexityFun_le`, after
   [GavinskyLovett2014]). Compiling via `ecomplexityFun_le_of_submatrixMonoDensity` yields
   Gavinsky–Lovett's deterministic-vs-randomized bound
   `D(f) ≤ 2 ⌈log₂ r⌉ (12 R_{1/3}(f) (⌈log₂(r + 1)⌉ + 3) + ⌈log₂ r⌉ + 5) + 2` over any field `K`
   (`ecomplexityFun_le_of_publicCoin_ecomplexityFun_le`, `ecomplexityFun_le_publicCoin_mul_clog_sq`,
   `ecomplexityFun_le_privateCoin_mul_clog_sq`), and establishes the exact equivalences
   `LogRankConjecture ↔ RandomizedLogRankConjecture`
   (`logRankConjecture_iff_randomizedLogRankConjecture`) and
   `LogRankConjecture ↔ PolylogMonochromaticDensity`
   (`logRankConjecture_iff_polylogMonochromaticDensity`).

## Main definitions

* `Cslib.Communication.minorityCount`: minimum of `false`- and `true`-entry counts on `S × T`.
* `Cslib.Communication.SubmatrixMinorityContraction`: submatrix-hereditary `(c - 1) / c`
  minority-density contraction.
* `Cslib.Communication.RandomizedLogRankConjecture`: polynomial-in-`log rank` bound for
  `1 / 3`-error public-coin communication complexity.
* `Cslib.Communication.PolylogMonochromaticDensity`: `2 ^ (-polylog rank)` monochromatic rectangle
  density conjecture.

## Main results

* `Cslib.Communication.ecomplexityFun_le_of_submatrix_real_density`: real-density Nisan–Wigderson
  submatrix protocol bound over any field `K`.
* `Cslib.Communication.exists_zero_rectangle_of_rank_mul_nnz_le`,
  `Cslib.Communication.exists_monochromatic_of_almost_monochromatic`: basis-zeroing and
  almost-monochromatic-to-monochromatic reductions over any field `K`.
* `Cslib.Communication.card_mul_card_le_rank_mul_l2_opNorm_sq`,
  `Cslib.Communication.gamma2Norm_le_sqrt_rank`,
  `Cslib.Communication.marginComplexity_le_sqrt_rank`: spectral and `γ₂`/margin rank bounds.
* `Cslib.Communication.one_le_four_mul_krivineConstant_mul_sqrt_rank_mul_discrepancy`,
  `Cslib.Communication.one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy`,
  `Cslib.Communication.exists_heavy_biased_rectangle_of_discrepancy`,
  `Cslib.Communication.exists_heavy_biased_rectangle_of_rank`,
  `Cslib.Communication.PublicCoin.ecomplexityFun_weak_advantage_le_two_of_rank`: universal
  discrepancy lower bounds, `c`-heavy biased rectangles, and 2-bit weak-advantage protocol.
* `Cslib.Communication.submatrixMonoDensity_of_minorityContraction`,
  `Cslib.Communication.ecomplexityFun_le_lovett_sqrt_clog_of_minorityContraction`,
  `Cslib.Communication.submatrixMinorityContraction_real`,
  `Cslib.Communication.rank_communicationMatrix_zmod_two_dotProduct_le`,
  `Cslib.Communication.not_forall_submatrixMinorityContraction_zmod_two`: combinatorial minority
  contraction, non-circular real Gaussian rounding discharge, and `ZMod 2` asymptotic refutation.
* `Cslib.Communication.submatrixMonoDensity_of_publicCoin_ecomplexityFun_le`,
  `Cslib.Communication.ecomplexityFun_le_of_publicCoin_ecomplexityFun_le`,
  `Cslib.Communication.ecomplexityFun_le_publicCoin_mul_clog_sq`,
  `Cslib.Communication.ecomplexityFun_le_privateCoin_mul_clog_sq`,
  `Cslib.Communication.logRankConjecture_iff_randomizedLogRankConjecture`,
  `Cslib.Communication.logRankConjecture_iff_polylogMonochromaticDensity`: Gavinsky–Lovett
  randomized-vs-rank bridge and exact Log-Rank Conjecture equivalences.

## References

* [N. Nisan and A. Wigderson, *On Rank vs. Communication Complexity*][NisanWigderson1995]
* [L. Lovász and M. Saks, *Communication complexity and combinatorial lattice
  theory*][LovaszSaks1993]
* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
* [S. Lovett, *Communication is Bounded by Root of Rank*][Lovett2016]
* [B. Sudakov and I. Tomon, *Matrix Discrepancy and the Log-Rank Conjecture*][SudakovTomon2025]
* [D. Gavinsky and S. Lovett, *En Route to the Log-Rank Conjecture: New Reductions and Equivalent
  Formulations*][GavinskyLovett2014]
-/

public section

namespace Cslib.Communication

open Finset BitString Probability
open scoped BigOperators Matrix RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Section 1: Real-Density Submatrix Nisan–Wigderson Protocol Bound -/

section SubmatrixNisanWigderson

/-- **Real-density Nisan–Wigderson submatrix protocol bound** over any field `K`: if every nonempty
submatrix `S × T` of `f` of `K`-rank `r'` admits a monochromatic rectangle `A × B ⊆ S × T` with
`μ r' * (#S * #T) ≤ #A * #B` (for an antitone positive density bound `μ : ℕ → ℝ`), then
`D(f) ≤ 2 * ⌈log₂ r⌉ * (⌈log₂ ⌈(μ r)⁻¹⌉₊⌉ + ⌈log₂ r⌉ + 2) + 2`. -/
theorem ecomplexityFun_le_of_submatrix_real_density (K : Type*) [Field K]
    {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool)
    (μ : ℕ → ℝ) (hμ_pos : ∀ r, 0 < μ r) (hμ_anti : Antitone μ)
    (hmono : ∀ (S : Finset X) (T : Finset Y), S.Nonempty → T.Nonempty →
      ∃ (A : Finset X) (B : Finset Y) (b : Bool),
        A ⊆ S ∧ B ⊆ T ∧ (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧
        μ (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank *
          ((#S * #T : ℕ) : ℝ) ≤ ((#A * #B : ℕ) : ℝ)) :
    Protocol.ecomplexityFun f ≤
      ((2 * Nat.clog 2 (communicationMatrix K f).rank *
        (Nat.clog 2 ⌈(μ (communicationMatrix K f).rank)⁻¹⌉₊ +
          Nat.clog 2 (communicationMatrix K f).rank + 2) + 2 : ℕ) : ℕ∞) := by
  let Φ : ℕ → ℕ := fun r => Nat.clog 2 ⌈(μ r)⁻¹⌉₊
  have hΦ : Monotone Φ := fun r₁ r₂ hr =>
    Nat.clog_mono_right 2 (Nat.ceil_mono (inv_anti₀ (hμ_pos r₂) (hμ_anti hr)))
  refine ecomplexityFun_le_of_submatrixMonoDensity K f Φ hΦ fun S T hS hT => ?_
  obtain ⟨A, B, b, hAS, hBT, hconst, hdens⟩ := hmono S T hS hT
  refine ⟨A, B, b, hAS, hBT, hconst, ?_⟩
  set r := (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank
  have hreal : ((#S * #T : ℕ) : ℝ) ≤ ((#A * #B * 2 ^ Φ r : ℕ) : ℝ) := by
    have h1 : ((#S * #T : ℕ) : ℝ) ≤ ((#A * #B : ℕ) : ℝ) * (μ r)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_right hdens (inv_nonneg.mpr (hμ_pos r).le)
      rwa [mul_comm (μ r), mul_assoc, mul_inv_cancel₀ (hμ_pos r).ne', mul_one] at hmul
    have h2 : (μ r)⁻¹ ≤ ((2 ^ Φ r : ℕ) : ℝ) := by
      calc (μ r)⁻¹ ≤ (⌈(μ r)⁻¹⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ ((2 ^ Φ r : ℕ) : ℝ) := by exact_mod_cast Nat.le_pow_clog one_lt_two _
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    simpa only [Nat.cast_mul] using h3
  exact_mod_cast hreal

end SubmatrixNisanWigderson

/-! ### Section 2: Basis-Zeroing Lemma and Almost-Monochromatic Reduction -/

section BasisZeroing

/-- **Basis-zeroing lemma** over any field `K`: if `M : Matrix X Y K` has at most
`|X| * |Y| / (4 * M.rank)` nonzero entries (expressed division-free as
`4 * M.rank * nnz ≤ |X| * |Y|`), then `M` contains a zero rectangle `A × B` with
`|X| ≤ 2 * #A` and `|Y| ≤ 2 * #B` (hence density at least `1 / 4`). -/
theorem exists_zero_rectangle_of_rank_mul_nnz_le {X Y K : Type*}
    [Fintype X] [Fintype Y] [Field K] [DecidableEq K]
    (M : Matrix X Y K)
    (hsparse : 4 * M.rank * #{q : X × Y | M q.1 q.2 ≠ 0} ≤ Fintype.card X * Fintype.card Y) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, M x y = 0) ∧
      Fintype.card X ≤ 2 * #A ∧ Fintype.card Y ≤ 2 * #B := by
  classical
  set r := M.rank
  by_cases hr0 : r = 0
  · have hM0 : M = 0 := Matrix.rank_eq_zero_iff.mp hr0
    refine ⟨Finset.univ, Finset.univ, fun x _ y _ => by simp [hM0], ?_, ?_⟩
    · simp only [Finset.card_univ]; omega
    · simp only [Finset.card_univ]; omega
  by_cases hY0 : Fintype.card Y = 0
  · have : IsEmpty Y := Fintype.card_eq_zero_iff.mp hY0
    refine ⟨Finset.univ, ∅, fun _ _ y _ => (IsEmpty.false y).elim, ?_, ?_⟩
    · simp only [Finset.card_univ]; omega
    · omega
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hYpos : 0 < Fintype.card Y := Nat.pos_of_ne_zero hY0
  let rowNnz : X → ℕ := fun x => #{y : Y | M x y ≠ 0}
  have hsum_nnz : ∑ x : X, rowNnz x = #{q : X × Y | M q.1 q.2 ≠ 0} := by
    simp only [rowNnz, Finset.card_filter, Fintype.sum_prod_type]
  let A : Finset X := Finset.univ.filter fun x : X => 2 * r * rowNnz x ≤ Fintype.card Y
  have hA_card : Fintype.card X ≤ 2 * #A := by
    let Ac : Finset X := Finset.univ \ A
    have hsplit : #Ac + #A = Fintype.card X := by
      simpa only [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    by_cases hAc : Ac.Nonempty
    · have hlt_sum : ∑ _x ∈ Ac, Fintype.card Y < ∑ x ∈ Ac, 2 * r * rowNnz x :=
        Finset.sum_lt_sum_of_nonempty hAc fun x hx => by
          have hnot : x ∉ A := (Finset.mem_sdiff.mp hx).2
          simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hnot
      have hAc_bound : #Ac * Fintype.card Y < 2 * r * #{q : X × Y | M q.1 q.2 ≠ 0} := by
        calc #Ac * Fintype.card Y = ∑ _x ∈ Ac, Fintype.card Y := by simp
          _ < ∑ x ∈ Ac, 2 * r * rowNnz x := hlt_sum
          _ ≤ ∑ x : X, 2 * r * rowNnz x :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = 2 * r * ∑ x : X, rowNnz x := (Finset.mul_sum _ _ _).symm
          _ = 2 * r * #{q : X × Y | M q.1 q.2 ≠ 0} := by rw [hsum_nnz]
      have h2lt : 2 * #Ac * Fintype.card Y < Fintype.card X * Fintype.card Y := by
        calc 2 * #Ac * Fintype.card Y = 2 * (#Ac * Fintype.card Y) := by ring
          _ < 2 * (2 * r * #{q : X × Y | M q.1 q.2 ≠ 0}) :=
              Nat.mul_lt_mul_of_pos_left hAc_bound zero_lt_two
          _ = 4 * r * #{q : X × Y | M q.1 q.2 ≠ 0} := by ring
          _ ≤ Fintype.card X * Fintype.card Y := hsparse
      have h2Ac : 2 * #Ac < Fintype.card X := Nat.lt_of_mul_lt_mul_right h2lt
      omega
    · have hAc0 : #Ac = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hAc)
      omega
  let M_A : Matrix A Y K := M.submatrix Subtype.val id
  have hMA_rank : M_Aᵀ.rank ≤ r := by
    rw [Matrix.rank_transpose]
    exact Matrix.rank_submatrix_le _ _ _
  have hrange_eq : Submodule.span K (Set.range M_Aᵀ.col) = LinearMap.range M_Aᵀ.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by ext y; simp⟩
    · rintro _ ⟨v, rfl⟩
      have hsum : M_Aᵀ.mulVecLin v = ∑ i : A, v i • M_Aᵀ.col i := by
        ext y
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.col_apply, mul_comm]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨basis, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K (Set.range M_Aᵀ.col)
  have hbfin : basis.Finite := (Set.finite_range _).subset hb_sub
  let : Fintype basis := hbfin.fintype
  have hb_card : Fintype.card basis ≤ r := by
    have hfinrank : Fintype.card basis = M_Aᵀ.rank := by
      rw [← Matrix.finrank_range_mulVecLin, ← hrange_eq, ← hb_span,
        finrank_span_set_eq_card hb_li, Set.toFinset_card]
    omega
  have hpre : ∀ v : basis, ∃ i : A, M_Aᵀ.col i = v.val := fun v => hb_sub v.property
  choose rep hrep using hpre
  let S : Finset A := Finset.univ.image rep
  have hS_card : #S ≤ r := (Finset.card_image_le).trans (by simpa using hb_card)
  let B : Finset Y := Finset.univ.filter fun y : Y => ∀ s ∈ S, M s.val y = 0
  have hB_card : Fintype.card Y ≤ 2 * #B := by
    let Bc : Finset Y := Finset.univ \ B
    have hsplit : #Bc + #B = Fintype.card Y := by
      simpa only [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    have hBc_sub : Bc ⊆ S.biUnion fun s => Finset.univ.filter fun y : Y => M s.val y ≠ 0 := by
      intro y hy
      have hnot : ¬ ∀ s ∈ S, M s.val y = 0 := by
        have hny : y ∉ B := (Finset.mem_sdiff.mp hy).2
        simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using hny
      push Not at hnot
      obtain ⟨s, hsS, hne⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩⟩
    have hBc_le : #Bc ≤ ∑ s ∈ S, rowNnz s.val :=
      (Finset.card_le_card hBc_sub).trans Finset.card_biUnion_le
    have hmul : 2 * r * #Bc ≤ r * Fintype.card Y := by
      calc 2 * r * #Bc ≤ 2 * r * ∑ s ∈ S, rowNnz s.val := Nat.mul_le_mul_left _ hBc_le
        _ = ∑ s ∈ S, 2 * r * rowNnz s.val := Finset.mul_sum _ _ _
        _ ≤ ∑ _s ∈ S, Fintype.card Y :=
            Finset.sum_le_sum fun s _ => (Finset.mem_filter.mp s.property).2
        _ = #S * Fintype.card Y := by simp
        _ ≤ r * Fintype.card Y := Nat.mul_le_mul_right _ hS_card
    have h2Bc : 2 * #Bc ≤ Fintype.card Y := by
      have hmul' : r * (2 * #Bc) ≤ r * Fintype.card Y := by linarith
      exact Nat.le_of_mul_le_mul_left hmul' (by omega)
    omega
  refine ⟨A, B, fun x hx y hy => ?_, hA_card, hB_card⟩
  let φ : (Y → K) →ₗ[K] K := LinearMap.proj y
  have hker : basis ⊆ LinearMap.ker φ := by
    intro v hv
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hv_eq : v = M_Aᵀ.col (rep ⟨v, hv⟩) := (hrep ⟨v, hv⟩).symm
    rw [hv_eq]
    have hmemS : rep ⟨v, hv⟩ ∈ S := Finset.mem_image_of_mem rep (Finset.mem_univ _)
    exact (Finset.mem_filter.mp hy).2 (rep ⟨v, hv⟩) hmemS
  have hx_mem : M_Aᵀ.col (⟨x, hx⟩ : A) ∈ LinearMap.ker φ :=
    Submodule.span_le.mpr hker
      (hb_span ▸ Submodule.subset_span (Set.mem_range_self (⟨x, hx⟩ : A)))
  simpa only [LinearMap.mem_ker, φ, LinearMap.proj_apply, Matrix.col_apply,
    Matrix.transpose_apply, M_A, Matrix.submatrix_apply, id_eq] using hx_mem

/-- **Almost-monochromatic to monochromatic reduction** over any field `K`: if a Boolean function
`f : X → Y → Bool` disagrees with a color `b` on at most `|X| * |Y| / (4 * (r + 1))` entries where
`r = rank_K (communicationMatrix K f)`, then `f` contains a `b`-monochromatic rectangle `A × B`
with `|X| ≤ 2 * #A` and `|Y| ≤ 2 * #B`. -/
theorem exists_monochromatic_of_almost_monochromatic (K : Type*) [Field K]
    {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (b : Bool)
    (herr : 4 * ((communicationMatrix K f).rank + 1) * #{q : X × Y | f q.1 q.2 ≠ b} ≤
      Fintype.card X * Fintype.card Y) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧
      Fintype.card X ≤ 2 * #A ∧ Fintype.card Y ≤ 2 * #B := by
  classical
  cases b with
  | false =>
    set M := communicationMatrix K f
    have hnnz : #{q : X × Y | M q.1 q.2 ≠ 0} = #{q : X × Y | f q.1 q.2 ≠ false} := by
      congr 1; ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, M, communicationMatrix_apply]
      cases h : f q.1 q.2 <;> simp [h]
    have hsparse :
        4 * M.rank * #{q : X × Y | M q.1 q.2 ≠ 0} ≤ Fintype.card X * Fintype.card Y := by
      rw [hnnz]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.le_succ M.rank))).trans herr
    obtain ⟨A, B, hzero, hA, hB⟩ := exists_zero_rectangle_of_rank_mul_nnz_le M hsparse
    refine ⟨A, B, fun x hx y hy => ?_, hA, hB⟩
    have hz := hzero x hx y hy
    simp only [M, communicationMatrix_apply] at hz
    cases hf : f x y
    · rfl
    · simp [hf] at hz
  | true =>
    set M := communicationMatrix K fun x y => !f x y
    have hrank_le : M.rank ≤ (communicationMatrix K f).rank + 1 := by
      have hsub : M = (Matrix.of fun (_ : X) (_ : Y) => (1 : K)) - communicationMatrix K f := by
        ext x y
        simp only [M, communicationMatrix_apply, Matrix.sub_apply, Matrix.of_apply]
        cases f x y <;> simp
      rw [hsub]
      have hone : (Matrix.of fun (_ : X) (_ : Y) => (1 : K)).rank ≤ 1 := by
        simpa [Matrix.vecMulVec] using
          Matrix.rank_vecMulVec_le (fun _ : X => (1 : K)) (fun _ : Y => (1 : K))
      exact (Matrix.rank_sub_le _ _).trans (by omega)
    have hnnz : #{q : X × Y | M q.1 q.2 ≠ 0} = #{q : X × Y | f q.1 q.2 ≠ true} := by
      congr 1; ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, M, communicationMatrix_apply]
      cases h : f q.1 q.2 <;> simp [h]
    have hsparse :
        4 * M.rank * #{q : X × Y | M q.1 q.2 ≠ 0} ≤ Fintype.card X * Fintype.card Y := by
      rw [hnnz]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hrank_le)).trans herr
    obtain ⟨A, B, hzero, hA, hB⟩ := exists_zero_rectangle_of_rank_mul_nnz_le M hsparse
    refine ⟨A, B, fun x hx y hy => ?_, hA, hB⟩
    have hz := hzero x hx y hy
    simp only [M, communicationMatrix_apply] at hz
    cases hf : f x y
    · simp [hf] at hz
    · rfl

end BasisZeroing

/-! ### Section 3: Spectral, `γ₂`-Rank, and Universal Discrepancy Lower Bounds -/

section SpectralDiscrepancy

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
    (∀ x y, M x y = ∑ k ∈ P, σ k * u k x * v k y) ∧
    (∀ k ∈ P, ∑ x, ∑ y, u k x * M x y * v k y = σ k) := by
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
  have hbilin : ∀ k ∈ P, ∑ x, ∑ y, u k x * M x y * v k y = σ k := fun k hk => by
    have hpos : 0 < ev k := (Finset.mem_filter.mp hk).2
    have hσpos : 0 < σ k := Real.sqrt_pos.mpr hpos
    calc ∑ x, ∑ y, u k x * M x y * v k y
        = ∑ y, ∑ x, u k x * M x y * v k y := Finset.sum_comm
      _ = ∑ y, (Mᵀ *ᵥ u k) y * ((σ k)⁻¹ * (Mᵀ *ᵥ u k) y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, v, Pi.smul_apply,
            smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = (σ k)⁻¹ * ∑ y, (Mᵀ *ᵥ u k) y ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
      _ = (σ k)⁻¹ * (σ k) ^ 2 := by rw [hMTu_sq k, Real.sq_sqrt hpos.le]
      _ = σ k := by field_simp [hσpos.ne']
  refine ⟨hu_norm, hv_norm, fun x y => ?_, hbilin⟩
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

/-- Real singular value decomposition via `M * Mᵀ` with bilinear evaluation, Frobenius identity,
and nuclear-norm Cauchy–Schwarz bound. -/
private theorem exists_svd_factorization {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) :
    ∃ (P : Finset X) (σ : X → ℝ) (u : X → X → ℝ) (v : X → Y → ℝ),
      #P = M.rank ∧
      (∀ k ∈ P, 0 < σ k) ∧
      (∀ k ∈ P, ∑ x, u k x ^ 2 = 1) ∧
      (∀ k ∈ P, ∑ y, v k y ^ 2 = 1) ∧
      (∀ x y, M x y = ∑ k ∈ P, σ k * u k x * v k y) ∧
      (∀ k ∈ P, ∑ x, ∑ y, u k x * M x y * v k y = σ k) ∧
      ∑ k ∈ P, σ k ^ 2 = ∑ x, ∑ y, M x y ^ 2 ∧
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
  obtain ⟨hu_norm, hv_norm, hrecon, hbilin⟩ := svd_spectral_recon M hG_psd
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
  exact ⟨P, σ, u, v, hP_card, fun k hk => Real.sqrt_pos.mpr (Finset.mem_filter.mp hk).2,
    fun k _ => hu_norm k, hv_norm, hrecon, hbilin, htrace, hcs⟩

/-- **Spectral lower bound on the sign matrix**: the Frobenius energy `|X| * |Y|` of a `±1`
sign matrix is at most its rank times the square of its Euclidean operator norm. -/
theorem card_mul_card_le_rank_mul_l2_opNorm_sq {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y → Bool) :
    ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤
      ((signMatrix ℝ f).rank : ℝ) * ‖signMatrix ℝ f‖ ^ 2 := by
  obtain ⟨P, σ, u, v, hP_card, hσ_pos, hu_norm, hv_norm, _, hbilin, hfrob, _⟩ :=
    exists_svd_factorization (signMatrix ℝ f)
  have hσ_le : ∀ k ∈ P, σ k ≤ ‖signMatrix ℝ f‖ := by
    intro k hk
    have h1 := Matrix.abs_sum_mul_le_l2_opNorm (signMatrix ℝ f) (u k) (v k)
    rw [hbilin k hk, abs_of_pos (hσ_pos k hk), hu_norm k hk, hv_norm k hk,
      Real.sqrt_one, mul_one, mul_one] at h1
    exact h1
  have hcard : ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) =
      ∑ x : X, ∑ y : Y, (signMatrix ℝ f x y) ^ 2 := by
    have hsq : ∀ x y, (signMatrix ℝ f x y) ^ 2 = 1 := fun x y => by
      simp only [signMatrix_apply]; cases f x y <;> norm_num
    simp only [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_mul]
  calc ((Fintype.card X * Fintype.card Y : ℕ) : ℝ)
      = ∑ k ∈ P, σ k ^ 2 := hcard.trans hfrob.symm
    _ ≤ ∑ _k ∈ P, ‖signMatrix ℝ f‖ ^ 2 :=
        Finset.sum_le_sum fun k hk =>
          pow_le_pow_left₀ (hσ_pos k hk).le (hσ_le k hk) 2
    _ = ((signMatrix ℝ f).rank : ℝ) * ‖signMatrix ℝ f‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, hP_card]

/-- A symmetric block PSD matrix `fromBlocks (diagonal p') (-W) (-Wᵀ) (diagonal q')` with strictly
positive diagonals `p', q'` induces a bilinear contraction `C x y = (√p'_x)⁻¹ W_{xy} (√q'_y)⁻¹`. -/
private theorem abs_sum_mul_le_of_fromBlocks_posSemidef {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {W : Matrix X Y ℝ} {p' : X → ℝ} {q' : Y → ℝ}
    (hp' : ∀ x, 0 < p' x) (hq' : ∀ y, 0 < q' y)
    (hpsd : (Matrix.fromBlocks (Matrix.diagonal p') (-W) (-Wᵀ) (Matrix.diagonal q')).PosSemidef)
    (u : X → ℝ) (v : Y → ℝ) :
    |∑ x : X, ∑ y : Y, u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y| ≤
      (∑ x : X, u x ^ 2 + ∑ y : Y, v y ^ 2) / 2 := by
  have heval : ∀ s : ℝ,
      0 ≤ ∑ x : X, u x ^ 2 + s ^ 2 * ∑ y : Y, v y ^ 2 -
        2 * s * ∑ x : X, ∑ y : Y, u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y := by
    intro s
    let z : X ⊕ Y → ℝ := Sum.elim (fun x => (√(p' x))⁻¹ * u x) (fun y => s * (√(q' y))⁻¹ * v y)
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 z
    have hquad : star z ⬝ᵥ
        (Matrix.fromBlocks (Matrix.diagonal p') (-W) (-Wᵀ) (Matrix.diagonal q') *ᵥ z) =
        ∑ x : X, u x ^ 2 + s ^ 2 * ∑ y : Y, v y ^ 2 -
          2 * s * ∑ x : X, ∑ y : Y, u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, z,
        Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
        Matrix.transpose_apply]
      have hdiagX : ∑ x : X, ((√(p' x))⁻¹ * u x) *
          ∑ x' : X, Matrix.diagonal p' x x' * ((√(p' x'))⁻¹ * u x') = ∑ x : X, u x ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [show (∑ x' : X, Matrix.diagonal p' x x' * ((√(p' x'))⁻¹ * u x')) =
            p' x * ((√(p' x))⁻¹ * u x) by
          simp [Matrix.diagonal_apply]]
        calc ((√(p' x))⁻¹ * u x) * (p' x * ((√(p' x))⁻¹ * u x))
            = ((√(p' x))⁻¹ ^ 2 * p' x) * u x ^ 2 := by ring
          _ = u x ^ 2 := by
              rw [inv_pow, Real.sq_sqrt (hp' x).le, inv_mul_cancel₀ (hp' x).ne', one_mul]
      have hdiagY : ∑ y : Y, (s * (√(q' y))⁻¹ * v y) *
          ∑ y' : Y, Matrix.diagonal q' y y' * (s * (√(q' y'))⁻¹ * v y') =
          s ^ 2 * ∑ y : Y, v y ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [show (∑ y' : Y, Matrix.diagonal q' y y' * (s * (√(q' y'))⁻¹ * v y')) =
            q' y * (s * (√(q' y))⁻¹ * v y) by
          simp [Matrix.diagonal_apply]]
        calc (s * (√(q' y))⁻¹ * v y) * (q' y * (s * (√(q' y))⁻¹ * v y))
            = ((√(q' y))⁻¹ ^ 2 * q' y) * (s ^ 2 * v y ^ 2) := by ring
          _ = s ^ 2 * v y ^ 2 := by
              rw [inv_pow, Real.sq_sqrt (hq' y).le, inv_mul_cancel₀ (hq' y).ne', one_mul]
      have hcross1 : ∑ x : X, ((√(p' x))⁻¹ * u x) *
          ∑ y : Y, (-W x y) * (s * (√(q' y))⁻¹ * v y) =
          -(s * ∑ x : X, ∑ y : Y, u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hcross2 : ∑ y : Y, (s * (√(q' y))⁻¹ * v y) *
          ∑ x : X, (-W x y) * ((√(p' x))⁻¹ * u x) =
          -(s * ∑ x : X, ∑ y : Y, u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y) := by
        calc ∑ y : Y, (s * (√(q' y))⁻¹ * v y) * ∑ x : X, (-W x y) * ((√(p' x))⁻¹ * u x)
            = ∑ y : Y, ∑ x : X, -(s * (u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y)) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
          _ = ∑ x : X, ∑ y : Y, -(s * (u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y)) :=
              Finset.sum_comm
          _ = -(s * ∑ x : X, ∑ y : Y, u x * ((√(p' x))⁻¹ * W x y * (√(q' y))⁻¹) * v y) := by
              simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
      simp only [mul_add, Finset.sum_add_distrib]
      rw [hdiagX, hdiagY, hcross1, hcross2]
      ring
    linarith [hq, hquad]
  have h1 := heval 1
  have h2 := heval (-1)
  rw [abs_le]
  constructor <;> linarith

/-- **Rank upper bound on the factorization norm `γ₂`** (after [LinialShraibman2009]): every
finite real matrix `A` with entries in `[-1, 1]` satisfies `γ₂(A) ≤ √(rank A)`. -/
theorem gamma2Norm_le_sqrt_rank {X Y : Type*} [Finite X] [Finite Y]
    (A : Matrix X Y ℝ) (hA : ∀ x y, |A x y| ≤ 1) :
    gamma2Norm A ≤ √(A.rank : ℝ) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  set r := A.rank
  by_cases hr0 : r = 0
  · have hA0 : A = 0 := Matrix.rank_eq_zero_iff.mp hr0
    rw [hA0, gamma2Norm_zero]
    exact Real.sqrt_nonneg _
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
  have hsqrt_pos : 0 < √(r : ℝ) := Real.sqrt_pos.mpr hr_pos
  by_contra hlt
  push Not at hlt
  let t : ℝ := (√(r : ℝ) + gamma2Norm A) / 2
  have ht_gt : √(r : ℝ) < t := by dsimp only [t]; linarith
  have ht_pos : 0 < t := hsqrt_pos.trans ht_gt
  have ht_lt : t < gamma2Norm A := by dsimp only [t]; linarith
  obtain ⟨W, hW_le, hW_sum⟩ := exists_gamma2Dual_le_one_lt_abs_sum A ht_pos ht_lt
  let s : ℝ := (1 + t / √(r : ℝ)) / 2
  have hs_gt1 : 1 < s := by
    have hdiv : 1 < t / √(r : ℝ) := (one_lt_div hsqrt_pos).mpr ht_gt
    dsimp only [s]; linarith
  have hs_mul : s * √(r : ℝ) < t := by
    have hmul : (t / √(r : ℝ)) * √(r : ℝ) = t := div_mul_cancel₀ t hsqrt_pos.ne'
    dsimp only [s]; nlinarith
  obtain ⟨p, q, hp0, hq0, hpq_sum, hG_psd⟩ :=
    exists_posSemidef_of_gamma2Dual_lt W (lt_of_le_of_lt hW_le hs_gt1)
  set N : ℕ := Fintype.card X + Fintype.card Y + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set ε : ℝ := (t - s * √(r : ℝ)) / ((N : ℝ) * √(r : ℝ))
  have hε_pos : 0 < ε := div_pos (by linarith) (mul_pos hN_pos hsqrt_pos)
  let p' : X → ℝ := fun x => p x + ε
  let q' : Y → ℝ := fun y => q y + ε
  have hp'_pos : ∀ x, 0 < p' x := fun x => by linarith [hp0 x]
  have hq'_pos : ∀ y, 0 < q' y := fun y => by linarith [hq0 y]
  have hG'_psd :
      (Matrix.fromBlocks (Matrix.diagonal p') (-W) (-Wᵀ) (Matrix.diagonal q')).PosSemidef := by
    have heq : Matrix.fromBlocks (Matrix.diagonal p') (-W) (-Wᵀ) (Matrix.diagonal q') =
        Matrix.fromBlocks (Matrix.diagonal p) (-W) (-Wᵀ) (Matrix.diagonal q) +
        Matrix.diagonal (fun _ : X ⊕ Y => ε) := by
      ext i j
      cases i <;> cases j <;> simp [Matrix.diagonal_apply, p', q'] <;> split_ifs <;> ring
    rw [heq]
    exact hG_psd.add (Matrix.PosSemidef.diagonal fun _ => hε_pos.le)
  let B : Matrix X Y ℝ := Matrix.of fun x y => √(p' x) * A x y * √(q' y)
  let C : Matrix X Y ℝ := Matrix.of fun x y => (√(p' x))⁻¹ * W x y * (√(q' y))⁻¹
  have hB_rank : B.rank ≤ r := by
    have hB_mul :
        B = Matrix.diagonal (fun x => √(p' x)) * A * Matrix.diagonal (fun y => √(q' y)) := by
      ext x y
      simp only [B, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hB_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hsum_eq : ∑ x : X, ∑ y : Y, A x y * W x y = ∑ x : X, ∑ y : Y, B x y * C x y := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hx : √(p' x) ≠ 0 := (Real.sqrt_pos.mpr (hp'_pos x)).ne'
    have hy : √(q' y) ≠ 0 := (Real.sqrt_pos.mpr (hq'_pos y)).ne'
    simp only [B, C, Matrix.of_apply]
    field_simp
  obtain ⟨P, σ, u, v, _, hσ_pos, hu_norm, hv_norm, hrecon, _, _, htrace_sq⟩ :=
    exists_svd_factorization B
  have htrace_le : ∑ k ∈ P, σ k ≤ √((B.rank : ℝ) * ∑ x, ∑ y, B x y ^ 2) :=
    Real.le_sqrt_of_sq_le htrace_sq
  have hC_unit : ∀ k ∈ P, |∑ x : X, ∑ y : Y, u k x * C x y * v k y| ≤ 1 := by
    intro k hk
    have hb := abs_sum_mul_le_of_fromBlocks_posSemidef hp'_pos hq'_pos hG'_psd (u k) (v k)
    rw [hu_norm k hk, hv_norm k hk] at hb
    simpa only [C, Matrix.of_apply, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using hb
  have hBC_le : |∑ x : X, ∑ y : Y, B x y * C x y| ≤ ∑ k ∈ P, σ k := by
    have hrew : ∑ x : X, ∑ y : Y, B x y * C x y =
        ∑ k ∈ P, σ k * ∑ x : X, ∑ y : Y, u k x * C x y * v k y := by
      calc ∑ x : X, ∑ y : Y, B x y * C x y
          = ∑ x : X, ∑ y : Y, ∑ k ∈ P, (σ k * u k x * v k y) * C x y := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [hrecon x y, Finset.sum_mul]
        _ = ∑ k ∈ P, ∑ x : X, ∑ y : Y, σ k * (u k x * C x y * v k y) := by
              rw [Finset.sum_comm]
              trans ∑ x : X, ∑ k ∈ P, ∑ y : Y, σ k * (u k x * C x y * v k y)
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by ring
              · rw [Finset.sum_comm]
        _ = ∑ k ∈ P, σ k * ∑ x : X, ∑ y : Y, u k x * C x y * v k y := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [Finset.mul_sum]
    rw [hrew]
    calc |∑ k ∈ P, σ k * ∑ x : X, ∑ y : Y, u k x * C x y * v k y|
        ≤ ∑ k ∈ P, |σ k * ∑ x : X, ∑ y : Y, u k x * C x y * v k y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ P, σ k := Finset.sum_le_sum fun k hk => by
          rw [abs_mul, abs_of_pos (hσ_pos k hk)]
          exact (mul_le_mul_of_nonneg_left (hC_unit k hk) (hσ_pos k hk).le).trans_eq (mul_one _)
  have hB_frob : ∑ x : X, ∑ y : Y, B x y ^ 2 ≤
      (s + ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) * ε / 2) ^ 2 := by
    have h1 : ∑ x : X, ∑ y : Y, B x y ^ 2 ≤ (∑ x : X, p' x) * (∑ y : Y, q' y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have hA2 : A x y ^ 2 ≤ 1 := by
        have h := sq_le_sq₀ (abs_nonneg (A x y)) zero_le_one |>.mpr (hA x y)
        simpa only [sq_abs, one_pow] using h
      have hBsq : B x y ^ 2 = p' x * q' y * A x y ^ 2 := by
        simp only [B, Matrix.of_apply, mul_pow, Real.sq_sqrt (hp'_pos x).le,
          Real.sq_sqrt (hq'_pos y).le]
        ring
      rw [hBsq]
      exact (mul_le_mul_of_nonneg_left hA2 (mul_pos (hp'_pos x) (hq'_pos y)).le).trans_eq
        (mul_one _)
    have hsum' : (∑ x : X, p' x) + (∑ y : Y, q' y) ≤
        2 * (s + ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) * ε / 2) := by
      have hp's : ∑ x : X, p' x = (∑ x : X, p x) + (Fintype.card X : ℝ) * ε := by
        simp [p', Finset.sum_add_distrib]
      have hq's : ∑ y : Y, q' y = (∑ y : Y, q y) + (Fintype.card Y : ℝ) * ε := by
        simp [q', Finset.sum_add_distrib]
      push_cast
      linarith
    have hamgm : (∑ x : X, p' x) * (∑ y : Y, q' y) ≤
        ((∑ x : X, p' x + ∑ y : Y, q' y) / 2) ^ 2 := by
      nlinarith [sq_nonneg (∑ x : X, p' x - ∑ y : Y, q' y)]
    have hnn : 0 ≤ (∑ x : X, p' x + ∑ y : Y, q' y) / 2 := by
      have hp'nn : 0 ≤ ∑ x : X, p' x := Finset.sum_nonneg fun x _ => (hp'_pos x).le
      have hq'nn : 0 ≤ ∑ y : Y, q' y := Finset.sum_nonneg fun y _ => (hq'_pos y).le
      linarith
    have hsq : ((∑ x : X, p' x + ∑ y : Y, q' y) / 2) ^ 2 ≤
        (s + ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) * ε / 2) ^ 2 :=
      pow_le_pow_left₀ hnn (by linarith) 2
    exact h1.trans (hamgm.trans hsq)
  have hRHS_nonneg : 0 ≤ s + ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) * ε / 2 := by
    have : 0 ≤ s := by linarith
    positivity
  have hbound : |∑ x : X, ∑ y : Y, A x y * W x y| ≤
      √(r : ℝ) * (s + ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) * ε / 2) := by
    rw [hsum_eq]
    calc |∑ x : X, ∑ y : Y, B x y * C x y|
        ≤ ∑ k ∈ P, σ k := hBC_le
      _ ≤ √((B.rank : ℝ) * ∑ x : X, ∑ y : Y, B x y ^ 2) := htrace_le
      _ ≤ √((r : ℝ) * (s + ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) * ε / 2) ^ 2) := by
          refine Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hB_rank) hB_frob
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hr_pos.le)
      _ = √(r : ℝ) * (s + ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) * ε / 2) := by
          rw [Real.sqrt_mul hr_pos.le, Real.sqrt_sq hRHS_nonneg]
  have hlt_t : √(r : ℝ) * (s + ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) * ε / 2) < t := by
    have hcard_lt : ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) / 2 < (N : ℝ) := by
      have : ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) + 1 = (N : ℝ) := by
        simp [N]
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X + Fintype.card Y)]
    have hmul_lt : √(r : ℝ) * (((Fintype.card X + Fintype.card Y : ℕ) : ℝ) * ε / 2) <
        √(r : ℝ) * ((N : ℝ) * ε) := by
      have h1 : ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) * ε / 2 < (N : ℝ) * ε := by
        calc ((Fintype.card X + Fintype.card Y : ℕ) : ℝ) * ε / 2
            = (((Fintype.card X + Fintype.card Y : ℕ) : ℝ) / 2) * ε := by ring
          _ < (N : ℝ) * ε := mul_lt_mul_of_pos_right hcard_lt hε_pos
      exact mul_lt_mul_of_pos_left h1 hsqrt_pos
    have hNε : √(r : ℝ) * ((N : ℝ) * ε) = t - s * √(r : ℝ) := by
      simp only [ε]
      field_simp [hN_pos.ne', hsqrt_pos.ne']
    linarith
  linarith

/-- **Rank upper bound on margin complexity**: every finite Boolean function `f` satisfies
`mc(f) ≤ √(rank (signMatrix ℝ f))`. -/
theorem marginComplexity_le_sqrt_rank {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y → Bool) :
    marginComplexity f ≤ √((signMatrix ℝ f).rank : ℝ) :=
  (marginComplexity_le_gamma2Norm_signMatrix (exists_hasFactorNorm _)).trans
    (gamma2Norm_le_sqrt_rank (signMatrix ℝ f) fun x y => by
      simp only [signMatrix_apply]
      cases f x y <;> norm_num)

/-- Elementary numeric bound: Krivine's constant satisfies `Matrix.krivineConstant < 2`. -/
private theorem krivineConstant_lt_two : Matrix.krivineConstant < 2 := by
  rw [Matrix.krivineConstant_eq]
  have hsqrt2 : (1.4 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h1s : (2.4 : ℝ) < 1 + √2 := by linarith
  have hlog_pos : 0 < Real.log (1 + √2) := Real.log_pos (by linarith)
  have hexp4 : Real.exp 4 < (1 + √2) ^ 5 := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have hpow1 : Real.exp 1 ^ 4 < (2.72 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have hpow2 : (2.4 : ℝ) ^ 5 < (1 + √2) ^ 5 :=
      pow_lt_pow_left₀ h1s (by norm_num) (by norm_num)
    have hnum : (2.72 : ℝ) ^ 4 < (2.4 : ℝ) ^ 5 := by norm_num
    linarith
  have hlog_gt : (4 / 5 : ℝ) < Real.log (1 + √2) := by
    have h1 : (4 : ℝ) < 5 * Real.log (1 + √2) := by
      have hlog := Real.log_lt_log (Real.exp_pos 4) hexp4
      rw [Real.log_exp, Real.log_pow] at hlog
      simpa using hlog
    linarith
  have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- **Universal discrepancy lower bound for low-rank Boolean matrices**: for every finite Boolean
function `f` and every probability distribution `ν` on `X × Y`,
`1 ≤ 4 * K_Kriv * √(rank (signMatrix ℝ f)) * disc_ν(f)`. -/
theorem one_le_four_mul_krivineConstant_mul_sqrt_rank_mul_discrepancy {X Y : Type*}
    [Finite X] [Finite Y] (f : X → Y → Bool) (ν : PMF (X × Y)) :
    1 ≤ 4 * Matrix.krivineConstant * √((signMatrix ℝ f).rank : ℝ) * discrepancy ν f := by
  have h := one_le_four_mul_krivineConstant_mul_marginComplexity_mul_discrepancy ν f
  have hmc := marginComplexity_le_sqrt_rank f
  have hK : 0 ≤ 4 * Matrix.krivineConstant := by linarith [Matrix.krivineConstant_pos]
  have hmul : 4 * Matrix.krivineConstant * marginComplexity f * discrepancy ν f ≤
      4 * Matrix.krivineConstant * √((signMatrix ℝ f).rank : ℝ) * discrepancy ν f :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmc hK) discrepancy_nonneg
  exact h.trans hmul

/-- **Explicit rational-constant universal discrepancy lower bound**: for every finite Boolean
function `f` and every distribution `ν` on `X × Y`,
`1 ≤ 8 * √(rank (communicationMatrix ℝ f) + 1) * disc_ν(f)`. -/
theorem one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy {X Y : Type*}
    [Finite X] [Finite Y] (f : X → Y → Bool) (ν : PMF (X × Y)) :
    1 ≤ 8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ) * discrepancy ν f := by
  have h := one_le_four_mul_krivineConstant_mul_sqrt_rank_mul_discrepancy f ν
  have hK : 4 * Matrix.krivineConstant ≤ 8 := by linarith [krivineConstant_lt_two]
  have hr : ((signMatrix ℝ f).rank : ℝ) ≤ (((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ) := by
    exact_mod_cast rank_signMatrix_le (R := ℝ) f
  have hsqrt : √((signMatrix ℝ f).rank : ℝ) ≤
      √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt hr
  have hstep : 4 * Matrix.krivineConstant * √((signMatrix ℝ f).rank : ℝ) ≤
      8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ) :=
    mul_le_mul hK hsqrt (Real.sqrt_nonneg _) (by norm_num)
  exact h.trans (mul_le_mul_of_nonneg_right hstep discrepancy_nonneg)

/-- **`c`-heavy biased rectangle from uniform discrepancy**: if the uniform discrepancy of `f`
is at least `c`, there is a rectangle `A × B` and color `b` with area at least `c * |X| * |Y|`
and signed `b`-advantage at least `c * |X| * |Y|`. -/
theorem exists_heavy_biased_rectangle_of_discrepancy {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) {c : ℝ}
    (hdisc : c ≤ discrepancy (PMF.uniformOfFintype (X × Y)) f) :
    ∃ (A : Finset X) (B : Finset Y) (b : Bool),
      c * ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤ ((#A * #B : ℕ) : ℝ) ∧
      c * ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 = b) : ℕ) : ℝ) -
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 ≠ b) : ℕ) : ℝ) := by
  obtain ⟨A, B, hAB⟩ := exists_abs_sum_eq_discrepancy (PMF.uniformOfFintype (X × Y)) f
  let N : ℝ := ((Fintype.card X * Fintype.card Y : ℕ) : ℝ)
  have hNpos : 0 < N := by
    dsimp only [N]
    exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hmass : ∀ x y, ((PMF.uniformOfFintype (X × Y)) (x, y)).toReal = N⁻¹ := fun x y => by
    simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, N]
  have hS_eq : |∑ x ∈ A, ∑ y ∈ B, signVal (f x y)| =
      discrepancy (PMF.uniformOfFintype (X × Y)) f * N := by
    rw [← hAB]
    simp only [hmass, ← Finset.mul_sum, abs_mul, abs_inv, abs_of_pos hNpos]
    field_simp
  have hS_ge : c * N ≤ |∑ x ∈ A, ∑ y ∈ B, signVal (f x y)| := by
    rw [hS_eq]
    exact mul_le_mul_of_nonneg_right hdisc hNpos.le
  set Ssum : ℝ := ∑ x ∈ A, ∑ y ∈ B, signVal (f x y)
  have harea : |Ssum| ≤ ((#A * #B : ℕ) : ℝ) := by
    calc |Ssum| ≤ ∑ x ∈ A, |∑ y ∈ B, signVal (f x y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ A, ∑ y ∈ B, |signVal (f x y)| :=
          Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ = ((#A * #B : ℕ) : ℝ) := by
          simp only [abs_signVal, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_mul]
  let b : Bool := decide (Ssum < 0)
  have hdiff : ((#((A ×ˢ B).filter fun q => f q.1 q.2 = b) : ℕ) : ℝ) -
      ((#((A ×ˢ B).filter fun q => f q.1 q.2 ≠ b) : ℕ) : ℝ) = |Ssum| := by
    have hprod : ∑ x ∈ A, ∑ y ∈ B, signVal (f x y) =
        ∑ q ∈ A ×ˢ B, signVal (f q.1 q.2) :=
      (Finset.sum_product A B (fun q : X × Y => signVal (f q.1 q.2))).symm
    have hsplit : ∑ q ∈ A ×ˢ B, signVal b * signVal (f q.1 q.2) =
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 = b) : ℕ) : ℝ) -
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 ≠ b) : ℕ) : ℝ) := by
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      cases f q.1 q.2 <;> cases b <;> norm_num [signVal]
    rw [← hsplit, ← Finset.mul_sum, ← hprod]
    by_cases hneg : Ssum < 0
    · have hb : signVal b = -1 := by simp [b, hneg, signVal]
      rw [hb, abs_of_neg hneg]
      change (-1) * Ssum = -Ssum
      ring
    · have hb : signVal b = 1 := by simp [b, hneg, signVal]
      rw [hb, abs_of_nonneg (not_lt.mp hneg)]
      change (1 : ℝ) * Ssum = Ssum
      ring
  refine ⟨A, B, b, hS_ge.trans harea, ?_⟩
  rw [hdiff]
  exact hS_ge

/-- **Unconditional `c`-heavy biased rectangle from real rank**: every finite nonempty Boolean
matrix of real rank `r` contains a rectangle `A × B` and color `b` of area and signed advantage
at least `|X| * |Y| / (8 * √(r + 1))`. -/
theorem exists_heavy_biased_rectangle_of_rank {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (f : X → Y → Bool) :
    let c : ℝ := (8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹
    ∃ (A : Finset X) (B : Finset Y) (b : Bool),
      c * ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤ ((#A * #B : ℕ) : ℝ) ∧
      c * ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 = b) : ℕ) : ℝ) -
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 ≠ b) : ℕ) : ℝ) := by
  set c : ℝ := (8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹
  have hden : 0 < 8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ) := by positivity
  have hdisc : c ≤ discrepancy (PMF.uniformOfFintype (X × Y)) f := by
    have h := one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy f
      (PMF.uniformOfFintype (X × Y))
    exact (inv_le_iff_one_le_mul₀' hden).mpr h
  exact exists_heavy_biased_rectangle_of_discrepancy f hdisc

/-- **2-bit weak-advantage public-coin protocol from real rank**: combining the universal
discrepancy lower bound with Yao's minimax principle yields a 2-bit public-coin protocol computing
any finite Boolean function `f` with error at most `1 / 2 - (16 * √(rank M_f + 1))⁻¹`. -/
theorem PublicCoin.ecomplexityFun_weak_advantage_le_two_of_rank {X Y : Type*}
    [Finite X] [Finite Y] (f : X → Y → Bool) :
    PublicCoin.ecomplexityFun
      (1 / 2 - (16 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹) f ≤ 2 := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  refine PublicCoin.ecomplexity_le_of_forall_distributionalComplexity_le fun ν _ => ?_
  obtain ⟨A, B, hAB⟩ := exists_abs_sum_eq_discrepancy ν f
  set S_in : ℝ := ∑ x ∈ A, ∑ y ∈ B, (ν (x, y)).toReal * signVal (f x y)
  set S_out : ℝ := ∑ x : X, ∑ y : Y,
    if x ∈ A ∧ y ∈ B then 0 else (ν (x, y)).toReal * signVal (f x y)
  let b_in : Bool := decide (S_in < 0)
  let b_out : Bool := decide (S_out < 0)
  let p : Protocol X Y Bool :=
    Protocol.alice (fun x => decide (x ∈ A))
      (Protocol.output b_out)
      (Protocol.bob (fun y => decide (y ∈ B))
        (Protocol.output b_out)
        (Protocol.output b_in))
  have hdep : p.depth ≤ 2 := by simp [p]
  have hrun : ∀ x y, p.run x y = if x ∈ A ∧ y ∈ B then b_in else b_out := fun x y => by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [p, hx, hy]
  have hcorr : discrepancy ν f ≤
      ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (f x y) * signVal (p.run x y) := by
    have hsplit : ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (f x y) * signVal (p.run x y) =
        signVal b_in * S_in + signVal b_out * S_out := by
      have hin : signVal b_in * S_in = ∑ x : X, ∑ y : Y,
          if x ∈ A ∧ y ∈ B then (ν (x, y)).toReal * signVal (f x y) * signVal b_in else 0 := by
        have hstep1 : ∑ x : X, ∑ y : Y,
            (if x ∈ A ∧ y ∈ B then (ν (x, y)).toReal * signVal (f x y) * signVal b_in else 0) =
            ∑ x : X, if x ∈ A then
              ∑ y : Y, if y ∈ B then (ν (x, y)).toReal * signVal (f x y) * signVal b_in else 0
            else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ A
          · simp [hx]
          · simp [hx]
        rw [hstep1, ← Finset.sum_filter]
        have hAf : Finset.univ.filter (fun x : X => x ∈ A) = A := by ext x; simp
        rw [hAf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter]
        have hBf : Finset.univ.filter (fun y : Y => y ∈ B) = B := by ext y; simp
        rw [hBf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hout : signVal b_out * S_out = ∑ x : X, ∑ y : Y,
          if x ∈ A ∧ y ∈ B then 0 else (ν (x, y)).toReal * signVal (f x y) * signVal b_out := by
        simp only [S_out, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      rw [hin, hout, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hrun x y]
      split_ifs <;> ring
    have hbin : signVal b_in * S_in = |S_in| := by
      by_cases h : S_in < 0
      · simp only [b_in, h, decide_true, signVal, ↓reduceIte, abs_of_neg h]; ring
      · simp only [b_in, h, decide_false, signVal, Bool.false_eq_true, ↓reduceIte,
          abs_of_nonneg (not_lt.mp h)]; ring
    have hbout : signVal b_out * S_out = |S_out| := by
      by_cases h : S_out < 0
      · simp only [b_out, h, decide_true, signVal, ↓reduceIte, abs_of_neg h]; ring
      · simp only [b_out, h, decide_false, signVal, Bool.false_eq_true, ↓reduceIte,
          abs_of_nonneg (not_lt.mp h)]; ring
    rw [hsplit, hbin, hbout, hAB]
    linarith [abs_nonneg S_out]
  have hdisc_lb : (8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹ ≤ discrepancy ν f := by
    have hden : 0 < 8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ) := by positivity
    exact (inv_le_iff_one_le_mul₀' hden).mpr
      (one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy f ν)
  have herr : p.distributionalError ν (fun x y b => f x y = b) ≤
      1 / 2 - (16 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹ := by
    have heq := p.sum_mul_signVal_eq ν f
    have hhalf : (16 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹ =
        (8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹ / 2 := by
      have hpos : √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    linarith
  exact (Protocol.distributionalComplexity_le_depth herr).trans (by exact_mod_cast hdep)

end SpectralDiscrepancy

/-- Cardinality of a subtype-product filter matches the corresponding `Finset.product` filter. -/
private theorem card_subtype_prod_filter_eq {X Y : Type*}
    (A : Finset X) (B : Finset Y) (P : X → Y → Prop) [DecidableRel P] :
    #{q : A × B | P q.1.val q.2.val} = #((A ×ˢ B).filter fun q => P q.1 q.2) := by
  classical
  refine Finset.card_bij (fun q _ => (q.1.val, q.2.val)) (fun q hq => ?_)
    (fun q₁ _ q₂ _ h => by
      rcases q₁ with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases q₂ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
      cases h; rfl) (fun q hq => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hq ⊢
    exact ⟨⟨q.1.property, q.2.property⟩, hq⟩
  · simp only [Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨(⟨q.1, hq.1.1⟩, ⟨q.2, hq.1.2⟩), by simp [hq.2], rfl⟩

/-! ### Section 4: `c`-Heavy Minority-Density Contraction and Lovett-Style `O(√r · log r)` Bound -/

section MinorityContraction

/-- The minority-color count of `f` on a rectangle `S × T`: the smaller of the number of `false`
entries and the number of `true` entries in `S × T`. -/
@[expose] def minorityCount {X Y : Type*} (f : X → Y → Bool)
    (S : Finset X) (T : Finset Y) : ℕ :=
  min #((S ×ˢ T).filter fun q => f q.1 q.2 = false)
      #((S ×ˢ T).filter fun q => f q.1 q.2 = true)

/-- Submatrix-hereditary `(c - 1) / c` minority-density contraction over a field `K`: every
nonempty submatrix `S × T` above the `1 / (4 * (r + 1))` basis-zeroing threshold admits a
nonempty subrectangle `A × B ⊆ S × T` of density at least `2 ^ (-ψ r)` whose minority density
contracts by at least `(c - 1) / c` (expressed division-free in `ℕ`). -/
@[expose] def SubmatrixMinorityContraction (K : Type*) [Field K] {X Y : Type*}
    (f : X → Y → Bool) (c : ℕ) (ψ : ℕ → ℕ) : Prop :=
  ∀ (S : Finset X) (T : Finset Y), S.Nonempty → T.Nonempty →
    let r := (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank
    #S * #T < 4 * (r + 1) * minorityCount f S T →
    ∃ (A : Finset X) (B : Finset Y),
      A ⊆ S ∧ B ⊆ T ∧ A.Nonempty ∧ B.Nonempty ∧
      #S * #T ≤ #A * #B * 2 ^ ψ r ∧
      c * minorityCount f A B * (#S * #T) ≤ (c - 1) * minorityCount f S T * (#A * #B)

/-- Elementary pure-`ℕ` Bernoulli bound: `(k + n) * k ^ n ≤ (k + 1) ^ n * k`. -/
private theorem add_mul_pow_le_succ_pow_mul (k : ℕ) :
    ∀ n : ℕ, (k + n) * k ^ n ≤ (k + 1) ^ n * k
  | 0 => by simp
  | n + 1 => by
    have ih := add_mul_pow_le_succ_pow_mul k n
    have hstep : (k + (n + 1)) * k ≤ (k + 1) * (k + n) := by nlinarith
    calc (k + (n + 1)) * k ^ (n + 1)
        = ((k + (n + 1)) * k) * k ^ n := by rw [pow_succ']; ring
      _ ≤ ((k + 1) * (k + n)) * k ^ n := Nat.mul_le_mul_right _ hstep
      _ = (k + 1) * ((k + n) * k ^ n) := by ring
      _ ≤ (k + 1) * ((k + 1) ^ n * k) := Nat.mul_le_mul_left _ ih
      _ = (k + 1) ^ (n + 1) * k := by rw [pow_succ']; ring

/-- For every `k ≥ 1`, `2 * k ^ k ≤ (k + 1) ^ k`. -/
private theorem two_mul_pow_le_succ_pow {k : ℕ} (hk : 1 ≤ k) :
    2 * k ^ k ≤ (k + 1) ^ k := by
  have h := add_mul_pow_le_succ_pow_mul k k
  have h' : (2 * k ^ k) * k ≤ (k + 1) ^ k * k := by
    calc (2 * k ^ k) * k = (k + k) * k ^ k := by ring
      _ ≤ (k + 1) ^ k * k := h
  exact Nat.le_of_mul_le_mul_right h' (by omega)

/-- The minority count on `S × T` is at most half the area `#S * #T`. -/
private theorem two_mul_minorityCount_le {X Y : Type*} (f : X → Y → Bool)
    (S : Finset X) (T : Finset Y) :
    2 * minorityCount f S T ≤ #S * #T := by
  classical
  have hdisj : Disjoint ((S ×ˢ T).filter fun q => f q.1 q.2 = false)
      ((S ×ˢ T).filter fun q => f q.1 q.2 = true) :=
    Finset.disjoint_filter.mpr fun _ _ h0 h1 => by simp [h0] at h1
  have hunion : ((S ×ˢ T).filter fun q => f q.1 q.2 = false) ∪
      ((S ×ˢ T).filter fun q => f q.1 q.2 = true) = S ×ˢ T := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter]
    cases f q.1 q.2 <;> simp
  have hsum : #((S ×ˢ T).filter fun q => f q.1 q.2 = false) +
      #((S ×ˢ T).filter fun q => f q.1 q.2 = true) = #S * #T := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_product]
  unfold minorityCount
  omega

/-- Iterated minority-density contraction on submatrices of `S₀ × T₀`. -/
private theorem exists_iter_minorityContraction (K : Type*) [Field K] {X Y : Type*}
    (f : X → Y → Bool) {c : ℕ} (ψ : ℕ → ℕ) (hψ : Monotone ψ)
    (hcon : SubmatrixMinorityContraction K f c ψ)
    (S₀ : Finset X) (T₀ : Finset Y) :
    let R := (communicationMatrix K fun (x : S₀) (y : T₀) => f x.val y.val).rank
    ∀ (t : ℕ) (S : Finset X) (T : Finset Y),
      S ⊆ S₀ → T ⊆ T₀ → S.Nonempty → T.Nonempty →
      ∃ (A : Finset X) (B : Finset Y),
        A ⊆ S ∧ B ⊆ T ∧ A.Nonempty ∧ B.Nonempty ∧
        #S * #T ≤ #A * #B * 2 ^ (t * ψ R) ∧
        (4 * ((communicationMatrix K fun (x : A) (y : B) => f x.val y.val).rank + 1) *
            minorityCount f A B ≤ #A * #B ∨
          c ^ t * minorityCount f A B * (#S * #T) ≤
            (c - 1) ^ t * minorityCount f S T * (#A * #B)) := by
  intro R t
  induction t with
  | zero =>
    intro S T _ _ hSne hTne
    exact ⟨S, T, Subset.rfl, Subset.rfl, hSne, hTne, by simp, Or.inr (by simp)⟩
  | succ t ih =>
    intro S T hSS₀ hTT₀ hSne hTne
    set r := (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank
    by_cases hlow : 4 * (r + 1) * minorityCount f S T ≤ #S * #T
    · refine ⟨S, T, Subset.rfl, Subset.rfl, hSne, hTne, ?_, Or.inl hlow⟩
      exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by norm_num))
    · have hgt : #S * #T < 4 * (r + 1) * minorityCount f S T := not_le.mp hlow
      obtain ⟨A₁, B₁, hA₁S, hB₁T, hA₁ne, hB₁ne, harea₁, hdec₁⟩ := hcon S T hSne hTne hgt
      have hr_le_R : r ≤ R := by
        have hsub : (communicationMatrix K fun (x : S) (y : T) => f x.val y.val) =
            (communicationMatrix K fun (x : S₀) (y : T₀) => f x.val y.val).submatrix
              (fun x => ⟨x.val, hSS₀ x.property⟩) (fun y => ⟨y.val, hTT₀ y.property⟩) := rfl
        change (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank ≤ R
        rw [hsub]
        exact Matrix.rank_submatrix_le _ _ _
      have harea₁' : #S * #T ≤ #A₁ * #B₁ * 2 ^ ψ R :=
        harea₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hψ hr_le_R)))
      obtain ⟨A, B, hAA₁, hBB₁, hAne, hBne, harea₂, hor⟩ :=
        ih A₁ B₁ (hA₁S.trans hSS₀) (hB₁T.trans hTT₀) hA₁ne hB₁ne
      refine ⟨A, B, hAA₁.trans hA₁S, hBB₁.trans hB₁T, hAne, hBne, ?_, ?_⟩
      · calc #S * #T ≤ #A₁ * #B₁ * 2 ^ ψ R := harea₁'
          _ ≤ (#A * #B * 2 ^ (t * ψ R)) * 2 ^ ψ R := Nat.mul_le_mul_right _ harea₂
          _ = #A * #B * 2 ^ ((t + 1) * ψ R) := by
              rw [show (t + 1) * ψ R = t * ψ R + ψ R by ring, pow_add]; ring
      · rcases hor with hbase | hdec₂
        · exact Or.inl hbase
        · right
          have hA₁B₁_pos : 0 < #A₁ * #B₁ :=
            Nat.mul_pos (Finset.card_pos.mpr hA₁ne) (Finset.card_pos.mpr hB₁ne)
          have hprod : c ^ (t + 1) * minorityCount f A B * (#S * #T) * (#A₁ * #B₁) ≤
              (c - 1) ^ (t + 1) * minorityCount f S T * (#A * #B) * (#A₁ * #B₁) := by
            calc c ^ (t + 1) * minorityCount f A B * (#S * #T) * (#A₁ * #B₁)
                = (c ^ t * minorityCount f A B * (#A₁ * #B₁)) * (c * (#S * #T)) := by
                    rw [pow_succ]; ring
              _ ≤ ((c - 1) ^ t * minorityCount f A₁ B₁ * (#A * #B)) * (c * (#S * #T)) :=
                    Nat.mul_le_mul_right _ hdec₂
              _ = (c - 1) ^ t * (c * minorityCount f A₁ B₁ * (#S * #T)) * (#A * #B) := by ring
              _ ≤ (c - 1) ^ t * ((c - 1) * minorityCount f S T * (#A₁ * #B₁)) * (#A * #B) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdec₁)
              _ = (c - 1) ^ (t + 1) * minorityCount f S T * (#A * #B) * (#A₁ * #B₁) := by
                    rw [pow_succ]; ring
          exact Nat.le_of_mul_le_mul_right hprod hA₁B₁_pos

/-- **Iterated minority-density contraction to monochromatic rectangles** over any field `K`:
for any `c ≥ 2` and monotone `ψ`, iterating `SubmatrixMinorityContraction K f c ψ` at most
`(c - 1) * ⌈log₂(2 (r + 1))⌉` times reaches the basis-zeroing threshold and produces
`SubmatrixMonoDensity K f (fun r => (c - 1) * Nat.clog 2 (2 * (r + 1)) * ψ r + 2)`. -/
theorem submatrixMonoDensity_of_minorityContraction (K : Type*) [Field K]
    {X Y : Type*} (f : X → Y → Bool) {c : ℕ} (hc : 2 ≤ c)
    (ψ : ℕ → ℕ) (hψ : Monotone ψ)
    (hcon : SubmatrixMinorityContraction K f c ψ) :
    SubmatrixMonoDensity K f
      (fun r => (c - 1) * Nat.clog 2 (2 * (r + 1)) * ψ r + 2) := by
  classical
  intro S₀ T₀ hS₀ hT₀
  set R := (communicationMatrix K fun (x : S₀) (y : T₀) => f x.val y.val).rank
  set m := Nat.clog 2 (2 * (R + 1))
  set t := (c - 1) * m
  obtain ⟨A, B, hAS₀, hBT₀, hAne, hBne, harea, hor⟩ :=
    exists_iter_minorityContraction K f ψ hψ hcon S₀ T₀ t S₀ T₀ Subset.rfl Subset.rfl hS₀ hT₀
  have hlow : 4 * ((communicationMatrix K fun (x : A) (y : B) => f x.val y.val).rank + 1) *
      minorityCount f A B ≤ #A * #B := by
    rcases hor with hbase | hdec
    · exact hbase
    · have hr_le_R : (communicationMatrix K fun (x : A) (y : B) => f x.val y.val).rank ≤ R := by
        have hsub : (communicationMatrix K fun (x : A) (y : B) => f x.val y.val) =
            (communicationMatrix K fun (x : S₀) (y : T₀) => f x.val y.val).submatrix
              (fun x => ⟨x.val, hAS₀ x.property⟩) (fun y => ⟨y.val, hBT₀ y.property⟩) := rfl
        exact hsub ▸ Matrix.rank_submatrix_le _ _ _
      have hcm1_pos : 1 ≤ c - 1 := by omega
      have hpow_step : 2 * (c - 1) ^ (c - 1) ≤ c ^ (c - 1) := by
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ c)] using two_mul_pow_le_succ_pow hcm1_pos
      have hpow_m : 2 ^ m * (c - 1) ^ t ≤ c ^ t := by
        calc 2 ^ m * (c - 1) ^ t = (2 * (c - 1) ^ (c - 1)) ^ m := by
              rw [mul_pow, ← pow_mul]
          _ ≤ (c ^ (c - 1)) ^ m := Nat.pow_le_pow_left hpow_step m
          _ = c ^ t := by rw [← pow_mul]
      have h2m : 2 * (R + 1) ≤ 2 ^ m := Nat.le_pow_clog one_lt_two (2 * (R + 1))
      have hhalf := two_mul_minorityCount_le f S₀ T₀
      have hpos : 0 < (c - 1) ^ t * (#S₀ * #T₀) :=
        Nat.mul_pos (Nat.pow_pos (by omega))
          (Nat.mul_pos (Finset.card_pos.mpr hS₀) (Finset.card_pos.mpr hT₀))
      have hmul : 4 * (R + 1) * minorityCount f A B * ((c - 1) ^ t * (#S₀ * #T₀)) ≤
          (#A * #B) * ((c - 1) ^ t * (#S₀ * #T₀)) := by
        calc 4 * (R + 1) * minorityCount f A B * ((c - 1) ^ t * (#S₀ * #T₀))
            = 2 * (2 * (R + 1)) * (c - 1) ^ t * (minorityCount f A B * (#S₀ * #T₀)) := by ring
          _ ≤ 2 * 2 ^ m * (c - 1) ^ t * (minorityCount f A B * (#S₀ * #T₀)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2m))
          _ = 2 * (2 ^ m * (c - 1) ^ t) * (minorityCount f A B * (#S₀ * #T₀)) := by ring
          _ ≤ 2 * c ^ t * (minorityCount f A B * (#S₀ * #T₀)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hpow_m)
          _ = 2 * (c ^ t * minorityCount f A B * (#S₀ * #T₀)) := by ring
          _ ≤ 2 * ((c - 1) ^ t * minorityCount f S₀ T₀ * (#A * #B)) :=
              Nat.mul_le_mul_left 2 hdec
          _ = (2 * minorityCount f S₀ T₀) * ((c - 1) ^ t * (#A * #B)) := by ring
          _ ≤ (#S₀ * #T₀) * ((c - 1) ^ t * (#A * #B)) := Nat.mul_le_mul_right _ hhalf
          _ = (#A * #B) * ((c - 1) ^ t * (#S₀ * #T₀)) := by ring
      have hR_bound : 4 * (R + 1) * minorityCount f A B ≤ #A * #B :=
        Nat.le_of_mul_le_mul_right hmul hpos
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hr_le_R 1))).trans
        hR_bound
  let g : A → B → Bool := fun x y => f x.val y.val
  let nF := #((A ×ˢ B).filter fun q => f q.1 q.2 = false)
  let nT := #((A ×ˢ B).filter fun q => f q.1 q.2 = true)
  let b : Bool := decide (nF ≤ nT)
  have herr_eq : #{q : A × B | g q.1 q.2 ≠ b} = minorityCount f A B := by
    have hbij : ∀ val : Bool,
        #{q : A × B | g q.1 q.2 = val} = #((A ×ˢ B).filter fun q => f q.1 q.2 = val) :=
      fun val => card_subtype_prod_filter_eq A B (fun x y => f x y = val)
    by_cases hle : nF ≤ nT
    · have hb : b = true := by simp [b, hle]
      have hfilt : #{q : A × B | g q.1 q.2 ≠ b} = #{q : A × B | g q.1 q.2 = false} := by
        congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb]
        cases g q.1 q.2 <;> simp
      rw [hfilt, hbij false, minorityCount, min_eq_left hle]
    · have hb : b = false := by simp [b, hle]
      have hfilt : #{q : A × B | g q.1 q.2 ≠ b} = #{q : A × B | g q.1 q.2 = true} := by
        congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb]
        cases g q.1 q.2 <;> simp
      rw [hfilt, hbij true, minorityCount, min_eq_right (le_of_not_ge hle)]
  have herr : 4 * ((communicationMatrix K g).rank + 1) * #{q : A × B | g q.1 q.2 ≠ b} ≤
      Fintype.card A * Fintype.card B := by
    rw [herr_eq, Fintype.card_coe, Fintype.card_coe]
    exact hlow
  obtain ⟨A', B', hmono', hA'c, hB'c⟩ := exists_monochromatic_of_almost_monochromatic K g b herr
  rw [Fintype.card_coe] at hA'c hB'c
  let A_out : Finset X := A'.image Subtype.val
  let B_out : Finset Y := B'.image Subtype.val
  have hA_sub : A_out ⊆ S₀ := fun x hx => by
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hx; exact hAS₀ x'.property
  have hB_sub : B_out ⊆ T₀ := fun y hy => by
    obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hy; exact hBT₀ y'.property
  have hA_card : #A_out = #A' := Finset.card_image_of_injective _ Subtype.val_injective
  have hB_card : #B_out = #B' := Finset.card_image_of_injective _ Subtype.val_injective
  refine ⟨A_out, B_out, b, hA_sub, hB_sub, fun x hx y hy => ?_, ?_⟩
  · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact hmono' x' hx' y' hy'
  · rw [hA_card, hB_card, pow_add]
    have hAB_le : #A * #B ≤ #A' * #B' * 2 ^ 2 := by
      calc #A * #B ≤ (2 * #A') * (2 * #B') := Nat.mul_le_mul hA'c hB'c
        _ = #A' * #B' * 2 ^ 2 := by ring
    calc #S₀ * #T₀ ≤ #A * #B * 2 ^ (t * ψ R) := harea
      _ ≤ (#A' * #B' * 2 ^ 2) * 2 ^ (t * ψ R) := Nat.mul_le_mul_right _ hAB_le
      _ = #A' * #B' * (2 ^ (t * ψ R) * 2 ^ 2) := by ring

/-- **Combinatorial outer-loop and Nisan–Wigderson compilation step for `√r`-cost minority
contraction** (a step after [Lovett2016, §2], not an unconditional all-field `O(√r · log r)`
bound): over any field `K`, if a caller supplies `SubmatrixMinorityContraction K f c (fun r =>
C * Nat.sqrt r)` (`c ≥ 2`), iterating `(c - 1) * ⌈log₂(2 (r + 1))⌉` contractions followed by
basis-zeroing and geometric rank-halving yields
`D(f) ≤ 24 * ((c - 1) * C + 3) * Nat.sqrt r * (Nat.clog 2 (2 * (r + 1)) + 1)`.
Note that [Lovett2016, Theorem 1.1] holds strictly over `ℝ` (where
`submatrixMinorityContraction_real` discharges the premise non-circularly from a single Sheppard
Gaussian hyperplane-rounding step, while `LogRankUpperBound.ecomplexityFun_le_sqrt_rank` already
proves the stronger unconditional `8000 * √r` bound of [SudakovTomon2025]); over positive
characteristic (`ZMod 2`), this hypothesis is asymptotically false on `IP_n`
(`not_forall_submatrixMinorityContraction_zmod_two`). -/
theorem ecomplexityFun_le_lovett_sqrt_clog_of_minorityContraction (K : Type*) [Field K]
    {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool)
    {c : ℕ} (hc : 2 ≤ c) (C : ℕ)
    (hcon : SubmatrixMinorityContraction K f c (fun r => C * Nat.sqrt r)) :
    Protocol.ecomplexityFun f ≤
      ((24 * ((c - 1) * C + 3) * Nat.sqrt (communicationMatrix K f).rank *
        (Nat.clog 2 (2 * ((communicationMatrix K f).rank + 1)) + 1) : ℕ) : ℕ∞) := by
  let ψ : ℕ → ℕ := fun r => C * Nat.sqrt r
  have hψ : Monotone ψ := fun _ _ h => Nat.mul_le_mul_left C (Nat.sqrt_le_sqrt h)
  have hmono := submatrixMonoDensity_of_minorityContraction K f hc ψ hψ hcon
  let Φ : ℕ → ℕ := fun r => (c - 1) * Nat.clog 2 (2 * (r + 1)) * ψ r + 2
  have hΦ : Monotone Φ := fun r₁ r₂ hr =>
    Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))) (hψ hr)) 2
  let M : ℕ := (c - 1) * C + 3
  let L : ℕ → ℕ := fun r => Nat.clog 2 (2 * (r + 1)) + 1
  have hL_mono : Monotone L := fun _ _ h =>
    Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
  let d : ℕ → ℕ := fun r => Nat.floor (12 * (M : ℝ) * √(r : ℝ) * (L r : ℝ))
  have hd1 : 2 ≤ d 1 := by
    refine Nat.le_floor ?_
    have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 3 ≤ M by dsimp only [M]; omega)
    have hL1 : (1 : ℝ) ≤ (L 1 : ℝ) := by exact_mod_cast (show 1 ≤ L 1 by dsimp only [L]; omega)
    push_cast
    rw [Real.sqrt_one]
    nlinarith
  have hd : ∀ r ≥ 2, 2 * (Φ r + Nat.clog 2 r + 2) + d ((r + 1) / 2) ≤ d r := by
    intro r hr
    refine Nat.le_floor ?_
    have hsqrt_le : (Nat.sqrt r : ℝ) ≤ √(r : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le r)
    have h1_le_sqrt : (1 : ℝ) ≤ √(r : ℝ) :=
      Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (show 1 ≤ r by omega))
    have hclog_le_L : (Nat.clog 2 r : ℝ) ≤ (L r : ℝ) := by
      have : Nat.clog 2 r ≤ L r := (Nat.clog_mono_right 2 (by omega)).trans (Nat.le_succ _)
      exact_mod_cast this
    have hclog2_le_L : (Nat.clog 2 (2 * (r + 1)) : ℝ) ≤ (L r : ℝ) := by
      exact_mod_cast Nat.le_succ (Nat.clog 2 (2 * (r + 1)))
    have hL_ge3 : (3 : ℝ) ≤ (L r : ℝ) := by
      have h4 : 2 ≤ Nat.clog 2 (2 * (r + 1)) := by
        have hlt : 2 ^ 1 < 2 * (r + 1) := by omega
        exact Nat.lt_clog_iff_pow_lt one_lt_two |>.mpr hlt
      exact_mod_cast (show 3 ≤ L r by dsimp only [L]; omega)
    have hΦ_le : ((Φ r + Nat.clog 2 r + 2 : ℕ) : ℝ) ≤ (M : ℝ) * √(r : ℝ) * (L r : ℝ) := by
      have h1 : (((c - 1) * Nat.clog 2 (2 * (r + 1)) * (C * Nat.sqrt r) : ℕ) : ℝ) ≤
          (((c - 1) * C : ℕ) : ℝ) * √(r : ℝ) * (L r : ℝ) := by
        push_cast
        have hcC : (0 : ℝ) ≤ ((c - 1 : ℕ) : ℝ) * (C : ℝ) := by positivity
        have hprod : (Nat.clog 2 (2 * (r + 1)) : ℝ) * (Nat.sqrt r : ℝ) ≤ √(r : ℝ) * (L r : ℝ) := by
          have := mul_le_mul hclog2_le_L hsqrt_le (Nat.cast_nonneg _) (by positivity)
          linarith
        nlinarith
      have h2 : (Nat.clog 2 r : ℝ) ≤ √(r : ℝ) * (L r : ℝ) := by nlinarith
      have h3 : (4 : ℝ) ≤ 2 * √(r : ℝ) * (L r : ℝ) := by nlinarith
      have hM_eq : (M : ℝ) = (((c - 1) * C : ℕ) : ℝ) + 3 := by
        simp only [M]; push_cast; ring
      have hΦ_eq : ((Φ r + Nat.clog 2 r + 2 : ℕ) : ℝ) =
          (((c - 1) * Nat.clog 2 (2 * (r + 1)) * (C * Nat.sqrt r) : ℕ) : ℝ) +
            (Nat.clog 2 r : ℝ) + 4 := by
        simp only [Φ, ψ]; push_cast; ring
      rw [hΦ_eq, hM_eq]
      nlinarith
    have hhalf : √((((r + 1) / 2 : ℕ) : ℝ)) ≤ (5 / 6 : ℝ) * √(r : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hnat : ((36 * ((r + 1) / 2) : ℕ) : ℝ) ≤ ((25 * r : ℕ) : ℝ) := by
        exact_mod_cast (show 36 * ((r + 1) / 2) ≤ 25 * r by omega)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
      push_cast at hnat
      linarith
    have hL_half : (L ((r + 1) / 2) : ℝ) ≤ (L r : ℝ) := by
      exact_mod_cast hL_mono (by omega)
    have hfloor : (d ((r + 1) / 2) : ℝ) ≤
        12 * (M : ℝ) * √((((r + 1) / 2 : ℕ) : ℝ)) * (L ((r + 1) / 2) : ℝ) :=
      Nat.floor_le (by positivity)
    have hd_half : (d ((r + 1) / 2) : ℝ) ≤ 10 * (M : ℝ) * √(r : ℝ) * (L r : ℝ) := by
      have h1 : √((((r + 1) / 2 : ℕ) : ℝ)) * (L ((r + 1) / 2) : ℝ) ≤
          (5 / 6 : ℝ) * √(r : ℝ) * (L r : ℝ) :=
        mul_le_mul hhalf hL_half (Nat.cast_nonneg _) (by positivity)
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
      nlinarith
    push_cast at hΦ_le ⊢
    linarith
  have hmain := ecomplexityFun_le_of_submatrixMonoDensity_rec K f Φ hΦ d hd1 hd hmono
    (communicationMatrix K f).rank le_rfl
  refine hmain.trans ?_
  set r := (communicationMatrix K f).rank
  have hle : d r ≤ 24 * M * Nat.sqrt r * L r := by
    by_cases hr0 : r = 0
    · simp [d, hr0]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hs1 : 1 ≤ Nat.sqrt r := Nat.sqrt_pos.mpr hr1
      have hsqrt_le : √(r : ℝ) ≤ 2 * (Nat.sqrt r : ℝ) := by
        have h1 : r ≤ 4 * (Nat.sqrt r) ^ 2 := by
          have hlt : r < (Nat.sqrt r + 1) ^ 2 := Nat.lt_succ_sqrt' r
          nlinarith
        have hreal : (r : ℝ) ≤ (2 * (Nat.sqrt r : ℝ)) ^ 2 := by
          have : (r : ℝ) ≤ ((4 * (Nat.sqrt r) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
          push_cast at this; linarith
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hreal⟩
      have hfloor : (d r : ℝ) ≤ 12 * (M : ℝ) * √(r : ℝ) * (L r : ℝ) :=
        Nat.floor_le (by positivity)
      have hreal : (d r : ℝ) ≤ ((24 * M * Nat.sqrt r * L r : ℕ) : ℝ) := by
        push_cast
        have hML : (0 : ℝ) ≤ (M : ℝ) * (L r : ℝ) := by positivity
        nlinarith
      exact_mod_cast hreal
  exact_mod_cast hle

section RealGaussianRounding

open MeasureTheory ProbabilityTheory
open scoped Interval

/-- One-sided Sheppard formula: for unit vectors `u` and `v` in `EuclideanSpace ℝ ι` and a
standard Gaussian vector `g`, `P(0 ≤ ⟪u, g⟫ ∧ ⟪v, g⟫ < 0) = arccos ⟪u, v⟫ / (2 * π)`. -/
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

/-- On `0 ≤ ρ ≤ 1`, `arccos ρ / (2 * π) ≤ (1 / 4) * exp (-2 * ρ / π)`. -/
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

/-- Markov's inequality on a finite type: at least `3 / 4` of elements have `g x ≤ 4 * μ`. -/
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

/-- Partitioning `U ×ˢ V` by a Boolean predicate splits its cardinality into `false` and `true`. -/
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

/-- Balanced SVD embedding with Markov truncation onto subsets of relative size at least `3 / 4`. -/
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
  obtain ⟨P, σ, u, v, _, hσ_pos, hu_norm, hv_norm, hrecon, _, _, hsum_σ_sq⟩ :=
    exists_svd_factorization M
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

/-- Orthogonal norm padding of bounded-norm vectors to unit vectors in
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
  have hTge : 3 * Real.pi * Real.log 2 * L2 ≤ (Nat.ceil (3 * Real.pi * Real.log 2 * L2) : ℝ) :=
    Nat.le_ceil _
  have hle : -2 * (Nat.ceil (3 * Real.pi * Real.log 2 * L2) : ℝ) / (Real.pi * L2) ≤
      -(6 * Real.log 2) := by
    rw [div_le_iff₀ (mul_pos Real.pi_pos hL2)]
    nlinarith
  calc Real.exp (-2 * (Nat.ceil (3 * Real.pi * Real.log 2 * L2) : ℝ) / (Real.pi * L2))
      ≤ Real.exp (-(6 * Real.log 2)) := Real.exp_le_exp.mpr hle
    _ = (Real.exp (((6 : ℕ) : ℝ) * Real.log 2))⁻¹ := by
        rw [Real.exp_neg]
        norm_num
    _ = 1 / 64 := by
        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
        norm_num

/-- Probabilistic averaging over a probability measure. -/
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

/-- Upper bound on the `T`-fold hyperplane survival probability for a `1`-entry. -/
private theorem arccos_inv_div_two_pi_pow_le {L2 : ℝ} (hL2_ge : 1 ≤ L2) :
    (Real.arccos (1 / L2) / (2 * Real.pi)) ^ Nat.ceil (3 * Real.pi * Real.log 2 * L2) ≤
      (1 / 4 : ℝ) ^ Nat.ceil (3 * Real.pi * Real.log 2 * L2) * (1 / 64 : ℝ) := by
  have hL2_pos : 0 < L2 := lt_of_lt_of_le zero_lt_one hL2_ge
  set T : ℕ := Nat.ceil (3 * Real.pi * Real.log 2 * L2)
  have hstep := arccos_div_two_pi_le_exp (by positivity) (div_le_one_of_le₀ hL2_ge hL2_pos.le)
  refine (pow_le_pow_left₀ (div_nonneg (Real.arccos_nonneg _) (by positivity)) hstep T).trans ?_
  rw [mul_pow, ← Real.exp_natCast_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show (T : ℝ) * (-2 * (1 / L2) / Real.pi) = -2 * (T : ℝ) / (Real.pi * L2) by field_simp]
  exact exp_neg_two_mul_ceil_le hL2_pos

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

/-- Converting a hyperplane witness into a dense subrectangle with `1`-density `< p / 2`. -/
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

/-- Single density-halving step for `true` entries via SVD, Markov truncation, orthogonal norm
padding, and `T` independent Gaussian hyperplanes, yielding `2 * T + 5 ≤ 117 * Nat.sqrt r`. -/
private theorem exists_subrectangle_true_halved_of_rank {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (g : X → Y → Bool) {r : ℕ}
    (hr1 : 1 ≤ r) (hrank : (communicationMatrix ℝ g).rank ≤ r + 1)
    (hgt : Fintype.card X * Fintype.card Y < 4 * (r + 1) * #{q : X × Y | g q.1 q.2 = true})
    (hhalf : 2 * #{q : X × Y | g q.1 q.2 = true} ≤ Fintype.card X * Fintype.card Y) :
    ∃ (A : Finset X) (B : Finset Y),
      A.Nonempty ∧ B.Nonempty ∧
      Fintype.card X * Fintype.card Y ≤ #A * #B * 2 ^ (117 * Nat.sqrt r) ∧
      2 * #((A ×ˢ B).filter fun q => g q.1 q.2 = true) * (Fintype.card X * Fintype.card Y) ≤
        #{q : X × Y | g q.1 q.2 = true} * (#A * #B) := by
  classical
  set nx : ℝ := (Fintype.card X : ℝ)
  set ny : ℝ := (Fintype.card Y : ℝ)
  have hxy_pos : 0 < nx * ny := mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr Fintype.card_pos)
  have hN1_nat : 0 < #{q : X × Y | g q.1 q.2 = true} := by
    have hcard_pos : 0 < Fintype.card X * Fintype.card Y :=
      Nat.mul_pos Fintype.card_pos Fintype.card_pos
    nlinarith
  have hp0 : (0 : ℝ) < (#{q : X × Y | g q.1 q.2 = true} : ℝ) := Nat.cast_pos.mpr hN1_nat
  set p : ℝ := (#{q : X × Y | g q.1 q.2 = true} : ℝ) / (nx * ny)
  have hp_pos : 0 < p := div_pos hp0 hxy_pos
  have hp_half : p ≤ 1 / 2 := by
    rw [div_le_iff₀ hxy_pos]
    have hreal : 2 * (#{q : X × Y | g q.1 q.2 = true} : ℝ) ≤ nx * ny := by
      dsimp only [nx, ny]
      exact_mod_cast hhalf
    linarith
  have hL2 : 1 ≤ 4 * √(p * ((r + 1 : ℕ) : ℝ)) := by
    have hgt_real : nx * ny < 4 * ((r + 1 : ℕ) : ℝ) * (#{q : X × Y | g q.1 q.2 = true} : ℝ) := by
      dsimp only [nx, ny]
      exact_mod_cast hgt
    have hpR : (1 / 4 : ℝ) < p * ((r + 1 : ℕ) : ℝ) := by
      dsimp only [p]
      rw [div_mul_eq_mul_div, lt_div_iff₀ hxy_pos]
      linarith
    have hsq : (1 : ℝ) ^ 2 ≤ (4 * √(p * ((r + 1 : ℕ) : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    nlinarith [Real.sqrt_nonneg (p * ((r + 1 : ℕ) : ℝ))]
  set L2 : ℝ := 4 * √(p * ((r + 1 : ℕ) : ℝ))
  obtain ⟨P, a, b, X₁, Y₁, hab_dot, hX₁_card, hY₁_card, ha_le, hb_le⟩ :=
    exists_balanced_embedding g (r + 1) hrank hp0
  obtain ⟨uhat, vhat, hu_norm, hv_norm, huv_inner⟩ :=
    exists_unit_padded_vectors (lt_of_lt_of_le zero_lt_one hL2) hab_dot ha_le hb_le
  have hS₁_le : (#((X₁ ×ˢ Y₁).filter fun q => g q.1 q.2 = true) : ℝ) ≤
      (#{q : X × Y | g q.1 q.2 = true} : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun q hq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq.2)
  have hS₀_ge :
      (1 / 16 : ℝ) * (nx * ny) ≤ (#((X₁ ×ˢ Y₁).filter fun q => g q.1 q.2 = false) : ℝ) := by
    have hprod := card_product_false_add_true g X₁ Y₁
    have hN1_le : (#{q : X × Y | g q.1 q.2 = true} : ℝ) ≤ (1 / 2 : ℝ) * (nx * ny) :=
      (div_le_iff₀ hxy_pos).mp hp_half
    nlinarith [mul_le_mul hX₁_card hY₁_card (by positivity) (by positivity)]
  have hS₁_card : (#((X₁ ×ˢ Y₁).filter fun q => g q.1 q.2 = true) : ℝ) ≤ p * (nx * ny) := by
    rwa [div_mul_cancel₀ _ hxy_pos.ne']
  obtain ⟨ω, hω⟩ := exists_hyperplane_witness g hp_pos hL2 hu_norm hv_norm huv_inner hS₀_ge hS₁_card
  obtain ⟨A, B, hAne, hBne, harea, hdens⟩ := subrectangle_of_hyperplane_witness g hp_pos ω hω
  set T : ℕ := Nat.ceil (3 * Real.pi * Real.log 2 * L2)
  have hT_le : 2 * T + 5 ≤ 117 * Nat.sqrt r := by
    have hs1 : 1 ≤ Nat.sqrt r := Nat.sqrt_pos.mpr hr1
    have hr_sq : r + 1 ≤ 4 * (Nat.sqrt r) ^ 2 := by
      have hlt : r < (Nat.sqrt r + 1) ^ 2 := Nat.lt_succ_sqrt' r
      nlinarith
    have hpR_le : p * ((r + 1 : ℕ) : ℝ) ≤ ((3 / 2 : ℝ) * (Nat.sqrt r : ℝ)) ^ 2 := by
      have hrr : ((r + 1 : ℕ) : ℝ) ≤ 4 * (Nat.sqrt r : ℝ) ^ 2 := by exact_mod_cast hr_sq
      have h1 : p * ((r + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (4 * (Nat.sqrt r : ℝ) ^ 2) :=
        mul_le_mul hp_half hrr (Nat.cast_nonneg _) (by norm_num)
      nlinarith
    have hsqrt_le : √(p * ((r + 1 : ℕ) : ℝ)) ≤ (3 / 2 : ℝ) * (Nat.sqrt r : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hpR_le⟩
    have hconst : 3 * Real.pi * Real.log 2 < 7 := by
      have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
      have hlog : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      nlinarith [Real.pi_pos, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have hT_nat : T ≤ 42 * Nat.sqrt r := by
      refine Nat.ceil_le.mpr ?_
      have hL2_le : L2 ≤ 6 * (Nat.sqrt r : ℝ) := by dsimp only [L2]; linarith
      have hL2_nn : 0 ≤ L2 := by positivity
      have hprod : 3 * Real.pi * Real.log 2 * L2 ≤ 7 * (6 * (Nat.sqrt r : ℝ)) :=
        mul_le_mul hconst.le hL2_le hL2_nn (by norm_num)
      push_cast
      linarith
    omega
  refine ⟨A, B, hAne, hBne, ?_, ?_⟩
  · have harea_nat : Fintype.card X * Fintype.card Y ≤ #A * #B * 2 ^ (2 * T + 5) := by
      exact_mod_cast harea
    exact harea_nat.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hT_le))
  · have hreal :
        ((2 * #((A ×ˢ B).filter fun q => g q.1 q.2 = true) *
            (Fintype.card X * Fintype.card Y) : ℕ) : ℝ) ≤
          ((#{q : X × Y | g q.1 q.2 = true} * (#A * #B) : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hdens.le (show 0 ≤ 2 * (nx * ny) by positivity)
      have hrhs : (p / 2) * ((#A : ℝ) * (#B : ℝ)) * (2 * (nx * ny)) =
          (#{q : X × Y | g q.1 q.2 = true} : ℝ) * ((#A : ℝ) * (#B : ℝ)) := by
        dsimp only [p]
        have hnx_ne : nx ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
        have hny_ne : ny ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
        field_simp [hnx_ne, hny_ne]
      rw [hrhs] at hmul
      push_cast
      dsimp only [nx, ny] at hmul
      linarith
    exact_mod_cast hreal

/-- Single-step Sheppard Gaussian hyperplane rounding for real minority contraction: whenever
`|X| * |Y| < 4 * (rank_ℝ M_f + 1) * minority(f)`, there is a nonempty subrectangle `A × B` of
density at least `2 ^ (-(117 * √rank_ℝ M_f))` whose minority density is at most half that of `f`. -/
private theorem exists_subrectangle_minority_halved_of_rank {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (f : X → Y → Bool)
    (hgt : Fintype.card X * Fintype.card Y <
      4 * ((communicationMatrix ℝ f).rank + 1) *
        min #{q : X × Y | f q.1 q.2 = false} #{q : X × Y | f q.1 q.2 = true}) :
    ∃ (A : Finset X) (B : Finset Y),
      A.Nonempty ∧ B.Nonempty ∧
      Fintype.card X * Fintype.card Y ≤
        #A * #B * 2 ^ (117 * Nat.sqrt (communicationMatrix ℝ f).rank) ∧
      2 * min #((A ×ˢ B).filter fun q => f q.1 q.2 = false)
              #((A ×ˢ B).filter fun q => f q.1 q.2 = true) *
          (Fintype.card X * Fintype.card Y) ≤
        min #{q : X × Y | f q.1 q.2 = false} #{q : X × Y | f q.1 q.2 = true} * (#A * #B) := by
  classical
  set r := (communicationMatrix ℝ f).rank
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hM0 : communicationMatrix ℝ f = 0 := Matrix.rank_eq_zero_iff.mp (by omega)
    have hT0 : #{q : X × Y | f q.1 q.2 = true} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _
      have hxy := congrFun (congrFun hM0 q.1) q.2
      simp only [communicationMatrix_apply, Matrix.zero_apply] at hxy
      cases hf : f q.1 q.2 <;> simp [hf] at hxy ⊢
    rw [hT0, Nat.min_zero, mul_zero] at hgt
    omega
  have hsum : #{q : X × Y | f q.1 q.2 = false} + #{q : X × Y | f q.1 q.2 = true} =
      Fintype.card X * Fintype.card Y := by
    have hdisj : Disjoint (Finset.univ.filter fun q : X × Y => f q.1 q.2 = false)
        (Finset.univ.filter fun q : X × Y => f q.1 q.2 = true) :=
      Finset.disjoint_filter.mpr fun _ _ h0 h1 => by simp [h0] at h1
    have hunion : (Finset.univ.filter fun q : X × Y => f q.1 q.2 = false) ∪
        (Finset.univ.filter fun q : X × Y => f q.1 q.2 = true) = Finset.univ := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases f q.1 q.2 <;> simp
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_prod] at h
    exact h.symm
  by_cases hle : #{q : X × Y | f q.1 q.2 = true} ≤ #{q : X × Y | f q.1 q.2 = false}
  · have hmin : min #{q : X × Y | f q.1 q.2 = false} #{q : X × Y | f q.1 q.2 = true} =
        #{q : X × Y | f q.1 q.2 = true} := min_eq_right hle
    rw [hmin] at hgt ⊢
    obtain ⟨A, B, hAne, hBne, harea, hdec⟩ :=
      exists_subrectangle_true_halved_of_rank f hr1 (Nat.le_succ r) hgt (by omega)
    refine ⟨A, B, hAne, hBne, harea, ?_⟩
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.min_le_right _ _))).trans hdec
  · have hmin : min #{q : X × Y | f q.1 q.2 = false} #{q : X × Y | f q.1 q.2 = true} =
        #{q : X × Y | f q.1 q.2 = false} := min_eq_left (le_of_not_ge hle)
    rw [hmin] at hgt ⊢
    let g : X → Y → Bool := fun x y => !f x y
    have hgrank : (communicationMatrix ℝ g).rank ≤ r + 1 := by
      have hsub : communicationMatrix ℝ g =
          (Matrix.of fun (_ : X) (_ : Y) => (1 : ℝ)) - communicationMatrix ℝ f := by
        ext x y
        simp only [g, communicationMatrix_apply, Matrix.sub_apply, Matrix.of_apply]
        cases f x y <;> norm_num
      rw [hsub]
      have hone : (Matrix.of fun (_ : X) (_ : Y) => (1 : ℝ)).rank ≤ 1 := by
        simpa [Matrix.vecMulVec] using
          Matrix.rank_vecMulVec_le (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ))
      exact (Matrix.rank_sub_le _ _).trans (by omega)
    have hcnt : #{q : X × Y | g q.1 q.2 = true} = #{q : X × Y | f q.1 q.2 = false} := by
      refine congrArg Finset.card (Finset.ext fun q => ?_)
      simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true']
    obtain ⟨A, B, hAne, hBne, harea, hdec⟩ :=
      exists_subrectangle_true_halved_of_rank g hr1 hgrank (hcnt.symm ▸ hgt) (by omega)
    have hcntAB : #((A ×ˢ B).filter fun q => g q.1 q.2 = true) =
        #((A ×ˢ B).filter fun q => f q.1 q.2 = false) := by
      refine congrArg Finset.card (Finset.ext fun q => ?_)
      simp only [g, Finset.mem_filter, Bool.not_eq_true']
    rw [hcnt, hcntAB] at hdec
    refine ⟨A, B, hAne, hBne, harea, ?_⟩
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.min_le_left _ _))).trans hdec

end RealGaussianRounding

/-- **Non-circular single-step real Gaussian hyperplane-rounding discharge for minority
contraction**: every Boolean function `f` satisfies
`SubmatrixMinorityContraction ℝ f 2 (fun r => 117 * Nat.sqrt r)` directly from a single Sheppard
Gaussian hyperplane-rounding step (`exists_subrectangle_minority_halved_of_rank`), without
appealing to `exists_monochromatic_rectangle_of_rank`. -/
theorem submatrixMinorityContraction_real {X Y : Type*} (f : X → Y → Bool) :
    SubmatrixMinorityContraction ℝ f 2 (fun r => 117 * Nat.sqrt r) := by
  classical
  intro S T hS hT r hgt
  have : Nonempty S := hS.to_subtype
  have : Nonempty T := hT.to_subtype
  let g : S → T → Bool := fun x y => f x.val y.val
  have hmin_ST : min #{q : S × T | g q.1 q.2 = false} #{q : S × T | g q.1 q.2 = true} =
      minorityCount f S T := by
    rw [card_subtype_prod_filter_eq S T (fun x y => f x y = false),
      card_subtype_prod_filter_eq S T (fun x y => f x y = true), minorityCount]
  have hgt_g : Fintype.card S * Fintype.card T <
      4 * ((communicationMatrix ℝ g).rank + 1) *
        min #{q : S × T | g q.1 q.2 = false} #{q : S × T | g q.1 q.2 = true} := by
    rwa [Fintype.card_coe, Fintype.card_coe, hmin_ST]
  obtain ⟨A₀, B₀, hA₀ne, hB₀ne, harea, hdec⟩ :=
    exists_subrectangle_minority_halved_of_rank g hgt_g
  rw [Fintype.card_coe, Fintype.card_coe] at harea hdec
  rw [hmin_ST] at hdec
  let A : Finset X := A₀.image Subtype.val
  let B : Finset Y := B₀.image Subtype.val
  have hAS : A ⊆ S := fun x hx => by
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hx; exact x'.property
  have hBT : B ⊆ T := fun y hy => by
    obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hy; exact y'.property
  have hAc : #A = #A₀ := Finset.card_image_of_injective _ Subtype.val_injective
  have hBc : #B = #B₀ := Finset.card_image_of_injective _ Subtype.val_injective
  have hfilt_eq : ∀ val : Bool,
      #((A ×ˢ B).filter fun q => f q.1 q.2 = val) =
        #((A₀ ×ˢ B₀).filter fun q => g q.1 q.2 = val) := by
    intro val
    have himg : (A ×ˢ B).filter (fun q => f q.1 q.2 = val) =
        ((A₀ ×ˢ B₀).filter fun q => g q.1 q.2 = val).image (fun q => (q.1.val, q.2.val)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists, A, B, g]
      constructor
      · rintro ⟨⟨⟨x', hx', rfl⟩, ⟨y', hy', rfl⟩⟩, hval⟩
        exact ⟨x', y', ⟨⟨hx', hy'⟩, hval⟩, rfl⟩
      · rintro ⟨x', y', ⟨⟨hx', hy'⟩, hval⟩, hxy⟩
        cases hxy
        exact ⟨⟨⟨x', hx', rfl⟩, ⟨y', hy', rfl⟩⟩, hval⟩
    rw [himg]
    exact Finset.card_image_of_injective _ fun q₁ q₂ h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hmin_AB : minorityCount f A B =
      min #((A₀ ×ˢ B₀).filter fun q => g q.1 q.2 = false)
          #((A₀ ×ˢ B₀).filter fun q => g q.1 q.2 = true) := by
    rw [minorityCount, hfilt_eq false, hfilt_eq true]
  refine ⟨A, B, hAS, hBT, hA₀ne.image Subtype.val, hB₀ne.image Subtype.val, ?_, ?_⟩
  · rw [hAc, hBc]; exact harea
  · rw [hmin_AB, hAc, hBc]; simpa using hdec

/-- Over `ZMod 2`, the communication matrix of the inner-product function `IP_n` on `BitString n`
factors through `Fin n` and therefore has `𝔽₂`-rank at most `n`. -/
theorem rank_communicationMatrix_zmod_two_dotProduct_le (n : ℕ) :
    (communicationMatrix (ZMod 2) fun x y : BitString n => x ⬝ᵥ y).rank ≤ n := by
  let P : Matrix (BitString n) (Fin n) (ZMod 2) :=
    Matrix.of fun x i => if x i then 1 else 0
  have hbool_add : ∀ a b : Bool,
      (if a + b then (1 : ZMod 2) else 0) =
        (if a then 1 else 0) + (if b then 1 else 0) := by
    intro a b; cases a <;> cases b <;> decide
  have hbool_mul : ∀ a b : Bool,
      (if a * b then (1 : ZMod 2) else 0) =
        (if a then 1 else 0) * (if b then 1 else 0) := by
    intro a b; cases a <;> cases b <;> decide
  have hsum_map : ∀ (s : Finset (Fin n)) (x y : BitString n),
      (if (∑ i ∈ s, x i * y i) then (1 : ZMod 2) else 0) =
        ∑ i ∈ s, (if x i then 1 else 0) * (if y i then 1 else 0) := by
    intro s x y
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.sum_cons, hbool_add, hbool_mul, ih]
  have hfac : (communicationMatrix (ZMod 2) fun x y : BitString n => x ⬝ᵥ y) = P * Pᵀ := by
    ext x y
    simp only [communicationMatrix_apply, dotProduct, P, Matrix.mul_apply, Matrix.of_apply,
      Matrix.transpose_apply, hsum_map]
  rw [hfac]
  exact (Matrix.rank_mul_le_right P Pᵀ).trans
    (Pᵀ.rank_le_card_height.trans_eq (Fintype.card_fin n))

/-- Fixed-scale refutation helper at dimension `2 ^ (4 * s)`. -/
private theorem not_submatrixMinorityContraction_zmod_two_at {c C s : ℕ} (hc : 2 ≤ c)
    (hs : 2 * (24 * ((c - 1) * C + 3)) * (4 * s + 3) + 4 ≤ (s + 1) * (s + 1)) :
    ¬ SubmatrixMinorityContraction (ZMod 2)
      (fun x y : BitString (2 ^ (4 * s)) => x ⬝ᵥ y) c (fun r => C * Nat.sqrt r) := by
  intro hcon
  have hdet := ecomplexityFun_le_lovett_sqrt_clog_of_minorityContraction (ZMod 2)
    (fun x y : BitString (2 ^ (4 * s)) => x ⬝ᵥ y) hc C hcon
  set r := (communicationMatrix (ZMod 2) fun x y : BitString (2 ^ (4 * s)) => x ⬝ᵥ y).rank
  have hr_le : r ≤ 2 ^ (4 * s) := rank_communicationMatrix_zmod_two_dotProduct_le (2 ^ (4 * s))
  have hsqrt_le : Nat.sqrt r ≤ 2 ^ (2 * s) := by
    have hsq : r ≤ 2 ^ (2 * s) * 2 ^ (2 * s) := by
      calc r ≤ 2 ^ (4 * s) := hr_le
        _ = 2 ^ (2 * s) * 2 ^ (2 * s) := by
            rw [show 4 * s = 2 * s + 2 * s by ring, pow_add]
    exact (Nat.sqrt_le_sqrt hsq).trans_eq (Nat.sqrt_eq (2 ^ (2 * s)))
  have hclog_le : Nat.clog 2 (2 * (r + 1)) + 1 ≤ 4 * s + 3 := by
    have h1 : Nat.clog 2 (2 * (r + 1)) ≤ 4 * s + 2 := by
      refine Nat.clog_le_of_le_pow ?_
      have hpow_pos : 1 ≤ 2 ^ (4 * s) := Nat.one_le_pow _ _ (by norm_num)
      have hpow_add : 2 ^ (4 * s + 2) = 2 ^ (4 * s) * 4 := pow_add 2 (4 * s) 2
      rw [hpow_add]
      omega
    omega
  set K : ℕ := 24 * ((c - 1) * C + 3)
  have hub_nat : K * Nat.sqrt r * (Nat.clog 2 (2 * (r + 1)) + 1) ≤
      K * 2 ^ (2 * s) * (4 * s + 3) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left K hsqrt_le) hclog_le
  have hpub_le : PublicCoin.ecomplexityFun (1 / 3) (fun x y : BitString (2 ^ (4 * s)) => x ⬝ᵥ y) ≤
      ((K * 2 ^ (2 * s) * (4 * s + 3) : ℕ) : ℕ∞) :=
    (PublicCoin.ecomplexityFun_le_protocol (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans
      (hdet.trans (by exact_mod_cast hub_nat))
  have hlb : ((2 ^ (4 * s) : ℕ) : ℕ∞) ≤ 2 * ((K * 2 ^ (2 * s) * (4 * s + 3) : ℕ) : ℕ∞) + 3 :=
    (PublicCoin.le_two_mul_ecomplexityFun_dotProduct_add_three (2 ^ (4 * s))).trans (by gcongr)
  have hn_le : 2 ^ (4 * s) ≤ 2 * (K * 2 ^ (2 * s) * (4 * s + 3)) + 3 := by
    exact_mod_cast hlb
  have hs_pow : (s + 1) * (s + 1) ≤ 2 ^ (2 * s) := by
    have hlt : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
    calc (s + 1) * (s + 1) ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul hlt hlt
      _ = 2 ^ (2 * s) := by rw [two_mul, pow_add]
  have hcoef_2m : 2 * K * (4 * s + 3) + 4 ≤ 2 ^ (2 * s) := hs.trans hs_pow
  have h2m_pos : 1 ≤ 2 ^ (2 * s) := Nat.one_le_pow _ _ (by norm_num)
  have hstrict : 2 * (K * 2 ^ (2 * s) * (4 * s + 3)) + 3 < 2 ^ (4 * s) := by
    have hmul : (2 * K * (4 * s + 3) + 4) * 2 ^ (2 * s) ≤ 2 ^ (2 * s) * 2 ^ (2 * s) :=
      Nat.mul_le_mul_right (2 ^ (2 * s)) hcoef_2m
    have hn_eq : 2 ^ (4 * s) = 2 ^ (2 * s) * 2 ^ (2 * s) := by
      rw [show 4 * s = 2 * s + 2 * s by ring, pow_add]
    rw [hn_eq]
    nlinarith
  omega

/-- **Asymptotic refutation of `O(√r)` minority contraction over `ZMod 2`**: for every contraction
denominator `c ≥ 2` and constant `C`, there exists a dimension `n` at which the inner-product
function `IP_n` on `BitString n` does NOT satisfy
`SubmatrixMinorityContraction (ZMod 2) (fun x y : BitString n => x ⬝ᵥ y) c (fun r => C * √r)`,
showing that [Lovett2016, Theorem 1.1] fails in positive characteristic. -/
theorem not_forall_submatrixMinorityContraction_zmod_two {c : ℕ} (hc : 2 ≤ c) (C : ℕ) :
    ∃ n : ℕ, ¬ SubmatrixMinorityContraction (ZMod 2)
      (fun x y : BitString n => x ⬝ᵥ y) c (fun r => C * Nat.sqrt r) := by
  let K : ℕ := 24 * ((c - 1) * C + 3)
  let s : ℕ := 10 * K + 10
  exact ⟨2 ^ (4 * s),
    not_submatrixMinorityContraction_zmod_two_at hc (by dsimp only [K, s]; nlinarith)⟩

end MinorityContraction

/-! ### Section 5: Gavinsky–Lovett Randomized-vs-Rank Bridge and Log-Rank Equivalences -/

section GavinskyLovett

/-- **Randomized log-rank conjecture**: for some constant `c`, every finite Boolean function `f`
has `1 / 3`-error public-coin communication complexity at most `c * (⌊log₂ r⌋ + 1) ^ c`, where
`r = rank_ℝ (communicationMatrix ℝ f)`. -/
@[expose] def RandomizedLogRankConjecture : Prop :=
  ∃ c : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    PublicCoin.ecomplexityFun (1 / 3) f ≤
      ((c * (Nat.log 2 (communicationMatrix ℝ f).rank + 1) ^ c : ℕ) : ℕ∞)

/-- **Polylogarithmic monochromatic rectangle density conjecture** ([NisanWigderson1995]):
for some constant `c`, every finite Boolean function `f` contains a monochromatic rectangle of
density at least `2 ^ (-(c * (⌊log₂ r⌋ + 1) ^ c))`, where `r = rank_ℝ (communicationMatrix ℝ f)`. -/
@[expose] def PolylogMonochromaticDensity : Prop :=
  ∃ c : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    ∃ (A : Finset X) (B : Finset Y) (b : Bool),
      (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧
      Fintype.card X * Fintype.card Y ≤
        #A * #B * 2 ^ (c * (Nat.log 2 (communicationMatrix ℝ f).rank + 1) ^ c)

/-- Numeric helper: `(8 / 9) ^ (6 * k) ≤ (1 / 2) ^ k` for all `k : ℕ`. -/
private theorem eight_ninths_pow_six_mul_le (k : ℕ) :
    ((8 / 9 : ℝ) ^ (6 * k)) ≤ (1 / 2 : ℝ) ^ k := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) k

/-- **Public-coin protocol to submatrix monochromatic rectangles** (after [GavinskyLovett2014]) over
any field `K`: if `PublicCoin.ecomplexityFun (1 / 3) f ≤ c`, then every nonempty submatrix of `f`
of `K`-rank `r` contains a monochromatic rectangle of density at least
`2 ^ (-(12 * c * (⌈log₂(r + 1)⌉ + 3) + 3))`. -/
theorem submatrixMonoDensity_of_publicCoin_ecomplexityFun_le (K : Type*) [Field K]
    {X Y : Type*} (f : X → Y → Bool) {c : ℕ}
    (hpub : PublicCoin.ecomplexityFun (1 / 3) f ≤ (c : ℕ∞)) :
    SubmatrixMonoDensity K f (fun r => 12 * c * (Nat.clog 2 (r + 1) + 3) + 3) := by
  classical
  intro S T hS hT
  have : Nonempty S := hS.to_subtype
  have : Nonempty T := hT.to_subtype
  let g : S → T → Bool := fun x y => f x.val y.val
  set r := (communicationMatrix K g).rank
  have hg_pub : PublicCoin.ecomplexityFun (1 / 3) g ≤ (c : ℕ∞) :=
    (PublicCoin.ecomplexityFun_comap_le f (Subtype.val : S → X) (Subtype.val : T → Y)).trans hpub
  set k := Nat.clog 2 (r + 1) + 3
  set t := 6 * k
  have hamp : PublicCoin.ecomplexityFun ((8 / 9 : ℝ) ^ t) g ≤ ((12 * c * k : ℕ) : ℕ∞) := by
    have h1 := PublicCoin.ecomplexityFun_le_two_mul_mul_one_third (f := g) t
    have h2 : (2 : ℕ∞) * (t : ℕ∞) * PublicCoin.ecomplexityFun (1 / 3) g ≤
        (2 : ℕ∞) * (t : ℕ∞) * (c : ℕ∞) := by gcongr
    refine (h1.trans h2).trans_eq ?_
    exact_mod_cast (show 2 * t * c = 12 * c * k by simp only [t]; ring)
  obtain ⟨μ, hμ_solves, hμ_dep⟩ := PublicCoin.ecomplexity_le_iff.mp hamp
  let ν : PMF (S × T) := PMF.uniformOfFintype (S × T)
  obtain ⟨p, hp_supp, hp_err⟩ :=
    hμ_solves.exists_distributionalError_le ν fun _ _ => ⟨trivial, trivial⟩
  have hp_dep : p.depth ≤ 12 * c * k := by
    exact_mod_cast (PublicCoin.depth_le_depth hp_supp).trans hμ_dep
  have herr_inv : (8 / 9 : ℝ) ^ t ≤ ((8 * (r + 1) : ℕ) : ℝ)⁻¹ := by
    have hpow : 8 * (r + 1) ≤ 2 ^ k := by
      have hclog : r + 1 ≤ 2 ^ Nat.clog 2 (r + 1) := Nat.le_pow_clog one_lt_two (r + 1)
      calc 8 * (r + 1) ≤ 8 * 2 ^ Nat.clog 2 (r + 1) := Nat.mul_le_mul_left 8 hclog
        _ = 2 ^ k := by simp only [k, pow_add]; ring
    have h1 : (1 / 2 : ℝ) ^ k ≤ ((8 * (r + 1) : ℕ) : ℝ)⁻¹ := by
      rw [one_div_pow, one_div]
      exact inv_anti₀ (by positivity) (by exact_mod_cast hpow)
    exact (eight_ninths_pow_six_mul_le k).trans h1
  have herr_le : p.distributionalError ν (fun x y b => g x y = b) ≤ ((8 * (r + 1) : ℕ) : ℝ)⁻¹ :=
    hp_err.trans herr_inv
  have hNpos : 0 < #S * #T :=
    Nat.mul_pos (Finset.card_pos.mpr hS) (Finset.card_pos.mpr hT)
  have herr_nat : 8 * (r + 1) * #{q : S × T | g q.1 q.2 ≠ p.run q.1 q.2} ≤ #S * #T := by
    have hsum_err : p.distributionalError ν (fun x y b => g x y = b) =
        ((#{q : S × T | g q.1 q.2 ≠ p.run q.1 q.2} : ℕ) : ℝ) / ((#S * #T : ℕ) : ℝ) := by
      rw [Protocol.distributionalError, PMF.errorProb_eq_sum]
      simp only [ν, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_coe,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.card_filter,
        Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : g q.1 q.2 = p.run q.1 q.2 <;> simp [h]
    rw [hsum_err] at herr_le
    have hNreal : (0 : ℝ) < ((#S * #T : ℕ) : ℝ) := by exact_mod_cast hNpos
    have h8pos : (0 : ℝ) < ((8 * (r + 1) : ℕ) : ℝ) := by positivity
    have hreal : ((8 * (r + 1) * #{q : S × T | g q.1 q.2 ≠ p.run q.1 q.2} : ℕ) : ℝ) ≤
        ((#S * #T : ℕ) : ℝ) := by
      have h1 := (div_le_iff₀ hNreal).mp herr_le
      have h2 := mul_le_mul_of_nonneg_left h1 h8pos.le
      rw [mul_inv_cancel_left₀ h8pos.ne'] at h2
      simpa only [Nat.cast_mul, mul_comm] using h2
    exact_mod_cast hreal
  set L := p.leafCount
  have hL_pos : 0 < L := p.leafCount_pos
  have hL_le : L ≤ 2 ^ (12 * c * k) :=
    p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by norm_num) hp_dep)
  let A_leaf : Fin L → Finset S := fun i => Finset.univ.filter fun x : S => x ∈ p.leafAlice i
  let B_leaf : Fin L → Finset T := fun i => Finset.univ.filter fun y : T => y ∈ p.leafBob i
  let area : Fin L → ℕ := fun i => #(A_leaf i) * #(B_leaf i)
  let err : Fin L → ℕ := fun i =>
    #((A_leaf i ×ˢ B_leaf i).filter fun q => g q.1 q.2 ≠ p.leafOutput i)
  have hsum_area : ∑ i : Fin L, area i = #S * #T := by
    have h := p.sum_eq_sum_leaves (fun (_ : S) (_ : T) => (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one] at h
    simpa only [area, A_leaf, B_leaf] using h.symm
  have hsum_err : ∑ i : Fin L, err i = #{q : S × T | g q.1 q.2 ≠ p.run q.1 q.2} := by
    have h := p.sum_eq_sum_leaves (fun (x : S) (y : T) => if g x y ≠ p.run x y then (1 : ℕ) else 0)
    have hlhs : ∑ x : S, ∑ y : T, (if g x y ≠ p.run x y then (1 : ℕ) else 0) =
        #{q : S × T | g q.1 q.2 ≠ p.run q.1 q.2} := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [← hlhs, h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [err, A_leaf, B_leaf, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    rw [Protocol.run_eq_leafOutput (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2]
  have hex_leaf : ∃ i : Fin L, #S * #T ≤ 2 * L * area i ∧ 4 * (r + 1) * err i ≤ area i := by
    by_contra hnone
    push Not at hnone
    let Small : Finset (Fin L) := Finset.univ.filter fun i => 2 * L * area i < #S * #T
    let Bad : Finset (Fin L) := Finset.univ.filter fun i => area i < 4 * (r + 1) * err i
    have hcov : ∀ i : Fin L, i ∈ Small ∨ i ∈ Bad := fun i => by
      by_cases hs : 2 * L * area i < #S * #T
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnone i (not_lt.mp hs)⟩)
    have hSmall_sum : 2 * ∑ i ∈ Small, area i < #S * #T := by
      by_cases hSne : Small.Nonempty
      · have hlt : ∑ i ∈ Small, 2 * L * area i < ∑ _i ∈ Small, #S * #T :=
          Finset.sum_lt_sum_of_nonempty hSne fun i hi => (Finset.mem_filter.mp hi).2
        have h1 : L * (2 * ∑ i ∈ Small, area i) < L * (#S * #T) := by
          calc L * (2 * ∑ i ∈ Small, area i) = ∑ i ∈ Small, 2 * L * area i := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
            _ < ∑ _i ∈ Small, #S * #T := hlt
            _ = #Small * (#S * #T) := by simp
            _ ≤ L * (#S * #T) := Nat.mul_le_mul_right _
                ((Finset.card_le_univ Small).trans_eq (Fintype.card_fin L))
        exact Nat.lt_of_mul_lt_mul_left h1
      · have h0 : Small = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        rw [h0]; simpa using hNpos
    have hBad_sum : 2 * ∑ i ∈ Bad, area i ≤ #S * #T := by
      calc 2 * ∑ i ∈ Bad, area i ≤ 2 * ∑ i ∈ Bad, 4 * (r + 1) * err i :=
            Nat.mul_le_mul_left 2
              (Finset.sum_le_sum fun i hi => le_of_lt (Finset.mem_filter.mp hi).2)
        _ ≤ 2 * ∑ i : Fin L, 4 * (r + 1) * err i :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
        _ = 8 * (r + 1) * ∑ i : Fin L, err i := by rw [← Finset.mul_sum]; ring
        _ = 8 * (r + 1) * #{q : S × T | g q.1 q.2 ≠ p.run q.1 q.2} := by rw [hsum_err]
        _ ≤ #S * #T := herr_nat
    have htot : ∑ i : Fin L, area i ≤ (∑ i ∈ Small, area i) + (∑ i ∈ Bad, area i) := by
      have hunion : ∑ i : Fin L, area i = ∑ i ∈ Small ∪ Bad, area i := by
        congr 1; ext i; simp [hcov i]
      rw [hunion]
      have hadd := Finset.sum_union_inter (s₁ := Small) (s₂ := Bad) (f := area)
      omega
    rw [hsum_area] at htot
    omega
  obtain ⟨i, hi_area, hi_err⟩ := hex_leaf
  let gi : A_leaf i → B_leaf i → Bool := fun x y => g x.val y.val
  have hgi_rank : (communicationMatrix K gi).rank ≤ r := by
    have hsub : communicationMatrix K gi =
        (communicationMatrix K g).submatrix Subtype.val Subtype.val := rfl
    exact hsub ▸ Matrix.rank_submatrix_le _ _ _
  have hgi_err_eq : #{q : A_leaf i × B_leaf i | gi q.1 q.2 ≠ p.leafOutput i} = err i :=
    card_subtype_prod_filter_eq (A_leaf i) (B_leaf i) (fun x y => g x y ≠ p.leafOutput i)
  have hgi_err : 4 * ((communicationMatrix K gi).rank + 1) *
      #{q : A_leaf i × B_leaf i | gi q.1 q.2 ≠ p.leafOutput i} ≤
      Fintype.card (A_leaf i) * Fintype.card (B_leaf i) := by
    rw [hgi_err_eq, Fintype.card_coe, Fintype.card_coe]
    exact (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hgi_rank 1))).trans hi_err
  obtain ⟨A', B', hmono', hA'c, hB'c⟩ :=
    exists_monochromatic_of_almost_monochromatic K gi (p.leafOutput i) hgi_err
  rw [Fintype.card_coe] at hA'c hB'c
  let A_out : Finset X := A'.image fun x => x.val.val
  let B_out : Finset Y := B'.image fun y => y.val.val
  have hinjA : Function.Injective (fun x : A_leaf i => x.val.val) := fun a b h =>
    Subtype.ext (Subtype.ext h)
  have hinjB : Function.Injective (fun y : B_leaf i => y.val.val) := fun a b h =>
    Subtype.ext (Subtype.ext h)
  have hA_sub : A_out ⊆ S := fun x hx => by
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hx; exact x'.val.property
  have hB_sub : B_out ⊆ T := fun y hy => by
    obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hy; exact y'.val.property
  have hA_card : #A_out = #A' := Finset.card_image_of_injective _ hinjA
  have hB_card : #B_out = #B' := Finset.card_image_of_injective _ hinjB
  refine ⟨A_out, B_out, p.leafOutput i, hA_sub, hB_sub, fun x hx y hy => ?_, ?_⟩
  · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact hmono' x' hx' y' hy'
  · rw [hA_card, hB_card]
    have harea_le : area i ≤ #A' * #B' * 4 := by
      calc area i = #(A_leaf i) * #(B_leaf i) := rfl
        _ ≤ (2 * #A') * (2 * #B') := Nat.mul_le_mul hA'c hB'c
        _ = #A' * #B' * 4 := by ring
    calc #S * #T ≤ 2 * L * area i := hi_area
      _ ≤ 2 * 2 ^ (12 * c * k) * (#A' * #B' * 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL_le) harea_le
      _ = #A' * #B' * 2 ^ (12 * c * k + 3) := by rw [pow_add]; ring

/-- **Gavinsky–Lovett deterministic-vs-randomized rank bridge** (after [GavinskyLovett2014]) over
any field `K`: if `PublicCoin.ecomplexityFun (1 / 3) f ≤ c`, then
`D(f) ≤ 2 * ⌈log₂ r⌉ * (12 * c * (⌈log₂(r + 1)⌉ + 3) + ⌈log₂ r⌉ + 5) + 2` for
`r = rank_K (communicationMatrix K f)`. -/
theorem ecomplexityFun_le_of_publicCoin_ecomplexityFun_le (K : Type*) [Field K]
    {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool) {c : ℕ}
    (hpub : PublicCoin.ecomplexityFun (1 / 3) f ≤ (c : ℕ∞)) :
    Protocol.ecomplexityFun f ≤
      ((2 * Nat.clog 2 (communicationMatrix K f).rank *
        (12 * c * (Nat.clog 2 ((communicationMatrix K f).rank + 1) + 3) +
          Nat.clog 2 (communicationMatrix K f).rank + 5) + 2 : ℕ) : ℕ∞) := by
  let Φ : ℕ → ℕ := fun r => 12 * c * (Nat.clog 2 (r + 1) + 3) + 3
  have hΦ : Monotone Φ := fun _ _ h =>
    Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 3)) 3
  have h := ecomplexityFun_le_of_submatrixMonoDensity K f Φ hΦ
    (submatrixMonoDensity_of_publicCoin_ecomplexityFun_le K f hpub)
  refine h.trans_eq ?_
  congr 1
  simp only [Φ]
  ring

/-- **Gavinsky–Lovett public-coin bridge (`ℕ∞` form)** over any field `K`: for every finite
Boolean function `f` of `K`-rank `r`,
`D(f) ≤ 2 ⌈log₂ r⌉ (12 R^{pub}_{1/3}(f) (⌈log₂(r + 1)⌉ + 3) + ⌈log₂ r⌉ + 5) + 2`. -/
theorem ecomplexityFun_le_publicCoin_mul_clog_sq (K : Type*) [Field K]
    {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool) :
    let r := (communicationMatrix K f).rank
    Protocol.ecomplexityFun f ≤
      2 * (Nat.clog 2 r : ℕ∞) *
        (12 * PublicCoin.ecomplexityFun (1 / 3) f * ((Nat.clog 2 (r + 1) + 3 : ℕ) : ℕ∞) +
          ((Nat.clog 2 r + 5 : ℕ) : ℕ∞)) + 2 := by
  dsimp only
  set r := (communicationMatrix K f).rank
  cases h : PublicCoin.ecomplexityFun (1 / 3) f using ENat.recTopCoe with
  | top =>
    by_cases hr : r ≤ 1
    · calc Protocol.ecomplexityFun f ≤ (r + 1 : ℕ∞) := ecomplexityFun_le_rank_add_one K f
        _ ≤ 2 := by exact_mod_cast (show r + 1 ≤ 2 by omega)
        _ ≤ _ := le_add_self
    · have hclog_pos : 0 < Nat.clog 2 r := by
        have hlt : 2 ^ 0 < r := by omega
        exact (Nat.lt_clog_iff_pow_lt one_lt_two).mpr hlt
      have hne1 : (2 : ℕ∞) * (Nat.clog 2 r : ℕ∞) ≠ 0 := by
        have : 0 < 2 * Nat.clog 2 r := by omega
        exact_mod_cast this.ne'
      have hne2 : ((Nat.clog 2 (r + 1) + 3 : ℕ) : ℕ∞) ≠ 0 := by
        exact_mod_cast (show Nat.clog 2 (r + 1) + 3 ≠ 0 by omega)
      have htop : 2 * (Nat.clog 2 r : ℕ∞) *
          (12 * (⊤ : ℕ∞) * ((Nat.clog 2 (r + 1) + 3 : ℕ) : ℕ∞) +
            ((Nat.clog 2 r + 5 : ℕ) : ℕ∞)) + 2 = ⊤ := by
        rw [ENat.mul_top (by decide : (12 : ℕ∞) ≠ 0), ENat.top_mul hne2, top_add,
          ENat.mul_top hne1, top_add]
      rw [htop]
      exact le_top
  | coe c =>
    have hbound := ecomplexityFun_le_of_publicCoin_ecomplexityFun_le K f h.le
    refine hbound.trans_eq ?_
    push_cast
    ring

/-- **Gavinsky–Lovett private-coin bridge (`ℕ∞` form)** over any field `K`: for every finite
Boolean function `f` of `K`-rank `r`,
`D(f) ≤ 2 ⌈log₂ r⌉ (12 R^{priv}_{1/3}(f) (⌈log₂(r + 1)⌉ + 3) + ⌈log₂ r⌉ + 5) + 2`. -/
theorem ecomplexityFun_le_privateCoin_mul_clog_sq (K : Type*) [Field K]
    {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool) :
    let r := (communicationMatrix K f).rank
    Protocol.ecomplexityFun f ≤
      2 * (Nat.clog 2 r : ℕ∞) *
        (12 * PrivateCoin.ecomplexityFun (1 / 3) f * ((Nat.clog 2 (r + 1) + 3 : ℕ) : ℕ∞) +
          ((Nat.clog 2 r + 5 : ℕ) : ℕ∞)) + 2 := by
  dsimp only
  refine (ecomplexityFun_le_publicCoin_mul_clog_sq K f).trans ?_
  have hle : PublicCoin.ecomplexityFun (1 / 3) f ≤ PrivateCoin.ecomplexityFun (1 / 3) f :=
    PublicCoin.ecomplexityFun_le_privateCoin
  gcongr

/-- **Gavinsky–Lovett equivalence**: the Log-Rank Conjecture holds if and only if the Randomized
Log-Rank Conjecture holds (`1 / 3`-error public-coin complexity is `polylog rank`). -/
theorem logRankConjecture_iff_randomizedLogRankConjecture :
    LogRankConjecture ↔ RandomizedLogRankConjecture := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun X Y _ _ f => ?_⟩
    exact (PublicCoin.ecomplexityFun_le_protocol (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans
      (hc X Y f)
  · rintro ⟨c, hc⟩
    refine ⟨120 * c + 14, fun X Y _ _ f => ?_⟩
    set r := (communicationMatrix ℝ f).rank
    set L := Nat.log 2 r + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hpub : PublicCoin.ecomplexityFun (1 / 3) f ≤ ((c * L ^ c : ℕ) : ℕ∞) := hc X Y f
    have hdet := ecomplexityFun_le_of_publicCoin_ecomplexityFun_le ℝ f hpub
    refine hdet.trans ?_
    have hclog_r : Nat.clog 2 r ≤ L := by
      refine Nat.clog_le_of_le_pow ?_
      exact (Nat.lt_pow_succ_log_self one_lt_two r).le
    have hclog_r1 : Nat.clog 2 (r + 1) + 3 ≤ 5 * L := by
      have h1 : Nat.clog 2 (r + 1) ≤ L + 1 := by
        refine Nat.clog_le_of_le_pow ?_
        have hlt := Nat.lt_pow_succ_log_self one_lt_two r
        calc r + 1 ≤ 2 ^ L := hlt
          _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L)
      omega
    have hpow_le : L ^ (c + 2) ≤ L ^ (120 * c + 14) :=
      Nat.pow_le_pow_right hL1 (by omega)
    have hbound : 2 * Nat.clog 2 r *
        (12 * (c * L ^ c) * (Nat.clog 2 (r + 1) + 3) + Nat.clog 2 r + 5) + 2 ≤
        (120 * c + 14) * L ^ (120 * c + 14) := by
      have hinner : 12 * (c * L ^ c) * (Nat.clog 2 (r + 1) + 3) + Nat.clog 2 r + 5 ≤
          (60 * c + 6) * L ^ (c + 1) := by
        have h1 : 12 * (c * L ^ c) * (Nat.clog 2 (r + 1) + 3) ≤ 60 * c * L ^ (c + 1) := by
          calc 12 * (c * L ^ c) * (Nat.clog 2 (r + 1) + 3)
              ≤ 12 * (c * L ^ c) * (5 * L) := Nat.mul_le_mul_left _ hclog_r1
            _ = 60 * c * L ^ (c + 1) := by rw [pow_succ]; ring
        have h2 : Nat.clog 2 r + 5 ≤ 6 * L := by omega
        have hL_pow : L ≤ L ^ (c + 1) := by
          simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ c + 1 by omega)
        calc 12 * (c * L ^ c) * (Nat.clog 2 (r + 1) + 3) + Nat.clog 2 r + 5
            ≤ 60 * c * L ^ (c + 1) + 6 * L := by omega
          _ ≤ 60 * c * L ^ (c + 1) + 6 * L ^ (c + 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left 6 hL_pow) _
          _ = (60 * c + 6) * L ^ (c + 1) := by ring
      have h1_le_pow : 1 ≤ L ^ (c + 2) := Nat.one_le_pow _ _ hL1
      calc 2 * Nat.clog 2 r *
              (12 * (c * L ^ c) * (Nat.clog 2 (r + 1) + 3) + Nat.clog 2 r + 5) + 2
          ≤ 2 * L * ((60 * c + 6) * L ^ (c + 1)) + 2 :=
              Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hclog_r) hinner) 2
        _ = (120 * c + 12) * L ^ (c + 2) + 2 := by rw [pow_succ]; ring
        _ ≤ (120 * c + 14) * L ^ (c + 2) := by nlinarith
        _ ≤ (120 * c + 14) * L ^ (120 * c + 14) := Nat.mul_le_mul_left _ hpow_le
    exact_mod_cast hbound

/-- **Nisan–Wigderson equivalence** ([NisanWigderson1995, Theorem 2]): the Log-Rank Conjecture
holds if and only if every finite Boolean function of real rank `r` contains a monochromatic
rectangle of density at least `2 ^ (-polylog r)`. -/
theorem logRankConjecture_iff_polylogMonochromaticDensity :
    LogRankConjecture ↔ PolylogMonochromaticDensity := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun X Y _ _ f => ?_⟩
    classical
    obtain ⟨p, hp_run, hp_dep⟩ := Protocol.ecomplexityFun_le_iff.mp (hc X Y f)
    rcases isEmpty_or_nonempty X with hX | hX
    · exact ⟨∅, ∅, false, fun x hx => (Finset.notMem_empty x hx).elim, by simp⟩
    rcases isEmpty_or_nonempty Y with hY | hY
    · exact ⟨∅, ∅, false, fun x hx => (Finset.notMem_empty x hx).elim, by simp⟩
    set L := p.leafCount
    have hL_pos : 0 < L := p.leafCount_pos
    have hL_le : L ≤ 2 ^ (c * (Nat.log 2 (communicationMatrix ℝ f).rank + 1) ^ c) :=
      p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by norm_num) hp_dep)
    let A_leaf : Fin L → Finset X := fun i => Finset.univ.filter fun x : X => x ∈ p.leafAlice i
    let B_leaf : Fin L → Finset Y := fun i => Finset.univ.filter fun y : Y => y ∈ p.leafBob i
    have hsum : ∑ i : Fin L, #(A_leaf i) * #(B_leaf i) = Fintype.card X * Fintype.card Y := by
      have h := p.sum_eq_sum_leaves (fun (_ : X) (_ : Y) => (1 : ℕ))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
      simpa only [A_leaf, B_leaf] using h.symm
    have hmax : ∃ i : Fin L, Fintype.card X * Fintype.card Y ≤ L * (#(A_leaf i) * #(B_leaf i)) := by
      by_contra hnone
      push Not at hnone
      have hne : (Finset.univ : Finset (Fin L)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hL_pos⟩⟩
      have hlt : ∑ i : Fin L, L * (#(A_leaf i) * #(B_leaf i)) <
          ∑ _i : Fin L, Fintype.card X * Fintype.card Y :=
        Finset.sum_lt_sum_of_nonempty hne fun i _ => hnone i
      rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨i, hi⟩ := hmax
    refine ⟨A_leaf i, B_leaf i, p.leafOutput i, fun x hx y hy => ?_, ?_⟩
    · rw [← hp_run]
      exact Protocol.run_eq_leafOutput (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    · calc Fintype.card X * Fintype.card Y ≤ L * (#(A_leaf i) * #(B_leaf i)) := hi
        _ = #(A_leaf i) * #(B_leaf i) * L := by ring
        _ ≤ #(A_leaf i) * #(B_leaf i) *
              2 ^ (c * (Nat.log 2 (communicationMatrix ℝ f).rank + 1) ^ c) :=
            Nat.mul_le_mul_left _ hL_le
  · rintro ⟨c, hc⟩
    refine ⟨2 * c + 8, fun X Y _ _ f => ?_⟩
    set r := (communicationMatrix ℝ f).rank
    set L := Nat.log 2 r + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    let Φ : ℕ → ℕ := fun r' => c * (Nat.log 2 r' + 1) ^ c
    have hΦ : Monotone Φ := fun _ _ h =>
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) 1) c)
    have hsub : SubmatrixMonoDensity ℝ f Φ := by
      classical
      intro S T _ _
      obtain ⟨A₀, B₀, b, hmono, hdens⟩ := hc S T (fun (x : S) (y : T) => f x.val y.val)
      rw [Fintype.card_coe, Fintype.card_coe] at hdens
      let A : Finset X := A₀.image Subtype.val
      let B : Finset Y := B₀.image Subtype.val
      refine ⟨A, B, b, fun x hx => by
          obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hx; exact x'.property,
        fun y hy => by
          obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hy; exact y'.property,
        fun x hx y hy => by
          obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
          exact hmono x' hx' y' hy', ?_⟩
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ Subtype.val_injective]
      exact hdens
    have hdet := ecomplexityFun_le_of_submatrixMonoDensity ℝ f Φ hΦ hsub
    refine hdet.trans ?_
    have hclog_r : Nat.clog 2 r ≤ L :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two r).le
    have hbound : 2 * Nat.clog 2 r * (Φ r + Nat.clog 2 r + 2) + 2 ≤
        (2 * c + 8) * L ^ (2 * c + 8) := by
      have hΦ_eq : Φ r = c * L ^ c := rfl
      rw [hΦ_eq]
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · have h1 : Nat.clog 2 r + 2 ≤ 3 * L := by omega
        have h2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL1
        have hpow8 : L ^ 2 ≤ L ^ 8 := Nat.pow_le_pow_right hL1 (by omega)
        calc 2 * Nat.clog 2 r * (0 * L ^ 0 + Nat.clog 2 r + 2) + 2
            ≤ 2 * L * (3 * L) + 2 := by
              have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hclog_r) h1
              simpa only [zero_mul, zero_add] using Nat.add_le_add_right this 2
          _ = 6 * L ^ 2 + 2 := by ring
          _ ≤ 8 * L ^ 2 := by nlinarith
          _ ≤ 8 * L ^ 8 := Nat.mul_le_mul_left 8 hpow8
          _ = (2 * 0 + 8) * L ^ (2 * 0 + 8) := by simp
      · have h1 : Nat.clog 2 r + 2 ≤ 3 * L := by omega
        have hLc : L ≤ L ^ c := by simpa using Nat.pow_le_pow_right hL1 hcpos
        have hinner : c * L ^ c + Nat.clog 2 r + 2 ≤ (c + 3) * L ^ c := by nlinarith
        have h1_pow : 1 ≤ L ^ (c + 1) := Nat.one_le_pow _ _ hL1
        have hpow_le : L ^ (c + 1) ≤ L ^ (2 * c + 8) := Nat.pow_le_pow_right hL1 (by omega)
        have hstep : 2 * Nat.clog 2 r * (c * L ^ c + Nat.clog 2 r + 2) + 2 ≤
            (2 * c + 8) * L ^ (c + 1) := by
          have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hclog_r) hinner
          have heq : 2 * L * ((c + 3) * L ^ c) = (2 * c + 6) * L ^ (c + 1) := by
            rw [pow_succ]; ring
          rw [heq] at hm
          nlinarith
        exact hstep.trans (Nat.mul_le_mul_left _ hpow_le)
    exact_mod_cast hbound

end GavinskyLovett

end Cslib.Communication
