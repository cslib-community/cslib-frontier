/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RepresentationTheory.MatrixFourierConvolution
public import CslibFrontier.Foundations.RepresentationTheory.SchurOrthogonalityFrobeniusReciprocityMackeyAndBrauer
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Tactic.SumRing

/-!
# Finite-group `L²(G)` convolution algebra, adjoint, and Plancherel inner product

This module develops the finite-group `L²(G)` convolution `*`-algebra, iterated convolution powers,
`L²` inner product and adjoint theory, matrix Fourier `*`-homomorphism, Weyl unitarization, general
finite-group Peter–Weyl inversion and Plancherel/Parseval identities, and Plancherel-based Gowers
convolution flattening and centered trilinear mixing, building directly on the zero-`Real`
`Cslib.groupConv`, `Cslib.fourierMat`, `Cslib.frobNormSq`, and `Cslib.MatrixFourier.*` laws from
`CslibFrontier.Foundations.RepresentationTheory.MatrixFourierConvolution`.

1. **Convolution powers and `*`-involution (`convPow`, `convStar`, `convStar_groupConv`,
   `convStar_convPow`):**
   Defines `t`-fold group convolution powers `Cslib.convPow` (with `convPow_zero`, `convPow_succ`,
   `convPow_one`, `convPow_add`, `fourierMat_convPow`, `sum_convPow`, and `convPow_nonneg`). Under
   a `[StarRing K]` involution, `Cslib.convStar f g := star (f g⁻¹)` is an involutive
   conjugate-linear `*`-anti-automorphism of the convolution algebra.
2. **Finite-group `L²(G)` inner product, convolution adjoint, and Young `L¹`-`L²` bound:**
   Defines the counting inner product `Cslib.convInner` and Haar-normalized `Cslib.l2Inner`,
   matches `convInner` with `EuclideanSpace 𝕜 G` (`convInner_eq_inner_euclideanSpace`), proves
   left/right convolution adjointness (`convInner_groupConv_left`, `convInner_groupConv_right`,
   `l2Inner_groupConv_left`, `l2Inner_groupConv_right`, and `LinearMap.adjoint` on
   `groupConvLeftLin`/`groupConvRightLin`), translation invariance, and Young's `L¹`-`L²`
   convolution inequality `sum_norm_groupConv_sq_le`.
3. **Matrix Fourier `*`-homomorphism and Frobenius inner product (`fourierMat_convStar`,
   `frobInner`):**
   For any unitary matrix representation `(ρ g)ᴴ * ρ g = 1`, `fourierMat ρ` maps `convStar f` to
   `(fourierMat ρ f)ᴴ` and pairs with `Cslib.fourierMat_groupConv` to give a unital
   `*`-homomorphism into matrices.
4. **General Peter–Weyl inversion, Plancherel inner product, and Weyl unitarization:**
   Packages unitary Fourier systems in `Cslib.UnitaryFourierSystem`, proving generic Peter–Weyl
   inversion (`UnitaryFourierSystem.peterWeyl_inversion`), Plancherel inner product
   (`UnitaryFourierSystem.plancherel_convInner`, `UnitaryFourierSystem.plancherel_l2Inner`),
   Parseval (`UnitaryFourierSystem.parseval`), and triple-product convolution Plancherel
   (`UnitaryFourierSystem.plancherel_triple_conv`). Using Weyl unitarization
   (`Cslib.unitarizeMatrixRep`) and
   `Cslib.RepresentationTheory.CharactersAndMackey.exists_completeIrrepSystem`, proves
   unconditional finite-group complex Plancherel (`Cslib.exists_unitaryFourierSystem_complex`) as
   well as algebraic `CompleteIrrepSystem` Plancherel (`Cslib.plancherel_of_completeIrrepSystem`).
5. **Gowers convolution flattening and centered trilinear mixing:**
   Proves `Cslib.plancherel_conv_l2_sq_le`, `Cslib.plancherel_conv_l2_sq_le_of_orthSystem`, and
   `Cslib.plancherel_gowers_mixing_centered_sq_of_orthSystem`.

## Main definitions

* `Cslib.convPow` (with `Cslib.convPow_zero`, `Cslib.convPow_succ`, `Cslib.convPow_one`): `t`-fold
  non-Abelian group convolution power (`convPow μ 0 = Pi.single 1 1`,
  `convPow μ (t + 1) = groupConv (convPow μ t) μ`).
* `Cslib.convStar`: convolution algebra adjoint involution `f*(g) = star (f g⁻¹)`.
* `Cslib.convInner`, `Cslib.l2Inner`: counting and Haar-normalized `L²(G)` inner products.
* `Cslib.groupConvLeftLin`, `Cslib.groupConvRightLin`: convolution operators on
  `EuclideanSpace 𝕜 G`.
* `Cslib.frobInner`: Hilbert–Schmidt / Frobenius matrix inner product `(Aᴴ * B).trace`.
* `Cslib.UnitaryFourierSystem`: finite unitary matrix representation family resolving the regular
  character.
* `Cslib.unitarizeMatrixRep`, `Cslib.repToMatrixHom`: Weyl unitarization and basis matrix hom.

## Main results

* `Cslib.convPow_add`, `Cslib.fourierMat_convPow`, `Cslib.sum_convPow`,
  `Cslib.convPow_nonneg`, `Cslib.convStar_groupConv`, `Cslib.convStar_convPow`: iterated
  convolution powers and `*`-algebra laws for group convolution.
* `Cslib.convInner_conj_symm`, `Cslib.convInner_groupConv_left`, `Cslib.convInner_groupConv_right`,
  `Cslib.groupConvLeftLin_mul`, `Cslib.groupConvRightLin_mul`,
  `Cslib.adjoint_groupConvLeftLin`, `Cslib.adjoint_groupConvRightLin`,
  `Cslib.sum_norm_groupConv_sq_le`: `L²(G)` adjointness, regular `*`-representation, and Young
  `L¹`-`L²` convolution bound.
* `Cslib.frobInner_mul_left`, `Cslib.frobInner_mul_right`, `Cslib.sum_norm_mul_sq_le`,
  `Cslib.fourierMat_convStar`: Frobenius adjoint/submultiplicativity and unitary matrix Fourier
  `*`-homomorphism.
* `Cslib.UnitaryFourierSystem.peterWeyl_inversion`,
  `Cslib.UnitaryFourierSystem.plancherel_convInner`,
  `Cslib.UnitaryFourierSystem.parseval`,
  `Cslib.exists_unitaryFourierSystem_complex`,
  `Cslib.plancherel_of_completeIrrepSystem`: general finite-group Peter–Weyl and Plancherel.
* `Cslib.plancherel_conv_l2_sq_le`, `Cslib.plancherel_conv_l2_sq_le_of_orthSystem`,
  `Cslib.plancherel_gowers_mixing_centered_sq_of_orthSystem`: Plancherel-based Gowers convolution
  flattening and sharp centered-variance mixing for quasirandom groups over `ℝ`/`ℂ`.
-/

public section

namespace Cslib

open Matrix Finset
open scoped BigOperators InnerProductSpace

/-! ### Section 1: Convolution powers and `*`-involution -/

/-- `t`-fold non-Abelian group convolution power of `μ : G → K`, with `convPow μ 0 = Pi.single 1 1`
and `convPow μ (t + 1) = groupConv (convPow μ t) μ`. -/
@[expose] def convPow {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (μ : G → K) (t : ℕ) : G → K :=
  Nat.rec (Pi.single 1 1) (fun _ acc => groupConv acc μ) t

/-- Base case of `convPow`: `convPow μ 0 = Pi.single 1 1`. -/
@[simp] theorem convPow_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (μ : G → K) :
    convPow μ 0 = Pi.single 1 1 := rfl

/-- Successor step of `convPow`: `convPow μ (t + 1) = groupConv (convPow μ t) μ`. -/
@[simp] theorem convPow_succ {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (μ : G → K) (t : ℕ) :
    convPow μ (t + 1) = groupConv (convPow μ t) μ := rfl

/-- First convolution power: `convPow μ 1 = μ`. -/
theorem convPow_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (μ : G → K) :
    convPow μ 1 = μ :=
  MatrixFourier.groupConv_delta_one_left μ

/-- Convolution powers add under convolution: `(μ^{*m}) * (μ^{*n}) = μ^{*(m + n)}`. -/
theorem convPow_add {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (μ : G → K) (m n : ℕ) :
    groupConv (convPow μ m) (convPow μ n) = convPow μ (m + n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, convPow_zero, MatrixFourier.groupConv_delta_one_right]
  | succ n ih =>
    rw [← Nat.add_assoc, convPow_succ, convPow_succ, ← MatrixFourier.groupConv_assoc, ih]

/-- The matrix Fourier transform sends `t`-fold group convolution to the `t`-th matrix power. -/
theorem fourierMat_convPow {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} {K : Type*} [CommSemiring K]
    (ρ : G →* Matrix (Fin d) (Fin d) K) (μ : G → K) (t : ℕ) :
    fourierMat ρ (convPow μ t) = fourierMat ρ μ ^ t := by
  induction t with
  | zero => rw [convPow_zero, pow_zero, MatrixFourier.fourierMat_delta_one]
  | succ t ih => rw [convPow_succ, fourierMat_groupConv, ih, pow_succ]

/-- The total mass of `convPow μ t` equals `(∑ x, μ x) ^ t`. -/
theorem sum_convPow {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (μ : G → K) (t : ℕ) :
    (∑ x : G, convPow μ t x) = (∑ x : G, μ x) ^ t := by
  induction t with
  | zero => simp only [convPow_zero, pow_zero, Finset.sum_pi_single', mem_univ, ↓reduceIte]
  | succ t ih => rw [convPow_succ, MatrixFourier.sum_groupConv, ih, pow_succ]

/-- Iterated convolution preserves pointwise nonnegativity. -/
theorem convPow_nonneg {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {μ : G → K} (hμ : ∀ x : G, 0 ≤ μ x) (t : ℕ) (x : G) :
    0 ≤ convPow μ t x := by
  induction t generalizing x with
  | zero =>
    rw [convPow_zero]
    by_cases hx : x = 1
    · subst hx
      simp only [Pi.single_eq_same, zero_le_one]
    · simp only [Pi.single_eq_of_ne hx, le_refl]
  | succ t ih =>
    rw [convPow_succ]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (ih y) (hμ _)

/-- Convolution `*`-adjoint involution `f*(g) = star (f g⁻¹)`. -/
@[expose] def convStar {G : Type*} [Inv G] {K : Type*} [Star K] (f : G → K) (g : G) : K :=
  star (f g⁻¹)

/-- `convStar` is an involution. -/
theorem convStar_convStar {G : Type*} [InvolutiveInv G] {K : Type*} [InvolutiveStar K]
    (f : G → K) :
    convStar (convStar f) = f := by
  funext g
  simp only [convStar, inv_inv, star_star]

/-- `convStar` preserves addition. -/
theorem convStar_add {G : Type*} [Inv G] {K : Type*} [AddMonoid K] [StarAddMonoid K]
    (f h : G → K) :
    convStar (f + h) = convStar f + convStar h := by
  funext g
  simp only [convStar, Pi.add_apply, star_add]

/-- `convStar` is conjugate-homogeneous over a commutative `*`-semiring. -/
theorem convStar_smul {G : Type*} [Inv G] {K : Type*} [CommSemiring K] [StarRing K]
    (c : K) (f : G → K) :
    convStar (c • f) = star c • convStar f := by
  funext g
  simp only [convStar, Pi.smul_apply, smul_eq_mul, star_mul, mul_comm]

/-- `convStar` fixes the identity Dirac mass `Pi.single 1 1`. -/
theorem convStar_single_one {G : Type*} [Group G] [DecidableEq G] {K : Type*} [Semiring K]
    [StarRing K] :
    convStar (Pi.single (1 : G) (1 : K)) = Pi.single 1 1 := by
  funext g
  simp only [convStar, Pi.single_apply, inv_eq_one]
  split_ifs <;> simp only [star_one, star_zero]

/-- `convStar` is a `*`-anti-homomorphism for finite-group convolution:
`(f * h)* = h* * f*`. -/
theorem convStar_groupConv {G : Type*} [Group G] [Fintype G] {K : Type*} [Semiring K]
    [StarRing K] (f h : G → K) :
    convStar (groupConv f h) = groupConv (convStar h) (convStar f) := by
  funext x
  simp only [convStar, groupConv, star_sum, star_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun y => ?_
  simp only [Equiv.coe_mulLeft, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, inv_inv]

/-- `convStar` commutes with convolution powers: `(μ^{*t})* = (μ*)^{*t}`. -/
theorem convStar_convPow {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] [StarRing K] (μ : G → K) (t : ℕ) :
    convStar (convPow μ t) = convPow (convStar μ) t := by
  induction t with
  | zero => exact convStar_single_one
  | succ t ih =>
    calc convStar (convPow μ (t + 1))
        = groupConv (convStar μ) (convPow (convStar μ) t) := by
            rw [convPow_succ, convStar_groupConv, ih]
      _ = groupConv (convPow (convStar μ) 1) (convPow (convStar μ) t) := by rw [convPow_one]
      _ = convPow (convStar μ) (t + 1) := by rw [convPow_add, Nat.add_comm]

/-! ### Section 2: `L²(G)` inner product, convolution adjoint, and Young `L¹`-`L²` bound -/

/-- Unnormalized counting inner product `∑ g : G, star (f g) * h g` (conjugate-linear in `f`,
linear in `h`). -/
@[expose] def convInner {G : Type*} [Fintype G] {K : Type*} [Semiring K] [Star K]
    (f h : G → K) : K :=
  ∑ g : G, star (f g) * h g

/-- Conjugate symmetry of `convInner`: `star ⟨f, h⟩ = ⟨h, f⟩`. -/
theorem convInner_conj_symm {G : Type*} [Fintype G] {K : Type*} [Semiring K] [StarRing K]
    (f h : G → K) :
    star (convInner f h) = convInner h f := by
  simp only [convInner, star_sum, star_mul, star_star]

/-- Haar-normalized `L²(G)` inner product `|G|⁻¹ ∑ g : G, star (f g) * h g`. -/
@[expose] noncomputable def l2Inner {G : Type*} [Fintype G] {K : Type*} [Field K] [Star K]
    (f h : G → K) : K :=
  (Fintype.card G : K)⁻¹ * convInner f h

/-- Counting inner product agrees with `EuclideanSpace 𝕜 G` inner product. -/
theorem convInner_eq_inner_euclideanSpace {G 𝕜 : Type*} [Fintype G] [RCLike 𝕜]
    (f h : G → 𝕜) :
    convInner f h = ⟪WithLp.toLp 2 f, WithLp.toLp 2 h⟫_𝕜 := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [convInner, dotProduct]
  refine Finset.sum_congr rfl fun g _ => mul_comm _ _

/-- Haar-normalized `l2Inner` agrees with `|G|⁻¹ * ⟪toLp 2 f, toLp 2 h⟫`. -/
theorem l2Inner_eq_card_inv_inner {G 𝕜 : Type*} [Fintype G] [RCLike 𝕜]
    (f h : G → 𝕜) :
    l2Inner f h = (Fintype.card G : 𝕜)⁻¹ * ⟪WithLp.toLp 2 f, WithLp.toLp 2 h⟫_𝕜 := by
  rw [l2Inner, convInner_eq_inner_euclideanSpace]

/-- **Left-convolution adjoint (`convInner`):** `⟨f * h, k⟩ = ⟨h, f* * k⟩`. -/
theorem convInner_groupConv_left {G : Type*} [Group G] [Fintype G]
    {K : Type*} [CommSemiring K] [StarRing K] (f h k : G → K) :
    convInner (groupConv f h) k = convInner h (groupConv (convStar f) k) := by
  simp only [convInner, groupConv, convStar, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : (∑ y : G, ∑ x : G, star (h (y⁻¹ * x)) * star (f y) * k x) =
      ∑ y : G, ∑ u : G, star (h u) * star (f y) * k (y * u) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun x => ?_
    simp only [Equiv.coe_mulLeft, mul_inv_cancel_left]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun y => ?_
  simp only [Equiv.inv_apply, inv_inv]
  ring

/-- **Right-convolution adjoint (`convInner`):** `⟨f * h, k⟩ = ⟨f, k * h*⟩`. -/
theorem convInner_groupConv_right {G : Type*} [Group G] [Fintype G]
    {K : Type*} [CommSemiring K] [StarRing K] (f h k : G → K) :
    convInner (groupConv f h) k = convInner f (groupConv k (convStar h)) := by
  sum_ring [convInner, groupConv, convStar, star_sum, star_mul, _root_.mul_inv_rev, inv_inv]

private theorem convInner_groupConv_eq_triple {G 𝕜 : Type*} [Group G] [Fintype G]
    [CommSemiring 𝕜] [StarRing 𝕜] (f g h : G → 𝕜) :
    convInner (groupConv f g) h = ∑ x : G, ∑ y : G, star (f x) * star (g y) * h (x * y) := by
  simp only [convInner, groupConv, star_sum, star_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ =>
    (Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun y => ?_).symm
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_comm (star (f x))]

/-- **Left-convolution adjoint (`l2Inner`):** `⟨f * h, k⟩_{L²} = ⟨h, f* * k⟩_{L²}`. -/
theorem l2Inner_groupConv_left {G : Type*} [Group G] [Fintype G]
    {K : Type*} [Field K] [StarRing K] (f h k : G → K) :
    l2Inner (groupConv f h) k = l2Inner h (groupConv (convStar f) k) := by
  simp only [l2Inner, convInner_groupConv_left]

/-- **Right-convolution adjoint (`l2Inner`):** `⟨f * h, k⟩_{L²} = ⟨f, k * h*⟩_{L²}`. -/
theorem l2Inner_groupConv_right {G : Type*} [Group G] [Fintype G]
    {K : Type*} [Field K] [StarRing K] (f h k : G → K) :
    l2Inner (groupConv f h) k = l2Inner f (groupConv k (convStar h)) := by
  simp only [l2Inner, convInner_groupConv_right]

/-- Left convolution operator `x ↦ f * x` on `EuclideanSpace 𝕜 G`. -/
@[expose] noncomputable def groupConvLeftLin {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜]
    (f : G → 𝕜) : EuclideanSpace 𝕜 G →ₗ[𝕜] EuclideanSpace 𝕜 G where
  toFun x := WithLp.toLp 2 (groupConv f x.ofLp)
  map_add' x y := by
    ext g
    exact congrFun (MatrixFourier.groupConv_add_right f x.ofLp y.ofLp) g
  map_smul' c x := by
    ext g
    exact congrFun (MatrixFourier.groupConv_smul_right c f x.ofLp) g

/-- Right convolution operator `x ↦ x * h` on `EuclideanSpace 𝕜 G`. -/
@[expose] noncomputable def groupConvRightLin {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜]
    (h : G → 𝕜) : EuclideanSpace 𝕜 G →ₗ[𝕜] EuclideanSpace 𝕜 G where
  toFun x := WithLp.toLp 2 (groupConv x.ofLp h)
  map_add' x y := by
    ext g
    exact congrFun (MatrixFourier.groupConv_add_left x.ofLp y.ofLp h) g
  map_smul' c x := by
    ext g
    exact congrFun (MatrixFourier.groupConv_smul_left c x.ofLp h) g

/-- Left convolution defines an algebra homomorphism `L²(G) → End(L²(G))`. -/
theorem groupConvLeftLin_mul {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜] (f h : G → 𝕜) :
    groupConvLeftLin (groupConv f h) = (groupConvLeftLin f).comp (groupConvLeftLin h) := by
  ext x g
  exact congrFun (MatrixFourier.groupConv_assoc f h x.ofLp) g

/-- Right convolution defines an algebra anti-homomorphism `L²(G) → End(L²(G))`. -/
theorem groupConvRightLin_mul {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜] (f h : G → 𝕜) :
    groupConvRightLin (groupConv f h) = (groupConvRightLin h).comp (groupConvRightLin f) := by
  ext x g
  exact congrFun (MatrixFourier.groupConv_assoc x.ofLp f h).symm g

private theorem eq_adjoint_of_convInner {G 𝕜 : Type*} [Fintype G] [RCLike 𝕜]
    (T S : EuclideanSpace 𝕜 G →ₗ[𝕜] EuclideanSpace 𝕜 G)
    (h : ∀ x y : EuclideanSpace 𝕜 G,
      convInner (T y).ofLp x.ofLp = convInner y.ofLp (S x).ofLp) :
    LinearMap.adjoint T = S := by
  refine LinearMap.ext fun x => ext_inner_left 𝕜 fun y => ?_
  rw [LinearMap.adjoint_inner_right]
  have h1 := convInner_eq_inner_euclideanSpace (T y).ofLp x.ofLp
  have h2 := convInner_eq_inner_euclideanSpace y.ofLp (S x).ofLp
  change ⟪WithLp.toLp 2 (T y).ofLp, WithLp.toLp 2 x.ofLp⟫_𝕜 =
    ⟪WithLp.toLp 2 y.ofLp, WithLp.toLp 2 (S x).ofLp⟫_𝕜
  rw [← h1, ← h2]
  exact h x y

/-- Adjoint of left convolution `f * ·` on `EuclideanSpace 𝕜 G` is `(convStar f) * ·`. -/
theorem adjoint_groupConvLeftLin {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜]
    (f : G → 𝕜) :
    LinearMap.adjoint (groupConvLeftLin f) = groupConvLeftLin (convStar f) :=
  eq_adjoint_of_convInner _ _ fun x y => convInner_groupConv_left f y.ofLp x.ofLp

/-- Adjoint of right convolution `· * h` on `EuclideanSpace 𝕜 G` is `· * (convStar h)`. -/
theorem adjoint_groupConvRightLin {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜]
    (h : G → 𝕜) :
    LinearMap.adjoint (groupConvRightLin h) = groupConvRightLin (convStar h) :=
  eq_adjoint_of_convInner _ _ fun x y => convInner_groupConv_right y.ofLp h x.ofLp

/-- Self-adjoint kernels (`convStar f = f`) induce symmetric left-convolution operators. -/
theorem isSymmetric_groupConvLeftLin_of_convStar {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜]
    {f : G → 𝕜} (hf : convStar f = f) :
    (groupConvLeftLin f).IsSymmetric := by
  intro x y
  rw [← LinearMap.adjoint_inner_left, adjoint_groupConvLeftLin, hf]

/-- Left translation preserves `convInner`. -/
theorem convInner_mulLeft {G : Type*} [Group G] [Fintype G] {K : Type*} [Semiring K] [Star K]
    (g : G) (f h : G → K) :
    convInner (fun x => f (g * x)) (fun x => h (g * x)) = convInner f h :=
  Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl

/-- Right translation preserves `convInner`. -/
theorem convInner_mulRight {G : Type*} [Group G] [Fintype G] {K : Type*} [Semiring K] [Star K]
    (g : G) (f h : G → K) :
    convInner (fun x => f (x * g)) (fun x => h (x * g)) = convInner f h :=
  Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl

/-- **Young's `L¹`-`L²` convolution inequality** over any `RCLike` scalar field (`ℝ` or `ℂ`):
`∑ x, ‖(f * h) x‖² ≤ (∑ y, ‖f y‖)² * ∑ z, ‖h z‖²`. -/
theorem sum_norm_groupConv_sq_le {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜]
    (f h : G → 𝕜) :
    ∑ x : G, ‖groupConv f h x‖ ^ 2 ≤
      (∑ y : G, ‖f y‖) ^ 2 * ∑ z : G, ‖h z‖ ^ 2 := by
  have hpt : ∀ x : G, ‖groupConv f h x‖ ^ 2 ≤
      (∑ y : G, ‖f y‖) * ∑ y : G, ‖f y‖ * ‖h (y⁻¹ * x)‖ ^ 2 := by
    intro x
    have htri : ‖groupConv f h x‖ ≤
        ∑ y : G, Real.sqrt ‖f y‖ * (Real.sqrt ‖f y‖ * ‖h (y⁻¹ * x)‖) := by
      calc ‖groupConv f h x‖
          ≤ ∑ y : G, ‖f y * h (y⁻¹ * x)‖ := norm_sum_le _ _
        _ = ∑ y : G, ‖f y‖ * ‖h (y⁻¹ * x)‖ :=
            Finset.sum_congr rfl fun y _ => norm_mul _ _
        _ = ∑ y : G, Real.sqrt ‖f y‖ * (Real.sqrt ‖f y‖ * ‖h (y⁻¹ * x)‖) :=
            Finset.sum_congr rfl fun y _ => by
              rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hsq1 : ‖groupConv f h x‖ ^ 2 ≤
        (∑ y : G, Real.sqrt ‖f y‖ * (Real.sqrt ‖f y‖ * ‖h (y⁻¹ * x)‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
      (fun y => Real.sqrt ‖f y‖) (fun y => Real.sqrt ‖f y‖ * ‖h (y⁻¹ * x)‖)
    have ha : (∑ y : G, Real.sqrt ‖f y‖ ^ 2) = ∑ y : G, ‖f y‖ :=
      Finset.sum_congr rfl fun y _ => Real.sq_sqrt (norm_nonneg _)
    have hb : (∑ y : G, (Real.sqrt ‖f y‖ * ‖h (y⁻¹ * x)‖) ^ 2) =
        ∑ y : G, ‖f y‖ * ‖h (y⁻¹ * x)‖ ^ 2 :=
      Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    rw [ha, hb] at hcs
    exact hsq1.trans hcs
  calc ∑ x : G, ‖groupConv f h x‖ ^ 2
      ≤ ∑ x : G, (∑ y : G, ‖f y‖) * ∑ y : G, ‖f y‖ * ‖h (y⁻¹ * x)‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => hpt x
    _ = (∑ y : G, ‖f y‖) * ∑ y : G, ‖f y‖ * ∑ x : G, ‖h (y⁻¹ * x)‖ ^ 2 := by
          sum_ring
    _ = (∑ y : G, ‖f y‖) * ∑ y : G, ‖f y‖ * ∑ z : G, ‖h z‖ ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          congr 1
          exact Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun _ => rfl
    _ = (∑ y : G, ‖f y‖) ^ 2 * ∑ z : G, ‖h z‖ ^ 2 := by
          rw [← Finset.sum_mul, sq, mul_assoc]

/-! ### Section 3: Matrix Fourier `*`-homomorphism and Frobenius inner product -/

/-- Hilbert–Schmidt / Frobenius matrix inner product `⟨A, B⟩_F = (Aᴴ * B).trace`. -/
@[expose] def frobInner {d : ℕ} {K : Type*} [Semiring K] [Star K]
    (A B : Matrix (Fin d) (Fin d) K) : K :=
  (Aᴴ * B).trace

/-- Entrywise expansion of `frobInner`. -/
theorem frobInner_eq_sum {d : ℕ} {K : Type*} [Semiring K] [Star K]
    (A B : Matrix (Fin d) (Fin d) K) :
    frobInner A B = ∑ i : Fin d, ∑ j : Fin d, star (A i j) * B i j := by
  simp only [frobInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

/-- Over `ℝ`, `frobInner A A` agrees with `Cslib.frobNormSq A`. -/
theorem frobInner_self_eq_frobNormSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A A = frobNormSq A := by
  rw [frobInner_eq_sum]
  simp only [frobNormSq, star_trivial]

/-- Over any `RCLike` scalar field, `RCLike.re (frobInner A A) = ∑ i, ∑ j, ‖A i j‖²`. -/
theorem re_frobInner_self {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin d) (Fin d) 𝕜) :
    RCLike.re (frobInner A A) = ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
  rw [frobInner_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Left-multiplication adjoint for Frobenius inner product: `⟨A * B, C⟩_F = ⟨B, Aᴴ * C⟩_F`. -/
theorem frobInner_mul_left {d : ℕ} {K : Type*} [Semiring K] [StarRing K]
    (A B C : Matrix (Fin d) (Fin d) K) :
    frobInner (A * B) C = frobInner B (Aᴴ * C) := by
  simp only [frobInner, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Right-multiplication adjoint for Frobenius inner product: `⟨A * B, C⟩_F = ⟨A, C * Bᴴ⟩_F`. -/
theorem frobInner_mul_right {d : ℕ} {K : Type*} [CommSemiring K] [StarRing K]
    (A B C : Matrix (Fin d) (Fin d) K) :
    frobInner (A * B) C = frobInner A (C * Bᴴ) := by
  simp only [frobInner, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Bᴴ, Matrix.mul_assoc]

/-- **Frobenius submultiplicativity over any `RCLike` scalar field (`ℝ` or `ℂ`):**
`∑ i j, ‖(A * B) i j‖² ≤ (∑ i j, ‖A i j‖²) * (∑ i j, ‖B i j‖²)`. -/
theorem sum_norm_mul_sq_le {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix (Fin d) (Fin d) 𝕜) :
    ∑ i : Fin d, ∑ j : Fin d, ‖(A * B) i j‖ ^ 2 ≤
      (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) * (∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2) := by
  have hpt : ∀ i j : Fin d, ‖(A * B) i j‖ ^ 2 ≤
      (∑ k : Fin d, ‖A i k‖ ^ 2) * (∑ k : Fin d, ‖B k j‖ ^ 2) := fun i j => by
    have htri : ‖(A * B) i j‖ ≤ ∑ k : Fin d, ‖A i k‖ * ‖B k j‖ := by
      calc ‖(A * B) i j‖
          ≤ ∑ k : Fin d, ‖A i k * B k j‖ := by rw [Matrix.mul_apply]; exact norm_sum_le _ _
        _ = ∑ k : Fin d, ‖A i k‖ * ‖B k j‖ := Finset.sum_congr rfl fun k _ => norm_mul _ _
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖A i k‖) (fun k => ‖B k j‖))
  calc ∑ i : Fin d, ∑ j : Fin d, ‖(A * B) i j‖ ^ 2
      ≤ ∑ i : Fin d, ∑ j : Fin d,
          (∑ k : Fin d, ‖A i k‖ ^ 2) * (∑ k : Fin d, ‖B k j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) * (∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2) := by
        sum_ring

/-- For a unitary matrix representation `ρ`, `(ρ g)ᴴ = ρ g⁻¹`. -/
theorem conjTranspose_eq_inv_of_unitary {G : Type*} [Group G] {d : ℕ} {K : Type*}
    [Ring K] [StarRing K] (ρ : G →* Matrix (Fin d) (Fin d) K)
    (hρ : ∀ x : G, (ρ x)ᴴ * ρ x = 1) (g : G) :
    (ρ g)ᴴ = ρ g⁻¹ := by
  calc (ρ g)ᴴ = (ρ g)ᴴ * 1 := (Matrix.mul_one _).symm
    _ = (ρ g)ᴴ * (ρ g * ρ g⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one]
    _ = ((ρ g)ᴴ * ρ g) * ρ g⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = ρ g⁻¹ := by rw [hρ g, Matrix.one_mul]

/-- **Fourier `*`-homomorphism theorem:** for any unitary matrix representation `ρ`,
`fourierMat ρ (convStar f) = (fourierMat ρ f)ᴴ`. -/
theorem fourierMat_convStar {G : Type*} [Group G] [Fintype G] {d : ℕ} {K : Type*}
    [CommRing K] [StarRing K] (ρ : G →* Matrix (Fin d) (Fin d) K)
    (hρ : ∀ x : G, (ρ x)ᴴ * ρ x = 1) (f : G → K) :
    fourierMat ρ (convStar f) = (fourierMat ρ f)ᴴ :=
  MatrixFourier.fourierMat_starRev_conjTranspose ρ
    (fun g => (conjTranspose_eq_inv_of_unitary ρ hρ g).symm) f

/-! ### Section 4: Generic Peter–Weyl inversion, Plancherel inner product, and Weyl unitarization -/

/-- A finite family of unitary matrix representations resolving the regular character of `G` with
weights `weight : ι → 𝕜`. -/
structure UnitaryFourierSystem (G 𝕜 : Type*) [Group G] [Fintype G] [CommRing 𝕜] [StarRing 𝕜]
    (ι : Type*) [Fintype ι] (d : ι → ℕ) where
  /-- Matrix representations indexed by `ι`. -/
  rep : ∀ i : ι, G →* Matrix (Fin (d i)) (Fin (d i)) 𝕜
  /-- Plancherel weights (for split irreps over `ℂ`, `weight i = d i`). -/
  weight : ι → 𝕜
  /-- Each representation takes unitary (or orthogonal over `ℝ`) values. -/
  unitary : ∀ (i : ι) (g : G), (rep i g)ᴴ * rep i g = 1
  /-- Weighted character sum at `1` equals `|G|`. -/
  regularChar_one : (∑ i : ι, weight i * (rep i 1).trace) = (Fintype.card G : 𝕜)
  /-- Weighted character sum vanishes away from `1`. -/
  regularChar_ne_one : ∀ g : G, g ≠ 1 → (∑ i : ι, weight i * (rep i g).trace) = 0

namespace UnitaryFourierSystem

private theorem regularChar_ite {G 𝕜 : Type*} [Group G] [Fintype G] [DecidableEq G]
    [CommRing 𝕜] [StarRing 𝕜] {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (S : UnitaryFourierSystem G 𝕜 ι d) (g : G) :
    (∑ i : ι, S.weight i * (S.rep i g).trace) = if g = 1 then (Fintype.card G : 𝕜) else 0 := by
  by_cases hg : g = 1
  · subst hg
    simp only [↓reduceIte, S.regularChar_one]
  · simp only [hg, ↓reduceIte, S.regularChar_ne_one g hg]

private theorem trace_fourierMat_mul_conjTranspose {G 𝕜 : Type*} [Group G] [Fintype G]
    [CommRing 𝕜] [StarRing 𝕜] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) 𝕜)
    (hρ : ∀ x : G, (ρ x)ᴴ * ρ x = 1) (f : G → 𝕜) (g : G) :
    (fourierMat ρ f * (ρ g)ᴴ).trace = ∑ x : G, f x * (ρ (x * g⁻¹)).trace := by
  rw [conjTranspose_eq_inv_of_unitary ρ hρ g]
  simp only [fourierMat, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, ← map_mul]

/-- **Generic Peter–Weyl inversion** for any `UnitaryFourierSystem`:
`|G| * f g = ∑ i, w_i * tr(f̂(ρ_i) * ρ_i(g)ᴴ)`. -/
theorem peterWeyl_inversion {G 𝕜 : Type*} [Group G] [Fintype G] [CommRing 𝕜] [StarRing 𝕜]
    {ι : Type*} [Fintype ι] {d : ι → ℕ} (S : UnitaryFourierSystem G 𝕜 ι d)
    (f : G → 𝕜) (g : G) :
    (Fintype.card G : 𝕜) * f g =
      ∑ i : ι, S.weight i * (fourierMat (S.rep i) f * (S.rep i g)ᴴ).trace := by
  classical
  have h1 : ∀ i : ι, S.weight i * (fourierMat (S.rep i) f * (S.rep i g)ᴴ).trace =
      ∑ x : G, S.weight i * (f x * (S.rep i (x * g⁻¹)).trace) := fun i => by
    rw [trace_fourierMat_mul_conjTranspose (S.rep i) (S.unitary i) f g, Finset.mul_sum]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : G, (∑ i : ι, S.weight i * (f x * (S.rep i (x * g⁻¹)).trace)) =
      if x = g then (Fintype.card G : 𝕜) * f g else 0 := fun x => by
    have hfac : (∑ i : ι, S.weight i * (f x * (S.rep i (x * g⁻¹)).trace)) =
        f x * ∑ i : ι, S.weight i * (S.rep i (x * g⁻¹)).trace := by
      sum_ring
    rw [hfac, S.regularChar_ite (x * g⁻¹)]
    by_cases hxg : x = g
    · subst hxg
      simp only [mul_inv_cancel, ↓reduceIte, mul_comm]
    · have hne : x * g⁻¹ ≠ 1 := fun h => hxg (mul_inv_eq_one.mp h)
      simp only [hne, hxg, ↓reduceIte, mul_zero]
  simp_rw [h2]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Generic Plancherel inner product** (`convInner`) for any `UnitaryFourierSystem`:
`|G| * ∑ g, star (f g) * h g = ∑ i, w_i * tr(f̂(ρ_i)ᴴ * ĥ(ρ_i))`. -/
theorem plancherel_convInner {G 𝕜 : Type*} [Group G] [Fintype G] [CommRing 𝕜] [StarRing 𝕜]
    {ι : Type*} [Fintype ι] {d : ι → ℕ} (S : UnitaryFourierSystem G 𝕜 ι d)
    (f h : G → 𝕜) :
    (Fintype.card G : 𝕜) * convInner f h =
      ∑ i : ι, S.weight i * frobInner (fourierMat (S.rep i) f) (fourierMat (S.rep i) h) := by
  classical
  have hterm : ∀ i : ι, S.weight i *
      frobInner (fourierMat (S.rep i) f) (fourierMat (S.rep i) h) =
      ∑ x : G, ∑ y : G, S.weight i * (star (f x) * h y * (S.rep i (x⁻¹ * y)).trace) := by
    intro i
    simp only [frobInner, fourierMat, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
    rw [Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      conjTranspose_eq_inv_of_unitary (S.rep i) (S.unitary i), ← map_mul]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hxy : ∀ x : G,
      (∑ i : ι, ∑ y : G, S.weight i * (star (f x) * h y * (S.rep i (x⁻¹ * y)).trace)) =
      (Fintype.card G : 𝕜) * (star (f x) * h x) := fun x => by
    rw [Finset.sum_comm]
    have hy : ∀ y : G, (∑ i : ι, S.weight i * (star (f x) * h y * (S.rep i (x⁻¹ * y)).trace)) =
        if y = x then (Fintype.card G : 𝕜) * (star (f x) * h x) else 0 := fun y => by
      have hfac : (∑ i : ι, S.weight i * (star (f x) * h y * (S.rep i (x⁻¹ * y)).trace)) =
          star (f x) * h y * ∑ i : ι, S.weight i * (S.rep i (x⁻¹ * y)).trace := by
        sum_ring
      rw [hfac, S.regularChar_ite (x⁻¹ * y)]
      by_cases hyx : y = x
      · subst hyx
        simp only [inv_mul_cancel, ↓reduceIte, mul_comm]
      · have hne : x⁻¹ * y ≠ 1 := fun he => hyx (inv_mul_eq_one.mp he).symm
        simp only [hne, hyx, ↓reduceIte, mul_zero]
    simp_rw [hy]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hxy, convInner, Finset.mul_sum]

/-- **Generic Plancherel inner product** (`l2Inner`) over a `*`-field with `(|G| : 𝕜) ≠ 0`. -/
theorem plancherel_l2Inner {G 𝕜 : Type*} [Group G] [Fintype G] [Field 𝕜] [StarRing 𝕜]
    (hcard : (Fintype.card G : 𝕜) ≠ 0) {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (S : UnitaryFourierSystem G 𝕜 ι d) (f h : G → 𝕜) :
    l2Inner f h = (Fintype.card G : 𝕜)⁻¹ ^ 2 *
      ∑ i : ι, S.weight i * frobInner (fourierMat (S.rep i) f) (fourierMat (S.rep i) h) := by
  rw [l2Inner, ← S.plancherel_convInner f h, sq, mul_assoc, inv_mul_cancel_left₀ hcard]

/-- **Generic Parseval identity** over any `RCLike` scalar field (`ℝ` or `ℂ`). -/
theorem parseval {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜]
    {ι : Type*} [Fintype ι] {d : ι → ℕ} (S : UnitaryFourierSystem G 𝕜 ι d)
    (hw : ∀ i : ι, (RCLike.re (S.weight i) : 𝕜) = S.weight i) (f : G → 𝕜) :
    (Fintype.card G : ℝ) * ∑ g : G, ‖f g‖ ^ 2 =
      ∑ i : ι, RCLike.re (S.weight i) *
        ∑ a : Fin (d i), ∑ b : Fin (d i), ‖fourierMat (S.rep i) f a b‖ ^ 2 := by
  have h := congrArg RCLike.re (S.plancherel_convInner f f)
  have hlhs : RCLike.re ((Fintype.card G : 𝕜) * convInner f f) =
      (Fintype.card G : ℝ) * ∑ g : G, ‖f g‖ ^ 2 := by
    have hnat : (Fintype.card G : 𝕜) = ((Fintype.card G : ℝ) : 𝕜) := by
      simp only [RCLike.ofReal_natCast]
    rw [hnat, RCLike.re_ofReal_mul]
    congr 1
    simp only [convInner, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hrhs : RCLike.re (∑ i : ι, S.weight i *
      frobInner (fourierMat (S.rep i) f) (fourierMat (S.rep i) f)) =
      ∑ i : ι, RCLike.re (S.weight i) *
        ∑ a : Fin (d i), ∑ b : Fin (d i), ‖fourierMat (S.rep i) f a b‖ ^ 2 := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← hw i]
    rw [RCLike.re_ofReal_mul, re_frobInner_self]
  rw [hlhs, hrhs] at h
  exact h

/-- **Generic real Parseval identity** expressed directly with `Cslib.frobNormSq`. -/
theorem parseval_real {G : Type*} [Group G] [Fintype G] {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (S : UnitaryFourierSystem G ℝ ι d) (f : G → ℝ) :
    (Fintype.card G : ℝ) * ∑ g : G, f g ^ 2 =
      ∑ i : ι, S.weight i * frobNormSq (fourierMat (S.rep i) f) := by
  have h := S.plancherel_convInner f f
  simp only [convInner, star_trivial, ← sq, frobInner_self_eq_frobNormSq] at h
  exact h

/-- **Plancherel triple-convolution formula** for non-Abelian group mixing:
`|G| * ∑ x y, star (f x) * star (g y) * h (x * y) = ∑ i, w_i * ⟨f̂(ρ_i) * ĝ(ρ_i), ĥ(ρ_i)⟩_F`. -/
theorem plancherel_triple_conv {G 𝕜 : Type*} [Group G] [Fintype G] [CommRing 𝕜] [StarRing 𝕜]
    {ι : Type*} [Fintype ι] {d : ι → ℕ} (S : UnitaryFourierSystem G 𝕜 ι d)
    (f g h : G → 𝕜) :
    (Fintype.card G : 𝕜) * ∑ x : G, ∑ y : G, star (f x) * star (g y) * h (x * y) =
      ∑ i : ι, S.weight i *
        frobInner (fourierMat (S.rep i) f * fourierMat (S.rep i) g) (fourierMat (S.rep i) h) := by
  rw [← convInner_groupConv_eq_triple, S.plancherel_convInner (groupConv f g) h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fourierMat_groupConv]

end UnitaryFourierSystem

/-! ### Section 4b: Weyl unitarization and unconditional complex Plancherel -/

section WeylUnitarization

open scoped ComplexOrder

private theorem gramAvg_posDef {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) 𝕜) :
    (∑ g : G, (ρ g)ᴴ * ρ g).PosDef := by
  classical
  have hsplit : (∑ g : G, (ρ g)ᴴ * ρ g) =
      1 + ∑ g ∈ Finset.univ.erase (1 : G), (ρ g)ᴴ * ρ g := by
    rw [← Finset.add_sum_erase Finset.univ (fun g => (ρ g)ᴴ * ρ g) (Finset.mem_univ (1 : G)),
      map_one, Matrix.conjTranspose_one, Matrix.one_mul]
  rw [hsplit]
  exact Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_sum _ fun g _ => Matrix.posSemidef_conjTranspose_mul_self (ρ g))

private theorem gramAvg_conj {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) 𝕜) (g : G) :
    (ρ g)ᴴ * (∑ x : G, (ρ x)ᴴ * ρ x) * ρ g = ∑ x : G, (ρ x)ᴴ * ρ x := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun x => ?_
  simp only [Equiv.coe_mulRight, map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private noncomputable def gramSqrt {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) 𝕜) : Matrix (Fin d) (Fin d) 𝕜 :=
  let hH := (gramAvg_posDef ρ).isHermitian
  let U : Matrix (Fin d) (Fin d) 𝕜 := Matrix.IsHermitian.eigenvectorUnitary hH
  U * Matrix.diagonal (fun i => (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i) : 𝕜)) * Uᴴ

private noncomputable def gramInvSqrt {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) 𝕜) : Matrix (Fin d) (Fin d) 𝕜 :=
  let hH := (gramAvg_posDef ρ).isHermitian
  let U : Matrix (Fin d) (Fin d) 𝕜 := Matrix.IsHermitian.eigenvectorUnitary hH
  U * Matrix.diagonal (fun i => ((Real.sqrt (Matrix.IsHermitian.eigenvalues hH i))⁻¹ : 𝕜)) * Uᴴ

private theorem unitary_diag_mul {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) 𝕜) (a b : Fin d → 𝕜) :
    ((U : Matrix (Fin d) (Fin d) 𝕜) * Matrix.diagonal a * (U : Matrix (Fin d) (Fin d) 𝕜)ᴴ) *
      ((U : Matrix (Fin d) (Fin d) 𝕜) * Matrix.diagonal b * (U : Matrix (Fin d) (Fin d) 𝕜)ᴴ) =
      (U : Matrix (Fin d) (Fin d) 𝕜) * Matrix.diagonal (fun i => a i * b i) *
        (U : Matrix (Fin d) (Fin d) 𝕜)ᴴ := by
  have hUU : (U : Matrix (Fin d) (Fin d) 𝕜)ᴴ * (U : Matrix (Fin d) (Fin d) 𝕜) = 1 :=
    Unitary.coe_star_mul_self U
  calc ((U : Matrix (Fin d) (Fin d) 𝕜) * Matrix.diagonal a * (U : Matrix (Fin d) (Fin d) 𝕜)ᴴ) *
        ((U : Matrix (Fin d) (Fin d) 𝕜) * Matrix.diagonal b * (U : Matrix (Fin d) (Fin d) 𝕜)ᴴ)
      = (U : Matrix (Fin d) (Fin d) 𝕜) *
          (Matrix.diagonal a * ((U : Matrix (Fin d) (Fin d) 𝕜)ᴴ * (U : Matrix (Fin d) (Fin d) 𝕜)) *
            Matrix.diagonal b) * (U : Matrix (Fin d) (Fin d) 𝕜)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = (U : Matrix (Fin d) (Fin d) 𝕜) * (Matrix.diagonal a * Matrix.diagonal b) *
          (U : Matrix (Fin d) (Fin d) 𝕜)ᴴ := by rw [hUU, Matrix.mul_one]
    _ = (U : Matrix (Fin d) (Fin d) 𝕜) * Matrix.diagonal (fun i => a i * b i) *
          (U : Matrix (Fin d) (Fin d) 𝕜)ᴴ := by rw [Matrix.diagonal_mul_diagonal]

private theorem gramSqrt_mul_invSqrt {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) 𝕜) :
    gramSqrt ρ * gramInvSqrt ρ = 1 := by
  classical
  dsimp only [gramSqrt, gramInvSqrt]
  have hH := (gramAvg_posDef ρ).isHermitian
  rw [unitary_diag_mul (Matrix.IsHermitian.eigenvectorUnitary hH)]
  have hdiag : (fun i => (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i) : 𝕜) *
      ((Real.sqrt (Matrix.IsHermitian.eigenvalues hH i))⁻¹ : 𝕜)) = fun _ => (1 : 𝕜) := by
    funext i
    have hpos : 0 < Real.sqrt (Matrix.IsHermitian.eigenvalues hH i) :=
      Real.sqrt_pos.mpr ((gramAvg_posDef ρ).eigenvalues_pos i)
    exact_mod_cast mul_inv_cancel₀ hpos.ne'
  rw [hdiag, Matrix.diagonal_one, Matrix.mul_one]
  exact Unitary.coe_mul_star_self (Matrix.IsHermitian.eigenvectorUnitary hH)

private theorem gramSqrt_sq {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) 𝕜) :
    gramSqrt ρ * gramSqrt ρ = ∑ g : G, (ρ g)ᴴ * ρ g := by
  classical
  dsimp only [gramSqrt]
  have hH := (gramAvg_posDef ρ).isHermitian
  rw [unitary_diag_mul (Matrix.IsHermitian.eigenvectorUnitary hH)]
  have hdiag : (fun i => (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i) : 𝕜) *
      (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i) : 𝕜)) =
      RCLike.ofReal ∘ Matrix.IsHermitian.eigenvalues hH := by
    funext i
    have hle : 0 ≤ Matrix.IsHermitian.eigenvalues hH i := ((gramAvg_posDef ρ).eigenvalues_pos i).le
    simp only [Function.comp_apply, ← RCLike.ofReal_mul, Real.mul_self_sqrt hle]
  rw [hdiag]
  have hspec := Matrix.IsHermitian.spectral_theorem hH
  rw [Unitary.conjStarAlgAut_apply] at hspec
  exact hspec.symm

private theorem gramSqrt_conjTranspose {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) 𝕜) :
    (gramSqrt ρ)ᴴ = gramSqrt ρ := by
  dsimp only [gramSqrt]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hdiag : star (fun i =>
      (Real.sqrt (Matrix.IsHermitian.eigenvalues (gramAvg_posDef ρ).isHermitian i) : 𝕜)) =
      fun i =>
        (Real.sqrt (Matrix.IsHermitian.eigenvalues (gramAvg_posDef ρ).isHermitian i) : 𝕜) := by
    funext i
    exact RCLike.conj_ofReal (K := 𝕜) _
  rw [hdiag]

private theorem gramInvSqrt_conjTranspose {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) 𝕜) :
    (gramInvSqrt ρ)ᴴ = gramInvSqrt ρ := by
  dsimp only [gramInvSqrt]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hdiag : star (fun i =>
      ((Real.sqrt (Matrix.IsHermitian.eigenvalues (gramAvg_posDef ρ).isHermitian i))⁻¹ : 𝕜)) =
      fun i =>
        ((Real.sqrt (Matrix.IsHermitian.eigenvalues (gramAvg_posDef ρ).isHermitian i))⁻¹ : 𝕜) := by
    funext i
    simp only [Pi.star_apply, star_inv₀, RCLike.star_def, RCLike.conj_ofReal]
  rw [hdiag]

private theorem gramInvSqrt_mul_sqrt {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) 𝕜) :
    gramInvSqrt ρ * gramSqrt ρ = 1 := by
  have h := congrArg Matrix.conjTranspose (gramSqrt_mul_invSqrt ρ)
  simpa only [Matrix.conjTranspose_mul, gramSqrt_conjTranspose, gramInvSqrt_conjTranspose,
    Matrix.conjTranspose_one] using h

/-- **Weyl unitarization** of an arbitrary finite-group matrix representation `ρ` over `ℝ` or `ℂ`:
conjugates `ρ` by `H^{1/2}` where `H = ∑ g, (ρ g)ᴴ * ρ g` is the averaged Gram matrix. -/
noncomputable def unitarizeMatrixRep {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜]
    {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) 𝕜) : G →* Matrix (Fin d) (Fin d) 𝕜 where
  toFun g := gramSqrt ρ * ρ g * gramInvSqrt ρ
  map_one' := by
    rw [map_one, Matrix.mul_one, gramSqrt_mul_invSqrt]
  map_mul' g h := by
    calc gramSqrt ρ * ρ (g * h) * gramInvSqrt ρ
        = gramSqrt ρ * (ρ g * (1 * ρ h)) * gramInvSqrt ρ := by
            rw [map_mul, Matrix.one_mul]
      _ = gramSqrt ρ * (ρ g * ((gramInvSqrt ρ * gramSqrt ρ) * ρ h)) * gramInvSqrt ρ := by
            rw [gramInvSqrt_mul_sqrt]
      _ = (gramSqrt ρ * ρ g * gramInvSqrt ρ) * (gramSqrt ρ * ρ h * gramInvSqrt ρ) := by
            simp only [Matrix.mul_assoc]

/-- `unitarizeMatrixRep ρ` takes unitary (or orthogonal over `ℝ`) matrix values. -/
theorem unitarizeMatrixRep_unitary {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) 𝕜) (g : G) :
    (unitarizeMatrixRep ρ g)ᴴ * unitarizeMatrixRep ρ g = 1 := by
  change (gramSqrt ρ * ρ g * gramInvSqrt ρ)ᴴ * (gramSqrt ρ * ρ g * gramInvSqrt ρ) = 1
  calc (gramSqrt ρ * ρ g * gramInvSqrt ρ)ᴴ * (gramSqrt ρ * ρ g * gramInvSqrt ρ)
      = gramInvSqrt ρ * ((ρ g)ᴴ * (gramSqrt ρ * gramSqrt ρ) * ρ g) * gramInvSqrt ρ := by
          simp only [Matrix.conjTranspose_mul, gramSqrt_conjTranspose, gramInvSqrt_conjTranspose,
            Matrix.mul_assoc]
    _ = gramInvSqrt ρ * ((ρ g)ᴴ * (∑ x : G, (ρ x)ᴴ * ρ x) * ρ g) * gramInvSqrt ρ := by
          rw [gramSqrt_sq]
    _ = gramInvSqrt ρ * (∑ x : G, (ρ x)ᴴ * ρ x) * gramInvSqrt ρ := by
          rw [gramAvg_conj]
    _ = gramInvSqrt ρ * (gramSqrt ρ * gramSqrt ρ) * gramInvSqrt ρ := by
          rw [gramSqrt_sq]
    _ = (gramInvSqrt ρ * gramSqrt ρ) * (gramSqrt ρ * gramInvSqrt ρ) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [gramInvSqrt_mul_sqrt, gramSqrt_mul_invSqrt, Matrix.one_mul]

/-- `unitarizeMatrixRep ρ` preserves pointwise matrix traces. -/
theorem trace_unitarizeMatrixRep {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) 𝕜) (g : G) :
    (unitarizeMatrixRep ρ g).trace = (ρ g).trace := by
  change (gramSqrt ρ * ρ g * gramInvSqrt ρ).trace = (ρ g).trace
  rw [Matrix.trace_mul_cycle, gramInvSqrt_mul_sqrt, Matrix.one_mul]

end WeylUnitarization

/-- Matrix representation of a `Representation K G (Fin d → K)` in the standard basis. -/
@[expose] noncomputable def repToMatrixHom {K G : Type*} [CommRing K] [Monoid G] {d : ℕ}
    (ρ : Representation K G (Fin d → K)) : G →* Matrix (Fin d) (Fin d) K where
  toFun g := LinearMap.toMatrix (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d)) (ρ g)
  map_one' := by
    rw [map_one]
    exact LinearMap.toMatrix_one (Pi.basisFun K (Fin d))
  map_mul' g h := by
    rw [map_mul]
    exact LinearMap.toMatrix_mul (Pi.basisFun K (Fin d)) (ρ g) (ρ h)

/-- Trace of `repToMatrixHom ρ g` equals `ρ.character g`. -/
theorem trace_repToMatrixHom {K G : Type*} [Field K] [Monoid G] {d : ℕ}
    (ρ : Representation K G (Fin d → K)) (g : G) :
    (repToMatrixHom ρ g).trace = ρ.character g := by
  change (LinearMap.toMatrix (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d)) (ρ g)).trace =
    LinearMap.trace K (Fin d → K) (ρ g)
  exact (LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin d)) (ρ g)).symm

private theorem regularChar_of_completeIrrepSystem {K G : Type*} [Field K] [IsAlgClosed K]
    [Group G] [Fintype G] [DecidableEq G] (hcard : (Fintype.card G : K) ≠ 0)
    {r : ℕ} {d : Fin r → ℕ}
    (S : Cslib.RepresentationTheory.CharactersAndMackey.CompleteIrrepSystem K G r d)
    (g : G) :
    (∑ i : Fin r, (d i : K) * (S.rep i).character g) =
      if g = 1 then (Fintype.card G : K) else 0 := by
  obtain ⟨_, _, _, h2, _, _⟩ :=
    Cslib.RepresentationTheory.CharactersAndMackey.schur_second_orthogonality_and_class_functions
      hcard S
  obtain ⟨h2_conj, h2_nconj⟩ := h2 g (1 : G)
  have hchar_one : ∀ i : Fin r, (S.rep i).character (1 : G)⁻¹ = (d i : K) := fun i => by
    rw [inv_one]
    change LinearMap.trace K (Fin (d i) → K) ((S.rep i) 1) = (d i : K)
    rw [map_one, Module.End.one_eq_id, LinearMap.trace_id, Module.finrank_pi, Fintype.card_fin]
  have hsum_eq : (∑ i : Fin r, (d i : K) * (S.rep i).character g) =
      ∑ i : Fin r, (S.rep i).character g * (S.rep i).character (1 : G)⁻¹ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hchar_one i, mul_comm]
  rw [hsum_eq]
  by_cases hg : g = 1
  · subst hg
    rw [ite_eq_left rfl]
    have hfilt : (Finset.univ.filter fun x : G => x * (1 : G) = 1 * x) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, mul_one, one_mul, true_and]
    have hres := h2_conj (IsConj.refl (1 : G))
    rwa [hfilt, Finset.card_univ] at hres
  · rw [ite_eq_right hg]
    exact h2_nconj fun hc => hg (isConj_one_right.mp hc.symm)

/-- **Unconditional complex `UnitaryFourierSystem` for every finite group `G`:**
every finite group admits a complete family of unitary matrix irreps with `∑ d_i² = |G|`
satisfying Peter–Weyl inversion, Plancherel inner product, and Parseval. -/
theorem exists_unitaryFourierSystem_complex (G : Type*) [Group G] [Fintype G] :
    ∃ (r : ℕ) (d : Fin r → ℕ) (S : UnitaryFourierSystem G ℂ (Fin r) d),
      (∀ i : Fin r, S.weight i = (d i : ℂ)) ∧
      (∀ i : Fin r, 1 ≤ d i) ∧
      (∑ i : Fin r, d i ^ 2 = Fintype.card G) := by
  classical
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨r, d, ⟨C⟩⟩ :=
    Cslib.RepresentationTheory.CharactersAndMackey.exists_completeIrrepSystem (K := ℂ) (G := G)
      hcard
  obtain ⟨hd_pos, hsq, _, _, _, _⟩ :=
    Cslib.RepresentationTheory.CharactersAndMackey.schur_second_orthogonality_and_class_functions
      hcard C
  refine ⟨r, d,
    { rep := fun i => unitarizeMatrixRep (repToMatrixHom (C.rep i))
      weight := fun i => (d i : ℂ)
      unitary := fun i g => unitarizeMatrixRep_unitary (repToMatrixHom (C.rep i)) g
      regularChar_one := by
        have htr : ∀ i : Fin r,
            (unitarizeMatrixRep (repToMatrixHom (C.rep i)) 1).trace = (C.rep i).character 1 :=
          fun i => by rw [trace_unitarizeMatrixRep, trace_repToMatrixHom]
        simp_rw [htr]
        have hreg := regularChar_of_completeIrrepSystem hcard C 1
        simpa only [↓reduceIte] using hreg
      regularChar_ne_one := fun g hg => by
        have htr : ∀ i : Fin r,
            (unitarizeMatrixRep (repToMatrixHom (C.rep i)) g).trace = (C.rep i).character g :=
          fun i => by rw [trace_unitarizeMatrixRep, trace_repToMatrixHom]
        simp_rw [htr]
        have hreg := regularChar_of_completeIrrepSystem hcard C g
        simpa only [hg, ↓reduceIte] using hreg },
    fun _ => rfl, fun i => (hd_pos i).1, hsq⟩

/-- **Algebraic Plancherel identity** over any algebraically closed field `K` with `(|G| : K) ≠ 0`
(requiring no unitarity or `ℝ`/`ℂ` structure, pairing `f` with `x ↦ h x⁻¹`). -/
theorem plancherel_of_completeIrrepSystem {K G : Type*} [Field K] [IsAlgClosed K]
    [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : Cslib.RepresentationTheory.CharactersAndMackey.CompleteIrrepSystem K G r d)
    (f h : G → K) :
    (Fintype.card G : K) * ∑ g : G, f g * h g =
      ∑ i : Fin r, (d i : K) *
        (fourierMat (repToMatrixHom (S.rep i)) f *
          fourierMat (repToMatrixHom (S.rep i)) (fun g => h g⁻¹)).trace := by
  classical
  have hterm : ∀ i : Fin r, (d i : K) *
      (fourierMat (repToMatrixHom (S.rep i)) f *
        fourierMat (repToMatrixHom (S.rep i)) (fun g => h g⁻¹)).trace =
      ∑ x : G, ∑ y : G, (d i : K) * (f x * h y * (S.rep i).character (x * y⁻¹)) := by
    intro i
    simp only [fourierMat]
    rw [Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun y => ?_
    simp only [Equiv.inv_apply, inv_inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, ← map_mul, trace_repToMatrixHom]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hxy : ∀ x : G, (∑ i : Fin r, ∑ y : G,
      (d i : K) * (f x * h y * (S.rep i).character (x * y⁻¹))) =
      (Fintype.card G : K) * (f x * h x) := fun x => by
    rw [Finset.sum_comm]
    have hy : ∀ y : G, (∑ i : Fin r, (d i : K) * (f x * h y * (S.rep i).character (x * y⁻¹))) =
        if y = x then (Fintype.card G : K) * (f x * h x) else 0 := fun y => by
      have hfac : (∑ i : Fin r, (d i : K) * (f x * h y * (S.rep i).character (x * y⁻¹))) =
          f x * h y * ∑ i : Fin r, (d i : K) * (S.rep i).character (x * y⁻¹) := by
        sum_ring
      rw [hfac, regularChar_of_completeIrrepSystem hcard S (x * y⁻¹)]
      by_cases hyx : y = x
      · subst hyx
        simp only [mul_inv_cancel, ↓reduceIte, mul_comm]
      · have hne : x * y⁻¹ ≠ 1 := fun he => hyx (mul_inv_eq_one.mp he).symm
        simp only [hne, hyx, ↓reduceIte, mul_zero]
    simp_rw [hy]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hxy, Finset.mul_sum]

/-! ### Section 5: Gowers convolution flattening and centered mixing -/

private theorem plancherel_conv_l2_sq_le_aux {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜]
    {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (S : UnitaryFourierSystem G 𝕜 ι d) (hw : ∀ i : ι, (RCLike.re (S.weight i) : 𝕜) = S.weight i)
    (i₀ : ι) (htriv : ∀ g : G, S.rep i₀ g = 1)
    {D : ℝ} (hD0 : 0 ≤ D) (hwD : ∀ i : ι, i ≠ i₀ → D ≤ RCLike.re (S.weight i))
    {f h : G → 𝕜} (hf : ∑ g : G, f g = 0)
    (hh0 : 0 ≤ RCLike.re (S.weight i₀) ∨ ∑ g : G, h g = 0) :
    D * ∑ x : G, ‖groupConv f h x‖ ^ 2 ≤
      (Fintype.card G : ℝ) * (∑ x : G, ‖f x‖ ^ 2) * (∑ x : G, ‖h x‖ ^ 2) := by
  classical
  let normSq (j : ι) (u : G → 𝕜) : ℝ :=
    ∑ a : Fin (d j), ∑ b : Fin (d j), ‖fourierMat (S.rep j) u a b‖ ^ 2
  have hpars : ∀ u : G → 𝕜, (Fintype.card G : ℝ) * ∑ x : G, ‖u x‖ ^ 2 =
      ∑ i : ι, RCLike.re (S.weight i) * normSq i u := fun u => S.parseval hw u
  have hmat0 : ∀ {u : G → 𝕜}, ∑ g : G, u g = 0 → fourierMat (S.rep i₀) u = 0 := fun hu => by
    simp only [fourierMat, htriv, ← Finset.sum_smul, hu, zero_smul]
  have hnorm0 : ∀ {u : G → 𝕜}, fourierMat (S.rep i₀) u = 0 → normSq i₀ u = 0 := fun hu => by
    simp only [normSq, hu, Matrix.zero_apply, norm_zero, zero_pow (OfNat.ofNat_ne_zero 2),
      Finset.sum_const_zero]
  have hf0 : normSq i₀ f = 0 := hnorm0 (hmat0 hf)
  have hconv0 : normSq i₀ (groupConv f h) = 0 :=
    hnorm0 (by rw [fourierMat_groupConv, hmat0 hf, Matrix.zero_mul])
  have hfn_nn : ∀ (j : ι) (u : G → 𝕜), 0 ≤ normSq j u := fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh_nn : ∀ j : ι, 0 ≤ RCLike.re (S.weight j) * normSq j h := fun j => by
    by_cases hj : j = i₀
    · subst hj
      rcases hh0 with hw0 | hh
      · exact mul_nonneg hw0 (hfn_nn j h)
      · rw [hnorm0 (hmat0 hh), mul_zero]
    · exact mul_nonneg (hD0.trans (hwD j hj)) (hfn_nn j h)
  have hsum : (∑ i ∈ (Finset.univ : Finset ι).erase i₀,
      D * (RCLike.re (S.weight i) * normSq i (groupConv f h))) ≤
      ∑ i ∈ (Finset.univ : Finset ι).erase i₀,
        (RCLike.re (S.weight i) * normSq i f) * ((Fintype.card G : ℝ) * ∑ x : G, ‖h x‖ ^ 2) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    have hw_pos : 0 ≤ RCLike.re (S.weight i) := hD0.trans (hwD i hne)
    have hsub : normSq i (groupConv f h) ≤ normSq i f * normSq i h := by
      simpa only [normSq, fourierMat_groupConv] using
        sum_norm_mul_sq_le (fourierMat (S.rep i) f) (fourierMat (S.rep i) h)
    have hle_tot : RCLike.re (S.weight i) * normSq i h ≤
        (Fintype.card G : ℝ) * ∑ x : G, ‖h x‖ ^ 2 :=
      (hpars h).symm ▸ Finset.single_le_sum (fun j _ => hh_nn j) (Finset.mem_univ i)
    calc D * (RCLike.re (S.weight i) * normSq i (groupConv f h))
        ≤ RCLike.re (S.weight i) * (RCLike.re (S.weight i) * normSq i (groupConv f h)) :=
          mul_le_mul_of_nonneg_right (hwD i hne) (mul_nonneg hw_pos (hfn_nn i _))
      _ ≤ RCLike.re (S.weight i) * (RCLike.re (S.weight i) * (normSq i f * normSq i h)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub hw_pos) hw_pos
      _ = (RCLike.re (S.weight i) * normSq i f) * (RCLike.re (S.weight i) * normSq i h) := by ring
      _ ≤ (RCLike.re (S.weight i) * normSq i f) * ((Fintype.card G : ℝ) * ∑ x : G, ‖h x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle_tot (mul_nonneg hw_pos (hfn_nn i f))
  have herase : ∀ u : G → 𝕜, normSq i₀ u = 0 →
      ∑ i ∈ (Finset.univ : Finset ι).erase i₀, RCLike.re (S.weight i) * normSq i u =
        (Fintype.card G : ℝ) * ∑ x : G, ‖u x‖ ^ 2 := fun u hu => by
    rw [hpars u, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hu, mul_zero, zero_add]
  rw [← Finset.mul_sum, ← Finset.sum_mul, herase _ hconv0, herase _ hf0] at hsum
  exact le_of_mul_le_mul_left (by nlinarith [hsum]) (Nat.cast_pos.mpr Fintype.card_pos)

/-- **Generic Plancherel Gowers convolution flattening over `ℝ` or `ℂ`:** for any
`UnitaryFourierSystem` with real weights, trivial representation at `i₀` (nonnegative weight), and
nontrivial weights `≥ D`, every mean-zero `f : G → 𝕜` satisfies
`D * ∑ x, ‖(groupConv f h) x‖² ≤ |G| * (∑ x, ‖f x‖²) * (∑ x, ‖h x‖²)`. -/
theorem plancherel_conv_l2_sq_le {G 𝕜 : Type*} [Group G] [Fintype G] [RCLike 𝕜]
    {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (S : UnitaryFourierSystem G 𝕜 ι d) (hw : ∀ i : ι, (RCLike.re (S.weight i) : 𝕜) = S.weight i)
    (i₀ : ι) (htriv : ∀ g : G, S.rep i₀ g = 1) (hw0 : 0 ≤ RCLike.re (S.weight i₀))
    {D : ℝ} (hD0 : 0 ≤ D) (hwD : ∀ i : ι, i ≠ i₀ → D ≤ RCLike.re (S.weight i))
    {f : G → 𝕜} (hf : ∑ g : G, f g = 0) (h : G → 𝕜) :
    D * ∑ x : G, ‖groupConv f h x‖ ^ 2 ≤
      (Fintype.card G : ℝ) * (∑ x : G, ‖f x‖ ^ 2) * (∑ x : G, ‖h x‖ ^ 2) :=
  plancherel_conv_l2_sq_le_aux S hw i₀ htriv hD0 hwD hf (Or.inl hw0)

/-- **Generic real Plancherel Gowers convolution flattening:** for any real `UnitaryFourierSystem`
with trivial representation at `i₀` (nonnegative weight) and nontrivial weights `≥ D`, every
mean-zero `f : G → ℝ` satisfies
`D * ∑ x, (groupConv f h x)² ≤ |G| * (∑ x, f x²) * (∑ x, h x²)`. -/
theorem plancherel_conv_l2_sq_le_of_orthSystem {G : Type*} [Group G] [Fintype G]
    {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (S : UnitaryFourierSystem G ℝ ι d) (i₀ : ι)
    (htriv : ∀ g : G, S.rep i₀ g = 1) (hw0 : 0 ≤ S.weight i₀)
    {D : ℝ} (hD0 : 0 ≤ D) (hwD : ∀ i : ι, i ≠ i₀ → D ≤ S.weight i)
    {f : G → ℝ} (hf : ∑ g : G, f g = 0) (h : G → ℝ) :
    D * ∑ x : G, groupConv f h x ^ 2 ≤
      (Fintype.card G : ℝ) * (∑ x : G, f x ^ 2) * (∑ x : G, h x ^ 2) := by
  have hbound := plancherel_conv_l2_sq_le S (fun _ => rfl) i₀ htriv hw0 hD0 hwD hf h
  simpa only [Real.norm_eq_abs, sq_abs] using hbound

/-- **Generic centered-variance Gowers mixing inequality:** for any real `UnitaryFourierSystem`
with trivial representation at `i₀` and nontrivial weights `≥ D` (with no sign restriction on
`S.weight i₀` or `D`), every triple `f, g, h : G → ℝ` satisfies
`D * (|G| * ∑ x y, f x * g y * h (x * y) - (∑ f)(∑ g)(∑ h))² ≤ Var(f) * Var(g) * Var(h)`,
where `Var(u) = |G| * ∑ x, u x ^ 2 - (∑ x, u x) ^ 2`. -/
theorem plancherel_gowers_mixing_centered_sq_of_orthSystem {G : Type*} [Group G] [Fintype G]
    {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (S : UnitaryFourierSystem G ℝ ι d) (i₀ : ι)
    (htriv : ∀ g : G, S.rep i₀ g = 1)
    {D : ℝ} (hwD : ∀ i : ι, i ≠ i₀ → D ≤ S.weight i)
    (f g h : G → ℝ) :
    D * ((Fintype.card G : ℝ) * (∑ x : G, ∑ y : G, f x * g y * h (x * y)) -
          (∑ x : G, f x) * (∑ y : G, g y) * (∑ z : G, h z)) ^ 2 ≤
      ((Fintype.card G : ℝ) * (∑ x : G, f x ^ 2) - (∑ x : G, f x) ^ 2) *
      ((Fintype.card G : ℝ) * (∑ y : G, g y ^ 2) - (∑ y : G, g y) ^ 2) *
      ((Fintype.card G : ℝ) * (∑ z : G, h z ^ 2) - (∑ z : G, h z) ^ 2) := by
  set N : ℝ := (Fintype.card G : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let c : (G → ℝ) → G → ℝ := fun u x => N * u x - ∑ t : G, u t
  have hc_sum : ∀ u : G → ℝ, ∑ x : G, c u x = 0 := fun u => by
    simp only [c, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, N, sub_self]
  have hc_sq : ∀ u : G → ℝ,
      ∑ x : G, c u x ^ 2 = N * (N * (∑ x : G, u x ^ 2) - (∑ x : G, u x) ^ 2) := fun u => by
    simp_rw [c, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    sum_ring [N]
  rcases le_or_gt D 0 with hD | hD
  · have hvar : ∀ u : G → ℝ, 0 ≤ N * (∑ x : G, u x ^ 2) - (∑ x : G, u x) ^ 2 := fun u =>
      nonneg_of_mul_nonneg_right (hc_sq u ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _) hNpos
    exact (mul_nonpos_of_nonpos_of_nonneg hD (sq_nonneg _)).trans
      (mul_nonneg (mul_nonneg (hvar f) (hvar g)) (hvar h))
  have hl : ∀ x : G, ∑ y : G, h (x * y) = ∑ z : G, h z := fun x =>
    Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun _ => rfl
  have hr : ∀ y : G, ∑ x : G, h (x * y) = ∑ z : G, h z := fun y =>
    Fintype.sum_equiv (Equiv.mulRight y) _ _ fun _ => rfl
  have hc_def : ∀ u x, c u x = N * u x - ∑ t : G, u t := fun _ _ => rfl
  have htriple : ∑ z : G, groupConv (c f) (c g) z * c h z =
      N ^ 2 * (N * (∑ x : G, ∑ y : G, f x * g y * h (x * y)) -
        (∑ x : G, f x) * (∑ y : G, g y) * (∑ z : G, h z)) := by
    have hconv := convInner_groupConv_eq_triple (c f) (c g) (c h)
    simp only [convInner, star_trivial] at hconv
    rw [hconv]
    calc ∑ x : G, ∑ y : G, c f x * c g y * c h (x * y)
        = N * ∑ x : G, ∑ y : G, c f x * c g y * h (x * y) := by
          simp_rw [hc_def h, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            hc_sum g, mul_zero, Finset.sum_const_zero, zero_mul, sub_zero]
          sum_ring
      _ = N ^ 2 * ∑ x : G, ∑ y : G, c f x * g y * h (x * y) := by
          simp_rw [hc_def g, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hl,
            ← Finset.sum_mul, hc_sum f, zero_mul, sub_zero]
          sum_ring
      _ = N ^ 2 * (N * (∑ x : G, ∑ y : G, f x * g y * h (x * y)) -
            (∑ x : G, f x) * (∑ y : G, g y) * (∑ z : G, h z)) := by
          have hsub : ∑ x : G, ∑ y : G, (∑ t : G, f t) * g y * h (x * y) =
              (∑ x : G, f x) * (∑ y : G, g y) * (∑ z : G, h z) := by
            rw [Finset.sum_comm]
            simp_rw [mul_assoc, ← Finset.mul_sum, hr, ← Finset.sum_mul]
          simp_rw [hc_def f, sub_mul, Finset.sum_sub_distrib, hsub]
          congr 1
          sum_ring
  have hflat : D * ∑ x : G, groupConv (c f) (c g) x ^ 2 ≤
      N * (∑ x : G, c f x ^ 2) * (∑ x : G, c g x ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      plancherel_conv_l2_sq_le_aux S (fun _ => rfl) i₀ htriv hD.le hwD (hc_sum f)
        (Or.inr (hc_sum g))
  have hmul : D * (∑ z : G, groupConv (c f) (c g) z * c h z) ^ 2 ≤
      N * (∑ x : G, c f x ^ 2) * (∑ y : G, c g y ^ 2) * (∑ z : G, c h z ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
      (groupConv (c f) (c g)) (c h)
    have hch : 0 ≤ ∑ z : G, c h z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hcs hD.le, mul_le_mul_of_nonneg_right hflat hch]
  rw [htriple, hc_sq f, hc_sq g, hc_sq h] at hmul
  exact le_of_mul_le_mul_left (by nlinarith [hmul]) (by positivity : 0 < N ^ 4)

end Cslib
