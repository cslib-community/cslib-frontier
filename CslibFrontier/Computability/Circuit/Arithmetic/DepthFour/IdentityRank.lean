/-
Copyright (c) 2026 Dmitry Novikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Novikov, Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Factor-Span Rank and Structural Theorems for Quadratic Depth-Four Identities

Algebraic foundations for Gupta's quadratic depth-four (`ΣΠΣΠ`) polynomial identity rank problem
over arbitrary fields `K`:

1. Characterization of units and associates in `MvPolynomial (Fin n) K`, linear pivot substitution,
   homogeneity helpers (`IsHomogDeg`), and irreducibility of `2 × 2` bilinear determinants
   (`bilinear_det_irreducible`).
2. The quadratic depth-four identity model (`IsQuadraticFactor`, `QuadProductTerm`,
   `QuadraticDepth4Id`), simplicity, minimality, factor-span rank (`factorRank`), UFD
   well-definedness (`factorRank_well_defined`), and `K`-algebra automorphism invariance
   (`factorRank_algEquiv_invariant`).
3. Structural theorems for small fan-in (`no_depth4_id_k1`, `simple_k2_rank_zero`), single-factor
   identities (`single_factor_rank_le_k_sub_one`), and the infinite `k`-cycle quadratic witness
   family (`cycleQuadId`, `cycle_quadratic_rank_k_sub_one`).
4. Homogeneous `k = 3` 3-colored Sylvester–Gallai (`homog_linear_k3_sylvester_gallai`), quadratic
   prime-pair and Peleg–Shpilka linear-pivot dichotomies (`quad_k3_prime_pair_sg_triple`,
   `quad_k3_linear_pivot_dichotomy`), and Gupta's polynomial rank-bound predicate
   (`HasPolyRankBound`).

## Main definitions

* `Cslib.Circuits.Arithmetic.DepthFour.IsQuadraticFactor`: irreducible polynomial of degree `1` or
  `2`.
* `Cslib.Circuits.Arithmetic.DepthFour.QuadProductTerm`: nonzero scalar times a product of
  quadratic factors.
* `Cslib.Circuits.Arithmetic.DepthFour.QuadraticDepth4Id`: top fan-in `k` quadratic depth-four
  identity `∑ i, (terms i).evalTerm = 0`.
* `Cslib.Circuits.Arithmetic.DepthFour.QuadraticDepth4Id.IsSimpleMinimal`: simple (no common
  non-unit divisor) and minimal (no proper nonempty vanishing subsum) identity.
* `Cslib.Circuits.Arithmetic.DepthFour.QuadraticDepth4Id.factorRank`: `K`-vector-space dimension
  of the span of all irreducible factors occurring in the identity.
* `Cslib.Circuits.Arithmetic.DepthFour.cycleQuadId`: infinite `k`-cycle quadratic depth-four
  identity family (`k ≥ 3`).
* `Cslib.Circuits.Arithmetic.DepthFour.HasPolyRankBound`: Gupta's polynomial rank-bound predicate
  over a field `K`.

## Main results

* `Cslib.Circuits.Arithmetic.DepthFour.bilinear_det_irreducible`: irreducibility of `2 × 2`
  bilinear determinants `X a * X d + C s * (X b * X c)` over any field.
* `Cslib.Circuits.Arithmetic.DepthFour.factorRank_well_defined`: UFD well-definedness of
  `factorRank` over any field.
* `Cslib.Circuits.Arithmetic.DepthFour.factorRank_algEquiv_invariant`: invariance of `factorRank`,
  `IsSimple`, and `IsMinimal` under degree-preserving `K`-algebra automorphisms.
* `Cslib.Circuits.Arithmetic.DepthFour.simple_k2_rank_zero`: every simple `k = 2` identity has
  `factorRank = 0`.
* `Cslib.Circuits.Arithmetic.DepthFour.single_factor_rank_le_k_sub_one`: sharp `k - 1` rank bound
  for single-factor identities.
* `Cslib.Circuits.Arithmetic.DepthFour.cycle_quadratic_rank_k_sub_one`: infinite `k`-cycle
  simple minimal quadratic family of exact `factorRank = k - 1`.
* `Cslib.Circuits.Arithmetic.DepthFour.homog_linear_k3_sylvester_gallai`: 3-colored
  Sylvester–Gallai theorem for simple homogeneous linear `k = 3` identities.
* `Cslib.Circuits.Arithmetic.DepthFour.quad_k3_prime_pair_sg_triple`: prime-pair quadratic
  Sylvester–Gallai theorem for homogeneous `k = 3` identities.
* `Cslib.Circuits.Arithmetic.DepthFour.quad_k3_linear_pivot_dichotomy`: Peleg–Shpilka four-way
  linear-pivot structure theorem for simple mixed quadratic `k = 3` identities.

## References

* [A. Gupta, *Algebraic Geometric Techniques for Depth-4 PIT & Sylvester–Gallai Conjectures for
  Varieties*][Gupta2014], Conjecture 1 formulates the depth-four polynomial identity conjecture
  for transcendence degree of low-degree depth-four configurations (`HasPolyRankBound` states the
  strengthened polynomial `K`-linear factor-span dimension bound `I.factorRank ≤ C * k ^ c` for
  simple minimal quadratic depth-four identities).
* [S. Peleg and A. Shpilka, *Polynomial Time Deterministic Identity Testing Algorithm for
  $\Sigma^{[3]}\Pi\Sigma\Pi^{[2]}$ Circuits via Edelstein-Kelly Type Theorem for Quadratic
  Polynomials*][PelegShpilka2021] introduces the linear-pivot quotient method for `k = 3`
  quadratic identities formalized over arbitrary fields in `quad_k3_linear_pivot_dichotomy`.
* The `QuadraticDepth4Id` algebraic model, UFD factor-span invariance, arbitrary-field `k = 3`
  3-colored linear and prime-pair quadratic Sylvester–Gallai theorems, and the infinite `k`-cycle
  family `cycleQuadId` are original algebraic formalizations in this module.
-/

public section

namespace Cslib.Circuits.Arithmetic.DepthFour

open MvPolynomial

/-! ## §1. Units, Linear Substitution, Homogeneity, & Bilinear Determinant Irreducibility -/

/-- Total degree of an exponent vector `m : Fin n →₀ Nat`. -/
@[expose] def monoDeg {n : Nat} (m : Fin n →₀ Nat) : Nat :=
  m.sum (fun _ k => k)

/-- `monoDeg m` as a finite sum over `Fin n`. -/
theorem monoDeg_eq_sum {n : Nat} (m : Fin n →₀ Nat) :
    monoDeg m = ∑ i : Fin n, m i :=
  Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)

/-- `monoDeg` is additive on exponent vectors. -/
theorem monoDeg_add {n : Nat} (u v : Fin n →₀ Nat) :
    monoDeg (u + v) = monoDeg u + monoDeg v :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- `monoDeg 0 = 0`. -/
theorem monoDeg_zero {n : Nat} : monoDeg (0 : Fin n →₀ Nat) = 0 := by
  simp [monoDeg]

/-- `monoDeg (Finsupp.single i k) = k`. -/
theorem monoDeg_single {n : Nat} (i : Fin n) (k : Nat) :
    monoDeg (Finsupp.single i k) = k :=
  Finsupp.sum_single_index rfl

/-- `monoDeg m = 0 ↔ m = 0`. -/
theorem monoDeg_eq_zero_iff {n : Nat} (m : Fin n →₀ Nat) :
    monoDeg m = 0 ↔ m = 0 := by
  rw [monoDeg_eq_sum, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, forall_const, Finsupp.ext_iff, Finsupp.zero_apply]

/-- Every monomial in `p.support` has `monoDeg m ≤ p.totalDegree`. -/
theorem monoDeg_le_totalDegree {K : Type*} [CommSemiring K] {n : Nat}
    {p : MvPolynomial (Fin n) K} {m : Fin n →₀ Nat} (hm : m ∈ p.support) :
    monoDeg m ≤ p.totalDegree :=
  Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm

/-- Every nonzero polynomial has a monomial in its support realizing `p.totalDegree`. -/
theorem exists_mem_support_totalDegree {K : Type*} [CommSemiring K] {n : Nat}
    {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) :
    ∃ m ∈ p.support, monoDeg m = p.totalDegree := by
  obtain ⟨m, hm, hmax⟩ :=
    Finset.exists_max_image p.support monoDeg (MvPolynomial.support_nonempty.mpr hp)
  exact ⟨m, hm, le_antisymm (monoDeg_le_totalDegree hm) (Finset.sup_le fun u hu => hmax u hu)⟩

/-- Exact characterization of units in `MvPolynomial (Fin n) K`: nonzero constants. -/
theorem isUnit_iff_exists_C_ne_zero {K : Type*} [Field K] {n : Nat}
    (p : MvPolynomial (Fin n) K) :
    IsUnit p ↔ ∃ c : K, c ≠ 0 ∧ p = C c := by
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  simp [isUnit_iff_ne_zero]

/-- Exact characterization of associates in `MvPolynomial (Fin n) K`: nonzero scalar multiples. -/
theorem associated_iff_exists_C_ne_zero {K : Type*} [Field K] {n : Nat}
    {p q : MvPolynomial (Fin n) K} :
    Associated p q ↔ ∃ c : K, c ≠ 0 ∧ q = C c * p := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨c, hc, hu⟩ := (isUnit_iff_exists_C_ne_zero (u : MvPolynomial (Fin n) K)).mp u.isUnit
    exact ⟨c, hc, by rw [hu, mul_comm]⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨u, hu⟩ := (isUnit_iff_exists_C_ne_zero _).mpr ⟨c, hc, rfl⟩
    exact ⟨u, by rw [hu, mul_comm]⟩

/-- Any non-unit nonzero polynomial has `1 ≤ p.totalDegree`. -/
theorem one_le_totalDegree_of_not_isUnit {K : Type*} [Field K] {n : Nat}
    {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) (hnu : ¬ IsUnit p) :
    1 ≤ p.totalDegree := by
  by_contra h
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega : p.totalDegree = 0)
  have hc0 : p.coeff 0 ≠ 0 := fun h0 => hp (by simpa [h0] using hC)
  exact hnu ((isUnit_iff_exists_C_ne_zero p).mpr ⟨p.coeff 0, hc0, hC⟩)

/-- Every degree-1 polynomial in `MvPolynomial (Fin n) K` is irreducible. -/
theorem irreducible_of_totalDegree_eq_one {K : Type*} [Field K] {n : Nat}
    {L : MvPolynomial (Fin n) K} (hdeg : L.totalDegree = 1) :
    Irreducible L :=
  MvPolynomial.irreducible_of_totalDegree_eq_one hdeg fun x hx =>
    isUnit_iff_ne_zero.mpr fun hx0 => by
      apply (by rintro rfl; simp at hdeg : L ≠ 0)
      ext m
      simpa [hx0] using hx m

/-- If `L` has degree `1`, `f` has degree `≤ 1`, and `L ∣ f`, then `f = C β * L`. -/
theorem exists_C_mul_of_dvd_deg_le_one {K : Type*} [Field K] {n : Nat}
    {L f : MvPolynomial (Fin n) K} (hL : L.totalDegree = 1)
    (hf : f.totalDegree ≤ 1) (hdvd : L ∣ f) :
    ∃ β : K, f = C β * L := by
  obtain ⟨q, rfl⟩ := hdvd
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, by simp⟩
  · have hL0 : L ≠ 0 := by rintro rfl; simp at hL
    have hsum := MvPolynomial.totalDegree_mul_of_isDomain hL0 hq
    refine ⟨q.coeff 0, ?_⟩
    have hq0 : q.totalDegree = 0 := by omega
    conv_lhs => rw [mul_comm, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq0]

/-- Algebra endomorphism substituting variable `X a ↦ A` and leaving `X j` (`j ≠ a`) fixed. -/
private noncomputable def substLinear {K : Type*} [Field K] {n : Nat}
    (a : Fin n) (A : MvPolynomial (Fin n) K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (fun j => if j = a then A else X j)

/-- `substLinear a A (X a) = A`. -/
private theorem substLinear_X_self {K : Type*} [Field K] {n : Nat}
    (a : Fin n) (A : MvPolynomial (Fin n) K) :
    substLinear a A (X a) = A := by
  simp [substLinear]

/-- `substLinear a A (X j) = X j` for `j ≠ a`. -/
private theorem substLinear_X_ne {K : Type*} [Field K] {n : Nat}
    {a j : Fin n} (hja : j ≠ a) (A : MvPolynomial (Fin n) K) :
    substLinear a A (X j) = X j := by
  simp [substLinear, hja]

/-- Any polynomial `R` with `a ∉ R.vars` is fixed by `substLinear a A`. -/
private theorem substLinear_eq_self_of_no_var {K : Type*} [Field K] {n : Nat}
    (a : Fin n) (A R : MvPolynomial (Fin n) K) (hR : a ∉ R.vars) :
    substLinear a A R = R :=
  MvPolynomial.hom_congr_vars (f₁ := (substLinear a A).toRingHom) (f₂ := RingHom.id _)
    (by ext; simp [substLinear])
    (fun j hj _ => by simp [substLinear, ne_of_mem_of_not_mem hj hR]) rfl

/-- **Fundamental Remainder Divisibility Lemma:**
For every `f : MvPolynomial (Fin n) K`, `(X a - A) ∣ (f - substLinear a A f)`. -/
private theorem sub_substLinear_dvd {K : Type*} [Field K] {n : Nat}
    (a : Fin n) (A f : MvPolynomial (Fin n) K) :
    (X a - A) ∣ (f - substLinear a A f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [substLinear]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul]
    by_cases hja : j = a
    · subst hja
      rw [substLinear_X_self]
      have : p * X j - substLinear j A p * A =
          (p - substLinear j A p) * X j + substLinear j A p * (X j - A) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_left _ _)
    · rw [substLinear_X_ne hja, ← sub_mul]
      exact dvd_mul_of_dvd_left hp _

/-- If `L = C c * X a + R` with `c ≠ 0`, then `L ∣ f - substLinear a (-(C c⁻¹ * R)) f`. -/
private theorem dvd_sub_substLinear {K : Type*} [Field K] {n : Nat}
    {a : Fin n} {c : K} (hc : c ≠ 0) {R L : MvPolynomial (Fin n) K}
    (hL : L = C c * X a + R) (f : MvPolynomial (Fin n) K) :
    L ∣ f - substLinear a (-(C c⁻¹ * R)) f := by
  have hLfac : L = C c * (X a - -(C c⁻¹ * R)) := by
    rw [hL, sub_neg_eq_add, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  rw [hLfac, ((isUnit_iff_ne_zero.mpr hc).map C).mul_left_dvd]
  exact sub_substLinear_dvd a _ f

/-- **Exact Kernel Theorem for Linear Substitution:**
If `L = C c * X a + R` with `c ≠ 0` and `a ∉ R.vars`, then for
`A = -(C c⁻¹ * R)`, we have `substLinear a A f = 0 ↔ L ∣ f`. -/
private theorem substLinear_eq_zero_iff_dvd {K : Type*} [Field K] {n : Nat}
    {a : Fin n} {c : K} (hc : c ≠ 0) {R L : MvPolynomial (Fin n) K}
    (hR : a ∉ R.vars) (hL : L = C c * X a + R) (f : MvPolynomial (Fin n) K) :
    substLinear a (-(C c⁻¹ * R)) f = 0 ↔ L ∣ f := by
  constructor
  · intro h0
    simpa [h0] using dvd_sub_substLinear hc hL f
  · rintro ⟨q, rfl⟩
    have hφL : substLinear a (-(C c⁻¹ * R)) L = 0 := by
      rw [hL, map_add, map_mul, algHom_C, algebraMap_eq, substLinear_X_self,
        substLinear_eq_self_of_no_var a _ R hR, mul_neg, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul, neg_add_cancel]
    rw [map_mul, hφL, zero_mul]

/-- Any exponent vector `m : Fin n →₀ Nat` of degree `1` is a single unit vector
`Finsupp.single a 1`. -/
theorem finsupp_eq_single_of_monoDeg_one {n : Nat} {m : Fin n →₀ Nat}
    (h1 : monoDeg m = 1) : ∃ a : Fin n, m = Finsupp.single a 1 := by
  have hmne : m ≠ 0 := fun h => by rw [h, monoDeg_zero] at h1; omega
  obtain ⟨a, ha⟩ : ∃ a : Fin n, m a ≠ 0 := by
    by_contra hall; push Not at hall; exact hmne (Finsupp.ext hall)
  rw [monoDeg_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
  have hma : m a = 1 := by omega
  have hrest : ∀ j ∈ Finset.univ.erase a, m j = 0 :=
    Finset.sum_eq_zero_iff.mp (by omega)
  refine ⟨a, Finsupp.ext fun j => ?_⟩
  by_cases hja : j = a
  · subst hja; simp [hma]
  · simp [Ne.symm hja,
      hrest j (Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩)]

/-- Any exponent vector `m : Fin n →₀ Nat` of degree `2` is
`Finsupp.single a 1 + Finsupp.single b 1`. -/
theorem finsupp_eq_pair_of_monoDeg_two {n : Nat} {m : Fin n →₀ Nat}
    (h2 : monoDeg m = 2) : ∃ a b : Fin n, m = Finsupp.single a 1 + Finsupp.single b 1 := by
  have hmne : m ≠ 0 := fun h => by rw [h, monoDeg_zero] at h2; omega
  obtain ⟨a, ha⟩ : ∃ a : Fin n, m a ≠ 0 := by
    by_contra hall; push Not at hall; exact hmne (Finsupp.ext hall)
  let m' : Fin n →₀ Nat := m - Finsupp.single a 1
  have hm_eq : m = Finsupp.single a 1 + m' := by
    ext j
    simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hja : a = j
    · subst hja; simp only [↓reduceIte]; omega
    · simp only [hja, ↓reduceIte, tsub_zero, zero_add]
  have hm'_deg : monoDeg m' = 1 := by
    have hsum := congrArg monoDeg hm_eq
    rw [monoDeg_add, monoDeg_single] at hsum
    omega
  obtain ⟨b, hb⟩ := finsupp_eq_single_of_monoDeg_one hm'_deg
  exact ⟨a, b, by rw [hm_eq, hb]⟩

/-- Decompose any degree-1 polynomial `L` around a pivot variable `a` as
`L = C c * X a + R` with `c ≠ 0`, `a ∉ R.vars`, and `R.totalDegree ≤ 1`. -/
private theorem exists_linear_pivot {K : Type*} [Field K] {n : Nat}
    {L : MvPolynomial (Fin n) K} (hdeg : L.totalDegree = 1) :
    ∃ (a : Fin n) (c : K) (R : MvPolynomial (Fin n) K),
      c ≠ 0 ∧ a ∉ R.vars ∧ R.totalDegree ≤ 1 ∧ L = C c * X a + R := by
  have hL0 : L ≠ 0 := by rintro rfl; simp at hdeg
  obtain ⟨m, hm, hmdeg⟩ := exists_mem_support_totalDegree hL0
  obtain ⟨a, rfl⟩ := finsupp_eq_single_of_monoDeg_one (hdeg ▸ hmdeg)
  let c : K := L.coeff (Finsupp.single a 1)
  have hc : c ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  let R : MvPolynomial (Fin n) K := L - C c * X a
  have hR_no_a : a ∉ R.vars := by
    rw [MvPolynomial.mem_vars_iff_mem_support]
    rintro ⟨u, hu, hua⟩
    have hua0 : u a ≠ 0 := Finsupp.mem_support_iff.mp hua
    have hu_ne : u ≠ Finsupp.single a 1 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.mp hu
        (by simp [R, c, MvPolynomial.C_mul_X_eq_monomial])
    have hu_in_L : u ∈ L.support := by
      refine MvPolynomial.mem_support_iff.mpr fun hL0 => MvPolynomial.mem_support_iff.mp hu ?_
      simp [R, hL0, MvPolynomial.C_mul_X_eq_monomial, Ne.symm hu_ne]
    have hdu1 : monoDeg u = 1 := by
      have hle : u a ≤ monoDeg u := by
        rw [monoDeg_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      have hle' := hdeg ▸ monoDeg_le_totalDegree hu_in_L
      omega
    obtain ⟨b, rfl⟩ := finsupp_eq_single_of_monoDeg_one hdu1
    have hba : b = a := by
      by_contra hne
      exact hua0 (by simp [hne])
    exact hu_ne (hba ▸ rfl)
  have hR_deg : R.totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_sub L (C c * X a)) (max_le (by omega) ?_)
    rw [MvPolynomial.C_mul_X_eq_monomial]
    exact le_trans (MvPolynomial.totalDegree_monomial_le _ _) (by simp [Finsupp.sum_single_index])
  exact ⟨a, c, R, hc, hR_no_a, hR_deg, by simp [R]⟩

/-- Every degree-1 polynomial in `MvPolynomial (Fin n) K` is prime. -/
private theorem prime_of_totalDegree_eq_one {K : Type*} [Field K] {n : Nat}
    {L : MvPolynomial (Fin n) K} (hdeg : L.totalDegree = 1) :
    Prime L :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_totalDegree_eq_one hdeg)

/-- Every polynomial `P` is homogeneous of degree `d` iff every monomial in `P.support`
has `monoDeg m = d`. Equivalent to Mathlib's `MvPolynomial.IsHomogeneous`
(`isHomogDeg_iff_isHomogeneous`), stated directly over `P.support` for syntactic rewriting
with `monoDeg`. -/
@[expose] def IsHomogDeg {K : Type*} [CommSemiring K] {n : Nat} (d : Nat)
    (P : MvPolynomial (Fin n) K) : Prop :=
  ∀ m ∈ P.support, monoDeg m = d

/-- `IsHomogDeg d P` is equivalent to Mathlib's `MvPolynomial.IsHomogeneous P d`. -/
theorem isHomogDeg_iff_isHomogeneous {K : Type*} [CommSemiring K] {n : Nat} {d : Nat}
    {P : MvPolynomial (Fin n) K} :
    IsHomogDeg d P ↔ P.IsHomogeneous d := by
  simp [IsHomogDeg, MvPolynomial.IsHomogeneous, MvPolynomial.IsWeightedHomogeneous,
    Finsupp.weight_apply, Finsupp.sum, monoDeg]

/-- `0` is homogeneous of any degree `d`. -/
theorem isHomogDeg_zero {K : Type*} [CommSemiring K] {n : Nat} (d : Nat) :
    IsHomogDeg d (0 : MvPolynomial (Fin n) K) :=
  isHomogDeg_iff_isHomogeneous.mpr (MvPolynomial.isHomogeneous_zero _ _ d)

/-- Sum of homogeneous polynomials of degree `d` is homogeneous of degree `d`. -/
theorem isHomogDeg_add {K : Type*} [CommSemiring K] {n : Nat} {d : Nat}
    {p q : MvPolynomial (Fin n) K} (hp : IsHomogDeg d p) (hq : IsHomogDeg d q) :
    IsHomogDeg d (p + q) :=
  isHomogDeg_iff_isHomogeneous.mpr
    ((isHomogDeg_iff_isHomogeneous.mp hp).add (isHomogDeg_iff_isHomogeneous.mp hq))

/-- Scalar multiple `C c * p` preserves homogeneity of degree `d`. -/
theorem isHomogDeg_C_mul {K : Type*} [CommRing K] {n : Nat} {d : Nat}
    (c : K) {p : MvPolynomial (Fin n) K} (hp : IsHomogDeg d p) :
    IsHomogDeg d (C c * p) :=
  isHomogDeg_iff_isHomogeneous.mpr ((isHomogDeg_iff_isHomogeneous.mp hp).C_mul c)

/-- Negation preserves homogeneity of degree `d`. -/
theorem isHomogDeg_neg {K : Type*} [CommRing K] {n : Nat} {d : Nat}
    {p : MvPolynomial (Fin n) K} (hp : IsHomogDeg d p) :
    IsHomogDeg d (-p) :=
  isHomogDeg_iff_isHomogeneous.mpr (isHomogDeg_iff_isHomogeneous.mp hp).neg

/-- `X i` is homogeneous of degree `1`. -/
theorem isHomogDeg_X {K : Type*} [Field K] {n : Nat} (i : Fin n) :
    IsHomogDeg 1 (X i : MvPolynomial (Fin n) K) :=
  isHomogDeg_iff_isHomogeneous.mpr (MvPolynomial.isHomogeneous_X K i)

/-- Product of degree-`d₁` and degree-`d₂` homogeneous polynomials is homogeneous of degree
`d₁ + d₂`. -/
theorem isHomogDeg_mul {K : Type*} [CommSemiring K] {n : Nat} {d1 d2 : Nat}
    {p q : MvPolynomial (Fin n) K} (hp : IsHomogDeg d1 p) (hq : IsHomogDeg d2 q) :
    IsHomogDeg (d1 + d2) (p * q) :=
  isHomogDeg_iff_isHomogeneous.mpr
    ((isHomogDeg_iff_isHomogeneous.mp hp).mul (isHomogDeg_iff_isHomogeneous.mp hq))

/-- `1` is homogeneous of degree `0`. -/
theorem isHomogDeg_one {K : Type*} [CommSemiring K] {n : Nat} :
    IsHomogDeg 0 (1 : MvPolynomial (Fin n) K) :=
  isHomogDeg_iff_isHomogeneous.mpr (MvPolynomial.isHomogeneous_one _ _)

/-- Powers of a degree-`d` homogeneous polynomial are homogeneous of degree `e * d`. -/
theorem isHomogDeg_pow {K : Type*} [CommSemiring K] {n d : Nat}
    {p : MvPolynomial (Fin n) K} (hp : IsHomogDeg d p) (e : Nat) :
    IsHomogDeg (e * d) (p ^ e) := by
  rw [Nat.mul_comm]
  exact isHomogDeg_iff_isHomogeneous.mpr ((isHomogDeg_iff_isHomogeneous.mp hp).pow e)

/-- Any homogeneous polynomial of positive degree `d ≥ 1` vanishes at the origin `0`. -/
theorem eval_zero_of_isHomogDeg_pos {K : Type*} [CommSemiring K] {n d : Nat}
    (hd : 1 ≤ d) {p : MvPolynomial (Fin n) K} (hp : IsHomogDeg d p) :
    MvPolynomial.eval 0 p = 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  exact (isHomogDeg_iff_isHomogeneous.mp hp).coeff_eq_zero (by simp; omega)

/-- Nonzero homogeneous polynomial of degree `d` has `totalDegree = d`. -/
theorem totalDegree_eq_of_isHomogDeg {K : Type*} [CommSemiring K] {n : Nat} {d : Nat}
    {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) (hh : IsHomogDeg d p) :
    p.totalDegree = d :=
  (isHomogDeg_iff_isHomogeneous.mp hh).totalDegree hp

/-- `substLinear a A` preserves homogeneity of degree `1` whenever `A` is homogeneous of
degree `1`. -/
private theorem substLinear_isHomogDeg_one {K : Type*} [Field K] {n : Nat}
    {a : Fin n} {A p : MvPolynomial (Fin n) K}
    (hA : IsHomogDeg 1 A) (hp : IsHomogDeg 1 p) :
    IsHomogDeg 1 (substLinear a A p) := by
  rw [isHomogDeg_iff_isHomogeneous] at hA hp ⊢
  simpa only [mul_one, substLinear] using hp.aeval _ fun j => by
    by_cases h : j = a <;> simp [h, hA, MvPolynomial.isHomogeneous_X]

/-- `substLinear a A` preserves `totalDegree ≤ d` whenever `A.totalDegree ≤ 1`. -/
private theorem totalDegree_substLinear_le {K : Type*} [Field K] {n : Nat}
    {a : Fin n} {A : MvPolynomial (Fin n) K} (hA : A.totalDegree ≤ 1)
    (p : MvPolynomial (Fin n) K) :
    (substLinear a A p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [substLinear, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun x _ => (MvPolynomial.totalDegree_pow _ _).trans ?_)
    (monoDeg_le_totalDegree hm)
  by_cases hxa : x = a
  · simpa [hxa] using Nat.mul_le_mul_left (m x) hA
  · simp [hxa, MvPolynomial.totalDegree_X]

/-- Extracting the coefficient of `X i * X j` in `X u * X v`. -/
theorem coeff_pair_X_mul_X {K : Type*} [CommSemiring K] {n : Nat}
    (i j u v : Fin n) :
    ((X u * X v : MvPolynomial (Fin n) K)).coeff (Finsupp.single i 1 + Finsupp.single j 1) =
      if Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 1 + Finsupp.single j 1
      then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.coeff_monomial]

/-- Pairwise distinct singletons sum equality criterion. -/
theorem single_add_single_eq_iff {n : Nat} (u v i j : Fin n) :
    Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 1 + Finsupp.single j 1 ↔
      (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
  constructor
  · intro h
    by_cases hui : u = i
    · subst hui
      exact Or.inl ⟨rfl, (Finsupp.single_left_inj one_ne_zero).mp (add_left_cancel h)⟩
    · have huj : u = j := by
        have hu := DFunLike.congr_fun h u
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
          ite_eq_right (Ne.symm hui)] at hu
        by_contra hne
        rw [ite_eq_right (Ne.symm hne)] at hu
        omega
      subst huj
      rw [add_comm (Finsupp.single i 1)] at h
      exact Or.inr ⟨rfl, (Finsupp.single_left_inj one_ne_zero).mp (add_left_cancel h)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

/-- **Universal Irreducibility of `2×2` Bilinear Determinants Over Every Field `K`:**
For any field `K`, any four pairwise distinct variable indices `a, b, c, d : Fin n`,
and any nonzero scalar `s : K`, the quadratic polynomial
`X a * X d + C s * (X b * X c)` is irreducible of total degree `2`. -/
theorem bilinear_det_irreducible {K : Type*} [Field K] {n : Nat}
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {s : K} (hs : s ≠ 0) :
    Irreducible ((X a * X d + C s * (X b * X c)) : MvPolynomial (Fin n) K) ∧
      ((X a * X d + C s * (X b * X c)) : MvPolynomial (Fin n) K).totalDegree = 2 := by
  classical
  let m₁ : Fin n →₀ Nat := Finsupp.single a 1 + Finsupp.single d 1
  let m₂ : Fin n →₀ Nat := Finsupp.single b 1 + Finsupp.single c 1
  let P : MvPolynomial (Fin n) K := X a * X d + C s * (X b * X c)
  have hP_eq : P = MvPolynomial.monomial m₁ 1 + MvPolynomial.monomial m₂ s := by
    simp [P, m₁, m₂, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.C_mul_monomial]
  have hm12 : m₁ ≠ m₂ := by
    rw [ne_eq, single_add_single_eq_iff]
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction
  have hcoeff_m1 : P.coeff m₁ = 1 := by
    simp [hP_eq, MvPolynomial.coeff_monomial, hm12.symm]
  have hsupp : P.support = {m₁, m₂} := by
    ext m
    simp only [MvPolynomial.mem_support_iff, hP_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : m = m₁
    · subst h1; simp [hm12.symm]
    · by_cases h2 : m = m₂
      · subst h2; simp [hm12, hs]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  have hm1_supp : m₁.support = {a, d} := by
    rw [Finsupp.support_add_eq (by simp [had]), Finsupp.support_single _ one_ne_zero,
      Finsupp.support_single _ one_ne_zero]
    rfl
  have hm2_supp : m₂.support = {b, c} := by
    rw [Finsupp.support_add_eq (by simp [hbc]), Finsupp.support_single _ one_ne_zero,
      Finsupp.support_single _ one_ne_zero]
    rfl
  have hdisj : Disjoint m₁.support m₂.support := by
    rw [hm1_supp, hm2_supp]
    simp [hab.symm, hac.symm, hbd, hcd]
  have hirr : Irreducible P := by
    refine MvPolynomial.irreducible_of_disjoint_support (d := m₁) (i := a)
      ⟨m₁, by simp [hsupp], m₂, by simp [hsupp], hm12⟩
      (by simp [hsupp]) (by simp [m₁, had.symm]) ?_
      (fun r hr => isUnit_of_dvd_one (by simpa [hcoeff_m1] using hr m₁))
    intro u hu v hv huv
    simp only [hsupp, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (huv rfl).elim
  have hhom : IsHomogDeg 2 P :=
    isHomogDeg_add (isHomogDeg_mul (isHomogDeg_X a) (isHomogDeg_X d))
      (isHomogDeg_C_mul s (isHomogDeg_mul (isHomogDeg_X b) (isHomogDeg_X c)))
  exact ⟨hirr, totalDegree_eq_of_isHomogDeg hirr.ne_zero hhom⟩

/-! ## §2. Faithful `QuadraticDepth4Id K n k`, Simplicity, Minimality, & Factor-Span Rank -/

/-- A nonconstant irreducible polynomial of total degree `∈ {1, 2}` in `MvPolynomial (Fin n) K`. -/
@[expose] def IsQuadraticFactor {K : Type*} [Field K] {n : Nat}
    (P : MvPolynomial (Fin n) K) : Prop :=
  Irreducible P ∧ 1 ≤ P.totalDegree ∧ P.totalDegree ≤ 2

/-- A single factored product term `T_i = α_i * ∏_{j=1}^{m_i} P_{i,j}` with `α_i ≠ 0`
and every `P_{i,j}` an irreducible nonconstant polynomial of degree `1` or `2`. -/
structure QuadProductTerm (K : Type*) [Field K] (n : Nat) where
  /-- Nonzero leading scalar `α_i ∈ K \ {0}`. -/
  coeff : K
  /-- Nonzero witness for `coeff`. -/
  coeff_ne_zero : coeff ≠ 0
  /-- List of irreducible factors `P_{i,j}` of degree `1` or `2`. -/
  factors : List (MvPolynomial (Fin n) K)
  /-- Every factor in `factors` is irreducible with `1 ≤ deg ≤ 2`. -/
  factors_quad : ∀ P ∈ factors, IsQuadraticFactor P

/-- Evaluate a `QuadProductTerm K n` to its polynomial `C coeff * factors.prod`. -/
@[expose] noncomputable def QuadProductTerm.evalTerm {K : Type*} [Field K] {n : Nat}
    (T : QuadProductTerm K n) : MvPolynomial (Fin n) K :=
  C T.coeff * T.factors.prod

/-- Every `QuadProductTerm` evaluates to a nonzero polynomial in `MvPolynomial (Fin n) K`. -/
theorem QuadProductTerm.evalTerm_ne_zero {K : Type*} [Field K] {n : Nat}
    (T : QuadProductTerm K n) : T.evalTerm ≠ 0 := by
  refine mul_ne_zero (by simp [T.coeff_ne_zero]) ?_
  exact List.prod_ne_zero fun h0 => (T.factors_quad 0 h0).1.ne_zero rfl

/-- Every factor `P ∈ T.factors` divides `T.evalTerm`. -/
theorem QuadProductTerm.dvd_evalTerm {K : Type*} [Field K] {n : Nat}
    (T : QuadProductTerm K n) {P : MvPolynomial (Fin n) K} (hP : P ∈ T.factors) :
    P ∣ T.evalTerm :=
  dvd_mul_of_dvd_right (List.dvd_prod hP) _

/-- Any `K`-algebra endomorphism distributes over `QuadProductTerm.evalTerm`. -/
private theorem map_evalTerm {K : Type*} [Field K] {n : Nat}
    (φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K) (T : QuadProductTerm K n) :
    φ T.evalTerm = C T.coeff * (T.factors.map φ).prod := by
  simp [QuadProductTerm.evalTerm, map_list_prod]

/-- Dividing `φ T.evalTerm` implies dividing `(T.factors.map φ).prod` since `T.coeff ≠ 0`. -/
private theorem dvd_map_factors_prod_of_dvd_map_evalTerm {K : Type*} [Field K] {n : Nat}
    {P : MvPolynomial (Fin n) K} (φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K)
    {T : QuadProductTerm K n} (hdvd : P ∣ φ T.evalTerm) :
    P ∣ (T.factors.map φ).prod := by
  rw [map_evalTerm] at hdvd
  exact ((isUnit_iff_ne_zero.mpr T.coeff_ne_zero).map C).dvd_mul_left.mp hdvd

/-- A prime dividing `(l.map φ).prod` divides `φ Q` for some `Q ∈ l`. -/
private theorem exists_mem_dvd_of_prime_dvd_map_prod {K : Type*} [Field K] {n : Nat}
    {P : MvPolynomial (Fin n) K} (hP : Prime P)
    (φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K)
    {l : List (MvPolynomial (Fin n) K)} (hdvd : P ∣ (l.map φ).prod) :
    ∃ Q ∈ l, P ∣ φ Q := by
  rw [← Multiset.prod_coe] at hdvd
  obtain ⟨R, hR, hPR⟩ := hP.exists_mem_multiset_dvd hdvd
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hR)
  exact ⟨Q, hQ, hPR⟩

/-- A **quadratic depth-four identity of top fan-in `k`** over `K[x_0, ..., x_{n-1}]`:
`∑_{i=0}^{k-1} T_i = 0` where each `T_i` is a nonzero product of irreducible
linear/quadratic polynomials. -/
structure QuadraticDepth4Id (K : Type*) [Field K] (n k : Nat) where
  /-- The `k` factored product terms `(T_0, ..., T_{k-1})`. -/
  terms : Fin k → QuadProductTerm K n
  /-- The polynomial identity `∑_{i : Fin k} T_i = 0` in `MvPolynomial (Fin n) K`. -/
  sum_eq_zero : ∑ i : Fin k, (terms i).evalTerm = 0

/-- **Simplicity (`gcd(T_0, ..., T_{k-1}) = 1`):**
No irreducible polynomial divides every term `T_i`. -/
@[expose] def QuadraticDepth4Id.IsSimple {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) : Prop :=
  ∀ P : MvPolynomial (Fin n) K, Irreducible P → ¬ (∀ i : Fin k, P ∣ (I.terms i).evalTerm)

/-- **Minimality:** No nonempty proper subset of terms sums to `0`. -/
@[expose] def QuadraticDepth4Id.IsMinimal {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) : Prop :=
  ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ →
    ∑ i ∈ S, (I.terms i).evalTerm ≠ 0

/-- Combined simplicity and minimality predicate for quadratic depth-four identities. -/
@[expose] def QuadraticDepth4Id.IsSimpleMinimal {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) : Prop :=
  I.IsSimple ∧ I.IsMinimal

/-- The set of all irreducible factors appearing across all terms of `I`. -/
@[expose] def QuadraticDepth4Id.factorSet {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) : Set (MvPolynomial (Fin n) K) :=
  {P | ∃ i : Fin k, P ∈ (I.terms i).factors}

/-- The `K`-linear span of all irreducible factors of `I` in `MvPolynomial (Fin n) K`. -/
@[expose] noncomputable def QuadraticDepth4Id.factorSpan {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) : Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K I.factorSet

/-- The **factor-span rank** `rk(T_1, ..., T_k) = dim_K span_K {P_{i,j}}`. -/
@[expose] noncomputable def QuadraticDepth4Id.factorRank {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) : Nat :=
  Module.finrank K I.factorSpan

/-- Explicit finite list of all factors across all `k` terms. -/
@[expose] noncomputable def QuadraticDepth4Id.allFactorsFinset {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) : Finset (MvPolynomial (Fin n) K) :=
  letI := Classical.decEq (MvPolynomial (Fin n) K)
  Finset.univ.biUnion fun i : Fin k => (I.terms i).factors.toFinset

/-- `I.factorSet` coincides with the coercion of `I.allFactorsFinset`. -/
theorem QuadraticDepth4Id.coe_allFactorsFinset {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) :
    (I.allFactorsFinset : Set (MvPolynomial (Fin n) K)) = I.factorSet := by
  classical
  ext P
  simp [allFactorsFinset, factorSet]

/-- `I.factorSpan` is finite-dimensional over `K`, with `I.factorRank ≤ I.allFactorsFinset.card`. -/
theorem QuadraticDepth4Id.factorRank_le_card {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) :
    I.factorRank ≤ I.allFactorsFinset.card := by
  unfold factorRank factorSpan
  rw [← I.coe_allFactorsFinset]
  simpa using finrank_span_le_card (R := K) (I.allFactorsFinset : Set (MvPolynomial (Fin n) K))

/-- If every factor of `I` lies in `Submodule.span K S`, then `I.factorRank ≤ S.card`. -/
private theorem factorRank_le_card_of_span_le {K : Type*} [Field K] {n k : Nat}
    {I : QuadraticDepth4Id K n k} {S : Finset (MvPolynomial (Fin n) K)}
    (hsub : ∀ P ∈ I.factorSet, P ∈ Submodule.span K (S : Set (MvPolynomial (Fin n) K))) :
    I.factorRank ≤ S.card := by
  have : Module.Finite K (Submodule.span K (S : Set (MvPolynomial (Fin n) K))) :=
    Module.Finite.span_of_finite K S.finite_toSet
  exact (Submodule.finrank_mono (Submodule.span_le.mpr hsub)).trans
    (by simpa using finrank_span_le_card (R := K) (S : Set (MvPolynomial (Fin n) K)))

/-- **UFD Well-Definedness of Factor-Span:**
Over any field `K`, if two `QuadraticDepth4Id K n k` representations `I, J` have identical term
polynomials `(I.terms i).evalTerm = (J.terms i).evalTerm` for every `i : Fin k`, then
`I.factorSpan = J.factorSpan`. -/
private theorem factorSpan_eq_of_evalTerm_eq {K : Type*} [Field K] {n k : Nat}
    (I J : QuadraticDepth4Id K n k)
    (heq : ∀ i : Fin k, (I.terms i).evalTerm = (J.terms i).evalTerm) :
    I.factorSpan = J.factorSpan := by
  have hsub : ∀ (A B : QuadraticDepth4Id K n k),
      (∀ i : Fin k, (A.terms i).evalTerm = (B.terms i).evalTerm) →
      A.factorSpan ≤ B.factorSpan := by
    intro A B hAB
    rw [QuadraticDepth4Id.factorSpan, Submodule.span_le]
    rintro P ⟨i, hPi⟩
    have hP_irred : Irreducible P := ((A.terms i).factors_quad P hPi).1
    have hP_dvd : P ∣ (B.terms i).evalTerm := hAB i ▸ (A.terms i).dvd_evalTerm hPi
    have hP_dvd_prod :=
      dvd_map_factors_prod_of_dvd_map_evalTerm (AlgHom.id K _) hP_dvd
    obtain ⟨Q, hQi, hPQ⟩ := exists_mem_dvd_of_prime_dvd_map_prod
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irred) (AlgHom.id K _) hP_dvd_prod
    have hassoc := (hP_irred.associated_of_dvd ((B.terms i).factors_quad Q hQi).1 hPQ).symm
    obtain ⟨c, _, hPQ_eq⟩ := associated_iff_exists_C_ne_zero.mp hassoc
    rw [hPQ_eq, MvPolynomial.C_mul']
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, hQi⟩)
  exact le_antisymm (hsub I J heq) (hsub J I fun i => (heq i).symm)

/-- **UFD Well-Definedness of Factor-Rank:**
Over any field `K`, `factorRank` depends only on the tuple of term polynomials
`((I.terms i).evalTerm)`. -/
theorem factorRank_well_defined {K : Type*} [Field K] {n k : Nat}
    (I J : QuadraticDepth4Id K n k)
    (heq : ∀ i : Fin k, (I.terms i).evalTerm = (J.terms i).evalTerm) :
    I.factorRank = J.factorRank := by
  unfold QuadraticDepth4Id.factorRank
  rw [factorSpan_eq_of_evalTerm_eq I J heq]

/-- Transport a `QuadraticDepth4Id K n k` along any degree-preserving `K`-algebra
automorphism `φ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K`
(such as any `GL(n, K)` linear change of variables). -/
noncomputable def QuadraticDepth4Id.mapAlgEquiv {K : Type*} [Field K] {n k : Nat}
    (φ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K)
    (hdeg : ∀ P, (φ P).totalDegree = P.totalDegree)
    (I : QuadraticDepth4Id K n k) : QuadraticDepth4Id K n k where
  terms i := {
    coeff := (I.terms i).coeff
    coeff_ne_zero := (I.terms i).coeff_ne_zero
    factors := (I.terms i).factors.map φ
    factors_quad := by
      intro Q hQ
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hQ
      obtain ⟨hIr, h1, h2⟩ := (I.terms i).factors_quad P hP
      exact ⟨(MulEquiv.irreducible_iff φ.toMulEquiv).mpr hIr, hdeg P ▸ h1, hdeg P ▸ h2⟩
  }
  sum_eq_zero := by
    have hterm : ∀ i : Fin k,
        (C (I.terms i).coeff * ((I.terms i).factors.map φ).prod) = φ ((I.terms i).evalTerm) :=
      fun i => (map_evalTerm φ.toAlgHom (I.terms i)).symm
    change ∑ i : Fin k, (C (I.terms i).coeff * ((I.terms i).factors.map φ).prod) = 0
    simp_rw [hterm, ← map_sum, I.sum_eq_zero, map_zero]

/-- **Invariance of `IsSimple`, `IsMinimal`, and `factorRank` under Degree-Preserving
`K`-Algebra Automorphisms (`GL(n, K)` Change-of-Variables Invariance):** -/
theorem factorRank_algEquiv_invariant {K : Type*} [Field K] {n k : Nat}
    (φ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K)
    (hdeg : ∀ P, (φ P).totalDegree = P.totalDegree)
    (I : QuadraticDepth4Id K n k) :
    (I.mapAlgEquiv φ hdeg).factorRank = I.factorRank ∧
      ((I.mapAlgEquiv φ hdeg).IsSimple ↔ I.IsSimple) ∧
      ((I.mapAlgEquiv φ hdeg).IsMinimal ↔ I.IsMinimal) := by
  have heval : ∀ i : Fin k,
      ((I.mapAlgEquiv φ hdeg).terms i).evalTerm = φ ((I.terms i).evalTerm) :=
    fun i => (map_evalTerm φ.toAlgHom (I.terms i)).symm
  have hspan : (I.mapAlgEquiv φ hdeg).factorSpan =
      Submodule.map φ.toLinearEquiv.toLinearMap I.factorSpan := by
    unfold QuadraticDepth4Id.factorSpan
    rw [Submodule.map_span]
    congr 1
    ext Q
    simp only [Set.mem_image, QuadraticDepth4Id.factorSet, Set.mem_ofPred_eq,
      QuadraticDepth4Id.mapAlgEquiv, List.mem_map]
    exact ⟨fun ⟨i, P, hPi, h⟩ => ⟨P, ⟨i, hPi⟩, h⟩, fun ⟨P, ⟨i, hPi⟩, h⟩ => ⟨i, P, hPi, h⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold QuadraticDepth4Id.factorRank
    rw [hspan]
    exact LinearEquiv.finrank_map_eq φ.toLinearEquiv I.factorSpan
  · simp only [QuadraticDepth4Id.IsSimple, heval]
    refine ⟨fun hS P hPir hAll =>
        hS (φ P) ((MulEquiv.irreducible_iff φ.toMulEquiv).mpr hPir)
          (fun i => (map_dvd_iff φ).mpr (hAll i)),
      fun hS Q hQir hAll =>
        hS (φ.symm Q) ((MulEquiv.irreducible_iff φ.symm.toMulEquiv).mpr hQir)
          (fun i => (map_dvd_iff φ).mp (by simpa using hAll i))⟩
  · simp only [QuadraticDepth4Id.IsMinimal, heval, ← map_sum, ne_eq,
      map_eq_zero_iff φ φ.injective]

/-- **Ambient Degree-`≤ 1` Dimension Bound:**
If every factor of `I` has `totalDegree ≤ 1`, then `I.factorRank ≤ n + 1`. -/
theorem linear_factorRank_le_n_add_one {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k)
    (hlin : ∀ P ∈ I.factorSet, P.totalDegree ≤ 1) :
    I.factorRank ≤ n + 1 := by
  classical
  let basisSet : Finset (MvPolynomial (Fin n) K) :=
    insert (1 : MvPolynomial (Fin n) K)
      (Finset.univ.image fun i : Fin n => (X i : MvPolynomial (Fin n) K))
  refine (factorRank_le_card_of_span_le (S := basisSet) fun P hP => ?_).trans ?_
  · rw [P.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hdm : monoDeg m ≤ 1 := le_trans (monoDeg_le_totalDegree hm) (hlin P hP)
    by_cases hm0 : m = 0
    · subst hm0
      rw [MvPolynomial.monomial_zero', ← mul_one (C (P.coeff 0)), MvPolynomial.C_mul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_self _ _))
    · have hdm1 : monoDeg m = 1 := by
        have := (monoDeg_eq_zero_iff m).not.mpr hm0; omega
      obtain ⟨a, rfl⟩ := finsupp_eq_single_of_monoDeg_one hdm1
      rw [← MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.C_mul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  · exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1)

/-- **Ambient Degree-`≤ 2` Dimension Bound (`I.factorRank ≤ 1 + n + n * n`):**
Every quadratic depth-4 identity in `n` variables has factor-span rank bounded by the
number of monomials of degree `≤ 2` (`≤ (n + 1) * (n + 2) / 2`, and in particular
`≤ 1 + n + n^2`). -/
theorem quad_factorRank_le_ambient_deg2 {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) :
    I.factorRank ≤ 1 + n + n * n := by
  classical
  let deg1 : Finset (MvPolynomial (Fin n) K) :=
    Finset.univ.image fun i : Fin n => (X i : MvPolynomial (Fin n) K)
  let deg2 : Finset (MvPolynomial (Fin n) K) :=
    (Finset.univ : Finset (Fin n × Fin n)).image fun p =>
      (X p.1 * X p.2 : MvPolynomial (Fin n) K)
  let basisSet : Finset (MvPolynomial (Fin n) K) :=
    insert (1 : MvPolynomial (Fin n) K) (deg1 ∪ deg2)
  refine (factorRank_le_card_of_span_le (S := basisSet) ?_).trans ?_
  · rintro P ⟨idx, hPidx⟩
    have hdeg : P.totalDegree ≤ 2 := ((I.terms idx).factors_quad P hPidx).2.2
    rw [P.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hdm : monoDeg m ≤ 2 := le_trans (monoDeg_le_totalDegree hm) hdeg
    by_cases h0 : monoDeg m = 0
    · rw [(monoDeg_eq_zero_iff m).mp h0, MvPolynomial.monomial_zero',
        ← mul_one (C (P.coeff 0)), MvPolynomial.C_mul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_self _ _))
    · by_cases h1 : monoDeg m = 1
      · obtain ⟨a, rfl⟩ := finsupp_eq_single_of_monoDeg_one h1
        rw [← MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.C_mul']
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_of_mem
          (Finset.mem_union_left deg2 (Finset.mem_image_of_mem _ (Finset.mem_univ a)))))
      · obtain ⟨a, b, rfl⟩ := finsupp_eq_pair_of_monoDeg_two (by omega : monoDeg m = 2)
        have hmon : MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1)
            (P.coeff (Finsupp.single a 1 + Finsupp.single b 1)) =
            P.coeff (Finsupp.single a 1 + Finsupp.single b 1) •
              (X a * X b : MvPolynomial (Fin n) K) := by
          rw [← MvPolynomial.C_mul', MvPolynomial.X, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one]
        rw [hmon]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_of_mem
          (Finset.mem_union_right deg1 (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩))))
  · have h1 : deg1.card ≤ n := by
      calc deg1.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := by simp
    have h2 : deg2.card ≤ n * n := by
      calc deg2.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_image_le
        _ = n * n := by simp
    have h3 : basisSet.card ≤ deg1.card + deg2.card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le deg1 deg2) 1)
    omega

/-! ## §3. Small Fan-In Classification (`k = 1, 2, 3`), Single-Factor Bound, & `k`-Cycle Family -/

/-- **Impossibility for `k = 1`:** There is no quadratic depth-four identity of top fan-in `1`. -/
theorem no_depth4_id_k1 (K : Type*) [Field K] (n : Nat) :
    IsEmpty (QuadraticDepth4Id K n 1) := by
  refine ⟨fun I => ?_⟩
  have h := I.sum_eq_zero
  simp only [Fin.sum_univ_one] at h
  exact (I.terms 0).evalTerm_ne_zero h

/-- Helper: any permutation of a zero sum of 3 terms sums to zero. -/
private theorem sum3_perm {M : Type*} [AddCommMonoid M] (f : Fin 3 → M)
    (h : ∑ t : Fin 3, f t = 0) {i j r : Fin 3} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    f i + f j + f r = 0 := by
  have huniv : ({i, j, r} : Finset (Fin 3)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [hij, hir]),
      Finset.card_insert_of_notMem (by simp [hjr]), Finset.card_singleton, Fintype.card_fin]
  rw [← huniv, Finset.sum_insert (by simp [hij, hir]),
    Finset.sum_insert (by simp [hjr]), Finset.sum_singleton] at h
  rwa [add_assoc]

/-- **Exact `k = 2` Rank Theorem:**
Every simple quadratic depth-4 identity of top fan-in `2` over any field `K` and any `n`
has exact factor-span rank `0`. -/
theorem simple_k2_rank_zero {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 2) (hS : I.IsSimple) :
    I.factorRank = 0 := by
  have hempty : I.factorSet = ∅ := by
    ext P
    simp only [QuadraticDepth4Id.factorSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_exists]
    intro i hP
    apply hS P ((I.terms i).factors_quad P hP).1
    have hdi : P ∣ (I.terms i).evalTerm := (I.terms i).dvd_evalTerm hP
    intro j
    by_cases hji : j = i
    · exact hji ▸ hdi
    · have huniv : ({i, j} : Finset (Fin 2)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair (Ne.symm hji), Fintype.card_fin])
      have hsum : (I.terms i).evalTerm + (I.terms j).evalTerm = 0 := by
        simpa [← huniv, Finset.sum_pair (Ne.symm hji)] using I.sum_eq_zero
      rw [eq_neg_of_add_eq_zero_right hsum]
      exact dvd_neg.mpr hdi
  unfold QuadraticDepth4Id.factorRank QuadraticDepth4Id.factorSpan
  rw [hempty, Submodule.span_empty, finrank_bot]

/-- In every simple quadratic depth-4 identity of top fan-in `3`, no irreducible polynomial
divides two distinct terms `T_i` and `T_j`. -/
private theorem simple_k3_pairwise_coprime {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 3) (hS : I.IsSimple)
    {i j : Fin 3} (hij : i ≠ j) {P : MvPolynomial (Fin n) K} (hPir : Irreducible P) :
    ¬ (P ∣ (I.terms i).evalTerm ∧ P ∣ (I.terms j).evalTerm) := by
  rintro ⟨hdi, hdj⟩
  apply hS P hPir
  intro r
  by_cases hri : r = i
  · exact hri ▸ hdi
  · by_cases hrj : r = j
    · exact hrj ▸ hdj
    · have h3 := sum3_perm (fun t => (I.terms t).evalTerm) I.sum_eq_zero
        hij (Ne.symm hri) (Ne.symm hrj)
      rw [eq_neg_of_add_eq_zero_right h3]
      exact dvd_neg.mpr (dvd_add hdi hdj)

/-- **Exact Sharp Rank Bound for Single-Factor Identities (`m_i = 1` ⇒ `factorRank ≤ k - 1`):**
When every term `T_i` has exactly one factor (`|T_i.factors| = 1`), the polynomial identity
`∑_{i=0}^{k-1} c_i P_i = 0` introduces at least one linear dependence among the factors,
yielding `I.factorRank ≤ k - 1` (achieved tightly by `cycleQuadId`). -/
theorem single_factor_rank_le_k_sub_one {K : Type*} [Field K] {n k : Nat}
    (hk : 1 ≤ k) (I : QuadraticDepth4Id K n k)
    (hsingle : ∀ i : Fin k, (I.terms i).factors.length = 1) :
    I.factorRank ≤ k - 1 := by
  classical
  let f : Fin k → MvPolynomial (Fin n) K := fun i =>
    (I.terms i).factors.head (fun h => by have := hsingle i; simp [h] at this)
  have hf_eq : ∀ i : Fin k, (I.terms i).factors = [f i] := fun i => by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (hsingle i)
    simp [f, ha]
  have heval : ∀ i : Fin k, (I.terms i).evalTerm = (I.terms i).coeff • f i := fun i => by
    simp [QuadProductTerm.evalTerm, hf_eq i, MvPolynomial.C_mul']
  let i0 : Fin k := ⟨0, hk⟩
  let S : Finset (MvPolynomial (Fin n) K) := (Finset.univ.erase i0).image f
  refine (factorRank_le_card_of_span_le (S := S) ?_).trans ?_
  · rintro P ⟨i, hPi⟩
    rw [hf_eq i, List.mem_singleton] at hPi
    subst hPi
    by_cases hi : i = i0
    · subst hi
      have hsum := I.sum_eq_zero
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hsum
      simp_rw [heval] at hsum
      have hfi0 : f i0 = -((I.terms i0).coeff⁻¹ •
          ∑ j ∈ Finset.univ.erase i0, (I.terms j).coeff • f j) := by
        rw [← smul_neg, ← eq_neg_of_add_eq_zero_left hsum,
          inv_smul_smul₀ (I.terms i0).coeff_ne_zero]
      rw [hfi0]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem f hj))))
    · exact Submodule.subset_span
        (Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))
  · exact Finset.card_image_le.trans (by simp [Finset.card_erase_of_mem])

/-! ## §4. `k = 3` 3-Colored Sylvester–Gallai & Quadratic Radical-Ideal Structure -/

/-- Under a linear-pivot substitution `φ` with kernel `L`, any factor of a term `t ≠ i` has
nonzero image in a simple `k = 3` identity. -/
private theorem k3_substLinear_ne_zero {K : Type*} [Field K] {n : Nat}
    {I : QuadraticDepth4Id K n 3} (hS : I.IsSimple)
    {i t : Fin 3} (hit : i ≠ t) {L F : MvPolynomial (Fin n) K}
    (hL : L ∈ (I.terms i).factors) (hF : F ∈ (I.terms t).factors)
    {φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K}
    (hker : ∀ f, φ f = 0 ↔ L ∣ f) :
    φ F ≠ 0 := fun h0 =>
  simple_k3_pairwise_coprime I hS hit ((I.terms i).factors_quad L hL).1
    ⟨(I.terms i).dvd_evalTerm hL, dvd_trans ((hker F).mp h0) ((I.terms t).dvd_evalTerm hF)⟩

/-- Under a linear-pivot substitution `φ` with kernel `L ∈ T_i`, `φ Q` divides
`((I.terms r).factors.map φ).prod` for `Q ∈ T_j` (`i, j, r` distinct). -/
private theorem k3_substLinear_dvd_prod {K : Type*} [Field K] {n : Nat}
    {I : QuadraticDepth4Id K n 3} {i j r : Fin 3} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    {L Q : MvPolynomial (Fin n) K} (hL : L ∈ (I.terms i).factors) (hQ : Q ∈ (I.terms j).factors)
    {φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K}
    (hker : ∀ f, φ f = 0 ↔ L ∣ f) :
    φ Q ∣ ((I.terms r).factors.map φ).prod := by
  have hφTi : φ (I.terms i).evalTerm = 0 := (hker _).mpr ((I.terms i).dvd_evalTerm hL)
  have hsum3 := sum3_perm (fun t => (I.terms t).evalTerm) I.sum_eq_zero hij hir hjr
  have hφ_jr : φ (I.terms j).evalTerm + φ (I.terms r).evalTerm = 0 := by
    have h := congrArg φ hsum3
    simp only [map_add, map_zero, hφTi, zero_add] at h
    exact h
  refine dvd_map_factors_prod_of_dvd_map_evalTerm φ ?_
  rw [eq_neg_of_add_eq_zero_right hφ_jr]
  exact dvd_neg.mpr (map_dvd φ ((I.terms j).dvd_evalTerm hQ))

/-- **Exact 3-Colored Sylvester–Gallai Theorem for Simple Homogeneous Linear `ΣΠΣ(3)`:**
Over every field `K` and every `n`, let `I : QuadraticDepth4Id K n 3` be simple with every
factor homogeneous of degree `1`. Then for any distinct indices `i ≠ j` (with third index `r`),
and any factors `P ∈ (I.terms i).factors` and `Q ∈ (I.terms j).factors`, there exists a factor
`R ∈ (I.terms r).factors` and scalars `α β : K` with `α ≠ 0` such that
`Q = C α * R + C β * P` (collinearity / linear dependence of `(P, Q, R)`). -/
theorem homog_linear_k3_sylvester_gallai {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 3) (hS : I.IsSimple)
    (hhom : ∀ idx : Fin 3, ∀ F ∈ (I.terms idx).factors, IsHomogDeg 1 F)
    {i j r : Fin 3} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    {P Q : MvPolynomial (Fin n) K}
    (hP : P ∈ (I.terms i).factors) (hQ : Q ∈ (I.terms j).factors) :
    ∃ R ∈ (I.terms r).factors, ∃ α β : K, α ≠ 0 ∧ Q = C α * R + C β * P := by
  have hP_deg : P.totalDegree = 1 :=
    totalDegree_eq_of_isHomogDeg ((I.terms i).factors_quad P hP).1.ne_zero (hhom i P hP)
  obtain ⟨a, c, P0, hc, hP0_no, _, hP_eq⟩ := exists_linear_pivot hP_deg
  have hP0_hom : IsHomogDeg 1 P0 := by
    have : P0 = P + C (-c) * X a := by rw [hP_eq, map_neg]; ring
    rw [this]
    exact isHomogDeg_add (hhom i P hP) (isHomogDeg_C_mul (-c) (isHomogDeg_X a))
  let A : MvPolynomial (Fin n) K := -(C c⁻¹ * P0)
  have hA_hom : IsHomogDeg 1 A := isHomogDeg_neg (isHomogDeg_C_mul c⁻¹ hP0_hom)
  let φ := substLinear a A
  have hker : ∀ f, φ f = 0 ↔ P ∣ f := substLinear_eq_zero_iff_dvd hc hP0_no hP_eq
  have hφQ_ne0 : φ Q ≠ 0 := k3_substLinear_ne_zero hS hij hP hQ hker
  have hφQ_deg : (φ Q).totalDegree = 1 :=
    totalDegree_eq_of_isHomogDeg hφQ_ne0 (substLinear_isHomogDeg_one hA_hom (hhom j Q hQ))
  have hφQ_dvd_prod := k3_substLinear_dvd_prod hij hir hjr hP hQ hker
  obtain ⟨R, hR_mem, hφQ_dvd_φR⟩ :=
    exists_mem_dvd_of_prime_dvd_map_prod (prime_of_totalDegree_eq_one hφQ_deg) φ hφQ_dvd_prod
  have hφR_ne0 : φ R ≠ 0 := k3_substLinear_ne_zero hS hir hP hR_mem hker
  have hφR_deg : (φ R).totalDegree = 1 :=
    totalDegree_eq_of_isHomogDeg hφR_ne0 (substLinear_isHomogDeg_one hA_hom (hhom r R hR_mem))
  obtain ⟨γ, hγ⟩ := exists_C_mul_of_dvd_deg_le_one hφQ_deg (by omega) hφQ_dvd_φR
  have hγ_ne0 : γ ≠ 0 := fun h0 => hφR_ne0 (by simpa [h0] using hγ)
  have hφ_diff : φ (Q - C γ⁻¹ * R) = 0 := by
    rw [map_sub, map_mul, algHom_C, algebraMap_eq, hγ, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hγ_ne0, map_one, one_mul, sub_self]
  have hdiff_deg : (Q - C γ⁻¹ * R).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact le_of_eq (totalDegree_eq_of_isHomogDeg
        ((I.terms j).factors_quad Q hQ).1.ne_zero (hhom j Q hQ))
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact le_of_eq (totalDegree_eq_of_isHomogDeg
        ((I.terms r).factors_quad R hR_mem).1.ne_zero (hhom r R hR_mem))
  obtain ⟨β, hβ⟩ := exists_C_mul_of_dvd_deg_le_one hP_deg hdiff_deg ((hker _).mp hφ_diff)
  exact ⟨R, hR_mem, γ⁻¹, β, inv_ne_zero hγ_ne0, by linear_combination hβ⟩

/-- **Sharp `ΣΠΣ(3)` Rank Bound (`factorRank ≤ |T_r| + 1`):**
In every simple homogeneous linear `k = 3` identity over any field `K` (with nonempty
factor lists), the factor-span rank is at most `(I.terms r).factors.length + 1` for
every `r : Fin 3` (tightly achieved by `x(y - z) + y(z - x) + z(x - y) = 0`, where
`|T_r| = 2` and `factorRank = 3`). -/
theorem homog_linear_k3_rank_le_len_succ {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 3) (hS : I.IsSimple)
    (hhom : ∀ idx : Fin 3, ∀ F ∈ (I.terms idx).factors, IsHomogDeg 1 F)
    (r : Fin 3)
    (hne : ∀ idx : Fin 3, (I.terms idx).factors ≠ []) :
    I.factorRank ≤ (I.terms r).factors.length + 1 := by
  classical
  let i : Fin 3 := r + 1
  let j : Fin 3 := r + 2
  have hij : i ≠ j := fun h => absurd (add_left_cancel h) (by decide)
  have hir : i ≠ r := fun h => absurd (add_left_cancel (h.trans (add_zero r).symm)) (by decide)
  have hjr : j ≠ r := fun h => absurd (add_left_cancel (h.trans (add_zero r).symm)) (by decide)
  let P0 : MvPolynomial (Fin n) K := (I.terms i).factors.head (hne i)
  have hP0 : P0 ∈ (I.terms i).factors := List.head_mem (hne i)
  let Q0 : MvPolynomial (Fin n) K := (I.terms j).factors.head (hne j)
  have hQ0 : Q0 ∈ (I.terms j).factors := List.head_mem (hne j)
  let S : Finset (MvPolynomial (Fin n) K) := insert P0 (I.terms r).factors.toFinset
  have hcomb : ∀ {F R : MvPolynomial (Fin n) K} {α β : K} {G : MvPolynomial (Fin n) K},
      R ∈ (I.terms r).factors → G ∈ Submodule.span K (S : Set (MvPolynomial (Fin n) K)) →
      F = C α * R + C β * G → F ∈ Submodule.span K (S : Set (MvPolynomial (Fin n) K)) := by
    intro F R α β G hR hG hEq
    rw [hEq, MvPolynomial.C_mul', MvPolynomial.C_mul']
    exact Submodule.add_mem _
      (Submodule.smul_mem _ α
        (Submodule.subset_span (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hR))))
      (Submodule.smul_mem _ β hG)
  have hQ_in : ∀ Q ∈ (I.terms j).factors,
      Q ∈ Submodule.span K (S : Set (MvPolynomial (Fin n) K)) := fun Q hQ => by
    obtain ⟨R, hR, α, β, _, hEq⟩ :=
      homog_linear_k3_sylvester_gallai I hS hhom hij hir hjr hP0 hQ
    exact hcomb hR (Submodule.subset_span (Finset.mem_insert_self _ _)) hEq
  have hP_in : ∀ P ∈ (I.terms i).factors,
      P ∈ Submodule.span K (S : Set (MvPolynomial (Fin n) K)) := fun P hP => by
    obtain ⟨R, hR, α, β, _, hEq⟩ :=
      homog_linear_k3_sylvester_gallai I hS hhom hij.symm hjr hir hQ0 hP
    exact hcomb hR (hQ_in Q0 hQ0) hEq
  refine (factorRank_le_card_of_span_le (S := S) ?_).trans ?_
  · rintro F ⟨idx, hF⟩
    by_cases h1 : idx = r
    · subst h1
      exact Submodule.subset_span (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hF))
    · by_cases h2 : idx = i
      · subst h2; exact hP_in F hF
      · have h3 : idx = j := by
          have huniv : ({r, i, j} : Finset (Fin 3)) = Finset.univ := by
            refine Finset.eq_univ_of_card _ ?_
            rw [Finset.card_insert_of_notMem (by simp [hir.symm, hjr.symm]),
              Finset.card_insert_of_notMem (by simp [hij]), Finset.card_singleton, Fintype.card_fin]
          have hmem : idx ∈ ({r, i, j} : Finset (Fin 3)) := huniv.symm ▸ Finset.mem_univ idx
          simpa [h1, h2] using hmem
        subst h3; exact hQ_in F hF
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (List.toFinset_card_le _) 1)

/-- If `P, Q, R : MvPolynomial (Fin n) K` are homogeneous of degree `d` and
`R ∈ Ideal.span {P, Q}`, then `R = C α * P + C β * Q`. -/
private theorem homog_deg_ideal_span_eq_linear_span {K : Type*} [Field K] {n d : Nat}
    {P Q R : MvPolynomial (Fin n) K}
    (hP : IsHomogDeg d P) (hQ : IsHomogDeg d Q) (hR : IsHomogDeg d R)
    (hmem : R ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K))) :
    ∃ α β : K, R = C α * P + C β * Q := by
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.mp hmem
  refine ⟨A.coeff 0, B.coeff 0, ?_⟩
  have hmul_deg : ∀ (F G : MvPolynomial (Fin n) K) (m : Fin n →₀ Nat),
      IsHomogDeg d G → monoDeg m = d → (F * G).coeff m = F.coeff 0 * G.coeff m := by
    intro F G m hG hdm
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, m)]
    · intro x hx hne
      by_cases hx2 : x.2 ∈ G.support
      · have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
        have hx10 : x.1 = 0 := (monoDeg_eq_zero_iff x.1).mp (by
          have := congrArg monoDeg hsum; rw [monoDeg_add, hG x.2 hx2, hdm] at this; omega)
        exact (hne (Prod.ext hx10 (by simpa [hx10] using hsum))).elim
      · rw [MvPolynomial.notMem_support_iff.mp hx2, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_antidiagonal.mpr (zero_add m))).elim
  ext m
  by_cases hdm : monoDeg m = d
  · rw [← hAB, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hmul_deg A P m hP hdm,
      hmul_deg B Q m hQ hdm, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
  · have hzero : ∀ {F : MvPolynomial (Fin n) K}, IsHomogDeg d F → F.coeff m = 0 :=
      fun hF => by by_contra hnz; exact hdm (hF m (MvPolynomial.mem_support_iff.mpr hnz))
    rw [hzero hR, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, hzero hP, hzero hQ, mul_zero, mul_zero, add_zero]

/-- In any `QuadraticDepth4Id K n 3`, for any factor `P ∈ T_i` and `Q ∈ T_j` (`i ≠ j`),
the product of factors of the third term `T_r` lies in `Ideal.span {P, Q}`. -/
private theorem quad_k3_third_prod_mem_ideal {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 3)
    {i j r : Fin 3} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    {P Q : MvPolynomial (Fin n) K}
    (hP : P ∈ (I.terms i).factors) (hQ : Q ∈ (I.terms j).factors) :
    (I.terms r).factors.prod ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K)) := by
  have hsum3 := sum3_perm (fun t => (I.terms t).evalTerm) I.sum_eq_zero hij hir hjr
  have hTi_mem : (I.terms i).evalTerm ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K)) := by
    obtain ⟨u, hu⟩ := (I.terms i).dvd_evalTerm hP
    rw [hu, mul_comm]
    exact Ideal.mul_mem_left _ u (Ideal.subset_span (Set.mem_insert P _))
  have hTj_mem : (I.terms j).evalTerm ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K)) := by
    obtain ⟨v, hv⟩ := (I.terms j).dvd_evalTerm hQ
    rw [hv, mul_comm]
    exact Ideal.mul_mem_left _ v (Ideal.subset_span (Set.mem_insert_of_mem P (Set.mem_singleton Q)))
  have hTr_mem : (I.terms r).evalTerm ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K)) := by
    rw [eq_neg_of_add_eq_zero_right hsum3]
    exact Submodule.neg_mem _ (Submodule.add_mem _ hTi_mem hTj_mem)
  have hprod_eq : (I.terms r).factors.prod = C (I.terms r).coeff⁻¹ * (I.terms r).evalTerm := by
    simp [QuadProductTerm.evalTerm, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (I.terms r).coeff_ne_zero]
  rw [hprod_eq]
  exact Ideal.mul_mem_left _ _ hTr_mem

/-- **Prime-Pair Quadratic Sylvester–Gallai Theorem for Homogeneous `k = 3`:**
In any homogeneous degree-2 `QuadraticDepth4Id K n 3`, whenever `P ∈ (I.terms i).factors`
and `Q ∈ (I.terms j).factors` (`i ≠ j`) generate a **prime ideal** `Ideal.span {P, Q}`,
there exists a factor `R ∈ (I.terms r).factors` (third term) that lies literally in
`Submodule.span K {P, Q}` (`R = C α * P + C β * Q`). -/
theorem quad_k3_prime_pair_sg_triple {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 3)
    (hhom2 : ∀ idx : Fin 3, ∀ F ∈ (I.terms idx).factors, IsHomogDeg 2 F)
    {i j r : Fin 3} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    {P Q : MvPolynomial (Fin n) K}
    (hP : P ∈ (I.terms i).factors) (hQ : Q ∈ (I.terms j).factors)
    (hprime : (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K))).IsPrime) :
    ∃ R ∈ (I.terms r).factors, ∃ α β : K, R = C α * P + C β * Q := by
  have hprod := quad_k3_third_prod_mem_ideal I hij hir hjr hP hQ
  obtain ⟨R, hR, hRmem⟩ : ∃ R ∈ (I.terms r).factors,
      R ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K)) := by
    simpa using (hprime.multiset_prod_mem_iff_exists_mem ((I.terms r).factors : Multiset _)).mp
      (by simpa using hprod)
  obtain ⟨α, β, hEq⟩ := homog_deg_ideal_span_eq_linear_span
    (hhom2 i P hP) (hhom2 j Q hQ) (hhom2 r R hR) hRmem
  exact ⟨R, hR, α, β, hEq⟩

/-- **Peleg–Shpilka Linear-Pivot Structure Theorem for Mixed Quadratic `k = 3` Identities**
([Peleg and Shpilka][PelegShpilka2021]):
In any simple `QuadraticDepth4Id K n 3` over any field `K`, for any linear factor
`L ∈ (I.terms i).factors` (`L.totalDegree = 1`) and any factor `Q ∈ (I.terms j).factors`
(`j ≠ i`), one of four algebraic outcomes holds:
1. *(Constant modulo `L`)* `∃ γ M, Q = C γ + L * M`; OR
2. *(Associated modulo `L` — Quadratic SG relation)* `∃ R ∈ T_r, ∃ α ≠ 0, M,
   Q = C α * R + L * M`; OR
3. *(Degree-2 factor of `T_r` splits through `Q` modulo `L`)* `∃ R ∈ T_r, ∃ U M,
   U.totalDegree = 1 ∧ R = Q * U + L * M`; OR
4. *(Quadratic `Q` splits modulo `L` into two degree-1 factors dividing factors of `T_r`)*
   `∃ F1 F2 R1 R2, R1 ∈ T_r ∧ R2 ∈ T_r ∧ F1.totalDegree = 1 ∧ F2.totalDegree = 1 ∧
   L ∣ (Q - F1 * F2) ∧ (∃ M1, F1 ∣ (R1 + L * M1)) ∧ (∃ M2, F2 ∣ (R2 + L * M2))`. -/
theorem quad_k3_linear_pivot_dichotomy {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 3) (hS : I.IsSimple)
    {i j r : Fin 3} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    {L Q : MvPolynomial (Fin n) K}
    (hL : L ∈ (I.terms i).factors) (hLdeg : L.totalDegree = 1)
    (hQ : Q ∈ (I.terms j).factors) :
    (∃ (γ : K) (M : MvPolynomial (Fin n) K), Q = C γ + L * M) ∨
    (∃ R ∈ (I.terms r).factors, ∃ (α : K) (M : MvPolynomial (Fin n) K),
      α ≠ 0 ∧ Q = C α * R + L * M) ∨
    (∃ R ∈ (I.terms r).factors, ∃ (U M : MvPolynomial (Fin n) K),
      U.totalDegree = 1 ∧ R = Q * U + L * M) ∨
    (∃ (F1 F2 : MvPolynomial (Fin n) K) (R1 R2 : MvPolynomial (Fin n) K),
      R1 ∈ (I.terms r).factors ∧ R2 ∈ (I.terms r).factors ∧
      F1.totalDegree = 1 ∧ F2.totalDegree = 1 ∧
      L ∣ (Q - F1 * F2) ∧
      (∃ M1, F1 ∣ (R1 + L * M1)) ∧ (∃ M2, F2 ∣ (R2 + L * M2))) := by
  obtain ⟨a, c, L0, hc, hL0_no, hL0_deg, hL_eq⟩ := exists_linear_pivot hLdeg
  let A : MvPolynomial (Fin n) K := -(C c⁻¹ * L0)
  have hA_deg : A.totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_neg]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hL0_deg)
  let φ := substLinear a A
  have hker : ∀ f, φ f = 0 ↔ L ∣ f := substLinear_eq_zero_iff_dvd hc hL0_no hL_eq
  have hdiff_L : ∀ f, ∃ M, f - φ f = L * M := dvd_sub_substLinear hc hL_eq
  have hφQ_ne0 : φ Q ≠ 0 := k3_substLinear_ne_zero hS hij hL hQ hker
  have hφQ_deg_le : (φ Q).totalDegree ≤ 2 :=
    (totalDegree_substLinear_le hA_deg Q).trans ((I.terms j).factors_quad Q hQ).2.2
  have hφQ_dvd_prod := k3_substLinear_dvd_prod hij hir hjr hL hQ hker
  by_cases h0 : (φ Q).totalDegree = 0
  · left
    obtain ⟨M, hM⟩ := hdiff_L Q
    refine ⟨(φ Q).coeff 0, M, ?_⟩
    rw [← MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0]
    linear_combination hM
  · by_cases hirr : Irreducible (φ Q)
    · obtain ⟨R, hR_mem, u, hu⟩ := exists_mem_dvd_of_prime_dvd_map_prod
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr) φ hφQ_dvd_prod
      have hφR_ne0 : φ R ≠ 0 := k3_substLinear_ne_zero hS hir hL hR_mem hker
      have hφR_deg_le : (φ R).totalDegree ≤ 2 :=
        (totalDegree_substLinear_le hA_deg R).trans ((I.terms r).factors_quad R hR_mem).2.2
      have hu_ne0 : u ≠ 0 := fun h => hφR_ne0 (by simpa [h] using hu)
      have hsum_deg := MvPolynomial.totalDegree_mul_of_isDomain hφQ_ne0 hu_ne0
      rw [← hu] at hsum_deg
      by_cases hu0 : u.totalDegree = 0
      · right; left
        let α : K := u.coeff 0
        have hCu : u = C α := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu0
        have hc0 : α ≠ 0 := fun h => hu_ne0 (by simpa [h] using hCu)
        have hφ_sub : φ (Q - C α⁻¹ * R) = 0 := by
          rw [map_sub, map_mul, algHom_C, algebraMap_eq, hu, hCu, mul_left_comm, ← map_mul,
            inv_mul_cancel₀ hc0, map_one, mul_one, sub_self]
        obtain ⟨M, hM⟩ := (hker _).mp hφ_sub
        exact ⟨R, hR_mem, α⁻¹, M, inv_ne_zero hc0, by linear_combination hM⟩
      · right; right; left
        obtain ⟨MQ, hMQ⟩ := hdiff_L Q
        obtain ⟨MR, hMR⟩ := hdiff_L R
        exact ⟨R, hR_mem, u, MR - MQ * u, by omega, by linear_combination hMR + hu - hMQ * u⟩
    · right; right; right
      have hnu : ¬ IsUnit (φ Q) := fun hu => by
        obtain ⟨k, _, hk⟩ := (isUnit_iff_exists_C_ne_zero _).mp hu
        exact h0 (hk ▸ MvPolynomial.totalDegree_C k)
      have hdeg2 : (φ Q).totalDegree = 2 := by
        have hge1 := one_le_totalDegree_of_not_isUnit hφQ_ne0 hnu
        by_cases h1 : (φ Q).totalDegree = 1
        · exact (hirr (irreducible_of_totalDegree_eq_one h1)).elim
        · omega
      obtain ⟨F1, F2, hF12, hF1u, hF2u⟩ : ∃ F1 F2, φ Q = F1 * F2 ∧ ¬ IsUnit F1 ∧ ¬ IsUnit F2 := by
        by_contra h; push Not at h
        exact hirr ⟨hnu, fun a b hab => by_cases Or.inl fun ha => Or.inr (h a b hab ha)⟩
      have hF1_ne0 : F1 ≠ 0 := fun h => hφQ_ne0 (by simpa [h] using hF12)
      have hF2_ne0 : F2 ≠ 0 := fun h => hφQ_ne0 (by simpa [h] using hF12)
      have hF1_ge1 := one_le_totalDegree_of_not_isUnit hF1_ne0 hF1u
      have hF2_ge1 := one_le_totalDegree_of_not_isUnit hF2_ne0 hF2u
      have hFsum := hF12 ▸ MvPolynomial.totalDegree_mul_of_isDomain hF1_ne0 hF2_ne0
      have hF1_deg : F1.totalDegree = 1 := by omega
      have hF2_deg : F2.totalDegree = 1 := by omega
      have hfac : ∀ {F : MvPolynomial (Fin n) K}, F.totalDegree = 1 → F ∣ φ Q →
          ∃ R ∈ (I.terms r).factors, ∃ M, F ∣ (R + L * M) := fun hFdeg hFdvd => by
        obtain ⟨R, hR, hFR⟩ := exists_mem_dvd_of_prime_dvd_map_prod
          (prime_of_totalDegree_eq_one hFdeg) φ (hFdvd.trans hφQ_dvd_prod)
        obtain ⟨M, hM⟩ := hdiff_L R
        exact ⟨R, hR, -M, by rwa [show R + L * -M = φ R by linear_combination hM]⟩
      obtain ⟨R1, hR1_m, hF1R1⟩ := hfac hF1_deg ⟨F2, hF12⟩
      obtain ⟨R2, hR2_m, hF2R2⟩ := hfac hF2_deg ⟨F1, by rw [mul_comm, hF12]⟩
      obtain ⟨MQ, hMQ⟩ := hdiff_L Q
      exact ⟨F1, F2, R1, R2, hR1_m, hR2_m, hF1_deg, hF2_deg, ⟨MQ, hF12 ▸ hMQ⟩, hF1R1, hF2R2⟩

/-- `totalDegree (X i - X j) = 1` for `i ≠ j`. -/
theorem totalDegree_X_sub_X {K : Type*} [Field K] {n : Nat} {i j : Fin n} (hij : i ≠ j) :
    ((X i - X j : MvPolynomial (Fin n) K)).totalDegree = 1 := by
  have hne : (X i - X j : MvPolynomial (Fin n) K) ≠ 0 := fun h0 => by
    have hc := congrArg (·.coeff (Finsupp.single i 1)) h0
    simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hij.symm] at hc
  have hhom : IsHomogDeg 1 (X i - X j : MvPolynomial (Fin n) K) := by
    rw [sub_eq_add_neg]
    exact isHomogDeg_add (isHomogDeg_X i) (isHomogDeg_neg (isHomogDeg_X j))
  exact totalDegree_eq_of_isHomogDeg hne hhom

/-- `IsQuadraticFactor (X i)`. -/
theorem isQuadraticFactor_X {K : Type*} [Field K] {n : Nat} (i : Fin n) :
    IsQuadraticFactor (X i : MvPolynomial (Fin n) K) := by
  have hd : (X i : MvPolynomial (Fin n) K).totalDegree = 1 := MvPolynomial.totalDegree_X i
  exact ⟨irreducible_of_totalDegree_eq_one hd, by omega, by omega⟩

/-- `IsQuadraticFactor (X i - X j)` for `i ≠ j`. -/
theorem isQuadraticFactor_X_sub_X {K : Type*} [Field K] {n : Nat}
    {i j : Fin n} (hij : i ≠ j) :
    IsQuadraticFactor (X i - X j : MvPolynomial (Fin n) K) := by
  have hd := totalDegree_X_sub_X (K := K) hij
  exact ⟨irreducible_of_totalDegree_eq_one hd, by omega, by omega⟩

/-- Minimality for any `k = 3` identity is automatic: since every term is nonzero and
`T_0 + T_1 + T_2 = 0`, any 1-term sum is `T_i ≠ 0` and any 2-term sum is `-T_r ≠ 0`. -/
theorem isMinimal_of_k3 {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 3) : I.IsMinimal := by
  intro S hSne hSuniv hsum
  have hcard_lt : S.card < 3 := by
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSuniv⟩)
    simpa using hlt
  have hcard_pos : 0 < S.card := Finset.Nonempty.card_pos hSne
  by_cases hc1 : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
    rw [Finset.sum_singleton] at hsum
    exact (I.terms i).evalTerm_ne_zero hsum
  · have hccard : Sᶜ.card = 1 := by
      have := Finset.card_compl S; simp at this; omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hccard
    have htot := I.sum_eq_zero
    rw [← Finset.sum_add_sum_compl S, hr, Finset.sum_singleton, hsum, zero_add] at htot
    exact (I.terms r).evalTerm_ne_zero htot

/-- Pair monomial exponent `single (2r) 1 + single (2r + 1) 1` on `Fin (2 * k)`. -/
private noncomputable def cyclePairMono (k : Nat) (r : Fin k) : Fin (2 * k) →₀ Nat :=
  Finsupp.single ⟨2 * r.val, by omega⟩ 1 + Finsupp.single ⟨2 * r.val + 1, by omega⟩ 1

/-- Pair product `X (2i) * X (2i + 1)` on `Fin (2 * k)`. -/
private noncomputable def cyclePairVar (K : Type*) [Field K] (k : Nat) (i : Fin k) :
    MvPolynomial (Fin (2 * k)) K :=
  X ⟨2 * i.val, by omega⟩ * X ⟨2 * i.val + 1, by omega⟩

/-- On `n = 2k` variables `(x_0, y_0, ..., x_{k-1}, y_{k-1})`, the `i`-th irreducible degree-2
bilinear determinant `X (2i) * X (2i + 1) - X (2((i + 1) % k)) * X (2((i + 1) % k) + 1)`. -/
private noncomputable def cycleQuadPoly (K : Type*) [Field K] (k : Nat) (i : Fin k) :
    MvPolynomial (Fin (2 * k)) K :=
  cyclePairVar K k i + C (-1 : K) * cyclePairVar K k (finRotate k i)

/-- `finRotate k i ≠ i` for `k ≥ 3`. -/
private theorem finRotate_ne_self {k : Nat} (hk : 3 ≤ k) (i : Fin k) :
    finRotate k i ≠ i := by
  have : NeZero k := ⟨by omega⟩
  rw [finRotate_apply]
  intro h
  have h10 : (1 : Fin k) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have hv := congrArg Fin.val h10
  simp [Nat.mod_eq_of_lt (by omega : 1 < k)] at hv

/-- Every `cycleQuadPoly K k i` (`k ≥ 3`) is an irreducible quadratic factor over `K`. -/
private theorem cycleQuadPoly_isQuadraticFactor (K : Type*) [Field K] (k : Nat) (hk : 3 ≤ k)
    (i : Fin k) :
    IsQuadraticFactor (cycleQuadPoly K k i) := by
  have hne : (finRotate k i).val ≠ i.val := Fin.val_ne_of_ne (finRotate_ne_self hk i)
  unfold cycleQuadPoly cyclePairVar
  obtain ⟨hir, hdeg⟩ := bilinear_det_irreducible (K := K) (n := 2 * k)
    (a := ⟨2 * i.val, by omega⟩)
    (b := ⟨2 * (finRotate k i).val, by omega⟩)
    (c := ⟨2 * (finRotate k i).val + 1, by omega⟩)
    (d := ⟨2 * i.val + 1, by omega⟩)
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
    (neg_ne_zero.mpr (one_ne_zero (α := K)))
  exact ⟨hir, by omega, by omega⟩

/-- The `k`-cycle quadratic depth-4 identity `∑_{i=0}^{k-1} cycleQuadPoly K k i = 0`. -/
noncomputable def cycleQuadId (K : Type*) [Field K] (k : Nat) (hk : 3 ≤ k) :
    QuadraticDepth4Id K (2 * k) k where
  terms i := {
    coeff := 1
    coeff_ne_zero := one_ne_zero
    factors := [cycleQuadPoly K k i]
    factors_quad := fun P hP =>
      List.mem_singleton.mp hP ▸ cycleQuadPoly_isQuadraticFactor K k hk i
  }
  sum_eq_zero := by
    have hterm : ∀ i : Fin k,
        (C (1 : K) * [cycleQuadPoly K k i].prod) =
          cyclePairVar K k i - cyclePairVar K k (finRotate k i) := fun i => by
      simp [cycleQuadPoly, sub_eq_add_neg]
    change ∑ i : Fin k, (C (1 : K) * [cycleQuadPoly K k i].prod) = 0
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate k) (cyclePairVar K k), sub_self]

/-- Helper: coefficient of pair monomial `cyclePairMono k r` in `cycleQuadPoly K k i`. -/
private theorem coeff_pair_cycleQuadPoly (K : Type*) [Field K] (k : Nat) (i r : Fin k) :
    (cycleQuadPoly K k i).coeff (cyclePairMono k r) =
      (if i = r then (1 : K) else 0) - (if finRotate k i = r then (1 : K) else 0) := by
  have hinj : ∀ a b : Fin k,
      (Finsupp.single (⟨2 * a.val, by omega⟩ : Fin (2 * k)) 1 +
        Finsupp.single ⟨2 * a.val + 1, by omega⟩ 1 =
      Finsupp.single ⟨2 * b.val, by omega⟩ 1 +
        Finsupp.single ⟨2 * b.val + 1, by omega⟩ 1) ↔ a = b := fun a b => by
    rw [single_add_single_eq_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp [Fin.ext_iff] at h ⊢ <;> omega
    · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
  simp only [cycleQuadPoly, cyclePairVar, cyclePairMono, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, MvPolynomial.coeff_C_mul, coeff_pair_X_mul_X]
  rw [if_congr (hinj i r) rfl rfl, if_congr (hinj (finRotate k i) r) rfl rfl]
  ring

/-- **Infinite `k`-Cycle Rank Family Over Every Field `K`:**
For every field `K` and every `k ≥ 3`, `cycleQuadId K k hk` is a simple, minimal
quadratic depth-4 identity of top fan-in `k` with exact `factorRank = k - 1`
(attaining `single_factor_rank_le_k_sub_one`). -/
theorem cycle_quadratic_rank_k_sub_one (K : Type*) [Field K] (k : Nat) (hk : 3 ≤ k) :
    (cycleQuadId K k hk).IsSimpleMinimal ∧ (cycleQuadId K k hk).factorRank = k - 1 := by
  have : NeZero k := ⟨by omega⟩
  have hS : (cycleQuadId K k hk).IsSimple := by
    intro P hPir hAll
    have hd : ∀ i : Fin k, Associated P (cycleQuadPoly K k i) := fun i =>
      hPir.associated_of_dvd (cycleQuadPoly_isQuadraticFactor K k hk i).1
        (by simpa [cycleQuadId, QuadProductTerm.evalTerm] using hAll i)
    obtain ⟨c, hc, hEq⟩ := associated_iff_exists_C_ne_zero.mp ((hd 0).symm.trans (hd 1))
    have hcoeff := congrArg (·.coeff (cyclePairMono k 0)) hEq
    have h10 : (1 : Fin k) ≠ 0 := by
      intro h; have hv := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < k)] at hv
    have h20 : (1 + 1 : Fin k) ≠ 0 := by
      intro h; have hv := congrArg Fin.val h
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k),
        Nat.mod_eq_of_lt (by omega : 2 < k)] at hv
    rw [MvPolynomial.coeff_C_mul, coeff_pair_cycleQuadPoly, coeff_pair_cycleQuadPoly,
      finRotate_apply, finRotate_apply, zero_add] at hcoeff
    simp only [h10, h20, ↓reduceIte, sub_zero, mul_one] at hcoeff
    exact hc hcoeff.symm
  have hM : (cycleQuadId K k hk).IsMinimal := by
    intro S hSne hSuniv hsum
    have hex_edge : ∃ i ∈ S, finRotate k i ∉ S := by
      by_contra hall
      push Not at hall
      obtain ⟨i0, hi0⟩ := hSne
      have hreach : ∀ t : Nat, i0 + Fin.ofNat k t ∈ S := by
        intro t
        induction t with
        | zero => simpa using hi0
        | succ t ih =>
          have heq : Fin.ofNat k (t + 1) = Fin.ofNat k t + 1 := by
            ext; simp [Fin.val_add, Nat.add_mod]
          rw [heq, ← add_assoc, ← finRotate_apply]
          exact hall _ ih
      apply hSuniv
      ext x
      simp only [Finset.mem_univ, iff_true]
      simpa using hreach (x - i0).val
    obtain ⟨i, hiS, hnextNotS⟩ := hex_edge
    let r : Fin k := finRotate k i
    have hc := congrArg (·.coeff (cyclePairMono k r)) hsum
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hc
    have hterm : ∀ j : Fin k,
        (((cycleQuadId K k hk).terms j).evalTerm).coeff (cyclePairMono k r) =
          (if j = r then (1 : K) else 0) - (if finRotate k j = r then (1 : K) else 0) :=
      fun j => by
        simpa [cycleQuadId, QuadProductTerm.evalTerm] using coeff_pair_cycleQuadPoly K k j r
    simp_rw [hterm] at hc
    rw [Finset.sum_sub_distrib] at hc
    simp only [r, (finRotate k).injective.eq_iff, Finset.sum_ite_eq',
      hiS, hnextNotS, ↓reduceIte, zero_sub] at hc
    exact neg_ne_zero.mpr one_ne_zero hc
  have hle : (cycleQuadId K k hk).factorRank ≤ k - 1 :=
    single_factor_rank_le_k_sub_one (by omega) (cycleQuadId K k hk) (fun _ => rfl)
  let v : Fin (k - 1) → MvPolynomial (Fin (2 * k)) K :=
    fun j => cycleQuadPoly K k ⟨j.val, by omega⟩
  have hv_lin : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hind : ∀ t : Nat, (ht : t < k - 1) → g ⟨t, ht⟩ = 0 := fun t =>
      Nat.strong_induction_on t fun t ih ht => by
        let r : Fin k := ⟨t, by omega⟩
        have hc := congrArg (·.coeff (cyclePairMono k r)) hg
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hc
        rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin (k - 1))] at hc
        · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_pair_cycleQuadPoly] at hc
          have hne : finRotate k r ≠ r := finRotate_ne_self hk r
          simp only [r, hne, ↓reduceIte, sub_zero, mul_one] at hc
          exact hc
        · intro j _ hjt
          rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_pair_cycleQuadPoly]
          have hj_ne : (⟨j.val, by omega⟩ : Fin k) ≠ r :=
            fun h => hjt (Fin.ext (by simpa [r] using congrArg Fin.val h))
          by_cases hnext : finRotate k ⟨j.val, by omega⟩ = r
          · have hlt : j.val < t := by
              have hv := congrArg Fin.val hnext
              rw [finRotate_apply] at hv
              simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k),
                Nat.mod_eq_of_lt (by omega : j.val + 1 < k), r] at hv
              omega
            rw [show g j = 0 from ih j.val hlt j.isLt, zero_mul]
          · simp only [hj_ne, hnext, ↓reduceIte, sub_self, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    exact fun j => hind j.val j.isLt
  have hge : k - 1 ≤ (cycleQuadId K k hk).factorRank := by
    have hsub : Submodule.span K (Set.range v) ≤ (cycleQuadId K k hk).factorSpan := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨⟨j.val, by omega⟩, List.mem_singleton_self _⟩
    have : Module.Finite K (cycleQuadId K k hk).factorSpan := by
      unfold QuadraticDepth4Id.factorSpan
      rw [← (cycleQuadId K k hk).coe_allFactorsFinset]
      exact Module.Finite.span_of_finite K (Finset.finite_toSet _)
    have h1 := Submodule.finrank_mono hsub
    rwa [finrank_span_eq_card hv_lin, Fintype.card_fin] at h1
  exact ⟨⟨hS, hM⟩, le_antisymm hle hge⟩

/-- **Gupta's Polynomial Rank-Bound Predicate for Quadratic Depth-4 Identities:**
There exist constants `C` and `c ≥ 1` such that every simple minimal quadratic depth-4
identity of top fan-in `k ≥ 2` over `K[x_0, ..., x_{n-1}]` satisfies
`I.factorRank ≤ C * k ^ c` (strengthening the transcendence-degree bound of
[Gupta, Conjecture 1][Gupta2014] to a polynomial `K`-linear factor-span bound). -/
@[expose] def HasPolyRankBound (K : Type*) [Field K] : Prop :=
  ∃ (C c : Nat), 1 ≤ c ∧ ∀ (n k : Nat), 2 ≤ k →
    ∀ (I : QuadraticDepth4Id K n k), I.IsSimpleMinimal → I.factorRank ≤ C * k ^ c

end Cslib.Circuits.Arithmetic.DepthFour
