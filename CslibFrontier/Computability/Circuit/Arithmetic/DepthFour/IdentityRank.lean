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
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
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
    monoDeg m = ∑ i : Fin n, m i := by
  unfold monoDeg
  exact Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)

/-- `monoDeg` is additive on exponent vectors. -/
theorem monoDeg_add {n : Nat} (u v : Fin n →₀ Nat) :
    monoDeg (u + v) = monoDeg u + monoDeg v := by
  unfold monoDeg
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]

/-- `monoDeg 0 = 0`. -/
theorem monoDeg_zero {n : Nat} : monoDeg (0 : Fin n →₀ Nat) = 0 := by
  simp [monoDeg]

/-- `monoDeg (Finsupp.single i k) = k`. -/
theorem monoDeg_single {n : Nat} (i : Fin n) (k : Nat) :
    monoDeg (Finsupp.single i k) = k := by
  unfold monoDeg
  rw [Finsupp.sum_single_index rfl]

/-- `monoDeg m = 0 ↔ m = 0`. -/
theorem monoDeg_eq_zero_iff {n : Nat} (m : Fin n →₀ Nat) :
    monoDeg m = 0 ↔ m = 0 := by
  constructor
  · intro h
    ext i
    have hle : m i ≤ monoDeg m := by
      unfold monoDeg
      by_cases hi : i ∈ m.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      · simp [Finsupp.notMem_support_iff.mp hi]
    simp only [Finsupp.zero_apply]
    omega
  · rintro rfl
    exact monoDeg_zero

/-- Every monomial in `p.support` has `monoDeg m ≤ p.totalDegree`. -/
theorem monoDeg_le_totalDegree {K : Type*} [CommSemiring K] {n : Nat}
    {p : MvPolynomial (Fin n) K} {m : Fin n →₀ Nat} (hm : m ∈ p.support) :
    monoDeg m ≤ p.totalDegree :=
  Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm

/-- Every nonzero polynomial has a monomial in its support realizing `p.totalDegree`. -/
theorem exists_mem_support_totalDegree {K : Type*} [CommSemiring K] {n : Nat}
    {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) :
    ∃ m ∈ p.support, monoDeg m = p.totalDegree := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support monoDeg hne
  refine ⟨m, hm, le_antisymm (monoDeg_le_totalDegree hm) ?_⟩
  exact Finset.sup_le fun u hu => hmax u hu

/-- Exact characterization of units in `MvPolynomial (Fin n) K`: nonzero constants. -/
theorem isUnit_iff_exists_C_ne_zero {K : Type*} [Field K] {n : Nat}
    (p : MvPolynomial (Fin n) K) :
    IsUnit p ↔ ∃ c : K, c ≠ 0 ∧ p = C c := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : MvPolynomial (Fin n) K) *
        ((u⁻¹ : (MvPolynomial (Fin n) K)ˣ) : MvPolynomial (Fin n) K)).totalDegree = 0 := by
      simp
    have hu0 : (u : MvPolynomial (Fin n) K) ≠ 0 := u.ne_zero
    have hv0 : ((u⁻¹ : (MvPolynomial (Fin n) K)ˣ) : MvPolynomial (Fin n) K) ≠ 0 := u⁻¹.ne_zero
    rw [MvPolynomial.totalDegree_mul_of_isDomain hu0 hv0] at h1
    have hd0 : (u : MvPolynomial (Fin n) K).totalDegree = 0 := by omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
    refine ⟨(u : MvPolynomial (Fin n) K).coeff 0, ?_, hC⟩
    intro hc0
    rw [hc0, map_zero] at hC
    exact hu0 hC
  · rintro ⟨c, hc, rfl⟩
    exact (Units.mk0 c hc).map (C : K →+* MvPolynomial (Fin n) K).toMonoidHom |>.isUnit

/-- Exact characterization of associates in `MvPolynomial (Fin n) K`: nonzero scalar multiples. -/
theorem associated_iff_exists_C_ne_zero {K : Type*} [Field K] {n : Nat}
    {p q : MvPolynomial (Fin n) K} :
    Associated p q ↔ ∃ c : K, c ≠ 0 ∧ q = C c * p := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨c, hc, hu⟩ := (isUnit_iff_exists_C_ne_zero (u : MvPolynomial (Fin n) K)).mp u.isUnit
    exact ⟨c, hc, by rw [hu, mul_comm]⟩
  · rintro ⟨c, hc, rfl⟩
    have hu : IsUnit (C c : MvPolynomial (Fin n) K) :=
      (isUnit_iff_exists_C_ne_zero _).mpr ⟨c, hc, rfl⟩
    obtain ⟨u, huEq⟩ := hu
    exact ⟨u, by rw [huEq, mul_comm]⟩

/-- Any non-unit nonzero polynomial has `1 ≤ p.totalDegree`. -/
theorem one_le_totalDegree_of_not_isUnit {K : Type*} [Field K] {n : Nat}
    {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) (hnu : ¬ IsUnit p) :
    1 ≤ p.totalDegree := by
  by_contra h
  have hd0 : p.totalDegree = 0 := by omega
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hC; exact hp hC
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
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  · have hL0 : L ≠ 0 := by intro h0; subst h0; simp at hL
    have hsum := MvPolynomial.totalDegree_mul_of_isDomain hL0 hq
    have hq0 : q.totalDegree = 0 := by omega
    refine ⟨q.coeff 0, ?_⟩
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

/-- Any polynomial `R` with no `a`-dependence (`∀ m ∈ R.support, m a = 0`) is fixed
by `substLinear a A`. -/
private theorem substLinear_eq_self_of_no_var {K : Type*} [Field K] {n : Nat}
    (a : Fin n) (A R : MvPolynomial (Fin n) K)
    (hR : ∀ m ∈ R.support, m a = 0) :
    substLinear a A R = R := by
  classical
  rw [R.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hja : j ≠ a := by
    intro hEq
    subst hEq
    exact (Finsupp.mem_support_iff.mp hj) (hR m hm)
  rw [map_pow, substLinear_X_ne hja]

/-- **Fundamental Remainder Divisibility Lemma:**
For every `f : MvPolynomial (Fin n) K`, `(X a - A) ∣ (f - substLinear a A f)`. -/
private theorem sub_substLinear_dvd {K : Type*} [Field K] {n : Nat}
    (a : Fin n) (A f : MvPolynomial (Fin n) K) :
    (X a - A) ∣ (f - substLinear a A f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hC : substLinear a A (C c) = C c := by simp [substLinear]
    rw [hC, sub_self]
    exact dvd_zero _
  | add p q hp hq =>
    rw [map_add]
    have heq : (p + q) - (substLinear a A p + substLinear a A q) =
        (p - substLinear a A p) + (q - substLinear a A q) := by ring
    rw [heq]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul]
    by_cases hja : j = a
    · subst hja
      rw [substLinear_X_self]
      have heq : p * X j - substLinear j A p * A =
          (p - substLinear j A p) * X j + substLinear j A p * (X j - A) := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_left _ _)
    · rw [substLinear_X_ne hja]
      have heq : p * X j - substLinear a A p * X j =
          (p - substLinear a A p) * X j := by ring
      rw [heq]
      exact dvd_mul_of_dvd_left hp _

/-- **Exact Kernel Theorem for Linear Substitution:**
If `L = C c * X a + R` with `c ≠ 0` and `R` independent of `X a`, then for
`A = -(C c⁻¹ * R)`, we have `substLinear a A f = 0 ↔ L ∣ f`. -/
private theorem substLinear_eq_zero_iff_dvd {K : Type*} [Field K] {n : Nat}
    {a : Fin n} {c : K} (hc : c ≠ 0) {R L : MvPolynomial (Fin n) K}
    (hR : ∀ m ∈ R.support, m a = 0) (hL : L = C c * X a + R)
    (f : MvPolynomial (Fin n) K) :
    substLinear a (-(C c⁻¹ * R)) f = 0 ↔ L ∣ f := by
  let A : MvPolynomial (Fin n) K := -(C c⁻¹ * R)
  have hLfac : L = C c * (X a - A) := by
    rw [hL]
    change C c * X a + R = C c * (X a - -(C c⁻¹ * R))
    have hcc : (C c : MvPolynomial (Fin n) K) * C c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    calc C c * X a + R
        = C c * X a + (C c * C c⁻¹) * R := by rw [hcc, one_mul]
      _ = C c * (X a - -(C c⁻¹ * R)) := by ring
  have hφA : substLinear a A A = A := by
    have hφR := substLinear_eq_self_of_no_var a A R hR
    dsimp only [A]
    rw [map_neg, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, hφR]
  have hφL : substLinear a A L = 0 := by
    rw [hLfac, map_mul, map_sub, substLinear_X_self, hφA, sub_self, mul_zero]
  constructor
  · intro h0
    have hdvd := sub_substLinear_dvd a A f
    rw [h0, sub_zero] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨C c⁻¹ * q, ?_⟩
    rw [hLfac]
    have hcc : (C c : MvPolynomial (Fin n) K) * C c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    calc f = (X a - A) * q := hq
      _ = (C c * C c⁻¹) * ((X a - A) * q) := by rw [hcc, one_mul]
      _ = C c * (X a - A) * (C c⁻¹ * q) := by ring
  · rintro ⟨q, rfl⟩
    rw [map_mul, hφL, zero_mul]

/-- Any exponent vector `m : Fin n →₀ Nat` of degree `1` is a single unit vector
`Finsupp.single a 1`. -/
theorem finsupp_eq_single_of_monoDeg_one {n : Nat} {m : Fin n →₀ Nat}
    (h1 : monoDeg m = 1) : ∃ a : Fin n, m = Finsupp.single a 1 := by
  have hmne : m ≠ 0 := fun h => by rw [h, monoDeg_zero] at h1; omega
  obtain ⟨a, ha⟩ : ∃ a : Fin n, m a ≠ 0 := by
    by_contra hall; push Not at hall; exact hmne (Finsupp.ext hall)
  have hma1 : m a = 1 := by
    have hle : m a ≤ monoDeg m := by
      unfold monoDeg
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr ha)
    omega
  refine ⟨a, ?_⟩
  ext j
  by_cases hja : j = a
  · subst hja; simp [hma1]
  · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hja)]
    by_contra hjnz
    have h2 : m a + m j ≤ monoDeg m := by
      unfold monoDeg
      have haS : a ∈ m.support := Finsupp.mem_support_iff.mpr ha
      have hjS : j ∈ m.support := Finsupp.mem_support_iff.mpr hjnz
      have hsub : ({a, j} : Finset (Fin n)) ⊆ m.support := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact haS
        · rw [Finset.mem_singleton.mp hx']; exact hjS
      have hle := Finset.sum_le_sum_of_subset (f := fun x => m x) hsub
      rw [Finset.sum_pair (Ne.symm hja)] at hle
      exact hle
    omega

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
    · subst hja; simp; omega
    · simp [hja]
  have hm'_deg : monoDeg m' = 1 := by
    have hsum := congrArg monoDeg hm_eq
    rw [monoDeg_add, monoDeg_single] at hsum
    omega
  obtain ⟨b, hb⟩ := finsupp_eq_single_of_monoDeg_one hm'_deg
  exact ⟨a, b, by rw [hm_eq, hb]⟩

/-- Decompose any degree-1 polynomial `L` around a pivot variable `a` as
`L = C c * X a + R` with `c ≠ 0` and `R` independent of `X a` and `R.totalDegree ≤ 1`. -/
private theorem exists_linear_pivot {K : Type*} [Field K] {n : Nat}
    {L : MvPolynomial (Fin n) K} (hdeg : L.totalDegree = 1) :
    ∃ (a : Fin n) (c : K) (R : MvPolynomial (Fin n) K),
      c ≠ 0 ∧ (∀ m ∈ R.support, m a = 0) ∧
      R.totalDegree ≤ 1 ∧ L = C c * X a + R := by
  classical
  have hL0 : L ≠ 0 := by intro h0; subst h0; simp at hdeg
  obtain ⟨m, hm, hmdeg⟩ := exists_mem_support_totalDegree hL0
  rw [hdeg] at hmdeg
  obtain ⟨a, hm_eq⟩ := finsupp_eq_single_of_monoDeg_one hmdeg
  let c : K := L.coeff (Finsupp.single a 1)
  have hc : c ≠ 0 := by
    change L.coeff (Finsupp.single a 1) ≠ 0
    rw [← hm_eq]
    exact MvPolynomial.mem_support_iff.mp hm
  let R : MvPolynomial (Fin n) K := L - C c * X a
  have hR_no_a : ∀ u ∈ R.support, u a = 0 := by
    intro u hu
    by_contra hua
    have hu_in_L : u ∈ L.support := by
      by_contra huL
      have hcu : R.coeff u = -(C c * X a).coeff u := by
        simp [R, MvPolynomial.notMem_support_iff.mp huL]
      have hCX : (C c * X a).coeff u =
          if u = Finsupp.single a 1 then c else 0 := by
        rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
        by_cases h : Finsupp.single a 1 = u
        · rw [ite_eq_left h, ite_eq_left h.symm]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      rw [hCX] at hcu
      by_cases hus : u = Finsupp.single a 1
      · rw [hus] at huL
        exact huL (MvPolynomial.mem_support_iff.mpr hc)
      · rw [ite_eq_right hus, neg_zero] at hcu
        exact (MvPolynomial.mem_support_iff.mp hu) hcu
    have hdu : monoDeg u ≤ 1 := hdeg ▸ monoDeg_le_totalDegree hu_in_L
    have hdu1 : monoDeg u = 1 := by
      have hle : u a ≤ monoDeg u := by
        unfold monoDeg
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hua)
      omega
    obtain ⟨b, hu_b⟩ := finsupp_eq_single_of_monoDeg_one hdu1
    have hba : b = a := by
      by_contra hne
      have : u a = 0 := by rw [hu_b, Finsupp.single_apply, ite_eq_right hne]
      exact hua this
    have hu_eq : u = Finsupp.single a 1 := hba ▸ hu_b
    have hcoeff0 : R.coeff u = 0 := by
      rw [hu_eq]
      simp [R, c, MvPolynomial.C_mul_X_eq_monomial]
    exact (MvPolynomial.mem_support_iff.mp hu) hcoeff0
  have hR_deg : R.totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_sub L (C c * X a)) ?_
    rw [max_le_iff]
    refine ⟨by omega, ?_⟩
    rw [MvPolynomial.C_mul_X_eq_monomial]
    refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single a 1) c) ?_
    simp [Finsupp.sum_single_index]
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
  constructor
  · intro h m hm
    have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hm
    simpa [Finsupp.weight_apply, Finsupp.sum, monoDeg] using h m hmem
  · intro h m hm
    have hne : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    simpa [Finsupp.weight_apply, Finsupp.sum, monoDeg] using h hne

/-- `0` is homogeneous of any degree `d`. -/
theorem isHomogDeg_zero {K : Type*} [CommSemiring K] {n : Nat} (d : Nat) :
    IsHomogDeg d (0 : MvPolynomial (Fin n) K) := by
  intro m hm; simp at hm

/-- Sum of homogeneous polynomials of degree `d` is homogeneous of degree `d`. -/
theorem isHomogDeg_add {K : Type*} [CommSemiring K] {n : Nat} {d : Nat}
    {p q : MvPolynomial (Fin n) K} (hp : IsHomogDeg d p) (hq : IsHomogDeg d q) :
    IsHomogDeg d (p + q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hp m h1
  · exact hq m h2

/-- Scalar multiple `C c * p` preserves homogeneity of degree `d`. -/
theorem isHomogDeg_C_mul {K : Type*} [CommRing K] {n : Nat} {d : Nat}
    (c : K) {p : MvPolynomial (Fin n) K} (hp : IsHomogDeg d p) :
    IsHomogDeg d (C c * p) := by
  intro m hm
  have hm' : m ∈ p.support := by
    by_contra hnot
    have h0 : (C c * p).coeff m = 0 := by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnot, mul_zero]
    exact (MvPolynomial.mem_support_iff.mp hm) h0
  exact hp m hm'

/-- Negation preserves homogeneity of degree `d`. -/
theorem isHomogDeg_neg {K : Type*} [CommRing K] {n : Nat} {d : Nat}
    {p : MvPolynomial (Fin n) K} (hp : IsHomogDeg d p) :
    IsHomogDeg d (-p) := by
  have : -p = C (-1 : K) * p := by simp
  rw [this]
  exact isHomogDeg_C_mul (-1) hp

/-- `X i` is homogeneous of degree `1`. -/
theorem isHomogDeg_X {K : Type*} [Field K] {n : Nat} (i : Fin n) :
    IsHomogDeg 1 (X i : MvPolynomial (Fin n) K) := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  rw [hm, monoDeg_single]

/-- Product of degree-`d₁` and degree-`d₂` homogeneous polynomials is homogeneous of degree
`d₁ + d₂`. -/
theorem isHomogDeg_mul {K : Type*} [CommSemiring K] {n : Nat} {d1 d2 : Nat}
    {p q : MvPolynomial (Fin n) K} (hp : IsHomogDeg d1 p) (hq : IsHomogDeg d2 q) :
    IsHomogDeg (d1 + d2) (p * q) := by
  intro m hm
  have hnz := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_mul] at hnz
  obtain ⟨⟨u, v⟩, huv, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have hu : u ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hterm)
  have hv : v ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hterm)
  rw [← Finset.mem_antidiagonal.mp huv, monoDeg_add, hp u hu, hq v hv]

/-- `1` is homogeneous of degree `0`. -/
theorem isHomogDeg_one {K : Type*} [CommSemiring K] {n : Nat} :
    IsHomogDeg 0 (1 : MvPolynomial (Fin n) K) := by
  intro m hm
  have h1 : (1 : MvPolynomial (Fin n) K) = MvPolynomial.monomial 0 1 := rfl
  rw [h1] at hm
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm), monoDeg_zero]

/-- Powers of a degree-`d` homogeneous polynomial are homogeneous of degree `e * d`. -/
theorem isHomogDeg_pow {K : Type*} [CommSemiring K] {n d : Nat}
    {p : MvPolynomial (Fin n) K} (hp : IsHomogDeg d p) (e : Nat) :
    IsHomogDeg (e * d) (p ^ e) := by
  induction e with
  | zero => simpa using isHomogDeg_one
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isHomogDeg_mul ih hp

/-- Any homogeneous polynomial of positive degree `d ≥ 1` vanishes at the origin `0`. -/
theorem eval_zero_of_isHomogDeg_pos {K : Type*} [CommSemiring K] {n d : Nat}
    (hd : 1 ≤ d) {p : MvPolynomial (Fin n) K} (hp : IsHomogDeg d p) :
    MvPolynomial.eval 0 p = 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  by_contra hNe
  have hm : (0 : Fin n →₀ Nat) ∈ p.support := MvPolynomial.mem_support_iff.mpr hNe
  have h0 := hp 0 hm
  rw [monoDeg_zero] at h0
  omega

/-- Nonzero homogeneous polynomial of degree `d` has `totalDegree = d`. -/
theorem totalDegree_eq_of_isHomogDeg {K : Type*} [CommSemiring K] {n : Nat} {d : Nat}
    {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) (hh : IsHomogDeg d p) :
    p.totalDegree = d := by
  obtain ⟨m, hm, hd⟩ := exists_mem_support_totalDegree hp
  rw [← hd, hh m hm]

/-- `substLinear a A` preserves homogeneity of degree `1` whenever `A` is homogeneous of
degree `1`. -/
private theorem substLinear_isHomogDeg_one {K : Type*} [Field K] {n : Nat}
    {a : Fin n} {A p : MvPolynomial (Fin n) K}
    (hA : IsHomogDeg 1 A) (hp : IsHomogDeg 1 p) :
    IsHomogDeg 1 (substLinear a A p) := by
  classical
  rw [p.as_sum, map_sum]
  intro m hm
  have hnz := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_sum] at hnz
  obtain ⟨u, hu, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have hdu : monoDeg u = 1 := hp u hu
  obtain ⟨j, hu_eq⟩ := finsupp_eq_single_of_monoDeg_one hdu
  rw [hu_eq, ← MvPolynomial.C_mul_X_eq_monomial, map_mul] at hterm
  have hC : substLinear a A (C (p.coeff (Finsupp.single j 1))) =
      C (p.coeff (Finsupp.single j 1)) := by simp [substLinear]
  rw [hC] at hterm
  have hm' : m ∈ (C (p.coeff (Finsupp.single j 1)) * substLinear a A (X j)).support :=
    MvPolynomial.mem_support_iff.mpr hterm
  by_cases hja : j = a
  · subst hja
    rw [substLinear_X_self] at hm'
    exact isHomogDeg_C_mul _ hA m hm'
  · rw [substLinear_X_ne hja] at hm'
    exact isHomogDeg_C_mul _ (isHomogDeg_X j) m hm'

/-- `substLinear a A` preserves `totalDegree ≤ d` whenever `A.totalDegree ≤ 1`. -/
private theorem totalDegree_substLinear_le {K : Type*} [Field K] {n : Nat}
    {a : Fin n} {A : MvPolynomial (Fin n) K} (hA : A.totalDegree ≤ 1)
    (p : MvPolynomial (Fin n) K) :
    (substLinear a A p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  simp_rw [map_pow]
  have hprod : (∏ x ∈ m.support, substLinear a A (X x) ^ m x).totalDegree ≤
      ∑ x ∈ m.support, (substLinear a A (X x) ^ m x).totalDegree :=
    MvPolynomial.totalDegree_finsetProd _ _
  refine le_trans hprod ?_
  have hsum_le : (∑ x ∈ m.support, (substLinear a A (X x) ^ m x).totalDegree) ≤ monoDeg m := by
    unfold monoDeg
    rw [Finsupp.sum]
    refine Finset.sum_le_sum fun x _ => ?_
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    by_cases hxa : x = a
    · subst hxa
      rw [substLinear_X_self]
      calc m x * A.totalDegree ≤ m x * 1 := Nat.mul_le_mul_left _ hA
        _ = m x := mul_one _
    · rw [substLinear_X_ne hxa, MvPolynomial.totalDegree_X, mul_one]
  exact le_trans hsum_le (monoDeg_le_totalDegree hm)

/-- Helper: decomposing a polynomial of `totalDegree ≤ 1` with respect to a variable `a`. -/
private theorem decomp_deg_le_one_var {K : Type*} [Field K] {n : Nat}
    (a : Fin n) (f : MvPolynomial (Fin n) K) (hf : f.totalDegree ≤ 1) :
    ∃ (c : K) (f0 : MvPolynomial (Fin n) K),
      (∀ m ∈ f0.support, m a = 0) ∧ f0.totalDegree ≤ 1 ∧ f = C c * X a + f0 := by
  classical
  let c : K := f.coeff (Finsupp.single a 1)
  let f0 : MvPolynomial (Fin n) K := f - C c * X a
  have hf0_no : ∀ m ∈ f0.support, m a = 0 := by
    intro m hm
    by_contra hma
    have hm_f : m ∈ f.support := by
      by_contra hnot
      have hcf : f0.coeff m = -(C c * X a).coeff m := by
        simp [f0, MvPolynomial.notMem_support_iff.mp hnot]
      have hCX : (C c * X a).coeff m =
          if m = Finsupp.single a 1 then c else 0 := by
        rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
        by_cases h : Finsupp.single a 1 = m
        · rw [ite_eq_left h, ite_eq_left h.symm]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      rw [hCX] at hcf
      by_cases hms : m = Finsupp.single a 1
      · rw [hms] at hnot
        have hc0 : c = 0 := MvPolynomial.notMem_support_iff.mp hnot
        rw [ite_eq_left hms, hc0, neg_zero] at hcf
        exact (MvPolynomial.mem_support_iff.mp hm) hcf
      · rw [ite_eq_right hms, neg_zero] at hcf
        exact (MvPolynomial.mem_support_iff.mp hm) hcf
    have hdm : monoDeg m ≤ 1 := le_trans (monoDeg_le_totalDegree hm_f) hf
    have hdm1 : monoDeg m = 1 := by
      have hle : m a ≤ monoDeg m := by
        unfold monoDeg
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hma)
      omega
    obtain ⟨b, hm_b⟩ := finsupp_eq_single_of_monoDeg_one hdm1
    have hba : b = a := by
      by_contra hne
      have : m a = 0 := by rw [hm_b, Finsupp.single_apply, ite_eq_right hne]
      exact hma this
    have hm_eq : m = Finsupp.single a 1 := hba ▸ hm_b
    have h0 : f0.coeff m = 0 := by
      rw [hm_eq]; simp [f0, c, MvPolynomial.C_mul_X_eq_monomial]
    exact (MvPolynomial.mem_support_iff.mp hm) h0
  have hf0_deg : f0.totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_sub f (C c * X a)) ?_
    rw [max_le_iff]
    refine ⟨hf, ?_⟩
    rw [MvPolynomial.C_mul_X_eq_monomial]
    refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single a 1) c) ?_
    simp [Finsupp.sum_single_index]
  exact ⟨c, f0, hf0_no, hf0_deg, by simp [f0]⟩

/-- Helper: `coeff (Finsupp.single a 2) (P)` for `P = X a * X d + C s * (X b * X c)`. -/
private theorem bilinear_det_homog_deg2 {K : Type*} [Field K] {n : Nat}
    {a b c d : Fin n} (s : K) :
    IsHomogDeg 2 ((X a * X d + C s * (X b * X c)) : MvPolynomial (Fin n) K) := by
  refine isHomogDeg_add (isHomogDeg_mul (isHomogDeg_X a) (isHomogDeg_X d)) ?_
  exact isHomogDeg_C_mul s (isHomogDeg_mul (isHomogDeg_X b) (isHomogDeg_X c))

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
    have hu : (Finsupp.single u 1 + Finsupp.single v 1 : Fin n →₀ Nat) u =
        (Finsupp.single i 1 + Finsupp.single j 1 : Fin n →₀ Nat) u := congrArg (fun f => f u) h
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hu
    by_cases hui : u = i
    · left
      refine ⟨hui, ?_⟩
      subst hui
      have h' : Finsupp.single v 1 = Finsupp.single j 1 := by
        have := congrArg (fun f => f - Finsupp.single u 1) h
        simpa using this
      have hv := congrArg (fun f => f v) h'
      simp only [Finsupp.single_eq_same] at hv
      by_contra hvj
      rw [Finsupp.single_apply, ite_eq_right (Ne.symm hvj)] at hv
      omega
    · right
      have huj : u = j := by
        by_contra hne
        simp only [Finsupp.single_apply, ite_eq_right (Ne.symm hui),
          ite_eq_right (Ne.symm hne)] at hu
        by_cases hvu : v = u <;> simp [hvu] at hu
      refine ⟨huj, ?_⟩
      subst huj
      have h' : Finsupp.single v 1 = Finsupp.single i 1 := by
        have := congrArg (fun f => f - Finsupp.single u 1) h
        simpa [add_comm] using this
      have hv := congrArg (fun f => f v) h'
      simp only [Finsupp.single_eq_same] at hv
      by_contra hvi
      rw [Finsupp.single_apply, ite_eq_right (Ne.symm hvi)] at hv
      omega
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
  let P : MvPolynomial (Fin n) K := X a * X d + C s * (X b * X c)
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have hc := congrArg (·.coeff (Finsupp.single a 1 + Finsupp.single d 1)) h0
    simp only [P, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
    coeff_pair_X_mul_X,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ite_true] at hc
    have hneq : ¬ (Finsupp.single b 1 + Finsupp.single c 1 =
        Finsupp.single a 1 + Finsupp.single d 1) := by
      rw [single_add_single_eq_iff]
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hab rfl
      · exact hbd rfl
    rw [ite_eq_right hneq, mul_zero, add_zero] at hc
    exact one_ne_zero hc
  have hP_deg : P.totalDegree = 2 :=
    totalDegree_eq_of_isHomogDeg hP_ne0 (bilinear_det_homog_deg2 s)
  refine ⟨⟨?_, ?_⟩, hP_deg⟩
  · intro hu
    obtain ⟨k, _, hk⟩ := (isUnit_iff_exists_C_ne_zero P).mp hu
    rw [hk, MvPolynomial.totalDegree_C] at hP_deg
    omega
  · intro f g hfg
    by_cases hfu : IsUnit f
    · exact Or.inl hfu
    · by_cases hgu : IsUnit g
      · exact Or.inr hgu
      · exfalso
        have hf0 : f ≠ 0 := fun h => by rw [h, zero_mul] at hfg; exact hP_ne0 hfg
        have hg0 : g ≠ 0 := fun h => by rw [h, mul_zero] at hfg; exact hP_ne0 hfg
        have hfd1 : 1 ≤ f.totalDegree := one_le_totalDegree_of_not_isUnit hf0 hfu
        have hgd1 : 1 ≤ g.totalDegree := one_le_totalDegree_of_not_isUnit hg0 hgu
        have hsum := MvPolynomial.totalDegree_mul_of_isDomain hf0 hg0
        rw [← hfg, hP_deg] at hsum
        have hf1 : f.totalDegree = 1 := by omega
        have hg1 : g.totalDegree = 1 := by omega
        obtain ⟨cf, f0, hf0_no, _, hf_eq⟩ := decomp_deg_le_one_var a f (by omega)
        obtain ⟨cg, g0, hg0_no, _, hg_eq⟩ := decomp_deg_le_one_var a g (by omega)
        -- Coefficient of (X a)^2 in P = f * g is cf * cg = 0.
        have h2a_P : P.coeff (Finsupp.single a 2) = 0 := by
          have h1 : (X a * X d : MvPolynomial (Fin n) K).coeff (Finsupp.single a 2) = 0 := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
              MvPolynomial.coeff_monomial, ite_eq_right]
            intro heq
            have h' := congrArg (fun u => u d) heq
            simp only [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right had, ite_true] at h'
            omega
          have h2 : (X b * X c : MvPolynomial (Fin n) K).coeff (Finsupp.single a 2) = 0 := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
              MvPolynomial.coeff_monomial, ite_eq_right]
            intro heq
            have h' := congrArg (fun u => u b) heq
            simp only [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hab,
              ite_eq_right hbc.symm, ite_true] at h'
            omega
          simp [P, h1, h2]
        have hfg_exp : P = C (cf * cg) * (X a ^ 2) +
            X a * (C cf * g0 + C cg * f0) + f0 * g0 := by
          dsimp only [P]
          rw [hfg, hf_eq, hg_eq, map_mul]
          ring
        have h2a_no : ∀ (q : MvPolynomial (Fin n) K), (∀ m ∈ q.support, m a = 0) →
            (X a * q).coeff (Finsupp.single a 2) = 0 := by
          intro q hq
          rw [MvPolynomial.coeff_X_mul']
          have hsub : Finsupp.single a 2 - Finsupp.single a 1 = Finsupp.single a 1 := by
            ext j
            by_cases hj : j = a
            · subst hj; simp
            · simp [Ne.symm hj]
          have ha_mem : a ∈ (Finsupp.single a 2).support := by simp
          rw [ite_eq_left ha_mem, hsub]
          by_contra hnz
          have := hq (Finsupp.single a 1) (MvPolynomial.mem_support_iff.mpr hnz)
          simp at this
        have hlin_no : ∀ m ∈ (C cf * g0 + C cg * f0).support, m a = 0 := by
          intro m hm
          rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
          · exact hg0_no m (by
              by_contra hnot
              have : (C cf * g0).coeff m = 0 := by
                rw [MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnot, mul_zero]
              exact (MvPolynomial.mem_support_iff.mp h1) this)
          · exact hf0_no m (by
              by_contra hnot
              have : (C cg * f0).coeff m = 0 := by
                rw [MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnot, mul_zero]
              exact (MvPolynomial.mem_support_iff.mp h2) this)
        have hprod_no : ∀ m ∈ (f0 * g0).support, m a = 0 := by
          intro m hm
          have hnz := MvPolynomial.mem_support_iff.mp hm
          rw [MvPolynomial.coeff_mul] at hnz
          obtain ⟨⟨u, v⟩, huv, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          have hu := hf0_no u (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hterm))
          have hv := hg0_no v (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hterm))
          rw [← Finset.mem_antidiagonal.mp huv, Finsupp.add_apply, hu, hv]
        have h2a_prod : (f0 * g0).coeff (Finsupp.single a 2) = 0 := by
          by_contra hnz
          have := hprod_no (Finsupp.single a 2) (MvPolynomial.mem_support_iff.mpr hnz)
          simp at this
        have h2a_sq :
            (C (cf * cg) * (X a : MvPolynomial (Fin n) K) ^ 2).coeff (Finsupp.single a 2) =
              cf * cg := by
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one]
        have hcfcg : cf * cg = 0 := by
          have := congrArg (·.coeff (Finsupp.single a 2)) hfg_exp
          rw [h2a_P, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h2a_sq, h2a_no _ hlin_no,
            h2a_prod, add_zero, add_zero] at this
          exact this.symm
        -- Extract X a coefficient identity: X d = C cf * g0 + C cg * f0.
        have hXa_eq : (X d : MvPolynomial (Fin n) K) = C cf * g0 + C cg * f0 := by
          ext m
          by_cases hma : m a = 0
          · have h1 := congrArg (·.coeff (m + Finsupp.single a 1)) hfg_exp
            have hcf0 : C (cf * cg) = (0 : MvPolynomial (Fin n) K) := by rw [hcfcg, map_zero]
            rw [hcf0, zero_mul, zero_add] at h1
            have hLHS : P.coeff (m + Finsupp.single a 1) =
                (X d).coeff m := by
              have hbc0 :
                  (X b * X c : MvPolynomial (Fin n) K).coeff (m + Finsupp.single a 1) = 0 := by
                rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
                  MvPolynomial.coeff_monomial, ite_eq_right]
                intro heq
                have := congrArg (fun u => u a) heq
                simp only [Finsupp.add_apply, Finsupp.single_apply,
                  ite_eq_right hab.symm, ite_eq_right hac.symm, ite_true] at this
                omega
              have had1 :
                  (X a * X d : MvPolynomial (Fin n) K).coeff (m + Finsupp.single a 1) =
                    (X d).coeff m := by
                rw [MvPolynomial.coeff_X_mul']
                have ha_mem : a ∈ (m + Finsupp.single a 1).support := by
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
                rw [ite_eq_left ha_mem, add_tsub_cancel_right]
              simp [P, had1, hbc0]
            have hRHS1 : (X a * (C cf * g0 + C cg * f0)).coeff (m + Finsupp.single a 1) =
                (C cf * g0 + C cg * f0).coeff m := by
              rw [MvPolynomial.coeff_X_mul']
              have ha_mem : a ∈ (m + Finsupp.single a 1).support := by
                rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
              rw [ite_eq_left ha_mem, add_tsub_cancel_right]
            have hRHS2 : (f0 * g0).coeff (m + Finsupp.single a 1) = 0 := by
              by_contra hnz
              have := hprod_no (m + Finsupp.single a 1) (MvPolynomial.mem_support_iff.mpr hnz)
              simp [Finsupp.add_apply] at this
            rw [hLHS, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hRHS1, hRHS2, add_zero] at h1
            exact h1
          · have hL0 : (X d : MvPolynomial (Fin n) K).coeff m = 0 := by
              rw [MvPolynomial.coeff_X]
              rw [ite_eq_right]
              intro heq
              subst heq
              exact hma (by simp [had.symm])
            have hR0 : (C cf * g0 + C cg * f0).coeff m = 0 := by
              by_contra hnz
              exact hma (hlin_no m (MvPolynomial.mem_support_iff.mpr hnz))
            rw [hL0, hR0]
        -- Also setting X a ↦ 0 gives C s * (X b * X c) = f0 * g0.
        have hConst_eq : C s * (X b * X c : MvPolynomial (Fin n) K) = f0 * g0 := by
          have hφ := congrArg (substLinear a 0) hfg_exp
          have hφP : substLinear a 0 P = C s * (X b * X c) := by
            simp only [P, map_add, map_mul, substLinear_X_self, zero_mul, zero_add,
              substLinear_X_ne hab.symm, substLinear_X_ne hac.symm]
            have hCs : substLinear a 0 (C s) = C s := by simp [substLinear]
            rw [hCs]
          have hφR : substLinear a 0 (C (cf * cg) * X a ^ 2 +
              X a * (C cf * g0 + C cg * f0) + f0 * g0) = f0 * g0 := by
            simp only [map_add, map_mul, map_pow, substLinear_X_self, zero_pow (by omega : 2 ≠ 0),
              mul_zero, zero_mul, zero_add]
            rw [substLinear_eq_self_of_no_var a 0 f0 hf0_no,
              substLinear_eq_self_of_no_var a 0 g0 hg0_no]
          rw [hφP, hφR] at hφ
          exact hφ
        -- One of cf, cg is 0, forcing X d to divide C s * (X b * X c): contradiction!
        rcases mul_eq_zero.mp hcfcg with hcf0 | hcg0
        · rw [hcf0, map_zero, zero_mul, zero_add] at hXa_eq
          have hcg_ne : cg ≠ 0 := by
            intro h0; rw [h0, map_zero, zero_mul] at hXa_eq
            exact MvPolynomial.X_ne_zero d hXa_eq
          have hf0_eq : f0 = C cg⁻¹ * X d := by
            rw [hXa_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcg_ne, map_one, one_mul]
          rw [hf0_eq] at hConst_eq
          have hφd := congrArg (substLinear d 0) hConst_eq
          simp only [map_mul, substLinear_X_self, substLinear_X_ne hbd, substLinear_X_ne hcd,
            mul_zero, zero_mul] at hφd
          have hCs : substLinear d 0 (C s) = C s := by simp [substLinear]
          rw [hCs] at hφd
          have hnz : (C s * (X b * X c) : MvPolynomial (Fin n) K) ≠ 0 :=
            mul_ne_zero (by simp [hs]) (mul_ne_zero (MvPolynomial.X_ne_zero b)
              (MvPolynomial.X_ne_zero c))
          exact hnz hφd
        · rw [hcg0, map_zero, zero_mul, add_zero] at hXa_eq
          have hcf_ne : cf ≠ 0 := by
            intro h0; rw [h0, map_zero, zero_mul] at hXa_eq
            exact MvPolynomial.X_ne_zero d hXa_eq
          have hg0_eq : g0 = C cf⁻¹ * X d := by
            rw [hXa_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcf_ne, map_one, one_mul]
          rw [hg0_eq] at hConst_eq
          have hφd := congrArg (substLinear d 0) hConst_eq
          simp only [map_mul, substLinear_X_self, substLinear_X_ne hbd, substLinear_X_ne hcd,
            mul_zero] at hφd
          have hCs : substLinear d 0 (C s) = C s := by simp [substLinear]
          rw [hCs] at hφd
          have hnz : (C s * (X b * X c) : MvPolynomial (Fin n) K) ≠ 0 :=
            mul_ne_zero (by simp [hs]) (mul_ne_zero (MvPolynomial.X_ne_zero b)
              (MvPolynomial.X_ne_zero c))
          exact hnz hφd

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
  unfold evalTerm
  refine mul_ne_zero (by simp [T.coeff_ne_zero]) ?_
  have hall : ∀ P ∈ T.factors, P ≠ 0 := fun P hP => (T.factors_quad P hP).1.ne_zero
  exact List.prod_ne_zero (fun h0 => hall 0 h0 rfl)

/-- Every factor `P ∈ T.factors` divides `T.evalTerm`. -/
theorem QuadProductTerm.dvd_evalTerm {K : Type*} [Field K] {n : Nat}
    (T : QuadProductTerm K n) {P : MvPolynomial (Fin n) K} (hP : P ∈ T.factors) :
    P ∣ T.evalTerm :=
  dvd_mul_of_dvd_right (List.dvd_prod hP) _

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
  by
    classical
    exact Finset.univ.biUnion fun i : Fin k => (I.terms i).factors.toFinset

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
    have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irred
    have hP_dvd : P ∣ (B.terms i).evalTerm := by
      rw [← hAB i]
      exact (A.terms i).dvd_evalTerm hPi
    unfold QuadProductTerm.evalTerm at hP_dvd
    have hP_dvd_prod : P ∣ (B.terms i).factors.prod := by
      rcases hP_prime.dvd_or_dvd hP_dvd with hC | hProd
      · exfalso
        have hu : IsUnit (C (B.terms i).coeff : MvPolynomial (Fin n) K) :=
          (isUnit_iff_exists_C_ne_zero _).mpr ⟨_, (B.terms i).coeff_ne_zero, rfl⟩
        exact hP_irred.not_isUnit (isUnit_of_dvd_unit hC hu)
      · exact hProd
    have hmem_dvd : ∃ Q ∈ (B.terms i).factors, P ∣ Q := by
      simpa using hP_prime.exists_mem_multiset_dvd (s := ((B.terms i).factors : Multiset _))
        (by simpa using hP_dvd_prod)
    obtain ⟨Q, hQi, hPQ⟩ := hmem_dvd
    have hQ_irred : Irreducible Q := ((B.terms i).factors_quad Q hQi).1
    obtain ⟨u, hu⟩ := hPQ
    have hu_unit : IsUnit u := by
      rcases hQ_irred.isUnit_or_isUnit hu with hPu | huu
      · exact False.elim (hP_irred.not_isUnit hPu)
      · exact huu
    obtain ⟨c, hc, hcu⟩ := (isUnit_iff_exists_C_ne_zero u).mp hu_unit
    have hPQ_eq : P = c⁻¹ • Q := by
      rw [hu, hcu, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      have hcc : (C c⁻¹ : MvPolynomial (Fin n) K) * C c = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      calc P = 1 * P := (one_mul P).symm
        _ = (C c⁻¹ * C c) * P := by rw [hcc]
        _ = C c⁻¹ * (P * C c) := by ring
    rw [hPQ_eq]
    exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ⟨i, hQi⟩)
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
      refine ⟨?_, by rw [hdeg]; exact h1, by rw [hdeg]; exact h2⟩
      exact (MulEquiv.irreducible_iff φ.toMulEquiv).mpr hIr
  }
  sum_eq_zero := by
    have hterm : ∀ i : Fin k,
        (C (I.terms i).coeff * ((I.terms i).factors.map φ).prod) =
          φ ((I.terms i).evalTerm) := by
      intro i
      unfold QuadProductTerm.evalTerm
      rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
        map_list_prod]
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
      ((I.mapAlgEquiv φ hdeg).terms i).evalTerm = φ ((I.terms i).evalTerm) := by
    intro i
    change C (I.terms i).coeff * ((I.terms i).factors.map φ).prod = φ ((I.terms i).evalTerm)
    unfold QuadProductTerm.evalTerm
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
      map_list_prod]
  have hspan : (I.mapAlgEquiv φ hdeg).factorSpan =
      Submodule.map φ.toLinearEquiv.toLinearMap I.factorSpan := by
    unfold QuadraticDepth4Id.factorSpan
    rw [Submodule.map_span]
    congr 1
    ext Q
    simp only [Set.mem_image, QuadraticDepth4Id.factorSet, Set.mem_ofPred_eq,
      QuadraticDepth4Id.mapAlgEquiv, List.mem_map]
    constructor
    · rintro ⟨i, P, hPi, rfl⟩
      exact ⟨P, ⟨i, hPi⟩, rfl⟩
    · rintro ⟨P, ⟨i, hPi⟩, rfl⟩
      exact ⟨i, P, hPi, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold QuadraticDepth4Id.factorRank
    rw [hspan]
    exact LinearEquiv.finrank_map_eq φ.toLinearEquiv I.factorSpan
  · constructor
    · intro hS P hPir hAll
      apply hS (φ P) ((MulEquiv.irreducible_iff φ.toMulEquiv).mpr hPir)
      intro i
      rw [heval i]
      exact map_dvd φ (hAll i)
    · intro hS Q hQir hAll
      apply hS (φ.symm Q) ((MulEquiv.irreducible_iff φ.symm.toMulEquiv).mpr hQir)
      intro i
      have hd := map_dvd φ.symm (hAll i)
      rw [heval i, AlgEquiv.symm_apply_apply] at hd
      exact hd
  · constructor
    · intro hM S hSne hSuniv hsum
      apply hM S hSne hSuniv
      simp_rw [heval, ← map_sum, hsum, map_zero]
    · intro hM S hSne hSuniv hsum
      apply hM S hSne hSuniv
      simp_rw [heval, ← map_sum] at hsum
      exact φ.injective (hsum.trans (map_zero φ).symm)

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
  have hsub : I.factorSpan ≤ Submodule.span K (basisSet : Set (MvPolynomial (Fin n) K)) := by
    rw [QuadraticDepth4Id.factorSpan, Submodule.span_le]
    intro P hP
    have hdeg := hlin P hP
    rw [P.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hdm : monoDeg m ≤ 1 := le_trans (monoDeg_le_totalDegree hm) hdeg
    by_cases hm0 : m = 0
    · subst hm0
      rw [MvPolynomial.monomial_zero']
      have : (C (P.coeff 0) : MvPolynomial (Fin n) K) =
          P.coeff 0 • (1 : MvPolynomial (Fin n) K) := by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_self _ _))
    · have hdm1 : monoDeg m = 1 := by
        have hpos : monoDeg m ≠ 0 := fun h => hm0 ((monoDeg_eq_zero_iff m).mp h)
        omega
      obtain ⟨a, hm_eq⟩ := finsupp_eq_single_of_monoDeg_one hdm1
      rw [hm_eq, ← MvPolynomial.C_mul_X_eq_monomial]
      have : (C (P.coeff (Finsupp.single a 1)) * X a : MvPolynomial (Fin n) K) =
          P.coeff (Finsupp.single a 1) • (X a : MvPolynomial (Fin n) K) := by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [this]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have hfin : Module.Finite K (Submodule.span K (basisSet : Set (MvPolynomial (Fin n) K))) :=
    Module.Finite.span_of_finite K (Finset.finite_toSet basisSet)
  have hle1 : I.factorRank ≤
      Module.finrank K (Submodule.span K (basisSet : Set (MvPolynomial (Fin n) K))) :=
    Submodule.finrank_mono hsub
  have hle2 : Module.finrank K (Submodule.span K (basisSet : Set (MvPolynomial (Fin n) K))) ≤
      basisSet.card := by
    simpa using finrank_span_le_card (R := K) (basisSet : Set (MvPolynomial (Fin n) K))
  have hcard : basisSet.card ≤ n + 1 := by
    calc basisSet.card
        ≤ (Finset.univ.image fun i : Fin n => (X i : MvPolynomial (Fin n) K)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ = n + 1 := by simp
  omega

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
  have hsub : I.factorSpan ≤ Submodule.span K (basisSet : Set (MvPolynomial (Fin n) K)) := by
    rw [QuadraticDepth4Id.factorSpan, Submodule.span_le]
    rintro P ⟨idx, hPidx⟩
    have hdeg : P.totalDegree ≤ 2 := ((I.terms idx).factors_quad P hPidx).2.2
    rw [P.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hdm : monoDeg m ≤ 2 := le_trans (monoDeg_le_totalDegree hm) hdeg
    have hsmul : ∀ (q : MvPolynomial (Fin n) K),
        q ∈ basisSet → MvPolynomial.monomial m (P.coeff m) =
          P.coeff m • q →
        MvPolynomial.monomial m (P.coeff m) ∈
          Submodule.span K (basisSet : Set (MvPolynomial (Fin n) K)) := by
      intro q hq heq
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hq)
    by_cases h0 : monoDeg m = 0
    · have hm0 : m = 0 := (monoDeg_eq_zero_iff m).mp h0
      refine hsmul 1 (Finset.mem_insert_self _ _) ?_
      rw [hm0, MvPolynomial.monomial_zero', Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one]
    · by_cases h1 : monoDeg m = 1
      · obtain ⟨a, hm_eq⟩ := finsupp_eq_single_of_monoDeg_one h1
        have hmem1 : (X a : MvPolynomial (Fin n) K) ∈ basisSet :=
          Finset.mem_insert_of_mem (Finset.mem_union_left deg2
            (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩))
        refine hsmul (X a) hmem1 ?_
        rw [hm_eq, ← MvPolynomial.C_mul_X_eq_monomial, Algebra.smul_def,
          MvPolynomial.algebraMap_eq]
      · have h2 : monoDeg m = 2 := by omega
        obtain ⟨a, b, hm_eq⟩ := finsupp_eq_pair_of_monoDeg_two h2
        have hmem2 : (X a * X b : MvPolynomial (Fin n) K) ∈ basisSet :=
          Finset.mem_insert_of_mem (Finset.mem_union_right deg1
            (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ (a, b), rfl⟩))
        refine hsmul (X a * X b) hmem2 ?_
        rw [hm_eq, Algebra.smul_def, MvPolynomial.algebraMap_eq,
          MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.C_mul_monomial, mul_one, mul_one]
  have hfin : Module.Finite K (Submodule.span K (basisSet : Set (MvPolynomial (Fin n) K))) :=
    Module.Finite.span_of_finite K (Finset.finite_toSet basisSet)
  have hle1 : I.factorRank ≤
      Module.finrank K (Submodule.span K (basisSet : Set (MvPolynomial (Fin n) K))) :=
    Submodule.finrank_mono hsub
  have hle2 : Module.finrank K (Submodule.span K (basisSet : Set (MvPolynomial (Fin n) K))) ≤
      basisSet.card := by
    simpa using finrank_span_le_card (R := K) (basisSet : Set (MvPolynomial (Fin n) K))
  have hcard : basisSet.card ≤ 1 + n + n * n := by
    have h1 : deg1.card ≤ n := by
      calc deg1.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := by simp
    have h2 : deg2.card ≤ n * n := by
      calc deg2.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_image_le
        _ = n * n := by simp
    calc basisSet.card ≤ (deg1 ∪ deg2).card + 1 := Finset.card_insert_le _ _
      _ ≤ deg1.card + deg2.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ 1 + n + n * n := by omega
  omega

/-! ## §3. Small Fan-In Classification (`k = 1, 2, 3`), Single-Factor Bound, & `k`-Cycle Family -/

/-- **Impossibility for `k = 1`:** There is no quadratic depth-four identity of top fan-in `1`. -/
theorem no_depth4_id_k1 (K : Type*) [Field K] (n : Nat) :
    IsEmpty (QuadraticDepth4Id K n 1) := by
  refine ⟨fun I => ?_⟩
  have h := I.sum_eq_zero
  simp only [Fin.sum_univ_one] at h
  exact (I.terms 0).evalTerm_ne_zero h

/-- Helper: case split on `Fin 2` yielding literal `0` or `1`. -/
private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  interval_cases v <;> simp

/-- Helper: case split on `Fin 3` yielding literal `0`, `1`, or `2`. -/
private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨v, hv⟩
  interval_cases v <;> simp

/-- Helper: any permutation of a zero sum of 3 terms sums to zero. -/
private theorem sum3_perm {M : Type*} [AddCommMonoid M] (f : Fin 3 → M)
    (h : ∑ t : Fin 3, f t = 0) {i j r : Fin 3} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    f i + f j + f r = 0 := by
  rw [Fin.sum_univ_three] at h
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases r with rfl | rfl | rfl
  all_goals
    first
    | exact False.elim (hij rfl)
    | exact False.elim (hir rfl)
    | exact False.elim (hjr rfl)
    | exact h
    | (rw [← h]; ac_rfl)

/-- Every simple quadratic depth-4 identity of top fan-in `2` over any field `K` has empty factor
lists on both terms. -/
private theorem simple_k2_factors_empty {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 2) (hS : I.IsSimple) :
    (I.terms 0).factors = [] ∧ (I.terms 1).factors = [] := by
  have hsum : (I.terms 0).evalTerm + (I.terms 1).evalTerm = 0 := by
    have h := I.sum_eq_zero
    rw [Fin.sum_univ_two] at h
    exact h
  have heq01 : (I.terms 1).evalTerm = -(I.terms 0).evalTerm :=
    eq_neg_of_add_eq_zero_right hsum
  have heq10 : (I.terms 0).evalTerm = -(I.terms 1).evalTerm :=
    eq_neg_of_add_eq_zero_left hsum
  constructor
  · cases hf : (I.terms 0).factors with
    | nil => rfl
    | cons P ps =>
      exfalso
      have hPmem : P ∈ (I.terms 0).factors := by rw [hf]; exact List.mem_cons_self ..
      have hPir : Irreducible P := ((I.terms 0).factors_quad P hPmem).1
      have hd0 : P ∣ (I.terms 0).evalTerm := (I.terms 0).dvd_evalTerm hPmem
      apply hS P hPir
      intro i
      rcases fin2_cases i with rfl | rfl
      · exact hd0
      · rw [heq01]; exact dvd_neg.mpr hd0
  · cases hf : (I.terms 1).factors with
    | nil => rfl
    | cons P ps =>
      exfalso
      have hPmem : P ∈ (I.terms 1).factors := by rw [hf]; exact List.mem_cons_self ..
      have hPir : Irreducible P := ((I.terms 1).factors_quad P hPmem).1
      have hd1 : P ∣ (I.terms 1).evalTerm := (I.terms 1).dvd_evalTerm hPmem
      apply hS P hPir
      intro i
      rcases fin2_cases i with rfl | rfl
      · rw [heq10]; exact dvd_neg.mpr hd1
      · exact hd1

/-- **Exact `k = 2` Rank Theorem:**
Every simple quadratic depth-4 identity of top fan-in `2` over any field `K` and any `n`
has exact factor-span rank `0`. -/
theorem simple_k2_rank_zero {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 2) (hS : I.IsSimple) :
    I.factorRank = 0 := by
  obtain ⟨h0, h1⟩ := simple_k2_factors_empty I hS
  have hempty : I.factorSet = ∅ := by
    ext P
    simp only [QuadraticDepth4Id.factorSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_exists]
    intro i
    fin_cases i
    · simp [h0]
    · simp [h1]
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
      have hr_eq : (I.terms r).evalTerm = -((I.terms i).evalTerm + (I.terms j).evalTerm) :=
        eq_neg_of_add_eq_zero_right h3
      rw [hr_eq]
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
    (I.terms i).factors.head (by intro h; have := hsingle i; simp [h] at this)
  have hf_eq : ∀ i : Fin k, (I.terms i).factors = [f i] := by
    intro i
    cases h : (I.terms i).factors with
    | nil => have := hsingle i; simp [h] at this
    | cons P ps =>
      have hlen := hsingle i
      rw [h] at hlen
      cases ps with
      | nil => simp [f, h]
      | cons _ _ => simp at hlen
  have heval : ∀ i : Fin k, (I.terms i).evalTerm = (I.terms i).coeff • f i := by
    intro i
    unfold QuadProductTerm.evalTerm
    rw [hf_eq i, List.prod_singleton, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  let i0 : Fin k := ⟨0, hk⟩
  let S : Finset (MvPolynomial (Fin n) K) :=
    (Finset.univ.erase i0).image f
  have hsub : I.factorSpan ≤ Submodule.span K (S : Set (MvPolynomial (Fin n) K)) := by
    rw [QuadraticDepth4Id.factorSpan, Submodule.span_le]
    rintro P ⟨i, hPi⟩
    rw [hf_eq i, List.mem_singleton] at hPi
    subst hPi
    by_cases hi : i = i0
    · subst hi
      have hsum := I.sum_eq_zero
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hsum
      simp_rw [heval] at hsum
      have hfi0 : f i0 =
          -(((I.terms i0).coeff)⁻¹ •
            ∑ j ∈ Finset.univ.erase i0, (I.terms j).coeff • f j) := by
        have h1 : (I.terms i0).coeff • f i0 =
            -(∑ j ∈ Finset.univ.erase i0, (I.terms j).coeff • f j) :=
          eq_neg_of_add_eq_zero_left hsum
        have hc := (I.terms i0).coeff_ne_zero
        calc f i0 = ((I.terms i0).coeff⁻¹ * (I.terms i0).coeff) • f i0 := by
              rw [inv_mul_cancel₀ hc, one_smul]
          _ = (I.terms i0).coeff⁻¹ • ((I.terms i0).coeff • f i0) := mul_smul _ _ _
          _ = (I.terms i0).coeff⁻¹ •
                -(∑ j ∈ Finset.univ.erase i0, (I.terms j).coeff • f j) := by rw [h1]
          _ = -((I.terms i0).coeff⁻¹ •
                ∑ j ∈ Finset.univ.erase i0, (I.terms j).coeff • f j) := smul_neg _ _
      rw [hfi0]
      refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
      refine Submodule.sum_mem _ fun j hj => ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem f hj))
    · exact Submodule.subset_span
        (Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))
  have hfin : Module.Finite K (Submodule.span K (S : Set (MvPolynomial (Fin n) K))) :=
    Module.Finite.span_of_finite K (Finset.finite_toSet S)
  have hle1 : I.factorRank ≤
      Module.finrank K (Submodule.span K (S : Set (MvPolynomial (Fin n) K))) :=
    Submodule.finrank_mono hsub
  have hle2 : Module.finrank K (Submodule.span K (S : Set (MvPolynomial (Fin n) K))) ≤ S.card := by
    simpa using finrank_span_le_card (R := K) (S : Set (MvPolynomial (Fin n) K))
  have hcard : S.card ≤ k - 1 := by
    calc S.card ≤ (Finset.univ.erase i0).card := Finset.card_image_le
      _ = k - 1 := by simp [Finset.card_erase_of_mem]
  omega

/-! ## §4. `k = 3` 3-Colored Sylvester–Gallai & Quadratic Radical-Ideal Structure -/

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
  have hQ_hom : IsHomogDeg 1 Q := hhom j Q hQ
  obtain ⟨a, c, P0, hc, hP0_no, _, hP_eq⟩ := exists_linear_pivot hP_deg
  have hP0_hom : IsHomogDeg 1 P0 := by
    have h1 : P0 = P + C (-c) * X a := by
      rw [hP_eq, map_neg]; ring
    rw [h1]
    exact isHomogDeg_add (hhom i P hP) (isHomogDeg_C_mul (-c) (isHomogDeg_X a))
  let A : MvPolynomial (Fin n) K := -(C c⁻¹ * P0)
  have hA_hom : IsHomogDeg 1 A := isHomogDeg_neg (isHomogDeg_C_mul c⁻¹ hP0_hom)
  let φ := substLinear a A
  have hker : ∀ f, φ f = 0 ↔ P ∣ f := substLinear_eq_zero_iff_dvd hc hP0_no hP_eq
  -- φ kills T_i, so φ(T_j) + φ(T_r) = 0.
  have hφTi : φ (I.terms i).evalTerm = 0 :=
    (hker _).mpr ((I.terms i).dvd_evalTerm hP)
  have hsum3 : (I.terms i).evalTerm + (I.terms j).evalTerm + (I.terms r).evalTerm = 0 :=
    sum3_perm (fun t => (I.terms t).evalTerm) I.sum_eq_zero hij hir hjr
  have hφ_jr : φ (I.terms j).evalTerm + φ (I.terms r).evalTerm = 0 := by
    have h := congrArg φ hsum3
    simp only [map_add, map_zero, hφTi, zero_add] at h
    exact h
  -- φ(Q) ≠ 0 by k=3 pairwise coprimality.
  have hφQ_ne0 : φ Q ≠ 0 := by
    intro h0
    have hPQ : P ∣ Q := (hker Q).mp h0
    have hPdj : P ∣ (I.terms j).evalTerm := dvd_trans hPQ ((I.terms j).dvd_evalTerm hQ)
    exact simple_k3_pairwise_coprime I hS hij ((I.terms i).factors_quad P hP).1
      ⟨(I.terms i).dvd_evalTerm hP, hPdj⟩
  have hφQ_hom : IsHomogDeg 1 (φ Q) := substLinear_isHomogDeg_one hA_hom hQ_hom
  have hφQ_deg : (φ Q).totalDegree = 1 := totalDegree_eq_of_isHomogDeg hφQ_ne0 hφQ_hom
  have hφQ_prime : Prime (φ Q) := prime_of_totalDegree_eq_one hφQ_deg
  -- φ(Q) divides φ(T_j) = -φ(T_r) = -C c_r * ∏ φ(R).
  have hφQ_dvd_Tr : φ Q ∣ φ (I.terms r).evalTerm := by
    have h1 : φ (I.terms r).evalTerm = -φ (I.terms j).evalTerm :=
      eq_neg_of_add_eq_zero_right hφ_jr
    rw [h1]
    exact dvd_neg.mpr (map_dvd φ ((I.terms j).dvd_evalTerm hQ))
  have hTr_prod : φ (I.terms r).evalTerm =
      C (I.terms r).coeff * ((I.terms r).factors.map φ).prod := by
    unfold QuadProductTerm.evalTerm
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      map_list_prod]
  rw [hTr_prod] at hφQ_dvd_Tr
  have hφQ_dvd_prod : φ Q ∣ ((I.terms r).factors.map φ).prod := by
    rcases hφQ_prime.dvd_or_dvd hφQ_dvd_Tr with hC | hProd
    · exfalso
      have hu : IsUnit (C (I.terms r).coeff : MvPolynomial (Fin n) K) :=
        (isUnit_iff_exists_C_ne_zero _).mpr ⟨_, (I.terms r).coeff_ne_zero, rfl⟩
      exact hφQ_prime.not_isUnit (isUnit_of_dvd_unit hC hu)
    · exact hProd
  obtain ⟨φR, hφR_mem, hφQ_dvd_φR⟩ : ∃ φR ∈ (I.terms r).factors.map φ, φ Q ∣ φR := by
    simpa using hφQ_prime.exists_mem_multiset_dvd
      (s := (((I.terms r).factors.map φ) : Multiset _)) (by simpa using hφQ_dvd_prod)
  obtain ⟨R, hR_mem, rfl⟩ := List.mem_map.mp hφR_mem
  have hφR_ne0 : φ R ≠ 0 := by
    intro h0
    have hPR : P ∣ R := (hker R).mp h0
    have hPdr : P ∣ (I.terms r).evalTerm := dvd_trans hPR ((I.terms r).dvd_evalTerm hR_mem)
    exact simple_k3_pairwise_coprime I hS hir ((I.terms i).factors_quad P hP).1
      ⟨(I.terms i).dvd_evalTerm hP, hPdr⟩
  have hφR_hom : IsHomogDeg 1 (φ R) := substLinear_isHomogDeg_one hA_hom (hhom r R hR_mem)
  have hφR_deg : (φ R).totalDegree = 1 := totalDegree_eq_of_isHomogDeg hφR_ne0 hφR_hom
  obtain ⟨γ, hγ⟩ := exists_C_mul_of_dvd_deg_le_one hφQ_deg (by omega) hφQ_dvd_φR
  have hγ_ne0 : γ ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at hγ; exact hφR_ne0 hγ
  have hφ_diff : φ (Q - C γ⁻¹ * R) = 0 := by
    rw [map_sub, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      hγ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hγ_ne0, map_one, one_mul, sub_self]
  have hP_dvd_diff : P ∣ (Q - C γ⁻¹ * R) := (hker _).mp hφ_diff
  have hdiff_deg : (Q - C γ⁻¹ * R).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · exact le_of_eq (totalDegree_eq_of_isHomogDeg ((I.terms j).factors_quad Q hQ).1.ne_zero hQ_hom)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact le_of_eq (totalDegree_eq_of_isHomogDeg
        ((I.terms r).factors_quad R hR_mem).1.ne_zero (hhom r R hR_mem))
  obtain ⟨β, hβ⟩ := exists_C_mul_of_dvd_deg_le_one hP_deg hdiff_deg hP_dvd_diff
  refine ⟨R, hR_mem, γ⁻¹, β, inv_ne_zero hγ_ne0, ?_⟩
  linear_combination hβ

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
  -- Choose the other two indices i, j ≠ r.
  obtain ⟨i, j, hij, hir, hjr⟩ : ∃ i j : Fin 3, i ≠ j ∧ i ≠ r ∧ j ≠ r := by
    fin_cases r
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  let P0 : MvPolynomial (Fin n) K := (I.terms i).factors.head (hne i)
  have hP0 : P0 ∈ (I.terms i).factors := List.head_mem (hne i)
  let Q0 : MvPolynomial (Fin n) K := (I.terms j).factors.head (hne j)
  have hQ0 : Q0 ∈ (I.terms j).factors := List.head_mem (hne j)
  let S : Finset (MvPolynomial (Fin n) K) :=
    insert P0 (I.terms r).factors.toFinset
  have hQ_in : ∀ Q ∈ (I.terms j).factors,
      Q ∈ Submodule.span K (S : Set (MvPolynomial (Fin n) K)) := by
    intro Q hQ
    obtain ⟨R, hR, α, β, _, hEq⟩ :=
      homog_linear_k3_sylvester_gallai I hS hhom hij hir hjr hP0 hQ
    rw [hEq]
    refine Submodule.add_mem _ ?_ ?_
    · rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
      exact Submodule.smul_mem _ α
        (Submodule.subset_span (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hR)))
    · rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
      exact Submodule.smul_mem _ β (Submodule.subset_span (Finset.mem_insert_self _ _))
  have hQ0_in : Q0 ∈ Submodule.span K (S : Set (MvPolynomial (Fin n) K)) := hQ_in Q0 hQ0
  have hP_in : ∀ P ∈ (I.terms i).factors,
      P ∈ Submodule.span K (S : Set (MvPolynomial (Fin n) K)) := by
    intro P hP
    obtain ⟨R, hR, α, β, _, hEq⟩ :=
      homog_linear_k3_sylvester_gallai I hS hhom hij.symm hjr hir hQ0 hP
    rw [hEq]
    refine Submodule.add_mem _ ?_ ?_
    · rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
      exact Submodule.smul_mem _ α
        (Submodule.subset_span (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hR)))
    · rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
      exact Submodule.smul_mem _ β hQ0_in
  have hsub : I.factorSpan ≤ Submodule.span K (S : Set (MvPolynomial (Fin n) K)) := by
    rw [QuadraticDepth4Id.factorSpan, Submodule.span_le]
    rintro F ⟨idx, hF⟩
    by_cases h1 : idx = r
    · subst h1
      exact Submodule.subset_span (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hF))
    · by_cases h2 : idx = i
      · subst h2; exact hP_in F hF
      · have h3 : idx = j := by
          fin_cases r <;> fin_cases i <;> fin_cases j <;> fin_cases idx <;>
            simp_all
        subst h3; exact hQ_in F hF
  have hfin : Module.Finite K (Submodule.span K (S : Set (MvPolynomial (Fin n) K))) :=
    Module.Finite.span_of_finite K (Finset.finite_toSet S)
  have hle1 : I.factorRank ≤
      Module.finrank K (Submodule.span K (S : Set (MvPolynomial (Fin n) K))) :=
    Submodule.finrank_mono hsub
  have hle2 : Module.finrank K (Submodule.span K (S : Set (MvPolynomial (Fin n) K))) ≤ S.card := by
    simpa using finrank_span_le_card (R := K) (S : Set (MvPolynomial (Fin n) K))
  have hcard : S.card ≤ (I.terms r).factors.length + 1 := by
    calc S.card ≤ (I.terms r).factors.toFinset.card + 1 := Finset.card_insert_le _ _
      _ ≤ (I.terms r).factors.length + 1 := Nat.add_le_add_right (List.toFinset_card_le _) 1
  omega

/-- If `P, Q, R : MvPolynomial (Fin n) K` are homogeneous of degree `d` and
`R ∈ Ideal.span {P, Q}`, then `R = C α * P + C β * Q`. -/
private theorem homog_deg_ideal_span_eq_linear_span {K : Type*} [Field K] {n d : Nat}
    {P Q R : MvPolynomial (Fin n) K}
    (hP : IsHomogDeg d P) (hQ : IsHomogDeg d Q) (hR : IsHomogDeg d R)
    (hmem : R ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K))) :
    ∃ α β : K, R = C α * P + C β * Q := by
  rw [Ideal.mem_span_pair] at hmem
  obtain ⟨A, B, hAB⟩ := hmem
  refine ⟨A.coeff 0, B.coeff 0, ?_⟩
  have hmul_deg : ∀ (F G : MvPolynomial (Fin n) K) (m : Fin n →₀ Nat),
      IsHomogDeg d G → monoDeg m = d →
      (F * G).coeff m = F.coeff 0 * G.coeff m := by
    intro F G m hG hdm
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (0, m)]
    · intro x hx hne
      have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
      by_cases hx2 : x.2 ∈ G.support
      · have hd2 : monoDeg x.2 = d := hG x.2 hx2
        have hd1 : monoDeg x.1 = 0 := by
          have := congrArg monoDeg hsum
          rw [monoDeg_add, hd2, hdm] at this
          omega
        have hx10 : x.1 = 0 := (monoDeg_eq_zero_iff x.1).mp hd1
        have hx2m : x.2 = m := by rw [hx10, zero_add] at hsum; exact hsum
        exact False.elim (hne (Prod.ext hx10 hx2m))
      · rw [MvPolynomial.notMem_support_iff.mp hx2, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr (zero_add m)))
  ext m
  by_cases hdm : monoDeg m = d
  · rw [← hAB, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hmul_deg A P m hP hdm,
      hmul_deg B Q m hQ hdm,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul]
  · have hR0 : R.coeff m = 0 := by
      by_contra hnz; exact hdm (hR m (MvPolynomial.mem_support_iff.mpr hnz))
    have hP0 : P.coeff m = 0 := by
      by_contra hnz; exact hdm (hP m (MvPolynomial.mem_support_iff.mpr hnz))
    have hQ0 : Q.coeff m = 0 := by
      by_contra hnz; exact hdm (hQ m (MvPolynomial.mem_support_iff.mpr hnz))
    rw [hR0, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul,
      hP0, hQ0, mul_zero, mul_zero, add_zero]

/-- In any `QuadraticDepth4Id K n 3`, for any factor `P ∈ T_i` and `Q ∈ T_j` (`i ≠ j`),
the product of factors of the third term `T_r` lies in `Ideal.span {P, Q}`. -/
private theorem quad_k3_third_prod_mem_ideal {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 3)
    {i j r : Fin 3} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    {P Q : MvPolynomial (Fin n) K}
    (hP : P ∈ (I.terms i).factors) (hQ : Q ∈ (I.terms j).factors) :
    (I.terms r).factors.prod ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K)) := by
  have hsum3 : (I.terms i).evalTerm + (I.terms j).evalTerm + (I.terms r).evalTerm = 0 :=
    sum3_perm (fun t => (I.terms t).evalTerm) I.sum_eq_zero hij hir hjr
  have hTr_eq : (I.terms r).evalTerm = -((I.terms i).evalTerm + (I.terms j).evalTerm) :=
    eq_neg_of_add_eq_zero_right hsum3
  have hTi_mem : (I.terms i).evalTerm ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K)) := by
    obtain ⟨u, hu⟩ := (I.terms i).dvd_evalTerm hP
    rw [hu, mul_comm]
    exact Ideal.mul_mem_left _ u (Ideal.subset_span (Set.mem_insert P _))
  have hTj_mem : (I.terms j).evalTerm ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K)) := by
    obtain ⟨v, hv⟩ := (I.terms j).dvd_evalTerm hQ
    rw [hv, mul_comm]
    exact Ideal.mul_mem_left _ v (Ideal.subset_span (Set.mem_insert_of_mem P (Set.mem_singleton Q)))
  have hTr_mem : (I.terms r).evalTerm ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K)) := by
    rw [hTr_eq]
    exact Submodule.neg_mem _ (Submodule.add_mem _ hTi_mem hTj_mem)
  have hprod_eq : (I.terms r).factors.prod = C (I.terms r).coeff⁻¹ * (I.terms r).evalTerm := by
    unfold QuadProductTerm.evalTerm
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (I.terms r).coeff_ne_zero, map_one, one_mul]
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
  have hex : ∃ R ∈ (I.terms r).factors,
      R ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K)) := by
    clear hhom2
    generalize (I.terms r).factors = l at hprod ⊢
    induction l with
    | nil =>
      simp only [List.prod_nil] at hprod
      exact False.elim (hprime.ne_top (Ideal.eq_top_of_isUnit_mem _ hprod isUnit_one))
    | cons R rs ih =>
      rw [List.prod_cons] at hprod
      rcases hprime.mem_or_mem hprod with hR | hrs
      · exact ⟨R, List.mem_cons_self .., hR⟩
      · obtain ⟨R', hR', hmem⟩ := ih hrs
        exact ⟨R', List.mem_cons_of_mem R hR', hmem⟩
  obtain ⟨R, hR, hRmem⟩ := hex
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
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hL0_deg
  let φ := substLinear a A
  have hker : ∀ f, φ f = 0 ↔ L ∣ f := substLinear_eq_zero_iff_dvd hc hL0_no hL_eq
  have hφTi : φ (I.terms i).evalTerm = 0 := (hker _).mpr ((I.terms i).dvd_evalTerm hL)
  have hsum3 : (I.terms i).evalTerm + (I.terms j).evalTerm + (I.terms r).evalTerm = 0 :=
    sum3_perm (fun t => (I.terms t).evalTerm) I.sum_eq_zero hij hir hjr
  have hφ_jr : φ (I.terms j).evalTerm + φ (I.terms r).evalTerm = 0 := by
    have h := congrArg φ hsum3
    simp only [map_add, map_zero, hφTi, zero_add] at h
    exact h
  have hφQ_ne0 : φ Q ≠ 0 := by
    intro h0
    have hLQ : L ∣ Q := (hker Q).mp h0
    exact simple_k3_pairwise_coprime I hS hij ((I.terms i).factors_quad L hL).1
      ⟨(I.terms i).dvd_evalTerm hL, dvd_trans hLQ ((I.terms j).dvd_evalTerm hQ)⟩
  have hφQ_deg_le : (φ Q).totalDegree ≤ 2 :=
    le_trans (totalDegree_substLinear_le hA_deg Q) ((I.terms j).factors_quad Q hQ).2.2
  have hφQ_dvd_prod : φ Q ∣ ((I.terms r).factors.map φ).prod := by
    have h1 : φ Q ∣ φ (I.terms r).evalTerm := by
      rw [eq_neg_of_add_eq_zero_right hφ_jr]
      exact dvd_neg.mpr (map_dvd φ ((I.terms j).dvd_evalTerm hQ))
    have hTr : φ (I.terms r).evalTerm =
        C (I.terms r).coeff * ((I.terms r).factors.map φ).prod := by
      unfold QuadProductTerm.evalTerm
      rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
        map_list_prod]
    rw [hTr] at h1
    obtain ⟨u, hu⟩ := h1
    refine ⟨C (I.terms r).coeff⁻¹ * u, ?_⟩
    have hcc : (C (I.terms r).coeff⁻¹ : MvPolynomial (Fin n) K) * C (I.terms r).coeff = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (I.terms r).coeff_ne_zero, map_one]
    calc ((I.terms r).factors.map φ).prod
        = (C (I.terms r).coeff⁻¹ * C (I.terms r).coeff) * ((I.terms r).factors.map φ).prod := by
            rw [hcc, one_mul]
      _ = C (I.terms r).coeff⁻¹ * (C (I.terms r).coeff * ((I.terms r).factors.map φ).prod) := by
            ring
      _ = C (I.terms r).coeff⁻¹ * (φ Q * u) := by rw [hu]
      _ = φ Q * (C (I.terms r).coeff⁻¹ * u) := by ring
  have hdiff_L : ∀ f, ∃ M, f - φ f = L * M := by
    intro f
    have hφ_idem : φ (φ f) = φ f := by
      have h0 : φ (f - φ f) = 0 := by
        have hd := sub_substLinear_dvd a A f
        have hL_dvd : L ∣ (f - φ f) := by
          obtain ⟨q, hq⟩ := hd
          refine ⟨C c⁻¹ * q, ?_⟩
          have hLfac : L = C c * (X a - A) := by
            rw [hL_eq]
            have hcc : (C c : MvPolynomial (Fin n) K) * C c⁻¹ = 1 := by
              rw [← map_mul, mul_inv_cancel₀ hc, map_one]
            calc C c * X a + L0 = C c * X a + (C c * C c⁻¹) * L0 := by rw [hcc, one_mul]
              _ = C c * (X a - A) := by simp [A]; ring
          rw [hLfac]
          have hcc : (C c : MvPolynomial (Fin n) K) * C c⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hc, map_one]
          calc f - φ f = (X a - A) * q := hq
            _ = (C c * C c⁻¹) * ((X a - A) * q) := by rw [hcc, one_mul]
            _ = C c * (X a - A) * (C c⁻¹ * q) := by ring
        exact (hker _).mpr hL_dvd
      rw [map_sub] at h0
      exact (sub_eq_zero.mp h0).symm
    have h0 : φ (f - φ f) = 0 := by rw [map_sub, hφ_idem, sub_self]
    exact (hker _).mp h0
  by_cases h0 : (φ Q).totalDegree = 0
  · left
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    obtain ⟨M, hM⟩ := hdiff_L Q
    refine ⟨(φ Q).coeff 0, M, ?_⟩
    rw [← hC]; linear_combination hM
  · by_cases hirr : Irreducible (φ Q)
    · have hpr : Prime (φ Q) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
      obtain ⟨φR, hφR_mem, hφQ_dvd_φR⟩ : ∃ φR ∈ (I.terms r).factors.map φ, φ Q ∣ φR := by
        simpa using hpr.exists_mem_multiset_dvd
          (s := (((I.terms r).factors.map φ) : Multiset _)) (by simpa using hφQ_dvd_prod)
      obtain ⟨R, hR_mem, rfl⟩ := List.mem_map.mp hφR_mem
      have hφR_ne0 : φ R ≠ 0 := by
        intro hzero
        have hLR : L ∣ R := (hker R).mp hzero
        exact simple_k3_pairwise_coprime I hS hir ((I.terms i).factors_quad L hL).1
          ⟨(I.terms i).dvd_evalTerm hL, dvd_trans hLR ((I.terms r).dvd_evalTerm hR_mem)⟩
      have hφR_deg_le : (φ R).totalDegree ≤ 2 :=
        le_trans (totalDegree_substLinear_le hA_deg R) ((I.terms r).factors_quad R hR_mem).2.2
      obtain ⟨u, hu⟩ := hφQ_dvd_φR
      have hu_ne0 : u ≠ 0 := fun h => by rw [h, mul_zero] at hu; exact hφR_ne0 hu
      have hsum_deg := MvPolynomial.totalDegree_mul_of_isDomain hφQ_ne0 hu_ne0
      rw [← hu] at hsum_deg
      by_cases hu0 : u.totalDegree = 0
      · right; left
        have hCu := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu0
        have hc0 : u.coeff 0 ≠ 0 := by
          intro h; rw [h, map_zero] at hCu; exact hu_ne0 hCu
        have hφ_sub : φ (Q - C (u.coeff 0)⁻¹ * R) = 0 := by
          rw [map_sub, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
            MvPolynomial.algebraMap_eq, hu, congrArg (φ Q * ·) hCu]
          have hcc : (C (u.coeff 0)⁻¹ : MvPolynomial (Fin n) K) *
              C (u.coeff 0) = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
          calc φ Q - C (u.coeff 0)⁻¹ * (φ Q * C (u.coeff 0))
              = φ Q - (C (u.coeff 0)⁻¹ * C (u.coeff 0)) * φ Q := by ring
            _ = φ Q - 1 * φ Q := by rw [hcc]
            _ = 0 := by ring
        obtain ⟨M, hM⟩ := (hker _).mp hφ_sub
        exact ⟨R, hR_mem, (u.coeff 0)⁻¹, M, inv_ne_zero hc0, by linear_combination hM⟩
      · right; right; left
        have hu1 : u.totalDegree = 1 := by omega
        obtain ⟨MQ, hMQ⟩ := hdiff_L Q
        obtain ⟨MR, hMR⟩ := hdiff_L R
        refine ⟨R, hR_mem, u, MR - MQ * u, hu1, ?_⟩
        calc R = φ R + L * MR := by linear_combination hMR
          _ = φ Q * u + L * MR := by rw [hu]
          _ = (Q - L * MQ) * u + L * MR := by
              have : φ Q = Q - L * MQ := by linear_combination -hMQ
              rw [this]
          _ = Q * u + L * (MR - MQ * u) := by ring
    · right; right; right
      have hnu : ¬ IsUnit (φ Q) := by
        intro hu
        obtain ⟨k, _, hk⟩ := (isUnit_iff_exists_C_ne_zero _).mp hu
        rw [hk, MvPolynomial.totalDegree_C] at h0
        exact h0 rfl
      have hdeg2 : (φ Q).totalDegree = 2 := by
        have hge1 := one_le_totalDegree_of_not_isUnit hφQ_ne0 hnu
        by_cases h1 : (φ Q).totalDegree = 1
        · exact False.elim (hirr (irreducible_of_totalDegree_eq_one h1))
        · omega
      have hred : ∃ F1 F2, φ Q = F1 * F2 ∧ ¬ IsUnit F1 ∧ ¬ IsUnit F2 := by
        by_contra h
        push Not at h
        refine hirr ⟨hnu, fun a b hab => ?_⟩
        by_cases ha : IsUnit a
        · exact Or.inl ha
        · exact Or.inr (h a b hab ha)
      obtain ⟨F1, F2, hF12, hF1u, hF2u⟩ := hred
      have hF1_ne0 : F1 ≠ 0 := fun h => by rw [h, zero_mul] at hF12; exact hφQ_ne0 hF12
      have hF2_ne0 : F2 ≠ 0 := fun h => by rw [h, mul_zero] at hF12; exact hφQ_ne0 hF12
      have hF1_ge1 := one_le_totalDegree_of_not_isUnit hF1_ne0 hF1u
      have hF2_ge1 := one_le_totalDegree_of_not_isUnit hF2_ne0 hF2u
      have hFsum := MvPolynomial.totalDegree_mul_of_isDomain hF1_ne0 hF2_ne0
      rw [← hF12, hdeg2] at hFsum
      have hF1_deg : F1.totalDegree = 1 := by omega
      have hF2_deg : F2.totalDegree = 1 := by omega
      have hF1_pr : Prime F1 := prime_of_totalDegree_eq_one hF1_deg
      have hF2_pr : Prime F2 := prime_of_totalDegree_eq_one hF2_deg
      have hF1_dvd : F1 ∣ ((I.terms r).factors.map φ).prod :=
        dvd_trans ⟨F2, hF12⟩ hφQ_dvd_prod
      have hF2_dvd : F2 ∣ ((I.terms r).factors.map φ).prod :=
        dvd_trans ⟨F1, by rw [mul_comm, hF12]⟩ hφQ_dvd_prod
      obtain ⟨φR1, hφR1_m, hF1R1⟩ : ∃ φR1 ∈ (I.terms r).factors.map φ, F1 ∣ φR1 := by
        simpa using hF1_pr.exists_mem_multiset_dvd
          (s := (((I.terms r).factors.map φ) : Multiset _)) (by simpa using hF1_dvd)
      obtain ⟨R1, hR1_m, rfl⟩ := List.mem_map.mp hφR1_m
      obtain ⟨φR2, hφR2_m, hF2R2⟩ : ∃ φR2 ∈ (I.terms r).factors.map φ, F2 ∣ φR2 := by
        simpa using hF2_pr.exists_mem_multiset_dvd
          (s := (((I.terms r).factors.map φ) : Multiset _)) (by simpa using hF2_dvd)
      obtain ⟨R2, hR2_m, rfl⟩ := List.mem_map.mp hφR2_m
      obtain ⟨MQ, hMQ⟩ := hdiff_L Q
      obtain ⟨M1, hM1⟩ := hdiff_L R1
      obtain ⟨M2, hM2⟩ := hdiff_L R2
      refine ⟨F1, F2, R1, R2, hR1_m, hR2_m, hF1_deg, hF2_deg, ?_, ?_, ?_⟩
      · refine ⟨MQ, ?_⟩; rw [← hF12]; exact hMQ
      · refine ⟨-M1, ?_⟩
        have : R1 + L * (-M1) = φ R1 := by linear_combination hM1
        rw [this]; exact hF1R1
      · refine ⟨-M2, ?_⟩
        have : R2 + L * (-M2) = φ R2 := by linear_combination hM2
        rw [this]; exact hF2R2

/-- `totalDegree (X i - X j) = 1` for `i ≠ j`. -/
theorem totalDegree_X_sub_X {K : Type*} [Field K] {n : Nat} {i j : Fin n} (hij : i ≠ j) :
    ((X i - X j : MvPolynomial (Fin n) K)).totalDegree = 1 := by
  have hne : (X i - X j : MvPolynomial (Fin n) K) ≠ 0 := by
    intro h0
    have hc := congrArg (·.coeff (Finsupp.single i 1)) h0
    simp only [AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, Finsupp.single_eq_single_iff, ↓reduceIte, and_true, one_ne_zero,
      and_false, or_false] at hc
    rw [ite_eq_right hij.symm, sub_zero] at hc
    exact one_ne_zero hc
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
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSuniv⟩)
    simpa using this
  have hcard_pos : 0 < S.card := Finset.Nonempty.card_pos hSne
  by_cases hc1 : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
    rw [Finset.sum_singleton] at hsum
    exact (I.terms i).evalTerm_ne_zero hsum
  · have hc2 : S.card = 2 := by omega
    have hccard : Sᶜ.card = 1 := by
      have := Finset.card_compl S
      simp at this
      omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hccard
    have htot := I.sum_eq_zero
    rw [← Finset.sum_add_sum_compl S, hr, Finset.sum_singleton, hsum, zero_add] at htot
    exact (I.terms r).evalTerm_ne_zero htot

/-- On `n = 2k` variables `(x_0, y_0, ..., x_{k-1}, y_{k-1})`, the `i`-th irreducible degree-2
bilinear determinant `X (2i) * X (2i + 1) - X (2((i + 1) % k)) * X (2((i + 1) % k) + 1)`. -/
private noncomputable def cycleQuadPoly (K : Type*) [Field K] (k : Nat) (hk : 3 ≤ k) (i : Fin k) :
    MvPolynomial (Fin (2 * k)) K :=
  let next : Nat := (i.val + 1) % k
  X ⟨2 * i.val, by omega⟩ * X ⟨2 * i.val + 1, by omega⟩ +
    C (-1 : K) * (X ⟨2 * next, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < k); omega⟩ *
      X ⟨2 * next + 1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < k); omega⟩)

/-- Every `cycleQuadPoly K k hk i` (`k ≥ 3`) is an irreducible quadratic factor over `K`. -/
private theorem cycleQuadPoly_isQuadraticFactor (K : Type*) [Field K] (k : Nat) (hk : 3 ≤ k)
    (i : Fin k) :
    IsQuadraticFactor (cycleQuadPoly K k hk i) := by
  have hnext_lt : (i.val + 1) % k < k := Nat.mod_lt (i.val + 1) (by omega)
  have hnext_ne : (i.val + 1) % k ≠ i.val := by
    by_cases hlt : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have hi : i.val = k - 1 := by omega
      have h1 : i.val + 1 = k := by omega
      rw [h1, Nat.mod_self]; omega
  unfold cycleQuadPoly
  dsimp only
  obtain ⟨hir, hdeg⟩ := bilinear_det_irreducible (K := K) (n := 2 * k)
    (a := ⟨2 * i.val, by omega⟩)
    (b := ⟨2 * ((i.val + 1) % k), by omega⟩)
    (c := ⟨2 * ((i.val + 1) % k) + 1, by omega⟩)
    (d := ⟨2 * i.val + 1, by omega⟩)
    (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
    (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
    (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
    (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
    (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
    (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
    (neg_ne_zero.mpr (one_ne_zero (α := K)))
  exact ⟨hir, by omega, by omega⟩

/-- The `k`-cycle quadratic depth-4 identity `∑_{i=0}^{k-1} cycleQuadPoly K k hk i = 0`. -/
noncomputable def cycleQuadId (K : Type*) [Field K] (k : Nat) (hk : 3 ≤ k) :
    QuadraticDepth4Id K (2 * k) k where
  terms i := {
    coeff := 1
    coeff_ne_zero := one_ne_zero
    factors := [cycleQuadPoly K k hk i]
    factors_quad := by
      intro P hP
      rw [List.mem_singleton.mp hP]
      exact cycleQuadPoly_isQuadraticFactor K k hk i
  }
  sum_eq_zero := by
    have hterm : ∀ i : Fin k,
        (C (1 : K) * [cycleQuadPoly K k hk i].prod) =
          (X ⟨2 * i.val, by omega⟩ * X ⟨2 * i.val + 1, by omega⟩ : MvPolynomial (Fin (2 * k)) K) -
          (X ⟨2 * ((i.val + 1) % k), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < k); omega⟩ *
           X ⟨2 * ((i.val + 1) % k) + 1,
             by have := Nat.mod_lt (i.val + 1) (by omega : 0 < k); omega⟩) := by
      intro i
      simp only [List.prod_singleton, map_one, one_mul, cycleQuadPoly, map_neg,
        neg_mul, one_mul, sub_eq_add_neg]
    change ∑ i : Fin k, (C (1 : K) * [cycleQuadPoly K k hk i].prod) = 0
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    let g : Fin k → MvPolynomial (Fin (2 * k)) K := fun i =>
      X ⟨2 * i.val, by omega⟩ * X ⟨2 * i.val + 1, by omega⟩
    let shift : Fin k ≃ Fin k := {
      toFun := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        ext
        simp only
        have hlt : i.val < k := i.isLt
        by_cases h : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt h]
          have : i.val + 1 + (k - 1) = i.val + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        · have hi : i.val = k - 1 := by omega
          have h1 : i.val + 1 = k := by omega
          rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k), hi]
      right_inv := fun i => by
        ext
        simp only
        have hlt : i.val < k := i.isLt
        by_cases h : i.val = 0
        · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
          have : k - 1 + 1 = k := by omega
          rw [this, Nat.mod_self]
        · have h1 : i.val + (k - 1) = (i.val - 1) + k := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < k)]
          have h2 : i.val - 1 + 1 = i.val := by omega
          rw [h2, Nat.mod_eq_of_lt hlt]
    }
    have hsum_eq : (∑ i : Fin k, g (shift i)) = ∑ i : Fin k, g i :=
      Equiv.sum_comp shift g
    change (∑ i : Fin k, g i) - (∑ i : Fin k, g (shift i)) = 0
    rw [hsum_eq, sub_self]

/-- Helper: coefficient of pair monomial `m_r = single (2r) 1 + single (2r+1) 1`
in `cycleQuadPoly K k hk i`. -/
private theorem coeff_pair_cycleQuadPoly (K : Type*) [Field K] (k : Nat) (hk : 3 ≤ k)
    (i r : Fin k) :
    (cycleQuadPoly K k hk i).coeff
      (Finsupp.single ⟨2 * r.val, by omega⟩ 1 + Finsupp.single ⟨2 * r.val + 1, by omega⟩ 1) =
      (if i.val = r.val then (1 : K) else 0) -
      (if (i.val + 1) % k = r.val then (1 : K) else 0) := by
  unfold cycleQuadPoly
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
    coeff_pair_X_mul_X, coeff_pair_X_mul_X]
  have h1 : (Finsupp.single (⟨2 * i.val, by omega⟩ : Fin (2 * k)) 1 +
      Finsupp.single ⟨2 * i.val + 1, by omega⟩ 1 =
      Finsupp.single ⟨2 * r.val, by omega⟩ 1 + Finsupp.single ⟨2 * r.val + 1, by omega⟩ 1) ↔
      i.val = r.val := by
    rw [single_add_single_eq_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> simp [Fin.ext_iff] at h1 <;> omega
    · intro h; left; exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
  have hnext_lt : (i.val + 1) % k < k := Nat.mod_lt _ (by omega)
  have h2 : (Finsupp.single (⟨2 * ((i.val + 1) % k), by omega⟩ : Fin (2 * k)) 1 +
      Finsupp.single ⟨2 * ((i.val + 1) % k) + 1, by omega⟩ 1 =
      Finsupp.single ⟨2 * r.val, by omega⟩ 1 + Finsupp.single ⟨2 * r.val + 1, by omega⟩ 1) ↔
      (i.val + 1) % k = r.val := by
    rw [single_add_single_eq_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> simp [Fin.ext_iff] at h1 <;> omega
    · intro h; left; exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  ring

/-- **Infinite `k`-Cycle Rank Family Over Every Field `K`:**
For every field `K` and every `k ≥ 3`, `cycleQuadId K k hk` is a simple, minimal
quadratic depth-4 identity of top fan-in `k` with exact `factorRank = k - 1`
(attaining `single_factor_rank_le_k_sub_one`). -/
theorem cycle_quadratic_rank_k_sub_one (K : Type*) [Field K] (k : Nat) (hk : 3 ≤ k) :
    (cycleQuadId K k hk).IsSimpleMinimal ∧ (cycleQuadId K k hk).factorRank = k - 1 := by
  have hS : (cycleQuadId K k hk).IsSimple := by
    intro P hPir hAll
    have hd0 : P ∣ cycleQuadPoly K k hk ⟨0, by omega⟩ := by
      simpa [cycleQuadId, QuadProductTerm.evalTerm] using hAll ⟨0, by omega⟩
    have hd1 : P ∣ cycleQuadPoly K k hk ⟨1, by omega⟩ := by
      simpa [cycleQuadId, QuadProductTerm.evalTerm] using hAll ⟨1, by omega⟩
    have ha0 := hPir.associated_of_dvd
      (cycleQuadPoly_isQuadraticFactor K k hk ⟨0, by omega⟩).1 hd0
    have ha1 := hPir.associated_of_dvd
      (cycleQuadPoly_isQuadraticFactor K k hk ⟨1, by omega⟩).1 hd1
    have ha01 := ha0.symm.trans ha1
    obtain ⟨c, hc, hEq⟩ := associated_iff_exists_C_ne_zero.mp ha01
    have hcoeff := congrArg
      (·.coeff (Finsupp.single (⟨0, by omega⟩ : Fin (2 * k)) 1 +
        Finsupp.single ⟨1, by omega⟩ 1)) hEq
    have hc1 := coeff_pair_cycleQuadPoly K k hk ⟨1, by omega⟩ ⟨0, by omega⟩
    have hc0 := coeff_pair_cycleQuadPoly K k hk ⟨0, by omega⟩ ⟨0, by omega⟩
    simp only [Nat.mul_zero, zero_add] at hc1 hc0
    have hmod1 : (1 + 1) % k = 2 := Nat.mod_eq_of_lt (by omega)
    have hmod0 : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod1] at hc1
    rw [hmod0] at hc0
    simp only [MvPolynomial.coeff_C_mul] at hcoeff
    rw [hc1, hc0] at hcoeff
    norm_num at hcoeff
    exact hc hcoeff.symm
  have hM : (cycleQuadId K k hk).IsMinimal := by
    intro S hSne hSuniv hsum
    have hex_edge : ∃ i : Fin k, i ∈ S ∧
        (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∉ S := by
      by_contra hall
      push Not at hall
      obtain ⟨i0, hi0⟩ := hSne
      have hreach : ∀ t : Nat, (⟨(i0.val + t) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∈ S := by
        intro t
        induction t with
        | zero =>
          have : (⟨(i0.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 := by
            ext; simp [Nat.mod_eq_of_lt i0.isLt]
          rw [this]; exact hi0
        | succ t ih =>
          have hstep := hall _ ih
          have heq : (⟨((i0.val + t) % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(i0.val + (t + 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
            ext; dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          rw [← heq]; exact hstep
      apply hSuniv
      ext x
      simp only [Finset.mem_univ, iff_true]
      let t := (x.val + k - i0.val) % k
      have hxt : (⟨(i0.val + t) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = x := by
        ext
        simp only [t]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i0.val + (x.val + k - i0.val) = x.val + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      rw [← hxt]
      exact hreach t
    obtain ⟨i, hiS, hnextNotS⟩ := hex_edge
    let r : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hc := congrArg
      (·.coeff (Finsupp.single ⟨2 * r.val, by omega⟩ 1 +
        Finsupp.single ⟨2 * r.val + 1, by omega⟩ 1)) hsum
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hc
    have hterm_eq : ∀ j : Fin k,
        (((cycleQuadId K k hk).terms j).evalTerm).coeff
          (Finsupp.single ⟨2 * r.val, by omega⟩ 1 +
            Finsupp.single ⟨2 * r.val + 1, by omega⟩ 1) =
          (if j.val = r.val then (1 : K) else 0) -
          (if (j.val + 1) % k = r.val then (1 : K) else 0) := by
      intro j
      simpa [cycleQuadId, QuadProductTerm.evalTerm] using coeff_pair_cycleQuadPoly K k hk j r
    simp_rw [hterm_eq] at hc
    have hsum_val : (∑ j ∈ S, ((if j.val = r.val then (1 : K) else 0) -
        (if (j.val + 1) % k = r.val then (1 : K) else 0))) = -1 := by
      rw [Finset.sum_sub_distrib]
      have hfirst : (∑ j ∈ S, (if j.val = r.val then (1 : K) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [ite_eq_right]
        intro heq
        have hjr : j = r := Fin.ext heq
        change r ∉ S at hnextNotS
        exact hnextNotS (hjr ▸ hj)
      have hsecond : (∑ j ∈ S, (if (j.val + 1) % k = r.val then (1 : K) else 0)) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [r]
        · intro j _ hji
          rw [ite_eq_right]
          intro heq
          dsimp only [r] at heq
          apply hji
          ext
          by_cases hjlt : j.val + 1 < k <;> by_cases hilt : i.val + 1 < k
          · rw [Nat.mod_eq_of_lt hjlt, Nat.mod_eq_of_lt hilt] at heq; omega
          · have hi1 : i.val + 1 = k := by omega
            rw [Nat.mod_eq_of_lt hjlt, hi1, Nat.mod_self] at heq; omega
          · have hj1 : j.val + 1 = k := by omega
            rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt hilt] at heq; omega
          · omega
        · intro hnot; exact False.elim (hnot hiS)
      rw [hfirst, hsecond, zero_sub]
    rw [hsum_val] at hc
    exact neg_ne_zero.mpr one_ne_zero hc
  have hle : (cycleQuadId K k hk).factorRank ≤ k - 1 :=
    single_factor_rank_le_k_sub_one (by omega) (cycleQuadId K k hk) (fun _ => rfl)
  let v : Fin (k - 1) → MvPolynomial (Fin (2 * k)) K :=
    fun j => cycleQuadPoly K k hk ⟨j.val, by omega⟩
  have hv_lin : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hind : ∀ t : Nat, (ht : t < k - 1) → g ⟨t, ht⟩ = 0 := by
      intro t
      induction t with
      | zero =>
        intro h0
        have hc := congrArg
          (·.coeff (Finsupp.single (⟨0, by omega⟩ : Fin (2 * k)) 1 +
            Finsupp.single ⟨1, by omega⟩ 1)) hg
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hc
        rw [Finset.sum_eq_single (⟨0, h0⟩ : Fin (k - 1))] at hc
        · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hc
          have hc0 := coeff_pair_cycleQuadPoly K k hk ⟨0, by omega⟩ ⟨0, by omega⟩
          simp only [Nat.mul_zero, zero_add] at hc0
          have hmod0 : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod0] at hc0
          simp only [v] at hc
          rw [hc0] at hc
          simpa using hc
        · intro j _ hj0
          rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
          have hcj := coeff_pair_cycleQuadPoly K k hk ⟨j.val, by omega⟩ ⟨0, by omega⟩
          simp only [Nat.mul_zero, zero_add] at hcj
          have hj_ne0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          have hnext_ne0 : (j.val + 1) % k ≠ 0 := by
            rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < k)]; omega
          simp only [v]
          rw [hcj, ite_eq_right hj_ne0, ite_eq_right hnext_ne0, sub_self, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      | succ t ih =>
        intro ht
        have hprev : g ⟨t, by omega⟩ = 0 := ih (by omega)
        have hc := congrArg (·.coeff (Finsupp.single ⟨2 * (t + 1), by omega⟩ 1 +
           Finsupp.single ⟨2 * (t + 1) + 1, by omega⟩ 1)) hg
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hc
        have hterm : ∀ j : Fin (k - 1),
            (g j • v j).coeff (Finsupp.single ⟨2 * (t + 1), by omega⟩ 1 +
               Finsupp.single ⟨2 * (t + 1) + 1, by omega⟩ 1) =
              if j.val = t + 1 then g j else if j.val = t then -g j else 0 := by
          intro j
          rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
          have hcj := coeff_pair_cycleQuadPoly K k hk ⟨j.val, by omega⟩ ⟨t + 1, by omega⟩
          simp only [v]
          rw [hcj, Nat.mod_eq_of_lt (by omega : j.val + 1 < k)]
          by_cases h1 : j.val = t + 1
          · have h2 : j.val + 1 ≠ t + 1 := by omega
            rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]; ring
          · by_cases h2 : j.val = t
            · have h3 : j.val + 1 = t + 1 := by omega
              rw [ite_eq_right h1, ite_eq_left h3, ite_eq_right h1, ite_eq_left h2]; ring
            · have h3 : j.val + 1 ≠ t + 1 := by omega
              rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h1, ite_eq_right h2]; ring
        simp_rw [hterm] at hc
        rw [Finset.sum_eq_single (⟨t + 1, ht⟩ : Fin (k - 1))] at hc
        · simpa using hc
        · intro j _ hjt
          by_cases h1 : j.val = t + 1
          · exact False.elim (hjt (Fin.ext h1))
          · by_cases h2 : j.val = t
            · rw [ite_eq_right h1, ite_eq_left h2]
              have hjeq : j = ⟨t, by omega⟩ := Fin.ext h2
              rw [hjeq, hprev, neg_zero]
            · rw [ite_eq_right h1, ite_eq_right h2]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    intro j
    exact hind j.val j.isLt
  have hge : k - 1 ≤ (cycleQuadId K k hk).factorRank := by
    have hsub : Submodule.span K (Set.range v) ≤ (cycleQuadId K k hk).factorSpan := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨⟨j.val, by omega⟩, List.mem_singleton_self _⟩
    have hfin : Module.Finite K (cycleQuadId K k hk).factorSpan := by
      unfold QuadraticDepth4Id.factorSpan
      rw [← (cycleQuadId K k hk).coe_allFactorsFinset]
      exact Module.Finite.span_of_finite K (Finset.finite_toSet _)
    have h1 := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hv_lin, Fintype.card_fin] at h1
    exact h1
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
