/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound.IndPoly
import CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound.OrbitAvg
import CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound.BivariatePoly
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
import CslibFrontier.Foundations.Analysis.InteriorEhlichZeller
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Quantum query lower bound for the Collision problem

Proves the `Ω(n^{1/3})` quantum query lower bound (`n ≤ 76800 * T ^ 3`) for distinguishing
`2`-to-`1` from `1`-to-`1` functions `Fin n → Fin n` (`Cslib.Quantum.collision_query_lower_bound`)
[Aaronson2002Collision], [AaronsonShi2004], [Kutin2005], and the `k = 2` statistical distance
witness (`0` vs. `3 / 4`, `Cslib.Quantum.collision_tv_dist_oneToOne`,
`Cslib.Quantum.collision_tv_dist_twoToOne`) [SahaiVadhan2003].

1. **Indicator polynomiality**
   (`CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound.IndPoly`):
   `measureProb` expands as a degree-`2 T` indicator-product map
   [BealsBuhrmanCleveMoscaDeWolf2001].
2. **Orbit symmetrization & bivariate polynomiality**
   (`CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound.OrbitAvg`,
   `CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound.BivariatePoly`):
   `(π, σ)`-averaging on two-block functions yields bivariate polynomials `Q^{(r₂)}`
   (`r₂ ∈ {1, 2}`) of total degree at most `d`.
3. **Univariate slices & Markov bound**: bridging `Q^{(1)}(2 ⌊n / 4⌋, 2)` and
   `Q^{(2)}(n - 2 ⌊n / 4⌋, 1)` with Ehlich–Zeller
   (`Polynomial.abs_eval_le_two_mul_of_forall_nat_interior`) and Nisan–Szegedy
   (`Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative`) yields `n ≤ 9600 * d ^ 3`.

## Main results

* `Cslib.Quantum.isTwoToOne_card_image`: twice the image size of a `2`-to-`1` function equals `n`.
* `Cslib.Quantum.collision_isIndPoly_lower_bound`: `n ≤ 9600 * d ^ 3` for `IsIndPolyMap d P`
  [AaronsonShi2004], [Kutin2005].
* `Cslib.Quantum.collision_query_lower_bound`,
  `Cslib.Quantum.collision_query_lower_bound_measureOut`: `n ≤ 76800 * T ^ 3` query bounds
  [Aaronson2002Collision], [AaronsonShi2004], [Kutin2005].
* `Cslib.Quantum.collision_tv_dist_oneToOne`, `Cslib.Quantum.collision_tv_dist_twoToOne`: exact
  `k = 2` statistical distance (`0` vs. `3 / 4`) [Aaronson2002Collision], [SahaiVadhan2003].

## Scope

This module proves the black-box quantum value-query lower bound (`n ≤ 76800 * T ^ 3`) for
distinguishing `2`-to-`1` from `1`-to-`1` functions `Fin n → Fin n` and the exact `k = 2` total
variation separation (`0` vs. `3 / 4`) witnessing the `StatisticalDifference (2 / 3) (1 / 3)`
promise reduction. It does not formalize the full relativized Turing-machine diagonalization
yielding a recursive oracle `A` with `SZK^A ⊄ BQP^A`.

## References

* [S. Aaronson, *Quantum Lower Bound for the Collision Problem*][Aaronson2002Collision].
* [S. Aaronson, Y. Shi, *Quantum Lower Bounds for the Collision and the Element Distinctness
  Problems*][AaronsonShi2004].
* [S. Kutin, *Quantum Lower Bound for the Collision Problem with Small Range*][Kutin2005].
* [R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf, *Quantum Lower Bounds by
  Polynomials*][BealsBuhrmanCleveMoscaDeWolf2001].
* [N. Nisan, M. Szegedy, *On the Degree of Boolean Functions as Real
  Polynomials*][NisanSzegedy1994].
* [A. Sahai, S. Vadhan, *A Complete Problem for Statistical Zero Knowledge*][SahaiVadhan2003].
-/

public section

namespace Cslib.Quantum

open Finset
open scoped BigOperators Cslib.Probability.PMF

/-- For any `2`-to-`1` function `f : Fin n → Fin n`, twice the image size equals `n`. -/
theorem isTwoToOne_card_image {n : ℕ} {f : Fin n → Fin n} (hf : IsTwoToOne f) :
    2 * (Finset.univ.image f).card = n := by
  have hsum :
      ∑ y ∈ Finset.univ.image f, (Finset.univ.filter fun x : Fin n => f x = y).card = n := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := Finset.univ.image f) (f := f) (fun x _ => mem_image_of_mem f (mem_univ x))
    simpa using h1.symm
  have hconst : ∀ y ∈ Finset.univ.image f,
      (Finset.univ.filter fun x : Fin n => f x = y).card = 2 := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    exact hf.card_fiber_eq_two x
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  exact hsum

/-! ### Univariate slices of bivariate polynomials and unified `n ≤ 9600 d³` bound -/

private theorem natDegree_aeval_linear_le {d : ℕ} (Q : MvPolynomial (Fin 2) ℝ)
    (hQ : Q.totalDegree ≤ d) (a₀ b₀ a₁ b₁ : ℝ) :
    (MvPolynomial.aeval
      ![Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀,
        Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁] Q).natDegree ≤ d := by
  classical
  let g : Fin 2 → Polynomial ℝ :=
    ![Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀,
      Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁]
  have hlin : ∀ i : Fin 2, (g i).natDegree ≤ 1 := fun i => by
    fin_cases i
    · dsimp [g]
      nat_degree
    · dsimp [g]
      nat_degree
  change (MvPolynomial.aeval g Q).natDegree ≤ d
  rw [MvPolynomial.as_sum Q, map_sum]
  simp only [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, MvPolynomial.aeval_C,
    Polynomial.algebraMap_eq, map_prod, map_pow, MvPolynomial.aeval_X]
  nat_degree
  rename_i s hs
  exact (MvPolynomial.le_totalDegree hs).trans hQ

private theorem eval_aeval_linear (Q : MvPolynomial (Fin 2) ℝ) (a₀ b₀ a₁ b₁ x : ℝ) :
    (MvPolynomial.aeval
      ![Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀,
        Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁] Q).eval x =
    MvPolynomial.eval ![a₀ * x + b₀, a₁ * x + b₁] Q := by
  let lin : Fin 2 → Polynomial ℝ :=
    ![Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀,
      Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁]
  have h := MvPolynomial.comp_aeval_apply (Polynomial.aeval x) (f := lin) Q
  change (Polynomial.aeval x) (MvPolynomial.aeval lin Q) = _
  rw [h, MvPolynomial.aeval_eq_eval]
  have hvec : (fun i : Fin 2 => (Polynomial.aeval x) (lin i)) =
      ![a₀ * x + b₀, a₁ * x + b₁] := by
    ext i
    fin_cases i <;> simp [lin]
  rw [hvec]

private theorem eval_slice_mem_Icc_of_bivariate_grid {n d s mstar r : ℕ}
    {Q : MvPolynomial (Fin 2) ℝ} (hQ : Q.totalDegree ≤ d) (hd : 0 < d)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hm1 : 7 * n ≤ 16 * mstar) (hm2 : 16 * mstar ≤ 9 * n)
    (hr1 : 1 ≤ r) (hrR : r ≤ n / (640 * d))
    (hgrid : ∀ r' j : ℕ, 1 ≤ r' → j * (s * r') ≤ n →
      MvPolynomial.eval ![(j * (s * r') : ℝ), (r' : ℝ)] Q ∈ Set.Icc (0 : ℝ) 1) :
    MvPolynomial.eval ![(mstar : ℝ), (r : ℝ)] Q ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2) := by
  set stepR := s * r
  have hstep_pos : 0 < stepR := Nat.mul_pos (by omega) (by omega)
  have hstep_le : stepR * (320 * d) ≤ n := by
    have h1 : (n / (640 * d)) * (640 * d) ≤ n := Nat.div_mul_le_self n (640 * d)
    have h2 : stepR ≤ 2 * (n / (640 * d)) := Nat.mul_le_mul hs2 hrR
    nlinarith
  set Nr : ℕ := n / stepR
  have hNr_ge : 320 * d ≤ Nr := (Nat.le_div_iff_mul_le hstep_pos).2 (by nlinarith)
  let p : Polynomial ℝ :=
    MvPolynomial.aeval
      ![Polynomial.C (stepR : ℝ) * Polynomial.X + Polynomial.C (0 : ℝ),
        Polynomial.C (0 : ℝ) * Polynomial.X + Polynomial.C (r : ℝ)] Q -
    Polynomial.C (1 / 2 : ℝ)
  have hp_deg : p.natDegree ≤ d :=
    Polynomial.natDegree_sub_C.le.trans (natDegree_aeval_linear_le Q hQ stepR 0 0 r)
  have hp_eval : ∀ y : ℝ, p.eval y =
      MvPolynomial.eval ![(y * (stepR : ℝ)), (r : ℝ)] Q - 1 / 2 := by
    intro y
    simp only [p, Polynomial.eval_sub, Polynomial.eval_C]
    congr 1
    simpa [mul_comm] using eval_aeval_linear Q stepR 0 0 r y
  have hp_grid : ∀ j : ℕ, j ≤ Nr → |p.eval (j : ℝ)| ≤ 1 / 2 := by
    intro j hj
    rw [hp_eval]
    have hjstep : j * stepR ≤ n :=
      (Nat.mul_le_mul_right stepR hj).trans (Nat.div_mul_le_self n stepR)
    have hmem := hgrid r j hr1 hjstep
    have heq : ![(j : ℝ) * (stepR : ℝ), (r : ℝ)] = ![(j * (s * r) : ℝ), (r : ℝ)] := by
      ext i
      fin_cases i <;> simp [stepR, Nat.cast_mul]
    rw [heq]
    exact abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  set x₀ : ℝ := (mstar : ℝ) / (stepR : ℝ)
  have hstepR_pos : (0 : ℝ) < stepR := by exact_mod_cast hstep_pos
  have hx₀_Icc : x₀ ∈ Set.Icc ((Nr : ℝ) / 4) (3 * (Nr : ℝ) / 4) := by
    have hNr_le : Nr * stepR ≤ n := Nat.div_mul_le_self n stepR
    have hNr_gt : n < (Nr + 1) * stepR := by
      rw [Nat.succ_mul]
      exact Nat.lt_div_mul_add hstep_pos
    have hstep_small : 320 * stepR ≤ n := by nlinarith
    constructor
    · rw [div_le_div_iff₀ (by norm_num) hstepR_pos]
      cast_nlinarith [hNr_le, hm1]
    · rw [div_le_div_iff₀ hstepR_pos (by norm_num)]
      cast_nlinarith [hNr_gt, hstep_small, hm2]
  have hint := Polynomial.abs_eval_le_two_mul_of_forall_nat_interior
    hp_deg hNr_ge hp_grid hx₀_Icc
  rw [hp_eval, div_mul_cancel₀ _ hstepR_pos.ne'] at hint
  have hle := abs_le.1 hint
  exact ⟨by linarith, by linarith⟩

private theorem le_mul_cube_of_bivariate_gap {n d s mstar : ℕ} {Q : MvPolynomial (Fin 2) ℝ}
    (hQ : Q.totalDegree ≤ d) (hd : 0 < d) (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    (hm1 : 7 * n ≤ 16 * mstar) (hm2 : 16 * mstar ≤ 9 * n)
    (hgrid : ∀ r j : ℕ, 1 ≤ r → j * (s * r) ≤ n →
      MvPolynomial.eval ![(j * (s * r) : ℝ), (r : ℝ)] Q ∈ Set.Icc (0 : ℝ) 1)
    (hgap : (1 / 6 : ℝ) ≤
      |MvPolynomial.eval ![(mstar : ℝ), 2] Q - MvPolynomial.eval ![(mstar : ℝ), 1] Q|) :
    n ≤ 9600 * d ^ 3 := by
  set R : ℕ := n / (640 * d)
  by_cases hR2 : R < 2
  · have hnd : n < 1280 * d := by
      have hlt : n < (R + 1) * (640 * d) := by
        rw [Nat.succ_mul]
        exact Nat.lt_div_mul_add (show 0 < 640 * d by omega)
      have hmul : (R + 1) * (640 * d) ≤ 2 * (640 * d) := Nat.mul_le_mul_right _ hR2
      omega
    have hd1 : d ≤ d ^ 3 := by
      have hsq : 1 ≤ d * d := Nat.mul_pos hd hd
      calc d = d * 1 := by ring
        _ ≤ d * (d * d) := Nat.mul_le_mul_left d hsq
        _ = d ^ 3 := by ring
    omega
  · push Not at hR2
    let h : Polynomial ℝ :=
      MvPolynomial.aeval
        ![Polynomial.C (0 : ℝ) * Polynomial.X + Polynomial.C (mstar : ℝ),
          Polynomial.C (1 : ℝ) * Polynomial.X + Polynomial.C (1 : ℝ)] Q
    have hh_deg : h.natDegree ≤ d := natDegree_aeval_linear_le Q hQ 0 mstar 1 1
    have hh_eval : ∀ x : ℝ, h.eval x = MvPolynomial.eval ![(mstar : ℝ), x + 1] Q := fun x => by
      simpa [h] using eval_aeval_linear Q 0 mstar 1 1 x
    have hh_grid : ∀ k : ℕ, k ≤ R - 1 → h.eval (k : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2) := by
      intro k hk
      rw [hh_eval]
      have hcast : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by simp
      rw [hcast]
      exact eval_slice_mem_Icc_of_bivariate_grid hQ hd hs1 hs2 hm1 hm2 (by omega) (by omega) hgrid
    have hdiff : (1 / 6 : ℝ) ≤ |h.eval 1 - h.eval 0| := by
      rw [hh_eval 1, hh_eval 0]
      norm_num
      exact hgap
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun z => h.eval z)
      (fun z => (Polynomial.derivative h).eval z) (by norm_num : (0 : ℝ) < 1)
      h.continuous.continuousOn (fun z _ => h.hasDerivAt z)
    have hderiv_ge : (1 / 6 : ℝ) ≤ |(Polynomial.derivative h).eval ξ| := by
      rw [hξ_eq]
      simpa using hdiff
    have hξ_Icc : ξ ∈ Set.Icc (0 : ℝ) (R - 1 : ℕ) := by
      have h1le : (1 : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ R - 1)
      exact ⟨hξ_mem.1.le, hξ_mem.2.le.trans h1le⟩
    have hns := Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative hh_deg
      (show 0 < R - 1 by omega) hh_grid hξ_Icc (by norm_num : (0 : ℝ) ≤ 1 / 6) hderiv_ge
    have hR_le : ((R - 1 : ℕ) : ℝ) ≤ 13 * (d : ℝ) ^ 2 := by nlinarith
    have hR_nat : R - 1 ≤ 13 * d ^ 2 := by exact_mod_cast hR_le
    have hR_bound : R ≤ 13 * d ^ 2 + 1 := by omega
    have hdiv_lt : n < (R + 1) * (640 * d) := by
      rw [Nat.succ_mul]
      exact Nat.lt_div_mul_add (show 0 < 640 * d by omega)
    nlinarith

/-! ### Main theorems: polynomial and quantum query `Ω(n^{1/3})` lower bounds for Collision -/

private theorem isTwoToOne_twoBlockFun {n m : ℕ} (hmn : m ≤ n) (hd₁ : 2 ∣ m) (hd₂ : 2 ∣ (n - m)) :
    IsTwoToOne (twoBlockFun n m 2 2 hmn) := by
  intro y
  rw [card_fiber_twoBlockFun (by norm_num) (by norm_num) hmn hd₁ hd₂]
  split_ifs <;> simp

private theorem collision_isIndPoly_pos_deg {n d : ℕ} (hd2_n : 2 ∣ n)
    {P : (Fin n → Fin n) → ℝ} (hP_poly : IsIndPolyMap d P) {a b : ℝ} (hab : a + 1 / 3 ≤ b)
    (h1 : ∀ f : Fin n → Fin n, Function.Injective f → P f ≤ a)
    (h2 : ∀ f : Fin n → Fin n, IsTwoToOne f → b ≤ P f) : 0 < d := by
  by_contra hd0
  have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
  subst hd_eq
  obtain ⟨c, hc⟩ := hP_poly
  have hconst : ∀ f₁ f₂ : Fin n → Fin n, P f₁ = P f₂ := fun f₁ f₂ => by
    rw [hc f₁, hc f₂]
    exact sum_congr rfl fun _ _ => by simp
  have hp1 := h1 _ (isOneToOne_twoBlockFun (Nat.zero_le n))
  have hp2 := h2 _ (isTwoToOne_twoBlockFun (Nat.zero_le n) (dvd_zero 2) (by simpa using hd2_n))
  rw [hconst _ (twoBlockFun n 0 1 1 (Nat.zero_le n))] at hp2
  linarith

private theorem eval_bivariate_grid_mem_Icc {n s : ℕ} (hsn : s ∣ n)
    {P : (Fin n → Fin n) → ℝ} (hP_Icc : ∀ f, P f ∈ Set.Icc (0 : ℝ) 1)
    {Q : MvPolynomial (Fin 2) ℝ}
    (hQ_eval : ∀ (m r₁ : ℕ) (_hr₁ : 0 < r₁) (hmn : m ≤ n), r₁ ∣ m → s ∣ (n - m) →
      MvPolynomial.eval ![(m : ℝ), (r₁ : ℝ)] Q =
        orbitAvg (twoBlockFun n m r₁ s hmn) P) :
    ∀ r j : ℕ, 1 ≤ r → j * (s * r) ≤ n →
      MvPolynomial.eval ![(j * (s * r) : ℝ), (r : ℝ)] Q ∈ Set.Icc (0 : ℝ) 1 := by
  intro r j hr hj
  have hd_r : r ∣ j * (s * r) := ⟨j * s, by ring⟩
  have hd_s : s ∣ (n - j * (s * r)) := Nat.dvd_sub hsn ⟨j * r, by ring⟩
  have hvec : ![(j : ℝ) * ((s : ℕ) * (r : ℝ)), (r : ℝ)] =
      ![((j * (s * r) : ℕ) : ℝ), (r : ℝ)] := by
    ext i
    fin_cases i <;> simp
  rw [hvec, hQ_eval (j * (s * r)) r hr hj hd_r hd_s]
  exact orbitAvg_mem_Icc _ P hP_Icc

/-- **Polynomial Collision lower bound** [AaronsonShi2004], [Kutin2005]: for every even `n`, any
`[0, 1]`-bounded degree-`d` indicator-product polynomial `P : (Fin n → Fin n) → ℝ` that separates
`1`-to-`1` functions (`P f ≤ a`) from `2`-to-`1` functions (`b ≤ P f`) with gap `a + 1 / 3 ≤ b`
satisfies `n ≤ 9600 * d ^ 3`. -/
theorem collision_isIndPoly_lower_bound {n d : ℕ} (hn_even : Even n)
    {P : (Fin n → Fin n) → ℝ} (hP_poly : IsIndPolyMap d P)
    (hP_Icc : ∀ f, P f ∈ Set.Icc (0 : ℝ) 1)
    {a b : ℝ} (hab : a + 1 / 3 ≤ b)
    (h1 : ∀ f : Fin n → Fin n, Function.Injective f → P f ≤ a)
    (h2 : ∀ f : Fin n → Fin n, IsTwoToOne f → b ≤ P f) :
    n ≤ 9600 * d ^ 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact Nat.zero_le _
  have hd2_n : 2 ∣ n := even_iff_two_dvd.1 hn_even
  have hd_pos : 0 < d := collision_isIndPoly_pos_deg hd2_n hP_poly hab h1 h2
  by_cases hn_small : n ≤ 9600
  · have : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d hd_pos
    omega
  push Not at hn_small
  by_cases hdn : d ≤ n
  · obtain ⟨Q₁, hQ₁_deg, hQ₁_eval⟩ :=
      exists_bivariate_poly_isIndPoly (r₂ := 1) hP_poly hdn Nat.one_pos
    obtain ⟨Q₂, hQ₂_deg, hQ₂_eval⟩ :=
      exists_bivariate_poly_isIndPoly (r₂ := 2) hP_poly hdn (by norm_num)
    set m₁ : ℕ := 2 * (n / 4)
    set m₂ : ℕ := n - m₁
    have hm₁_le : m₁ ≤ n := by omega
    have hm₁_dvd : 2 ∣ m₁ := dvd_mul_right 2 _
    have hm₂_dvd : 2 ∣ m₂ := Nat.dvd_sub hd2_n hm₁_dvd
    have hbridge : MvPolynomial.eval ![(m₁ : ℝ), 2] Q₁ = MvPolynomial.eval ![(m₂ : ℝ), 1] Q₂ := by
      have hL := hQ₁_eval m₁ 2 (by norm_num) hm₁_le hm₁_dvd (one_dvd _)
      have hR := hQ₂_eval m₂ 1 Nat.one_pos (Nat.sub_le n m₁) (one_dvd _)
        (by simpa [m₂, Nat.sub_sub_self hm₁_le] using hm₁_dvd)
      norm_num at hL hR
      rw [hL, hR]
      exact orbitAvg_twoBlockFun_bridge hm₁_le hm₁_dvd P
    have hQ₁_one : MvPolynomial.eval ![(m₁ : ℝ), 1] Q₁ ≤ a := by
      have hev := hQ₁_eval m₁ 1 Nat.one_pos hm₁_le (one_dvd _) (one_dvd _)
      norm_num at hev
      rw [hev]
      exact orbitAvg_le_of_forall _ P fun π σ =>
        h1 _ (σ.injective.comp ((isOneToOne_twoBlockFun hm₁_le).comp π.injective))
    have hQ₂_two : b ≤ MvPolynomial.eval ![(m₂ : ℝ), 2] Q₂ := by
      have hev := hQ₂_eval m₂ 2 (by norm_num) (Nat.sub_le n m₁) hm₂_dvd
        (by simpa [m₂, Nat.sub_sub_self hm₁_le] using hm₁_dvd)
      norm_num at hev
      rw [hev]
      exact le_orbitAvg_of_forall _ P fun π σ => h2 _ (IsTwoToOne.comp_perm
        (isTwoToOne_twoBlockFun (Nat.sub_le n m₁) hm₂_dvd
          (by simpa [m₂, Nat.sub_sub_self hm₁_le] using hm₁_dvd)) π σ)
    by_cases hα : (a + b) / 2 ≤ MvPolynomial.eval ![(m₁ : ℝ), 2] Q₁
    · refine le_mul_cube_of_bivariate_gap (s := 1) (mstar := m₁) hQ₁_deg hd_pos
        le_rfl (by omega) (by omega) (by omega)
        (eval_bivariate_grid_mem_Icc (one_dvd n) hP_Icc hQ₁_eval) ?_
      rw [abs_of_nonneg (by linarith)]
      linarith
    · push Not at hα
      refine le_mul_cube_of_bivariate_gap (s := 2) (mstar := m₂) hQ₂_deg hd_pos
        (by omega) le_rfl (by omega) (by omega)
        (eval_bivariate_grid_mem_Icc hd2_n hP_Icc hQ₂_eval) ?_
      rw [abs_of_nonneg (by linarith [hbridge])]
      linarith [hbridge]
  · push Not at hdn
    have : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd_pos
    nlinarith

/-- **Quantum query lower bound for Collision** [Aaronson2002Collision], [AaronsonShi2004],
[Kutin2005]: for every even `n` and every per-symbol oracle unitary family `step`, any `T`-query
quantum value-query algorithm that accepts every `2`-to-`1` function `f : Fin n → Fin n` with
probability at least `2 / 3` and every `1`-to-`1` function with probability at most `1 / 3`
satisfies `n ≤ 76800 * T ^ 3` (`T = Ω(n^{1/3})`). -/
theorem collision_query_lower_bound {n : ℕ} (hn_even : Even n)
    {V W : Type*} [Fintype V] [Fintype W]
    (step : Fin n → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin n) V W →ₗᵢ[ℂ] ValueState (Fin n) V W)
    {ψ₀ : ValueState (Fin n) V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S : Finset (Fin n × V × W))
    (h1 : ∀ f : Fin n → Fin n, Function.Injective f →
      measureProb (runValue step U ψ₀ f T) S ≤ 1 / 3)
    (h2 : ∀ f : Fin n → Fin n, IsTwoToOne f → 2 / 3 ≤ measureProb (runValue step U ψ₀ f T) S) :
    n ≤ 76800 * T ^ 3 := by
  have hP_poly := measureProb_runValue_eq_sum_indProd step U ψ₀ T S
  have hP_Icc : ∀ f : Fin n → Fin n,
      measureProb (runValue step U ψ₀ f T) S ∈ Set.Icc (0 : ℝ) 1 := fun f => by
    refine ⟨measureProb_nonneg _ S, ?_⟩
    have hle := measureProb_le_measureProb_univ (runValue step U ψ₀ f T) S
    rw [measureProb_univ, norm_runValue, hψ₀, one_pow] at hle
    exact hle
  have hbound := collision_isIndPoly_lower_bound hn_even hP_poly hP_Icc
    (a := 1 / 3) (b := 2 / 3) (by norm_num) h1 h2
  linarith

/-- Readout (`Cslib.Quantum.measureOut`) form of `Cslib.Quantum.collision_query_lower_bound`. -/
theorem collision_query_lower_bound_measureOut {n : ℕ} (hn_even : Even n)
    {V W : Type*} [Fintype V] [Fintype W]
    (step : Fin n → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin n) V W →ₗᵢ[ℂ] ValueState (Fin n) V W)
    {ψ₀ : ValueState (Fin n) V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : Fin n × V × W → Bool)
    (h1 : ∀ f : Fin n → Fin n, Function.Injective f →
      measureOut (runValue step U ψ₀ f T) (by rw [norm_runValue, hψ₀]) out true ≤
        ENNReal.ofReal (1 / 3))
    (h2 : ∀ f : Fin n → Fin n, IsTwoToOne f →
      ENNReal.ofReal (2 / 3) ≤
        measureOut (runValue step U ψ₀ f T) (by rw [norm_runValue, hψ₀]) out true) :
    n ≤ 76800 * T ^ 3 := by
  let S : Finset (Fin n × V × W) := Finset.univ.filter fun p => out p = true
  have hS : ({a | out a = true} : Finset _) = S := by
    ext a
    simp [S]
  refine collision_query_lower_bound hn_even step U hψ₀ T S (fun f hf => ?_) (fun f hf => ?_)
  · have hm := h1 f hf
    rw [measureOut_eq_ofReal_measureProb, hS] at hm
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hm
  · have hm := h2 f hf
    rw [measureOut_eq_ofReal_measureProb, hS] at hm
    exact (ENNReal.ofReal_le_ofReal_iff (measureProb_nonneg _ S)).1 hm

/-! ### Exact `SZK` (`StatisticalDifference`) statistical distance witness for Collision -/

/-- On any injective (`1`-to-`1`) function `f : Fin n → Fin n` (`[NeZero n]`), the `2`-sample
output distribution `(f(U₁), f(U₂))` has canonical statistical distance `0` from the uniform
distribution on `Fin n × Fin n` (witnessing the NO-side `≤ 1 / 3` of
`StatisticalDifference (2 / 3) (1 / 3)` [SahaiVadhan2003]). -/
theorem collision_tv_dist_oneToOne {n : ℕ} [NeZero n] {f : Fin n → Fin n}
    (hf : Function.Injective f) :
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)).map (Prod.map f f))
      (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)) = 0 := by
  have hbij : Function.Bijective (Prod.map f f) :=
    ⟨hf.prodMap hf, (Finite.injective_iff_surjective.1 hf).prodMap
      (Finite.injective_iff_surjective.1 hf)⟩
  let e : (Fin n × Fin n) ≃ (Fin n × Fin n) := Equiv.ofBijective (Prod.map f f) hbij
  have heq : (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)).map (Prod.map f f) =
      Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n) :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv e
  rw [heq, dist_self]

private theorem isTwoToOne_card_fiber_prod {n : ℕ} {f : Fin n → Fin n} (hf : IsTwoToOne f)
    (y : Fin n × Fin n) :
    (Finset.univ.filter fun x : Fin n × Fin n => (f x.1, f x.2) = y).card =
      if y ∈ Finset.univ.image f ×ˢ Finset.univ.image f then 4 else 0 := by
  classical
  have hfib : ∀ z : Fin n,
      (Finset.univ.filter fun x : Fin n => f x = z).card =
        if z ∈ Finset.univ.image f then 2 else 0 := by
    intro z
    split_ifs with hz
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hz
      exact hf.card_fiber_eq_two x
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hfx
      exact hz (mem_image.2 ⟨x, mem_univ x, hfx⟩)
  rcases y with ⟨y₁, y₂⟩
  have heq : (Finset.univ.filter fun x : Fin n × Fin n => (f x.1, f x.2) = (y₁, y₂)) =
      (Finset.univ.filter fun x₁ : Fin n => f x₁ = y₁) ×ˢ
      (Finset.univ.filter fun x₂ : Fin n => f x₂ = y₂) := by
    ext ⟨x₁, x₂⟩
    simp
  rw [heq, card_product, hfib y₁, hfib y₂]
  by_cases h1 : y₁ ∈ Finset.univ.image f <;> by_cases h2 : y₂ ∈ Finset.univ.image f <;>
    simp [h1, h2]

private theorem uniformOfFintype_map_prod_toReal {n : ℕ} [NeZero n] (f : Fin n → Fin n)
    (y : Fin n × Fin n) :
    (((Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)).map (Prod.map f f) y).toReal) =
      (((Finset.univ.filter fun x : Fin n × Fin n => (f x.1, f x.2) = y).card : ℝ) /
        ((n : ℝ) ^ 2)) := by
  classical
  rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _)]
  have hsum : (∑ x : Fin n × Fin n,
        if y = Prod.map f f x then
          Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n) x
        else 0) =
      ((Finset.univ.filter fun x : Fin n × Fin n => (f x.1, f x.2) = y).card : ENNReal) *
        (((n * n : ℕ) : ENNReal)⁻¹) := by
    have hite : ∀ x : Fin n × Fin n,
        (if y = Prod.map f f x then
          Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n) x else 0) =
        if (f x.1, f x.2) = y then (((n * n : ℕ) : ENNReal)⁻¹) else 0 := by
      intro ⟨x₁, x₂⟩
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
        Fintype.card_fin, Prod.map_apply, eq_comm]
    simp_rw [hite]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  trans (((Finset.univ.filter fun x : Fin n × Fin n => (f x.1, f x.2) = y).card : ENNReal) *
      (((n * n : ℕ) : ENNReal)⁻¹)).toReal
  · congr 1
    refine (Finset.sum_congr rfl fun x _ => ?_).trans hsum
    by_cases h : y = Prod.map f f x <;> simp [h]
  · ennreal_to_real
    push_cast
    ring

/-- On any `2`-to-`1` function `f : Fin n → Fin n` (`[NeZero n]`), the `2`-sample output
distribution `(f(U₁), f(U₂))` has exact canonical statistical distance `3 / 4 ≥ 2 / 3` from the
uniform distribution on `Fin n × Fin n` (witnessing the YES-side `≥ 2 / 3` of
`StatisticalDifference (2 / 3) (1 / 3)` [Aaronson2002Collision], [SahaiVadhan2003]). -/
theorem collision_tv_dist_twoToOne {n : ℕ} [NeZero n] {f : Fin n → Fin n} (hf : IsTwoToOne f) :
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)).map (Prod.map f f))
      (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)) = 3 / 4 := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let im : Finset (Fin n) := Finset.univ.image f
  have him : 2 * im.card = n := isTwoToOne_card_image hf
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hunif_toReal : ∀ y : Fin n × Fin n,
      (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n) y).toReal = 1 / ((n : ℝ) ^ 2) := by
    intro y
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin]
    ennreal_to_real
    push_cast
    ring
  change (∑ y : Fin n × Fin n,
      |((Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)).map (Prod.map f f) y).toReal -
        (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n) y).toReal|) / 2 = 3 / 4
  have hterm : ∀ y : Fin n × Fin n,
      |((Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)).map (Prod.map f f) y).toReal -
          (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n) y).toReal| =
        if y ∈ im ×ˢ im then 3 / ((n : ℝ) ^ 2) else 1 / ((n : ℝ) ^ 2) := by
    intro y
    rw [uniformOfFintype_map_prod_toReal f y, hunif_toReal y, isTwoToOne_card_fiber_prod hf y]
    split_ifs
    · push_cast
      have hsub : (4 : ℝ) / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 2 = 3 / (n : ℝ) ^ 2 := by ring
      rw [hsub, abs_of_pos (by positivity)]
    · push_cast
      have hsub : (0 : ℝ) / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 2 = -(1 / (n : ℝ) ^ 2) := by ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  have hfilt2 : (Finset.univ.filter fun y : Fin n × Fin n => y ∉ im ×ˢ im) = (im ×ˢ im)ᶜ := by
    ext y
    simp
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hfilt2, card_compl, card_product,
    Fintype.card_prod, Fintype.card_fin]
  have him_le : im.card * im.card ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.cast_sub him_le]
  have himR : (im.card : ℝ) = (n : ℝ) / 2 := by cast_linarith [him]
  push_cast
  rw [himR]
  field_simp
  ring

end Cslib.Quantum
