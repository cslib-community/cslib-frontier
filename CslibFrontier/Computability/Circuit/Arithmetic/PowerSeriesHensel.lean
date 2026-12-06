/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Foundations.Data.MvPolynomial.Hessian
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Power-series matrix-rank lower-semicontinuity and smooth-zero Hensel lifting

This module provides the two algebraic-geometric primitives needed to transfer Hessian-rank
lower bounds from exact determinantal representations to approximative (border) determinantal
representations over any field `K` (characteristic-free) [Burgisser2000]:

1. **Matrix-rank lower-semicontinuity (`Matrix.rank_map_le_rank_map_of_injective`,
   `Matrix.rank_map_constantCoeff_le_rank_map_ofPowerSeries`):** For any matrix `M` over a
   commutative ring `R`, any specialization `φ : R →+* K` to a field, and any injective embedding
   `ψ : R →+* L` into a field, `(M.map φ).rank ≤ (M.map ψ).rank`. In particular, for any matrix
   `M` of formal power series over `K`, evaluating at `X = 0` (`PowerSeries.constantCoeff`) does
   not exceed its rank over the formal Laurent series field `K⸨X⸩`
   (`HahnSeries.ofPowerSeries ℤ K`).
2. **Characteristic-free smooth-zero Hensel lifting in `K⟦X⟧`
   (`Cslib.Circuits.Arithmetic.exists_powerSeries_root_of_smooth_univariate`,
   `Cslib.Circuits.Arithmetic.exists_powerSeries_zero_of_smooth_approximates`):** Any smooth
   root of a polynomial over `K` (where `f(x₀) = 0` and `(∂_{i₀} f)(x₀) ≠ 0`) lifts to an exact
   `K⟦X⟧`-valued root `xtilde` with constant term `x₀` of every polynomial `Q : MvPolynomial σ K⸨X⸩`
   satisfying `Approximates Q f`. Combined with rank lower-semicontinuity, the Hessian rank of `f`
   at `x₀` is bounded above by the Hessian rank of `Q` at `xtilde`
   (`Cslib.Circuits.Arithmetic.rank_hessian_le_rank_hessian_of_approximates`).

## Main results

* `Matrix.rank_map_le_rank_map_of_injective`: general specialization-vs.-embedding rank
  lower-semicontinuity.
* `Matrix.rank_map_constantCoeff_le_rank_map_ofPowerSeries`: power-series to Laurent-series
  matrix-rank lower-semicontinuity.
* `Cslib.Circuits.Arithmetic.Approximates.exists_powerSeries_eq`: every `Q` approximating `f`
  comes from a power-series polynomial `Qps` reducing to `f` at `X = 0`.
* `Cslib.Circuits.Arithmetic.exists_powerSeries_root_of_smooth_univariate`: characteristic-free
  univariate Hensel lifting in `K⟦X⟧`.
* `Cslib.Circuits.Arithmetic.exists_powerSeries_zero_of_smooth_approximates`: smooth-zero lifting
  for approximating multivariate polynomials.
* `Cslib.Circuits.Arithmetic.rank_hessian_le_rank_hessian_of_approximates`: Hessian-rank
  lower-semicontinuity along a power-series lift of an approximating polynomial.

## References

* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
-/

public section

open scoped PowerSeries LaurentSeries

/-! ### Part 1: Matrix-rank lower-semicontinuity -/

namespace Matrix

section RankLowerSemicontinuity

private theorem rank_submatrix_le_rank {m n r s L : Type*} [Finite m] [Finite n]
    [Finite r] [Finite s] [Field L]
    (A : Matrix m n L) (f : r → m) (g : s → n) :
    (A.submatrix f g).rank ≤ A.rank := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have := Fintype.ofFinite r
  have := Fintype.ofFinite s
  let P : Matrix r m L := Matrix.of fun a b => if b = f a then 1 else 0
  let Q : Matrix n s L := Matrix.of fun a b => if a = g b then 1 else 0
  have hmul : P * A * Q = A.submatrix f g := by
    ext a b
    simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_one,
      mul_zero]
  rw [← hmul]
  exact (Matrix.rank_mul_le_left (P * A) Q).trans (Matrix.rank_mul_le_right P A)

private theorem exists_col_submatrix_rank_eq {m n K : Type*} [Finite n] [Field K]
    (A : Matrix m n K) :
    ∃ g : Fin A.rank → n, (A.submatrix id g).rank = A.rank := by
  classical
  have := Fintype.ofFinite n
  obtain ⟨t, ht_sub, hspan, hli⟩ := exists_linearIndependent K (Set.range A.col)
  have : Fintype t := ((Set.finite_range A.col).subset ht_sub).fintype
  have hspan' : Submodule.span K (Set.range (Subtype.val : t → m → K)) =
      Submodule.span K (Set.range A.col) := by
    rw [Subtype.range_coe_subtype]
    exact hspan
  let b : Module.Basis t K (Submodule.span K (Set.range A.col)) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan')
  have hcard : Fintype.card t = A.rank := by
    rw [← Module.finrank_eq_card_basis b, A.finrank_span_range_col]
  let e : Fin A.rank ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ k : Fin A.rank, ∃ j : n, A.col j = (e k : m → K) := fun k =>
    ht_sub (e k).property
  choose g hg using hmem
  refine ⟨g, ?_⟩
  have hrange : Set.range (A.submatrix id g).col = t := by
    ext v
    constructor
    · rintro ⟨k, rfl⟩
      have hcol : (A.submatrix id g).col k = A.col (g k) := rfl
      rw [hcol, hg k]
      exact (e k).property
    · intro hv
      refine ⟨e.symm ⟨v, hv⟩, ?_⟩
      have hcol : (A.submatrix id g).col (e.symm ⟨v, hv⟩) = A.col (g (e.symm ⟨v, hv⟩)) := rfl
      rw [hcol, hg, Equiv.apply_symm_apply]
  rw [← Matrix.finrank_span_range_col, hrange, hspan, Matrix.finrank_span_range_col]

private theorem exists_submatrix_det_ne_zero {m n K : Type*} [Finite m] [Finite n] [Field K]
    (A : Matrix m n K) :
    ∃ (f : Fin A.rank → m) (g : Fin A.rank → n), (A.submatrix f g).det ≠ 0 := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  obtain ⟨g, hg⟩ := exists_col_submatrix_rank_eq A
  set B : Matrix m (Fin A.rank) K := A.submatrix id g
  have hBT_rank : Bᵀ.rank = A.rank := by rw [Matrix.rank_transpose, hg]
  obtain ⟨f', hf'⟩ := exists_col_submatrix_rank_eq Bᵀ
  let f : Fin A.rank → m := f' ∘ Fin.cast hBT_rank.symm
  refine ⟨f, g, ?_⟩
  set S : Matrix (Fin A.rank) (Fin A.rank) K := A.submatrix f g
  have hS_eq : Sᵀ = (Bᵀ.submatrix id f').submatrix id (Fin.cast hBT_rank.symm) := by
    ext a b
    rfl
  have hS_rank : S.rank = Fintype.card (Fin A.rank) := by
    rw [← Matrix.rank_transpose, hS_eq]
    have hre : ((Bᵀ.submatrix id f').submatrix id (Fin.cast hBT_rank.symm)).rank =
        (Bᵀ.submatrix id f').rank := by
      have h1 := rank_submatrix_le_rank (Bᵀ.submatrix id f') id (Fin.cast hBT_rank.symm)
      have h2 := rank_submatrix_le_rank
        ((Bᵀ.submatrix id f').submatrix id (Fin.cast hBT_rank.symm)) id (Fin.cast hBT_rank)
      have hback : ((Bᵀ.submatrix id f').submatrix id (Fin.cast hBT_rank.symm)).submatrix
          id (Fin.cast hBT_rank) = Bᵀ.submatrix id f' := by
        ext a b
        exact congrArg (Bᵀ a) (congrArg f' (Fin.ext rfl))
      rw [hback] at h2
      exact le_antisymm h1 h2
    rw [hre, hf', hBT_rank, Fintype.card_fin]
  obtain ⟨Sinv, hSinv⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hS_rank
  have hdet : S.det * Sinv.det = 1 := by
    rw [← Matrix.det_mul, hSinv, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet

/-- **General matrix-rank lower-semicontinuity:** for any finite matrix `M` over a commutative
ring `R`, any specialization `φ : R →+* K` to a field `K`, and any injective ring homomorphism
`ψ : R →+* L` into a field `L`, the rank of `M.map φ` is at most the rank of `M.map ψ`. -/
theorem rank_map_le_rank_map_of_injective {m n R K L : Type*}
    [Finite m] [Finite n] [CommRing R] [Field K] [Field L]
    (M : Matrix m n R) (φ : R →+* K) (ψ : R →+* L) (hψ : Function.Injective ψ) :
    (M.map φ).rank ≤ (M.map ψ).rank := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  obtain ⟨f, g, hdet⟩ := exists_submatrix_det_ne_zero (M.map φ)
  have hdetR : (M.submatrix f g).det ≠ 0 := by
    intro h0
    apply hdet
    have heq : ((M.map φ).submatrix f g).det = φ ((M.submatrix f g).det) := by
      change (φ.mapMatrix (M.submatrix f g)).det = φ (M.submatrix f g).det
      exact (RingHom.map_det φ (M.submatrix f g)).symm
    rw [heq, h0, map_zero]
  have hdetL : ((M.map ψ).submatrix f g).det ≠ 0 := by
    have heq : ((M.map ψ).submatrix f g).det = ψ ((M.submatrix f g).det) := by
      change (ψ.mapMatrix (M.submatrix f g)).det = ψ (M.submatrix f g).det
      exact (RingHom.map_det ψ (M.submatrix f g)).symm
    rw [heq]
    intro h0
    exact hdetR (hψ (h0.trans (map_zero ψ).symm))
  have hsub : ((M.map ψ).submatrix f g).rank = (M.map φ).rank := by
    rw [Matrix.rank_of_det_ne_zero hdetL, Fintype.card_fin]
  exact hsub ▸ rank_submatrix_le_rank (M.map ψ) f g

/-- **Power-series to Laurent-series matrix-rank lower-semicontinuity:** evaluating a finite
matrix `M : Matrix m n K⟦X⟧` of formal power series at `X = 0` (`PowerSeries.constantCoeff`)
does not exceed its rank over the formal Laurent series field `K⸨X⸩`
(`HahnSeries.ofPowerSeries ℤ K`). -/
theorem rank_map_constantCoeff_le_rank_map_ofPowerSeries {m n K : Type*}
    [Finite m] [Finite n] [Field K] (M : Matrix m n K⟦X⟧) :
    (M.map PowerSeries.constantCoeff).rank ≤
      (M.map (HahnSeries.ofPowerSeries ℤ K)).rank :=
  rank_map_le_rank_map_of_injective M PowerSeries.constantCoeff
    (HahnSeries.ofPowerSeries ℤ K) HahnSeries.ofPowerSeries_injective

end RankLowerSemicontinuity

end Matrix

/-! ### Part 2: Power-series lifting of `Approximates` and characteristic-free Hensel lifting -/

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

section ApproximatesPowerSeries

variable {K : Type*} [CommRing K] {σ : Type*}

private noncomputable def powerSeriesOfLaurent (a : K⸨X⸩) : K⟦X⟧ :=
  PowerSeries.mk fun n : ℕ => a.coeff (n : ℤ)

private theorem coeff_powerSeriesOfLaurent (a : K⸨X⸩) (n : ℕ) :
    PowerSeries.coeff n (powerSeriesOfLaurent a) = a.coeff (n : ℤ) :=
  PowerSeries.coeff_mk n _

private theorem powerSeriesOfLaurent_zero : powerSeriesOfLaurent (0 : K⸨X⸩) = 0 := by
  ext n
  simp only [coeff_powerSeriesOfLaurent, HahnSeries.coeff_zero, map_zero]

private theorem ofPowerSeries_powerSeriesOfLaurent {a : K⸨X⸩}
    (ha : ∀ i : ℤ, i < 0 → a.coeff i = 0) :
    HahnSeries.ofPowerSeries ℤ K (powerSeriesOfLaurent a) = a := by
  ext i
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [HahnSeries.ofPowerSeries_apply_coeff, coeff_powerSeriesOfLaurent]
  · have hlt : i < 0 := lt_of_not_ge hi
    rw [ha i hlt, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    change (n : ℤ) = i at hn
    omega

/-- Every polynomial `Q : MvPolynomial σ K⸨X⸩` satisfying `Approximates Q f` arises as the image
of a power-series polynomial `Qps : MvPolynomial σ K⟦X⟧` under `HahnSeries.ofPowerSeries ℤ K`,
whose `X = 0` reduction (`PowerSeries.constantCoeff`) equals `f`. -/
theorem Approximates.exists_powerSeries_eq {Q : MvPolynomial σ K⸨X⸩} {f : MvPolynomial σ K}
    (hQ : Approximates Q f) :
    ∃ Qps : MvPolynomial σ K⟦X⟧,
      MvPolynomial.map (HahnSeries.ofPowerSeries ℤ K) Qps = Q ∧
      MvPolynomial.map PowerSeries.constantCoeff Qps = f := by
  classical
  let Qps : MvPolynomial σ K⟦X⟧ :=
    ∑ d ∈ Q.support, MvPolynomial.monomial d (powerSeriesOfLaurent (Q.coeff d))
  have hQps_coeff : ∀ d, Qps.coeff d = powerSeriesOfLaurent (Q.coeff d) := by
    intro d
    simp only [Qps, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    by_cases hd : d ∈ Q.support
    · simp only [hd, ite_true]
    · simp only [hd, ite_false, MvPolynomial.notMem_support_iff.mp hd, powerSeriesOfLaurent_zero]
  refine ⟨Qps, ?_, ?_⟩
  · apply MvPolynomial.ext
    intro d
    rw [MvPolynomial.coeff_map, hQps_coeff d]
    exact ofPowerSeries_powerSeriesOfLaurent fun i hi => by
      simpa only [ne_of_lt hi, ite_false] using hQ d i (le_of_lt hi)
  · apply MvPolynomial.ext
    intro d
    rw [MvPolynomial.coeff_map, hQps_coeff d, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_powerSeriesOfLaurent]
    simpa only [Int.ofNat_zero, ite_true] using hQ d 0 le_rfl

end ApproximatesPowerSeries

section UnivariateHensel

private theorem coeff_mul_X_pow_lt {K : Type*} [CommRing K] (f : K⟦X⟧) {k n : ℕ} (h : k < n) :
    PowerSeries.coeff k (f * PowerSeries.X ^ n) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hne : p.2 ≠ n := by omega
  rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h => absurd h hne), mul_zero]

private theorem coeff_mul_X_pow_self {K : Type*} [CommRing K] (f : K⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.X ^ n) = PowerSeries.constantCoeff f := by
  rw [PowerSeries.coeff_mul]
  have hmem : (0, n) ∈ Finset.HasAntidiagonal.antidiagonal n :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.zero_add n)
  rw [Finset.sum_eq_single (0, n)]
  · simp only [PowerSeries.coeff_X_pow, ite_true, mul_one, PowerSeries.coeff_zero_eq_constantCoeff]
  · intro p hp hne
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h2ne : p.2 ≠ n := by
      intro h2
      apply hne
      ext
      · omega
      · exact h2
    rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h => absurd h h2ne), mul_zero]
  · intro hnot
    exact absurd hmem hnot

private theorem pow_add_decomp {R : Type*} [CommRing R] (u δ : R) :
    ∀ m : ℕ, ∃ q : R, (u + δ) ^ m = u ^ m + (m : R) * u ^ (m - 1) * δ + q * δ ^ 2
  | 0 => ⟨0, by simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero]⟩
  | m + 1 => by
    obtain ⟨q, hq⟩ := pow_add_decomp u δ m
    cases m with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [Nat.zero_add, pow_one, Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
        zero_mul, add_zero]
    | succ m' =>
      refine ⟨((m' + 1 : ℕ) : R) * u ^ m' + (u + δ) * q, ?_⟩
      rw [pow_succ, hq]
      push_cast
      ring

private theorem eval_add_C_mul_X_pow_coeff {K : Type*} [CommRing K]
    (P : Polynomial K⟦X⟧) (u : K⟦X⟧) (c : K) {n : ℕ} (hn : 1 ≤ n) :
    (∀ k < n,
      PowerSeries.coeff k (P.eval (u + PowerSeries.C c * PowerSeries.X ^ n)) =
        PowerSeries.coeff k (P.eval u)) ∧
    PowerSeries.coeff n (P.eval (u + PowerSeries.C c * PowerSeries.X ^ n)) =
      PowerSeries.coeff n (P.eval u) +
        (P.map PowerSeries.constantCoeff).derivative.eval (PowerSeries.constantCoeff u) * c := by
  let δ : K⟦X⟧ := PowerSeries.C c * PowerSeries.X ^ n
  have hδ2 : δ ^ 2 = PowerSeries.C (c ^ 2) * PowerSeries.X ^ (2 * n) := by
    simp only [δ, mul_pow, ← map_pow, ← pow_mul, mul_comm n 2]
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    constructor
    · intro k hk
      simp only [Polynomial.eval_add, map_add, ihp.1 k hk, ihq.1 k hk]
    · simp only [Polynomial.eval_add, map_add, Polynomial.map_add, ihp.2, ihq.2]
      ring
  | monomial m a =>
    obtain ⟨q, hq⟩ := pow_add_decomp u δ m
    have heval : (Polynomial.monomial m a).eval (u + δ) =
        a * u ^ m + (a * ((m : K⟦X⟧) * u ^ (m - 1)) * PowerSeries.C c) * PowerSeries.X ^ n +
        (a * q * PowerSeries.C (c ^ 2)) * PowerSeries.X ^ (2 * n) := by
      rw [Polynomial.eval_monomial, hq, hδ2]
      simp only [δ]
      ring
    constructor
    · intro k hk
      rw [show u + PowerSeries.C c * PowerSeries.X ^ n = u + δ from rfl, heval, map_add, map_add,
        coeff_mul_X_pow_lt _ hk, coeff_mul_X_pow_lt _ (by omega), add_zero, add_zero,
        Polynomial.eval_monomial]
    · rw [show u + PowerSeries.C c * PowerSeries.X ^ n = u + δ from rfl, heval, map_add, map_add,
        coeff_mul_X_pow_self, coeff_mul_X_pow_lt _ (by omega), add_zero, Polynomial.eval_monomial,
        Polynomial.map_monomial, Polynomial.derivative_monomial, Polynomial.eval_monomial]
      simp only [map_mul, map_pow, map_natCast, PowerSeries.constantCoeff_C]
      ring

private theorem coeff_mul_congr {K : Type*} [CommRing K] {f₁ f₂ g₁ g₂ : K⟦X⟧} {n : ℕ}
    (hf : ∀ k ≤ n, PowerSeries.coeff k f₁ = PowerSeries.coeff k f₂)
    (hg : ∀ k ≤ n, PowerSeries.coeff k g₁ = PowerSeries.coeff k g₂) :
    ∀ k ≤ n, PowerSeries.coeff k (f₁ * g₁) = PowerSeries.coeff k (f₂ * g₂) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private theorem coeff_pow_congr {K : Type*} [CommRing K] {u v : K⟦X⟧} {n : ℕ}
    (huv : ∀ k ≤ n, PowerSeries.coeff k u = PowerSeries.coeff k v) :
    ∀ m : ℕ, ∀ k ≤ n, PowerSeries.coeff k (u ^ m) = PowerSeries.coeff k (v ^ m)
  | 0, _, _ => rfl
  | m + 1, k, hk => by
    rw [pow_succ, pow_succ]
    exact coeff_mul_congr (coeff_pow_congr huv m) huv k hk

private theorem coeff_eval_congr {K : Type*} [CommRing K] (P : Polynomial K⟦X⟧)
    {u v : K⟦X⟧} {n : ℕ}
    (huv : ∀ k ≤ n, PowerSeries.coeff k u = PowerSeries.coeff k v) :
    ∀ k ≤ n, PowerSeries.coeff k (P.eval u) = PowerSeries.coeff k (P.eval v) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro k hk
    simp only [Polynomial.eval_add, map_add, ihp k hk, ihq k hk]
  | monomial m a =>
    intro k hk
    simp only [Polynomial.eval_monomial]
    exact coeff_mul_congr (fun _ _ => rfl) (coeff_pow_congr huv m) k hk

private noncomputable def henselStepData {K : Type*} [Field K]
    (P : Polynomial K⟦X⟧) (a₀ : K) : ℕ → K × K⟦X⟧
  | 0 => (a₀, PowerSeries.C a₀)
  | n + 1 =>
    let prev := (henselStepData P a₀ n).2
    let d₀ := (P.map PowerSeries.constantCoeff).derivative.eval a₀
    let c := -(d₀⁻¹ * PowerSeries.coeff (n + 1) (P.eval prev))
    (c, prev + PowerSeries.C c * PowerSeries.X ^ (n + 1))

private theorem coeff_henselPartial {K : Type*} [Field K] (P : Polynomial K⟦X⟧) (a₀ : K) :
    ∀ n k : ℕ, PowerSeries.coeff k (henselStepData P a₀ n).2 =
      if k ≤ n then (henselStepData P a₀ k).1 else 0
  | 0, k => by
    simp only [henselStepData, PowerSeries.coeff_C, Nat.le_zero]
    split_ifs with h1
    · subst h1
      rfl
    · rfl
  | n + 1, k => by
    have ih := coeff_henselPartial P a₀ n k
    simp only [henselStepData, map_add]
    by_cases hk : k < n + 1
    · rw [coeff_mul_X_pow_lt _ hk, add_zero, ih]
      have h1 : k ≤ n := by omega
      have h2 : k ≤ n + 1 := by omega
      simp only [h1, h2, ite_true]
    · by_cases heq : k = n + 1
      · subst heq
        rw [coeff_mul_X_pow_self, ih]
        have hnot : ¬ (n + 1 ≤ n) := by omega
        simp only [hnot, ite_false, zero_add, PowerSeries.constantCoeff_C, le_refl, ite_true]
        rfl
      · have hgt : n + 1 < k := by omega
        have hnot1 : ¬ (k ≤ n) := by omega
        have hnot2 : ¬ (k ≤ n + 1) := by omega
        rw [ih, ite_eq_right (fun h => absurd h hnot1), zero_add,
          ite_eq_right (fun h => absurd h hnot2)]
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 = 0
        · have hp2 : p.2 ≠ n + 1 := by omega
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h => absurd h hp2), mul_zero]
        · rw [PowerSeries.coeff_C, ite_eq_right (fun h => absurd h hp1), zero_mul]

private theorem henselPartial_constantCoeff {K : Type*} [Field K] (P : Polynomial K⟦X⟧) (a₀ : K)
    (n : ℕ) : PowerSeries.constantCoeff (henselStepData P a₀ n).2 = a₀ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_henselPartial]
  simp only [Nat.zero_le, ite_true, henselStepData]

private theorem henselPartial_eval_coeff_zero {K : Type*} [Field K]
    (P : Polynomial K⟦X⟧) (a₀ : K)
    (hzero : (P.map PowerSeries.constantCoeff).eval a₀ = 0)
    (hderiv : (P.map PowerSeries.constantCoeff).derivative.eval a₀ ≠ 0) :
    ∀ n k : ℕ, k ≤ n → PowerSeries.coeff k (P.eval (henselStepData P a₀ n).2) = 0
  | 0, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [henselStepData]
    rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id,
      PowerSeries.constantCoeff_C, ← Polynomial.eval_map]
    exact hzero
  | n + 1, k, hk => by
    have ih := henselPartial_eval_coeff_zero P a₀ hzero hderiv n
    let prev := (henselStepData P a₀ n).2
    let d₀ := (P.map PowerSeries.constantCoeff).derivative.eval a₀
    let c := -(d₀⁻¹ * PowerSeries.coeff (n + 1) (P.eval prev))
    have hstep := eval_add_C_mul_X_pow_coeff P prev c (n := n + 1) (by omega)
    change PowerSeries.coeff k (P.eval (prev + PowerSeries.C c * PowerSeries.X ^ (n + 1))) = 0
    by_cases hlt : k < n + 1
    · rw [hstep.1 k hlt]
      exact ih k (by omega)
    · have heq : k = n + 1 := by omega
      subst heq
      rw [hstep.2, henselPartial_constantCoeff P a₀ n]
      change PowerSeries.coeff (n + 1) (P.eval prev) +
        d₀ * (-(d₀⁻¹ * PowerSeries.coeff (n + 1) (P.eval prev))) = 0
      rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hderiv, one_mul, add_neg_cancel]

/-- **Characteristic-free univariate Hensel lifting in `K⟦X⟧`:** over any field `K`, if
`P : Polynomial K⟦X⟧` has a simple root `a₀ : K` modulo `X` (i.e.
`(P.map PowerSeries.constantCoeff).eval a₀ = 0` and
`(P.map PowerSeries.constantCoeff).derivative.eval a₀ ≠ 0`), then `a₀` lifts to an exact root
`u : K⟦X⟧` of `P` with `PowerSeries.constantCoeff u = a₀`. -/
theorem exists_powerSeries_root_of_smooth_univariate {K : Type*} [Field K]
    (P : Polynomial K⟦X⟧) (a₀ : K)
    (hzero : (P.map PowerSeries.constantCoeff).eval a₀ = 0)
    (hderiv : (P.map PowerSeries.constantCoeff).derivative.eval a₀ ≠ 0) :
    ∃ u : K⟦X⟧, PowerSeries.constantCoeff u = a₀ ∧ P.eval u = 0 := by
  let u : K⟦X⟧ := PowerSeries.mk fun n => (henselStepData P a₀ n).1
  refine ⟨u, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    rfl
  · ext n
    rw [map_zero]
    have hagree : ∀ k ≤ n, PowerSeries.coeff k u =
        PowerSeries.coeff k (henselStepData P a₀ n).2 := by
      intro k hk
      simp only [u, PowerSeries.coeff_mk, coeff_henselPartial, hk, ite_true]
    rw [coeff_eval_congr P hagree n le_rfl]
    exact henselPartial_eval_coeff_zero P a₀ hzero hderiv n n le_rfl

end UnivariateHensel

section MultivariateSmoothLift

private theorem eval_map_comp {R S σ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : σ → R) (p : MvPolynomial σ R) :
    MvPolynomial.eval (φ ∘ x) (MvPolynomial.map φ p) = φ (MvPolynomial.eval x p) := by
  rw [MvPolynomial.eval_map]
  change MvPolynomial.eval₂ φ (fun i => φ (x i)) p = φ (MvPolynomial.eval x p)
  simpa only [RingHom.comp_id, MvPolynomial.eval₂_id] using
    (MvPolynomial.hom_eval₂ p (RingHom.id R) φ x).symm

private noncomputable def slicePoly {R σ : Type*} [CommSemiring R] [DecidableEq σ]
    (x₀ : σ → R) (i₀ : σ) (f : MvPolynomial σ R) : Polynomial R :=
  MvPolynomial.aeval (fun j => if j = i₀ then Polynomial.X else Polynomial.C (x₀ j)) f

private theorem eval_slicePoly {R σ : Type*} [CommRing R] [DecidableEq σ]
    (x₀ : σ → R) (i₀ : σ) (f : MvPolynomial σ R) (t : R) :
    (slicePoly x₀ i₀ f).eval t = MvPolynomial.eval (Function.update x₀ i₀ t) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [slicePoly, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.eval_C,
      MvPolynomial.eval_C]
  | add p q ihp ihq =>
    simp only [slicePoly, map_add, Polynomial.eval_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | mul_X p j ih =>
    simp only [slicePoly, map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul,
      MvPolynomial.eval_X] at ih ⊢
    rw [ih]
    by_cases hj : j = i₀
    · subst hj
      simp only [ite_true, Polynomial.eval_X, Function.update_self]
    · simp only [hj, ite_false, Polynomial.eval_C, Function.update_of_ne hj]

private theorem eval_derivative_slicePoly {R σ : Type*} [CommRing R] [DecidableEq σ]
    (x₀ : σ → R) (i₀ : σ) (f : MvPolynomial σ R) :
    (slicePoly x₀ i₀ f).derivative.eval (x₀ i₀) =
      MvPolynomial.eval x₀ (MvPolynomial.pderiv i₀ f) := by
  have hupd : Function.update x₀ i₀ (x₀ i₀) = x₀ := Function.update_eq_self i₀ x₀
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [slicePoly, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.derivative_C,
      Polynomial.eval_zero, MvPolynomial.pderiv_C, map_zero]
  | add p q ihp ihq =>
    simp only [slicePoly, map_add, Polynomial.eval_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | mul_X p j ih =>
    have hev : (slicePoly x₀ i₀ p).eval (x₀ i₀) = MvPolynomial.eval x₀ p := by
      rw [eval_slicePoly, hupd]
    simp only [slicePoly, map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul,
      Polynomial.eval_add, Polynomial.eval_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      map_add] at ih hev ⊢
    by_cases hj : j = i₀
    · subst hj
      simp only [ite_true, Polynomial.derivative_X, Polynomial.eval_X, Polynomial.eval_one,
        MvPolynomial.eval_X, Pi.single_eq_same, map_one, mul_one, ih, hev]
    · simp only [hj, ite_false, Polynomial.derivative_C, Polynomial.eval_C, Polynomial.eval_zero,
        MvPolynomial.eval_X, mul_zero, add_zero, Pi.single_eq_of_ne hj, map_zero, ih]

private theorem map_slicePoly {R S σ : Type*} [CommRing R] [CommRing S] [DecidableEq σ]
    (φ : R →+* S) (x₀ : σ → R) (i₀ : σ) (f : MvPolynomial σ R) :
    (slicePoly x₀ i₀ f).map φ = slicePoly (φ ∘ x₀) i₀ (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [slicePoly, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.map_C,
      MvPolynomial.map_C]
  | add p q ihp ihq =>
    simp only [slicePoly, map_add, Polynomial.map_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | mul_X p j ih =>
    simp only [slicePoly, map_mul, MvPolynomial.aeval_X, Polynomial.map_mul,
      MvPolynomial.map_X] at ih ⊢
    rw [ih]
    by_cases hj : j = i₀
    · simp only [hj, ite_true, Polynomial.map_X]
    · simp only [hj, ite_false, Polynomial.map_C, Function.comp_apply]

/-- **Characteristic-free smooth-zero Hensel lifting for approximating polynomials:** over any
field `K`, if `Q : MvPolynomial σ K⸨X⸩` satisfies `Approximates Q f` and `x₀ : σ → K` is a
smooth zero of `f` (`eval x₀ f = 0` and `eval x₀ (pderiv i₀ f) ≠ 0`), then `x₀` lifts to a
power-series point `xtilde : σ → K⟦X⟧` with constant term `x₀` at which `Q` vanishes identically
over `K⸨X⸩`. -/
theorem exists_powerSeries_zero_of_smooth_approximates {K : Type*} [Field K] {σ : Type*}
    {Q : MvPolynomial σ K⸨X⸩} {f : MvPolynomial σ K}
    (hQ : Approximates Q f) {x₀ : σ → K} {i₀ : σ}
    (hzero : MvPolynomial.eval x₀ f = 0)
    (hsmooth : MvPolynomial.eval x₀ (MvPolynomial.pderiv i₀ f) ≠ 0) :
    ∃ xtilde : σ → K⟦X⟧,
      (∀ i, PowerSeries.constantCoeff (xtilde i) = x₀ i) ∧
      MvPolynomial.eval (fun i => HahnSeries.ofPowerSeries ℤ K (xtilde i)) Q = 0 := by
  classical
  obtain ⟨Qps, hQps_L, hQps_0⟩ := hQ.exists_powerSeries_eq
  let P : Polynomial K⟦X⟧ := slicePoly (fun j => PowerSeries.C (x₀ j)) i₀ Qps
  have hP0 : P.map PowerSeries.constantCoeff = slicePoly x₀ i₀ f := by
    have hcomp : PowerSeries.constantCoeff ∘ (fun j => PowerSeries.C (x₀ j)) = x₀ := by
      funext j
      exact PowerSeries.constantCoeff_C (x₀ j)
    rw [show P = slicePoly (fun j => PowerSeries.C (x₀ j)) i₀ Qps from rfl,
      map_slicePoly, hcomp, hQps_0]
  have hP0_zero : (P.map PowerSeries.constantCoeff).eval (x₀ i₀) = 0 := by
    rw [hP0, eval_slicePoly, Function.update_eq_self, hzero]
  have hP0_deriv : (P.map PowerSeries.constantCoeff).derivative.eval (x₀ i₀) ≠ 0 := by
    rw [hP0, eval_derivative_slicePoly]
    exact hsmooth
  obtain ⟨u, hu0, hueval⟩ :=
    exists_powerSeries_root_of_smooth_univariate P (x₀ i₀) hP0_zero hP0_deriv
  let xtilde : σ → K⟦X⟧ := Function.update (fun j => PowerSeries.C (x₀ j)) i₀ u
  refine ⟨xtilde, ?_, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [xtilde, Function.update_self, hu0]
    · simp only [xtilde, Function.update_of_ne hi, PowerSeries.constantCoeff_C]
  · have hQps_eval : MvPolynomial.eval xtilde Qps = 0 := by
      rw [← eval_slicePoly]
      exact hueval
    rw [← hQps_L]
    change MvPolynomial.eval (HahnSeries.ofPowerSeries ℤ K ∘ xtilde)
      (MvPolynomial.map (HahnSeries.ofPowerSeries ℤ K) Qps) = 0
    rw [eval_map_comp, hQps_eval, map_zero]

private theorem hessian_map_eq {R S σ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : σ → R) (p : MvPolynomial σ R) :
    (MvPolynomial.hessian x p).map φ = MvPolynomial.hessian (φ ∘ x) (MvPolynomial.map φ p) := by
  ext i j
  simp only [Matrix.map_apply, MvPolynomial.hessian, MvPolynomial.pderiv_map]
  exact (eval_map_comp φ x _).symm

/-- **Hessian-rank lower-semicontinuity for approximating polynomials:** if `Q` approximates `f`
and `xtilde : σ → K⟦X⟧` lifts `x₀ : σ → K` (i.e. `PowerSeries.constantCoeff (xtilde i) = x₀ i`),
then the Hessian rank of `f` at `x₀` is at most the Hessian rank of `Q` at `xtilde` over
`K⸨X⸩`. -/
theorem rank_hessian_le_rank_hessian_of_approximates {K : Type*} [Field K]
    {σ : Type*} [Finite σ]
    {Q : MvPolynomial σ K⸨X⸩} {f : MvPolynomial σ K}
    (hQ : Approximates Q f) {x₀ : σ → K} {xtilde : σ → K⟦X⟧}
    (hx : ∀ i, PowerSeries.constantCoeff (xtilde i) = x₀ i) :
    (MvPolynomial.hessian x₀ f).rank ≤
      (MvPolynomial.hessian (fun i => HahnSeries.ofPowerSeries ℤ K (xtilde i)) Q).rank := by
  obtain ⟨Qps, hQps_L, hQps_0⟩ := hQ.exists_powerSeries_eq
  have hH0 : (MvPolynomial.hessian xtilde Qps).map PowerSeries.constantCoeff =
      MvPolynomial.hessian x₀ f := by
    rw [hessian_map_eq, hQps_0]
    congr 1
    exact funext hx
  have hHL : (MvPolynomial.hessian xtilde Qps).map (HahnSeries.ofPowerSeries ℤ K) =
      MvPolynomial.hessian (fun i => HahnSeries.ofPowerSeries ℤ K (xtilde i)) Q := by
    rw [hessian_map_eq, hQps_L]
    rfl
  rw [← hH0, ← hHL]
  exact Matrix.rank_map_constantCoeff_le_rank_map_ofPowerSeries (MvPolynomial.hessian xtilde Qps)

end MultivariateSmoothLift

end Cslib.Circuits.Arithmetic
