/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.TypeStar

/-!
# Hurwitz–Radon Sum-of-Squares Composition Theorems and Pfister Multiplicative Forms & Stufe

This module develops a self-contained, strictly zero-`Real`, zero-`Complex`
(`assert_not_exists Real` and `assert_not_exists Complex`), zero-`noncomputable` pure-Mathlib
formalization of:

1. **Hurwitz–Radon bilinear sum-of-squares compositions:** Hurwitz's (1898) skew-symmetric
   anticommuting matrix-system characterization over every field `K` with `(2 : K) ≠ 0`,
   constructive integer Kronecker realizations for all `r ≤ radonHurwitzNum n` (yielding
   Brahmagupta–Fibonacci `2`, Euler–Hamilton `4`, Degen–Graves–Cayley `8`, Bott-periodic
   `(9, 16)` and `(10, 32)`, and all-`CommRing` base change), the complete Radon–Hurwitz
   equivalence `HasSumSqComposition K r n ↔ r ≤ radonHurwitzNum n` (after Radon 1922 over ℝ
   and Hurwitz 1923 over ℂ; Shapiro 2000, Ch. 1) over every field `K` with `(2 : K) ≠ 0`
   (including fields where `-1` is a square, via a self-contained period-`4` signed-form Bott
   clock without Clifford algebras), Hurwitz's `1, 2, 4, 8` theorem
   `HasSumSqComposition K n n ↔ n ∈ {1, 2, 4, 8}` (after Hurwitz 1898 over ℂ, generalized to
   every field `K` with `(2 : K) ≠ 0`), and the characteristic-`2` universal composition contrast
   together with the `(3, 2)` characteristic-`2` detector.
2. **Pfister's multiplicative forms and Stufe (level) theorem:** Pfister's (1965) orthogonal
   `2 ^ m × 2 ^ m` similitude and `2 ^ m`-square product closure over every field `K` in all
   characteristics (including the sharp `16`-square rational-vs-bilinear separation), general
   `m`-fold multiplicative Pfister forms (multiplicativity, inverse closure of nonzero values,
   and isotropic universality), and Pfister's (1965) power-of-`2` Stufe theorem (`s₀ = 2 ^ m`),
   together with complete Stufe classifications for all finite fields (`1` or `2`), all linearly
   ordered fields and `ℚ` (`∞`), and the explicit imaginary quadratic field `ℚ(√(-7))` realizing
   exact Stufe `4 = 2 ^ 2`.

This module complements
`CslibFrontier.Foundations.LinearAlgebra.Tensor.HurwitzRadonCrossingRank` (asymmetric
two-cut crossing rank),
`CslibFrontier.Foundations.LinearAlgebra.Tensor.SplitCliffordWeylCrossing` (division-free
Weyl spinor pairs and algebraically closed Clifford splits), and
`CslibFrontier/Foundations/LinearAlgebra/WittCancellationCartanDieudonneAndChevalleyQuadratic.lean`
(Witt cancellation, Cartan–Dieudonné reflections, Sylvester inertia, and Chevalley–Dickson
quadratic forms), and does not import `Mathlib.LinearAlgebra.CliffordAlgebra.Basic`. Related
Mathlib modules provide general quadratic forms (`Mathlib.LinearAlgebra.QuadraticForm.Basic`,
`Mathlib.LinearAlgebra.QuadraticForm.TensorProduct`), well-founded `p`-adic valuations
(`Mathlib.Data.Nat.PadicValNat`), and `[Fact]`-parameterized quadratic algebras
(`Mathlib.Algebra.QuadraticAlgebra.Defs`, `Mathlib.Algebra.QuadraticAlgebra.Basic`), but do not
formalize Hurwitz–Radon composition equivalences, Pfister forms, or field Stufe; the private proofs
reuse `QuadraticAlgebra K (-1) 0`, `Matrix.isUnit_iff_isUnit_det` /
`Matrix.mulVec_injective_iff_isUnit`, `CharP.sq_add_sq`, `Nat.testBit_*`, and `finSumFinEquiv`,
while `twoValStrip` and `RatSqrtNegSeven` keep `rfl` / `decide` reduction and `[Fact]`-free
concrete field ergonomics within 6 minimal public imports.

## Main definitions

* `Cslib.Algebra.HurwitzRadonPfister.HasSumSqComposition`: bilinear `(r, n, n)` sum-of-squares
  composition identity over a commutative semiring.
* `Cslib.Algebra.HurwitzRadonPfister.IsHurwitzSystem`: pairwise anticommuting skew-symmetric
  matrices squaring to `-1`.
* `Cslib.Algebra.HurwitzRadonPfister.twoValStripAux`,
  `Cslib.Algebra.HurwitzRadonPfister.twoValStrip`: computable `2`-adic valuation `v₂(n)`.
* `Cslib.Algebra.HurwitzRadonPfister.radonHurwitzNum`: the Radon–Hurwitz number
  `ρ(n) = 8 * (v₂(n) / 4) + 2 ^ (v₂(n) % 4)` (with `ρ(0) = 0`).
* `Cslib.Algebra.HurwitzRadonPfister.hurwitzMinExp`: minimal `2`-adic exponent required for a
  Hurwitz system of `s` matrices.
* `Cslib.Algebra.HurwitzRadonPfister.pfisterWeight`,
  `Cslib.Algebra.HurwitzRadonPfister.pfisterEval`: diagonal weights and evaluation of the
  `m`-fold Pfister form `⟨⟨d_0, …, d_{m-1}⟩⟩`.
* `Cslib.Algebra.HurwitzRadonPfister.IsNegOneSumOfSquares`: predicate stating that `-1` is a
  sum of `s` squares.
* `Cslib.Algebra.HurwitzRadonPfister.RatSqrtNegSeven`,
  `Cslib.Algebra.HurwitzRadonPfister.instFieldRatSqrtNegSeven`,
  `Cslib.Algebra.HurwitzRadonPfister.ratSqrtNegSeven_field_laws`: computable field model of
  `ℚ(√(-7))` and its public field-law specification.

## Main results

* `Cslib.Algebra.HurwitzRadonPfister.radonHurwitzNum_spec`: exact values on `1..16`, `2`-adic
  factorization, Bott `16`-periodicity, odd-factor invariance, `hurwitzMinExp` Galois
  connection, and `{1, 2, 4, 8}` fixed points.
* `Cslib.Algebra.HurwitzRadonPfister.hasSumSqComposition_of_isHurwitzSystem`,
  `Cslib.Algebra.HurwitzRadonPfister.hasSumSqComposition_iff_isHurwitzSystem`: Hurwitz's
  matrix-system equivalence.
* `Cslib.Algebra.HurwitzRadonPfister.exists_int_isHurwitzSystem`,
  `Cslib.Algebra.HurwitzRadonPfister.hasSumSqComposition_of_le_radonHurwitzNum`: constructive
  integer Kronecker realizations and all-`CommRing` sufficiency.
* `Cslib.Algebra.HurwitzRadonPfister.radon_hurwitz_composition_iff`: complete Radon–Hurwitz
  equivalence `HasSumSqComposition K r n ↔ r ≤ radonHurwitzNum n` over every field with
  `(2 : K) ≠ 0`.
* `Cslib.Algebra.HurwitzRadonPfister.hurwitz_sum_of_squares_iff`: Hurwitz's `1, 2, 4, 8`
  theorem over every field with `(2 : K) ≠ 0`.
* `Cslib.Algebra.HurwitzRadonPfister.hasSumSqComposition_charTwo_and_detector`: universal
  characteristic-`2` composition and exact `(3, 2)` characteristic-`2` detector.
* `Cslib.Algebra.HurwitzRadonPfister.pfister_orthogonal_similitude`,
  `Cslib.Algebra.HurwitzRadonPfister.pfister_two_pow_sum_sq_mul`,
  `Cslib.Algebra.HurwitzRadonPfister.sixteen_squares_rational_not_bilinear`: Pfister's
  all-characteristic `2 ^ m`-square similitude, product closure, and `16`-square separation.
* `Cslib.Algebra.HurwitzRadonPfister.pfister_form_mul_and_universal`: multiplicativity,
  nonzero-value inversion, and isotropic universality of general `m`-fold Pfister forms.
* `Cslib.Algebra.HurwitzRadonPfister.pfister_stufe_eq_two_pow`: Pfister's power-of-`2` Stufe
  theorem over every field.
* `Cslib.Algebra.HurwitzRadonPfister.stufe_finiteField_classification`,
  `Cslib.Algebra.HurwitzRadonPfister.not_exists_isNegOneSumOfSquares_ordered_and_rat`,
  `Cslib.Algebra.HurwitzRadonPfister.stufe_ratSqrtNegSeven_eq_four`: finite-field Stufe (`1` or
  `2`), ordered-field / `ℚ` infinite Stufe, and concrete Stufe-`4` realization `ℚ(√(-7))`.

## References

* A. Hurwitz, *Über die Komposition der quadratischen Formen von beliebig vielen Variabeln*,
  Nachr. Königl. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1898), 309–316.
* J. Radon, *Lineare Scharen orthogonaler Matrizen*, Abh. Math. Sem. Univ. Hamburg 1 (1922),
  1–14.
* A. Hurwitz, *Über die Komposition der quadratischen Formen*, Math. Ann. 88 (1923), 1–25.
* A. Pfister, *Zur Darstellung von `-1` als Summe von Quadraten in einem Körper*,
  J. London Math. Soc. 40 (1965), 159–165.
* A. Pfister, *Multiplikative quadratische Formen*, Arch. Math. (Basel) 16 (1965), 363–370.
* D. B. Shapiro, *Compositions of Quadratic Forms*, de Gruyter Expositions in Mathematics 33,
  Walter de Gruyter, 2000 (Ch. 1); T. Y. Lam, *Introduction to Quadratic Forms over Fields*,
  Graduate Studies in Mathematics 67, Amer. Math. Soc., 2005 (Ch. V §5, Ch. X, Ch. XI).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.HurwitzRadonPfister

open scoped BigOperators

universe u

/-! ### 1. Bilinear `(r, n, n)` sum-of-squares compositions, `radonHurwitzNum`, and `ℤ` systems -/

/-- Existence of a bilinear `(r, n, n)` sum-of-squares composition identity
`(∑ i, x_i²) (∑ j, y_j²) = ∑ k, ((∑ i, x_i • B_i y)_k)²` over `R`. -/
@[expose] def HasSumSqComposition (R : Type u) [CommSemiring R] (r n : ℕ) : Prop :=
  ∃ B : Fin r → Matrix (Fin n) (Fin n) R,
    ∀ (x : Fin r → R) (y : Fin n → R),
      (∑ i : Fin r, x i ^ 2) * (∑ j : Fin n, y j ^ 2) =
        ∑ k : Fin n, ((∑ i : Fin r, x i • (B i).mulVec y) k) ^ 2

/-- A Hurwitz matrix system of size `s` in `M_n(R)`: pairwise anticommuting skew-symmetric
matrices whose squares all equal `-1`. -/
@[expose] def IsHurwitzSystem {R : Type u} [CommRing R] {s n : ℕ}
    (A : Fin s → Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin s, (A i).transpose = -A i ∧ A i * A i = -1) ∧
    ∀ i j : Fin s, i ≠ j → A i * A j = -(A j * A i)

/-- Fuel-bounded computable `2`-adic factor counter (structural recursion on `fuel`). -/
@[expose] def twoValStripAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 0 then twoValStripAux fuel (n / 2) + 1 else 0

/-- Computable `2`-adic valuation `v₂(n)` (`0` at `n = 0`). -/
@[expose] def twoValStrip (n : ℕ) : ℕ :=
  if n = 0 then 0 else twoValStripAux n n

/-- The Radon–Hurwitz function `ρ(n) = 8 a + 2 ^ b` where `v₂(n) = 4 a + b` (`0 ≤ b ≤ 3`),
with `ρ(0) = 0`. -/
@[expose] def radonHurwitzNum (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let v := twoValStrip n
    8 * (v / 4) + 2 ^ (v % 4)

/-- Minimal `2`-adic exponent of `n` required for a Hurwitz system of `s` matrices:
`4 (s / 8) + [0, 1, 2, 2, 3, 3, 3, 3][s % 8]`. -/
@[expose] def hurwitzMinExp (s : ℕ) : ℕ :=
  4 * (s / 8) +
    if s % 8 = 0 then 0
    else if s % 8 = 1 then 1
    else if s % 8 ≤ 3 then 2
    else 3

private theorem twoValStripAux_spec :
    ∀ {fuel n : ℕ}, 1 ≤ n → n ≤ fuel →
      2 ^ twoValStripAux fuel n ∣ n ∧ Odd (n / 2 ^ twoValStripAux fuel n)
  | 0, _, hn, hfn => by omega
  | fuel + 1, n, hn, hfn => by
    unfold twoValStripAux
    by_cases hmod : n % 2 = 0
    · rw [ite_eq_left hmod]
      have h1 : 1 ≤ n / 2 := by omega
      have h2 : n / 2 ≤ fuel := by omega
      obtain ⟨hdvd, hodd⟩ := twoValStripAux_spec h1 h2
      set k := twoValStripAux fuel (n / 2)
      obtain ⟨q, hq⟩ := hdvd
      have hn_eq : n = 2 ^ (k + 1) * q := by
        calc n = 2 * (n / 2) := by omega
          _ = 2 * (2 ^ k * q) := by rw [hq]
          _ = 2 ^ (k + 1) * q := by rw [pow_succ']; ring
      refine ⟨⟨q, hn_eq⟩, ?_⟩
      have hq1 : n / 2 / 2 ^ k = q := by
        conv_lhs => rw [hq]
        exact Nat.mul_div_cancel_left q (Nat.two_pow_pos k)
      have hq2 : n / 2 ^ (k + 1) = q := by
        conv_lhs => rw [hn_eq]
        exact Nat.mul_div_cancel_left q (Nat.two_pow_pos (k + 1))
      rw [hq2, ← hq1]
      exact hodd
    · rw [ite_eq_right hmod, pow_zero, Nat.div_one]
      exact ⟨one_dvd n, ⟨n / 2, by omega⟩⟩

private theorem twoValStrip_spec {n : ℕ} (hn : 1 ≤ n) :
    2 ^ twoValStrip n ∣ n ∧ Odd (n / 2 ^ twoValStrip n) := by
  have hne : n ≠ 0 := by omega
  unfold twoValStrip
  rw [ite_eq_right hne]
  exact twoValStripAux_spec hn le_rfl

private theorem two_pow_mul_odd_unique {v₁ v₂ u₁ u₂ : ℕ} (hu₁ : Odd u₁) (hu₂ : Odd u₂)
    (heq : 2 ^ v₁ * u₁ = 2 ^ v₂ * u₂) : v₁ = v₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdvd : 2 ^ (v₁ + 1) ∣ 2 ^ v₂ * u₂ :=
      dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hlt) u₂
    rw [← heq, pow_succ] at hdvd
    have h2u : 2 ∣ u₁ := (mul_dvd_mul_iff_left (Nat.two_pow_pos v₁).ne').mp hdvd
    obtain ⟨k, hk⟩ := hu₁
    omega
  · have hdvd : 2 ^ (v₂ + 1) ∣ 2 ^ v₁ * u₁ :=
      dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hgt) u₁
    rw [heq, pow_succ] at hdvd
    have h2u : 2 ∣ u₂ := (mul_dvd_mul_iff_left (Nat.two_pow_pos v₂).ne').mp hdvd
    obtain ⟨k, hk⟩ := hu₂
    omega

private theorem twoValStrip_eq_of_eq {n v u : ℕ} (hu : Odd u) (heq : n = 2 ^ v * u) :
    twoValStrip n = v := by
  have hu_pos : 1 ≤ u := by obtain ⟨k, hk⟩ := hu; omega
  have hn : 1 ≤ n := by
    rw [heq]
    exact Nat.mul_pos (Nat.two_pow_pos v) hu_pos
  obtain ⟨hdvd, hodd⟩ := twoValStrip_spec hn
  exact two_pow_mul_odd_unique hodd hu ((Nat.mul_div_cancel' hdvd).trans heq)

private theorem two_pow_dvd_iff_le_twoValStrip {n k : ℕ} (hn : 1 ≤ n) :
    2 ^ k ∣ n ↔ k ≤ twoValStrip n := by
  obtain ⟨hdvd, hodd⟩ := twoValStrip_spec hn
  set v := twoValStrip n
  constructor
  · intro hk
    by_contra hlt
    have hgt : v + 1 ≤ k := by omega
    have h1 : 2 ^ (v + 1) ∣ n := dvd_trans (Nat.pow_dvd_pow 2 hgt) hk
    rw [← Nat.mul_div_cancel' hdvd, pow_succ] at h1
    have h2u : 2 ∣ n / 2 ^ v :=
      (mul_dvd_mul_iff_left (Nat.two_pow_pos v).ne').mp h1
    obtain ⟨m, hm⟩ := hodd
    omega
  · intro hle
    exact dvd_trans (Nat.pow_dvd_pow 2 hle) hdvd

private theorem hurwitzMinExp_le_iff (s v : ℕ) :
    hurwitzMinExp s ≤ v ↔ s + 1 ≤ 8 * (v / 4) + 2 ^ (v % 4) := by
  unfold hurwitzMinExp
  have hs_div : s = 8 * (s / 8) + s % 8 := (Nat.div_add_mod s 8).symm
  have hv_div : v = 4 * (v / 4) + v % 4 := (Nat.div_add_mod v 4).symm
  have hs_lt : s % 8 < 8 := Nat.mod_lt s (by decide)
  have hv_lt : v % 4 < 4 := Nat.mod_lt v (by decide)
  have hc : s % 8 = 0 ∨ s % 8 = 1 ∨ s % 8 = 2 ∨ s % 8 = 3 ∨
      s % 8 = 4 ∨ s % 8 = 5 ∨ s % 8 = 6 ∨ s % 8 = 7 := by omega
  have hb : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc <;>
    rcases hb with hb | hb | hb | hb <;>
    rw [hc, hb] <;> norm_num <;> omega

private theorem eight_mul_add_lt_sixteen_pow (q : ℕ) (hq : 1 ≤ q) (b : ℕ) :
    8 * q + 2 ^ b < 16 ^ q * 2 ^ b := by
  have h16 : ∀ k : ℕ, 1 ≤ k → 8 * k + 1 < 16 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => norm_num
      | succ m' =>
        have ihm := ih (by omega)
        rw [pow_succ]
        omega
  have hbase := h16 q hq
  have h2b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  nlinarith

/-- Exact small table (`n = 1..16`), `2`-adic stripping, Bott `16`-periodicity `ρ(16 m) = ρ(m) + 8`,
odd-factor invariance, `hurwitzMinExp` Galois connection, and `{1, 2, 4, 8}` fixed-point law. -/
theorem radonHurwitzNum_spec :
    radonHurwitzNum 0 = 0 ∧
    (List.range 16).map (fun k => radonHurwitzNum (k + 1)) =
      [1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2, 1, 9] ∧
    (∀ {n : ℕ}, 1 ≤ n → 2 ^ twoValStrip n ∣ n ∧ Odd (n / 2 ^ twoValStrip n)) ∧
    (∀ {m : ℕ}, 1 ≤ m → radonHurwitzNum (16 * m) = radonHurwitzNum m + 8) ∧
    (∀ {n u : ℕ}, Odd u → radonHurwitzNum (n * u) = radonHurwitzNum n) ∧
    (∀ {n s : ℕ}, 1 ≤ n → (s + 1 ≤ radonHurwitzNum n ↔ 2 ^ hurwitzMinExp s ∣ n)) ∧
    (∀ {n : ℕ}, 1 ≤ n → (n ≤ radonHurwitzNum n ↔ n ∈ ({1, 2, 4, 8} : Set ℕ))) := by
  refine ⟨rfl, by decide, fun hn => twoValStrip_spec hn, ?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨hdvd, hodd⟩ := twoValStrip_spec hm
    have hv : twoValStrip (16 * m) = twoValStrip m + 4 := by
      apply twoValStrip_eq_of_eq hodd
      calc 16 * m = 16 * (2 ^ twoValStrip m * (m / 2 ^ twoValStrip m)) := by
            rw [Nat.mul_div_cancel' hdvd]
        _ = 2 ^ (twoValStrip m + 4) * (m / 2 ^ twoValStrip m) := by
            rw [pow_add]; ring
    unfold radonHurwitzNum
    have hm0 : m ≠ 0 := by omega
    have h16m0 : 16 * m ≠ 0 := by omega
    rw [ite_eq_right h16m0, ite_eq_right hm0]
    dsimp only
    rw [hv]
    have hdiv : (twoValStrip m + 4) / 4 = twoValStrip m / 4 + 1 := by omega
    have hmod : (twoValStrip m + 4) % 4 = twoValStrip m % 4 := by omega
    rw [hdiv, hmod]
    ring
  · intro n u hu
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [zero_mul]
    · obtain ⟨hdvd, hodd⟩ := twoValStrip_spec hn
      have hu_pos : 1 ≤ u := by obtain ⟨k, hk⟩ := hu; omega
      have hnu : n * u ≠ 0 := by positivity
      have hv : twoValStrip (n * u) = twoValStrip n := by
        apply twoValStrip_eq_of_eq (hodd.mul hu)
        rw [← mul_assoc, Nat.mul_div_cancel' hdvd]
      unfold radonHurwitzNum
      rw [ite_eq_right hnu, ite_eq_right hn.ne']
      dsimp only
      rw [hv]
  · intro n s hn
    have hne : n ≠ 0 := by omega
    rw [two_pow_dvd_iff_le_twoValStrip hn, hurwitzMinExp_le_iff]
    unfold radonHurwitzNum
    rw [ite_eq_right hne]
  · intro n hn
    constructor
    · intro hle
      obtain ⟨hdvd, hodd⟩ := twoValStrip_spec hn
      set v := twoValStrip n
      set u := n / 2 ^ v
      have hn_eq : n = 2 ^ v * u := (Nat.mul_div_cancel' hdvd).symm
      have hu_pos : 1 ≤ u := by obtain ⟨k, hk⟩ := hodd; omega
      have hrho : radonHurwitzNum n = 8 * (v / 4) + 2 ^ (v % 4) := by
        unfold radonHurwitzNum
        rw [ite_eq_right (by omega : n ≠ 0)]
      rw [hrho] at hle
      have hv_decomp : 2 ^ v = 16 ^ (v / 4) * 2 ^ (v % 4) := by
        have h1 : 16 ^ (v / 4) = 2 ^ (4 * (v / 4)) := by
          rw [pow_mul]
          norm_num
        rw [h1, ← pow_add, Nat.div_add_mod]
      by_cases hq : 1 ≤ v / 4
      · have hlt := eight_mul_add_lt_sixteen_pow (v / 4) hq (v % 4)
        have hge : 16 ^ (v / 4) * 2 ^ (v % 4) ≤ n := by
          rw [hn_eq, hv_decomp]
          exact Nat.le_mul_of_pos_right _ hu_pos
        omega
      · have hq0 : v / 4 = 0 := by omega
        have hbmod : v % 4 < 4 := Nat.mod_lt v (by decide)
        rw [hq0, mul_zero, zero_add] at hle
        rw [hn_eq, hv_decomp, hq0, pow_zero, one_mul] at hle ⊢
        have hu1 : u = 1 := by
          have hpos : 0 < 2 ^ (v % 4) := Nat.two_pow_pos _
          nlinarith
        rw [hu1, mul_one]
        have hb : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
        rcases hb with h | h | h | h <;> rw [h] <;> simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] <;> norm_num
    · intro hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> decide

private theorem sum_smul_mulVec_eq {R : Type u} [CommSemiring R] {r n : ℕ}
    (B : Fin r → Matrix (Fin n) (Fin n) R) (x : Fin r → R) (y : Fin n → R) :
    (∑ i : Fin r, x i • B i).mulVec y = ∑ i : Fin r, x i • (B i).mulVec y := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem sum_sq_mulVec_eq_dot {R : Type u} [CommSemiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (y : Fin n → R) :
    ∑ k : Fin n, (M.mulVec y k) ^ 2 = dotProduct y ((M.transpose * M).mulVec y) := by
  simp only [sq, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Universal sufficiency of a Hurwitz system over any commutative ring (all characteristics). -/
theorem hasSumSqComposition_of_isHurwitzSystem {R : Type u} [CommRing R] {s n : ℕ}
    {A : Fin s → Matrix (Fin n) (Fin n) R} (hA : IsHurwitzSystem A) :
    HasSumSqComposition R (s + 1) n := by
  refine ⟨Fin.cases (1 : Matrix (Fin n) (Fin n) R) A, fun x y => ?_⟩
  set B : Fin (s + 1) → Matrix (Fin n) (Fin n) R := Fin.cases 1 A
  set M : Matrix (Fin n) (Fin n) R := ∑ i : Fin (s + 1), x i • B i
  rw [← sum_smul_mulVec_eq B x y, sum_sq_mulVec_eq_dot]
  have hMtM : M.transpose * M = (∑ i : Fin (s + 1), x i ^ 2) • (1 : Matrix (Fin n) (Fin n) R) := by
    have hMt : M.transpose = x 0 • (1 : Matrix (Fin n) (Fin n) R) -
        ∑ t : Fin s, x t.succ • A t := by
      simp only [M, B, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Matrix.transpose_add,
        Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_one, sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [(hA.left t).left, smul_neg]
    have hM_split : M = x 0 • (1 : Matrix (Fin n) (Fin n) R) +
        ∑ t : Fin s, x t.succ • A t := by
      simp only [M, B, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
    have hS : (∑ t : Fin s, x t.succ • A t) * (∑ u : Fin s, x u.succ • A u) =
        -(∑ t : Fin s, x t.succ ^ 2) • (1 : Matrix (Fin n) (Fin n) R) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hsplit : ∀ t : Fin s,
          (∑ u : Fin s, (x t.succ * x u.succ) • (A t * A u)) =
            -(x t.succ ^ 2) • (1 : Matrix (Fin n) (Fin n) R) +
              ∑ u ∈ Finset.univ.erase t, (x t.succ * x u.succ) • (A t * A u) := by
        intro t
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), (hA.left t).right, ← sq, smul_neg,
          neg_smul]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      have hoff : ∑ t : Fin s, ∑ u ∈ Finset.univ.erase t,
          (x t.succ * x u.succ) • (A t * A u) = 0 := by
        have hrewrite : ∀ t : Fin s,
            (∑ u ∈ Finset.univ.erase t, (x t.succ * x u.succ) • (A t * A u)) =
              ∑ u : Fin s, if t ≠ u then (x t.succ * x u.succ) • (A t * A u) else 0 := by
          intro t
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext u
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
            ne_comm]
        simp_rw [hrewrite]
        ext a b
        simp only [Matrix.sum_apply, Matrix.zero_apply]
        have hpair : ∀ t u : Fin s,
            (if t ≠ u then (x t.succ * x u.succ) • (A t * A u) else 0) a b +
              (if u ≠ t then (x u.succ * x t.succ) • (A u * A t) else 0) a b = 0 := by
          intro t u
          by_cases htu : t ≠ u
          · have hut : u ≠ t := htu.symm
            rw [ite_eq_left htu, ite_eq_left hut, hA.right t u htu]
            simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
            ring
          · rw [ite_eq_right htu, ite_eq_right (fun h => htu h.symm)]
            simp only [Matrix.zero_apply, add_zero]
        have hdiag : ∀ t : Fin s,
            (if t ≠ t then (x t.succ * x t.succ) • (A t * A t) else 0) a b = 0 := by
          intro t
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, Matrix.zero_apply]
        let f : Fin s → Fin s → R := fun t u =>
          (if t ≠ u then (x t.succ * x u.succ) • (A t * A u) else 0) a b
        change ∑ t : Fin s, ∑ u : Fin s, f t u = 0
        have hpair_lt : (∑ t : Fin s, ∑ u : Fin s, f t u) =
            ∑ p ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.fst < p.snd),
              (f p.fst p.snd + f p.snd p.fst) := by
          rw [← Fintype.sum_prod_type']
          let S_lt := (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.fst < p.snd)
          let S_gt := (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.snd < p.fst)
          let S_eq := (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.fst = p.snd)
          have hpart : (Finset.univ : Finset (Fin s × Fin s)) = S_lt ∪ S_gt ∪ S_eq := by
            ext p
            simp only [S_lt, S_gt, S_eq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              true_and, true_iff]
            rcases lt_trichotomy p.fst p.snd with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · exact Or.inl (Or.inr h)
          have hdisj1 : Disjoint S_lt S_gt := by
            rw [Finset.disjoint_left]
            intro p h1 h2
            exact lt_asymm (Finset.mem_filter.mp h1).right (Finset.mem_filter.mp h2).right
          have hdisj2 : Disjoint (S_lt ∪ S_gt) S_eq := by
            rw [Finset.disjoint_left]
            intro p h1 h2
            have heq := (Finset.mem_filter.mp h2).right
            rcases Finset.mem_union.mp h1 with hlt | hgt
            · exact (ne_of_lt (Finset.mem_filter.mp hlt).right) heq
            · exact (ne_of_gt (Finset.mem_filter.mp hgt).right) heq
          conv_lhs => rw [hpart]
          rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
          have hseq0 : ∑ p ∈ S_eq, f p.fst p.snd = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            have heq := (Finset.mem_filter.mp hp).right
            rw [heq]
            exact hdiag p.snd
          have hgt_eq : ∑ p ∈ S_gt, f p.fst p.snd = ∑ p ∈ S_lt, f p.snd p.fst := by
            refine Finset.sum_bij (fun p _ => (p.snd, p.fst)) ?_ ?_ ?_ ?_
            · intro p hp
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).right⟩
            · intro p₁ _ p₂ _ h
              exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
            · intro q hq
              refine ⟨(q.snd, q.fst), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).right⟩, rfl⟩
            · intro p _
              rfl
          rw [hseq0, add_zero, hgt_eq, ← Finset.sum_add_distrib]
        rw [hpair_lt]
        exact Finset.sum_eq_zero fun p _ => hpair p.fst p.snd
      rw [hoff, add_zero, ← Finset.sum_smul, Finset.sum_neg_distrib]
    set T : Matrix (Fin n) (Fin n) R := ∑ t : Fin s, x t.succ • A t
    rw [hMt, hM_split, sub_mul, mul_add, mul_add]
    have h1 : (x 0 • (1 : Matrix (Fin n) (Fin n) R)) * (x 0 • (1 : Matrix (Fin n) (Fin n) R)) =
        (x 0 ^ 2) • (1 : Matrix (Fin n) (Fin n) R) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, ← sq]
    have h2 : (x 0 • (1 : Matrix (Fin n) (Fin n) R)) * T = x 0 • T := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    have h3 : T * (x 0 • (1 : Matrix (Fin n) (Fin n) R)) = x 0 • T := by
      rw [Matrix.mul_smul, Matrix.mul_one]
    rw [h1, h2, h3, hS]
    simp only [Fin.sum_univ_succ, add_smul, neg_smul]
    abel
  rw [hMtM, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => sq _

private theorem eq_zero_of_symm_quad_zero {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    {S : Matrix (Fin n) (Fin n) K} (hS : S.transpose = S)
    (hquad : ∀ y : Fin n → K, dotProduct y (S.mulVec y) = 0) : S = 0 := by
  have hbilin : ∀ u v : Fin n → K, dotProduct u (S.mulVec v) = 0 := by
    intro u v
    have hsum := hquad (u + v)
    have hu := hquad u
    have hv := hquad v
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hu, hv, zero_add,
      add_zero] at hsum
    have hsym : dotProduct v (S.mulVec u) = dotProduct u (S.mulVec v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]
    rw [hsym, ← two_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left h2
  ext a b
  have h := hbilin (Pi.single a 1) (Pi.single b 1)
  have hev : dotProduct (Pi.single a (1 : K)) (S.mulVec (Pi.single b (1 : K))) = S a b := by
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero]
  rw [hev] at h
  exact h

/-- Hurwitz's (1898) exact matrix-system characterization over every field with `(2 : K) ≠ 0`. -/
theorem hasSumSqComposition_iff_isHurwitzSystem {K : Type u} [Field K] (h2 : (2 : K) ≠ 0)
    {r n : ℕ} (hr : 1 ≤ r) :
    HasSumSqComposition K r n ↔
      ∃ A : Fin (r - 1) → Matrix (Fin n) (Fin n) K, IsHurwitzSystem A := by
  constructor
  · rintro ⟨B, hB⟩
    have hMtM : ∀ x : Fin r → K,
        (∑ i : Fin r, x i • B i).transpose * (∑ i : Fin r, x i • B i) =
          (∑ i : Fin r, x i ^ 2) • (1 : Matrix (Fin n) (Fin n) K) := by
      intro x
      set M := ∑ i : Fin r, x i • B i
      set S := M.transpose * M - (∑ i : Fin r, x i ^ 2) • (1 : Matrix (Fin n) (Fin n) K)
      have hSsym : S.transpose = S := by
        simp only [S, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.transpose_smul, Matrix.transpose_one]
      have hSquad : ∀ y : Fin n → K, dotProduct y (S.mulVec y) = 0 := by
        intro y
        have hxy := hB x y
        rw [← sum_smul_mulVec_eq B x y, sum_sq_mulVec_eq_dot] at hxy
        simp only [S, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul]
        have hy : dotProduct y y = ∑ j : Fin n, y j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => (sq _).symm
        rw [hy, ← hxy, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_symm_quad_zero h2 hSsym hSquad)
    have horth : ∀ i : Fin r, (B i).transpose * B i = 1 := by
      intro i
      have h := hMtM (Pi.single i (1 : K))
      have h1 : (∑ j : Fin r, ((Pi.single i (1 : K) : Fin r → K) j) • B j) = B i := by
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, one_smul]
        · intro j _ hji
          simp only [Pi.single_eq_of_ne hji, zero_smul]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have h2' : (∑ j : Fin r, ((Pi.single i (1 : K) : Fin r → K) j) ^ 2) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, one_pow]
        · intro j _ hji
          simp only [Pi.single_eq_of_ne hji, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [h1, h2', one_smul] at h
      exact h
    have horth_right : ∀ i : Fin r, B i * (B i).transpose = 1 := fun i =>
      mul_eq_one_comm.mp (horth i)
    have hanti : ∀ i j : Fin r, i ≠ j → (B i).transpose * B j + (B j).transpose * B i = 0 := by
      intro i j hij
      let ei : Fin r → K := Pi.single i 1
      let ej : Fin r → K := Pi.single j 1
      have h := hMtM (ei + ej)
      have hsum : (∑ k : Fin r, ((ei + ej) k) • B k) = B i + B j := by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        have hs : ∀ a : Fin r, (∑ k : Fin r, ((Pi.single a (1 : K) : Fin r → K) k) • B k) =
            B a := by
          intro a
          rw [Finset.sum_eq_single a]
          · simp only [Pi.single_eq_same, one_smul]
          · intro k _ hka
            simp only [Pi.single_eq_of_ne hka, zero_smul]
          · intro ha
            exact absurd (Finset.mem_univ a) ha
        rw [hs i, hs j]
      have hsq : (∑ k : Fin r, ((ei + ej) k) ^ 2) = 2 := by
        have h1 : ∀ a : Fin r, (∑ k : Fin r, ((Pi.single a (1 : K) : Fin r → K) k) ^ 2) = 1 := by
          intro a
          rw [Finset.sum_eq_single a]
          · simp only [Pi.single_eq_same, one_pow]
          · intro k _ hka
            simp only [Pi.single_eq_of_ne hka, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow]
          · intro ha
            exact absurd (Finset.mem_univ a) ha
        have hcross : (∑ k : Fin r, 2 * (ei k * ej k)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hki : k = i
          · subst hki
            simp only [ei, ej, Pi.single_eq_of_ne hij, mul_zero]
          · simp only [ei, Pi.single_eq_of_ne hki, zero_mul, mul_zero]
        have hexp : ∀ k : Fin r, ((ei + ej) k) ^ 2 =
            ei k ^ 2 + 2 * (ei k * ej k) + ej k ^ 2 := fun k => by
          simp only [Pi.add_apply]
          ring
        simp_rw [hexp, Finset.sum_add_distrib]
        rw [h1 i, h1 j, hcross]
        ring
      rw [hsum, hsq, Matrix.transpose_add, add_mul, mul_add, mul_add, horth i, horth j,
        two_smul] at h
      have hcancel :
          (1 + (B i).transpose * B j) + ((B j).transpose * B i + 1) =
            (1 + 1) + ((B i).transpose * B j + (B j).transpose * B i) := by
        abel
      rw [hcancel] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    let i0 : Fin r := ⟨0, hr⟩
    let A : Fin (r - 1) → Matrix (Fin n) (Fin n) K :=
      fun t => (B i0).transpose * B ⟨t.val + 1, by omega⟩
    refine ⟨A, ⟨fun t => ?_, fun t u htu => ?_⟩⟩
    · have hne : i0 ≠ ⟨t.val + 1, by omega⟩ := by
        intro h
        have := congrArg Fin.val h
        simp only [i0] at this
        omega
      have hskew : (A t).transpose = -A t := by
        have ha := hanti i0 ⟨t.val + 1, by omega⟩ hne
        rw [show (A t).transpose = (B ⟨t.val + 1, by omega⟩).transpose * B i0 by
          simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose]]
        exact eq_neg_of_add_eq_zero_right ha
      refine ⟨hskew, ?_⟩
      calc A t * A t
          = -((A t).transpose * A t) := by rw [hskew, neg_mul, neg_neg]
        _ = -((B ⟨t.val + 1, by omega⟩).transpose *
              ((B i0 * (B i0).transpose) * B ⟨t.val + 1, by omega⟩)) := by
            simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = -1 := by rw [horth_right i0, Matrix.one_mul, horth ⟨t.val + 1, by omega⟩]
    · have htu' : (⟨t.val + 1, by omega⟩ : Fin r) ≠ ⟨u.val + 1, by omega⟩ := by
        intro h
        have hv : t.val + 1 = u.val + 1 := congrArg Fin.val h
        exact htu (Fin.ext (by omega))
      have hprod : ∀ p q : Fin (r - 1),
          A p * A q = -((B ⟨p.val + 1, by omega⟩).transpose * B ⟨q.val + 1, by omega⟩) := by
        intro p q
        have hnep : i0 ≠ ⟨p.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp only [i0] at this; omega
        have hskew_p : (B i0).transpose * B ⟨p.val + 1, by omega⟩ =
            -((B ⟨p.val + 1, by omega⟩).transpose * B i0) :=
          eq_neg_of_add_eq_zero_left (hanti i0 ⟨p.val + 1, by omega⟩ hnep)
        calc A p * A q
            = -((B ⟨p.val + 1, by omega⟩).transpose * B i0) *
                ((B i0).transpose * B ⟨q.val + 1, by omega⟩) := by
              change ((B i0).transpose * B ⟨p.val + 1, by omega⟩) * _ = _
              rw [hskew_p]
          _ = -((B ⟨p.val + 1, by omega⟩).transpose *
                ((B i0 * (B i0).transpose) * B ⟨q.val + 1, by omega⟩)) := by
              rw [neg_mul]
              simp only [Matrix.mul_assoc]
          _ = -((B ⟨p.val + 1, by omega⟩).transpose * B ⟨q.val + 1, by omega⟩) := by
              rw [horth_right i0, Matrix.one_mul]
      rw [hprod t u, hprod u t, neg_neg]
      exact (eq_neg_of_add_eq_zero_right (hanti _ _ htu')).symm
  · rintro ⟨A, hA⟩
    have hr_eq : r - 1 + 1 = r := by omega
    rw [← hr_eq]
    exact hasSumSqComposition_of_isHurwitzSystem hA

/-! #### Constructive integer Kronecker realizations -/

private def j2Int : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
private def p2Int : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
private def q2Int : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

private theorem j2Int_props :
    j2Int.transpose = -j2Int ∧ j2Int * j2Int = -1 ∧
    p2Int.transpose = p2Int ∧ p2Int * p2Int = 1 ∧
    q2Int.transpose = q2Int ∧ q2Int * q2Int = 1 ∧
    j2Int * p2Int = -(p2Int * j2Int) ∧
    j2Int * q2Int = -(q2Int * j2Int) ∧
    p2Int * q2Int = -(q2Int * p2Int) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> decide)

private def kronFin {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (m * n)) (Fin (m * n)) ℤ :=
  (Matrix.kroneckerMap (· * ·) A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

private theorem kronFin_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (B : Matrix (Fin n) (Fin n) ℤ) :
    (kronFin A B).transpose = kronFin A.transpose B.transpose := by
  ext i j
  rfl

private theorem kronFin_neg_left {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (B : Matrix (Fin n) (Fin n) ℤ) :
    kronFin (-A) B = -kronFin A B := by
  ext i j
  simp only [kronFin, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.neg_apply, neg_mul]

private theorem kronFin_neg_right {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (B : Matrix (Fin n) (Fin n) ℤ) :
    kronFin A (-B) = -kronFin A B := by
  ext i j
  simp only [kronFin, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.neg_apply, mul_neg]

private theorem kronFin_one {m n : ℕ} :
    kronFin (1 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  ext i j
  simp only [kronFin, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
  · rw [ite_eq_right hij]
    have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j := fun h =>
      hij (finProdFinEquiv.symm.injective h)
    by_cases h1 : (finProdFinEquiv.symm i).fst = (finProdFinEquiv.symm j).fst
    · have h2 : (finProdFinEquiv.symm i).snd ≠ (finProdFinEquiv.symm j).snd := fun h2 =>
        hne (Prod.ext h1 h2)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private theorem kronFin_mul {m n : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin m) ℤ)
    (B₁ B₂ : Matrix (Fin n) (Fin n) ℤ) :
    kronFin A₁ B₁ * kronFin A₂ B₂ = kronFin (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  simp only [Matrix.mul_apply, kronFin, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

private def reindexMat {m n : ℕ} (h : m = n) (M : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  M.submatrix (finCongr h.symm) (finCongr h.symm)

private theorem isHurwitzSystem_reindex {s m n : ℕ} (h : m = n)
    {A : Fin s → Matrix (Fin m) (Fin m) ℤ} (hA : IsHurwitzSystem A) :
    IsHurwitzSystem (fun i => reindexMat h (A i)) := by
  subst h
  simpa only [reindexMat, finCongr_refl, Equiv.coe_refl, Matrix.submatrix_id_id] using hA

private theorem isHurwitzSystem_kron_one {s m u : ℕ}
    {A : Fin s → Matrix (Fin m) (Fin m) ℤ} (hA : IsHurwitzSystem A) :
    IsHurwitzSystem (fun i => kronFin (A i) (1 : Matrix (Fin u) (Fin u) ℤ)) := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · rw [kronFin_transpose, (hA.left i).left, Matrix.transpose_one, kronFin_neg_left]
  · rw [kronFin_mul, (hA.left i).right, Matrix.one_mul, kronFin_neg_left, kronFin_one]
  · rw [kronFin_mul, kronFin_mul, hA.right i j hij, Matrix.one_mul, kronFin_neg_left]

private theorem kronFin_j2_one_props {m : ℕ} :
    (kronFin j2Int (1 : Matrix (Fin m) (Fin m) ℤ)).transpose =
      -kronFin j2Int (1 : Matrix (Fin m) (Fin m) ℤ) ∧
    kronFin j2Int (1 : Matrix (Fin m) (Fin m) ℤ) *
      kronFin j2Int (1 : Matrix (Fin m) (Fin m) ℤ) = -1 :=
  ⟨by rw [kronFin_transpose, j2Int_props.left, Matrix.transpose_one, kronFin_neg_left],
   by rw [kronFin_mul, j2Int_props.right.left, Matrix.one_mul, kronFin_neg_left, kronFin_one]⟩

private def a4Int : Fin 3 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
  Fin.cases (kronFin j2Int (1 : Matrix (Fin 2) (Fin 2) ℤ))
    (Fin.cases (kronFin p2Int j2Int) (fun _ => kronFin q2Int j2Int))

private def b4Int : Fin 3 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
  Fin.cases (kronFin (1 : Matrix (Fin 2) (Fin 2) ℤ) j2Int)
    (Fin.cases (kronFin j2Int p2Int) (fun _ => kronFin j2Int q2Int))

private theorem a4Int_isHurwitz : IsHurwitzSystem a4Int := by
  obtain ⟨hjT, hj2, hpT, hp2, hqT, hq2, hjp, hjq, hpq⟩ := j2Int_props
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · induction i using Fin.cases with
    | zero => exact kronFin_j2_one_props
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        exact ⟨by simp only [a4Int, Fin.cases_succ, Fin.cases_zero, kronFin_transpose, hpT, hjT,
          kronFin_neg_right],
          by simp only [a4Int, Fin.cases_succ, Fin.cases_zero, kronFin_mul, hp2, hj2,
            kronFin_neg_right, kronFin_one]⟩
      | succ i =>
        exact ⟨by simp only [a4Int, Fin.cases_succ, kronFin_transpose, hqT, hjT, kronFin_neg_right],
          by simp only [a4Int, Fin.cases_succ, kronFin_mul, hq2, hj2, kronFin_neg_right,
            kronFin_one]⟩
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        induction j using Fin.cases with
        | zero =>
          simp only [a4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, Matrix.one_mul,
            Matrix.mul_one, hjp, kronFin_neg_left]
        | succ j =>
          simp only [a4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, Matrix.one_mul,
            Matrix.mul_one, hjq, kronFin_neg_left]
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          simp only [a4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, Matrix.one_mul,
            Matrix.mul_one, hjp, kronFin_neg_left, neg_neg]
        | succ j =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j =>
            simp only [a4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, hpq, kronFin_neg_left]
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [a4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, Matrix.one_mul,
            Matrix.mul_one, hjq, kronFin_neg_left, neg_neg]
        | succ j =>
          induction j using Fin.cases with
          | zero =>
            simp only [a4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, hpq, kronFin_neg_left,
              neg_neg]
          | succ j =>
            exact absurd (by rw [Subsingleton.elim i j]) hij

private theorem b4Int_isHurwitz : IsHurwitzSystem b4Int := by
  obtain ⟨hjT, hj2, hpT, hp2, hqT, hq2, hjp, hjq, hpq⟩ := j2Int_props
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · induction i using Fin.cases with
    | zero =>
      exact ⟨by simp only [b4Int, Fin.cases_zero, kronFin_transpose, Matrix.transpose_one, hjT,
        kronFin_neg_right],
        by simp only [b4Int, Fin.cases_zero, kronFin_mul, Matrix.one_mul, hj2, kronFin_neg_right,
          kronFin_one]⟩
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        exact ⟨by simp only [b4Int, Fin.cases_succ, Fin.cases_zero, kronFin_transpose, hjT, hpT,
          kronFin_neg_left],
          by simp only [b4Int, Fin.cases_succ, Fin.cases_zero, kronFin_mul, hj2, hp2,
            kronFin_neg_left, kronFin_one]⟩
      | succ i =>
        exact ⟨by simp only [b4Int, Fin.cases_succ, kronFin_transpose, hjT, hqT, kronFin_neg_left],
          by simp only [b4Int, Fin.cases_succ, kronFin_mul, hj2, hq2, kronFin_neg_left,
            kronFin_one]⟩
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        induction j using Fin.cases with
        | zero =>
          simp only [b4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, Matrix.one_mul,
            Matrix.mul_one, hjp, kronFin_neg_right]
        | succ j =>
          simp only [b4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, Matrix.one_mul,
            Matrix.mul_one, hjq, kronFin_neg_right]
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          simp only [b4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, Matrix.one_mul,
            Matrix.mul_one, hjp, kronFin_neg_right, neg_neg]
        | succ j =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j =>
            simp only [b4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, hpq, kronFin_neg_right]
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [b4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, Matrix.one_mul,
            Matrix.mul_one, hjq, kronFin_neg_right, neg_neg]
        | succ j =>
          induction j using Fin.cases with
          | zero =>
            simp only [b4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, hpq, kronFin_neg_right,
              neg_neg]
          | succ j =>
            exact absurd (by rw [Subsingleton.elim i j]) hij

private theorem a4Int_comm_b4Int (i j : Fin 3) : a4Int i * b4Int j = b4Int j * a4Int i := by
  obtain ⟨_, _, _, _, _, _, hjp, hjq, _⟩ := j2Int_props
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp only [a4Int, b4Int, Fin.cases_zero, kronFin_mul, Matrix.one_mul, Matrix.mul_one]
    | succ j =>
      induction j using Fin.cases with
      | zero =>
        simp only [a4Int, b4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, Matrix.one_mul,
          Matrix.mul_one]
      | succ j =>
        simp only [a4Int, b4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, Matrix.one_mul,
          Matrix.mul_one]
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        simp only [a4Int, b4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, Matrix.one_mul,
          Matrix.mul_one]
      | succ j =>
        induction j using Fin.cases with
        | zero =>
          simp only [a4Int, b4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul]
          rw [hjp, kronFin_neg_left, kronFin_neg_right]
        | succ j =>
          simp only [a4Int, b4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul]
          rw [hjp, hjq, kronFin_neg_left, kronFin_neg_right]
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [a4Int, b4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, Matrix.one_mul,
          Matrix.mul_one]
      | succ j =>
        induction j using Fin.cases with
        | zero =>
          simp only [a4Int, b4Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul]
          rw [hjq, hjp, kronFin_neg_left, kronFin_neg_right]
        | succ j =>
          simp only [a4Int, b4Int, Fin.cases_succ, kronFin_mul]
          rw [hjq, kronFin_neg_left, kronFin_neg_right]

private def c8Int : Fin 7 → Matrix (Fin (2 * (2 * 2))) (Fin (2 * (2 * 2))) ℤ :=
  Fin.cases (kronFin j2Int (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ))
    (fun k => Fin.addCases (m := 3) (n := 3)
      (fun i => kronFin p2Int (a4Int i)) (fun i => kronFin q2Int (b4Int i)) (finCongr rfl k))

private theorem c8Int_isHurwitz : IsHurwitzSystem c8Int := by
  obtain ⟨_, _, hpT, hp2, hqT, hq2, hjp, hjq, hpq⟩ := j2Int_props
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · induction i using Fin.cases with
    | zero => exact kronFin_j2_one_props
    | succ k =>
      simp only [c8Int, Fin.cases_succ]
      generalize (finCongr rfl k : Fin (3 + 3)) = k'
      induction k' using Fin.addCases with
      | left a =>
        exact ⟨by simp only [Fin.addCases_left, kronFin_transpose, hpT,
          (a4Int_isHurwitz.left a).left, kronFin_neg_right],
          by simp only [Fin.addCases_left, kronFin_mul, hp2,
            (a4Int_isHurwitz.left a).right, kronFin_neg_right, kronFin_one]⟩
      | right b =>
        exact ⟨by simp only [Fin.addCases_right, kronFin_transpose, hqT,
          (b4Int_isHurwitz.left b).left, kronFin_neg_right],
          by simp only [Fin.addCases_right, kronFin_mul, hq2,
            (b4Int_isHurwitz.left b).right, kronFin_neg_right, kronFin_one]⟩
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ l =>
        simp only [c8Int, Fin.cases_zero, Fin.cases_succ]
        generalize (finCongr rfl l : Fin (3 + 3)) = l'
        induction l' using Fin.addCases with
        | left a =>
          simp only [Fin.addCases_left, kronFin_mul, Matrix.one_mul, Matrix.mul_one, hjp,
            kronFin_neg_left]
        | right b =>
          simp only [Fin.addCases_right, kronFin_mul, Matrix.one_mul, Matrix.mul_one, hjq,
            kronFin_neg_left]
    | succ k =>
      induction j using Fin.cases with
      | zero =>
        simp only [c8Int, Fin.cases_zero, Fin.cases_succ]
        generalize (finCongr rfl k : Fin (3 + 3)) = k'
        induction k' using Fin.addCases with
        | left a =>
          simp only [Fin.addCases_left, kronFin_mul, Matrix.one_mul, Matrix.mul_one, hjp,
            kronFin_neg_left, neg_neg]
        | right b =>
          simp only [Fin.addCases_right, kronFin_mul, Matrix.one_mul, Matrix.mul_one, hjq,
            kronFin_neg_left, neg_neg]
      | succ l =>
        have hkl : (finCongr rfl k : Fin (3 + 3)) ≠ finCongr rfl l := fun h =>
          hij (by rw [(finCongr rfl).injective h])
        simp only [c8Int, Fin.cases_succ]
        generalize (finCongr rfl k : Fin (3 + 3)) = k' at hkl ⊢
        generalize (finCongr rfl l : Fin (3 + 3)) = l' at hkl ⊢
        induction k' using Fin.addCases with
        | left a =>
          induction l' using Fin.addCases with
          | left a' =>
            have ha : a ≠ a' := fun h => hkl (by rw [h])
            simp only [Fin.addCases_left, kronFin_mul, hp2, a4Int_isHurwitz.right a a' ha,
              kronFin_neg_right]
          | right b' =>
            simp only [Fin.addCases_left, Fin.addCases_right, kronFin_mul, hpq,
              a4Int_comm_b4Int a b', kronFin_neg_left]
        | right b =>
          induction l' using Fin.addCases with
          | left a' =>
            simp only [Fin.addCases_left, Fin.addCases_right, kronFin_mul, hpq,
              ← a4Int_comm_b4Int a' b, kronFin_neg_left, neg_neg]
          | right b' =>
            have hb : b ≠ b' := fun h => hkl (by rw [h])
            simp only [Fin.addCases_right, kronFin_mul, hq2, b4Int_isHurwitz.right b b' hb,
              kronFin_neg_right]

private def d16Int : Fin 8 → Matrix (Fin (2 * (2 * (2 * 2)))) (Fin (2 * (2 * (2 * 2)))) ℤ :=
  Fin.cases (kronFin j2Int (1 : Matrix (Fin (2 * (2 * 2))) (Fin (2 * (2 * 2))) ℤ))
    (fun c => kronFin p2Int (c8Int c))

private def e16Int : Matrix (Fin (2 * (2 * (2 * 2)))) (Fin (2 * (2 * (2 * 2)))) ℤ :=
  kronFin q2Int (1 : Matrix (Fin (2 * (2 * 2))) (Fin (2 * (2 * 2))) ℤ)

private theorem d16Int_e16Int_props :
    IsHurwitzSystem d16Int ∧ e16Int.transpose = e16Int ∧ e16Int * e16Int = 1 ∧
      ∀ a : Fin 8, d16Int a * e16Int = -(e16Int * d16Int a) := by
  obtain ⟨_, _, hpT, hp2, hqT, hq2, hjp, hjq, hpq⟩ := j2Int_props
  refine ⟨⟨fun a => ?_, fun a b hab => ?_⟩, ?_, ?_, fun a => ?_⟩
  · induction a using Fin.cases with
    | zero => exact kronFin_j2_one_props
    | succ c =>
      exact ⟨by simp only [d16Int, Fin.cases_succ, kronFin_transpose, hpT,
        (c8Int_isHurwitz.left c).left, kronFin_neg_right],
        by simp only [d16Int, Fin.cases_succ, kronFin_mul, hp2, (c8Int_isHurwitz.left c).right,
          kronFin_neg_right, kronFin_one]⟩
  · induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ c' =>
        simp only [d16Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, Matrix.one_mul,
          Matrix.mul_one, hjp, kronFin_neg_left]
    | succ c =>
      induction b using Fin.cases with
      | zero =>
        simp only [d16Int, Fin.cases_zero, Fin.cases_succ, kronFin_mul, Matrix.one_mul,
          Matrix.mul_one, hjp, kronFin_neg_left, neg_neg]
      | succ c' =>
        have hcc' : c ≠ c' := fun h => hab (by rw [h])
        simp only [d16Int, Fin.cases_succ, kronFin_mul, hp2, c8Int_isHurwitz.right c c' hcc',
          kronFin_neg_right]
  · simp only [e16Int, kronFin_transpose, hqT, Matrix.transpose_one]
  · simp only [e16Int, kronFin_mul, hq2, Matrix.one_mul, kronFin_one]
  · induction a using Fin.cases with
    | zero =>
      simp only [d16Int, e16Int, Fin.cases_zero, kronFin_mul, Matrix.one_mul, hjq, kronFin_neg_left]
    | succ c =>
      simp only [d16Int, e16Int, Fin.cases_succ, kronFin_mul, Matrix.mul_one, Matrix.one_mul, hpq,
        kronFin_neg_left]

private theorem exists_int_isHurwitzSystem_two_pow :
    ∀ v : ℕ, ∃ A : Fin (8 * (v / 4) + 2 ^ (v % 4) - 1) →
      Matrix (Fin (2 ^ v)) (Fin (2 ^ v)) ℤ, IsHurwitzSystem A := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    match v with
    | 0 => exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
    | 1 =>
      refine ⟨![j2Int], ⟨fun i => ?_, fun i j hij => ?_⟩⟩
      · fin_cases i
        exact ⟨j2Int_props.left, j2Int_props.right.left⟩
      · fin_cases i; fin_cases j; exact absurd rfl hij
    | 2 => exact ⟨fun i => reindexMat rfl (a4Int i), isHurwitzSystem_reindex rfl a4Int_isHurwitz⟩
    | 3 => exact ⟨fun i => reindexMat rfl (c8Int i), isHurwitzSystem_reindex rfl c8Int_isHurwitz⟩
    | k + 4 =>
      set s := 8 * (k / 4) + 2 ^ (k % 4) - 1
      obtain ⟨M, hM⟩ := ih k (by omega)
      have hcard : 8 * ((k + 4) / 4) + 2 ^ ((k + 4) % 4) - 1 = 8 + s := by
        have h1 : (k + 4) / 4 = k / 4 + 1 := by omega
        have h2 : (k + 4) % 4 = k % 4 := by omega
        have hpos : 1 ≤ 2 ^ (k % 4) := Nat.one_le_two_pow
        rw [h1, h2]
        omega
      have hdim : 2 * (2 * (2 * 2)) * 2 ^ k = 2 ^ (k + 4) := by rw [pow_add]; ring
      obtain ⟨hdH, heT, he2, hde⟩ := d16Int_e16Int_props
      let B : Fin (8 + s) → Matrix (Fin (2 * (2 * (2 * 2)) * 2 ^ k))
          (Fin (2 * (2 * (2 * 2)) * 2 ^ k)) ℤ :=
        Fin.addCases (fun a => kronFin (d16Int a) (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ))
          (fun t => kronFin e16Int (M t))
      have hB : IsHurwitzSystem B := by
        refine ⟨fun i => ?_, fun i j hij => ?_⟩
        · induction i using Fin.addCases with
          | left a =>
            exact ⟨by simp only [B, Fin.addCases_left, kronFin_transpose, (hdH.left a).left,
              Matrix.transpose_one, kronFin_neg_left],
              by simp only [B, Fin.addCases_left, kronFin_mul, (hdH.left a).right, Matrix.one_mul,
                kronFin_neg_left, kronFin_one]⟩
          | right t =>
            exact ⟨by simp only [B, Fin.addCases_right, kronFin_transpose, heT, (hM.left t).left,
              kronFin_neg_right],
              by simp only [B, Fin.addCases_right, kronFin_mul, he2, (hM.left t).right,
                kronFin_neg_right, kronFin_one]⟩
        · induction i using Fin.addCases with
          | left a =>
            induction j using Fin.addCases with
            | left b =>
              have hab : a ≠ b := fun h => hij (by rw [h])
              simp only [B, Fin.addCases_left, kronFin_mul, Matrix.one_mul, hdH.right a b hab,
                kronFin_neg_left]
            | right u =>
              simp only [B, Fin.addCases_left, Fin.addCases_right, kronFin_mul, Matrix.one_mul,
                Matrix.mul_one, hde a, kronFin_neg_left]
          | right t =>
            induction j using Fin.addCases with
            | left b =>
              simp only [B, Fin.addCases_left, Fin.addCases_right, kronFin_mul, Matrix.one_mul,
                Matrix.mul_one, hde b, kronFin_neg_left, neg_neg]
            | right u =>
              have htu : t ≠ u := fun h => hij (by rw [h])
              simp only [B, Fin.addCases_right, kronFin_mul, he2, hM.right t u htu,
                kronFin_neg_right]
      have hB' := isHurwitzSystem_reindex hdim hB
      refine ⟨fun i => reindexMat hdim (B (finCongr hcard i)), ⟨fun i => ?_, fun i j hij => ?_⟩⟩
      · exact hB'.left (finCongr hcard i)
      · exact hB'.right _ _ (fun h => hij ((finCongr hcard).injective h))

/-- Constructive integer Hurwitz system of maximal size `radonHurwitzNum n - 1` for every `n ≥ 1`
(including `(2, 2)`, `(4, 4)`, `(8, 8)`, `(9, 16)`, and `(10, 32)` with zero division). -/
theorem exists_int_isHurwitzSystem {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : Fin (radonHurwitzNum n - 1) → Matrix (Fin n) (Fin n) ℤ, IsHurwitzSystem A := by
  obtain ⟨hdvd, _⟩ := twoValStrip_spec hn
  set v := twoValStrip n
  set u := n / 2 ^ v
  have hrho : radonHurwitzNum n = 8 * (v / 4) + 2 ^ (v % 4) := by
    unfold radonHurwitzNum
    rw [ite_eq_right (by omega : n ≠ 0)]
  obtain ⟨A, hA⟩ := exists_int_isHurwitzSystem_two_pow v
  have hdim : 2 ^ v * u = n := Nat.mul_div_cancel' hdvd
  have hAu := isHurwitzSystem_reindex hdim (isHurwitzSystem_kron_one (u := u) hA)
  rw [hrho]
  exact ⟨_, hAu⟩

private theorem isHurwitzSystem_map {R : Type*} {S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {s n : ℕ} {A : Fin s → Matrix (Fin n) (Fin n) R} (hA : IsHurwitzSystem A) :
    IsHurwitzSystem (fun i => (A i).map f) := by
  have hf_neg : ∀ M : Matrix (Fin n) (Fin n) R, (-M).map f = -(M.map f) := fun M => by
    ext a b; exact map_neg f (M a b)
  have hf_one : (1 : Matrix (Fin n) (Fin n) R).map f = 1 := by
    ext a b
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp only [map_one, map_zero]
  refine ⟨fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · calc ((A i).map f).transpose = (A i).transpose.map f := rfl
      _ = (-A i).map f := by rw [(hA.left i).left]
      _ = -((A i).map f) := hf_neg (A i)
  · calc (A i).map f * (A i).map f = (A i * A i).map f := (Matrix.map_mul (f := f)).symm
      _ = (-1 : Matrix (Fin n) (Fin n) R).map f := by rw [(hA.left i).right]
      _ = -1 := by rw [hf_neg, hf_one]
  · calc (A i).map f * (A j).map f = (A i * A j).map f := (Matrix.map_mul (f := f)).symm
      _ = (-(A j * A i)).map f := by rw [hA.right i j hij]
      _ = -((A j).map f * (A i).map f) := by rw [hf_neg, Matrix.map_mul]

private theorem sum_castLE_eq_of_zero_outside {α : Type*} [AddCommMonoid α] {r N : ℕ}
    (hr : r ≤ N) (g : Fin N → α) (hg : ∀ j : Fin N, ¬ j.val < r → g j = 0) :
    ∑ j : Fin N, g j = ∑ i : Fin r, g (Fin.castLE hr i) := by
  have hfilt : (∑ j : Fin N, g j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < r), g j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => j.val < r)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬ j.val < r), g j = 0 :=
      Finset.sum_eq_zero fun j hj => hg j (Finset.mem_filter.mp hj).right
    rw [h0, add_zero]
  rw [hfilt]
  exact Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).right⟩ : Fin r))
    (fun _ _ => Finset.mem_univ _)
    (fun j₁ _ j₂ _ h => Fin.ext (congrArg (fun x : Fin r => x.val) h))
    (fun i _ => ⟨Fin.castLE hr i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
    (fun _ _ => rfl)

/-- All-`CommRing` constructive Radon–Hurwitz sufficiency via `ℤ →+* R` base change. -/
theorem hasSumSqComposition_of_le_radonHurwitzNum (R : Type u) [CommRing R] {r n : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ radonHurwitzNum n) :
    HasSumSqComposition R r n := by
  obtain ⟨A, hA⟩ := exists_int_isHurwitzSystem hn
  have hAR := isHurwitzSystem_map (Int.castRingHom R) hA
  have hrho_pos : 1 ≤ radonHurwitzNum n := by
    unfold radonHurwitzNum
    rw [ite_eq_right (by omega : n ≠ 0)]
    dsimp only
    have hpow := Nat.one_le_two_pow (n := twoValStrip n % 4)
    omega
  have hfull : HasSumSqComposition R (radonHurwitzNum n) n := by
    have heq : radonHurwitzNum n - 1 + 1 = radonHurwitzNum n := by omega
    rw [← heq]
    exact hasSumSqComposition_of_isHurwitzSystem hAR
  obtain ⟨B, hB⟩ := hfull
  refine ⟨fun i => B (Fin.castLE hr i), fun x y => ?_⟩
  let x' : Fin (radonHurwitzNum n) → R := fun j =>
    if h : j.val < r then x ⟨j.val, h⟩ else 0
  have hx1 : (∑ j : Fin (radonHurwitzNum n), x' j ^ 2) = ∑ i : Fin r, x i ^ 2 := by
    rw [sum_castLE_eq_of_zero_outside hr (fun j => x' j ^ 2) fun j hj => by
      simp only [x', dite_eq_right hj, zero_pow (by decide : 2 ≠ 0)]]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [x', Fin.val_castLE, dite_eq_left i.isLt]
  have hx2 : (∑ j : Fin (radonHurwitzNum n), x' j • (B j).mulVec y) =
      ∑ i : Fin r, x i • (B (Fin.castLE hr i)).mulVec y := by
    rw [sum_castLE_eq_of_zero_outside hr (fun j => x' j • (B j).mulVec y) fun j hj => by
      simp only [x', dite_eq_right hj, zero_smul]]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [x', Fin.val_castLE, dite_eq_left i.isLt]
  simpa only [hx1, hx2] using hB x' y

/-! ### 2. Complete Radon–Hurwitz (1922/1923) & Hurwitz (1898) `iff` theorems + char-`2` contrast -/

/-! #### Period-`4` Signed-Form Bott Clock -/

private def signScalar (K : Type u) [Ring K] (b : Bool) : K :=
  if b then 1 else -1

private theorem signScalar_mul_self (K : Type u) [Ring K] (b : Bool) :
    signScalar K b * signScalar K b = 1 := by
  cases b <;> simp only [signScalar, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg, neg_neg]

private theorem signScalar_beq (K : Type u) [Ring K] (b c : Bool) :
    signScalar K (b == c) = signScalar K b * signScalar K c := by
  cases b <;> cases c <;> simp only [signScalar, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
    Bool.true_beq, Bool.false_beq, Bool.not_true, mul_one, one_mul, neg_mul, neg_neg]

private theorem signScalar_not (K : Type u) [Ring K] (b : Bool) :
    signScalar K (!b) = -signScalar K b := by
  cases b <;> simp only [signScalar, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    neg_neg]

private def IsSignedHurwitz (K : Type u) [Field K] (ε δ : Bool) (s n : ℕ) : Prop :=
  ∃ (M : Matrix (Fin n) (Fin n) K) (X : Fin s → Matrix (Fin n) (Fin n) K),
    IsUnit M.det ∧
    M.transpose = signScalar K ε • M ∧
    (∀ i : Fin s, X i * X i = -1 ∧ (X i).transpose * M = signScalar K δ • (M * X i)) ∧
    ∀ i j : Fin s, i ≠ j → X i * X j = -(X j * X i)

private theorem isSignedHurwitz_of_isHurwitzSystem {K : Type u} [Field K] {s n : ℕ}
    {A : Fin s → Matrix (Fin n) (Fin n) K} (hA : IsHurwitzSystem A) :
    IsSignedHurwitz K true false s n := by
  refine ⟨1, A, by rw [Matrix.det_one]; exact isUnit_one, ?_, fun i => ?_, hA.right⟩
  · simp only [Matrix.transpose_one, signScalar, ↓reduceIte, one_smul]
  · refine ⟨(hA.left i).right, ?_⟩
    simp only [(hA.left i).left, Matrix.mul_one, Matrix.one_mul, signScalar, Bool.false_eq_true,
      ↓reduceIte, neg_smul, one_smul]

private theorem even_of_skew_det_unit {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hdet : IsUnit M.det) (hskew : M.transpose = -M) :
    2 ∣ n := by
  by_contra hndvd
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  have h1 : M.det = (-1 : K) ^ n * M.det := by
    calc M.det = M.transpose.det := (Matrix.det_transpose M).symm
      _ = (-M).det := by rw [hskew]
      _ = (-1 : K) ^ n * M.det := by rw [Matrix.det_neg, Fintype.card_fin]
  rw [hodd.neg_one_pow, neg_one_mul] at h1
  have h2det : (2 : K) * M.det = 0 := by
    calc (2 : K) * M.det = M.det + M.det := two_mul M.det
      _ = M.det + -M.det := by nth_rw 2 [h1]
      _ = 0 := add_neg_cancel M.det
  exact hdet.ne_zero ((mul_eq_zero.mp h2det).resolve_left h2)

private theorem two_dvd_of_isSignedHurwitz_false {K : Type u} [Field K] (h2 : (2 : K) ≠ 0)
    {δ : Bool} {s n : ℕ} (h : IsSignedHurwitz K false δ s n) : 2 ∣ n := by
  obtain ⟨M, _, hdet, hMt, _, _⟩ := h
  simp only [signScalar, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul] at hMt
  exact even_of_skew_det_unit h2 hdet hMt

private theorem two_dvd_of_isSignedHurwitz_true_false_succ {K : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) {s n : ℕ} (h : IsSignedHurwitz K true false (s + 1) n) : 2 ∣ n := by
  obtain ⟨M, X, hdet, hMt, hX, _⟩ := h
  simp only [signScalar, ↓reduceIte, one_smul, Bool.false_eq_true, neg_smul] at hMt hX
  have hX0det : IsUnit (X 0).det := by
    have hsq : (X 0).det * (X 0).det = (-1 : K) ^ n := by
      rw [← Matrix.det_mul, (hX 0).left, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one]
    have hu : IsUnit ((-1 : K) ^ n) := (isUnit_one.neg).pow n
    rw [← hsq] at hu
    exact isUnit_of_mul_isUnit_left hu
  have hNdet : IsUnit (M * X 0).det := by
    rw [Matrix.det_mul]
    exact hdet.mul hX0det
  have hNskew : (M * X 0).transpose = -(M * X 0) := by
    rw [Matrix.transpose_mul, hMt, (hX 0).right]
  exact even_of_skew_det_unit h2 hNdet hNskew

private theorem dotProduct_mulVec_left {K : Type u} [CommSemiring K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) :
    dotProduct (A.mulVec u) v = dotProduct u (A.transpose.mulVec v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private theorem bott_descent {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι ^ 2 = -1)
    {ε δ : Bool} {t n : ℕ} (h : IsSignedHurwitz K ε δ (t + 2) n) :
    ∃ m : ℕ, n = 2 * m ∧ IsSignedHurwitz K (ε == δ) (!δ) t m := by
  obtain ⟨M, X, hMdet, hMt, hX, hanti⟩ := h
  set X0 := X 0
  set X1 := X 1
  have h01 : (0 : Fin (t + 2)) ≠ 1 := by
    intro h0; exact zero_ne_one (congrArg Fin.val h0)
  have hX01 : X0 * X1 = -(X1 * X0) := hanti 0 1 h01
  have hX10 : X1 * X0 = -(X0 * X1) := by rw [hX01, neg_neg]
  set E : Matrix (Fin n) (Fin n) K := ι • (X0 * X1)
  have hE2 : E * E = 1 := by
    calc E * E = (ι * ι) • ((X0 * X1) * (X0 * X1)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (-1 : K) • (X0 * ((X1 * X0) * X1)) := by
          rw [← sq, hι, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (-1 : K) • (-( (X0 * X0) * (X1 * X1) )) := by
          rw [hX10, neg_mul, mul_neg, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 1 := by
          rw [(hX 0).left, (hX 1).left, neg_mul, mul_neg, neg_neg, Matrix.one_mul, neg_smul,
            one_smul, neg_neg]
  have hEM : E.transpose * M = -(M * E) := by
    have hX0M : X0.transpose * M = signScalar K δ • (M * X0) := (hX 0).right
    have hX1M : X1.transpose * M = signScalar K δ • (M * X1) := (hX 1).right
    calc E.transpose * M = ι • (X1.transpose * (X0.transpose * M)) := by
          simp only [E, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul,
            Matrix.mul_assoc]
      _ = ι • (signScalar K δ • ((X1.transpose * M) * X0)) := by
          rw [hX0M, Matrix.mul_smul, ← Matrix.mul_assoc]
      _ = ι • ((signScalar K δ * signScalar K δ) • (M * (X1 * X0))) := by
          rw [hX1M, Matrix.smul_mul, Matrix.mul_assoc, smul_smul, smul_smul, smul_smul, mul_assoc]
      _ = -(M * E) := by
          rw [signScalar_mul_self, one_smul, hX10, mul_neg, smul_neg, Matrix.mul_smul]
  have hEX0 : E * X0 = -(X0 * E) := by
    calc E * X0 = ι • (X0 * (X1 * X0)) := by rw [Matrix.smul_mul, Matrix.mul_assoc]
      _ = ι • (X0 * (-(X0 * X1))) := by rw [hX10]
      _ = -(X0 * E) := by rw [mul_neg, smul_neg, Matrix.mul_smul]
  have hEXk : ∀ k : Fin t, E * X k.succ.succ = X k.succ.succ * E := by
    intro k
    have hk0 : (0 : Fin (t + 2)) ≠ k.succ.succ := by
      intro h0; have := congrArg Fin.val h0; simp only [Fin.val_zero, Fin.val_succ] at this; omega
    have hk1 : (1 : Fin (t + 2)) ≠ k.succ.succ := by
      intro h1; have := congrArg Fin.val h1; simp only [Fin.val_one, Fin.val_succ] at this; omega
    have h0k := hanti 0 k.succ.succ hk0
    have h1k := hanti 1 k.succ.succ hk1
    calc E * X k.succ.succ = ι • (X0 * (X1 * X k.succ.succ)) := by
          rw [Matrix.smul_mul, Matrix.mul_assoc]
      _ = ι • (-(X0 * (X k.succ.succ * X1))) := by rw [h1k, mul_neg]
      _ = ι • (-((X0 * X k.succ.succ) * X1)) := by rw [Matrix.mul_assoc]
      _ = ι • ((X k.succ.succ * X0) * X1) := by rw [h0k, neg_mul, neg_neg]
      _ = X k.succ.succ * E := by rw [Matrix.mul_assoc, Matrix.mul_smul]
  let Vpos : Submodule K (Fin n → K) := LinearMap.ker (E - 1).mulVecLin
  let Vneg : Submodule K (Fin n → K) := LinearMap.ker (E + 1).mulVecLin
  have hmem_pos : ∀ v : Fin n → K, v ∈ Vpos ↔ E.mulVec v = v := by
    intro v
    change (E - 1).mulVec v = 0 ↔ E.mulVec v = v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hmem_neg : ∀ v : Fin n → K, v ∈ Vneg ↔ E.mulVec v = -v := by
    intro v
    change (E + 1).mulVec v = 0 ↔ E.mulVec v = -v
    rw [Matrix.add_mulVec, Matrix.one_mulVec, add_eq_zero_iff_eq_neg]
  have hdisj : Vpos ⊓ Vneg = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hp : E.mulVec v = v := (hmem_pos v).mp hv.left
    have hn : E.mulVec v = -v := (hmem_neg v).mp hv.right
    have h2v : (2 : K) • v = 0 := by
      rw [two_smul]
      calc v + v = v + (-v) := by nth_rw 2 [← hp]; rw [hn]
        _ = 0 := add_neg_cancel v
    exact (smul_eq_zero.mp h2v).resolve_left h2
  have hsup : Vpos ⊔ Vneg = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    let vp : Fin n → K := (2 : K)⁻¹ • (v + E.mulVec v)
    let vn : Fin n → K := (2 : K)⁻¹ • (v - E.mulVec v)
    have hvp : vp ∈ Vpos := by
      rw [hmem_pos]
      simp only [vp, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hE2,
        Matrix.one_mulVec, add_comm]
    have hvn : vn ∈ Vneg := by
      rw [hmem_neg]
      simp only [vn, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hE2,
        Matrix.one_mulVec, ← smul_neg, neg_sub]
    have hsum : vp + vn = v := by
      simp only [vp, vn, ← smul_add, add_add_sub_cancel, ← two_smul K v, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    rw [← hsum]
    exact Submodule.add_mem_sup hvp hvn
  have hX0_pos_to_neg : ∀ v : Fin n → K, v ∈ Vpos → X0.mulVec v ∈ Vneg := by
    intro v hv
    rw [hmem_neg, Matrix.mulVec_mulVec, hEX0, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      (hmem_pos v).mp hv]
  have hX0_neg_to_pos : ∀ v : Fin n → K, v ∈ Vneg → X0.mulVec v ∈ Vpos := by
    intro v hv
    rw [hmem_pos, Matrix.mulVec_mulVec, hEX0, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      (hmem_neg v).mp hv, Matrix.mulVec_neg, neg_neg]
  let eX0 : Vpos ≃ₗ[K] Vneg :=
    { toFun := fun v => ⟨X0.mulVec v.val, hX0_pos_to_neg v.val v.property⟩
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add X0 u.val v.val)
      map_smul' := fun c v => Subtype.ext (Matrix.mulVec_smul X0 c v.val)
      invFun := fun v =>
        ⟨-(X0.mulVec v.val), Submodule.neg_mem Vpos (hX0_neg_to_pos v.val v.property)⟩
      left_inv := fun v => Subtype.ext <| by
        change -(X0.mulVec (X0.mulVec v.val)) = v.val
        rw [Matrix.mulVec_mulVec, (hX 0).left, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
      right_inv := fun v => Subtype.ext <| by
        change X0.mulVec (-(X0.mulVec v.val)) = v.val
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, (hX 0).left, Matrix.neg_mulVec,
          Matrix.one_mulVec, neg_neg] }
  set m := Module.finrank K Vpos
  have hdim_neg : Module.finrank K Vneg = m := eX0.finrank_eq.symm
  have hn_eq : n = 2 * m := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Vpos Vneg
    rw [hsup, hdisj, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun, hdim_neg] at hsum
    omega
  refine ⟨m, hn_eq, ?_⟩
  let bPos : Module.Basis (Fin m) K Vpos := Module.finBasisOfFinrankEq K Vpos rfl
  let vPos : Fin m → (Fin n → K) := fun p => (bPos p).val
  let Z0 : Matrix (Fin m) (Fin m) K := Matrix.of fun p q =>
    dotProduct (vPos p) ((M * X0).mulVec (vPos q))
  have hVneg_iso : ∀ y u : Fin n → K, y ∈ Vneg → u ∈ Vneg → dotProduct y (M.mulVec u) = 0 := by
    intro y u hy hu
    have hstep : dotProduct y (M.mulVec u) = -dotProduct y (M.mulVec u) := by
      calc dotProduct y (M.mulVec u)
          = dotProduct (-(E.mulVec y)) (M.mulVec u) := by rw [(hmem_neg y).mp hy, neg_neg]
        _ = -dotProduct (E.mulVec y) (M.mulVec u) := neg_dotProduct _ _
        _ = -dotProduct y ((E.transpose * M).mulVec u) := by
            rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec]
        _ = -dotProduct y ((-(M * E)).mulVec u) := by rw [hEM]
        _ = dotProduct y (M.mulVec (E.mulVec u)) := by
            rw [Matrix.neg_mulVec, dotProduct_neg, neg_neg, ← Matrix.mulVec_mulVec]
        _ = -dotProduct y (M.mulVec u) := by
            rw [(hmem_neg u).mp hu, Matrix.mulVec_neg, dotProduct_neg]
    have h2d : (2 : K) * dotProduct y (M.mulVec u) = 0 := by
      calc (2 : K) * dotProduct y (M.mulVec u)
          = dotProduct y (M.mulVec u) + dotProduct y (M.mulVec u) := two_mul _
        _ = dotProduct y (M.mulVec u) + -dotProduct y (M.mulVec u) := by nth_rw 2 [hstep]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2d).resolve_left h2
  have hZ0_det : IsUnit Z0.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    apply sub_eq_zero.mp
    set c : Fin m → K := u - v
    have hc : Z0.mulVec c = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    let wSub : Vpos := ∑ q : Fin m, c q • bPos q
    let w : Fin n → K := wSub.val
    have hw_eq : w = ∑ q : Fin m, c q • vPos q := by
      change (∑ q : Fin m, c q • bPos q : Vpos).val = _
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, vPos]
    let u : Fin n → K := X0.mulVec w
    have hu_neg : u ∈ Vneg := hX0_pos_to_neg w wSub.property
    have horth_pos : ∀ y : Fin n → K, y ∈ Vpos → dotProduct y (M.mulVec u) = 0 := by
      intro y hy
      have hy_exp : y = ∑ p : Fin m, bPos.repr ⟨y, hy⟩ p • vPos p := by
        have h := congrArg Subtype.val (bPos.sum_repr ⟨y, hy⟩)
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, vPos] using h.symm
      rw [hy_exp, sum_dotProduct]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [smul_dotProduct]
      have hp0 : dotProduct (vPos p) (M.mulVec u) = 0 := by
        have hcp := congrFun hc p
        simp only [Matrix.mulVec, Z0, Matrix.of_apply, Pi.zero_apply] at hcp
        have hcp' : ∑ q : Fin m, dotProduct (vPos p) ((M * X0).mulVec (vPos q)) * c q = 0 := hcp
        have hrew : dotProduct (vPos p) (M.mulVec u) =
            ∑ q : Fin m, dotProduct (vPos p) ((M * X0).mulVec (vPos q)) * c q := by
          simp only [u, hw_eq, Matrix.mulVec_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul,
            dotProduct_sum, dotProduct_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun q _ => mul_comm _ _
        rw [hrew, hcp']
      rw [hp0, smul_zero]
    have horth_all : ∀ y : Fin n → K, dotProduct y (M.mulVec u) = 0 := by
      intro y
      have hmem : y ∈ Vpos ⊔ Vneg := by rw [hsup]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨yp, hyp, yn, hyn, rfl⟩
      rw [add_dotProduct, horth_pos yp hyp, hVneg_iso yn u hyn hu_neg, add_zero]
    have hMu : M.mulVec u = 0 := by
      ext i
      have hi := horth_all (Pi.single i 1)
      simpa only [Pi.zero_apply, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hi
    have hu0 : u = 0 := by
      have hinv := congrArg (fun v => M⁻¹.mulVec v) hMu
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact hinv
    have hw0 : w = 0 := by
      have h1 := congrArg (fun v => X0.mulVec v) hu0
      have hX0sq : X0 * X0 = -1 := (hX 0).left
      simp only [u, Matrix.mulVec_mulVec, hX0sq, Matrix.neg_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero, neg_eq_zero] at h1
      exact h1
    have hwSub0 : wSub = 0 := Subtype.ext hw0
    ext q
    exact Fintype.linearIndependent_iff.mp bPos.linearIndependent c hwSub0 q
  have hMX0t : (M * X0).transpose = signScalar K (ε == δ) • (M * X0) := by
    calc (M * X0).transpose = X0.transpose * M.transpose := Matrix.transpose_mul M X0
      _ = X0.transpose * (signScalar K ε • M) := by rw [hMt]
      _ = signScalar K ε • (X0.transpose * M) := Matrix.mul_smul _ _ _
      _ = signScalar K ε • (signScalar K δ • (M * X0)) := by rw [(hX 0).right]
      _ = signScalar K (ε == δ) • (M * X0) := by rw [smul_smul, signScalar_beq]
  have hZ0t : Z0.transpose = signScalar K (ε == δ) • Z0 := by
    ext p q
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Z0, Matrix.of_apply]
    calc dotProduct (vPos q) ((M * X0).mulVec (vPos p))
        = dotProduct ((M * X0).transpose.mulVec (vPos q)) (vPos p) := by
          rw [dotProduct_mulVec_left, Matrix.transpose_transpose]
      _ = dotProduct (vPos p) ((M * X0).transpose.mulVec (vPos q)) := dotProduct_comm _ _
      _ = signScalar K (ε == δ) * dotProduct (vPos p) ((M * X0).mulVec (vPos q)) := by
          rw [hMX0t, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  let f : Fin t → (Vpos →ₗ[K] Vpos) := fun k =>
    { toFun := fun v => ⟨(X k.succ.succ).mulVec v.val, by
        rw [hmem_pos, Matrix.mulVec_mulVec, hEXk k, ← Matrix.mulVec_mulVec,
          (hmem_pos v.val).mp v.property]⟩
      map_add' := fun u v => Subtype.ext <| by
        change (X k.succ.succ).mulVec (u.val + v.val) =
          (X k.succ.succ).mulVec u.val + (X k.succ.succ).mulVec v.val
        exact Matrix.mulVec_add _ _ _
      map_smul' := fun c v => Subtype.ext <| by
        change (X k.succ.succ).mulVec (c • v.val) = c • (X k.succ.succ).mulVec v.val
        exact Matrix.mulVec_smul _ _ _ }
  let U : Fin t → Matrix (Fin m) (Fin m) K := fun k => LinearMap.toMatrix bPos bPos (f k)
  have hU_apply : ∀ (k : Fin t) (p : Fin m),
      (∑ r : Fin m, U k r p • vPos r) = (X k.succ.succ).mulVec (vPos p) := by
    intro k p
    have hrepr := bPos.sum_repr (f k (bPos p))
    have hval := congrArg Subtype.val hrepr
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, vPos, U,
      LinearMap.toMatrix_apply] at hval ⊢
    exact hval
  refine ⟨Z0, U, hZ0_det, hZ0t, fun k => ⟨?_, ?_⟩, fun k l hkl => ?_⟩
  · have hcomp : (f k).comp (f k) = -LinearMap.id := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change (X k.succ.succ).mulVec ((X k.succ.succ).mulVec v.val) = -v.val
      rw [Matrix.mulVec_mulVec, (hX k.succ.succ).left, Matrix.neg_mulVec, Matrix.one_mulVec]
    calc U k * U k = LinearMap.toMatrix bPos bPos ((f k).comp (f k)) :=
          (LinearMap.toMatrix_comp bPos bPos bPos (f k) (f k)).symm
      _ = LinearMap.toMatrix bPos bPos (-LinearMap.id) := by rw [hcomp]
      _ = -1 := by
        rw [show LinearMap.toMatrix bPos bPos (-LinearMap.id) =
            -(LinearMap.toMatrix bPos bPos LinearMap.id) from
          map_neg (LinearMap.toMatrix bPos bPos : (Vpos →ₗ[K] Vpos) →ₗ[K] Matrix (Fin m) (Fin m) K)
            LinearMap.id, LinearMap.toMatrix_id]
  · ext p q
    have hk0 : k.succ.succ ≠ (0 : Fin (t + 2)) := by
      intro h0; have := congrArg Fin.val h0; simp only [Fin.val_zero, Fin.val_succ] at this; omega
    have hXkM0 : (X k.succ.succ).transpose * (M * X0) =
        signScalar K (!δ) • ((M * X0) * X k.succ.succ) := by
      calc (X k.succ.succ).transpose * (M * X0)
          = ((X k.succ.succ).transpose * M) * X0 := (Matrix.mul_assoc _ _ _).symm
        _ = (signScalar K δ • (M * X k.succ.succ)) * X0 := by rw [(hX k.succ.succ).right]
        _ = signScalar K δ • (M * (X k.succ.succ * X0)) := by
            rw [Matrix.smul_mul, Matrix.mul_assoc]
        _ = signScalar K δ • (M * (-(X0 * X k.succ.succ))) := by rw [hanti _ 0 hk0]
        _ = signScalar K (!δ) • ((M * X0) * X k.succ.succ) := by
            rw [mul_neg, smul_neg, ← neg_smul, ← signScalar_not, Matrix.mul_assoc]
    have hLHS : ((U k).transpose * Z0) p q =
        dotProduct (vPos p) (((X k.succ.succ).transpose * (M * X0)).mulVec (vPos q)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Z0, Matrix.of_apply]
      calc ∑ r : Fin m, U k r p * dotProduct (vPos r) ((M * X0).mulVec (vPos q))
          = dotProduct (∑ r : Fin m, U k r p • vPos r) ((M * X0).mulVec (vPos q)) := by
            rw [sum_dotProduct]
            refine Finset.sum_congr rfl fun r _ => by rw [smul_dotProduct, smul_eq_mul]
        _ = dotProduct ((X k.succ.succ).mulVec (vPos p)) ((M * X0).mulVec (vPos q)) := by
            rw [hU_apply k p]
        _ = dotProduct (vPos p) (((X k.succ.succ).transpose * (M * X0)).mulVec (vPos q)) := by
            rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec]
    have hRHS : (Z0 * U k) p q =
        dotProduct (vPos p) (((M * X0) * X k.succ.succ).mulVec (vPos q)) := by
      simp only [Matrix.mul_apply, Z0, Matrix.of_apply]
      calc ∑ r : Fin m, dotProduct (vPos p) ((M * X0).mulVec (vPos r)) * U k r q
          = dotProduct (vPos p) ((M * X0).mulVec (∑ r : Fin m, U k r q • vPos r)) := by
            rw [Matrix.mulVec_sum, dotProduct_sum]
            refine Finset.sum_congr rfl fun r _ => by
              rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
        _ = dotProduct (vPos p) (((M * X0) * X k.succ.succ).mulVec (vPos q)) := by
            rw [hU_apply k q, Matrix.mulVec_mulVec]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hLHS, hRHS, hXkM0, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  · have hkl' : k.succ.succ ≠ l.succ.succ :=
      fun h => hkl (Fin.succ_injective _ (Fin.succ_injective _ h))
    have hcomp : (f k).comp (f l) = -((f l).comp (f k)) := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change (X k.succ.succ).mulVec ((X l.succ.succ).mulVec v.val) =
        -((X l.succ.succ).mulVec ((X k.succ.succ).mulVec v.val))
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hanti _ _ hkl', Matrix.neg_mulVec]
    calc U k * U l = LinearMap.toMatrix bPos bPos ((f k).comp (f l)) :=
          (LinearMap.toMatrix_comp bPos bPos bPos (f k) (f l)).symm
      _ = LinearMap.toMatrix bPos bPos (-((f l).comp (f k))) := by rw [hcomp]
      _ = -(U l * U k) := by
        rw [show LinearMap.toMatrix bPos bPos (-((f l).comp (f k))) =
            -(LinearMap.toMatrix bPos bPos ((f l).comp (f k))) from
          map_neg (LinearMap.toMatrix bPos bPos : (Vpos →ₗ[K] Vpos) →ₗ[K] Matrix (Fin m) (Fin m) K)
            ((f l).comp (f k)), LinearMap.toMatrix_comp bPos bPos bPos (f l) (f k)]

private theorem two_pow_hurwitzMinExp_dvd_of_signed_with_i {K : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι ^ 2 = -1) :
    ∀ s : ℕ, ∀ {n : ℕ}, 1 ≤ n → IsSignedHurwitz K true false s n →
      2 ^ hurwitzMinExp s ∣ n := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro n hn hSH
    match s with
    | 0 =>
      change 2 ^ 0 ∣ n
      rw [pow_zero]
      exact one_dvd n
    | 1 =>
      change 2 ^ 1 ∣ n
      rw [pow_one]
      exact two_dvd_of_isSignedHurwitz_true_false_succ h2 hSH
    | 2 =>
      obtain ⟨m1, hm1, h1⟩ := bott_descent h2 hι hSH
      obtain ⟨k, hk⟩ := two_dvd_of_isSignedHurwitz_false h2 h1
      change 2 ^ 2 ∣ n
      exact ⟨k, by omega⟩
    | 3 =>
      obtain ⟨m1, hm1, h1⟩ := bott_descent h2 hι hSH
      obtain ⟨k, hk⟩ := two_dvd_of_isSignedHurwitz_false h2 h1
      change 2 ^ 2 ∣ n
      exact ⟨k, by omega⟩
    | 4 =>
      obtain ⟨m1, hm1, h1⟩ := bott_descent h2 hι hSH
      obtain ⟨m2, hm2, h2'⟩ := bott_descent h2 hι h1
      obtain ⟨k, hk⟩ := two_dvd_of_isSignedHurwitz_false h2 h2'
      change 2 ^ 3 ∣ n
      exact ⟨k, by omega⟩
    | 5 =>
      obtain ⟨m1, hm1, h1⟩ := bott_descent h2 hι hSH
      obtain ⟨m2, hm2, h2'⟩ := bott_descent h2 hι h1
      obtain ⟨k, hk⟩ := two_dvd_of_isSignedHurwitz_false h2 h2'
      change 2 ^ 3 ∣ n
      exact ⟨k, by omega⟩
    | 6 =>
      obtain ⟨m1, hm1, h1⟩ := bott_descent h2 hι hSH
      obtain ⟨m2, hm2, h2'⟩ := bott_descent h2 hι h1
      obtain ⟨k, hk⟩ := two_dvd_of_isSignedHurwitz_false h2 h2'
      change 2 ^ 3 ∣ n
      exact ⟨k, by omega⟩
    | 7 =>
      obtain ⟨m1, hm1, h1⟩ := bott_descent h2 hι hSH
      obtain ⟨m2, hm2, h2'⟩ := bott_descent h2 hι h1
      obtain ⟨k, hk⟩ := two_dvd_of_isSignedHurwitz_false h2 h2'
      change 2 ^ 3 ∣ n
      exact ⟨k, by omega⟩
    | t + 8 =>
      obtain ⟨m1, hm1, h1⟩ := bott_descent h2 hι hSH
      obtain ⟨m2, hm2, h2'⟩ := bott_descent h2 hι h1
      obtain ⟨m3, hm3, h3⟩ := bott_descent h2 hι h2'
      obtain ⟨m4, hm4, h4⟩ := bott_descent h2 hι h3
      have hm4_pos : 1 ≤ m4 := by omega
      have hdvd_m4 : 2 ^ hurwitzMinExp t ∣ m4 := ih t (by omega) hm4_pos h4
      have hexp : hurwitzMinExp (t + 8) = hurwitzMinExp t + 4 := by
        unfold hurwitzMinExp
        have hdiv : (t + 8) / 8 = t / 8 + 1 := by omega
        have hmod : (t + 8) % 8 = t % 8 := by omega
        rw [hdiv, hmod]
        ring
      rw [hexp, pow_add]
      obtain ⟨q, hq⟩ := hdvd_m4
      refine ⟨q, ?_⟩
      have hn16 : n = 16 * m4 := by omega
      rw [hn16, hq]
      ring

private theorem two_pow_hurwitzMinExp_dvd_of_isHurwitzSystem {K : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) {s n : ℕ} (hn : 1 ≤ n)
    {A : Fin s → Matrix (Fin n) (Fin n) K} (hA : IsHurwitzSystem A) :
    2 ^ hurwitzMinExp s ∣ n := by
  by_cases hi : ∃ ι : K, ι ^ 2 = -1
  · obtain ⟨ι, hι⟩ := hi
    exact two_pow_hurwitzMinExp_dvd_of_signed_with_i h2 hι s hn
      (isSignedHurwitz_of_isHurwitzSystem hA)
  · have : Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r) :=
      ⟨fun r hr => hi ⟨r, by simpa only [zero_mul, add_zero] using hr⟩⟩
    let Q := QuadraticAlgebra K (-1) 0
    let f : K →+* Q := algebraMap K Q
    have h2Q : (2 : Q) ≠ 0 := by
      intro h0
      exact h2 (f.injective (by rw [map_ofNat, map_zero]; exact h0))
    have hι : (QuadraticAlgebra.omega : Q) ^ 2 = -1 := by
      rw [QuadraticAlgebra.omega_pow_two_eq_add, neg_smul, one_smul, zero_smul, add_zero]
    have hAQ : IsHurwitzSystem (fun i => (A i).map f) := isHurwitzSystem_map f hA
    exact two_pow_hurwitzMinExp_dvd_of_signed_with_i h2Q hι s hn
      (isSignedHurwitz_of_isHurwitzSystem hAQ)

/-- Complete Hurwitz–Radon composition theorem (after Radon 1922 over ℝ and Hurwitz 1923 over ℂ;
Shapiro 2000, Ch. 1) over every field `K` of characteristic `≠ 2` (including fields where `-1` is
a square, such as `ZMod 5`). -/
theorem radon_hurwitz_composition_iff {K : Type u} [Field K] (h2 : (2 : K) ≠ 0)
    {r n : ℕ} (hn : 1 ≤ n) :
    HasSumSqComposition K r n ↔ r ≤ radonHurwitzNum n := by
  constructor
  · intro hcomp
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact Nat.zero_le _
    · obtain ⟨A, hA⟩ := (hasSumSqComposition_iff_isHurwitzSystem h2 hr).mp hcomp
      have hdvd := two_pow_hurwitzMinExp_dvd_of_isHurwitzSystem h2 hn hA
      have hspec := (radonHurwitzNum_spec.right.right.right.right.right.left hn (s := r - 1)).mpr
        hdvd
      omega
  · intro hr
    exact hasSumSqComposition_of_le_radonHurwitzNum K hn hr

/-- Hurwitz's `1, 2, 4, 8` sum-of-squares theorem (`iff`; after Hurwitz 1898 over ℂ, generalized
to every field `K` with `(2 : K) ≠ 0`; Shapiro 2000, Ch. 1). -/
theorem hurwitz_sum_of_squares_iff {K : Type u} [Field K] (h2 : (2 : K) ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    HasSumSqComposition K n n ↔ n ∈ ({1, 2, 4, 8} : Set ℕ) :=
  (radon_hurwitz_composition_iff h2 hn).trans
    (radonHurwitzNum_spec.right.right.right.right.right.right hn)

private theorem sum_sq_eq_sq_sum_of_two_eq_zero {R : Type*} [CommSemiring R] (h2 : (2 : R) = 0)
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  let := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : (f a + ∑ i ∈ s, f i) ^ 2 =
        f a ^ 2 + (2 : R) * (f a * ∑ i ∈ s, f i) + (∑ i ∈ s, f i) ^ 2 := by ring
    rw [hadd, h2, zero_mul, add_zero, ih]

private theorem hasSumSqComposition_of_two_eq_zero {R : Type*} [CommSemiring R]
    (h2 : (2 : R) = 0) (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    HasSumSqComposition R r n := by
  refine ⟨fun _ => Matrix.of fun k _ => if k.val = 0 then 1 else 0, fun x y => ?_⟩
  have hcoord : ∀ k : Fin n,
      (∑ i : Fin r, x i • (Matrix.of (fun k _ : Fin n =>
        if k.val = 0 then (1 : R) else 0)).mulVec y) k =
        if k.val = 0 then (∑ i : Fin r, x i) * (∑ j : Fin n, y j) else 0 := by
    intro k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte, one_mul, Finset.sum_mul]
    · simp only [hk, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
  simp_rw [hcoord]
  rw [← sum_sq_eq_sq_sum_of_two_eq_zero h2, ← sum_sq_eq_sq_sum_of_two_eq_zero h2, ← mul_pow]
  symm
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · rw [ite_eq_left rfl]
  · intro k _ hk
    have hkv : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
    rw [ite_eq_right hkv, zero_pow (by decide : 2 ≠ 0)]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

/-- Characteristic-`2` universal composition contrast (`(∑ x_i)² (∑ y_j)² = ((∑ x_i)(∑ y_j))²`),
`ZMod 2` square composition for all `n ≥ 1`, and exact `(3, 2)` characteristic-`2` detector. -/
theorem hasSumSqComposition_charTwo_and_detector :
    (∀ {R : Type u} [CommSemiring R], (2 : R) = 0 →
      ∀ (r : ℕ) {n : ℕ}, 1 ≤ n → HasSumSqComposition R r n) ∧
    (∀ {n : ℕ}, 1 ≤ n → HasSumSqComposition (ZMod 2) n n) ∧
    (∀ {K : Type u} [Field K], HasSumSqComposition K 3 2 ↔ (2 : K) = 0) := by
  refine ⟨fun {R} _ h2 r {n} hn => hasSumSqComposition_of_two_eq_zero h2 r hn,
    fun {n} hn => hasSumSqComposition_of_two_eq_zero (by decide : (2 : ZMod 2) = 0) n hn,
    fun {K} _ => ?_⟩
  constructor
  · intro hcomp
    by_contra h2
    have hle := (radon_hurwitz_composition_iff h2 (by decide : 1 ≤ 2)).mp hcomp
    have hrho : radonHurwitzNum 2 = 2 := by decide
    omega
  · intro h2
    exact hasSumSqComposition_of_two_eq_zero h2 3 (by decide)

/-! ### 3. A. Pfister's (1965) multiplicative `2 ^ m`-square theorem, Pfister forms, & Stufe -/

/-! #### All-characteristic diagonal-weight Pfister similitude induction -/

/-- Diagonal weight `∏_{r : testBit i r} d_r` of the `m`-fold Pfister form `⟨⟨d_0, …, d_{m-1}⟩⟩`. -/
@[expose] def pfisterWeight {K : Type u} [CommRing K] {m : ℕ}
    (d : Fin m → K) (i : Fin (2 ^ m)) : K :=
  ∏ r : Fin m, if i.val.testBit r.val then d r else 1

/-- Evaluation `∑_{i < 2^m} pfisterWeight d i * x_i²` of the `m`-fold Pfister form. -/
@[expose] def pfisterEval {K : Type u} [CommRing K] {m : ℕ}
    (d : Fin m → K) (x : Fin (2 ^ m) → K) : K :=
  ∑ i : Fin (2 ^ m), pfisterWeight d i * x i ^ 2

private theorem pfisterWeight_split_inl {K : Type u} [CommRing K] {m : ℕ}
    (d : Fin (m + 1) → K) (j : Fin (2 ^ m)) :
    pfisterWeight d
      ((finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two] : 2 ^ m + 2 ^ m = 2 ^ (m + 1))))
        (Sum.inl j)) =
      pfisterWeight (fun r : Fin m => d r.castSucc) j := by
  unfold pfisterWeight
  rw [Fin.prod_univ_castSucc]
  have hval :
      ((finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two] : 2 ^ m + 2 ^ m = 2 ^ (m + 1))))
        (Sum.inl j)).val = j.val := by
    simp only [Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd]
  rw [hval, Fin.val_last, Nat.testBit_lt_two_pow j.isLt]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one, Fin.val_castSucc]

private theorem pfisterWeight_split_inr {K : Type u} [CommRing K] {m : ℕ}
    (d : Fin (m + 1) → K) (j : Fin (2 ^ m)) :
    pfisterWeight d
      ((finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two] : 2 ^ m + 2 ^ m = 2 ^ (m + 1))))
        (Sum.inr j)) =
      d (Fin.last m) * pfisterWeight (fun r : Fin m => d r.castSucc) j := by
  unfold pfisterWeight
  rw [Fin.prod_univ_castSucc]
  have hval :
      ((finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two] : 2 ^ m + 2 ^ m = 2 ^ (m + 1))))
        (Sum.inr j)).val = 2 ^ m + j.val := by
    simp only [Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd]
  rw [hval, Fin.val_last, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow j.isLt,
    Bool.not_false, ite_eq_left rfl, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Fin.val_castSucc, Nat.testBit_two_pow_add_gt r.isLt]

private theorem pfisterEval_split {K : Type u} [CommRing K] {m : ℕ}
    (d : Fin (m + 1) → K) (a : Fin (2 ^ (m + 1)) → K) :
    pfisterEval d a =
      pfisterEval (fun r : Fin m => d r.castSucc)
        (fun j => a ((finSumFinEquiv.trans
          (finCongr (by rw [pow_succ, mul_two] : 2 ^ m + 2 ^ m = 2 ^ (m + 1)))) (Sum.inl j))) +
      d (Fin.last m) *
        pfisterEval (fun r : Fin m => d r.castSucc)
          (fun j => a ((finSumFinEquiv.trans
            (finCongr (by rw [pow_succ, mul_two] : 2 ^ m + 2 ^ m = 2 ^ (m + 1))))
              (Sum.inr j))) := by
  unfold pfisterEval
  rw [← Equiv.sum_comp
      (finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two] : 2 ^ m + 2 ^ m = 2 ^ (m + 1)))),
    Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => by rw [pfisterWeight_split_inl]
  · refine Finset.sum_congr rfl fun j _ => by rw [pfisterWeight_split_inr]; ring

private theorem pfisterWeight_ne_zero {K : Type u} [Field K] {m : ℕ} {d : Fin m → K}
    (hd : ∀ r : Fin m, d r ≠ 0) (i : Fin (2 ^ m)) : pfisterWeight d i ≠ 0 := by
  unfold pfisterWeight
  rw [Finset.prod_ne_zero_iff]
  intro r _
  split_ifs
  · exact hd r
  · exact one_ne_zero

private theorem fin_two_pow_zero_eq_zero (k : Fin (2 ^ 0)) : k = 0 :=
  Fin.ext (by have := k.isLt; norm_num at this; omega)

private theorem fin_two_pow_zero_sum {K : Type u} [CommRing K] (f : Fin (2 ^ 0) → K) :
    ∑ k : Fin (2 ^ 0), f k = f 0 :=
  Finset.sum_eq_single 0 (fun k _ hk => absurd (fin_two_pow_zero_eq_zero k) hk)
    (fun h => absurd (Finset.mem_univ 0) h)

private theorem pfisterWeight_zero {K : Type u} [CommRing K] (d : Fin 0 → K) :
    pfisterWeight d 0 = 1 := by
  unfold pfisterWeight
  exact Fin.prod_univ_zero _

private theorem diagonal_eq_fromBlocks_submatrix {K : Type u} [CommRing K] {m : ℕ}
    (e : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)))
    (f : Fin (2 ^ (m + 1)) → K) (g : Fin (2 ^ m) → K) (s : K)
    (hl : ∀ j : Fin (2 ^ m), f (e (Sum.inl j)) = g j)
    (hr : ∀ j : Fin (2 ^ m), f (e (Sum.inr j)) = s * g j) :
    Matrix.diagonal f =
      (Matrix.fromBlocks (Matrix.diagonal g) 0 0 (s • Matrix.diagonal g)).submatrix
        e.symm e.symm := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
  obtain ⟨si, rfl⟩ := e.surjective i
  obtain ⟨sj, rfl⟩ := e.surjective j
  simp only [Equiv.symm_apply_apply]
  cases si with
  | inl i' =>
    cases sj with
    | inl j' =>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, hl, Equiv.apply_eq_iff_eq,
        Sum.inl.injEq]
    | inr j' =>
      have hne : e (Sum.inl i') ≠ e (Sum.inr j') := fun h => by cases e.injective h
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ite_eq_right hne]
  | inr i' =>
    cases sj with
    | inl j' =>
      have hne : e (Sum.inr i') ≠ e (Sum.inl j') := fun h => by cases e.injective h
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, ite_eq_right hne]
    | inr j' =>
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
        hr, Equiv.apply_eq_iff_eq, Sum.inr.injEq, mul_ite, mul_zero]

private theorem pfister_diag_similitude {K : Type u} [Field K] :
    ∀ (m : ℕ) (d : Fin m → K), (∀ r : Fin m, d r ≠ 0) →
      ∀ (a : Fin (2 ^ m) → K),
        ∃ M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K,
          M.transpose * Matrix.diagonal (pfisterWeight d) * M =
            (pfisterEval d a) • Matrix.diagonal (pfisterWeight d) ∧
          M * Matrix.diagonal (fun i => (pfisterWeight d i)⁻¹) * M.transpose =
            (pfisterEval d a) • Matrix.diagonal (fun i => (pfisterWeight d i)⁻¹) := by
  intro m
  induction m with
  | zero =>
    intro d _ a
    refine ⟨Matrix.of fun _ _ => a 0, ?_, ?_⟩
    · ext i j
      have hi : i = 0 := fin_two_pow_zero_eq_zero i
      have hj : j = 0 := fin_two_pow_zero_eq_zero j
      subst hi; subst hj
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, pfisterEval, fin_two_pow_zero_sum,
        pfisterWeight_zero, ↓reduceIte, mul_one, one_mul, sq]
    · ext i j
      have hi : i = 0 := fin_two_pow_zero_eq_zero i
      have hj : j = 0 := fin_two_pow_zero_eq_zero j
      subst hi; subst hj
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, pfisterEval, fin_two_pow_zero_sum,
        pfisterWeight_zero, ↓reduceIte, inv_one, mul_one, one_mul, sq]
  | succ m ih =>
    intro d hd a
    let d' : Fin m → K := fun r => d r.castSucc
    have hd' : ∀ r : Fin m, d' r ≠ 0 := fun r => hd r.castSucc
    let c : K := d (Fin.last m)
    have hc : c ≠ 0 := hd (Fin.last m)
    let e : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
      finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))
    let a0 : Fin (2 ^ m) → K := fun j => a (e (Sum.inl j))
    let a1 : Fin (2 ^ m) → K := fun j => a (e (Sum.inr j))
    obtain ⟨U, hU1, hU2⟩ := ih d' hd' a0
    obtain ⟨V, hV1, hV2⟩ := ih d' hd' a1
    let α : K := pfisterEval d' a0
    let β : K := pfisterEval d' a1
    let W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K := Matrix.diagonal (pfisterWeight d')
    let Wi : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K :=
      Matrix.diagonal (fun j => (pfisterWeight d' j)⁻¹)
    have hWWi : W * Wi = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · exact mul_inv_cancel₀ (pfisterWeight_ne_zero hd' i)
      · rfl
    have hWiW : Wi * W = 1 := mul_eq_one_comm.mp hWWi
    have hWt : W.transpose = W := Matrix.diagonal_transpose _
    have hWit : Wi.transpose = Wi := Matrix.diagonal_transpose _
    have hWWi_r : ∀ X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K, W * (Wi * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hWWi, Matrix.one_mul]
    have hWiW_r : ∀ X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K, Wi * (W * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hWiW, Matrix.one_mul]
    have hmul_r : ∀ (A B C : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K) (s : K),
        A * B * C = s • B → ∀ X, A * (B * (C * X)) = s • (B * X) := fun A B C s h X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.smul_mul]
    have hU1_r := hmul_r U.transpose W U α hU1
    have hU2_r := hmul_r U Wi U.transpose α hU2
    have hV1_r := hmul_r V.transpose W V β hV1
    have hV2_r := hmul_r V Wi V.transpose β hV2
    let Wbig : Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) K :=
      Matrix.fromBlocks W 0 0 (c • W)
    let Wibig : Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) K :=
      Matrix.fromBlocks Wi 0 0 (c⁻¹ • Wi)
    have hblock : ∃ B : Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) K,
        B.transpose * Wbig * B = (α + c * β) • Wbig ∧
        B * Wibig * B.transpose = (α + c * β) • Wibig := by
      by_cases hα : α ≠ 0
      · let Z : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K := Wi * U.transpose * W
        let Y : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K :=
          -(c * α⁻¹) • (U * Wi * V.transpose * U.transpose * W)
        have hZ_t : Z.transpose = W * U * Wi := by
          simp only [Z, Matrix.transpose_mul, hWt, hWit, Matrix.transpose_transpose,
            Matrix.mul_assoc]
        have hY_t : Y.transpose = -(c * α⁻¹) • (W * U * V * Wi * U.transpose) := by
          simp only [Y, Matrix.transpose_smul, Matrix.transpose_mul, hWt, hWit,
            Matrix.transpose_transpose, Matrix.mul_assoc]
        refine ⟨Matrix.fromBlocks U Y V Z, ?_, ?_⟩
        · have h00 : U.transpose * W * U + V.transpose * (c • W) * V = (α + c * β) • W := by
            rw [hU1, Matrix.mul_smul, Matrix.smul_mul, hV1, smul_smul, add_smul]
          have h01 : U.transpose * W * Y + V.transpose * (c • W) * Z = 0 := by
            have h1 : U.transpose * W * Y = -(c • (V.transpose * (U.transpose * W))) := by
              simp only [Y, Matrix.mul_smul, Matrix.mul_assoc, hU1_r, hWWi_r, smul_smul]
              rw [show -(c * α⁻¹) * α = -c by field_simp, neg_smul]
            have h2 : V.transpose * (c • W) * Z = c • (V.transpose * (U.transpose * W)) := by
              simp only [Z, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hWWi_r]
            rw [h1, h2, neg_add_cancel]
          have h10 : Y.transpose * W * U + Z.transpose * (c • W) * V = 0 := by
            have ht := congrArg Matrix.transpose h01
            simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
              Matrix.transpose_transpose, hWt, Matrix.transpose_zero, Matrix.mul_assoc] at ht
            simpa only [Matrix.mul_assoc] using ht
          have h11 : Y.transpose * W * Y + Z.transpose * (c • W) * Z = (α + c * β) • (c • W) := by
            have h1 : Y.transpose * W * Y = (c * c * β) • W := by
              rw [hY_t]
              simp only [Y, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hU1_r,
                hV2_r, hU2_r, hWWi_r, smul_smul]
              congr 1
              field_simp
            have h2 : Z.transpose * (c • W) * Z = (c * α) • W := by
              rw [hZ_t]
              simp only [Z, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hU2_r,
                hWWi_r, smul_smul]
            rw [h1, h2, ← add_smul, smul_smul]
            congr 1
            ring
          simp only [Wbig, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
            Matrix.fromBlocks_smul, Matrix.mul_zero, add_zero, zero_add,
            smul_zero, h00, h01, h10, h11]
        · have h00 : U * Wi * U.transpose + Y * (c⁻¹ • Wi) * Y.transpose = (α + c * β) • Wi := by
            have h1 : Y * (c⁻¹ • Wi) * Y.transpose = (c * β) • Wi := by
              rw [hY_t]
              simp only [Y, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hWWi_r, hU1_r,
                hV1_r, hWiW_r, smul_smul]
              rw [← Matrix.mul_assoc U Wi, hU2, smul_smul]
              congr 1
              field_simp; ring
            rw [hU2, h1, ← add_smul]
          have h01 : U * Wi * V.transpose + Y * (c⁻¹ • Wi) * Z.transpose = 0 := by
            have h1 : Y * (c⁻¹ • Wi) * Z.transpose = -(U * Wi * V.transpose) := by
              rw [hZ_t]
              simp only [Y, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hU1_r,
                hWWi, Matrix.mul_one, smul_smul]
              rw [show c⁻¹ * -(c * α⁻¹) * α = -1 by field_simp, neg_smul, one_smul]
            rw [h1, add_neg_cancel]
          have h10 : V * Wi * U.transpose + Z * (c⁻¹ • Wi) * Y.transpose = 0 := by
            have ht := congrArg Matrix.transpose h01
            simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
              Matrix.transpose_transpose, hWit, Matrix.transpose_zero, Matrix.mul_assoc] at ht
            simpa only [Matrix.mul_assoc] using ht
          have h11 : V * Wi * V.transpose + Z * (c⁻¹ • Wi) * Z.transpose =
              (α + c * β) • (c⁻¹ • Wi) := by
            have h1 : Z * (c⁻¹ • Wi) * Z.transpose = (c⁻¹ * α) • Wi := by
              rw [hZ_t]
              simp only [Z, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hU1_r,
                hWiW_r, smul_smul]
            rw [hV2, h1, ← add_smul, smul_smul]
            congr 1
            field_simp; ring
          simp only [Wibig, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
            Matrix.fromBlocks_smul, Matrix.mul_zero, add_zero, zero_add,
            smul_zero, h00, h01, h10, h11]
      · have hα0 : α = 0 := Classical.not_not.mp hα
        let Y : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K := c • (Wi * V.transpose * W)
        have hY_t : Y.transpose = c • (W * V * Wi) := by
          simp only [Y, Matrix.transpose_smul, Matrix.transpose_mul, hWt, hWit,
            Matrix.transpose_transpose, Matrix.mul_assoc]
        refine ⟨Matrix.fromBlocks 0 Y V 0, ?_, ?_⟩
        · have h00 : V.transpose * (c • W) * V = (α + c * β) • W := by
            rw [hα0, zero_add, Matrix.mul_smul, Matrix.smul_mul, hV1, smul_smul]
          have h11 : Y.transpose * W * Y = (α + c * β) • (c • W) := by
            rw [hα0, zero_add, hY_t]
            simp only [Y, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hV2_r,
              hWWi_r, smul_smul]
            congr 1
            ring
          simp only [Wbig, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
            Matrix.fromBlocks_smul, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
            add_zero, zero_add, smul_zero, h00, h11]
        · have h00 : Y * (c⁻¹ • Wi) * Y.transpose = (α + c * β) • Wi := by
            rw [hα0, zero_add, hY_t]
            simp only [Y, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hV1_r,
              hWiW_r, smul_smul]
            congr 1
            field_simp
          have h11 : V * Wi * V.transpose = (α + c * β) • (c⁻¹ • Wi) := by
            rw [hα0, zero_add, hV2, smul_smul]
            congr 1
            field_simp
            rfl
          simp only [Wibig, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
            Matrix.fromBlocks_smul, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
            add_zero, zero_add, smul_zero, h00, h11]
    obtain ⟨B, hB1, hB2⟩ := hblock
    let M : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) K := B.submatrix e.symm e.symm
    have hWbig_eq : Matrix.diagonal (pfisterWeight d) = Wbig.submatrix e.symm e.symm :=
      diagonal_eq_fromBlocks_submatrix e (pfisterWeight d) (pfisterWeight d') c
        (fun j => pfisterWeight_split_inl d j) (fun j => pfisterWeight_split_inr d j)
    have hWibig_eq : Matrix.diagonal (fun i => (pfisterWeight d i)⁻¹) =
        Wibig.submatrix e.symm e.symm :=
      diagonal_eq_fromBlocks_submatrix e (fun i => (pfisterWeight d i)⁻¹)
        (fun j => (pfisterWeight d' j)⁻¹) c⁻¹
        (fun j => by rw [pfisterWeight_split_inl])
        (fun j => by rw [pfisterWeight_split_inr, mul_inv_rev, mul_comm])
    have heval : pfisterEval d a = α + c * β := pfisterEval_split d a
    have hsub_conj :
        ∀ P Q R : Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) K,
          P * Q * R = (α + c * β) • Q →
          P.submatrix e.symm e.symm * Q.submatrix e.symm e.symm * R.submatrix e.symm e.symm =
            (α + c * β) • Q.submatrix e.symm e.symm := fun P Q R h => by
      rw [Matrix.submatrix_mul_equiv P Q e.symm e.symm e.symm,
        Matrix.submatrix_mul_equiv (P * Q) R e.symm e.symm e.symm, h]
      rfl
    refine ⟨M, ?_, ?_⟩
    · rw [hWbig_eq, heval]
      exact hsub_conj B.transpose Wbig B hB1
    · rw [hWibig_eq, heval]
      exact hsub_conj B Wibig B.transpose hB2

/-- Pfister's (1965) orthogonal `2 ^ m × 2 ^ m` similitude theorem over every field `K`
(valid in all characteristics, including `char K = 2` and isotropic vectors `a`). -/
theorem pfister_orthogonal_similitude {K : Type u} [Field K] (m : ℕ) (a : Fin (2 ^ m) → K) :
    ∃ M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K,
      M.transpose * M = (∑ i : Fin (2 ^ m), a i ^ 2) • 1 ∧
      M * M.transpose = (∑ i : Fin (2 ^ m), a i ^ 2) • 1 := by
  let d : Fin m → K := fun _ => 1
  obtain ⟨M, hM1, hM2⟩ := pfister_diag_similitude m d (fun _ => one_ne_zero) a
  have hw : ∀ i : Fin (2 ^ m), pfisterWeight d i = 1 := fun i => by
    unfold pfisterWeight
    refine Finset.prod_eq_one fun r _ => ?_
    simp only [d, ite_self]
  have hW : Matrix.diagonal (pfisterWeight d) = (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, hw]
  have hWi : Matrix.diagonal (fun i => (pfisterWeight d i)⁻¹) =
      (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, hw, inv_one]
  have heval : pfisterEval d a = ∑ i : Fin (2 ^ m), a i ^ 2 := by
    unfold pfisterEval
    refine Finset.sum_congr rfl fun i _ => by rw [hw i, one_mul]
  rw [hW, Matrix.mul_one, heval] at hM1
  rw [hWi, Matrix.mul_one, heval] at hM2
  exact ⟨M, hM1, hM2⟩

/-- Pfister's (1965) multiplicative `2 ^ m`-square product closure over every field `K`. -/
theorem pfister_two_pow_sum_sq_mul {K : Type u} [Field K] (m : ℕ)
    (a b : Fin (2 ^ m) → K) :
    ∃ c : Fin (2 ^ m) → K,
      (∑ i : Fin (2 ^ m), a i ^ 2) * (∑ j : Fin (2 ^ m), b j ^ 2) =
        ∑ k : Fin (2 ^ m), c k ^ 2 := by
  obtain ⟨M, hMtM, _⟩ := pfister_orthogonal_similitude m a
  refine ⟨M.mulVec b, ?_⟩
  rw [sum_sq_mulVec_eq_dot, hMtM, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => sq _

/-- Sharp `16`-square separation over every field `K` with `(2 : K) ≠ 0`: products of `16`
squares are always sums of `16` squares (Pfister), a bilinear `(9, 16, 16)` identity holds
(Radon–Hurwitz), yet neither `(10, 16, 16)` nor `(16, 16, 16)` bilinear composition exists. -/
theorem sixteen_squares_rational_not_bilinear {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) :
    (∀ a b : Fin 16 → K, ∃ c : Fin 16 → K,
      (∑ i : Fin 16, a i ^ 2) * (∑ j : Fin 16, b j ^ 2) = ∑ k : Fin 16, c k ^ 2) ∧
    HasSumSqComposition K 9 16 ∧
    ¬ HasSumSqComposition K 10 16 ∧
    ¬ HasSumSqComposition K 16 16 := by
  refine ⟨fun a b => pfister_two_pow_sum_sq_mul 4 a b, ?_, ?_, ?_⟩
  · exact (radon_hurwitz_composition_iff h2 (by decide : 1 ≤ 16)).mpr (by decide)
  · intro h
    have hle := (radon_hurwitz_composition_iff h2 (by decide : 1 ≤ 16)).mp h
    have hrho : radonHurwitzNum 16 = 9 := by decide
    omega
  · intro h
    have hle := (radon_hurwitz_composition_iff h2 (by decide : 1 ≤ 16)).mp h
    have hrho : radonHurwitzNum 16 = 9 := by decide
    omega

private def swapBitsNat (a b x : ℕ) : ℕ :=
  if x.testBit a = x.testBit b then x else (x ^^^ (1 <<< a)) ^^^ (1 <<< b)

private theorem testBit_swapBitsNat (a b x k : ℕ) :
    (swapBitsNat a b x).testBit k =
      if k = a then x.testBit b else if k = b then x.testBit a else x.testBit k := by
  unfold swapBitsNat
  by_cases hab : x.testBit a = x.testBit b
  · rw [ite_eq_left hab]
    by_cases hka : k = a
    · subst k; simp only [↓reduceIte, hab]
    · by_cases hkb : k = b
      · subst k; simp only [ite_eq_right hka, ↓reduceIte, hab]
      · simp only [ite_eq_right hka, ite_eq_right hkb]
  · rw [ite_eq_right hab]
    have hbit1 : ∀ c : ℕ, (decide (k ≥ c) && (1 : ℕ).testBit (k - c)) = decide (k = c) := by
      intro c
      by_cases hkc : k = c
      · subst hkc
        have ht : (1 : ℕ).testBit (k - k) = true :=
          Nat.testBit_one_eq_true_iff_self_eq_zero.mpr (Nat.sub_self k)
        simp only [ge_iff_le, le_refl, decide_true, ht, Bool.and_self]
      · simp only [decide_eq_false hkc]
        by_cases hge : k ≥ c
        · have hf : (1 : ℕ).testBit (k - c) = false :=
            Bool.eq_false_iff.mpr (mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp (by omega))
          simp only [hf, Bool.and_false]
        · simp only [decide_eq_false hge, Bool.false_and]
    simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, hbit1]
    by_cases hka : k = a
    · subst k
      have hne : a ≠ b := fun h => hab (by rw [h])
      simp only [decide_true, decide_eq_false hne, ↓reduceIte]
      cases ha : x.testBit a <;> cases hb : x.testBit b <;>
        simp only [ha, hb, Bool.xor_true, Bool.xor_false] at hab ⊢ <;>
        first | exact absurd trivial hab | rfl
    · by_cases hkb : k = b
      · subst k
        simp only [decide_eq_false hka, decide_true, ite_eq_right hka, ↓reduceIte]
        cases ha : x.testBit a <;> cases hb : x.testBit b <;>
          simp only [ha, hb, Bool.xor_true, Bool.xor_false] at hab ⊢ <;>
          first | exact absurd trivial hab | rfl
      · simp only [decide_eq_false hka, decide_eq_false hkb, ite_eq_right hka, ite_eq_right hkb,
          Bool.xor_false]

private theorem swapBitsNat_lt {m a b x : ℕ} (ha : a < m) (hb : b < m) (hx : x < 2 ^ m) :
    swapBitsNat a b x < 2 ^ m := by
  by_contra hge
  set y := swapBitsNat a b x
  have hle : 2 ^ m ≤ y := by omega
  have hy_pos : y ≠ 0 := by
    have := Nat.two_pow_pos m
    omega
  have hlog : m ≤ Nat.log 2 y := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hy_pos).mpr hle
  set k := Nat.log 2 y
  have hbit : y.testBit k = true := by
    have hpow_le : 2 ^ k ≤ y := Nat.pow_log_le_self 2 hy_pos
    have hpow_lt : y < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) y
    have hdiv : y / 2 ^ k = 1 := by
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have h1 : 1 ≤ y / 2 ^ k :=
        (Nat.le_div_iff_mul_le hpos).mpr (by simpa only [one_mul] using hpow_le)
      have h2 : y / 2 ^ k < 2 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [pow_succ'] at hpow_lt; exact hpow_lt)
      omega
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rfl
  have hka : k ≠ a := by omega
  have hkb : k ≠ b := by omega
  rw [show y.testBit k = (swapBitsNat a b x).testBit k from rfl, testBit_swapBitsNat,
    ite_eq_right hka, ite_eq_right hkb] at hbit
  have hfalse : x.testBit k = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hlog))
  rw [hfalse] at hbit
  exact Bool.false_ne_true hbit

private def swapBitsEquiv {m : ℕ} (a b : Fin m) : Fin (2 ^ m) ≃ Fin (2 ^ m) where
  toFun i := ⟨swapBitsNat a.val b.val i.val, swapBitsNat_lt a.isLt b.isLt i.isLt⟩
  invFun i := ⟨swapBitsNat a.val b.val i.val, swapBitsNat_lt a.isLt b.isLt i.isLt⟩
  left_inv i := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [testBit_swapBitsNat]
    by_cases hka : k = a.val
    · subst k
      by_cases hab : a.val = b.val
      · simp only [hab, ↓reduceIte]
      · simp only [↓reduceIte, ite_eq_right (Ne.symm hab)]
    · by_cases hkb : k = b.val
      · subst k; simp only [ite_eq_right hka, ↓reduceIte]
      · simp only [ite_eq_right hka, ite_eq_right hkb]
  right_inv i := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [testBit_swapBitsNat]
    by_cases hka : k = a.val
    · subst k
      by_cases hab : a.val = b.val
      · simp only [hab, ↓reduceIte]
      · simp only [↓reduceIte, ite_eq_right (Ne.symm hab)]
    · by_cases hkb : k = b.val
      · subst k; simp only [ite_eq_right hka, ↓reduceIte]
      · simp only [ite_eq_right hka, ite_eq_right hkb]

private theorem pfisterWeight_swap {K : Type u} [CommRing K] {m : ℕ}
    (d : Fin m → K) (a b : Fin m) (i : Fin (2 ^ m)) :
    pfisterWeight (d ∘ Equiv.swap a b) i = pfisterWeight d (swapBitsEquiv a b i) := by
  unfold pfisterWeight
  rw [← Equiv.prod_comp (Equiv.swap a b)
    (fun r : Fin m => if (swapBitsEquiv a b i).val.testBit r.val then d r else 1)]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [Function.comp_apply, swapBitsEquiv, Equiv.coe_fn_mk, testBit_swapBitsNat]
  by_cases hra : r = a
  · subst r
    by_cases hab : a = b
    · subst b; simp only [Equiv.swap_self, Equiv.refl_apply, ↓reduceIte]
    · have hne : b.val ≠ a.val := fun h => hab (Fin.ext h.symm)
      simp only [Equiv.swap_apply_left, ite_eq_right hne, ↓reduceIte]
  · by_cases hrb : r = b
    · subst r
      simp only [Equiv.swap_apply_right, ↓reduceIte]
    · have hnea : r.val ≠ a.val := fun h => hra (Fin.ext h)
      have hneb : r.val ≠ b.val := fun h => hrb (Fin.ext h)
      simp only [Equiv.swap_apply_of_ne_of_ne hra hrb, ite_eq_right hnea, ite_eq_right hneb]

private theorem pfisterEval_swap {K : Type u} [CommRing K] {m : ℕ}
    (d : Fin m → K) (a b : Fin m) (x : Fin (2 ^ m) → K) :
    pfisterEval (d ∘ Equiv.swap a b) (x ∘ swapBitsEquiv a b) = pfisterEval d x := by
  unfold pfisterEval
  rw [← Equiv.sum_comp (swapBitsEquiv a b) (fun i => pfisterWeight d i * x i ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pfisterWeight_swap, Function.comp_apply]

private theorem pfisterEval_mul_all {K : Type u} [Field K] :
    ∀ {m : ℕ} (d : Fin m → K) (a b : Fin (2 ^ m) → K),
      ∃ c : Fin (2 ^ m) → K, pfisterEval d a * pfisterEval d b = pfisterEval d c := by
  intro m
  induction m with
  | zero =>
    intro d a b
    refine ⟨fun _ => a 0 * b 0, ?_⟩
    simp only [pfisterEval, fin_two_pow_zero_sum, pfisterWeight_zero, one_mul, mul_pow]
  | succ m ih =>
    intro d a b
    by_cases hne : ∀ r : Fin (m + 1), d r ≠ 0
    · obtain ⟨M, hM, _⟩ := pfister_diag_similitude (m + 1) d hne a
      refine ⟨M.mulVec b, ?_⟩
      have hquad : ∀ x : Fin (2 ^ (m + 1)) → K,
          pfisterEval d x =
            dotProduct x ((Matrix.diagonal (pfisterWeight d)).mulVec x) := by
        intro x
        simp only [pfisterEval, dotProduct, Matrix.mulVec_diagonal, sq]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hquad (M.mulVec b), dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hM, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hquad b]
    · have hex : ∃ r : Fin (m + 1), d r = 0 := by
        by_contra h
        exact hne fun r hr => h ⟨r, hr⟩
      obtain ⟨r0, hr0⟩ := hex
      let d1 : Fin (m + 1) → K := d ∘ Equiv.swap r0 (Fin.last m)
      have hlast0 : d1 (Fin.last m) = 0 := by
        simp only [d1, Function.comp_apply, Equiv.swap_apply_right, hr0]
      let a1 : Fin (2 ^ (m + 1)) → K := a ∘ swapBitsEquiv r0 (Fin.last m)
      let b1 : Fin (2 ^ (m + 1)) → K := b ∘ swapBitsEquiv r0 (Fin.last m)
      let d' : Fin m → K := fun r => d1 r.castSucc
      let e : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
        finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))
      obtain ⟨c', hc'⟩ := ih d'
        (fun j => a1 (e (Sum.inl j)))
        (fun j => b1 (e (Sum.inl j)))
      let c1 : Fin (2 ^ (m + 1)) → K := fun i =>
        match e.symm i with
        | Sum.inl j => c' j
        | Sum.inr _ => 0
      refine ⟨c1 ∘ swapBitsEquiv r0 (Fin.last m), ?_⟩
      have ha_eq : pfisterEval d a = pfisterEval d1 a1 := (pfisterEval_swap d r0 _ a).symm
      have hb_eq : pfisterEval d b = pfisterEval d1 b1 := (pfisterEval_swap d r0 _ b).symm
      have hc_eq :
          pfisterEval d (c1 ∘ swapBitsEquiv r0 (Fin.last m)) = pfisterEval d1 c1 := by
        have hinv :
            (c1 ∘ swapBitsEquiv r0 (Fin.last m)) ∘ swapBitsEquiv r0 (Fin.last m) = c1 := by
          ext i
          exact congrArg c1 ((swapBitsEquiv r0 (Fin.last m)).left_inv i)
        rw [← pfisterEval_swap d r0 (Fin.last m) (c1 ∘ swapBitsEquiv r0 (Fin.last m)), hinv]
      rw [ha_eq, hb_eq, hc_eq, pfisterEval_split d1 a1, pfisterEval_split d1 b1,
        pfisterEval_split d1 c1]
      simp only [hlast0, zero_mul, add_zero]
      have hc1_inl : (fun j => c1 (e (Sum.inl j))) = c' := by
        ext j
        simp only [c1, Equiv.symm_apply_apply]
      rw [hc1_inl]
      exact hc'

/-- Multiplicativity, inverse closure of nonzero values, and isotropic universality of general
`m`-fold Pfister forms `⟨⟨d_0, …, d_{m-1}⟩⟩`. -/
theorem pfister_form_mul_and_universal {K : Type u} [Field K] {m : ℕ} (d : Fin m → K) :
    (∀ a b : Fin (2 ^ m) → K, ∃ c : Fin (2 ^ m) → K,
      pfisterEval d a * pfisterEval d b = pfisterEval d c) ∧
    (∀ a : Fin (2 ^ m) → K, pfisterEval d a ≠ 0 →
      ∃ b : Fin (2 ^ m) → K, pfisterEval d b = (pfisterEval d a)⁻¹) ∧
    ((2 : K) ≠ 0 → (∀ r : Fin m, d r ≠ 0) →
      (∃ x : Fin (2 ^ m) → K, x ≠ 0 ∧ pfisterEval d x = 0) →
      ∀ y : K, ∃ z : Fin (2 ^ m) → K, pfisterEval d z = y) := by
  refine ⟨fun a b => pfisterEval_mul_all d a b, fun a ha => ?_, fun h2 hd ⟨x, hxne, hqx⟩ y => ?_⟩
  · set q := pfisterEval d a
    refine ⟨fun i => q⁻¹ * a i, ?_⟩
    have hpull : pfisterEval d (fun i => q⁻¹ * a i) = q⁻¹ ^ 2 * q := by
      change (∑ i : Fin (2 ^ m), pfisterWeight d i * (q⁻¹ * a i) ^ 2) =
        q⁻¹ ^ 2 * ∑ i : Fin (2 ^ m), pfisterWeight d i * a i ^ 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpull]
    field_simp
  · have hexj : ∃ j : Fin (2 ^ m), x j ≠ 0 := by
      by_contra h
      exact hxne (funext fun j => Classical.not_not.mp fun hj => h ⟨j, hj⟩)
    obtain ⟨j, hxj⟩ := hexj
    set w := pfisterWeight d j
    have hw : w ≠ 0 := pfisterWeight_ne_zero hd j
    set t : K := (y - w) * (2 * w * x j)⁻¹
    let z : Fin (2 ^ m) → K := fun i => t * x i + (Pi.single j (1 : K) : Fin (2 ^ m) → K) i
    refine ⟨z, ?_⟩
    have hsplit : pfisterEval d z =
        w * z j ^ 2 + ∑ i ∈ Finset.univ.erase j, pfisterWeight d i * z i ^ 2 := by
      unfold pfisterEval
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : (∑ i ∈ Finset.univ.erase j, pfisterWeight d i * z i ^ 2) =
        t ^ 2 * ∑ i ∈ Finset.univ.erase j, pfisterWeight d i * x i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).left
      simp only [z, Pi.single_eq_of_ne hij, add_zero]
      ring
    have hsumx : ∑ i ∈ Finset.univ.erase j, pfisterWeight d i * x i ^ 2 = -(w * x j ^ 2) := by
      have h0 : w * x j ^ 2 + ∑ i ∈ Finset.univ.erase j, pfisterWeight d i * x i ^ 2 = 0 :=
        (Finset.add_sum_erase Finset.univ (fun i => pfisterWeight d i * x i ^ 2)
          (Finset.mem_univ j)).trans hqx
      exact eq_neg_of_add_eq_zero_right h0
    rw [hsplit, hrest, hsumx]
    have hzj : z j = t * x j + 1 := by simp only [z, Pi.single_eq_same]
    rw [hzj]
    have h2wx : 2 * w * x j ≠ 0 := mul_ne_zero (mul_ne_zero h2 hw) hxj
    have htw : t * (2 * w * x j) = y - w := by
      simp only [t, inv_mul_cancel_right₀ h2wx]
    calc w * (t * x j + 1) ^ 2 + t ^ 2 * -(w * x j ^ 2)
        = t * (2 * w * x j) + w := by ring
      _ = y := by rw [htw, sub_add_cancel]

/-- Predicate stating that `-1` is a sum of `s` squares in `K`. -/
@[expose] def IsNegOneSumOfSquares (K : Type u) [CommRing K] (s : ℕ) : Prop :=
  ∃ a : Fin s → K, ∑ i : Fin s, a i ^ 2 = -1

/-- A. Pfister's (1965) Stufe (level) theorem: in every field `K`, if `s₀` is the least number of
squares summing to `-1`, then `1 ≤ s₀` and `s₀ = 2 ^ m` for some `m : ℕ`. -/
theorem pfister_stufe_eq_two_pow {K : Type u} [Field K] {s₀ : ℕ}
    (hs : IsNegOneSumOfSquares K s₀)
    (hmin : ∀ t : ℕ, t < s₀ → ¬ IsNegOneSumOfSquares K t) :
    1 ≤ s₀ ∧ ∃ m : ℕ, s₀ = 2 ^ m := by
  have hs_pos : 1 ≤ s₀ := by
    by_contra h0
    have hs0 : s₀ = 0 := by omega
    subst hs0
    obtain ⟨a, ha⟩ := hs
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at ha
    exact zero_ne_one (neg_eq_zero.mp ha.symm).symm
  refine ⟨hs_pos, Nat.log 2 s₀, ?_⟩
  set m := Nat.log 2 s₀
  have hle : 2 ^ m ≤ s₀ := Nat.pow_log_le_self 2 (by omega)
  have hlt : s₀ < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s₀
  by_contra hne
  have hstrict : 2 ^ m < s₀ := by omega
  have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  obtain ⟨a, ha⟩ := hs
  let k := 2 ^ m - 1
  let u : Fin (2 ^ m) → K := fun i =>
    if h : i.val = 0 then 1 else a ⟨i.val - 1, by omega⟩
  let v : Fin (2 ^ m) → K := fun j =>
    if h : k + j.val < s₀ then a ⟨k + j.val, h⟩ else 0
  set X : K := ∑ i : Fin (2 ^ m), u i ^ 2
  set Y : K := ∑ j : Fin (2 ^ m), v j ^ 2
  have hX_eq : X = 1 + ∑ t : Fin k, a ⟨t.val, by omega⟩ ^ 2 := by
    have hk1 : 2 ^ m = k + 1 := by omega
    have hsum : X = u ⟨0, hpow_pos⟩ ^ 2 +
        ∑ i ∈ Finset.univ.erase (⟨0, hpow_pos⟩ : Fin (2 ^ m)), u i ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    rw [hsum]
    have hu0 : u ⟨0, hpow_pos⟩ ^ 2 = 1 := by simp only [u, ↓reduceDIte, one_pow]
    rw [hu0]
    congr 1
    refine Finset.sum_bij (fun i hi => (⟨i.val - 1, by
        have hne0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).left (Fin.ext h)
        have := i.isLt; omega⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h => by
        have h1 : i₁.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi₁).left (Fin.ext h0)
        have h2 : i₂.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi₂).left (Fin.ext h0)
        have hv := congrArg (fun x : Fin k => x.val) h
        dsimp only at hv
        exact Fin.ext (by omega))
      (fun t _ => ⟨⟨t.val + 1, by have ht := t.isLt; omega⟩,
        Finset.mem_erase.mpr ⟨fun h => by
          have hv : t.val + 1 = 0 := congrArg Fin.val h
          omega, Finset.mem_univ _⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun i hi => by
        have hne0 : i.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).left (Fin.ext h0)
        simp only [u, dite_eq_right hne0])
  have hY_eq : Y = ∑ t : Fin (s₀ - k), a ⟨k + t.val, by have ht := t.isLt; omega⟩ ^ 2 := by
    have hfilt : Y =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m) => k + j.val < s₀), v j ^ 2 := by
      change (∑ j : Fin (2 ^ m), v j ^ 2) = _
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (2 ^ m) => k + j.val < s₀)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m) => ¬ k + j.val < s₀),
          v j ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hnot := (Finset.mem_filter.mp hj).right
        simp only [v, dite_eq_right hnot, zero_pow (by decide : 2 ≠ 0)]
      rw [h0, add_zero]
    rw [hfilt]
    refine Finset.sum_bij
      (fun j hj => (⟨j.val, by have := (Finset.mem_filter.mp hj).right; omega⟩ : Fin (s₀ - k)))
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ h => Fin.ext (congrArg (fun x : Fin (s₀ - k) => x.val) h))
      (fun t _ => ⟨⟨t.val, by have ht := t.isLt; rw [pow_succ] at hlt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have ht := t.isLt
          dsimp only
          omega⟩, rfl⟩)
      (fun j hj => by simp only [v, dite_eq_left (Finset.mem_filter.mp hj).right])
  have hsplit_a : (∑ t : Fin k, a ⟨t.val, by have ht := t.isLt; omega⟩ ^ 2) +
      (∑ t : Fin (s₀ - k), a ⟨k + t.val, by have ht := t.isLt; omega⟩ ^ 2) =
      ∑ i : Fin s₀, a i ^ 2 := by
    have hs_eq : k + (s₀ - k) = s₀ := by omega
    rw [← Equiv.sum_comp (finCongr hs_eq), Fin.sum_univ_add]
    rfl
  have hXY : X + Y = 0 := by
    rw [hX_eq, hY_eq, add_assoc, hsplit_a, ha, add_neg_cancel]
  have hXne : X ≠ 0 := by
    intro hX0
    rw [hX_eq] at hX0
    have hsum_neg : (∑ t : Fin k, a ⟨t.val, by omega⟩ ^ 2) = -1 :=
      eq_neg_of_add_eq_zero_right hX0
    exact hmin k (by omega) ⟨fun t => a ⟨t.val, by omega⟩, hsum_neg⟩
  obtain ⟨c, hc⟩ := pfister_two_pow_sum_sq_mul m u v
  have hY_neg : Y = -X := eq_neg_of_add_eq_zero_right hXY
  have hcsum : (∑ j : Fin (2 ^ m), (c j * X⁻¹) ^ 2) = -1 := by
    have hpull : (∑ j : Fin (2 ^ m), (c j * X⁻¹) ^ 2) =
        (∑ j : Fin (2 ^ m), c j ^ 2) * (X⁻¹) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, ← hc]
    change (X * Y) * (X⁻¹) ^ 2 = -1
    rw [hY_neg]
    field_simp
  exact hmin (2 ^ m) hstrict ⟨fun j => c j * X⁻¹, hcsum⟩

/-- Complete finite-field Stufe classification: in every finite field `F`, the minimal `s₀` with
`IsNegOneSumOfSquares F s₀` equals `1` if `ringChar F = 2 ∨ |F| % 4 = 1`, and equals `2` if
`|F| % 4 = 3` (exhausting all finite fields). -/
theorem stufe_finiteField_classification {F : Type u} [Field F] [Fintype F] :
    (ringChar F = 2 ∨ Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3) ∧
    (ringChar F = 2 ∨ Fintype.card F % 4 = 1 →
      IsNegOneSumOfSquares F 1 ∧ ¬ IsNegOneSumOfSquares F 0) ∧
    (Fintype.card F % 4 = 3 →
      IsNegOneSumOfSquares F 2 ∧ ∀ t : ℕ, t < 2 → ¬ IsNegOneSumOfSquares F t) := by
  have hnot0 : ¬ IsNegOneSumOfSquares F 0 := by
    rintro ⟨a, ha⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at ha
    exact zero_ne_one (neg_eq_zero.mp ha.symm).symm
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  have hcases : ringChar F = 2 ∨ Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by
    by_cases h2 : ringChar F = 2
    · exact Or.inl h2
    · have hodd_p : ringChar F % 2 = 1 := Nat.Prime.eq_two_or_odd hp |>.resolve_left h2
      have hodd_q : Fintype.card F % 2 = 1 := by
        rw [hn, Nat.pow_mod, hodd_p, one_pow]
        decide
      omega
  refine ⟨hcases, fun h => ⟨?_, hnot0⟩, fun hmod3 => ⟨?_, ?_⟩⟩
  · rcases h with h2 | hmod1
    · have hchar2 : (2 : F) = 0 := by
        have := ringChar.spec F 2
        rw [h2] at this
        simpa only [Nat.cast_ofNat] using this.mpr dvd_rfl
      refine ⟨fun _ => 1, ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_pow]
      have h11 : (1 : F) + 1 = 0 := by rw [← one_add_one_eq_two] at hchar2; exact hchar2
      exact eq_neg_of_add_eq_zero_left h11
    · let := Classical.decEq F
      have hcardU : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hord : orderOf g = Fintype.card F - 1 := by
        rw [← hcardU, ← Nat.card_eq_fintype_card]
        exact orderOf_eq_card_of_forall_mem_zpowers hg
      have hqge : 5 ≤ Fintype.card F := by
        have hgt : 1 < Fintype.card F := Fintype.one_lt_card
        omega
      let k := (Fintype.card F - 1) / 4
      let x : Fˣ := g ^ k
      have hy_sq : (x ^ 2) ^ 2 = 1 := by
        rw [← pow_mul, ← pow_mul]
        have h4k : k * (2 * 2) = orderOf g := by omega
        rw [h4k, pow_orderOf_eq_one]
      have hy_ne : x ^ 2 ≠ 1 := by
        rw [← pow_mul]
        exact pow_ne_one_of_lt_orderOf (by omega) (by omega)
      have hsq_neg : ((x : F) ^ 2) = -1 := by
        have h1 : ((x : F) ^ 2 - 1) * ((x : F) ^ 2 + 1) = 0 := by
          have h4 : ((x : F) ^ 2) ^ 2 = 1 := by
            have := congrArg (fun u : Fˣ => (u : F)) hy_sq
            simpa only [Units.val_pow_eq_pow_val, Units.val_one] using this
          calc ((x : F) ^ 2 - 1) * ((x : F) ^ 2 + 1) = ((x : F) ^ 2) ^ 2 - 1 := by ring
            _ = 0 := sub_eq_zero.mpr h4
        rcases mul_eq_zero.mp h1 with hsub | hadd
        · exfalso
          apply hy_ne
          apply Units.ext
          simpa only [Units.val_pow_eq_pow_val, Units.val_one] using sub_eq_zero.mp hsub
        · exact eq_neg_of_add_eq_zero_left hadd
      refine ⟨fun _ => (x : F), ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hsq_neg]
  · have : NeZero (ringChar F) := ⟨hp.ne_zero⟩
    have : CharP F (ringChar F) := ringChar.charP F
    obtain ⟨x, y, hxy⟩ := CharP.sq_add_sq F (ringChar F) (-1)
    refine ⟨![(x : F), (y : F)], ?_⟩
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg,
      Int.cast_one] using hxy
  · intro t ht
    have ht01 : t = 0 ∨ t = 1 := by omega
    rcases ht01 with rfl | rfl
    · exact hnot0
    · rintro ⟨a, ha⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at ha
      have ha0 : a 0 ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by decide : 2 ≠ 0)] at ha
        exact zero_ne_one (neg_eq_zero.mp ha.symm).symm
      have hpow1 : (a 0) ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one (a 0) ha0
      have heven : Fintype.card F - 1 = 2 * ((Fintype.card F - 1) / 2) := by omega
      have hodd : Odd ((Fintype.card F - 1) / 2) := Nat.odd_iff.mpr (by omega)
      rw [heven, pow_mul, ha, hodd.neg_one_pow] at hpow1
      have h2_eq : (2 : F) = 0 := by
        have h11 : (1 : F) + 1 = 0 := by
          calc (1 : F) + 1 = 1 + (-1) := by nth_rw 2 [← hpow1]
            _ = 0 := add_neg_cancel 1
        rw [← one_add_one_eq_two]
        exact h11
      have hdvd2 : ringChar F ∣ 2 :=
        (ringChar.spec F 2).mp (by simpa only [Nat.cast_ofNat] using h2_eq)
      have hchar2 : ringChar F = 2 :=
        (Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hp.ne_one
      rw [hchar2] at hn
      have hqeven : Fintype.card F % 2 = 0 := by
        rw [hn]
        exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 n.ne_zero)
      omega

/-- Formally real / linearly ordered field contrast: `-1` is never a sum of squares in any
linearly ordered field, and in particular `¬ ∃ s, IsNegOneSumOfSquares ℚ s`. -/
theorem not_exists_isNegOneSumOfSquares_ordered_and_rat :
    (∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ¬ ∃ s : ℕ, IsNegOneSumOfSquares K s) ∧
    ¬ ∃ s : ℕ, IsNegOneSumOfSquares ℚ s := by
  refine ⟨fun K _ _ _ ⟨s, a, ha⟩ => ?_, fun ⟨s, a, ha⟩ => ?_⟩
  · have hnn : (0 : K) ≤ ∑ i : Fin s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
    rw [ha] at hnn
    exact not_lt_of_ge hnn (neg_lt_zero.mpr zero_lt_one)
  · have hnn : (0 : ℚ) ≤ ∑ i : Fin s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
    rw [ha] at hnn
    exact not_lt_of_ge hnn (neg_lt_zero.mpr zero_lt_one)

/-- The imaginary quadratic field `ℚ(√(-7))` represented explicitly as pairs `(re, im) : ℚ × ℚ`
with `(a + b ω)(c + d ω) = (a c - 7 b d) + (a d + b c) ω` (`ω² = -7`). -/
structure RatSqrtNegSeven where
  /-- Rational part. -/
  re : ℚ
  /-- Coefficient of `√(-7)`. -/
  im : ℚ
  deriving DecidableEq

/-- Field structure on `RatSqrtNegSeven` (`ℚ(√(-7))`),
since `re² + 7 im² > 0` for `(re, im) ≠ 0`. -/
instance instFieldRatSqrtNegSeven : Field RatSqrtNegSeven where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  mul x y := ⟨x.re * y.re - 7 * x.im * y.im, x.re * y.im + x.im * y.re⟩
  inv x :=
    let d := x.re ^ 2 + 7 * x.im ^ 2
    ⟨x.re / d, -x.im / d⟩
  nsmul n x := ⟨(n : ℚ) * x.re, (n : ℚ) * x.im⟩
  zsmul z x := ⟨(z : ℚ) * x.re, (z : ℚ) * x.im⟩
  npow := @npowRec _ ⟨⟨1, 0⟩⟩
    ⟨fun x y => ⟨x.re * y.re - 7 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl
  nsmul_zero x := by
    cases x with
    | mk xr xi =>
      change (⟨((0 : ℕ) : ℚ) * xr, ((0 : ℕ) : ℚ) * xi⟩ : RatSqrtNegSeven) = ⟨0, 0⟩
      congr 1 <;> norm_num
  nsmul_succ n x := by
    cases x with
    | mk xr xi =>
      change (⟨(((n + 1 : ℕ) : ℚ) * xr), (((n + 1 : ℕ) : ℚ) * xi)⟩ : RatSqrtNegSeven) =
        ⟨(n : ℚ) * xr + xr, (n : ℚ) * xi + xi⟩
      congr 1 <;> (push_cast; ring)
  zsmul_zero' x := by
    cases x with
    | mk xr xi =>
      change (⟨((0 : ℤ) : ℚ) * xr, ((0 : ℤ) : ℚ) * xi⟩ : RatSqrtNegSeven) = ⟨0, 0⟩
      congr 1 <;> norm_num
  zsmul_succ' n x := by
    cases x with
    | mk xr xi =>
      change (⟨(((Int.ofNat n.succ : ℤ) : ℚ) * xr), (((Int.ofNat n.succ : ℤ) : ℚ) * xi)⟩ :
          RatSqrtNegSeven) =
        ⟨((Int.ofNat n : ℤ) : ℚ) * xr + xr, ((Int.ofNat n : ℤ) : ℚ) * xi + xi⟩
      congr 1 <;> (simp only [Int.ofNat_eq_natCast, Nat.cast_succ, Int.cast_add, Int.cast_one,
        Int.cast_natCast]; ring)
  zsmul_neg' n x := by
    cases x with
    | mk xr xi =>
      change (⟨(((Int.negSucc n : ℤ) : ℚ) * xr), (((Int.negSucc n : ℤ) : ℚ) * xi)⟩ :
          RatSqrtNegSeven) =
        ⟨-(((Int.ofNat n.succ : ℤ) : ℚ) * xr), -(((Int.ofNat n.succ : ℤ) : ℚ) * xi)⟩
      congr 1 <;> (simp only [Int.cast_negSucc, Int.ofNat_eq_natCast, Int.cast_natCast]; ring)
  add_assoc a b c := by
    cases a; cases b; cases c
    change (⟨_ + _ + _, _ + _ + _⟩ : RatSqrtNegSeven) = ⟨_ + (_ + _), _ + (_ + _)⟩
    congr 1 <;> ring
  zero_add a := by
    cases a
    change (⟨0 + _, 0 + _⟩ : RatSqrtNegSeven) = ⟨_, _⟩
    congr 1 <;> ring
  add_zero a := by
    cases a
    change (⟨_ + 0, _ + 0⟩ : RatSqrtNegSeven) = ⟨_, _⟩
    congr 1 <;> ring
  neg_add_cancel a := by
    cases a
    change (⟨-_ + _, -_ + _⟩ : RatSqrtNegSeven) = ⟨0, 0⟩
    congr 1 <;> ring
  add_comm a b := by
    cases a; cases b
    change (⟨_ + _, _ + _⟩ : RatSqrtNegSeven) = ⟨_ + _, _ + _⟩
    congr 1 <;> ring
  sub_eq_add_neg a b := by
    cases a; cases b
    change (⟨_ - _, _ - _⟩ : RatSqrtNegSeven) = ⟨_ + -_, _ + -_⟩
    congr 1 <;> ring
  mul_assoc a b c := by
    cases a with
    | mk ar ai =>
      cases b with
      | mk br bi =>
        cases c with
        | mk cr ci =>
          change (⟨(ar * br - 7 * ai * bi) * cr - 7 * (ar * bi + ai * br) * ci,
            (ar * br - 7 * ai * bi) * ci + (ar * bi + ai * br) * cr⟩ : RatSqrtNegSeven) =
            ⟨ar * (br * cr - 7 * bi * ci) - 7 * ai * (br * ci + bi * cr),
             ar * (br * ci + bi * cr) + ai * (br * cr - 7 * bi * ci)⟩
          congr 1 <;> ring
  one_mul a := by
    cases a with
    | mk ar ai =>
      change (⟨1 * ar - 7 * 0 * ai, 1 * ai + 0 * ar⟩ : RatSqrtNegSeven) = ⟨ar, ai⟩
      congr 1 <;> ring
  mul_one a := by
    cases a with
    | mk ar ai =>
      change (⟨ar * 1 - 7 * ai * 0, ar * 0 + ai * 1⟩ : RatSqrtNegSeven) = ⟨ar, ai⟩
      congr 1 <;> ring
  left_distrib a b c := by
    cases a with
    | mk ar ai =>
      cases b with
      | mk br bi =>
        cases c with
        | mk cr ci =>
          change (⟨ar * (br + cr) - 7 * ai * (bi + ci),
            ar * (bi + ci) + ai * (br + cr)⟩ : RatSqrtNegSeven) =
            ⟨(ar * br - 7 * ai * bi) + (ar * cr - 7 * ai * ci),
             (ar * bi + ai * br) + (ar * ci + ai * cr)⟩
          congr 1 <;> ring
  right_distrib a b c := by
    cases a with
    | mk ar ai =>
      cases b with
      | mk br bi =>
        cases c with
        | mk cr ci =>
          change (⟨(ar + br) * cr - 7 * (ai + bi) * ci,
            (ar + br) * ci + (ai + bi) * cr⟩ : RatSqrtNegSeven) =
            ⟨(ar * cr - 7 * ai * ci) + (br * cr - 7 * bi * ci),
             (ar * ci + ai * cr) + (br * ci + bi * cr)⟩
          congr 1 <;> ring
  zero_mul a := by
    cases a with
    | mk ar ai =>
      change (⟨0 * ar - 7 * 0 * ai, 0 * ai + 0 * ar⟩ : RatSqrtNegSeven) = ⟨0, 0⟩
      congr 1 <;> ring
  mul_zero a := by
    cases a with
    | mk ar ai =>
      change (⟨ar * 0 - 7 * ai * 0, ar * 0 + ai * 0⟩ : RatSqrtNegSeven) = ⟨0, 0⟩
      congr 1 <;> ring
  mul_comm a b := by
    cases a with
    | mk ar ai =>
      cases b with
      | mk br bi =>
        change (⟨ar * br - 7 * ai * bi, ar * bi + ai * br⟩ : RatSqrtNegSeven) =
          ⟨br * ar - 7 * bi * ai, br * ai + bi * ar⟩
        congr 1 <;> ring
  exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩
  inv_zero := by
    change (⟨(0 : ℚ) / (0 ^ 2 + 7 * 0 ^ 2), -(0 : ℚ) / (0 ^ 2 + 7 * 0 ^ 2)⟩ : RatSqrtNegSeven) =
      ⟨0, 0⟩
    congr 1 <;> norm_num
  mul_inv_cancel a ha := by
    cases a with
    | mk ar ai =>
      have hd : ar ^ 2 + 7 * ai ^ 2 ≠ 0 := by
        intro h0
        have har : 0 ≤ ar ^ 2 := sq_nonneg ar
        have hai : 0 ≤ ai ^ 2 := sq_nonneg ai
        have hr0 : ar = 0 := sq_eq_zero_iff.mp (by linarith)
        have hi0 : ai = 0 := sq_eq_zero_iff.mp (by linarith)
        subst hr0; subst hi0
        exact ha rfl
      change (⟨ar * (ar / (ar ^ 2 + 7 * ai ^ 2)) - 7 * ai * (-ai / (ar ^ 2 + 7 * ai ^ 2)),
        ar * (-ai / (ar ^ 2 + 7 * ai ^ 2)) + ai * (ar / (ar ^ 2 + 7 * ai ^ 2))⟩ :
          RatSqrtNegSeven) = ⟨1, 0⟩
      congr 1
      · field_simp; ring
      · field_simp; ring

private theorem ratSqrtNegSeven_ext {x y : RatSqrtNegSeven} (h1 : x.re = y.re) (h2 : x.im = y.im) :
    x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

/-- Public field-operation laws pinning `instFieldRatSqrtNegSeven` (`ℚ(√(-7))`, `ω² = -7`). -/
theorem ratSqrtNegSeven_field_laws (x y : RatSqrtNegSeven) :
    (0 : RatSqrtNegSeven) = ⟨0, 0⟩ ∧
    (1 : RatSqrtNegSeven) = ⟨1, 0⟩ ∧
    x + y = ⟨x.re + y.re, x.im + y.im⟩ ∧
    x * y = ⟨x.re * y.re - 7 * x.im * y.im, x.re * y.im + x.im * y.re⟩ ∧
    (⟨0, 1⟩ : RatSqrtNegSeven) ^ 2 = -7 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have h7 : (7 : RatSqrtNegSeven) = ⟨7, 0⟩ := by
    have h : (7 : RatSqrtNegSeven) = 1 + 1 + 1 + 1 + 1 + 1 + 1 := by norm_num
    rw [h]
    change (⟨1 + 1 + 1 + 1 + 1 + 1 + 1, 0 + 0 + 0 + 0 + 0 + 0 + 0⟩ : RatSqrtNegSeven) = ⟨7, 0⟩
    congr 1 <;> norm_num
  have hsq : (⟨0, 1⟩ : RatSqrtNegSeven) ^ 2 = ⟨-7, 0⟩ := by
    rw [sq]
    change (⟨0 * 0 - 7 * 1 * 1, 0 * 1 + 1 * 0⟩ : RatSqrtNegSeven) = ⟨-7, 0⟩
    congr 1 <;> norm_num
  rw [hsq, h7]
  apply eq_neg_of_add_eq_zero_left
  change (⟨-7 + 7, 0 + 0⟩ : RatSqrtNegSeven) = ⟨0, 0⟩
  congr 1 <;> norm_num

private theorem hensel_sqrt_neg_seven :
    ∀ k : ℕ, ∃ r : ℤ, (2 ^ (k + 3) : ℤ) ∣ r ^ 2 + 7 ∧ r % 2 = 1 := by
  intro k
  induction k with
  | zero => exact ⟨3, ⟨2, by norm_num⟩, by decide⟩
  | succ k ih =>
    obtain ⟨r, ⟨q, hq⟩, hr_odd⟩ := ih
    by_cases hq_even : q % 2 = 0
    · refine ⟨r, ⟨q / 2, ?_⟩, hr_odd⟩
      have h2q : 2 * (q / 2) = q := by omega
      calc r ^ 2 + 7 = 2 ^ (k + 3) * q := hq
        _ = 2 ^ (k + 3) * (2 * (q / 2)) := by rw [h2q]
        _ = 2 ^ (k + 1 + 3) * (q / 2) := by
          rw [show k + 1 + 3 = (k + 3) + 1 from by omega, pow_succ]
          ring
    · refine ⟨r + 2 ^ (k + 2), ?_, ?_⟩
      · have hq_odd : q % 2 = 1 := by omega
        have hsum_even : (q + r) % 2 = 0 := by omega
        refine ⟨(q + r) / 2 + 2 ^ k, ?_⟩
        have hcalc : (r + 2 ^ (k + 2)) ^ 2 + 7 =
            (r ^ 2 + 7) + 2 ^ (k + 3) * r + 2 ^ (k + 4) * 2 ^ k := by
          have h1 : (2 : ℤ) ^ (k + 2) * 2 = 2 ^ (k + 3) := (pow_succ (2 : ℤ) (k + 2)).symm
          have h2 : (2 : ℤ) ^ (k + 2) * 2 ^ (k + 2) = 2 ^ (k + 4) * 2 ^ k := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
          calc (r + 2 ^ (k + 2)) ^ 2 + 7
              = (r ^ 2 + 7) + ((2 : ℤ) ^ (k + 2) * 2) * r + (2 : ℤ) ^ (k + 2) * 2 ^ (k + 2) := by
                ring
            _ = (r ^ 2 + 7) + 2 ^ (k + 3) * r + 2 ^ (k + 4) * 2 ^ k := by rw [h1, h2]
        rw [hcalc, hq, show k + 1 + 3 = k + 4 from by omega]
        have h2qr : 2 * ((q + r) / 2) = q + r := by omega
        have hp : (2 : ℤ) ^ (k + 4) = 2 ^ (k + 3) * 2 := by rw [pow_succ]
        calc 2 ^ (k + 3) * q + 2 ^ (k + 3) * r + 2 ^ (k + 4) * 2 ^ k
            = 2 ^ (k + 3) * (2 * ((q + r) / 2)) + 2 ^ (k + 4) * 2 ^ k := by rw [h2qr]; ring
          _ = 2 ^ (k + 4) * ((q + r) / 2 + 2 ^ k) := by rw [hp]; ring
      · have hpow_even : (2 ^ (k + 2) : ℤ) % 2 = 0 := by
          rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]
          omega
        omega

private theorem sq_mod_eight (x : ℤ) :
    (x % 2 = 0 → x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4) ∧
    (x % 2 = 1 → x ^ 2 % 8 = 1) := by
  have hdiv : x = 4 * (x / 4) + x % 4 := (Int.mul_ediv_add_emod x 4).symm
  have hge : 0 ≤ x % 4 := Int.emod_nonneg x (by decide)
  have hlt : x % 4 < 4 := Int.emod_lt_of_pos x (by decide)
  have hexp : x ^ 2 = 8 * (2 * (x / 4) ^ 2 + (x / 4) * (x % 4)) + (x % 4) ^ 2 := by
    calc x ^ 2 = (4 * (x / 4) + x % 4) ^ 2 := by rw [← hdiv]
      _ = 8 * (2 * (x / 4) ^ 2 + (x / 4) * (x % 4)) + (x % 4) ^ 2 := by ring
  have hcases : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hcases with h | h | h | h <;>
    (rw [h] at hexp; constructor <;> intro hm <;> omega)

private theorem two_dvd_of_eight_dvd_sum_three_sq {u v w : ℤ}
    (h : (8 : ℤ) ∣ u ^ 2 + v ^ 2 + w ^ 2) :
    (2 : ℤ) ∣ u ∧ (2 : ℤ) ∣ v ∧ (2 : ℤ) ∣ w := by
  have hmod : (u ^ 2 + v ^ 2 + w ^ 2) % 8 = 0 := Int.emod_eq_zero_of_dvd h
  have hu := sq_mod_eight u
  have hv := sq_mod_eight v
  have hw := sq_mod_eight w
  have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
  have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
  have hw2 : w % 2 = 0 ∨ w % 2 = 1 := by omega
  rcases hu2 with hu0 | hu1
  · rcases hv2 with hv0 | hv1
    · rcases hw2 with hw0 | hw1
      · exact ⟨Int.dvd_of_emod_eq_zero hu0, Int.dvd_of_emod_eq_zero hv0,
          Int.dvd_of_emod_eq_zero hw0⟩
      · rcases hu.left hu0 with h1 | h1 <;> rcases hv.left hv0 with h2 | h2 <;>
          have h3 := hw.right hw1 <;> omega
    · rcases hw2 with hw0 | hw1
      · rcases hu.left hu0 with h1 | h1 <;> have h2 := hv.right hv1 <;>
          rcases hw.left hw0 with h3 | h3 <;> omega
      · rcases hu.left hu0 with h1 | h1 <;> have h2 := hv.right hv1 <;>
          have h3 := hw.right hw1 <;> omega
  · rcases hv2 with hv0 | hv1
    · rcases hw2 with hw0 | hw1
      · have h1 := hu.right hu1; rcases hv.left hv0 with h2 | h2 <;>
          rcases hw.left hw0 with h3 | h3 <;> omega
      · have h1 := hu.right hu1; rcases hv.left hv0 with h2 | h2 <;>
          have h3 := hw.right hw1 <;> omega
    · rcases hw2 with hw0 | hw1
      · have h1 := hu.right hu1; have h2 := hv.right hv1; rcases hw.left hw0 with h3 | h3 <;> omega
      · have h1 := hu.right hu1; have h2 := hv.right hv1; have h3 := hw.right hw1; omega

private theorem two_pow_dvd_of_sum_three_sq :
    ∀ (k : ℕ) (u v w : ℤ),
      (2 ^ (2 * k + 3) : ℤ) ∣ u ^ 2 + v ^ 2 + w ^ 2 → (2 ^ (k + 1) : ℤ) ∣ w := by
  intro k
  induction k with
  | zero =>
    intro u v w h
    exact (two_dvd_of_eight_dvd_sum_three_sq h).right.right
  | succ k ih =>
    intro u v w h
    have h8 : (8 : ℤ) ∣ u ^ 2 + v ^ 2 + w ^ 2 :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 3 ≤ 2 * (k + 1) + 3)) h
    obtain ⟨⟨u', rfl⟩, ⟨v', rfl⟩, ⟨w', rfl⟩⟩ := two_dvd_of_eight_dvd_sum_three_sq h8
    have h4 : (2 ^ (2 * k + 3) : ℤ) ∣ u' ^ 2 + v' ^ 2 + w' ^ 2 := by
      have hfactor : (2 * u') ^ 2 + (2 * v') ^ 2 + (2 * w') ^ 2 =
          4 * (u' ^ 2 + v' ^ 2 + w' ^ 2) := by ring
      have hpow : (2 ^ (2 * (k + 1) + 3) : ℤ) = 4 * 2 ^ (2 * k + 3) := by
        rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 from by omega, pow_add]
        ring
      rw [hfactor, hpow] at h
      exact (mul_dvd_mul_iff_left (by decide : (4 : ℤ) ≠ 0)).mp h
    obtain ⟨q, hq⟩ := ih u' v' w' h4
    refine ⟨q, ?_⟩
    rw [hq, pow_succ']
    ring

/-- Concrete Stufe-`4` field realization: `ℚ(√(-7))` has exact Stufe `s₀ = 4 = 2 ^ 2`
(`(ω/7)² + (ω/7)² + (2 ω/7)² + (ω/7)² = -1`, while `-1` is not a sum of `≤ 3` squares). -/
theorem stufe_ratSqrtNegSeven_eq_four :
    IsNegOneSumOfSquares RatSqrtNegSeven 4 ∧
    ∀ t : ℕ, t < 4 → ¬ IsNegOneSumOfSquares RatSqrtNegSeven t := by
  have hadd : ∀ x y : RatSqrtNegSeven, x + y = ⟨x.re + y.re, x.im + y.im⟩ := fun x y =>
    (ratSqrtNegSeven_field_laws x y).right.right.left
  have hmul : ∀ x y : RatSqrtNegSeven,
      x * y = ⟨x.re * y.re - 7 * x.im * y.im, x.re * y.im + x.im * y.re⟩ := fun x y =>
    (ratSqrtNegSeven_field_laws x y).right.right.right.left
  have hneg1 : (-1 : RatSqrtNegSeven) = ⟨-1, 0⟩ := by
    symm
    apply eq_neg_of_add_eq_zero_left
    rw [hadd, (ratSqrtNegSeven_field_laws 0 0).right.left, (ratSqrtNegSeven_field_laws 0 0).left]
    apply ratSqrtNegSeven_ext <;> norm_num
  refine ⟨?_, ?_⟩
  · refine ⟨![⟨0, 1 / 7⟩, ⟨0, 1 / 7⟩, ⟨0, 2 / 7⟩, ⟨0, 1 / 7⟩], ?_⟩
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sq, hmul, hadd, hneg1]
    apply ratSqrtNegSeven_ext <;> norm_num
  · have hno2 : ¬ IsNegOneSumOfSquares RatSqrtNegSeven 2 := by
      rintro ⟨x, hx⟩
      rw [Fin.sum_univ_two] at hx
      let x0 := x 0
      let x1 := x 1
      let dNat : ℕ := x0.re.den * x0.im.den * x1.re.den * x1.im.den
      have hd_pos : 1 ≤ dNat :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos x0.re.den_pos x0.im.den_pos) x1.re.den_pos)
          x1.im.den_pos
      let a : ℤ := x0.re.num * (x0.im.den * x1.re.den * x1.im.den : ℕ)
      let b : ℤ := x0.im.num * (x0.re.den * x1.re.den * x1.im.den : ℕ)
      let c : ℤ := x1.re.num * (x0.re.den * x0.im.den * x1.im.den : ℕ)
      let e : ℤ := x1.im.num * (x0.re.den * x0.im.den * x1.re.den : ℕ)
      let d : ℤ := (dNat : ℤ)
      have hclr : ∀ (q : ℚ) (m : ℕ), q.den * m = dNat →
          ((q.num * (m : ℤ) : ℤ) : ℚ) = q * (d : ℚ) := by
        intro q m hdm
        have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        calc ((q.num * (m : ℤ) : ℤ) : ℚ) = (q.num : ℚ) * (m : ℚ) := by push_cast; rfl
          _ = ((q.num : ℚ) / (q.den : ℚ)) * ((q.den : ℚ) * (m : ℚ)) := by field_simp
          _ = q * ((q.den * m : ℕ) : ℚ) := by rw [Rat.num_div_den]; push_cast; rfl
          _ = q * (d : ℚ) := by rw [hdm]; simp only [d, Int.cast_natCast]
      have ha_q : (a : ℚ) = x0.re * (d : ℚ) := hclr x0.re _ (by ring)
      have hb_q : (b : ℚ) = x0.im * (d : ℚ) := hclr x0.im _ (by ring)
      have hc_q : (c : ℚ) = x1.re * (d : ℚ) := hclr x1.re _ (by ring)
      have he_q : (e : ℚ) = x1.im * (d : ℚ) := hclr x1.im _ (by ring)
      have hre_q : (x0.re * x0.re - 7 * x0.im * x0.im) + (x1.re * x1.re - 7 * x1.im * x1.im) =
          -1 := by
        have h := congrArg RatSqrtNegSeven.re hx
        simpa only [sq, hmul, hadd, hneg1] using h
      have him_q : (x0.re * x0.im + x0.im * x0.re) + (x1.re * x1.im + x1.im * x1.re) = 0 := by
        have h := congrArg RatSqrtNegSeven.im hx
        simpa only [sq, hmul, hadd, hneg1] using h
      have hre_int : a ^ 2 + c ^ 2 - 7 * (b ^ 2 + e ^ 2) + d ^ 2 = 0 := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [ha_q, hb_q, hc_q, he_q]
        calc (x0.re * (d : ℚ)) ^ 2 + (x1.re * (d : ℚ)) ^ 2 -
              7 * ((x0.im * (d : ℚ)) ^ 2 + (x1.im * (d : ℚ)) ^ 2) + (d : ℚ) ^ 2
            = ((x0.re * x0.re - 7 * x0.im * x0.im) + (x1.re * x1.re - 7 * x1.im * x1.im) + 1) *
                (d : ℚ) ^ 2 := by ring
          _ = 0 := by rw [hre_q]; ring
      have him_int : a * b + c * e = 0 := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [ha_q, hb_q, hc_q, he_q]
        have h2d : 2 * ((x0.re * (d : ℚ)) * (x0.im * (d : ℚ)) +
            (x1.re * (d : ℚ)) * (x1.im * (d : ℚ))) = 0 := by
          calc 2 * ((x0.re * (d : ℚ)) * (x0.im * (d : ℚ)) +
                (x1.re * (d : ℚ)) * (x1.im * (d : ℚ)))
              = ((x0.re * x0.im + x0.im * x0.re) + (x1.re * x1.im + x1.im * x1.re)) *
                  (d : ℚ) ^ 2 := by ring
            _ = 0 := by rw [him_q]; ring
        linarith
      have hdvd_all : ∀ k : ℕ, (2 ^ (k + 1) : ℤ) ∣ d := by
        intro k
        obtain ⟨r, ⟨q, hq⟩, _⟩ := hensel_sqrt_neg_seven (2 * k)
        have hsum3 : (2 ^ (2 * k + 3) : ℤ) ∣ (a + b * r) ^ 2 + (c + e * r) ^ 2 + d ^ 2 := by
          refine ⟨(b ^ 2 + e ^ 2) * q, ?_⟩
          calc (a + b * r) ^ 2 + (c + e * r) ^ 2 + d ^ 2
              = (a ^ 2 + c ^ 2 - 7 * (b ^ 2 + e ^ 2) + d ^ 2) + 2 * r * (a * b + c * e) +
                  (b ^ 2 + e ^ 2) * (r ^ 2 + 7) := by ring
            _ = 2 ^ (2 * k + 3) * ((b ^ 2 + e ^ 2) * q) := by
                  rw [hre_int, him_int, hq]; ring
        exact two_pow_dvd_of_sum_three_sq k (a + b * r) (c + e * r) d hsum3
      have hdvd_big := hdvd_all dNat
      have hle_big : (2 ^ (dNat + 1) : ℤ) ≤ d := Int.le_of_dvd (by positivity) hdvd_big
      have hlt_nat : dNat < 2 ^ dNat := Nat.lt_two_pow_self
      have hpow_nat : 2 ^ dNat < 2 ^ (dNat + 1) := by rw [pow_succ]; omega
      have hlt_int : (dNat : ℤ) < (2 ^ (dNat + 1) : ℤ) := by
        exact_mod_cast (lt_trans hlt_nat hpow_nat)
      omega
    intro t ht hts
    have hex : ∃ s : ℕ, IsNegOneSumOfSquares RatSqrtNegSeven s := ⟨t, hts⟩
    let := Classical.decPred (IsNegOneSumOfSquares RatSqrtNegSeven)
    set s0 := Nat.find hex
    have hs0 : IsNegOneSumOfSquares RatSqrtNegSeven s0 := Nat.find_spec hex
    have hs0_min : ∀ u : ℕ, u < s0 → ¬ IsNegOneSumOfSquares RatSqrtNegSeven u :=
      fun u hu => Nat.find_min hex hu
    have hs0_le : s0 ≤ t := Nat.find_min' hex hts
    obtain ⟨hs0_pos, m, hm⟩ := pfister_stufe_eq_two_pow hs0 hs0_min
    have hm_lt : m < 2 := by
      by_contra hge
      have h4 : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hs0_cases : s0 = 1 ∨ s0 = 2 := by
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> omega
    rcases hs0_cases with hs1 | hs2
    · rw [hs1] at hs0
      obtain ⟨a, ha⟩ := hs0
      refine hno2 ⟨![a 0, 0], ?_⟩
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_pow (by decide : 2 ≠ 0), add_zero]
      simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using ha
    · rw [hs2] at hs0
      exact hno2 hs0

end Cslib.Algebra.HurwitzRadonPfister
