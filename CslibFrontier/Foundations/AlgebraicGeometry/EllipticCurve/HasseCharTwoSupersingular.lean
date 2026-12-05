/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.ManinTwist
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Manin's proof of Hasse's bound in characteristic two: supersingular curves

Over a finite field `F` of characteristic two with `q = 2 ^ n` elements, a curve with `j = 0` has
the normal form `Y² + a Y = f(X)` with `f = X³ + b X + c` and `a ≠ 0`. Its Artin–Schreier twist
over `F(T)` is `Y² + a Y = X³ + b X + f(T) - c`; in characteristic two it has the `b`-invariants of
`Y² + a Y = X³ + b X`, so it is a twist with `D = 1` (`WeierstrassCurve.Manin.IsTwist`) and
Manin's height is read on `x` itself. The Frobenius point is `P₀ = (T^q, h)` with
`h = a · tr(f(T) / a²)`, where `tr u = u + u² + ⋯ + u^(2^(n-1))`, and `Q = (T, 0)` has height
`1`. The group law gives `x(P₀ - Q) = N / (T^q - T)²`, and `T - x` divides the reduced
denominator, with exponent `2`, exactly when `tr(f(x) / a²) = 0`, which is when `Y² + a Y = f(x)`
has two solutions (Artin–Schreier). So `d (P₀ - Q) = 2 m + 1` and `#E(F) = 1 + 2 m` for the
number `m` of such `x`, and Manin's discriminant bound gives Hasse's bound; here
`S = 2 m - q` is even, so the exceptional case `S² = 4 q + 1` does not occur.

## Main definitions

* `WeierstrassCurve.Manin.CharTwo.trace`: `tr u = u + u² + ⋯ + u^(2^(n-1))`.
* `WeierstrassCurve.Manin.CharTwo.Supersingular.curve`: the curve `Y² + a Y = X³ + b X + c`.
* `WeierstrassCurve.Manin.CharTwo.Supersingular.twistPoly`,
  `WeierstrassCurve.Manin.CharTwo.Supersingular.twist`: the Artin–Schreier twist over `k[T]` and
  over `k(T)`.
* `WeierstrassCurve.Manin.CharTwo.Supersingular.P₀`,
  `WeierstrassCurve.Manin.CharTwo.Supersingular.Q`: the Frobenius point and the point `(T, 0)`.

## Main results

* `WeierstrassCurve.Manin.CharTwo.Supersingular.isTwist_twist`: the twist has the `b`-invariants
  of `Y² + a Y = X³ + b X`.
* `WeierstrassCurve.Manin.CharTwo.natCard_sq_add_mul_eq`: `y² + a y = v` has two solutions if
  `tr(v / a²) = 0` and none otherwise.
* `WeierstrassCurve.Manin.CharTwo.Supersingular.natCard_point_curve`: `#E(F) = 1 + 2 m`.
* `WeierstrassCurve.Manin.CharTwo.Supersingular.d_P₀_sub_Q`: `d (P₀ - Q) = 2 m + 1`.
* `WeierstrassCurve.hasse_bound_of_isCharTwoJEqZeroNF`: Hasse's bound for the normal form with
  `j = 0`.

## References

* [Ju. I. Manin, *On cubic congruences to a prime modulus*][Manin1956], §2.
* [J. S. Chahal, A. Soomro, J. Top, *A supplement to Manin's proof of the Hasse
  inequality*][ChahalSoomroTop2014], which treats characteristic two.
-/

public section

noncomputable section

open Polynomial

namespace WeierstrassCurve.Manin.CharTwo

/-! ### The trace polynomial -/

section Trace

variable {R : Type*} [CommRing R]

/-- `trace n u = u + u² + u⁴ + ⋯ + u ^ 2 ^ (n - 1)`. On a field with `2 ^ n` elements this is
the trace to `𝔽₂` (`FiniteField.algebraMap_trace_eq_sum_pow`). The power sum is used instead
because the proofs also apply it to polynomials in `F[X]`, where the field trace does not apply. -/
@[expose] def trace (n : ℕ) (u : R) : R := ∑ i ∈ Finset.range n, u ^ 2 ^ i

variable [CharP R 2]

/-- `tr(u)² + tr(u) = u ^ 2 ^ n + u` in characteristic two. -/
lemma trace_sq_add (n : ℕ) (u : R) : trace n u ^ 2 + trace n u = u ^ 2 ^ n + u := by
  induction n with
  | zero =>
    simp only [trace, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one]
    linear_combination (-u) * CharTwo.two_eq_zero (R := R)
  | succ n ih =>
    have hv : (u ^ 2 ^ n) ^ 2 = u ^ 2 ^ (n + 1) := by rw [← pow_mul, pow_succ]
    rw [trace, Finset.sum_range_succ, ← trace, CharTwo.add_sq]
    linear_combination ih + hv + (u ^ 2 ^ n) * CharTwo.two_eq_zero (R := R)

/-- `tr(z² + z) = z ^ 2 ^ n + z` in characteristic two. -/
private lemma trace_sq_add_self (n : ℕ) (z : R) : trace n (z ^ 2 + z) = z ^ 2 ^ n + z := by
  induction n with
  | zero =>
    simp only [trace, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one]
    linear_combination (-z) * CharTwo.two_eq_zero (R := R)
  | succ n ih =>
    rw [trace, Finset.sum_range_succ, ← trace, ih, add_pow_char_pow]
    have h1 : (z ^ 2) ^ 2 ^ n = z ^ 2 ^ (n + 1) := by ring
    rw [h1]
    linear_combination (z ^ 2 ^ n) * CharTwo.two_eq_zero (R := R)

end Trace

/-! ### Solutions of `y² + a y = v` -/

section ArtinSchreier

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {n : ℕ} {a : F}

omit [Fintype F] [CharP F 2] in
private lemma trace_eval (u : F[X]) (x : F) : (trace n u).eval x = trace n (u.eval x) := by
  simp only [trace, eval_finsetSum, eval_pow]

/-- Over `F` the trace takes only the values `0` and `1`. -/
lemma trace_eq_zero_or_one (hq : Fintype.card F = 2 ^ n) (v : F) :
    trace n v = 0 ∨ trace n v = 1 := by
  have h := trace_sq_add n v
  rw [← hq, FiniteField.pow_card] at h
  have h' : trace n v * (trace n v + 1) = 0 := by
    linear_combination h + v * CharTwo.two_eq_zero (R := F)
  rcases mul_eq_zero.1 h' with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linear_combination h1 - CharTwo.two_eq_zero (R := F))

omit [Fintype F] in
/-- `y ↦ y² + a y` identifies exactly `y` and `y + a`. -/
private lemma sq_add_mul_eq_iff (y y' : F) :
    y' ^ 2 + a * y' = y ^ 2 + a * y ↔ y' = y ∨ y' = y + a := by
  constructor
  · intro h
    have h' : (y' - y) * (y' - (y + a)) = 0 := by
      linear_combination h + (y ^ 2 + a * y - a * y' - y * y') * CharTwo.two_eq_zero (R := F)
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact Or.inl (sub_eq_zero.1 h0)
    · exact Or.inr (sub_eq_zero.1 h0)
  · rintro (rfl | rfl)
    · rfl
    · linear_combination (a * y + a ^ 2) * CharTwo.two_eq_zero (R := F)

/-- A value `y² + a y` has trace `0` after division by `a²`. -/
private lemma trace_eq_zero_of_eq (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) (y : F) :
    trace n (a⁻¹ ^ 2 * (y ^ 2 + a * y)) = 0 := by
  have h : a⁻¹ ^ 2 * (y ^ 2 + a * y) = (a⁻¹ * y) ^ 2 + a⁻¹ * y := by field_simp
  rw [h, trace_sq_add_self, ← hq, FiniteField.pow_card, CharTwo.add_self_eq_zero]

omit [Fintype F] [CharP F 2] in
/-- The trace polynomial `tr(X / a²)`, whose roots are the values with trace `0`. -/
private lemma natDegree_tracePoly_le (n : ℕ) (a : F) :
    (trace n (C (a⁻¹ ^ 2) * X)).natDegree ≤ 2 ^ (n - 1) := by
  unfold trace
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ natDegree_pow_le.trans ?_
  have hi : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
  calc 2 ^ i * (C (a⁻¹ ^ 2) * X).natDegree ≤ 2 ^ i * 1 :=
        Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    _ ≤ 2 ^ (n - 1) := by rw [mul_one]; exact Nat.pow_le_pow_right two_pos hi

omit [Fintype F] [CharP F 2] in
private lemma tracePoly_ne_zero (ha : a ≠ 0) (hn : 0 < n) : trace n (C (a⁻¹ ^ 2) * X) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : F[X] ↦ p.coeff 1) h
  simp only [trace, finsetSum_coeff, mul_pow, ← C_pow, coeff_C_mul_X_pow, coeff_zero] at h1
  rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by
      rw [ite_eq_right (by have := Nat.one_lt_two_pow hi; omega)])
    (fun h0 ↦ absurd (Finset.mem_range.2 hn) h0)] at h1
  simp only [pow_zero, pow_one, ite_true] at h1
  exact pow_ne_zero 2 (inv_ne_zero ha) h1

/-- Every value of trace `0` is of the form `y² + a y`. -/
private lemma exists_sq_add_mul_eq (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) {v : F}
    (hv : trace n (a⁻¹ ^ 2 * v) = 0) : ∃ y, y ^ 2 + a * y = v := by
  classical
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := Fintype.one_lt_card (α := F); rw [hq] at this; simp at this
    · exact h
  set φ : F → F := fun y ↦ y ^ 2 + a * y
  set Z : Finset F := Finset.univ.filter fun v ↦ trace n (a⁻¹ ^ 2 * v) = 0
  have hsub : Finset.univ.image φ ⊆ Z := fun w hw ↦ by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, trace_eq_zero_of_eq ha hq y⟩
  -- every fibre of `φ` over its image has two elements
  have hfib : ∀ w ∈ Finset.univ.image φ, (Finset.univ.filter fun y ↦ φ y = w).card = 2 := by
    intro w hw
    obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.1 hw
    have : (Finset.univ.filter fun y ↦ φ y = φ y₀) = {y₀, y₀ + a} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, φ]
      exact sq_add_mul_eq_iff y₀ y
    rw [this, Finset.card_pair (fun h ↦ ha (by linear_combination -h))]
  have himg : 2 * (Finset.univ.image φ).card = Fintype.card F := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image φ Finset.univ,
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  -- the values of trace `0` are roots of a nonzero polynomial of degree `≤ q / 2`
  have hZ : 2 * Z.card ≤ Fintype.card F := by
    set P := trace n (C (a⁻¹ ^ 2) * X)
    have hP := tracePoly_ne_zero ha hn
    have hZP : Z ⊆ P.roots.toFinset := fun w hw ↦ by
      rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def, trace_eval]
      simpa [Z] using hw
    have h1 := (Finset.card_le_card hZP).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' P))
    have h2 : P.natDegree ≤ 2 ^ (n - 1) := natDegree_tracePoly_le n a
    have h3 : 2 * 2 ^ (n - 1) = 2 ^ n := by
      rw [← pow_succ']; congr 1; omega
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hvZ : v ∈ Z := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
  rw [← heq] at hvZ
  obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hvZ
  exact ⟨y, hy⟩

/-- **Artin–Schreier count.** `y² + a y = v` has `2` solutions if `tr(v / a²) = 0`, and none
otherwise. -/
theorem natCard_sq_add_mul_eq [DecidableEq F] (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) (v : F) :
    Nat.card {y : F // y ^ 2 + a * y = v} = if trace n (a⁻¹ ^ 2 * v) = 0 then 2 else 0 := by
  split_ifs with hv
  · obtain ⟨y₀, rfl⟩ := exists_sq_add_mul_eq ha hq hv
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : (Finset.univ.filter fun y ↦ y ^ 2 + a * y = y₀ ^ 2 + a * y₀) = {y₀, y₀ + a} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact sq_add_mul_eq_iff y₀ y
    rw [this, Finset.card_pair (fun h ↦ ha (by linear_combination -h))]
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun ⟨y, hy⟩ ↦ hv (hy ▸ trace_eq_zero_of_eq ha hq y)⟩

end ArtinSchreier

namespace Supersingular

/-! ### The curve, its twist and the point `Q` -/

section General

variable {k : Type*} [Field k]

/-- The cubic `f = X³ + b X + c`. -/
@[expose] def cubic (b c : k) : k[X] := X ^ 3 + C b * X + C c

/-- The curve `Y² + a Y = X³ + b X + c`. -/
@[expose] def curve (a b c : k) : WeierstrassCurve k := ⟨0, 0, a, b, c⟩

/-- The twist `Y² + a Y = X³ + b X + (T³ + b T)` over `k[T]`. -/
@[expose] def twistPoly (a b : k) : WeierstrassCurve k[X] := ⟨0, 0, C a, C b, X ^ 3 + C b * X⟩

/-- The twist over `k(T) = RatFunc k`. -/
@[expose] def twist (a b : k) : WeierstrassCurve (RatFunc k) :=
  (twistPoly a b).map (algebraMap k[X] (RatFunc k))

variable [CharP k 2]

private lemma curve_Δ (a b c : k) : (curve a b c).Δ = a ^ 4 := by
  simp only [Δ, b₂, b₄, b₆, b₈, curve]
  linear_combination (-32 * b ^ 3 - 14 * a ^ 4 - 108 * a ^ 2 * c - 216 * c ^ 2) *
    CharTwo.two_eq_zero (R := k)

private lemma twistPoly_Δ (a b : k) : (twistPoly a b).Δ = C a ^ 4 := by
  simp only [Δ, b₂, b₄, b₆, b₈, twistPoly]
  linear_combination (-32 * C b ^ 3 - 14 * C a ^ 4 - 108 * C a ^ 2 * (X ^ 3 + C b * X) -
    216 * (X ^ 3 + C b * X) ^ 2) * CharTwo.two_eq_zero (R := k[X])

variable {a : k}

/-- A solution over `k[T]` is a nonsingular point of the twist over `k(T)`. -/
private lemma nonsingular_of_equation (ha : a ≠ 0) {b : k} {x y : k[X]}
    (h : (twistPoly a b).toAffine.Equation x y) :
    (twist a b).toAffine.Nonsingular (algebraMap k[X] (RatFunc k) x)
      (algebraMap k[X] (RatFunc k) y) :=
  nonsingular_map_of_equation (by rw [twistPoly_Δ]; exact pow_ne_zero _ (C_ne_zero.2 ha)) h

/-- `Q = (T, 0)` lies on the twist. -/
private lemma equation_Q (a b : k) : (twistPoly a b).toAffine.Equation X 0 := by
  rw [Affine.equation_iff]
  simp only [twistPoly]
  linear_combination (-(X ^ 3 + C b * X)) * CharTwo.two_eq_zero (R := k[X])

/-- The point `Q = (T, 0)` of the twist. -/
def Q (ha : a ≠ 0) (b : k) : (twist a b).toAffine.Point :=
  .some _ _ (nonsingular_of_equation ha (equation_Q a b))

variable (a) in
/-- In characteristic two the twist has the `b`-invariants of `Y² + a Y = X³ + b X`: it is a twist
with `D = 1`. -/
theorem isTwist_twist (b : k) : IsTwist (twist a b) (curve a b 0) 1 where
  ne_zero := one_ne_zero
  b₂_eq := by
    rw [twist, map_b₂, one_mul]
    congr 1
    simp [b₂, twistPoly, curve]
  b₄_eq := by
    rw [twist, map_b₄, one_pow, one_mul]
    congr 1
    simp only [b₄, twistPoly, curve, map_add, map_mul, map_ofNat, map_zero]
  b₆_eq := by
    rw [twist, map_b₆, one_pow, one_mul]
    congr 1
    simp only [b₆, twistPoly, curve, map_add, map_mul, map_pow, map_ofNat, map_zero]
    linear_combination 2 * (X ^ 3 + C b * X) * CharTwo.two_eq_zero (R := k[X])
  b₈_eq := by
    rw [twist, map_b₈, one_pow, one_mul]
    congr 1
    simp [b₈, twistPoly, curve]

private lemma d_Q (ha : a ≠ 0) (b : k) : d 1 (Q ha b) = 1 := by
  rw [Q, d_some_of_x_eq one_ne_zero _ X (by rw [one_mul]), natDegree_X]

end General

/-! ### The Frobenius point `P₀` -/

section Frobenius

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {n : ℕ} {a : F}

/-- `u = f(T) / a²`, whose trace gives the Frobenius point. -/
private def frobU (a b c : F) : F[X] := C (a⁻¹ ^ 2) * cubic b c

/-- `h = a · tr(f(T) / a²)`, the `y`-coordinate of the Frobenius point. -/
private def frobY (n : ℕ) (a b c : F) : F[X] := C a * trace n (frobU a b c)

omit [CharP F 2] in
/-- `f^q = f(T^q)` over `F`. -/
private lemma cubic_pow_card (b c : F) :
    cubic b c ^ Fintype.card F =
      (X ^ Fintype.card F) ^ 3 + C b * X ^ Fintype.card F + C c := by
  rw [← FiniteField.Polynomial.expand_card]
  simp [cubic]

omit [CharP F 2] in
/-- `u ^ q = (f(T^q)) / a²`. -/
private lemma frobU_pow_card (a b c : F) :
    frobU a b c ^ Fintype.card F =
      C (a⁻¹ ^ 2) * ((X ^ Fintype.card F) ^ 3 + C b * X ^ Fintype.card F + C c) := by
  rw [frobU, mul_pow, ← C_pow, FiniteField.pow_card, cubic_pow_card]

omit [Fintype F] [CharP F 2] in
private lemma C_sq_mul_C_inv_sq (ha : a ≠ 0) : C a ^ 2 * C (a⁻¹ ^ 2) = (1 : F[X]) := by
  rw [← C_pow, ← C_mul, ← mul_pow, mul_inv_cancel₀ ha, one_pow, C_1]

/-- `P₀ = (T^q, h)` lies on the twist over `F[T]`. -/
private lemma equation_P₀ (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    (twistPoly a b).toAffine.Equation (X ^ Fintype.card F) (frobY n a b c) := by
  have hu := trace_sq_add n (frobU a b c)
  rw [← hq, frobU_pow_card] at hu
  have hinv := C_sq_mul_C_inv_sq ha
  rw [Affine.equation_iff]
  simp only [twistPoly, frobY, frobU, cubic] at hu ⊢
  linear_combination C a ^ 2 * hu +
    ((X ^ Fintype.card F) ^ 3 + C b * X ^ Fintype.card F + C c + (X ^ 3 + C b * X + C c)) * hinv +
    C c * CharTwo.two_eq_zero (R := F[X])

/-- The Frobenius point `P₀ = (T^q, h)` of the twist. -/
def P₀ (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) : (twist a b).toAffine.Point :=
  .some _ _ (nonsingular_of_equation ha (equation_P₀ b c ha hq))

/-- `d P₀ = q`. -/
private lemma d_P₀ (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    d 1 (P₀ b c ha hq) = Fintype.card F := by
  rw [P₀, d_some_of_x_eq one_ne_zero _ (X ^ Fintype.card F) (by rw [one_mul]), natDegree_X_pow]

/-- The numerator `N = (h + a)² - (T^q + T) (T^q - T)²` of `x(P₀ - Q)` over `(T^q - T)²`. -/
private def numer (n : ℕ) (a b c : F) : F[X] :=
  (frobY n a b c + C a) ^ 2 - (X ^ Fintype.card F + X) * (X ^ Fintype.card F - X) ^ 2

/-! ### The degree of `N` -/

private lemma numer_eq (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    numer n a b c = X ^ (2 * Fintype.card F + 1) + (C b * X ^ Fintype.card F + C c + cubic b c +
      C a ^ 2 * trace n (frobU a b c) + C a ^ 2 + X ^ (Fintype.card F + 2) - X ^ 3) := by
  have hu := trace_sq_add n (frobU a b c)
  rw [← hq, frobU_pow_card] at hu
  have hinv := C_sq_mul_C_inv_sq ha
  simp only [numer, frobY, frobU] at hu ⊢
  linear_combination C a ^ 2 * hu +
    ((X ^ Fintype.card F) ^ 3 + C b * X ^ Fintype.card F + C c + cubic b c) * hinv

omit [Fintype F] [CharP F 2] in
private lemma natDegree_cubic_le (b c : F) : (cubic b c).natDegree ≤ 3 := by
  unfold cubic
  compute_degree!

omit [CharP F 2] in
private lemma natDegree_trace_le (hq : Fintype.card F = 2 ^ n) (a b c : F) :
    (trace n (frobU a b c)).natDegree ≤ 2 * Fintype.card F := by
  unfold trace
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ natDegree_pow_le.trans ?_
  have hi : i + 1 ≤ n := Finset.mem_range.1 hi
  have h1 : (frobU a b c).natDegree ≤ 3 :=
    (natDegree_C_mul_le _ _).trans (natDegree_cubic_le b c)
  have h2 : 2 ^ (i + 1) ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hi
  have h3 : 2 ^ (i + 1) = 2 ^ i * 2 := pow_succ 2 i
  rw [hq]
  calc 2 ^ i * (frobU a b c).natDegree ≤ 2 ^ i * 3 := Nat.mul_le_mul_left _ h1
    _ ≤ 2 * 2 ^ n := by omega

/-- `deg N = 2 q + 1`. -/
private lemma natDegree_numer (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    (numer n a b c).natDegree = 2 * Fintype.card F + 1 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hS := natDegree_trace_le hq a b c
  have hf := natDegree_cubic_le b c
  have hsub {f g : F[X]} {m : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ m) :
      (f - g).natDegree ≤ m := by simpa only [max_self] using natDegree_sub_le_of_le hf hg
  rw [numer_eq b c ha hq, natDegree_add_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
  refine Nat.lt_succ_of_le (hsub (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_) ?_) ?_) ?_)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · rw [natDegree_C]; omega
  · omega
  · exact natDegree_mul_le.trans (by rw [← C_pow, natDegree_C]; omega)
  · rw [← C_pow, natDegree_C]; omega
  · rw [natDegree_X_pow]; omega
  · rw [natDegree_X_pow]; omega

/-! ### Values at the points of `F` -/

omit [Fintype F] [CharP F 2] in
private lemma eval_frobY (b c x : F) :
    (frobY n a b c).eval x = a * trace n (a⁻¹ ^ 2 * (cubic b c).eval x) := by
  simp only [frobY, frobU, eval_mul, eval_C, trace_eval]

omit [CharP F 2] in
private lemma eval_numer (b c x : F) :
    (numer n a b c).eval x = ((frobY n a b c).eval x + a) ^ 2 := by
  simp only [numer, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C,
    FiniteField.pow_card, sub_self]
  ring

/-! ### The height of `P₀ - Q` -/

variable [DecidableEq F]

/-- The trace value `tr(f(x) / a²) ∈ {0, 1}` at `x ∈ F`. -/
private def trAt (n : ℕ) (a b c x : F) : F := trace n (a⁻¹ ^ 2 * (cubic b c).eval x)

/-- The exponent `2` or `0` of `T - x` in the reduced denominator of `N / (T^q - T)²`. -/
private def expo (n : ℕ) (a b c x : F) : ℕ := if trAt n a b c x = 0 then 2 else 0

omit [Fintype F] [CharP F 2] in
private lemma expo_le_two (b c x : F) : expo n a b c x ≤ 2 := by
  unfold expo; split_ifs <;> omega

omit [CharP F 2] in
private lemma sum_expo (b c : F) :
    ∑ x, expo n a b c x = 2 * Nat.card {x : F // trace n (a⁻¹ ^ 2 * (cubic b c).eval x) = 0} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [expo, trAt]

/-- `(T - x)^(2 - expo x)` divides `N`: where `tr = 1`, `T - x` divides `h + a`, so `(T - x)²`
divides `N`. -/
private lemma pow_dvd_numer (b c : F) (hq : Fintype.card F = 2 ^ n) (x : F) :
    (X - C x) ^ (2 - expo n a b c x) ∣ numer n a b c := by
  rcases trace_eq_zero_or_one hq (a⁻¹ ^ 2 * (cubic b c).eval x) with h0 | h1
  · simp only [expo, trAt, h0, ite_true, Nat.sub_self, pow_zero, one_dvd]
  · have hne : trAt n a b c x ≠ 0 := by rw [trAt, h1]; exact one_ne_zero
    simp only [expo, hne, ite_false, Nat.sub_zero]
    have hY : X - C x ∣ frobY n a b c + C a := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_add, eval_C, eval_frobY, h1, mul_one,
        CharTwo.add_self_eq_zero]
    exact dvd_sub (pow_dvd_pow_of_dvd hY 2)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_sub_C_dvd_X_pow_card_sub_X x) 2) _)

omit [CharP F 2] in
/-- Where `tr = 0`, `T - x` does not divide `N`, since `N(x) = a² ≠ 0`. -/
private lemma not_pow_dvd_numer (b c : F) (ha : a ≠ 0) (x : F) (hx : expo n a b c x ≠ 0) :
    ¬ (X - C x) ^ (3 - expo n a b c x) ∣ numer n a b c := by
  have h0 : trAt n a b c x = 0 := by
    by_contra h
    exact hx (by simp only [expo, h, ite_false])
  simp only [expo, h0, ite_true, Nat.reduceSub, pow_one]
  rw [dvd_iff_isRoot, IsRoot.def, eval_numer, eval_frobY]
  rw [trAt] at h0
  rw [h0, mul_zero, zero_add]
  exact pow_ne_zero 2 ha

omit [DecidableEq F] in
open scoped Classical in
/-- Manin's value `d (P₀ - Q) = 2 m + 1`, where `m` counts the `x ∈ F` with `tr(f(x)/a²) = 0`:
the group law gives `x(P₀ - Q) = N / (T^q - T)²`, and `T - x` occurs in the reduced denominator,
squared, exactly for these `x`. -/
theorem d_P₀_sub_Q (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    d 1 (P₀ b c ha hq - Q ha b) =
      2 * Nat.card {x : F // trace n (a⁻¹ ^ 2 * (cubic b c).eval x) = 0} + 1 := by
  have hQ : (X ^ Fintype.card F - X : F[X]) ≠ 0 := X_pow_sub_X_ne_zero Fintype.one_lt_card
  have hQι : algebraMap F[X] (RatFunc F) (X ^ Fintype.card F - X) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 hQ
  have hx : algebraMap F[X] (RatFunc F) (X ^ Fintype.card F) ≠ algebraMap F[X] (RatFunc F) X :=
    fun h ↦ hQ (sub_eq_zero.2 (RatFunc.algebraMap_injective _ h))
  rw [P₀, Q, sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_of_X_ne hx,
    d_some_eq_sum_add_one _ (expo n a b c) (expo_le_two b c) (natDegree_numer b c ha hq)
      (pow_dvd_numer b c hq) (not_pow_dvd_numer b c ha) ?_, sum_expo]
  rw [Affine.slope_of_X_ne hx, map_one, div_one]
  simp only [Affine.addX, Affine.negY, twist, map_a₁, map_a₂, map_a₃, twistPoly, map_zero,
    zero_mul, sub_zero, numer, map_mul, map_pow, map_sub, map_add] at hQι ⊢
  field_simp
  ring

end Frobenius

/-! ### The point count -/

section Count

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {n : ℕ} {a : F}

/-- **Point count** for `Y² + a Y = f(X)`: `1 + 2 m` points, where `m` counts the `x ∈ F` with
`tr(f(x) / a²) = 0`. -/
theorem natCard_point_curve (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) (b c : F) :
    Nat.card (curve a b c).toAffine.Point =
      1 + 2 * Nat.card {x : F // trace n (a⁻¹ ^ 2 * (cubic b c).eval x) = 0} := by
  classical
  rw [(curve a b c).toAffine.natCard_point_eq_one_add_equation
    (by rw [curve_Δ]; exact pow_ne_zero _ ha)]
  congr 1
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun x y ↦
    (curve a b c).toAffine.Equation x y), Nat.card_sigma]
  have hfib (x : F) : Nat.card {y : F // (curve a b c).toAffine.Equation x y} =
      if trace n (a⁻¹ ^ 2 * (cubic b c).eval x) = 0 then 2 else 0 := by
    rw [← natCard_sq_add_mul_eq ha hq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ ?_)
    rw [Affine.equation_iff]
    simp only [curve, cubic, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    constructor <;> intro h <;> linear_combination h
  simp only [hfib]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]

end Count

/-! ### Hasse's bound for `Y² + a Y = X³ + b X + c` -/

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {a : F}

/-- Hasse's bound for `Y² + a Y = X³ + b X + c`. With `d P₀ = q`, `d Q = 1` and
`d (P₀ - Q) = 2 m + 1`, Manin's discriminant bound applies to `S = 2 m - q`, which is even, so
`S² ≠ 4 q + 1`; and the curve has `1 + 2 m` points. -/
private lemma hasse_bound_curve (ha : a ≠ 0) (b c : F) :
    ((Nat.card (curve a b c).toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤
      4 * Fintype.card F := by
  classical
  obtain ⟨n, -, hq⟩ := FiniteField.card F 2
  have hΔ : (curve a b 0).Δ ≠ 0 := by rw [curve_Δ]; exact pow_ne_zero _ ha
  have h := sq_le_of_d_eq_one (isTwist_twist a b) hΔ (P := P₀ b c ha hq) (d_Q ha b)
  rw [d_P₀_sub_Q b c ha hq, d_P₀ b c ha hq] at h
  rw [natCard_point_curve ha hq b c]
  generalize Nat.card {x : F // trace (n : ℕ) (a⁻¹ ^ 2 * (cubic b c).eval x) = 0} = N at h ⊢
  have hq' : (Fintype.card F : ℤ) = 2 * 2 ^ ((n : ℕ) - 1) := by
    rw [hq]; push_cast; rw [← pow_succ']; congr 1; have := n.pos; omega
  have e : ((2 * N + 1 : ℕ) - Fintype.card F - 1 : ℤ) =
      ((1 + 2 * N : ℕ) : ℤ) - (Fintype.card F + 1) := by
    push_cast; ring
  rw [e] at h
  refine h fun h2 ↦ ?_
  -- `S = 2 (N - q / 2)` is even
  have h3 : 4 * ((N : ℤ) - 2 ^ ((n : ℕ) - 1)) ^ 2 = 4 * Fintype.card F + 1 := by
    rw [← h2]; push_cast; rw [hq']; ring
  generalize ((N : ℤ) - 2 ^ ((n : ℕ) - 1)) ^ 2 = A at h3
  omega

end Supersingular

end WeierstrassCurve.Manin.CharTwo

namespace WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

omit [Fintype F] [CharP F 2] in
/-- A curve in the normal form `a₁ = a₂ = 0` is `Y² + a₃ Y = X³ + a₄ X + a₆`. -/
private lemma eq_curve_of_isCharTwoJEqZeroNF (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] :
    W = Manin.CharTwo.Supersingular.curve W.a₃ W.a₄ W.a₆ := by
  ext <;> simp [Manin.CharTwo.Supersingular.curve, a₁_of_isCharTwoJEqZeroNF,
    a₂_of_isCharTwoJEqZeroNF]

/-- **Hasse's bound** for an elliptic curve in the characteristic-two normal form with `j = 0`
over a finite field with `q` elements: `(#E(F) - (q + 1))² ≤ 4 q`. -/
theorem hasse_bound_of_isCharTwoJEqZeroNF (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJEqZeroNF] :
    ((Nat.card W.toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤ 4 * Fintype.card F := by
  have ha : W.a₃ ≠ 0 := by
    have h := W.isUnit_Δ.ne_zero
    rw [Δ_of_isCharTwoJEqZeroNF_of_char_two] at h
    exact fun h0 ↦ h (by rw [h0]; ring)
  rw [eq_curve_of_isCharTwoJEqZeroNF W]
  exact Manin.CharTwo.Supersingular.hasse_bound_curve ha _ _

end WeierstrassCurve
