/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.HasseCharTwoSupersingular

/-!
# Manin's proof of Hasse's bound in characteristic two: ordinary curves

Over a finite field `F` of characteristic two with `q = 2 ^ n` elements, a curve with `j ≠ 0` has
the normal form `Y² + X Y = f(X)` with `f = X³ + a X² + e` and `e ≠ 0`. Its twist over `F(T)` by
the Artin–Schreier extension `s² + T s = f(T)` is `Y² + X Y = X³ + (a + f(T) / T²) X² + e`.
Scaling `(x, y) ↦ (T² x, T³ y)` gives the model `Y² + T X Y = X³ + (T³ + e) X² + e T⁶` over
`F[T]`, whose `b`-invariants are those of `Y² + X Y = X³ + e` times `T²`, `T⁴`, `T⁶`, `T⁸`: it is
a twist with `D = T²` (`WeierstrassCurve.Manin.IsTwist`), and Manin's height is read on `x / T²`.

The Frobenius point is `P₀ = (T^(q+2), T³ h)` with `h² + T^q h = f(T^q) + T^(2q-2) f(T)`, and
`Q = (T³, 0)` has height `1`. The group law gives
`x(P₀ - Q) / T² = T (T^(2q) + T^(q+1) + T^q + h) / (T^q - T)²`. In the reduced denominator `T`
occurs once, and `T - c` for `c ≠ 0` occurs squared exactly when `tr(f(c) / c²) = 0`, which is
when `Y² + c Y = f(c)` has two solutions; over `x = 0` the curve has one point. So
`d (P₀ - Q) = #E(F)`, and Manin's discriminant bound applies to `S = #E(F) - (q + 1)`. Here `S`
is odd and `|S| ≤ q - 1`, which excludes `S² = 4 q + 1`: that would make `q = k (k + 1)` a power
of two, so `q = 2` and `|S| = 3`.

## Main definitions

* `WeierstrassCurve.Manin.CharTwo.Ordinary.curve`: the curve `Y² + X Y = X³ + a X² + e`.
* `WeierstrassCurve.Manin.CharTwo.Ordinary.twistPoly`,
  `WeierstrassCurve.Manin.CharTwo.Ordinary.twist`: the scaled twist over `k[T]` and over `k(T)`.
* `WeierstrassCurve.Manin.CharTwo.Ordinary.P₀`, `WeierstrassCurve.Manin.CharTwo.Ordinary.Q`: the
  Frobenius point and the point `(T³, 0)`.
* `WeierstrassCurve.Manin.CharTwo.Ordinary.expo`: the number of points of the curve over `c`,
  which is the exponent of `T - c` in the reduced denominator of `x(P₀ - Q) / T²`.

## Main results

* `WeierstrassCurve.Manin.CharTwo.Ordinary.isTwist_twist`: the scaled twist is a twist with
  `D = T²`.
* `WeierstrassCurve.Manin.CharTwo.Ordinary.natCard_point_curve`: `#E(F) = 1 + ∑_c expo c`.
* `WeierstrassCurve.Manin.CharTwo.Ordinary.d_P₀_sub_Q`: `d (P₀ - Q) = ∑_c expo c + 1`.
* `WeierstrassCurve.hasse_bound_of_isCharTwoJNeZeroNF`: Hasse's bound for the normal form with
  `j ≠ 0`.

## References

* [J. S. Chahal, A. Soomro, J. Top, *A supplement to Manin's proof of the Hasse
  inequality*][ChahalSoomroTop2014], which treats characteristic two.
-/

public section

noncomputable section

open Polynomial

namespace WeierstrassCurve.Manin.CharTwo.Ordinary

section General

variable {k : Type*} [Field k]

/-- The curve `Y² + X Y = X³ + a X² + e`. -/
@[expose] def curve (a e : k) : WeierstrassCurve k := ⟨1, a, 0, 0, e⟩

/-- The scaled twist `Y² + T X Y = X³ + (T³ + e) X² + e T⁶` over `k[T]`. -/
@[expose] def twistPoly (e : k) : WeierstrassCurve k[X] := ⟨X, X ^ 3 + C e, 0, 0, C e * X ^ 6⟩

/-- The twist over `k(T) = RatFunc k`. -/
@[expose] def twist (e : k) : WeierstrassCurve (RatFunc k) :=
  (twistPoly e).map (algebraMap k[X] (RatFunc k))

variable [CharP k 2]

private lemma curve_Δ (a e : k) : (curve a e).Δ = e := by
  simp only [Δ, b₂, b₄, b₆, b₈, curve]
  linear_combination ((-6) * a * e + (-24) * a ^ 2 * e + (-32) * a ^ 3 * e + (-1) * e +
    (-216) * e ^ 2) * CharTwo.two_eq_zero (R := k)

private lemma twistPoly_Δ (e : k) : (twistPoly e).Δ = C e * X ^ 12 := by
  simp only [Δ, b₂, b₄, b₆, b₈, twistPoly]
  linear_combination ((-32) * X ^ 6 * C e ^ 4 + (-24) * X ^ 8 * C e ^ 3 + (-96) * X ^ 9 * C e ^ 3 +
    (-6) * X ^ 10 * C e ^ 2 + (-48) * X ^ 11 * C e ^ 2 + (-1) * X ^ 12 * C e +
    (-312) * X ^ 12 * C e ^ 2 + (-6) * X ^ 13 * C e + (-24) * X ^ 14 * C e +
    (-32) * X ^ 15 * C e) * CharTwo.two_eq_zero (R := k[X])

variable {e : k}

/-- A solution over `k[T]` is a nonsingular point of the twist over `k(T)`. -/
private lemma nonsingular_of_equation (he : e ≠ 0) {x y : k[X]}
    (h : (twistPoly e).toAffine.Equation x y) :
    (twist e).toAffine.Nonsingular (algebraMap k[X] (RatFunc k) x)
      (algebraMap k[X] (RatFunc k) y) :=
  ((twistPoly e).toAffine.map_nonsingular (RatFunc.algebraMap_injective k) _ _).2
    ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (by
      rw [twistPoly_Δ]; exact mul_ne_zero (C_ne_zero.2 he) (pow_ne_zero _ X_ne_zero))).1 h)

variable (e) in
/-- `Q = (T³, 0)` lies on the twist (it is `(T, 0)` before scaling). -/
private lemma equation_Q : (twistPoly e).toAffine.Equation (X ^ 3) 0 := by
  rw [Affine.equation_iff]
  simp only [twistPoly]
  linear_combination ((-1) * X ^ 6 * C e + (-1) * X ^ 9) * CharTwo.two_eq_zero (R := k[X])

/-- The point `Q = (T³, 0)` of the twist. -/
def Q (he : e ≠ 0) : (twist e).toAffine.Point :=
  .some _ _ (nonsingular_of_equation he (equation_Q e))

variable (e) in
/-- In characteristic two the scaled twist has the `b`-invariants of `Y² + X Y = X³ + e` times
`T²`, `T⁴`, `T⁶` and `T⁸`: it is a twist with `D = T²`. -/
theorem isTwist_twist : IsTwist (twist e) (curve 0 e) (X ^ 2) where
  ne_zero := pow_ne_zero 2 X_ne_zero
  b₂_eq := by
    rw [twist, map_b₂]
    congr 1
    simp only [b₂, twistPoly, curve, one_pow, mul_zero, add_zero, C_1, mul_one]
    linear_combination 2 * (X ^ 3 + C e) * CharTwo.two_eq_zero (R := k[X])
  b₄_eq := by
    rw [twist, map_b₄]
    congr 1
    simp [b₄, twistPoly, curve]
  b₆_eq := by
    rw [twist, map_b₆]
    congr 1
    simp only [b₆, twistPoly, curve, map_add, map_pow, map_mul, map_ofNat, map_zero]
    ring
  b₈_eq := by
    rw [twist, map_b₈]
    congr 1
    simp only [b₈, twistPoly, curve, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero,
      map_one]
    linear_combination 2 * (X ^ 3 + C e) * (C e * X ^ 6) * CharTwo.two_eq_zero (R := k[X])

private lemma d_Q (he : e ≠ 0) : d (X ^ 2) (Q he) = 1 := by
  rw [Q, d_some_of_x_eq (pow_ne_zero 2 X_ne_zero) _ X (congrArg _ (pow_succ X 2)), natDegree_X]

/-! ### The `y`-coordinate of the Frobenius point -/

variable (e) in
/-- The cubic `f = X³ + a X² + e`. -/
@[expose] def cubic (a : k) : k[X] := X ^ 3 + C a * X ^ 2 + C e

variable (e) in
/-- `h₀ = 0`, `h_{m+1} = h_m² + T ^ (2 ^ (m + 1) - 2) f`; for `q = 2 ^ n`, `T³ h_n` is the
`y`-coordinate of the Frobenius point. -/
private def hSeq (a : k) : ℕ → k[X]
  | 0 => 0
  | m + 1 => hSeq a m ^ 2 + X ^ (2 ^ (m + 1) - 2) * cubic e a

variable (e) in
/-- `h_m² + T^(2^m) h_m = f ^ 2 ^ m + T ^ (2 ^ (m + 1) - 2) f` in characteristic two. -/
private lemma hSeq_sq_add (a : k) (m : ℕ) :
    hSeq e a m ^ 2 + X ^ 2 ^ m * hSeq e a m =
      cubic e a ^ 2 ^ m + X ^ (2 ^ (m + 1) - 2) * cubic e a := by
  induction m with
  | zero =>
    rw [show (2 : ℕ) ^ (0 + 1) - 2 = 0 by norm_num]
    simp [hSeq, CharTwo.add_self_eq_zero]
  | succ m ih =>
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have h2 : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by rw [pow_succ, pow_succ]; ring
    have h3 := Nat.one_le_two_pow (n := m)
    have hA : (X : k[X]) ^ (2 ^ (m + 1 + 1) - 2) = (X ^ 2 ^ m) ^ 2 * X ^ (2 ^ (m + 1) - 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hB : (X : k[X]) ^ 2 ^ (m + 1) = (X ^ 2 ^ m) ^ 2 := by rw [← pow_mul, pow_succ]
    have hC : cubic e a ^ 2 ^ (m + 1) = (cubic e a ^ 2 ^ m) ^ 2 := by rw [← pow_mul, pow_succ]
    simp only [hSeq]
    rw [hA, hB, hC]
    linear_combination (hSeq e a m ^ 2 + X ^ 2 ^ m * hSeq e a m + cubic e a ^ 2 ^ m +
        X ^ (2 ^ (m + 1) - 2) * cubic e a) * ih +
      ((-1) * X ^ 2 ^ m * hSeq e a m ^ 3 +
        X ^ (2 ^ (m + 1) - 2) * cubic e a ^ 2 ^ m * cubic e a +
        X ^ (2 ^ (m + 1) - 2) * cubic e a * hSeq e a m ^ 2 +
        (X ^ (2 ^ (m + 1) - 2)) ^ 2 * cubic e a ^ 2) * CharTwo.two_eq_zero (R := k[X])

end General

/-! ### The Frobenius point `P₀` -/

section Frobenius

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {n : ℕ} {e : F}

omit [CharP F 2] in
/-- `f^q = f(T^q)` over `F`. -/
private lemma cubic_pow_card (a e : F) :
    cubic e a ^ Fintype.card F =
      (X ^ Fintype.card F) ^ 3 + C a * (X ^ Fintype.card F) ^ 2 + C e := by
  rw [← FiniteField.Polynomial.expand_card]
  simp [cubic]

/-- The key identity `h² + T^q h = f(T^q) + T^(2q - 2) f` for `h = h_n`, `q = 2 ^ n`. -/
private lemma hSeq_core (a e : F) (hq : Fintype.card F = 2 ^ n) :
    hSeq e a n ^ 2 + X ^ Fintype.card F * hSeq e a n =
      (X ^ Fintype.card F) ^ 3 + C a * (X ^ Fintype.card F) ^ 2 + C e +
        X ^ (2 ^ (n + 1) - 2) * cubic e a := by
  have h := hSeq_sq_add e a n
  rw [← hq, cubic_pow_card] at h
  exact h

omit [CharP F 2] in
private lemma X_pow_sub_two_mul (hq : Fintype.card F = 2 ^ n) :
    (X : F[X]) ^ (2 ^ (n + 1) - 2) * X ^ 2 = (X ^ Fintype.card F) ^ 2 := by
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  have h3 := Nat.one_le_two_pow (n := n)
  rw [← pow_add, ← pow_mul, hq]
  congr 1
  omega

/-- `P₀ = (T^(q+2), T³ h)` lies on the twist over `F[T]`. -/
private lemma equation_P₀ (a : F) (hq : Fintype.card F = 2 ^ n) :
    (twistPoly e).toAffine.Equation (X ^ (Fintype.card F + 2)) (X ^ 3 * hSeq e a n) := by
  have hcore := hSeq_core a e hq
  have hE := X_pow_sub_two_mul hq
  rw [Affine.equation_iff]
  simp only [twistPoly]
  rw [pow_add]
  simp only [cubic] at hcore hE ⊢
  linear_combination X ^ 6 * hcore + X ^ 4 * (X ^ 3 + C a * X ^ 2 + C e) * hE +
    (C a * (X ^ Fintype.card F) ^ 2 * X ^ 6) * CharTwo.two_eq_zero (R := F[X])

/-- The Frobenius point `P₀ = (T^(q+2), T³ h)` of the twist. -/
def P₀ (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) : (twist e).toAffine.Point :=
  .some _ _ (nonsingular_of_equation he (equation_P₀ a hq))

/-- `d P₀ = q`. -/
private lemma d_P₀ (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    d (X ^ 2) (P₀ a he hq) = Fintype.card F := by
  rw [P₀, d_some_of_x_eq (pow_ne_zero 2 X_ne_zero) _ (X ^ Fintype.card F)
    (congrArg _ (by rw [pow_add, mul_comm])), natDegree_X_pow]

/-- The numerator of `x(P₀ - Q) / T²` over `T² (T^q - T)²`, as given by the group law. -/
private def numGL (a e : F) (n : ℕ) : F[X] :=
  X ^ 2 * (hSeq e a n + X) ^ 2 + X ^ 2 * (hSeq e a n + X) * (X ^ Fintype.card F - X) -
    (X ^ 3 + C e) * (X ^ Fintype.card F - X) ^ 2 -
    X ^ 2 * (X ^ Fintype.card F + X) * (X ^ Fintype.card F - X) ^ 2

/-- The numerator `T (T^(2q) + T^(q+1) + T^q + h)` of `x(P₀ - Q) / T²` over `(T^q - T)²`. -/
private def numer (a e : F) (n : ℕ) : F[X] :=
  X * ((X ^ Fintype.card F) ^ 2 + X ^ Fintype.card F * X + X ^ Fintype.card F + hSeq e a n)

/-- In characteristic two, `numGL = T² · numer`. -/
private lemma numGL_eq (a e : F) (hq : Fintype.card F = 2 ^ n) :
    numGL a e n = X ^ 2 * numer a e n := by
  have hcore := hSeq_core a e hq
  have hE := X_pow_sub_two_mul hq
  simp only [numGL, numer, cubic] at hcore hE ⊢
  linear_combination X ^ 2 * hcore - (X ^ 3 + C a * X ^ 2 + C e) * hE +
    (X ^ (2 ^ (n + 1) - 2) * X ^ 2 * C e + X ^ (2 ^ (n + 1) - 2) * X ^ 4 * C a +
      X ^ (2 ^ (n + 1) - 2) * X ^ 5 + X ^ Fintype.card F * X * C e + X ^ Fintype.card F * X ^ 4 -
      (X ^ Fintype.card F) ^ 2 * X ^ 3 - (X ^ Fintype.card F) ^ 2 * C e - X ^ 5) *
      CharTwo.two_eq_zero (R := F[X])

/-! ### Degrees and values -/

omit [Fintype F] [CharP F 2] in
private lemma natDegree_cubic_le (a e : F) : (cubic e a).natDegree ≤ 3 := by
  unfold cubic
  compute_degree!

omit [Fintype F] [CharP F 2] in
/-- `2 deg h_m ≤ 3 · 2 ^ m`. -/
private lemma natDegree_hSeq_le (a e : F) (m : ℕ) : 2 * (hSeq e a m).natDegree ≤ 3 * 2 ^ m := by
  induction m with
  | zero => simp [hSeq]
  | succ m ih =>
    have hf := natDegree_cubic_le a e
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have h3 := Nat.one_le_two_pow (n := m)
    simp only [hSeq]
    have hA := natDegree_pow_le (p := hSeq e a m) (n := 2)
    have hB : (X ^ (2 ^ (m + 1) - 2) * cubic e a).natDegree ≤ 2 ^ (m + 1) - 2 + 3 :=
      natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    have := natDegree_add_le (hSeq e a m ^ 2) (X ^ (2 ^ (m + 1) - 2) * cubic e a)
    omega

omit [Fintype F] in
/-- In characteristic two, `tr_{m+1}(u) = tr_m(u)² + u`. -/
private lemma trace_succ' (m : ℕ) (u : F) : trace (m + 1) u = trace m u ^ 2 + u := by
  have h := trace_sq_add m u
  rw [trace, Finset.sum_range_succ, ← trace]
  linear_combination -h + (trace m u - u) * CharTwo.two_eq_zero (R := F)

omit [Fintype F] in
/-- `h_m(c) = c ^ 2 ^ m · tr_m(f(c) / c²)` for `c ≠ 0`. -/
private lemma eval_hSeq (a e : F) {c : F} (hc : c ≠ 0) (m : ℕ) :
    (hSeq e a m).eval c = c ^ 2 ^ m * trace m (c⁻¹ ^ 2 * (cubic e a).eval c) := by
  induction m with
  | zero => simp [hSeq, trace]
  | succ m ih =>
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have h3 := Nat.one_le_two_pow (n := m)
    have hpow : c ^ (2 ^ (m + 1) - 2) = c ^ 2 ^ (m + 1) * c⁻¹ ^ 2 := by
      rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero 2 hc), ← pow_add]; congr 1; omega
    simp only [hSeq, eval_add, eval_pow, eval_mul, eval_X, ih, trace_succ', hpow]
    ring

omit [Fintype F] [CharP F 2] in
/-- `h_m(0) ≠ 0` for `m ≥ 1`. -/
private lemma eval_hSeq_zero_ne (a : F) (he : e ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    (hSeq e a m).eval 0 ≠ 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp [hSeq, cubic, he]
    · have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      have h3 : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hpos
      have hz : (0 : F) ^ (2 ^ (m + 1) - 2) = 0 := zero_pow (by omega)
      simp only [hSeq, eval_add, eval_pow, eval_mul, eval_X, hz, zero_mul, add_zero]
      exact pow_ne_zero 2 (ih hpos)

omit [CharP F 2] in
/-- `deg numer = 2 q + 1`. -/
private lemma natDegree_numer (a e : F) (hq : Fintype.card F = 2 ^ n) :
    (numer a e n).natDegree = 2 * Fintype.card F + 1 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hh := natDegree_hSeq_le a e n
  rw [← hq] at hh
  have hR : (X ^ Fintype.card F * X + (X ^ Fintype.card F + hSeq e a n)).natDegree ≤
      2 * Fintype.card F - 1 := by
    refine natDegree_add_le_of_degree_le ?_ (natDegree_add_le_of_degree_le ?_ ?_)
    · rw [← pow_succ, natDegree_X_pow]; omega
    · rw [natDegree_X_pow]; omega
    · omega
  have hM : ((X ^ Fintype.card F) ^ 2 + X ^ Fintype.card F * X + X ^ Fintype.card F +
      hSeq e a n).natDegree = 2 * Fintype.card F := by
    have hsq : ((X : F[X]) ^ Fintype.card F) ^ 2 = X ^ (2 * Fintype.card F) := by
      rw [← pow_mul, mul_comm]
    rw [add_assoc, add_assoc, hsq, natDegree_add_eq_left_of_natDegree_lt] <;>
      rw [natDegree_X_pow]
    omega
  have hM0 : ((X ^ Fintype.card F) ^ 2 + X ^ Fintype.card F * X + X ^ Fintype.card F +
      hSeq e a n) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hM]; omega)
  rw [numer, natDegree_mul X_ne_zero hM0, natDegree_X, hM]
  ring

/-- `numer(c) = c (c + h(c))` on `F`. -/
private lemma eval_numer (a e c : F) :
    (numer a e n).eval c = c * (c + (hSeq e a n).eval c) := by
  simp only [numer, eval_mul, eval_add, eval_pow, eval_X, FiniteField.pow_card]
  linear_combination c * c ^ 2 * CharTwo.two_eq_zero (R := F)

/-- `h(c) = c · tr(f(c) / c²)` for `c ≠ 0`, `q = 2 ^ n`. -/
private lemma eval_hSeq_card (a e : F) (hq : Fintype.card F = 2 ^ n) {c : F} (hc : c ≠ 0) :
    (hSeq e a n).eval c = c * trace n (c⁻¹ ^ 2 * (cubic e a).eval c) := by
  rw [eval_hSeq a e hc, ← hq, FiniteField.pow_card]

/-! ### The height of `P₀ - Q` -/

variable [DecidableEq F]

/-- The trace value `tr(f(c) / c²) ∈ {0, 1}`. -/
@[expose] def traceAt (n : ℕ) (a e c : F) : F := trace n (c⁻¹ ^ 2 * (cubic e a).eval c)

/-- `1` at `c = 0`, and `2` or `0` elsewhere according to `tr(f(c)/c²)`: the number of points of
the curve over `c`, and the exponent of `T - c` in the reduced denominator of `x(P₀ - Q) / T²`. -/
@[expose] def expo (n : ℕ) (a e c : F) : ℕ :=
  (if c = 0 then 1 else 0) + (if c ≠ 0 ∧ traceAt n a e c = 0 then 2 else 0)

omit [Fintype F] [CharP F 2] in
private lemma expo_le_two (a e c : F) : expo n a e c ≤ 2 := by
  unfold expo; split_ifs <;> simp_all

omit [CharP F 2] in
/-- `∑_c expo(c) = 1 + 2 m`, where `m` counts the `c ≠ 0` with `tr(f(c)/c²) = 0`. -/
private lemma sum_expo (a e : F) :
    ∑ c, expo n a e c = 1 + 2 * Nat.card {c : F // c ≠ 0 ∧ traceAt n a e c = 0} := by
  simp only [expo, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]

/-- `(T - c)^(2 - expo c)` divides `numer`: `T` divides it, and `(T - c)²` does where `tr = 1`. -/
private lemma pow_dvd_numer (a e : F) (hq : Fintype.card F = 2 ^ n) (c : F) :
    (X - C c) ^ (2 - expo n a e c) ∣ numer a e n := by
  by_cases hc : c = 0
  · subst hc
    simp only [expo, ite_true, ne_eq, not_true_eq_false, false_and, ite_false, add_zero,
      Nat.reduceSub, pow_one, map_zero, sub_zero]
    exact dvd_mul_right X _
  rcases trace_eq_zero_or_one hq (c⁻¹ ^ 2 * (cubic e a).eval c) with h0 | h1
  · have h0' : traceAt n a e c = 0 := h0
    have : expo n a e c = 2 := by simp [expo, hc, h0']
    rw [this, Nat.sub_self, pow_zero]
    exact one_dvd _
  · have hne : traceAt n a e c ≠ 0 := by rw [traceAt, h1]; exact one_ne_zero
    have : expo n a e c = 0 := by simp [expo, hc, hne]
    rw [this, Nat.sub_zero]
    have hY : X - C c ∣ hSeq e a n + X := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_add, eval_X, eval_hSeq_card a e hq hc, h1, mul_one,
        CharTwo.add_self_eq_zero]
    have hQ := X_sub_C_dvd_X_pow_card_sub_X c
    have hGL : (X - C c) ^ 2 ∣ numGL a e n := by
      unfold numGL
      refine dvd_sub (dvd_sub (dvd_add ?_ ?_) ?_) ?_
      · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hY 2) _
      · rw [mul_assoc, pow_two]
        exact dvd_mul_of_dvd_right (mul_dvd_mul hY hQ) _
      · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hQ 2) _
      · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hQ 2) _
    rw [numGL_eq a e hq] at hGL
    have hcop : IsCoprime ((X - C c) ^ 2) ((X : F[X]) ^ 2) := by
      refine IsCoprime.pow ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun h ↦ hc ?_)
      have := eval_dvd (x := c) h
      simpa [eval_X] using this
    exact hcop.dvd_of_dvd_mul_left hGL

/-- `(T - c)^(3 - expo c)` does not divide `numer` when `expo c ≠ 0`: `T² ∤ numer` because
`h(0) ≠ 0`, and where `tr = 0`, `numer(c) = c² ≠ 0`. -/
private lemma not_pow_dvd_numer (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) (c : F)
    (hc0 : expo n a e c ≠ 0) : ¬ (X - C c) ^ (3 - expo n a e c) ∣ numer a e n := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := Fintype.one_lt_card (α := F); rw [hq] at this; simp at this
    · exact h
  by_cases hc : c = 0
  · subst hc
    have : expo n a e 0 = 1 := by simp [expo]
    rw [this, show 3 - 1 = 2 from rfl, map_zero, sub_zero, pow_two]
    intro h2
    rw [numer, mul_dvd_mul_iff_left X_ne_zero, X_dvd_iff, coeff_zero_eq_eval_zero] at h2
    have hq0 : Fintype.card F ≠ 0 := Fintype.card_ne_zero
    simp only [eval_add, eval_mul, eval_pow, eval_X, zero_pow hq0, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h2
    exact eval_hSeq_zero_ne a he hn h2
  have h0 : traceAt n a e c = 0 := by
    by_contra h
    exact hc0 (by simp [expo, hc, h])
  have : expo n a e c = 2 := by simp [expo, hc, h0]
  rw [this, show 3 - 2 = 1 from rfl, pow_one, dvd_iff_isRoot, IsRoot.def, eval_numer,
    eval_hSeq_card a e hq hc]
  rw [traceAt] at h0
  rw [h0, mul_zero, add_zero]
  exact mul_self_ne_zero.2 hc

open scoped Classical in
/-- Manin's value `d (P₀ - Q) = ∑_c expo(c) + 1`: the group law gives
`x(P₀ - Q) / T² = numer / (T^q - T)²`. -/
theorem d_P₀_sub_Q (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    d (X ^ 2) (P₀ a he hq - Q he) = ∑ c, expo n a e c + 1 := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hQ : (X ^ Fintype.card F - X : F[X]) ≠ 0 := X_pow_sub_X_ne_zero hq1
  have hQι : algebraMap F[X] (RatFunc F) (X ^ Fintype.card F - X) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 hQ
  have hXι : algebraMap F[X] (RatFunc F) X ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 X_ne_zero
  have hx : algebraMap F[X] (RatFunc F) (X ^ (Fintype.card F + 2)) ≠
      algebraMap F[X] (RatFunc F) (X ^ 3) := by
    intro h
    have h' := RatFunc.algebraMap_injective _ h
    have := congrArg natDegree h'
    rw [natDegree_X_pow, natDegree_X_pow] at this
    omega
  rw [P₀, Q, sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_of_X_ne hx,
    d_some_eq_sum_add_one _ (expo n a e) (expo_le_two a e) (natDegree_numer a e hq)
      (pow_dvd_numer a e hq) (not_pow_dvd_numer a he hq) ?_]
  rw [Affine.slope_of_X_ne hx]
  have hX2ι : algebraMap F[X] (RatFunc F) (X ^ 2) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 (pow_ne_zero 2 X_ne_zero)
  have hnum : algebraMap F[X] (RatFunc F) (numer a e n) =
      algebraMap F[X] (RatFunc F) (numGL a e n) / algebraMap F[X] (RatFunc F) (X ^ 2) := by
    rw [numGL_eq a e hq, map_mul, mul_div_cancel_left₀ _ hX2ι]
  have hD : algebraMap F[X] (RatFunc F) X ^ Fintype.card F - algebraMap F[X] (RatFunc F) X ≠ 0 :=
    by simpa only [map_sub, map_pow] using hQι
  have hsub : algebraMap F[X] (RatFunc F) X ^ (Fintype.card F + 2) -
      algebraMap F[X] (RatFunc F) X ^ 3 ≠ 0 := by
    rw [show algebraMap F[X] (RatFunc F) X ^ (Fintype.card F + 2) -
        algebraMap F[X] (RatFunc F) X ^ 3 = algebraMap F[X] (RatFunc F) X ^ 2 *
          (algebraMap F[X] (RatFunc F) X ^ Fintype.card F - algebraMap F[X] (RatFunc F) X) by
        ring]
    exact mul_ne_zero (pow_ne_zero 2 hXι) hD
  rw [hnum]
  simp only [Affine.addX, Affine.negY, twist, map_a₁, map_a₂, map_a₃, twistPoly, map_zero,
    sub_zero, numGL, map_mul, map_pow, map_sub, map_add]
  field_simp
  ring

/-! ### The point count -/

omit [Fintype F] [DecidableEq F] in
/-- In characteristic two every element has exactly one square root. -/
private lemma natCard_sqrt [Finite F] (v : F) : Nat.card {y : F // y ^ 2 = v} = 1 := by
  have hinj : Function.Injective fun y : F ↦ y ^ 2 := frobenius_inj F 2
  have hsurj := Finite.injective_iff_surjective.1 hinj
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun y z ↦ Subtype.ext (hinj (y.property.trans z.property.symm))⟩, ?_⟩
  obtain ⟨y, hy⟩ := hsurj v
  exact ⟨⟨y, hy⟩⟩

/-- **Point count** for `Y² + X Y = X³ + a X² + e`: `1 + ∑_c expo(c)` points. -/
theorem natCard_point_curve (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    Nat.card (curve a e).toAffine.Point = 1 + ∑ c, expo n a e c := by
  rw [(curve a e).toAffine.natCard_point_eq_one_add_equation (by rw [curve_Δ]; exact he)]
  congr 1
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun x y ↦
    (curve a e).toAffine.Equation x y), Nat.card_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have heq (y : F) : (curve a e).toAffine.Equation c y ↔ y ^ 2 + c * y = (cubic e a).eval c := by
    rw [Affine.equation_iff]
    simp only [curve, cubic, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    constructor <;> intro h <;> linear_combination h
  rw [Nat.card_congr (Equiv.subtypeEquivRight heq)]
  by_cases hc : c = 0
  · subst hc
    have : expo n a e 0 = 1 := by simp [expo]
    rw [this]
    simp only [zero_mul, add_zero]
    have h0 : (cubic e a).eval 0 = e := by simp [cubic]
    rw [h0]
    exact natCard_sqrt e
  · rw [natCard_sq_add_mul_eq hc hq]
    simp [expo, hc, traceAt]

/-! ### Hasse's bound for `Y² + X Y = X³ + a X² + e` -/

/-- An odd divisor of a power of two is `± 1`. -/
private lemma eq_one_or_neg_one_of_odd_dvd {o : ℤ} {m : ℕ} (ho : Odd o) (hd : o ∣ 2 ^ m) :
    o = 1 ∨ o = -1 := by
  have h1 : o.natAbs ∣ 2 ^ m := by
    have := Int.natAbs_dvd_natAbs.2 hd
    simpa [Int.natAbs_pow] using this
  have h2 : Nat.Coprime o.natAbs (2 ^ m) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 (Int.natAbs_odd.2 ho))
  have := Nat.Coprime.eq_one_of_dvd h2 h1
  omega

/-- `k (k + 1) = 2 ^ m` forces `2 ^ m ≤ 2`. -/
private lemma two_pow_le_two_of_eq {k : ℤ} {m : ℕ} (h : k * (k + 1) = 2 ^ m) :
    (2 : ℤ) ^ m ≤ 2 := by
  rcases Int.even_or_odd k with hk | hk
  · have hd : k + 1 ∣ 2 ^ m := ⟨k, by rw [← h]; ring⟩
    rcases eq_one_or_neg_one_of_odd_dvd hk.add_one hd with h1 | h1
    · have : k = 0 := by omega
      subst this; rw [← h]; norm_num
    · have : k = -2 := by omega
      subst this; rw [← h]; norm_num
  · have hd : k ∣ 2 ^ m := ⟨k + 1, h.symm⟩
    rcases eq_one_or_neg_one_of_odd_dvd hk hd with h1 | h1
    · subst h1; rw [← h]; norm_num
    · subst h1; rw [← h]; norm_num

omit [DecidableEq F] in
/-- Hasse's bound for `Y² + X Y = X³ + a X² + e`. With `d P₀ = q`, `d Q = 1` and
`d (P₀ - Q) = 1 + ∑_c expo(c) = #E(F)`, Manin's discriminant bound applies to
`S = #E(F) - (q + 1) = 2 m + 1 - q`, which is odd with `|S| ≤ q - 1`. -/
private lemma hasse_bound_curve (a : F) (he : e ≠ 0) :
    ((Nat.card (curve a e).toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤
      4 * Fintype.card F := by
  classical
  obtain ⟨n, -, hq⟩ := FiniteField.card F 2
  have hΔ : (curve 0 e).Δ ≠ 0 := by rw [curve_Δ]; exact he
  have h := sq_le_of_d_eq_one (isTwist_twist e) hΔ (P := P₀ a he hq) (d_Q he)
  rw [d_P₀_sub_Q a he hq, d_P₀ a he hq] at h
  rw [natCard_point_curve a he hq]
  have hsum := sum_expo (n := n) a e
  -- `m < q`: the count excludes `c = 0`
  have hm : Nat.card {c : F // c ≠ 0 ∧ traceAt n a e c = 0} < Fintype.card F := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt (x := 0) (by simp)
  generalize Nat.card {c : F // c ≠ 0 ∧ traceAt n a e c = 0} = N at hsum hm
  rw [hsum] at h ⊢
  have e1 : ((1 + 2 * N + 1 : ℕ) - Fintype.card F - 1 : ℤ) =
      ((1 + (1 + 2 * N) : ℕ) : ℤ) - (Fintype.card F + 1) := by
    push_cast; ring
  rw [e1] at h
  refine h fun h2 ↦ ?_
  -- `S = 2 k + 1` with `k = N - q / 2`; `S² = 4 q + 1` would give `k (k + 1) = q`
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqz : (Fintype.card F : ℤ) = 2 ^ (n : ℕ) := by rw [hq]; push_cast; rfl
  have hq' : (Fintype.card F : ℤ) = 2 * 2 ^ ((n : ℕ) - 1) := by
    rw [hqz, ← pow_succ']; congr 1; have := n.pos; omega
  set k : ℤ := N - 2 ^ ((n : ℕ) - 1) with hk
  have hS : ((1 + (1 + 2 * N) : ℕ) : ℤ) - (Fintype.card F + 1) = 2 * k + 1 := by
    push_cast; rw [hq', hk]; ring
  rw [hS] at h2
  have h4 : 4 * (k * (k + 1)) = 4 * (Fintype.card F : ℤ) := by linear_combination h2
  have hkk : k * (k + 1) = 2 ^ (n : ℕ) := by
    rw [← hqz]; exact mul_left_cancel₀ (by norm_num) h4
  have hqle : (Fintype.card F : ℤ) ≤ 2 := hqz ▸ two_pow_le_two_of_eq hkk
  have hNq : (N : ℤ) < Fintype.card F := by exact_mod_cast hm
  -- so `q = 2`, `S = 2 N - 1 = ± 1`, and `S² = 1 ≠ 4 q + 1`
  have hk' : k = -1 ∨ k = 0 := by
    have hS' : 2 * k + 1 = 2 * (N : ℤ) + 1 - Fintype.card F := by rw [hq', hk]; ring
    omega
  rcases hk' with hk1 | hk1 <;> rw [hk1] at h2 <;> norm_num at h2

end Frobenius

end WeierstrassCurve.Manin.CharTwo.Ordinary

namespace WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

omit [Fintype F] [CharP F 2] in
/-- A curve in the normal form `a₁ = 1`, `a₃ = a₄ = 0` is `Y² + X Y = X³ + a₂ X² + a₆`. -/
private lemma eq_curve_of_isCharTwoJNeZeroNF (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] :
    W = Manin.CharTwo.Ordinary.curve W.a₂ W.a₆ := by
  ext <;> simp [Manin.CharTwo.Ordinary.curve, a₁_of_isCharTwoJNeZeroNF, a₃_of_isCharTwoJNeZeroNF,
    a₄_of_isCharTwoJNeZeroNF]

/-- **Hasse's bound** for an elliptic curve in the characteristic-two normal form with `j ≠ 0`
over a finite field with `q` elements: `(#E(F) - (q + 1))² ≤ 4 q`. -/
theorem hasse_bound_of_isCharTwoJNeZeroNF (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJNeZeroNF] :
    ((Nat.card W.toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤ 4 * Fintype.card F := by
  have he : W.a₆ ≠ 0 := by
    have h := W.isUnit_Δ.ne_zero
    rwa [Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
  rw [eq_curve_of_isCharTwoJNeZeroNF W]
  exact Manin.CharTwo.Ordinary.hasse_bound_curve _ he

end WeierstrassCurve
