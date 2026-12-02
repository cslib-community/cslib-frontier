/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kernel-checked sign conditions for bivariate rational polynomials on boxes

A **bivariate coefficient list** `P : List (List ℚ)` lists the coefficients of a polynomial in a
parameter `κ`, constant coefficient first, each a coefficient list in a second variable `u`:
its value is `P (u, κ) = Σⱼ κ ^ j Pⱼ (u)` (`Cslib.RealRoot.biEval`). This module decides
`P ≥ 0` and `P > 0` on a box `[κ₁, κ₂] × [u₁, u₂]`, where `u₂ = ∞` is allowed, by Boolean
checks that the kernel evaluates by `decide +kernel`.

## Bernstein coefficients in the parameter

On `κ ∈ [lo, hi]` put `x = hi - κ` and `y = κ - lo`, so that `x, y ≥ 0`, `x + y = hi - lo` and
`lo x + hi y = κ (hi - lo)`. For `P` of degree `m` in `κ`,

  `(hi - lo) ^ m P (u, κ) = Σⱼ Pⱼ (u) (lo x + hi y) ^ j (x + y) ^ (m - j)`
  `                      = Σ_k b_k (u) x ^ (m - k) y ^ k`,

and the `b_k` are, up to the positive factors `C(m, k)`, the Bernstein coefficients of `P` in `κ`
on `[lo, hi]`. `Cslib.RealRoot.bernstein` computes them by Horner's rule in homogeneous form,
`H (c :: P') = c (x + y) ^ m + (lo x + hi y) H (P')`, with exact rational arithmetic on the
coefficient lists in `u`. If every `b_k (u)` is nonnegative, so is `P (u, κ)` on the interval
(`Cslib.RealRoot.biEval_nonneg_of_bernstein`); if every `b_k (u)` is positive, so is `P (u, κ)`
(`Cslib.RealRoot.biEval_pos_of_bernstein`). Each `b_k` is a polynomial in `u` alone, checked on
`[u₁, u₂]` by the Sturm checks of
`CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign`: `Cslib.RealRoot.nonnegOn`,
or `Cslib.RealRoot.posOn` for positivity. The variable `u` is not expanded in Bernstein form, so
a half-line `u ≥ u₁` needs no change of variables.

## Subdivision

A `Cslib.RealRoot.BoxTree` splits the box at rational points, in `κ` (`splitK`) or in `u`
(`splitU`), and its leaves are the cells on which the Bernstein check is run.
`Cslib.RealRoot.boxCheck` runs a leaf check on every cell, and
`Cslib.RealRoot.forall_of_boxCheck` turns sound leaf checks into a statement on the whole box. A
split point needs no check: a point of the box lies on one side of it, and a cell that is
empty because of an ill-placed split point holds vacuously. The trees are computed by an
untrusted search; Bernstein coefficients converge to the values of `P` as the `κ`-cells shrink,
so a polynomial that is positive on the box, with room to spare, is accepted on a fine enough
subdivision.

## Main definitions

* `Cslib.RealRoot.biEval`, `Cslib.RealRoot.biEvalQ`: values over `ℝ` and over `ℚ`.
* `Cslib.RealRoot.biAdd`, `Cslib.RealRoot.biSub`, `Cslib.RealRoot.biSmul`,
  `Cslib.RealRoot.biMul`, `Cslib.RealRoot.biShiftU`: arithmetic of bivariate coefficient lists.
* `Cslib.RealRoot.bernstein`: the homogeneous Bernstein coefficients in `κ` on an interval.
* `Cslib.RealRoot.posOn`: positivity of a polynomial in one variable on an interval.
* `Cslib.RealRoot.BoxTree`, `Cslib.RealRoot.boxCheck`, `Cslib.RealRoot.nonnegBox`,
  `Cslib.RealRoot.posBox`: the subdivision certificate and the checks.

## Main results

* `Cslib.RealRoot.biEval_biAdd`, `biEval_biSub`, `biEval_biSmul`, `biEval_biMul`,
  `biEval_biShiftU`, `Cslib.RealRoot.biEvalQ_cast`: the arithmetic is exact.
* `Cslib.RealRoot.homEval_bernstein`: the homogeneous Bernstein identity above.
* `Cslib.RealRoot.eval_pos_of_posOn`: soundness of `posOn`.
* `Cslib.RealRoot.biEval_nonneg_of_nonnegBox`, `Cslib.RealRoot.biEval_pos_of_posBox`: soundness
  of the box checks.
-/

public section

namespace Cslib.RealRoot

open Polynomial Set

/-! ### Bivariate coefficient lists -/

/-- The value at the real `u` of the polynomial with rational coefficient list `c`. -/
@[expose, reducible] noncomputable def uEval (u : ℝ) (c : List ℚ) : ℝ := aeval u (ofCoeffList c)

/-- The value `Σⱼ κ ^ j Pⱼ (u)` of the bivariate coefficient list `P`, by Horner's rule in `κ`. -/
@[expose] noncomputable def biEval (P : List (List ℚ)) (u κ : ℝ) : ℝ :=
  P.foldr (fun c acc => uEval u c + κ * acc) 0

/-- The value of `P` at rational `u` and `κ`, computed in `ℚ`. -/
@[expose] def biEvalQ (P : List (List ℚ)) (u κ : ℚ) : ℚ :=
  P.foldr (fun c acc => evalAt c u + κ * acc) 0

/-- The sum of bivariate coefficient lists. -/
@[expose] def biAdd : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], Q => Q
  | P, [] => P
  | p :: P, q :: Q => CoeffList.add p q :: biAdd P Q

/-- The product of a bivariate coefficient list by a rational. -/
@[expose] def biSmul (a : ℚ) (P : List (List ℚ)) : List (List ℚ) := P.map (CoeffList.smul a)

/-- The difference of bivariate coefficient lists. -/
@[expose] def biSub (P Q : List (List ℚ)) : List (List ℚ) := biAdd P (biSmul (-1) Q)

/-- The product of a bivariate coefficient list by `u`. -/
@[expose] def biShiftU (P : List (List ℚ)) : List (List ℚ) := P.map (CoeffList.shift 1)

/-- The product of bivariate coefficient lists. -/
@[expose] def biMul : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], _ => []
  | p :: P, Q => biAdd (Q.map (CoeffList.mul p)) ([] :: biMul P Q)

section Arith

variable (u κ : ℝ)

private theorem uEval_add (p q : List ℚ) : uEval u (CoeffList.add p q) = uEval u p + uEval u q := by
  simp [uEval]

private theorem uEval_smul (a : ℚ) (p : List ℚ) : uEval u (CoeffList.smul a p) = a * uEval u p := by
  simp [uEval]

private theorem uEval_mul (p q : List ℚ) : uEval u (CoeffList.mul p q) = uEval u p * uEval u q := by
  simp [uEval]

private theorem uEval_nil : uEval u [] = 0 := by simp [uEval]

/-- The empty list is the zero polynomial. -/
@[simp] theorem biEval_nil : biEval [] u κ = 0 := rfl

/-- Horner's step in `κ`. -/
@[simp] theorem biEval_cons (c : List ℚ) (P : List (List ℚ)) :
    biEval (c :: P) u κ = uEval u c + κ * biEval P u κ := rfl

/-- `biAdd` is the sum. -/
theorem biEval_biAdd (P Q : List (List ℚ)) :
    biEval (biAdd P Q) u κ = biEval P u κ + biEval Q u κ := by
  induction P generalizing Q with
  | nil => simp [biAdd]
  | cons p P ih =>
    cases Q with
    | nil => simp [biAdd]
    | cons q Q => simp only [biAdd, biEval_cons, uEval_add, ih]; ring

/-- `biSmul` is the product by a rational. -/
theorem biEval_biSmul (a : ℚ) (P : List (List ℚ)) :
    biEval (biSmul a P) u κ = a * biEval P u κ := by
  induction P with
  | nil => simp [biSmul]
  | cons p P ih =>
    simp only [biSmul, List.map_cons, biEval_cons, uEval_smul] at ih ⊢
    rw [ih]; ring

/-- `biSub` is the difference. -/
theorem biEval_biSub (P Q : List (List ℚ)) :
    biEval (biSub P Q) u κ = biEval P u κ - biEval Q u κ := by
  rw [biSub, biEval_biAdd, biEval_biSmul]; push_cast; ring

/-- `biShiftU` is the product by `u`. -/
theorem biEval_biShiftU (P : List (List ℚ)) :
    biEval (biShiftU P) u κ = u * biEval P u κ := by
  induction P with
  | nil => simp [biShiftU]
  | cons p P ih =>
    simp only [biShiftU, List.map_cons, biEval_cons] at ih ⊢
    rw [ih]
    simp only [uEval, CoeffList.ofCoeffList_shift, map_mul, aeval_X, pow_one]
    ring

private theorem biEval_map_mul (p : List ℚ) (Q : List (List ℚ)) :
    biEval (Q.map (CoeffList.mul p)) u κ = uEval u p * biEval Q u κ := by
  induction Q with
  | nil => simp
  | cons q Q ih => simp only [List.map_cons, biEval_cons, uEval_mul, ih]; ring

/-- `biMul` is the product. -/
theorem biEval_biMul (P Q : List (List ℚ)) :
    biEval (biMul P Q) u κ = biEval P u κ * biEval Q u κ := by
  induction P with
  | nil => simp [biMul]
  | cons p P ih =>
    simp only [biMul, biEval_biAdd, biEval_map_mul, biEval_cons, uEval_nil, ih]
    ring

/-- The rational value `biEvalQ` is the real value at rational points. -/
theorem biEvalQ_cast (P : List (List ℚ)) (u κ : ℚ) :
    ((biEvalQ P u κ : ℚ) : ℝ) = biEval P u κ := by
  induction P with
  | nil => simp [biEvalQ]
  | cons c P ih =>
    simp only [biEvalQ, List.foldr_cons] at ih ⊢
    rw [biEval_cons, ← ih, uEval, aeval_ratCast]
    push_cast; ring

end Arith

/-! ### Homogeneous Bernstein coefficients -/

/-- The value `Σ_k h_k (u) x ^ (m - k) y ^ k` of a homogeneous list `h = [h₀, …, h_m]` of
coefficient lists in `u`. -/
@[expose] noncomputable def homEval (u x y : ℝ) : List (List ℚ) → ℝ
  | [] => 0
  | h :: t => uEval u h * x ^ t.length + y * homEval u x y t

/-- The product of a homogeneous list by `a x + b y`, carrying the previous entry `prev`. -/
@[expose] def mulLinAux (a b : ℚ) (prev : List ℚ) : List (List ℚ) → List (List ℚ)
  | [] => [CoeffList.smul b prev]
  | h :: t => CoeffList.add (CoeffList.smul a h) (CoeffList.smul b prev) :: mulLinAux a b h t

/-- The product of a homogeneous list by `a x + b y`. -/
@[expose] def mulLin (a b : ℚ) (h : List (List ℚ)) : List (List ℚ) := mulLinAux a b [] h

/-- The sum of homogeneous lists of equal length, entry by entry. -/
@[expose] def homAdd : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], Q => Q
  | P, [] => P
  | p :: P, q :: Q => CoeffList.add p q :: homAdd P Q

/-- The homogeneous list of `c (x + y) ^ m`. -/
@[expose] def binomHom (c : List ℚ) (m : ℕ) : List (List ℚ) := (mulLin 1 1)^[m] [c]

/-- **Homogeneous Bernstein coefficients.** For `P` of degree `m` in `κ`, the list
`[b₀, …, b_m]` with `(hi - lo) ^ m P (u, κ) = Σ_k b_k (u) (hi - κ) ^ (m - k) (κ - lo) ^ k`
(`Cslib.RealRoot.homEval_bernstein`), by Horner's rule
`H (c :: P') = c (x + y) ^ m + (lo x + hi y) H (P')`. -/
@[expose] def bernstein (lo hi : ℚ) : List (List ℚ) → List (List ℚ)
  | [] => []
  | [c] => [c]
  | c :: d :: P => homAdd (binomHom c (P.length + 1)) (mulLin lo hi (bernstein lo hi (d :: P)))

section Bernstein

variable {u x y : ℝ}

private theorem length_mulLinAux (a b : ℚ) (prev : List ℚ) (h : List (List ℚ)) :
    (mulLinAux a b prev h).length = h.length + 1 := by
  induction h generalizing prev with
  | nil => rfl
  | cons h t ih => simp [mulLinAux, ih]

private theorem length_mulLin (a b : ℚ) (h : List (List ℚ)) :
    (mulLin a b h).length = h.length + 1 :=
  length_mulLinAux a b [] h

private theorem homEval_mulLinAux (a b : ℚ) (prev : List ℚ) (h : List (List ℚ)) :
    homEval u x y (mulLinAux a b prev h) =
      (a * x + b * y) * homEval u x y h + b * uEval u prev * x ^ h.length := by
  induction h generalizing prev with
  | nil => simp [mulLinAux, homEval, uEval_smul]
  | cons h t ih =>
    simp only [mulLinAux, homEval, length_mulLinAux, ih, uEval_add, uEval_smul, List.length_cons]
    ring

/-- `mulLin a b` is the product by `a x + b y`. -/
theorem homEval_mulLin (a b : ℚ) (h : List (List ℚ)) :
    homEval u x y (mulLin a b h) = (a * x + b * y) * homEval u x y h := by
  rw [mulLin, homEval_mulLinAux, uEval_nil]; ring

private theorem length_homAdd {P Q : List (List ℚ)} (hl : P.length = Q.length) :
    (homAdd P Q).length = P.length := by
  induction P generalizing Q with
  | nil => cases Q <;> simp_all [homAdd]
  | cons p P ih =>
    cases Q with
    | nil => simp at hl
    | cons q Q => simp_all [homAdd]

private theorem homEval_homAdd {P Q : List (List ℚ)} (hl : P.length = Q.length) :
    homEval u x y (homAdd P Q) = homEval u x y P + homEval u x y Q := by
  induction P generalizing Q with
  | nil => cases Q <;> simp_all [homAdd, homEval]
  | cons p P ih =>
    cases Q with
    | nil => simp at hl
    | cons q Q =>
      simp only [List.length_cons, add_left_inj] at hl
      simp only [homAdd, homEval, length_homAdd hl, ih hl, uEval_add, hl]
      ring

private theorem length_binomHom (c : List ℚ) (m : ℕ) : (binomHom c m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [binomHom, Function.iterate_succ_apply', length_mulLin, ← binomHom, ih]

private theorem homEval_binomHom (c : List ℚ) (m : ℕ) :
    homEval u x y (binomHom c m) = uEval u c * (x + y) ^ m := by
  induction m with
  | zero => simp [binomHom, homEval]
  | succ m ih =>
    rw [binomHom, Function.iterate_succ_apply', homEval_mulLin, ← binomHom, ih]
    push_cast; ring

/-- A polynomial of degree `m` in `κ` has `m + 1` Bernstein coefficients. -/
theorem length_bernstein (lo hi : ℚ) (P : List (List ℚ)) :
    (bernstein lo hi P).length = P.length := by
  induction P with
  | nil => rfl
  | cons c P ih =>
    cases P with
    | nil => rfl
    | cons d P =>
      rw [bernstein, length_homAdd, length_binomHom]
      · simp
      · rw [length_binomHom, length_mulLin, ih]; simp

/-- **The homogeneous Bernstein identity.** With `x + y = hi - lo` and `lo x + hi y = κ (hi - lo)`
(that is `x = hi - κ` and `y = κ - lo` when `lo < hi`),
`Σ_k b_k (u) x ^ (m - k) y ^ k = (hi - lo) ^ m P (u, κ)` for `P = c :: P'` of degree
`m = P'.length` in `κ`. -/
theorem homEval_bernstein {lo hi : ℚ} {κ : ℝ} (hs : x + y = hi - lo)
    (hl : lo * x + hi * y = κ * (hi - lo)) (c : List ℚ) (P : List (List ℚ)) :
    homEval u x y (bernstein lo hi (c :: P)) =
      ((hi : ℝ) - lo) ^ P.length * biEval (c :: P) u κ := by
  induction P generalizing c with
  | nil => simp [bernstein, homEval]
  | cons d P ih =>
    rw [bernstein, homEval_homAdd, homEval_binomHom, homEval_mulLin, ih d, hs]
    · simp only [biEval_cons, List.length_cons]
      rw [hl]; ring
    · rw [length_binomHom, length_mulLin, length_bernstein]; simp

/-- A homogeneous list with nonnegative entries has a nonnegative value at `x, y ≥ 0`. -/
theorem homEval_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) {h : List (List ℚ)}
    (hh : ∀ b ∈ h, 0 ≤ uEval u b) : 0 ≤ homEval u x y h := by
  induction h with
  | nil => simp [homEval]
  | cons b t ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hh
    exact add_nonneg (mul_nonneg hh.1 (pow_nonneg hx _)) (mul_nonneg hy (ih hh.2))

/-- A nonempty homogeneous list with positive entries has a positive value at `x, y ≥ 0` with
`x + y > 0`. -/
theorem homEval_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) {h : List (List ℚ)}
    (hne : h ≠ []) (hh : ∀ b ∈ h, 0 < uEval u b) : 0 < homEval u x y h := by
  induction h with
  | nil => exact absurd rfl hne
  | cons b t ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hh
    rcases eq_or_ne t [] with rfl | ht
    · simpa [homEval] using hh.1
    have hrest := ih ht hh.2
    rcases hy.eq_or_lt with rfl | hy'
    · simp only [homEval, zero_mul, add_zero]
      exact mul_pos hh.1 (pow_pos (by linarith) _)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hh.1.le (pow_nonneg hx _)) (mul_pos hy' hrest)

private theorem xy_of_mem {lo hi : ℚ} {κ : ℝ} :
    ((hi : ℝ) - κ) + (κ - lo) = hi - lo ∧ lo * ((hi : ℝ) - κ) + hi * (κ - lo) = κ * (hi - lo) :=
  ⟨by ring, by ring⟩

/-- **Nonnegativity from Bernstein coefficients.** If every Bernstein coefficient of `P` on
`[lo, hi]` (with `lo < hi`) is nonnegative at `u`, then `P (u, κ) ≥ 0` for `κ ∈ [lo, hi]`. -/
theorem biEval_nonneg_of_bernstein {lo hi : ℚ} (hlh : lo < hi) {P : List (List ℚ)}
    (hb : ∀ b ∈ bernstein lo hi P, 0 ≤ uEval u b) {κ : ℝ} (hκ : κ ∈ Icc (lo : ℝ) hi) :
    0 ≤ biEval P u κ := by
  cases P with
  | nil => simp
  | cons c P =>
    have hd : (0 : ℝ) < hi - lo := sub_pos.2 (by exact_mod_cast hlh)
    have h := homEval_nonneg (sub_nonneg.2 hκ.2) (sub_nonneg.2 hκ.1) hb
    rw [homEval_bernstein xy_of_mem.1 xy_of_mem.2] at h
    exact (mul_nonneg_iff_of_pos_left (pow_pos hd _)).1 h

/-- **Positivity from Bernstein coefficients.** If `P` is nonempty and every Bernstein
coefficient of `P` on `[lo, hi]` (with `lo < hi`) is positive at `u`, then `P (u, κ) > 0` for
`κ ∈ [lo, hi]`. -/
theorem biEval_pos_of_bernstein {lo hi : ℚ} (hlh : lo < hi) {P : List (List ℚ)} (hP : P ≠ [])
    (hb : ∀ b ∈ bernstein lo hi P, 0 < uEval u b) {κ : ℝ} (hκ : κ ∈ Icc (lo : ℝ) hi) :
    0 < biEval P u κ := by
  cases P with
  | nil => exact absurd rfl hP
  | cons c P =>
    have hd : (0 : ℝ) < hi - lo := sub_pos.2 (by exact_mod_cast hlh)
    have hne : bernstein lo hi (c :: P) ≠ [] := by
      rw [← List.length_pos_iff, length_bernstein]; simp
    have h := homEval_pos (sub_nonneg.2 hκ.2) (sub_nonneg.2 hκ.1) (by linarith) hne hb
    rw [homEval_bernstein xy_of_mem.1 xy_of_mem.2] at h
    exact (mul_pos_iff_of_pos_left (pow_pos hd _)).1 h

end Bernstein

/-! ### Positivity in one variable -/

/-- **Positivity on an interval.** Whether the polynomial with coefficient list `cs` is positive
on `[a, b]`, or on `[a, ∞)` when `hi = none`: it has no root there and is positive at `a`. -/
@[expose] def posOn (cs : List ℚ) (a : ℚ) (hi : Option ℚ) : Bool :=
  rootFreeOn cs a hi && decide (0 < evalAt cs a)

/-- **Soundness of `posOn`.** -/
theorem eval_pos_of_posOn {cs : List ℚ} {a : ℚ} {hi : Option ℚ} (h : posOn cs a hi = true)
    {x : ℝ} (hx : x ∈ bandSet a hi) : 0 < aeval x (ofCoeffList cs) := by
  simp only [posOn, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hr, ha⟩ := h
  have hroot : ∀ y ∈ bandSet a hi, aeval y (ofCoeffList cs) ≠ 0 := fun y hy => by
    rw [← eval_map_algebraMap]; exact eval_ne_zero_of_rootFreeOn hr hy
  by_contra hneg
  push Not at hneg
  have ha' : 0 < aeval (a : ℝ) (ofCoeffList cs) := by rw [aeval_ratCast]; exact_mod_cast ha
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.1
    (Polynomial.continuous_aeval (ofCoeffList cs)).continuousOn ⟨hneg, ha'.le⟩
  exact hroot c ⟨hc.1, fun b hb => hc.2.trans (hx.2 b hb)⟩ hc0

/-! ### Subdivision trees -/

/-- A **subdivision** of a box `[κ₁, κ₂] × [u₁, u₂]`: a leaf, or a split at a rational point in
`κ` or in `u` with a subdivision of each side. -/
inductive BoxTree where
  /-- A cell checked as a whole. -/
  | leaf
  /-- A split of `[κ₁, κ₂]` at `m`, with the subdivisions of `[κ₁, m]` and `[m, κ₂]`. -/
  | splitK (m : ℚ) (lo hi : BoxTree)
  /-- A split of `[u₁, u₂]` at `m`, with the subdivisions of `[u₁, m]` and `[m, u₂]`. -/
  | splitU (m : ℚ) (lo hi : BoxTree)
  deriving Repr

/-- Runs the cell check `leaf κ₁ κ₂ u₁ u₂` on every cell of the subdivision `t` of
`[κ₁, κ₂] × [u₁, u₂]` (with `u₂ = none` for `u ≥ u₁`). -/
@[expose] def boxCheck (leaf : ℚ → ℚ → ℚ → Option ℚ → Bool) :
    BoxTree → ℚ → ℚ → ℚ → Option ℚ → Bool
  | .leaf, k₁, k₂, u₁, u₂ => leaf k₁ k₂ u₁ u₂
  | .splitK m l r, k₁, k₂, u₁, u₂ => boxCheck leaf l k₁ m u₁ u₂ && boxCheck leaf r m k₂ u₁ u₂
  | .splitU m l r, k₁, k₂, u₁, u₂ =>
    boxCheck leaf l k₁ k₂ u₁ (some m) && boxCheck leaf r k₁ k₂ m u₂

/-- **Soundness of the subdivision.** If an accepted cell check proves `Q u κ` on its cell, an
accepted `boxCheck` proves `Q u κ` on the whole box. -/
theorem forall_of_boxCheck {leaf : ℚ → ℚ → ℚ → Option ℚ → Bool} {Q : ℝ → ℝ → Prop}
    (hleaf : ∀ k₁ k₂ u₁ u₂, leaf k₁ k₂ u₁ u₂ = true →
      ∀ κ ∈ Icc (k₁ : ℝ) k₂, ∀ u ∈ bandSet u₁ u₂, Q u κ)
    {t : BoxTree} {k₁ k₂ u₁ : ℚ} {u₂ : Option ℚ} (h : boxCheck leaf t k₁ k₂ u₁ u₂ = true)
    {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {u : ℝ} (hu : u ∈ bandSet u₁ u₂) : Q u κ := by
  induction t generalizing k₁ k₂ u₁ u₂ with
  | leaf => exact hleaf _ _ _ _ h κ hκ u hu
  | splitK m l r ihl ihr =>
    simp only [boxCheck, Bool.and_eq_true] at h
    rcases le_total κ m with hm | hm
    · exact ihl h.1 ⟨hκ.1, hm⟩ hu
    · exact ihr h.2 ⟨hm, hκ.2⟩ hu
  | splitU m l r ihl ihr =>
    simp only [boxCheck, Bool.and_eq_true] at h
    rcases le_total u m with hm | hm
    · exact ihl h.1 hκ ⟨hu.1, fun b hb => by
        rw [Option.mem_def, Option.some.injEq] at hb; exact hb ▸ hm⟩
    · exact ihr h.2 hκ ⟨hm, hu.2⟩

/-- The cell check of `nonnegBox`: `κ₁ < κ₂` and every Bernstein coefficient of `P` on
`[κ₁, κ₂]` is nonnegative on `[u₁, u₂]`. -/
@[expose] def nonnegCell (P : List (List ℚ)) (k₁ k₂ u₁ : ℚ) (u₂ : Option ℚ) : Bool :=
  decide (k₁ < k₂) && (bernstein k₁ k₂ P).all fun b => nonnegOn b u₁ u₂

/-- The cell check of `posBox`: `P` is nonempty, `κ₁ < κ₂`, and every Bernstein coefficient of
`P` on `[κ₁, κ₂]` is positive on `[u₁, u₂]`. -/
@[expose] def posCell (P : List (List ℚ)) (k₁ k₂ u₁ : ℚ) (u₂ : Option ℚ) : Bool :=
  !P.isEmpty && decide (k₁ < k₂) && (bernstein k₁ k₂ P).all fun b => posOn b u₁ u₂

/-- **Nonnegativity on a box.** Whether `P (u, κ) ≥ 0` for `κ ∈ [κ₁, κ₂]` and `u ∈ [u₁, u₂]`
(`u ≥ u₁` when `u₂ = none`), by Bernstein coefficients on the cells of the subdivision `t`. -/
@[expose] def nonnegBox (P : List (List ℚ)) (t : BoxTree) (k₁ k₂ u₁ : ℚ) (u₂ : Option ℚ) :
    Bool :=
  boxCheck (nonnegCell P) t k₁ k₂ u₁ u₂

/-- **Positivity on a box.** As `nonnegBox`, for `P (u, κ) > 0`. -/
@[expose] def posBox (P : List (List ℚ)) (t : BoxTree) (k₁ k₂ u₁ : ℚ) (u₂ : Option ℚ) : Bool :=
  boxCheck (posCell P) t k₁ k₂ u₁ u₂

/-- **Soundness of `nonnegBox`.** -/
theorem biEval_nonneg_of_nonnegBox {P : List (List ℚ)} {t : BoxTree} {k₁ k₂ u₁ : ℚ}
    {u₂ : Option ℚ} (h : nonnegBox P t k₁ k₂ u₁ u₂ = true) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {u : ℝ} (hu : u ∈ bandSet u₁ u₂) : 0 ≤ biEval P u κ := by
  refine forall_of_boxCheck (Q := fun u κ => 0 ≤ biEval P u κ) (fun a b c d hc κ hκ u hu => ?_)
    h hκ hu
  simp only [nonnegCell, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  refine biEval_nonneg_of_bernstein hc.1 (fun e he => ?_) hκ
  rw [uEval, ← eval_map_algebraMap]
  exact eval_nonneg_of_nonnegOn (hc.2 e he) hu

/-- **Soundness of `posBox`.** -/
theorem biEval_pos_of_posBox {P : List (List ℚ)} {t : BoxTree} {k₁ k₂ u₁ : ℚ}
    {u₂ : Option ℚ} (h : posBox P t k₁ k₂ u₁ u₂ = true) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {u : ℝ} (hu : u ∈ bandSet u₁ u₂) : 0 < biEval P u κ := by
  refine forall_of_boxCheck (Q := fun u κ => 0 < biEval P u κ) (fun a b c d hc κ hκ u hu => ?_)
    h hκ hu
  simp only [posCell, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true] at hc
  exact biEval_pos_of_bernstein hc.1.2 hc.1.1 (fun e he => eval_pos_of_posOn (hc.2 e he) hu) hκ

end Cslib.RealRoot
