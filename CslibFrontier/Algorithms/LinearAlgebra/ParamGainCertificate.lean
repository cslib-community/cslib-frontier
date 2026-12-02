/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.BoxSign

/-!
# Kernel-checked gain bounds over a frequency band and a parameter interval

A **parametric transfer function** `H_κ (s) = n (s, κ) / d (s, κ)`
(`Cslib.LinearAlgebra.ParamTF`) is a ratio of polynomials in the Laplace variable `s` and a real
parameter `κ`, with rational coefficients. Closed loops with a loop gain `κ` are the motivating
case: for an open loop `κ a (s) / d (s)` the closed loop is `κ a / (d + κ a)`. This module checks
gain specifications on a frequency band for **every `κ` in an interval** `[κ₁, κ₂]`, where the
checks of `CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate` take one rational model at
a time, so that sampling `κ` would prove nothing between the samples.

## The squared gain

For a real polynomial `f (s, κ) = Σⱼ κ ^ j fⱼ (s)` and real `κ`, the even and odd parts of each
`fⱼ` (`Cslib.LinearAlgebra.evenOdd`) give `f (i ω, κ) = E (ω², κ) + i ω O (ω², κ)`, so
`|f (i ω, κ)|² = E² + u O²` at `u = ω²` (`Cslib.LinearAlgebra.ParamTF.normSq_sEval`), a
polynomial in `(u, κ)` (`Cslib.LinearAlgebra.sqAbsImagBi`). With `N = |n|²` and `D = |d|²`,
`‖H_κ (i ω)‖² = N / D` where `D ≠ 0`.

## Gain checks

`ParamTF.gainLeBox H B κ₁ κ₂ γ² t_D t_P` checks, on the box of `κ ∈ [κ₁, κ₂]` and `u = ω²` in
the band `B`, that `D > 0` (`Cslib.RealRoot.posBox`, on the subdivision `t_D`) and
`γ² D - N ≥ 0` (`Cslib.RealRoot.nonnegBox`, on the subdivision `t_P`), both by Bernstein
coefficients in `κ` and Sturm checks in `u`
(`CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.BoxSign`). Acceptance gives
`‖H_κ (i ω)‖ ≤ γ` for every such `κ` and `ω` (`ParamTF.norm_le_of_gainLeBox`), with the
denominator nonzero there (`ParamTF.den_ne_zero_of_gainLeBox`). `ParamTF.gainGeBox` checks
`N - γ² D ≥ 0` instead (`ParamTF.le_norm_of_gainGeBox`). Decibel levels go through
`Cslib.LinearAlgebra.dbLe` and `Cslib.LinearAlgebra.dbGe`, as for one model.

## Refutation

`ParamTF.violatesLe H B κ₁ κ₂ γ² κ ω` checks at a rational point that `κ ∈ [κ₁, κ₂]`, `ω` is in
`B`, `D ≠ 0` and `γ² D < N`, exactly in `ℚ`. Acceptance refutes the bound over the box
(`ParamTF.not_forall_sq_norm_le_of_violatesLe`, and the decibel form
`ParamTF.not_forall_norm_le_db_of_violatesLe`).

## Main definitions

* `Cslib.LinearAlgebra.ParamTF`, `ParamTF.eval`, `Cslib.LinearAlgebra.sEval`.
* `Cslib.LinearAlgebra.sqAbsImagBi`, `ParamTF.gainNum`, `ParamTF.gainDen`.
* `ParamTF.gainLeBox`, `ParamTF.gainGeBox`, `ParamTF.violatesLe`.

## Main results

* `ParamTF.normSq_sEval`, `ParamTF.sq_norm_eval`: the squared gain is `N / D`.
* `ParamTF.sq_norm_le_of_gainLeBox`, `ParamTF.norm_le_of_gainLeBox`,
  `ParamTF.norm_le_db_of_gainLeBox`, `ParamTF.den_ne_zero_of_gainLeBox`: upper bounds.
* `ParamTF.le_sq_norm_of_gainGeBox`, `ParamTF.le_norm_of_gainGeBox`,
  `ParamTF.db_le_of_gainGeBox`: lower bounds.
* `ParamTF.not_forall_sq_norm_le_of_violatesLe`, `ParamTF.not_forall_norm_le_db_of_violatesLe`:
  refutation by a rational witness.
-/

public section

namespace Cslib.LinearAlgebra

open Polynomial Complex Set Cslib.RealRoot

/-- The value at `(s, κ)` of the polynomial `Σⱼ κ ^ j Pⱼ (s)`, where `Pⱼ` is the coefficient list
in `s` at index `j` of `P`. -/
@[expose] noncomputable def sEval (P : List (List ℚ)) (κ : ℝ) (s : ℂ) : ℂ :=
  P.foldr (fun c acc => aeval s (ofCoeffList c) + (κ : ℂ) * acc) 0

/-- The coefficient list in `(u, κ)` of `|f (i ω, κ)|²` at `u = ω²`, for `f (s, κ)` given as
in `sEval`: `E² + u O²` with `f (i ω, κ) = E (ω², κ) + i ω O (ω², κ)`. -/
@[expose] def sqAbsImagBi (P : List (List ℚ)) : List (List ℚ) :=
  let E := P.map fun c => (evenOdd c).1
  let O := P.map fun c => (evenOdd c).2
  biAdd (biMul E E) (biShiftU (biMul O O))

/-- A **parametric transfer function** `H_κ (s) = n (s, κ) / d (s, κ)`: the numerator and the
denominator are polynomials in `s` and a real parameter `κ` with rational coefficients, each
given as the list of its coefficients in `κ` (constant first), each a coefficient list in `s`
(constant first). -/
structure ParamTF where
  /-- The numerator, by powers of `κ`. -/
  num : List (List ℚ)
  /-- The denominator, by powers of `κ`. -/
  den : List (List ℚ)

namespace ParamTF

variable (H : ParamTF)

/-- The value `n (s, κ) / d (s, κ)`. -/
@[expose] noncomputable def eval (κ : ℝ) (s : ℂ) : ℂ := sEval H.num κ s / sEval H.den κ s

/-- `N (u, κ) = |n (i ω, κ)|²` at `u = ω²`. -/
@[expose] def gainNum : List (List ℚ) := sqAbsImagBi H.num

/-- `D (u, κ) = |d (i ω, κ)|²` at `u = ω²`. -/
@[expose] def gainDen : List (List ℚ) := sqAbsImagBi H.den

private theorem sEval_imag (P : List (List ℚ)) (κ ω : ℝ) :
    sEval P κ ((ω : ℂ) * I) = ((biEval (P.map fun c => (evenOdd c).1) (ω ^ 2) κ : ℝ) : ℂ) +
      (ω : ℂ) * I * ((biEval (P.map fun c => (evenOdd c).2) (ω ^ 2) κ : ℝ) : ℂ) := by
  induction P with
  | nil => simp [sEval]
  | cons c P ih =>
    simp only [sEval, List.foldr_cons] at ih ⊢
    rw [ih, aeval_evenOdd]
    simp only [List.map_cons, biEval_cons, uEval]
    push_cast
    ring

/-- `|f (i ω, κ)|²` is the value of `sqAbsImagBi f` at `(ω², κ)`. -/
theorem normSq_sEval (P : List (List ℚ)) (κ ω : ℝ) :
    normSq (sEval P κ ((ω : ℂ) * I)) = biEval (sqAbsImagBi P) (ω ^ 2) κ := by
  rw [sEval_imag, sqAbsImagBi]
  simp only [biEval_biAdd, biEval_biMul, biEval_biShiftU]
  set a := biEval (P.map fun c => (evenOdd c).1) (ω ^ 2) κ
  set b := biEval (P.map fun c => (evenOdd c).2) (ω ^ 2) κ
  rw [show (a : ℂ) + (ω : ℂ) * I * (b : ℂ) = ⟨a, ω * b⟩ by apply Complex.ext <;> simp,
    normSq_mk]
  ring

/-- **The squared gain** `‖H_κ (i ω)‖² = N (ω², κ) / D (ω², κ)`. -/
theorem sq_norm_eval (κ ω : ℝ) :
    ‖H.eval κ ((ω : ℂ) * I)‖ ^ 2 = biEval H.gainNum (ω ^ 2) κ / biEval H.gainDen (ω ^ 2) κ := by
  rw [← normSq_eq_norm_sq, eval, normSq_div, gainNum, gainDen, normSq_sEval, normSq_sEval]

/-- The polynomial that `gainLeBox` checks: `γ² D - N`. -/
@[expose] def leGap (γsq : ℚ) : List (List ℚ) := biSub (biSmul γsq H.gainDen) H.gainNum

/-- The polynomial that `gainGeBox` checks: `N - γ² D`. -/
@[expose] def geGap (γsq : ℚ) : List (List ℚ) := biSub H.gainNum (biSmul γsq H.gainDen)

/-- **Upper gain check over a parameter interval.** On the band `B` and for `κ ∈ [κ₁, κ₂]`:
`0 ≤ B.lo`, `D > 0` on the subdivision `tD`, and `γ² D - N ≥ 0` on the subdivision `tP`, for
`γsq = γ²`. -/
@[expose] def gainLeBox (B : FreqBand) (k₁ k₂ γsq : ℚ) (tD tP : BoxTree) : Bool :=
  decide (0 ≤ B.lo) && posBox H.gainDen tD k₁ k₂ (B.lo * B.lo) B.sqHi &&
    nonnegBox (H.leGap γsq) tP k₁ k₂ (B.lo * B.lo) B.sqHi

/-- **Lower gain check over a parameter interval.** As `gainLeBox`, with `N - γ² D ≥ 0`. -/
@[expose] def gainGeBox (B : FreqBand) (k₁ k₂ γsq : ℚ) (tD tP : BoxTree) : Bool :=
  decide (0 ≤ B.lo) && posBox H.gainDen tD k₁ k₂ (B.lo * B.lo) B.sqHi &&
    nonnegBox (H.geGap γsq) tP k₁ k₂ (B.lo * B.lo) B.sqHi

variable {H}

/-- The common part of the box checks: `D > 0` and the checked polynomial is nonnegative. -/
private theorem box_facts {B : FreqBand} {k₁ k₂ : ℚ} {tD tP : BoxTree} {P : List (List ℚ)}
    (hlo : 0 ≤ B.lo) (hD : posBox H.gainDen tD k₁ k₂ (B.lo * B.lo) B.sqHi = true)
    (hP : nonnegBox P tP k₁ k₂ (B.lo * B.lo) B.sqHi = true) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {ω : ℝ} (hω : B.Mem ω) :
    0 < biEval H.gainDen (ω ^ 2) κ ∧ 0 ≤ biEval P (ω ^ 2) κ :=
  ⟨biEval_pos_of_posBox hD hκ (FreqBand.sq_mem_bandSet hlo hω),
    biEval_nonneg_of_nonnegBox hP hκ (FreqBand.sq_mem_bandSet hlo hω)⟩

/-- **The denominator does not vanish** on the box of an accepted upper gain check, so the gain
there is not a junk value of division by zero. -/
theorem den_ne_zero_of_gainLeBox {B : FreqBand} {k₁ k₂ γsq : ℚ} {tD tP : BoxTree}
    (h : H.gainLeBox B k₁ k₂ γsq tD tP = true) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {ω : ℝ}
    (hω : B.Mem ω) : sEval H.den κ ((ω : ℂ) * I) ≠ 0 := by
  simp only [gainLeBox, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, hD⟩, hP⟩ := h
  have hpos := (box_facts hlo hD hP hκ hω).1
  rw [gainDen, ← normSq_sEval] at hpos
  exact normSq_pos.1 hpos

/-- **Soundness of the upper gain check**: `‖H_κ (i ω)‖² ≤ γ²` on the box. -/
theorem sq_norm_le_of_gainLeBox {B : FreqBand} {k₁ k₂ γsq : ℚ} {tD tP : BoxTree}
    (h : H.gainLeBox B k₁ k₂ γsq tD tP = true) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {ω : ℝ}
    (hω : B.Mem ω) : ‖H.eval κ ((ω : ℂ) * I)‖ ^ 2 ≤ γsq := by
  simp only [gainLeBox, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, hD⟩, hP⟩ := h
  obtain ⟨hDpos, hP'⟩ := box_facts hlo hD hP hκ hω
  rw [leGap, biEval_biSub, biEval_biSmul, sub_nonneg] at hP'
  rw [sq_norm_eval, div_le_iff₀ hDpos]
  exact hP'

/-- **Soundness of the lower gain check**: `γ² ≤ ‖H_κ (i ω)‖²` on the box. -/
theorem le_sq_norm_of_gainGeBox {B : FreqBand} {k₁ k₂ γsq : ℚ} {tD tP : BoxTree}
    (h : H.gainGeBox B k₁ k₂ γsq tD tP = true) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {ω : ℝ}
    (hω : B.Mem ω) : (γsq : ℝ) ≤ ‖H.eval κ ((ω : ℂ) * I)‖ ^ 2 := by
  simp only [gainGeBox, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, hD⟩, hP⟩ := h
  obtain ⟨hDpos, hP'⟩ := box_facts hlo hD hP hκ hω
  rw [geGap, biEval_biSub, biEval_biSmul, sub_nonneg] at hP'
  rw [sq_norm_eval, le_div_iff₀ hDpos]
  exact hP'

/-- **Upper gain bound** `‖H_κ (i ω)‖ ≤ γ` on the box, from `gainLeBox` with `γ²`. -/
theorem norm_le_of_gainLeBox {B : FreqBand} {k₁ k₂ γ : ℚ} {tD tP : BoxTree} (hγ : 0 ≤ γ)
    (h : H.gainLeBox B k₁ k₂ (γ ^ 2) tD tP = true) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {ω : ℝ}
    (hω : B.Mem ω) : ‖H.eval κ ((ω : ℂ) * I)‖ ≤ γ := by
  have := sq_norm_le_of_gainLeBox h hκ hω
  push_cast at this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by exact_mod_cast hγ) two_ne_zero).1 this

/-- **Lower gain bound** `γ ≤ ‖H_κ (i ω)‖` on the box, from `gainGeBox` with `γ²`. -/
theorem le_norm_of_gainGeBox {B : FreqBand} {k₁ k₂ γ : ℚ} {tD tP : BoxTree} (hγ : 0 ≤ γ)
    (h : H.gainGeBox B k₁ k₂ (γ ^ 2) tD tP = true) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {ω : ℝ}
    (hω : B.Mem ω) : (γ : ℝ) ≤ ‖H.eval κ ((ω : ℂ) * I)‖ := by
  have := le_sq_norm_of_gainGeBox h hκ hω
  push_cast at this
  exact (pow_le_pow_iff_left₀ (by exact_mod_cast hγ) (norm_nonneg _) two_ne_zero).1 this

private theorem sq_ten_rpow (L : ℝ) : ((10 : ℝ) ^ (L / 20)) ^ 2 = (10 : ℝ) ^ (L / 10) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  push_cast
  ring

/-- **Upper gain bound in decibels**: `‖H_κ (i ω)‖ ≤ 10 ^ (L / 20)` on the box, from
`gainLeBox` with a rational `γ²` accepted by `dbLe γ² L`. -/
theorem norm_le_db_of_gainLeBox {B : FreqBand} {k₁ k₂ γsq L : ℚ} {tD tP : BoxTree}
    (h : H.gainLeBox B k₁ k₂ γsq tD tP = true) (hdb : dbLe γsq L = true) {κ : ℝ}
    (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {ω : ℝ} (hω : B.Mem ω) :
    ‖H.eval κ ((ω : ℂ) * I)‖ ≤ (10 : ℝ) ^ ((L : ℝ) / 20) := by
  have h1 := sq_norm_le_of_gainLeBox h hκ hω
  have h2 := (dbLe_eq_true_iff.1 hdb).2
  rw [← sq_ten_rpow] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans h2)

/-- **Lower gain bound in decibels**: `L ≤ 20 log₁₀ ‖H_κ (i ω)‖` on the box, from `gainGeBox`
with a rational `γ²` accepted by `dbGe γ² L`. -/
theorem db_le_of_gainGeBox {B : FreqBand} {k₁ k₂ γsq L : ℚ} {tD tP : BoxTree}
    (h : H.gainGeBox B k₁ k₂ γsq tD tP = true) (hdb : dbGe γsq L = true) {κ : ℝ}
    (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {ω : ℝ} (hω : B.Mem ω) :
    (L : ℝ) ≤ 20 * Real.logb 10 ‖H.eval κ ((ω : ℂ) * I)‖ := by
  have h1 := le_sq_norm_of_gainGeBox h hκ hω
  have h2 := (dbGe_eq_true_iff.1 hdb).2
  rw [← sq_ten_rpow] at h2
  have h3 := (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 (h2.trans h1)
  have hpos : 0 < ‖H.eval κ ((ω : ℂ) * I)‖ := lt_of_lt_of_le (by positivity) h3
  have := (Real.le_logb_iff_rpow_le (by norm_num) hpos).2 h3
  linarith

/-! ### Refutation by a witness -/

variable (H) in
/-- **Witness check.** At the rational point `(κ, ω)`: `κ ∈ [κ₁, κ₂]`, `ω` in the band `B`,
`D (ω², κ) ≠ 0` and `γ² D (ω², κ) < N (ω², κ)`, decided in `ℚ`. -/
@[expose] def violatesLe (B : FreqBand) (k₁ k₂ γsq κ ω : ℚ) : Bool :=
  decide (k₁ ≤ κ ∧ κ ≤ k₂) && B.memRat ω && biEvalQ H.gainDen (ω * ω) κ != 0 &&
    decide (γsq * biEvalQ H.gainDen (ω * ω) κ < biEvalQ H.gainNum (ω * ω) κ)

/-- **Soundness of the witness check**: the point is in the box and `γ² < ‖H_κ (i ω)‖²`. -/
theorem lt_sq_norm_of_violatesLe {B : FreqBand} {k₁ k₂ γsq κ ω : ℚ}
    (h : H.violatesLe B k₁ k₂ γsq κ ω = true) :
    (κ : ℝ) ∈ Icc (k₁ : ℝ) k₂ ∧ B.Mem ω ∧
      (γsq : ℝ) < ‖H.eval κ (((ω : ℝ) : ℂ) * I)‖ ^ 2 := by
  simp only [violatesLe, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, hB⟩, hD⟩, hlt⟩ := h
  have e : ((ω : ℝ)) ^ 2 = ((ω * ω : ℚ) : ℝ) := by push_cast; ring
  refine ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, FreqBand.mem_of_memRat hB, ?_⟩
  rw [sq_norm_eval, e, ← biEvalQ_cast, ← biEvalQ_cast]
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · -- `D` is a squared modulus, so it is not negative.
    exfalso
    have := normSq_nonneg (sEval H.den κ (((ω : ℝ) : ℂ) * I))
    rw [normSq_sEval, e, ← biEvalQ_cast] at this
    have : (0 : ℝ) ≤ biEvalQ H.gainDen (ω * ω) κ := this
    exact absurd (by exact_mod_cast this) (not_le.2 hneg)
  · rw [lt_div_iff₀ (by exact_mod_cast hpos)]
    exact_mod_cast hlt

/-- **Refutation of an upper bound over the box** by an accepted witness. -/
theorem not_forall_sq_norm_le_of_violatesLe {B : FreqBand} {k₁ k₂ γsq κ ω : ℚ}
    (h : H.violatesLe B k₁ k₂ γsq κ ω = true) :
    ¬ ∀ κ ∈ Icc (k₁ : ℝ) k₂, ∀ ω : ℝ, B.Mem ω → ‖H.eval κ ((ω : ℂ) * I)‖ ^ 2 ≤ γsq := by
  obtain ⟨hκ, hω, hlt⟩ := lt_sq_norm_of_violatesLe h
  exact fun hall => absurd (hall _ hκ _ hω) (not_le.2 hlt)

/-- **Refutation of an upper bound in decibels over the box**: an accepted witness for a
rational `γ²` with `10 ^ (L / 10) ≤ γ²` (`dbGe γ² L`) shows that `‖H_κ (i ω)‖ ≤ 10 ^ (L / 20)`
fails at some `κ ∈ [κ₁, κ₂]` and `ω` in the band. -/
theorem not_forall_norm_le_db_of_violatesLe {B : FreqBand} {k₁ k₂ γsq L κ ω : ℚ}
    (h : H.violatesLe B k₁ k₂ γsq κ ω = true) (hdb : dbGe γsq L = true) :
    ¬ ∀ κ ∈ Icc (k₁ : ℝ) k₂, ∀ ω : ℝ, B.Mem ω →
      ‖H.eval κ ((ω : ℂ) * I)‖ ≤ (10 : ℝ) ^ ((L : ℝ) / 20) := by
  obtain ⟨hκ, hω, hlt⟩ := lt_sq_norm_of_violatesLe h
  have h2 := (dbGe_eq_true_iff.1 hdb).2
  rw [← sq_ten_rpow] at h2
  intro hall
  have h3 := pow_le_pow_left₀ (by positivity) (hall _ hκ _ hω) 2
  linarith

end ParamTF

end Cslib.LinearAlgebra
