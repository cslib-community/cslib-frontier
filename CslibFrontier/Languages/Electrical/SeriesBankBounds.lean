/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.SeriesBranchBounds

/-!
# Impedance bounds of a parallel bank of series branches, composed from the branches

A **parallel bank** (`Cslib.Electrical.SeriesBank`) is a series R–L branch in parallel with groups
of series R–L–C parts, each group of `m` parts sharing one box of element values
(`Cslib.Electrical.RLBox`, `Cslib.Electrical.RLCBox`). Every part has its own element values in
the box, so the values of the parts of a group are independent parameters. The admittance of the
bank is the sum of the branch admittances (`SeriesBank.admittance`), and its impedance is the
reciprocal.

## The composed bound

On a band `[lo, hi]` the impedance bounds of `Cslib.Electrical.SeriesBranchBounds` enclose the
resistance of each branch in the box's interval `[R₁, R₂]` and its reactance `X` in an interval
`[a, b]`, for every element value of the box. For one resistance `R` the admittance
`1 / (R + i X)` lies on an arc of the circle through `0` and `1 / R`, and for a range of
resistances in the region swept by these arcs. Bounding each branch's
admittance by a rectangle (`ImmittanceBounds.inv`) and adding the rectangles loses the shape of the
arcs; near an anti-resonance, where the branch susceptances cancel, the rectangle sum can reach
`0` although no admissible bank does. So the branches are summed in a **direction** instead: for a
rational `c = c_r + c_i i` with `|c| ≤ 1`,

  `|Y| ≥ Re (c Y) = Σ_b Re (c Y_b)`,

and a lower bound `h_b` on `Re (c Y_b)` over the branch's arc is a lower bound of the sum. For the
branch `1 / (R + i X)`,

  `Re (c / (R + i X)) = (c_r R + c_i X) / (R² + X²) ≥ h` iff
  `(-h R² + c_r R) + (-h X² + c_i X) ≥ 0`.

The two terms depend on different coordinates, so it suffices that the first is at least `m` on
`[R₁, R₂]` and the second at least `-m` on `[a, b]`, for a rational `m`. Both are
quadratics in one variable checked on an interval by rational arithmetic (`quadNonnegOn`: the
end points, and the vertex or the discriminant). For one resistance (`R₁ = R₂`) this is the
quadratic `-h X² + c_i X + (c_r R - h R²) ≥ 0` in `X`. This is `ImmittanceBounds.projInvOk`,
whose soundness
`ImmittanceBounds.Holds.le_re_mul_inv` reads the branch's `ImmittanceBounds` and needs no Sturm
check. A certificate (`SeriesBank.Piece`) splits the band into pieces and gives per piece a
direction `c` and a bound for the series R–L branch and one per group; the piece is accepted if
`γ (h_RL + Σ_g m_g h_g) ≥ 1`. Then `|Y| ≥ 1 / γ` and so `|Z| ≤ γ` on the piece, for every
element value of every part (`SeriesBank.norm_inv_admittance_le`).

The bound holds for the parts' values independently: the per-part enclosures are the same for
all parts of a group, and the sum of `m` equal lower bounds is `m` times one of them, so the
check costs two one-variable quadratics per group and piece, however the parts' values are
chosen. The cost of a check grows linearly with the number of groups and the number of pieces.

## Main definitions

* `Cslib.Electrical.quadNonnegOn`, `Cslib.Electrical.ImmittanceBounds.projInvOk`.
* `Cslib.Electrical.SeriesBank`, its `Mem`, `admittance`, `Piece`, `pieceOk`, `covers` and
  `bandCheck`.

## Main results

* `Cslib.Electrical.quadNonnegOn_spec`.
* `Cslib.Electrical.ImmittanceBounds.Holds.le_re_mul_inv`: the projected lower bound of the
  reciprocal of a value satisfying the bounds.
* `Cslib.Electrical.SeriesBank.norm_inv_admittance_le`: the composed impedance bound of the bank,
  and `Cslib.Electrical.SeriesBank.norm_inv_admittance_le_hz` at `f` hertz in a `FreqBand`.
-/

public section

open Complex Set Finset Cslib.LinearAlgebra

namespace Cslib.Electrical

/-! ### Quadratics on an interval -/

/-- **A quadratic is nonnegative on an interval** `[a, b]` (an absent end is unbounded): it is
nonnegative at the given ends, and
* if `A > 0`: it is increasing from `a` (`2 A a + B ≥ 0`), or decreasing up to `b`
  (`2 A b + B ≤ 0`), or its discriminant `B² - 4 A C` is at most `0`;
* if `A < 0`: both ends are given (a concave function is at least its values at the ends);
* if `A = 0`: the linear function does not decrease towards an absent end, and is a nonnegative
  constant if both ends are absent. -/
@[expose] def quadNonnegOn (A B C : ℚ) (a b : Option ℚ) : Bool :=
  let q (x : ℚ) : ℚ := A * x ^ 2 + B * x + C
  a.all (fun x => decide (0 ≤ q x)) && b.all (fun x => decide (0 ≤ q x)) &&
    if 0 < A then
      a.any (fun x => decide (0 ≤ 2 * A * x + B)) || b.any (fun x => decide (2 * A * x + B ≤ 0)) ||
        decide (B * B ≤ 4 * A * C)
    else if A < 0 then a.isSome && b.isSome
    else (a.isSome || decide (B ≤ 0)) && (b.isSome || decide (0 ≤ B)) &&
      (a.isSome || b.isSome || decide (0 ≤ C))

/-- **Soundness of `quadNonnegOn`**: `A x² + B x + C ≥ 0` for every real `x` of the interval. -/
theorem quadNonnegOn_spec {A B C : ℚ} {a b : Option ℚ} (h : quadNonnegOn A B C a b = true)
    {x : ℝ} (ha : ∀ y ∈ a, (y : ℝ) ≤ x) (hb : ∀ y ∈ b, x ≤ (y : ℝ)) :
    0 ≤ (A : ℝ) * x ^ 2 + B * x + C := by
  simp only [quadNonnegOn, Bool.and_eq_true, Option.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hqa, hqb⟩, h⟩ := h
  have hqa' : ∀ y ∈ a, 0 ≤ (A : ℝ) * (y : ℝ) ^ 2 + B * y + C := fun y hy => by
    exact_mod_cast hqa y hy
  have hqb' : ∀ y ∈ b, 0 ≤ (A : ℝ) * (y : ℝ) ^ 2 + B * y + C := fun y hy => by
    exact_mod_cast hqb y hy
  split_ifs at h with hA hA'
  · have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
    simp only [Bool.or_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨y, hy, hv⟩ | ⟨y, hy, hv⟩) | hd
    · have hv' : (0 : ℝ) ≤ 2 * A * y + B := by exact_mod_cast hv
      nlinarith [ha y hy, hqa' y hy, sq_nonneg (x - y)]
    · have hv' : (2 * A * y + B : ℝ) ≤ 0 := by exact_mod_cast hv
      nlinarith [hb y hy, hqb' y hy, sq_nonneg (x - y)]
    · have hd' : (B : ℝ) * B ≤ 4 * A * C := by exact_mod_cast hd
      nlinarith [sq_nonneg (2 * (A : ℝ) * x + B)]
  · have hA0 : (A : ℝ) < 0 := by exact_mod_cast hA'
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨y, rfl⟩, ⟨z, rfl⟩⟩ := h
    have h1 := ha y rfl
    have h2 := hb z rfl
    -- `(z - y) q(x) = (z - x) q(y) + (x - y) q(z) - A (x - y) (z - x) (z - y)`
    rcases (h1.trans h2).lt_or_eq with hyz | hyz
    · have : 0 ≤ ((z : ℝ) - y) * ((A : ℝ) * x ^ 2 + B * x + C) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h2) (hqa' y rfl),
          mul_nonneg (sub_nonneg.2 h1) (hqb' z rfl),
          mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 (h1.trans h2))]
      exact (mul_nonneg_iff_of_pos_left (sub_pos.2 hyz)).1 this
    · rw [le_antisymm (hyz ▸ h2) h1]; exact hqa' y rfl
  · have hA0 : (A : ℝ) = 0 := by exact_mod_cast le_antisymm (not_lt.1 hA) (not_lt.1 hA')
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hla, hlb⟩, hc⟩ := h
    rw [hA0] at hqa' hqb' ⊢
    simp only [zero_mul, zero_add] at hqa' hqb' ⊢
    rcases a with _ | y <;> rcases b with _ | z <;>
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, false_or] at hla hlb hc
    · have hB : (B : ℝ) = 0 := by exact_mod_cast le_antisymm hla hlb
      have hC : (0 : ℝ) ≤ C := by exact_mod_cast hc
      rw [hB, zero_mul, zero_add]; exact hC
    · have hB : (B : ℝ) ≤ 0 := by exact_mod_cast hla
      nlinarith [hqb' z rfl, hb z rfl]
    · have hB : (0 : ℝ) ≤ B := by exact_mod_cast hlb
      nlinarith [hqa' y rfl, ha y rfl]
    · rcases le_total 0 (B : ℝ) with hB | hB <;>
        nlinarith [hqa' y rfl, hqb' z rfl, ha y rfl, hb z rfl]

/-! ### The projected reciprocal -/

/-- The real part of `c / z`: `Re (c z⁻¹) = (c_r Re z + c_i Im z) / |z|²`. -/
private theorem re_mul_inv (cr ci : ℝ) (z : ℂ) :
    ((⟨cr, ci⟩ : ℂ) * z⁻¹).re = (cr * z.re + ci * z.im) / (z.re ^ 2 + z.im ^ 2) := by
  simp only [mul_re, inv_re, inv_im, normSq_apply]
  rw [show z.re ^ 2 + z.im ^ 2 = z.re * z.re + z.im * z.im by ring]
  ring

namespace ImmittanceBounds

/-- **A projected lower bound of the reciprocal**: `E` bounds the real part in `[R₁, R₂]` with
`R₁ > 0` and the imaginary part by `imLo` and `imHi` (absent means unbounded). Since
`Re (c / z) ≥ h` iff `(-h R² + c_r R) + (-h X² + c_i X) ≥ 0` for `z = R + i X`, and the two
terms depend on different coordinates, it suffices that the first is at least `m` on
`[R₁, R₂]` and the second at least `-m` on the interval of `X`, for one rational `m`. The
candidate `m` is the smaller end value of `-h R² + c_r R` if `h ≥ 0` (the function is concave),
and its value at the vertex clamped to `[R₁, R₂]` otherwise; both checks are done with
`quadNonnegOn`, so soundness does not depend on this choice. Then `Re (c / z) ≥ h` for
`c = c_r + c_i i`
(`Holds.le_re_mul_inv`). For `R₁ = R₂ = R` the first check is trivial and the second is
`-h X² + c_i X + (c_r R - h R²) ≥ 0`. -/
@[expose] def projInvOk (E : ImmittanceBounds) (cr ci h : ℚ) : Bool :=
  match E.reLo, E.reHi with
  | some R₁, some R₂ =>
    let r (x : ℚ) : ℚ := -h * x ^ 2 + cr * x
    let m := if -h ≤ 0 then min (r R₁) (r R₂) else r (max R₁ (min R₂ (-cr / (2 * -h))))
    decide (0 < R₁) && quadNonnegOn (-h) cr (-m) (some R₁) (some R₂) &&
      quadNonnegOn (-h) ci m E.imLo E.imHi
  | _, _ => false

/-- The two checks of `projInvOk`, for any split `m`, give `h ≤ Re (c / z)`. -/
private theorem le_re_mul_inv_of_split {E : ImmittanceBounds} {z : ℂ} {cr ci h R₁ R₂ m : ℚ}
    (hre₁ : (R₁ : ℝ) ≤ z.re) (hre₂ : z.re ≤ R₂) (h3 : ∀ a ∈ E.imLo, (a : ℝ) ≤ z.im)
    (h4 : ∀ b ∈ E.imHi, z.im ≤ b) (hR : 0 < R₁)
    (hq₁ : quadNonnegOn (-h) cr (-m) (some R₁) (some R₂) = true)
    (hq₂ : quadNonnegOn (-h) ci m E.imLo E.imHi = true) :
    (h : ℝ) ≤ ((⟨cr, ci⟩ : ℂ) * z⁻¹).re := by
  have hR' : (0 : ℝ) < R₁ := by exact_mod_cast hR
  have hQ₁ := quadNonnegOn_spec hq₁ (x := z.re) (fun y hy => by cases hy; exact hre₁)
    (fun y hy => by cases hy; exact hre₂)
  have hQ₂ := quadNonnegOn_spec hq₂ (x := z.im) h3 h4
  push_cast at hQ₁ hQ₂
  rw [re_mul_inv, le_div_iff₀ (by nlinarith [sq_nonneg z.im])]
  nlinarith

/-- **Soundness of `projInvOk`**: if `z` satisfies `E` and `projInvOk` accepts `h` in the
direction `c = c_r + c_i i`, then `h ≤ Re (c / z)`. -/
theorem Holds.le_re_mul_inv {E : ImmittanceBounds} {z : ℂ} (hz : E.Holds z) {cr ci h : ℚ}
    (hc : E.projInvOk cr ci h = true) : (h : ℝ) ≤ ((⟨cr, ci⟩ : ℂ) * z⁻¹).re := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hz
  unfold projInvOk at hc
  rcases hlo : E.reLo with _ | R₁ <;> rcases hhi : E.reHi with _ | R₂ <;>
    simp only [hlo, hhi, Bool.false_eq_true] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hR, hq₁⟩, hq₂⟩ := hc
  exact le_re_mul_inv_of_split (h1 R₁ (by rw [hlo]; rfl)) (h2 R₂ (by rw [hhi]; rfl)) h3 h4 hR
    hq₁ hq₂

end ImmittanceBounds

/-! ### Parallel banks -/

/-- A **parallel bank of series branches**: one series R–L branch with element values in the box
`rl`, in parallel with groups `(m, P)` of `m` series R–L–C parts, each with its own element values
in the box `P`. -/
structure SeriesBank where
  /-- The box of the series R–L branch. -/
  rl : RLBox
  /-- The groups: the number of parts and their common box. -/
  groups : List (ℕ × RLCBox)

namespace SeriesBank

/-- The group number `g`, or an empty group past the end. -/
@[expose] def group (M : SeriesBank) (g : ℕ) : ℕ × RLCBox :=
  M.groups.getD g (0, ⟨⟨0, 0, 0, 0⟩, 0, 0⟩)

/-- The element values are in the boxes: `(Rv, Lv)` for the R–L branch, and `(R g j, L g j,
C g j)` for part `j` of group `g`. -/
@[expose] def Mem (M : SeriesBank) (Rv Lv : ℝ) (R L C : ℕ → ℕ → ℝ) : Prop :=
  M.rl.Mem Rv Lv ∧
    ∀ g < M.groups.length, ∀ j < (M.group g).1, (M.group g).2.Mem (R g j) (L g j) (C g j)

/-- The **admittance** of the bank at `s = i ω`: the reciprocal of the R–L impedance plus the
reciprocals of the R–L–C impedances of all parts. -/
@[expose] noncomputable def admittance (M : SeriesBank) (Rv Lv : ℝ) (R L C : ℕ → ℕ → ℝ)
    (ω : ℝ) : ℂ :=
  (seriesRLImpedance Rv Lv (ω * I))⁻¹ + ∑ g ∈ range M.groups.length,
    ∑ j ∈ range (M.group g).1, (seriesRLCImpedance (R g j) (L g j) (C g j) (ω * I))⁻¹

/-- A **piece** of a band certificate: the band `[lo, hi]`, the direction `c = c_r + c_i i`, the
bound `hv` for the R–L branch and one bound per group (`hs`, indexed as `groups`). -/
structure Piece where
  /-- The lower edge. -/
  lo : ℚ
  /-- The upper edge. -/
  hi : ℚ
  /-- The real part of the direction. -/
  cr : ℚ
  /-- The imaginary part of the direction. -/
  ci : ℚ
  /-- The bound for the R–L branch. -/
  hv : ℚ
  /-- The bounds of one part of each group. -/
  hs : List ℚ

/-- The band of a piece. -/
@[expose] def Piece.band (p : Piece) : FreqBand := ⟨p.lo, some p.hi⟩

/-- **A piece is accepted** for `|Z| ≤ γ`: `0 ≤ lo`, `|c| ≤ 1`, valid boxes, each bound accepted
by `projInvOk` on the closed-form impedance bounds of its box on the piece, and
`γ (hv + Σ_g m_g h_g) ≥ 1`. -/
@[expose] def pieceOk (M : SeriesBank) (γ : ℚ) (p : Piece) : Bool :=
  decide (0 ≤ p.lo) && decide (p.cr * p.cr + p.ci * p.ci ≤ 1) && M.rl.valid &&
    (M.rl.impedanceBounds p.band).projInvOk p.cr p.ci p.hv &&
    (List.range M.groups.length).all (fun g => (M.group g).2.valid &&
      ((M.group g).2.impedanceBounds p.band).projInvOk p.cr p.ci (p.hs.getD g 0)) &&
    decide (1 ≤ γ * (p.hv +
      ((List.range M.groups.length).map fun g => ((M.group g).1 : ℚ) * p.hs.getD g 0).sum))

/-- **The pieces cover `[a, b]`**: the first starts at or below `a`, and either it reaches `b` or
the rest cover `[hi, b]`. -/
@[expose] def covers : List Piece → ℚ → ℚ → Bool
  | [], _, _ => false
  | p :: ps, a, b => decide (p.lo ≤ a) && (decide (b ≤ p.hi) || covers ps p.hi b)

private theorem exists_piece : ∀ {ps : List Piece} {a b : ℚ}, covers ps a b = true →
    ∀ {ω : ℝ}, (a : ℝ) ≤ ω → ω ≤ b → ∃ p ∈ ps, (p.lo : ℝ) ≤ ω ∧ ω ≤ p.hi
  | [], _, _, h, _, _, _ => by simp [covers] at h
  | p :: ps, a, b, h, ω, ha, hb => by
    simp only [covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlo, h⟩ := h
    have hlo' : (p.lo : ℝ) ≤ ω := (by exact_mod_cast hlo : (p.lo : ℝ) ≤ a).trans ha
    by_cases hω : ω ≤ p.hi
    · exact ⟨p, List.mem_cons_self, hlo', hω⟩
    · rcases h with h | h
      · exact absurd (hb.trans (by exact_mod_cast h)) hω
      · obtain ⟨q, hq, hq'⟩ := exists_piece h (not_le.1 hω).le hb
        exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

/-- **The band check** for `|Z| ≤ γ` on `[lo, hi]`: `γ > 0`, the pieces cover the band and each
is accepted. -/
@[expose] def bandCheck (M : SeriesBank) (γ lo hi : ℚ) (ps : List Piece) : Bool :=
  decide (0 < γ) && covers ps lo hi && ps.all (M.pieceOk γ)

/-- `‖c z‖ ≤ ‖z‖` for `|c| ≤ 1`, and `Re w ≤ ‖w‖`. -/
private theorem re_le_norm_of_mul {cr ci : ℚ} (hc : cr * cr + ci * ci ≤ 1) (z : ℂ) :
    ((⟨cr, ci⟩ : ℂ) * z).re ≤ ‖z‖ := by
  have hc' : ‖(⟨cr, ci⟩ : ℂ)‖ ≤ 1 := by
    have : ‖(⟨cr, ci⟩ : ℂ)‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]; exact_mod_cast hc
    nlinarith [norm_nonneg (⟨cr, ci⟩ : ℂ)]
  calc ((⟨cr, ci⟩ : ℂ) * z).re ≤ ‖(⟨cr, ci⟩ : ℂ) * z‖ := re_le_norm _
    _ = ‖(⟨cr, ci⟩ : ℂ)‖ * ‖z‖ := norm_mul _ _
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hc' (norm_nonneg z)
    _ = ‖z‖ := one_mul _

/-- **The projection of the bank on one piece**: if `projInvOk` accepts the piece's bounds, then
at every `ω > 0` of the piece and every element value of the boxes,
`Re (c Y) ≥ hv + Σ_g m_g h_g`. -/
private theorem le_re_mul_admittance {M : SeriesBank} {p : Piece} (hlo : 0 ≤ p.lo)
    (hv : M.rl.valid = true) (hpv : (M.rl.impedanceBounds p.band).projInvOk p.cr p.ci p.hv = true)
    (hgs : ∀ g < M.groups.length, (M.group g).2.valid = true ∧
      ((M.group g).2.impedanceBounds p.band).projInvOk p.cr p.ci (p.hs.getD g 0) = true)
    {Rv Lv : ℝ} {R L C : ℕ → ℕ → ℝ} (hm : M.Mem Rv Lv R L C) {ω : ℝ} (h0 : 0 < ω)
    (hω : p.band.Mem ω) :
    ((p.hv + ((List.range M.groups.length).map fun g =>
        ((M.group g).1 : ℚ) * p.hs.getD g 0).sum : ℚ) : ℝ) ≤
      ((⟨p.cr, p.ci⟩ : ℂ) * M.admittance Rv Lv R L C ω).re := by
  have hB : (0 : ℚ) ≤ p.band.lo := hlo
  rw [admittance, mul_add, add_re, Finset.mul_sum, re_sum]
  push_cast
  refine add_le_add ((RLBox.impedance_holds hv hB hm.1 h0.le hω).le_re_mul_inv hpv) ?_
  rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_le_sum fun g hg => ?_
  rw [Finset.mem_range] at hg
  obtain ⟨hvg, hpg⟩ := hgs g hg
  rw [Finset.mul_sum, re_sum, Function.comp_apply]
  push_cast
  calc (((M.group g).1 : ℚ) : ℝ) * ((p.hs.getD g 0 : ℚ) : ℝ)
      = ∑ _j ∈ range (M.group g).1, ((p.hs.getD g 0 : ℚ) : ℝ) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := Finset.sum_le_sum fun j hj =>
        (RLCBox.impedance_holds hvg (hm.2 g hg j (Finset.mem_range.1 hj)) h0
          hω).le_re_mul_inv hpg

/-- **The composed impedance bound of the bank**: if the band check accepts the pieces for
`|Z| ≤ γ` on `[lo, hi]`, then at every `ω > 0` in `[lo, hi]` and for every element value of every
part in its box, the impedance `1 / Y` of the bank has modulus at most `γ`, the reciprocal of
`|Y| ≥ 1 / γ`. -/
theorem norm_inv_admittance_le {M : SeriesBank} {γ lo hi : ℚ} {ps : List Piece}
    (h : M.bandCheck γ lo hi ps = true) {Rv Lv : ℝ} {R L C : ℕ → ℕ → ℝ}
    (hm : M.Mem Rv Lv R L C) {ω : ℝ} (h0 : 0 < ω) (hlo : (lo : ℝ) ≤ ω) (hhi : ω ≤ hi) :
    ‖(M.admittance Rv Lv R L C ω)⁻¹‖ ≤ γ := by
  simp only [bandCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hγ, hcov⟩, hps⟩ := h
  obtain ⟨p, hp, hplo, hphi⟩ := exists_piece hcov hlo hhi
  have hpk := hps p hp
  have hω : p.band.Mem ω := ⟨by rwa [abs_of_pos h0], fun b hb => by
    simp only [Piece.band, Option.mem_def, Option.some.injEq] at hb
    subst hb; rwa [abs_of_pos h0]⟩
  simp only [pieceOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at hpk
  obtain ⟨⟨⟨⟨⟨hplo', hc⟩, hv⟩, hpv⟩, hgs⟩, hγs⟩ := hpk
  have hsum := le_re_mul_admittance hplo' hv hpv hgs hm h0 hω
  have hγr : (0 : ℝ) < γ := by exact_mod_cast hγ
  have hY : 1 / (γ : ℝ) ≤ ‖M.admittance Rv Lv R L C ω‖ := by
    have h1 : (1 / γ : ℚ) ≤ p.hv + ((List.range M.groups.length).map fun g =>
        ((M.group g).1 : ℚ) * p.hs.getD g 0).sum := by
      rw [div_le_iff₀ hγ]; linarith
    exact (by exact_mod_cast h1 : _ ≤ _).trans (hsum.trans (re_le_norm_of_mul hc _))
  rw [norm_inv]
  calc ‖M.admittance Rv Lv R L C ω‖⁻¹ ≤ (1 / (γ : ℝ))⁻¹ := inv_anti₀ (by positivity) hY
    _ = γ := by rw [one_div, inv_inv]

/-- **The composed impedance bound at `f` hertz**: `norm_inv_admittance_le` at the angular
frequency `ω = 2 π f`, for `f > 0` with `ω` in the band `[lo, hi]` of the check. -/
theorem norm_inv_admittance_le_hz {M : SeriesBank} {γ lo hi : ℚ} {ps : List Piece}
    (h : M.bandCheck γ lo hi ps = true) {Rv Lv : ℝ} {R L C : ℕ → ℕ → ℝ}
    (hm : M.Mem Rv Lv R L C) {f : ℝ} (hf : 0 < f)
    (hB : (⟨lo, some hi⟩ : FreqBand).Mem (2 * Real.pi * f)) :
    ‖(M.admittance Rv Lv R L C (2 * Real.pi * f))⁻¹‖ ≤ γ := by
  have hω : 0 < 2 * Real.pi * f := by positivity
  obtain ⟨h₁, h₂⟩ := hB
  rw [abs_of_pos hω] at h₁ h₂
  exact norm_inv_admittance_le h hm hω h₁ (h₂ hi rfl)

end SeriesBank

end Cslib.Electrical
