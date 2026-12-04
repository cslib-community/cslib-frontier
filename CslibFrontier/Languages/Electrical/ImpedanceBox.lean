/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.SeriesBankBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Impedance-box elements and the attenuation of an L-section over every impedance in the box

Some parts are specified by a table of impedances rather than by element values: a ferrite bead's
datasheet lists its resistance `R (f)` and reactance `X (f)` at a few frequencies, each with a
tolerance. Such a part is modelled here as an **impedance-box element**: a function `Z : ℝ → ℂ`
of the frequency about which only a table (`Cslib.Electrical.ImpedanceTable`) is known. Each row
of the table is a band and a region (`Cslib.Electrical.ZRegion`), a rectangle
`R ∈ [R₁, R₂]`, `X ∈ [X₁, X₂]` or a disc `|Z - z₀| ≤ r`, and `ImpedanceTable.Holds T Z` says that
`Z f` lies in the region of every row whose band contains `f`. Nothing else is assumed about `Z`:
it need not be continuous, rational or realizable by a network, so a statement proved for every
such `Z` holds for every part that meets the table.

`ImpedanceTable.ofPoints tol pts` builds a rectangle table from a point table of
`ImpedancePoint`s `(f, R, X)`: the row of `[f_k, f_{k+1}]` is the smallest rectangle that
contains `R (1 - tol)`, `R (1 + tol)`, `X (1 - tol)` and `X (1 + tol)` for both end points. That
the impedance stays in this hull between the listed frequencies is an assumption about the part,
stated by the table; it is not proved from the points. The step function of the points meets the
table (`ImpedanceTable.ofPoints_holds_stepImpedance`), so the assumption is never vacuous.

## The L-section

A series impedance `z` from the input node to the output node, and at the output node a shunt
impedance `z_c` in parallel with a conductance `g` (for example a decoupling capacitor and a
resistive load). With `i_c` the current of `z_c`, the phasors at one frequency satisfy
(`Cslib.Electrical.LSection`)

  `v_out = z_c i_c`, `v_in = v_out + z (i_c + g v_out)`,

so `v_in = D i_c` with `D = z_c + z (1 + g z_c)`. If `‖z_c‖ ≤ H` and, for a rational direction
`c = c_r + c_i i` with `|c| ≤ 1`, `γ Re (c D) ≥ H` with `γ ≥ 0`, then
`‖v_out‖ ≤ H ‖i_c‖ ≤ γ Re (c D) ‖i_c‖ ≤ γ ‖v_in‖` (`Cslib.Electrical.LSection.norm_le`). No
division appears, so the statement also covers `z_c = 0` and needs no invertibility.

`Re (c D)` is affine in each of `Re z`, `Im z`, `Re z_c` and `Im z_c` separately (multiaffine), so
its least value over a product of four intervals is attained at one of the 16 corners
(`Cslib.Electrical.le_of_corners₄`). `Cslib.Electrical.lsectionOk` evaluates the corners exactly
over `ℚ`, with `z` in a rectangle of the table and `z_c` in the rectangle of an
`ImmittanceBounds` (for example `RLCBox.impedanceBounds` of
`CslibFrontier.Languages.Electrical.SeriesBranchBounds`, which encloses a capacitor with its ESR
and ESL for every element value of a tolerance box and every frequency of a band). For a disc
`|z - z₀| ≤ r`, the corners of the 2-variable function `Re (c (z_c + z₀ (1 + g z_c)))` are
lowered by `r` times a bound on `‖1 + g z_c‖`.

## Band checks

`Cslib.Electrical.lsectionBandCheck` checks a list of pieces (`Cslib.Electrical.LPiece`): bands
`[lo, hi]` with `0 < lo` that cover the band of the statement, each naming the table row whose
band contains it and a direction. The shunt bounds are computed from the piece's band by a
function `shunt`, sound by hypothesis. `Cslib.Electrical.norm_le_of_lsectionBandCheck` is the
result: for every impedance-box element meeting the table, every shunt impedance meeting the
shunt bounds and every frequency of the band, `‖v_out‖ ≤ γ ‖v_in‖`.

Tables usually list frequencies in hertz while element impedances are functions of the angular
frequency `ω = 2 π f`. `FreqBand.ofHertz` widens a band in hertz to a band of angular frequencies
with rational edges, by `3.141592 < π < 3.141593` (`FreqBand.mem_ofHertz`).

## Main definitions

* `Cslib.Electrical.ZRegion`, `Cslib.Electrical.ImpedanceRow`, `Cslib.Electrical.ImpedanceTable`,
  `ImpedanceTable.Holds`, `Cslib.Electrical.ImpedancePoint`, `ImpedanceTable.ofPoints`.
* `Cslib.Electrical.LSection`, `Cslib.Electrical.lsectionOk`, `Cslib.Electrical.LPiece`,
  `Cslib.Electrical.lsectionBandCheck`.
* `Cslib.LinearAlgebra.FreqBand.ofHertz`.

## Main results

* `Cslib.Electrical.le_of_corners₂`, `Cslib.Electrical.le_of_corners₄`: multiaffine functions on
  boxes.
* `Cslib.Electrical.ImpedanceTable.ofPoints_holds_stepImpedance`: point tables are met.
* `Cslib.Electrical.LSection.norm_le`, `Cslib.Electrical.norm_le_of_lsectionOk`: one frequency.
* `Cslib.Electrical.norm_le_of_lsectionBandCheck`: a band, for every element of the box.
* `Cslib.LinearAlgebra.FreqBand.mem_ofHertz`.
-/

public section

open Complex Set Real

namespace Cslib.LinearAlgebra.FreqBand

/-- **A band in hertz as a band of angular frequencies**: the lower edge times `2 · 3.141592`, the
upper edge times `2 · 3.141593`. If `f` is in `B` then `2 π f` is in `B.ofHertz`
(`mem_ofHertz`). -/
@[expose] def ofHertz (B : FreqBand) : FreqBand :=
  ⟨2 * (3141592 / 1000000) * B.lo, B.hi.map fun h => 2 * (3141593 / 1000000) * h⟩

/-- A frequency `f ≥ 0` in hertz of a band with `0 ≤ lo` gives the angular frequency `2 π f` in
the widened band `B.ofHertz`. -/
theorem mem_ofHertz {B : FreqBand} (hB : 0 ≤ B.lo) {f : ℝ} (hf : 0 ≤ f) (h : B.Mem f) :
    B.ofHertz.Mem (2 * π * f) := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  obtain ⟨hlo, hhi⟩ := h
  rw [abs_of_nonneg hf] at hlo hhi
  have hB' : (0 : ℝ) ≤ B.lo := by exact_mod_cast hB
  refine ⟨?_, fun b hb => ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    simp only [ofHertz]
    push_cast
    nlinarith
  · obtain ⟨h, hh, rfl⟩ := Option.mem_map.1 hb
    have := hhi h hh
    rw [abs_of_nonneg (by positivity)]
    push_cast
    nlinarith

end Cslib.LinearAlgebra.FreqBand

namespace Cslib.Electrical

open Cslib.LinearAlgebra

/-! ### Multiaffine functions on boxes -/

/-- A function that is affine in `t` is at least `g` on `[l, u]` if it is at least `g` at both
ends. -/
theorem le_of_affine {f : ℝ → ℝ} (hf : ∀ t, f t = f 0 + (f 1 - f 0) * t) {l u t g : ℝ}
    (ht : t ∈ Icc l u) (hl : g ≤ f l) (hu : g ≤ f u) : g ≤ f t := by
  rw [hf] at hl hu ⊢
  obtain ⟨h1, h2⟩ := ht
  rcases le_total 0 (f 1 - f 0) with hb | hb <;> nlinarith

/-- **Two variables**: a function affine in each of its two arguments is at least `g` on a
rectangle if it is at least `g` at the four corners. -/
theorem le_of_corners₂ {F : ℝ → ℝ → ℝ} (h₁ : ∀ y t, F t y = F 0 y + (F 1 y - F 0 y) * t)
    (h₂ : ∀ x t, F x t = F x 0 + (F x 1 - F x 0) * t) {l₁ u₁ l₂ u₂ x y g : ℝ}
    (hx : x ∈ Icc l₁ u₁) (hy : y ∈ Icc l₂ u₂)
    (hc : ∀ a ∈ [l₁, u₁], ∀ b ∈ [l₂, u₂], g ≤ F a b) : g ≤ F x y := by
  have hc' (a : ℝ) (ha : a ∈ [l₁, u₁]) : g ≤ F a y :=
    le_of_affine (h₂ a) hy (hc a ha _ (by simp)) (hc a ha _ (by simp))
  exact le_of_affine (f := fun t => F t y) (h₁ y) hx (hc' _ (by simp)) (hc' _ (by simp))

/-- **Four variables**: a function affine in each of its four arguments is at least `g` on a box
if it is at least `g` at the 16 corners. -/
theorem le_of_corners₄ {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h₁ : ∀ y z w t, F t y z w = F 0 y z w + (F 1 y z w - F 0 y z w) * t)
    (h₂ : ∀ x z w t, F x t z w = F x 0 z w + (F x 1 z w - F x 0 z w) * t)
    (h₃ : ∀ x y w t, F x y t w = F x y 0 w + (F x y 1 w - F x y 0 w) * t)
    (h₄ : ∀ x y z t, F x y z t = F x y z 0 + (F x y z 1 - F x y z 0) * t)
    {l₁ u₁ l₂ u₂ l₃ u₃ l₄ u₄ x y z w g : ℝ}
    (hx : x ∈ Icc l₁ u₁) (hy : y ∈ Icc l₂ u₂) (hz : z ∈ Icc l₃ u₃) (hw : w ∈ Icc l₄ u₄)
    (hc : ∀ a ∈ [l₁, u₁], ∀ b ∈ [l₂, u₂], ∀ c ∈ [l₃, u₃], ∀ d ∈ [l₄, u₄], g ≤ F a b c d) :
    g ≤ F x y z w :=
  le_of_corners₂ (F := fun a b => F a b z w) (fun b t => h₁ b z w t) (fun a t => h₂ a z w t) hx hy
    fun a ha b hb => le_of_corners₂ (F := fun c d => F a b c d) (fun d t => h₃ a b d t)
      (fun c t => h₄ a b c t) hz hw (hc a ha b hb)

/-! ### Impedance regions and tables -/

/-- **A region of the complex plane** known to contain an impedance: a rectangle
`R ∈ [rlo, rhi]`, `X ∈ [xlo, xhi]`, or a disc of center `zr + zi i` and radius `r`. -/
inductive ZRegion where
  /-- The rectangle `Re z ∈ [rlo, rhi]`, `Im z ∈ [xlo, xhi]`. -/
  | box (rlo rhi xlo xhi : ℚ)
  /-- The disc `‖z - (zr + zi i)‖ ≤ r`. -/
  | disc (zr zi r : ℚ)
  deriving DecidableEq, Repr

/-- Membership of an impedance in a region. -/
@[expose] def ZRegion.Mem : ZRegion → ℂ → Prop
  | .box rlo rhi xlo xhi, z => z.re ∈ Icc (rlo : ℝ) rhi ∧ z.im ∈ Icc (xlo : ℝ) xhi
  | .disc zr zi r, z => ‖z - ⟨zr, zi⟩‖ ≤ r

/-- **A row of an impedance table**: a band of frequencies and the region of the impedance on
it. -/
structure ImpedanceRow where
  /-- The band of frequencies. -/
  band : FreqBand
  /-- The region containing the impedance at every frequency of the band. -/
  region : ZRegion

/-- **An impedance table**: a list of rows. -/
abbrev ImpedanceTable := List ImpedanceRow

/-- **A point of a vendor-style impedance table**: the typical resistance `R` and reactance `X`
at the frequency `f`. -/
structure ImpedancePoint where
  /-- The frequency. -/
  f : ℚ
  /-- The typical resistance. -/
  R : ℚ
  /-- The typical reactance. -/
  X : ℚ
  deriving DecidableEq, Repr

namespace ImpedanceTable

/-- **An impedance-box element meets the table**: at every frequency `f ≥ 0` of a row's band, the
impedance `Z f` lies in the row's region. -/
@[expose] def Holds (T : ImpedanceTable) (Z : ℝ → ℂ) : Prop :=
  ∀ r ∈ T, ∀ f : ℝ, 0 ≤ f → r.band.Mem f → r.region.Mem (Z f)

/-- The least of `v (1 - tol)` and `v (1 + tol)`. -/
@[expose] def tolLo (tol v : ℚ) : ℚ := min (v * (1 - tol)) (v * (1 + tol))

/-- The greatest of `v (1 - tol)` and `v (1 + tol)`. -/
@[expose] def tolHi (tol v : ℚ) : ℚ := max (v * (1 - tol)) (v * (1 + tol))

/-- The rectangle of the tolerance boxes of two points: the hull of `R (1 - tol)`, `R (1 + tol)`,
`X (1 - tol)` and `X (1 + tol)` over both. -/
@[expose] def hullRegion (tol : ℚ) (p q : ImpedancePoint) : ZRegion :=
  .box (min (tolLo tol p.R) (tolLo tol q.R)) (max (tolHi tol p.R) (tolHi tol q.R))
    (min (tolLo tol p.X) (tolLo tol q.X)) (max (tolHi tol p.X) (tolHi tol q.X))

/-- **A rectangle table from a point table**, frequencies increasing: the row of `[f_k, f_{k+1}]`
is the hull of the tolerance rectangles of both end points (`hullRegion`). -/
@[expose] def ofPoints (tol : ℚ) : List ImpedancePoint → ImpedanceTable
  | p :: q :: ps => ⟨⟨p.f, some q.f⟩, hullRegion tol p q⟩ :: ofPoints tol (q :: ps)
  | _ => []

/-- **The step function of a point table**: at `f`, the typical impedance `R + X i` of the last
listed point at or below `f` (of the first point below the table). -/
@[expose] noncomputable def stepImpedance : List ImpedancePoint → ℝ → ℂ
  | p :: q :: ps, f => if (q.f : ℝ) ≤ f then stepImpedance (q :: ps) f else ⟨p.R, p.X⟩
  | [p], _ => ⟨p.R, p.X⟩
  | [], _ => 0

private theorem tolLo_le (tol v : ℚ) : tolLo tol v ≤ v := by
  unfold tolLo
  rcases le_total 0 (v * tol) with h | h
  · exact min_le_of_left_le (by nlinarith)
  · exact min_le_of_right_le (by nlinarith)

private theorem le_tolHi (tol v : ℚ) : v ≤ tolHi tol v := by
  unfold tolHi
  rcases le_total 0 (v * tol) with h | h
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

private theorem mem_hullRegion (tol : ℚ) {p q : ImpedancePoint} (r : ImpedancePoint)
    (hr : r = p ∨ r = q) : (hullRegion tol p q).Mem ⟨r.R, r.X⟩ := by
  have h1 := tolLo_le tol r.R
  have h2 := le_tolHi tol r.R
  have h3 := tolLo_le tol r.X
  have h4 := le_tolHi tol r.X
  simp only [hullRegion, ZRegion.Mem, Set.mem_Icc]
  rcases hr with rfl | rfl
  · exact ⟨⟨by exact_mod_cast min_le_of_left_le h1, by exact_mod_cast le_max_of_le_left h2⟩,
      by exact_mod_cast min_le_of_left_le h3, by exact_mod_cast le_max_of_le_left h4⟩
  · exact ⟨⟨by exact_mod_cast min_le_of_right_le h1, by exact_mod_cast le_max_of_le_right h2⟩,
      by exact_mod_cast min_le_of_right_le h3, by exact_mod_cast le_max_of_le_right h4⟩

private theorem le_lo_of_mem_ofPoints (tol : ℚ) : ∀ {q : ImpedancePoint} {ps : List ImpedancePoint},
    (q :: ps).IsChain (fun a b => a.f < b.f) → ∀ r ∈ ofPoints tol (q :: ps), q.f ≤ r.band.lo
  | _, [], _, r, hr => by simp [ofPoints] at hr
  | q, q' :: ps, hc, r, hr => by
    rw [List.isChain_cons_cons] at hc
    simp only [ofPoints, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact le_rfl
    · exact hc.1.le.trans (le_lo_of_mem_ofPoints tol hc.2 r hr)

/-- **The table of a point table is met** by its step function, when the frequencies increase
strictly: hypotheses `ImpedanceTable.Holds (ofPoints tol pts) Z` are not vacuous. -/
theorem ofPoints_holds_stepImpedance (tol : ℚ) : ∀ {pts : List ImpedancePoint},
    pts.IsChain (fun a b => a.f < b.f) → (ofPoints tol pts).Holds (stepImpedance pts)
  | [], _ => by simp [Holds, ofPoints]
  | [_], _ => by simp [Holds, ofPoints]
  | p :: q :: ps, hc => by
    intro r hr f hf hfB
    have hc' := List.isChain_cons_cons.1 hc
    simp only [ofPoints, List.mem_cons] at hr
    rcases hr with rfl | hr
    · obtain ⟨-, hhi⟩ := hfB
      have hfq : f ≤ q.f := by
        have := hhi q.f rfl; rwa [abs_of_nonneg hf] at this
      simp only [stepImpedance]
      split_ifs with hq
      · have hfe : f = q.f := le_antisymm hfq hq
        cases ps with
        | nil => exact mem_hullRegion tol q (Or.inr rfl)
        | cons q' ps =>
          have hq' : ¬ ((q'.f : ℝ) ≤ f) := by
            rw [hfe, not_le]; exact_mod_cast (List.isChain_cons_cons.1 hc'.2).1
          simp only [stepImpedance, hq', ite_false]
          exact mem_hullRegion tol q (Or.inr rfl)
      · exact mem_hullRegion tol p (Or.inl rfl)
    · have hlo := le_lo_of_mem_ofPoints tol hc'.2 r hr
      have hqf : (q.f : ℝ) ≤ f := by
        have := hfB.1; rw [abs_of_nonneg hf] at this
        exact (by exact_mod_cast hlo : (q.f : ℝ) ≤ r.band.lo).trans this
      simp only [stepImpedance, hqf, ite_true]
      exact ofPoints_holds_stepImpedance tol hc'.2 r hr f hf hfB

end ImpedanceTable

/-! ### The L-section -/

/-- **The phasors of an L-section** at one frequency: series impedance `z` from the input node to
the output node; at the output, a shunt impedance `zc` carrying the current `ic` in parallel with
the conductance `g`. The series current `ic + g v_out` drops `v_in - v_out` across `z`. -/
@[expose] def LSection (z zc : ℂ) (g : ℚ) (vin vout ic : ℂ) : Prop :=
  vout = zc * ic ∧ vin = vout + z * (ic + g * vout)

/-- The real part of `c D`, `D = z_c + z (1 + g z_c)`, as a polynomial in `R = Re z`,
`X = Im z`, `R_c = Re z_c`, `X_c = Im z_c`. -/
@[expose] def lsectionProj {K : Type*} [CommRing K] (g cr ci R X Rc Xc : K) : K :=
  cr * (Rc + R * (1 + g * Rc) - X * (g * Xc)) - ci * (Xc + R * (g * Xc) + X * (1 + g * Rc))

theorem lsectionProj_cast (g cr ci R X Rc Xc : ℚ) :
    ((lsectionProj g cr ci R X Rc Xc : ℚ) : ℝ) = lsectionProj (g : ℝ) cr ci R X Rc Xc := by
  simp only [lsectionProj]; push_cast; ring

private theorem re_mul_D (g : ℚ) (cr ci : ℝ) (z zc : ℂ) :
    ((⟨cr, ci⟩ : ℂ) * (zc + z * (1 + g * zc))).re =
      lsectionProj (g : ℝ) cr ci z.re z.im zc.re zc.im := by
  simp only [lsectionProj, mul_re, mul_im, add_re, add_im, one_re, one_im, ratCast_re,
    ratCast_im]
  ring

/-- `Re (c w) ≤ ‖w‖` for `|c| ≤ 1`. -/
private theorem re_le_norm_of_mul {cr ci : ℚ} (hc : cr * cr + ci * ci ≤ 1) (w : ℂ) :
    ((⟨cr, ci⟩ : ℂ) * w).re ≤ ‖w‖ := by
  have hc' : ‖(⟨cr, ci⟩ : ℂ)‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk]
    exact_mod_cast (by nlinarith : cr * cr + ci * ci ≤ 1)
  calc ((⟨cr, ci⟩ : ℂ) * w).re ≤ ‖(⟨cr, ci⟩ : ℂ) * w‖ := re_le_norm _
    _ = ‖(⟨cr, ci⟩ : ℂ)‖ * ‖w‖ := norm_mul _ _
    _ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg _) hc'

/-- **The attenuation of an L-section at one frequency**: if `‖zc‖ ≤ H`, `0 ≤ γ`, `|c| ≤ 1` and
`H ≤ γ Re (c D)` with `D = zc + z (1 + g zc)`, then `‖v_out‖ ≤ γ ‖v_in‖`. -/
theorem LSection.norm_le {z zc : ℂ} {g : ℚ} {vin vout ic : ℂ} (h : LSection z zc g vin vout ic)
    {H γ : ℝ} (hH : ‖zc‖ ≤ H) (hγ : 0 ≤ γ) {cr ci : ℚ} (hc : cr * cr + ci * ci ≤ 1)
    (hD : H ≤ γ * ((⟨cr, ci⟩ : ℂ) * (zc + z * (1 + g * zc))).re) :
    ‖vout‖ ≤ γ * ‖vin‖ := by
  obtain ⟨h1, h2⟩ := h
  have hvin : vin = (zc + z * (1 + g * zc)) * ic := by rw [h2, h1]; ring
  rw [h1, hvin, norm_mul, norm_mul]
  have := re_le_norm_of_mul hc (zc + z * (1 + g * zc))
  have hi := norm_nonneg ic
  calc ‖zc‖ * ‖ic‖ ≤ H * ‖ic‖ := mul_le_mul_of_nonneg_right hH hi
    _ ≤ γ * ‖zc + z * (1 + g * zc)‖ * ‖ic‖ :=
      mul_le_mul_of_nonneg_right (hD.trans (mul_le_mul_of_nonneg_left this hγ)) hi
    _ = γ * (‖zc + z * (1 + g * zc)‖ * ‖ic‖) := by ring

/-- The upper bound `max |1 + g a| |1 + g b| + |g| max |c| |d|` of `‖1 + g z_c‖` for
`Re z_c ∈ [a, b]`, `Im z_c ∈ [c, d]`. -/
@[expose] def onePlusBound (g a b c d : ℚ) : ℚ :=
  max |1 + g * a| |1 + g * b| + |g| * max |c| |d|

/-- **The corner check of an L-section on one piece**: `|c| ≤ 1`, `0 ≤ γ`, the shunt bounds `E`
give a rectangle and an upper bound `H` of the modulus, and
* for a rectangle region of `z`: `H ≤ γ Re (c D)` at the 16 corners;
* for a disc `|z - z₀| ≤ r`: `H ≤ γ (Re (c (z_c + z₀ (1 + g z_c))) - r M)` at the four corners
  of `z_c`, with `M = onePlusBound`. -/
@[expose] def lsectionOk (Zr : ZRegion) (E : ImmittanceBounds) (g cr ci γ : ℚ) : Bool :=
  decide (cr * cr + ci * ci ≤ 1) && decide (0 ≤ γ) &&
  match E.reLo, E.reHi, E.imLo, E.imHi, E.absHi with
  | some a, some b, some c, some d, some H =>
    match Zr with
    | .box rlo rhi xlo xhi =>
      [rlo, rhi].all fun R => [xlo, xhi].all fun X => [a, b].all fun Rc => [c, d].all fun Xc =>
        decide (H ≤ γ * lsectionProj g cr ci R X Rc Xc)
    | .disc zr zi r =>
      [a, b].all fun Rc => [c, d].all fun Xc =>
        decide (H ≤ γ * (lsectionProj g cr ci zr zi Rc Xc - r * onePlusBound g a b c d))
  | _, _, _, _, _ => false

/-- `‖1 + g z_c‖ ≤ onePlusBound` on the rectangle. -/
private theorem norm_one_add_le {g a b c d : ℚ} {zc : ℂ} (hre : zc.re ∈ Icc (a : ℝ) b)
    (him : zc.im ∈ Icc (c : ℝ) d) : ‖1 + (g : ℂ) * zc‖ ≤ (onePlusBound g a b c d : ℝ) := by
  have h1 : |1 + (g : ℝ) * zc.re| ≤ max |1 + (g : ℝ) * a| |1 + (g : ℝ) * b| := by
    have := hre.1; have := hre.2
    rcases le_total 0 (g : ℝ) with hg | hg
    · exact abs_le_max_abs_abs (by nlinarith) (by nlinarith)
    · rw [max_comm]; exact abs_le_max_abs_abs (by nlinarith) (by nlinarith)
  have h2 : |zc.im| ≤ max |(c : ℝ)| |(d : ℝ)| := abs_le_max_abs_abs him.1 him.2
  calc ‖1 + (g : ℂ) * zc‖ ≤ |(1 + (g : ℂ) * zc).re| + |(1 + (g : ℂ) * zc).im| :=
        norm_le_abs_re_add_abs_im _
    _ = |1 + (g : ℝ) * zc.re| + |(g : ℝ)| * |zc.im| := by
        simp [abs_mul]
    _ ≤ max |1 + (g : ℝ) * a| |1 + (g : ℝ) * b| + |(g : ℝ)| * max |(c : ℝ)| |(d : ℝ)| := by
        gcongr
    _ = (onePlusBound g a b c d : ℝ) := by simp [onePlusBound]

/-- **The corner check is sound**: if `z` lies in the region, `zc` satisfies the shunt bounds and
`lsectionOk` accepts, then `‖v_out‖ ≤ γ ‖v_in‖` for every phasor solution of the L-section. -/
theorem norm_le_of_lsectionOk {Zr : ZRegion} {E : ImmittanceBounds} {g cr ci γ : ℚ}
    (h : lsectionOk Zr E g cr ci γ = true) {z zc : ℂ} (hz : Zr.Mem z) (hzc : E.Holds zc)
    {vin vout ic : ℂ} (hL : LSection z zc g vin vout ic) : ‖vout‖ ≤ γ * ‖vin‖ := by
  simp only [lsectionOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hγ⟩, h⟩ := h
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := hzc
  rcases ha : E.reLo with _ | a
  · simp [ha] at h
  rcases hb : E.reHi with _ | b
  · simp [ha, hb] at h
  rcases hc' : E.imLo with _ | c
  · simp [ha, hb, hc'] at h
  rcases hd : E.imHi with _ | d
  · simp [ha, hb, hc', hd] at h
  rcases hH : E.absHi with _ | H
  · simp [ha, hb, hc', hd, hH] at h
  simp only [ha, hb, hc', hd, hH] at h
  have hre : zc.re ∈ Icc (a : ℝ) b := ⟨h1 a (by rw [ha]; rfl), h2 b (by rw [hb]; rfl)⟩
  have him : zc.im ∈ Icc (c : ℝ) d := ⟨h3 c (by rw [hc']; rfl), h4 d (by rw [hd]; rfl)⟩
  have hHz : ‖zc‖ ≤ H := h6 H (by rw [hH]; rfl)
  have hγ' : (0 : ℝ) ≤ γ := by exact_mod_cast hγ
  refine hL.norm_le hHz hγ' hc ?_
  rw [re_mul_D]
  cases Zr with
  | box rlo rhi xlo xhi =>
    obtain ⟨hR, hX⟩ := hz
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil,
      or_false, decide_eq_true_eq, forall_eq_or_imp, forall_eq] at h
    refine le_of_corners₄ (F := fun R X Rc Xc => (γ : ℝ) * lsectionProj (g : ℝ) cr ci R X Rc Xc)
      (fun _ _ _ _ => by simp only [lsectionProj]; ring)
      (fun _ _ _ _ => by simp only [lsectionProj]; ring)
      (fun _ _ _ _ => by simp only [lsectionProj]; ring)
      (fun _ _ _ _ => by simp only [lsectionProj]; ring) hR hX hre him ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    have e (R X Rc Xc : ℚ) (hq : H ≤ γ * lsectionProj g cr ci R X Rc Xc) :
        (H : ℝ) ≤ γ * lsectionProj (g : ℝ) cr ci R X Rc Xc := by
      rw [← lsectionProj_cast]; exact_mod_cast hq
    obtain ⟨⟨⟨p1, p2⟩, p3, p4⟩, ⟨p5, p6⟩, p7, p8⟩ := h
    exact ⟨⟨⟨⟨e _ _ _ _ p1.1, e _ _ _ _ p1.2⟩, e _ _ _ _ p2.1, e _ _ _ _ p2.2⟩,
      ⟨e _ _ _ _ p3.1, e _ _ _ _ p3.2⟩, e _ _ _ _ p4.1, e _ _ _ _ p4.2⟩,
      ⟨⟨e _ _ _ _ p5.1, e _ _ _ _ p5.2⟩, e _ _ _ _ p6.1, e _ _ _ _ p6.2⟩,
      ⟨e _ _ _ _ p7.1, e _ _ _ _ p7.2⟩, e _ _ _ _ p8.1, e _ _ _ _ p8.2⟩
  | disc zr zi r =>
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil,
      or_false, decide_eq_true_eq, forall_eq_or_imp, forall_eq] at h
    set M : ℚ := onePlusBound g a b c d
    have hcorner : (H : ℝ) + γ * r * M ≤ γ * lsectionProj (g : ℝ) cr ci zr zi zc.re zc.im := by
      refine le_of_corners₂ (F := fun Rc Xc => (γ : ℝ) * lsectionProj (g : ℝ) cr ci zr zi Rc Xc)
        (fun _ _ => by simp only [lsectionProj]; ring)
        (fun _ _ => by simp only [lsectionProj]; ring) hre him ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      have e (Rc Xc : ℚ) (hq : H ≤ γ * (lsectionProj g cr ci zr zi Rc Xc - r * M)) :
          (H : ℝ) + γ * r * M ≤ γ * lsectionProj (g : ℝ) cr ci zr zi Rc Xc := by
        rw [← lsectionProj_cast]
        have : ((H + γ * r * M : ℚ) : ℝ) ≤ ((γ * lsectionProj g cr ci zr zi Rc Xc : ℚ) : ℝ) := by
          exact_mod_cast (by linarith : H + γ * r * M ≤ γ * lsectionProj g cr ci zr zi Rc Xc)
        push_cast at this
        exact this
      exact ⟨⟨e _ _ h.1.1, e _ _ h.1.2⟩, e _ _ h.2.1, e _ _ h.2.2⟩
    -- the disc offset `δ = z - z₀`
    set z₀ : ℂ := ⟨zr, zi⟩
    have hδ : ‖z - z₀‖ ≤ r := hz
    have hsplit : lsectionProj (g : ℝ) cr ci z.re z.im zc.re zc.im =
        lsectionProj (g : ℝ) cr ci zr zi zc.re zc.im +
          ((⟨cr, ci⟩ : ℂ) * ((z - z₀) * (1 + g * zc))).re := by
      simp only [lsectionProj, z₀, mul_re, mul_im, add_re, add_im, sub_re, sub_im, one_re, one_im,
        ratCast_re, ratCast_im]
      ring
    have hlow : -((r : ℝ) * M) ≤ ((⟨cr, ci⟩ : ℂ) * ((z - z₀) * (1 + g * zc))).re := by
      have h0 := re_le_norm_of_mul hc (-((z - z₀) * (1 + g * zc)))
      rw [mul_neg, neg_re, norm_neg, norm_mul] at h0
      have hM := norm_one_add_le (g := g) hre him
      have : ‖z - z₀‖ * ‖1 + (g : ℂ) * zc‖ ≤ r * M :=
        mul_le_mul hδ hM (norm_nonneg _) ((norm_nonneg _).trans hδ)
      linarith
    rw [hsplit, mul_add]
    nlinarith

/-! ### Band checks -/

/-- **A piece of an L-section band certificate**: the band `[lo, hi]`, the index of the table row
whose band contains it, and the direction `c = cr + ci i`. -/
structure LPiece where
  /-- The lower edge. -/
  lo : ℚ
  /-- The upper edge. -/
  hi : ℚ
  /-- The table row. -/
  row : ℕ
  /-- The real part of the direction. -/
  cr : ℚ
  /-- The imaginary part of the direction. -/
  ci : ℚ
  deriving DecidableEq, Repr

/-- The band of a piece. -/
@[expose] def LPiece.band (p : LPiece) : FreqBand := ⟨p.lo, some p.hi⟩

/-- Whether the band `⟨lo, some hi⟩` lies in the band `B`. -/
@[expose] def FreqBand.subBand (B : FreqBand) (lo hi : ℚ) : Bool :=
  decide (B.lo ≤ lo) && B.hi.all fun h => decide (hi ≤ h)

/-- **A piece is accepted**: `0 < lo ≤ hi`, its table row exists and its band contains the piece,
and `lsectionOk` accepts the row's region with the shunt bounds of the piece's band. -/
@[expose] def LPiece.ok (T : ImpedanceTable) (shunt : FreqBand → ImmittanceBounds) (g γ : ℚ)
    (p : LPiece) : Bool :=
  decide (0 < p.lo) && decide (p.lo ≤ p.hi) &&
  match T[p.row]? with
  | some r => FreqBand.subBand r.band p.lo p.hi && lsectionOk r.region (shunt p.band) g p.cr p.ci γ
  | none => false

/-- **The band check** of `‖v_out‖ ≤ γ ‖v_in‖` on `[lo, hi]`: the pieces cover the band and each
is accepted. -/
@[expose] def lsectionBandCheck (T : ImpedanceTable) (shunt : FreqBand → ImmittanceBounds)
    (g γ lo hi : ℚ) (ps : List LPiece) : Bool :=
  piecesCover LPiece.lo LPiece.hi ps lo hi && ps.all (LPiece.ok T shunt g γ)

/-- **The attenuation of an L-section with an impedance-box element, on a band.** Let `Z` be any
impedance-box element meeting the table `T`, and `Zc` any shunt impedance satisfying
`shunt B` at every frequency of every band `B` with `0 < B.lo`. If the band check accepts, then at
every frequency `f ∈ [lo, hi]` every phasor solution of the L-section with series impedance
`Z f`, shunt impedance `Zc f` and conductance `g` has `‖v_out‖ ≤ γ ‖v_in‖`. -/
theorem norm_le_of_lsectionBandCheck {T : ImpedanceTable} {shunt : FreqBand → ImmittanceBounds}
    {g γ lo hi : ℚ} {ps : List LPiece} (h : lsectionBandCheck T shunt g γ lo hi ps = true)
    {Z Zc : ℝ → ℂ} (hZ : T.Holds Z)
    (hZc : ∀ B : FreqBand, 0 < B.lo → ∀ f : ℝ, 0 ≤ f → B.Mem f → (shunt B).Holds (Zc f))
    {f : ℝ} (hlo : (lo : ℝ) ≤ f) (hhi : f ≤ hi) {vin vout ic : ℂ}
    (hL : LSection (Z f) (Zc f) g vin vout ic) : ‖vout‖ ≤ γ * ‖vin‖ := by
  simp only [lsectionBandCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hcov, hps⟩ := h
  obtain ⟨p, hp, hplo, hphi⟩ := exists_mem_of_piecesCover hcov hlo hhi
  have hpk := hps p hp
  simp only [LPiece.ok, Bool.and_eq_true, decide_eq_true_eq] at hpk
  obtain ⟨⟨hp0, -⟩, hpk⟩ := hpk
  rcases hr : T[p.row]? with _ | r
  · simp [hr] at hpk
  simp only [hr, Bool.and_eq_true] at hpk
  obtain ⟨hsub, hok⟩ := hpk
  have hp0' : (0 : ℝ) < p.lo := by exact_mod_cast hp0
  have hf0 : 0 ≤ f := hp0'.le.trans hplo
  have hfm : p.band.Mem f := ⟨by rwa [abs_of_nonneg hf0], fun b hb => by
    simp only [LPiece.band, Option.mem_def, Option.some.injEq] at hb
    rw [abs_of_nonneg hf0, ← hb]; exact hphi⟩
  have hrm : r.band.Mem f := by
    simp only [FreqBand.subBand, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true] at hsub
    obtain ⟨hs1, hs2⟩ := hsub
    refine ⟨?_, fun b hb => ?_⟩
    · rw [abs_of_nonneg hf0]
      exact (by exact_mod_cast hs1 : (r.band.lo : ℝ) ≤ p.lo).trans hplo
    · rw [abs_of_nonneg hf0]
      exact hphi.trans (by exact_mod_cast hs2 b hb)
  exact norm_le_of_lsectionOk hok (hZ r (List.mem_of_getElem? hr) f hf0 hrm)
    (hZc p.band hp0 f hf0 hfm) hL

end Cslib.Electrical
