/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.BoxGainCertificate
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Loop margins over a box of parameters, from partitioned box-gain checks

`CslibFrontier.Algorithms.LinearAlgebra.BoxGainCertificate` certifies one inequality
`γ |Y (i ω)|² < |X (i ω)|²` for every point of a box of parameters and every `ω² ≥ u₀`. The
margin checks of `CslibFrontier.Algorithms.LinearAlgebra.MarginCertificate` read phase and gain
margins of **one** rational loop gain, scaled by one uncertain gain `K`. A loop gain whose poles
and zeros move with several parameters (a switching converter's right-half-plane zero and output
pole with the load current, a post-filter resonance with its components) needs both at once.

## Partitioned checks on a bounded band

A `Kind` is one inequality `γ |Y|² < |X|²` with its Cauchy–Schwarz weights. `partCheck B Ks u₀ u₁
tree` checks a subdivision of the box whose leaves carry band pieces of `u = ω² ∈ [u₀, u₁]`
(`coversOn`), each tagged with one kind of the list `Ks` and checked by `BoxGain.pieceOk`.
`partCheck_sound`: at every box point and every `ω` with `u₀ ≤ ω² ≤ u₁`, **some** kind of the list
holds. The band may be bounded, so a model trusted only below some frequency is checked only there.

## Margin readings of a loop gain `L = N / D`

Signs and circles become gain inequalities between real polynomials:
`|n + a d|² < |n + (a + 2) d|²` says `d ≠ 0` and `Re (n / d) > -(a + 1)` (`re_div_gt_of_normSq_lt`).

* **Phase margin.** With the kinds `|L| < 1`, `|L| > 1` and `|1 + L| > m |L|` (`pmKinds`), every
  gain crossover `‖L‖ = 1` of the band has `|1 + L| > m`, so `|arg (-L)| > arccos (1 - m² / 2)`
  (`arccos_lt_abs_arg_of_partCheck`), the two-sided phase margin `2 arcsin (m / 2)`.
* **Crossover band.** For `L = K N₀ / D` with `K ∈ [k₋, k₊]`, the kinds `k₊² |N₀|² < |D|²` and
  `|D|² / k₋² < |N₀|²` (`gainKinds`) exclude crossovers from the band
  (`norm_ne_one_of_partCheck`).
* **Gain margin.** For `L = K N₀ / (s D′)` with `0 < K ≤ k₊`, the kinds `Im L < 0`, `Im L > 0`,
  `Re L > 0` (independent of `K`) and `k₊² g² |N₀|² < |s D′|²` (`gmKinds`) show that at every
  phase crossover of the band (`Im L = 0`, `Re L < 0`) the gain is `‖L‖ < 1 / g`
  (`norm_lt_of_partCheck_gmKinds`).

As in `MarginCertificate`, margins are frequency statements: they do not show closed-loop
stability without an encirclement count.

## Main definitions

* `Cslib.LinearAlgebra.BoxGain.Kind`, `BoxGain.coversOn`, `BoxGain.partCell`, `BoxGain.partCheck`.
* `BoxGain.ParPoly.sVar`, `BoxGain.ParPoly.const`.
* `BoxGain.pmKinds`, `BoxGain.gainKinds`, `BoxGain.gmKinds`.

## Main results

* `Cslib.LinearAlgebra.BoxGain.partCheck_sound`.
* `BoxGain.arccos_lt_abs_arg_of_partCheck`, `BoxGain.norm_ne_one_of_partCheck`,
  `BoxGain.norm_lt_of_partCheck_gmKinds`.

## References

* S. Skogestad and I. Postlethwaite, *Multivariable Feedback Control*, 2nd ed., Wiley, 2005, §2.4.3:
  a peak `M_T` of `|L / (1 + L)|` gives the phase margin `PM ≥ 2 arcsin (1 / (2 M_T))`; the circle
  condition `|1 + L| > m |L|` is `M_T < 1 / m`.
-/

public section

open Polynomial Complex Set

namespace Cslib.LinearAlgebra.BoxGain

/-! ### Partitioned checks -/

/-- One gain inequality `γ |Y (i ω)|² < |X (i ω)|²` of a partitioned check, with the
Cauchy–Schwarz weight lists its pieces refer to. -/
structure Kind where
  /-- The larger side. -/
  X : ParPoly
  /-- The smaller side. -/
  Y : ParPoly
  /-- The factor of the smaller side. -/
  γ : ℚ
  /-- The weight lists, indexed by `PieceCert.ref`. -/
  W : List Weights

/-- The pieces cover `[u₀, u₁]`: the first starts at `u₀`, each next one where the previous one
ends, until one reaches `u₁`. -/
@[expose] def coversOn (u0 u1 : ℚ) : List PieceCert → Bool
  | [] => false
  | p :: ps => decide (p.lo = u0) && match p.hi with
    | none => false
    | some b => decide (u0 < b) && (decide (u1 ≤ b) || coversOn b u1 ps)

/-- A point of `[u₀, u₁]` lies in a piece of a covering list. -/
theorem exists_piece_on {u0 u1 : ℚ} {ps : List PieceCert} (h : coversOn u0 u1 ps = true)
    {x : ℝ} (hx0 : (u0 : ℝ) ≤ x) (hx1 : x ≤ u1) : ∃ p ∈ ps, x ∈ RealRoot.bandSet p.lo p.hi := by
  induction ps generalizing u0 with
  | nil => simp [coversOn] at h
  | cons p ps ih =>
    simp only [coversOn, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    cases hb : p.hi with
    | none => rw [hb] at h; simp at h
    | some b =>
      rw [hb] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      by_cases hxb : x ≤ b
      · exact ⟨p, by simp, hx0, by simp [hb, hxb]⟩
      · rcases h.2 with h2 | h2
        · exact absurd (hx1.trans (by exact_mod_cast h2)) hxb
        · obtain ⟨q, hq, hqx⟩ := ih h2 (not_le.1 hxb).le
          exact ⟨q, by simp [hq], hqx⟩

/-- The variables of a `ParPoly` have nonnegative anchors and coordinates below `m`. -/
@[expose] def varsOk (F : Frame) (m : ℕ) (P : ParPoly) : Bool :=
  P.all fun t => t.vars.all fun j => decide (0 ≤ F.a j) && decide (F.nu j < m)

/-- The kind read when an index is out of range (never by an accepted check). -/
@[expose] def Kind.dflt : Kind := ⟨[], [], 0, []⟩

/-- The check of a cell `[lo, hi]`: the tagged pieces cover `[u₀, u₁]` and each passes `pieceOk`
for its kind. The tables of each kind are computed once per cell. -/
@[expose] def partCell (B : BoxSpec) (Ks : List Kind) (u0 u1 : ℚ) (pcs : List (ℕ × PieceCert))
    (lo hi : ℕ → ℚ) : Bool :=
  let F := B.frame lo hi
  (List.range B.m).all (fun i => decide (lo i < hi i)) &&
  coversOn u0 u1 (pcs.map Prod.snd) &&
  let Ts := Ks.map fun K => cellTables F K.X K.Y B.m
  pcs.all fun q =>
    decide (q.1 < Ks.length) && decide (0 ≤ (Ks.getD q.1 .dflt).γ) &&
      varsOk F B.m (Ks.getD q.1 .dflt).X && varsOk F B.m (Ks.getD q.1 .dflt).Y &&
      weightsOk (Ks.getD q.1 .dflt).W q.2.ref (Ks.getD q.1 .dflt).X (Ks.getD q.1 .dflt).Y &&
      pieceOk B.m (Ts.getD q.1 (cellTables F Kind.dflt.X Kind.dflt.Y B.m))
        (Ks.getD q.1 .dflt).γ (Ks.getD q.1 .dflt).W q.2

/-- **The partitioned check of a box** on the band `ω² ∈ [u₀, u₁]`. -/
@[expose] def partCheck (B : BoxSpec) (Ks : List Kind) (u0 u1 : ℚ)
    (tree : BoxTree (List (ℕ × PieceCert))) : Bool :=
  tree.check (partCell B Ks u0 u1) (fun _ => 0) (fun _ => 1)

/-- The value of a `ParPoly` depends only on the values of its variables. -/
theorem ParPoly.eval_congr_vars {P : ParPoly} {p p' : ℕ → ℝ}
    (h : ∀ t ∈ P, ∀ j ∈ t.vars, p j = p' j) (z : ℂ) : P.eval p z = P.eval p' z := by
  unfold ParPoly.eval
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [List.map_congr_left (h t ht)]

/-- On a cell, the box point `t` read in the cell's frame. -/
private theorem cell_val {B : BoxSpec} {lo hi : ℕ → ℚ} (hlh : ∀ i < B.m, lo i < hi i)
    {t : ℕ → ℝ} (hx : ∀ i, (lo i : ℝ) ≤ (if i < B.m then t i else 0) ∧
      (if i < B.m then t i else 0) ≤ hi i) :
    ∃ τ : ℕ → ℝ, (∀ i, 0 ≤ τ i ∧ τ i ≤ 1) ∧ ∀ P : ParPoly,
      (∀ s ∈ P, ∀ j ∈ s.vars, (B.frame lo hi).nu j < B.m) → ∀ z : ℂ,
      P.eval ((B.frame lo hi).val τ) z = P.eval (B.val t) z := by
  set x : ℕ → ℝ := fun i => if i < B.m then t i else 0
  refine ⟨fun i => if i < B.m then (x i - lo i) / (hi i - lo i) else 0, fun i => ?_, ?_⟩
  · by_cases hi' : i < B.m
    · have hl : (lo i : ℝ) < hi i := by exact_mod_cast hlh i hi'
      simp only [hi', ite_true]
      constructor
      · exact div_nonneg (by linarith [(hx i).1]) (by linarith)
      · rw [div_le_one (by linarith)]; linarith [(hx i).2]
    · simp [hi']
  · intro P hP z
    apply ParPoly.eval_congr_vars
    intro s hs j hj
    have hj' := hP s hs j hj
    simp only [BoxSpec.frame] at hj'
    have hl : (lo (B.vars.getD j ⟨0, 0⟩).coord : ℝ) < hi (B.vars.getD j ⟨0, 0⟩).coord := by
      exact_mod_cast hlh _ hj'
    simp only [Frame.val, BoxSpec.frame, BoxSpec.val, x, hj', ite_true]
    push_cast
    field_simp
    ring

/-- **Soundness of the partitioned check.** At every box point `0 ≤ t ≤ 1` and every real `ω`
with `u₀ ≤ ω² ≤ u₁`, some kind of the list holds. -/
theorem partCheck_sound {B : BoxSpec} {Ks : List Kind} {u0 u1 : ℚ}
    {tree : BoxTree (List (ℕ × PieceCert))} (h : partCheck B Ks u0 u1 tree = true) {t : ℕ → ℝ}
    (ht : ∀ i < B.m, 0 ≤ t i ∧ t i ≤ 1) {ω : ℝ} (h0 : (u0 : ℝ) ≤ ω ^ 2) (h1 : ω ^ 2 ≤ u1) :
    ∃ K ∈ Ks, K.γ * normSq (K.Y.eval (B.val t) ((ω : ℂ) * I)) <
      normSq (K.X.eval (B.val t) ((ω : ℂ) * I)) := by
  obtain ⟨pcs, lo, hi, hc, hx⟩ := tree.exists_leaf h
    (x := fun i => if i < B.m then t i else 0) fun i => by
      by_cases hi : i < B.m
      · simp [hi, ht i hi]
      · simp [hi]
  simp only [partCell, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hlh, hcov⟩, hpcs⟩ := hc
  obtain ⟨τ, hτ, hval⟩ := cell_val (fun i hi => hlh i (List.mem_range.2 hi)) hx
  obtain ⟨p, hp, hu⟩ := exists_piece_on hcov h0 h1
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨⟨⟨⟨⟨hlen, hγ⟩, hXv⟩, hYv⟩, hw⟩, hok⟩ := hpcs q hq
  set K := Ks.getD q.1 .dflt
  have hK : K ∈ Ks := by
    simp only [K, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.getElem_mem hlen
  have hT : (Ks.map fun K => cellTables (B.frame lo hi) K.X K.Y B.m).getD q.1
      (cellTables (B.frame lo hi) Kind.dflt.X Kind.dflt.Y B.m) =
      cellTables (B.frame lo hi) K.X K.Y B.m := by
    simp only [K, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
      Option.map_some, Option.getD_some]
  rw [hT] at hok
  have hv : ∀ P : ParPoly, varsOk (B.frame lo hi) B.m P = true →
      ∀ s ∈ P, ∀ j ∈ s.vars, 0 ≤ (B.frame lo hi).a j ∧ (B.frame lo hi).nu j < B.m := by
    intro P hP s hs j hj
    simp only [varsOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hP
    exact hP s hs j hj
  have hX := hv _ hXv
  have hY := hv _ hYv
  simp only [weightsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨hl1, hp1⟩, hl2⟩, hp2⟩ := hw
  have := pieceOk_sound (F := B.frame lo hi) (X := K.X) (Y := K.Y) (m := B.m) (W := K.W)
    (pc := q.2) (by exact_mod_cast hγ) hX hY hl1 hp1 hl2 hp2 hok hτ hu
  refine ⟨K, hK, ?_⟩
  rwa [hval K.X fun s hs j hj => (hX s hs j hj).2, hval K.Y fun s hs j hj => (hY s hs j hj).2]
    at this

/-! ### Building blocks of loop gains -/

/-- The polynomial `s`. -/
@[expose] def ParPoly.sVar : ParPoly := [⟨[], [0, 1]⟩]

/-- A rational constant. -/
@[expose] def ParPoly.const (r : ℚ) : ParPoly := [⟨[], [r]⟩]

/-- Concatenation adds the values. -/
theorem ParPoly.eval_append (P Q : ParPoly) (p : ℕ → ℝ) (z : ℂ) :
    (P ++ Q).eval p z = P.eval p z + Q.eval p z := by
  simp [ParPoly.eval, List.map_append, List.sum_append]

theorem ParPoly.eval_sVar (p : ℕ → ℝ) (z : ℂ) : ParPoly.sVar.eval p z = z := by
  simp only [ParPoly.eval, ParPoly.sVar, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.prod_nil, ofReal_one, mul_one, add_zero]
  rw [ofCoeffList_eq_C_headD_add_X_mul_tail]
  simp [ofCoeffList_singleton]

theorem ParPoly.eval_const (r : ℚ) (p : ℕ → ℝ) (z : ℂ) :
    (ParPoly.const r).eval p z = (r : ℂ) := by
  simp only [ParPoly.eval, ParPoly.const, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_nil, ofReal_one, mul_one, add_zero, ofCoeffList_singleton, aeval_C]
  simp

/-- Scaling by a rational constant. -/
theorem ParPoly.eval_const_mul (r : ℚ) (P : ParPoly) (p : ℕ → ℝ) (z : ℂ) :
    ((ParPoly.const r).mul P).eval p z = (r : ℂ) * P.eval p z := by
  rw [ParPoly.eval_mul, ParPoly.eval_const]

/-! ### Real parts and moduli as gain inequalities -/

/-- `|n + a d|² < |n + (a + 2) d|²` says `d ≠ 0` and `Re (n / d) > -(a + 1)`. -/
theorem re_div_gt_of_normSq_lt {n d : ℂ} {a : ℝ}
    (h : normSq (n + (a : ℂ) * d) < normSq (n + ((a + 2 : ℝ) : ℂ) * d)) :
    d ≠ 0 ∧ -(a + 1) < (n / d).re := by
  have hd : d ≠ 0 := by rintro rfl; simp at h
  refine ⟨hd, ?_⟩
  have hn : n = n / d * d := (div_mul_cancel₀ n hd).symm
  set L := n / d
  rw [hn] at h
  have e1 : L * d + (a : ℂ) * d = (L + a) * d := by ring
  have e2 : L * d + ((a + 2 : ℝ) : ℂ) * d = (L + ((a + 2 : ℝ) : ℂ)) * d := by ring
  rw [e1, e2, normSq_mul, normSq_mul] at h
  have h' := lt_of_mul_lt_mul_right h (normSq_nonneg d)
  simp only [normSq_apply, add_re, add_im, ofReal_re, ofReal_im] at h'
  nlinarith

/-- `|n|² < |d|²` or `|d|² < |n|²` rules out `‖n / d‖ = 1`. -/
theorem norm_div_ne_one_of_normSq_lt {n d : ℂ} (h : normSq n < normSq d ∨ normSq d < normSq n) :
    ‖n / d‖ ≠ 1 := by
  intro h1
  by_cases hd : d = 0
  · simp [hd] at h1
  have h2 : normSq (n / d) = 1 := by rw [normSq_eq_norm_sq, h1]; norm_num
  rw [normSq_div, div_eq_one_iff_eq (by simpa using normSq_pos.2 hd)] at h2
  rcases h with h | h <;> linarith

/-- A unit complex number with `Re w < c` has `|arg w| > arccos c`. -/
theorem arccos_lt_abs_arg {w : ℂ} (hw : ‖w‖ = 1) {c : ℝ} (hc : c ≤ 1) (h : w.re < c) :
    Real.arccos c < |arg w| := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hcos : Real.cos |arg w| = w.re := by
    rw [Real.cos_abs, cos_arg hw0, hw, div_one]
  have hre : -1 ≤ w.re := by
    have := abs_re_le_norm w
    rw [hw] at this
    linarith [neg_abs_le w.re]
  rw [← Real.arccos_cos (abs_nonneg _) (abs_arg_le_pi w), hcos]
  exact Real.arccos_lt_arccos hre h hc

/-! ### Phase margin -/

/-- The kinds of a phase-margin check of `L = N / D`: `|L| < 1`, `|L| > 1` and the circle
`|1 + L| > m |L|`. -/
@[expose] def pmKinds (N D : ParPoly) (m : ℚ) (wA wB wP : List Weights) : List Kind :=
  [⟨D, N, 1, wA⟩, ⟨N, D, 1, wB⟩, ⟨D ++ N, N, m ^ 2, wP⟩]

/-- **Phase margin over the box.** If the partitioned check with `pmKinds` passes on
`[u₀, u₁]`, then at every box point every gain crossover `‖N / D‖ = 1` of the band has
`|arg (-N / D)| > arccos (1 - m² / 2)`. -/
theorem arccos_lt_abs_arg_of_partCheck {B : BoxSpec} {N D : ParPoly} {m : ℚ}
    {wA wB wP : List Weights} {u0 u1 : ℚ} {tree : BoxTree (List (ℕ × PieceCert))}
    (h : partCheck B (pmKinds N D m wA wB wP) u0 u1 tree = true) {t : ℕ → ℝ}
    (ht : ∀ i < B.m, 0 ≤ t i ∧ t i ≤ 1) {ω : ℝ} (h0 : (u0 : ℝ) ≤ ω ^ 2) (h1 : ω ^ 2 ≤ u1)
    (hc : ‖N.eval (B.val t) ((ω : ℂ) * I) / D.eval (B.val t) ((ω : ℂ) * I)‖ = 1) :
    Real.arccos (1 - (m : ℝ) ^ 2 / 2) <
      |arg (-(N.eval (B.val t) ((ω : ℂ) * I) / D.eval (B.val t) ((ω : ℂ) * I)))| := by
  obtain ⟨K, hK, hk⟩ := partCheck_sound h ht h0 h1
  set n := N.eval (B.val t) ((ω : ℂ) * I) with hn_def
  set d := D.eval (B.val t) ((ω : ℂ) * I) with hd_def
  refine arccos_lt_abs_arg (by rw [norm_neg, hc]) (by nlinarith [sq_nonneg (m : ℝ)]) ?_
  simp only [pmKinds, List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl
  · exact absurd hc (norm_div_ne_one_of_normSq_lt (Or.inl (by simpa using hk)))
  · exact absurd hc (norm_div_ne_one_of_normSq_lt (Or.inr (by simpa using hk)))
  · simp only [ParPoly.eval_append] at hk
    rw [← hn_def, ← hd_def] at hk
    push_cast at hk
    have hd : d ≠ 0 := by rintro hd; simp [hd] at hc
    have hn : n = n / d * d := (div_mul_cancel₀ n hd).symm
    set L := n / d
    have hLn : normSq L = 1 := by rw [normSq_eq_norm_sq, hc]; norm_num
    rw [hn, normSq_mul, show d + L * d = (1 + L) * d by ring, normSq_mul, hLn] at hk
    have h2 : (m : ℝ) ^ 2 < normSq (1 + L) := by nlinarith [normSq_pos.2 hd]
    rw [normSq_apply] at h2 hLn
    simp only [add_re, one_re, add_im, one_im] at h2
    simp only [neg_re]
    nlinarith

/-! ### Crossover band -/

/-- The kinds that exclude gain crossovers of `L = K N₀ / D` for `K ∈ [k₋, k₊]`:
`k₊² |N₀|² < |D|²` (`|L| < 1`) and `|D|² / k₋² < |N₀|²` (`|L| > 1`). -/
@[expose] def gainKinds (N0 D : ParPoly) (kmin kmax : ℚ) (wA wB : List Weights) : List Kind :=
  [⟨D, N0, kmax ^ 2, wA⟩, ⟨N0, D, 1 / kmin ^ 2, wB⟩]

/-- **No gain crossover in the band.** If the partitioned check with `gainKinds` passes on
`[u₀, u₁]`, then at every box point and every gain `K ∈ [k₋, k₊]`, `‖K N₀ / D‖ ≠ 1` there. -/
theorem norm_ne_one_of_partCheck {B : BoxSpec} {N0 D : ParPoly} {kmin kmax : ℚ}
    {wA wB : List Weights} {u0 u1 : ℚ} {tree : BoxTree (List (ℕ × PieceCert))}
    (h : partCheck B (gainKinds N0 D kmin kmax wA wB) u0 u1 tree = true) (hk0 : 0 < kmin)
    {t : ℕ → ℝ} (ht : ∀ i < B.m, 0 ≤ t i ∧ t i ≤ 1) {ω : ℝ} (h0 : (u0 : ℝ) ≤ ω ^ 2)
    (h1 : ω ^ 2 ≤ u1) {K : ℝ} (hK : (kmin : ℝ) ≤ K ∧ K ≤ kmax) :
    ‖(K : ℂ) * N0.eval (B.val t) ((ω : ℂ) * I) / D.eval (B.val t) ((ω : ℂ) * I)‖ ≠ 1 := by
  obtain ⟨Kd, hKd, hk⟩ := partCheck_sound h ht h0 h1
  set n := N0.eval (B.val t) ((ω : ℂ) * I)
  set d := D.eval (B.val t) ((ω : ℂ) * I)
  have hkpos : (0 : ℝ) < kmin := by exact_mod_cast hk0
  apply norm_div_ne_one_of_normSq_lt
  rw [normSq_mul, normSq_ofReal]
  simp only [gainKinds, List.mem_cons, List.not_mem_nil, or_false] at hKd
  rcases hKd with rfl | rfl
  · left
    push_cast at hk
    have : K * K ≤ (kmax : ℝ) ^ 2 := by nlinarith [hK.1, hK.2]
    nlinarith [normSq_nonneg n]
  · right
    push_cast at hk
    have : (kmin : ℝ) ^ 2 ≤ K * K := by nlinarith [hK.1]
    rw [one_div, inv_mul_lt_iff₀ (by positivity)] at hk
    nlinarith [normSq_nonneg n]

/-! ### Gain margin -/

/-- The kinds of a gain-margin check of `L = K N₀ / (s D′)` with `0 < K ≤ k₊`: `Im L < 0`,
`Im L > 0`, `Re L > 0` and `k₊² g² |N₀|² < |s D′|²` (`|L| < 1 / g`). -/
@[expose] def gmKinds (N0 Dp : ParPoly) (kmax g : ℚ) (wE wJ wF wH : List Weights) :
    List Kind :=
  [⟨N0 ++ Dp, N0 ++ (ParPoly.const (-1)).mul Dp, 1, wE⟩,
    ⟨N0 ++ (ParPoly.const (-1)).mul Dp, N0 ++ Dp, 1, wJ⟩,
    ⟨N0 ++ ParPoly.sVar.mul Dp, N0 ++ (ParPoly.const (-1)).mul (ParPoly.sVar.mul Dp), 1, wF⟩,
    ⟨ParPoly.sVar.mul Dp, N0, (kmax * g) ^ 2, wH⟩]

/-- `L = K N₀ / (i ω D′)` as `K / ω` times a quarter turn of `N₀ / D′`. -/
private theorem im_re_loop {n dp : ℂ} {K ω : ℝ} (hω : ω ≠ 0) :
    ((K : ℂ) * n / ((ω : ℂ) * I * dp)).im = -(K / ω) * (n / dp).re ∧
      ((K : ℂ) * n / ((ω : ℂ) * I * dp)).re = (K / ω) * (n / dp).im := by
  have e : (K : ℂ) * n / ((ω : ℂ) * I * dp) = ((K / ω : ℝ) : ℂ) * (-I * (n / dp)) := by
    by_cases hd : dp = 0
    · simp [hd]
    have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
    push_cast
    field_simp
    ring_nf
    simp [I_sq]
  rw [e]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, neg_re, neg_im, I_re, I_im]
  constructor <;> ring

/-- **Gain margin over the box.** If the partitioned check with `gmKinds` passes on `[u₀, u₁]`,
then at every box point, every gain `0 < K ≤ k₊` and every `ω > 0` of the band where
`L = K N₀ / (i ω D′)` is a negative real number, `‖L‖ < 1 / g`. -/
theorem norm_lt_of_partCheck_gmKinds {B : BoxSpec} {N0 Dp : ParPoly} {kmax g : ℚ}
    {wE wJ wF wH : List Weights} {u0 u1 : ℚ} {tree : BoxTree (List (ℕ × PieceCert))}
    (h : partCheck B (gmKinds N0 Dp kmax g wE wJ wF wH) u0 u1 tree = true) (hg : 0 < g)
    {t : ℕ → ℝ} (ht : ∀ i < B.m, 0 ≤ t i ∧ t i ≤ 1) {ω : ℝ} (hω : 0 < ω)
    (h0 : (u0 : ℝ) ≤ ω ^ 2) (h1 : ω ^ 2 ≤ u1) {K : ℝ} (hK : 0 < K ∧ K ≤ kmax)
    (him : ((K : ℂ) * N0.eval (B.val t) ((ω : ℂ) * I) /
      ((ω : ℂ) * I * Dp.eval (B.val t) ((ω : ℂ) * I))).im = 0)
    (hre : ((K : ℂ) * N0.eval (B.val t) ((ω : ℂ) * I) /
      ((ω : ℂ) * I * Dp.eval (B.val t) ((ω : ℂ) * I))).re < 0) :
    ‖(K : ℂ) * N0.eval (B.val t) ((ω : ℂ) * I) /
      ((ω : ℂ) * I * Dp.eval (B.val t) ((ω : ℂ) * I))‖ < 1 / g := by
  obtain ⟨Kd, hKd, hk⟩ := partCheck_sound h ht h0 h1
  set n := N0.eval (B.val t) ((ω : ℂ) * I) with hn_def
  set dp := Dp.eval (B.val t) ((ω : ℂ) * I) with hdp_def
  obtain ⟨hI, hR⟩ := im_re_loop (K := K) (n := n) (dp := dp) hω.ne'
  have hKω : 0 < K / ω := div_pos hK.1 hω
  simp only [gmKinds, List.mem_cons, List.not_mem_nil, or_false] at hKd
  rcases hKd with rfl | rfl | rfl | rfl
  · simp only [ParPoly.eval_append, ParPoly.eval_const_mul] at hk
    rw [← hn_def, ← hdp_def] at hk
    have := (re_div_gt_of_normSq_lt (a := -1) (n := n) (d := dp)
      (by push_cast at hk ⊢; ring_nf at hk ⊢; linarith)).2
    nlinarith
  · simp only [ParPoly.eval_append, ParPoly.eval_const_mul] at hk
    rw [← hn_def, ← hdp_def] at hk
    have := (re_div_gt_of_normSq_lt (a := -1) (n := n) (d := -dp)
      (by push_cast at hk ⊢; ring_nf at hk ⊢; linarith)).2
    rw [div_neg, neg_re] at this
    nlinarith
  · simp only [ParPoly.eval_append, ParPoly.eval_mul, ParPoly.eval_const,
      ParPoly.eval_sVar] at hk
    rw [← hn_def, ← hdp_def] at hk
    have := (re_div_gt_of_normSq_lt (a := -1) (n := n) (d := (ω : ℂ) * I * dp)
      (by push_cast at hk ⊢; ring_nf at hk ⊢; linarith)).2
    have hre' : ((K : ℂ) * n / ((ω : ℂ) * I * dp)).re = K * (n / ((ω : ℂ) * I * dp)).re := by
      rw [mul_div_assoc, re_ofReal_mul]
    nlinarith
  · simp only [ParPoly.eval_mul, ParPoly.eval_sVar] at hk
    rw [← hn_def, ← hdp_def] at hk
    push_cast at hk
    set d := (ω : ℂ) * I * dp
    have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at hk
    have hKg : (K * g) ^ 2 ≤ ((kmax : ℝ) * g) ^ 2 := by
      have : K * g ≤ (kmax : ℝ) * g := mul_le_mul_of_nonneg_right hK.2 hgpos.le
      exact pow_le_pow_left₀ (mul_nonneg hK.1.le hgpos.le) this 2
    have h2 : (K * g * ‖n‖) ^ 2 < ‖d‖ ^ 2 := by nlinarith [sq_nonneg ‖n‖]
    have h3 : K * g * ‖n‖ < ‖d‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2
    have hd : 0 < ‖d‖ :=
      lt_of_le_of_lt (mul_nonneg (mul_nonneg hK.1.le hgpos.le) (norm_nonneg _)) h3
    rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg hK.1.le, div_lt_iff₀ hd]
    calc K * ‖n‖ = K * g * ‖n‖ / g := by field_simp
      _ < ‖d‖ / g := by gcongr
      _ = 1 / g * ‖d‖ := by ring

end Cslib.LinearAlgebra.BoxGain
