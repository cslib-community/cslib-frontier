/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowStep
public import CslibFrontier.Computability.LogSpaceDerandomization.TrueSampleMeans

/-!
# True tables of dense tasks

The true table of a dense task is a sparse random table whose conditional mean is a function of an
exact matrix. Its denominator is the mean of the preparation, which is the same table with another
function of the entries.

## Main definitions

* `rankOf`: the rank of a row of a matrix among the retained terminals.
* `prepTruth`, `mainTruth`: the true preparation and the true table.

## Main results

* `expect_terminal`: the mean of a function of the terminal frame.
* `prepTruth_eq`: the true preparation by a row function.
* `lineScale_mul_mean_mainTruth`: the true account of a dense line.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 7 (preprint, not peer reviewed). The true tables here are those of dense tasks.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression
  NormalizedMoments
open scoped BigOperators

variable {P J : ℕ} [Fact P.Prime]

/-! ### Conditional means -/

/-- The terminal mask of exponent `k`, as a condition on the terminal frame. -/
@[expose] def RowFrame.mask (F : RowFrame P J) (D : ZMod P) (k : ℕ) (A : FrameChannel P 4 1)
    (y : ZMod P) : Prop :=
  frameRetains P 4 (side P k) A (CopyPadding.identifier D F.st y)

open Classical in
theorem frame_nonempty (k : ℕ) (a : ZMod P) :
    ({A : FrameChannel P 4 1 | frameRetains P 4 (side P k) A a} : Finset _).Nonempty := by
  have h := dens_frame (side_le P k) a
  have hpos : (0 : ℝ) < ((side P k : ℕ) / P : ℝ) ^ 4 := gridMass_pos k
  rw [← h] at hpos
  exact dens_pos.1 (by exact_mod_cast hpos)

open Classical in
theorem RowFrame.mask_nonempty (F : RowFrame P J) (D : ZMod P) (k : ℕ) (y : ZMod P) :
    ({A | F.mask D k A y} : Finset (FrameChannel P 4 1)).Nonempty := by
  obtain ⟨A, hA⟩ := frame_nonempty k (CopyPadding.identifier D F.st y)
  exact ⟨A, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hA).2⟩⟩

open Classical in
/-- The mean of a function of the terminal frame, under conditions on the source frame and on the
terminal frame, is taken over the terminal frame. -/
theorem expect_terminal (F : RowFrame P J) (D : ZMod P) (k : ℕ) (f : FrameChannel P 4 1 → ℝ)
    (x y : ZMod P) :
    𝔼 σ ∈ ({σ | F.X D σ x ∧ F.Y D k σ y} : Finset (Environment P J)), f (σ F.terminal) =
      𝔼 A ∈ ({A | F.mask D k A y} : Finset (FrameChannel P 4 1)), f A := by
  let e := terminalSplit (P := P) F.terminal
  let SX : Finset (Spectators P J F.terminal) :=
    {γ | frameRetains P 4 (side P F.u) (γ ⟨F.source, F.ne⟩) (CopyPadding.identifier D F.ss x)}
  have hes (σ : Environment P J) : (e σ).1 ⟨F.source, F.ne⟩ = σ F.source := by
    simp [e, terminalSplit, Equiv.piSplitAt]
  have het (σ : Environment P J) : (e σ).2 = σ F.terminal := by
    simp [e, terminalSplit, Equiv.piSplitAt]
  have hSX : SX.Nonempty := by
    obtain ⟨A, hA⟩ := frame_nonempty F.u (CopyPadding.identifier D F.ss x)
    exact ⟨fun _ => A, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hA).2⟩⟩
  have hstep : 𝔼 σ ∈ ({σ | F.X D σ x ∧ F.Y D k σ y} : Finset (Environment P J)),
      f (σ F.terminal) =
        𝔼 p ∈ SX ×ˢ ({A | F.mask D k A y} : Finset (FrameChannel P 4 1)), f p.2 := by
    refine expect_nbij' e e.symm ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨-, hx, hy⟩ := mem_filter.1 hσ
      refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      · rw [hes]; exact hx
      · rw [het]; exact hy
    · intro p hp
      obtain ⟨hx, hy⟩ := mem_product.1 hp
      have hx' := (mem_filter.1 hx).2
      have hy' := (mem_filter.1 hy).2
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · have := hes (e.symm p)
        rw [Equiv.apply_symm_apply] at this
        rw [this] at hx'
        exact hx'
      · have := het (e.symm p)
        rw [Equiv.apply_symm_apply] at this
        rw [this] at hy'
        exact hy'
    · exact fun σ _ => e.symm_apply_apply σ
    · exact fun p _ => e.apply_symm_apply p
    · exact fun σ _ => by rw [het]
  rw [hstep, expect_product' SX _ fun _ A => f A]
  exact expect_const (M := ℝ) hSX _

/-! ### Dense tables -/

open Classical in
/-- The rank of the row `x` of `G` in units of the rate, among the retained terminals. -/
@[expose] noncomputable def rankOf (F : RowFrame P J) (D : ZMod P) (K : ℕ)
    (G : Matrix (ZMod P) (ZMod P) ℝ) (σ : Environment P J) (x : ZMod P) : ℝ :=
  kthLargest K {z | F.Y D F.a σ z} fun z => G x z / rate F.a

/-- The true preparation. -/
@[expose] noncomputable def prepTruth (F : RowFrame P J) (D : ZMod P) (K : ℕ) (h ρ : ℝ → ℝ)
    (G : Matrix (ZMod P) (ZMod P) ℝ) (σ : Environment P J) (x y : ZMod P) : ℝ :=
  h (G x y / rate F.a) * ρ (rankOf F D K G σ x)

/-- The denominators are clipped to `[1 / 2, 1]`. -/
@[expose] noncomputable def clipHalf (v : ℝ) : ℝ := max (1 / 2) (min 1 v)

/-- The row function of a preparation. -/
@[expose] noncomputable def prepFn (h ρ : ℝ → ℝ) (x _v r : ℝ) : ℝ := h x * ρ r

open Classical in
/-- The true table of a dense task. -/
@[expose] noncomputable def mainTruth (F : RowFrame P J) (D : ZMod P) (K : ℕ) (φ h ρ : ℝ → ℝ)
    (G : Matrix (ZMod P) (ZMod P) ℝ) (σ : Environment P J) (x y : ZMod P) : ℝ :=
  if F.Y D F.t σ y then φ (G x y / rate F.a) * ρ (rankOf F D K G σ x) /
    clipHalf (conditionalTableMean (F.X D) (F.Y D F.t) (prepTruth F D K h ρ G) x y) else 0

open Classical in
theorem firstRank_target (F : RowFrame P J) (D : ZMod P) (K : ℕ)
    (G q : Matrix (ZMod P) (ZMod P) ℝ) (ζ : ℝ) (σ : Environment P J) (x : ZMod P) :
    firstRank {z | F.Y D F.a σ z} K 0
      (twoSignalTarget F.terminal (side P F.t) D F.st F.a G q ζ σ x) = rankOf F D K G σ x := by
  unfold firstRank rankOf
  rw [max_eq_right kthLargest_nonneg]
  rfl

/-- The true preparation is that of its row function. -/
theorem prepTruth_eq (F : RowFrame P J) (D : ZMod P) (K : ℕ) (h ρ : ℝ → ℝ) (ζ : ℝ)
    (G q : Matrix (ZMod P) (ZMod P) ℝ) :
    prepTruth F D K h ρ G = trueRowTable F D K ζ (prepFn h ρ) G q := by
  funext σ x y
  have hr := firstRank_target F D K G q ζ σ x
  simp only [trueRowTable, hr, prepFn, prepTruth]

open Classical in
theorem mean_prepTruth (F : RowFrame P J) (D : ZMod P) (K : ℕ) (h ρ : ℝ → ℝ)
    (G : Matrix (ZMod P) (ZMod P) ℝ) (k : ℕ) (x y : ZMod P) :
    conditionalTableMean (F.X D) (F.Y D k) (prepTruth F D K h ρ G) x y =
      atomNormalizer (F.mask D F.a) (F.mask D k) h ρ K (rate F.a) G x y :=
  expect_terminal F D k (fun A => atomPrep h ρ K (rate F.a) G {w | F.mask D F.a A w} x y) x y

open Classical in
/-- The frame part of a true table is that of a dense atom. -/
theorem mainTruth_eq_denseAtom (F : RowFrame P J) (D : ZMod P) (K : ℕ) (φ h ρ : ℝ → ℝ)
    (G : Matrix (ZMod P) (ZMod P) ℝ) (σ : Environment P J) (x y : ZMod P) :
    mainTruth F D K φ h ρ G σ x y = denseAtom (F.mask D F.a) (F.mask D F.t)
      φ h ρ K (rate F.a) G (σ F.terminal) x y := by
  unfold mainTruth denseAtom
  rw [mean_prepTruth]
  rfl

open Classical in
theorem pair_count (F : RowFrame P J) {D : ZMod P} (hD : D ≠ 0) {Hz : Horizon P}
    (hk : F.a ≤ Hz.maxExponent) (k : ℕ) {w y : ZMod P} (hwy : w ≠ y) :
    (#({A | F.mask D k A y ∧ F.mask D F.a A w} : Finset (FrameChannel P 4 1)) : ℝ) ≤
      32 * rate F.a * #({A | F.mask D k A y} : Finset (FrameChannel P 4 1)) := by
  have h := mixed_pair_density (P := P) (J := 1) 0 Hz hk (side P k) (side_le P k)
    (w := CopyPadding.identifier D F.st w) (y := CopyPadding.identifier D F.st y)
    (fun he => hwy (CopyPadding.identifier_injective hD F.st he))
  have hd (p : FrameChannel P 4 1 → Prop) [DecidablePred p] :
      (dens {σ : Environment P 1 | p (σ 0)} : ℝ) =
      dens {A | p A} := by
    rw [dens_filter_pi_eval 0 p]
  have h : (dens ({A | F.mask D F.a A w ∧ F.mask D k A y} : Finset (FrameChannel P 4 1)) : ℝ) ≤
      32 * rate F.a * dens ({A | F.mask D k A y} : Finset (FrameChannel P 4 1)) := by
    rw [← hd fun A => F.mask D F.a A w ∧ F.mask D k A y, ← hd fun A => F.mask D k A y]
    convert h using 4
    · exact Iff.rfl
    · ext A
      simp only [mem_filter, mem_univ, true_and]
      exact Iff.rfl
  simp only [dens, NNRat.cast_div, NNRat.cast_natCast] at h
  have hcard : (0 : ℝ) < Fintype.card (FrameChannel P 4 1) := by exact_mod_cast Fintype.card_pos
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hcard] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  ext A
  simp only [mem_filter, mem_univ, true_and]
  exact and_comm

open Classical in
/-- **The true account of a dense line.** The child of exponent `F.a` is read in a row of exponent
`a`, on the narrower of both terminal masks. -/
theorem lineScale_mul_mean_mainTruth (F : RowFrame P J) {D : ZMod P} (hD : D ≠ 0) (Hz : Horizon P)
    (hk : F.a ≤ Hz.maxExponent) {a K : ℕ} (hat : F.t = max a F.a) {φ h ρ : ℝ → ℝ}
    (hφh : ∀ d, φ d ≠ 0 → h d = 1) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∀ r, ρ r ≤ 1) {η : ℝ} (hη : 0 < η)
    (hρη : ∀ r, r ≤ η → ρ r = 1) {G : Matrix (ZMod P) (ZMod P) ℝ} (hG : ∀ x y, 0 ≤ G x y)
    {Mass : ℝ} (hMass : ∀ x, ∑ y, G x y ≤ Mass) (hK : 2 * (1 + 32 * Mass / η) ≤ K) (x y : ZMod P) :
    lineScale P a F.a * conditionalTableMean (F.X D) (F.Y D a) (mainTruth F D K φ h ρ G) x y =
      rate F.a / rate a * φ (G x y / rate F.a) := by
  have hmean : conditionalTableMean (F.X D) (F.Y D a) (mainTruth F D K φ h ρ G) x y =
      𝔼 A ∈ ({A | F.mask D a A y} : Finset (FrameChannel P 4 1)),
        denseAtom (F.mask D F.a) (F.mask D F.t) φ h ρ K (rate F.a) G A x y := by
    rw [← expect_terminal F D a]
    exact expect_congr rfl fun σ _ => mainTruth_eq_denseAtom F D K φ h ρ G σ x y
  have hdens (k : ℕ) : (dens ({A | F.mask D k A y} : Finset (FrameChannel P 4 1)) : ℝ) =
      gridMass P k := by
    unfold gridMass
    rw [← dens_frame (side_le P k) (CopyPadding.identifier D F.st y)]
    congr 2
    ext A
    simp only [mem_filter, mem_univ, true_and]
    exact Iff.rfl
  have hatom := expect_denseAtom_change_usage (Y := F.mask D F.a) (Ya := F.mask D a)
    (Yt := F.mask D F.t) (k := φ) (h := h) (ρ := ρ) (K := K) (b := rate F.a) (G := G) (x := x)
    (y := y) (fun A hA => mem_retentionBox.2 fun i => (mem_retentionBox.1 hA i).trans_le
      (side_anti (hat ▸ le_max_left _ _))) (F.mask_nonempty D F.t y) hφh hρ0 hρ1 hη hρη (rate_pos _)
    (hG x) (hMass x) (by norm_num) hK fun w hwy => pair_count F hD hk F.t hwy
  rw [hmean, lineScale, ← hat]
  rw [hdens, hdens, ← mul_expect] at hatom
  have ha := (rate_pos a).ne'
  calc _ = (rate a)⁻¹ * (rate F.a * (gridMass P a / gridMass P F.t) *
        𝔼 A ∈ ({A | F.mask D a A y} : Finset (FrameChannel P 4 1)),
          denseAtom (F.mask D F.a) (F.mask D F.t) φ h ρ K (rate F.a) G A x y) := by
        rw [div_eq_mul_inv]; ring
    _ = _ := by rw [hatom, div_eq_mul_inv]; ring

end Matrix.HierarchyParams.H4RankEnvironment
