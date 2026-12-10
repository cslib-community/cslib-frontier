/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwo
public import CslibFrontier.Foundations.Combinatorics.LittlewoodOfford
import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Tactic.LinarithCast

/-!
# Random restriction lemmas and counting for depth-two threshold circuits

This module formalizes the random-restriction lemmas and restricted-circuit counting infrastructure
underlying depth-two and depth-three weighted threshold lower bounds:

1. **Random restriction lemmas for LTFs** ([KaneWilliams2016], `arXiv:1511.07860v1`, Lemmas 1.1
   and 3.1): `ForcedToConst`, `ForcedToAtMostOne`, `sum_card_not_forcedToConst_ltfEval_le`,
   `sum_card_not_forcedToAtMostOne_ltfEval_le`, and block-partition specializations.
2. **Chow moment injectivity, threshold counting, and depth-two collapse** ([KaneWilliams2016],
   Theorem 2.3 and Section 4, plus the original fixed-weight refinement `IsDepthTwoOverWeights`):
   `card_isThresholdOver_le`, `card_isLTF_le`, `card_isDepthTwoWithGates_le`,
   `card_isUpperLevelSet_le`, `card_isThresholdShift_le`, `card_isDepthTwoOverWeights_le`, and
   `isDepthTwoWithGates_eval_embedUpdate`.
3. **Multi-output shared-bottom restriction** ([KaneWilliams2016], Section 6): `outputBottomGates`,
   `circuitBottomGates`, `circuitBottomWeights`,
   `isDepthTwoOverWeights_eval_embedUpdate_circuitBottom`, and expected survivor bounds.
4. **Fixed-top-weight split-gate counting**: `circuitSplitGates`, `circuitLiveForm`,
   `isUpperLevelSet_eval_embedUpdate`, `card_image_eval_embedUpdate_le`, and
   `circuitLiveForm_mixed_eq`.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.ForcedToConst`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ForcedToAtMostOne`: random restriction predicates.
* `Cslib.Circuits.Boolean.WeightedThreshold.IsThresholdOver`,
  `Cslib.Circuits.Boolean.WeightedThreshold.IsLTF`,
  `Cslib.Circuits.Boolean.WeightedThreshold.IsDepthTwoWithGates`,
  `Cslib.Circuits.Boolean.WeightedThreshold.IsUpperLevelSet`,
  `Cslib.Circuits.Boolean.WeightedThreshold.IsThresholdShift`,
  `Cslib.Circuits.Boolean.WeightedThreshold.IsDepthTwoOverWeights`,
  `Cslib.Circuits.Boolean.WeightedThreshold.embedUpdate`: threshold classes and subcube updates.
* `Cslib.Circuits.Boolean.WeightedThreshold.outputBottomGates`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuitBottomGates`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuitBottomWeights`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuitBottomUnforcedConstCount`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuitBottomUnforcedAtMostOneCount`: shared bottom
  gates and survivor counts.
* `Cslib.Circuits.Boolean.WeightedThreshold.circuitSplitGates`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuitLiveForm`: splitting bottom gates and live form.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.card_not_forcedToConst_ltfEval_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sum_card_not_forcedToConst_ltfEval_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sum_card_not_forcedToAtMostOne_ltfEval_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sum_card_not_forcedToConst_blockLiveSet_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sum_card_not_forcedToAtMostOne_blockLiveSet_le`:
  repaired Kane–Williams gate and wire random restriction lemmas.
* `Cslib.Circuits.Boolean.WeightedThreshold.card_isThresholdOver_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_isLTF_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_isDepthTwoWithGates_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_isDepthTwoOverWeights_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.isDepthTwoWithGates_eval_embedUpdate`,
  `Cslib.Circuits.Boolean.WeightedThreshold.isDepthTwoWithGates_eval_embedUpdate_const`:
  threshold-function counting and depth-two collapse.
* `Cslib.Circuits.Boolean.WeightedThreshold.card_outputBottomGates_lt_size`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_circuitBottomGates_le_size`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_circuitBottomGates_le_wireCount`,
  `Cslib.Circuits.Boolean.WeightedThreshold.isDepthTwoOverWeights_eval_embedUpdate_circuitBottom`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sum_circuitBottomUnforcedConstCount_blockLiveSet_le`,
  `WeightedThreshold.sum_circuitBottomUnforcedAtMostOneCount_blockLiveSet_le`:
  shared-bottom multi-output restriction bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.isUpperLevelSet_eval_embedUpdate`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_image_eval_embedUpdate_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuitLiveForm_mixed_eq`: fixed-top split counting.

## References

* [D. M. Kane and R. Williams, *Super-Linear Gate and Super-Quadratic Wire Lower Bounds for
  Depth-Two and Depth-Three Threshold Circuits*][KaneWilliams2016], `arXiv:1511.07860v1`,
  Lemmas 1.1 and 3.1, Theorem 2.3, and Sections 4 and 6
-/

/-! ## Random restriction lemmas for linear threshold functions -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset Real Cslib.Combinatorics.LittlewoodOfford

/-! ### Partial-assignment completions and forcing predicates -/

/-- Replace the coordinates of `w` inside the live set `B` with `u`, keeping `w` outside `B`. -/
def restrictUpdate {ι : Type*} [DecidableEq ι] (B : Finset ι) (w u : ι → Bool) : ι → Bool :=
  fun i => if i ∈ B then u i else w i

@[simp] theorem restrictUpdate_of_mem {ι : Type*} [DecidableEq ι] {B : Finset ι} (w u : ι → Bool)
    {i : ι} (hi : i ∈ B) : restrictUpdate B w u i = u i := by simp [restrictUpdate, hi]

@[simp] theorem restrictUpdate_of_notMem {ι : Type*} [DecidableEq ι] {B : Finset ι}
    (w u : ι → Bool) {i : ι} (hi : i ∉ B) : restrictUpdate B w u i = w i := by
  simp [restrictUpdate, hi]

@[simp] theorem restrictUpdate_self {ι : Type*} [DecidableEq ι] (B : Finset ι) (w : ι → Bool) :
    restrictUpdate B w w = w := by funext i; by_cases hi : i ∈ B <;> simp [restrictUpdate, hi]

@[simp] theorem restrictUpdate_restrictUpdate_right {ι : Type*} [DecidableEq ι] (B : Finset ι)
    (w v u : ι → Bool) : restrictUpdate B w (restrictUpdate B v u) = restrictUpdate B w u := by
  funext i; by_cases hi : i ∈ B <;> simp [restrictUpdate, hi]

/-- A Boolean function `f : (ι → Bool) → Bool` is **forced to a constant** outside `B` by `w` if
all completions `restrictUpdate B w u` take the same Boolean value `c`. -/
def ForcedToConst {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → Bool)
    (B : Finset ι) (w : ι → Bool) : Prop :=
  ∃ c : Bool, ∀ u : ι → Bool, f (restrictUpdate B w u) = c

/-- A Boolean function `f : (ι → Bool) → Bool` is **forced to a function of at most one input**
outside `B` by `w` if it is forced to a constant or depends on at most one coordinate `i₀ ∈ B`. -/
def ForcedToAtMostOne {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → Bool)
    (B : Finset ι) (w : ι → Bool) : Prop :=
  ForcedToConst f B w ∨ ∃ i₀ ∈ B, ∀ u₁ u₂ : ι → Bool,
    u₁ i₀ = u₂ i₀ → f (restrictUpdate B w u₁) = f (restrictUpdate B w u₂)

noncomputable instance {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → Bool) (B : Finset ι)
    (w : ι → Bool) : Decidable (ForcedToConst f B w) := Classical.propDecidable _

noncomputable instance {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → Bool) (B : Finset ι)
    (w : ι → Bool) : Decidable (ForcedToAtMostOne f B w) := Classical.propDecidable _

/-- Being forced to a constant implies being forced to a function of at most one input. -/
theorem ForcedToConst.forcedToAtMostOne {ι : Type*} [DecidableEq ι] {f : (ι → Bool) → Bool}
    {B : Finset ι} {w : ι → Bool} (h : ForcedToConst f B w) : ForcedToAtMostOne f B w :=
  Or.inl h

/-- A restricted Boolean function depends on at most one coordinate in `B` if and only if it is
constant or equals a literal `u i₀` or `!(u i₀)` for some `i₀ ∈ B`. -/
theorem forcedToAtMostOne_iff_const_or_literal {ι : Type*} [DecidableEq ι]
    (f : (ι → Bool) → Bool) (B : Finset ι) (w : ι → Bool) :
    ForcedToAtMostOne f B w ↔
      ForcedToConst f B w ∨
        ∃ i₀ ∈ B,
          (∀ u : ι → Bool, f (restrictUpdate B w u) = u i₀) ∨
            (∀ u : ι → Bool, f (restrictUpdate B w u) = !(u i₀)) := by
  constructor
  · rintro (hconst | ⟨i₀, hi₀, hdep⟩)
    · exact Or.inl hconst
    · have hval (u : ι → Bool) :
          f (restrictUpdate B w u) =
            cond (u i₀) (f (restrictUpdate B w fun _ => true))
              (f (restrictUpdate B w fun _ => false)) := by
        cases hu : u i₀ <;> exact hdep u _ hu
      cases hb₀ : f (restrictUpdate B w fun _ => false) <;>
        cases hb₁ : f (restrictUpdate B w fun _ => true)
      · exact Or.inl ⟨false, fun u => by simp [hval u, hb₀, hb₁]⟩
      · exact Or.inr ⟨i₀, hi₀, Or.inl fun u => by simp [hval u, hb₀, hb₁]⟩
      · exact Or.inr ⟨i₀, hi₀, Or.inr fun u => by simp [hval u, hb₀, hb₁]⟩
      · exact Or.inl ⟨true, fun u => by simp [hval u, hb₀, hb₁]⟩
  · rintro (hconst | ⟨i₀, hi₀, hlit | hneg⟩)
    · exact Or.inl hconst
    · exact Or.inr ⟨i₀, hi₀, fun u₁ u₂ hu => by rw [hlit u₁, hlit u₂, hu]⟩
    · exact Or.inr ⟨i₀, hi₀, fun u₁ u₂ hu => by rw [hneg u₁, hneg u₂, hu]⟩

/-! ### Extremal completions and forcing characterizations for linear threshold functions -/

/-- Completion on `B` minimizing `∑ i, a i * (u i).toNat` by setting `u i = decide (a i < 0)`. -/
noncomputable def ltfMinAssign {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (B : Finset ι)
    (w : ι → Bool) : ι → Bool :=
  restrictUpdate B w (fun i => decide (a i < 0))

/-- Completion on `B` maximizing `∑ i, a i * (u i).toNat` by setting `u i = decide (0 ≤ a i)`. -/
noncomputable def ltfMaxAssign {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (B : Finset ι)
    (w : ι → Bool) : ι → Bool :=
  restrictUpdate B w (fun i => decide (0 ≤ a i))

/-- On any completion `restrictUpdate B w u`, the linear form is bounded below by `ltfMinAssign`
and above by `ltfMaxAssign`. -/
theorem sum_ltfMinAssign_le_and_le_sum_ltfMaxAssign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (B : Finset ι) (w u : ι → Bool) :
    (∑ i : ι, a i * (ltfMinAssign a B w i).toNat) ≤
      (∑ i : ι, a i * (restrictUpdate B w u i).toNat) ∧
    (∑ i : ι, a i * (restrictUpdate B w u i).toNat) ≤
      (∑ i : ι, a i * (ltfMaxAssign a B w i).toNat) := by
  refine ⟨sum_le_sum fun i _ => ?_, sum_le_sum fun i _ => ?_⟩
  · by_cases hi : i ∈ B
    · simp only [ltfMinAssign, restrictUpdate, hi, ↓reduceIte]
      by_cases ha : a i < 0 <;> cases u i <;> simp [ha, not_lt.mp, le_of_lt]
    · simp [ltfMinAssign, restrictUpdate, hi]
  · by_cases hi : i ∈ B
    · simp only [ltfMaxAssign, restrictUpdate, hi, ↓reduceIte]
      by_cases ha : 0 ≤ a i <;> cases u i <;> simp [ha, le_of_lt, not_le.mp]
    · simp [ltfMaxAssign, restrictUpdate, hi]

/-- The maximum completion sum minus the minimum completion sum on `B` equals
`∑ i ∈ B ∩ ltfSupport a, |a i|`. -/
theorem sum_ltfMaxAssign_eq_sum_ltfMinAssign_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (B : Finset ι) (w : ι → Bool) :
    (∑ i : ι, a i * (ltfMaxAssign a B w i).toNat) =
      (∑ i : ι, a i * (ltfMinAssign a B w i).toNat) + ∑ i ∈ B ∩ ltfSupport a, |a i| := by
  have hsupp : (∑ i ∈ B ∩ ltfSupport a, |a i|) = ∑ i : ι, if i ∈ B then |a i| else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    refine sum_subset inter_subset_left fun i hiB hi => ?_
    simp only [mem_inter, mem_ltfSupport, not_and, not_ne_iff] at hi; simp [hi hiB]
  rw [hsupp, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ B
  · by_cases ha : 0 ≤ a i
    · simp [ltfMaxAssign, ltfMinAssign, restrictUpdate, hi, ha, not_lt.mpr ha, abs_of_nonneg ha]
    · simp [ltfMaxAssign, ltfMinAssign, restrictUpdate, hi, ha, not_le.mp ha,
        abs_of_neg (not_le.mp ha)]
  · simp [ltfMaxAssign, ltfMinAssign, restrictUpdate, hi]

/-- `ltfEval a θ` is not forced to a constant outside `B` at `w` if and only if its minimum
completion sum on `B` lies in the half-open interval `[θ - ∑ i ∈ B ∩ ltfSupport a, |a i|, θ)`. -/
theorem not_forcedToConst_ltfEval_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (θ : ℝ) (B : Finset ι) (w : ι → Bool) :
    ¬ ForcedToConst (ltfEval a θ) B w ↔
      θ - (∑ i ∈ B ∩ ltfSupport a, |a i|) ≤ ∑ i : ι, a i * (ltfMinAssign a B w i).toNat ∧
        (∑ i : ι, a i * (ltfMinAssign a B w i).toNat) < θ := by
  have hmax_eq := sum_ltfMaxAssign_eq_sum_ltfMinAssign_add a B w
  constructor
  · intro hnot
    have hlt : (∑ i : ι, a i * (ltfMinAssign a B w i).toNat) < θ := by_contra fun hge =>
      hnot ⟨true, fun u => decide_eq_true ((not_lt.mp hge).trans
        (sum_ltfMinAssign_le_and_le_sum_ltfMaxAssign a B w u).1)⟩
    have hge : θ ≤ ∑ i : ι, a i * (ltfMaxAssign a B w i).toNat := by_contra fun hlt' =>
      hnot ⟨false, fun u => decide_eq_false (not_le.mpr
        ((sum_ltfMinAssign_le_and_le_sum_ltfMaxAssign a B w u).2.trans_lt (not_le.mp hlt')))⟩
    exact ⟨by linarith, hlt⟩
  · rintro ⟨hlow, hhigh⟩ ⟨_, hc⟩
    have h12 : ltfEval a θ (ltfMinAssign a B w) = ltfEval a θ (ltfMaxAssign a B w) :=
      (hc _).trans (hc _).symm
    simp only [ltfEval, decide_eq_decide] at h12
    exact not_le.mpr hhigh (h12.mpr (by linarith))

/-- If `B` contains at most one coordinate of `ltfSupport a`, then `ltfEval a θ` is forced to a
function of at most one input outside `B` at every `w`. -/
theorem forcedToAtMostOne_ltfEval_of_card_inter_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (θ : ℝ) (B : Finset ι) (hcard : #(B ∩ ltfSupport a) ≤ 1) (w : ι → Bool) :
    ForcedToAtMostOne (ltfEval a θ) B w := by
  rcases (B ∩ ltfSupport a).eq_empty_or_nonempty with hempty | ⟨i₀, hi₀⟩
  · refine Or.inl ⟨ltfEval a θ w, fun u => ?_⟩
    simp only [ltfEval]; congr 2; refine sum_congr rfl fun i _ => ?_
    by_cases hiB : i ∈ B
    · have hi0 : a i = 0 := by_contra fun hne =>
        notMem_empty i (hempty ▸ mem_inter.mpr ⟨hiB, (mem_ltfSupport a i).mpr hne⟩)
      simp [hi0]
    · simp [restrictUpdate, hiB]
  · refine Or.inr ⟨i₀, (mem_inter.mp hi₀).1, fun u₁ u₂ hu => ?_⟩
    simp only [ltfEval]; congr 2; refine sum_congr rfl fun i _ => ?_
    by_cases hiB : i ∈ B
    · by_cases hii₀ : i = i₀
      · subst hii₀; simp [restrictUpdate, hiB, hu]
      · have hi0 : a i = 0 := by_contra fun hne => (not_lt.mpr hcard)
          (one_lt_card.mpr ⟨i, mem_inter.mpr ⟨hiB, (mem_ltfSupport a i).mpr hne⟩, i₀, hi₀, hii₀⟩)
        simp [hi0]
    · simp [restrictUpdate, hiB]

/-- If `ltfEval a θ` is not forced to a function of at most one input outside `B` at `w`, then
`2 ≤ #(B ∩ ltfSupport a)` and `ltfEval a θ` is not forced to a constant outside `B` at `w`. -/
theorem not_forcedToAtMostOne_ltfEval_imp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} {θ : ℝ} {B : Finset ι} {w : ι → Bool}
    (h : ¬ ForcedToAtMostOne (ltfEval a θ) B w) :
    2 ≤ #(B ∩ ltfSupport a) ∧ ¬ ForcedToConst (ltfEval a θ) B w :=
  ⟨by_contra fun _ => h (forcedToAtMostOne_ltfEval_of_card_inter_le_one a θ B (by omega) w),
    fun hconst => h (Or.inl hconst)⟩

/-! ### Fixed-`B` LTF restriction bound (repaired Kane–Williams Equation `RestrictToBEqn`) -/

/-- **Fixed-`B` LTF non-forcing bound** (repaired Equation `(RestrictToBEqn)` of Kane–Williams,
`arXiv:1511.07860v1`): for any linear threshold function `ltfEval a θ` and any live set
`B : Finset ι`,
`(#{w : ι → Bool | ¬ ForcedToConst (ltfEval a θ) B w} : ℝ) ≤
  (2 : ℝ) ^ Fintype.card ι * (2 * ∑ i ∈ B ∩ ltfSupport a, 1 / Real.sqrt (ltfWeightRank a i))`. -/
theorem card_not_forcedToConst_ltfEval_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (θ : ℝ) (B : Finset ι) :
    (#{w : ι → Bool | ¬ ForcedToConst (ltfEval a θ) B w} : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι *
        (2 * ∑ i ∈ B ∩ ltfSupport a, (1 : ℝ) / Real.sqrt (ltfWeightRank a i)) := by
  classical
  let S := ltfSupport a
  let k' (i : ι) : ℕ := #{j ∈ S \ B | |a i| ≤ |a j|}
  let kB (i : ι) : ℕ := #{j ∈ B ∩ S | |a i| ≤ |a j|}
  let minSum (w : ι → Bool) : ℝ := ∑ j : ι, a j * (ltfMinAssign a B w j).toNat
  have hk_split (i : ι) : ltfWeightRank a i = kB i + k' i := by
    rw [ltfWeightRank, ← card_filter_add_card_filter_not (· ∈ B)]
    exact congrArg₂ (· + ·) (congrArg card (ext fun _ => by simp [S, and_left_comm, and_comm]))
      (congrArg card (ext fun _ => by simp [S, and_left_comm, and_comm]))
  by_cases hcase : ∀ i ∈ B ∩ S, ltfWeightRank a i ≤ 2 * (k' i + 1)
  · let aOut : ι → ℝ := fun j => if j ∈ B then 0 else a j
    let cB : ℝ := ∑ j : ι, if j ∈ B then a j * (decide (a j < 0)).toNat else 0
    have hmin_decomp (w : ι → Bool) : minSum w = cB + ∑ j : ι, aOut j * (w j).toNat := by
      dsimp only [minSum, cB, aOut, ltfMinAssign, restrictUpdate]
      rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ B <;> simp [hj]
    have hLO (i : ι) (_hi : i ∈ B ∩ S) (c : ℝ) :
        (#{w : ι → Bool | c ≤ minSum w ∧ minSum w < c + |a i|} : ℝ) ≤
          (2 : ℝ) ^ Fintype.card ι / Real.sqrt (k' i + 1) := by
      have hrewrite := filter_congr (s := univ) fun w _ =>
        show (c ≤ minSum w ∧ minSum w < c + |a i|) ↔
          c - cB ≤ ∑ j : ι, aOut j * (w j).toNat ∧
            (∑ j : ι, aOut j * (w j).toNat) < (c - cB) + |a i| by
          simp only [hmin_decomp]
          constructor <;> intro h <;> constructor <;> linarith
      rw [hrewrite]
      refine card_filter_sum_bool_Ico_le_two_pow_div_sqrt aOut
        ({j ∈ S \ B | |a i| ≤ |a j|}) (c - cB) fun j hj => ?_
      simp only [mem_filter, mem_sdiff] at hj; dsimp only [aOut]; simpa [hj.1.2] using hj.2
    have hunion :
        (#{w : ι → Bool | ¬ ForcedToConst (ltfEval a θ) B w} : ℝ) ≤
          ∑ i ∈ B ∩ S, (2 : ℝ) ^ Fintype.card ι / Real.sqrt (k' i + 1) := by
      rw [filter_congr fun w _ => not_forcedToConst_ltfEval_iff a θ B w]
      exact card_filter_Ico_sum_le minSum (B ∩ S) (fun i => |a i|) _ hLO θ
    refine hunion.trans ?_
    rw [mul_sum, mul_sum]; refine sum_le_sum fun i hi => ?_
    have hki_pos : (0 : ℝ) < (ltfWeightRank a i : ℝ) :=
      Nat.cast_pos.mpr (one_le_ltfWeightRank (mem_inter.mp hi).2)
    have hsqrt_le : Real.sqrt (ltfWeightRank a i) ≤ 2 * Real.sqrt (k' i + 1) := by
      have hle : (ltfWeightRank a i : ℝ) ≤ (2 : ℝ) ^ 2 * ((k' i : ℝ) + 1) := by
        cast_linarith [hcase i hi]
      simpa [Real.sqrt_mul] using Real.sqrt_le_sqrt hle
    rw [div_eq_mul_one_div]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rwa [div_le_iff₀ (by positivity), mul_assoc, one_div_mul_eq_div, ← mul_div_assoc,
      le_div_iff₀ (Real.sqrt_pos.mpr hki_pos), one_mul]
  · push Not at hcase
    rcases hcase with ⟨i₀, hi₀, hgt⟩
    have hki₀_pos : 1 ≤ ltfWeightRank a i₀ := one_le_ltfWeightRank (mem_inter.mp hi₀).2
    have hkB_ge : ltfWeightRank a i₀ ≤ 2 * kB i₀ := by have := hk_split i₀; omega
    have hsum_ge : 1 ≤ 2 * ∑ j ∈ B ∩ S, (1 : ℝ) / Real.sqrt (ltfWeightRank a j) := by
      let T₀ := (B ∩ S).filter fun j => |a i₀| ≤ |a j|
      have hterm_ge : (kB i₀ : ℝ) / Real.sqrt (ltfWeightRank a i₀) ≤
          ∑ j ∈ B ∩ S, (1 : ℝ) / Real.sqrt (ltfWeightRank a j) := calc
        _ = ∑ _j ∈ T₀, (1 : ℝ) / Real.sqrt (ltfWeightRank a i₀) := by
          rw [sum_const, nsmul_eq_mul, div_eq_mul_one_div]
        _ ≤ ∑ j ∈ T₀, (1 : ℝ) / Real.sqrt (ltfWeightRank a j) := sum_le_sum fun j hj =>
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
            (one_le_ltfWeightRank (mem_inter.mp (mem_filter.mp hj).1).2)))
            (Real.sqrt_le_sqrt
              (Nat.cast_le.mpr (ltfWeightRank_le_of_abs_le a (mem_filter.mp hj).2)))
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      have h1 : (1 : ℝ) ≤ Real.sqrt (ltfWeightRank a i₀) :=
        Real.one_le_sqrt.2 (by exact_mod_cast hki₀_pos)
      have h2 : Real.sqrt (ltfWeightRank a i₀) ≤
          2 * ((kB i₀ : ℝ) / Real.sqrt (ltfWeightRank a i₀)) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity), Real.mul_self_sqrt (by positivity)]
        exact_mod_cast hkB_ge
      linarith
    have htriv : (#{w : ι → Bool | ¬ ForcedToConst (ltfEval a θ) B w} : ℝ) ≤
        (2 : ℝ) ^ Fintype.card ι := mod_cast (card_filter_le univ _).trans_eq (by simp)
    exact htriv.trans (le_mul_of_one_le_right (by positivity) hsum_ge)

/-- **Fixed-`B` LTF single-input non-forcing bound**: if `#(B ∩ ltfSupport a) < 2`, no input fails
`ForcedToAtMostOne (ltfEval a θ) B`; otherwise the non-forcing count satisfies the same bound as
`ForcedToConst`. -/
theorem card_not_forcedToAtMostOne_ltfEval_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (θ : ℝ) (B : Finset ι) :
    (#{w : ι → Bool | ¬ ForcedToAtMostOne (ltfEval a θ) B w} : ℝ) ≤
      if 2 ≤ #(B ∩ ltfSupport a) then
        (2 : ℝ) ^ Fintype.card ι *
          (2 * ∑ i ∈ B ∩ ltfSupport a, (1 : ℝ) / Real.sqrt (ltfWeightRank a i))
      else 0 := by
  classical
  split_ifs with h2
  · exact (Nat.cast_le.mpr (card_le_card fun _ hw => mem_filter.mpr
      ⟨mem_univ _, (not_forcedToAtMostOne_ltfEval_imp (mem_filter.mp hw).2).2⟩)).trans
      (card_not_forcedToConst_ltfEval_le a θ B)
  · rw [filter_false_of_mem (fun w _ =>
      not_not.mpr (forcedToAtMostOne_ltfEval_of_card_inter_le_one a θ B (by omega) w)),
      card_empty, Nat.cast_zero]

/-! ### Kane–Williams Gate and Wire Random Restriction Lemmas (Lemma 1.1 and Lemma 3.1) -/

/-- Shared averaging step of the gate and wire restriction lemmas. If each `ω` contributes at most
`2 ^ |ι| * 2 * ∑ i ∈ ltfSupport a, if P ω i then 1 / √(ltfWeightRank a i) else 0` and every
`i ∈ ltfSupport a` satisfies `P ω i` for at most `F` choices of `ω`, then exchanging the sums and
`sum_one_div_sqrt_card_ge_le` bound the total by `2 ^ |ι| * 2 * (F * (2 * √#(ltfSupport a)))`. -/
private theorem sum_le_of_card_filter_le {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (a : ι → ℝ) (N : Ω → ℝ) (P : Ω → ι → Prop) [∀ ω i, Decidable (P ω i)] {F : ℝ}
    (hN : ∀ ω, N ω ≤ (2 : ℝ) ^ Fintype.card ι * 2 *
      ∑ i ∈ ltfSupport a, if P ω i then (1 : ℝ) / Real.sqrt (ltfWeightRank a i) else 0)
    (hF : ∀ i ∈ ltfSupport a, (#{ω : Ω | P ω i} : ℝ) ≤ F) :
    ∑ ω, N ω ≤ (2 : ℝ) ^ Fintype.card ι * 2 * (F * (2 * Real.sqrt #(ltfSupport a))) := by
  have hfreq : (∑ i ∈ ltfSupport a, (#{ω : Ω | P ω i} : ℝ) *
      ((1 : ℝ) / Real.sqrt (ltfWeightRank a i))) ≤ F * (2 * Real.sqrt #(ltfSupport a)) := by
    rcases (ltfSupport a).eq_empty_or_nonempty with hempty | ⟨i₀, hi₀⟩
    · simp [hempty]
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hF i hi) (by positivity)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_one_div_sqrt_card_ge_le _ a)
      ((Nat.cast_nonneg _).trans (hF i₀ hi₀))
  calc ∑ ω, N ω
      ≤ (2 : ℝ) ^ Fintype.card ι * 2 * ∑ ω : Ω, ∑ i ∈ ltfSupport a,
          if P ω i then (1 : ℝ) / Real.sqrt (ltfWeightRank a i) else 0 := by
        rw [mul_sum]; exact sum_le_sum fun ω _ => hN ω
    _ = (2 : ℝ) ^ Fintype.card ι * 2 * ∑ i ∈ ltfSupport a,
          (#{ω : Ω | P ω i} : ℝ) * ((1 : ℝ) / Real.sqrt (ltfWeightRank a i)) := by
        rw [sum_comm]; congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hfreq (by positivity)

/-- **Gate Random Restriction Lemma** (Kane–Williams `arXiv:1511.07860v1`, Lemma 1.1):
for any family of live sets `B : Ω → Finset ι` such that every active coordinate
`i ∈ ltfSupport a` belongs to `B ω` for at most `p * |Ω|` choices of `ω : Ω`,
the total number of pairs `(ω, w)` where `ltfEval a θ` is not forced to a constant outside `B ω`
at `w` is at most `|Ω| * 2 ^ |ι| * (4 * p * √(#(ltfSupport a)))`. -/
theorem sum_card_not_forcedToConst_ltfEval_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (θ : ℝ) (B : Ω → Finset ι) {p : ℝ}
    (hp : ∀ i ∈ ltfSupport a, (#{ω : Ω | i ∈ B ω} : ℝ) ≤ p * (Fintype.card Ω : ℝ)) :
    (∑ ω : Ω, (#{w : ι → Bool | ¬ ForcedToConst (ltfEval a θ) (B ω) w} : ℝ)) ≤
      (Fintype.card Ω : ℝ) * (2 : ℝ) ^ Fintype.card ι *
        (4 * p * Real.sqrt #(ltfSupport a)) := by
  classical
  refine (sum_le_of_card_filter_le a _ (fun ω i => i ∈ B ω) (fun ω => ?_) hp).trans_eq (by ring)
  refine (card_not_forcedToConst_ltfEval_le a θ (B ω)).trans_eq ?_
  rw [mul_assoc, ← sum_filter, filter_mem_eq_inter, inter_comm]

/-- **Wire Random Restriction Lemma** (Kane–Williams `arXiv:1511.07860v1`, Lemma 3.1):
for any family of live sets `B : Ω → Finset ι` with `0 ≤ p` such that every active coordinate
`i ∈ ltfSupport a` is live for at most `p * |Ω|` choices of `ω : Ω` and every distinct pair
`i, j ∈ ltfSupport a` (`j ≠ i`) is jointly live for at most `p ^ 2 * |Ω|` choices of `ω : Ω`,
the total number of pairs `(ω, w)` where `ltfEval a θ` is not forced to a function of at most one
input outside `B ω` at `w` is at most `|Ω| * 2 ^ |ι| * (4 * #(ltfSupport a) * p * √p)`. -/
theorem sum_card_not_forcedToAtMostOne_ltfEval_le {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    [DecidableEq ι] (a : ι → ℝ) (θ : ℝ) (B : Ω → Finset ι) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : ∀ i ∈ ltfSupport a, (#{ω : Ω | i ∈ B ω} : ℝ) ≤ p * (Fintype.card Ω : ℝ))
    (hp2 : ∀ i ∈ ltfSupport a, ∀ j ∈ (ltfSupport a).erase i,
      (#{ω : Ω | i ∈ B ω ∧ j ∈ B ω} : ℝ) ≤ p ^ 2 * (Fintype.card Ω : ℝ)) :
    (∑ ω : Ω, (#{w : ι → Bool | ¬ ForcedToAtMostOne (ltfEval a θ) (B ω) w} : ℝ)) ≤
      (Fintype.card Ω : ℝ) * (2 : ℝ) ^ Fintype.card ι *
        (4 * (#(ltfSupport a) : ℝ) * p * Real.sqrt p) := by
  classical
  have hpair_bound (i : ι) (hi : i ∈ ltfSupport a) :
      (#{ω : Ω | i ∈ B ω ∧ 2 ≤ #(B ω ∩ ltfSupport a)} : ℝ) ≤
        Real.sqrt #(ltfSupport a) * p * Real.sqrt p * (Fintype.card Ω : ℝ) := by
    set S := ltfSupport a
    have hb1 : (#{ω : Ω | i ∈ B ω ∧ 2 ≤ #(B ω ∩ S)} : ℝ) ≤ p * (Fintype.card Ω : ℝ) :=
      (Nat.cast_le.mpr (card_le_card fun _ h =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩)).trans (hp1 i hi)
    have hb2 :
        (#{ω : Ω | i ∈ B ω ∧ 2 ≤ #(B ω ∩ S)} : ℝ) ≤
          (#S : ℝ) * p ^ 2 * (Fintype.card Ω : ℝ) := by
      have hsub :
          (univ.filter fun ω : Ω => i ∈ B ω ∧ 2 ≤ #(B ω ∩ S)) ⊆
            (S.erase i).biUnion fun j => univ.filter fun ω : Ω => i ∈ B ω ∧ j ∈ B ω := by
        intro ω hω
        simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hω ⊢
        obtain ⟨j, hj⟩ := card_pos.mp
          (by rw [card_erase_of_mem (mem_inter.mpr ⟨hω.1, hi⟩)]; omega)
        rw [mem_erase, mem_inter] at hj
        exact ⟨j, mem_erase.mpr ⟨hj.1, hj.2.2⟩, hω.1, hj.2.1⟩
      refine ((Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans_eq
        (Nat.cast_sum _ _)).trans ((sum_le_sum fun j hj => hp2 i hi j hj).trans ?_)
      rw [sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le) (by positivity)
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (#{ω : Ω | i ∈ B ω ∧ 2 ≤ #(B ω ∩ S)} : ℝ) ^ 2
        ≤ (p * (Fintype.card Ω : ℝ)) * ((#S : ℝ) * p ^ 2 * (Fintype.card Ω : ℝ)) := by
          rw [sq]
          gcongr
      _ = (Real.sqrt #S * p * Real.sqrt p * (Fintype.card Ω : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hp0]
          ring
  refine (sum_le_of_card_filter_le a _ (fun ω i => i ∈ B ω ∧ 2 ≤ #(B ω ∩ ltfSupport a))
    (fun ω => ?_) hpair_bound).trans_eq ?_
  · refine (card_not_forcedToAtMostOne_ltfEval_le a θ (B ω)).trans_eq ?_
    by_cases h2 : 2 ≤ #(B ω ∩ ltfSupport a)
    · simp only [h2, and_true, ↓reduceIte]
      rw [mul_assoc, ← sum_filter, filter_mem_eq_inter, inter_comm]
    · simp [h2]
  · have hS := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) #(ltfSupport a))
    linear_combination (4 * (2 : ℝ) ^ Fintype.card ι * p * Real.sqrt p * (Fintype.card Ω : ℝ)) * hS

/-! ### Block-partition random restriction corollaries -/

/-- **Block-partition Gate Random Restriction Lemma**: when `blockVar : κ → τ → ι` is jointly
injective across blocks and slots, averaging
`¬ ForcedToConst (ltfEval a θ) (blockLiveSet blockVar σ) w` over all choices of one live variable
per block `σ : κ → τ` and `w : ι → Bool` gives at most
`|κ → τ| * 2 ^ |ι| * (4 * (1 / |τ|) * √(#(ltfSupport a)))`. -/
theorem sum_card_not_forcedToConst_blockLiveSet_le {κ τ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype τ] [Fintype ι] [DecidableEq ι] (blockVar : κ → τ → ι)
    (hinj : ∀ j₁ t₁ j₂ t₂, blockVar j₁ t₁ = blockVar j₂ t₂ → j₁ = j₂ ∧ t₁ = t₂)
    (a : ι → ℝ) (θ : ℝ) :
    (∑ σ : κ → τ,
      (#{w : ι → Bool | ¬ ForcedToConst (ltfEval a θ) (blockLiveSet blockVar σ) w} : ℝ)) ≤
      (Fintype.card (κ → τ) : ℝ) * (2 : ℝ) ^ Fintype.card ι *
        (4 * (1 / (Fintype.card τ : ℝ)) * Real.sqrt #(ltfSupport a)) :=
  sum_card_not_forcedToConst_ltfEval_le a θ (blockLiveSet blockVar) fun i _ =>
    card_mem_blockLiveSet_le blockVar hinj i

/-- **Block-partition Wire Random Restriction Lemma**: when `blockVar : κ → τ → ι` is jointly
injective across blocks and slots, averaging
`¬ ForcedToAtMostOne (ltfEval a θ) (blockLiveSet blockVar σ) w` over all `σ : κ → τ` and
`w : ι → Bool` gives at most
`|κ → τ| * 2 ^ |ι| * (4 * #(ltfSupport a) * (1 / |τ|) * √(1 / |τ|))`. -/
theorem sum_card_not_forcedToAtMostOne_blockLiveSet_le {κ τ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype τ] [Fintype ι] [DecidableEq ι] (blockVar : κ → τ → ι)
    (hinj : ∀ j₁ t₁ j₂ t₂, blockVar j₁ t₁ = blockVar j₂ t₂ → j₁ = j₂ ∧ t₁ = t₂)
    (a : ι → ℝ) (θ : ℝ) :
    (∑ σ : κ → τ,
      (#{w : ι → Bool | ¬ ForcedToAtMostOne (ltfEval a θ) (blockLiveSet blockVar σ) w} : ℝ)) ≤
      (Fintype.card (κ → τ) : ℝ) * (2 : ℝ) ^ Fintype.card ι *
        (4 * (#(ltfSupport a) : ℝ) * (1 / (Fintype.card τ : ℝ)) *
          Real.sqrt (1 / (Fintype.card τ : ℝ))) :=
  sum_card_not_forcedToAtMostOne_ltfEval_le a θ (blockLiveSet blockVar) (by positivity)
    (fun i _ => card_mem_blockLiveSet_le blockVar hinj i)
    (fun i _ j hj => card_mem_and_mem_blockLiveSet_le blockVar hinj (ne_of_mem_erase hj).symm)

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Counting depth-two threshold functions and circuit collapse -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset Real Cslib.Combinatorics.LittlewoodOfford

/-! ### Chow moment injectivity and threshold counting over finite feature maps -/

/-- A Boolean function `f : X → Bool` is a **threshold function over a feature family**
`g : ι → X → Bool` if `f x = ltfEval a θ (fun j => g j x)` for some `a : ι → ℝ` and `θ : ℝ`. -/
def IsThresholdOver {X ι : Type*} [Fintype ι] (g : ι → X → Bool) (f : X → Bool) : Prop :=
  ∃ (a : ι → ℝ) (θ : ℝ), ∀ x : X, f x = ltfEval a θ (fun j => g j x)

noncomputable instance {X ι : Type*} [Fintype ι] (g : ι → X → Bool) (f : X → Bool) :
    Decidable (IsThresholdOver g f) := Classical.propDecidable _

/-- The **feature moment vector** (generalized Chow parameters) of `f : X → Bool` with respect to
`g : ι → X → Bool`, recording `#{x : X | f x = true}` and
`fun j => #{x : X | f x = true ∧ g j x = true}`. -/
def featureMoment {X ι : Type*} [Fintype X] (g : ι → X → Bool) (f : X → Bool) :
    Fin (Fintype.card X + 1) × (ι → Fin (Fintype.card X + 1)) :=
  (⟨#{x : X | f x = true}, Nat.lt_succ_of_le (card_filter_le _ _)⟩,
   fun j => ⟨#{x : X | f x = true ∧ g j x = true}, Nat.lt_succ_of_le (card_filter_le _ _)⟩)

/-- **Chow moment injectivity**: if `f₁ : X → Bool` is a threshold function over `g : ι → X → Bool`
and `featureMoment g f₁ = featureMoment g f₂`, then `f₁ = f₂`. -/
theorem eq_of_isThresholdOver_of_featureMoment_eq {X ι : Type*} [Fintype X] [Fintype ι]
    (g : ι → X → Bool) {f₁ f₂ : X → Bool} (hf₁ : IsThresholdOver g f₁)
    (hm : featureMoment g f₁ = featureMoment g f₂) : f₁ = f₂ := by
  classical
  rcases hf₁ with ⟨a, θ, h₁⟩
  have hcard : #{x : X | f₁ x = true} = #{x : X | f₂ x = true} := congrArg (fun p => p.1.val) hm
  have hfeat (j : ι) :
      #{x : X | f₁ x = true ∧ g j x = true} = #{x : X | f₂ x = true ∧ g j x = true} :=
    congrArg (fun p => (p.2 j).val) hm
  let S : X → ℝ := fun x => (∑ j : ι, a j * (g j x).toNat) - θ
  have hsum_S (f : X → Bool) : (∑ x : X, ((f x).toNat : ℝ) * S x) =
      (∑ j : ι, a j * (#{x : X | f x = true ∧ g j x = true} : ℝ)) -
        θ * (#{x : X | f x = true} : ℝ) := by
    have hcount : (#{x : X | f x = true} : ℝ) = ∑ x : X, ((f x).toNat : ℝ) := by
      rw [← Finset.sum_boole]
      exact sum_congr rfl fun x _ => by cases f x <;> simp
    have hcount_j (j : ι) : (#{x : X | f x = true ∧ g j x = true} : ℝ) =
        ∑ x : X, ((f x).toNat : ℝ) * ((g j x).toNat : ℝ) := by
      rw [← Finset.sum_boole]
      exact sum_congr rfl fun x _ => by cases f x <;> cases g j x <;> simp
    simp_rw [S, mul_sub, sum_sub_distrib, hcount, hcount_j, mul_sum]; rw [sum_comm]; congr 1
    · exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ring
    · exact sum_congr rfl fun x _ => mul_comm _ _
  have hdiff_zero : (∑ x : X, (((f₁ x).toNat : ℝ) - ((f₂ x).toNat : ℝ)) * S x) = 0 := by
    simp_rw [sub_mul, sum_sub_distrib, hsum_S, hcard, hfeat, sub_self]
  have hS_nonneg {x : X} (hx : f₁ x = true) : 0 ≤ S x := by
    linarith [of_decide_eq_true ((h₁ x).symm.trans hx)]
  have hS_neg {x : X} (hx : f₁ x = false) : S x < 0 := by
    linarith [of_decide_eq_false ((h₁ x).symm.trans hx)]
  have hterm_nonneg (x : X) : 0 ≤ (((f₁ x).toNat : ℝ) - ((f₂ x).toNat : ℝ)) * S x := by
    cases hx₁ : f₁ x <;> cases hx₂ : f₂ x <;>
      [simp; exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (hS_neg hx₁).le;
       exact mul_nonneg (by norm_num) (hS_nonneg hx₁); simp]
  have hterm_zero (x : X) : (((f₁ x).toNat : ℝ) - ((f₂ x).toNat : ℝ)) * S x = 0 :=
    (sum_eq_zero_iff_of_nonneg fun y _ => hterm_nonneg y).mp hdiff_zero x (mem_univ x)
  have hsub : (univ.filter fun x : X => f₂ x = true) ⊆ univ.filter fun x : X => f₁ x = true := by
    intro x hx; rw [mem_filter] at hx ⊢; refine ⟨mem_univ x, ?_⟩
    by_contra hx₁; have hx₁' : f₁ x = false := Bool.eq_false_iff.mpr hx₁
    have htz := hterm_zero x; rw [hx₁', hx.2] at htz
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] at htz
    linarith [hS_neg hx₁']
  have heq_set := eq_of_subset_of_card_le hsub (by omega)
  funext x
  have hiff : f₂ x = true ↔ f₁ x = true := by simpa [mem_filter] using congrArg (x ∈ ·) heq_set
  cases hf₁x : f₁ x <;> cases hf₂x : f₂ x <;> simp_all

/-- At most `(|X| + 1) ^ (|ι| + 1)` Boolean functions `f : X → Bool` are threshold functions over
`g : ι → X → Bool`. -/
theorem card_isThresholdOver_le {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    (g : ι → X → Bool) :
    #{f : X → Bool | IsThresholdOver g f} ≤ (Fintype.card X + 1) ^ (Fintype.card ι + 1) := by
  classical
  have hinj : Set.InjOn (featureMoment g) ↑(univ.filter (IsThresholdOver g)) := fun _ hf₁ _ _ hm =>
    eq_of_isThresholdOver_of_featureMoment_eq g (mem_filter.mp (mem_coe.mp hf₁)).2 hm
  calc #{f : X → Bool | IsThresholdOver g f}
      ≤ #(univ : Finset (Fin (Fintype.card X + 1) × (ι → Fin (Fintype.card X + 1)))) :=
        card_le_card_of_injOn (featureMoment g) (fun _ _ => mem_univ _) hinj
    _ = (Fintype.card X + 1) ^ (Fintype.card ι + 1) := by
        rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ']

/-! ### Counting linear threshold functions and depth-two threshold functions -/

/-- A Boolean function `f : (κ → Bool) → Bool` is a **linear threshold function (LTF)** if
`f u = ltfEval a θ u` for some `a : κ → ℝ` and `θ : ℝ`. -/
def IsLTF {κ : Type*} [Fintype κ] (f : (κ → Bool) → Bool) : Prop :=
  ∃ (a : κ → ℝ) (θ : ℝ), ∀ u : κ → Bool, f u = ltfEval a θ u

noncomputable instance {κ : Type*} [Fintype κ] (f : (κ → Bool) → Bool) :
    Decidable (IsLTF f) := Classical.propDecidable _

/-- `IsLTF` is `IsThresholdOver` for the coordinate projections `fun j u => u j`. -/
theorem isLTF_iff_isThresholdOver {κ : Type*} [Fintype κ] (f : (κ → Bool) → Bool) :
    IsLTF f ↔ IsThresholdOver (fun (j : κ) (u : κ → Bool) => u j) f := Iff.rfl

/-- Every constant Boolean function is a linear threshold function. -/
theorem isLTF_const {κ : Type*} [Fintype κ] (c : Bool) : IsLTF (fun _ : κ → Bool => c) := by
  cases c <;> [exact ⟨0, 1, fun _ => by simp [ltfEval]⟩; exact ⟨0, 0, fun _ => by simp [ltfEval]⟩]

/-- There are at most `(2 ^ |κ| + 1) ^ (|κ| + 1)` linear threshold functions on `κ → Bool`. -/
theorem card_isLTF_le {κ : Type*} [Fintype κ] [DecidableEq κ] :
    #{f : (κ → Bool) → Bool | IsLTF f} ≤ (2 ^ Fintype.card κ + 1) ^ (Fintype.card κ + 1) := by
  have hfilter : (univ.filter IsLTF) =
      univ.filter (IsThresholdOver (fun (j : κ) (u : κ → Bool) => u j)) := by
    ext f; simp [isLTF_iff_isThresholdOver]
  rw [hfilter]; simpa only [Fintype.card_fun, Fintype.card_bool] using
    card_isThresholdOver_le (fun (j : κ) (u : κ → Bool) => u j)

/-- Combined feature map `Fin q ⊕ κ → (κ → Bool) → Bool` consisting of `q` bottom functions
`g : Fin q → (κ → Bool) → Bool` together with the `|κ|` direct coordinate projections. -/
def depthTwoFeatures {κ : Type*} (q : ℕ) (g : Fin q → (κ → Bool) → Bool) :
    Fin q ⊕ κ → (κ → Bool) → Bool := Sum.elim g (fun j u => u j)

/-- A Boolean function `f : (κ → Bool) → Bool` belongs to `IsDepthTwoWithGates q` if it is a
threshold function over `q` bottom LTFs `g : Fin q → (κ → Bool) → Bool` and the `|κ|` direct input
coordinates. -/
def IsDepthTwoWithGates {κ : Type*} [Fintype κ] (q : ℕ) (f : (κ → Bool) → Bool) : Prop :=
  ∃ g : Fin q → (κ → Bool) → Bool,
    (∀ r : Fin q, IsLTF (g r)) ∧ IsThresholdOver (depthTwoFeatures q g) f

noncomputable instance {κ : Type*} [Fintype κ] (q : ℕ) (f : (κ → Bool) → Bool) :
    Decidable (IsDepthTwoWithGates q f) := Classical.propDecidable _

/-- Pad `q₁` bottom features to `q₂` features with constant-`false` features. -/
def padFeatures {κ : Type*} {q₁ q₂ : ℕ} (g : Fin q₁ → (κ → Bool) → Bool) :
    Fin q₂ → (κ → Bool) → Bool :=
  fun r => if h : r.val < q₁ then g ⟨r.val, h⟩ else fun _ => false

/-- Every padded feature is an original feature or the constant `false` feature. -/
theorem padFeatures_eq {κ : Type*} {q₁ q₂ : ℕ} (g : Fin q₁ → (κ → Bool) → Bool) (r : Fin q₂) :
    (∃ r' : Fin q₁, padFeatures g r = g r') ∨ padFeatures g r = fun _ => false := by
  unfold padFeatures; split_ifs with h <;> [exact Or.inl ⟨_, rfl⟩; exact Or.inr rfl]

/-- Padding the bottom features with constant-`false` features preserves threshold functions. -/
theorem IsThresholdOver.padFeatures {κ : Type*} [Fintype κ] {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    {g : Fin q₁ → (κ → Bool) → Bool} {f : (κ → Bool) → Bool}
    (hf : IsThresholdOver (depthTwoFeatures q₁ g) f) :
    IsThresholdOver (depthTwoFeatures q₂ (WeightedThreshold.padFeatures g)) f := by
  rcases hf with ⟨a, θ, ha⟩
  let a' : Fin q₂ ⊕ κ → ℝ := Sum.elim
    (fun r => if h : r.val < q₁ then a (Sum.inl ⟨r.val, h⟩) else 0) (fun j => a (Sum.inr j))
  refine ⟨a', θ, fun u => ?_⟩
  rw [ha u]; unfold ltfEval; congr 2; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]; congr 1
  let emb : Fin q₁ ↪ Fin q₂ := ⟨fun r => ⟨r.val, r.isLt.trans_le hq⟩, fun r₁ r₂ h => by
    ext; exact Fin.mk.inj h⟩
  have hzero : ∀ r ∈ (univ : Finset (Fin q₂)), r ∉ map emb univ →
      a' (Sum.inl r) * (((fun j => depthTwoFeatures q₂ (WeightedThreshold.padFeatures g) j u)
        (Sum.inl r)).toNat : ℝ) = 0 := by
    intro r _ hr
    have : ¬ r.val < q₁ := fun hlt => hr (mem_map.mpr ⟨⟨r.val, hlt⟩, mem_univ _, rfl⟩)
    simp [a', this]
  rw [← sum_subset (subset_univ _) hzero, sum_map]; refine sum_congr rfl fun r _ => ?_
  have hemb : (emb r).val = r.val := rfl
  simp [a', WeightedThreshold.padFeatures, depthTwoFeatures, hemb, r.isLt]

/-- `IsDepthTwoWithGates` is monotone in the bottom gate budget `q`. -/
theorem IsDepthTwoWithGates.mono {κ : Type*} [Fintype κ] {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    {f : (κ → Bool) → Bool} (hf : IsDepthTwoWithGates q₁ f) : IsDepthTwoWithGates q₂ f := by
  rcases hf with ⟨g, hg, hthr⟩
  refine ⟨padFeatures g, fun r => ?_, hthr.padFeatures hq⟩
  rcases padFeatures_eq g r with ⟨r', hr'⟩ | hr' <;> rw [hr']
  exacts [hg r', isLTF_const false]

/-- Shared counting step for depth-two classes: if every function in `Q` is a threshold function
over `q` bottom features satisfying `P`, and at most `B` functions satisfy `P`, then `Q` has at most
`B ^ q * (2 ^ |κ| + 1) ^ (q + |κ| + 1)` members. -/
private theorem card_le_of_isThresholdOver_depthTwoFeatures {κ : Type*} [Fintype κ] [DecidableEq κ]
    (q : ℕ) (P : ((κ → Bool) → Bool) → Prop) [DecidablePred P] {B : ℕ}
    (hP : #{g : (κ → Bool) → Bool | P g} ≤ B) (Q : ((κ → Bool) → Bool) → Prop) [DecidablePred Q]
    (hQ : ∀ f, Q f → ∃ g : Fin q → (κ → Bool) → Bool,
      (∀ r, P (g r)) ∧ IsThresholdOver (depthTwoFeatures q g) f) :
    #{f : (κ → Bool) → Bool | Q f} ≤
      B ^ q * (2 ^ Fintype.card κ + 1) ^ (q + Fintype.card κ + 1) := by
  let G : Finset (Fin q → (κ → Bool) → Bool) := Fintype.piFinset fun _ : Fin q => univ.filter P
  have hsub : (univ.filter Q) ⊆
      G.biUnion fun g => univ.filter (IsThresholdOver (depthTwoFeatures q g)) := by
    intro f hf; rcases hQ f (mem_filter.mp hf).2 with ⟨g, hg, hthr⟩
    exact mem_biUnion.mpr ⟨g, Fintype.mem_piFinset.mpr fun r => mem_filter.mpr ⟨mem_univ _, hg r⟩,
      mem_filter.mpr ⟨mem_univ _, hthr⟩⟩
  have htop (g : Fin q → (κ → Bool) → Bool) :
      #{f : (κ → Bool) → Bool | IsThresholdOver (depthTwoFeatures q g) f} ≤
        (2 ^ Fintype.card κ + 1) ^ (q + Fintype.card κ + 1) := by
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin] using
      card_isThresholdOver_le (depthTwoFeatures q g)
  have hG : #G ≤ B ^ q := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left hP q
  calc #{f : (κ → Bool) → Bool | Q f}
      ≤ ∑ g ∈ G, #{f : (κ → Bool) → Bool | IsThresholdOver (depthTwoFeatures q g) f} :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _g ∈ G, (2 ^ Fintype.card κ + 1) ^ (q + Fintype.card κ + 1) :=
        sum_le_sum fun g _ => htop g
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hG

/-- **Counting depth-two threshold functions with `q` bottom LTF gates**: there are at most
`(2 ^ |κ| + 1) ^ ((|κ| + 2) * q + |κ| + 1)` functions in `IsDepthTwoWithGates q`. -/
theorem card_isDepthTwoWithGates_le {κ : Type*} [Fintype κ] [DecidableEq κ] (q : ℕ) :
    #{f : (κ → Bool) → Bool | IsDepthTwoWithGates q f} ≤
      (2 ^ Fintype.card κ + 1) ^ ((Fintype.card κ + 2) * q + Fintype.card κ + 1) := by
  refine (card_le_of_isThresholdOver_depthTwoFeatures q IsLTF card_isLTF_le
    (IsDepthTwoWithGates q) fun _ hf => hf).trans_eq ?_
  rw [← pow_mul, ← pow_add]; congr 1; ring

/-! ### Upper level sets of a fixed real function and threshold shifts -/

/-- `g : X → Bool` is an **upper level set** of the real function `φ : X → ℝ` if
`g x = decide (τ ≤ φ x)` for some threshold `τ : ℝ`. -/
def IsUpperLevelSet {X : Type*} (φ : X → ℝ) (g : X → Bool) : Prop :=
  ∃ τ : ℝ, ∀ x : X, g x = decide (τ ≤ φ x)

noncomputable instance {X : Type*} (φ : X → ℝ) (g : X → Bool) :
    Decidable (IsUpperLevelSet φ g) := Classical.propDecidable _

/-- Upper level sets of a fixed function are nested, so an upper level set is determined by the
number of points where it is `true`. -/
theorem eq_of_isUpperLevelSet_of_card_eq {X : Type*} [Fintype X] {φ : X → ℝ} {g₁ g₂ : X → Bool}
    (h₁ : IsUpperLevelSet φ g₁) (h₂ : IsUpperLevelSet φ g₂)
    (hcard : #{x : X | g₁ x = true} = #{x : X | g₂ x = true}) : g₁ = g₂ := by
  classical
  have key : ∀ {g g' : X → Bool} {τ τ' : ℝ}, (∀ x, g x = decide (τ ≤ φ x)) →
      (∀ x, g' x = decide (τ' ≤ φ x)) → τ ≤ τ' →
      #{x : X | g x = true} = #{x : X | g' x = true} → g = g' := by
    intro g g' τ τ' h h' hle hc
    have hsub : (univ.filter fun x => g' x = true) ⊆ univ.filter fun x => g x = true := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and, h' x, h x, decide_eq_true_eq] at hx ⊢
      linarith
    have heq := eq_of_subset_of_card_le hsub hc.le
    funext x
    have hx : x ∈ univ.filter (fun x => g' x = true) ↔ x ∈ univ.filter (fun x => g x = true) := by
      rw [heq]
    simp only [mem_filter, mem_univ, true_and] at hx
    exact Bool.eq_iff_iff.mpr hx.symm
  obtain ⟨τ₁, h₁⟩ := h₁
  obtain ⟨τ₂, h₂⟩ := h₂
  rcases le_total τ₁ τ₂ with hle | hle
  · exact key h₁ h₂ hle hcard
  · exact (key h₂ h₁ hle hcard.symm).symm

/-- A fixed real function `φ : X → ℝ` has at most `|X| + 1` upper level sets. -/
theorem card_isUpperLevelSet_le {X : Type*} [Fintype X] [DecidableEq X] (φ : X → ℝ) :
    #{g : X → Bool | IsUpperLevelSet φ g} ≤ Fintype.card X + 1 := by
  classical
  let F : (X → Bool) → Fin (Fintype.card X + 1) := fun g =>
    ⟨#{x : X | g x = true}, Nat.lt_succ_of_le (card_filter_le _ _)⟩
  have hinj : Set.InjOn F ↑(univ.filter (IsUpperLevelSet φ)) := fun _ hg₁ _ hg₂ hF =>
    eq_of_isUpperLevelSet_of_card_eq (mem_filter.mp (mem_coe.mp hg₁)).2
      (mem_filter.mp (mem_coe.mp hg₂)).2 (congrArg Fin.val hF)
  exact (card_le_card_of_injOn F (fun _ _ => mem_univ _) hinj).trans_eq (by simp)

/-- A fixed real function `φ : X → ℝ` has at most `|X| - 1` nonconstant upper level sets. -/
theorem card_isUpperLevelSet_nonconst_le {X : Type*} [Fintype X] [DecidableEq X] (φ : X → ℝ) :
    #{g : X → Bool | IsUpperLevelSet φ g ∧ ∃ x y, g x ≠ g y} ≤ Fintype.card X - 1 := by
  classical
  let F : (X → Bool) → ℕ := fun g => #{x : X | g x = true} - 1
  have hbounds {g : X → Bool} (hg : ∃ x y, g x ≠ g y) :
      1 ≤ #{x : X | g x = true} ∧ #{x : X | g x = true} < Fintype.card X := by
    obtain ⟨x, y, hxy⟩ := hg
    obtain ⟨t, f, ht, hf⟩ : ∃ t f, g t = true ∧ g f = false := by
      cases hx : g x <;> cases hy : g y <;> rw [hx, hy] at hxy
      exacts [absurd rfl hxy, ⟨y, x, hy, hx⟩, ⟨x, y, hx, hy⟩, absurd rfl hxy]
    refine ⟨card_pos.mpr ⟨t, by simp [ht]⟩, ?_⟩
    exact (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun h => by
      simpa [hf] using (Finset.ext_iff.mp h f).mpr (mem_univ f)⟩)).trans_eq card_univ
  have hmaps : ∀ g ∈ univ.filter (fun g : X → Bool => IsUpperLevelSet φ g ∧ ∃ x y, g x ≠ g y),
      F g ∈ range (Fintype.card X - 1) := fun g hg => by
    have := hbounds (mem_filter.mp hg).2.2
    simp only [mem_range, F]; omega
  have hinj : Set.InjOn F
      ↑(univ.filter fun g : X → Bool => IsUpperLevelSet φ g ∧ ∃ x y, g x ≠ g y) :=
    fun g₁ hg₁ g₂ hg₂ hF => by
      have h₁ := mem_filter.mp (mem_coe.mp hg₁)
      have h₂ := mem_filter.mp (mem_coe.mp hg₂)
      have := hbounds h₁.2.2
      have := hbounds h₂.2.2
      exact eq_of_isUpperLevelSet_of_card_eq h₁.2.1 h₂.2.1 (by simp only [F] at hF; omega)
  exact (card_le_card_of_injOn F hmaps hinj).trans_eq (card_range _)

/-- `g : (κ → Bool) → Bool` is a **threshold shift** of the weight vector `β : κ → ℝ` if
`g = ltfEval β τ` for some threshold `τ : ℝ`. -/
def IsThresholdShift {κ : Type*} [Fintype κ] (β : κ → ℝ) (g : (κ → Bool) → Bool) : Prop :=
  ∃ τ : ℝ, ∀ u : κ → Bool, g u = ltfEval β τ u

noncomputable instance {κ : Type*} [Fintype κ] (β : κ → ℝ) (g : (κ → Bool) → Bool) :
    Decidable (IsThresholdShift β g) := Classical.propDecidable _

/-- Threshold shifts of `β` are the upper level sets of the linear form `u ↦ ∑ i, β i * u i`. -/
theorem isThresholdShift_iff_isUpperLevelSet {κ : Type*} [Fintype κ] (β : κ → ℝ)
    (g : (κ → Bool) → Bool) :
    IsThresholdShift β g ↔ IsUpperLevelSet (fun u : κ → Bool => ∑ i, β i * (u i).toNat) g :=
  Iff.rfl

/-- Threshold shifts of a fixed weight vector are nested, so a threshold shift is determined by the
number of its satisfying assignments. -/
theorem eq_of_isThresholdShift_of_card_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {β : κ → ℝ}
    {g₁ g₂ : (κ → Bool) → Bool} (h₁ : IsThresholdShift β g₁) (h₂ : IsThresholdShift β g₂)
    (hcard : #{u : κ → Bool | g₁ u = true} = #{u : κ → Bool | g₂ u = true}) : g₁ = g₂ :=
  eq_of_isUpperLevelSet_of_card_eq h₁ h₂ hcard

/-- A fixed weight vector `β : κ → ℝ` has at most `2 ^ |κ| + 1` threshold shifts. -/
theorem card_isThresholdShift_le {κ : Type*} [Fintype κ] [DecidableEq κ] (β : κ → ℝ) :
    #{g : (κ → Bool) → Bool | IsThresholdShift β g} ≤ 2 ^ Fintype.card κ + 1 :=
  (card_isUpperLevelSet_le _).trans_eq (by simp)

/-- A fixed weight vector `β : κ → ℝ` has at most `2 ^ |κ| - 1` nonconstant threshold shifts. -/
theorem card_isThresholdShift_nonconst_le {κ : Type*} [Fintype κ] [DecidableEq κ] (β : κ → ℝ) :
    #{g : (κ → Bool) → Bool | IsThresholdShift β g ∧ ∃ u v, g u ≠ g v} ≤
      2 ^ Fintype.card κ - 1 :=
  (card_isUpperLevelSet_nonconst_le _).trans_eq (by simp)

/-- `g : (κ → Bool) → Bool` is a **weight shift** over a finite set `W : Finset (κ → ℝ)` of weight
vectors if it is the constant `false` function or a threshold shift of some `β ∈ W`. -/
def IsWeightShift {κ : Type*} [Fintype κ] (W : Finset (κ → ℝ)) (g : (κ → Bool) → Bool) : Prop :=
  g = (fun _ => false) ∨ ∃ β ∈ W, IsThresholdShift β g

noncomputable instance {κ : Type*} [Fintype κ] (W : Finset (κ → ℝ)) (g : (κ → Bool) → Bool) :
    Decidable (IsWeightShift W g) := Classical.propDecidable _

/-- Every weight shift is a linear threshold function. -/
theorem IsWeightShift.isLTF {κ : Type*} [Fintype κ] {W : Finset (κ → ℝ)}
    {g : (κ → Bool) → Bool} (h : IsWeightShift W g) : IsLTF g := by
  rcases h with rfl | ⟨β, -, τ, hτ⟩
  exacts [isLTF_const false, ⟨β, τ, hτ⟩]

/-- There are at most `(2 ^ |κ| + 1) * min (#W + 1) ((2 ^ |κ| + 1) ^ |κ|)` weight shifts over
`W : Finset (κ → ℝ)`. -/
theorem card_isWeightShift_le {κ : Type*} [Fintype κ] [DecidableEq κ] (W : Finset (κ → ℝ)) :
    #{g : (κ → Bool) → Bool | IsWeightShift W g} ≤
      (2 ^ Fintype.card κ + 1) * min (#W + 1) ((2 ^ Fintype.card κ + 1) ^ Fintype.card κ) := by
  classical
  have hW : #{g : (κ → Bool) → Bool | IsWeightShift W g} ≤
      (2 ^ Fintype.card κ + 1) * (#W + 1) := by
    have hsub : (univ.filter fun g : (κ → Bool) → Bool => IsWeightShift W g) ⊆
        insert (fun _ => false) (W.biUnion fun β => univ.filter (IsThresholdShift β)) := by
      intro g hg
      rcases (mem_filter.mp hg).2 with rfl | ⟨β, hβ, hshift⟩
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨β, hβ, mem_filter.mpr ⟨mem_univ _, hshift⟩⟩)
    refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
    have hbi := (card_biUnion_le (s := W) (t := fun β => univ.filter (IsThresholdShift β))).trans
      (sum_le_sum fun β _ => card_isThresholdShift_le (κ := κ) β)
    rw [sum_const, smul_eq_mul] at hbi
    have hexp : (2 ^ Fintype.card κ + 1) * (#W + 1) =
        #W * (2 ^ Fintype.card κ + 1) + (2 ^ Fintype.card κ + 1) := by ring
    have hpos : 1 ≤ 2 ^ Fintype.card κ + 1 := Nat.le_add_left _ _
    rw [hexp]; linarith
  have hLTF : #{g : (κ → Bool) → Bool | IsWeightShift W g} ≤
      (2 ^ Fintype.card κ + 1) * (2 ^ Fintype.card κ + 1) ^ Fintype.card κ := by
    rw [← pow_succ']
    exact (card_le_card fun g hg => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2.isLTF⟩).trans
      card_isLTF_le
  rcases min_choice (#W + 1) ((2 ^ Fintype.card κ + 1) ^ Fintype.card κ) with h | h <;> rw [h]
  exacts [hW, hLTF]

/-- A Boolean function `f : (κ → Bool) → Bool` belongs to `IsDepthTwoOverWeights W q` if it is a
threshold function over `q` weight shifts over `W` and the `|κ|` direct input coordinates. Unlike
`IsDepthTwoWithGates q`, the bottom weight vectors are drawn from the fixed finite set `W`; only
their thresholds are free. -/
def IsDepthTwoOverWeights {κ : Type*} [Fintype κ] (W : Finset (κ → ℝ)) (q : ℕ)
    (f : (κ → Bool) → Bool) : Prop :=
  ∃ g : Fin q → (κ → Bool) → Bool,
    (∀ r : Fin q, IsWeightShift W (g r)) ∧ IsThresholdOver (depthTwoFeatures q g) f

noncomputable instance {κ : Type*} [Fintype κ] (W : Finset (κ → ℝ)) (q : ℕ)
    (f : (κ → Bool) → Bool) : Decidable (IsDepthTwoOverWeights W q f) := Classical.propDecidable _

/-- Every function in `IsDepthTwoOverWeights W q` belongs to `IsDepthTwoWithGates q`. -/
theorem IsDepthTwoOverWeights.isDepthTwoWithGates {κ : Type*} [Fintype κ]
    {W : Finset (κ → ℝ)} {q : ℕ} {f : (κ → Bool) → Bool} (hf : IsDepthTwoOverWeights W q f) :
    IsDepthTwoWithGates q f :=
  let ⟨g, hg, hthr⟩ := hf; ⟨g, fun r => (hg r).isLTF, hthr⟩

/-- `IsDepthTwoOverWeights W` is monotone in the bottom gate budget `q`. -/
theorem IsDepthTwoOverWeights.mono {κ : Type*} [Fintype κ] {W : Finset (κ → ℝ)} {q₁ q₂ : ℕ}
    (hq : q₁ ≤ q₂) {f : (κ → Bool) → Bool} (hf : IsDepthTwoOverWeights W q₁ f) :
    IsDepthTwoOverWeights W q₂ f := by
  rcases hf with ⟨g, hg, hthr⟩
  refine ⟨padFeatures g, fun r => ?_, hthr.padFeatures hq⟩
  rcases padFeatures_eq g r with ⟨r', hr'⟩ | hr' <;> rw [hr']
  exacts [hg r', Or.inl rfl]

/-- `IsDepthTwoOverWeights W q` is monotone in the set `W` of bottom weight vectors. -/
theorem IsDepthTwoOverWeights.mono_weights {κ : Type*} [Fintype κ] {W₁ W₂ : Finset (κ → ℝ)}
    (hW : W₁ ⊆ W₂) {q : ℕ} {f : (κ → Bool) → Bool} (hf : IsDepthTwoOverWeights W₁ q f) :
    IsDepthTwoOverWeights W₂ q f := by
  rcases hf with ⟨g, hg, hthr⟩
  exact ⟨g, fun r => (hg r).imp_right fun ⟨β, hβ, hshift⟩ => ⟨β, hW hβ, hshift⟩, hthr⟩

/-- Every constant Boolean function belongs to `IsDepthTwoOverWeights W q`. -/
theorem isDepthTwoOverWeights_const {κ : Type*} [Fintype κ] (W : Finset (κ → ℝ)) (q : ℕ)
    (b : Bool) : IsDepthTwoOverWeights W q fun _ => b := by
  refine ⟨fun _ _ => false, fun _ => Or.inl rfl, 0, if b then 0 else 1, fun u => ?_⟩
  cases b <;> simp [ltfEval]

/-- **Counting depth-two threshold functions over fixed bottom weight vectors**: there are at most
`((2 ^ |κ| + 1) * min (#W + 1) ((2 ^ |κ| + 1) ^ |κ|)) ^ q * (2 ^ |κ| + 1) ^ (q + |κ| + 1)`
functions in `IsDepthTwoOverWeights W q`. Each bottom gate costs `O(|κ| + log #W)` bits, compared
with the `O(|κ| ^ 2)` bits of an arbitrary LTF in `card_isDepthTwoWithGates_le`. -/
theorem card_isDepthTwoOverWeights_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (W : Finset (κ → ℝ)) (q : ℕ) :
    #{f : (κ → Bool) → Bool | IsDepthTwoOverWeights W q f} ≤
      ((2 ^ Fintype.card κ + 1) * min (#W + 1) ((2 ^ Fintype.card κ + 1) ^ Fintype.card κ)) ^ q *
        (2 ^ Fintype.card κ + 1) ^ (q + Fintype.card κ + 1) :=
  card_le_of_isThresholdOver_depthTwoFeatures q (IsWeightShift W) (card_isWeightShift_le W)
    (IsDepthTwoOverWeights W q) fun _ hf => hf

/-! ### Embedded subcube completions and collapse of depth-two threshold circuits -/

/-- Lift an assignment `u : κ → Bool` along `emb : κ → ι` (`false` outside `Set.range emb`). -/
noncomputable def liftAssign {κ ι : Type*} (emb : κ → ι) (u : κ → Bool) (i : ι) : Bool :=
  Function.extend emb u (fun _ => false) i

/-- Replace the coordinates of `w : ι → Bool` inside `univ.image emb` by `u : κ → Bool`. -/
noncomputable def embedUpdate {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    (emb : κ → ι) (w : ι → Bool) (u : κ → Bool) : ι → Bool :=
  restrictUpdate (univ.image emb) w (liftAssign emb u)

@[simp] theorem liftAssign_emb {κ ι : Type*}
    {emb : κ → ι} (hinj : Function.Injective emb) (u : κ → Bool) (j : κ) :
    liftAssign emb u (emb j) = u j := by
  simp only [liftAssign, hinj.extend_apply]

@[simp] theorem embedUpdate_emb {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    {emb : κ → ι} (hinj : Function.Injective emb) (w : ι → Bool) (u : κ → Bool) (j : κ) :
    embedUpdate emb w u (emb j) = u j := by
  rw [embedUpdate, restrictUpdate_of_mem _ _ (mem_image_of_mem emb (mem_univ j)),
    liftAssign_emb hinj]

@[simp] theorem embedUpdate_of_notMem {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    {emb : κ → ι} (w : ι → Bool) (u : κ → Bool) {i : ι} (hi : i ∉ univ.image emb) :
    embedUpdate emb w u i = w i := restrictUpdate_of_notMem w (liftAssign emb u) hi

/-- Involution on `(ι → Bool) × (κ → Bool)` swapping `w` on `univ.image emb` with `u`. -/
noncomputable def embedUpdateSwap {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    (emb : κ → ι) (p : (ι → Bool) × (κ → Bool)) : (ι → Bool) × (κ → Bool) :=
  (embedUpdate emb p.1 p.2, fun j => p.1 (emb j))

theorem embedUpdateSwap_involutive {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    {emb : κ → ι} (hinj : Function.Injective emb) :
    Function.Involutive (embedUpdateSwap emb) := fun ⟨w, u⟩ => by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · by_cases hi : i ∈ univ.image emb
    · rcases mem_image.mp hi with ⟨j, -, rfl⟩; simp [embedUpdateSwap, embedUpdate_emb hinj]
    · simp [embedUpdateSwap, embedUpdate_of_notMem _ _ hi]
  · simp [embedUpdateSwap, embedUpdate_emb hinj]

/-- Summing `#{u : κ → Bool | P (embedUpdate emb w u)}` over all `w : ι → Bool` equals
`2 ^ |κ| * #{w : ι → Bool | P w}`. -/
theorem sum_card_filter_embedUpdate {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {emb : κ → ι} (hinj : Function.Injective emb) (P : (ι → Bool) → Prop)
    [DecidablePred P] : (∑ w : ι → Bool, #{u : κ → Bool | P (embedUpdate emb w u)}) =
      2 ^ Fintype.card κ * #{w : ι → Bool | P w} := by
  let e : Equiv.Perm ((ι → Bool) × (κ → Bool)) := (embedUpdateSwap_involutive hinj).toPerm
  have he (p : (ι → Bool) × (κ → Bool)) : (e p).1 = embedUpdate emb p.1 p.2 := rfl
  have hsum := Equiv.sum_comp e (fun p : (ι → Bool) × (κ → Bool) => if P p.1 then (1 : ℕ) else 0)
  have hrhs (w : ι → Bool) : (∑ _u : κ → Bool, if P w then (1 : ℕ) else 0) =
      2 ^ Fintype.card κ * (if P w then 1 else 0) := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul]
  simp only [he, Fintype.sum_prod_type, hrhs, ← mul_sum] at hsum
  simpa only [← card_filter] using hsum

/-- Splitting `∑ i : ι, a i * (embedUpdate emb w u i).toNat` into outside and live parts. -/
theorem sum_mul_embedUpdate {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {emb : κ → ι} (hinj : Function.Injective emb) (a : ι → ℝ) (w : ι → Bool) (u : κ → Bool) :
    (∑ i : ι, a i * (embedUpdate emb w u i).toNat) =
      (∑ i ∈ (univ.image emb)ᶜ, a i * (w i).toNat) + ∑ j : κ, a (emb j) * (u j).toNat := by
  rw [← sum_compl_add_sum (univ.image emb) fun i => a i * ((embedUpdate emb w u i).toNat : ℝ)]
  congr 1
  · refine sum_congr rfl fun i hi => ?_; rw [mem_compl] at hi; rw [embedUpdate_of_notMem w u hi]
  · rw [sum_image fun j₁ _ j₂ _ h => hinj h]
    exact sum_congr rfl fun j _ => by rw [embedUpdate_emb hinj]

/-- Any LTF `ltfEval a θ` restricted via `embedUpdate emb w` is an LTF on `κ → Bool`. -/
theorem ltfEval_embedUpdate {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {emb : κ → ι} (hinj : Function.Injective emb) (a : ι → ℝ) (θ : ℝ)
    (w : ι → Bool) (u : κ → Bool) : ltfEval a θ (embedUpdate emb w u) =
      ltfEval (fun j => a (emb j)) (θ - ∑ i ∈ (univ.image emb)ᶜ, a i * (w i).toNat) u := by
  simp only [ltfEval, sum_mul_embedUpdate hinj, sub_le_iff_le_add', add_comm]

theorem isLTF_ltfEval_embedUpdate {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {emb : κ → ι} (hinj : Function.Injective emb) (a : ι → ℝ) (θ : ℝ) (w : ι → Bool) :
    IsLTF (fun u : κ → Bool => ltfEval a θ (embedUpdate emb w u)) :=
  ⟨fun j => a (emb j), θ - ∑ i ∈ (univ.image emb)ᶜ, a i * (w i).toNat,
    ltfEval_embedUpdate hinj a θ w⟩

/-- Any Boolean function `f : (ι → Bool) → Bool` satisfying `ForcedToAtMostOne f (univ.image emb) w`
has `((f (embedUpdate emb w u)).toNat : ℝ) = c₀ + ∑ j : κ, d j * (u j).toNat`. -/
theorem exists_linear_of_forcedToAtMostOne {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    {emb : κ → ι} (hinj : Function.Injective emb) {f : (ι → Bool) → Bool} {w : ι → Bool}
    (hf : ForcedToAtMostOne f (univ.image emb) w) : ∃ (c₀ : ℝ) (d : κ → ℝ), ∀ u : κ → Bool,
      ((f (embedUpdate emb w u)).toNat : ℝ) = c₀ + ∑ j : κ, d j * (u j).toNat := by
  classical
  rw [forcedToAtMostOne_iff_const_or_literal] at hf
  rcases hf with ⟨c, hc⟩ | ⟨i₀, hi₀, hlit | hneg⟩
  · refine ⟨c.toNat, 0, fun u => ?_⟩; rw [embedUpdate, hc (liftAssign emb u)]; simp
  · rcases mem_image.mp hi₀ with ⟨j₀, -, rfl⟩
    refine ⟨0, fun j => if j = j₀ then 1 else 0, fun u => ?_⟩
    rw [embedUpdate, hlit (liftAssign emb u), liftAssign_emb hinj]; simp
  · rcases mem_image.mp hi₀ with ⟨j₀, -, rfl⟩
    refine ⟨1, fun j => if j = j₀ then -1 else 0, fun u => ?_⟩
    rw [embedUpdate, hneg (liftAssign emb u), liftAssign_emb hinj]
    simp only [ite_mul, neg_one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    cases u j₀ <;> norm_num

/-- Predecessor gates of `top` whose depth-1 LTF is not `ForcedToConst` outside `B` by `w`. -/
noncomputable def unforcedConstGates {n g : ℕ} (p : Program signature n g) (top : Fin g)
    (B : Finset (Fin n)) (w : Fin n → Bool) : Finset (Fin g) :=
  (gateSupport p top).filter fun k =>
    ¬ ForcedToConst (ltfEval (inputWeight p k) (p.lines k).op.threshold) B w

/-- Predecessor gates of `top` whose depth-1 LTF is not `ForcedToAtMostOne` outside `B` by `w`. -/
noncomputable def unforcedAtMostOneGates {n g : ℕ} (p : Program signature n g) (top : Fin g)
    (B : Finset (Fin n)) (w : Fin n → Bool) : Finset (Fin g) :=
  (gateSupport p top).filter fun k =>
    ¬ ForcedToAtMostOne (ltfEval (inputWeight p k) (p.lines k).op.threshold) B w

/-- Number of bottom gates of a circuit output `o` not forced to a constant outside `B` by `w`. -/
noncomputable def circuitUnforcedConstCount {n : ℕ} (c : Circuit signature n 1) (o : Fin 1)
    (B : Finset (Fin n)) (w : Fin n → Bool) : ℕ :=
  match c.outputs o with | .input _ => 0 | .gate top => #(unforcedConstGates c.program top B w)

/-- Number of bottom gates of `o` not forced to a function of at most one input outside `B`. -/
noncomputable def circuitUnforcedAtMostOneCount {n : ℕ} (c : Circuit signature n 1) (o : Fin 1)
    (B : Finset (Fin n)) (w : Fin n → Bool) : ℕ :=
  match c.outputs o with | .input _ => 0 | .gate top => #(unforcedAtMostOneGates c.program top B w)

/-- `circuitUnforcedAtMostOneCount c o B w ≤ circuitUnforcedConstCount c o B w`. -/
theorem circuitUnforcedAtMostOneCount_le_circuitUnforcedConstCount {n : ℕ}
    (c : Circuit signature n 1) (o : Fin 1) (B : Finset (Fin n)) (w : Fin n → Bool) :
    circuitUnforcedAtMostOneCount c o B w ≤ circuitUnforcedConstCount c o B w := by
  unfold circuitUnforcedAtMostOneCount circuitUnforcedConstCount
  cases c.outputs o <;> [exact le_rfl; exact card_le_card fun k hk => mem_filter.mpr
    ⟨(mem_filter.mp hk).1, fun h => (mem_filter.mp hk).2 h.forcedToAtMostOne⟩]

/-- Every gate `k ∈ gateSupport p top` has depth strictly less than `p.depths top`. -/
theorem depths_lt_of_mem_gateSupport {n g : ℕ} (p : Program signature n g) {top k : Fin g}
    (hk : k ∈ gateSupport p top) : p.depths k < p.depths top := by
  rw [mem_gateSupport] at hk; unfold gateWeight lineWeight at hk
  obtain ⟨a, ha, _⟩ := exists_ne_zero_of_sum_ne_zero hk
  have hlt := p.wireDepths_lines_lt top a; rwa [(mem_filter.mp ha).2] at hlt

/-- The **live weight vectors** of a circuit output `o` along `emb : κ → Fin n`: the restrictions
`fun j => inputWeight c.program k (emb j)` of the input weight vectors of the bottom gates
`k ∈ gateSupport c.program top` read by the output gate `top` (empty if `o` is an input wire).
They depend on `emb` but not on the values of the fixed inputs. -/
noncomputable def circuitLiveWeights {κ : Type*} [Fintype κ] {n : ℕ}
    (c : Circuit signature n 1) (o : Fin 1) (emb : κ → Fin n) : Finset (κ → ℝ) :=
  match c.outputs o with
  | .input _ => ∅
  | .gate top => (gateSupport c.program top).image fun k j => inputWeight c.program k (emb j)

/-- A circuit output has at most `c.size` live weight vectors. -/
theorem card_circuitLiveWeights_le_size {κ : Type*} [Fintype κ] {n : ℕ}
    (c : Circuit signature n 1) (o : Fin 1) (emb : κ → Fin n) :
    #(circuitLiveWeights c o emb) ≤ c.size := by
  classical
  unfold circuitLiveWeights
  cases c.outputs o with
  | input _ => exact Nat.zero_le _
  | gate top => exact card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))

/-- A circuit output has at most `c.wireCount` live weight vectors: every bottom gate read by the
output gate contributes an active gate-to-gate wire. -/
theorem card_circuitLiveWeights_le_wireCount {κ : Type*} [Fintype κ] {n : ℕ}
    (c : Circuit signature n 1) (o : Fin 1) (emb : κ → Fin n) :
    #(circuitLiveWeights c o emb) ≤ c.wireCount := by
  classical
  unfold circuitLiveWeights
  cases c.outputs o with
  | input _ => exact Nat.zero_le _
  | gate top =>
    calc #((gateSupport c.program top).image fun k j => inputWeight c.program k (emb j))
        ≤ #(gateSupport c.program top) := card_image_le
      _ ≤ #(inputSupport c.program top) + #(gateSupport c.program top) := Nat.le_add_left _ _
      _ = #(lineSupport (c.program.lines top)) := (card_lineSupport_eq _ _).symm
      _ ≤ c.wireCount := single_le_sum (f := fun gate => #(lineSupport (c.program.lines gate)))
          (fun _ _ => Nat.zero_le _) (mem_univ top)

/-- **Depth-Two Circuit Restriction Collapse over Fixed Weights**: for any weighted threshold
circuit `c : Circuit signature n 1` of depth at most `2` and any injective live-variable embedding
`emb : κ → Fin n`, restricting `c` outside `univ.image emb` to `w` produces a function in
`IsDepthTwoOverWeights (circuitLiveWeights c o emb) (circuitUnforcedAtMostOneCount c o
(univ.image emb) w)`. The surviving bottom gates keep their weights on the live coordinates; only
their thresholds depend on `w`. -/
theorem isDepthTwoOverWeights_eval_embedUpdate {κ : Type*} [Fintype κ]
    {n : ℕ} (c : Circuit signature n 1) (hd : c.depth ≤ 2) (o : Fin 1)
    {emb : κ → Fin n} (hinj : Function.Injective emb) (w : Fin n → Bool) :
    IsDepthTwoOverWeights (circuitLiveWeights c o emb)
      (circuitUnforcedAtMostOneCount c o (univ.image emb) w)
      (fun u : κ → Bool => c.eval interpretation (embedUpdate emb w u) o) := by
  classical
  have hout_le : c.outputDepths o ≤ 2 := (c.outputDepths_le_depth o).trans hd
  unfold circuitUnforcedAtMostOneCount circuitLiveWeights
  cases hout : c.outputs o with
  | input i₀ =>
    dsimp only
    have hval (x : Fin n → Bool) :
        c.eval interpretation x o = ltfEval (fun i : Fin n => if i = i₀ then 1 else 0) 1 x := by
      simp only [Circuit.eval, Function.comp_apply, hout, Program.trace, Wire.elim_input, ltfEval,
        ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
      cases x i₀ <;> simp
    refine ⟨Fin.elim0, fun r => r.elim0, Sum.elim Fin.elim0 (fun j => if emb j = i₀ then 1 else 0),
      1 - ∑ i ∈ (univ.image emb)ᶜ, (if i = i₀ then (1 : ℝ) else 0) * (w i).toNat, fun u => ?_⟩
    dsimp only; rw [hval, ltfEval_embedUpdate hinj]
    unfold ltfEval depthTwoFeatures; congr 2; simp [Fintype.sum_sum_type]
  | gate top =>
    dsimp only
    have htop_depth : c.program.depths top ≤ 2 := by
      simpa [Circuit.outputDepths, hout] using hout_le
    set U := unforcedAtMostOneGates c.program top (univ.image emb) w
    set F := (gateSupport c.program top).filter fun k =>
      ForcedToAtMostOne (ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold)
        (univ.image emb) w
    let ev (k : Fin c.size) (u : κ → Bool) : ℝ :=
      ((c.program.eval interpretation (embedUpdate emb w u) k).toNat : ℝ)
    have hk_ltf (k : Fin c.size) (hk : k ∈ gateSupport c.program top) (x : Fin n → Bool) :
        c.program.eval interpretation x k =
          ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold x := by
      have hlt := depths_lt_of_mem_gateSupport c.program hk
      exact eval_eq_ltfEval_inputWeight_of_depths_le_one c.program x (by omega)
    have hlin (k : Fin c.size) : ∃ (c₀ : ℝ) (d : κ → ℝ), k ∈ F → ∀ u : κ → Bool,
        ev k u = c₀ + ∑ j : κ, d j * (u j).toNat := by
      by_cases hkF : k ∈ F
      · obtain ⟨c₀, d, hcd⟩ := exists_linear_of_forcedToAtMostOne hinj (mem_filter.mp hkF).2
        exact ⟨c₀, d, fun _ u => by dsimp only [ev]; rw [hk_ltf k (mem_filter.mp hkF).1, hcd u]⟩
      · exact ⟨0, 0, fun h => (hkF h).elim⟩
    choose c₀ d hcd using hlin
    let eU : Fin #U ≃ U := Fintype.equivOfCardEq (by simp)
    let g : Fin #U → (κ → Bool) → Bool := fun r u =>
      ltfEval (inputWeight c.program (eU r).val) (c.program.lines (eU r).val).op.threshold
        (embedUpdate emb w u)
    let a : Fin #U ⊕ κ → ℝ := Sum.elim (fun r => gateWeight c.program top (eU r).val)
      (fun j => inputWeight c.program top (emb j) + ∑ k ∈ F, gateWeight c.program top k * d k j)
    let θ : ℝ := (c.program.lines top).op.threshold -
      ((∑ i ∈ (univ.image emb)ᶜ, inputWeight c.program top i * (w i).toNat) +
        ∑ k ∈ F, gateWeight c.program top k * c₀ k)
    refine ⟨g, fun r => Or.inr ⟨fun j => inputWeight c.program (eU r).val (emb j),
      mem_image_of_mem _ (mem_filter.mp (eU r).property).1, _, ltfEval_embedUpdate hinj _ _ w⟩,
      a, θ, fun u => ?_⟩
    dsimp only; rw [Circuit.eval_of_output_eq_gate hout, eval_gate_eq, sum_mul_embedUpdate hinj]
    have hgate_split : (∑ k : Fin c.size, gateWeight c.program top k * ev k u) =
        (∑ k ∈ U, gateWeight c.program top k * ev k u) +
        ∑ k ∈ F, gateWeight c.program top k * ev k u := by
      have hsupp : (∑ k : Fin c.size, gateWeight c.program top k * ev k u) =
          ∑ k ∈ gateSupport c.program top, gateWeight c.program top k * ev k u := by
        refine (sum_subset (subset_univ _) fun k _ hk => ?_).symm
        rw [mem_gateSupport, not_not] at hk; simp [hk]
      rw [hsupp, ← sum_filter_not_add_sum_filter (gateSupport c.program top)
        (fun k => ForcedToAtMostOne
          (ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold)
          (univ.image emb) w)]
      rfl
    have hU_sum : (∑ k ∈ U, gateWeight c.program top k * ev k u) =
        ∑ r : Fin #U, a (Sum.inl r) * ((depthTwoFeatures #U g (Sum.inl r) u).toNat : ℝ) := by
      rw [← sum_coe_sort U, ← eU.sum_comp]; refine sum_congr rfl fun r _ => ?_
      simp only [a, g, ev, depthTwoFeatures, Sum.elim_inl,
        hk_ltf (eU r).val (mem_filter.mp (eU r).property).1]
    have hF_sum : (∑ k ∈ F, gateWeight c.program top k * ev k u) =
        (∑ k ∈ F, gateWeight c.program top k * c₀ k) +
          ∑ j : κ, (∑ k ∈ F, gateWeight c.program top k * d k j) * (u j).toNat := by
      rw [sum_congr rfl fun k hk => congrArg _ (hcd k hk u)]
      simp only [mul_add, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
      exact congrArg _ sum_comm
    change decide ((c.program.lines top).op.threshold ≤
      ((∑ i ∈ (univ.image emb)ᶜ, inputWeight c.program top i * (w i).toNat) +
        ∑ j : κ, inputWeight c.program top (emb j) * (u j).toNat) +
        ∑ k : Fin c.size, gateWeight c.program top k * ev k u) = _
    rw [hgate_split, hU_sum, hF_sum]; unfold ltfEval; rw [Fintype.sum_sum_type]
    simp only [a, θ, depthTwoFeatures, Sum.elim_inr, add_mul, sum_add_distrib, sub_le_iff_le_add']
    exact decide_eq_decide.mpr ⟨fun h => by linarith, fun h => by linarith⟩

/-- Monotonicity corollary of `isDepthTwoOverWeights_eval_embedUpdate` using
`circuitUnforcedConstCount`. -/
theorem isDepthTwoOverWeights_eval_embedUpdate_const {κ : Type*} [Fintype κ]
    {n : ℕ} (c : Circuit signature n 1) (hd : c.depth ≤ 2) (o : Fin 1)
    {emb : κ → Fin n} (hinj : Function.Injective emb) (w : Fin n → Bool) :
    IsDepthTwoOverWeights (circuitLiveWeights c o emb)
      (circuitUnforcedConstCount c o (univ.image emb) w)
      (fun u : κ → Bool => c.eval interpretation (embedUpdate emb w u) o) := by
  classical
  exact (isDepthTwoOverWeights_eval_embedUpdate c hd o hinj w).mono
    (circuitUnforcedAtMostOneCount_le_circuitUnforcedConstCount c o (univ.image emb) w)

/-- **Depth-Two Circuit Restriction Collapse**: for any weighted threshold circuit
`c : Circuit signature n 1` of depth at most `2` and any injective live-variable embedding
`emb : κ → Fin n`, restricting `c` outside `univ.image emb` to `w` produces a function in
`IsDepthTwoWithGates (circuitUnforcedAtMostOneCount c o (univ.image emb) w)`. -/
theorem isDepthTwoWithGates_eval_embedUpdate {κ : Type*} [Fintype κ]
    {n : ℕ} (c : Circuit signature n 1) (hd : c.depth ≤ 2) (o : Fin 1)
    {emb : κ → Fin n} (hinj : Function.Injective emb) (w : Fin n → Bool) :
    IsDepthTwoWithGates (circuitUnforcedAtMostOneCount c o (univ.image emb) w)
      (fun u : κ → Bool => c.eval interpretation (embedUpdate emb w u) o) := by
  classical exact (isDepthTwoOverWeights_eval_embedUpdate c hd o hinj w).isDepthTwoWithGates

/-- Monotonicity corollary of `isDepthTwoWithGates_eval_embedUpdate` using
`circuitUnforcedConstCount`. -/
theorem isDepthTwoWithGates_eval_embedUpdate_const {κ : Type*} [Fintype κ]
    {n : ℕ} (c : Circuit signature n 1) (hd : c.depth ≤ 2) (o : Fin 1)
    {emb : κ → Fin n} (hinj : Function.Injective emb) (w : Fin n → Bool) :
    IsDepthTwoWithGates (circuitUnforcedConstCount c o (univ.image emb) w)
      (fun u : κ → Bool => c.eval interpretation (embedUpdate emb w u) o) := by
  classical exact (isDepthTwoOverWeights_eval_embedUpdate_const c hd o hinj w).isDepthTwoWithGates

/-! ### Expected unforced gate counts under block-partition random restrictions -/

/-- Exchanging a count over `k ∈ G` with sums over `σ` and `w`: both sides count the triples
`(k, σ, w)` with `k ∈ G` and `P k σ w`. -/
private theorem sum_sum_card_filter_comm {α β γ : Type*} [Fintype β] [Fintype γ] (G : Finset α)
    (P : α → β → γ → Prop) [∀ k σ w, Decidable (P k σ w)] :
    (∑ σ : β, ∑ w : γ, (#{k ∈ G | P k σ w} : ℝ)) = ∑ k ∈ G, ∑ σ : β, (#{w : γ | P k σ w} : ℝ) := by
  simp_rw [← sum_boole]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

/-- Averaging the number of gates `k ∈ G` whose depth-1 LTF is not `ForcedToConst` outside
`blockLiveSet blockVar σ` by `w`, over all block selections `σ : κ → τ` and assignments
`w : Fin n → Bool`, gives at most `|κ → τ| * 2 ^ n * (4 * (1 / |τ|) * c.size * √n)`, for any set
`G` of gates of `c`. -/
theorem sum_card_filter_not_forcedToConst_blockLiveSet_le {κ τ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype τ] {n t : ℕ}
    (c : Circuit signature n t) (G : Finset (Fin c.size)) (blockVar : κ → τ → Fin n)
    (hinj : ∀ j₁ t₁ j₂ t₂, blockVar j₁ t₁ = blockVar j₂ t₂ → j₁ = j₂ ∧ t₁ = t₂) :
    (∑ σ : κ → τ, ∑ w : Fin n → Bool, (#{k ∈ G | ¬ ForcedToConst
      (ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold)
      (blockLiveSet blockVar σ) w} : ℝ)) ≤
      (Fintype.card (κ → τ) : ℝ) * (2 : ℝ) ^ n *
        (4 * (1 / (Fintype.card τ : ℝ)) * (c.size : ℝ) * Real.sqrt (n : ℝ)) := by
  rw [sum_sum_card_filter_comm]
  have hgate (k : Fin c.size) : (∑ σ : κ → τ, (#{w : Fin n → Bool | ¬ ForcedToConst
      (ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold)
      (blockLiveSet blockVar σ) w} : ℝ)) ≤ (Fintype.card (κ → τ) : ℝ) * (2 : ℝ) ^ n *
        (4 * (1 / (Fintype.card τ : ℝ)) * Real.sqrt (n : ℝ)) := by
    refine (sum_card_not_forcedToConst_blockLiveSet_le blockVar hinj _ _).trans ?_
    rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)) (by positivity)
    exact_mod_cast (card_le_univ _).trans_eq (by simp)
  refine (sum_le_sum fun k _ => hgate k).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard : (#G : ℝ) ≤ (c.size : ℝ) := by
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)
  nlinarith [(by positivity : (0 : ℝ) ≤ (Fintype.card (κ → τ) : ℝ) * (2 : ℝ) ^ n *
    (4 * (1 / (Fintype.card τ : ℝ)) * Real.sqrt (n : ℝ)))]

/-- Averaging the number of gates `k ∈ G` whose depth-1 LTF is not `ForcedToAtMostOne` outside
`blockLiveSet blockVar σ` by `w`, over all block selections `σ : κ → τ` and assignments
`w : Fin n → Bool`, gives at most `|κ → τ| * 2 ^ n * (4 * c.wireCount * (1 / |τ|) * √(1 / |τ|))`,
for any set `G` of gates of `c`. -/
theorem sum_card_filter_not_forcedToAtMostOne_blockLiveSet_le {κ τ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype τ] {n t : ℕ}
    (c : Circuit signature n t) (G : Finset (Fin c.size)) (blockVar : κ → τ → Fin n)
    (hinj : ∀ j₁ t₁ j₂ t₂, blockVar j₁ t₁ = blockVar j₂ t₂ → j₁ = j₂ ∧ t₁ = t₂) :
    (∑ σ : κ → τ, ∑ w : Fin n → Bool, (#{k ∈ G | ¬ ForcedToAtMostOne
      (ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold)
      (blockLiveSet blockVar σ) w} : ℝ)) ≤
      (Fintype.card (κ → τ) : ℝ) * (2 : ℝ) ^ n * (4 * (c.wireCount : ℝ) *
        (1 / (Fintype.card τ : ℝ)) * Real.sqrt (1 / (Fintype.card τ : ℝ))) := by
  rw [sum_sum_card_filter_comm]
  refine (sum_le_sum fun k _ =>
    sum_card_not_forcedToAtMostOne_blockLiveSet_le blockVar hinj _ _).trans ?_
  rw [Fintype.card_fin]
  have hwire : (∑ k ∈ G, (#(ltfSupport (inputWeight c.program k)) : ℝ)) ≤ (c.wireCount : ℝ) := by
    simp_rw [ltfSupport_inputWeight_eq_inputSupport]
    exact_mod_cast (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans
      c.inputWireCount_le_wireCount
  have hfactor : (∑ k ∈ G, (Fintype.card (κ → τ) : ℝ) * (2 : ℝ) ^ n *
      (4 * (#(ltfSupport (inputWeight c.program k)) : ℝ) *
        (1 / (Fintype.card τ : ℝ)) * Real.sqrt (1 / (Fintype.card τ : ℝ)))) =
      (Fintype.card (κ → τ) : ℝ) * (2 : ℝ) ^ n *
        (4 * (1 / (Fintype.card τ : ℝ)) * Real.sqrt (1 / (Fintype.card τ : ℝ))) *
        ∑ k ∈ G, (#(ltfSupport (inputWeight c.program k)) : ℝ) := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [hfactor]
  nlinarith [(by positivity : (0 : ℝ) ≤ (Fintype.card (κ → τ) : ℝ) * (2 : ℝ) ^ n *
    (4 * (1 / (Fintype.card τ : ℝ)) * Real.sqrt (1 / (Fintype.card τ : ℝ))))]

/-- Averaging `circuitUnforcedConstCount c o (blockLiveSet blockVar σ) w` over all block selections
`σ : κ → τ` and assignments `w : Fin n → Bool` gives at most
`|κ → τ| * 2 ^ n * (4 * (1 / |τ|) * c.size * √n)`. -/
theorem sum_circuitUnforcedConstCount_blockLiveSet_le {κ τ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype τ] {n : ℕ}
    (c : Circuit signature n 1) (o : Fin 1) (blockVar : κ → τ → Fin n)
    (hinj : ∀ j₁ t₁ j₂ t₂, blockVar j₁ t₁ = blockVar j₂ t₂ → j₁ = j₂ ∧ t₁ = t₂) :
    (∑ σ : κ → τ, ∑ w : Fin n → Bool,
      (circuitUnforcedConstCount c o (blockLiveSet blockVar σ) w : ℝ)) ≤
      (Fintype.card (κ → τ) : ℝ) * (2 : ℝ) ^ n *
        (4 * (1 / (Fintype.card τ : ℝ)) * (c.size : ℝ) * Real.sqrt (n : ℝ)) := by
  unfold circuitUnforcedConstCount
  cases c.outputs o with
  | input _ => simp only [CharP.cast_eq_zero, sum_const_zero]; positivity
  | gate top => exact sum_card_filter_not_forcedToConst_blockLiveSet_le c _ blockVar hinj

/-- Averaging `circuitUnforcedAtMostOneCount c o (blockLiveSet blockVar σ) w` over all block
selections `σ : κ → τ` and assignments `w : Fin n → Bool` gives at most
`|κ → τ| * 2 ^ n * (4 * c.wireCount * (1 / |τ|) * √(1 / |τ|))`. -/
theorem sum_circuitUnforcedAtMostOneCount_blockLiveSet_le {κ τ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype τ] {n : ℕ}
    (c : Circuit signature n 1) (o : Fin 1) (blockVar : κ → τ → Fin n)
    (hinj : ∀ j₁ t₁ j₂ t₂, blockVar j₁ t₁ = blockVar j₂ t₂ → j₁ = j₂ ∧ t₁ = t₂) :
    (∑ σ : κ → τ, ∑ w : Fin n → Bool,
      (circuitUnforcedAtMostOneCount c o (blockLiveSet blockVar σ) w : ℝ)) ≤
      (Fintype.card (κ → τ) : ℝ) * (2 : ℝ) ^ n * (4 * (c.wireCount : ℝ) *
        (1 / (Fintype.card τ : ℝ)) * Real.sqrt (1 / (Fintype.card τ : ℝ))) := by
  unfold circuitUnforcedAtMostOneCount
  cases c.outputs o with
  | input _ => simp only [CharP.cast_eq_zero, sum_const_zero]; positivity
  | gate top => exact sum_card_filter_not_forcedToAtMostOne_blockLiveSet_le c _ blockVar hinj

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Restricting depth-two threshold circuits with several outputs -/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset Cslib.Combinatorics.LittlewoodOfford

variable {n t : ℕ}

/-! ### Bottom gates and their live weight vectors -/

/-- The **bottom gates of one output** `o`: the gates with nonzero weight in the gate of `o`, or
none if `o` is an input wire. -/
noncomputable def outputBottomGates (c : Circuit signature n t) (o : Fin t) :
    Finset (Fin c.size) :=
  (c.outputs o).elim (fun _ => ∅) (gateSupport c.program)

/-- An output that is the gate `top` has the gates read by `top` as its bottom gates. -/
theorem outputBottomGates_of_gate {c : Circuit signature n t} {o : Fin t} {top : Fin c.size}
    (h : c.outputs o = .gate top) : outputBottomGates c o = gateSupport c.program top := by
  rw [outputBottomGates, h]; rfl

/-- An output that is an input wire has no bottom gates. -/
theorem outputBottomGates_of_input {c : Circuit signature n t} {o : Fin t} {i : Fin n}
    (h : c.outputs o = .input i) : outputBottomGates c o = ∅ := by
  rw [outputBottomGates, h]; rfl

/-- The output gate is not among its own bottom gates, so an output gate has fewer bottom gates
than the circuit has gates. -/
theorem card_outputBottomGates_lt_size {c : Circuit signature n t} {o : Fin t} {top : Fin c.size}
    (h : c.outputs o = .gate top) : #(outputBottomGates c o) < c.size := by
  classical
  rw [outputBottomGates_of_gate h]
  have htop : top ∉ gateSupport c.program top := by
    rw [mem_gateSupport, not_not]; exact gateWeight_eq_zero_of_le _ _ _ le_rfl
  calc #(gateSupport c.program top) < #(univ : Finset (Fin c.size)) :=
        card_lt_card ⟨subset_univ _, fun hsub => htop (hsub (mem_univ top))⟩
    _ = c.size := by rw [card_univ, Fintype.card_fin]

/-- The **bottom gates** of a weighted threshold circuit: the gates with nonzero weight in the gate
of some designated output, i.e. the union of `outputBottomGates c o` over the outputs `o`. -/
noncomputable def circuitBottomGates (c : Circuit signature n t) : Finset (Fin c.size) :=
  univ.biUnion (outputBottomGates c)

/-- The bottom gates of the circuit are the union of the bottom gates of its outputs. -/
theorem circuitBottomGates_eq_biUnion (c : Circuit signature n t) :
    circuitBottomGates c = univ.biUnion (outputBottomGates c) := by
  unfold circuitBottomGates; rfl

/-- The bottom gates of an output are bottom gates of the circuit. -/
theorem outputBottomGates_subset_circuitBottomGates (c : Circuit signature n t) (o : Fin t) :
    outputBottomGates c o ⊆ circuitBottomGates c := fun _ hk =>
  mem_biUnion.mpr ⟨o, mem_univ o, hk⟩

/-- The gates read by the gate of an output are bottom gates. -/
theorem gateSupport_subset_circuitBottomGates (c : Circuit signature n t) {o : Fin t}
    {top : Fin c.size} (h : c.outputs o = .gate top) :
    gateSupport c.program top ⊆ circuitBottomGates c :=
  outputBottomGates_of_gate h ▸ outputBottomGates_subset_circuitBottomGates c o

/-- A bottom gate is read by the gate of some designated output. -/
theorem exists_mem_gateSupport_of_mem_circuitBottomGates (c : Circuit signature n t)
    {k : Fin c.size} (hk : k ∈ circuitBottomGates c) :
    ∃ o top, c.outputs o = .gate top ∧ k ∈ gateSupport c.program top := by
  obtain ⟨o, -, ho⟩ := mem_biUnion.mp hk
  cases h : c.outputs o with
  | input _ => rw [outputBottomGates_of_input h] at ho; exact absurd ho (notMem_empty k)
  | gate top => rw [outputBottomGates_of_gate h] at ho; exact ⟨o, top, h, ho⟩

/-- A single-output circuit has the bottom gates of its output. -/
theorem circuitBottomGates_eq_outputBottomGates (c : Circuit signature n 1) (o : Fin 1) :
    circuitBottomGates c = outputBottomGates c o := by
  rw [circuitBottomGates_eq_biUnion, univ_unique, singleton_biUnion, Subsingleton.elim default o]

/-- A circuit has at most `c.size` bottom gates. -/
theorem card_circuitBottomGates_le_size (c : Circuit signature n t) :
    #(circuitBottomGates c) ≤ c.size :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

/-- A circuit has at most `c.wireCount` bottom gates: every bottom gate has an active wire into a
gate. -/
theorem card_circuitBottomGates_le_wireCount (c : Circuit signature n t) :
    #(circuitBottomGates c) ≤ c.wireCount := by
  calc #(circuitBottomGates c) ≤ ∑ gate, #(gateSupport c.program gate) :=
        card_le_sum_card fun k hk =>
          let ⟨_, top, _, hk⟩ := exists_mem_gateSupport_of_mem_circuitBottomGates c hk
          ⟨top, mem_univ top, hk⟩
    _ ≤ c.wireCount := by
        rw [Circuit.wireCount, wireCount_eq_inputWireCount_add]
        exact Nat.le_add_left _ _

/-- The **live weight vectors** of the bottom gates along `emb : κ → Fin n`: the restrictions
`fun j => inputWeight c.program k (emb j)` of their input weight vectors. They depend on `emb` but
not on the values of the fixed inputs. -/
noncomputable def circuitBottomWeights {κ : Type*} [Fintype κ] (c : Circuit signature n t)
    (emb : κ → Fin n) : Finset (κ → ℝ) :=
  (circuitBottomGates c).image fun k j => inputWeight c.program k (emb j)

/-- There are at most as many live weight vectors as bottom gates. -/
theorem card_circuitBottomWeights_le {κ : Type*} [Fintype κ] (c : Circuit signature n t)
    (emb : κ → Fin n) : #(circuitBottomWeights c emb) ≤ #(circuitBottomGates c) :=
  card_image_le

/-! ### Surviving bottom gates -/

/-- The number of bottom gates whose linear threshold function is not forced to a constant outside
`B` by `w`. -/
noncomputable def circuitBottomUnforcedConstCount (c : Circuit signature n t)
    (B : Finset (Fin n)) (w : Fin n → Bool) : ℕ :=
  #{k ∈ circuitBottomGates c |
    ¬ ForcedToConst (ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold) B w}

/-- The number of bottom gates whose linear threshold function is not forced to a function of at
most one input outside `B` by `w`. -/
noncomputable def circuitBottomUnforcedAtMostOneCount (c : Circuit signature n t)
    (B : Finset (Fin n)) (w : Fin n → Bool) : ℕ :=
  #{k ∈ circuitBottomGates c |
    ¬ ForcedToAtMostOne (ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold) B w}

/-- Fewer bottom gates survive as functions of two or more inputs than as nonconstant functions. -/
theorem circuitBottomUnforcedAtMostOneCount_le_circuitBottomUnforcedConstCount
    (c : Circuit signature n t) (B : Finset (Fin n)) (w : Fin n → Bool) :
    circuitBottomUnforcedAtMostOneCount c B w ≤ circuitBottomUnforcedConstCount c B w :=
  card_filter_le_card_filter fun _ _ hk h => hk h.forcedToAtMostOne

/-! ### Collapse of every output over the shared bottom weights -/

/-- The single-output circuit with the program of `c` and output `o`. -/
private def outputCircuit (c : Circuit signature n t) (o : Fin t) : Circuit signature n 1 :=
  ⟨c.program, fun _ => c.outputs o⟩

private theorem depth_outputCircuit_le (c : Circuit signature n t) (o : Fin t) :
    (outputCircuit c o).depth ≤ c.depth :=
  (Circuit.depth_le_iff _).mpr fun _ => c.outputDepths_le_depth o

private theorem circuitLiveWeights_outputCircuit_subset {κ : Type*} [Fintype κ]
    (c : Circuit signature n t) (o : Fin t) (emb : κ → Fin n) :
    circuitLiveWeights (outputCircuit c o) 0 emb ⊆ circuitBottomWeights c emb := by
  classical
  unfold circuitLiveWeights circuitBottomWeights outputCircuit
  dsimp only
  cases h : c.outputs o with
  | input _ => exact empty_subset _
  | gate top => exact image_subset_image (gateSupport_subset_circuitBottomGates c h)

private theorem circuitUnforcedAtMostOneCount_outputCircuit_le (c : Circuit signature n t)
    (o : Fin t) (B : Finset (Fin n)) (w : Fin n → Bool) :
    circuitUnforcedAtMostOneCount (outputCircuit c o) 0 B w ≤
      circuitBottomUnforcedAtMostOneCount c B w := by
  classical
  unfold circuitUnforcedAtMostOneCount outputCircuit
  dsimp only
  cases h : c.outputs o with
  | input _ => exact Nat.zero_le _
  | gate top =>
    exact card_le_card (filter_subset_filter _ (gateSupport_subset_circuitBottomGates c h))

/-- **Depth-two collapse over shared bottom weights**: for a weighted threshold circuit `c` of
depth at most `2` with any number of outputs and an injective `emb : κ → Fin n`, restricting
outside `univ.image emb` to `w` turns every output into a function in
`IsDepthTwoOverWeights (circuitBottomWeights c emb) q` with
`q = circuitBottomUnforcedAtMostOneCount c (univ.image emb) w`, the same for all outputs. -/
theorem isDepthTwoOverWeights_eval_embedUpdate_circuitBottom {κ : Type*} [Fintype κ]
    (c : Circuit signature n t) (hd : c.depth ≤ 2) {emb : κ → Fin n}
    (hinj : Function.Injective emb) (w : Fin n → Bool) (o : Fin t) :
    IsDepthTwoOverWeights (circuitBottomWeights c emb)
      (circuitBottomUnforcedAtMostOneCount c (univ.image emb) w)
      (fun u : κ → Bool => c.eval interpretation (embedUpdate emb w u) o) :=
  ((isDepthTwoOverWeights_eval_embedUpdate (outputCircuit c o)
    ((depth_outputCircuit_le c o).trans hd) 0 hinj w).mono_weights
      (circuitLiveWeights_outputCircuit_subset c o emb)).mono
    (circuitUnforcedAtMostOneCount_outputCircuit_le c o _ w)

/-- Variant of `isDepthTwoOverWeights_eval_embedUpdate_circuitBottom` counting the bottom gates
not forced to a constant. -/
theorem isDepthTwoOverWeights_eval_embedUpdate_circuitBottom_const {κ : Type*} [Fintype κ]
    (c : Circuit signature n t) (hd : c.depth ≤ 2) {emb : κ → Fin n}
    (hinj : Function.Injective emb) (w : Fin n → Bool) (o : Fin t) :
    IsDepthTwoOverWeights (circuitBottomWeights c emb)
      (circuitBottomUnforcedConstCount c (univ.image emb) w)
      (fun u : κ → Bool => c.eval interpretation (embedUpdate emb w u) o) :=
  (isDepthTwoOverWeights_eval_embedUpdate_circuitBottom c hd hinj w o).mono
    (circuitBottomUnforcedAtMostOneCount_le_circuitBottomUnforcedConstCount c _ w)

/-! ### Expected survivors under block-partition restrictions -/

/-- Averaging `circuitBottomUnforcedConstCount c (blockLiveSet blockVar σ) w` over all block
selections `σ : κ → τ` and assignments `w : Fin n → Bool` gives at most
`|κ → τ| * 2 ^ n * (4 * (1 / |τ|) * c.size * √n)`. -/
theorem sum_circuitBottomUnforcedConstCount_blockLiveSet_le {κ τ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype τ] (c : Circuit signature n t)
    (blockVar : κ → τ → Fin n)
    (hinj : ∀ j₁ t₁ j₂ t₂, blockVar j₁ t₁ = blockVar j₂ t₂ → j₁ = j₂ ∧ t₁ = t₂) :
    (∑ σ : κ → τ, ∑ w : Fin n → Bool,
      (circuitBottomUnforcedConstCount c (blockLiveSet blockVar σ) w : ℝ)) ≤
      (Fintype.card (κ → τ) : ℝ) * (2 : ℝ) ^ n *
        (4 * (1 / (Fintype.card τ : ℝ)) * (c.size : ℝ) * Real.sqrt (n : ℝ)) :=
  sum_card_filter_not_forcedToConst_blockLiveSet_le c (circuitBottomGates c) blockVar hinj

/-- Averaging `circuitBottomUnforcedAtMostOneCount c (blockLiveSet blockVar σ) w` over all block
selections `σ : κ → τ` and assignments `w : Fin n → Bool` gives at most
`|κ → τ| * 2 ^ n * (4 * c.wireCount * (1 / |τ|) * √(1 / |τ|))`. -/
theorem sum_circuitBottomUnforcedAtMostOneCount_blockLiveSet_le {κ τ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype τ] (c : Circuit signature n t)
    (blockVar : κ → τ → Fin n)
    (hinj : ∀ j₁ t₁ j₂ t₂, blockVar j₁ t₁ = blockVar j₂ t₂ → j₁ = j₂ ∧ t₁ = t₂) :
    (∑ σ : κ → τ, ∑ w : Fin n → Bool,
      (circuitBottomUnforcedAtMostOneCount c (blockLiveSet blockVar σ) w : ℝ)) ≤
      (Fintype.card (κ → τ) : ℝ) * (2 : ℝ) ^ n * (4 * (c.wireCount : ℝ) *
        (1 / (Fintype.card τ : ℝ)) * Real.sqrt (1 / (Fintype.card τ : ℝ))) :=
  sum_card_filter_not_forcedToAtMostOne_blockLiveSet_le c (circuitBottomGates c) blockVar hinj

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Counting subcube restrictions of depth-two circuits by splitting gates -/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

/-- A restriction to the image of an injective `emb` is an embedded update. -/
theorem restrictUpdate_image_eq_embedUpdate {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    {emb : κ → ι} (hinj : Function.Injective emb) (w u : ι → Bool) :
    restrictUpdate (univ.image emb) w u = embedUpdate emb w fun j => u (emb j) := by
  funext i
  by_cases hi : i ∈ univ.image emb
  · obtain ⟨j, -, rfl⟩ := mem_image.mp hi
    rw [restrictUpdate_of_mem _ _ hi, embedUpdate_emb hinj]
  · rw [restrictUpdate_of_notMem _ _ hi, embedUpdate_of_notMem _ _ hi]

/-- A function is forced to a constant outside the image of an injective `emb` exactly when it is
constant along the embedded updates. -/
theorem forcedToConst_image_iff {κ ι : Type*} [Fintype κ] [DecidableEq ι] {emb : κ → ι}
    (hinj : Function.Injective emb) (f : (ι → Bool) → Bool) (w : ι → Bool) :
    ForcedToConst f (univ.image emb) w ↔ ∀ u v : κ → Bool,
      f (embedUpdate emb w u) = f (embedUpdate emb w v) :=
  ⟨fun ⟨_, hb⟩ u v => (hb (liftAssign emb u)).trans (hb (liftAssign emb v)).symm,
    fun h => ⟨f (embedUpdate emb w fun _ => false), fun _ => by
      rw [restrictUpdate_image_eq_embedUpdate hinj, h]⟩⟩

variable {κ : Type*} [Fintype κ] {n : ℕ}

/-- The bottom gates of output `o` that are not forced to a constant outside `B` by `w`, i.e. the
bottom gates that **split** the subcube. -/
noncomputable def circuitSplitGates (c : Circuit signature n 1) (o : Fin 1) (B : Finset (Fin n))
    (w : Fin n → Bool) : Finset (Fin c.size) :=
  match c.outputs o with | .input _ => ∅ | .gate top => unforcedConstGates c.program top B w

@[simp] theorem card_circuitSplitGates (c : Circuit signature n 1) (o : Fin 1)
    (B : Finset (Fin n)) (w : Fin n → Bool) :
    #(circuitSplitGates c o B w) = circuitUnforcedConstCount c o B w := by
  unfold circuitSplitGates circuitUnforcedConstCount
  cases c.outputs o <;> rfl

theorem circuitSplitGates_subset (c : Circuit signature n 1) (o : Fin 1) (B : Finset (Fin n))
    (w : Fin n → Bool) : circuitSplitGates c o B w ⊆ outputBottomGates c o := by
  unfold circuitSplitGates
  cases h : c.outputs o
  · exact empty_subset _
  · rw [outputBottomGates_of_gate h]; exact filter_subset _ _

/-- A splitting gate is not forced to a constant. -/
theorem not_forcedToConst_of_mem_circuitSplitGates {c : Circuit signature n 1} {o : Fin 1}
    {B : Finset (Fin n)} {w : Fin n → Bool} {k : Fin c.size} (hk : k ∈ circuitSplitGates c o B w) :
    ¬ ForcedToConst (ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold) B w := by
  unfold circuitSplitGates at hk
  split at hk
  exacts [absurd hk (notMem_empty k), (mem_filter.mp hk).2]

/-- The output gate's linear form on the live coordinates `emb`, keeping only the bottom gates in
`U`, whose values on `u` are `g k u`. For an output reading an input wire this is that wire's
indicator. -/
noncomputable def circuitLiveForm (c : Circuit signature n 1) (o : Fin 1) (emb : κ → Fin n)
    (U : Finset (Fin c.size)) (g : Fin c.size → (κ → Bool) → Bool) (u : κ → Bool) : ℝ :=
  match c.outputs o with
  | .input i => ∑ j, (if emb j = i then 1 else 0) * (u j).toNat
  | .gate top => (∑ k ∈ U, gateWeight c.program top k * (g k u).toNat) +
      ∑ j, inputWeight c.program top (emb j) * (u j).toNat

/-- The live form uses `g` only on `U`. -/
theorem circuitLiveForm_congr (c : Circuit signature n 1) (o : Fin 1) (emb : κ → Fin n)
    (U : Finset (Fin c.size)) {g g' : Fin c.size → (κ → Bool) → Bool}
    (h : ∀ k ∈ U, g k = g' k) : circuitLiveForm c o emb U g = circuitLiveForm c o emb U g' := by
  funext u
  unfold circuitLiveForm
  cases c.outputs o
  · rfl
  · dsimp only; rw [sum_congr rfl fun k hk => by rw [h k hk]]

/-- **Separable live forms on a square**: if every selected gate has zero mixed difference on
`Fin 2 → Bool`, so does the live form. Restricted to two live coordinates, a circuit whose
splitting gates are all constant or literals is thus an upper level set of a separable form. -/
theorem circuitLiveForm_mixed_eq (c : Circuit signature n 1) (o : Fin 1) (emb : Fin 2 → Fin n)
    (U : Finset (Fin c.size)) (g : Fin c.size → (Fin 2 → Bool) → Bool)
    (hg : ∀ k ∈ U, (g k ![false, false]).toNat + (g k ![true, true]).toNat =
      (g k ![true, false]).toNat + (g k ![false, true]).toNat) :
    circuitLiveForm c o emb U g ![false, false] + circuitLiveForm c o emb U g ![true, true] =
      circuitLiveForm c o emb U g ![true, false] + circuitLiveForm c o emb U g ![false, true] := by
  unfold circuitLiveForm
  cases c.outputs o with
  | input i =>
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.toNat_false,
      Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
    ring
  | gate top =>
    dsimp only
    have h : ∑ k ∈ U, (gateWeight c.program top k * (g k ![false, false]).toNat +
          gateWeight c.program top k * (g k ![true, true]).toNat) =
        ∑ k ∈ U, (gateWeight c.program top k * (g k ![true, false]).toNat +
          gateWeight c.program top k * (g k ![false, true]).toNat) :=
      sum_congr rfl fun k hk => by
        rw [← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add, hg k hk]
    rw [sum_add_distrib, sum_add_distrib] at h
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.toNat_false,
      Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
    linarith

/-- **Restriction to an upper level set**: restricting a weighted threshold circuit of depth at most
two outside the image of an injective `emb` to `w` gives an upper level set of its live form with
the splitting gates. The form depends on `w` only through the splitting gates and their restricted
functions; constant bottom gates are absorbed into the threshold. -/
theorem isUpperLevelSet_eval_embedUpdate (c : Circuit signature n 1) (hd : c.depth ≤ 2)
    (o : Fin 1) {emb : κ → Fin n} (hinj : Function.Injective emb) (w : Fin n → Bool) :
    IsUpperLevelSet
      (circuitLiveForm c o emb (circuitSplitGates c o (univ.image emb) w) fun k u =>
        ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold (embedUpdate emb w u))
      fun u => c.eval interpretation (embedUpdate emb w u) o := by
  classical
  have hout_le : c.outputDepths o ≤ 2 := (c.outputDepths_le_depth o).trans hd
  unfold circuitLiveForm circuitSplitGates
  cases hout : c.outputs o with
  | input i₀ =>
    have hval (x : Fin n → Bool) :
        c.eval interpretation x o = ltfEval (fun i : Fin n => if i = i₀ then 1 else 0) 1 x := by
      simp only [Circuit.eval, Function.comp_apply, hout, Program.trace, Wire.elim_input, ltfEval,
        ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
      cases x i₀ <;> simp
    refine ⟨1 - ∑ i ∈ (univ.image emb)ᶜ, (if i = i₀ then (1 : ℝ) else 0) * (w i).toNat,
      fun u => ?_⟩
    dsimp only
    rw [hval, ltfEval_embedUpdate hinj]; rfl
  | gate top =>
    dsimp only
    have htop : c.program.depths top ≤ 2 := by simpa [Circuit.outputDepths, hout] using hout_le
    set S := gateSupport c.program top
    set U := unforcedConstGates c.program top (univ.image emb) w
    let R : Fin c.size → (κ → Bool) → Bool := fun k u =>
      ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold (embedUpdate emb w u)
    have hR (k : Fin c.size) (hk : k ∈ S) (u : κ → Bool) :
        c.program.eval interpretation (embedUpdate emb w u) k = R k u :=
      eval_eq_ltfEval_inputWeight_of_depths_le_one _ _
        (by have := depths_lt_of_mem_gateSupport c.program hk; omega)
    have hconst (k : Fin c.size) : ∃ b : Bool, k ∈ S → k ∉ U → ∀ u, R k u = b := by
      by_cases hk : k ∈ S ∧ k ∉ U
      · obtain ⟨b, hb⟩ := Classical.byContradiction fun hnf => hk.2 (mem_filter.mpr ⟨hk.1, hnf⟩)
        exact ⟨b, fun _ _ u => hb (liftAssign emb u)⟩
      · exact ⟨false, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hk⟩
    choose b hb using hconst
    have hUS : U ⊆ S := filter_subset _ _
    refine ⟨(c.program.lines top).op.threshold -
      (∑ i ∈ (univ.image emb)ᶜ, inputWeight c.program top i * (w i).toNat) -
      ∑ k ∈ S \ U, gateWeight c.program top k * (b k).toNat, fun u => ?_⟩
    dsimp only
    rw [Circuit.eval_of_output_eq_gate hout, eval_gate_eq, sum_mul_embedUpdate hinj]
    have hgate : (∑ k, gateWeight c.program top k *
        (c.program.eval interpretation (embedUpdate emb w u) k).toNat) =
        (∑ k ∈ U, gateWeight c.program top k * (ltfEval (inputWeight c.program k)
          (c.program.lines k).op.threshold (embedUpdate emb w u)).toNat) +
          ∑ k ∈ S \ U, gateWeight c.program top k * (b k).toNat := by
      rw [← sum_subset (subset_univ S) fun k _ hk => by
        rw [mem_gateSupport, not_not] at hk; simp [hk], ← sum_sdiff hUS, add_comm]
      congr 1
      · exact sum_congr rfl fun k hk => by rw [hR k (hUS hk)]
      · exact sum_congr rfl fun k hk => by
          rw [mem_sdiff] at hk; rw [hR k hk.1, hb k hk.1 hk.2 u]
    rw [hgate]
    exact decide_eq_decide.mpr ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Counting restrictions by splitting gates**: over any set `s` of restrictions `w` with exactly
`D` splitting gates, a weighted threshold circuit of depth at most two with `G` bottom gates
realizes at most `C(G, D) (2 ^ |κ| - 1) ^ D (2 ^ |κ| + 1)` restricted functions. -/
theorem card_image_eval_embedUpdate_le [DecidableEq κ] (c : Circuit signature n 1)
    (hd : c.depth ≤ 2) (o : Fin 1) {emb : κ → Fin n} (hinj : Function.Injective emb)
    (s : Finset (Fin n → Bool)) (D : ℕ)
    (hs : ∀ w ∈ s, circuitUnforcedConstCount c o (univ.image emb) w = D) :
    #(s.image fun w u => c.eval interpretation (embedUpdate emb w u) o) ≤
      (#(outputBottomGates c o)).choose D * (2 ^ Fintype.card κ - 1) ^ D *
        (2 ^ Fintype.card κ + 1) := by
  classical
  set B := outputBottomGates c o
  let f : (Fin n → Bool) → (κ → Bool) → Bool := fun w u =>
    c.eval interpretation (embedUpdate emb w u) o
  let R : (Fin n → Bool) → Fin c.size → (κ → Bool) → Bool := fun w k u =>
    ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold (embedUpdate emb w u)
  let S : (Fin n → Bool) → Finset (Fin c.size) := fun w => circuitSplitGates c o (univ.image emb) w
  let gs : (Fin n → Bool) → Fin c.size → (κ → Bool) → Bool := fun w k =>
    if k ∈ S w then R w k else fun _ => false
  let E : (Fin n → Bool) → (Finset (Fin c.size) × (Fin c.size → (κ → Bool) → Bool)) × ℕ :=
    fun w => ((S w, gs w), #{u : κ → Bool | f w u = true})
  have hlevel (w : Fin n → Bool) :
      IsUpperLevelSet (circuitLiveForm c o emb (S w) (gs w)) (f w) := by
    rw [circuitLiveForm_congr c o emb (S w) (g' := R w) fun k hk => by simp [gs, hk]]
    exact isUpperLevelSet_eval_embedUpdate c hd o hinj w
  have hfac (w w' : Fin n → Bool) (h : E w = E w') : f w = f w' := by
    simp only [E, Prod.mk.injEq] at h
    obtain ⟨⟨hS, hg⟩, hcard⟩ := h
    refine eq_of_isUpperLevelSet_of_card_eq (hlevel w) ?_ hcard
    rw [hS, hg]
    exact hlevel w'
  -- `f` factors through `E` on `s`.
  have hle₁ : #(s.image f) ≤ #(s.image E) := by
    refine card_le_card_of_surjOn (fun e => f (Function.invFunOn E ↑s e)) fun y hy => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    have hinv := Function.invFunOn_pos (f := E) (s := ↑s) ⟨w, mem_coe.mpr hw, rfl⟩
    exact ⟨E w, mem_coe.mpr (mem_image_of_mem E hw), hfac _ _ hinv.2⟩
  -- The possible descriptions.
  let NC : Fin c.size → Finset ((κ → Bool) → Bool) := fun k => univ.filter fun g =>
    IsThresholdShift (fun j => inputWeight c.program k (emb j)) g ∧ ∃ u v, g u ≠ g v
  let P : Finset (Finset (Fin c.size) × (Fin c.size → (κ → Bool) → Bool)) :=
    (powersetCard D B).biUnion fun I =>
      (Fintype.piFinset fun k => if k ∈ I then NC k else {fun _ => false}).image fun g => (I, g)
  have hmem (w : Fin n → Bool) (hw : w ∈ s) : E w ∈ P ×ˢ range (2 ^ Fintype.card κ + 1) := by
    refine mem_product.mpr ⟨mem_biUnion.mpr ⟨S w, mem_powersetCard.mpr
      ⟨circuitSplitGates_subset c o _ w, by rw [card_circuitSplitGates, hs w hw]⟩, ?_⟩, ?_⟩
    · refine mem_image.mpr ⟨gs w, Fintype.mem_piFinset.mpr fun k => ?_, rfl⟩
      by_cases hk : k ∈ S w
      · simp only [gs, hk, ↓reduceIte, NC, mem_filter, mem_univ, true_and]
        refine ⟨⟨_, ltfEval_embedUpdate hinj _ _ w⟩, ?_⟩
        by_contra! hconst
        exact not_forcedToConst_of_mem_circuitSplitGates hk
          ((forcedToConst_image_iff hinj _ w).mpr hconst)
      · simp [gs, hk]
    · exact mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (by simp)))
  have hle₂ : #(s.image E) ≤ #(P ×ˢ range (2 ^ Fintype.card κ + 1)) :=
    card_le_card (image_subset_iff.mpr hmem)
  have hP : #P ≤ B.card.choose D * (2 ^ Fintype.card κ - 1) ^ D := by
    refine card_biUnion_le.trans ?_
    rw [← card_powersetCard, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun I hI => card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    have hI' := (mem_powersetCard.mp hI).2
    calc ∏ k, #(if k ∈ I then NC k else {fun _ => false})
        = ∏ k, (if k ∈ I then #(NC k) else 1) := prod_congr rfl fun k _ => by split_ifs <;> simp
      _ = ∏ k ∈ I, #(NC k) := by rw [prod_ite_mem, univ_inter]
      _ ≤ (2 ^ Fintype.card κ - 1) ^ #I :=
          prod_le_pow_card _ _ _ fun k _ => card_isThresholdShift_nonconst_le _
      _ = (2 ^ Fintype.card κ - 1) ^ D := by rw [hI']
  calc #(s.image f) ≤ #(s.image E) := hle₁
    _ ≤ #(P ×ˢ range (2 ^ Fintype.card κ + 1)) := hle₂
    _ = #P * (2 ^ Fintype.card κ + 1) := by rw [card_product, card_range]
    _ ≤ B.card.choose D * (2 ^ Fintype.card κ - 1) ^ D * (2 ^ Fintype.card κ + 1) := by gcongr

end Cslib.Circuits.Boolean.WeightedThreshold

end
