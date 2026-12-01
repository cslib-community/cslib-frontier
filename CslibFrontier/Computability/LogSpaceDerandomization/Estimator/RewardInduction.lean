/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DetectorInduction
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.LineErrs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The induction step for rewards

The reward of a stage is that of the preceding stage at the vertex, and a correction times it at
the midpoints, with the weight of the copy.

## Main results

* `reward_step`: the induction step.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation NormalizedMoments
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {e₀ : ZMod P → ℝ} {Hz : Horizon P} {p : EstimatorParams} {Cb : ℝ} {M : ℕ}
  {E : ℕ → Estimates P HP}

/-- The true line of a reward. -/
private noncomputable def rewardLine (B : HierarchyBase HP) (e₀ : ZMod P → ℝ) (v : VecTask P)
    (q : Bool × Fin (HP.m + 1)) : Environment P 3 → ZMod P → ℝ :=
  v.line (fun τ => τ.truth B) (fun v _ => v.truth B e₀)
    (fun _ _ => B.detMax P (v.stage - 1) HP.k) q

open Classical in
private theorem vecMean_const (F : RowFrame P 3) (D : ZMod P) (c : ℝ) (x : ZMod P) :
    vecMean F D (fun _ _ => c) x = c := by
  unfold vecMean
  refine expect_const (M := ℝ) ?_ c
  obtain ⟨A, hA⟩ := frame_nonempty F.u (CopyPadding.identifier D F.ss x)
  exact ⟨fun _ => A, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hA).2⟩⟩

open Classical in
/-- The mean of a narrow table over the environments that retain the source only. -/
private theorem midScale_mul_mean (F : RowFrame P 3) (D : ZMod P)
    (T : Environment P 3 → ZMod P → ZMod P → ℝ) (hT : ∀ σ x z, ¬F.Y D F.a σ z → T σ x z = 0)
    (x z : ZMod P) : midScale P F.a * 𝔼 σ ∈ ({σ | F.X D σ x} : Finset (Environment P 3)), T σ x z =
      rate F.a * conditionalTableMean (F.X D) (F.Y D F.a) T x z := by
  have h := mean_mask_change F D (a := 0) (k := F.a) (t := F.a) (by omega) T hT x z
  have hset : ({σ | F.X D σ x ∧ F.Y D 0 σ z} : Finset (Environment P 3)) =
      ({σ | F.X D σ x} : Finset (Environment P 3)) :=
    filter_congr fun σ _ => and_iff_left (retainedMask_zero _ _ _ _ _)
  have h0 : rate 0 = 1 := by simp [rate]
  have hd : gridMass P 0 = 1 := by
    have hP : (P : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : P.Prime).ne_zero
    simp [gridMass, side, hP]
  have hscale : lineScale P 0 F.a = midScale P F.a := by
    rw [lineScale, midScale, h0, hd, max_eq_right (Nat.zero_le _), div_one, mul_one_div]
  rw [hscale, h0, div_one] at h
  unfold conditionalTableMean at h
  rw [hset] at h
  exact h

/-- **The reward as a sum of means.** -/
private theorem rewardVec_eq_sum {v : VecTask P} (hk : v.kind = .reward) {l : ℕ}
    (hl : v.stage = l + 1) (hb : copyBase P HP ≠ 0) (hf : B.Fits Hz (l + 1)) (hu : l + 1 ≤ v.u)
    (x : ZMod P) :
    rewardVec B e₀ (l + 1) x = ∑ q : Bool × Fin (HP.m + 1),
      vecMean v.frame (copyBase P HP) (rewardLine B e₀ v q) x := by
  classical
  have hl' : v.stage - 1 = l := by omega
  have hf' : B.Fits Hz l := hf.mono (Nat.le_succ l)
  set i := HierarchyBase.symbol HP x
  set x' := HierarchyBase.parent HP x
  set w := detectorWeight HP.κ (B.detMax P l HP.k) i x'
  have hother (q : Bool × Fin (HP.m + 1)) (hq : i ≠ q.2) :
      vecMean v.frame (copyBase P HP) (rewardLine B e₀ v q) x = 0 := by
    have h : ∀ σ, rewardLine B e₀ v q σ x = 0 := fun σ => by
      simp only [rewardLine, VecTask.line, hk]
      exact ite_eq_right hq
    unfold vecMean
    exact expect_eq_zero fun σ _ => h σ
  have hsame : vecMean v.frame (copyBase P HP) (rewardLine B e₀ v (false, i)) x =
      w * rewardVec B e₀ l x' := by
    have h : ∀ σ, rewardLine B e₀ v (false, i) σ x = w * rewardVec B e₀ l x' := fun σ => by
      simp only [rewardLine, VecTask.line, hk, VecTask.same, VecTask.truth, hl']
      exact ite_eq_left rfl
    have hv := vecMean_const v.frame (copyBase P HP) (w * rewardVec B e₀ l x') x
    unfold vecMean at hv ⊢
    rw [expect_congr rfl fun σ _ => h σ]
    exact hv
  -- the correction
  let τ : RowTask P HP := v.corr i
  have hτa : τ.frame.a = l := hl'
  have hτs : τ.stage = l := hl'
  have hm : τ.detectors = some HP.k := rfl
  have hfits : B.Fits Hz τ.stage := hτs ▸ hf'
  have hlaw := narrowLaw (τ := τ) (B := B) (Hz := Hz) hfits k_sub_valid hm (by rw [hτa, hτs])
  have hval (z : ZMod P) : rate l * HP.toHierarchyParams.atomCutoff (τ.matrix B x' z / rate l) *
      HP.γ (B.detMax P l HP.k z) = B.corrE P l HP.k x' z := by
    have h := narrow_value (τ := τ) (B := B) (Hz := Hz) hfits k_sub_valid hm x' z
    rw [hτs] at h
    refine h.trans ?_
    change B.corrE P l (HP.k - 1 + 1) x' z = _
    rw [Nat.sub_add_cancel HP.k_pos]
  have hmean (z : ZMod P) : midScale P l *
      𝔼 σ ∈ ({σ | τ.frame.X (copyBase P HP) σ x'} : Finset (Environment P 3)), τ.truth B σ x' z =
        B.corrE P l HP.k x' z := by
    have hshape : Shape τ (τ.truth B) := shape_truth B τ
    have h := midScale_mul_mean τ.frame (copyBase P HP) (τ.truth B)
      (fun σ x z hz => hshape.off σ x z rfl hz) x' z
    have hn := mean_narrowTruth τ.frame hb (Hz := Hz) (by rw [hτa]; exact hf'.le_exponent)
      (by rw [hτa]; change l ≤ v.u; omega) hlaw x' z
    have hrate : rate τ.frame.a = rate l := by rw [hτa]
    rw [hrate] at h hn
    rw [← hval z]
    have hmid : midScale P τ.frame.a = midScale P l := by rw [hτa]
    rw [hmid] at h
    refine h.trans ?_
    refine (congrArg (rate l * ·) hn).trans ?_
    rw [hτs, mul_assoc]
  have hX (σ : Environment P 3) : v.frame.X (copyBase P HP) σ x ↔
      τ.frame.X (copyBase P HP) σ x' :=
    (retainedMask_parent (HP := HP) v.role v.u v.ss σ x).symm
  have hcorr : vecMean v.frame (copyBase P HP) (rewardLine B e₀ v (true, i)) x =
      w * ∑ z, B.corrE P l HP.k x' z * rewardVec B e₀ l z := by
    have hline : ∀ σ, rewardLine B e₀ v (true, i) σ x =
        w * (midScale P l * ∑ z, τ.truth B σ x' z * rewardVec B e₀ l z) := fun σ => by
      have hshape : Shape τ (τ.truth B) := shape_truth B τ
      have hsub : ∑ z ∈ ({z | (v.corrFrame i).Y (copyBase P HP) (v.stage - 1) σ z} :
          Finset (ZMod P)), τ.truth B σ x' z * rewardVec B e₀ l z =
          ∑ z, τ.truth B σ x' z * rewardVec B e₀ l z := by
        refine sum_subset (subset_univ _) fun z _ hz => ?_
        rw [hshape.off σ x' z rfl fun h => hz (mem_filter.2 ⟨mem_univ _, h⟩), zero_mul]
      rw [← hsub]
      simp only [rewardLine, VecTask.line, hk, VecTask.next, VecTask.truth]
      rw [ite_eq_left rfl, hl']
      rfl
    unfold vecMean
    rw [filter_congr fun σ _ => hX σ, expect_congr rfl fun σ _ => hline σ, ← mul_expect,
      ← mul_expect, expect_sum_comm]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← hmean z, ← expect_mul, mul_assoc]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [sum_eq_single_of_mem i (mem_univ _) fun j _ hj => hother (true, j) (Ne.symm hj),
    sum_eq_single_of_mem i (mem_univ _) fun j _ hj => hother (false, j) (Ne.symm hj), hsame, hcorr]
  rw [rewardVec]
  ring

/-! ### Errors -/

/-- The fourth power of a sparse sum. -/
private theorem sparse_sum_pow_le {ι : Type*} (S : Finset ι) {f : ι → ℝ} (hf : ∀ z ∈ S, 0 ≤ f z)
    {k : ℕ} (hk : #{z ∈ S | f z ≠ 0} ≤ k) :
    (∑ z ∈ S, f z) ^ 4 ≤ (k : ℝ) ^ 3 * ∑ z ∈ S, f z ^ 4 := by
  classical
  have hsub : ∑ z ∈ S, f z = ∑ z ∈ S with f z ≠ 0, f z := (sum_filter_ne_zero S).symm
  have hsub' : ∑ z ∈ S with f z ≠ 0, f z ^ 4 ≤ ∑ z ∈ S, f z ^ 4 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z hz _ => by
      have := hf z hz
      positivity
  rw [hsub]
  rcases (S.filter fun z => f z ≠ 0).eq_empty_or_nonempty with he | hne
  · rw [he, sum_empty]
    have h0 : 0 ≤ ∑ z ∈ S, f z ^ 4 := sum_nonneg fun z hz => pow_nonneg (hf z hz) 4
    rw [zero_pow four_ne_zero]
    exact mul_nonneg (by positivity) h0
  · have h := pow_sum_div_card_le_sum_pow (s := S.filter fun z => f z ≠ 0) (f := f)
      (fun z hz => hf z (mem_filter.1 hz).1) 3
    have hc : (0 : ℝ) < #{z ∈ S | f z ≠ 0} := by exact_mod_cast hne.card_pos
    rw [div_le_iff₀ (by positivity)] at h
    have hk' : (#{z ∈ S | f z ≠ 0} : ℝ) ≤ k := by exact_mod_cast hk
    calc (∑ z ∈ S with f z ≠ 0, f z) ^ 4 ≤ (∑ z ∈ S with f z ≠ 0, f z ^ 4) *
          (#{z ∈ S | f z ≠ 0} : ℝ) ^ 3 := h
      _ ≤ (∑ z ∈ S, f z ^ 4) * (k : ℝ) ^ 3 := by gcongr
      _ = _ := mul_comm _ _

open Classical in
/-- The vertices with a symbol, by their parents. -/
private theorem vertexNormPow_symbol_le {u : ℝ} (hu : 0 ≤ u) (i : Fin (HP.m + 1)) (t : Fin 3)
    (k : ℕ) (ss : List (ZMod P)) (f : Environment P 3 → ZMod P → ℝ)
    {g : Environment P 3 → ZMod P → ℝ}
    (hg : ∀ σ x, |g σ x| ≤ if HierarchyBase.symbol HP x = i then
      |f σ (HierarchyBase.parent HP x)| else 0) :
    vertexNormPow 4 P u (retainedMask t (side P k) (copyBase P HP) ss) g ≤
      vertexNormPow 4 P u
        (retainedMask t (side P k) (copyBase P HP) ((i.val : ZMod P) :: ss)) f := by
  unfold vertexNormPow
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => ?_)
    (inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) hu))
  let S : Finset (ZMod P) := {x | retainedMask t (side P k) (copyBase P HP) ss σ x}
  let S' : Finset (ZMod P) :=
    {x | retainedMask t (side P k) (copyBase P HP) ((i.val : ZMod P) :: ss) σ x}
  let A : Finset (ZMod P) := {x ∈ S | HierarchyBase.symbol HP x = i}
  have hinj : Set.InjOn (HierarchyBase.parent (P := P) HP) (A : Set (ZMod P)) := by
    intro x hx y hy hxy
    exact eq_of_parent_eq hxy (((mem_filter.1 (mem_coe.1 hx)).2).trans
      ((mem_filter.1 (mem_coe.1 hy)).2).symm)
  have himg : A.image (HierarchyBase.parent HP) ⊆ S' := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨hx₁, hx₂⟩ := mem_filter.1 hx
    have := (retainedMask_parent (HP := HP) t k ss σ x).2 (mem_filter.1 hx₁).2
    rw [hx₂] at this
    exact mem_filter.2 ⟨mem_univ _, this⟩
  have hstep : ∑ x ∈ A, |f σ (HierarchyBase.parent HP x)| ^ 4 =
      ∑ y ∈ A.image (HierarchyBase.parent HP), |f σ y| ^ 4 :=
    (sum_image (f := fun y => |f σ y| ^ 4) hinj).symm
  calc ∑ x ∈ S, |g σ x| ^ 4 ≤ ∑ x ∈ S, if HierarchyBase.symbol HP x = i then
        |f σ (HierarchyBase.parent HP x)| ^ 4 else 0 := sum_le_sum fun x _ => by
        refine (pow_le_pow_left₀ (abs_nonneg _) (hg σ x) 4).trans (le_of_eq ?_)
        split_ifs <;> simp
    _ = ∑ x ∈ A, |f σ (HierarchyBase.parent HP x)| ^ 4 := (sum_filter _ _).symm
    _ = _ := hstep
    _ ≤ ∑ y ∈ S', |f σ y| ^ 4 :=
        sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity

omit [Fact P.Prime] in
/-- The weight of a copy is Lipschitz in the maximum of the detectors. -/
private theorem abs_detectorWeight_sub_le {Lκ : NNReal}
    (hκ : LipschitzWith Lκ fun t => HP.κ t ^ (4⁻¹ : ℝ)) (U U' : ZMod P → ℝ) (i : Fin (HP.m + 1))
    (x : ZMod P) : |detectorWeight HP.κ U i x - detectorWeight HP.κ U' i x| ≤
      4 * Lκ * |U x - U' x| := by
  unfold detectorWeight
  split_ifs
  · rw [sub_self, abs_zero]
    positivity
  · exact abs_sub_le_four_mul_root_lipschitz (fun t => ⟨HP.κ_nonneg t, HP.κ_le_one t⟩) hκ _ _

open Classical in
/-- The error of a product of a narrow table and a vector. -/
private theorem vertexNormPow_tableVec_le {F : RowFrame P 3} {D : ZMod P} {l : ℕ}
    {T T' : Environment P 3 → ZMod P → ZMod P → ℝ} {τ : RowTask P HP} (hτ : τ.frame = F)
    (hD : D = copyBase P HP) (hl : F.a = l) (hn : τ.detectors.isSome = true)
    (hT : Shape τ T) (hT' : Shape τ T') {W : ZMod P → ℝ} {W' : Environment P 3 → ZMod P → ℝ}
    (hW : ∀ z, W z ∈ Set.Icc 0 1) {e e' : ℝ} (he : 0 ≤ e) (he' : 0 ≤ e')
    (hd : rootDistPow 4 P (rate F.u) (F.X D) (F.Y D l) T T' ≤ e ^ 4)
    (hd' : vertexNormPow 4 P (rate l) (F.Y D l) (fun σ z => W z - W' σ z) ≤ e' ^ 4) :
    vertexNormPow 4 P (rate F.u) (F.X D) (fun σ x =>
      midScale P l * ∑ z ∈ ({z | F.Y D l σ z} : Finset (ZMod P)), T σ x z * W z -
        midScale P l * ∑ z ∈ ({z | F.Y D l σ z} : Finset (ZMod P)), T' σ x z * W' σ z) ≤
      (2 * HP.K * (subConst HP * e) +
        tableCap HP * HP.K * colCap HP * ((2 : ℝ) ^ ((F.u : ℝ) - l) * e')) ^ 4 := by
  subst hτ hD hl
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hu := rate_pos τ.frame.u
  have hl0 := rate_pos τ.frame.a
  have hNu : (0 : ℝ) ≤ P * rate τ.frame.u := by positivity
  have hcap : (0 : ℝ) ≤ tableCap HP := zero_le_one.trans one_le_tableCap
  have hs0 := subConst_nonneg (HP := HP)
  have hK1 : (1 : ℝ) ≤ HP.K := by exact_mod_cast HierarchyBase.K_pos (HP := HP)
  have hKc1 : (1 : ℝ) ≤ colCap HP := by exact_mod_cast colCap_pos (HP := HP)
  obtain ⟨hmid0, hmid1⟩ := midScale_mem (P := P) τ.frame.a
  set X := τ.frame.X (copyBase P HP)
  set Y := τ.frame.Y (copyBase P HP) τ.frame.a
  let f (σ : Environment P 3) (x : ZMod P) : ℝ :=
    ∑ z ∈ ({z | Y σ z} : Finset (ZMod P)), |T σ x z - T' σ x z|
  let g (σ : Environment P 3) (x : ZMod P) : ℝ :=
    ∑ z ∈ ({z | Y σ z} : Finset (ZMod P)), T' σ x z * |W z - W' σ z|
  -- the pointwise bound
  have hpoint (σ x) : |midScale P τ.frame.a * ∑ z ∈ ({z | Y σ z} : Finset (ZMod P)), T σ x z * W z -
      midScale P τ.frame.a * ∑ z ∈ ({z | Y σ z} : Finset (ZMod P)), T' σ x z * W' σ z| ≤
      |f σ x + g σ x| := by
    have hf0 : 0 ≤ f σ x := sum_nonneg fun _ _ => abs_nonneg _
    have hg0 : 0 ≤ g σ x := sum_nonneg fun z _ => mul_nonneg (hT'.mem σ x z).1 (abs_nonneg _)
    rw [← mul_sub, abs_mul, abs_of_nonneg hmid0, abs_of_nonneg (add_nonneg hf0 hg0),
      ← sum_sub_distrib]
    refine (mul_le_of_le_one_left (abs_nonneg _) hmid1).trans ((abs_sum_le_sum_abs _ _).trans ?_)
    dsimp only [f, g]
    rw [← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [show T σ x z * W z - T' σ x z * W' σ z =
      (T σ x z - T' σ x z) * W z + T' σ x z * (W z - W' σ z) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hW z).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hW z).2
    · rw [abs_mul, abs_of_nonneg (hT'.mem σ x z).1]
  -- the difference of the tables
  have hf : vertexNormPow 4 P (rate τ.frame.u) X f ≤ (2 * HP.K * (subConst HP * e)) ^ 4 := by
    have hrow := rowNormPow_sub_shape_le hT hT' hu.le hd
    have h3 : ((2 * HP.K : ℕ) : ℝ) ^ 3 ≤ ((2 * HP.K : ℕ) : ℝ) ^ 4 :=
      pow_le_pow_right₀ (by push_cast; linarith) (by norm_num)
    calc _ ≤ ((2 * HP.K : ℕ) : ℝ) ^ 3 * rowNormPow 4 P (rate τ.frame.u) X Y
          (fun σ x y => T σ x y - T' σ x y) := by
          unfold vertexNormPow rowNormPow
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hNu)
          rw [mul_expect]
          refine expect_le_expect fun σ _ => ?_
          rw [mul_sum]
          refine sum_le_sum fun x _ => ?_
          have hf0 : 0 ≤ f σ x := sum_nonneg fun _ _ => abs_nonneg _
          rw [abs_of_nonneg hf0]
          refine sparse_sum_pow_le _ (fun _ _ => abs_nonneg _) ?_
          refine le_trans (card_le_card fun z hz => ?_) ((card_union_le _ _).trans
            ((add_le_add (hT.row σ x) (hT'.row σ x)).trans_eq (two_mul _).symm))
          obtain ⟨hz₁, hz₂⟩ := mem_filter.1 hz
          by_cases h0 : T σ x z = 0
          · refine mem_union_right _ (mem_filter.2 ⟨hz₁, fun h => hz₂ ?_⟩)
            rw [h0, h, sub_self, abs_zero]
          · exact mem_union_left _ (mem_filter.2 ⟨hz₁, h0⟩)
      _ ≤ ((2 * HP.K : ℕ) : ℝ) ^ 4 * (subConst HP * e) ^ 4 :=
          mul_le_mul h3 hrow (rowNormPow_nonneg hNu _) (by positivity)
      _ = _ := by push_cast; ring
  -- the difference of the vectors
  have hg : vertexNormPow 4 P (rate τ.frame.u) X g ≤
      (tableCap HP * HP.K * colCap HP * ((2 : ℝ) ^ ((τ.frame.u : ℝ) - τ.frame.a) * e')) ^ 4 := by
    have hpt (σ : Environment P 3) : ∑ x ∈ ({x | X σ x} : Finset (ZMod P)), |g σ x| ^ 4 ≤
        (HP.K : ℝ) ^ 3 * tableCap HP ^ 4 * (colCap HP *
          ∑ z ∈ ({z | Y σ z} : Finset (ZMod P)), |W z - W' σ z| ^ 4) := by
      have hone (x : ZMod P) : |g σ x| ^ 4 ≤ (HP.K : ℝ) ^ 3 * tableCap HP ^ 4 *
          ∑ z ∈ ({z | Y σ z} : Finset (ZMod P)),
            if T' σ x z ≠ 0 then |W z - W' σ z| ^ 4 else 0 := by
        have hg0 : 0 ≤ g σ x := sum_nonneg fun z _ => mul_nonneg (hT'.mem σ x z).1 (abs_nonneg _)
        rw [abs_of_nonneg hg0]
        refine (sparse_sum_pow_le _ (fun z _ => mul_nonneg (hT'.mem σ x z).1 (abs_nonneg _))
          (k := HP.K) (le_trans (card_le_card fun z hz => ?_) (hT'.row σ x))).trans ?_
        · obtain ⟨hz₁, hz₂⟩ := mem_filter.1 hz
          exact mem_filter.2 ⟨hz₁, left_ne_zero_of_mul hz₂⟩
        · rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [mul_sum]
          refine sum_le_sum fun z _ => ?_
          split_ifs with h0
          · rw [mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (hT'.mem σ x z).1 (hT'.mem σ x z).2 4) (by positivity)
          · rw [not_not.1 h0]
            simp
      refine (sum_le_sum fun x _ => hone x).trans ?_
      rw [← mul_sum, sum_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT'.col σ z hn) (by positivity)
    have hscale : vertexNormPow 4 P (rate τ.frame.u) X g ≤ (HP.K : ℝ) ^ 3 * tableCap HP ^ 4 *
        (colCap HP * (rate τ.frame.a / rate τ.frame.u * vertexNormPow 4 P (rate τ.frame.a) Y
          fun σ z => W z - W' σ z)) := by
      unfold vertexNormPow
      have hc : rate τ.frame.a / rate τ.frame.u * (P * rate τ.frame.a)⁻¹ =
          (P * rate τ.frame.u)⁻¹ := by field_simp
      rw [← mul_assoc (rate τ.frame.a / rate τ.frame.u), hc, mul_left_comm (colCap HP : ℝ),
        mul_left_comm ((HP.K : ℝ) ^ 3 * tableCap HP ^ 4)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hNu)
      rw [mul_expect, mul_expect]
      exact expect_le_expect fun σ _ => hpt σ
    refine hscale.trans ?_
    rw [rate_div_eq_pow]
    have h3 : (HP.K : ℝ) ^ 3 ≤ (HP.K : ℝ) ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
    have h4 : (colCap HP : ℝ) ≤ (colCap HP : ℝ) ^ 4 := le_self_pow₀ hKc1 (by decide)
    calc _ ≤ (HP.K : ℝ) ^ 4 * tableCap HP ^ 4 * ((colCap HP : ℝ) ^ 4 *
          (((2 : ℝ) ^ ((τ.frame.u : ℝ) - τ.frame.a)) ^ 4 * e' ^ 4)) := by
          have hv0 := vertexNormPow_nonneg (s := 4) (X := Y)
            (mul_nonneg hP.le hl0.le) (fun σ z => W z - W' σ z)
          gcongr
      _ = _ := by ring
  have hsum := vertexNormPow_add_le_pow_add (X := X) (N := P) (u := rate τ.frame.u) (by decide) hNu
    f g (by positivity) (by positivity) hf hg
  refine le_trans ?_ hsum
  unfold vertexNormPow
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => sum_le_sum fun x _ => ?_)
    (inv_nonneg.2 hNu)
  exact pow_le_pow_left₀ (abs_nonneg _) (hpoint σ x) 4

/-! ### The step -/

section Step

variable (p Cb) in
/-- The error of the weights of a reward. -/
private noncomputable def weightErr (Lκ : ℝ) (v : VecTask P) (i : Fin (HP.m + 1)) (m : ℕ) : ℝ :=
  4 * Lκ * ∑ i' ∈ range HP.k, (2 : ℝ) ^ ((v.u : ℝ) - (v.stage - 1 : ℕ)) *
    (Cb * allowance p.A m ((sourceDetector (v.corrFrame i) (v.stage - 1) i').rank HP.k)
      (v.stage - 1) (v.stage - 1))

variable (p Cb) in
/-- The error of a line of a reward. -/
private noncomputable def rewardErr (Lκ : ℝ) (v : VecTask P) (q : Bool × Fin (HP.m + 1))
    (m : ℕ) : ℝ :=
  if q.1 then HP.K * tableCap HP * weightErr p Cb Lκ v q.2 m +
    (2 * HP.K * (subConst HP * (Cb * allowance p.A m (v.corr q.2 : RowTask P HP).rank
        (v.stage - 1) v.u)) +
      tableCap HP * HP.K * colCap HP * ((2 : ℝ) ^ ((v.u : ℝ) - (v.stage - 1 : ℕ)) *
        (Cb * allowance p.A m (v.next.rank HP.k) (v.stage - 1) (v.stage - 1))))
  else weightErr p Cb Lκ v q.2 m +
    Cb * allowance p.A m ((v.same q.2).rank HP.k) (v.stage - 1) v.u

variable {v : VecTask P} {l : ℕ}

/-- The children of a reward are ready. -/
private theorem ready_reward (h : v.Ready p B Hz M) (hl : v.stage = l + 1) {m : ℕ} (hm : m ≤ M)
    (i : Fin (HP.m + 1)) : (v.corr i : RowTask P HP).Ready p B Hz m ∧
      (v.same i).Ready p B Hz m ∧ v.next.Ready p B Hz m := by
  have hu := h.u_le
  have hs := h.stage_le_u
  have hf : B.Fits Hz (v.stage - 1) := h.fits.mono (Nat.sub_le _ _)
  refine ⟨⟨⟨h.base_ne, h.roof_le, ?_, ?_, hf, ?_, k_sub_valid, ?_, fun _ => rfl⟩, ?_, ?_,
    fun hb => by simp [RowKind.isBin, VecTask.corr] at hb, fun _ => rfl⟩,
    ⟨h.base_ne, h.roof_le, hf, ?_, ?_, fun j hj => by simp [VecTask.same] at hj⟩,
    ⟨h.base_ne, h.roof_le, hf, le_rfl, ?_, fun j hj => by simp [VecTask.next] at hj⟩⟩
  · change v.stage - 1 ≤ _; omega
  · change v.u ≤ _; omega
  · change v.stage - 1 ≤ _; omega
  · change v.stage - 1 ≤ v.u; omega
  · change 8 * v.u + m ≤ _; omega
  · change 8 * (v.stage - 1) + m ≤ _; omega
  · change v.stage - 1 ≤ v.u; omega
  · change 8 * v.u + m ≤ _; omega
  · change 8 * (v.stage - 1) + m ≤ _; omega

/-- The ranks of the children of a reward. -/
private theorem rank_reward (hk : v.kind = .reward) (hl : v.stage = l + 1) (i : Fin (HP.m + 1)) :
    (v.corr i : RowTask P HP).rank + 1 ≤ v.rank HP.k ∧ (v.same i).rank HP.k + 1 ≤ v.rank HP.k ∧
      v.next.rank HP.k + 1 ≤ v.rank HP.k ∧ ∀ i' < HP.k,
        (sourceDetector (v.corrFrame i) (v.stage - 1) i').rank HP.k + 1 ≤ v.rank HP.k := by
  have hkp := HP.k_pos
  have hl' : v.stage - 1 = l := by omega
  have h : stageLag HP.k * (l + 1) = stageLag HP.k * l + stageLag HP.k := Nat.mul_succ _ _
  refine ⟨?_, ?_, ?_, fun i' hi' => ?_⟩ <;>
    simp only [RowTask.rank, VecTask.rank, VecTask.corr, VecTask.same, VecTask.next,
      sourceDetector, RowKind.depth, hk, hl, Nat.add_sub_cancel, h, Bool.false_eq_true,
      ↓reduceIte] <;> unfold stageLag <;> omega

open Classical in
/-- **The error of a line of a reward.** -/
private theorem rewardLine_error {Lκ : NNReal}
    (hκ : LipschitzWith Lκ fun t => HP.κ t ^ (4⁻¹ : ℝ))
    (hCb : 0 ≤ Cb) (hready : v.Ready p B Hz M) (hk : v.kind = .reward) (hl : v.stage = l + 1)
    (hW : ∀ z, rewardVec B e₀ l z ∈ Set.Icc 0 1) {m : ℕ} (hm : m ≤ M)
    (hE : Trusted p B e₀ Hz Cb m (E m)) (hshape : (E m).Shaped) (q : Bool × Fin (HP.m + 1)) :
    0 ≤ rewardErr p Cb Lκ v q m ∧
    vertexNormPow 4 P (rate v.u) (v.frame.X (copyBase P HP)) (fun σ x =>
      rewardLine B e₀ v q σ x - v.line (E m).row (E m).vec (v.weights (E m).vec) q σ x) ≤
        rewardErr p Cb Lκ v q m ^ 4 := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hu := rate_pos v.u
  have hNu : (0 : ℝ) ≤ P * rate v.u := by positivity
  have hcap : (0 : ℝ) ≤ tableCap HP := zero_le_one.trans one_le_tableCap
  have hs0 := subConst_nonneg (HP := HP)
  obtain ⟨b, i⟩ := q
  have hl' : v.stage - 1 = l := by omega
  obtain ⟨hcorr, hsame, hnext⟩ := ready_reward hready hl hm i
  have hal (r a u : ℕ) := allowance_pos p.A m r a u
  have hlu : v.stage - 1 ≤ v.u := (Nat.sub_le _ _).trans hready.stage_le_u
  let X' : Environment P 3 → ZMod P → Prop :=
    retainedMask v.role (side P v.u) (copyBase P HP) ((i.val : ZMod P) :: v.ss)
  let Û := v.weights (HP := HP) (E m).vec i
  -- the weights
  have hwe0 : 0 ≤ weightErr p Cb Lκ v i m := by
    unfold weightErr
    have : 0 ≤ ∑ i' ∈ range HP.k, (2 : ℝ) ^ ((v.u : ℝ) - (v.stage - 1 : ℕ)) *
        (Cb * allowance p.A m ((sourceDetector (v.corrFrame i) (v.stage - 1) i').rank HP.k)
          (v.stage - 1) (v.stage - 1)) :=
      sum_nonneg fun i' _ => mul_nonneg (by positivity) (mul_nonneg hCb (hal _ _ _).le)
    positivity
  let dw (σ : Environment P 3) (x : ZMod P) : ℝ :=
    detectorWeight HP.κ (B.detMax P (v.stage - 1) HP.k) i x - detectorWeight HP.κ (Û σ) i x
  have hdw : vertexNormPow 4 P (rate v.u) X' dw ≤ weightErr p Cb Lκ v i m ^ 4 :=
    vertexNormPow_max_le (B := B) (P := P) (X := X') hNu (by positivity) (l := v.stage - 1)
      (n := HP.k) (v := fun i' => (E m).vec (sourceDetector (v.corrFrame i) (v.stage - 1) i'))
      (fun σ x => abs_detectorWeight_sub_le hκ (B.detMax P (v.stage - 1) HP.k) (Û σ) i x)
      (fun i' _ => mul_nonneg (by positivity) (mul_nonneg hCb (hal _ _ _).le)) fun i' hi' =>
        detector_error (Hz := Hz) hready.base_ne hready.roof_le (hready.fits.mono (Nat.sub_le _ _))
          hlu hready.u_le hm hE v.role _ hi'
  have hsumBool {f g : Environment P 3 → ZMod P → ℝ} {ef eg : ℝ} (hef : 0 ≤ ef) (heg : 0 ≤ eg)
      (hf : vertexNormPow 4 P (rate v.u) X' f ≤ ef ^ 4)
      (hg : vertexNormPow 4 P (rate v.u) X' g ≤ eg ^ 4) :
      vertexNormPow 4 P (rate v.u) X' (fun σ x => |f σ x| + |g σ x|) ≤ (ef + eg) ^ 4 :=
    vertexNormPow_add_le_pow_add (by decide) hNu _ _ hef heg
      (by simpa only [vertexNormPow, abs_abs] using hf)
      (by simpa only [vertexNormPow, abs_abs] using hg)
  cases b with
  | false =>
    have herr : rewardErr p Cb Lκ v (false, i) m = weightErr p Cb Lκ v i m +
        Cb * allowance p.A m ((v.same i).rank HP.k) (v.stage - 1) v.u := by
      simp only [rewardErr, Bool.false_eq_true, ↓reduceIte]
    have he0 : 0 ≤ Cb * allowance p.A m ((v.same i).rank HP.k) (v.stage - 1) v.u :=
      mul_nonneg hCb (hal _ _ _).le
    rw [herr]
    refine ⟨add_nonneg hwe0 he0, ?_⟩
    have hWs := hE.vec (v.same i) hsame
    have htr : (v.same i).truth B e₀ = rewardVec B e₀ l := by
      simp only [VecTask.truth, VecTask.same, hl']
    have hsum := hsumBool (f := dw) (g := fun σ x => rewardVec B e₀ l x -
      (E m).vec (v.same i) σ x) hwe0 he0 hdw (by rw [← htr]; exact hWs)
    refine le_trans (vertexNormPow_symbol_le (HP := HP) hu.le i v.role v.u v.ss
      (fun σ x => |dw σ x| + |rewardVec B e₀ l x - (E m).vec (v.same i) σ x|)
      fun σ x => ?_) hsum
    simp only [rewardLine, VecTask.line, hk, htr, Bool.false_eq_true,
      ↓reduceIte]
    split_ifs with hsym
    · set x' := HierarchyBase.parent HP x
      obtain ⟨hw0, hw1⟩ := detectorWeight_mem (Û σ) i x'
      obtain ⟨hW0, hW1⟩ := hW x'
      rw [abs_of_nonneg (add_nonneg (abs_nonneg (dw σ x')) (abs_nonneg _))]
      rw [show detectorWeight HP.κ (B.detMax P (v.stage - 1) HP.k) i x' * rewardVec B e₀ l x' -
        detectorWeight HP.κ (Û σ) i x' * (E m).vec (v.same i) σ x' = dw σ x' * rewardVec B e₀ l x' +
          detectorWeight HP.κ (Û σ) i x' * (rewardVec B e₀ l x' - (E m).vec (v.same i) σ x') by
        dsimp only [dw]; ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hW0]
        exact mul_le_of_le_one_right (abs_nonneg _) hW1
      · rw [abs_mul, abs_of_nonneg hw0]
        exact mul_le_of_le_one_left (abs_nonneg _) hw1
    · simp
  | true =>
    set e₁ := Cb * allowance p.A m (v.corr i : RowTask P HP).rank (v.stage - 1) v.u
    set e₂ := Cb * allowance p.A m (v.next.rank HP.k) (v.stage - 1) (v.stage - 1)
    have he₁ : 0 ≤ e₁ := mul_nonneg hCb (hal _ _ _).le
    have he₂ : 0 ≤ e₂ := mul_nonneg hCb (hal _ _ _).le
    set eS := 2 * HP.K * (subConst HP * e₁) +
      tableCap HP * HP.K * colCap HP * ((2 : ℝ) ^ ((v.u : ℝ) - (v.stage - 1 : ℕ)) * e₂)
    have heS : 0 ≤ eS := by positivity
    have herr : rewardErr p Cb Lκ v (true, i) m =
        HP.K * tableCap HP * weightErr p Cb Lκ v i m + eS := by
      simp only [rewardErr, ↓reduceIte]
      rfl
    have hK0 : (0 : ℝ) ≤ HP.K * tableCap HP := mul_nonneg (Nat.cast_nonneg _) hcap
    rw [herr]
    refine ⟨add_nonneg (mul_nonneg hK0 hwe0) heS, ?_⟩
    let τ : RowTask P HP := v.corr i
    have hT : Shape τ (τ.truth B) := shape_truth B τ
    have hT' := hshape.row τ
    have htr : v.next.truth B e₀ = rewardVec B e₀ l := by
      simp only [VecTask.truth, VecTask.next, hl']
    let S (σ : Environment P 3) (x : ZMod P) : ℝ := midScale P (v.stage - 1) *
      ∑ z ∈ ({z | (v.corrFrame i).Y (copyBase P HP) (v.stage - 1) σ z} : Finset (ZMod P)),
        τ.truth B σ x z * rewardVec B e₀ l z
    let S' (σ : Environment P 3) (x : ZMod P) : ℝ := midScale P (v.stage - 1) *
      ∑ z ∈ ({z | (v.corrFrame i).Y (copyBase P HP) (v.stage - 1) σ z} : Finset (ZMod P)),
        (E m).row τ σ x z * (E m).vec v.next σ z
    have hSmem (σ x) : S σ x ∈ Set.Icc 0 (HP.K * tableCap HP) := by
      have h := productTable_mem (l := v.stage - 1) (K := HP.K)
        (Z := (v.corrFrame i).Y (copyBase P HP) (v.stage - 1)) (F := τ.truth B)
        (B := fun _ z _ => rewardVec B e₀ l z) (C := tableCap HP) (C' := 1) hT.mem
        (fun _ z _ => hW z) hT.row σ x x
      rwa [mul_one] at h
    have hSerr : vertexNormPow 4 P (rate v.u) X' (fun σ x => S σ x - S' σ x) ≤ eS ^ 4 :=
      vertexNormPow_tableVec_le (F := v.corrFrame i) (D := copyBase P HP) (l := v.stage - 1)
        (τ := τ) rfl rfl rfl rfl hT hT' hW he₁ he₂ (hE.row τ hcorr) (by
          have h := hE.vec v.next hnext
          rw [htr] at h
          exact h)
    have hdw' : vertexNormPow 4 P (rate v.u) X' (fun σ x => HP.K * tableCap HP * dw σ x) ≤
        (HP.K * tableCap HP * weightErr p Cb Lκ v i m) ^ 4 := by
      rw [vertexNormPow_const_mul, abs_of_nonneg hK0, mul_pow _ (weightErr _ _ _ _ _ _)]
      exact mul_le_mul_of_nonneg_left hdw (pow_nonneg hK0 4)
    have hsum := hsumBool (mul_nonneg hK0 hwe0) heS hdw' hSerr
    refine le_trans (vertexNormPow_symbol_le (HP := HP) hu.le i v.role v.u v.ss
      (fun σ x => |HP.K * tableCap HP * dw σ x| + |S σ x - S' σ x|) fun σ x => ?_) hsum
    simp only [rewardLine, VecTask.line, hk, htr, ↓reduceIte]
    split_ifs with hsym
    · set x' := HierarchyBase.parent HP x
      obtain ⟨hw0, hw1⟩ := detectorWeight_mem (Û σ) i x'
      obtain ⟨hS0, hS1⟩ := hSmem σ x'
      rw [abs_of_nonneg (add_nonneg (abs_nonneg (HP.K * tableCap HP * dw σ x'))
        (abs_nonneg (S σ x' - S' σ x')))]
      change |detectorWeight HP.κ (B.detMax P (v.stage - 1) HP.k) i x' * S σ x' -
        detectorWeight HP.κ (Û σ) i x' * S' σ x'| ≤ _
      rw [show detectorWeight HP.κ (B.detMax P (v.stage - 1) HP.k) i x' * S σ x' -
        detectorWeight HP.κ (Û σ) i x' * S' σ x' = dw σ x' * S σ x' +
          detectorWeight HP.κ (Û σ) i x' * (S σ x' - S' σ x') by dsimp only [dw]; ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul (dw σ x') (S σ x'), abs_of_nonneg hS0, abs_mul _ (dw σ x'),
          abs_of_nonneg hK0, mul_comm]
        exact mul_le_mul_of_nonneg_right hS1 (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg hw0]
        exact mul_le_of_le_one_left (abs_nonneg _) hw1
    · simp

variable (HP) in
/-- The constant of the errors of the lines of a reward. -/
@[expose] noncomputable def rewardConst (Lκ : ℝ) : ℝ :=
  (HP.K * tableCap HP + 1) * (4 * (Lκ * HP.k)) + 2 * HP.K * subConst HP +
    tableCap HP * HP.K * colCap HP + 1

theorem rewardConst_nonneg {Lκ : ℝ} (hLκ : 0 ≤ Lκ) : 0 ≤ rewardConst HP Lκ := by
  have hcap : (0 : ℝ) ≤ tableCap HP := zero_le_one.trans one_le_tableCap
  have hs0 := subConst_nonneg (HP := HP)
  unfold rewardConst
  positivity

/-- The payment of the lines of a reward. -/
private theorem pays_rewardLine {Lκ : ℝ} (hLκ : 0 ≤ Lκ) (hCb : 0 ≤ Cb) (hk : v.kind = .reward)
    (hl : v.stage = l + 1) (hlu : v.stage ≤ v.u) (q : Bool × Fin (HP.m + 1)) :
    Pays M 0 (rewardConst HP Lκ * vecUnit p Cb M HP.k v) (rewardErr p Cb Lκ v q) := by
  have hcap : (0 : ℝ) ≤ tableCap HP := zero_le_one.trans one_le_tableCap
  have hs0 := subConst_nonneg (HP := HP)
  have hunit := vecUnit_nonneg (p := p) (M := M) hCb HP.k v
  obtain ⟨b, i⟩ := q
  obtain ⟨hr₁, hr₂, hr₃, hr₄⟩ := rank_reward hk hl i
  have hsub : v.stage - 1 ≤ v.stage := Nat.sub_le _ _
  have hpw : Pays M 0 (4 * (Lκ * (HP.k * vecUnit p Cb M HP.k v)))
      (weightErr p Cb Lκ v i) := by
    have hsum : Pays M 0 (HP.k * vecUnit p Cb M HP.k v) fun m =>
        ∑ i' ∈ range HP.k, (2 : ℝ) ^ ((v.u : ℝ) - (v.stage - 1 : ℕ)) *
          (Cb * allowance p.A m ((sourceDetector (v.corrFrame i) (v.stage - 1) i').rank HP.k)
            (v.stage - 1) (v.stage - 1)) := by
      intro m hm
      dsimp only
      rw [mul_sum]
      calc _ ≤ ∑ _i' ∈ range HP.k, vecUnit p Cb M HP.k v *
            (2 : ℝ) ^ (((M : ℝ) - m) / 16 - |((0 : ℤ) : ℝ)| / 4) :=
            sum_le_sum fun i' hi' => pays_vecChild hCb (hr₄ i' (mem_range.1 hi'))
              (hsub.trans hlu) hsub m hm
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    have h := hsum.mul (by positivity : (0 : ℝ) ≤ 4 * Lκ)
    rwa [mul_assoc 4 Lκ] at h
  have hone {r : ℕ} (hr : r + 1 ≤ v.rank HP.k) : Pays M 0 (vecUnit p Cb M HP.k v) fun m =>
      Cb * allowance p.A m r (v.stage - 1) v.u := by
    have h := pays_vecChild (p := p) (M := M) hCb hr (le_refl v.u) hsub
    simpa only [sub_self, Real.rpow_zero, one_mul] using h
  cases b with
  | false =>
    have h := hpw.add (hone hr₂)
    refine Pays.mono (E := rewardErr p Cb Lκ v (false, i)) (δ := 4 * (Lκ * (HP.k *
      vecUnit p Cb M HP.k v)) + vecUnit p Cb M HP.k v) ?_ ?_
    · intro m hm
      have h' := h m hm
      simpa only [rewardErr, Bool.false_eq_true, ↓reduceIte] using h'
    · have h₁ : 0 ≤ HP.K * tableCap HP * (4 * (Lκ * HP.k)) + 2 * HP.K * subConst HP +
          tableCap HP * HP.K * colCap HP := by positivity
      unfold rewardConst
      nlinarith [mul_nonneg h₁ hunit]
  | true =>
    have hp₂ := pays_vecChild (p := p) (M := M) hCb hr₃ (hsub.trans hlu) hsub
    have h := (hpw.mul (mul_nonneg (Nat.cast_nonneg HP.K) hcap)).add
      ((((hone hr₁).mul hs0).mul (by positivity : (0 : ℝ) ≤ 2 * HP.K)).add
        (hp₂.mul (by positivity : (0 : ℝ) ≤ tableCap HP * HP.K * colCap HP)))
    refine Pays.mono (E := rewardErr p Cb Lκ v (true, i)) (δ := HP.K * tableCap HP *
      (4 * (Lκ * (HP.k * vecUnit p Cb M HP.k v))) + (2 * HP.K * (subConst HP *
        vecUnit p Cb M HP.k v) + tableCap HP * HP.K * colCap HP * vecUnit p Cb M HP.k v)) ?_ ?_
    · intro m hm
      have h' := h m hm
      simpa only [rewardErr, ↓reduceIte] using h'
    · have h₁ : 0 ≤ 4 * (Lκ * HP.k) + 1 := by positivity
      unfold rewardConst
      nlinarith [mul_nonneg h₁ hunit]

/-- The estimate of a reward of a later stage. -/
private theorem vecEst_reward (hk : v.kind = .reward) (hl : v.stage = l + 1) :
    vecEst p e₀ E M v = fun σ x => if Open p.A M (v.rank HP.k) v.stage v.u then
      vecEstimate v.frame (copyBase P HP) p.walk M (v.lineCount (HP := HP))
        (fun q m => v.line (E m).row (E m).vec (v.weights (E m).vec) q) σ x else 0 := by
  funext σ x
  obtain ⟨r, u, ss, s, κ⟩ := v
  subst hk hl
  rfl

open Classical in
/-- **The induction step for rewards.** -/
theorem reward_step {pad : ℕ} {ζ η : ℝ} (hyp : StepHyp pad ζ η p B e₀ Hz Cb M E) {Lκ : NNReal}
    (hκ : LipschitzWith Lκ fun t => HP.κ t ^ (4⁻¹ : ℝ))
    (hCb4 : (16 : ℝ) ≤ Cb ^ 4)
    (hA : 30 * (2 * (HP.m + 1) * rewardConst HP Lκ) ≤ (2 : ℝ) ^ p.A)
    (hready : v.Ready p B Hz M) (hk : v.kind = .reward)
    (hW : ∀ l ≤ v.stage, ∀ z, rewardVec B e₀ l z ∈ Set.Icc 0 1) :
    vertexNormPow 4 P (rate v.u) (v.frame.X (copyBase P HP))
      (fun σ x => v.truth B e₀ x - vecEst p e₀ E M v σ x) ≤
        (Cb * allowance p.A M (v.rank HP.k) v.stage v.u) ^ 4 := by
  have hCb0 := hyp.nonneg
  have hLκ : (0 : ℝ) ≤ Lκ := Lκ.coe_nonneg
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hal := allowance_pos p.A M (v.rank HP.k) v.stage v.u
  have htruth : v.truth B e₀ = rewardVec B e₀ v.stage := by rw [VecTask.truth, hk]
  rw [htruth]
  rcases hs : v.stage with _ | l
  · have hest : vecEst p e₀ E M v = fun _ x => e₀ x := by
      funext σ x
      simp only [vecEst, hk, hs, hyp.pos.ne', ↓reduceIte]
    rw [hest]
    simp only [rewardVec, sub_self, vertexNormPow, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sum_const_zero, expect_const_zero, mul_zero]
    rw [hs] at hal
    positivity
  · have hest := vecEst_reward (p := p) (e₀ := e₀) (E := E) (M := M) hk hs
    rw [hest, ← hs]
    have hW1 := hW v.stage le_rfl
    by_cases hopen : Open p.A M (v.rank HP.k) v.stage v.u
    swap
    · simp only [hopen, ↓reduceIte, sub_zero]
      exact vec_closed_le hCb0 hCb4 hready hopen hW1
    simp only [hopen, ↓reduceIte]
    have hfits : B.Fits Hz (l + 1) := hs ▸ hready.fits
    have hrc := rewardConst_nonneg (HP := HP) hLκ
    have h := vecEstimate_vertexNormPow_le (I := Bool × Fin (HP.m + 1)) v.frame (copyBase P HP)
      (M := M) hyp.walk (N := P) (δ := rewardConst HP Lκ * vecUnit p Cb M HP.k v) hP
      (mul_nonneg hrc (vecUnit_nonneg hCb0 _ _)) univ (rewardLine B e₀ v)
      (fun q m => v.line (E m).row (E m).vec (v.weights (E m).vec) q) (rewardErr p Cb Lκ v)
      (rewardVec B e₀ v.stage) hW1 (fun q _ σ x => by
        simp only [VecTask.line, hk, hyp.vec_zero, Pi.zero_apply]
        split_ifs <;> simp)
      (fun x => by
        rw [hs]
        exact rewardVec_eq_sum (Hz := Hz) hk hs hready.base_ne hfits
          (by have := hready.stage_le_u; omega) x)
      (fun q _ m hm => rewardLine_error hκ hCb0 hready hk hs (hW l (by omega)) hm.le
        (hyp.trusted m (hm.lt hyp.pos)) (hyp.shaped m) q)
      (fun q _ => pays_rewardLine hLκ hCb0 hk hs hready.stage_le_u q)
    have hcount : v.lineCount (HP := HP) = univ := by rw [VecTask.lineCount, hk]
    rw [hcount]
    refine h.trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hrc (vecUnit_nonneg hCb0 _ _)))) ?_ 4)
    have hcard : (#(univ : Finset (Bool × Fin (HP.m + 1))) : ℝ) = 2 * (HP.m + 1) := by
      simp
    rw [hcard, ← mul_assoc, ← mul_assoc, mul_assoc 30]
    exact mul_vecUnit_le hCb0 v hA

end Step

end Matrix.HierarchyParams.H4RankEnvironment
