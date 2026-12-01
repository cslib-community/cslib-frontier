/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Trusted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The errors of the lines

If the invariant holds at all smaller budgets, the error of every line of a task is paid by its
scale and its budget.

## Main definitions

* `LinePaid`: an error of a line that is paid, up to a constant.

## Main results

* `exists_linePaid`: all lines, with one constant.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation NormalizedMoments
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {e₀ : ZMod P → ℝ} {Hz : Horizon P} {p : EstimatorParams} {Cb : ℝ} {M : ℕ}
  {E : ℕ → Estimates P HP} {τ : RowTask P HP}

variable (p Cb M τ) in
/-- The unit in which the errors of a task are paid. -/
@[expose] noncomputable def payUnit : ℝ :=
  Cb * (((2 : ℝ) ^ p.A)⁻¹ * allowance p.A M τ.rank τ.frame.a τ.frame.u)

omit [Fact P.Prime] in
theorem payUnit_nonneg (hCb : 0 ≤ Cb) : 0 ≤ payUnit p Cb M τ := by
  have := allowance_pos p.A M τ.rank τ.frame.a τ.frame.u
  unfold payUnit
  positivity

open Classical in
variable (B p Cb M E τ) in
/-- The error of a line is paid, up to the constant `c`. -/
@[expose] def LinePaid (c : ℝ) (ix : LineIx (Fin (HP.m + 1))) : Prop :=
  ∃ e : ℕ → ℝ, (∀ m, Admits M (lineOffset τ.frame.a (lineOf B p.roof E τ ix).k) m → 0 ≤ e m ∧
    rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
      (τ.frame.Y (copyBase P HP) (max τ.frame.a (lineOf B p.roof E τ ix).k))
      (lineOf B p.roof E τ ix).truth ((lineOf B p.roof E τ ix).est m) ≤ e m ^ 4) ∧
    Pays M (lineOffset τ.frame.a (lineOf B p.roof E τ ix).k) (c * payUnit p Cb M τ) e

theorem LinePaid.mono {c c' : ℝ} {ix : LineIx (Fin (HP.m + 1))} (hCb : 0 ≤ Cb) (hc : c ≤ c')
    (h : LinePaid B p Cb M E τ c ix) : LinePaid B p Cb M E τ c' ix := by
  obtain ⟨e, he, hp⟩ := h
  exact ⟨e, he, hp.mono (mul_le_mul_of_nonneg_right hc (payUnit_nonneg hCb))⟩

omit [Fact P.Prime] in
/-- The payment by a child, in the unit. -/
theorem pays_child (hCb : 0 ≤ Cb) {r' a' k u' : ℕ} (hr : r' + 1 ≤ τ.rank)
    (hu : u' ≤ τ.frame.u) (ha : a' ≤ k + p.pad) :
    Pays M (lineOffset τ.frame.a k) (4 ^ p.pad * payUnit p Cb M τ) fun m =>
      (2 : ℝ) ^ ((τ.frame.u : ℝ) - u') * (Cb * allowance p.A m r' a' u') := by
  have h := (pays_allowance (A := p.A) (M := M) (a := τ.frame.a) hr hu ha).mul hCb
  intro m hm
  have h' := h m hm
  dsimp only at h' ⊢
  calc _ = binNormCost 4 ((lineOffset τ.frame.a k : ℤ) : ℝ) *
        (Cb * ((2 : ℝ) ^ ((τ.frame.u : ℝ) - u') * allowance p.A m r' a' u')) := by ring
    _ ≤ _ := h'
    _ = _ := by unfold payUnit; ring

section Paid

variable {pad : ℕ} {ζ η : ℝ} (hyp : StepHyp pad ζ η p B e₀ Hz Cb M E)
  (hready : τ.Ready p B Hz M)
include hyp hready

open Classical in
/-- A bin of the stage. -/
private theorem linePaid_direct (hb : τ.kind ≠ .bin) {k : ℕ}
    (hk : k ∈ binRange p.roof p.pad τ.stage) :
    LinePaid B p Cb M E τ (4 ^ p.pad) (.direct k) := by
  have hCb0 := hyp.nonneg
  refine ⟨_, fun m hm => ?_, pays_child hCb0 (rank_direct τ hb k) le_rfl (Nat.le_add_right k _)⟩
  have hal := allowance_pos p.A m (τ.direct k).rank k τ.frame.u
  rw [sub_self, Real.rpow_zero, one_mul]
  refine ⟨by positivity, ?_⟩
  have ht := (hyp.trusted m (hm.lt hyp.pos)).row (τ.direct k) (ready_direct hready hk hm)
  -- the tables vanish off the narrower mask
  refine le_trans ?_ ht
  exact rowNormPow_mono_terminal (mul_nonneg (Nat.cast_nonneg _) (rate_pos _).le)
    (fun σ y hy => retainedMask_mono (le_max_right _ _) hy) _

open Classical in
/-- The negative term of a residual. -/
private theorem linePaid_neg {j : Fin (HP.m + 1)} (hj : τ.kind = .copyBin j) :
    LinePaid B p Cb M E τ (4 ^ p.pad) .neg := by
  have hCb0 := hyp.nonneg
  refine ⟨_, fun m hm => ?_, pays_child (k := τ.stage) hCb0 (rank_negative τ hj) le_rfl
    (Nat.le_add_right τ.stage _)⟩
  have hal := allowance_pos p.A m τ.negative.rank τ.stage τ.frame.u
  rw [sub_self, Real.rpow_zero, one_mul]
  refine ⟨by positivity, ?_⟩
  have ht := (hyp.trusted m (hm.lt hyp.pos)).row τ.negative (ready_negative hready hm)
  refine le_trans ?_ ht
  exact rowNormPow_mono_terminal (mul_nonneg (Nat.cast_nonneg _) (rate_pos _).le)
    (fun σ y hy => retainedMask_mono (le_max_right _ _) hy) _

variable (HP) in
omit hyp hready in
/-- The constant of a product. -/
private noncomputable def productConst : ℝ := 16384 * (tableCap HP * (HP.K + colCap HP)) + 1

open Classical in
/-- A product. -/
private theorem linePaid_product (hb : τ.kind ≠ .bin) {κ : RowKind (Fin (HP.m + 1))}
    (hκ : τ.leftKind = some κ) {k : ℕ} (hk : k ∈ binRange p.roof p.pad τ.stage) :
    LinePaid B p Cb M E τ (productConst HP * (2 * 4 ^ p.pad)) (.product k) := by
  have hCb0 := hyp.nonneg
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hcap := one_le_tableCap (HP := HP)
  have hK0 : (0 : ℝ) ≤ HP.K := Nat.cast_nonneg _
  have hKc0 : (0 : ℝ) ≤ colCap HP := Nat.cast_nonneg _
  have hc1 : 1 ≤ productConst HP := by unfold productConst; nlinarith
  have hc4 : productConst HP ≤ productConst HP ^ 4 := le_self_pow₀ hc1 (by decide)
  have hprod : lineOf B p.roof E τ (.product k) = ⟨k, 1,
      productTable τ.stage (τ.leftFrame.Y (copyBase P HP) τ.stage) ((τ.left κ).truth B)
        ((τ.right k).truth B),
      fun m => productTable τ.stage (τ.leftFrame.Y (copyBase P HP) τ.stage)
        ((E m).row (τ.left κ)) ((E m).row (τ.right k))⟩ := by simp only [lineOf, hκ]
  have hT (τ : RowTask P HP) : Shape τ (τ.truth B) := shape_truth B τ
  have hu := hready.geo.stage_le_u
  have hp₁ := pays_child (p := p) (M := M) (k := k) hCb0 (rank_left τ hκ) (le_refl τ.frame.u)
    (mem_binRange hk).2
  have hp₂ := pays_child (p := p) (M := M) (k := k) hCb0 (rank_right τ hb k) hu
    (Nat.le_add_right k _)
  have hpay := (hp₁.add hp₂).mul (zero_le_one.trans hc1)
  have heq : productConst HP * (4 ^ p.pad * payUnit p Cb M τ + 4 ^ p.pad * payUnit p Cb M τ) =
      productConst HP * (2 * 4 ^ p.pad) * payUnit p Cb M τ := by ring
  rw [heq] at hpay
  unfold LinePaid
  rw [hprod]
  refine ⟨_, fun m hm => ?_, hpay⟩
  have hal₁ := allowance_pos p.A m (τ.left κ).rank τ.stage τ.frame.u
  have hal₂ := allowance_pos p.A m (τ.right k).rank k τ.stage
  dsimp only
  rw [sub_self, Real.rpow_zero, one_mul]
  refine ⟨by positivity, ?_⟩
  have ht₁ := (hyp.trusted m (hm.lt hyp.pos)).row (τ.left κ) (ready_left hready hκ hm.le)
  have ht₂ := (hyp.trusted m (hm.lt hyp.pos)).row (τ.right k) (ready_right hready hk hm)
  obtain ⟨d, hd⟩ := left_detectors hκ
  have hset : (τ.left κ).detectors.isSome = true := by rw [hd]; rfl
  refine rootDistPow_productTable_le_pow (K := HP.K) (Kc := colCap HP) (C := tableCap HP)
    (C' := tableCap HP) hP (by positivity) (by positivity) ?_ ?_
    (fun σ x z => (hT (τ.left κ)).mem σ x z)
    (fun σ x z => ((hyp.shaped m).row (τ.left κ)).mem σ x z)
    (fun σ z y => (hT (τ.right k)).mem σ z y)
    (fun σ z y => ((hyp.shaped m).row (τ.right k)).mem σ z y)
    (fun σ z _ => ?_) (fun σ z _ => ((hyp.shaped m).row (τ.left κ)).col σ z hset) ht₁ ?_
  · refine le_trans ?_ hc4
    unfold productConst
    nlinarith [mul_nonneg (zero_le_one.trans hcap) hKc0]
  · refine le_trans ?_ hc4
    unfold productConst
    nlinarith [mul_nonneg (zero_le_one.trans hcap) hK0]
  · refine le_trans (card_le_card fun y hy => ?_) ((hT (τ.right k)).row σ z)
    obtain ⟨hy₁, hy₂⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, retainedMask_mono (le_max_right _ _)
      (mem_filter.1 hy₁).2⟩, hy₂⟩
  · refine le_trans ?_ ht₂
    exact rowNormPow_mono_terminal (mul_nonneg (Nat.cast_nonneg _) (rate_pos _).le)
      (fun σ y hy => retainedMask_mono (le_max_right _ _) hy) _

/-- A bin of the exact matrix of the first stage. -/
private theorem linePaid_exact {k : ℕ} (hk : k ∈ binRange p.roof p.pad τ.stage) :
    LinePaid B p Cb M E τ (4 * 4 ^ p.pad) (.exact k) := by
  classical
  have hCb0 := hyp.nonneg
  have hg := hready.geo
  have hCb := hyp.one_le
  have hr := one_le_rank τ
  have hpay := (pays_child (p := p) (M := M) (k := k) hCb0 (r' := τ.rank - 1) (by omega)
    (le_refl τ.frame.u) (Nat.le_add_right k _)).mul (by norm_num : (0 : ℝ) ≤ 4)
  rw [← mul_assoc] at hpay
  refine ⟨_, fun m hm => ?_, hpay⟩
  have hal := allowance_pos p.A m (τ.rank - 1) k τ.frame.u
  rw [sub_self, Real.rpow_zero, one_mul]
  refine ⟨by positivity, ?_⟩
  by_cases h0 : m = 0
  · subst h0
    have hone : 1 ≤ allowance p.A 0 (τ.rank - 1) k τ.frame.u :=
      one_le_allowance (by unfold Open; omega)
    have hst := (HierarchyBase.stage_bounds hg.fits)
    have hmass (x : ZMod P) : ∑ y, binFn HP k (fun _ => 1) (B.stage P τ.stage x y / rate k) ≤
        1 / rate k := by
      rw [le_div_iff₀ (rate_pos k), sum_mul]
      calc _ ≤ ∑ y, B.stage P τ.stage x y := sum_le_sum fun y _ => by
            rw [mul_comm]
            exact binPart_le k one_mem (hst.1 x y) (stage_le_cap hg.fits x y)
        _ ≤ 1 := by
            have := hst.2.1 x
            simpa only [mulVec, dotProduct, Pi.one_apply, mul_one] using this
    have hle := rootDistPow_mask_le τ.frame (copyBase P HP) (Hz := Hz)
      (n := max τ.frame.a k) (k := k)
      ((max_le hg.a_le (mem_binRange hk).1).trans hg.roof_le) (hg.u_le.trans hg.roof_le)
      (le_max_right _ _)
      (T := fun x y => binFn HP k (fun _ => 1) (B.stage P τ.stage x y / rate k))
      (fun x y => (binFn_mem HP k one_mem _).1) hmass
    have hest : (lineOf B p.roof E τ (.exact k)).est 0 = 0 := by simp only [lineOf, ↓reduceIte]
    rw [hest]
    refine hle.trans ?_
    calc (256 : ℝ) * 1 = (4 * (1 * 1)) ^ 4 := by norm_num
      _ ≤ _ := by gcongr
  · have hest : (lineOf B p.roof E τ (.exact k)).est m =
        (lineOf B p.roof E τ (.exact k)).truth := by
      simp only [lineOf, h0, ↓reduceIte]
    rw [hest, rootDistPow_self (by decide)]
    positivity

variable (HP) in
omit hyp hready in
/-- The constant of the tails. -/
private noncomputable def tailConst : ℝ := 256 * (domConst HP * HP.k) + 1

/-- The tail. -/
private theorem linePaid_tail (hd : 2 * entryCap HP ≤ 16 ^ p.pad) :
    LinePaid B p Cb M E τ (tailConst HP) .tail := by
  classical
  have hg := hready.geo
  have hk0 : (0 : ℝ) ≤ HP.k := Nat.cast_nonneg _
  have hdom : (1 : ℝ) ≤ domConst HP := le_max_left _ _
  have hc1 : 1 ≤ tailConst HP := by
    unfold tailConst
    nlinarith [mul_nonneg (zero_le_one.trans hdom) hk0]
  have hmem : LineIx.tail ∈ lineSet p.roof p.pad τ := by
    rcases hk : τ.kind with _ | j | i | i | i
    · rcases hs : τ.stage with _ | l <;> simp [lineSet, hk, hs]
    all_goals simp [lineSet, hk]
  have hmass (x : ZMod P) : ∑ y, tailMatrix B p.roof τ x y ≤ domConst HP * HP.k := by
    calc _ ≤ ∑ y, domConst HP * τ.matrix B x y := sum_le_sum fun y _ => by
          have h := (le_abs_self _).trans (abs_account_le hg hd E hmem x y)
          rw [account_tail hg, ← mul_div_assoc, div_le_div_iff_of_pos_right (rate_pos _)] at h
          exact h
      _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left ((matrix_bounds (B := B) hg.fits hg.valid).2.1 x)
            (by linarith)
  have hr := hready.u_le
  have hat := τ.frame.usage_le
  have ht := hready.t_le
  have hpay := pays_tailLine (A := p.A) (M := M) (a := τ.frame.a) (u := τ.frame.u) (n := p.roof)
    (one_le_rank τ) (by omega) (zero_le_one.trans hc1)
  refine ⟨_, fun m hm => ⟨zero_le_one.trans hc1, ?_⟩, hpay.mono ?_⟩
  · have hle := rootDistPow_tailLine_le τ.frame (copyBase P HP) (Hz := Hz) (n := p.roof) hg.roof_le
      (hg.u_le.trans hg.roof_le) (T := tailMatrix B p.roof τ) (fun x y => (tailMatrix_mem hg x y).1)
      hmass m
    have hmax : max τ.frame.a (lineOf B p.roof E τ .tail).k = p.roof := max_eq_right hg.a_le
    rw [hmax]
    refine hle.trans ?_
    calc 256 * (domConst HP * HP.k) ≤ tailConst HP := by unfold tailConst; linarith
      _ ≤ tailConst HP ^ 4 := le_self_pow₀ hc1 (by decide)
  · have hal := allowance_pos p.A M τ.rank τ.frame.a τ.frame.u
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hc1)
    unfold payUnit
    exact le_mul_of_one_le_left (by positivity) hyp.one_le

omit [Fact P.Prime] hyp hready in
/-- The fourth root of the weight of a copy is Lipschitz in the maximum of the detectors. -/
private theorem abs_detectorWeight_root_sub_le {Lκ : NNReal}
    (hκ : LipschitzWith Lκ fun t => HP.κ t ^ (4⁻¹ : ℝ)) (U U' : ZMod P → ℝ) (i : Fin (HP.m + 1))
    (x : ZMod P) : |detectorWeight HP.κ U i x ^ (4⁻¹ : ℝ) -
      detectorWeight HP.κ U' i x ^ (4⁻¹ : ℝ)| ≤ Lκ * |U x - U' x| := by
  unfold detectorWeight
  split_ifs
  · rw [sub_self, abs_zero]
    positivity
  · simpa only [Real.dist_eq] using hκ.dist_le_mul (U x) (U' x)

/-- A copy of a bin of the preceding stage. -/
private theorem linePaid_copy {Lκ : NNReal} (hκ : LipschitzWith Lκ fun t => HP.κ t ^ (4⁻¹ : ℝ))
    (hs : τ.stage ≠ 0) {k : ℕ} (hk : k ∈ binRange p.roof p.pad τ.stage) (i j : Fin (HP.m + 1)) :
    LinePaid B p Cb M E τ ((8 * (tableCap HP * HP.K + 1)) *
      (4 ^ p.pad + Lκ * (HP.k * 4 ^ p.pad))) (.copy k i j) := by
  classical
  have hCb0 := hyp.nonneg
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hcap := one_le_tableCap (HP := HP)
  have hK0 : (0 : ℝ) ≤ HP.K := Nat.cast_nonneg _
  have hg := hready.geo
  set l := τ.stage - 1
  have hlu : l ≤ τ.frame.u := (Nat.sub_le _ _).trans hg.stage_le_u
  have hlk : l ≤ k + p.pad := (Nat.sub_le _ _).trans (mem_binRange hk).2
  set c : ℝ := 8 * (tableCap HP * HP.K + 1)
  have hc1 : 1 ≤ c := by
    dsimp only [c]
    nlinarith [mul_nonneg (zero_le_one.trans hcap) hK0]
  -- the payments of the bin and of the detectors
  have hp₁ := pays_child (p := p) (M := M) (k := k) hCb0 (rank_copy τ hs k i j)
    (le_refl τ.frame.u) (Nat.le_add_right k _)
  let ev (m i' : ℕ) : ℝ := Cb * allowance p.A m
    ((sourceDetector (τ.copyFrame k i j) l i').rank HP.k) l l
  have hp₂ : Pays M (lineOffset τ.frame.a k) (HP.k * (4 ^ p.pad * payUnit p Cb M τ)) fun m =>
      ∑ i' ∈ range HP.k, (2 : ℝ) ^ ((τ.frame.u : ℝ) - l) * ev m i' := by
    intro m hm
    dsimp only
    rw [mul_sum]
    calc _ ≤ ∑ _i' ∈ range HP.k, 4 ^ p.pad * payUnit p Cb M τ *
          (2 : ℝ) ^ (((M : ℝ) - m) / 16 - |((lineOffset τ.frame.a k : ℤ) : ℝ)| / 4) :=
          sum_le_sum fun i' hi' => pays_child (p := p) (M := M) (k := k) hCb0
            (rank_weight τ hs (mem_range.1 hi') (τ.copyFrame k i j)) hlu hlk m hm
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hpay := (hp₁.add (hp₂.mul Lκ.coe_nonneg)).mul (zero_le_one.trans hc1)
  have heq : c * (4 ^ p.pad * payUnit p Cb M τ + Lκ * (HP.k * (4 ^ p.pad * payUnit p Cb M τ))) =
      c * (4 ^ p.pad + Lκ * (HP.k * 4 ^ p.pad)) * payUnit p Cb M τ := by ring
  rw [heq] at hpay
  refine ⟨_, fun m hm => ?_, hpay⟩
  have hal := allowance_pos p.A m (τ.copy k i j).rank k τ.frame.u
  have hLκ : (0 : ℝ) ≤ Lκ := Lκ.coe_nonneg
  have hev (i' : ℕ) : 0 ≤ ev m i' :=
    mul_nonneg hCb0 (allowance_pos _ _ _ _ _).le
  have hsum0 : 0 ≤ ∑ i' ∈ range HP.k, (2 : ℝ) ^ ((τ.frame.u : ℝ) - l) * ev m i' :=
    sum_nonneg fun i' _ => mul_nonneg (by positivity) (hev i')
  rw [sub_self, Real.rpow_zero, one_mul]
  refine ⟨by positivity, ?_⟩
  have ht := (hyp.trusted m (hm.lt hyp.pos)).row (τ.copy k i j) (ready_copy hready hk hm i j)
  have hT : Shape (τ.copy k i j) ((τ.copy k i j).truth B) := shape_truth B _
  have hT' := (hyp.shaped m).row (τ.copy k i j)
  let v (i' : ℕ) : Environment P 3 → ZMod P → ℝ :=
    (E m).vec (sourceDetector (τ.copyFrame k i j) l i')
  have hmax := vertexNormPow_max_le (B := B) (P := P) (X := retainedMask τ.frame.source
    (side P τ.frame.u) (copyBase P HP) ((i.val : ZMod P) :: τ.frame.ss))
    (mul_nonneg hP.le (rate_pos τ.frame.u).le) hLκ (l := l) (n := HP.k) (v := v)
    (fun σ x => abs_detectorWeight_root_sub_le hκ (B.detMax P l HP.k) (maxVec v HP.k σ) i x)
    (fun i' _ => mul_nonneg (by positivity) (hev i')) fun i' hi' =>
      detector_error (Hz := Hz) hg.base_ne hg.roof_le (hg.fits.mono (Nat.sub_le _ _)) hlu
        hready.u_le hm.le (hyp.trusted m (hm.lt hyp.pos)) τ.frame.source _ hi'
  have hcopy := rootDistPow_copyTable_le (HP := HP) (i := i) (j := j) (s := τ.frame.source)
    (t := τ.frame.terminal) (ks := τ.frame.u) (kt := max τ.frame.a k) (K := HP.K) τ.frame.ss
    τ.frame.st (N := P) (u := rate τ.frame.u) (C := tableCap HP)
    (mul_nonneg hP.le (rate_pos τ.frame.u).le)
    (w := fun _ => detectorWeight HP.κ (B.detMax P l HP.k) i)
    (w' := fun σ => detectorWeight HP.κ (maxVec v HP.k σ) i) (T := (τ.copy k i j).truth B)
    (T' := (E m).row (τ.copy k i j)) (fun σ x => detectorWeight_mem _ i x)
    (fun σ x => detectorWeight_mem _ i x) hT.mem hT'.mem (fun σ x => by
      refine le_trans (card_le_card fun y hy => ?_) (hT'.row σ x)
      obtain ⟨hy₁, hy₂⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, retainedMask_mono (le_max_right _ _)
        (mem_filter.1 hy₁).2⟩, hy₂⟩)
  have ht' : rootDistPow 4 P (rate τ.frame.u)
      (retainedMask τ.frame.source (side P τ.frame.u) (copyBase P HP)
        ((i.val : ZMod P) :: τ.frame.ss))
      (retainedMask τ.frame.terminal (side P (max τ.frame.a k)) (copyBase P HP)
        ((j.val : ZMod P) :: τ.frame.st)) ((τ.copy k i j).truth B) ((E m).row (τ.copy k i j)) ≤
      (Cb * allowance p.A m (τ.copy k i j).rank k τ.frame.u) ^ 4 := by
    refine le_trans ?_ ht
    exact rowNormPow_mono_terminal (mul_nonneg (Nat.cast_nonneg _) (rate_pos _).le)
      (fun σ y hy => retainedMask_mono (le_max_right _ _) hy) _
  set x₁ := Cb * allowance p.A m (τ.copy k i j).rank k τ.frame.u
  set x₂ := Lκ * ∑ i' ∈ range HP.k, (2 : ℝ) ^ ((τ.frame.u : ℝ) - l) * ev m i'
  have hx₁ : 0 ≤ x₁ := by positivity
  have hx₂ : 0 ≤ x₂ := by positivity
  have hpow : x₁ ^ 4 + x₂ ^ 4 ≤ (x₁ + x₂) ^ 4 := by
    nlinarith [mul_nonneg hx₁ hx₂, mul_nonneg (mul_nonneg hx₁ hx₂) (sq_nonneg x₁),
      mul_nonneg (mul_nonneg hx₁ hx₂) (sq_nonneg x₂), sq_nonneg (x₁ * x₂)]
  have hCK : 0 ≤ tableCap HP * HP.K := mul_nonneg (zero_le_one.trans hcap) hK0
  refine hcopy.trans ?_
  calc _ ≤ 8 * (x₁ ^ 4 + tableCap HP * HP.K * x₂ ^ 4) :=
        mul_le_mul_of_nonneg_left (add_le_add ht' (mul_le_mul_of_nonneg_left hmax hCK))
          (by norm_num)
    _ ≤ c * (x₁ ^ 4 + x₂ ^ 4) := by
        dsimp only [c]
        nlinarith [pow_nonneg hx₁ 4, pow_nonneg hx₂ 4, mul_nonneg hCK (pow_nonneg hx₁ 4)]
    _ ≤ c ^ 4 * (x₁ + x₂) ^ 4 :=
        mul_le_mul (le_self_pow₀ hc1 (by decide)) hpow (by positivity) (by positivity)
    _ = _ := (mul_pow c (x₁ + x₂) 4).symm

end Paid

variable (HP) in
/-- **All lines are paid**, with a constant that depends on `pad` only. -/
theorem exists_linePaid (pad : ℕ) (hd : 2 * entryCap HP ≤ 16 ^ pad) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {ζ η : ℝ} {P : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {e₀ : ZMod P → ℝ} {Hz : Horizon P}
      {p : EstimatorParams} {Cb : ℝ} {M : ℕ} {E : ℕ → Estimates P HP} {τ : RowTask P HP},
      StepHyp pad ζ η p B e₀ Hz Cb M E → τ.Ready p B Hz M →
      ∀ ix ∈ lineSet p.roof p.pad τ, LinePaid B p Cb M E τ c ix := by
  obtain ⟨⟨Lκ, hκ⟩, -⟩ := HP.cutoff_roots HP.κ (by simp)
  have hLκ : (0 : ℝ) ≤ Lκ := Lκ.coe_nonneg
  have hcap := one_le_tableCap (HP := HP)
  have hK0 : (0 : ℝ) ≤ HP.K := Nat.cast_nonneg _
  have hdom : (1 : ℝ) ≤ domConst HP := le_max_left _ _
  have hk0 : (0 : ℝ) ≤ HP.k := Nat.cast_nonneg _
  have hKc0 : (0 : ℝ) ≤ colCap HP := Nat.cast_nonneg _
  have h1 : 0 ≤ productConst HP * (2 * 4 ^ pad) := by
    have : 0 ≤ productConst HP := by
      unfold productConst
      have := mul_nonneg (zero_le_one.trans hcap) (add_nonneg hK0 hKc0)
      linarith
    positivity
  have h2 : 0 ≤ tailConst HP := by
    unfold tailConst
    have := mul_nonneg (zero_le_one.trans hdom) hk0
    linarith
  have h3 : 0 ≤ (8 * (tableCap HP * HP.K + 1)) * (4 ^ pad + Lκ * (HP.k * 4 ^ pad)) := by
    have := mul_nonneg (zero_le_one.trans hcap) hK0
    positivity
  have h4 : (0 : ℝ) ≤ 4 ^ pad := by positivity
  refine ⟨productConst HP * (2 * 4 ^ pad) + tailConst HP +
    (8 * (tableCap HP * HP.K + 1)) * (4 ^ pad + Lκ * (HP.k * 4 ^ pad)) + 4 * 4 ^ pad,
    by positivity, ?_⟩
  intro ζ η P _ B e₀ Hz p Cb M E τ hyp hready ix hix
  obtain rfl := hyp.pad_eq
  have hCb0 := hyp.nonneg
  rcases hk : τ.kind with _ | j | i | i | i
  · rcases hs : τ.stage with _ | l
    · simp only [lineSet, hk, hs, mem_insert, mem_image] at hix
      rcases hix with rfl | ⟨k, hkk, rfl⟩
      · exact (linePaid_tail hyp hready hd).mono hCb0 (by linarith)
      · exact (linePaid_exact hyp hready (by rw [hs]; exact hkk)).mono hCb0 (by linarith)
    · simp only [lineSet, hk, hs, mem_insert, mem_image, mem_product, mem_univ, and_true] at hix
      rcases hix with rfl | ⟨⟨k, i, j⟩, hkk, rfl⟩
      · exact (linePaid_tail hyp hready hd).mono hCb0 (by linarith)
      · exact (linePaid_copy hyp hready hκ (by omega) (by rw [hs]; exact hkk)
          i j).mono hCb0 (by linarith)
  · have hb : τ.kind ≠ .bin := by rw [hk]; simp
    have hκ' : τ.leftKind = some (.corr (HP.k - 1)) := by rw [RowTask.leftKind, hk]
    simp only [lineSet, hk, mem_insert, mem_union, mem_image] at hix
    rcases hix with rfl | rfl | ⟨k, hkk, rfl⟩ | ⟨k, hkk, rfl⟩
    · exact (linePaid_neg hyp hready hk).mono hCb0 (by linarith)
    · exact (linePaid_tail hyp hready hd).mono hCb0 (by linarith)
    · exact (linePaid_direct hyp hready hb hkk).mono hCb0 (by linarith)
    · exact (linePaid_product hyp hready hb hκ' hkk).mono hCb0 (by linarith)
  all_goals
    have hb : τ.kind ≠ .bin := by rw [hk]; simp
    have hset : lineSet p.roof p.pad τ = insert .tail
        ((binRange p.roof p.pad τ.stage).image .direct ∪
        if τ.leftKind.isSome then (binRange p.roof p.pad τ.stage).image .product else ∅) := by
      simp only [lineSet, hk]
    rw [hset] at hix
    rcases hκ' : τ.leftKind with _ | κ
    · simp only [hκ', Option.isSome_none, Bool.false_eq_true, ↓reduceIte, union_empty, mem_insert,
        mem_image] at hix
      rcases hix with rfl | ⟨k, hkk, rfl⟩
      · exact (linePaid_tail hyp hready hd).mono hCb0 (by linarith)
      · exact (linePaid_direct hyp hready hb hkk).mono hCb0 (by linarith)
    · simp only [hκ', Option.isSome_some, ↓reduceIte, mem_insert, mem_union, mem_image] at hix
      rcases hix with rfl | ⟨k, hkk, rfl⟩ | ⟨k, hkk, rfl⟩
      · exact (linePaid_tail hyp hready hd).mono hCb0 (by linarith)
      · exact (linePaid_direct hyp hready hb hkk).mono hCb0 (by linarith)
      · exact (linePaid_product hyp hready hb hκ' hkk).mono hCb0 (by linarith)

end Matrix.HierarchyParams.H4RankEnvironment
