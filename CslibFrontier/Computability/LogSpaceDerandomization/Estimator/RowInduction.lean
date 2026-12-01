/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.LineErrs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The induction step for tables

If the invariant holds at all smaller budgets, it holds for the tables at the budget.

## Main results

* `exists_taskTable_error`: the error of a row function on the compressed rows of a task.
* `exists_row_step`: the induction step, for the loss of precision per rank large enough.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression
  Matrix.FourthRootHierarchyParams.NormalizedRow NormalizedMoments
open scoped BigOperators

variable (HP : FourthRootHierarchyParams 16 1 16 32 8)

/-- The true second signal of a task. -/
@[expose] noncomputable def secondTrue {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} (B : HierarchyBase HP) (τ : RowTask P HP) :
    Matrix (ZMod P) (ZMod P) ℝ :=
  open Classical in
  conditionalTableMean (τ.frame.X (copyBase P HP)) (τ.frame.Y (copyBase P HP) τ.frame.t)
    (prepTrue B τ)

/-- The preparations are bounded by one, and vanish at light entries. -/
private theorem prepTrue_mem {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (B : HierarchyBase HP) (τ : RowTask P HP) (σ : Environment P 3) (x y : ZMod P) :
    prepTrue B τ σ x y ∈ Set.Icc 0 1 ∧
      (τ.matrix B x y / rate τ.frame.a ≤ HP.θ / 2 → prepTrue B τ σ x y = 0) := by
  have hprep : prepTruth τ.frame (copyBase P HP) HP.K (polynomialPrepCutoff4 HP.θ) HP.ρ
      (τ.matrix B) σ x y ∈ Set.Icc 0 1 ∧ (τ.matrix B x y / rate τ.frame.a ≤ HP.θ / 2 →
        prepTruth τ.frame (copyBase P HP) HP.K (polynomialPrepCutoff4 HP.θ) HP.ρ
          (τ.matrix B) σ x y = 0) := by
    refine ⟨⟨mul_nonneg (polynomialPrepCutoff4_nonneg _ _) (HP.ρ_nonneg _),
      (mul_le_of_le_one_left (HP.ρ_nonneg _) (polynomialPrepCutoff4_le_one _ _)).trans
        (HP.ρ_le_one _)⟩,
      fun h => ?_⟩
    rw [prepTruth, atomPrep, polynomialPrepCutoff4_eq_zero HP.θ_pos h, zero_mul]
  have hnarrow : narrowPrep τ.frame (copyBase P HP) HP.K (colCap HP) (polynomialAuxCutoff4 HP.θ)
      HP.incomingCutoff (polynomialPrepCutoff4 HP.θ) HP.ρ (τ.matrix B) σ x y ∈ Set.Icc 0 1 ∧
      (τ.matrix B x y / rate τ.frame.a ≤ HP.θ / 2 → narrowPrep τ.frame (copyBase P HP) HP.K
        (colCap HP) (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff (polynomialPrepCutoff4 HP.θ)
          HP.ρ (τ.matrix B) σ x y = 0) := by
    classical
    let gate := columnGate (τ.frame.X (copyBase P HP)) HP.incomingCutoff (colCap HP)
      (auxTruth τ.frame (copyBase P HP) HP.K (polynomialAuxCutoff4 HP.θ) (τ.matrix B)) σ y
    let prep := prepTruth τ.frame (copyBase P HP) HP.K (polynomialPrepCutoff4 HP.θ) HP.ρ
      (τ.matrix B) σ x y
    change prep * gate ∈ Set.Icc 0 1 ∧
      (τ.matrix B x y / rate τ.frame.a ≤ HP.θ / 2 → prep * gate = 0)
    refine ⟨⟨mul_nonneg hprep.1.1 (incoming_mem _).1,
      (mul_le_of_le_one_left (incoming_mem _).1 hprep.1.2).trans (incoming_mem _).2⟩, fun h => ?_⟩
    exact (congrArg (· * gate) (hprep.2 h)).trans (zero_mul gate)
  obtain ⟨F, l, κ, b⟩ := τ
  cases κ <;> cases b <;> first
    | exact hprep
    | exact hnarrow
    | exact ⟨⟨le_rfl, zero_le_one⟩, fun _ => rfl⟩

open Classical in
/-- **The error of a row function** on the compressed rows of a task. -/
theorem exists_taskTable_error {e g η₀ T R₀ L ζ scale η : ℝ} (hs : 0 < scale)
    (hmargin : scale ≤ η₀) (hsmall : |ζ| ≤ scale / 2) (hcapscale : scale ≤ T / 10000)
    (hη : 0 < η) (hηs : η ≤ scale) (hη1 : η ≤ 1) (hηθ : η ≤ 4096 * (HP.θ / 2)) (pad : ℕ)
    (hd : 2 * entryCap HP ≤ 16 ^ pad) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {H : ℝ → ℝ → ℝ → ℝ}, RowFunction H e g η₀ T R₀ L →
      ∀ {P : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {e₀ : ZMod P → ℝ} {Hz : Horizon P}
        {p : EstimatorParams} {Cb : ℝ} {M : ℕ} {E : ℕ → Estimates P HP} {τ : RowTask P HP},
        StepHyp pad ζ η p B e₀ Hz Cb M E → τ.Ready p B Hz M →
        rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
          (τ.frame.Y (copyBase P HP) τ.frame.a)
          (trueRowTable τ.frame (copyBase P HP) HP.K p.ζ H (τ.matrix B) (secondTrue B τ))
          (taskTable p B E M τ H) ≤ C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 := by
  obtain ⟨c, hc, hpaid⟩ := exists_linePaid HP pad hd
  set c' : ℝ := max c (4 ^ pad)
  have hc' : 0 ≤ c' := le_max_of_le_left hc
  obtain ⟨C, hC, hstep⟩ := rowTable_rootDistPow_le (e := e) (g := g) (R₀ := R₀) (L := L)
    (K := HP.K) (rank_pos HP) hs hmargin hsmall hcapscale (Mass := HP.k)
    (Nat.cast_nonneg _) hη hηs hη1 hηθ (scaleCount HP) (K₀ := domConst HP) (C₁ := lineCap HP)
    (zero_le_one.trans (le_max_left _ _)) lineCap_nonneg
  refine ⟨C * c' ^ 4, by positivity, ?_⟩
  intro H hH P _ B e₀ Hz p Cb M E τ hyp hready
  obtain rfl := hyp.ζ_eq
  obtain rfl := hyp.η_eq
  have hpad := hyp.pad_eq
  have hg := hready.geo
  have hCb0 := hyp.nonneg
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hpay0 : 0 ≤ payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u := payUnit_nonneg hCb0
  obtain ⟨hm0, hm1, hm2⟩ := matrix_bounds (B := B) hg.fits hg.valid
  have hline := hpaid hyp hready
  have hcap1 : (1 : ℝ) ≤ lineCap HP := one_le_tableCap.trans tableCap_le_lineCap
  -- the errors of the lines
  let er (ix : LineIx (Fin (HP.m + 1))) (m : ℕ) : ℝ :=
    if h : ix ∈ lineSet p.roof p.pad τ then (hline ix h).choose m else 0
  have her (ix) (h : ix ∈ lineSet p.roof p.pad τ) : er ix = (hline ix h).choose := by
    funext m
    simp only [er, h, ↓reduceDIte]
  -- the preparation
  have hprep : ∃ e' : ℕ → ℝ, (∀ m, Admits M 0 m → 0 ≤ e' m ∧
      rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
        (τ.frame.Y (copyBase P HP) τ.frame.a) (prepTrue B τ) (prepEst E τ m) ≤ e' m ^ 4) ∧
      Pays M 0 (c' * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u) e' := by
    by_cases hp : τ.kind.isScore = true ∨ τ.prep = true
    · have hzero (m : ℕ) : prepTrue B τ = 0 ∧ prepEst E τ m = 0 := by
        obtain ⟨F, l, κ, b⟩ := τ
        rcases hp with hp | hp
        · cases κ <;> simp [RowKind.isScore] at hp
          exact ⟨rfl, rfl⟩
        · subst hp
          cases κ <;> exact ⟨rfl, rfl⟩
      refine ⟨fun _ => 0, fun m _ => ⟨le_rfl, ?_⟩, fun m _ => ?_⟩
      · rw [(hzero m).1, (hzero m).2, rootDistPow_self (by decide)]
        positivity
      · rw [mul_zero]
        exact mul_nonneg (mul_nonneg hc' hpay0) (by positivity)
    · rw [not_or] at hp
      have hb : τ.prep = false := by simpa using hp.2
      have htrue : prepTrue B τ = τ.preparation.truth B ∧
          ∀ m, prepEst E τ m = (E m).row τ.preparation := by
        obtain ⟨F, l, κ, b⟩ := τ
        subst hb
        cases κ <;> first
          | exact ⟨rfl, fun _ => rfl⟩
          | exact (hp.1 rfl).elim
      have hpay := pays_child (A := p.A) (M := M) (a := τ.frame.a) (k := τ.frame.a) (pad := p.pad)
        hCb0 (rank_preparation τ hb).le (le_refl τ.frame.u) (Nat.le_add_right τ.frame.a _)
      have hoff : lineOffset τ.frame.a τ.frame.a = 0 := by simp [lineOffset]
      rw [hoff] at hpay
      refine ⟨_, fun m hm => ?_, hpay.mono (mul_le_mul_of_nonneg_right
        (by rw [hpad]; exact le_max_right _ _) hpay0)⟩
      have hal := allowance_pos p.A m τ.preparation.rank τ.frame.a τ.frame.u
      rw [sub_self, Real.rpow_zero, one_mul, htrue.1, htrue.2]
      exact ⟨by positivity, (hyp.trusted m (hm.lt hyp.pos)).row τ.preparation
        (ready_preparation hready hm.le)⟩
  obtain ⟨e', he', hpay'⟩ := hprep
  have hprepmem (σ x y) : prepTrue B τ σ x y ∈ Set.Icc 0 (lineCap HP) :=
    ⟨(prepTrue_mem B τ σ x y).1.1, (prepTrue_mem B τ σ x y).1.2.trans hcap1⟩
  have hestmem (m σ x y) : prepEst E τ m σ x y ∈ Set.Icc 0 (lineCap HP) := by
    have hrow := ((hyp.shaped m).row τ.preparation).mem σ x y
    have hz : (0 : ℝ) ∈ Set.Icc 0 (lineCap HP) := ⟨le_rfl, lineCap_nonneg⟩
    have hr : (E m).row τ.preparation σ x y ∈ Set.Icc 0 (lineCap HP) :=
      ⟨hrow.1, hrow.2.trans tableCap_le_lineCap⟩
    clear * - hz hr
    obtain ⟨F, l, κ, b⟩ := τ
    cases κ <;> cases b <;> first
      | exact hr
      | exact hz
  have hest0 (σ x y) : prepEst E τ 0 σ x y = 0 := by
    have hr : (E 0).row τ.preparation σ x y = 0 := by rw [hyp.row_zero]; rfl
    clear * - hr
    obtain ⟨F, l, κ, b⟩ := τ
    cases κ <;> cases b <;> first
      | exact hr
      | rfl
  have h := hstep hH P 3 τ.frame (copyBase P HP) hg.base_ne Hz (hg.a_le.trans hg.roof_le)
    (τ.matrix B) hm0 hm1 P (c' * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u) hP
    (mul_nonneg hc' hpay0) p.walk M hyp.walk
    (lineSet p.roof p.pad τ) (lineOf B p.roof E τ) (prepTrue B τ) (prepEst E τ) er e'
    (card_offset_le E _ _) (fun ix _ => line_sign E ix)
    (fun ix _ σ x y => line_truth_mem hg E ix σ x y)
    (fun ix _ m σ x y => line_est_mem hg (hyp.shaped m) ix σ x y)
    (fun ix _ σ x y => line_est_zero hyp.row_zero ix σ x y)
    (sum_account hg E (by rw [hpad]; exact hd))
    (fun ix hix x y => abs_account_le hg (by rw [hpad]; exact hd) E hix x y)
    (fun ix hix m hm => by
      rw [her ix hix]
      exact (hline ix hix).choose_spec.1 m hm)
    (fun ix hix => by
      rw [her ix hix]
      exact (hline ix hix).choose_spec.2.mono
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hpay0))
    hprepmem hestmem hest0 he' hpay'
    (fun x y => ⟨expect_nonneg fun σ _ => (prepTrue_mem B τ σ x y).1.1,
      expect_le (pair_nonempty τ.frame (copyBase P HP) _ x y)
        fun σ _ => (prepTrue_mem B τ σ x y).1.2⟩)
    (fun x y hxy => expect_eq_zero fun σ _ => (prepTrue_mem B τ σ x y).2 hxy)
  refine (le_of_eq ?_).trans (h.trans_eq ?_)
  · rfl
  · ring

/-- A padding for the bins of a stage. -/
private theorem exists_pad : ∃ pad : ℕ, 2 * entryCap HP ≤ 16 ^ pad := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * entryCap HP) (by norm_num : (1 : ℝ) < 16)
  exact ⟨n, hn.le⟩

open Classical in
/-- **The errors before the gate and of the auxiliary scores**, for all kinds, with one constant. -/
private theorem exists_all_errors : ∃ (pad : ℕ) (ζ η C : ℝ), 0 < ζ ∧
    2 * entryCap HP ≤ 16 ^ pad ∧ 0 ≤ C ∧
    ∀ {P : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {e₀ : ZMod P → ℝ} {Hz : Horizon P}
      {p : EstimatorParams} {Cb : ℝ} {M : ℕ} {E : ℕ → Estimates P HP} {τ : RowTask P HP},
      StepHyp pad ζ η p B e₀ Hz Cb M E → τ.Ready p B Hz M →
      rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
        (τ.frame.Y (copyBase P HP) τ.frame.a)
        (trueRowTable τ.frame (copyBase P HP) HP.K p.ζ (taskFn p τ) (τ.matrix B) (secondTrue B τ))
        (taskTable p B E M τ (taskFn p τ)) ≤
          C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 ∧
      rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
        (τ.frame.Y (copyBase P HP) τ.frame.a)
        (trueRowTable τ.frame (copyBase P HP) HP.K p.ζ (fun x _ q => polynomialAuxCutoff4 HP.θ x q)
          (τ.matrix B) (secondTrue B τ))
        (taskTable p B E M τ fun x _ q => polynomialAuxCutoff4 HP.θ x q) ≤
          C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 := by
  obtain ⟨pad, hd⟩ := exists_pad HP
  have hθ := HP.θ_pos
  have hη := HP.η_pos
  have hcap0 : 0 < HP.toHierarchyParams.atomCap := cap_pos HP
  set scale : ℝ := min (min HP.η (HP.θ / 100))
    (min (HP.θ / 10000) (min (1 / 10000) (HP.toHierarchyParams.atomCap / 10000)))
  have hs : 0 < scale := by positivity
  have hs₁ : scale ≤ HP.η := (min_le_left _ _).trans (min_le_left _ _)
  have hs₂ : scale ≤ HP.θ / 100 := (min_le_left _ _).trans (min_le_right _ _)
  have hs₃ : scale ≤ HP.θ / 10000 := (min_le_right _ _).trans (min_le_left _ _)
  have hs₄ : scale ≤ 1 / 10000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs₅ : scale ≤ HP.toHierarchyParams.atomCap / 10000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs₆ : scale ≤ max (entryCap HP) 16 / 10000 := hs₄.trans (by
    have : (16 : ℝ) ≤ max (entryCap HP) 16 := le_max_right _ _
    linarith)
  set ζ : ℝ := scale / 2
  have hζ : 0 < ζ := by positivity
  have hζs : |ζ| ≤ scale / 2 := by rw [abs_of_pos hζ]
  set η : ℝ := min scale (min 1 (2048 * HP.θ))
  have hη0 : 0 < η := by positivity
  have hηs : η ≤ scale := min_le_left _ _
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hηθ : η ≤ 4096 * (HP.θ / 2) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
  obtain ⟨L₁, hL₁⟩ := exists_prep_rowFunction HP
  obtain ⟨L₂, hL₂⟩ := exists_score_rowFunction HP
  obtain ⟨L₃, hL₃⟩ := exists_rowFunction HP hζ
  obtain ⟨L₄, hL₄, hL₅⟩ := exists_bin_rowFunction HP hζ pad
  obtain ⟨L₆, hL₆⟩ := exists_aux_rowFunction HP
  obtain ⟨C₁, hC₁, h₁⟩ := exists_taskTable_error HP (e := HP.θ / 2) (g := HP.η₂) (R₀ := 2)
    (L := L₁) hs hs₁ hζs hs₃ hη0 hηs hη1 hηθ pad hd
  obtain ⟨C₂, hC₂, h₂⟩ := exists_taskTable_error HP (e := HP.δ₀) (g := HP.η₂) (R₀ := 2)
    (L := L₂) hs hs₁ hζs hs₃ hη0 hηs hη1 hηθ pad hd
  obtain ⟨C₃, hC₃, h₃⟩ := exists_taskTable_error HP (e := HP.θ) (g := HP.η₂)
    (R₀ := 2 * HP.Q HP.toHierarchyParams.atomCap ^ (4⁻¹ : ℝ)) (L := L₃) hs hs₁ hζs hs₅ hη0 hηs hη1
    hηθ pad hd
  obtain ⟨C₄, hC₄, h₄⟩ := exists_taskTable_error HP (e := 1 / 2) (g := HP.η₂)
    (R₀ := 2 * (1 + max (entryCap HP) 16)) (L := L₄) hs hs₁ hζs hs₆ hη0 hηs hη1 hηθ pad hd
  obtain ⟨C₅, hC₅, h₅⟩ := exists_taskTable_error HP (e := HP.θ / 8) (g := HP.θ / 50) (R₀ := 1)
    (L := L₆) hs hs₂ hζs hs₃ hη0 hηs hη1 hηθ pad hd
  refine ⟨pad, ζ, η, C₁ + C₂ + C₃ + C₄ + C₅, hζ, hd, by positivity, ?_⟩
  intro P _ B e₀ Hz p Cb M E τ hyp hready
  have hpζ := hyp.ζ_eq
  have hu4 : 0 ≤ payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 := by positivity
  have hle {C : ℝ} {x : ℝ} (hx : x ≤ C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4)
      (hC : C ≤ C₁ + C₂ + C₃ + C₄ + C₅) :
      x ≤ (C₁ + C₂ + C₃ + C₄ + C₅) *
        payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 :=
    hx.trans (mul_le_mul_of_nonneg_right hC hu4)
  refine ⟨?_, hle (h₅ hL₆ hyp hready) (by linarith)⟩
  have hprep : taskFn p τ = (fun x _ q => polynomialPrepCutoff4 HP.θ x * HP.ρ q) →
      rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
        (τ.frame.Y (copyBase P HP) τ.frame.a)
        (trueRowTable τ.frame (copyBase P HP) HP.K p.ζ (taskFn p τ) (τ.matrix B) (secondTrue B τ))
        (taskTable p B E M τ (taskFn p τ)) ≤
          (C₁ + C₂ + C₃ + C₄ + C₅) * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 := by
    intro heq
    rw [heq]
    exact hle (h₁ hL₁ hyp hready) (by linarith)
  rcases hk : τ.kind with _ | j | i | i | i <;> rcases hb : τ.prep with _ | _
  · have heq : taskFn p τ = entryOutput HP (binFn HP τ.frame.a fun _ => 1) ζ := by
      simp only [taskFn, hk, hb, RowTask.entryFn, hpζ]
    rw [heq]
    exact hle (h₄ (hL₅ τ.frame.a) hyp hready) (by linarith)
  · exact hprep (by simp only [taskFn, hk, hb])
  · have heq : taskFn p τ = entryOutput HP (binFn HP τ.frame.a (copyRoute HP τ.stage j)) ζ := by
      simp only [taskFn, hk, hb, RowTask.entryFn, hpζ]
    rw [heq]
    have hl : τ.stage ≤ τ.frame.a + pad := by
      have := hready.pad (by rw [hk]; rfl)
      rwa [hyp.pad_eq] at this
    exact hle (h₄ (hL₄ τ.stage τ.frame.a j hl) hyp hready) (by linarith)
  · exact hprep (by simp only [taskFn, hk, hb])
  · have heq : taskFn p τ = entryOutput HP HP.toHierarchyParams.atomCutoff ζ := by
      simp only [taskFn, hk, hb, RowTask.entryFn, hpζ]
    rw [heq]
    exact hle (h₃ hL₃ hyp hready) (by linarith)
  · exact hprep (by simp only [taskFn, hk, hb])
  · have heq : taskFn p τ = entryOutput HP HP.toHierarchyParams.atomCutoff ζ := by
      simp only [taskFn, hk, hb, RowTask.entryFn, hpζ]
    rw [heq]
    exact hle (h₃ hL₃ hyp hready) (by linarith)
  · exact hprep (by simp only [taskFn, hk, hb])
  all_goals
    have heq : taskFn p τ = fun x _ q => HP.ϕ x * HP.ρ q := by
      simp only [taskFn, hk, hb]
    rw [heq]
    exact hle (h₂ hL₂ hyp hready) (by linarith)

open Classical in
/-- The multiplier of a narrow task, from the detectors at a budget just below. -/
private theorem mult_error {Lγ : NNReal} (hγ : LipschitzWith Lγ fun t => HP.γ t ^ (4⁻¹ : ℝ))
    {pad : ℕ} {ζ η : ℝ} {P : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {e₀ : ZMod P → ℝ}
    {Hz : Horizon P} {p : EstimatorParams} {Cb : ℝ} {M : ℕ} {E : ℕ → Estimates P HP}
    {τ : RowTask P HP} (hyp : StepHyp pad ζ η p B e₀ Hz Cb M E) (hready : τ.Ready p B Hz M)
    (hn : τ.detectors.isSome = true) :
    rate τ.frame.a / rate τ.frame.u * vertexNormPow 4 P (rate τ.frame.a)
      (τ.frame.Y (copyBase P HP) τ.frame.a) (fun σ y =>
        trueMult B τ y ^ (4⁻¹ : ℝ) - taskMult E M τ σ y ^ (4⁻¹ : ℝ)) ≤
      (Lγ * (2 * HP.k) * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u) ^ 4 := by
  have hM := hyp.pos
  have hCb0 := hyp.nonneg
  have hLγ : (0 : ℝ) ≤ Lγ := Lγ.coe_nonneg
  have hpay0 : 0 ≤ payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u := payUnit_nonneg hCb0
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hg := hready.geo
  have ha := hg.narrow hn
  obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.1 hn
  rcases hb : τ.prep with _ | _
  · have htrue : trueMult B τ = fun y => HP.γ (B.detMax P τ.stage n y) := by
      funext y
      simp only [trueMult, hn', hb]
    have hest : taskMult E M τ = fun σ y => HP.γ (maxVec (fun i => (E (M - 1)).vec
        (terminalDetector τ.frame τ.stage i)) n σ y) := by
      funext σ y
      simp only [taskMult, hn', hb]
    let ev (i : ℕ) : ℝ := Cb * allowance p.A (M - 1)
      ((terminalDetector τ.frame τ.stage i).rank HP.k) τ.stage τ.stage
    have hev (i : ℕ) : 0 ≤ ev i := mul_nonneg hCb0 (allowance_pos _ _ _ _ _).le
    have hvec (i : ℕ) (hi : i < n) : vertexNormPow 4 P (rate τ.stage)
        (retainedMask τ.frame.terminal (side P τ.stage) (copyBase P HP) τ.frame.st)
        (fun σ y => B.detVec P τ.stage i y - (E (M - 1)).vec
          (terminalDetector τ.frame τ.stage i) σ y) ≤ ev i ^ 4 := by
      have hrk := rank_multiplier τ hn' hi hg.valid hb
      exact (hyp.trusted (M - 1) (by omega)).vec (terminalDetector τ.frame τ.stage i)
        (ready_detector (p := p) (B := B) (Hz := Hz) (l := τ.stage) (u := τ.frame.u) (M := M)
          (m := M - 1) hg.base_ne hg.roof_le hg.fits hg.stage_le_u hready.u_le (Nat.sub_le _ _)
          hrk.1)
    have hmax := vertexNormPow_max_le (B := B) (P := P) (N := P) (u := rate τ.stage)
      (X := retainedMask τ.frame.terminal (side P τ.stage) (copyBase P HP) τ.frame.st)
      (mul_nonneg hP.le (rate_pos τ.stage).le) hLγ (l := τ.stage) (n := n)
      (v := fun i => (E (M - 1)).vec (terminalDetector τ.frame τ.stage i))
      (w := fun σ y => HP.γ (B.detMax P τ.stage n y) ^ (4⁻¹ : ℝ) - HP.γ (maxVec (fun i =>
        (E (M - 1)).vec (terminalDetector τ.frame τ.stage i)) n σ y) ^ (4⁻¹ : ℝ))
      (fun σ y => by simpa only [Real.dist_eq] using hγ.dist_le_mul _ _)
      (fun i _ => hev i) hvec
    have hnk : n ≤ HP.k := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · omega
      · have := (rank_multiplier τ hn' (Nat.sub_lt h0 one_pos) hg.valid hb).1
        omega
    rw [htrue, hest, ha, rate_div_eq_pow]
    refine (mul_le_mul_of_nonneg_left hmax (by positivity)).trans ?_
    rw [← mul_pow]
    have hsum0 : 0 ≤ ∑ i ∈ range n, ev i := sum_nonneg fun i _ => hev i
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    have hone (i : ℕ) (hi : i ∈ range n) :
        (2 : ℝ) ^ ((τ.frame.u : ℝ) - τ.stage) * ev i ≤
          2 * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u := by
      have hrk := (rank_multiplier τ hn' (mem_range.1 hi) hg.valid hb).2
      have hal := allowance_le (A := p.A) (M := M) (a := τ.frame.a) (pad := 0) hrk hg.stage_le_u
        (by rw [ha]; omega : τ.stage ≤ τ.frame.a + 0) (M - 1) (by omega)
      rw [pow_zero, one_mul] at hal
      calc _ = Cb * ((2 : ℝ) ^ ((τ.frame.u : ℝ) - τ.stage) * allowance p.A (M - 1)
            ((terminalDetector τ.frame τ.stage i).rank HP.k) τ.stage τ.stage) := by
            dsimp only [ev]; ring
        _ ≤ Cb * (2 * (((2 : ℝ) ^ p.A)⁻¹ * allowance p.A M τ.rank τ.frame.a τ.frame.u)) :=
            mul_le_mul_of_nonneg_left hal hCb0
        _ = _ := by unfold payUnit; ring
    calc _ = Lγ * ∑ i ∈ range n, (2 : ℝ) ^ ((τ.frame.u : ℝ) - τ.stage) * ev i := by
          rw [mul_sum, mul_sum, mul_sum]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ Lγ * ∑ _i ∈ range n, 2 * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u :=
          mul_le_mul_of_nonneg_left (sum_le_sum hone) hLγ
      _ = Lγ * (2 * n) * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := by
          have : (n : ℝ) ≤ HP.k := by exact_mod_cast hnk
          rw [← ha]
          gcongr
  · have htrue (y : ZMod P) : trueMult B τ y = 1 := by simp only [trueMult, hn', hb]
    have hest (σ) (y : ZMod P) : taskMult E M τ σ y = 1 := by simp only [taskMult, hn', hb]
    simp only [htrue, hest, sub_self, vertexNormPow, abs_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
      expect_const_zero, mul_zero]
    positivity

open Classical in
/-- **The induction step for tables.** -/
theorem exists_row_step : ∃ (pad : ℕ) (ζ η C : ℝ), 0 < ζ ∧ 2 * entryCap HP ≤ 16 ^ pad ∧ 0 ≤ C ∧
    ∀ {P : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {e₀ : ZMod P → ℝ} {Hz : Horizon P}
      {p : EstimatorParams} {Cb : ℝ} {M : ℕ} {E : ℕ → Estimates P HP} {τ : RowTask P HP},
      StepHyp pad ζ η p B e₀ Hz Cb M E → HP.K * tableCap HP * 16 ≤ Cb ^ 4 →
      C ≤ ((2 : ℝ) ^ p.A) ^ 4 → τ.Ready p B Hz M →
      rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
        (τ.frame.Y (copyBase P HP) τ.frame.a) (τ.truth B) (rowEst p B E M τ) ≤
          (Cb * allowance p.A M τ.rank τ.frame.a τ.frame.u) ^ 4 := by
  obtain ⟨pad, ζ, η, C, hζ, hd, hC, herr⟩ := exists_all_errors HP
  obtain ⟨⟨Lγ, hγ⟩, -⟩ := HP.cutoff_roots HP.γ (by simp)
  obtain ⟨Li, hi⟩ := HP.incomingCutoff_root
  have hcap : (0 : ℝ) ≤ tableCap HP := zero_le_one.trans one_le_tableCap
  have hKc : (0 : ℝ) ≤ colCap HP := Nat.cast_nonneg _
  set D : ℝ := 8 * (C + 16 * tableCap HP * colCap HP * (256 * Li ^ 4 * C +
    (Lγ * (2 * HP.k)) ^ 4))
  have hD : C ≤ D := by
    have : 0 ≤ 16 * tableCap HP * colCap HP * (256 * Li ^ 4 * C + (Lγ * (2 * HP.k)) ^ 4) := by
      positivity
    dsimp only [D]
    linarith
  refine ⟨pad, ζ, η, D, hζ, hd, hC.trans hD, ?_⟩
  intro P _ B e₀ Hz p Cb M E τ hyp hCb4 hA hready
  have hg := hready.geo
  have hCb0 := hyp.nonneg
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hNu : (0 : ℝ) ≤ P * rate τ.frame.u := mul_nonneg hP.le (rate_pos _).le
  have hal := allowance_pos p.A M τ.rank τ.frame.a τ.frame.u
  have hpζ0 : 0 < p.ζ := hyp.ζ_eq ▸ hζ
  by_cases hopen : Open p.A M τ.rank τ.frame.a τ.frame.u
  swap
  · -- a closed task
    have hest : rowEst p B E M τ = 0 := by
      funext σ x y
      rw [rowEst, ite_eq_right hopen]
      rfl
    rw [hest]
    exact row_closed_le hCb0 hCb4 hready hopen
  -- the final payment
  have hfinal {x : ℝ} (hx : x ≤ D * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4) :
      x ≤ (Cb * allowance p.A M τ.rank τ.frame.a τ.frame.u) ^ 4 := by
    refine hx.trans ?_
    have h2 : (0 : ℝ) < ((2 : ℝ) ^ p.A) ^ 4 := by positivity
    calc D * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 = D / ((2 : ℝ) ^ p.A) ^ 4 *
          (Cb * allowance p.A M τ.rank τ.frame.a τ.frame.u) ^ 4 := by
          unfold payUnit
          field_simp
      _ ≤ 1 * (Cb * allowance p.A M τ.rank τ.frame.a τ.frame.u) ^ 4 :=
          mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hA h2.le) (by positivity)
      _ = _ := one_mul _
  obtain ⟨hpre, haux⟩ := herr hyp hready
  -- the usage mask
  have hmask : rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
      (τ.frame.Y (copyBase P HP) τ.frame.a) (preTruth p B τ) (preTable p B E M τ) ≤
        C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 := by
    refine le_trans ?_ hpre
    refine (rowNormPow_le_mul (c := 1) hNu fun σ x y _ _ => ?_).trans_eq (one_mul _)
    rw [one_mul]
    unfold preTruth preTable
    split_ifs
    · rw [sub_self, abs_zero, zero_pow four_ne_zero]
      exact pow_nonneg (abs_nonneg _) 4
    · exact le_rfl
  have hest (σ x y) : rowEst p B E M τ σ x y = preTable p B E M τ σ x y *
      if τ.detectors.isSome then taskGate p B E M τ σ y * taskMult E M τ σ y else 1 := by
    rw [rowEst, ite_eq_left hopen]
  by_cases hn : τ.detectors.isSome = true
  swap
  · refine hfinal (le_trans (le_of_eq ?_) (hmask.trans (mul_le_mul_of_nonneg_right hD
      (by positivity))))
    unfold rootDistPow
    congr 1
    funext σ x y
    rw [truth_eq p B τ hpζ0.ne', hest]
    simp only [hn, Bool.false_eq_true, ↓reduceIte, mul_one]
  -- a narrow task
  obtain ⟨e, T, R₀, L, hH, hR⟩ := exists_taskFn_rowFunction p hpζ0 τ
  have hpre0 (σ x y) : 0 ≤ preTruth p B τ σ x y := by
    unfold preTruth
    split_ifs
    · exact le_rfl
    · exact hH.nonneg _ _ _
  have hpre' (σ x y) : preTable p B E M τ σ x y ∈ Set.Icc 0 (tableCap HP) := by
    unfold preTable
    split_ifs
    · exact ⟨le_rfl, hcap⟩
    · obtain ⟨h₁, h₂⟩ := rowFunction_mem hH
        ((rowState τ.frame (copyBase P HP) p.walk HP.K p.η p.ζ (lineSet p.roof p.pad τ)
          (lineOf B p.roof E τ) (prepEst E τ) M σ x).row y 0)
        ((rowState τ.frame (copyBase P HP) p.walk HP.K p.η p.ζ (lineSet p.roof p.pad τ)
          (lineOf B p.roof E τ) (prepEst E τ) M σ x).row y 1)
        (firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K
          (rowState τ.frame (copyBase P HP) p.walk HP.K p.η p.ζ (lineSet p.roof p.pad τ)
            (lineOf B p.roof E τ) (prepEst E τ) M σ x).defaultValue
          (rowState τ.frame (copyBase P HP) p.walk HP.K p.η p.ζ (lineSet p.roof p.pad τ)
            (lineOf B p.roof E τ) (prepEst E τ) M σ x).row)
      exact ⟨h₁, h₂.trans hR⟩
  have hauxmem (x q : ℝ) : polynomialAuxCutoff4 HP.θ x q ∈ Set.Icc 0 1 :=
    ⟨polynomialAuxCutoff4_nonneg _ _ _, polynomialAuxCutoff4_le_one _ _ _⟩
  have haux' : rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
      (τ.frame.Y (copyBase P HP) τ.frame.a)
      (auxTruth τ.frame (copyBase P HP) HP.K (polynomialAuxCutoff4 HP.θ) (τ.matrix B))
      (taskTable p B E M τ fun x _ q => polynomialAuxCutoff4 HP.θ x q) ≤
        C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 := by
    refine (le_of_eq ?_).trans haux
    unfold rootDistPow
    congr 1
    funext σ x y
    have hr := firstRank_target τ.frame (copyBase P HP) HP.K (τ.matrix B) (secondTrue B τ) p.ζ σ x
    simp only [auxTruth, auxScore, trueRowTable, hr, rankOf]
  have hf := rate_pos τ.frame.a
  have hu := rate_pos τ.frame.u
  have hnar := rootDistPow_narrow_le (N := P) (u := rate τ.frame.u) (f := rate τ.frame.a)
    (X := τ.frame.X (copyBase P HP)) (Y := τ.frame.Y (copyBase P HP) τ.frame.a) hP hu hf
    (k := colCap HP) colCap_pos Li.coe_nonneg (τ := HP.incomingCutoff) incoming_mem
    (fun a b => by simpa only [Real.dist_eq] using hi.dist_le_mul a b)
    (A := preTruth p B τ) (A' := preTable p B E M τ) (C := tableCap HP)
    (I := auxTruth τ.frame (copyBase P HP) HP.K (polynomialAuxCutoff4 HP.θ) (τ.matrix B))
    (I' := taskTable p B E M τ fun x _ q => polynomialAuxCutoff4 HP.θ x q)
    (g := fun _ => trueMult B τ) (g' := taskMult E M τ) hpre0 hpre' (fun σ x y => hauxmem _ _)
    (fun σ x y => hauxmem _ _) (fun _ => trueMult_mem B τ) (taskMult_mem E M τ)
    (fun σ y _ => ?_) (fun σ y _ => ?_)
  rotate_left
  · have h := (shape_truth B τ).col σ y hn
    refine le_trans (le_of_eq ?_) h
    congr 1
    refine filter_congr fun x _ => ?_
    rw [truth_eq p B τ hpζ0.ne']
    simp only [hn, ↓reduceIte]
    rfl
  · have h := (shape_rowEst p hpζ0 B E M τ).col σ y hn
    refine le_trans (le_of_eq ?_) h
    congr 1
    refine filter_congr fun x _ => ?_
    rw [hest]
    simp only [hn, ↓reduceIte]
    rfl
  refine hfinal (le_trans (le_of_eq ?_) (hnar.trans ?_))
  · unfold rootDistPow
    congr 1
    funext σ x y
    rw [truth_eq p B τ hpζ0.ne', hest]
    simp only [hn, ↓reduceIte]
    rfl
  · have hmult := mult_error HP hγ hyp hready hn
    have hpay0 : 0 ≤ payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u := payUnit_nonneg hCb0
    rw [mul_pow] at hmult
    calc _ ≤ 8 * (C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 +
          16 * tableCap HP * colCap HP *
          (256 * Li ^ 4 * (C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4) +
            (Lγ * (2 * HP.k)) ^ 4 * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4)) :=
          mul_le_mul_of_nonneg_left (add_le_add hmask (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left haux' (by positivity)) hmult) (by positivity)))
            (by norm_num)
      _ = _ := by dsimp only [D]; ring

end Matrix.HierarchyParams.H4RankEnvironment
