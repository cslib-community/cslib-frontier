/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Estimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The shape of the tables

Every table of a task is bounded and sparse, whatever its raw row is: a row has few nonzero entries,
a column of a narrow table has few nonzero entries, and a main table vanishes off its usage mask.

## Main definitions

* `Shape`: the bounds of a table of a task.

## Main results

* `shape_truth`: the true table has the shape.
* `shape_rowEst`: the estimate has the shape.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression
  Matrix.FourthRootHierarchyParams.NormalizedRow NormalizedMoments
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}

/-! ### General rows -/

/-- A row function has few nonzero values in a row. -/
private theorem card_rowFunction_lt {ι : Type*} {H : ℝ → ℝ → ℝ → ℝ} {e g η₀ T R₀ L : ℝ}
    (h : RowFunction H e g η₀ T R₀ L) (S : Finset ι) {K : ℕ} (hK : 0 < K) (a : State ι) :
    #{y ∈ S | H (a.row y 0) (a.row y 1) (firstRank S K a.defaultValue a.row) ≠ 0} < K := by
  by_contra hcon
  rw [not_lt] at hcon
  have he : 0 ≤ e := by linarith [h.flat_pos, h.flat_lt, h.margin]
  have hge : g ≤ e := by linarith [h.flat_pos, h.flat_lt, h.margin]
  have hcard : K ≤ #{y ∈ S | e < a.row y 0} := hcon.trans (card_le_card fun y hy => by
    obtain ⟨hyS, hy⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨hyS, not_le.1 fun hle => hy (h.entry_zero hle)⟩)
  have hrank : g ≤ firstRank S K a.defaultValue a.row :=
    hge.trans (((lt_kthLargest_iff hK he).2 hcard).le.trans (le_max_right _ _))
  obtain ⟨y, hy⟩ := card_pos.1 (hK.trans_le hcon)
  exact (mem_filter.1 hy).2 (h.gate_zero hrank)

/-- The values of a row function are bounded. -/
theorem rowFunction_mem {H : ℝ → ℝ → ℝ → ℝ} {e g η₀ T R₀ L : ℝ}
    (h : RowFunction H e g η₀ T R₀ L) (x v q : ℝ) : H x v q ∈ Set.Icc 0 (R₀ ^ 4) := by
  refine ⟨h.nonneg _ _ _, ?_⟩
  have h₁ := pow_le_pow_left₀ (Real.rpow_nonneg (h.nonneg x v q) _) (h.root_le x v q) 4
  have h₂ := Real.rpow_inv_natCast_pow (h.nonneg x v q) (n := 4) (by decide)
  norm_num at h₂ h₁ ⊢
  linarith

open Classical in
/-- A column with an open gate has few nonzero entries, if these have full scores. -/
private theorem card_columnGate_lt {Ω V : Type*} [Fintype V] {X : Ω → V → Prop} {τ : ℝ → ℝ}
    {k : ℕ} (hk : 0 < k) {g : ℝ} (hg : g ≤ 1) (hτ : ∀ r, g ≤ r → τ r = 0) {I A : Ω → V → V → ℝ}
    (w : Ω → V → ℝ) (σ : Ω) (y : V) (hI : ∀ x, A σ x y ≠ 0 → 1 ≤ I σ x y) :
    #{x ∈ ({x | X σ x} : Finset V) | A σ x y * (columnGate X τ k I σ y * w σ y) ≠ 0} < k := by
  by_contra hcon
  rw [not_lt] at hcon
  have hcard : k ≤ #{x ∈ ({x | X σ x} : Finset V) | 1 ≤ I σ x y} :=
    hcon.trans (card_le_card fun x hx => by
      obtain ⟨hxS, hx⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hxS, hI x (left_ne_zero_of_mul hx)⟩)
  have hrank : g ≤ kthLargest k ({x | X σ x} : Finset V) fun x => I σ x y :=
    hg.trans ((le_kthLargest_iff hk one_pos).2 hcard)
  obtain ⟨x, hx⟩ := card_pos.1 (hk.trans_le hcon)
  have hne := (mem_filter.1 hx).2
  rw [columnGate, hτ _ hrank] at hne
  simp at hne

/-! ### The row functions of the tasks -/

variable (HP) in
/-- A bound of all tables. -/
@[expose] noncomputable def tableCap : ℝ :=
  max ((2 * (1 + max (entryCap HP) 16)) ^ 4)
    (max ((2 * HP.Q HP.toHierarchyParams.atomCap ^ (4⁻¹ : ℝ)) ^ 4) 16)

theorem one_le_tableCap : 1 ≤ tableCap HP :=
  le_max_of_le_right (le_max_of_le_right (by norm_num))

omit [Fact P.Prime] in
/-- The entry functions of the kinds are row functions. -/
theorem exists_taskFn_rowFunction (p : EstimatorParams) (hζ : 0 < p.ζ) (τ : RowTask P HP) :
    ∃ e T R₀ L : ℝ, RowFunction (taskFn p τ) e HP.η₂ HP.η T R₀ L ∧ R₀ ^ 4 ≤ tableCap HP := by
  obtain ⟨L₁, hL₁⟩ := exists_prep_rowFunction HP
  obtain ⟨L₂, hL₂⟩ := exists_score_rowFunction HP
  obtain ⟨L₃, hL₃⟩ := exists_rowFunction HP hζ
  obtain ⟨L₄, hL₄, hL₅⟩ := exists_bin_rowFunction HP hζ τ.stage
  have hcap2 : (2 : ℝ) ^ 4 ≤ tableCap HP :=
    le_max_of_le_right (le_max_of_le_right (by norm_num))
  obtain ⟨F, l, κ, b⟩ := τ
  cases κ with
  | bin =>
    cases b with
    | true => exact ⟨_, _, _, _, hL₁, hcap2⟩
    | false => exact ⟨_, _, _, _, hL₅ F.a, le_max_left _ _⟩
  | copyBin j =>
    cases b with
    | true => exact ⟨_, _, _, _, hL₁, hcap2⟩
    | false => exact ⟨_, _, _, _, hL₄ l F.a j (Nat.le_add_left _ _), le_max_left _ _⟩
  | pilotCorr i =>
    cases b with
    | true => exact ⟨_, _, _, _, hL₁, hcap2⟩
    | false => exact ⟨_, _, _, _, hL₃, le_max_of_le_right (le_max_left _ _)⟩
  | corr i =>
    cases b with
    | true => exact ⟨_, _, _, _, hL₁, hcap2⟩
    | false => exact ⟨_, _, _, _, hL₃, le_max_of_le_right (le_max_left _ _)⟩
  | score i => exact ⟨_, _, _, _, hL₂, hcap2⟩

omit [Fact P.Prime] in
/-- A nonzero value of a narrow task has a full auxiliary score. -/
private theorem aux_of_taskFn_ne_zero (p : EstimatorParams) {τ : RowTask P HP}
    (hτ : τ.detectors.isSome = true) {x v q : ℝ} (h : taskFn p τ x v q ≠ 0) :
    polynomialAuxCutoff4 HP.θ x q = 1 := by
  obtain ⟨F, l, κ, b⟩ := τ
  have hprep (h : polynomialPrepCutoff4 HP.θ x * HP.ρ q ≠ 0) :
      polynomialAuxCutoff4 HP.θ x q = 1 :=
    HP.aux_full_on_prep_rho (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
  have hmain (h : entryOutput HP HP.toHierarchyParams.atomCutoff p.ζ x v q ≠ 0) :
      polynomialAuxCutoff4 HP.θ x q = 1 := by
    have h' : HP.toHierarchyParams.atomCutoff x * HP.ρ q ≠ 0 := fun h0 =>
      h (by rw [entryOutput, h0, zero_div])
    refine HP.aux_full_on_Q_rho (fun hQ => left_ne_zero_of_mul h' ?_) (right_ne_zero_of_mul h')
    exact HP.toHierarchyParams.atomCutoff_eq_zero_of_Q_eq_zero hQ
  cases κ <;> cases b <;> first
    | exact hprep h
    | exact hmain h
    | simp [RowTask.detectors] at hτ

/-! ### Truth -/

section Truth

variable (p : EstimatorParams) (B : HierarchyBase HP) (τ : RowTask P HP)

/-- The true preparation of a task, or zero if it has none. -/
@[expose] noncomputable def prepTrue : Environment P 3 → ZMod P → ZMod P → ℝ :=
  match τ.kind, τ.prep with
  | .score _, _ => 0
  | _, true => 0
  | _, false => τ.preparation.truth B

open Classical in
/-- The true table before the gate and the multiplier. -/
@[expose] noncomputable def preTruth (σ : Environment P 3) (x y : ZMod P) : ℝ :=
  if τ.masked = true ∧ ¬τ.frame.Y (copyBase P HP) τ.frame.t σ y then 0
  else trueRowTable τ.frame (copyBase P HP) HP.K p.ζ (taskFn p τ) (τ.matrix B)
    (conditionalTableMean (τ.frame.X (copyBase P HP)) (τ.frame.Y (copyBase P HP) τ.frame.t)
      (prepTrue B τ)) σ x y

open Classical in
/-- The true gate of the columns. -/
@[expose] noncomputable def trueGate (σ : Environment P 3) (y : ZMod P) : ℝ :=
  columnGate (τ.frame.X (copyBase P HP)) HP.incomingCutoff (colCap HP)
    (auxTruth τ.frame (copyBase P HP) HP.K (polynomialAuxCutoff4 HP.θ) (τ.matrix B)) σ y

/-- The true multiplier of the columns. -/
@[expose] noncomputable def trueMult (y : ZMod P) : ℝ :=
  match τ.detectors, τ.prep with
  | some n, false => HP.γ (B.detMax P τ.stage n y)
  | _, _ => 1

open Classical in
/-- A true table is a row table, with the gate and the multiplier of a narrow task. -/
theorem truth_eq (hζ : p.ζ ≠ 0) (σ : Environment P 3) (x y : ZMod P) : τ.truth B σ x y =
    preTruth p B τ σ x y *
      if τ.detectors.isSome then trueGate B τ σ y * trueMult B τ y else 1 := by
  obtain ⟨F, l, κ, b⟩ := τ
  have hprep (q : ZMod P → ZMod P → ℝ) (G : Matrix (ZMod P) (ZMod P) ℝ) (h : ℝ → ℝ) :
      trueRowTable F (copyBase P HP) HP.K p.ζ (fun x _ q => h x * HP.ρ q) G q σ x y =
        prepTruth F (copyBase P HP) HP.K h HP.ρ G σ x y :=
    congrFun (congrFun (congrFun (prepTruth_eq F (copyBase P HP) HP.K h HP.ρ p.ζ G q).symm σ) x) y
  have hmain (φ : ℝ → ℝ) (G : Matrix (ZMod P) (ZMod P) ℝ) (q : ZMod P → ZMod P → ℝ)
      (hy : F.Y (copyBase P HP) F.t σ y) :
      trueRowTable F (copyBase P HP) HP.K p.ζ (entryOutput HP φ p.ζ) G q σ x y =
        φ (G x y / rate F.a) * HP.ρ (rankOf F (copyBase P HP) HP.K G σ x) / clip (q x y) := by
    have hr := firstRank_target F (copyBase P HP) HP.K G q p.ζ σ x
    simp only [trueRowTable, hr, entryOutput, ite_eq_left hy, mul_div_cancel_left₀ _ hζ]
  have hdense (φ : ℝ → ℝ) (G : Matrix (ZMod P) (ZMod P) ℝ) :
      mainTruth F (copyBase P HP) HP.K φ (polynomialPrepCutoff4 HP.θ) HP.ρ G σ x y =
      if ¬F.Y (copyBase P HP) F.t σ y then 0 else
        trueRowTable F (copyBase P HP) HP.K p.ζ (entryOutput HP φ p.ζ) G
          (conditionalTableMean (F.X (copyBase P HP)) (F.Y (copyBase P HP) F.t)
            (prepTruth F (copyBase P HP) HP.K (polynomialPrepCutoff4 HP.θ) HP.ρ G)) σ x y := by
    by_cases hy : F.Y (copyBase P HP) F.t σ y
    · rw [ite_eq_right (not_not.2 hy), hmain _ _ _ hy, mainTruth, ite_eq_left hy]
    · rw [ite_eq_left hy, mainTruth, ite_eq_right hy]
  have hnarrow (φ : ℝ → ℝ) (G : Matrix (ZMod P) (ZMod P) ℝ) (g : ZMod P → ℝ) :
      narrowTruth F (copyBase P HP) HP.K (colCap HP) (polynomialAuxCutoff4 HP.θ)
        HP.incomingCutoff φ (polynomialPrepCutoff4 HP.θ) HP.ρ g G σ x y =
      (if ¬F.Y (copyBase P HP) F.t σ y then 0 else
        trueRowTable F (copyBase P HP) HP.K p.ζ (entryOutput HP φ p.ζ) G
          (conditionalTableMean (F.X (copyBase P HP)) (F.Y (copyBase P HP) F.t)
            (narrowPrep F (copyBase P HP) HP.K (colCap HP) (polynomialAuxCutoff4 HP.θ)
              HP.incomingCutoff (polynomialPrepCutoff4 HP.θ) HP.ρ G)) σ x y) *
        (columnGate (F.X (copyBase P HP)) HP.incomingCutoff (colCap HP)
          (auxTruth F (copyBase P HP) HP.K (polynomialAuxCutoff4 HP.θ) G) σ y * g y) := by
    by_cases hy : F.Y (copyBase P HP) F.t σ y
    · rw [ite_eq_right (not_not.2 hy), hmain _ _ _ hy, narrowTruth, ite_eq_left hy]
      ring
    · rw [ite_eq_left hy, narrowTruth, ite_eq_right hy, zero_mul]
  cases κ with
  | bin =>
    cases b with
    | true => simpa [preTruth, RowTask.masked, RowTask.detectors, RowTask.truth, taskFn] using
        (hprep _ _ _).symm
    | false => simpa [preTruth, RowTask.masked, RowTask.detectors, RowTask.truth, taskFn, prepTrue,
        RowTask.preparation, RowTask.matrix, RowTask.entryFn] using hdense _ _
  | copyBin j =>
    cases b with
    | true => simpa [preTruth, RowTask.masked, RowTask.detectors, RowTask.truth, taskFn] using
        (hprep _ _ _).symm
    | false => simpa [preTruth, RowTask.masked, RowTask.detectors, RowTask.truth, taskFn, prepTrue,
        RowTask.preparation, RowTask.matrix, RowTask.entryFn] using hdense _ _
  | score i =>
    cases b with
    | true => simpa [preTruth, RowTask.masked, RowTask.detectors, RowTask.truth, taskFn] using
        (hprep _ _ _).symm
    | false => simpa [preTruth, RowTask.masked, RowTask.detectors, RowTask.truth, taskFn] using
        (hprep _ _ _).symm
  | pilotCorr i =>
    cases b with
    | true =>
      simp only [preTruth, RowTask.masked, RowTask.detectors, RowTask.truth, taskFn, trueGate,
        trueMult, Bool.not_true, Bool.false_eq_true, false_and, ↓reduceIte,
        Option.isSome_some, mul_one]
      exact congrArg (· * _) (hprep _ _ _).symm
    | false => simpa [preTruth, RowTask.masked, RowTask.detectors, RowTask.truth, taskFn, prepTrue,
        RowTask.preparation, RowTask.matrix, RowTask.entryFn, trueGate, trueMult] using
        hnarrow _ _ _
  | corr i =>
    cases b with
    | true =>
      simp only [preTruth, RowTask.masked, RowTask.detectors, RowTask.truth, taskFn, trueGate,
        trueMult, Bool.not_true, Bool.false_eq_true, false_and, ↓reduceIte,
        Option.isSome_some, mul_one]
      exact congrArg (· * _) (hprep _ _ _).symm
    | false => simpa [preTruth, RowTask.masked, RowTask.detectors, RowTask.truth, taskFn, prepTrue,
        RowTask.preparation, RowTask.matrix, RowTask.entryFn, trueGate, trueMult] using
        hnarrow _ _ _

end Truth

/-! ### Shape -/

section Shape

open Classical in
/-- The bounds of a table of a task. -/
structure Shape (τ : RowTask P HP) (T : Environment P 3 → ZMod P → ZMod P → ℝ) : Prop where
  mem (σ : Environment P 3) (x y : ZMod P) : T σ x y ∈ Set.Icc 0 (tableCap HP)
  row (σ : Environment P 3) (x : ZMod P) :
    #{y ∈ ({y | τ.frame.Y (copyBase P HP) τ.frame.a σ y} : Finset (ZMod P)) | T σ x y ≠ 0} ≤ HP.K
  col (σ : Environment P 3) (y : ZMod P) : τ.detectors.isSome = true →
    #{x ∈ ({x | τ.frame.X (copyBase P HP) σ x} : Finset (ZMod P)) | T σ x y ≠ 0} ≤ colCap HP
  off (σ : Environment P 3) (x y : ZMod P) : τ.masked = true →
    ¬τ.frame.Y (copyBase P HP) τ.frame.t σ y → T σ x y = 0

theorem shape_zero (τ : RowTask P HP) : Shape τ 0 where
  mem σ x y := ⟨le_rfl, by simpa using zero_le_one.trans one_le_tableCap⟩
  row σ x := by simp
  col σ y _ := by simp
  off _ _ _ _ _ := rfl

theorem colCap_pos : 0 < colCap HP := HP.incomingCap_pos

theorem incoming_mem (r : ℝ) : HP.incomingCutoff r ∈ Set.Icc 0 1 :=
  ⟨HP.incomingCutoff_nonneg r, HP.incomingCutoff_le_one r⟩

open Classical in
/-- The usage mask and the row-function cap bound the row output before applying column factors. -/
theorem maskedRow_mem (p : EstimatorParams) (hζ : 0 < p.ζ) (τ : RowTask P HP)
    (st : State (ZMod P)) (σ : Environment P 3) (y : ZMod P) :
    (if τ.masked = true ∧ ¬τ.frame.Y (copyBase P HP) τ.frame.t σ y then 0
      else taskFn p τ (st.row y 0) (st.row y 1)
        (firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K st.defaultValue st.row)) ∈
      Set.Icc 0 (tableCap HP) := by
  obtain ⟨e, T, R₀, L, hH, hR⟩ := exists_taskFn_rowFunction p hζ τ
  split_ifs
  · exact ⟨le_rfl, zero_le_one.trans one_le_tableCap⟩
  · obtain ⟨hn, hu⟩ := rowFunction_mem hH (st.row y 0) (st.row y 1) _
    exact ⟨hn, hu.trans hR⟩

open Classical in
/-- A table that is computed from any rows has the shape. -/
private theorem shape_of_state (p : EstimatorParams) (hζ : 0 < p.ζ) (τ : RowTask P HP)
    (st : Environment P 3 → ZMod P → State (ZMod P)) {w : Environment P 3 → ZMod P → ℝ}
    (hw : ∀ σ y, w σ y ∈ Set.Icc 0 1) : Shape τ fun σ x y =>
      (if τ.masked = true ∧ ¬τ.frame.Y (copyBase P HP) τ.frame.t σ y then 0
        else taskFn p τ ((st σ x).row y 0) ((st σ x).row y 1)
          (firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K (st σ x).defaultValue
            (st σ x).row)) *
        if τ.detectors.isSome then
          columnGate (τ.frame.X (copyBase P HP)) HP.incomingCutoff (colCap HP)
            (fun σ x y => polynomialAuxCutoff4 HP.θ ((st σ x).row y 0)
              (firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K (st σ x).defaultValue
                (st σ x).row)) σ y * w σ y
        else 1 := by
  obtain ⟨e, T, R₀, L, hH, -⟩ := exists_taskFn_rowFunction p hζ τ
  set H := taskFn p τ
  let rk (σ : Environment P 3) (x : ZMod P) : ℝ :=
    firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K (st σ x).defaultValue
      (st σ x).row
  have hgate (σ y) : (if τ.detectors.isSome then
      columnGate (τ.frame.X (copyBase P HP)) HP.incomingCutoff (colCap HP)
        (fun σ x y => polynomialAuxCutoff4 HP.θ ((st σ x).row y 0) (rk σ x)) σ y * w σ y
      else 1) ∈ Set.Icc (0 : ℝ) 1 := by
    split_ifs
    · obtain ⟨h₁, h₂⟩ := incoming_mem (HP := HP) (kthLargest (colCap HP)
        {x | τ.frame.X (copyBase P HP) σ x} fun x =>
          polynomialAuxCutoff4 HP.θ ((st σ x).row y 0) (rk σ x))
      exact ⟨mul_nonneg h₁ (hw σ y).1, (mul_le_of_le_one_left (hw σ y).1 h₂).trans (hw σ y).2⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hpre (σ x y) := maskedRow_mem p hζ τ (st σ x) σ y
  have hne (σ x y) (h : (if τ.masked = true ∧ ¬τ.frame.Y (copyBase P HP) τ.frame.t σ y then 0
      else H ((st σ x).row y 0) ((st σ x).row y 1) (rk σ x)) ≠ 0) :
      H ((st σ x).row y 0) ((st σ x).row y 1) (rk σ x) ≠ 0 := by
    split_ifs at h
    · exact (h rfl).elim
    · exact h
  refine ⟨fun σ x y => ⟨mul_nonneg (hpre σ x y).1 (hgate σ y).1,
    (mul_le_of_le_one_right (hpre σ x y).1 (hgate σ y).2).trans (hpre σ x y).2⟩, fun σ x => ?_,
    fun σ y hτ => ?_, fun σ x y hm hy => ?_⟩
  · refine (card_le_card fun y hy => ?_).trans (card_rowFunction_lt hH
      {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} (rank_pos HP) (st σ x)).le
    obtain ⟨hy₁, hy₂⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨hy₁, hne σ x y (left_ne_zero_of_mul hy₂)⟩
  · simp only [hτ, ↓reduceIte]
    have hcard := card_columnGate_lt (X := τ.frame.X (copyBase P HP)) (τ := HP.incomingCutoff)
      (k := colCap HP) colCap_pos HP.τ₁_le_one (fun r hr => HP.incomingCutoff_zero hr)
      (I := fun σ x y => polynomialAuxCutoff4 HP.θ ((st σ x).row y 0) (rk σ x))
      (A := fun σ x y => if τ.masked = true ∧ ¬τ.frame.Y (copyBase P HP) τ.frame.t σ y then 0
        else H ((st σ x).row y 0) ((st σ x).row y 1) (rk σ x)) w σ y
      fun x hx => (aux_of_taskFn_ne_zero p hτ (hne σ x y hx)).ge
    exact hcard.le
  · simp only [hm, hy, not_false_eq_true, and_self, ↓reduceIte, zero_mul]

private theorem gamma_mem (U : ℝ) : HP.γ U ∈ Set.Icc 0 1 := ⟨HP.γ_nonneg U, HP.γ_le_one U⟩

omit [Fact P.Prime] in
theorem taskMult_mem (E : ℕ → Estimates P HP) (M : ℕ) (τ : RowTask P HP) (σ : Environment P 3)
    (y : ZMod P) : taskMult E M τ σ y ∈ Set.Icc 0 1 := by
  unfold taskMult
  split
  · exact gamma_mem _
  · exact ⟨zero_le_one, le_rfl⟩

theorem trueMult_mem (B : HierarchyBase HP) (τ : RowTask P HP) (y : ZMod P) :
    trueMult B τ y ∈ Set.Icc 0 1 := by
  unfold trueMult
  split
  · exact gamma_mem _
  · exact ⟨zero_le_one, le_rfl⟩

/-- **The estimates have the shape.** -/
theorem shape_rowEst (p : EstimatorParams) (hζ : 0 < p.ζ) (B : HierarchyBase HP)
    (E : ℕ → Estimates P HP) (M : ℕ) (τ : RowTask P HP) : Shape τ (rowEst p B E M τ) := by
  by_cases hopen : Open p.A M τ.rank τ.frame.a τ.frame.u
  · have h := shape_of_state p hζ τ (rowState τ.frame (copyBase P HP) p.walk HP.K p.η p.ζ
      (lineSet p.roof p.pad τ) (lineOf B p.roof E τ) (prepEst E τ) M) (taskMult_mem E M τ)
    convert h using 1
    funext σ x y
    rw [rowEst, ite_eq_left hopen]
    rfl
  · convert shape_zero τ using 1
    funext σ x y
    rw [rowEst, ite_eq_right hopen]
    rfl

/-- **The true tables have the shape.** -/
theorem shape_truth (B : HierarchyBase HP) (τ : RowTask P HP) : Shape τ (τ.truth B) := by
  classical
  -- the second signal does not matter, and so any scale of it will do
  let p : EstimatorParams := ⟨0, 0, 0, 1, 0, 0⟩
  have hζ : 0 < p.ζ := one_pos
  have h := shape_of_state p hζ τ (fun σ x => ⟨0, twoSignalTarget τ.frame.terminal
    (side P τ.frame.t) (copyBase P HP) τ.frame.st τ.frame.a (τ.matrix B)
    (conditionalTableMean (τ.frame.X (copyBase P HP)) (τ.frame.Y (copyBase P HP) τ.frame.t)
      (prepTrue B τ)) p.ζ σ x⟩) (w := fun _ => trueMult B τ) fun _ => trueMult_mem B τ
  convert h using 1
  funext σ x y
  rw [truth_eq p B τ hζ.ne']
  have hr (σ : Environment P 3) (x : ZMod P) := firstRank_target τ.frame (copyBase P HP) HP.K
    (τ.matrix B) (conditionalTableMean (τ.frame.X (copyBase P HP))
      (τ.frame.Y (copyBase P HP) τ.frame.t) (prepTrue B τ)) p.ζ σ x
  simp only [hr]
  refine congrArg₂ (· * ·) ?_ ?_
  · unfold preTruth trueRowTable
    simp only [hr]
    rfl
  · rfl

end Shape

end Matrix.HierarchyParams.H4RankEnvironment
