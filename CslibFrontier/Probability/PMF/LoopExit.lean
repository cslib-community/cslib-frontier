/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Absorbing Markov-chain exit distributions for discrete `while` loops

Given a guard predicate `cond : α → Prop` and a body transition kernel `μ_body : α → PMF α` on an
arbitrary state type `α : Type u`, this module builds the absorbing one-step kernel `loopStep`, its
`K`-step iterate `loopIter`, the active/exit loop invariant `LoopStateInv`, and the limiting exit
distribution `loopExit` defined pointwise as the monotone supremum of `loopIter` restricted to
exiting states `{z | ¬cond z}`.

Whenever each active iteration preserves `LoopStateInv cond I Q` on its support and exits with
probability at least `p_exit` (`0 < p_exit`), the limiting exit masses sum to `1`
(`hasSum_loopExitDensity`), `loopExit` satisfies its one-step fixed-point equation
(`loopExit_of_holds`, `loopExit_of_not_holds`), every supported exit state satisfies
`¬cond y ∧ Q y` (`mem_support_loopExit`), and both `loopIter` and `loopExit` commute with
guard-preserving state maps (`loopIter_map`, `loopExit_map`).

## Main definitions

* `Cslib.Probability.PMF.loopStep`, `Cslib.Probability.PMF.loopIter`: single-step absorbing kernel
  and `K`-step iterate for a discrete `while` loop.
* `Cslib.Probability.PMF.LoopStateInv`: combined active/exit state invariant.
* `Cslib.Probability.PMF.loopExit`: limiting exit distribution of a geometric `while` loop.

## Main results

* `Cslib.Probability.PMF.loopIter_support_of_preserves`,
  `Cslib.Probability.PMF.loopIter_support_inv`: support preservation across loop iterates.
* `Cslib.Probability.PMF.loopStep_drift_bound`: one-step geometric drift inequality under a uniform
  exit-probability lower bound `p_exit`.
* `Cslib.Probability.PMF.hasSum_loopExitDensity`: total exit probability equals `1` when each
  active step exits with probability at least `p_exit > 0`.
* `Cslib.Probability.PMF.loopExit_of_holds`, `Cslib.Probability.PMF.loopExit_of_not_holds`,
  `Cslib.Probability.PMF.mem_support_loopExit`: fixed-point unfolding and support characterization.
* `Cslib.Probability.PMF.loopIter_map`, `Cslib.Probability.PMF.loopExit_map`: pushforward along
  guard-preserving state maps commuting with the body kernel.

## References

* [M. Mitzenmacher and E. Upfal, *Probability and Computing*][MitzenmacherUpfal2017], 2nd ed.,
  Cambridge University Press, 2017, Sections 2.1, 2.3, and 2.4.
-/

public section

open scoped ENNReal

namespace Cslib.Probability.PMF

universe u v

section

variable {α : Type u} {cond : α → Prop} {I Q : α → Prop} {μ_body : α → PMF α}

/-- One step of the stopped loop Markov kernel on `α`: active states (`cond x`) transition via
`μ_body x`, while exiting states (`¬cond x`) are absorbing. -/
@[expose] noncomputable def loopStep (cond : α → Prop) (μ_body : α → PMF α) (x : α) : PMF α :=
  open Classical in
  if cond x then μ_body x else PMF.pure x

theorem loopStep_of_holds {x : α} (hc : cond x) : loopStep cond μ_body x = μ_body x := by
  classical
  simp [loopStep, hc]

theorem loopStep_of_not_holds {x : α} (hc : ¬cond x) : loopStep cond μ_body x = PMF.pure x := by
  classical
  simp [loopStep, hc]

/-- `K`-step iterate of `loopStep`. -/
@[expose] noncomputable def loopIter (cond : α → Prop) (μ_body : α → PMF α) : ℕ → α → PMF α
  | 0, x => PMF.pure x
  | K + 1, x => (loopStep cond μ_body x).bind (loopIter cond μ_body K)

@[simp]
theorem loopIter_zero (cond : α → Prop) (μ_body : α → PMF α) (x : α) :
    loopIter cond μ_body 0 x = PMF.pure x :=
  rfl

theorem loopIter_succ (cond : α → Prop) (μ_body : α → PMF α) (K : ℕ) (x : α) :
    loopIter cond μ_body (K + 1) x = (loopStep cond μ_body x).bind (loopIter cond μ_body K) :=
  rfl

theorem loopIter_of_not_holds {x : α} (hc : ¬cond x) (K : ℕ) :
    loopIter cond μ_body K x = PMF.pure x := by
  induction K with
  | zero => rfl
  | succ K ih => rw [loopIter_succ, loopStep_of_not_holds hc, PMF.pure_bind, ih]

theorem loopIter_succ_right (cond : α → Prop) (μ_body : α → PMF α) (K : ℕ) (x : α) :
    loopIter cond μ_body (K + 1) x = (loopIter cond μ_body K x).bind (loopStep cond μ_body) := by
  induction K generalizing x with
  | zero => simp [loopIter]
  | succ K ih =>
    rw [loopIter_succ (K := K), PMF.bind_bind]
    exact congrArg ((loopStep cond μ_body x).bind ·) (funext ih)

theorem loopIter_mono_of_not_holds (cond : α → Prop) (μ_body : α → PMF α) (x : α) {y : α}
    (hy : ¬cond y) :
    Monotone fun K => loopIter cond μ_body K x y := by
  refine monotone_nat_of_le_succ fun K => ?_
  rw [loopIter_succ_right, PMF.bind_apply]
  simpa [loopStep_of_not_holds hy] using
    le_tsum (f := fun z => loopIter cond μ_body K x z * loopStep cond μ_body z y) y

theorem loopIter_indicator_mono (cond : α → Prop) (μ_body : α → PMF α) (x y : α) :
    Monotone fun K => Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y := by
  intro K₁ K₂ hK
  by_cases hy : y ∈ {z | ¬cond z}
  · simpa only [Set.indicator_of_mem hy] using loopIter_mono_of_not_holds cond μ_body x hy hK
  · simp [Set.indicator_of_notMem hy]

/-- Combined loop state invariant: either active (`cond x ∧ I x`) or exited (`¬cond x ∧ Q x`). -/
@[expose] def LoopStateInv (cond I Q : α → Prop) (x : α) : Prop :=
  (cond x ∧ I x) ∨ (¬cond x ∧ Q x)

/-- A predicate preserved by every active body step holds on the support of every loop iterate. -/
theorem loopIter_support_of_preserves {S : α → Prop}
    (hinv : ∀ x, I x → cond x → ∀ y ∈ (μ_body x).support, LoopStateInv cond I Q y)
    (hS : ∀ x, I x → cond x → S x → ∀ y ∈ (μ_body x).support, S y)
    (K : ℕ) {x : α} (hx : LoopStateInv cond I Q x) (hSx : S x) :
    ∀ y ∈ (loopIter cond μ_body K x).support, S y := by
  induction K generalizing x with
  | zero => simp [loopIter_zero, hSx]
  | succ K ih =>
    rw [loopIter_succ, forall_mem_support_bind]
    intro z hz
    rcases hx with ⟨hcx, hIx⟩ | ⟨hcx, hQx⟩
    · rw [loopStep_of_holds hcx] at hz
      exact ih (hinv x hIx hcx z hz) (hS x hIx hcx hSx z hz)
    · rw [loopStep_of_not_holds hcx, PMF.support_pure, Set.mem_singleton_iff] at hz
      exact ih (hz ▸ Or.inr ⟨hcx, hQx⟩) (hz ▸ hSx)

theorem loopIter_support_inv
    (hinv : ∀ x, I x → cond x → ∀ y ∈ (μ_body x).support, LoopStateInv cond I Q y)
    (K : ℕ) {x : α} (hx : LoopStateInv cond I Q x) :
    ∀ y ∈ (loopIter cond μ_body K x).support, LoopStateInv cond I Q y :=
  loopIter_support_of_preserves hinv (fun x hIx hcx _ => hinv x hIx hcx) K hx hx

/-- One-step geometric drift bound under a uniform exit-probability lower bound `p_exit`. -/
theorem loopStep_drift_bound (μ : PMF α) (cond : α → Prop) [DecidablePred cond]
    {C p_exit : ℝ≥0∞} (hp_pos : 0 < p_exit)
    (hp_exit : p_exit ≤ μ.toOuterMeasure {y | ¬cond y}) :
    C + ∑' y, μ y * (if cond y then C / p_exit else 0) ≤ C / p_exit := by
  have hp_top : p_exit ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hp_exit.trans (toOuterMeasure_le_one _ _))
  have hact : (∑' y, μ y * (if cond y then C / p_exit else 0)) =
      μ.toOuterMeasure {y | cond y} * (C / p_exit) := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun y => by by_cases hc : cond y <;> simp [hc]
  calc C + ∑' y, μ y * (if cond y then C / p_exit else 0)
      = (p_exit + μ.toOuterMeasure {y | cond y}) * (C / p_exit) := by
        rw [hact, add_mul, mul_comm p_exit, ENNReal.div_mul_cancel hp_pos.ne' hp_top]
    _ ≤ (μ.toOuterMeasure {y | cond y}ᶜ + μ.toOuterMeasure {y | cond y}) * (C / p_exit) :=
        mul_le_mul_left (add_le_add hp_exit le_rfl) _
    _ = C / p_exit := by
        rw [add_comm, toOuterMeasure_add_compl_ennreal, one_mul]

private noncomputable def loopActiveSteps (cond : α → Prop) (μ_body : α → PMF α)
    (N : ℕ) (x : α) : ℝ≥0∞ :=
  ∑ K ∈ Finset.range N, (loopIter cond μ_body K x).toOuterMeasure {y | cond y}

private theorem loopActiveSteps_le [DecidablePred cond] {p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit)
    (hinv : ∀ x, I x → cond x → ∀ y ∈ (μ_body x).support, LoopStateInv cond I Q y)
    (hp_exit : ∀ x, I x → cond x → p_exit ≤ (μ_body x).toOuterMeasure {y | ¬cond y})
    (N : ℕ) {x : α} (hx : LoopStateInv cond I Q x) :
    loopActiveSteps cond μ_body N x ≤ if cond x then 1 / p_exit else 0 := by
  induction N generalizing x with
  | zero => simp [loopActiveSteps]
  | succ N ih =>
    rcases hx with ⟨hcx, hIx⟩ | ⟨hcx, _⟩
    · simp only [hcx, ↓reduceIte, loopActiveSteps, Finset.sum_range_succ', loopIter_zero,
        PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, add_comm]
      simp_rw [loopIter_succ, loopStep_of_holds hcx, PMF.toOuterMeasure_bind_apply]
      rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      simp_rw [← Finset.mul_sum]
      exact (add_le_add le_rfl (tsum_mul_mono_support (μ_body x) fun z hz =>
        ih (hinv x hIx hcx z hz))).trans
        (loopStep_drift_bound (μ_body x) cond hp_pos (hp_exit x hIx hcx))
    · simp only [hcx, ↓reduceIte, nonpos_iff_eq_zero, loopActiveSteps]
      exact Finset.sum_eq_zero fun K _ => by
        simp [loopIter_of_not_holds hcx, PMF.toOuterMeasure_pure_apply, hcx]

/-- Total limiting exit probability equals `1` when every active step exits with probability at
least `p_exit > 0`. -/
theorem hasSum_loopExitDensity {p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit)
    (hinv : ∀ x, I x → cond x → ∀ y ∈ (μ_body x).support, LoopStateInv cond I Q y)
    (hp_exit : ∀ x, I x → cond x → p_exit ≤ (μ_body x).toOuterMeasure {y | ¬cond y})
    {x : α} (hx : LoopStateInv cond I Q x) :
    HasSum (fun y => ⨆ K : ℕ, Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y) 1 := by
  classical
  rw [CompleteLattice.summable.hasSum_iff,
    ENNReal.tsum_iSup_of_monotone (loopIter_indicator_mono cond μ_body x)]
  simp_rw [← PMF.toOuterMeasure_apply]
  set b := ⨆ K : ℕ, (loopIter cond μ_body K x).toOuterMeasure {z | ¬cond z}
  refine le_antisymm (iSup_le fun _ => toOuterMeasure_le_one _ _)
    (tsub_eq_zero_iff_le.mp <| by_contra fun hne => ?_)
  have hN (N : ℕ) : (N : ℝ≥0∞) * (1 - b) ≤ 1 / p_exit := by
    have hsum : (N : ℝ≥0∞) * (1 - b) ≤ loopActiveSteps cond μ_body N x := by
      rw [loopActiveSteps]
      conv_lhs => rw [← Finset.card_range N, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun K _ => one_sub_le_toOuterMeasure_of_compl_le _ _ <|
        le_iSup (fun J => (loopIter cond μ_body J x).toOuterMeasure {z | ¬cond z}) K
    exact hsum.trans <| (loopActiveSteps_le hp_pos hinv hp_exit N hx).trans
      (by split_ifs <;> simp)
  exact ENNReal.div_ne_top ENNReal.one_ne_top hp_pos.ne' <| top_le_iff.mp <| by
    rw [← ENNReal.top_mul hne, ← ENNReal.iSup_natCast, ENNReal.iSup_mul]
    exact iSup_le hN

/-- Limiting exit distribution of the stopped Markov kernel from `x` under `μ_body`. -/
@[expose] noncomputable def loopExit (cond : α → Prop) (μ_body : α → PMF α) (x : α) : PMF α :=
  open Classical in
  if h : HasSum (fun y => ⨆ K : ℕ,
      Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y) 1 then
    ⟨_, h⟩
  else PMF.pure x

theorem loopExit_apply_of_hasSum {x : α}
    (h : HasSum (fun y => ⨆ K : ℕ, Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y) 1)
    (y : α) :
    loopExit cond μ_body x y =
      ⨆ K : ℕ, Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y := by
  classical
  simp only [loopExit, h, ↓reduceDIte]
  rfl

theorem loopExit_of_not_holds {x : α} (hc : ¬cond x) : loopExit cond μ_body x = PMF.pure x := by
  have hfun : (fun y => ⨆ K : ℕ, Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y) =
      PMF.pure x := funext fun y => by
    suffices ∀ K, Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y = PMF.pure x y by
      simp [this]
    intro K
    rw [loopIter_of_not_holds hc]
    by_cases hyx : y = x <;> simp [hyx, hc, PMF.pure_apply]
  ext y
  rw [loopExit_apply_of_hasSum (hfun ▸ (PMF.pure x).property), congrFun hfun y]

theorem loopExit_of_holds {p_exit : ℝ≥0∞} (hp_pos : 0 < p_exit)
    (hinv : ∀ x, I x → cond x → ∀ y ∈ (μ_body x).support, LoopStateInv cond I Q y)
    (hp_exit : ∀ x, I x → cond x → p_exit ≤ (μ_body x).toOuterMeasure {y | ¬cond y})
    {x : α} (hIx : I x) (hcx : cond x) :
    loopExit cond μ_body x = (μ_body x).bind (loopExit cond μ_body) := by
  ext y
  rw [loopExit_apply_of_hasSum
    (hasSum_loopExitDensity hp_pos hinv hp_exit (Or.inl ⟨hcx, hIx⟩)), PMF.bind_apply,
    ← (loopIter_indicator_mono cond μ_body x y).iSup_nat_add 1]
  have hstep (K : ℕ) : Set.indicator {z | ¬cond z} (loopIter cond μ_body (K + 1) x) y =
      ∑' z, μ_body x z * Set.indicator {w' | ¬cond w'} (loopIter cond μ_body K z) y := by
    rw [loopIter_succ, loopStep_of_holds hcx]
    by_cases hy : ¬cond y <;> simp [hy, PMF.bind_apply]
  simp_rw [hstep]
  rw [← ENNReal.tsum_iSup_of_monotone
    (f := fun K z => μ_body x z * Set.indicator {w' | ¬cond w'} (loopIter cond μ_body K z) y)
    (fun z _ _ hK => mul_le_mul_right (loopIter_indicator_mono cond μ_body z y hK) _)]
  simp_rw [← ENNReal.mul_iSup]
  exact tsum_mul_congr_support (μ_body x) fun z hz =>
    (loopExit_apply_of_hasSum
      (hasSum_loopExitDensity hp_pos hinv hp_exit (hinv x hIx hcx z hz)) y).symm

theorem mem_support_loopExit {p_exit : ℝ≥0∞} (hp_pos : 0 < p_exit)
    (hinv : ∀ x, I x → cond x → ∀ y ∈ (μ_body x).support, LoopStateInv cond I Q y)
    (hp_exit : ∀ x, I x → cond x → p_exit ≤ (μ_body x).toOuterMeasure {y | ¬cond y})
    {x : α} (hx : LoopStateInv cond I Q x) {y : α} (hy : y ∈ (loopExit cond μ_body x).support) :
    (¬cond y ∧ Q y) ∧ ∃ K, y ∈ (loopIter cond μ_body K x).support := by
  rw [PMF.mem_support_iff,
    loopExit_apply_of_hasSum (hasSum_loopExitDensity hp_pos hinv hp_exit hx)] at hy
  have ⟨K, hK⟩ : ∃ K, Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y ≠ 0 := by
    by_contra! hzero
    exact hy (nonpos_iff_eq_zero.mp (iSup_le fun K => (hzero K).le))
  rw [Set.indicator_apply_ne_zero] at hK
  rcases loopIter_support_inv hinv K hx y hK.2 with ⟨hcy, _⟩ | ⟨_, hQy⟩
  · exact absurd hcy hK.1
  · exact ⟨⟨hK.1, hQy⟩, K, hK.2⟩

end

/-- Pushing `loopIter` forward along a state map `g` that preserves the loop guard and commutes
with the body transition kernel. -/
theorem loopIter_map {α : Type u} {β : Type v} {cond : α → Prop} {cond' : β → Prop} {g : α → β}
    (hcond : ∀ u, cond' (g u) ↔ cond u) (μ_body : α → PMF α) (μ_body' : β → PMF β)
    (hμ : ∀ u, μ_body' (g u) = (μ_body u).map g) (K : ℕ) (u : α) :
    loopIter cond' μ_body' K (g u) = (loopIter cond μ_body K u).map g := by
  induction K generalizing u with
  | zero => simp [loopIter, PMF.pure_map]
  | succ K ih =>
    by_cases hc : cond u
    · rw [loopIter_succ, loopStep_of_holds ((hcond u).mpr hc), hμ u,
        loopIter_succ, loopStep_of_holds hc, PMF.bind_map, PMF.map_bind]
      exact congrArg ((μ_body u).bind ·) (funext ih)
    · rw [loopIter_succ, loopStep_of_not_holds (mt (hcond u).mp hc),
        loopIter_succ, loopStep_of_not_holds hc, PMF.pure_bind, PMF.pure_bind, ih]

/-- Pushing `loopExit` forward along a state map `g` that preserves the loop guard and commutes
with the body transition kernel. -/
theorem loopExit_map {α : Type u} {β : Type v} {cond : α → Prop} {cond' : β → Prop} {g : α → β}
    (hcond : ∀ u, cond' (g u) ↔ cond u) {μ_body : α → PMF α} {μ_body' : β → PMF β}
    (hμ : ∀ u, μ_body' (g u) = (μ_body u).map g) (a : α) :
    loopExit cond' μ_body' (g a) = (loopExit cond μ_body a).map g := by
  classical
  let d : α → ℝ≥0∞ := fun y => ⨆ K : ℕ, Set.indicator {z | ¬cond z} (loopIter cond μ_body K a) y
  let d' : β → ℝ≥0∞ :=
    fun y' => ⨆ K : ℕ, Set.indicator {z | ¬cond' z} (loopIter cond' μ_body' K (g a)) y'
  have hd' (y' : β) : d' y' = ∑' y, if y' = g y then d y else 0 := by
    have hite (y : α) : (if y' = g y then d y else 0) = ⨆ K : ℕ,
        if y' = g y then Set.indicator {z | ¬cond z} (loopIter cond μ_body K a) y else 0 := by
      split_ifs <;> simp [d]
    simp_rw [hite]
    rw [ENNReal.tsum_iSup_of_monotone (f := fun K y =>
      if y' = g y then Set.indicator {z | ¬cond z} (loopIter cond μ_body K a) y else 0)
      (fun y _ _ hK => by
        split_ifs
        · exact loopIter_indicator_mono cond μ_body a y hK
        · exact le_rfl)]
    refine iSup_congr fun K => ?_
    rw [loopIter_map hcond μ_body μ_body' hμ K a]
    by_cases hy' : ¬cond' y'
    · rw [Set.indicator_of_mem hy', PMF.map_apply]
      refine tsum_congr fun y => ?_
      split_ifs with heq
      · subst heq
        rw [Set.indicator_of_mem (mt (hcond y).mpr hy')]
      · rfl
    · rw [Set.indicator_of_notMem hy']
      symm
      refine tsum_eq_zero_iff.mpr fun y => ?_
      split_ifs with heq
      · subst heq
        exact Set.indicator_of_notMem (fun hnc => hy' (mt (hcond y).mp hnc)) _
      · rfl
  have hsum : HasSum d' 1 ↔ HasSum d 1 := by
    simp_rw [CompleteLattice.summable.hasSum_iff, hd']
    rw [tsum_comm]
    simp_rw [tsum_ite_eq]
  by_cases h : HasSum d 1
  · ext y'
    rw [loopExit_apply_of_hasSum (hsum.mpr h)]
    change d' y' = _
    rw [hd', PMF.map_apply]
    exact tsum_congr fun y => by split_ifs <;> simp [loopExit_apply_of_hasSum h, d]
  · have heq' : loopExit cond' μ_body' (g a) = PMF.pure (g a) := by
      unfold loopExit
      exact dite_eq_right fun h1 => absurd h1 (hsum.not.mpr h)
    have heq : loopExit cond μ_body a = PMF.pure a := by
      unfold loopExit
      exact dite_eq_right fun h1 => absurd h1 h
    rw [heq', heq, PMF.pure_map]

end Cslib.Probability.PMF
