/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Inductive Quantile-Rounding Sandwiching ROBPs

Inductive quantile-rounding sandwiching read-once branching programs for additive real-valued
thresholds ([MekaZuckerman2013]; [GopalanODonnellWuZuckerman2010]): for any additive function
`∑ i, B i (x i) ≤ θ` on `Fin L → X` (with arbitrary unbounded real values `B i`), width-`(W + 1)`
read-once branching programs `upperSumROBP` and `lowerSumROBP` satisfy
`upperSumROBP ≤ decide (∑ B ≤ θ) ≤ lowerSumROBP` pointwise and agree on all but a `2 * L / W`
fraction of uniform inputs (`dens_lowerSumROBP_sub_upperSumROBP_le`), with zero precision
assumptions on the weights.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.upperSumROBP`,
  `Cslib.Circuits.Boolean.WeightedThreshold.lowerSumROBP`: quantile-rounding sandwiching ROBPs.
* `Cslib.Circuits.Boolean.WeightedThreshold.splitPrefixEquiv`: prefix/suffix splitting equivalence.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.dens_lowerSumROBP_sub_upperSumROBP_le`: sandwich gap.
* `Cslib.Circuits.Boolean.WeightedThreshold.abs_dens_sum_le_sub_of_robp_fool`: sandwiching ROBP
  transfer for real-valued additive threshold tests.

## References

* [P. Gopalan, R. O'Donnell, Y. Wu, D. Zuckerman, *Fooling Functions of Halfspaces under Product
  Distributions*][GopalanODonnellWuZuckerman2010]
* [R. Meka, D. Zuckerman, *Pseudorandom Generators for Polynomial Threshold
  Functions*][MekaZuckerman2013]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BranchingPrograms Finset Real
open scoped BigOperators

/-! ### Section 2: Inductive Quantile-Rounding Sandwiching ROBPs -/

section QuantileROBP

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

private noncomputable def sortedEquiv (f : Ω → ℝ) : Fin (Fintype.card Ω) ≃ Ω :=
  let e := (Fintype.equivFin Ω).symm
  (Tuple.sort (f ∘ e)).trans e

/-- Sorted values `v : Fin |Ω| → ℝ` of `f : Ω → ℝ`, monotone nondecreasing, with the exact same
value counts as `f`. -/
private noncomputable def sortedValues (f : Ω → ℝ) : Fin (Fintype.card Ω) → ℝ :=
  f ∘ sortedEquiv f

/-- `W + 1` exact quantiles of `f : Ω → ℝ` for `1 ≤ W`:
`quantiles f W r` is `sortedValues f (min (M - 1) (r * M / W))` for `r < W` and `max f` at `W`. -/
private noncomputable def quantiles (f : Ω → ℝ) (W : ℕ) (r : Fin (W + 1)) : ℝ :=
  let M := Fintype.card Ω
  have hM : 0 < M := Fintype.card_pos
  sortedValues f ⟨if r.val < W then min (M - 1) (r.val * M / W) else M - 1, by
    split_ifs <;> omega⟩

private theorem quantiles_mono (f : Ω → ℝ) (W : ℕ) : Monotone (quantiles f W) := by
  intro r₁ r₂ hle
  refine Tuple.monotone_sort (f ∘ (Fintype.equivFin Ω).symm) ?_
  simp only [Fin.mk_le_mk]
  split_ifs with h1 h2 h2
  · exact min_le_min le_rfl (Nat.div_le_div_right (Nat.mul_le_mul_right _ hle))
  · exact min_le_left _ _
  · omega
  · exact le_rfl

private theorem quantiles_zero_le (f : Ω → ℝ) {W : ℕ} (hW : 1 ≤ W) (ω : Ω) :
    quantiles f W 0 ≤ f ω := by
  rw [show quantiles f W 0 = sortedValues f ⟨0, Fintype.card_pos⟩ by
        simp [quantiles, show 0 < W by omega],
    ← (sortedEquiv f).apply_symm_apply ω]
  exact Tuple.monotone_sort (f ∘ (Fintype.equivFin Ω).symm) (Nat.zero_le _)

private theorem le_quantiles_last (f : Ω → ℝ) (W : ℕ) (ω : Ω) :
    f ω ≤ quantiles f W (Fin.last W) := by
  rw [show quantiles f W (Fin.last W) =
      sortedValues f ⟨Fintype.card Ω - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ by simp [quantiles],
    ← (sortedEquiv f).apply_symm_apply ω]
  exact Tuple.monotone_sort (f ∘ (Fintype.equivFin Ω).symm)
    (Nat.le_sub_one_of_lt ((sortedEquiv f).symm ω).isLt)

private noncomputable def roundUpSet {W : ℕ} (q : Fin (W + 1) → ℝ) (x : ℝ) : Finset (Fin (W + 1)) :=
  open Classical in univ.filter fun r : Fin (W + 1) => x ≤ q r

private noncomputable def roundDownSet {W : ℕ} (q : Fin (W + 1) → ℝ) (x : ℝ) :
    Finset (Fin (W + 1)) :=
  open Classical in univ.filter fun r : Fin (W + 1) => q r ≤ x

/-- Upper rounding index into `Fin (W + 1)`: smallest `r` with `x ≤ q r`, defaulting to `W`. -/
private noncomputable def roundUpIdx {W : ℕ} (q : Fin (W + 1) → ℝ) (x : ℝ) : Fin (W + 1) :=
  if h : (roundUpSet q x).Nonempty then (roundUpSet q x).min' h else Fin.last W

/-- Lower rounding index into `Fin (W + 1)`: largest `r` with `q r ≤ x`, defaulting to `0`. -/
private noncomputable def roundDownIdx {W : ℕ} (q : Fin (W + 1) → ℝ) (x : ℝ) : Fin (W + 1) :=
  if h : (roundDownSet q x).Nonempty then (roundDownSet q x).max' h else 0

private theorem roundUpIdx_spec {W : ℕ} {q : Fin (W + 1) → ℝ} {x : ℝ}
    (hx : x ≤ q (Fin.last W)) :
    x ≤ q (roundUpIdx q x) ∧ ∀ r : Fin (W + 1), r < roundUpIdx q x → q r < x := by
  have hne : (roundUpSet q x).Nonempty := ⟨Fin.last W, by classical simp [roundUpSet, hx]⟩
  rw [show roundUpIdx q x = (roundUpSet q x).min' hne from dite_eq_left hne]
  refine ⟨by classical simpa [roundUpSet] using min'_mem _ hne, fun r hr => ?_⟩
  by_contra hle
  exact hr.not_ge (min'_le _ r (by classical simp [roundUpSet, not_lt.mp hle]))

private theorem roundDownIdx_spec {W : ℕ} {q : Fin (W + 1) → ℝ} {x : ℝ}
    (hx : q 0 ≤ x) :
    q (roundDownIdx q x) ≤ x ∧ ∀ r : Fin (W + 1), roundDownIdx q x < r → x < q r := by
  have hne : (roundDownSet q x).Nonempty := ⟨0, by classical simp [roundDownSet, hx]⟩
  rw [show roundDownIdx q x = (roundDownSet q x).max' hne from dite_eq_left hne]
  refine ⟨by classical simpa [roundDownSet] using max'_mem _ hne, fun r hr => ?_⟩
  by_contra hle
  exact hr.not_ge (le_max' _ r (by classical simp [roundDownSet, not_lt.mp hle]))

private theorem dens_quantiles_Ioo_le (f : Ω → ℝ) {W : ℕ} (hW : 1 ≤ W) {r : ℕ} (hr : r < W) :
    (dens {ω : Ω | quantiles f W ⟨r, by omega⟩ < f ω ∧
        f ω < quantiles f W ⟨r + 1, by omega⟩} : ℝ) ≤ 1 / (W : ℝ) := by
  classical
  let M := Fintype.card Ω
  have hM : 0 < M := Fintype.card_pos
  have hmv : Monotone (sortedValues f) := Tuple.monotone_sort (f ∘ (Fintype.equivFin Ω).symm)
  let lo := r * M / W
  let hi := min (M - 1) ((r + 1) * M / W)
  have hlo_lt : lo < M := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hr hM)
  have hhi_lt : hi < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM one_pos)
  have hq_lo : quantiles f W ⟨r, by omega⟩ = sortedValues f ⟨lo, hlo_lt⟩ := by
    simp [quantiles, hr, lo, M, min_eq_right (Nat.le_sub_one_of_lt hlo_lt)]
  have hq_hi : quantiles f W ⟨r + 1, by omega⟩ = sortedValues f ⟨hi, hhi_lt⟩ := by
    simp only [quantiles, hi, M]
    split_ifs with h
    · rfl
    · simp [show r + 1 = W by omega, Nat.mul_div_cancel_left _ hW]
  have hsub : (univ.filter fun ω : Ω => quantiles f W ⟨r, by omega⟩ < f ω ∧
      f ω < quantiles f W ⟨r + 1, by omega⟩).image (fun ω => ((sortedEquiv f).symm ω).val) ⊆
      Finset.Ioo lo hi := fun k hk => by
    rcases mem_image.mp hk with ⟨ω, hω, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_filter.mp hω).2
    have hval : sortedValues f ((sortedEquiv f).symm ω) = f ω := by simp [sortedValues]
    exact Finset.mem_Ioo.mpr
      ⟨hmv.reflect_lt (hq_lo ▸ hval.symm ▸ h1 : sortedValues f ⟨lo, hlo_lt⟩ < sortedValues f _),
       hmv.reflect_lt (hq_hi ▸ hval.symm ▸ h2 : sortedValues f _ < sortedValues f ⟨hi, hhi_lt⟩)⟩
  have hdiv : (r + 1) * M / W ≤ lo + M / W + 1 := Nat.le_of_lt_succ <| Nat.div_lt_of_lt_mul <| by
    dsimp only [lo]
    nlinarith [Nat.div_add_mod (r * M) W, Nat.div_add_mod M W,
      Nat.mod_lt (r * M) hW, Nat.mod_lt M hW]
  have hhi_le : hi ≤ (r + 1) * M / W := min_le_right _ _
  rw [nnratCast_dens, div_le_div_iff₀ (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hW), one_mul]
  exact_mod_cast (Nat.mul_le_mul_right W <|
    ((card_image_of_injective _ (Fin.val_injective.comp (sortedEquiv f).symm.injective)).symm ▸
      (card_le_card hsub).trans_eq (Nat.card_Ioo lo hi)).trans
      (Nat.sub_le_of_le_add (Nat.sub_le_of_le_add (by linarith)))).trans (Nat.div_mul_le_self M W)

private theorem roundUpIdx_dens_gap_le (f : Ω → ℝ) {W : ℕ} (hW : 1 ≤ W) (u : ℝ) :
    (dens {ω : Ω | f ω ≤ u ∧ u < quantiles f W (roundUpIdx (quantiles f W) (f ω))} : ℝ) ≤
      1 / (W : ℝ) := by
  classical
  set q := quantiles f W
  rcases (univ.filter fun ω : Ω => f ω ≤ u ∧ u < q (roundUpIdx q (f ω))).eq_empty_or_nonempty with
    hemp | ⟨ω₀, hω₀⟩
  · rw [hemp, dens_empty, NNRat.cast_zero]
    exact div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) W)
  · obtain ⟨h₀1, h₀2⟩ := (mem_filter.mp hω₀).2
    have hr_spec := roundDownIdx_spec ((quantiles_zero_le f hW ω₀).trans h₀1)
    set r := roundDownIdx q u
    have hr_lt : r.val < W := (quantiles_mono f W).reflect_lt
      (hr_spec.1.trans_lt (h₀2.trans_le (quantiles_mono f W (Fin.le_last _))))
    exact (NNRat.cast_le.mpr <| dens_le_dens fun ω hω =>
      have h := (mem_filter.mp hω).2
      mem_filter.mpr ⟨mem_univ _, (roundUpIdx_spec (le_quantiles_last f W ω)).2 r
        ((quantiles_mono f W).reflect_lt (hr_spec.1.trans_lt h.2)),
        h.1.trans_lt (hr_spec.2 ⟨r.val + 1, by omega⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)))⟩).trans
      (dens_quantiles_Ioo_le f hW hr_lt)

private theorem roundDownIdx_dens_gap_le (f : Ω → ℝ) {W : ℕ} (hW : 1 ≤ W) (u : ℝ) :
    (dens {ω : Ω | quantiles f W (roundDownIdx (quantiles f W) (f ω)) ≤ u ∧ u < f ω} : ℝ) ≤
      1 / (W : ℝ) := by
  classical
  set q := quantiles f W
  rcases (univ.filter fun ω : Ω => q (roundDownIdx q (f ω)) ≤ u ∧ u < f ω).eq_empty_or_nonempty with
    hemp | ⟨ω₀, hω₀⟩
  · rw [hemp, dens_empty, NNRat.cast_zero]
    exact div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) W)
  · obtain ⟨h₀1, h₀2⟩ := (mem_filter.mp hω₀).2
    have hr_spec := roundDownIdx_spec ((quantiles_mono f W (Fin.zero_le _)).trans h₀1)
    set r := roundDownIdx q u
    have hr_lt : r.val < W := (quantiles_mono f W).reflect_lt
      (hr_spec.1.trans_lt (h₀2.trans_le (le_quantiles_last f W ω₀)))
    exact (NNRat.cast_le.mpr <| dens_le_dens fun ω hω =>
      have h := (mem_filter.mp hω).2
      mem_filter.mpr ⟨mem_univ _, hr_spec.1.trans_lt h.2, not_le.1 fun hle =>
        ((hr_spec.2 ⟨r.val + 1, by omega⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _))).trans_le
          (quantiles_mono f W (not_lt.1 fun hlt =>
            hle.not_gt ((roundDownIdx_spec (quantiles_zero_le f hW ω)).2 _ hlt)))).not_ge
          h.1⟩).trans
      (dens_quantiles_Ioo_le f hW hr_lt)

section InductiveLayers

variable {X : Type*} [Fintype X] [Nonempty X] {L : ℕ}

/-- Inductive quantile table `(q_0, …, q_L)` and rounding states for `B : Fin L → X → ℝ`
parametrized by a rounding map `round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1)`: at layer `k`, `q_k`
holds the `W + 1` quantiles of `q_{k - 1}(s_{k - 1}(x_{< k - 1})) + B (k - 1) (x_{k - 1})`. -/
private noncomputable def quantTable (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) :
    (k : ℕ) → k ≤ L → (Fin (W + 1) → ℝ) × ((Fin k → X) → Fin (W + 1))
  | 0, _ => (fun _ => 0, fun _ => 0)
  | k + 1, hk =>
    let prev := quantTable W round B k (Nat.le_of_succ_le hk)
    let preSum : (Fin (k + 1) → X) → ℝ := fun x =>
      prev.fst (prev.snd (Fin.init x)) + B ⟨k, hk⟩ (x (Fin.last k))
    let q := quantiles preSum W
    (q, fun x => round q (preSum x))

/-- Width-`(W + 1)` read-once branching program driven by `quantTable W round B`. -/
private noncomputable def sumROBP (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) (θ : ℝ) : ReadOnceProgram L (Fin (W + 1)) X where
  start := 0
  step i s a :=
    let qPrev := (quantTable W round B i.val i.isLt.le).fst
    let qNext := (quantTable W round B (i.val + 1) i.isLt).fst
    round qNext (qPrev s + B i a)
  accept s := decide ((quantTable W round B L le_rfl).fst s ≤ θ)

/-- Upper-rounding width-`(W + 1)` read-once branching program sandwiching `∑ i, B i (x i) ≤ θ`
from below (`upperSumROBP.eval x = true → ∑ i, B i (x i) ≤ θ`). -/
noncomputable def upperSumROBP (B : Fin L → X → ℝ) (θ : ℝ) (W : ℕ) :
    ReadOnceProgram L (Fin (W + 1)) X :=
  sumROBP W roundUpIdx B θ

/-- Lower-rounding width-`(W + 1)` read-once branching program sandwiching `∑ i, B i (x i) ≤ θ`
from above (`∑ i, B i (x i) ≤ θ → lowerSumROBP.eval x = true`). -/
noncomputable def lowerSumROBP (B : Fin L → X → ℝ) (θ : ℝ) (W : ℕ) :
    ReadOnceProgram L (Fin (W + 1)) X :=
  sumROBP W roundDownIdx B θ

private theorem sumROBP_finalState_eq (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) (θ : ℝ) (x : Fin L → X) :
    (sumROBP W round B θ).finalState x = (quantTable W round B L le_rfl).snd x := by
  have go : ∀ k (hk : k ≤ L),
      Fin.foldl k (fun s i => (sumROBP W round B θ).step (i.castLE hk) s (x (i.castLE hk)))
        (sumROBP W round B θ).start =
      (quantTable W round B k hk).snd fun j => x (j.castLE hk) :=
    Nat.rec (fun _ => rfl) fun k ih hk => (Fin.foldl_succ_last ..).trans <|
      congrArg ((sumROBP W round B θ).step ⟨k, hk⟩ · (x ⟨k, hk⟩)) (ih (Nat.le_of_succ_le hk))
  simpa only [ReadOnceProgram.finalState, Fin.castLE_rfl, id_eq] using go L le_rfl

private theorem quantTable_rel_sum (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) (R : ℝ → ℝ → Prop)
    (h0 : R 0 0) (hadd : ∀ a b c, R a b → R (a + c) (b + c))
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hstep : ∀ {k : ℕ} (g : (Fin (k + 1) → X) → ℝ) (x : Fin (k + 1) → X),
      R (g x) (quantiles g W (round (quantiles g W) (g x)))) :
    ∀ (k : ℕ) (hk : k ≤ L) (x : Fin k → X),
      R (∑ i : Fin k, B (i.castLE hk) (x i))
        ((quantTable W round B k hk).fst ((quantTable W round B k hk).snd x))
  | 0, _, _ => by simpa only [univ_eq_empty, sum_empty, quantTable] using h0
  | k + 1, hk, x => by
      rw [Fin.sum_univ_castSucc]
      let preSum (y : Fin (k + 1) → X) :=
        (quantTable W round B k (Nat.le_of_succ_le hk)).fst
          ((quantTable W round B k (Nat.le_of_succ_le hk)).snd (Fin.init y)) +
        B ⟨k, hk⟩ (y (Fin.last k))
      exact htrans _ (preSum x) _
        (hadd _ _ _ (quantTable_rel_sum W round B R h0 hadd htrans hstep k
          (Nat.le_of_succ_le hk) (Fin.init x)))
        (hstep preSum x)

/-- Pointwise lower sandwich: whenever `upperSumROBP` accepts `x`, `∑ i, B i (x i) ≤ θ`. -/
theorem sum_le_of_upperSumROBP_eval (B : Fin L → X → ℝ) (θ : ℝ) (W : ℕ) (x : Fin L → X)
    (h : (upperSumROBP B θ W).eval x = true) :
    ∑ i : Fin L, B i (x i) ≤ θ := by
  rw [upperSumROBP, ReadOnceProgram.eval, sumROBP_finalState_eq] at h
  have hsum := quantTable_rel_sum W roundUpIdx B (· ≤ ·) le_rfl
    (fun _ _ _ hab => add_le_add hab le_rfl) (fun _ _ _ => le_trans)
    (fun g y => (roundUpIdx_spec (le_quantiles_last g W y)).1) L le_rfl x
  simpa only [Fin.castLE_rfl, id_eq] using hsum.trans (of_decide_eq_true h)

/-- Pointwise upper sandwich: whenever `∑ i, B i (x i) ≤ θ`, `lowerSumROBP` accepts `x`. -/
theorem lowerSumROBP_eval_of_sum_le (B : Fin L → X → ℝ) (θ : ℝ) {W : ℕ} (hW : 1 ≤ W)
    (x : Fin L → X) (h : ∑ i : Fin L, B i (x i) ≤ θ) :
    (lowerSumROBP B θ W).eval x = true := by
  rw [lowerSumROBP, ReadOnceProgram.eval, sumROBP_finalState_eq]
  have hsum := quantTable_rel_sum W roundDownIdx B (fun a b => b ≤ a) le_rfl
    (fun _ _ _ hab => add_le_add hab le_rfl) (fun _ _ _ h1 h2 => le_trans h2 h1)
    (fun g y => (roundDownIdx_spec (quantiles_zero_le g hW y)).1) L le_rfl x
  simp only [Fin.castLE_rfl, id_eq] at hsum
  exact decide_eq_true (hsum.trans h)

/-- Direct prefix/suffix splitting equivalence for `Fin L → X` at cut `m ≤ L`. -/
@[expose] def splitPrefixEquiv {m : ℕ} (hm : m ≤ L) :
    (Fin L → X) ≃ (Fin m → X) × (Fin (L - m) → X) where
  toFun x := (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩,
    fun j => x ⟨m + j.val, by have := j.isLt; omega⟩)
  invFun p i :=
    if hi : i.val < m then p.fst ⟨i.val, hi⟩ else p.snd ⟨i.val - m, by have := i.isLt; omega⟩
  left_inv x := funext fun i => by
    have := i.isLt
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
  right_inv p := Prod.ext
    (funext fun i => by simp only [i.isLt, ↓reduceDIte])
    (funext fun j => by
      have := j.isLt
      have hnot : ¬ (m + j.val < m) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left])

private noncomputable def quantHybrid (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) (k : ℕ) (hk : k ≤ L) (x : Fin L → X) : ℝ :=
  (quantTable W round B k hk).fst
    ((quantTable W round B k hk).snd (fun j : Fin k => x (j.castLE hk))) +
  ∑ j : Fin (L - k), B ⟨k + j.val, by omega⟩ (x ⟨k + j.val, by omega⟩)

private theorem quantHybrid_split (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) {k : ℕ} (hk : k < L)
    (p : (Fin (k + 1) → X) × (Fin (L - (k + 1)) → X)) :
    let e := splitPrefixEquiv (X := X) (L := L) hk
    let preSum : (Fin (k + 1) → X) → ℝ := fun u =>
      (quantTable W round B k hk.le).fst ((quantTable W round B k hk.le).snd (Fin.init u)) +
        B ⟨k, hk⟩ (u (Fin.last k))
    let sufSum : (Fin (L - (k + 1)) → X) → ℝ := fun v =>
      ∑ j : Fin (L - (k + 1)), B ⟨k + 1 + j.val, by omega⟩ (v j)
    quantHybrid W round B k hk.le (e.symm p) = preSum p.fst + sufSum p.snd ∧
    quantHybrid W round B (k + 1) hk (e.symm p) =
      quantiles preSum W (round (quantiles preSum W) (preSum p.fst)) + sufSum p.snd := by
  intro e preSum sufSum
  have hsuf : (∑ j : Fin (L - (k + 1)), B ⟨k + 1 + j.val, by omega⟩
      (e.symm p ⟨k + 1 + j.val, by omega⟩)) = sufSum p.snd :=
    sum_congr rfl fun j _ => by simp [e, splitPrefixEquiv, show ¬ k + 1 + j.val ≤ k by omega]
  have htail : (∑ j : Fin (L - k), B ⟨k + j.val, by omega⟩ (e.symm p ⟨k + j.val, by omega⟩)) =
      B ⟨k, hk⟩ (p.fst (Fin.last k)) + sufSum p.snd := by
    rw [← (finCongr (show L - k = (L - (k + 1)) + 1 by omega)).symm.sum_comp, Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) (by simp [e, splitPrefixEquiv, Fin.last]) (sum_congr rfl fun j _ => ?_)
    simp [show (⟨k + (j.val + 1), by omega⟩ : Fin L) = ⟨k + 1 + j.val, by omega⟩ from
        Fin.ext (Nat.add_right_comm k j.val 1),
      e, splitPrefixEquiv, show ¬ k + 1 + j.val ≤ k by omega]
  have hinit : (fun j : Fin k => e.symm p (j.castLE hk.le)) = Fin.init p.fst :=
    funext fun j => dite_eq_left (Nat.lt_succ_of_lt j.isLt)
  have hfull : (fun j : Fin (k + 1) => e.symm p (j.castLE hk)) = p.fst :=
    funext fun j => dite_eq_left j.isLt
  exact ⟨by rw [quantHybrid, hinit, htail, ← add_assoc],
    by rw [quantHybrid, hfull, hsuf, quantTable]⟩

private theorem dens_le_sub_dens_le_of_gap {α : Type*} [Fintype α] (f g : α → ℝ) (θ : ℝ) :
    (dens (univ.filter fun x : α => f x ≤ θ) : ℝ) -
      dens (univ.filter fun x : α => g x ≤ θ) ≤
    dens (univ.filter fun x : α => f x ≤ θ ∧ θ < g x) := by
  simp only [← Fintype.expect_boole, ← expect_sub_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases h1 : f x ≤ θ <;> by_cases h2 : g x ≤ θ <;> grind

private theorem dens_sumROBP_hybrid_gap_le (W : ℕ)
    (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1)) (B : Fin L → X → ℝ) (θ : ℝ) (s : ℝ)
    (P : ℝ → ℝ → ℝ → Prop) [∀ a b c, Decidable (P a b c)]
    (hstep_le : ∀ (f g : (Fin L → X) → ℝ),
      s * ((dens (univ.filter fun x => f x ≤ θ) : ℝ) - dens (univ.filter fun x => g x ≤ θ)) ≤
        dens (univ.filter fun x => P (f x) (g x) θ))
    (hshift : ∀ a b c : ℝ, P (a + c) (b + c) θ ↔ P a b (θ - c))
    (hgap : ∀ {k : ℕ} (preSum : (Fin (k + 1) → X) → ℝ) (u : ℝ),
      (dens (univ.filter fun x : Fin (k + 1) → X =>
        P (preSum x) (quantiles preSum W (round (quantiles preSum W) (preSum x))) u) : ℝ) ≤
      1 / (W : ℝ)) :
    s * ((dens (univ.filter fun x : Fin L → X => ∑ i, B i (x i) ≤ θ) : ℝ) -
      dens (univ.filter fun x : Fin L → X => (sumROBP W round B θ).eval x = true)) ≤
    (L : ℝ) / (W : ℝ) := by
  have htel : ∀ (k : ℕ) (hk : k ≤ L),
      s * ((dens (univ.filter fun x : Fin L → X => quantHybrid W round B 0 (Nat.zero_le L) x ≤ θ) :
          ℝ) -
        dens (univ.filter fun x : Fin L → X => quantHybrid W round B k hk x ≤ θ)) ≤
      (k : ℝ) / (W : ℝ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hstep : s * ((dens (univ.filter fun x : Fin L → X =>
            quantHybrid W round B k (Nat.le_of_succ_le hk) x ≤ θ) : ℝ) -
          dens (univ.filter fun x : Fin L → X => quantHybrid W round B (k + 1) hk x ≤ θ)) ≤
          1 / (W : ℝ) := by
        refine (hstep_le _ _).trans ?_
        let preSum (u : Fin (k + 1) → X) :=
          (quantTable W round B k (Nat.le_of_succ_le hk)).fst
            ((quantTable W round B k (Nat.le_of_succ_le hk)).snd (Fin.init u)) +
          B ⟨k, hk⟩ (u (Fin.last k))
        let sufSum (v : Fin (L - (k + 1)) → X) :=
          ∑ j : Fin (L - (k + 1)), B ⟨k + 1 + j.val, by omega⟩ (v j)
        rw [← Fintype.expect_boole,
          ← Fintype.expect_equiv (splitPrefixEquiv (X := X) (L := L) hk).symm
            (fun p => if P (preSum p.1)
              (quantiles preSum W (round (quantiles preSum W) (preSum p.1))) (θ - sufSum p.2)
              then (1 : ℝ) else 0) _
            (fun p => by
              obtain ⟨ha, hb⟩ := quantHybrid_split W round B hk p
              rw [ha, hb]
              exact if_congr (hshift _ _ _).symm rfl rfl),
          Fintype.expect_prod_type, expect_comm]
        refine expect_le univ_nonempty fun v _ => ?_
        rw [Fintype.expect_boole]
        exact hgap preSum (θ - sufSum v)
      linarith [ih (Nat.le_of_succ_le hk),
        show ((k + 1 : ℕ) : ℝ) / (W : ℝ) = (k : ℝ) / (W : ℝ) + 1 / (W : ℝ) by
          rw [Nat.cast_add, Nat.cast_one, add_div]]
  have h0 : (fun x : Fin L → X => quantHybrid W round B 0 (Nat.zero_le L) x) =
      fun x => ∑ i, B i (x i) := funext fun x => by simp [quantHybrid, quantTable]
  have hL : (univ.filter fun x : Fin L → X => quantHybrid W round B L le_rfl x ≤ θ) =
      univ.filter fun x : Fin L → X => (sumROBP W round B θ).eval x = true := by
    ext x
    have hzero : (∑ j : Fin (L - L), B ⟨L + j.val, by omega⟩ (x ⟨L + j.val, by omega⟩)) = 0 :=
      sum_eq_zero fun j _ => absurd j.isLt (by omega)
    simp only [mem_filter, mem_univ, true_and, ReadOnceProgram.eval, sumROBP_finalState_eq]
    simp only [quantHybrid, hzero, add_zero, Fin.castLE_rfl, id_eq, sumROBP, decide_eq_true_eq]
  simpa only [h0, hL] using htel L le_rfl

/-- Inductive hybrid gap for `upperSumROBP`:
`Pr[∑ B ≤ θ] - Pr[upperSumROBP = true] ≤ L / W`. -/
private theorem dens_sum_le_sub_upperSumROBP_le (B : Fin L → X → ℝ) (θ : ℝ) {W : ℕ} (hW : 1 ≤ W) :
    (dens {x : Fin L → X | ∑ i, B i (x i) ≤ θ} : ℝ) -
      dens {x : Fin L → X | (upperSumROBP B θ W).eval x = true} ≤ (L : ℝ) / (W : ℝ) := by
  rw [show upperSumROBP B θ W = sumROBP W roundUpIdx B θ from rfl]
  simpa only [one_mul] using dens_sumROBP_hybrid_gap_le W roundUpIdx B θ 1
    (fun a b t => a ≤ t ∧ t < b)
    (fun f g => (one_mul _ : (1 : ℝ) * _ = _).symm ▸ dens_le_sub_dens_le_of_gap f g θ)
    (fun _ _ _ => by constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩)
    (fun g u => roundUpIdx_dens_gap_le g hW u)

/-- Inductive hybrid gap for `lowerSumROBP`:
`Pr[lowerSumROBP = true] - Pr[∑ B ≤ θ] ≤ L / W`. -/
private theorem dens_lowerSumROBP_sub_sum_le_le (B : Fin L → X → ℝ) (θ : ℝ) {W : ℕ} (hW : 1 ≤ W) :
    (dens {x : Fin L → X | (lowerSumROBP B θ W).eval x = true} : ℝ) -
      dens {x : Fin L → X | ∑ i, B i (x i) ≤ θ} ≤ (L : ℝ) / (W : ℝ) := by
  rw [show lowerSumROBP B θ W = sumROBP W roundDownIdx B θ from rfl]
  simpa only [neg_one_mul, neg_sub] using dens_sumROBP_hybrid_gap_le W roundDownIdx B θ (-1)
    (fun a b t => b ≤ t ∧ t < a)
    (fun f g => (neg_one_mul _ : (-1 : ℝ) * _ = _).symm ▸ (neg_sub (_ : ℝ) _).symm ▸
      dens_le_sub_dens_le_of_gap g f θ)
    (fun _ _ _ => by constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩)
    (fun g u => roundDownIdx_dens_gap_le g hW u)

/-- Total sandwich gap between `lowerSumROBP` and `upperSumROBP` is at most `2 * L / W`. -/
theorem dens_lowerSumROBP_sub_upperSumROBP_le (B : Fin L → X → ℝ) (θ : ℝ) {W : ℕ} (hW : 1 ≤ W) :
    (dens {x : Fin L → X | (lowerSumROBP B θ W).eval x = true} : ℝ) -
      dens {x : Fin L → X | (upperSumROBP B θ W).eval x = true} ≤ 2 * (L : ℝ) / (W : ℝ) := by
  linarith [dens_sum_le_sub_upperSumROBP_le B θ hW, dens_lowerSumROBP_sub_sum_le_le B θ hW,
    show 2 * (L : ℝ) / (W : ℝ) = (L : ℝ) / (W : ℝ) + (L : ℝ) / (W : ℝ) by rw [two_mul, add_div]]

/-- **Sandwiching ROBP transfer for additive real thresholds**: any generator `G` that `η`-fools
width-`(W + 1)` ROBPs of length `L` over `X` fools every threshold test `∑ i, B i (x i) ≤ θ`
(with arbitrary real `B i`) up to error `L / W + η`. -/
theorem abs_dens_sum_le_sub_of_robp_fool {Seed : Type*} [Fintype Seed]
    (G : Seed → Fin L → X) {W : ℕ} (hW : 1 ≤ W) {η : ℝ}
    (hG : ∀ P : ReadOnceProgram L (Fin (W + 1)) X,
      |(dens {s : Seed | P.eval (G s) = true} : ℝ) -
        dens {x : Fin L → X | P.eval x = true}| ≤ η)
    (B : Fin L → X → ℝ) (θ : ℝ) :
    |(dens {s : Seed | ∑ i, B i (G s i) ≤ θ} : ℝ) -
      dens {x : Fin L → X | ∑ i, B i (x i) ≤ θ}| ≤ (L : ℝ) / (W : ℝ) + η := by
  classical
  have hdU : (dens {s : Seed | (upperSumROBP B θ W).eval (G s) = true} : ℝ) ≤
      dens {s : Seed | ∑ i, B i (G s i) ≤ θ} :=
    NNRat.cast_le.mpr <| dens_le_dens fun s hs =>
      mem_filter.mpr ⟨mem_univ _, sum_le_of_upperSumROBP_eval B θ W (G s) (mem_filter.mp hs).2⟩
  have hdL : (dens {s : Seed | ∑ i, B i (G s i) ≤ θ} : ℝ) ≤
      dens {s : Seed | (lowerSumROBP B θ W).eval (G s) = true} :=
    NNRat.cast_le.mpr <| dens_le_dens fun s hs =>
      mem_filter.mpr ⟨mem_univ _, lowerSumROBP_eval_of_sum_le B θ hW (G s) (mem_filter.mp hs).2⟩
  exact abs_le.mpr
    ⟨by linarith [(abs_le.mp (hG (upperSumROBP B θ W))).1, dens_sum_le_sub_upperSumROBP_le B θ hW],
     by linarith [(abs_le.mp (hG (lowerSumROBP B θ W))).2, dens_lowerSumROBP_sub_sum_le_le B θ hW]⟩

end InductiveLayers

end QuantileROBP

end Cslib.Circuits.Boolean.WeightedThreshold
