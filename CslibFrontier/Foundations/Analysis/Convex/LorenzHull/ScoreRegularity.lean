/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.Basic

/-!
# Potential-Descent Score-Regularity Core

Formalizes the quadratic potential-descent grid-score regularity construction from Steinberger and
Zhang ([SteinbergerZhang2026], Section 8, Lemma 6, pp. 6–7): starting from the constant zero score
on `{0, 1/m, …, 1}`, iterating saturated `±1/m` updates along violating tests or score thresholds
terminates in strictly fewer than `m ^ 2` steps and yields a pushforward Lorenz hull dominating
every test's acceptance pair (and their convex hull) within `errBox (4 / m)`.

## Main definitions

* `Cslib.Analysis.Convex.LorenzHull.mixDist`, `condLik`: equal-weight mixture `(P + Q) / 2` and
  conditional likelihood `Q / (P + Q)`.
* `Cslib.Analysis.Convex.LorenzHull.ScoreUpdateStep`, `applyScoreStep`, `evalScoreTrace`,
  `gridScore`, `ScoreTraceUses`, `scorePotential`: integer-grid score update traces and the
  quadratic potential `Φ(p) = E_μ[(ρ - p)^2]`.

## Main results

* `Cslib.Analysis.Convex.LorenzHull.exists_regular_grid_score_hull`: Lemma 6 (Section 8, pp. 6–7).

## References

* [J. Steinberger and Z. Zhang, *Products of Distinguisher Hulls*][SteinbergerZhang2026],
  arXiv:2611.26169v2 [cs.CC], 22 November 2026, Section 8, Lemma 6, pp. 6–7.
-/

public section

open scoped BigOperators Pointwise
open Cslib.Probability

namespace Cslib.Analysis.Convex.LorenzHull

/-- Equal-weight mixture `(P + Q) / 2` of two finite distributions ([SteinbergerZhang2026],
Section 8, p. 6). -/
noncomputable def mixDist {α : Type*} [Fintype α] (P Q : FinDist ℝ α) : FinDist ℝ α where
  pmf x := (P.pmf x + Q.pmf x) / 2
  nonneg x := by linarith [P.nonneg x, Q.nonneg x]
  sum_eq_one := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, P.sum_eq_one, Q.sum_eq_one]
    norm_num

/-- Unfolding lemma for the point mass of `mixDist`. -/
@[simp, scoped grind =]
theorem mixDist_pmf {α : Type*} [Fintype α] (P Q : FinDist ℝ α) (x : α) :
    (mixDist P Q).pmf x = (P.pmf x + Q.pmf x) / 2 := by rfl

/-- Conditional likelihood `ρ(x) = Q(x) / (P(x) + Q(x))` on the support of `P + Q`, and `0`
elsewhere ([SteinbergerZhang2026], Section 8, p. 6). -/
@[expose] noncomputable def condLik {α : Type*} [Fintype α] (P Q : FinDist ℝ α) (x : α) : ℝ :=
  if P.pmf x + Q.pmf x = 0 then 0 else Q.pmf x / (P.pmf x + Q.pmf x)

/-- Conditional likelihood lies in `[0, 1]`. -/
theorem condLik_mem_Icc {α : Type*} [Fintype α] (P Q : FinDist ℝ α) (x : α) :
    0 ≤ condLik P Q x ∧ condLik P Q x ≤ 1 := by
  unfold condLik
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < P.pmf x + Q.pmf x :=
      lt_of_le_of_ne (add_nonneg (P.nonneg x) (Q.nonneg x)) (Ne.symm h0)
    exact ⟨div_nonneg (Q.nonneg x) hpos.le, (div_le_one hpos).mpr (by linarith [P.nonneg x])⟩

/-- Likelihood-mixture identity `2 * μ(x) * ρ(x) = Q(x)`. -/
theorem two_mul_mixDist_mul_condLik {α : Type*} [Fintype α] (P Q : FinDist ℝ α) (x : α) :
    2 * (mixDist P Q).pmf x * condLik P Q x = Q.pmf x := by
  simp only [mixDist_pmf, condLik]
  split_ifs with h0
  · have hQ : Q.pmf x = 0 := by linarith [P.nonneg x, Q.nonneg x]
    rw [hQ, mul_zero]
  · field_simp [h0]

/-- Complementary likelihood-mixture identity `2 * μ(x) * (1 - ρ(x)) = P(x)`. -/
theorem two_mul_mixDist_mul_one_sub_condLik {α : Type*} [Fintype α] (P Q : FinDist ℝ α) (x : α) :
    2 * (mixDist P Q).pmf x * (1 - condLik P Q x) = P.pmf x := by
  have hQ := two_mul_mixDist_mul_condLik P Q x
  have hsum : 2 * (mixDist P Q).pmf x = P.pmf x + Q.pmf x := by simp only [mixDist_pmf]; ring
  linarith

/-- Expectation under `Q` expressed via `mixDist` and `condLik`. -/
theorem expect_snd_eq_two_mul_mixDist {α : Type*} [Fintype α] (P Q : FinDist ℝ α) (g : α → ℝ) :
    Q.expect g = 2 * (mixDist P Q).expect (fun x => condLik P Q x * g x) := by
  simp only [FinDist.expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ← mul_assoc, two_mul_mixDist_mul_condLik]

/-- Expectation under `P` expressed via `mixDist` and `1 - condLik`. -/
theorem expect_fst_eq_two_mul_mixDist {α : Type*} [Fintype α] (P Q : FinDist ℝ α) (g : α → ℝ) :
    P.expect g = 2 * (mixDist P Q).expect (fun x => (1 - condLik P Q x) * g x) := by
  simp only [FinDist.expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ← mul_assoc, two_mul_mixDist_mul_one_sub_condLik]

/-- One score-update step in the grid-score potential-descent construction
([SteinbergerZhang2026], Section 8, Lemma 6, pp. 6–7). -/
inductive ScoreUpdateStep (α : Type*) (m : ℕ) where
  /-- Signed step along a base Boolean test `f`. -/
  | base (f : α → Bool) (inc : Bool)
  /-- Signed step along a score threshold (`ge = true` tests `thr ≤ k`, `false` tests `k < thr`). -/
  | threshold (thr : Fin (m + 1)) (ge : Bool) (inc : Bool)

/-- Indicator Boolean test induced by one `ScoreUpdateStep` on the current integer score `k`. -/
@[expose] def ScoreUpdateStep.test {α : Type*} {m : ℕ} (k : α → Fin (m + 1)) :
    ScoreUpdateStep α m → α → Bool
  | .base f _ => f
  | .threshold thr ge _ =>
      fun x => if ge then decide (thr.val ≤ (k x).val) else decide ((k x).val < thr.val)

/-- Sign flag (`true` for `+1/m`, `false` for `-1/m`) of a `ScoreUpdateStep`. -/
@[expose] def ScoreUpdateStep.inc {α : Type*} {m : ℕ} : ScoreUpdateStep α m → Bool
  | .base _ inc => inc
  | .threshold _ _ inc => inc

/-- Apply one saturated integer score update step on `Fin (m + 1)`. -/
@[expose] def applyScoreStep {α : Type*} (m : ℕ) (k : α → Fin (m + 1))
    (step : ScoreUpdateStep α m) (x : α) : Fin (m + 1) :=
  if step.test k x then
    if step.inc then
      ⟨min m ((k x).val + 1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
    else
      ⟨(k x).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (k x).isLt⟩
  else k x

/-- Evaluate a list of score update steps starting from the constant `0` score. -/
@[expose] def evalScoreTrace {α : Type*} (m : ℕ) (steps : List (ScoreUpdateStep α m)) :
    α → Fin (m + 1) :=
  steps.foldl (applyScoreStep m) (fun _ => ⟨0, Nat.zero_lt_succ m⟩)

/-- Real grid score `(k x : ℝ) / m ∈ {0, 1/m, …, 1}` induced by `k : α → Fin (m + 1)`. -/
@[expose] noncomputable def gridScore {α : Type*} (m : ℕ) (k : α → Fin (m + 1)) (x : α) : ℝ :=
  ((k x).val : ℝ) / (m : ℝ)

/-- Predicate asserting every `.base f _` step in a trace belongs to `ℱ`. -/
@[expose] def ScoreTraceUses {α : Type*} {m : ℕ} (ℱ : Finset (α → Bool))
    (steps : List (ScoreUpdateStep α m)) : Prop :=
  ∀ step ∈ steps, match step with
    | .base f _ => f ∈ ℱ
    | .threshold _ _ _ => True

/-- Quadratic potential `Φ(p) = E_μ[(ρ - p)^2]` ([SteinbergerZhang2026], Section 8, p. 6). -/
@[expose] noncomputable def scorePotential {α : Type*} [Fintype α] (P Q : FinDist ℝ α)
    (p : α → ℝ) : ℝ :=
  (mixDist P Q).expect fun x => (condLik P Q x - p x) ^ 2

private theorem gridScore_applyScoreStep {α : Type*} {m : ℕ} (hm : 1 ≤ m)
    (k : α → Fin (m + 1)) (step : ScoreUpdateStep α m) (x : α) :
    gridScore m (applyScoreStep m k step) x =
      max 0 (min 1 (gridScore m k x +
        (if step.inc then (1 : ℝ) else -1) * (1 / (m : ℝ)) *
          (if step.test k x then (1 : ℝ) else 0))) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hk_le : (k x).val ≤ m := Nat.le_of_lt_succ (k x).isLt
  have hk_leR : ((k x).val : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le
  have hcur_lo : 0 ≤ gridScore m k x := div_nonneg (Nat.cast_nonneg _) hmpos.le
  have hcur_hi : gridScore m k x ≤ 1 := (div_le_one hmpos).mpr hk_leR
  unfold gridScore at hcur_lo hcur_hi ⊢
  unfold applyScoreStep
  cases htest : step.test k x
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, min_eq_right hcur_hi,
      max_eq_right hcur_lo]
  · simp only [↓reduceIte, mul_one]
    cases hinc : step.inc
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hkv : (k x).val with
      | zero =>
        have hneg : (0 : ℝ) + -1 * (1 / (m : ℝ)) ≤ 0 := by
          linarith [div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) hmpos.le]
        rw [Nat.zero_sub, Nat.cast_zero, zero_div, min_eq_right (hneg.trans zero_le_one),
          max_eq_left hneg]
      | succ n =>
        have hstep : ((n + 1 - 1 : ℕ) : ℝ) / (m : ℝ) =
            ((n + 1 : ℕ) : ℝ) / (m : ℝ) + -1 * (1 / (m : ℝ)) := by
          rw [Nat.add_sub_cancel]
          push_cast
          field_simp [hmpos.ne']
          ring
        have hlo : 0 ≤ ((n + 1 - 1 : ℕ) : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) hmpos.le
        have hhi : ((n + 1 - 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
          rw [div_le_one hmpos]
          exact_mod_cast (show n + 1 - 1 ≤ m by omega)
        rw [← hstep, min_eq_right hhi, max_eq_right hlo]
    · simp only [↓reduceIte, one_mul]
      by_cases htop : (k x).val = m
      · rw [htop, Nat.min_eq_left (Nat.le_succ m), div_self hmpos.ne']
        have hge : 1 ≤ (1 : ℝ) + 1 / (m : ℝ) := by
          linarith [div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) hmpos.le]
        rw [min_eq_left hge, max_eq_right zero_le_one]
      · have hlt : (k x).val + 1 ≤ m := by omega
        rw [Nat.min_eq_right hlt]
        have hstep : (((k x).val + 1 : ℕ) : ℝ) / (m : ℝ) =
            ((k x).val : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by
          push_cast
          rw [add_div]
        have hlo : 0 ≤ (((k x).val + 1 : ℕ) : ℝ) / (m : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) hmpos.le
        have hhi : (((k x).val + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
          rw [div_le_one hmpos]
          exact_mod_cast hlt
        rw [← hstep, min_eq_right hhi, max_eq_right hlo]

private theorem sq_sub_clip_le {r y : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (r - max 0 (min 1 y)) ^ 2 ≤ (r - y) ^ 2 := by
  rcases le_total y 0 with hy0 | hy0
  · rw [min_eq_right (hy0.trans zero_le_one), max_eq_left hy0]
    nlinarith
  · rcases le_total 1 y with hy1 | hy1
    · rw [min_eq_left hy1, max_eq_right zero_le_one]
      nlinarith
    · rw [min_eq_right hy1, max_eq_right hy0]

private theorem scorePotential_applyScoreStep_lt {α : Type*} [Fintype α]
    (P Q : FinDist ℝ α) {m : ℕ} (hm : 1 ≤ m) (k : α → Fin (m + 1))
    (step : ScoreUpdateStep α m)
    (hviol : 1 / (m : ℝ) <
      (if step.inc then (1 : ℝ) else -1) *
        (mixDist P Q).expect fun x =>
          (condLik P Q x - gridScore m k x) * (if step.test k x then (1 : ℝ) else 0)) :
    scorePotential P Q (gridScore m (applyScoreStep m k step)) <
      scorePotential P Q (gridScore m k) - 1 / (m : ℝ) ^ 2 := by
  set σ : ℝ := if step.inc then (1 : ℝ) else -1
  set ε : ℝ := 1 / (m : ℝ)
  have hσ2 : σ ^ 2 = 1 := by simp only [σ]; cases step.inc <;> norm_num
  have hε0 : 0 < ε := div_pos zero_lt_one (by exact_mod_cast (by omega : 0 < m))
  let g : α → ℝ := fun x => if step.test k x then 1 else 0
  have hclip : scorePotential P Q (gridScore m (applyScoreStep m k step)) ≤
      (mixDist P Q).expect fun x => (condLik P Q x - (gridScore m k x + σ * ε * g x)) ^ 2 := by
    refine (mixDist P Q).expect_mono fun x => ?_
    rw [gridScore_applyScoreStep hm k step x]
    exact sq_sub_clip_le (condLik_mem_Icc P Q x).1 (condLik_mem_Icc P Q x).2
  have hexp :
      (mixDist P Q).expect (fun x => (condLik P Q x - (gridScore m k x + σ * ε * g x)) ^ 2) =
      scorePotential P Q (gridScore m k) -
      2 * ε * (σ * (mixDist P Q).expect (fun x => (condLik P Q x - gridScore m k x) * g x)) +
      ε ^ 2 * (mixDist P Q).expect (fun x => g x ^ 2) := by
    have hpt : ∀ x, (condLik P Q x - (gridScore m k x + σ * ε * g x)) ^ 2 =
        (condLik P Q x - gridScore m k x) ^ 2 -
        2 * ε * σ * ((condLik P Q x - gridScore m k x) * g x) +
        ε ^ 2 * g x ^ 2 := fun x => by
      have h : (condLik P Q x - (gridScore m k x + σ * ε * g x)) ^ 2 =
          (condLik P Q x - gridScore m k x) ^ 2 -
          2 * ε * σ * ((condLik P Q x - gridScore m k x) * g x) +
          σ ^ 2 * ε ^ 2 * g x ^ 2 := by ring
      rw [h, hσ2, one_mul]
    rw [(mixDist P Q).expect_congr hpt, (mixDist P Q).expect_add, (mixDist P Q).expect_sub,
      (mixDist P Q).expect_const_mul, (mixDist P Q).expect_const_mul]
    unfold scorePotential
    ring
  have hg_le : (mixDist P Q).expect (fun x => g x ^ 2) ≤ 1 := by
    calc (mixDist P Q).expect (fun x => g x ^ 2)
        ≤ (mixDist P Q).expect (fun _ => (1 : ℝ)) :=
          (mixDist P Q).expect_mono fun x => by
            dsimp only [g]; cases step.test k x <;> norm_num
      _ = 1 := (mixDist P Q).expect_const 1
  have hε2 : ε ^ 2 = 1 / (m : ℝ) ^ 2 := by simp only [ε, one_div, inv_pow]
  nlinarith [sq_nonneg ε]

private theorem exists_violating_scoreStep {α : Type*} [Fintype α]
    (P Q : FinDist ℝ α) (ℱ : Finset (α → Bool)) {m : ℕ} (k : α → Fin (m + 1))
    (hnot : ¬(
      (∀ f ∈ ℱ,
        |(mixDist P Q).expect (fun x => (condLik P Q x - gridScore m k x) *
          (if f x then 1 else 0))| ≤ 1 / (m : ℝ)) ∧
      (∀ thr : Fin (m + 1),
        |(mixDist P Q).expect (fun x => (condLik P Q x - gridScore m k x) *
          (if thr.val ≤ (k x).val then 1 else 0))| ≤ 1 / (m : ℝ)) ∧
      (∀ thr : Fin (m + 1),
        |(mixDist P Q).expect (fun x => (condLik P Q x - gridScore m k x) *
          (if (k x).val < thr.val then 1 else 0))| ≤ 1 / (m : ℝ)))) :
    ∃ step : ScoreUpdateStep α m,
      ScoreTraceUses ℱ [step] ∧
      1 / (m : ℝ) <
        (if step.inc then (1 : ℝ) else -1) *
          (mixDist P Q).expect fun x =>
            (condLik P Q x - gridScore m k x) * (if step.test k x then (1 : ℝ) else 0) := by
  have hchoose : ∀ (g : α → Bool),
      1 / (m : ℝ) <
        |(mixDist P Q).expect (fun x => (condLik P Q x - gridScore m k x) *
          (if g x then 1 else 0))| →
      ∃ inc : Bool, 1 / (m : ℝ) < (if inc then (1 : ℝ) else -1) *
        (mixDist P Q).expect (fun x => (condLik P Q x - gridScore m k x) *
          (if g x then 1 else 0)) := by
    intro g hg
    by_cases hnn : 0 ≤ (mixDist P Q).expect
        (fun x => (condLik P Q x - gridScore m k x) * (if g x then 1 else 0))
    · exact ⟨true, by simpa only [↓reduceIte, one_mul, abs_of_nonneg hnn] using hg⟩
    · exact ⟨false, by
        rw [abs_of_neg (lt_of_not_ge hnn)] at hg
        simpa only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] using hg⟩
  have hthr : ∀ (thr : Fin (m + 1)) (ge : Bool),
      1 / (m : ℝ) <
        |(mixDist P Q).expect (fun x => (condLik P Q x - gridScore m k x) *
          (if ScoreUpdateStep.test k (.threshold thr ge true) x then 1 else 0))| →
      ∃ step : ScoreUpdateStep α m, ScoreTraceUses ℱ [step] ∧
        1 / (m : ℝ) < (if step.inc then (1 : ℝ) else -1) *
          (mixDist P Q).expect (fun x => (condLik P Q x - gridScore m k x) *
            (if step.test k x then 1 else 0)) := by
    intro thr ge hviol
    obtain ⟨inc, hinc⟩ := hchoose (ScoreUpdateStep.test k (.threshold thr ge true)) hviol
    refine ⟨.threshold thr ge inc, fun s hs => by
      simp only [List.mem_singleton] at hs; subst hs; trivial, hinc⟩
  simp only [not_and_or, not_forall, not_le] at hnot
  rcases hnot with ⟨f, hf, hviol⟩ | ⟨thr, hviol⟩ | ⟨thr, hviol⟩
  · obtain ⟨inc, hinc⟩ := hchoose f hviol
    exact ⟨.base f inc, fun s hs => by
      simp only [List.mem_singleton] at hs; subst hs; exact hf, hinc⟩
  · refine hthr thr true ?_
    have heq : (mixDist P Q).expect (fun x => (condLik P Q x - gridScore m k x) *
        if ScoreUpdateStep.test k (.threshold thr true true) x = true then 1 else 0) =
      (mixDist P Q).expect (fun x => (condLik P Q x - gridScore m k x) *
        if thr.val ≤ (k x).val then 1 else 0) :=
      (mixDist P Q).expect_congr fun x => by
        by_cases hx : thr.val ≤ (k x).val <;>
          simp only [ScoreUpdateStep.test, hx, decide_true, decide_false,
            Bool.false_eq_true, ↓reduceIte]
    rwa [heq]
  · refine hthr thr false ?_
    have heq : (mixDist P Q).expect (fun x => (condLik P Q x - gridScore m k x) *
        if ScoreUpdateStep.test k (.threshold thr false true) x = true then 1 else 0) =
      (mixDist P Q).expect (fun x => (condLik P Q x - gridScore m k x) *
        if (k x).val < thr.val then 1 else 0) :=
      (mixDist P Q).expect_congr fun x => by
        by_cases hx : (k x).val < thr.val <;>
          simp only [ScoreUpdateStep.test, hx, decide_true, decide_false,
            Bool.false_eq_true, ↓reduceIte]
    rwa [heq]

private theorem exists_regular_grid_score_trace {α : Type*} [Fintype α]
    (P Q : FinDist ℝ α) (ℱ : Finset (α → Bool)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ steps : List (ScoreUpdateStep α m),
      steps.length < m ^ 2 ∧
      ScoreTraceUses ℱ steps ∧
      let k := evalScoreTrace m steps
      let p := gridScore m k
      (∀ f ∈ ℱ,
        |(mixDist P Q).expect (fun x => (condLik P Q x - p x) * (if f x then 1 else 0))| ≤
          1 / (m : ℝ)) ∧
      (∀ thr : Fin (m + 1),
        |(mixDist P Q).expect (fun x =>
            (condLik P Q x - p x) * (if thr.val ≤ (k x).val then 1 else 0))| ≤ 1 / (m : ℝ)) ∧
      (∀ thr : Fin (m + 1),
        |(mixDist P Q).expect (fun x =>
            (condLik P Q x - p x) * (if (k x).val < thr.val then 1 else 0))| ≤ 1 / (m : ℝ)) := by
  classical
  have hm2pos : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    positivity
  have hloop : ∀ fuel : ℕ, ∀ steps : List (ScoreUpdateStep α m),
      steps.length + fuel = m ^ 2 →
      ScoreTraceUses ℱ steps →
      (steps.length = 0 → scorePotential P Q (gridScore m (evalScoreTrace m steps)) ≤ 1) →
      (0 < steps.length →
        scorePotential P Q (gridScore m (evalScoreTrace m steps)) +
          (steps.length : ℝ) / (m : ℝ) ^ 2 < 1) →
      ∃ steps' : List (ScoreUpdateStep α m),
        steps'.length < m ^ 2 ∧
        ScoreTraceUses ℱ steps' ∧
        let k := evalScoreTrace m steps'
        let p := gridScore m k
        (∀ f ∈ ℱ,
          |(mixDist P Q).expect (fun x => (condLik P Q x - p x) * (if f x then 1 else 0))| ≤
            1 / (m : ℝ)) ∧
        (∀ thr : Fin (m + 1),
          |(mixDist P Q).expect (fun x =>
              (condLik P Q x - p x) * (if thr.val ≤ (k x).val then 1 else 0))| ≤ 1 / (m : ℝ)) ∧
        (∀ thr : Fin (m + 1),
          |(mixDist P Q).expect (fun x =>
              (condLik P Q x - p x) * (if (k x).val < thr.val then 1 else 0))| ≤ 1 / (m : ℝ)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro steps hlen _ _ hlt
      exfalso
      have hpos : 0 < steps.length := by
        have : 1 ≤ m ^ 2 := by nlinarith
        omega
      have h1 := hlt hpos
      have hlenR : (steps.length : ℝ) / (m : ℝ) ^ 2 = 1 := by
        have hlen' : steps.length = m ^ 2 := by omega
        rw [hlen', Nat.cast_pow, div_self hm2pos.ne']
      have hpot0 : 0 ≤ scorePotential P Q (gridScore m (evalScoreTrace m steps)) :=
        (mixDist P Q).expect_nonneg fun x => sq_nonneg _
      linarith
    | succ fuel ih =>
      intro steps hlen huses h0 hlt
      let k := evalScoreTrace m steps
      let p := gridScore m k
      by_cases hok :
          (∀ f ∈ ℱ,
            |(mixDist P Q).expect (fun x => (condLik P Q x - p x) * (if f x then 1 else 0))| ≤
              1 / (m : ℝ)) ∧
          (∀ thr : Fin (m + 1),
            |(mixDist P Q).expect (fun x =>
                (condLik P Q x - p x) * (if thr.val ≤ (k x).val then 1 else 0))| ≤ 1 / (m : ℝ)) ∧
          (∀ thr : Fin (m + 1),
            |(mixDist P Q).expect (fun x =>
                (condLik P Q x - p x) * (if (k x).val < thr.val then 1 else 0))| ≤ 1 / (m : ℝ))
      · exact ⟨steps, by omega, huses, hok⟩
      · obtain ⟨step, hstep_uses, hstep_viol⟩ := exists_violating_scoreStep P Q ℱ k hok
        let steps1 := steps ++ [step]
        have heval1 : evalScoreTrace m steps1 = applyScoreStep m k step := by
          simp only [evalScoreTrace, steps1, List.foldl_append, List.foldl_cons, List.foldl_nil, k]
        have hdrop := scorePotential_applyScoreStep_lt P Q hm k step hstep_viol
        rw [← heval1] at hdrop
        refine ih steps1 (by simp only [steps1, List.length_append, List.length_singleton]; omega)
          (fun s hs => by
            rcases List.mem_append.mp hs with hs1 | hs2
            · exact huses s hs1
            · exact hstep_uses s hs2)
          (fun hzero => by
            simp only [steps1, List.length_append, List.length_singleton] at hzero; omega)
          (fun _ => ?_)
        have hprev : scorePotential P Q p + (steps.length : ℝ) / (m : ℝ) ^ 2 ≤ 1 := by
          by_cases h0len : steps.length = 0
          · rw [h0len, Nat.cast_zero, zero_div, add_zero]
            exact h0 h0len
          · exact (hlt (Nat.pos_of_ne_zero h0len)).le
        have hlen1 : (steps1.length : ℝ) / (m : ℝ) ^ 2 =
            (steps.length : ℝ) / (m : ℝ) ^ 2 + 1 / (m : ℝ) ^ 2 := by
          simp only [steps1, List.length_append, List.length_singleton, Nat.cast_add,
            Nat.cast_one, add_div]
        rw [hlen1]
        linarith
  exact hloop (m ^ 2) [] (by simp only [List.length_nil, zero_add]) (fun _ h => nomatch h)
    (fun _ => by
      have hp0 : gridScore m (evalScoreTrace (α := α) m []) = fun _ => 0 := by
        ext x
        simp only [gridScore, evalScoreTrace, List.foldl_nil, Nat.cast_zero, zero_div]
      rw [hp0]
      calc scorePotential P Q (fun _ => 0)
          ≤ (mixDist P Q).expect (fun _ => (1 : ℝ)) :=
            (mixDist P Q).expect_mono fun x => by
              have hr := condLik_mem_Icc P Q x
              rw [sub_zero]
              nlinarith
        _ = 1 := (mixDist P Q).expect_const 1)
    (fun h => by simp only [List.length_nil] at h; omega)

/-- Unified mixed-sign quadrant support bound for a regular grid score: `σ = 1` handles the
direction `(-a, b)` via upper score thresholds `thr ≤ k`, and `σ = -1` handles `(a, -b)` via lower
score thresholds `k < thr`. -/
private theorem regular_score_quadrant_dot_le {α : Type*} [Fintype α]
    (P Q : FinDist ℝ α) {m : ℕ} (hm : 1 ≤ m) (k : α → Fin (m + 1)) (f : α → Bool)
    {a b : ℝ} (hb : 0 ≤ b) (hab : a + b = 1) (ge : Bool)
    (hcorrF : |(mixDist P Q).expect (fun x =>
      (condLik P Q x - gridScore m k x) * (if f x then 1 else 0))| ≤ 1 / (m : ℝ))
    (hcorrT : ∀ thr : Fin (m + 1), |(mixDist P Q).expect (fun x =>
      (condLik P Q x - gridScore m k x) *
        (if (if ge then decide (thr.val ≤ (k x).val) else decide ((k x).val < thr.val)) then 1
          else 0))| ≤ 1 / (m : ℝ)) :
    let u : ℝ × ℝ := if ge then (-a, b) else (a, -b)
    dot2 u (P.probBool f, Q.probBool f) ≤
      (distLorenzPolygon (P.map k) (Q.map k)).supportFn u + 4 / (m : ℝ) := by
  intro u
  set p := gridScore m k
  set L := distLorenzPolygon (P.map k) (Q.map k)
  set σ : ℝ := if ge then 1 else -1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hceil_le : ⌈(m : ℝ) * a⌉₊ ≤ m := Nat.ceil_le.mpr (by nlinarith)
  let thr : Fin (m + 1) := ⟨⌈(m : ℝ) * a⌉₊, Nat.lt_succ_of_le hceil_le⟩
  have hthr_iff : ∀ x, a ≤ p x ↔ thr.val ≤ (k x).val := fun x => by
    simp only [p, gridScore, thr, le_div_iff₀ hmpos, mul_comm a (m : ℝ)]
    exact ⟨fun h => Nat.ceil_le.mpr h, fun h => (Nat.le_ceil _).trans (by exact_mod_cast h)⟩
  have hdot_pair : ∀ h : α → ℝ,
      dot2 u (P.expect h, Q.expect h) =
        2 * (mixDist P Q).expect fun x => σ * (condLik P Q x - a) * h x := by
    intro h
    simp only [dot2_def]
    rw [expect_fst_eq_two_mul_mixDist P Q, expect_snd_eq_two_mul_mixDist P Q]
    have hpt : ∀ x, u.1 * ((1 - condLik P Q x) * h x) + u.2 * (condLik P Q x * h x) =
        σ * (condLik P Q x - a) * h x := fun x => by
      cases ge
      · simp only [u, σ, Bool.false_eq_true, ↓reduceIte]
        linear_combination -(condLik P Q x * h x) * hab
      · simp only [u, σ, ↓reduceIte]
        linear_combination (condLik P Q x * h x) * hab
    have hlin := (mixDist P Q).expect_congr hpt
    rw [(mixDist P Q).expect_add, (mixDist P Q).expect_const_mul,
      (mixDist P Q).expect_const_mul] at hlin
    linarith
  have hlhs : dot2 u (P.probBool f, Q.probBool f) =
      2 * (mixDist P Q).expect fun x => σ * (condLik P Q x - a) * (if f x then 1 else 0) := by
    rw [P.probBool_eq_expect_ite, Q.probBool_eq_expect_ite]
    exact hdot_pair _
  let g : Fin (m + 1) → ℝ := fun j =>
    if (if ge then decide (thr.val ≤ j.val) else decide (j.val < thr.val)) then 1 else 0
  have hg_mem : (P.expect (fun x => g (k x)), Q.expect (fun x => g (k x))) ∈ L.hull := by
    rw [← P.expect_map k g, ← Q.expect_map k g]
    exact expect_pair_mem_distLorenzPolygon (P.map k) (Q.map k) fun j => by
      dsimp only [g]; split_ifs <;> norm_num
  have hg_dot : dot2 u (P.expect (fun x => g (k x)), Q.expect (fun x => g (k x))) =
      2 * (mixDist P Q).expect (fun x => max 0 (σ * (p x - a))) +
      2 * σ * (mixDist P Q).expect (fun x => (condLik P Q x - p x) * g (k x)) := by
    rw [hdot_pair (fun x => g (k x))]
    have hpt : ∀ x, σ * (condLik P Q x - a) * g (k x) =
        max 0 (σ * (p x - a)) + σ * ((condLik P Q x - p x) * g (k x)) := by
      intro x
      cases ge
      · dsimp only [g, σ]
        by_cases hx : (k x).val < thr.val
        · have hpa : p x < a := lt_of_not_ge fun h => (not_le_of_gt hx) ((hthr_iff x).mp h)
          simp only [Bool.false_eq_true, ↓reduceIte, hx, decide_true, mul_one,
            max_eq_right (show (0 : ℝ) ≤ -1 * (p x - a) by linarith)]
          ring
        · have hpa : a ≤ p x := (hthr_iff x).mpr (not_lt.mp hx)
          simp only [Bool.false_eq_true, ↓reduceIte, hx, decide_false, mul_zero, add_zero,
            max_eq_left (show (-1 : ℝ) * (p x - a) ≤ 0 by linarith)]
      · dsimp only [g, σ]
        by_cases hx : thr.val ≤ (k x).val
        · have hpa : a ≤ p x := (hthr_iff x).mpr hx
          simp only [↓reduceIte, hx, decide_true, one_mul, mul_one,
            max_eq_right (sub_nonneg.mpr hpa)]
          ring
        · have hpa : p x < a := lt_of_not_ge fun h => hx ((hthr_iff x).mp h)
          simp only [↓reduceIte, hx, decide_false, Bool.false_eq_true, one_mul, mul_zero,
            add_zero, max_eq_left (sub_nonpos.mpr hpa.le)]
    rw [(mixDist P Q).expect_congr hpt, (mixDist P Q).expect_add, (mixDist P Q).expect_const_mul]
    ring
  have hup : (mixDist P Q).expect (fun x => σ * (condLik P Q x - a) * (if f x then 1 else 0)) ≤
      (mixDist P Q).expect (fun x => max 0 (σ * (p x - a))) + 1 / (m : ℝ) := by
    have hsplit : (mixDist P Q).expect (fun x => σ * (condLik P Q x - a) * (if f x then 1 else 0)) =
        (mixDist P Q).expect (fun x => σ * (p x - a) * (if f x then 1 else 0)) +
        σ * (mixDist P Q).expect (fun x => (condLik P Q x - p x) * (if f x then 1 else 0)) := by
      rw [← (mixDist P Q).expect_const_mul, ← (mixDist P Q).expect_add]
      exact (mixDist P Q).expect_congr fun x => by ring
    have hle_max : (mixDist P Q).expect (fun x => σ * (p x - a) * (if f x then 1 else 0)) ≤
        (mixDist P Q).expect (fun x => max 0 (σ * (p x - a))) :=
      (mixDist P Q).expect_mono fun x => by
        cases f x
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, le_max_left]
        · simp only [↓reduceIte, mul_one, le_max_right]
    have hcf := abs_le.mp hcorrF
    cases ge <;> simp only [σ, Bool.false_eq_true, ↓reduceIte] at hsplit hle_max ⊢ <;> linarith
  have hct := abs_le.mp (hcorrT thr)
  have hsup := L.dot2_le_supportFn hg_mem u
  have h4m : 4 / (m : ℝ) = 4 * (1 / (m : ℝ)) := by ring
  dsimp only [g] at hg_dot hsup
  cases ge <;> simp only [σ, Bool.false_eq_true, ↓reduceIte] at hlhs hg_dot hup hct hsup ⊢ <;>
    linarith

private theorem dot2_le_supportFn_of_unit_quadrants (L : LorenzPolygon) {r : ℝ × ℝ}
    (hr : 0 ≤ r.1 ∧ r.1 ≤ 1 ∧ 0 ≤ r.2 ∧ r.2 ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hunit : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      dot2 (-a, b) r ≤ L.supportFn (-a, b) + δ ∧
      dot2 (a, -b) r ≤ L.supportFn (a, -b) + δ)
    (u : ℝ × ℝ) : dot2 u r ≤ L.supportFn u + δ * l1Norm u := by
  by_cases hu0 : l1Norm u = 0
  · have hu1 : u.1 = 0 := abs_eq_zero.mp (by
      simp only [l1Norm_def] at hu0; linarith [abs_nonneg u.1, abs_nonneg u.2])
    have hu2 : u.2 = 0 := abs_eq_zero.mp (by
      simp only [l1Norm_def] at hu0; linarith [abs_nonneg u.1, abs_nonneg u.2])
    simp only [dot2_def, hu1, hu2, zero_mul, add_zero, l1Norm_def, abs_zero, mul_zero]
    exact Finset.sum_nonneg fun i _ => le_max_left _ _
  · have hl1pos : 0 < l1Norm u :=
      lt_of_le_of_ne (add_nonneg (abs_nonneg u.1) (abs_nonneg u.2)) (Ne.symm hu0)
    have hscale : ∀ (v : ℝ × ℝ), u = l1Norm u • v → dot2 v r ≤ L.supportFn v + δ →
        dot2 u r ≤ L.supportFn u + δ * l1Norm u := by
      intro v huv hbd
      have hdot : dot2 u r = l1Norm u * dot2 v r := by
        conv_lhs => rw [huv]
        simp only [dot2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hsup : L.supportFn u = l1Norm u * L.supportFn v := by
        conv_lhs => rw [huv]
        exact L.supportFn_smul hl1pos.le v
      rw [hdot, hsup]
      nlinarith
    rcases le_total 0 u.1 with hu1 | hu1 <;> rcases le_total 0 u.2 with hu2 | hu2
    · have h1 := L.dot2_le_supportFn L.one_mem_hull u
      simp only [dot2_def, mul_one] at h1 ⊢
      nlinarith [mul_nonneg hδ hl1pos.le]
    · set a : ℝ := u.1 / l1Norm u
      set b : ℝ := (-u.2) / l1Norm u
      have hab : a + b = 1 := by
        simp only [a, b, l1Norm_def, abs_of_nonneg hu1, abs_of_nonpos hu2, ← add_div]
        exact div_self (by
          simpa only [l1Norm_def, abs_of_nonneg hu1, abs_of_nonpos hu2] using hl1pos.ne')
      refine hscale (a, -b) ?_ (hunit a b (div_nonneg hu1 hl1pos.le)
        (div_nonneg (by linarith) hl1pos.le) hab).2
      ext
      · simp only [Prod.smul_fst, smul_eq_mul, a, mul_div_cancel₀ _ hl1pos.ne']
      · simp only [Prod.smul_snd, smul_eq_mul, b, mul_neg, mul_div_cancel₀ _ hl1pos.ne', neg_neg]
    · set a : ℝ := (-u.1) / l1Norm u
      set b : ℝ := u.2 / l1Norm u
      have hab : a + b = 1 := by
        simp only [a, b, l1Norm_def, abs_of_nonpos hu1, abs_of_nonneg hu2, ← add_div]
        exact div_self (by
          simpa only [l1Norm_def, abs_of_nonpos hu1, abs_of_nonneg hu2] using hl1pos.ne')
      refine hscale (-a, b) ?_ (hunit a b (div_nonneg (by linarith) hl1pos.le)
        (div_nonneg hu2 hl1pos.le) hab).1
      ext
      · simp only [Prod.smul_fst, smul_eq_mul, a, mul_neg, mul_div_cancel₀ _ hl1pos.ne', neg_neg]
      · simp only [Prod.smul_snd, smul_eq_mul, b, mul_div_cancel₀ _ hl1pos.ne']
    · have h0 := L.dot2_le_supportFn L.zero_mem_hull u
      simp only [dot2_def, mul_zero, add_zero] at h0 ⊢
      nlinarith [mul_nonneg hδ hl1pos.le]

/-- Lemma 6 (Potential-descent score-regularity core, [SteinbergerZhang2026], Section 8, pp. 6–7):
given finite distributions `P, Q`, a finite test family `ℱ`, and `m ≥ 1`, there exists an explicit
score-update trace `steps` of length strictly less than `m ^ 2` (using only base tests from `ℱ`
and score thresholds) whose integer grid score `k : α → Fin (m + 1)` has residual correlation at
most `1 / m` against all `f ∈ ℱ` and all score thresholds, and whose pushforward Lorenz hull
`LH(k_* P, k_* Q)` dominates the acceptance pairs (and convex hull) of `ℱ` within
`errBox (4 / m)`. Including lower-threshold (`ge = false`, `k < thr`) steps alongside
upper-threshold steps permits arbitrary finite `ℱ` without assuming complement closure. -/
theorem exists_regular_grid_score_hull {α : Type*} [Fintype α]
    (P Q : FinDist ℝ α) (ℱ : Finset (α → Bool)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ steps : List (ScoreUpdateStep α m),
      steps.length < m ^ 2 ∧
      ScoreTraceUses ℱ steps ∧
      let k := evalScoreTrace m steps
      let p := gridScore m k
      let L := distLorenzPolygon (P.map k) (Q.map k)
      (∀ f ∈ ℱ,
        |(mixDist P Q).expect (fun x => (condLik P Q x - p x) * (if f x then 1 else 0))| ≤
          1 / (m : ℝ)) ∧
      (∀ thr : Fin (m + 1),
        |(mixDist P Q).expect (fun x =>
            (condLik P Q x - p x) * (if thr.val ≤ (k x).val then 1 else 0))| ≤ 1 / (m : ℝ)) ∧
      (∀ f ∈ ℱ, (P.probBool f, Q.probBool f) ∈ L.hull + errBox (4 / (m : ℝ))) ∧
      convexHull ℝ ((fun f => (P.probBool f, Q.probBool f)) '' (ℱ : Set (α → Bool))) ⊆
        L.hull + errBox (4 / (m : ℝ)) := by
  obtain ⟨steps, hlen, huses, hcorrF, hcorrGe, hcorrLt⟩ :=
    exists_regular_grid_score_trace P Q ℱ hm
  set k := evalScoreTrace m steps
  set L := distLorenzPolygon (P.map k) (Q.map k)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h4m : 0 ≤ 4 / (m : ℝ) := div_nonneg (by norm_num) hmpos.le
  have hmem_each : ∀ f ∈ ℱ, (P.probBool f, Q.probBool f) ∈ L.hull + errBox (4 / (m : ℝ)) := by
    intro f hf
    rw [L.mem_hull_add_errBox_iff_forall_dot2_le h4m]
    refine dot2_le_supportFn_of_unit_quadrants L
      ⟨P.probBool_nonneg f, P.probBool_le_one f, Q.probBool_nonneg f, Q.probBool_le_one f⟩ h4m
      fun a b ha hb hab => ⟨?_, ?_⟩
    · refine regular_score_quadrant_dot_le P Q hm k f hb hab true (hcorrF f hf) fun thr => ?_
      simpa only [↓reduceIte, decide_eq_true_eq] using hcorrGe thr
    · refine regular_score_quadrant_dot_le P Q hm k f hb hab false (hcorrF f hf) fun thr => ?_
      simpa only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using hcorrLt thr
  refine ⟨steps, hlen, huses, hcorrF, hcorrGe, hmem_each, ?_⟩
  refine convexHull_min ?_ (L.convex_hull.add (convex_errBox (4 / (m : ℝ))))
  rintro _ ⟨f, hf, rfl⟩
  exact hmem_each f hf

end Cslib.Analysis.Convex.LorenzHull
