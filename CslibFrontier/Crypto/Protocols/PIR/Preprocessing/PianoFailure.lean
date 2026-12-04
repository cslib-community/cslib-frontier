/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Piano
public import CslibFrontier.Languages.Probabilistic.Vector
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Product.Resample
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic failure-rate bounds for ideal-random-set Piano PIR

This module proves the probabilistic correctness failure-rate bounds for the ideal-random-set Piano
client-preprocessing PIR scheme `pianoIdealScheme`
(`CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Piano`), after
[Zhou, Park, Zheng and Shi, Theorem 3.3 & Lemma C.2][ZhouParkZhengShi2024].

* **Marginal primary-table uniformity** (`eval_primarySets_runOnlineSteps_uniform`): starting from
  `(pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db` and executing any deterministic query list
  `xs` with per-chunk query counts at most `M₂`, the primary hint table
  `(t.runOnlineSteps db xs).1.primarySets` stays uniformly distributed on `Fin M₁ → Chunk → Offset`.
* **Single-step miss probability** (`toOuterMeasure_noHint_uniform_toReal`,
  `toOuterMeasure_noHint_uniform_toReal_le_exp`): a uniformly drawn primary table of `M₁` chunked
  sets misses query `x : Chunk × Offset` with probability
  `((|Offset| - 1) / |Offset|) ^ M₁ ≤ Real.exp (-M₁ / |Offset|)`.
* **Deterministic chunk-capped multi-query failure** (`toOuterMeasure_not_canAnswerSeq_le`,
  `toOuterMeasure_runQueries_ne_le`): for any fixed query list `xs` hitting each chunk at most `M₂`
  times, `HintTable.CanAnswerSeq` fails—and `(pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs`
  differs from `xs.map db`—with probability at most `xs.length * ((|Offset| - 1) / |Offset|) ^ M₁`.
* **Joint `(M₁, M₂)` bound over i.i.d. uniform queries**
  (`toOuterMeasure_runQueries_replicate_ne_le`, `toOuterMeasure_runQueries_replicate_ne_le_exp`):
  over `Q` i.i.d. uniform queries drawn via `OracleComp.replicate` and independent ideal
  preprocessing, combining a multiplicative Chernoff bound
  (`Cslib.Probability.PMF.pi_sum_ge_one_add_mul`) per chunk with a union bound over `Chunk` yields
  the joint failure bound over `(M₁, M₂)`, together with an explicit exponential parameter
  instantiation giving failure probability ≤ `Real.exp (-κ)`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.eval_primarySets_runOnlineSteps_uniform`
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.toOuterMeasure_noHint_uniform_toReal`
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.toOuterMeasure_noHint_uniform_toReal_le_exp`
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.toOuterMeasure_not_canAnswerSeq_le`
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.toOuterMeasure_runQueries_ne_le`
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.toOuterMeasure_runQueries_replicate_ne_le`
* `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.toOuterMeasure_runQueries_replicate_ne_le_exp`

## What is not proved

* These bounds hold for `pianoIdealScheme` (truly uniform primary, replacement, and backup sets);
  PRF-generated sets and the computational PRF security reduction of Theorems 3.2 and C.1,
  PRF-instantiated Theorem 3.3, pipelining, the Appendix A server algorithm, and Theorem 3.4 storage
  and runtime bounds remain open (#6041).

## References

* [M. Zhou, A. Park, W. Zheng, E. Shi, *Piano: Extremely Simple, Single-Server PIR with Sublinear
  Server Computation*][ZhouParkZhengShi2024], Section 3.1–3.2 (Figure 1, p. 6; Theorem 3.3,
  pp. 8–9) and Appendix C (Lemma C.2, pp. 24–26) of the full ePrint version (`2023/452`).
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Preprocessing.Piano

open Probability
open scoped BigOperators ENNReal NNReal

section DeterministicFailure

variable {M₁ M₂ : ℕ} {Chunk Offset : Type}

/-! ### Projected primary-table dynamics and resampling invariance -/

private def runTableSets [DecidableEq Chunk] [DecidableEq Offset]
    (T : Fin M₁ → Chunk → Offset) (bak : Chunk → Fin M₂ → Chunk → Offset)
    (u : Chunk → ℕ) : List (Chunk × Offset) → (Fin M₁ → Chunk → Offset) × (Chunk → ℕ)
  | [] => (T, u)
  | x :: xs =>
    if hk : u x.1 < M₂ then
      runTableSets (pianoStepSets x (T, bak x.1 ⟨u x.1, hk⟩)).1 bak
        (Function.update u x.1 (u x.1 + 1)) xs
    else
      runTableSets T bak u xs

private def CanAnswerSeqProj [DecidableEq Chunk] [DecidableEq Offset]
    (T : Fin M₁ → Chunk → Offset) (bak : Chunk → Fin M₂ → Chunk → Offset)
    (u : Chunk → ℕ) : List (Chunk × Offset) → Prop
  | [] => True
  | x :: xs =>
    (∃ i : Fin M₁, T i x.1 = x.2) ∧
      ∃ hk : u x.1 < M₂,
        CanAnswerSeqProj (pianoStepSets x (T, bak x.1 ⟨u x.1, hk⟩)).1 bak
          (Function.update u x.1 (u x.1 + 1)) xs

private theorem onlineStep_primarySets_used [Fintype Chunk] [DecidableEq Chunk]
    [DecidableEq Offset] (db : Chunk × Offset → Bool) (t : HintTable M₁ M₂ Chunk Offset)
    (x : Chunk × Offset) (hk : t.used x.1 < M₂) :
    (t.onlineStep db x).1.primarySets =
        (pianoStepSets x (t.primarySets, t.backupSets x.1 ⟨t.used x.1, hk⟩)).1 ∧
      (t.onlineStep db x).1.used = Function.update t.used x.1 (t.used x.1 + 1) ∧
      (t.onlineStep db x).1.backupSets = t.backupSets := by
  simp only [HintTable.onlineStep, pianoStepSets, hk, ↓reduceDIte]
  cases findHint t.primarySets x <;> simp

private theorem runOnlineSteps_primarySets_eq [Fintype Chunk] [DecidableEq Chunk]
    [DecidableEq Offset] (db : Chunk × Offset → Bool) (t : HintTable M₁ M₂ Chunk Offset)
    (xs : List (Chunk × Offset)) :
    (t.runOnlineSteps db xs).1.primarySets =
      (runTableSets t.primarySets t.backupSets t.used xs).1 := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    by_cases hk : t.used x.1 < M₂
    · obtain ⟨hp, hu, hb⟩ := onlineStep_primarySets_used db t x hk
      simp only [HintTable.runOnlineSteps, runTableSets, hk, ↓reduceDIte]
      rw [ih (t.onlineStep db x).1, hp, hu, hb]
    · have hstep : (t.onlineStep db x).1 = t := by simp [HintTable.onlineStep, hk]
      simp only [HintTable.runOnlineSteps, runTableSets, hk, ↓reduceDIte, hstep]
      exact ih t

private theorem canAnswerSeq_iff_proj [Fintype Chunk] [DecidableEq Chunk] [DecidableEq Offset]
    (db : Chunk × Offset → Bool) (t : HintTable M₁ M₂ Chunk Offset)
    (xs : List (Chunk × Offset)) :
    t.CanAnswerSeq db xs ↔ CanAnswerSeqProj t.primarySets t.backupSets t.used xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [HintTable.CanAnswerSeq, HintTable.CanAnswer, CanAnswerSeqProj]
    constructor
    · rintro ⟨⟨hex, hk⟩, htail⟩
      obtain ⟨hp, hu, hb⟩ := onlineStep_primarySets_used db t x hk
      refine ⟨hex, hk, ?_⟩
      rwa [← hp, ← hu, ← hb, ← ih (t.onlineStep db x).1]
    · rintro ⟨hex, hk, htail⟩
      obtain ⟨hp, hu, hb⟩ := onlineStep_primarySets_used db t x hk
      refine ⟨⟨hex, hk⟩, ?_⟩
      rwa [ih (t.onlineStep db x).1, hp, hu, hb]

private theorem countP_step_le [DecidableEq Chunk] {u : Chunk → ℕ} {x : Chunk × Offset}
    {xs : List (Chunk × Offset)}
    (hcap : ∀ j : Chunk, u j + (x :: xs).countP (fun y => decide (y.1 = j)) ≤ M₂) :
    u x.1 < M₂ ∧
      ∀ j : Chunk, Function.update u x.1 (u x.1 + 1) j +
        xs.countP (fun y => decide (y.1 = j)) ≤ M₂ := by
  refine ⟨?_, fun j => ?_⟩
  · have h := hcap x.1
    simp only [List.countP_cons, decide_true, ↓reduceIte] at h
    omega
  · have h := hcap j
    by_cases hj : x.1 = j
    · subst hj
      simp only [Function.update_self]
      simp only [List.countP_cons, decide_true, ↓reduceIte] at h
      omega
    · simp only [Function.update_of_ne (Ne.symm hj)]
      simp only [List.countP_cons, decide_eq_false hj, Bool.false_eq_true, ↓reduceIte,
        add_zero] at h
      omega

private theorem runTableSets_congr [DecidableEq Chunk] [DecidableEq Offset]
    (T : Fin M₁ → Chunk → Offset) {bak₁ bak₂ : Chunk → Fin M₂ → Chunk → Offset}
    (u : Chunk → ℕ) (xs : List (Chunk × Offset))
    (hbak : ∀ j (i : Fin M₂), u j ≤ i.val → bak₁ j i = bak₂ j i) :
    runTableSets T bak₁ u xs = runTableSets T bak₂ u xs := by
  induction xs generalizing T u with
  | nil => rfl
  | cons x xs ih =>
    simp only [runTableSets]
    split_ifs with hk
    · rw [hbak x.1 ⟨u x.1, hk⟩ le_rfl]
      refine ih _ _ fun j i hi => hbak j i ?_
      by_cases hj : j = x.1
      · subst hj; simp only [Function.update_self] at hi; omega
      · simpa only [Function.update_of_ne hj] using hi
    · exact ih T u hbak

private theorem canAnswerSeqProj_congr [DecidableEq Chunk] [DecidableEq Offset]
    (T : Fin M₁ → Chunk → Offset) {bak₁ bak₂ : Chunk → Fin M₂ → Chunk → Offset}
    (u : Chunk → ℕ) (xs : List (Chunk × Offset))
    (hbak : ∀ j (i : Fin M₂), u j ≤ i.val → bak₁ j i = bak₂ j i) :
    CanAnswerSeqProj T bak₁ u xs ↔ CanAnswerSeqProj T bak₂ u xs := by
  induction xs generalizing T u with
  | nil => rfl
  | cons x xs ih =>
    simp only [CanAnswerSeqProj]
    refine and_congr_right fun _ => exists_congr fun hk => ?_
    rw [hbak x.1 ⟨u x.1, hk⟩ le_rfl]
    refine ih _ _ fun j i hi => hbak j i ?_
    by_cases hj : j = x.1
    · subst hj; simp only [Function.update_self] at hi; omega
    · simpa only [Function.update_of_ne hj] using hi

private theorem bak_agree_after_step [DecidableEq Chunk]
    (bak : Chunk → Fin M₂ → Chunk → Offset) (u : Chunk → ℕ) (j₀ : Chunk) (hk : u j₀ < M₂)
    (a : Chunk → Offset) (j : Chunk) (i : Fin M₂)
    (hi : Function.update u j₀ (u j₀ + 1) j ≤ i.val) :
    Function.update bak j₀ (Function.update (bak j₀) ⟨u j₀, hk⟩ a) j i = bak j i := by
  by_cases hj : j = j₀
  · subst hj
    have hne : i ≠ ⟨u j, hk⟩ := fun heq => by
      subst heq; simp only [Function.update_self] at hi; omega
    simp [Function.update_of_ne hne]
  · simp [Function.update_of_ne hj]

private theorem uniform_bind_pianoStepSets_fst [Fintype Chunk] [DecidableEq Chunk]
    [Fintype Offset] [DecidableEq Offset] [Nonempty Offset] {ε : Type*}
    (x : Chunk × Offset) (j₀ : Chunk) (i₀ : Fin M₂)
    (K : (Fin M₁ → Chunk → Offset) → (Chunk → Fin M₂ → Chunk → Offset) → PMF ε)
    (hignore : ∀ T bak a,
      K T (Function.update bak j₀ (Function.update (bak j₀) i₀ a)) = K T bak) :
    ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
      (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak =>
        K (pianoStepSets x (T, bak j₀ i₀)).1 bak) =
      (PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T' =>
        (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak => K T' bak := by
  have hdraw :
      ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
        (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak =>
          K (pianoStepSets x (T, bak j₀ i₀)).1 bak) =
        (PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
          (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak =>
            (PMF.uniformOfFintype (Chunk → Offset)).bind fun B =>
              K (pianoStepSets x (T, B)).1 bak := by
    congr 1 with T : 1
    refine Probability.PMF.uniformOfFintype_bind_entry j₀ i₀
      (fun bak B => K (pianoStepSets x (T, B)).1 bak) ?_
    intro bak a
    funext B
    exact hignore _ bak a
  rw [hdraw, PMF.bind_comm]
  have hstep : ∀ bak,
      ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
        (PMF.uniformOfFintype (Chunk → Offset)).bind fun B =>
          K (pianoStepSets x (T, B)).1 bak) =
        (PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T' => K T' bak := by
    intro bak
    rw [uniformOfFintype_bind_bind_pianoStepSets x (fun p => K p.1 bak)]
    simp only [PMF.bind_const]
  simp only [hstep]
  rw [PMF.bind_comm]

private theorem runTableSets_uniform [Fintype Chunk] [DecidableEq Chunk]
    [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (u : Chunk → ℕ) (xs : List (Chunk × Offset))
    (hcap : ∀ j : Chunk, u j + xs.countP (fun y => decide (y.1 = j)) ≤ M₂) :
    ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
      (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).map fun bak =>
        (runTableSets T bak u xs).1) =
      PMF.uniformOfFintype (Fin M₁ → Chunk → Offset) := by
  induction xs generalizing u with
  | nil =>
    simp only [runTableSets, PMF.map]
    exact (congrArg _ (funext fun _ => PMF.bind_const _ _)).trans (PMF.bind_pure _)
  | cons x xs ih =>
    obtain ⟨hk, hcap'⟩ := countP_step_le hcap
    set idx : Fin M₂ := ⟨u x.1, hk⟩
    set u' : Chunk → ℕ := Function.update u x.1 (u x.1 + 1)
    have hstep := uniform_bind_pianoStepSets_fst (M₁ := M₁) x x.1 idx
      (fun T bak => PMF.pure (runTableSets T bak u' xs).1) (fun T bak a => by
        congr 2
        exact runTableSets_congr T u' xs (bak_agree_after_step bak u x.1 hk a))
    simp only [runTableSets, hk, ↓reduceDIte, PMF.map, Function.comp_def]
    rw [hstep]
    exact ih u' hcap'

/-! ### Marginal primary-table uniformity across chunk-capped steps -/

/-- Ideal-random-set marginal primary-table uniformity step for `pianoIdealScheme` (after
[Zhou, Park, Zheng and Shi, Theorem 3.3 & Lemma C.2][ZhouParkZhengShi2024]; not PRF-generated sets,
#6041): starting from `(pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db` and executing any
deterministic query sequence `xs` hitting each chunk at most `M₂` times, the resulting primary hint
table `(t.runOnlineSteps db xs).1.primarySets` is uniformly distributed on
`Fin M₁ → Chunk → Offset`. -/
theorem eval_primarySets_runOnlineSteps_uniform [Fintype Chunk] [DecidableEq Chunk]
    [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (db : Chunk × Offset → Bool) (xs : List (Chunk × Offset))
    (hcap : ∀ j : Chunk, xs.countP (fun x => decide (x.1 = j)) ≤ M₂) :
    ProbComp.eval (do
      let t ← (pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db
      pure (t.runOnlineSteps db xs).1.primarySets) =
      PMF.uniformOfFintype (Fin M₁ → Chunk → Offset) := by
  simp only [pianoIdealScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  have hproj : ∀ (T : Fin M₁ → Chunk → Offset) (repl : Chunk → Fin M₂ → Offset)
      (bak : Chunk → Fin M₂ → Chunk → Offset),
      ((streamPreprocess db T repl bak).runOnlineSteps db xs).1.primarySets =
        (runTableSets T bak (fun _ => 0) xs).1 := fun T repl bak =>
    runOnlineSteps_primarySets_eq db _ xs
  simp only [hproj, PMF.bind_const]
  exact runTableSets_uniform (fun _ => 0) xs (fun j => by simpa using hcap j)

/-! ### Single-step miss probability -/

/-- Exact single-step primary-hint miss probability: for a uniformly sampled table of `M₁` chunked
sets and any query `x : Chunk × Offset`, no primary hint contains `x` with probability
`((|Offset| - 1) / |Offset|) ^ M₁`. -/
theorem toOuterMeasure_noHint_uniform_toReal [Fintype Chunk] [DecidableEq Chunk]
    [Fintype Offset] [Nonempty Offset] (M₁ : ℕ) (x : Chunk × Offset) :
    ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).toOuterMeasure
      {T | ¬ ∃ i : Fin M₁, T i x.1 = x.2}).toReal =
      (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
  classical
  have hmap :
      (PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).map (fun T i => T i x.1) =
        PMF.uniformOfFintype (Fin M₁ → Offset) := by
    rw [← Probability.PMF.pi_uniformOfFintype (α := fun _ : Fin M₁ => Chunk → Offset)]
    refine (Probability.PMF.pi_map (fun _ : Fin M₁ => PMF.uniformOfFintype (Chunk → Offset))
      (fun _ S => S x.1)).symm.trans ?_
    simp only [← Probability.PMF.pi_uniformOfFintype (α := fun _ : Chunk => Offset),
      Probability.PMF.pi_map_eval]
    exact Probability.PMF.pi_uniformOfFintype
  have hev :
      ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).toOuterMeasure
        {T | ¬ ∃ i : Fin M₁, T i x.1 = x.2}) =
        (PMF.uniformOfFintype (Fin M₁ → Offset)).toOuterMeasure
          {f | ∀ i : Fin M₁, f i ≠ x.2} := by
    rw [← hmap, PMF.toOuterMeasure_map_apply]
    congr 1; ext T; simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists]
  rw [hev, Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hfilt :
      Finset.univ.filter (· ∈ {f : Fin M₁ → Offset | ∀ i : Fin M₁, f i ≠ x.2}) =
        Fintype.piFinset (fun _ : Fin M₁ => Finset.univ.erase x.2) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Fintype.mem_piFinset, Finset.mem_erase, ne_eq, and_true]
  rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ x.2), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]
  have hpos : 1 ≤ Fintype.card Offset := Fintype.card_pos
  push_cast [Nat.cast_sub hpos]
  rw [div_pow]

/-- Exponential upper bound on the single-step primary-hint miss probability:
`((b - 1) / b) ^ M₁ ≤ Real.exp (-M₁ / b)` for `1 ≤ b`. -/
private theorem one_sub_inv_pow_le_exp {b : ℝ} (hb : 1 ≤ b) (M₁ : ℕ) :
    ((b - 1) / b) ^ M₁ ≤ Real.exp (-(M₁ : ℝ) / b) := by
  have hb0 : b ≠ 0 := (zero_lt_one.trans_le hb).ne'
  have hdiv : (b - 1) / b = 1 - 1 / b := by field_simp
  have hnn : 0 ≤ 1 - 1 / b := sub_nonneg.mpr (div_le_one_of_le₀ hb (by positivity))
  calc
    ((b - 1) / b) ^ M₁ = (1 - 1 / b) ^ M₁ := by rw [hdiv]
    _ ≤ (Real.exp (-(1 / b))) ^ M₁ := pow_le_pow_left₀ hnn (Real.one_sub_le_exp_neg _) M₁
    _ = Real.exp (-(M₁ : ℝ) / b) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring

/-- Exponential upper bound on the single-step primary-hint miss probability: a uniformly drawn
primary table of `M₁` chunked sets misses `x : Chunk × Offset` with probability at most
`Real.exp (-M₁ / |Offset|)`. -/
theorem toOuterMeasure_noHint_uniform_toReal_le_exp [Fintype Chunk] [DecidableEq Chunk]
    [Fintype Offset] [Nonempty Offset] (M₁ : ℕ) (x : Chunk × Offset) :
    ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).toOuterMeasure
      {T | ¬ ∃ i : Fin M₁, T i x.1 = x.2}).toReal ≤
      Real.exp (-(M₁ : ℝ) / Fintype.card Offset) := by
  rw [toOuterMeasure_noHint_uniform_toReal]
  exact one_sub_inv_pow_le_exp (by exact_mod_cast Fintype.card_pos (α := Offset)) M₁

/-! ### Multi-query union bound over deterministic chunk-capped queries -/

private theorem toOuterMeasure_prod_uniform_eq_bind {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (g : α → β → PMF Bool) (d : α → β → Bool)
    (hg : ∀ a b, g a b = PMF.pure (d a b)) :
    (PMF.uniformOfFintype (α × β)).toOuterMeasure {p | d p.1 p.2 = true} =
      ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b => g a b)
        true := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_prod_type, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hg, PMF.pure_apply,
    PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  cases d a b <;> simp

private theorem toOuterMeasure_not_canAnswerSeqProj_le [Fintype Chunk] [DecidableEq Chunk]
    [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (u : Chunk → ℕ) (xs : List (Chunk × Offset))
    (hcap : ∀ j : Chunk, u j + xs.countP (fun y => decide (y.1 = j)) ≤ M₂) :
    ((PMF.uniformOfFintype
      ((Fin M₁ → Chunk → Offset) × (Chunk → Fin M₂ → Chunk → Offset))).toOuterMeasure
      {p | ¬ CanAnswerSeqProj p.1 p.2 u xs}).toReal ≤
      xs.length * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
  classical
  induction xs generalizing u with
  | nil =>
    simp [CanAnswerSeqProj]
  | cons x xs ih =>
    obtain ⟨hk, hcap'⟩ := countP_step_le hcap
    set idx : Fin M₂ := ⟨u x.1, hk⟩
    set u' : Chunk → ℕ := Function.update u x.1 (u x.1 + 1)
    let μ := PMF.uniformOfFintype
      ((Fin M₁ → Chunk → Offset) × (Chunk → Fin M₂ → Chunk → Offset))
    have hsplit : ∀ p : (Fin M₁ → Chunk → Offset) × (Chunk → Fin M₂ → Chunk → Offset),
        ¬ CanAnswerSeqProj p.1 p.2 u (x :: xs) →
          (¬ ∃ i : Fin M₁, p.1 i x.1 = x.2) ∨
            ¬ CanAnswerSeqProj (pianoStepSets x (p.1, p.2 x.1 idx)).1 p.2 u' xs := by
      intro ⟨T, bak⟩ hnot
      by_cases hex : ∃ i : Fin M₁, T i x.1 = x.2
      · exact Or.inr fun htail => hnot ⟨hex, hk, htail⟩
      · exact Or.inl hex
    have hhead :
        (μ.toOuterMeasure {p | ¬ ∃ i : Fin M₁, p.1 i x.1 = x.2}).toReal =
          (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
      have hfst :
          μ.toOuterMeasure {p | ¬ ∃ i : Fin M₁, p.1 i x.1 = x.2} =
            (PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).toOuterMeasure
              {T | ¬ ∃ i : Fin M₁, T i x.1 = x.2} := by
        dsimp only [μ]
        rw [← Probability.PMF.uniformOfFintype_prod_map_fst (α := Fin M₁ → Chunk → Offset)
          (β := Chunk → Fin M₂ → Chunk → Offset), PMF.toOuterMeasure_map_apply]
        rfl
      rw [hfst, toOuterMeasure_noHint_uniform_toReal]
    have htail :
        (μ.toOuterMeasure
          {p | ¬ CanAnswerSeqProj (pianoStepSets x (p.1, p.2 x.1 idx)).1 p.2 u' xs}).toReal ≤
          xs.length * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
      let K : (Fin M₁ → Chunk → Offset) → (Chunk → Fin M₂ → Chunk → Offset) → PMF Bool :=
        fun T bak => PMF.pure (decide (¬ CanAnswerSeqProj T bak u' xs))
      have hinv := uniform_bind_pianoStepSets_fst (M₁ := M₁) x x.1 idx K (fun T bak a => by
        simp only [K]
        congr 2
        exact propext (not_congr (canAnswerSeqProj_congr T u' xs
          (bak_agree_after_step bak u x.1 hk a))))
      have hev1 := toOuterMeasure_prod_uniform_eq_bind
        (fun T bak => K (pianoStepSets x (T, bak x.1 idx)).1 bak)
        (fun T bak => decide (¬ CanAnswerSeqProj (pianoStepSets x (T, bak x.1 idx)).1 bak u' xs))
        (fun _ _ => rfl)
      have hev2 := toOuterMeasure_prod_uniform_eq_bind K
        (fun T bak => decide (¬ CanAnswerSeqProj T bak u' xs))
        (fun _ _ => rfl)
      simp only [decide_eq_true_eq] at hev1 hev2
      rw [show μ = PMF.uniformOfFintype _ from rfl, hev1, hinv, ← hev2]
      exact ih u' hcap'
    calc
      (μ.toOuterMeasure {p | ¬ CanAnswerSeqProj p.1 p.2 u (x :: xs)}).toReal
          ≤ (μ.toOuterMeasure {p | ¬ ∃ i : Fin M₁, p.1 i x.1 = x.2}).toReal +
              (μ.toOuterMeasure
                {p | ¬ CanAnswerSeqProj (pianoStepSets x (p.1, p.2 x.1 idx)).1 p.2 u' xs}).toReal :=
            Probability.PMF.toOuterMeasure_toReal_le_add μ hsplit
      _ ≤ (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ +
            xs.length * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
          linarith [hhead, htail]
      _ = (x :: xs).length * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
          simp only [List.length_cons, Nat.cast_add_one]
          ring

/-- Ideal-random-set multi-query availability failure bound for `pianoIdealScheme` on deterministic
chunk-capped queries (step after [Zhou, Park, Zheng and Shi, Theorem 3.3][ZhouParkZhengShi2024];
this is **not** Theorem 3.3 for PRF-generated sets, #6041): for any query list `xs` hitting each
chunk at most `M₂` times, `HintTable.CanAnswerSeq` fails over random preprocessing with
probability at most `xs.length * ((|Offset| - 1) / |Offset|) ^ M₁`. -/
theorem toOuterMeasure_not_canAnswerSeq_le [Fintype Chunk] [DecidableEq Chunk]
    [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (db : Chunk × Offset → Bool) (xs : List (Chunk × Offset))
    (hcap : ∀ j : Chunk, xs.countP (fun x => decide (x.1 = j)) ≤ M₂) :
    ((ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db)).toOuterMeasure
      {t | ¬ t.CanAnswerSeq db xs}).toReal ≤
      xs.length * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
  have hlaw :
      (ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db)).toOuterMeasure
        {t | ¬ t.CanAnswerSeq db xs} =
        (PMF.uniformOfFintype
          ((Fin M₁ → Chunk → Offset) × (Chunk → Fin M₂ → Chunk → Offset))).toOuterMeasure
          {p | ¬ CanAnswerSeqProj p.1 p.2 (fun _ => 0) xs} := by
    have hpre :
        ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db) =
          (PMF.uniformOfFintype
            ((Fin M₁ → Chunk → Offset) × (Chunk → Fin M₂ → Chunk → Offset))).bind fun p =>
            (PMF.uniformOfFintype (Chunk → Fin M₂ → Offset)).map fun repl =>
              streamPreprocess db p.1 repl p.2 := by
      rw [← PMF.uniformOfFintype_prod]
      simp only [pianoIdealScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.bind_bind, PMF.map, Function.comp_def, PMF.pure_bind]
      congr 1 with T : 1
      exact PMF.bind_comm _ _ _
    rw [hpre, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hcongr : ∀ repl,
        (streamPreprocess db p.1 repl p.2).CanAnswerSeq db xs ↔
          CanAnswerSeqProj p.1 p.2 (fun _ => 0) xs := fun repl =>
      canAnswerSeq_iff_proj db _ xs
    by_cases hp : CanAnswerSeqProj p.1 p.2 (fun _ => 0) xs
    · simp only [Set.mem_ofPred_eq, hp, not_true_eq_false, Set.indicator_of_notMem,
        not_false_eq_true]
      have hzero :
          ((PMF.uniformOfFintype (Chunk → Fin M₂ → Offset)).map
            (fun repl => streamPreprocess db p.1 repl p.2)).toOuterMeasure
            {t | ¬ t.CanAnswerSeq db xs} = 0 := by
        rw [PMF.toOuterMeasure_map_apply]
        simp [hcongr, hp]
      rw [hzero, mul_zero]
    · simp only [Set.mem_ofPred_eq, hp, not_false_eq_true, Set.indicator_of_mem]
      have hone :
          ((PMF.uniformOfFintype (Chunk → Fin M₂ → Offset)).map
            (fun repl => streamPreprocess db p.1 repl p.2)).toOuterMeasure
            {t | ¬ t.CanAnswerSeq db xs} = 1 := by
        rw [PMF.toOuterMeasure_map_apply]
        have hev : (fun repl => streamPreprocess db p.1 repl p.2) ⁻¹'
            {t | ¬ t.CanAnswerSeq db xs} = Set.univ := by
          ext repl; simp [hcongr, hp]
        rw [hev]
        have hcompl := Probability.PMF.toOuterMeasure_add_compl_ennreal
          (PMF.uniformOfFintype (Chunk → Fin M₂ → Offset)) Set.univ
        simpa only [Set.compl_univ, MeasureTheory.measure_empty, add_zero] using hcompl
      rw [hone, mul_one]
  rw [hlaw]
  exact toOuterMeasure_not_canAnswerSeqProj_le (fun _ => 0) xs (fun j => by simpa using hcap j)

/-- Ideal-random-set multi-query correctness failure bound for `pianoIdealScheme` on deterministic
chunk-capped queries (step after [Zhou, Park, Zheng and Shi, Theorem 3.3][ZhouParkZhengShi2024];
this is **not** Theorem 3.3 for PRF-generated sets, #6041): for any query list `xs` hitting each
chunk at most `M₂` times, `(pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs` fails to output
`xs.map db` with probability at most `xs.length * ((|Offset| - 1) / |Offset|) ^ M₁`. -/
theorem toOuterMeasure_runQueries_ne_le [Fintype Chunk] [DecidableEq Chunk]
    [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (db : Chunk × Offset → Bool) (xs : List (Chunk × Offset))
    (hcap : ∀ j : Chunk, xs.countP (fun x => decide (x.1 = j)) ≤ M₂) :
    ((ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs)).toOuterMeasure
      {βs | βs ≠ xs.map db}).toReal ≤
      xs.length * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
  have hrun :
      ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs) =
        (ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db)).bind fun t =>
          ProbComp.eval
            (Prod.snd <$> (pianoIdealScheme M₁ M₂ Chunk Offset).runQueriesFrom db t xs) := by
    simp only [Scheme.runQueries, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.map]
    rfl
  rw [hrun]
  have hfail := Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db))
    (fun t => ProbComp.eval (Prod.snd <$>
      (pianoIdealScheme M₁ M₂ Chunk Offset).runQueriesFrom db t xs))
    {t | t.CanAnswerSeq db xs} {βs | βs ≠ xs.map db} (error := 0) le_rfl
    (fun t hsupp hcan => by
      have hvalid := HintTable.valid_of_mem_support_preprocess hsupp
      have hcorr := (HintTable.isCorrectFrom_pianoIdealScheme_of_canAnswerSeq hvalid hcan).1
      rw [Scheme.IsCorrectFrom] at hcorr
      simp [hcorr])
  simp only [Set.compl_ofPred, add_zero] at hfail
  exact hfail.trans (toOuterMeasure_not_canAnswerSeq_le db xs hcap)

end DeterministicFailure

section UniformQueriesFailure

variable {Chunk Offset : Type} [Fintype Chunk] [DecidableEq Chunk] [Nonempty Chunk]
  [Fintype Offset] [Nonempty Offset]

/-! ### Joint `(M₁, M₂)` bound over `Q` i.i.d. uniform queries -/

private theorem countP_ofFn_eq_sum {α : Type*} (Q : ℕ) (f : Fin Q → α) (p : α → Bool) :
    ((List.ofFn f).countP p : ℝ) = ∑ i : Fin Q, if p (f i) then (1 : ℝ) else 0 := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, Nat.cast_add, ih (fun i => f i.succ)]
    cases p (f 0) <;> simp [add_comm]

private theorem toOuterMeasure_replicate_countP_gt_le (Q M₂ : ℕ) (j : Chunk)
    (hM₂ : (Q : ℝ) / Fintype.card Chunk ≤ (M₂ : ℝ) + 1) :
    ((ProbComp.eval (OracleComp.replicate Q (ProbComp.uniform (Chunk × Offset)))).toOuterMeasure
      {xs | M₂ < xs.countP (fun x => decide (x.1 = j))}).toReal ≤
      Real.exp (-(((M₂ : ℝ) + 1 - Q / Fintype.card Chunk) ^ 2 /
        ((M₂ : ℝ) + 1 + Q / Fintype.card Chunk))) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp only [OracleComp.replicate_zero, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
      Set.mem_ofPred_eq, List.countP_nil, Nat.not_lt_zero, ↓reduceIte, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  have hrep :
      ProbComp.eval (OracleComp.replicate Q (ProbComp.uniform (Chunk × Offset))) =
        (Probability.PMF.pi (fun _ : Fin Q => PMF.uniformOfFintype (Chunk × Offset))).map
          List.ofFn := by
    rw [← OracleComp.map_ofFn_replicateFin, ProbComp.eval_map, ProbComp.eval_replicateFin,
      ProbComp.eval_uniform]
  rw [hrep, PMF.toOuterMeasure_map_apply]
  let score : Fin Q → Chunk × Offset → ℝ := fun _ x => if x.1 = j then 1 else 0
  have hscore : ∀ i (x : Chunk × Offset),
      x ∈ (PMF.uniformOfFintype (Chunk × Offset)).support → score i x ∈ Set.Icc 0 1 := by
    intro i x _; dsimp only [score]; split_ifs <;> norm_num
  have hmean_one :
      ∑ x : Chunk × Offset,
        (PMF.uniformOfFintype (Chunk × Offset) x).toReal * (if x.1 = j then (1 : ℝ) else 0) =
        1 / Fintype.card Chunk := by
    rw [Fintype.sum_prod_type]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, mul_ite, mul_one, mul_zero]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hc : (Fintype.card Chunk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have ho : (Fintype.card Offset : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    push_cast
    field_simp
  have hmean :
      (∑ i : Fin Q, ∑ x : Chunk × Offset,
        (PMF.uniformOfFintype (Chunk × Offset) x).toReal * score i x) =
        (Q : ℝ) / Fintype.card Chunk := by
    simp only [score, hmean_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div]
  let μ : ℝ := (Q : ℝ) / Fintype.card Chunk
  let Δ : ℝ := (M₂ : ℝ) + 1 - μ
  let δ : ℝ := Δ / μ
  have hμ_pos : 0 < μ :=
    div_pos (by exact_mod_cast hQ) (by exact_mod_cast Fintype.card_pos (α := Chunk))
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr hM₂
  have hδ_nn : 0 ≤ δ := div_nonneg hΔ_nn hμ_pos.le
  have hmul : (1 + δ) * μ = (M₂ : ℝ) + 1 := by
    dsimp only [δ, Δ]
    have hμ_ne : μ ≠ 0 := hμ_pos.ne'
    field_simp
    ring
  have hev :
      List.ofFn ⁻¹' {xs : List (Chunk × Offset) | M₂ < xs.countP (fun x => decide (x.1 = j))} =
        {qVec : Fin Q → Chunk × Offset | (1 + δ) * μ ≤ ∑ i : Fin Q, score i (qVec i)} := by
    ext qVec
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmul]
    have hcnt : ((List.ofFn qVec).countP (fun x => decide (x.1 = j)) : ℝ) =
        ∑ i : Fin Q, score i (qVec i) := by
      simpa only [score, decide_eq_true_eq] using
        countP_ofFn_eq_sum Q qVec (fun x => decide (x.1 = j))
    rw [← hcnt]
    exact ⟨fun h => by exact_mod_cast (Nat.succ_le_of_lt h), fun h => by
      have h' : M₂ + 1 ≤ (List.ofFn qVec).countP (fun x => decide (x.1 = j)) := by exact_mod_cast h
      omega⟩
  rw [hev]
  have hch := Probability.PMF.pi_sum_ge_one_add_mul
    (fun _ : Fin Q => PMF.uniformOfFintype (Chunk × Offset)) score hscore hmean.le hδ_nn
  refine hch.trans_eq (congrArg (fun x => Real.exp (-x)) ?_)
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  have h2δ_ne : 2 + Δ / μ ≠ 0 := by change 2 + δ ≠ 0; linarith
  have hsum_eq : (M₂ : ℝ) + 1 + μ = 2 * μ + Δ := by dsimp only [Δ]; ring
  have hden_ne : 2 * μ + Δ ≠ 0 := by linarith
  change δ ^ 2 * μ / (2 + δ) = Δ ^ 2 / ((M₂ : ℝ) + 1 + μ)
  rw [hsum_eq]
  dsimp only [δ]
  field_simp

/-- Ideal-random-set joint `(M₁, M₂)` correctness failure bound over `Q` i.i.d. uniform queries
for `pianoIdealScheme` (step after [Zhou, Park, Zheng and Shi, Theorem 3.3][ZhouParkZhengShi2024];
this is **not** Theorem 3.3 for PRF-generated sets, #6041): when `Q / |Chunk| ≤ M₂ + 1`, executing
`Q` i.i.d. uniform queries on `pianoIdealScheme M₁ M₂ Chunk Offset` produces an incorrect bit
sequence with probability at most `Q * ((|Offset| - 1) / |Offset|) ^ M₁ +`
`|Chunk| * exp (-((M₂ + 1 - Q / |Chunk|) ^ 2 / (M₂ + 1 + Q / |Chunk|)))`. -/
theorem toOuterMeasure_runQueries_replicate_ne_le [DecidableEq Offset]
    (db : Chunk × Offset → Bool) (Q M₁ M₂ : ℕ)
    (hM₂ : (Q : ℝ) / Fintype.card Chunk ≤ (M₂ : ℝ) + 1) :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate Q (ProbComp.uniform (Chunk × Offset))
      let βs ← (pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map db}).toReal ≤
      Q * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ +
        Fintype.card Chunk *
          Real.exp (-(((M₂ : ℝ) + 1 - Q / Fintype.card Chunk) ^ 2 /
            ((M₂ : ℝ) + 1 + Q / Fintype.card Chunk))) := by
  let p := ProbComp.eval (OracleComp.replicate Q (ProbComp.uniform (Chunk × Offset)))
  let pre : Set (List (Chunk × Offset)) :=
    {xs | ∀ j : Chunk, xs.countP (fun x => decide (x.1 = j)) ≤ M₂}
  have heval :
      ProbComp.eval (do
        let xs ← OracleComp.replicate Q (ProbComp.uniform (Chunk × Offset))
        let βs ← (pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs
        pure (xs, βs)) =
        p.bind fun xs =>
          (ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs)).map (xs, ·) := by
    simp only [p, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
    rfl
  have hstep : ∀ xs ∈ p.support, xs ∈ pre →
      (((ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs)).map
        (xs, ·)).toOuterMeasure {q | q.2 ≠ q.1.map db}).toReal ≤
        Q * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
    intro xs hsupp hpre
    have hlen : xs.length = Q := by
      have hrep : p = (Probability.PMF.pi (fun _ : Fin Q =>
          PMF.uniformOfFintype (Chunk × Offset))).map List.ofFn := by
        simp only [p, ← OracleComp.map_ofFn_replicateFin, ProbComp.eval_map,
          ProbComp.eval_replicateFin, ProbComp.eval_uniform]
      rw [hrep, PMF.support_map] at hsupp
      rcases hsupp with ⟨qVec, -, rfl⟩
      exact List.length_ofFn
    rw [PMF.toOuterMeasure_map_apply]
    simpa only [Set.preimage_ofPred_eq, hlen] using toOuterMeasure_runQueries_ne_le db xs hpre
  have hbound := Probability.PMF.toOuterMeasure_bind_failure_toReal_le p
    (fun xs => (ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs)).map (xs, ·))
    pre {q | q.2 ≠ q.1.map db}
    (error := Q * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁)
    (mul_nonneg (Nat.cast_nonneg Q)
      (pow_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := Offset)))
        (Nat.cast_nonneg _)) M₁))
    hstep
  have hcompl :
      (p.toOuterMeasure preᶜ).toReal ≤
        Fintype.card Chunk *
          Real.exp (-(((M₂ : ℝ) + 1 - Q / Fintype.card Chunk) ^ 2 /
            ((M₂ : ℝ) + 1 + Q / Fintype.card Chunk))) := by
    refine (Probability.PMF.toOuterMeasure_toReal_le_card_mul p (Finset.univ : Finset Chunk)
      (fun j => {xs | M₂ < xs.countP (fun x => decide (x.1 = j))})
      (fun xs hxs => ?_) (fun j _ => toOuterMeasure_replicate_countP_gt_le Q M₂ j hM₂)).trans_eq
      (by simp)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, pre] at hxs
    obtain ⟨j, hj⟩ := hxs
    exact ⟨j, Finset.mem_univ j, hj⟩
  rw [heval]
  linarith [hbound, hcompl]

/-- Explicit exponential parameter instantiation of `toOuterMeasure_runQueries_replicate_ne_le`
(ideal-random-set step after [Zhou, Park, Zheng and Shi, Theorem 3.3][ZhouParkZhengShi2024]; not
Theorem 3.3 for PRF-generated sets, #6041): for any `κ ≥ 0`, whenever
`M₁ ≥ |Offset| * (κ + log (Q + |Chunk|))` and
`M₂ + 1 ≥ Q / |Chunk| + κ + log (Q + |Chunk|) +`
`√(2 * (Q / |Chunk|) * (κ + log (Q + |Chunk|)))`,
the joint correctness failure probability over `Q` i.i.d. uniform queries is at most
`Real.exp (-κ)`. -/
theorem toOuterMeasure_runQueries_replicate_ne_le_exp [DecidableEq Offset]
    (db : Chunk × Offset → Bool) {Q M₁ M₂ : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hM₁ : Fintype.card Offset * (κ + Real.log (Q + Fintype.card Chunk)) ≤ M₁)
    (hM₂ : (Q : ℝ) / Fintype.card Chunk + (κ + Real.log (Q + Fintype.card Chunk)) +
      Real.sqrt (2 * ((Q : ℝ) / Fintype.card Chunk) *
        (κ + Real.log (Q + Fintype.card Chunk))) ≤ (M₂ : ℝ) + 1) :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate Q (ProbComp.uniform (Chunk × Offset))
      let βs ← (pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map db}).toReal ≤
      Real.exp (-κ) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have hzero :
        ProbComp.eval (do
          let xs ← OracleComp.replicate 0 (ProbComp.uniform (Chunk × Offset))
          let βs ← (pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs
          pure (xs, βs)) = PMF.pure ([], []) := by
      simp only [OracleComp.replicate_zero, Scheme.runQueries, Scheme.runQueriesFrom,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]
    rw [hzero]
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, List.map_nil, ne_eq,
      not_true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  have hc1 : (1 : ℝ) ≤ Fintype.card Chunk := by exact_mod_cast Fintype.card_pos (α := Chunk)
  have ho_pos : (0 : ℝ) < Fintype.card Offset := by exact_mod_cast Fintype.card_pos (α := Offset)
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hsum_ge1 : (1 : ℝ) ≤ Q + Fintype.card Chunk := by linarith
  have hsum_pos : (0 : ℝ) < Q + Fintype.card Chunk := by linarith
  set μ : ℝ := (Q : ℝ) / Fintype.card Chunk
  set t : ℝ := κ + Real.log (Q + Fintype.card Chunk)
  have hμ_pos : 0 < μ := div_pos hQ_pos (by linarith)
  have ht_nn : 0 ≤ t := add_nonneg hκ (Real.log_nonneg hsum_ge1)
  set r : ℝ := Real.sqrt (2 * μ * t)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hM₂_base : μ ≤ (M₂ : ℝ) + 1 := by linarith
  have hterm1 :
      (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ ≤ Real.exp (-t) := by
    refine (one_sub_inv_pow_le_exp (by exact_mod_cast Fintype.card_pos (α := Offset)) M₁).trans ?_
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ ho_pos]
    simpa only [mul_comm] using hM₁
  have hterm2 :
      Real.exp (-(((M₂ : ℝ) + 1 - μ) ^ 2 / ((M₂ : ℝ) + 1 + μ))) ≤ Real.exp (-t) := by
    refine Real.exp_le_exp.mpr ?_
    set Δ : ℝ := (M₂ : ℝ) + 1 - μ
    have hΔ_ge : t + r ≤ Δ := by dsimp only [Δ]; linarith
    have hΔ_nn : 0 ≤ Δ := by linarith
    have hden_pos : 0 < (M₂ : ℝ) + 1 + μ := by positivity
    have hden_eq : (M₂ : ℝ) + 1 + μ = 2 * μ + Δ := by dsimp only [Δ]; ring
    have hr_sq : r ^ 2 = 2 * μ * t := Real.sq_sqrt (by positivity)
    have hpoly : 0 ≤ (Δ - (t + r)) * (Δ + r) + t * r :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hΔ_ge) (add_nonneg hΔ_nn hr_nn))
        (mul_nonneg ht_nn hr_nn)
    have hmul : t * ((M₂ : ℝ) + 1 + μ) ≤ Δ ^ 2 := by
      rw [hden_eq]
      linarith [hpoly, hr_sq,
        show Δ ^ 2 - t * (2 * μ + Δ) = ((Δ - (t + r)) * (Δ + r) + t * r) + (r ^ 2 - 2 * μ * t) by
          ring]
    linarith [(le_div_iff₀ hden_pos).mpr hmul]
  have hmain := toOuterMeasure_runQueries_replicate_ne_le db Q M₁ M₂ hM₂_base
  have hexp_eq : (Q + Fintype.card Chunk : ℝ) * Real.exp (-t) = Real.exp (-κ) := by
    simp only [t, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hsum_pos]
    field_simp
  calc
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate Q (ProbComp.uniform (Chunk × Offset))
      let βs ← (pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map db}).toReal
        ≤ Q * Real.exp (-t) + Fintype.card Chunk * Real.exp (-t) := by
          refine hmain.trans (add_le_add ?_ ?_)
          · exact mul_le_mul_of_nonneg_left hterm1 (Nat.cast_nonneg _)
          · exact mul_le_mul_of_nonneg_left hterm2 (Nat.cast_nonneg _)
    _ = (Q + Fintype.card Chunk : ℝ) * Real.exp (-t) := by ring
    _ = Real.exp (-κ) := hexp_eq

end UniformQueriesFailure

end Cslib.Crypto.Protocols.PIR.Preprocessing.Piano
