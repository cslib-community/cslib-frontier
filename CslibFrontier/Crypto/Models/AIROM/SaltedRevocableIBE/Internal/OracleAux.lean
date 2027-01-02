/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Internal Probabilistic-Oracle Helpers for Salted Revocable IBE

Internal proof module scoped to `SaltedRevocableIBE/Internal/` (keeping this formalization strictly
additive without touching high-fan-in hub modules `AIROM.Core`, `Oracle.Simulation`, or
`Oracle.RunState`):

* `bind_runLog_resample_unqueried`: adaptive unqueried-coordinate resampling for `BitFixingOracle`
  against `ProbOracleComp.runLog` with an `Option D` target coordinate selector.
* `good_of_mem_support_runWith_det`: backward propagation of a state predicate across a
  deterministic stateful oracle run (derived from `ProbOracleComp.runWith_invariant`).
* `tsum_eval_runState_le_of_good`: expectation-level projection inequality between two deterministic
  stateful oracle handlers that intertwine on good transitions.
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

section UnqueriedResample

variable {D R α : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]

private theorem tsum_split_unqueried_opt {P : ℕ} (O : BitFixingOracle D R P)
    (p : ProbOracleComp (fun _ : D => R) α) (f : (D → R) → α → Option D)
    (kBase kUnq : (D → R) → α × List (D × R) → D → ℝ≥0∞)
    (kNone : (D → R) → α × List (D × R) → ℝ≥0∞) :
    (∑' H, O.toPMF H * ∑' z, ProbComp.eval (p.runLog fun x => pure (H x)) z *
      match f H z.1 with
      | none => kNone H z
      | some x₀ => if z.2.any (fun q => decide (q.1 = x₀)) then kBase H z x₀ else kUnq H z x₀) =
    (∑' H, O.toPMF H * ∑' z, ProbComp.eval (p.runLog fun x => pure (H x)) z *
      match f H z.1 with
      | none => kNone H z
      | some x₀ => if z.2.any (fun q => decide (q.1 = x₀)) then kBase H z x₀ else 0) +
    ∑' x₀ : D, ∑' H, O.toPMF H * ∑' z, ProbComp.eval (p.runLog fun x => pure (H x)) z *
      (if f H z.1 = some x₀ ∧ !z.2.any (fun q => decide (q.1 = x₀)) then kUnq H z x₀ else 0) := by
  have hpt (H : D → R) (z : α × List (D × R)) :
      (match f H z.1 with
        | none => kNone H z
        | some x₀ => if z.2.any (fun q => decide (q.1 = x₀)) then kBase H z x₀ else kUnq H z x₀) =
      (match f H z.1 with
        | none => kNone H z
        | some x₀ => if z.2.any (fun q => decide (q.1 = x₀)) then kBase H z x₀ else 0) +
      ∑' x₀ : D,
        if f H z.1 = some x₀ ∧ !z.2.any (fun q => decide (q.1 = x₀)) then kUnq H z x₀ else 0 := by
    cases hf : f H z.1 with
    | none => simp
    | some x =>
      rw [tsum_eq_single x (fun x₀ hne => by simp [Ne.symm hne])]
      by_cases hq : z.2.any (fun q => decide (q.1 = x)) = true <;> simp [hq]
  simp_rw [hpt, mul_add, tsum_add, mul_add, tsum_add]
  congr 1
  simp_rw [← ENNReal.tsum_mul_left]
  refine (tsum_congr fun _ => ?_).trans tsum_comm
  rw [tsum_comm]

private theorem tsum_unqueried_fiber_resample_opt {P : ℕ} (O : BitFixingOracle D R P)
    (p : ProbOracleComp (fun _ : D => R) α) (S : Set D) (hS : ∀ x ∈ S, x ∉ O.fixed)
    (f : (D → R) → α → Option D) (hf_indep : ∀ H v x y, x ∈ S → f (Function.update H x y) v = f H v)
    (k : (D → R) → α → List (D × R) → PMF Bool) (b : Bool) (x₀ : D) (hx₀ : x₀ ∈ S) :
    (∑' H, O.toPMF H * ∑' z, ProbComp.eval (p.runLog fun x => pure (H x)) z *
      (if f H z.1 = some x₀ ∧ !z.2.any (fun q => decide (q.1 = x₀)) then k H z.1 z.2 b else 0)) =
    (∑' H, O.toPMF H * ∑' z, ProbComp.eval (p.runLog fun x => pure (H x)) z *
      (if f H z.1 = some x₀ ∧ !z.2.any (fun q => decide (q.1 = x₀)) then
        ((PMF.uniformOfFintype R).bind fun y => k (Function.update H x₀ y) z.1 z.2) b
      else 0)) := by
  classical
  conv_lhs => rw [← O.toPMF_bind_update_uniform (hS x₀ hx₀)]
  simp only [PMF.bind_apply, PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun H => ?_
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  congr 1
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  simp_rw [ite_mul, zero_mul, tsum_ite_eq, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun z => ?_
  by_cases hc : f H z.1 = some x₀ ∧ !z.2.any (fun q => decide (q.1 = x₀))
  · rcases hc with ⟨hfx, hnot⟩
    have hagree (y : R) :
        ProbComp.eval (p.runLog fun x => pure (Function.update H x₀ y x)) z =
          ProbComp.eval (p.runLog fun x => pure (H x)) z :=
      ProbOracleComp.eval_runLog_apply_eq_of_agree (bad := fun q => q = x₀)
        (fun q hq => by simp [hq]) p fun q hq heq => by
          simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hnot
          exact hnot q hq heq
    simp only [hf_indep H z.1 x₀ _ hx₀, hfx, hnot, and_self, ↓reduceIte, hagree,
      ← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => by ring
  · have hzero (y : R) :
        ¬ (f (Function.update H x₀ y) z.1 = some x₀ ∧ !z.2.any (fun q => decide (q.1 = x₀))) := by
      simpa [hf_indep H z.1 x₀ y hx₀] using hc
    simp only [hc, hzero, ↓reduceIte, mul_zero, tsum_zero]

/-- Adaptive unqueried-coordinate resampling for `BitFixingOracle` against `ProbOracleComp.runLog`:
whenever `f H v = some x0` lies in an unfixed set `S` and `f` does not depend on coordinates in `S`,
resampling `H x0` uniformly whenever `x0` was not queried during `p` preserves the overall output
distribution. -/
public theorem bind_runLog_resample_unqueried {P : ℕ} (O : BitFixingOracle D R P)
    (p : ProbOracleComp (fun _ : D => R) α) (S : Set D) (hS : ∀ x ∈ S, x ∉ O.fixed)
    (f : (D → R) → α → Option D) (hfS : ∀ H v x, f H v = some x → x ∈ S)
    (hf_indep : ∀ H v x y, x ∈ S → f (Function.update H x y) v = f H v)
    (k : (D → R) → α → List (D × R) → PMF Bool) :
    (O.toPMF.bind fun H => (ProbComp.eval (p.runLog fun x => pure (H x))).bind fun z =>
      k H z.1 z.2) =
    (O.toPMF.bind fun H => (ProbComp.eval (p.runLog fun x => pure (H x))).bind fun z =>
      match f H z.1 with
      | none => k H z.1 z.2
      | some x₀ =>
        if z.2.any (fun q => decide (q.1 = x₀)) then k H z.1 z.2
        else (PMF.uniformOfFintype R).bind fun y => k (Function.update H x₀ y) z.1 z.2) := by
  ext b
  simp only [PMF.bind_apply]
  have hlhs (H : D → R) (z : α × List (D × R)) :
      k H z.1 z.2 b = match f H z.1 with
        | none => k H z.1 z.2 b
        | some x₀ => if z.2.any (fun q => decide (q.1 = x₀)) then k H z.1 z.2 b
          else k H z.1 z.2 b := by
    cases f H z.1 <;> simp
  have hrhs (H : D → R) (z : α × List (D × R)) :
      (match f H z.1 with
        | none => k H z.1 z.2
        | some x₀ =>
          if z.2.any (fun q => decide (q.1 = x₀)) then k H z.1 z.2
          else (PMF.uniformOfFintype R).bind fun y => k (Function.update H x₀ y) z.1 z.2) b =
      match f H z.1 with
        | none => k H z.1 z.2 b
        | some x₀ =>
          if z.2.any (fun q => decide (q.1 = x₀)) then k H z.1 z.2 b
          else ((PMF.uniformOfFintype R).bind fun y => k (Function.update H x₀ y) z.1 z.2) b := by
    cases f H z.1 with
    | none => rfl
    | some x₀ =>
      dsimp only
      split_ifs <;> rfl
  refine (tsum_congr fun H => congrArg _ (tsum_congr fun z => congrArg _ (hlhs H z))).trans
    (Eq.trans ?_ (tsum_congr fun H => congrArg _ (tsum_congr fun z => congrArg _ (hrhs H z).symm)))
  rw [tsum_split_unqueried_opt O p f (fun H z _ => k H z.1 z.2 b) (fun H z _ => k H z.1 z.2 b)
      (fun H z => k H z.1 z.2 b),
    tsum_split_unqueried_opt O p f (fun H z _ => k H z.1 z.2 b)
      (fun H z x₀ => ((PMF.uniformOfFintype R).bind fun y => k (Function.update H x₀ y) z.1 z.2) b)
      (fun H z => k H z.1 z.2 b)]
  congr 1
  refine tsum_congr fun x₀ => ?_
  by_cases hx₀ : x₀ ∈ S
  · exact tsum_unqueried_fiber_resample_opt O p S hS f hf_indep k b x₀ hx₀
  · have hzero (H : D → R) (z : α × List (D × R)) : f H z.1 ≠ some x₀ :=
      fun h => hx₀ (hfS H z.1 x₀ h)
    simp [hzero]

end UnqueriedResample

section DetProjection

/-- Backward propagation of a state predicate across a deterministic stateful oracle run, derived
from `ProbOracleComp.runWith_invariant` on the negated predicate. -/
public theorem good_of_mem_support_runWith_det {Q R α σ : Type}
    (O : Q → σ → R × σ) (Good : σ → Prop)
    (hback : ∀ q s, Good (O q s).2 → Good s) :
    ∀ (A : ProbOracleComp (fun _ : Q => R) α) (s : σ) (z : α × σ),
      z ∈ (ProbOracleComp.runWith (fun q u => PMF.pure (O q u)) A s).support →
      Good z.2 → Good s := by
  intro A s z hz hg
  by_contra hns
  exact ProbOracleComp.runWith_invariant (fun q u => PMF.pure (O q u)) (fun u => ¬ Good u)
    (fun q u hu _ u' hstep => by
      rw [PMF.mem_support_pure_iff] at hstep
      have hsnd : u' = (O q u).2 := congrArg Prod.snd hstep
      exact fun hg' => hu (hback q u (hsnd ▸ hg')))
    A s hns z.1 z.2 hz hg

/-- Expectation-level projection bound for deterministic stateful oracle handlers: if `Good`
propagates backward across every query of `O1`, `proj` intertwines `O1` with `O2` on every query
whose post-state is `Good`, and `P1 (a, t) <= if Good t then P2 (a, proj t) else 0`, then the
expectation of `P1` under `O1` is bounded by the expectation of `P2` under `O2`. -/
public theorem tsum_eval_runState_le_of_good {Q R α σ₁ σ₂ : Type}
    (O₁ : Q → σ₁ → R × σ₁) (O₂ : Q → σ₂ → R × σ₂)
    (Good : σ₁ → Prop) (proj : σ₁ → σ₂)
    (hback : ∀ q s, Good (O₁ q s).2 → Good s)
    (hagree : ∀ q s, Good (O₁ q s).2 →
      (O₁ q s).1 = (O₂ q (proj s)).1 ∧ proj (O₁ q s).2 = (O₂ q (proj s)).2)
    (P₁ : α × σ₁ → ℝ≥0∞) (P₂ : α × σ₂ → ℝ≥0∞)
    (hP_good : ∀ a t, Good t → P₁ (a, t) ≤ P₂ (a, proj t))
    (hP_bad : ∀ a t, ¬ Good t → P₁ (a, t) = 0) :
    ∀ (A : ProbOracleComp (fun _ : Q => R) α) (s : σ₁),
      (∑' z : α × σ₁, ProbComp.eval ((A.runState fun q u => pure (O₁ q u)).run s) z * P₁ z) ≤
        ∑' w : α × σ₂, ProbComp.eval ((A.runState fun q u => pure (O₂ q u)).run (proj s)) w *
          P₂ w := by
  intro A
  simp_rw [eval_runState, ProbComp.eval_pure]
  induction A using ProbOracleComp.induction with
  | pure a =>
    intro s
    simp only [runWith_pure, PMF.pure_apply]
    rw [tsum_eq_single (a, s) (fun _ hz => by simp [hz]),
      tsum_eq_single (a, proj s) (fun _ hw => by simp [hw])]
    simp only [↓reduceIte, one_mul]
    by_cases hg : Good s
    · exact hP_good a s hg
    · rw [hP_bad a s hg]
      exact zero_le
  | sample_bind n cont ih =>
    intro s
    simp only [runWith_sample_bind, PMF.bind_apply]
    simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
    conv_lhs => rw [tsum_comm]
    conv_rhs => rw [tsum_comm]
    refine tsum_le_tsum fun u => ?_
    simp_rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (ih u s) zero_le
  | query_bind q cont ih =>
    intro s
    simp only [runWith_bind, runWith_query, PMF.pure_bind]
    by_cases hpost : Good (O₁ q s).2
    · obtain ⟨hr, hs⟩ := hagree q s hpost
      rw [← hr, ← hs]
      exact ih (O₁ q s).1 (O₁ q s).2
    · have hzero : ∀ z : α × σ₁,
          ProbOracleComp.runWith (fun q u => PMF.pure (O₁ q u)) (cont (O₁ q s).1) (O₁ q s).2 z *
            P₁ z = 0 := by
        rintro ⟨a, t⟩
        by_cases hmem : (a, t) ∈
            (ProbOracleComp.runWith (fun q u => PMF.pure (O₁ q u)) (cont (O₁ q s).1)
              (O₁ q s).2).support
        · have hng : ¬ Good t := fun hg =>
            hpost (good_of_mem_support_runWith_det O₁ Good hback (cont (O₁ q s).1) (O₁ q s).2
              (a, t) hmem hg)
          simp [hP_bad a t hng]
        · rw [PMF.mem_support_iff, not_not] at hmem
          simp [hmem]
      simp [hzero]

end DetProjection

end Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal
