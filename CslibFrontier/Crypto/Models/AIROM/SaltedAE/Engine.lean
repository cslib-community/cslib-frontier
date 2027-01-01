/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAE.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Slice-Planting and Cylinder-Accounting Engine for Salted AE

This internal module provides the shared slice-planting, key-hit flagging, and cylinder-accounting
lemmas used by `CslibFrontier.Crypto.Models.AIROM.SaltedAE.IntCtxt` and
`CslibFrontier.Crypto.Models.AIROM.SaltedAE.IndCpa`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### `cylinderAcc` Helpers -/

private theorem sample_query_bind {D R α : Type} (m : ℕ)
    (contP : unifSpec m → ProbComp α) (cont : α → ProbOracleComp (fun _ : D => R) Bool) :
    ProbOracleComp.sample (OracleComp.query m >>= contP) >>= cont =
      OracleComp.query (Sum.inl m) >>= fun a => ProbOracleComp.sample (contP a) >>= cont := by
  rw [show ProbOracleComp.sample (OracleComp.query m >>= contP) =
      OracleComp.query (Sum.inl m) >>= fun a => ProbOracleComp.sample (contP a) from
        OracleComp.substitute_bind _ _ _]
  exact bind_assoc (m := ProbOracleComp (fun _ : D => R)) _ _ _

/-- Upper bound on `cylinderAcc` after a private `ProbComp` sample. -/
public theorem saltedAE_cylinderAcc_sample_le {D R α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] (μ : PMF (D → R)) (J : Finset D) (z : D → R)
    (p : ProbComp α) (cont : α → ProbOracleComp (fun _ : D => R) Bool) {C : ℝ}
    (h : ∀ v, cylinderAcc μ J z (cont v) ≤ C) :
    cylinderAcc μ J z (ProbOracleComp.sample p >>= cont) ≤ C := by
  induction p using OracleComp.induction with
  | pure v => simpa using h v
  | query_bind m contP ih =>
    rw [show ProbOracleComp.sample (PFunctor.FreeM.bind (OracleComp.query m) contP) >>= cont =
        OracleComp.query (Sum.inl m) >>= fun a => ProbOracleComp.sample (contP a) >>= cont from
          sample_query_bind m contP cont,
      cylinderAcc_query_inl]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ih a)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]

/-- Difference bound comparing `cylinderAcc` against a scaled `ProbComp` after a private sample. -/
public theorem saltedAE_abs_cylinderAcc_sample_sub_le {D R α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] (μ : PMF (D → R)) (J : Finset D) (z : D → R)
    (p : ProbComp α) (f : α → ProbOracleComp (fun _ : D => R) Bool) (g : α → ProbComp Bool)
    {c C : ℝ} (h : ∀ v, |cylinderAcc μ J z (f v) - c * Pr[g v]| ≤ C) :
    |cylinderAcc μ J z (ProbOracleComp.sample p >>= f) - c * Pr[p >>= g]| ≤ C := by
  induction p using OracleComp.induction with
  | pure v => simpa using h v
  | query_bind m contP ih =>
    rw [show ProbOracleComp.sample (PFunctor.FreeM.bind (OracleComp.query m) contP) >>= f =
        OracleComp.query (Sum.inl m) >>= fun a => ProbOracleComp.sample (contP a) >>= f from
          sample_query_bind m contP f,
      show PFunctor.FreeM.bind (OracleComp.query m) contP >>= g =
        OracleComp.query m >>= fun a => contP a >>= g from bind_assoc (m := ProbComp) _ _ _,
      cylinderAcc_query_inl, saltedAE_prob_unifFin_bind, mul_left_comm c,
      ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => ih a)) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]

/-- Union bound on `cylinderAcc` for the disjunction of two Boolean oracle computations. -/
public theorem saltedAE_cylinderAcc_or_le {D R : Type} [Fintype D] [DecidableEq D] [Fintype R]
    [DecidableEq R] (μ : PMF (D → R)) (J : Finset D) (z : D → R)
    (p₁ p₂ : ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc μ J z (p₁ >>= fun b₁ => p₂ >>= fun b₂ => pure (b₁ || b₂)) ≤
      cylinderAcc μ J z p₁ + cylinderAcc μ J z p₂ := by
  unfold cylinderAcc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun H _ => ?_
  by_cases hJ : ∀ x ∈ J, H x = z x
  · rw [ite_eq_left hJ, ite_eq_left hJ, ite_eq_left hJ, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simp only [run_bind, run_pure, ProbComp.probability_bind, ProbComp.eval_pure, PMF.pure_apply]
    have h1 := Probability.PMF.sum_toReal (ProbComp.eval (p₁.run fun x => pure (H x)))
    have h2 := Probability.PMF.sum_toReal (ProbComp.eval (p₂.run fun x => pure (H x)))
    simp only [Fintype.sum_bool] at h1 h2 ⊢
    simp only [Bool.true_or, Bool.false_or, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_one, ENNReal.toReal_zero, mul_one, mul_zero, add_zero]
    nlinarith [ENNReal.toReal_nonneg (a := ProbComp.eval (p₁.run fun x => pure (H x)) true),
      ENNReal.toReal_nonneg (a := ProbComp.eval (p₁.run fun x => pure (H x)) false),
      ENNReal.toReal_nonneg (a := ProbComp.eval (p₂.run fun x => pure (H x)) true),
      ENNReal.toReal_nonneg (a := ProbComp.eval (p₂.run fun x => pure (H x)) false)]
  · rw [ite_eq_right hJ, ite_eq_right hJ, ite_eq_right hJ, add_zero]

/-- Pull a uniform `Fintype` sample outside `cylinderAcc`. -/
public theorem saltedAE_cylinderAcc_sample_unif_eq {D R α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] [Fintype α] [Nonempty α] (μ : PMF (D → R)) (J : Finset D)
    (z : D → R) (cont : α → ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc μ J z (ProbOracleComp.sample ($ᵗ α) >>= cont) =
      (Fintype.card α : ℝ)⁻¹ * ∑ a : α, cylinderAcc μ J z (cont a) := by
  unfold cylinderAcc
  simp_rw [run_bind, run_sample, saltedAE_prob_unif_bind, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  by_cases hJ : ∀ x ∈ J, H x = z x
  · rw [ite_eq_left hJ]
    exact Finset.sum_congr rfl fun a _ => by
      rw [ite_eq_left hJ]
      ring
  · rw [ite_eq_right hJ]
    exact (Finset.sum_eq_zero fun a _ => by
      rw [ite_eq_right hJ, mul_zero]).symm

/-- Exact probability of a cylinder event under the uniform random oracle. -/
public theorem saltedAE_cylinderAcc_uniform_eq {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] (J : Finset D) (w : D → R) :
    Pr[uniformOracle D R, {f | ∀ x ∈ J, f x = w x}] = 1 / (Fintype.card R : ℝ) ^ J.card := by
  classical
  have hevent : {f : D → R | ∀ x ∈ J, f x = w x} =
      (fun f : D → R => J.restrict f) ⁻¹' {J.restrict w} := by
    ext f
    exact ⟨fun h => funext fun x => h x.val x.property, fun h x hx => congrFun h ⟨x, hx⟩⟩
  rw [uniformOracle, hevent, ← PMF.toOuterMeasure_map_apply,
    Probability.PMF.uniformOfFintype_pi_map_restrict, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply]
  simp

/-! ### Slice-Planting and Key-Hit Engine -/

section SliceEngine

variable {Salt K X R : Type}

private def plantSlice [DecidableEq Salt] [DecidableEq K] [DecidableEq X] (a : Salt) (k : K)
    (s : Finset X) (H : Salt × K × X → R) (f : X → R) : Salt × K × X → R :=
  fun (a', k', x') => if a' = a ∧ k' = k ∧ x' ∈ s then f x' else H (a', k', x')

/-- Replace the `(a, k)`-slice of `H` with `f`. -/
@[expose] public def saltedAEPlantOracle [DecidableEq Salt] [DecidableEq K] (a : Salt) (k : K)
    (H : Salt × K × X → R) (f : X → R) : Salt × K × X → R :=
  fun (a', k', x') => if a' = a ∧ k' = k then f x' else H (a', k', x')

private theorem plantSlice_insert_comm [DecidableEq Salt] [DecidableEq K] [DecidableEq X]
    (a : Salt) (k : K) {x : X} {s : Finset X} (hxs : x ∉ s)
    (H : Salt × K × X → R) (f : X → R) (y : R) :
    plantSlice a k (insert x s) H (Function.update f x y) =
      plantSlice a k s (Function.update H (a, k, x) y) f := by
  funext ⟨a', k', x'⟩
  by_cases h0 : (a', k', x') = (a, k, x)
  · obtain ⟨rfl, rfl, rfl⟩ := h0
    simp [plantSlice, hxs]
  · simp only [plantSlice, Finset.mem_insert, Function.update_of_ne h0]
    by_cases h2 : a' = a ∧ k' = k ∧ x' ∈ s
    · simp [h2, Function.update_of_ne (fun h => hxs (h ▸ h2.2.2) : x' ≠ x)]
    · have h1 : ¬ (a' = a ∧ k' = k ∧ (x' = x ∨ x' ∈ s)) := by
        rintro ⟨rfl, rfl, rfl | hx'⟩
        · exact h0 rfl
        · exact h2 ⟨rfl, rfl, hx'⟩
      simp [h2, h1]

/-- Re-sampling the unfixed `(a, k)`-slice preserves `O.toPMF`. -/
public theorem saltedAE_toPMF_bind_plantOracle
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × K × X) R P) (a : Salt) (k : K)
    (hfree : ∀ x : X, (a, k, x) ∉ O.fixed) :
    (O.toPMF.bind fun H => (uniformOracle X R).map fun f => saltedAEPlantOracle a k H f) =
      O.toPMF := by
  have hslice : ∀ (s : Finset X), (∀ x ∈ s, (a, k, x) ∉ O.fixed) →
      (O.toPMF.bind fun H => (uniformOracle X R).map fun f => plantSlice a k s H f) = O.toPMF := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      have h0 (H : Salt × K × X → R) :
          ((uniformOracle X R).map fun f => plantSlice a k ∅ H f) = PMF.pure H := by
        have heq : (fun f : X → R => plantSlice a k ∅ H f) = fun _ => H :=
          funext fun _ => funext fun _ => by simp [plantSlice]
        rw [heq]
        exact PMF.map_const _ _
      exact (congrArg (O.toPMF.bind ·) (funext h0)).trans (PMF.bind_pure _)
    | @insert x s hxs ih =>
      intro hdisj
      have hstep (H : Salt × K × X → R) :
          ((uniformOracle X R).map fun f => plantSlice a k (insert x s) H f) =
            (PMF.uniformOfFintype R).bind fun y =>
              (uniformOracle X R).map fun f =>
                plantSlice a k s (Function.update H (a, k, x) y) f := by
        conv_lhs => rw [uniformOracle, ← Probability.PMF.uniformOfFintype_update x]
        simp only [uniformOracle, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind,
          plantSlice_insert_comm a k hxs]
      calc (O.toPMF.bind fun H => (uniformOracle X R).map fun f => plantSlice a k (insert x s) H f)
          = (O.toPMF.bind fun H => (PMF.uniformOfFintype R).bind fun y =>
              (uniformOracle X R).map fun f =>
                plantSlice a k s (Function.update H (a, k, x) y) f) :=
            congrArg (O.toPMF.bind ·) (funext hstep)
        _ = ((O.toPMF.bind fun H => (PMF.uniformOfFintype R).map fun y =>
              Function.update H (a, k, x) y).bind fun H =>
                (uniformOracle X R).map fun f => plantSlice a k s H f) := by
            simp only [pmf_norm, Function.comp_def]
        _ = O.toPMF := by
            rw [O.toPMF_bind_update_uniform (hdisj x (Finset.mem_insert_self x s)),
              ih fun x' hx' => hdisj x' (Finset.mem_insert_of_mem hx')]
  have heq : (fun (H : Salt × K × X → R) (f : X → R) => plantSlice a k Finset.univ H f) =
      saltedAEPlantOracle a k := funext fun _ => funext fun _ => funext fun _ => by
    simp [plantSlice, saltedAEPlantOracle]
  simpa only [heq] using hslice Finset.univ fun x _ => hfree x

/-- Stateful oracle answering with `H` and latching `true` on any query to slice `(a, k)`. -/
@[expose] public def saltedAEFlagKeyOracle [DecidableEq Salt] [DecidableEq K] (H : Salt × K × X → R)
    (a : Salt) (k : K) : Salt × K × X → StateT Bool ProbComp R :=
  fun (a', k', x') s => pure (H (a', k', x'), s || decide (a' = a ∧ k' = k))

/-- Run `p` against `saltedAEFlagKeyOracle H a k` starting at flag `s`, returning `true` if hit
and otherwise running `next`. -/
@[expose] public def saltedAEEvalFlag {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × X → R) (a : Salt) (k : K) (s : Bool)
    (p : ProbOracleComp (fun _ : Salt × K × X => R) α) (next : α → ProbComp Bool) : ProbComp Bool :=
  (ProbOracleComp.runState p (saltedAEFlagKeyOracle H a k)).run s >>=
    fun vh => if vh.2 then pure true else next vh.1

private theorem prob_evalFlag_inl {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × X → R) (a : Salt) (k : K) (s : Bool) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : Salt × K × X => R) α)
    (next : α → ProbComp Bool) :
    Pr[saltedAEEvalFlag H a k s (OracleComp.query (Sum.inl m) >>= cont) next] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[saltedAEEvalFlag H a k s (cont c) next] :=
  saltedAE_prob_unifFin_bind fun c => saltedAEEvalFlag H a k s (cont c) next

private theorem evalFlag_true {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × X → R) (a : Salt) (k : K)
    (p : ProbOracleComp (fun _ : Salt × K × X => R) α) (next : α → ProbComp Bool) :
    Pr[saltedAEEvalFlag H a k true p next] = 1 := by
  induction p using OracleComp.induction with
  | pure v => simp [saltedAEEvalFlag, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[saltedAEEvalFlag H a k true (OracleComp.query (Sum.inl m) >>= cont) next] = 1
      rw [prob_evalFlag_inl]
      simp_rw [ih]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (by positivity)]
    | inr q =>
      change Pr[saltedAEEvalFlag H a k true (ProbOracleComp.query q >>= cont) next] = 1
      have hs : saltedAEEvalFlag H a k true (ProbOracleComp.query q >>= cont) next =
          saltedAEEvalFlag H a k true (cont (H q)) next := by
        simp only [saltedAEEvalFlag, runState_bind, runState_query, StateT.run_bind]
        dsimp only [saltedAEFlagKeyOracle, StateT.run]
        simp only [pure_bind, Bool.true_or]
      rw [hs]
      exact ih (H q)

private theorem prob_evalFlag_inr {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × X → R) (a : Salt) (k : K) (q : Salt × K × X)
    (cont : R → ProbOracleComp (fun _ : Salt × K × X => R) α) (next : α → ProbComp Bool) :
    Pr[saltedAEEvalFlag H a k false (OracleComp.query (Sum.inr q) >>= cont) next] =
      if q.1 = a ∧ q.2.1 = k then 1 else Pr[saltedAEEvalFlag H a k false (cont (H q)) next] := by
  have hs : saltedAEEvalFlag H a k false (ProbOracleComp.query q >>= cont) next =
      saltedAEEvalFlag H a k (decide (q.1 = a ∧ q.2.1 = k)) (cont (H q)) next := by
    simp only [saltedAEEvalFlag, runState_bind, runState_query, StateT.run_bind]
    dsimp only [saltedAEFlagKeyOracle, StateT.run]
    simp only [pure_bind, Bool.false_or]
  change Pr[saltedAEEvalFlag H a k false (ProbOracleComp.query q >>= cont) next] = _
  rw [hs]
  by_cases h : q.1 = a ∧ q.2.1 = k <;> simp [h, evalFlag_true]

/-- Separate a planted-slice step from a blind step by the key-hit probability. -/
public theorem saltedAE_abs_plant_step_le {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × X → R) (f : X → R) (a : Salt) (k : K)
    {p : ProbOracleComp (fun _ : Salt × K × X => R) α}
    (c₁ c₂ : α → ProbOracleComp (fun _ : Salt × K × X => R) Bool) (h : α → ProbComp Bool)
    (hbase : ∀ v,
      |Pr[(c₁ v).run fun x => pure (saltedAEPlantOracle a k H f x)] -
        Pr[(c₂ v).run fun x => pure (H x)]| ≤ Pr[h v]) :
    |Pr[(p >>= c₁).run fun x => pure (saltedAEPlantOracle a k H f x)] -
      Pr[(p >>= c₂).run fun x => pure (H x)]| ≤ Pr[saltedAEEvalFlag H a k false p h] := by
  induction p using OracleComp.induction with
  | pure v => simpa [saltedAEEvalFlag, runState_pure, pure_bind] using hbase v
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change |Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= fun v => cont v >>= c₁) _] -
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= fun v => cont v >>= c₂) _]| ≤
          Pr[saltedAEEvalFlag H a k false (OracleComp.query (Sum.inl m) >>= cont) h]
      rw [prob_run_query_inl, prob_run_query_inl, prob_evalFlag_inl,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ih c)) (by positivity)
    | inr q =>
      change |Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= fun v => cont v >>= c₁) _] -
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= fun v => cont v >>= c₂) _]| ≤
          Pr[saltedAEEvalFlag H a k false (OracleComp.query (Sum.inr q) >>= cont) h]
      rw [prob_run_query_inr, prob_run_query_inr, prob_evalFlag_inr]
      by_cases hqk : q.1 = a ∧ q.2.1 = k
      · rw [ite_eq_left hqk]
        exact saltedAE_abs_prob_sub_le_one _ _
      · rw [ite_eq_right hqk,
          show saltedAEPlantOracle a k H f q = H q by simp [saltedAEPlantOracle, hqk]]
        exact ih (H q)

/-- Union bound on the sum over keys `k` of `saltedAEEvalFlag` for an `n`-query program. -/
public theorem saltedAE_sum_evalFlag_le {α : Type} [Fintype K] [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × X → R) (a : Salt) {p : ProbOracleComp (fun _ : Salt × K × X => R) α} {n : ℕ}
    (hp : p.IsQueryBounded n) (next : K → α → ProbComp Bool) {C : ℝ}
    (hnext : ∀ v, ∑ k : K, Pr[next k v] ≤ C) :
    ∑ k : K, Pr[saltedAEEvalFlag H a k false p (next k)] ≤ C + (n : ℝ) := by
  induction hp with
  | pure v m =>
    have hrew (k : K) : Pr[saltedAEEvalFlag H a k false (pure v) (next k)] = Pr[next k v] := by
      simp [saltedAEEvalFlag, runState_pure, pure_bind]
    simp_rw [hrew]
    linarith [hnext v, Nat.cast_nonneg (α := ℝ) m]
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      simp_rw [prob_evalFlag_inl H a _ false d cont]
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr q =>
      simp only [Sum.elim_inr]
      simp_rw [prob_evalFlag_inr H a _ q cont]
      by_cases ha : q.1 = a
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q.2.1), ite_eq_left ⟨ha, rfl⟩]
        have hrest : ∑ k ∈ Finset.univ.erase q.2.1,
            (if q.1 = a ∧ q.2.1 = k then (1 : ℝ) else
              Pr[saltedAEEvalFlag H a k false (cont (H q)) (next k)]) ≤ C + (m : ℝ) :=
          (Finset.sum_congr rfl fun k hk => by
            simp only [Ne.symm (Finset.ne_of_mem_erase hk), and_false, ↓reduceIte]).trans_le <|
            (Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans (ih (H q))
        cast_linarith
      · have hrest : ∑ k : K,
            (if q.1 = a ∧ q.2.1 = k then (1 : ℝ) else
              Pr[saltedAEEvalFlag H a k false (cont (H q)) (next k)]) =
            ∑ k : K, Pr[saltedAEEvalFlag H a k false (cont (H q)) (next k)] :=
          Finset.sum_congr rfl fun k _ => by simp only [ha, false_and, ↓reduceIte]
        rw [hrest]
        have ihq := ih (H q)
        cast_linarith

/-- Expectation invariance under re-sampling an unfixed `(a, k)`-slice of `O.toPMF`. -/
public theorem saltedAE_sum_toReal_plantOracle_eq
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × K × X) R P) (a : Salt) (k : K)
    (hfree : ∀ x : X, (a, k, x) ∉ O.fixed) (g : (Salt × K × X → R) → ℝ) :
    ∑ H, (O.toPMF H).toReal * g H =
      ∑ H, (O.toPMF H).toReal *
        ∑ f : X → R, (uniformOracle X R f).toReal * g (saltedAEPlantOracle a k H f) := by
  classical
  conv_lhs => rw [← saltedAE_toPMF_bind_plantOracle O a k hfree]
  simp only [Probability.PMF.bind_apply_toReal, PMF.map_apply, tsum_fintype]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  calc _ = ∑ y, ∑ f : X → R,
          if y = saltedAEPlantOracle a k H f then
            (O.toPMF H).toReal * ((uniformOracle X R f).toReal * g y)
          else 0 := Finset.sum_congr rfl fun y _ => by
        rw [ENNReal.toReal_sum fun f _ => by
          split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun f _ => by split_ifs <;> simp [mul_assoc]
    _ = _ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_eq_single (saltedAEPlantOracle a k H f)]
        · simp
        · intro y _ hy
          simp [hy]
        · intro h
          exact absurd (Finset.mem_univ _) h

private theorem bfrom_slice_term_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × K × X) R P)
    (realRun : Salt → K → (Salt × K × X → R) → ℝ)
    (blindRun : Salt → (Salt × K × X → R) → (X → R) → ℝ)
    (hitRun : Salt → K → (Salt × K × X → R) → (X → R) → ℝ)
    (idealRun : Salt → (Salt × K × X → R) → ℝ)
    (hreal : ∀ a k H, 0 ≤ realRun a k H ∧ realRun a k H ≤ 1)
    (hideal : ∀ a H, 0 ≤ idealRun a H ∧ idealRun a H ≤ 1) {err : ℝ}
    (hstep : ∀ a k H f,
      |realRun a k (saltedAEPlantOracle a k H f) - blindRun a H f| ≤ hitRun a k H f)
    (hblind : ∀ a H,
      |(∑ f : X → R, (uniformOracle X R f).toReal * blindRun a H f) - idealRun a H| ≤ err)
    (a : Salt) (k : K) :
    |∑ H, (O.toPMF H).toReal * (realRun a k H - idealRun a H)| ≤
      (if k ∈ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1 then (1 : ℝ) else 0) +
        (∑ H, (O.toPMF H).toReal * ∑ f, (uniformOracle X R f).toReal * hitRun a k H f) + err := by
  by_cases hk : k ∈ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
  · rw [ite_eq_left hk]
    have h1 : |∑ H, (O.toPMF H).toReal * (realRun a k H - idealRun a H)| ≤ 1 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun H _ => by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg
          (abs_sub_le_iff.mpr ⟨by linarith [(hreal a k H).2, (hideal a H).1],
            by linarith [(hreal a k H).1, (hideal a H).2]⟩)).trans_eq
        (Probability.PMF.sum_toReal O.toPMF)
    have hnn : 0 ≤ ∑ H, (O.toPMF H).toReal *
        ∑ f, (uniformOracle X R f).toReal * hitRun a k H f :=
      Finset.sum_nonneg fun H _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun f _ => mul_nonneg ENNReal.toReal_nonneg
          ((abs_nonneg _).trans (hstep a k H f)))
    have herr : 0 ≤ err := (abs_nonneg _).trans
      (hblind a (fun _ => Classical.choice ‹Nonempty R›))
    linarith
  · rw [ite_eq_right hk, zero_add]
    have hrew := saltedAE_sum_toReal_plantOracle_eq O a k
      (fun x hx => hk (Finset.mem_image.mpr ⟨(a, k, x), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩))
      (realRun a k)
    rw [show ∑ H, (O.toPMF H).toReal * (realRun a k H - idealRun a H) =
        ∑ H, (O.toPMF H).toReal *
          ((∑ f, (uniformOracle X R f).toReal * realRun a k (saltedAEPlantOracle a k H f)) -
            idealRun a H) by simp_rw [mul_sub, Finset.sum_sub_distrib, hrew]]
    have hH (H : Salt × K × X → R) :
        |(∑ f, (uniformOracle X R f).toReal * realRun a k (saltedAEPlantOracle a k H f)) -
          idealRun a H| ≤
          (∑ f, (uniformOracle X R f).toReal * hitRun a k H f) + err := by
      refine (abs_sub_le _ (∑ f, (uniformOracle X R f).toReal * blindRun a H f) _).trans
        (add_le_add ?_ (hblind a H))
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hstep a k H f) ENNReal.toReal_nonneg)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ H, |(O.toPMF H).toReal *
            ((∑ f, (uniformOracle X R f).toReal * realRun a k (saltedAEPlantOracle a k H f)) -
              idealRun a H)|
        ≤ ∑ H, (O.toPMF H).toReal *
            ((∑ f, (uniformOracle X R f).toReal * hitRun a k H f) + err) :=
          Finset.sum_le_sum fun H _ => by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hH H) ENNReal.toReal_nonneg
      _ = (∑ H, (O.toPMF H).toReal * ∑ f, (uniformOracle X R f).toReal * hitRun a k H f) +
            err := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul]

/-- Average `BF-ROM` bound via slice planting, key-hit budgeting, and blind simulation. -/
public theorem saltedAE_bfrom_slice_avg_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × K × X) R P)
    (realRun : Salt → K → (Salt × K × X → R) → ℝ)
    (blindRun : Salt → (Salt × K × X → R) → (X → R) → ℝ)
    (hitRun : Salt → K → (Salt × K × X → R) → (X → R) → ℝ)
    (idealRun : Salt → (Salt × K × X → R) → ℝ)
    (hreal : ∀ a k H, 0 ≤ realRun a k H ∧ realRun a k H ≤ 1)
    (hideal : ∀ a H, 0 ≤ idealRun a H ∧ idealRun a H ≤ 1) {budget err : ℝ}
    (hstep : ∀ a k H f,
      |realRun a k (saltedAEPlantOracle a k H f) - blindRun a H f| ≤ hitRun a k H f)
    (hhit : ∀ a H f, ∑ k : K, hitRun a k H f ≤ budget)
    (hblind : ∀ a H,
      |(∑ f : X → R, (uniformOracle X R f).toReal * blindRun a H f) - idealRun a H| ≤ err) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal * (realRun a k H - idealRun a H)| ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        budget / (Fintype.card K : ℝ) + err := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hbad_sum : ∑ a : Salt, ((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card ≤ P :=
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm |>.trans O.card_le
  have havg (a : Salt) :
      |(Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal * (realRun a k H - idealRun a H)| ≤
        (((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card : ℝ) /
          (Fintype.card K : ℝ) + budget / (Fintype.card K : ℝ) + err := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hhit_sum : ∑ k : K, ∑ H, (O.toPMF H).toReal *
        ∑ f, (uniformOracle X R f).toReal * hitRun a k H f ≤ budget := by
      rw [Finset.sum_comm]
      have hH (H : Salt × K × X → R) :
          ∑ k : K, (O.toPMF H).toReal * ∑ f, (uniformOracle X R f).toReal * hitRun a k H f ≤
            (O.toPMF H).toReal * budget := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        refine (Finset.sum_le_sum fun f _ => ?_).trans_eq
          (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle X R), one_mul])
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hhit a H f) ENNReal.toReal_nonneg
      exact (Finset.sum_le_sum fun H _ => hH H).trans_eq
        (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul])
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ =>
        bfrom_slice_term_le O realRun blindRun hitRun idealRun hreal hideal hstep hblind a k))
      (by positivity)).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, mul_add, inv_mul_cancel_left₀ hK.ne',
      inv_mul_eq_div]
    gcongr
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => havg a)) (by positivity)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hSalt.ne', mul_div_assoc', inv_mul_eq_div, div_div]
  gcongr
  exact_mod_cast hbad_sum

end SliceEngine

end Cslib.Crypto.AIROM
