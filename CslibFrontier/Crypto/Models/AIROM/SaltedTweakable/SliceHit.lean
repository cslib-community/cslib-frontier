/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Slice-Planting and Key-Hit Coupling Helpers

Internal helper module for `CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Security`.
It provides generic slice planting for `BitFixingOracle (Salt x K x U) R P` together with the
two-sided distinguishing bound between executing a program against a planted slice and executing
it against the unplanted oracle while tracking whether any query hits `(a, k, _)`.
-/

namespace Cslib.Crypto.AIROM.SaltedTweakable

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

private def plantSlice {Salt K U R : Type} [DecidableEq Salt] [DecidableEq K] [DecidableEq U]
    (a : Salt) (k : K) (s : Finset U) (H : Salt × K × U → R) (f : U → R) :
    Salt × K × U → R :=
  fun x => if x.1 = a ∧ x.2.1 = k ∧ x.2.2 ∈ s then f x.2.2 else H x

/-- Replace the `(a, k, _)` slice of `H` with `f`. -/
@[expose] public def plantOracle {Salt K U R : Type} [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (k : K) (H : Salt × K × U → R) (f : U → R) : Salt × K × U → R :=
  fun (a', k', u) => if a' = a ∧ k' = k then f u else H (a', k', u)

private theorem toPMF_bind_plantSlice {Salt K U R : Type}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × K × U) R P) (a : Salt) (k : K) :
    ∀ (s : Finset U), (∀ u ∈ s, (a, k, u) ∉ O.fixed) →
      (O.toPMF.bind fun H => (uniformOracle U R).map fun f => plantSlice a k s H f) = O.toPMF := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _
    have h0 (H : Salt × K × U → R) :
        ((uniformOracle U R).map fun f => plantSlice a k ∅ H f) = PMF.pure H := by
      ext y
      have heq (f : U → R) : plantSlice a k ∅ H f = H := funext fun _ => by simp [plantSlice]
      simp only [PMF.map_apply, heq, PMF.pure_apply, tsum_fintype]
      by_cases hy : y = H
      · simp only [hy, ↓reduceIte]
        exact (tsum_fintype (uniformOracle U R)).symm.trans (PMF.tsum_coe _)
      · simp [hy]
    exact (congrArg (O.toPMF.bind ·) (funext h0)).trans (PMF.bind_pure _)
  | @insert u s hus ih =>
    intro hdisj
    have hu : (a, k, u) ∉ O.fixed := hdisj u (Finset.mem_insert_self u s)
    have hcomm (H : Salt × K × U → R) (f : U → R) (y : R) :
        plantSlice a k (insert u s) H (Function.update f u y) =
          plantSlice a k s (Function.update H (a, k, u) y) f := by
      funext ⟨a', k', u'⟩
      by_cases h0 : (a', k', u') = (a, k, u)
      · obtain ⟨rfl, rfl, rfl⟩ := h0
        simp [plantSlice, hus]
      · simp only [plantSlice, Finset.mem_insert, Function.update_of_ne h0]
        by_cases h2 : a' = a ∧ k' = k ∧ u' ∈ s
        · have hu' : u' ≠ u := fun h => hus (h ▸ h2.2.2)
          simp [h2, Function.update_of_ne hu']
        · have h1 : ¬ (a' = a ∧ k' = k ∧ (u' = u ∨ u' ∈ s)) := by
            rintro ⟨rfl, rfl, rfl | hus'⟩
            · exact h0 rfl
            · exact h2 ⟨rfl, rfl, hus'⟩
          simp [h2, h1]
    have hstep (H : Salt × K × U → R) :
        ((uniformOracle U R).map fun f => plantSlice a k (insert u s) H f) =
          (PMF.uniformOfFintype R).bind fun y =>
            (uniformOracle U R).map fun f =>
              plantSlice a k s (Function.update H (a, k, u) y) f := by
      conv_lhs => rw [uniformOracle, ← Probability.PMF.uniformOfFintype_update u]
      simp only [uniformOracle, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, hcomm]
    calc (O.toPMF.bind fun H => (uniformOracle U R).map fun f => plantSlice a k (insert u s) H f)
        = (O.toPMF.bind fun H => (PMF.uniformOfFintype R).bind fun y =>
            (uniformOracle U R).map fun f => plantSlice a k s (Function.update H (a, k, u) y) f) :=
          congrArg (O.toPMF.bind ·) (funext hstep)
      _ = ((O.toPMF.bind fun H => (PMF.uniformOfFintype R).map fun y =>
            Function.update H (a, k, u) y).bind fun H =>
              (uniformOracle U R).map fun f => plantSlice a k s H f) := by
          simp only [pmf_norm, Function.comp_def]
      _ = O.toPMF := by
          rw [O.toPMF_bind_update_uniform hu,
            ih fun u' hu' => hdisj u' (Finset.mem_insert_of_mem hu')]

/-- Planting an independent uniform function on an unfixed `(a, k, _)` slice preserves
`O.toPMF`. -/
public theorem toPMF_bind_plantOracle {Salt K U R : Type}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × K × U) R P) (a : Salt) (k : K)
    (hfree : ∀ u : U, (a, k, u) ∉ O.fixed) :
    (O.toPMF.bind fun H => (uniformOracle U R).map fun f => plantOracle a k H f) = O.toPMF := by
  have heq : (fun (H : Salt × K × U → R) (f : U → R) => plantSlice a k Finset.univ H f) =
      plantOracle a k := by
    funext H f x
    simp [plantSlice, plantOracle]
  simpa only [heq] using toPMF_bind_plantSlice O a k Finset.univ fun u _ => hfree u

/-- Run `p` against `H` while recording whether any query touches `(a, k, _)`. If hit, return
`true`, otherwise execute `next` on the result of `p`. -/
@[expose] public def evalFlag {Salt K U R α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × U → R) (a : Salt) (k : K) (s : Bool)
    (p : ProbOracleComp (fun _ : Salt × K × U => R) α) (next : α → ProbComp Bool) :
    ProbComp Bool :=
  (ProbOracleComp.runState p
    (fun (a', k', u) st => pure (H (a', k', u), st || decide (a' = a ∧ k' = k)))).run s >>=
    fun vh => if vh.2 then pure true else next vh.1

private theorem evalFlag_query_inr {Salt K U R α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × U → R) (a : Salt) (k : K) (s : Bool) (q : Salt × K × U)
    (cont : R → ProbOracleComp (fun _ : Salt × K × U => R) α) (next : α → ProbComp Bool) :
    evalFlag H a k s (OracleComp.query (Sum.inr q) >>= cont) next =
      evalFlag H a k (s || decide (q.1 = a ∧ q.2.1 = k)) (cont (H q)) next := by
  change evalFlag H a k s (ProbOracleComp.query q >>= cont) next = _
  rw [evalFlag, runState_bind, runState_query, evalFlag]
  congr 1

private theorem prob_evalFlag_inl {Salt K U R α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × U → R) (a : Salt) (k : K) (s : Bool) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : Salt × K × U => R) α)
    (next : α → ProbComp Bool) :
    Pr[evalFlag H a k s (OracleComp.query (Sum.inl n) >>= cont) next] =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (n + 1), Pr[evalFlag H a k s (cont c) next] := by
  have heq : evalFlag H a k s (OracleComp.query (Sum.inl n) >>= cont) next =
      ProbComp.unifFin n >>= fun c => evalFlag H a k s (cont c) next := by
    simp only [evalFlag, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
  rw [← Finset.mul_sum]

private theorem evalFlag_true {Salt K U R α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × U → R) (a : Salt) (k : K)
    (p : ProbOracleComp (fun _ : Salt × K × U => R) α) (next : α → ProbComp Bool) :
    Pr[evalFlag H a k true p next] = 1 := by
  induction p using OracleComp.induction with
  | pure v => simp [evalFlag, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl n =>
      change Pr[evalFlag H a k true (OracleComp.query (Sum.inl n) >>= cont) next] = 1
      rw [prob_evalFlag_inl]
      simp_rw [ih]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by positivity)
    | inr q =>
      change Pr[evalFlag H a k true (OracleComp.query (Sum.inr q) >>= cont) next] = 1
      rw [evalFlag_query_inr, Bool.true_or]
      exact ih (H q)

private theorem prob_evalFlag_inr {Salt K U R α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × U → R) (a : Salt) (k : K) (q : Salt × K × U)
    (cont : R → ProbOracleComp (fun _ : Salt × K × U => R) α)
    (next : α → ProbComp Bool) :
    Pr[evalFlag H a k false (OracleComp.query (Sum.inr q) >>= cont) next] =
      if q.1 = a ∧ q.2.1 = k then 1 else Pr[evalFlag H a k false (cont (H q)) next] := by
  rw [evalFlag_query_inr, Bool.false_or]
  by_cases h : q.1 = a ∧ q.2.1 = k
  · simp [h, evalFlag_true]
  · simp [h]

/-- Two-sided distinguishing gap between running `p >>= c1` against `plantOracle a k H f` and
running `p >>= c2` against `H`, bounded by the probability that `p` hits `(a, k, _)` or the
continuation gap `h` occurs. -/
public theorem abs_plant_sub_blind_le_hit {Salt K U R α : Type}
    [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × U → R) (f : U → R) (a : Salt) (k : K)
    {p : ProbOracleComp (fun _ : Salt × K × U => R) α}
    (c1 c2 : α → ProbOracleComp (fun _ : Salt × K × U => R) Bool) (h : α → ProbComp Bool)
    (hbase : ∀ v, |Pr[(c1 v).run fun x => pure (plantOracle a k H f x)] -
      Pr[(c2 v).run fun x => pure (H x)]| ≤ Pr[h v]) :
    |Pr[(p >>= c1).run fun x => pure (plantOracle a k H f x)] -
      Pr[(p >>= c2).run fun x => pure (H x)]| ≤ Pr[evalFlag H a k false p h] := by
  induction p using OracleComp.induction with
  | pure v => simpa [evalFlag, runState_pure, pure_bind] using hbase v
  | query_bind q cont ih =>
    change |Pr[ProbOracleComp.run ((OracleComp.query q >>= cont) >>= c1) _] -
      Pr[ProbOracleComp.run ((OracleComp.query q >>= cont) >>= c2) _]| ≤
        Pr[evalFlag H a k false (OracleComp.query q >>= cont) h]
    cases q with
    | inl n =>
      rw [bind_assoc, prob_run_query_inl, bind_assoc, prob_run_query_inl, prob_evalFlag_inl,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ih c)) (by positivity)
    | inr q =>
      rw [bind_assoc, prob_run_query_inr, bind_assoc, prob_run_query_inr, prob_evalFlag_inr]
      by_cases hqk : q.1 = a ∧ q.2.1 = k
      · rw [ite_eq_left hqk]
        have h1 : Pr[ProbOracleComp.run (cont (plantOracle a k H f q) >>= c1)
            fun x => pure (plantOracle a k H f x)] ≤ 1 := Probability.PMF.toReal_apply_le_one _ _
        have h2 : Pr[ProbOracleComp.run (cont (H q) >>= c2)
            fun x => pure (H x)] ≤ 1 := Probability.PMF.toReal_apply_le_one _ _
        have h01 : 0 ≤ Pr[ProbOracleComp.run (cont (plantOracle a k H f q) >>= c1)
            fun x => pure (plantOracle a k H f x)] := ENNReal.toReal_nonneg
        have h02 : 0 ≤ Pr[ProbOracleComp.run (cont (H q) >>= c2)
            fun x => pure (H x)] := ENNReal.toReal_nonneg
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      · rw [ite_eq_right hqk, show plantOracle a k H f q = H q by simp [plantOracle, hqk]]
        exact ih (H q)

/-- Summing the `(a, k, _)` hit probability over all keys `k : K` adds at most the query budget
`n` of `p`. -/
public theorem sum_evalFlag_le {Salt K U R α : Type}
    [Fintype K] [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × U → R) (a : Salt)
    {p : ProbOracleComp (fun _ : Salt × K × U => R) α} {n : ℕ}
    (hp : p.IsQueryBounded n) (next : K → α → ProbComp Bool) {C : ℝ}
    (hnext : ∀ v, ∑ k : K, Pr[next k v] ≤ C) :
    ∑ k : K, Pr[evalFlag H a k false p (next k)] ≤ C + (n : ℝ) := by
  induction hp with
  | pure v m =>
    have hrew (k : K) : Pr[evalFlag H a k false (pure v) (next k)] = Pr[next k v] := by
      simp [evalFlag, runState_pure, pure_bind]
    simp_rw [hrew]
    linarith [hnext v, Nat.cast_nonneg (α := ℝ) m]
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      have hrew (k : K) :
          Pr[evalFlag H a k false (PFunctor.FreeM.liftBind (Sum.inl d) cont) (next k)] =
            ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c, Pr[evalFlag H a k false (cont c) (next k)] :=
        prob_evalFlag_inl H a k false d cont (next k)
      trans ∑ k : K, ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c, Pr[evalFlag H a k false (cont c) (next k)]
      · exact le_of_eq (Finset.sum_congr rfl fun k _ => hrew k)
      · rw [← Finset.mul_sum, Finset.sum_comm]
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c)
          (by positivity)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      simp only [Sum.elim_inr]
      have hrew (k : K) :
          Pr[evalFlag H a k false (PFunctor.FreeM.liftBind (Sum.inr q) cont) (next k)] =
            if q.1 = a ∧ q.2.1 = k then 1 else Pr[evalFlag H a k false (cont (H q)) (next k)] :=
        prob_evalFlag_inr H a k q cont (next k)
      trans ∑ k : K, (if q.1 = a ∧ q.2.1 = k then (1 : ℝ) else
          Pr[evalFlag H a k false (cont (H q)) (next k)])
      · exact le_of_eq (Finset.sum_congr rfl fun k _ => hrew k)
      · by_cases ha : q.1 = a
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q.2.1), ite_eq_left ⟨ha, rfl⟩]
          have hrest : ∑ k ∈ Finset.univ.erase q.2.1,
              (if q.1 = a ∧ q.2.1 = k then (1 : ℝ) else
                Pr[evalFlag H a k false (cont (H q)) (next k)]) ≤ C + (m : ℝ) :=
            calc _ = ∑ k ∈ Finset.univ.erase q.2.1,
                  Pr[evalFlag H a k false (cont (H q)) (next k)] :=
                  Finset.sum_congr rfl fun k hk => by simp [Ne.symm (Finset.ne_of_mem_erase hk)]
              _ ≤ ∑ k : K, Pr[evalFlag H a k false (cont (H q)) (next k)] :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
              _ ≤ C + (m : ℝ) := ih (H q)
          cast_linarith
        · calc _ = ∑ k : K, Pr[evalFlag H a k false (cont (H q)) (next k)] :=
                Finset.sum_congr rfl fun k _ => by simp [ha]
            _ ≤ C + (m : ℝ) := ih (H q)
            _ ≤ C + ((m + 1 : ℕ) : ℝ) := by cast_linarith

end Cslib.Crypto.AIROM.SaltedTweakable
