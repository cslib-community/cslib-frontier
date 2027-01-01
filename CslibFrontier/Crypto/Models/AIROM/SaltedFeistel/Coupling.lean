/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Defs
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `BF-ROM` PRP bound for salted 3-round Luby-Rackoff Feistel

This module proves the concrete adaptive CPA pseudorandom-permutation (PRP) distinguishing
advantage bound for `saltedFeistel3` in the bit-fixing random oracle model (`BF-ROM`).

The proof combines:
1. Slice planting via `BitFixingOracle.toPMF_bind_update_uniform` and
   `Probability.PMF.uniformOfFintype_update` to replace the three round functions at a good `(a, k)`
   (no fixed coordinate in `O.fixed`) with an independent uniform table
   `f : Fin 3 x BitString m -> BitString m`.
2. A two-sided hit-flag coupling bounding `|Pr[Real] - Pr[BlindFeistel]| <= Pr[Hit]`, where
   `sum_k Pr[Hit] <= (q + 1) * T`.
3. Direct reuse of `Cslib.Crypto.LubyRackoff.advantage_feistel3RandomRounds_prpIdealExperiment_le`
   on the blind adversary `blindFeistelLoop` to compare random rounds against a uniform permutation.

## Main results

* `Cslib.Crypto.AIROM.SaltedFeistel.bfrom_saltedFeistel_advantage_eq_zero`: zero advantage at
  `q = 0` in `BF-ROM`.
* `Cslib.Crypto.AIROM.SaltedFeistel.bfrom_saltedFeistel_le`: concrete `(P, T)`-`BF-ROM` PRP
  advantage bound valid for all `P, q, T`.
-/

namespace Cslib.Crypto.AIROM.SaltedFeistel

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Helpers

variable {Salt K State : Type} {m : ℕ}

private def plantSlice [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (k : K) (s : Finset (Fin 3 × BitString m)) [DecidablePred (· ∈ s)]
    (H : FeistelDomain Salt K m → BitString m)
    (f : Fin 3 × BitString m → BitString m) : FeistelDomain Salt K m → BitString m :=
  fun x => if x.1 = a ∧ x.2.1 = k ∧ x.2.2 ∈ s then f x.2.2 else H x

private def plantFeistelOracle [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (k : K)
    (H : FeistelDomain Salt K m → BitString m)
    (f : Fin 3 × BitString m → BitString m) : FeistelDomain Salt K m → BitString m :=
  fun x => if x.1 = a ∧ x.2.1 = k then f x.2.2 else H x

private theorem toPMF_bind_plantSlice_empty
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    {P : ℕ} (O : BitFixingOracle (FeistelDomain Salt K m) (BitString m) P) (a : Salt) (k : K) :
    (O.toPMF.bind fun H =>
      (uniformOracle (Fin 3 × BitString m) (BitString m)).map fun f =>
        plantSlice a k ∅ H f) = O.toPMF := by
  have h0 (H : FeistelDomain Salt K m → BitString m) :
      ((uniformOracle (Fin 3 × BitString m) (BitString m)).map fun f =>
        plantSlice a k ∅ H f) = PMF.pure H := by
    ext y
    have heq (f : Fin 3 × BitString m → BitString m) : plantSlice a k ∅ H f = H :=
      funext fun _ => by simp [plantSlice]
    simp only [PMF.map_apply, heq, PMF.pure_apply, tsum_fintype]
    by_cases hy : y = H
    · simp only [hy, ↓reduceIte]
      exact (tsum_fintype (uniformOracle (Fin 3 × BitString m) (BitString m))).symm.trans
        (PMF.tsum_coe _)
    · simp [hy]
  exact (congrArg (O.toPMF.bind ·) (funext h0)).trans (PMF.bind_pure _)

private theorem plantSlice_insert_update [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (k : K) {u : Fin 3 × BitString m} {s : Finset (Fin 3 × BitString m)}
    (hus : u ∉ s) (H : FeistelDomain Salt K m → BitString m)
    (f : Fin 3 × BitString m → BitString m) (y : BitString m) :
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

private theorem toPMF_bind_plantSlice
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    {P : ℕ} (O : BitFixingOracle (FeistelDomain Salt K m) (BitString m) P) (a : Salt) (k : K) :
    ∀ (s : Finset (Fin 3 × BitString m)), (∀ u ∈ s, (a, k, u) ∉ O.fixed) →
      (O.toPMF.bind fun H =>
        (uniformOracle (Fin 3 × BitString m) (BitString m)).map fun f =>
          plantSlice a k s H f) = O.toPMF := by
  intro s
  induction s using Finset.induction with
  | empty => exact fun _ => toPMF_bind_plantSlice_empty O a k
  | @insert u s hus ih =>
    intro hdisj
    have hu : (a, k, u) ∉ O.fixed := hdisj u (Finset.mem_insert_self u s)
    have hstep (H : FeistelDomain Salt K m → BitString m) :
        ((uniformOracle (Fin 3 × BitString m) (BitString m)).map fun f =>
          plantSlice a k (insert u s) H f) =
          (PMF.uniformOfFintype (BitString m)).bind fun y =>
            (uniformOracle (Fin 3 × BitString m) (BitString m)).map fun f =>
              plantSlice a k s (Function.update H (a, k, u) y) f := by
      conv_lhs => rw [uniformOracle, ← Probability.PMF.uniformOfFintype_update u]
      simp only [uniformOracle, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind,
        plantSlice_insert_update a k hus]
    calc (O.toPMF.bind fun H =>
            (uniformOracle (Fin 3 × BitString m) (BitString m)).map fun f =>
              plantSlice a k (insert u s) H f)
        = (O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString m)).bind fun y =>
            (uniformOracle (Fin 3 × BitString m) (BitString m)).map fun f =>
              plantSlice a k s (Function.update H (a, k, u) y) f) :=
          congrArg (O.toPMF.bind ·) (funext hstep)
      _ = ((O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString m)).map fun y =>
            Function.update H (a, k, u) y).bind fun H =>
              (uniformOracle (Fin 3 × BitString m) (BitString m)).map fun f =>
                plantSlice a k s H f) := by
          simp only [pmf_norm, Function.comp_def]
      _ = O.toPMF := by
          rw [O.toPMF_bind_update_uniform hu,
            ih fun u' hu' => hdisj u' (Finset.mem_insert_of_mem hu')]

private theorem toPMF_bind_plantFeistelOracle
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    {P : ℕ} (O : BitFixingOracle (FeistelDomain Salt K m) (BitString m) P) (a : Salt) (k : K)
    (hfree : ∀ u : Fin 3 × BitString m, (a, k, u) ∉ O.fixed) :
    (O.toPMF.bind fun H =>
      (uniformOracle (Fin 3 × BitString m) (BitString m)).map fun f =>
        plantFeistelOracle a k H f) = O.toPMF := by
  have heq :
      (fun (H : FeistelDomain Salt K m → BitString m) (f : Fin 3 × BitString m → BitString m) =>
        plantSlice a k Finset.univ H f) = plantFeistelOracle a k := by
    funext H f x
    simp [plantSlice, plantFeistelOracle]
  simpa only [heq] using toPMF_bind_plantSlice O a k Finset.univ fun u _ => hfree u

private noncomputable def blindFeistelLoop
    (H : FeistelDomain Salt K m → BitString m) (a : Salt)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    ℕ → Option (State × Block m) → ProbOracleComp (fun _ : Block m => Block m) Bool
  | r, st => do
    let resp ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x))
    match resp with
    | Sum.inr b => return b
    | Sum.inl (p, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let c ← ProbOracleComp.query p
        blindFeistelLoop H a B r' (some (st', c))

private theorem isQueryBounded_blindFeistelLoop
    (H : FeistelDomain Salt K m → BitString m) (a : Salt)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Block m)),
      (blindFeistelLoop H a B r st).IsQueryBounded r
  | 0, st => by
    unfold blindFeistelLoop
    refine ((IsQueryBounded.sample _).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp with
    | inr b => exact .pure b 0
    | inl _ => exact .pure false 0
  | r' + 1, st => by
    unfold blindFeistelLoop
    refine ((IsQueryBounded.sample _).bind (m := 1 + r') fun resp => ?_).mono (by omega)
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      exact (IsQueryBounded.query p.1).bind fun c =>
        isQueryBounded_blindFeistelLoop H a B r' (some (p.2, c))

private theorem run_saltedFeistelIdealLoop_eq_blind
    (H : FeistelDomain Salt K m → BitString m) (a : Salt) (pi : Equiv.Perm (Block m))
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Block m)),
      (saltedFeistelIdealLoop a pi B r st).run (fun x => pure (H x)) =
        (blindFeistelLoop H a B r st).run (fun p => pure (pi p))
  | r, st => by
    rw [saltedFeistelIdealLoop, blindFeistelLoop, run_bind, run_bind, run_sample]
    congr 1
    funext resp
    cases resp with
    | inr b => simp [run_pure]
    | inl p =>
      cases r with
      | zero => simp [run_pure]
      | succ r' =>
        simp only [run_bind, run_query, pure_bind]
        exact run_saltedFeistelIdealLoop_eq_blind H a pi B r' (some (p.2, pi p.1))

private def flagKeyOracle [DecidableEq Salt] [DecidableEq K]
    (H : FeistelDomain Salt K m → BitString m) (a : Salt) (k : K) :
    FeistelDomain Salt K m → StateT Bool ProbComp (BitString m) :=
  fun q s => pure (H q, s || decide (q.1 = a ∧ q.2.1 = k))

private def evalFlag {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : FeistelDomain Salt K m → BitString m) (a : Salt) (k : K) (s : Bool)
    (p : ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) α)
    (next : α → ProbComp Bool) : ProbComp Bool :=
  (ProbOracleComp.runState p (flagKeyOracle H a k)).run s >>=
    fun vh => if vh.2 then pure true else next vh.1

private theorem evalFlag_query_inr {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : FeistelDomain Salt K m → BitString m) (a : Salt) (k : K) (s : Bool)
    (q : FeistelDomain Salt K m)
    (cont : BitString m → ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) α)
    (next : α → ProbComp Bool) :
    evalFlag H a k s (OracleComp.query (Sum.inr q) >>= cont) next =
      evalFlag H a k (s || decide (q.1 = a ∧ q.2.1 = k)) (cont (H q)) next := by
  change evalFlag H a k s (ProbOracleComp.query q >>= cont) next = _
  rw [evalFlag, runState_bind, runState_query, evalFlag]
  congr 1

private theorem prob_evalFlag_inl {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : FeistelDomain Salt K m → BitString m) (a : Salt) (k : K) (s : Bool) (d : ℕ)
    (cont : Fin (d + 1) → ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) α)
    (next : α → ProbComp Bool) :
    Pr[evalFlag H a k s (OracleComp.query (Sum.inl d) >>= cont) next] =
      ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1), Pr[evalFlag H a k s (cont c) next] := by
  have heq : evalFlag H a k s (OracleComp.query (Sum.inl d) >>= cont) next =
      ProbComp.unifFin d >>= fun c => evalFlag H a k s (cont c) next := by
    simp only [evalFlag, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
  rw [← Finset.mul_sum]

private theorem evalFlag_true {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : FeistelDomain Salt K m → BitString m) (a : Salt) (k : K)
    (p : ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) α)
    (next : α → ProbComp Bool) :
    Pr[evalFlag H a k true p next] = 1 := by
  induction p using OracleComp.induction with
  | pure v => simp [evalFlag, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl d =>
      change Pr[evalFlag H a k true (OracleComp.query (Sum.inl d) >>= cont) next] = 1
      rw [prob_evalFlag_inl]
      simp_rw [ih]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by positivity)
    | inr q =>
      change Pr[evalFlag H a k true (OracleComp.query (Sum.inr q) >>= cont) next] = 1
      rw [evalFlag_query_inr, Bool.true_or]
      exact ih (H q)

private theorem prob_evalFlag_inr {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : FeistelDomain Salt K m → BitString m) (a : Salt) (k : K)
    (q : FeistelDomain Salt K m)
    (cont : BitString m → ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) α)
    (next : α → ProbComp Bool) :
    Pr[evalFlag H a k false (OracleComp.query (Sum.inr q) >>= cont) next] =
      if q.1 = a ∧ q.2.1 = k then 1 else Pr[evalFlag H a k false (cont (H q)) next] := by
  rw [evalFlag_query_inr, Bool.false_or]
  by_cases h : q.1 = a ∧ q.2.1 = k
  · simp [h, evalFlag_true]
  · simp [h]

private theorem abs_sub_plant_step_le_evalFlag {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : FeistelDomain Salt K m → BitString m) (f : Fin 3 × BitString m → BitString m)
    (a : Salt) (k : K)
    {p : ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) α}
    (c₁ c₂ : α → ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) Bool)
    (h : α → ProbComp Bool)
    (hbase : ∀ v,
      |Pr[(c₁ v).run fun x => pure (plantFeistelOracle a k H f x)] -
        Pr[(c₂ v).run fun x => pure (H x)]| ≤ Pr[h v]) :
    |Pr[(p >>= c₁).run fun x => pure (plantFeistelOracle a k H f x)] -
      Pr[(p >>= c₂).run fun x => pure (H x)]| ≤ Pr[evalFlag H a k false p h] := by
  induction p using OracleComp.induction with
  | pure v => simpa [evalFlag, runState_pure, pure_bind] using hbase v
  | query_bind q cont ih =>
    change |Pr[ProbOracleComp.run ((OracleComp.query q >>= cont) >>= c₁) _] -
      Pr[ProbOracleComp.run ((OracleComp.query q >>= cont) >>= c₂) _]| ≤
        Pr[evalFlag H a k false (OracleComp.query q >>= cont) h]
    cases q with
    | inl d =>
      rw [bind_assoc, prob_run_query_inl, bind_assoc, prob_run_query_inl, prob_evalFlag_inl,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ih c))
        (by positivity)
    | inr q =>
      rw [bind_assoc, prob_run_query_inr, bind_assoc, prob_run_query_inr, prob_evalFlag_inr]
      by_cases hqk : q.1 = a ∧ q.2.1 = k
      · rw [ite_eq_left hqk]
        have h10 : 0 ≤ Pr[ProbOracleComp.run (cont (plantFeistelOracle a k H f q) >>= c₁)
            fun x => pure (plantFeistelOracle a k H f x)] := ENNReal.toReal_nonneg
        have h11 : Pr[ProbOracleComp.run (cont (plantFeistelOracle a k H f q) >>= c₁)
            fun x => pure (plantFeistelOracle a k H f x)] ≤ 1 :=
          Probability.PMF.toReal_apply_le_one _ _
        have h20 : 0 ≤ Pr[ProbOracleComp.run (cont (H q) >>= c₂) fun x => pure (H x)] :=
          ENNReal.toReal_nonneg
        have h21 : Pr[ProbOracleComp.run (cont (H q) >>= c₂) fun x => pure (H x)] ≤ 1 :=
          Probability.PMF.toReal_apply_le_one _ _
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      · rw [ite_eq_right hqk,
          show plantFeistelOracle a k H f q = H q by simp [plantFeistelOracle, hqk]]
        exact ih (H q)

private theorem sum_evalFlag_le {α : Type} [Fintype K] [DecidableEq Salt] [DecidableEq K]
    (H : FeistelDomain Salt K m → BitString m) (a : Salt)
    {p : ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) α} {n : ℕ}
    (hp : p.IsQueryBounded n) (next : K → α → ProbComp Bool) {C : ℝ}
    (hnext : ∀ v, ∑ k : K, Pr[next k v] ≤ C) :
    ∑ k : K, Pr[evalFlag H a k false p (next k)] ≤ C + (n : ℝ) := by
  induction hp with
  | pure v n0 =>
    have hrew (k : K) : Pr[evalFlag H a k false (pure v) (next k)] = Pr[next k v] := by
      simp [evalFlag, runState_pure, pure_bind]
    simp_rw [hrew]
    linarith [hnext v, Nat.cast_nonneg (α := ℝ) n0]
  | liftBind q cont n0 _ ih =>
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
                Pr[evalFlag H a k false (cont (H q)) (next k)]) ≤ C + (n0 : ℝ) :=
            calc _ = ∑ k ∈ Finset.univ.erase q.2.1,
                  Pr[evalFlag H a k false (cont (H q)) (next k)] :=
                  Finset.sum_congr rfl fun k hk => by simp [Ne.symm (Finset.ne_of_mem_erase hk)]
              _ ≤ ∑ k : K, Pr[evalFlag H a k false (cont (H q)) (next k)] :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
              _ ≤ C + (n0 : ℝ) := ih (H q)
          cast_linarith
        · calc _ = ∑ k : K, Pr[evalFlag H a k false (cont (H q)) (next k)] :=
                Finset.sum_congr rfl fun k _ => by simp [ha]
            _ ≤ C + (n0 : ℝ) := ih (H q)
            _ ≤ C + ((n0 + 1 : ℕ) : ℝ) := by cast_linarith

private def evalTableFeistel (f : Fin 3 × BitString m → BitString m) (p : Block m) : Block m :=
  LubyRackoff.feistel3 (fun x => f (0, x)) (fun x => f (1, x)) (fun x => f (2, x)) p

private def hitFeistelLoop [DecidableEq Salt] [DecidableEq K]
    (H : FeistelDomain Salt K m → BitString m) (f : Fin 3 × BitString m → BitString m)
    (a : Salt) (k : K)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    ℕ → Option (State × Block m) → ProbComp Bool
  | r, st => do
    let (resp, hit) ← (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false
    if hit then return true
    else match resp with
      | Sum.inr _ => return false
      | Sum.inl (p, st') =>
        match r with
        | 0 => return false
        | r' + 1 => hitFeistelLoop H f a k B r' (some (st', evalTableFeistel f p))

private theorem abs_sub_saltedFeistelRealLoop_blind_le [DecidableEq Salt] [DecidableEq K]
    (H : FeistelDomain Salt K m → BitString m) (f : Fin 3 × BitString m → BitString m)
    (a : Salt) (k : K)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Block m)),
      |Pr[(saltedFeistelRealLoop a k B r st).run fun x => pure (plantFeistelOracle a k H f x)] -
        Pr[(LubyRackoff.feistel3MultiKeyAdversary (blindFeistelLoop H a B r st)).run
          fun q => pure (f q)]| ≤ Pr[hitFeistelLoop H f a k B r st]
  | r, st => by
    let c1 : (Block m × State) ⊕ Bool →
        ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) Bool
      | .inr b => pure b
      | .inl (p, st') => match r with
        | 0 => pure false
        | r' + 1 => saltedFeistelQuery a k p >>= fun c =>
            saltedFeistelRealLoop a k B r' (some (st', c))
    let c2 : (Block m × State) ⊕ Bool →
        ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) Bool
      | .inr b => pure b
      | .inl (p, st') => match r with
        | 0 => pure false
        | r' + 1 => ProbOracleComp.sample
            ((LubyRackoff.feistel3MultiKeyAdversary
              (blindFeistelLoop H a B r' (some (st', evalTableFeistel f p)))).run
              fun q => pure (f q))
    have hblind :
        Pr[(LubyRackoff.feistel3MultiKeyAdversary (blindFeistelLoop H a B r st)).run
          fun q => pure (f q)] = Pr[(B (a, st) >>= c2).run fun x => pure (H x)] := by
      rw [LubyRackoff.feistel3MultiKeyAdversary, blindFeistelLoop, run_simulate, run_bind,
        run_sample, run_bind]
      refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext ?_))
      rintro (⟨p, st'⟩ | b)
      · cases r with
        | zero => simp [c2, run_pure]
        | succ r' =>
          simp only [c2, run_bind, run_query, run_sample, evalTableFeistel,
            LubyRackoff.feistel3MultiKeyAdversary, run_simulate]
          rw [LubyRackoff.run_feistel3ChannelQuery (fun r x => f (r, x)) p, pure_bind]
      · simp [c2, run_pure]
    have hhit : Pr[hitFeistelLoop H f a k B r st] =
        Pr[evalFlag H a k false (B (a, st)) (fun resp => match resp with
          | .inr _ => pure false
          | .inl (p, st') => match r with
            | 0 => pure false
            | r' + 1 => hitFeistelLoop H f a k B r' (some (st', evalTableFeistel f p)))] := by
      cases r <;> (rw [hitFeistelLoop]; rfl)
    rw [saltedFeistelRealLoop, hblind, hhit]
    refine abs_sub_plant_step_le_evalFlag H f a k c1 c2 _ ?_
    rintro (⟨p, st'⟩ | b)
    · cases r with
      | zero => simp [c1, c2, run_pure]
      | succ r' =>
        have hq : saltedFeistel3 (plantFeistelOracle a k H f) a k p = evalTableFeistel f p := by
          simp [saltedFeistel3, evalTableFeistel, plantFeistelOracle, LubyRackoff.feistel3_apply]
        simpa [c1, c2, run_bind, run_saltedFeistelQuery, hq, run_sample] using
          abs_sub_saltedFeistelRealLoop_blind_le H f a k B r' (some (st', evalTableFeistel f p))
    · simp [c1, c2, run_pure]

private theorem sum_hitFeistelLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K]
    {T : ℕ} (H : FeistelDomain Salt K m → BitString m) (f : Fin 3 × BitString m → BitString m)
    (a : Salt)
    {B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Block m)),
      ∑ k : K, Pr[hitFeistelLoop H f a k B r st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, st => by
    have heq (k : K) : hitFeistelLoop H f a k B 0 st =
        evalFlag H a k false (B (a, st)) (fun _ => pure false) := by
      unfold hitFeistelLoop evalFlag
      congr 1
      funext ⟨resp, hit⟩
      cases hit <;> cases resp <;> rfl
    simp_rw [heq]
    simpa using sum_evalFlag_le H a (hB (a, st)) (fun _ _ => pure false) (C := 0) (by simp)
  | r' + 1, st => by
    unfold hitFeistelLoop
    refine (sum_evalFlag_le H a (hB (a, st))
      (fun k resp => match resp with
        | .inr _ => pure false
        | .inl (p, st') => hitFeistelLoop H f a k B r' (some (st', evalTableFeistel f p)))
      (C := (((r' + 1) * T : ℕ) : ℝ)) fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl p => exact sum_hitFeistelLoop_le H f a hB r' (some (p.2, evalTableFeistel f p.1))

private theorem abs_sub_blind_ideal_H_le {q : ℕ}
    (H : FeistelDomain Salt K m → BitString m)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool))
    (a : Salt) :
    |(∑ f : Fin 3 × BitString m → BitString m,
        (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
          Pr[(LubyRackoff.feistel3MultiKeyAdversary (blindFeistelLoop H a B q none)).run
            fun x => pure (f x)]) -
      (∑ pi : Equiv.Perm (Block m),
        (PMF.uniformOfFintype (Equiv.Perm (Block m)) pi).toReal *
          Pr[(saltedFeistelIdealLoop a pi B q none).run fun x => pure (H x)])| ≤
      2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ + (q.choose 2 : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2 := by
  have hlr := LubyRackoff.advantage_feistel3RandomRounds_prpIdealExperiment_le
    (isQueryBounded_blindFeistelLoop H a B q none)
  have hmid : (∑ f : Fin 3 × BitString m → BitString m,
      (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
        Pr[(LubyRackoff.feistel3MultiKeyAdversary (blindFeistelLoop H a B q none)).run
          fun x => pure (f x)]) =
      Pr[ProbComp.eval (PRF.multiKeyIdealExperiment
        (LubyRackoff.feistel3MultiKeyAdversary (blindFeistelLoop H a B q none)))] := by
    let e := Equiv.curry (Fin 3) (BitString m) (BitString m)
    have heq := congrArg (fun nu : PMF (Fin 3 → BitString m → BitString m) =>
      Pr[nu.bind fun tables => ProbComp.eval
        ((LubyRackoff.feistel3MultiKeyAdversary (blindFeistelLoop H a B q none)).run
          fun (i, x) => pure (tables i x))])
      (Probability.PMF.uniformOfFintype_map_equiv e)
    simp only [PMF.bind_map, Function.comp_def, Probability.PMF.bind_apply_toReal] at heq
    simpa only [PRF.multiKeyIdealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      Probability.PMF.bind_apply_toReal, uniformOracle, e, Equiv.curry_apply,
      Function.curry_apply] using heq
  have hid : (∑ pi : Equiv.Perm (Block m),
      (PMF.uniformOfFintype (Equiv.Perm (Block m)) pi).toReal *
        Pr[(saltedFeistelIdealLoop a pi B q none).run fun x => pure (H x)]) =
      Pr[ProbComp.eval (PRP.idealExperiment (blindFeistelLoop H a B q none))] := by
    simp_rw [run_saltedFeistelIdealLoop_eq_blind H a _ B q none]
    simp only [PRP.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      Probability.PMF.bind_apply_toReal]
  rw [hmid, hid]
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at hlr
  simpa only [Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat] using hlr

private theorem abs_sub_plant_ideal_H_le [DecidableEq Salt] [DecidableEq K] {q : ℕ}
    (H : FeistelDomain Salt K m → BitString m)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool))
    (a : Salt) (k : K) :
    |(∑ f : Fin 3 × BitString m → BitString m,
        (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
          Pr[(saltedFeistelRealLoop a k B q none).run
            fun x => pure (plantFeistelOracle a k H f x)]) -
      (∑ pi : Equiv.Perm (Block m),
        (PMF.uniformOfFintype (Equiv.Perm (Block m)) pi).toReal *
          Pr[(saltedFeistelIdealLoop a pi B q none).run fun x => pure (H x)])| ≤
      (2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ + (q.choose 2 : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2) +
        ∑ f : Fin 3 × BitString m → BitString m,
          (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
            Pr[hitFeistelLoop H f a k B q none] := by
  let mid : ℝ := ∑ f : Fin 3 × BitString m → BitString m,
    (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
      Pr[(LubyRackoff.feistel3MultiKeyAdversary (blindFeistelLoop H a B q none)).run
        fun x => pure (f x)]
  have h1 :
      |(∑ f : Fin 3 × BitString m → BitString m,
          (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
            Pr[(saltedFeistelRealLoop a k B q none).run
              fun x => pure (plantFeistelOracle a k H f x)]) - mid| ≤
        ∑ f : Fin 3 × BitString m → BitString m,
          (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
            Pr[hitFeistelLoop H f a k B q none] := by
    dsimp only [mid]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (abs_sub_saltedFeistelRealLoop_blind_le H f a k B q none) ENNReal.toReal_nonneg
  have h2 := abs_sub_blind_ideal_H_le H B a (q := q)
  have htri := abs_sub_le
    (∑ f : Fin 3 × BitString m → BitString m,
      (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
        Pr[(saltedFeistelRealLoop a k B q none).run
          fun x => pure (plantFeistelOracle a k H f x)])
    mid
    (∑ pi : Equiv.Perm (Block m),
      (PMF.uniformOfFintype (Equiv.Perm (Block m)) pi).toReal *
        Pr[(saltedFeistelIdealLoop a pi B q none).run fun x => pure (H x)])
  linarith

private theorem bfrom_saltedFeistel_key_term_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    {P q : ℕ} (O : BitFixingOracle (FeistelDomain Salt K m) (BitString m) P)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool))
    (a : Salt) (k : K) :
    |(∑ H, (O.toPMF H).toReal * Pr[(saltedFeistelRealLoop a k B q none).run fun x => pure (H x)]) -
      (∑ H, (O.toPMF H).toReal * ∑ pi : Equiv.Perm (Block m),
        (PMF.uniformOfFintype (Equiv.Perm (Block m)) pi).toReal *
          Pr[(saltedFeistelIdealLoop a pi B q none).run fun x => pure (H x)])| ≤
      (if k ∈ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1 then (1 : ℝ) else 0) +
        (2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ + (q.choose 2 : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2) +
        ∑ H, (O.toPMF H).toReal * ∑ f : Fin 3 × BitString m → BitString m,
          (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
            Pr[hitFeistelLoop H f a k B q none] := by
  let lrErr : ℝ :=
    2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ + (q.choose 2 : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2
  by_cases hk : k ∈ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
  · rw [ite_eq_left hk]
    have hsum_unit (g : (FeistelDomain Salt K m → BitString m) → ℝ)
        (hg : ∀ H, g H ∈ Set.Icc 0 1) : (∑ H, (O.toPMF H).toReal * g H) ∈ Set.Icc 0 1 :=
      ⟨Finset.sum_nonneg fun H _ => mul_nonneg ENNReal.toReal_nonneg (hg H).1,
        (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (hg H).2)
          |>.trans_eq (Probability.PMF.sum_toReal _)⟩
    have hr := hsum_unit
      (fun H => Pr[(saltedFeistelRealLoop a k B q none).run fun x => pure (H x)])
      fun H => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩
    have hi := hsum_unit
      (fun H => ∑ pi : Equiv.Perm (Block m),
        (PMF.uniformOfFintype (Equiv.Perm (Block m)) pi).toReal *
          Pr[(saltedFeistelIdealLoop a pi B q none).run fun x => pure (H x)])
      fun H => ⟨Finset.sum_nonneg fun _ _ => by positivity,
        (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _)⟩
    have hdiff :
        |(∑ H, (O.toPMF H).toReal *
            Pr[(saltedFeistelRealLoop a k B q none).run fun x => pure (H x)]) -
          (∑ H, (O.toPMF H).toReal * ∑ pi : Equiv.Perm (Block m),
            (PMF.uniformOfFintype (Equiv.Perm (Block m)) pi).toReal *
              Pr[(saltedFeistelIdealLoop a pi B q none).run fun x => pure (H x)])| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [hr.2, hi.1], by linarith [hi.2, hr.1]⟩
    have hnn : 0 ≤ lrErr + ∑ H, (O.toPMF H).toReal * ∑ f : Fin 3 × BitString m → BitString m,
        (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
          Pr[hitFeistelLoop H f a k B q none] :=
      add_nonneg (by
        dsimp [lrErr]
        positivity)
        (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ => by positivity))
    linarith
  · rw [ite_eq_right hk, zero_add]
    have hplant := congrArg (fun nu : PMF (FeistelDomain Salt K m → BitString m) =>
      Pr[nu.bind fun H => ProbComp.eval
        ((saltedFeistelRealLoop a k B q none).run fun x => pure (H x))])
      (toPMF_bind_plantFeistelOracle O a k fun u hu =>
        hk (Finset.mem_image.mpr ⟨(a, k, u), Finset.mem_filter.mpr ⟨hu, rfl⟩, rfl⟩)).symm
    simp only [pmf_norm, Function.comp_def, Probability.PMF.bind_apply_toReal] at hplant
    have hlr_sum : (∑ H, (O.toPMF H).toReal * lrErr) = lrErr := by
      rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
    rw [hplant, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsplit : lrErr + ∑ H, (O.toPMF H).toReal *
        ∑ f : Fin 3 × BitString m → BitString m,
          (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
            Pr[hitFeistelLoop H f a k B q none] =
        ∑ H, (O.toPMF H).toReal * (lrErr +
          ∑ f : Fin 3 × BitString m → BitString m,
            (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
              Pr[hitFeistelLoop H f a k B q none]) := by
      simp_rw [mul_add, Finset.sum_add_distrib, hlr_sum]
    rw [hsplit]
    refine Finset.sum_le_sum fun H _ => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_sub_plant_ideal_H_le H B a k) ENNReal.toReal_nonneg

private theorem bfrom_saltedFeistel_key_avg_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    {P q T : ℕ} (O : BitFixingOracle (FeistelDomain Salt K m) (BitString m) P)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) :
    (Fintype.card K : ℝ)⁻¹ *
      |(∑ k : K, ∑ H, (O.toPMF H).toReal *
          Pr[(saltedFeistelRealLoop a k B q none).run fun x => pure (H x)]) -
        (∑ _k : K, ∑ H, (O.toPMF H).toReal * ∑ pi : Equiv.Perm (Block m),
          (PMF.uniformOfFintype (Equiv.Perm (Block m)) pi).toReal *
            Pr[(saltedFeistelIdealLoop a pi B q none).run fun x => pure (H x)])| ≤
      (((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card : ℝ) / (Fintype.card K : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ + (q.choose 2 : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2) := by
  let badKeys : Finset K := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
  let lrErr : ℝ :=
    2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ + (q.choose 2 : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2
  let hTerm (k : K) (H : FeistelDomain Salt K m → BitString m) : ℝ :=
    ∑ f : Fin 3 × BitString m → BitString m,
      (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
        Pr[hitFeistelLoop H f a k B q none]
  have hhit : ∑ k : K, ∑ H, (O.toPMF H).toReal * hTerm k H ≤ (((q + 1) * T : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_
      ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
      (sum_hitFeistelLoop_le H f a hB q none) ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  have hsum_le :
      |(∑ k : K, ∑ H, (O.toPMF H).toReal *
          Pr[(saltedFeistelRealLoop a k B q none).run fun x => pure (H x)]) -
        (∑ _k : K, ∑ H, (O.toPMF H).toReal * ∑ pi : Equiv.Perm (Block m),
          (PMF.uniformOfFintype (Equiv.Perm (Block m)) pi).toReal *
            Pr[(saltedFeistelIdealLoop a pi B q none).run fun x => pure (H x)])| ≤
      (badKeys.card : ℝ) + (Fintype.card K : ℝ) * lrErr + (((q + 1) * T : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => bfrom_saltedFeistel_key_term_le O B a k).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hhit' : ∑ k : K, ∑ H, (O.toPMF H).toReal * ∑ f : Fin 3 × BitString m → BitString m,
        (uniformOracle (Fin 3 × BitString m) (BitString m) f).toReal *
          Pr[hitFeistelLoop H f a k B q none] ≤ (((q + 1) * T : ℕ) : ℝ) := hhit
    dsimp only [badKeys, lrErr] at *
    linarith
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
  dsimp only [badKeys, lrErr]
  field_simp [(by exact_mod_cast Fintype.card_pos (α := K) : (0 : ℝ) < Fintype.card K).ne']
  ring

private theorem bfrom_real_eq_avg
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {P q : ℕ}
    (O : BitFixingOracle (FeistelDomain Salt K m) (BitString m) P)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    Pr[bfromGame O (saltedFeistelRealExp q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[(saltedFeistelRealLoop a k B q none).run fun x => pure (H x)] := by
  rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [saltedFeistelRealExp, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun H _ => by ring)

private theorem bfrom_ideal_eq_avg
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {P q : ℕ}
    (O : BitFixingOracle (FeistelDomain Salt K m) (BitString m) P)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    Pr[bfromGame O (saltedFeistelIdealExp q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ _k : K,
        ∑ H, (O.toPMF H).toReal * ∑ pi : Equiv.Perm (Block m),
          (PMF.uniformOfFintype (Equiv.Perm (Block m)) pi).toReal *
            Pr[(saltedFeistelIdealLoop a pi B q none).run fun x => pure (H x)] := by
  rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [saltedFeistelIdealExp, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun H _ => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun pi _ => ?_
    have hK : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
    field_simp [hK]

end Helpers

/-! ### Main `BF-ROM` PRP Bounds -/

/-- With zero block queries, every `BF-ROM` adversary has zero distinguishing advantage between the
real and ideal salted 3-round Luby-Rackoff Feistel games. -/
public theorem bfrom_saltedFeistel_advantage_eq_zero {Salt K State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {m P : ℕ}
    (O : BitFixingOracle (FeistelDomain Salt K m) (BitString m) P)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    Game.advantage (bfromGame O (saltedFeistelRealExp 0) B)
      (bfromGame O (saltedFeistelIdealExp 0) B) = 0 := by
  rw [bfromGame, bfromGame, evalAgainstOracle_saltedFeistelRealExp_zero O.toPMF B,
    Game.advantage_self]

/-- **BF-ROM Salted 3-Round Feistel PRP Bound.** Against any `P`-bit-fixing oracle `O` on
`Salt x K x Fin 3 x BitString m -> BitString m`, every adaptive `q`-block-query CPA adversary
making at most `T` random-oracle queries per round distinguishes `saltedFeistel3` from a uniform
permutation on `Block m` with advantage at most
`P / (|Salt| * |K|) + ((q + 1) * T) / |K| + 2 * q.choose 2 / 2^m + q.choose 2 / (2^m)^2`.
Valid unconditionally for all `P, q, T : Nat` (including `P = 0`, `T = 0`, `q = 0`). -/
public theorem bfrom_saltedFeistel_le {Salt K State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {m P q T : ℕ}
    (O : BitFixingOracle (FeistelDomain Salt K m) (BitString m) P)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedFeistelRealExp q) B)
      (bfromGame O (saltedFeistelIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ +
          (q.choose 2 : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2) := by
  have hbad_sum : ∑ a : Salt, ((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card ≤ P :=
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm |>.trans O.card_le
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfrom_real_eq_avg O B, bfrom_ideal_eq_avg O B,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      (g := fun a : Salt =>
        (((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card : ℝ) / (Fintype.card K : ℝ) +
          (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
          (2 * (q.choose 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ + (q.choose 2 : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2))
      fun a _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        exact bfrom_saltedFeistel_key_avg_le O B hB a))
    (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_add, mul_add,
    inv_mul_cancel_left₀ hSalt.ne', inv_mul_cancel_left₀ hSalt.ne',
    mul_div_assoc', inv_mul_eq_div, div_div]
  gcongr
  exact_mod_cast hbad_sum

end Cslib.Crypto.AIROM.SaltedFeistel
