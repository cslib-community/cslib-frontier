/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPasswordHash.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Planting, Hitting, and Cylinder Engine for Salted Password Hashing

Internal engine (not re-exported by `CslibFrontier.Crypto.Models.AIROM.SaltedPasswordHash`) proving
the good-salt planting coupling, hitting-probability bounds, cylinder-acceptance induction, and
bad-salt probability split used for the main `BF-ROM` theorems.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private theorem eval_sampleFin_eq_iid {PW : Type} (D : ProbComp PW) :
    ∀ k : ℕ, ProbComp.eval (sampleFin D k) = Probability.PMF.iid (ProbComp.eval D) k
  | 0 => rfl
  | m + 1 => by
    simp only [sampleFin, Probability.PMF.iid, ProbComp.eval_bind]
    exact congrArg _ (funext fun a => by
      change ProbComp.eval ((Fin.cons (n := m) (α := fun _ => PW) a) <$> sampleFin D m) =
        PMF.map (Fin.cons (n := m) (α := fun _ => PW) a) (Probability.PMF.iid (ProbComp.eval D) m)
      rw [ProbComp.eval_map, eval_sampleFin_eq_iid D m])

/-- Marginal of `samplePi` at any user coordinate equals `D` (internal). -/
public theorem eval_samplePi_map_eval {U PW : Type} [Fintype U] (D : ProbComp PW) (j : U) :
    (ProbComp.eval (samplePi U D)).map (fun pw => pw j) = ProbComp.eval D := by
  have hmap : ProbComp.eval (samplePi U D) =
      (Probability.PMF.iid (ProbComp.eval D) (Fintype.card U)).map
        (fun v j' => v (Fintype.equivFin U j')) := by
    change ProbComp.eval ((fun (v : Fin (Fintype.card U) → PW) j' =>
      v (Fintype.equivFin U j')) <$> sampleFin D (Fintype.card U)) = _
    rw [ProbComp.eval_map, eval_sampleFin_eq_iid]
  rw [hmap, PMF.map_comp]
  exact Probability.PMF.iid_map_eval (ProbComp.eval D) (Fintype.equivFin U j)

/-- Expectation of a single-coordinate function under `samplePi` (internal). -/
public theorem sum_samplePi_fun {U PW : Type} [Fintype U] [DecidableEq U] [Fintype PW]
    (D : ProbComp PW) (j : U) (f : PW → ℝ) :
    ∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal * f (pw j) =
      ∑ p : PW, ((ProbComp.eval D) p).toReal * f p := by
  classical
  have hm := eval_samplePi_map_eval (U := U) D j
  have hrew : ∀ p : PW, ((ProbComp.eval D) p).toReal =
      ∑ pw : U → PW, if p = pw j then ((ProbComp.eval (samplePi U D)) pw).toReal else 0 :=
    fun p => by
      rw [← hm, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top]]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  simp_rw [hrew, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun pw _ => ?_
  rw [Finset.sum_eq_single (pw j)]
  · simp
  · intro p _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem run_buildPwdFileFin {K PW Out : Type} (H : K × PW → Out) :
    ∀ (k : ℕ) (a : Fin k → K) (pw : Fin k → PW),
      (buildPwdFileFin k a pw).run (fun x => pure (H x)) = pure (fun i => H (a i, pw i))
  | 0, _, _ => congrArg pure (funext fun i => i.elim0)
  | m + 1, a, pw => by
    simp only [buildPwdFileFin, run_bind, run_query, pure_bind, run_pure, run_buildPwdFileFin H m]
    exact congrArg pure (funext fun i => by cases i using Fin.cases <;> rfl)

/-- Deterministic execution of `buildPwdFile` against an oracle `H` (internal). -/
public theorem run_buildPwdFile {U K PW Out : Type} [Fintype U] (H : K × PW → Out)
    (a : U → K) (pw : U → PW) :
    (buildPwdFile a pw).run (fun x => pure (H x)) = pure (fun j => (a j, H (a j, pw j))) := by
  simp only [buildPwdFile, run_bind, run_buildPwdFileFin, pure_bind, run_pure, Function.comp_apply,
    Equiv.symm_apply_apply]


section Helpers

variable {U K PW Out : Type}

private noncomputable def plantFinset (s : Finset U) (a : U → K) (pw : U → PW) (y : U → Out)
    (H : K × PW → Out) : K × PW → Out :=
  open Classical in
  fun x => if h : ∃ j ∈ s, x = (a j, pw j) then y (Classical.choose h) else H x

private noncomputable def plantVec [Fintype U] (a : U → K) (pw : U → PW) (y : U → Out)
    (H : K × PW → Out) : K × PW → Out := plantFinset Finset.univ a pw y H

private theorem plantVec_apply_pair [Fintype U] {a : U → K} (hinj : Function.Injective a)
    (pw : U → PW) (y : U → Out) (H : K × PW → Out) (j : U) :
    plantVec a pw y H (a j, pw j) = y j := by
  classical
  have hex : ∃ i ∈ Finset.univ, (a j, pw j) = (a i, pw i) := ⟨j, Finset.mem_univ j, rfl⟩
  simp only [plantVec, plantFinset, dite_eq_left hex]
  exact congrArg y (hinj (congrArg Prod.fst (Classical.choose_spec hex).2).symm)

private theorem plantVec_of_not_exists [Fintype U] (a : U → K) (pw : U → PW) (y : U → Out)
    (H : K × PW → Out) {q : K × PW} (hq : ¬ ∃ j : U, q = (a j, pw j)) :
    plantVec a pw y H q = H q := by
  classical
  have hnot : ¬ ∃ j ∈ (Finset.univ : Finset U), q = (a j, pw j) := by simpa using hq
  simp only [plantVec, plantFinset, dite_eq_right hnot]

private theorem plantFinset_insert_update [DecidableEq U] [DecidableEq K] [DecidableEq PW]
    {a : U → K} (hinj : Function.Injective a)
    {j : U} {s : Finset U} (hj : j ∉ s) (pw : U → PW) (y : U → Out) (r : Out)
    (H : K × PW → Out) :
    plantFinset (insert j s) a pw (Function.update y j r) H =
      plantFinset s a pw y (Function.update H (a j, pw j) r) := by
  funext x
  by_cases h0 : x = (a j, pw j)
  · subst h0
    have h1 : ∃ i ∈ insert j s, (a j, pw j) = (a i, pw i) := ⟨j, Finset.mem_insert_self j s, rfl⟩
    have h2 : ¬ ∃ i ∈ s, (a j, pw j) = (a i, pw i) := fun ⟨i, hi, e⟩ =>
      hj ((hinj (congrArg Prod.fst e)) ▸ hi)
    have hch : Classical.choose h1 = j :=
      hinj (congrArg Prod.fst (Classical.choose_spec h1).2).symm
    simp only [plantFinset, dite_eq_left h1, dite_eq_right h2, hch, Function.update_self]
  · by_cases h2 : ∃ i ∈ s, x = (a i, pw i)
    · have h1 : ∃ i ∈ insert j s, x = (a i, pw i) :=
        let ⟨i, hi, e⟩ := h2
        ⟨i, Finset.mem_insert_of_mem hi, e⟩
      have hne : Classical.choose h1 ≠ j := fun he =>
        h0 ((Classical.choose_spec h1).2.trans (by rw [he]))
      have hc : Classical.choose h1 = Classical.choose h2 :=
        hinj (congrArg Prod.fst
          ((Classical.choose_spec h1).2.symm.trans (Classical.choose_spec h2).2))
      have hne2 : Classical.choose h2 ≠ j := hc ▸ hne
      simp only [plantFinset, dite_eq_left h1, dite_eq_left h2, hc, Function.update_of_ne hne2]
    · have h1 : ¬ ∃ i ∈ insert j s, x = (a i, pw i) := fun ⟨i, hi, e⟩ =>
        (Finset.mem_insert.mp hi).elim (fun h => h0 (h ▸ e)) fun his => h2 ⟨i, his, e⟩
      simp only [plantFinset, dite_eq_right h1, dite_eq_right h2, Function.update_of_ne h0]

private theorem toPMF_bind_plantFinset [Fintype U] [DecidableEq U] [Fintype K] [Fintype PW]
    [DecidableEq K] [DecidableEq PW]
    [Fintype Out] [Nonempty Out] {P : ℕ} (O : BitFixingOracle (K × PW) Out P)
    {a : U → K} (hinj : Function.Injective a) (pw : U → PW) :
    ∀ (s : Finset U), (∀ j ∈ s, (a j, pw j) ∉ O.fixed) →
      (O.toPMF.bind fun H => (PMF.uniformOfFintype (U → Out)).map fun y =>
        plantFinset s a pw y H) = O.toPMF := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _
    have h0 (H : K × PW → Out) :
        ((PMF.uniformOfFintype (U → Out)).map fun y => plantFinset ∅ a pw y H) = PMF.pure H := by
      have heq : (fun y : U → Out => plantFinset ∅ a pw y H) = fun _ => H :=
        funext fun _ => funext fun _ => by simp [plantFinset]
      rw [heq]
      exact PMF.map_const (PMF.uniformOfFintype (U → Out)) H
    exact (congrArg (O.toPMF.bind ·) (funext h0)).trans (PMF.bind_pure _)
  | @insert j s hjs ih =>
    intro hdisj
    have hstep (H : K × PW → Out) :
        ((PMF.uniformOfFintype (U → Out)).map fun y => plantFinset (insert j s) a pw y H) =
          (PMF.uniformOfFintype Out).bind fun r => (PMF.uniformOfFintype (U → Out)).map fun y =>
            plantFinset s a pw y (Function.update H (a j, pw j) r) := by
      conv_lhs => rw [← Probability.PMF.uniformOfFintype_update j]
      simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind,
        plantFinset_insert_update hinj hjs]
    calc (O.toPMF.bind fun H => (PMF.uniformOfFintype (U → Out)).map fun y =>
            plantFinset (insert j s) a pw y H)
        = (O.toPMF.bind fun H => (PMF.uniformOfFintype Out).bind fun r =>
            (PMF.uniformOfFintype (U → Out)).map fun y =>
              plantFinset s a pw y (Function.update H (a j, pw j) r)) :=
          congrArg (O.toPMF.bind ·) (funext hstep)
      _ = ((O.toPMF.bind fun H => (PMF.uniformOfFintype Out).map fun r =>
            Function.update H (a j, pw j) r).bind fun H =>
              (PMF.uniformOfFintype (U → Out)).map fun y => plantFinset s a pw y H) := by
          simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
      _ = O.toPMF := by
          rw [O.toPMF_bind_update_uniform (hdisj j (Finset.mem_insert_self j s)),
            ih fun i hi => hdisj i (Finset.mem_insert_of_mem hi)]

private theorem sum_plantVec_eq [Fintype U] [DecidableEq U] [Fintype K] [Fintype PW]
    [DecidableEq K] [DecidableEq PW]
    [Fintype Out] [Nonempty Out] {P : ℕ} (O : BitFixingOracle (K × PW) Out P)
    {a : U → K} (hinj : Function.Injective a)
    (hfree : ∀ j : U, ∀ q ∈ O.fixed, q.1 ≠ a j) (pw : U → PW)
    (k : (U → K × Out) → ProbOracleComp (fun _ : K × PW => Out) Bool) :
    ∑ H : K × PW → Out, (O.toPMF H).toReal *
        Pr[(buildPwdFile a pw >>= k).run fun x => pure (H x)] =
      ∑ H : K × PW → Out, (O.toPMF H).toReal *
        ∑ y : U → Out, ((PMF.uniformOfFintype (U → Out)) y).toReal *
          Pr[(k fun j => (a j, y j)).run fun x => pure (plantVec a pw y H x)] := by
  have hp := toPMF_bind_plantFinset O hinj pw Finset.univ fun j _ hm => hfree j _ hm rfl
  have hsub := congrArg (fun ν : PMF (K × PW → Out) =>
    Pr[ν.bind fun H => ProbComp.eval ((buildPwdFile a pw >>= k).run fun x => pure (H x))]) hp.symm
  rw [PMF.bind_bind] at hsub
  simp only [PMF.bind_map, Function.comp_def, Probability.PMF.bind_apply_toReal] at hsub
  refine hsub.trans (Finset.sum_congr rfl fun H _ => congrArg _ (Finset.sum_congr rfl fun y _ =>
    congrArg _ ?_))
  rw [run_bind, run_buildPwdFile, pure_bind]
  change Pr[(k fun j => (a j, plantVec a pw y H (a j, pw j))).run
      fun x => pure (plantVec a pw y H x)] =
    Pr[(k fun j => (a j, y j)).run fun x => pure (plantVec a pw y H x)]
  simp only [plantVec_apply_pair hinj]

private noncomputable def flagPwdOracle (a : U → K) (pw : U → PW) (H : K × PW → Out) :
    (K × PW) → StateT Bool ProbComp Out :=
  open Classical in fun q s => pure (H q, s || decide (∃ j : U, q = (a j, pw j)))

private noncomputable def evalHitExact (a : U → K) (pw : U → PW) (H : K × PW → Out) (s : Bool)
    (p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)) (check : U × PW → Bool) : ProbComp Bool :=
  (ProbOracleComp.runState p (flagPwdOracle a pw H)).run s >>= fun vh => pure (vh.2 || check vh.1)

private theorem prob_evalHitExact_inl (a : U → K) (pw : U → PW) (H : K × PW → Out) (s : Bool)
    (m : ℕ) (cont : Fin (m + 1) → ProbOracleComp (fun _ : K × PW => Out) (U × PW))
    (check : U × PW → Bool) :
    Pr[evalHitExact a pw H s (OracleComp.query (Sum.inl m) >>= cont) check] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[evalHitExact a pw H s (cont c) check] := by
  have heq : evalHitExact a pw H s (OracleComp.query (Sum.inl m) >>= cont) check =
      ProbComp.unifFin m >>= fun c => evalHitExact a pw H s (cont c) check := by
    simp only [evalHitExact, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
  rw [← Finset.mul_sum]

private theorem prob_evalHitExact_true (a : U → K) (pw : U → PW) (H : K × PW → Out)
    (p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)) (check : U × PW → Bool) :
    Pr[evalHitExact a pw H true p check] = 1 := by
  induction p using OracleComp.induction with
  | pure v => simp [evalHitExact, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[evalHitExact a pw H true (OracleComp.query (Sum.inl m) >>= cont) check] = 1
      rw [prob_evalHitExact_inl]
      simp_rw [ih]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by positivity)
    | inr q =>
      change Pr[evalHitExact a pw H true (ProbOracleComp.query q >>= cont) check] = 1
      simp only [evalHitExact, runState_bind, runState_query] at ih ⊢
      exact ih (H q)

private theorem prob_evalHitExact_inr (a : U → K) (pw : U → PW) (H : K × PW → Out) (q : K × PW)
    (cont : Out → ProbOracleComp (fun _ : K × PW => Out) (U × PW)) (check : U × PW → Bool) :
    Pr[evalHitExact a pw H false (OracleComp.query (Sum.inr q) >>= cont) check] =
      open Classical in
      if ∃ j : U, q = (a j, pw j) then 1 else Pr[evalHitExact a pw H false (cont (H q)) check] := by
  classical
  have heq : evalHitExact a pw H false (OracleComp.query (Sum.inr q) >>= cont) check =
      evalHitExact a pw H (decide (∃ j : U, q = (a j, pw j))) (cont (H q)) check := by
    change evalHitExact a pw H false (ProbOracleComp.query q >>= cont) check = _
    simp only [evalHitExact, runState_bind, runState_query]
    rfl
  rw [heq]
  by_cases h : ∃ j : U, q = (a j, pw j) <;> simp [h, prob_evalHitExact_true]

private theorem plant_exact_le_evalHitExact [Fintype U] (a : U → K) (pw : U → PW) (y : U → Out)
    (H : K × PW → Out) (p : ProbOracleComp (fun _ : K × PW => Out) (U × PW))
    (check : U × PW → Bool) :
    Pr[(p >>= fun res => pure (check res)).run fun x => pure (plantVec a pw y H x)] ≤
      Pr[evalHitExact a pw H false p check] := by
  classical
  induction p using OracleComp.induction with
  | pure v => simp [evalHitExact, runState_pure]
  | query_bind q cont ih =>
    change Pr[ProbOracleComp.run ((OracleComp.query q >>= cont) >>= _) _] ≤
      Pr[evalHitExact a pw H false (OracleComp.query q >>= cont) check]
    cases q with
    | inl m =>
      rw [bind_assoc, prob_run_query_inl, prob_evalHitExact_inl]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)
    | inr q =>
      rw [bind_assoc, prob_run_query_inr, prob_evalHitExact_inr]
      by_cases hq : ∃ j : U, q = (a j, pw j)
      · rw [ite_eq_left hq]
        exact Probability.PMF.toReal_apply_le_one _ _
      · rw [ite_eq_right hq, plantVec_of_not_exists a pw y H hq]
        exact ih (H q)

private theorem sum_hit_coord_le [Fintype U] [DecidableEq U] [Fintype PW] (D : ProbComp PW)
    {pMax : ℝ}
    (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax) (hp0 : 0 ≤ pMax)
    {a : U → K} (hinj : Function.Injective a) (q : K × PW) :
    ∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal *
        (open Classical in if ∃ j : U, q = (a j, pw j) then (1 : ℝ) else 0) ≤ pMax := by
  classical
  by_cases hj : ∃ j0 : U, q.1 = a j0
  · obtain ⟨j0, hj0⟩ := hj
    have hiff (pw : U → PW) : (∃ j : U, q = (a j, pw j)) ↔ pw j0 = q.2 :=
      ⟨fun ⟨j, e⟩ => by
        have hjj : j = j0 := hinj ((congrArg Prod.fst e).symm.trans hj0)
        simpa [hjj] using (congrArg Prod.snd e).symm,
       fun h => ⟨j0, Prod.ext hj0 h.symm⟩⟩
    calc ∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal *
            (if ∃ j : U, q = (a j, pw j) then (1 : ℝ) else 0)
        = ∑ p : PW, ((ProbComp.eval D) p).toReal * (if p = q.2 then (1 : ℝ) else 0) := by
          simpa only [hiff] using sum_samplePi_fun D j0 fun p => if p = q.2 then (1 : ℝ) else 0
      _ = ((ProbComp.eval D) q.2).toReal := by simp
      _ ≤ pMax := hpMax q.2
  · have hno (pw : U → PW) : ¬ ∃ j : U, q = (a j, pw j) := fun ⟨j, e⟩ =>
      hj ⟨j, congrArg Prod.fst e⟩
    simp [hno, hp0]

private theorem sum_weighted_inv_fin {α : Type} [Fintype α] (w : α → ℝ) (m : ℕ)
    (g : Fin (m + 1) → α → ℝ) :
    ∑ x : α, w x * (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), g i x) =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), ∑ x : α, w x * g i x := by
  calc _ = ∑ x : α, ∑ i : Fin (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹ * (w x * g i x) :=
        Finset.sum_congr rfl fun x _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin (m + 1), ∑ x : α, ((m + 1 : ℕ) : ℝ)⁻¹ * (w x * g i x) := Finset.sum_comm
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

private theorem expect_evalHitExact_le [Fintype U] [DecidableEq U] [Fintype PW] (D : ProbComp PW)
    {pMax c : ℝ}
    (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax) (hp0 : 0 ≤ pMax)
    {a : U → K} (hinj : Function.Injective a) (H : K × PW → Out)
    (check : (U → PW) → U × PW → Bool)
    (hcheck : ∀ res : U × PW, ∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal *
        (if check pw res then (1 : ℝ) else 0) ≤ c)
    {p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)} {k : ℕ} (hp : p.IsQueryBounded k) :
    ∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal *
        Pr[evalHitExact a pw H false p (check pw)] ≤ (k : ℝ) * pMax + c := by
  classical
  induction hp with
  | pure res n =>
    have hrew (pw : U → PW) :
        Pr[evalHitExact a pw H false (pure res) (check pw)] =
          if check pw res then (1 : ℝ) else 0 := by
      change Pr[(ProbOracleComp.runState (pure res) (flagPwdOracle a pw H)).run false >>=
        fun vh => pure (vh.2 || check pw vh.1)] = _
      rw [runState_pure]
      simp only [StateT.run_pure, pure_bind, Bool.false_or]
      cases check pw res <;> simp
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun pw _ => congrArg
      (((ProbComp.eval (samplePi U D)) pw).toReal * ·) (hrew pw)
    linarith [hcheck res, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp0, hs]
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, add_zero]
      have hrew := Finset.sum_congr (s₁ := Finset.univ) rfl fun pw _ => congrArg
        (((ProbComp.eval (samplePi U D)) pw).toReal * ·)
        (prob_evalHitExact_inl a pw H false m cont (check pw))
      rw [hrew, sum_weighted_inv_fin]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih i)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      simp only [Sum.elim_inr]
      have hstep (pw : U → PW) :
          Pr[evalHitExact a pw H false (PFunctor.FreeM.liftBind (Sum.inr q) cont) (check pw)] ≤
            (if ∃ j : U, q = (a j, pw j) then (1 : ℝ) else 0) +
              Pr[evalHitExact a pw H false (cont (H q)) (check pw)] := by
        change Pr[evalHitExact a pw H false (OracleComp.query (Sum.inr q) >>= cont) (check pw)] ≤ _
        rw [prob_evalHitExact_inr]
        split_ifs
        · exact le_add_of_nonneg_right ENNReal.toReal_nonneg
        · exact (zero_add _).symm.le
      calc ∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal *
              Pr[evalHitExact a pw H false (PFunctor.FreeM.liftBind (Sum.inr q) cont) (check pw)]
          ≤ (∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal *
                (if ∃ j : U, q = (a j, pw j) then (1 : ℝ) else 0)) +
              ∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal *
                Pr[evalHitExact a pw H false (cont (H q)) (check pw)] := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun pw _ => by
              rw [← mul_add]
              exact mul_le_mul_of_nonneg_left (hstep pw) ENNReal.toReal_nonneg
        _ ≤ pMax + ((n : ℝ) * pMax + c) :=
            add_le_add (sum_hit_coord_le D hpMax hp0 hinj q) (ih (H q))
        _ = ((n + 1 : ℕ) : ℝ) * pMax + c := by
            push_cast
            ring

private noncomputable def appendCheckQuery (a : U → K)
    (p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)) :
    ProbOracleComp (fun _ : K × PW => Out) (U × PW) :=
  p >>= fun res => ProbOracleComp.query (a res.1, res.2) >>= fun _ => pure res

private theorem isQueryBounded_appendCheckQuery (a : U → K) {T : ℕ}
    {p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)} (hp : p.IsQueryBounded T) :
    (appendCheckQuery a p).IsQueryBounded (T + 1) :=
  hp.bind fun res => (IsQueryBounded.query (a res.1, res.2)).bind fun _ => .pure res 0

private noncomputable def preimgCheck (a : U → K) (y : U → Out)
    (p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)) :
    ProbOracleComp (fun _ : K × PW => Out) Bool :=
  open Classical in
  p >>= fun res => ProbOracleComp.query (a res.1, res.2) >>= fun y' => pure (decide (y' = y res.1))

private noncomputable def hitPreimgProg (a : U → K) (y : U → Out) :
    ProbOracleComp (fun _ : K × PW => Out) (U × PW) →
      ProbOracleComp (fun _ : K × PW => Out) Bool
  | .pure _ => pure false
  | .liftBind (Sum.inl m) cont =>
    PFunctor.FreeM.liftBind (Sum.inl m) fun c => hitPreimgProg a y (cont c)
  | .liftBind (Sum.inr q) cont =>
    open Classical in
    PFunctor.FreeM.liftBind (Sum.inr q) fun r =>
      if ∃ j : U, q.1 = a j ∧ r = y j then pure true else hitPreimgProg a y (cont r)

private theorem plant_preimg_pure_le [Fintype U] (a : U → K) (pw : U → PW) (y : U → Out)
    (H : K × PW → Out) (res : U × PW) :
    Pr[(preimgCheck a y (pure res)).run fun x => pure (plantVec a pw y H x)] ≤
      Pr[evalHitExact a pw H false (appendCheckQuery a (pure res)) (fun _ => false)] +
        Pr[(hitPreimgProg a y (appendCheckQuery a (pure res))).run fun x => pure (H x)] := by
  classical
  have h1 : Pr[(preimgCheck a y (pure res)).run fun x => pure (plantVec a pw y H x)] =
      if plantVec a pw y H (a res.1, res.2) = y res.1 then (1 : ℝ) else 0 := by
    simp only [preimgCheck, pure_bind, run_bind, run_query, run_pure, ProbComp.eval_pure]
    by_cases h : plantVec a pw y H (a res.1, res.2) = y res.1 <;> simp [h]
  have h2 : Pr[evalHitExact a pw H false (appendCheckQuery a (pure res)) (fun _ => false)] =
      if ∃ j : U, (a res.1, res.2) = (a j, pw j) then (1 : ℝ) else 0 := by
    change Pr[evalHitExact a pw H false
      (OracleComp.query (Sum.inr (a res.1, res.2)) >>= fun _ => pure res) _] = _
    rw [prob_evalHitExact_inr]
    simp [evalHitExact, runState_pure]
  have h3 : Pr[(hitPreimgProg a y (appendCheckQuery a (pure res))).run fun x => pure (H x)] =
      if ∃ j : U, a res.1 = a j ∧ H (a res.1, res.2) = y j then (1 : ℝ) else 0 := by
    have hp : hitPreimgProg a y (appendCheckQuery a (pure res)) =
        (OracleComp.query (Sum.inr (a res.1, res.2)) :
          ProbOracleComp (fun _ : K × PW => Out) Out) >>= fun r =>
            @ite _ (∃ j : U, a res.1 = a j ∧ r = y j) (Classical.propDecidable _)
              (pure true) (pure false) := by
      unfold appendCheckQuery
      rw [pure_bind]
      change hitPreimgProg a y (PFunctor.FreeM.liftBind (Sum.inr (a res.1, res.2))
        fun _ => pure res) = _
      rw [hitPreimgProg]
      rfl
    rw [hp, prob_run_query_inr]
    by_cases h : ∃ j : U, a res.1 = a j ∧ H (a res.1, res.2) = y j <;> simp [h]
  rw [h1, h2, h3]
  by_cases he : ∃ j : U, (a res.1, res.2) = (a j, pw j)
  · rw [ite_eq_left he]
    split_ifs <;> linarith
  · rw [ite_eq_right he, zero_add, plantVec_of_not_exists a pw y H he]
    by_cases hy : H (a res.1, res.2) = y res.1
    · rw [ite_eq_left hy, ite_eq_left (show ∃ j : U, a res.1 = a j ∧ H (a res.1, res.2) = y j from
        ⟨res.1, rfl, hy⟩)]
    · rw [ite_eq_right hy]
      split_ifs <;> linarith

private theorem prob_hitPreimg_inr (a : U → K) (y : U → Out) (H : K × PW → Out) (q : K × PW)
    (cont : Out → ProbOracleComp (fun _ : K × PW => Out) (U × PW)) :
    Pr[(hitPreimgProg a y (appendCheckQuery a (OracleComp.query (Sum.inr q) >>= cont))).run
        fun x => pure (H x)] =
      open Classical in
      if ∃ j : U, q.1 = a j ∧ H q = y j then 1
      else Pr[(hitPreimgProg a y (appendCheckQuery a (cont (H q)))).run fun x => pure (H x)] := by
  classical
  have hp : hitPreimgProg a y (appendCheckQuery a (OracleComp.query (Sum.inr q) >>= cont)) =
      (OracleComp.query (Sum.inr q) : ProbOracleComp (fun _ : K × PW => Out) Out) >>= fun r =>
        @ite _ (∃ j : U, q.1 = a j ∧ r = y j) (Classical.propDecidable _)
          (pure true) (hitPreimgProg a y (appendCheckQuery a (cont r))) := by
    unfold appendCheckQuery
    rw [bind_assoc]
    change hitPreimgProg a y (PFunctor.FreeM.liftBind (Sum.inr q) _) = _
    rw [hitPreimgProg]
    rfl
  rw [hp, prob_run_query_inr]
  split_ifs <;> simp

private theorem plant_preimg_le_hitExact_add_hitPreimg [Fintype U] (a : U → K) (pw : U → PW)
    (y : U → Out) (H : K × PW → Out) (p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)) :
    Pr[(preimgCheck a y p).run fun x => pure (plantVec a pw y H x)] ≤
      Pr[evalHitExact a pw H false (appendCheckQuery a p) (fun _ => false)] +
        Pr[(hitPreimgProg a y (appendCheckQuery a p)).run fun x => pure (H x)] := by
  classical
  induction p using OracleComp.induction with
  | pure res => exact plant_preimg_pure_le a pw y H res
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      have hl : Pr[(preimgCheck a y (OracleComp.query (Sum.inl m) >>= cont)).run
            fun x => pure (plantVec a pw y H x)] = ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1),
              Pr[(preimgCheck a y (cont c)).run fun x => pure (plantVec a pw y H x)] := by
        change Pr[ProbOracleComp.run ((OracleComp.query (Sum.inl m) >>= cont) >>= _) _] = _
        rw [bind_assoc]
        exact prob_run_query_inl m _ _
      have hr1 : Pr[evalHitExact a pw H false
            (appendCheckQuery a (OracleComp.query (Sum.inl m) >>= cont)) (fun _ => false)] =
          ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1),
            Pr[evalHitExact a pw H false (appendCheckQuery a (cont c)) (fun _ => false)] := by
        change Pr[evalHitExact a pw H false ((OracleComp.query (Sum.inl m) >>= cont) >>= _) _] = _
        rw [bind_assoc]
        exact prob_evalHitExact_inl a pw H false m _ _
      have hr2 : Pr[(hitPreimgProg a y
            (appendCheckQuery a (OracleComp.query (Sum.inl m) >>= cont))).run
              fun x => pure (H x)] =
          ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1),
            Pr[(hitPreimgProg a y (appendCheckQuery a (cont c))).run fun x => pure (H x)] := by
        have hp : hitPreimgProg a y (appendCheckQuery a (OracleComp.query (Sum.inl m) >>= cont)) =
            (OracleComp.query (Sum.inl m) : ProbOracleComp (fun _ : K × PW => Out) (Fin (m + 1)))
              >>= fun c => hitPreimgProg a y (appendCheckQuery a (cont c)) := by
          unfold appendCheckQuery
          rw [bind_assoc]
          rfl
        rw [hp]
        exact prob_run_query_inl m _ _
      change Pr[(preimgCheck a y (OracleComp.query (Sum.inl m) >>= cont)).run _] ≤
        Pr[evalHitExact a pw H false (appendCheckQuery a (OracleComp.query (Sum.inl m) >>= cont))
          _] +
        Pr[(hitPreimgProg a y (appendCheckQuery a (OracleComp.query (Sum.inl m) >>= cont))).run _]
      rw [hl, hr1, hr2, ← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)
    | inr q =>
      change Pr[(preimgCheck a y (OracleComp.query (Sum.inr q) >>= cont)).run _] ≤
        Pr[evalHitExact a pw H false (appendCheckQuery a (OracleComp.query (Sum.inr q) >>= cont))
          _] +
        Pr[(hitPreimgProg a y (appendCheckQuery a (OracleComp.query (Sum.inr q) >>= cont))).run _]
      have hl : Pr[(preimgCheck a y (OracleComp.query (Sum.inr q) >>= cont)).run
            fun x => pure (plantVec a pw y H x)] =
          Pr[(preimgCheck a y (cont (plantVec a pw y H q))).run
            fun x => pure (plantVec a pw y H x)] := by
        change Pr[ProbOracleComp.run ((OracleComp.query (Sum.inr q) >>= cont) >>= _) _] = _
        rw [bind_assoc]
        exact prob_run_query_inr q _ _
      have hr1 : Pr[evalHitExact a pw H false
            (appendCheckQuery a (OracleComp.query (Sum.inr q) >>= cont)) (fun _ => false)] =
          @ite _ (∃ j : U, q = (a j, pw j)) (Classical.propDecidable _) 1
            (Pr[evalHitExact a pw H false
              (appendCheckQuery a (cont (H q))) (fun _ => false)]) := by
        change Pr[evalHitExact a pw H false ((OracleComp.query (Sum.inr q) >>= cont) >>= _) _] = _
        rw [bind_assoc]
        exact prob_evalHitExact_inr a pw H q (fun r => appendCheckQuery a (cont r)) (fun _ => false)
      rw [hl, hr1, prob_hitPreimg_inr]
      by_cases he : ∃ j : U, q = (a j, pw j)
      · rw [ite_eq_left he]
        exact (Probability.PMF.toReal_apply_le_one _ _).trans
          (le_add_of_nonneg_right (by split_ifs <;> positivity))
      · rw [ite_eq_right he, plantVec_of_not_exists a pw y H he]
        split_ifs
        · exact (Probability.PMF.toReal_apply_le_one _ _).trans
            (le_add_of_nonneg_left ENNReal.toReal_nonneg)
        · exact ih (H q)

private def NoHit (a : U → K) (y : U → Out) (J : Finset (K × PW)) (z : K × PW → Out) : Prop :=
  ∀ q ∈ J, ∀ j : U, q.1 = a j → z q ≠ y j

private theorem cylinderAcc_hitPreimg_fresh_le [Fintype K] [Fintype PW]
    [DecidableEq K] [DecidableEq PW] [Fintype Out] [DecidableEq Out] [Nonempty Out]
    {P : ℕ} (O : BitFixingOracle (K × PW) Out P) {a : U → K} (hinj : Function.Injective a)
    (y : U → Out) {n : ℕ} {J : Finset (K × PW)} (hJI : Disjoint J O.fixed)
    {z : K × PW → Out} (hz : NoHit a y J z) {q : K × PW} (hqI : q ∉ O.fixed) (hqJ : q ∉ J)
    (f : Out → ProbOracleComp (fun _ : K × PW => Out) Bool)
    (ih : ∀ r J' z', Disjoint J' O.fixed → NoHit a y J' z' →
      cylinderAcc O.toPMF J' z' (f r) ≤
        ((n : ℝ) / (Fintype.card Out : ℝ)) * (1 / (Fintype.card Out : ℝ) ^ J'.card)) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= fun r =>
        open Classical in if ∃ j : U, q.1 = a j ∧ r = y j then pure true else f r) ≤
      (((n + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) * (1 / (Fintype.card Out : ℝ) ^ J.card) := by
  classical
  have hO : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  have hcard : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
  set base : ℝ := 1 / (Fintype.card Out : ℝ) ^ (J.card + 1)
  set tail : ℝ := ((n : ℝ) / (Fintype.card Out : ℝ)) * base
  rw [cylinderAcc_split_coord O.toPMF z hqJ]
  have hterm (r : Out) :
      cylinderAcc O.toPMF (insert q J) (Function.update z q r)
        (if ∃ j : U, q.1 = a j ∧ r = y j then pure true else f r) ≤
      (if ∃ j : U, q.1 = a j ∧ r = y j then base else tail) := by
    by_cases hr : ∃ j : U, q.1 = a j ∧ r = y j
    · rw [ite_eq_left hr, ite_eq_left hr, cylinderAcc_pure_true,
        O.toPMF_cylinder_toReal hJI', hcard]
    · rw [ite_eq_right hr, ite_eq_right hr]
      have hz' : NoHit a y (insert q J) (Function.update z q r) := fun u hu j huj => by
        rcases Finset.mem_insert.mp hu with rfl | huJ
        · rw [Function.update_self]
          exact fun h => hr ⟨j, huj, h⟩
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem huJ hqJ)]
          exact hz u huJ j huj
      simpa only [hcard, base, tail] using ih r (insert q J) (Function.update z q r) hJI' hz'
  refine (Finset.sum_le_sum fun r _ => hterm r).trans ?_
  have hsum : ∑ r : Out, (if ∃ j : U, q.1 = a j ∧ r = y j then base else tail) ≤
      base + (Fintype.card Out : ℝ) * tail := by
    by_cases hj : ∃ j0 : U, q.1 = a j0
    · obtain ⟨j0, hj0⟩ := hj
      have hiff (r : Out) : (∃ j : U, q.1 = a j ∧ r = y j) ↔ r = y j0 :=
        ⟨fun ⟨j, e, hr⟩ => by rwa [← hinj (e.symm.trans hj0)], fun h => ⟨j0, hj0, h⟩⟩
      calc _ ≤ ∑ r : Out, ((if r = y j0 then base else 0) + tail) :=
            Finset.sum_le_sum fun r _ => by
              simp only [hiff r]
              split_ifs <;> linarith [show 0 ≤ tail by positivity]
        _ = base + (Fintype.card Out : ℝ) * tail := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]
            simp
    · have hno (r : Out) : ¬ ∃ j : U, q.1 = a j ∧ r = y j := fun ⟨j, e, _⟩ => hj ⟨j, e⟩
      simp only [hno, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith [show 0 ≤ base by positivity]
  exact hsum.trans_eq (by
    simp only [tail, base, pow_succ]
    push_cast
    field_simp [hO.ne']
    ring)

private theorem cylinderAcc_hitPreimgProg_le [Fintype K] [Fintype PW]
    [DecidableEq K] [DecidableEq PW] [Fintype Out] [DecidableEq Out] [Nonempty Out]
    {P : ℕ} (O : BitFixingOracle (K × PW) Out P) {a : U → K} (hinj : Function.Injective a)
    (hfree : ∀ j : U, ∀ q ∈ O.fixed, q.1 ≠ a j) (y : U → Out)
    {p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)} {k : ℕ} (hp : p.IsQueryBounded k) :
    ∀ J, Disjoint J O.fixed → ∀ z, NoHit a y J z →
      cylinderAcc O.toPMF J z (hitPreimgProg a y p) ≤
        ((k : ℝ) / (Fintype.card Out : ℝ)) * (1 / (Fintype.card Out : ℝ) ^ J.card) := by
  classical
  induction hp with
  | pure _ n =>
    intro J _ z _
    change cylinderAcc O.toPMF J z (pure false) ≤ _
    rw [cylinderAcc_pure_false]
    positivity
  | liftBind q cont n _ ih =>
    intro J hJI z hz
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, add_zero]
      change cylinderAcc O.toPMF J z (OracleComp.query (Sum.inl m) >>= _) ≤ _
      rw [cylinderAcc_query_inl]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c J hJI z hz)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      simp only [Sum.elim_inr]
      change cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= fun r =>
        if ∃ j : U, q.1 = a j ∧ r = y j then pure true else hitPreimgProg a y (cont r)) ≤ _
      have hmono : ((n : ℝ) / (Fintype.card Out : ℝ)) * (1 / (Fintype.card Out : ℝ) ^ J.card) ≤
          (((n + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) * (1 / (Fintype.card Out : ℝ) ^ J.card) := by
        push_cast
        gcongr
        linarith
      by_cases hqI : q ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI,
          ite_eq_right fun ⟨j, hj, _⟩ => hfree j q hqI hj]
        exact (ih (O.vals q) J hJI z hz).trans hmono
      · by_cases hqJ : q ∈ J
        · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ,
            ite_eq_right fun ⟨j, hj, hy⟩ => hz q hqJ j hj hy]
          exact (ih (z q) J hJI z hz).trans hmono
        · exact cylinderAcc_hitPreimg_fresh_le O hinj y hJI hz hqI hqJ
            (fun r => hitPreimgProg a y (cont r)) fun r J' z' hJ' hz' => ih r J' hJ' z' hz'

private theorem badSalt_prob_le [Fintype U] [DecidableEq U] [Fintype K] [Nonempty K]
    {P : ℕ} (O : BitFixingOracle (K × PW) Out P) :
    Pr[PMF.uniformOfFintype (U → K),
        {a | (∃ j : U, ∃ q ∈ O.fixed, q.1 = a j) ∨ ¬ Function.Injective a}] ≤
      ((Fintype.card U * P : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / (2 * (Fintype.card K : ℝ)) := by
  classical
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  set S_fix : Set (U → K) := {a | ∃ j : U, ∃ q ∈ O.fixed, q.1 = a j}
  set S_col : Set (U → K) := {a | ¬ Function.Injective a}
  let img : Finset K := O.fixed.image Prod.fst
  have hfix : (PMF.uniformOfFintype (U → K)).toOuterMeasure S_fix ≤
      ((Fintype.card U * P : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) := by
    calc _ ≤ (PMF.uniformOfFintype (U → K)).toOuterMeasure
            (⋃ j : U, (fun a : U → K => a j) ⁻¹' (img : Set K)) :=
          MeasureTheory.measure_mono fun a ha => by
            obtain ⟨j, q, hq, hqa⟩ := ha
            exact Set.mem_iUnion.mpr ⟨j, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, hq, hqa⟩)⟩
      _ ≤ ∑ j : U, (PMF.uniformOfFintype (U → K)).toOuterMeasure
            ((fun a : U → K => a j) ⁻¹' (img : Set K)) :=
          MeasureTheory.measure_iUnion_fintype_le _ _
      _ = ∑ _j : U, (img.card : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) :=
          Finset.sum_congr rfl fun j _ => by
            rw [← PMF.toOuterMeasure_map_apply,
              PMF.uniformOfFintype_pi_map_eval (π := fun _ : U => K) j,
              Probability.PMF.toOuterMeasure_uniformOfFintype]
            have hf : (Finset.univ.filter fun x : K => x ∈ (img : Set K)) = img := by
              ext x
              simp
            simp only [hf, div_eq_mul_inv]
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc]
          exact ENNReal.div_le_div_right
            (by exact_mod_cast Nat.mul_le_mul_left _ (Finset.card_image_le.trans O.card_le)) _
  have htot : (PMF.uniformOfFintype (U → K)).toOuterMeasure (S_fix ∪ S_col) ≤
      ((Fintype.card U * P : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) +
        ((Fintype.card U).choose 2 : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) :=
    (MeasureTheory.measure_union_le S_fix S_col).trans
      (add_le_add hfix (Probability.PMF.toOuterMeasure_not_injective_uniformOfFintype_le U K))
  have hne : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
  have h1 : Pr[PMF.uniformOfFintype (U → K), S_fix ∪ S_col] ≤
      ((Fintype.card U * P : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((Fintype.card U).choose 2 : ℝ) / (Fintype.card K : ℝ) := by
    ennreal_to_real using htot
  refine h1.trans_eq ?_
  rw [Nat.cast_choose_two (K := ℝ)]
  field_simp [hK.ne']

private theorem sum_plantVec_le [Fintype U] [DecidableEq U] [Fintype K] [Fintype PW]
    [DecidableEq K] [DecidableEq PW] [Fintype Out] [Nonempty Out] {P : ℕ}
    (O : BitFixingOracle (K × PW) Out P)
    {a : U → K} (hinj : Function.Injective a)
    (hfree : ∀ j : U, ∀ q ∈ O.fixed, q.1 ≠ a j) (pw : U → PW)
    (k : (U → K × Out) → ProbOracleComp (fun _ : K × PW => Out) Bool)
    (g : (U → Out) → (K × PW → Out) → ℝ)
    (hg : ∀ y H, Pr[(k fun j => (a j, y j)).run fun x => pure (plantVec a pw y H x)] ≤ g y H) :
    ∑ H : K × PW → Out, (O.toPMF H).toReal *
        Pr[(buildPwdFile a pw >>= k).run fun x => pure (H x)] ≤
      ∑ y : U → Out, ((PMF.uniformOfFintype (U → Out)) y).toReal *
        ∑ H : K × PW → Out, (O.toPMF H).toReal * g y H := by
  rw [sum_plantVec_eq O hinj hfree pw]
  refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y H) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg).trans_eq ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem sum_triple_swap {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (wa : α → ℝ) (wb : β → ℝ) (wc : γ → ℝ) (f : α → β → γ → ℝ) :
    ∑ x : α, wa x * ∑ y : β, wb y * ∑ z : γ, wc z * f x y z =
      ∑ y : β, wb y * ∑ z : γ, wc z * ∑ x : α, wa x * f x y z := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Good-salt multi-user exact password recovery bound (internal engine). -/
public theorem bfrom_multiUser_exact_good_salt [Fintype U] [DecidableEq U] [Fintype K]
    [Fintype PW] [DecidableEq K] [DecidableEq PW] [Fintype Out] [Nonempty Out] {P T : ℕ}
    (O : BitFixingOracle (K × PW) Out P) (D : ProbComp PW)
    {pMax : ℝ} (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax) (hp0 : 0 ≤ pMax)
    (B : (U → K × Out) → ProbOracleComp (fun _ : K × PW => Out) (U × PW))
    (hB : ∀ file, (B file).IsQueryBounded T) {a : U → K} (hinj : Function.Injective a)
    (hfree : ∀ j : U, ∀ q ∈ O.fixed, q.1 ≠ a j) :
    ∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal *
      ∑ H : K × PW → Out, (O.toPMF H).toReal *
        Pr[(buildPwdFile a pw >>= fun file => B file >>= fun res =>
          open Classical in pure (decide (res.2 = pw res.1))).run fun x => pure (H x)] ≤
      ((T + 1 : ℕ) : ℝ) * pMax := by
  classical
  refine (Finset.sum_le_sum fun pw _ => mul_le_mul_of_nonneg_left
    (sum_plantVec_le O hinj hfree pw _ _ fun y H =>
      plant_exact_le_evalHitExact a pw y H (B fun j => (a j, y j)) _)
    ENNReal.toReal_nonneg).trans ?_
  rw [sum_triple_swap]
  refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
      (expect_evalHitExact_le D hpMax hp0 hinj H (fun pw res => decide (res.2 = pw res.1))
        (fun res => by
          simpa using (sum_samplePi_fun D res.1 fun p => if res.2 = p then (1 : ℝ) else 0).trans_le
            (by simpa [eq_comm] using hpMax res.2))
        (hB fun j => (a j, y j))) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans_eq ?_
  simp_rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  push_cast
  ring

/-- Good-salt multi-user hash-preimage cracking bound (internal engine). -/
public theorem bfrom_multiUser_preimg_good_salt [Fintype U] [DecidableEq U] [Fintype K]
    [Fintype PW] [DecidableEq K] [DecidableEq PW] [Fintype Out] [DecidableEq Out] [Nonempty Out]
    {P T : ℕ}
    (O : BitFixingOracle (K × PW) Out P) (D : ProbComp PW)
    {pMax : ℝ} (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax) (hp0 : 0 ≤ pMax)
    (B : (U → K × Out) → ProbOracleComp (fun _ : K × PW => Out) (U × PW))
    (hB : ∀ file, (B file).IsQueryBounded T) {a : U → K} (hinj : Function.Injective a)
    (hfree : ∀ j : U, ∀ q ∈ O.fixed, q.1 ≠ a j) :
    ∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal *
      ∑ H : K × PW → Out, (O.toPMF H).toReal *
        Pr[(buildPwdFile a pw >>= fun file => B file >>= fun res =>
          ProbOracleComp.query (a res.1, res.2) >>= fun y' =>
            open Classical in pure (decide (y' = (file res.1).2))).run fun x => pure (H x)] ≤
      ((T + 1 : ℕ) : ℝ) * pMax + ((T + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ) := by
  classical
  let fH (pw : U → PW) (y : U → Out) (H : K × PW → Out) : ℝ :=
    Pr[evalHitExact a pw H false (appendCheckQuery a (B fun j => (a j, y j))) (fun _ => false)]
  let fP (y : U → Out) (H : K × PW → Out) : ℝ :=
    Pr[(hitPreimgProg a y (appendCheckQuery a (B fun j => (a j, y j)))).run fun x => pure (H x)]
  refine (Finset.sum_le_sum fun pw _ => mul_le_mul_of_nonneg_left
    (sum_plantVec_le O hinj hfree pw _ (fun y H => fH pw y H + fP y H) fun y H => by
      have hsub := plant_preimg_le_hitExact_add_hitPreimg a pw y H (B fun j => (a j, y j))
      have heq : (B (fun j => (a j, y j)) >>= fun res =>
          ProbOracleComp.query (a res.1, res.2) >>= fun y' =>
            open Classical in pure (decide (y' = ((fun j => (a j, y j)) res.1).2))) =
          preimgCheck a y (B fun j => (a j, y j)) := by
        unfold preimgCheck
        refine congrArg (B (fun j => (a j, y j)) >>= ·) (funext fun res => ?_)
        refine congrArg (ProbOracleComp.query (a res.1, res.2) >>= ·) (funext fun y' => ?_)
        exact congrArg (fun d => pure (@decide (y' = y res.1) d)) (Subsingleton.elim _ _)
      rwa [heq])
    ENNReal.toReal_nonneg).trans ?_
  have hsplit :
      (∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal *
        ∑ y : U → Out, ((PMF.uniformOfFintype (U → Out)) y).toReal *
          ∑ H : K × PW → Out, (O.toPMF H).toReal * (fH pw y H + fP y H)) =
      (∑ y : U → Out, ((PMF.uniformOfFintype (U → Out)) y).toReal *
        ∑ H : K × PW → Out, (O.toPMF H).toReal *
          ∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal * fH pw y H) +
      (∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal *
        ∑ y : U → Out, ((PMF.uniformOfFintype (U → Out)) y).toReal *
          Pr[evalAgainstOracle O.toPMF
            (hitPreimgProg a y (appendCheckQuery a (B fun j => (a j, y j))))]) := by
    simp only [mul_add, Finset.sum_add_distrib, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal]
    exact congrArg (· + _) (sum_triple_swap _ _ _ fH)
  rw [hsplit]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
        (expect_evalHitExact_le D hpMax hp0 hinj H (c := 0) (fun _ _ => false) (by simp)
          (isQueryBounded_appendCheckQuery a (hB fun j => (a j, y j))))
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans_eq ?_
    simp_rw [add_zero, ← Finset.sum_mul, Probability.PMF.sum_toReal (PMF.uniformOfFintype _),
      Probability.PMF.sum_toReal O.toPMF, one_mul]
  · refine (Finset.sum_le_sum fun pw _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
        simpa only [cylinderAcc_empty, Finset.card_empty, pow_zero, div_one, mul_one] using
          cylinderAcc_hitPreimgProg_le O hinj hfree y
            (isQueryBounded_appendCheckQuery a (hB fun j => (a j, y j)))
            ∅ (Finset.disjoint_empty_left _) O.vals (fun _ h => absurd h (Finset.notMem_empty _)))
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans_eq ?_
    simp_rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- Split multi-user `BF-ROM` probability into bad-salt and good-salt events (internal). -/
public theorem bfrom_multiUser_avg_split [Fintype U] [DecidableEq U] [Fintype K] [Nonempty K]
    [Fintype PW] [DecidableEq K] [DecidableEq PW] [Fintype Out] [Nonempty Out] {P : ℕ}
    (O : BitFixingOracle (K × PW) Out P) (D : ProbComp PW)
    (cont : (U → K) → (U → PW) → ProbOracleComp (fun _ : K × PW => Out) Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hgood : ∀ a : U → K, Function.Injective a → (∀ j : U, ∀ q ∈ O.fixed, q.1 ≠ a j) →
      ∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal *
        ∑ H : K × PW → Out, (O.toPMF H).toReal * Pr[(cont a pw).run fun x => pure (H x)] ≤ ε) :
    (Game.succProbability (evalAgainstOracle O.toPMF
      (ProbOracleComp.sample ($ᵗ (U → K)) >>= fun a =>
        ProbOracleComp.sample (samplePi U D) >>= cont a)) : ℝ) ≤
      ((Fintype.card U * P : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / (2 * (Fintype.card K : ℝ)) + ε := by
  let bad : Set (U → K) := {a | (∃ j : U, ∃ q ∈ O.fixed, q.1 = a j) ∨ ¬ Function.Injective a}
  have heq : (Game.succProbability (evalAgainstOracle O.toPMF
      (ProbOracleComp.sample ($ᵗ (U → K)) >>= fun a =>
        ProbOracleComp.sample (samplePi U D) >>= cont a)) : ℝ) =
      ∑ a : U → K, ((PMF.uniformOfFintype (U → K)) a).toReal *
        ∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal *
          ∑ H : K × PW → Out, (O.toPMF H).toReal * Pr[(cont a pw).run fun x => pure (H x)] := by
    rw [Game.coe_succProbability, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform]
    exact sum_triple_swap _ _ _ _
  rw [heq]
  have hle : ∑ a : U → K, ((PMF.uniformOfFintype (U → K)) a).toReal *
        ∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal *
          ∑ H : K × PW → Out, (O.toPMF H).toReal * Pr[(cont a pw).run fun x => pure (H x)] ≤
      ∑ a : U → K, ((PMF.uniformOfFintype (U → K)) a).toReal *
        ((if a ∈ bad then (1 : ℝ) else 0) + ε) := by
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases ha : a ∈ bad
    · rw [ite_eq_left ha]
      have h1 : ∑ pw : U → PW, ((ProbComp.eval (samplePi U D)) pw).toReal *
          ∑ H : K × PW → Out, (O.toPMF H).toReal * Pr[(cont a pw).run fun x => pure (H x)] ≤ 1 :=
        (Finset.sum_le_sum fun pw _ => mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
            (Probability.PMF.toReal_apply_le_one _ _)).trans_eq
            (Probability.PMF.sum_toReal O.toPMF))
          ENNReal.toReal_nonneg).trans_eq
          (by simpa only [mul_one] using
            Probability.PMF.sum_toReal (ProbComp.eval (samplePi U D)))
      linarith
    · rw [ite_eq_right ha, zero_add]
      have hnot := not_or.mp ha
      exact hgood a (not_not.mp hnot.2) fun j q hq hqa => hnot.1 ⟨j, q, hq, hqa⟩
  refine hle.trans ?_
  have hsum : ∑ a : U → K, ((PMF.uniformOfFintype (U → K)) a).toReal *
        ((if a ∈ bad then (1 : ℝ) else 0) + ε) =
      Pr[PMF.uniformOfFintype (U → K), bad] + ε := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      Probability.PMF.sum_toReal (PMF.uniformOfFintype (U → K)), one_mul]
    congr 1
    rw [Probability.PMF.toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : a ∈ bad <;> simp [h]
  rw [hsum]
  exact add_le_add (badSalt_prob_le O) le_rfl

end Helpers

end Cslib.Crypto.AIROM
