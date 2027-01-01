/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDRBG.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.IID.Distinct
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal Trace-Planting and Hitting Engine for Salted DRBG

Internal module (not re-exported by `CslibFrontier.Crypto.Models.AIROM.SaltedDRBG`) proving the
exact trace-planting sub-distribution coupling, bad-trace birthday bound, singleton-hitting union
bound, and per-salt `BF-ROM` distinguishing inequality for `saltedDrbg`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

variable {K S Out : Type}

/-- Normalization weight `|S| ^ (-(L + 1)) * |Out| ^ (-L)` for uniform traces and outputs. -/
public noncomputable abbrev drbgWt (S Out : Type) [Fintype S] [Fintype Out] (L : ℕ) : ℝ :=
  ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ * ((Fintype.card Out : ℝ) ^ L)⁻¹

private theorem sum_comm_three {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- Sequence of `L + 1` DRBG states `(st_0, ..., st_L)` generated under oracle `H` and salt `a`. -/
private noncomputable def drbgTrace (H : K × S → S × Out) (a : K) :
    (L : ℕ) → S → Fin (L + 1) → S
  | 0, st => fun _ => st
  | L + 1, st => Fin.cons st (drbgTrace H a L (H (a, st)).1)

private theorem drbgTrace_zero (H : K × S → S × Out) (a : K) (L : ℕ) (st : S) :
    drbgTrace H a L st 0 = st := by cases L <;> simp [drbgTrace]

private theorem drbgTrace_last (H : K × S → S × Out) (a : K) :
    ∀ (L : ℕ) (st : S), drbgTrace H a L st (Fin.last L) = (saltedDrbg H a L st).1
  | 0, _ => rfl
  | L + 1, st => drbgTrace_last H a L (H (a, st)).1

private theorem drbgTrace_step (H : K × S → S × Out) (a : K) :
    ∀ (L : ℕ) (st : S) (i : Fin L),
      H (a, drbgTrace H a L st i.castSucc) = (drbgTrace H a L st i.succ, (saltedDrbg H a L st).2 i)
  | 0, _, i => i.elim0
  | L + 1, st, i =>
    Fin.cases (by
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, drbgTrace, Fin.cons_zero, saltedDrbg,
        saltedDrbgStep]
      change H (a, st) = (drbgTrace H a L (H (a, st)).1 0, (H (a, st)).2)
      rw [drbgTrace_zero]) (fun j => by
      simpa only [Fin.castSucc_succ, drbgTrace, Fin.cons_succ, saltedDrbg, saltedDrbgStep] using
        drbgTrace_step H a L (H (a, st)).1 j) i

private theorem eq_drbgTrace_and_outs_iff (H : K × S → S × Out) (a : K) :
    ∀ (L : ℕ) (xs : Fin (L + 1) → S) (outs : Fin L → Out),
      (∀ i : Fin L, H (a, xs i.castSucc) = (xs i.succ, outs i)) ↔
        xs = drbgTrace H a L (xs 0) ∧ outs = (saltedDrbg H a L (xs 0)).2
  | 0, xs, outs =>
    ⟨fun _ => ⟨funext fun i => by
        fin_cases i
        rfl, Subsingleton.elim _ _⟩, fun _ i => i.elim0⟩
  | L + 1, xs, outs => by
    constructor
    · intro h
      have h0 : H (a, xs 0) = (xs 1, outs 0) := h 0
      have hih := (eq_drbgTrace_and_outs_iff H a L (Fin.tail xs) (Fin.tail outs)).mp
        fun i => h i.succ
      rw [show Fin.tail xs 0 = (H (a, xs 0)).1 by rw [Fin.tail, Fin.succ_zero_eq_one, h0]] at hih
      refine ⟨funext fun i => Fin.cases rfl (fun j => ?_) i,
        funext fun i => Fin.cases ?_ (fun j => ?_) i⟩
      · simpa only [Fin.tail, drbgTrace, Fin.cons_succ] using congrFun hih.1 j
      · simp only [saltedDrbg, saltedDrbgStep, Fin.cons_zero, h0]
      · simpa only [Fin.tail, saltedDrbg, saltedDrbgStep, Fin.cons_succ] using congrFun hih.2 j
    · rintro ⟨hxs, houts⟩ i
      simpa only [← hxs, ← houts] using drbgTrace_step H a (L + 1) (xs 0) i

/-- Overwrite `H` on `(a, xs i)` with `(xs (i+1), outs i)` for `i : Fin L`. -/
private noncomputable def plantDrbg [DecidableEq K] [DecidableEq S] (a : K) :
    (L : ℕ) → (Fin (L + 1) → S) → (Fin L → Out) →
    (K × S → S × Out) → (K × S → S × Out)
  | 0, _, _, H => H
  | L + 1, xs, outs, H =>
    Function.update (plantDrbg a L (Fin.tail xs) (Fin.tail outs) H) (a, xs 0) (xs 1, outs 0)

/-- State trace `xs` is injective and none of its input slots `(a, xs i)` lies in `fixed`. -/
private abbrev GoodTrace (a : K) (fixed : Finset (K × S)) {L : ℕ}
    (xs : Fin (L + 1) → S) : Prop :=
  Function.Injective xs ∧ ∀ i : Fin L, (a, xs i.castSucc) ∉ fixed

private theorem goodTrace_tail {a : K} {fixed : Finset (K × S)} {L : ℕ}
    {xs : Fin (L + 2) → S} (h : GoodTrace a fixed xs) : GoodTrace a fixed (Fin.tail xs) :=
  ⟨fun _ _ hij => Fin.succ_injective _ (h.1 hij), fun i => h.2 i.succ⟩

private theorem plantDrbg_eq_of_notMem [DecidableEq K] [DecidableEq S] (a : K) :
    ∀ (L : ℕ) (xs : Fin (L + 1) → S) (outs : Fin L → Out) (H : K × S → S × Out) (q : K × S),
      (∀ i : Fin L, q ≠ (a, xs i.castSucc)) → plantDrbg a L xs outs H q = H q
  | 0, _, _, _, _, _ => rfl
  | L + 1, xs, outs, H, q, hne => by
    have h0 : q ≠ (a, xs 0) := hne 0
    rw [plantDrbg, Function.update_of_ne h0]
    exact plantDrbg_eq_of_notMem a L (Fin.tail xs) (Fin.tail outs) H q fun i => hne i.succ

private theorem plantDrbg_update_comm [DecidableEq K] [DecidableEq S] (a : K) :
    ∀ (L : ℕ) (xs : Fin (L + 1) → S) (outs : Fin L → Out) (H : K × S → S × Out)
      (x : K × S) (y : S × Out), (∀ i : Fin L, x ≠ (a, xs i.castSucc)) →
      plantDrbg a L xs outs (Function.update H x y) =
        Function.update (plantDrbg a L xs outs H) x y
  | 0, _, _, _, _, _, _ => rfl
  | L + 1, xs, outs, H, x, y, hne => by
    have h0 : x ≠ (a, xs 0) := hne 0
    rw [plantDrbg, plantDrbg_update_comm a L _ _ H x y (fun i => hne i.succ), plantDrbg,
      Function.update_comm h0]

/-- Exact sub-distribution identity for planting a good trace of length `L`. -/
private theorem sum_toPMF_plantDrbg [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {P : ℕ} (O : BitFixingOracle (K × S) (S × Out) P) (a : K) :
    ∀ (L : ℕ) (xs : Fin (L + 1) → S) (outs : Fin L → Out) (f : (K × S → S × Out) → ℝ),
      GoodTrace a O.fixed xs →
      ∑ H, (O.toPMF H).toReal * f (plantDrbg a L xs outs H) =
        (Fintype.card (S × Out) : ℝ) ^ L * ∑ H, (O.toPMF H).toReal *
          (if ∀ i : Fin L, H (a, xs i.castSucc) = (xs i.succ, outs i) then f H else 0)
  | 0, _, _, f, _ => by simp [plantDrbg]
  | L + 1, xs, outs, f, hgood => by
    have hdisj : ∀ i : Fin L, (a, xs 0) ≠ (a, Fin.tail xs i.castSucc) := fun i h =>
      Fin.succ_ne_zero i.castSucc (hgood.1 (congrArg Prod.snd h)).symm
    have h0_fx : (a, xs 0) ∉ O.fixed := by simpa only [Fin.castSucc_zero] using hgood.2 0
    have hs1 : ∑ H, (O.toPMF H).toReal * f (plantDrbg a (L + 1) xs outs H) =
        ∑ H, (O.toPMF H).toReal * f (plantDrbg a L (Fin.tail xs) (Fin.tail outs)
          (Function.update H (a, xs 0) (xs 1, outs 0))) :=
      Finset.sum_congr rfl fun H _ => by
        rw [plantDrbg, plantDrbg_update_comm a L _ _ H _ _ hdisj]
    rw [hs1, O.sum_toPMF_update_eq h0_fx (xs 1, outs 0)
      (fun H => f (plantDrbg a L (Fin.tail xs) (Fin.tail outs) H))]
    have hs2 : ∑ H, (O.toPMF H).toReal *
          (if H (a, xs 0) = (xs 1, outs 0) then
            f (plantDrbg a L (Fin.tail xs) (Fin.tail outs) H) else 0) =
        ∑ H, (O.toPMF H).toReal *
          (if plantDrbg a L (Fin.tail xs) (Fin.tail outs) H (a, xs 0) = (xs 1, outs 0) then
            f (plantDrbg a L (Fin.tail xs) (Fin.tail outs) H) else 0) :=
      Finset.sum_congr rfl fun H _ => by rw [plantDrbg_eq_of_notMem a L _ _ H _ hdisj]
    rw [hs2, sum_toPMF_plantDrbg O a L (Fin.tail xs) (Fin.tail outs)
      (fun H => if H (a, xs 0) = (xs 1, outs 0) then f H else 0) (goodTrace_tail hgood),
      ← mul_assoc, ← pow_succ']
    refine congrArg _ (Finset.sum_congr rfl fun H _ => congrArg _ ?_)
    have hiff : (∀ i : Fin (L + 1), H (a, xs i.castSucc) = (xs i.succ, outs i)) ↔
        (∀ i : Fin L, H (a, Fin.tail xs i.castSucc) = (Fin.tail xs i.succ, Fin.tail outs i)) ∧
          H (a, xs 0) = (xs 1, outs 0) :=
      ⟨fun h => ⟨fun i => h i.succ, h 0⟩, fun ⟨ht, h0⟩ i => Fin.cases h0 ht i⟩
    rw [← ite_and]
    exact if_congr hiff.symm rfl rfl

/-- Exact coupling between good planted traces and good real DRBG executions. -/
private theorem avg_good_planted_eq_real [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype Out] [Nonempty Out]
    {P L : ℕ} (O : BitFixingOracle (K × S) (S × Out) P) (a : K)
    (φ : (K × S → S × Out) → (Fin (L + 1) → S) → (Fin L → Out) → ℝ) :
    drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out, ∑ H, (O.toPMF H).toReal *
        (if GoodTrace a O.fixed xs then φ (plantDrbg a L xs outs H) xs outs else 0) =
    (Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
      (if GoodTrace a O.fixed (drbgTrace H a L st₀) then
        φ H (drbgTrace H a L st₀) (saltedDrbg H a L st₀).2 else 0) := by
  classical
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have hO : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  have hcoef : drbgWt S Out L * (Fintype.card (S × Out) : ℝ) ^ L = (Fintype.card S : ℝ)⁻¹ := by
    simp only [drbgWt, Fintype.card_prod, Nat.cast_mul, mul_pow, pow_succ]
    field_simp [hS.ne', hO.ne']
  have hplant (xs : Fin (L + 1) → S) (outs : Fin L → Out) :
      ∑ H, (O.toPMF H).toReal *
        (if GoodTrace a O.fixed xs then φ (plantDrbg a L xs outs H) xs outs else 0) =
      (Fintype.card (S × Out) : ℝ) ^ L * ∑ H, (O.toPMF H).toReal *
        (if GoodTrace a O.fixed xs ∧
            ∀ i : Fin L, H (a, xs i.castSucc) = (xs i.succ, outs i) then
          φ H xs outs else 0) := by
    by_cases hg : GoodTrace a O.fixed xs
    · simp_rw [ite_eq_left hg]
      rw [sum_toPMF_plantDrbg O a L xs outs (fun H => φ H xs outs) hg]
      exact congrArg _ (Finset.sum_congr rfl fun H _ =>
        congrArg _ (if_congr (and_iff_right hg).symm rfl rfl))
    · simp [hg]
  simp_rw [hplant, ← Finset.mul_sum]
  rw [← mul_assoc, hcoef]
  refine congrArg _ ?_
  rw [sum_comm_three]
  have hinner (H : K × S → S × Out) :
      ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out,
        (if GoodTrace a O.fixed xs ∧
            ∀ i : Fin L, H (a, xs i.castSucc) = (xs i.succ, outs i) then
          φ H xs outs else 0) =
      ∑ st₀ : S, if GoodTrace a O.fixed (drbgTrace H a L st₀) then
        φ H (drbgTrace H a L st₀) (saltedDrbg H a L st₀).2 else 0 := by
    have hcol (xs : Fin (L + 1) → S) :
        ∑ outs : Fin L → Out, (if GoodTrace a O.fixed xs ∧
            ∀ i : Fin L, H (a, xs i.castSucc) = (xs i.succ, outs i) then φ H xs outs else 0) =
        if xs = drbgTrace H a L (xs 0) then
          (if GoodTrace a O.fixed xs then φ H xs (saltedDrbg H a L (xs 0)).2 else 0) else 0 := by
      simp_rw [eq_drbgTrace_and_outs_iff H a L xs, ← ite_and]
      rw [Finset.sum_eq_single (saltedDrbg H a L (xs 0)).2]
      · exact if_congr (by simp [and_comm]) rfl rfl
      · exact fun outs _ hne => ite_eq_right fun h => hne h.2.2
      · exact fun h => absurd (Finset.mem_univ _) h
    simp_rw [hcol]
    rw [← Finset.sum_filter (p := fun xs => xs = drbgTrace H a L (xs 0))]
    exact (Finset.sum_bij (fun st₀ _ => drbgTrace H a L st₀)
      (fun st₀ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [drbgTrace_zero]⟩)
      (fun _ _ _ _ h => by simpa only [drbgTrace_zero] using congrFun h 0)
      (fun xs hxs => ⟨xs 0, Finset.mem_univ _, (Finset.mem_filter.mp hxs).2.symm⟩)
      (fun st₀ _ => by simp [drbgTrace_zero])).symm
  simp_rw [← Finset.mul_sum, hinner, Finset.mul_sum]
  exact Finset.sum_comm

/-- Marginalize a uniform tuple over a single coordinate `i`. -/
private theorem sum_uniform_coord_eval [Fintype S] [Nonempty S] {L : ℕ}
    (i : Fin (L + 1)) (g : S → ℝ) :
    ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ * ∑ xs : Fin (L + 1) → S, g (xs i) =
      (Fintype.card S : ℝ)⁻¹ * ∑ s : S, g s := by
  have h := (Probability.PMF.sum_map_mul (PMF.uniformOfFintype (Fin (L + 1) → S))
    (fun xs => xs i) g).symm
  rw [Probability.PMF.uniformOfFintype_pi_map_eval i] at h
  simpa only [Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, ← Finset.mul_sum] using h

/-- Upper bound on the fraction of bad (colliding or fixed-input) state traces of length `L`. -/
private theorem avg_bad_trace_le [Fintype S] [Nonempty S] [DecidableEq K] [DecidableEq S]
    (a : K) (fixed : Finset (K × S)) (L : ℕ) :
    ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ *
      ∑ xs : Fin (L + 1) → S, (if GoodTrace a fixed xs then (0 : ℝ) else 1) ≤
      ((L : ℝ) * (((fixed.filter fun x => x.1 = a).image Prod.snd).card : ℝ) +
        (L : ℝ) * ((L : ℝ) + 1) / 2) / (Fintype.card S : ℝ) := by
  let Fa : Finset S := (fixed.filter fun x => x.1 = a).image Prod.snd
  have hind (xs : Fin (L + 1) → S) : (if GoodTrace a fixed xs then (0 : ℝ) else 1) ≤
      (∑ i : Fin L, if xs i.castSucc ∈ Fa then (1 : ℝ) else 0) +
        (if Function.Injective xs then (0 : ℝ) else 1) := by
    by_cases h1 : Function.Injective xs <;> by_cases h2 : ∀ i : Fin L, (a, xs i.castSucc) ∉ fixed
    · simp [GoodTrace, h1, h2]
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp h2
      simpa [show ¬ GoodTrace a fixed xs from fun h => h.2 i (Classical.not_not.mp hi), h1] using
        (by simp [Fa, Classical.not_not.mp hi] : (1 : ℝ) ≤ if xs i.castSucc ∈ Fa then 1 else 0)
          |>.trans (Finset.single_le_sum (f := fun j : Fin L => if xs j.castSucc ∈ Fa then (1 : ℝ)
            else 0) (fun _ _ => by positivity) (Finset.mem_univ i))
    all_goals simp [GoodTrace, h1]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xs _ => hind xs) (by positivity)).trans
    (by
      rw [Finset.sum_add_distrib, mul_add, add_div]
      refine add_le_add ?_ ?_
      · rw [Finset.sum_comm, Finset.mul_sum]
        simp_rw [sum_uniform_coord_eval _ (fun s => if s ∈ Fa then (1 : ℝ) else 0),
          Fintype.sum_ite_mem_const Fa (1 : ℝ) 0, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        exact le_of_eq (by ring)
      · have hc := Probability.PMF.iid_not_injective_le_of_mass_le (PMF.uniformOfFintype S) (L + 1)
          (bound := (Fintype.card S : ℝ)⁻¹) fun _ => by simp
        rw [Probability.PMF.iid_uniformOfFintype, Probability.PMF.toOuterMeasure_apply_toReal,
          Nat.cast_choose_two] at hc
        simpa [Finset.mul_sum, ite_not] using hc.trans_eq (by push_cast; ring))

/-- Average difference between planted and unplanted runs is at most `L * T / |S|`. -/
private theorem avg_planted_sub_ideal_le [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype Out] [Nonempty Out] {P L T : ℕ}
    (O : BitFixingOracle (K × S) (S × Out) P)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) (a : K) :
    |(drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out, ∑ H, (O.toPMF H).toReal *
          Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)]) -
        (drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out, ∑ H, (O.toPMF H).toReal *
          Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])| ≤
      (L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ) := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  rw [sum_comm_three]
  simp_rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  simp_rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_left_comm (drbgWt S Out L)]
  refine Probability.PMF.sum_mul_le O.toPMF _ _ fun H => (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
      Finset.abs_sum_le_sum_abs _ _)) (by positivity)).trans ?_
  rw [Finset.sum_comm, drbgWt, mul_comm ((Fintype.card S : ℝ) ^ (L + 1))⁻¹, mul_assoc,
    Finset.mul_sum, Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ (((Fintype.card Out : ℝ) ^ L)⁻¹ * ((L : ℝ) * T /
      Fintype.card S)) fun outs _ => mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
    (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      mul_inv_cancel_left₀ (by positivity)])
  rw [← (Fin.snocEquiv fun _ : Fin (L + 1) => S).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ ((Fintype.card S : ℝ)⁻¹ * ((L : ℝ) * T / Fintype.card S))
    fun stL _ => ?_).trans_eq (by rw [Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel_left₀ (by positivity)])
  simp only [Fin.snocEquiv_apply, Fin.snoc_last, pow_succ', mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let bad (ys : Fin L → S) (q : K × S) (_ : S × Out) : Bool := decide (∃ i, q = (a, ys i))
  let logμ := ProbComp.eval ((B (a, stL, outs)).runLog fun x => pure (H x))
  suffices ∑ ys, (PMF.uniformOfFintype (Fin L → S)) ys * (Game.advantage (ProbComp.eval ((B (a,
      stL, outs)).run fun x => pure (plantDrbg a L (Fin.snoc ys stL) outs H x))) (ProbComp.eval
      ((B (a, stL, outs)).run fun x => pure (H x))) : ℝ≥0∞) ≤ ((L * T : ℕ) : ℝ≥0∞) / Fintype.card S
    by simpa only [ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_mul, ENNReal.coe_toReal,
      ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.coe_ne_top),
      ENNReal.toReal_mul, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, ← Finset.mul_sum, Game.coe_advantage,
      Game.coe_succProbability] using ENNReal.toReal_mono (ENNReal.div_ne_top
      (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) this
  refine (Finset.sum_le_sum (g := fun ys => (PMF.uniformOfFintype (Fin L → S)) ys *
      (logμ.map fun z => z.2.any fun p => bad ys p.1 p.2) true) fun ys _ =>
    mul_le_mul_of_nonneg_left (by
      have hc := ((identicalUntilBad_latchHandler (fun x => PMF.pure (H x)) (fun x => PMF.pure
        (plantDrbg a L (Fin.snoc ys stL) outs H x)) (bad ys) fun x _ hx => by rw
          [plantDrbg_eq_of_notMem a L _ outs H x fun i hi => Bool.false_ne_true (hx.symm.trans (by
            simp [bad, show x = (a, ys i) by simpa using hi]))]).closeTo_run (B (a, stL, outs))
        false).map Prod.fst
      rw [runWith_latchHandler_map_fst, runWith_latchHandler_map_fst, interpret_pure_eq_eval_run,
        interpret_pure_eq_eval_run, Game.closeTo_iff_coe_advantage_le, Game.advantage_comm,
        show (fun x => PMF.pure (H x)) = fun x => ProbComp.eval (pure (H x)) from rfl,
        runWith_latchHandler_eq_eval_runLog, PMF.toOuterMeasure_map_apply] at hc
      rwa [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]) zero_le).trans ?_
  rw [show ∑ ys, _ = ((PMF.uniformOfFintype _).bind fun ys => logμ.map fun z =>
      z.2.any fun p => bad ys p.1 p.2) true by rw [PMF.bind_apply, tsum_fintype]]
  refine Probability.PMF.bind_uniformOfFintype_map_true_le logμ _ _ fun z hz =>
    (MeasureTheory.measure_mono fun ys hys => by
      obtain ⟨p, hp, i, hpi⟩ : ∃ p ∈ z.2, ∃ i, p.1 = (a, ys i) := by simpa [bad] using hys
      exact ⟨i, List.mem_filterMap.mpr ⟨p, hp, by simp [hpi]⟩⟩).trans <|
    (Probability.PMF.toOuterMeasure_uniformOfFintype_pi_exists_mem_le fun _ : Fin L =>
      z.2.filterMap fun p => if p.1.1 = a then some p.1.2 else none).trans <|
    ENNReal.div_le_div_right (by simpa [Finset.card_fin] using mul_le_mul_right (Nat.cast_le.mpr
      <| (List.length_filterMap_le ..).trans <| (hB (a, stL, outs)).length_runLog_le _ z hz) _) _

private theorem ite_split_real (p : Prop) [Decidable p] (x : ℝ) :
    x = (if p then x else 0) + (if p then 0 else x) := by
  by_cases hp : p <;> simp [hp]

private theorem ite_zero_one_eq_one_sub (p : Prop) [Decidable p] :
    (if p then (0 : ℝ) else 1) = 1 - if p then (1 : ℝ) else 0 := by
  by_cases hp : p <;> simp [hp]

private theorem real_prob_bad_eq_planted [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype Out] [Nonempty Out]
    {P L : ℕ} (O : BitFixingOracle (K × S) (S × Out) P) (a : K) :
    (Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
      (if GoodTrace a O.fixed (drbgTrace H a L st₀) then (0 : ℝ) else 1) =
    drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ _outs : Fin L → Out, ∑ H,
      (O.toPMF H).toReal * (if GoodTrace a O.fixed xs then (0 : ℝ) else 1) := by
  classical
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have hO : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  have hsub := avg_good_planted_eq_real O a (L := L) (fun _ _ _ => (1 : ℝ))
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow] at hsub
  simp_rw [ite_zero_one_eq_one_sub, mul_sub, mul_one, Finset.sum_sub_distrib,
    Probability.PMF.sum_toReal, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_sub]
  rw [show (Fintype.card S : ℝ)⁻¹ * (Fintype.card S * 1) = 1 by field_simp [hS.ne'],
    show drbgWt S Out L * ((Fintype.card S : ℝ) ^ (L + 1) * ((Fintype.card Out : ℝ) ^ L * 1)) = 1
      by rw [drbgWt]; field_simp [hS.ne', hO.ne']]
  linarith

private theorem split_good_bad_real [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype Out] [Nonempty Out] {P L : ℕ}
    (O : BitFixingOracle (K × S) (S × Out) P)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) (a : K) :
    (Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
      Pr[(B (a, saltedDrbg H a L st₀)).run fun x => pure (H x)] =
    (Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
      (if GoodTrace a O.fixed (drbgTrace H a L st₀) then
        Pr[(B (a, drbgTrace H a L st₀ (Fin.last L), (saltedDrbg H a L st₀).2)).run
          fun x => pure (H x)] else 0) +
    (Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
      (if GoodTrace a O.fixed (drbgTrace H a L st₀) then 0 else
        Pr[(B (a, saltedDrbg H a L st₀)).run fun x => pure (H x)]) := by
  classical
  simp_rw [drbgTrace_last, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun st₀ _ => Finset.sum_congr rfl fun H _ => ?_)
  by_cases hg : GoodTrace a O.fixed (drbgTrace H a L st₀)
  · rw [ite_eq_left hg, ite_eq_left hg, mul_zero, add_zero]
  · rw [ite_eq_right hg, ite_eq_right hg, mul_zero, zero_add]

/-- Per-salt distance between real DRBG execution and planted execution. -/
private theorem bfrom_saltedDrbg_real_planted_le [Fintype K] [DecidableEq K] [Fintype S]
    [Nonempty S] [DecidableEq S] [Fintype Out] [Nonempty Out]
    {P L : ℕ} (O : BitFixingOracle (K × S) (S × Out) P)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) (a : K) :
    |((Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
        Pr[(B (a, saltedDrbg H a L st₀)).run fun x => pure (H x)]) -
      (drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out, ∑ H, (O.toPMF H).toReal *
        Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)])| ≤
      ((L : ℝ) * (((O.fixed.filter fun x => x.1 = a).image Prod.snd).card : ℝ) +
        (L : ℝ) * ((L : ℝ) + 1) / 2) / (Fintype.card S : ℝ) := by
  classical
  let badR : ℝ := (Fintype.card S : ℝ)⁻¹ * ∑ st₀, ∑ H, (O.toPMF H).toReal * if GoodTrace a O.fixed
    (drbgTrace H a L st₀) then 0 else Pr[(B (a, saltedDrbg H a L st₀)).run fun x => pure (H x)]
  let badP : ℝ := drbgWt S Out L * ∑ xs, ∑ outs, ∑ H, (O.toPMF H).toReal * if GoodTrace a O.fixed xs
    then 0 else Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)]
  let pBad : ℝ := drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ _outs : Fin L → Out, ∑ H,
    (O.toPMF H).toReal * if GoodTrace a O.fixed xs then (0 : ℝ) else 1
  have hP : drbgWt S Out L * ∑ xs, ∑ outs, ∑ H, (O.toPMF H).toReal * Pr[(B (a, xs (Fin.last L),
      outs)).run fun x => pure (plantDrbg a L xs outs H x)] = drbgWt S Out L * ∑ xs, ∑ outs, ∑ H,
      (O.toPMF H).toReal * (if GoodTrace a O.fixed xs then Pr[(B (a, xs (Fin.last L), outs)).run
        fun x => pure (plantDrbg a L xs outs H x)] else 0) + badP := by
    simp only [badP, ← mul_add, ← Finset.sum_add_distrib, ← ite_split_real]
  have ⟨hR, hPb⟩ : badR ≤ pBad ∧ badP ≤ pBad := by
    refine ⟨le_trans ?_ (real_prob_bad_eq_planted O a).le, ?_⟩
    all_goals dsimp only [badR, badP, pBad]
    all_goals gcongr
    all_goals split_ifs <;> simp [Probability.PMF.toReal_apply_le_one]
  have hp : pBad = ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ * ∑ xs : Fin (L + 1) → S,
      (if GoodTrace a O.fixed xs then (0 : ℝ) else 1) := by
    simp only [pBad, drbgWt, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, ← Finset.mul_sum]
    rw [mul_assoc, inv_mul_cancel_left₀ (by positivity)]
  have hgood := avg_good_planted_eq_real O a fun H xs outs =>
    Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)]
  rw [split_good_bad_real O B a, hP, show _ - _ = badR - badP by linarith]
  exact (abs_le.mpr ⟨by linarith [show 0 ≤ badR by positivity],
    by linarith [show 0 ≤ badP by positivity]⟩).trans (hp ▸ avg_bad_trace_le a O.fixed L)

/-- Per-salt `BF-ROM` distinguishing bound for `saltedDrbg`. -/
public theorem bfrom_saltedDrbg_salt_le [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype Out] [Nonempty Out]
    {P L T : ℕ} (O : BitFixingOracle (K × S) (S × Out) P)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) (a : K) :
    |((Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
        Pr[(B (a, saltedDrbg H a L st₀)).run fun x => pure (H x)]) -
      (drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out, ∑ H, (O.toPMF H).toReal *
        Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])| ≤
      ((L : ℝ) * (((O.fixed.filter fun x => x.1 = a).image Prod.snd).card : ℝ) +
        (L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) := by
  have h1 := bfrom_saltedDrbg_real_planted_le O B a
  have h2 := avg_planted_sub_ideal_le O B hB a
  have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [sub_add_sub_cancel] at htri
  simpa only [add_div] using htri

/-- Express the real `BF-ROM` DRBG game winning probability as a per-salt average. -/
public theorem bfrom_real_eq_avg [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Out] [Nonempty Out]
    {P L : ℕ} (O : BitFixingOracle (K × S) (S × Out) P)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    (Game.succProbability (bfromGame O (saltedDrbgRealExp L) B) : ℝ) =
      (Fintype.card K : ℝ)⁻¹ * ∑ a : K, (Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S,
        ∑ H, (O.toPMF H).toReal * Pr[(B (a, saltedDrbg H a L st₀)).run fun x => pure (H x)] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [saltedDrbgRealExp, run_bind, run_sample, run_saltedDrbgM, pure_bind,
    ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- Express the ideal `BF-ROM` DRBG game winning probability as a per-salt trace average. -/
public theorem bfrom_ideal_eq_avg [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Out] [Nonempty Out]
    {P L : ℕ} (O : BitFixingOracle (K × S) (S × Out) P)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    (Game.succProbability (bfromGame O (saltedDrbgIdealExp L) B) : ℝ) =
      (Fintype.card K : ℝ)⁻¹ * ∑ a : K, drbgWt S Out L * ∑ xs : Fin (L + 1) → S,
        ∑ outs : Fin L → Out, ∑ H, (O.toPMF H).toReal *
          Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [saltedDrbgIdealExp, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hstep (outs : Fin L → Out) (H : K × S → S × Out) :
      (Fintype.card K : ℝ)⁻¹ * (((Fintype.card Out : ℝ) ^ L)⁻¹ *
        ((O.toPMF H).toReal * ((Fintype.card S : ℝ)⁻¹ *
          ∑ stL : S, Pr[(B (a, stL, outs)).run fun x => pure (H x)]))) =
      ∑ xs : Fin (L + 1) → S, (Fintype.card K : ℝ)⁻¹ * (drbgWt S Out L *
        ((O.toPMF H).toReal * Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])) := by
    rw [← sum_uniform_coord_eval (Fin.last L)
      (fun stL => Pr[(B (a, stL, outs)).run fun x => pure (H x)])]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_comm]
  trans ∑ H, ∑ outs : Fin L → Out, (Fintype.card K : ℝ)⁻¹ * (((Fintype.card Out : ℝ) ^ L)⁻¹ *
      ((O.toPMF H).toReal * ((Fintype.card S : ℝ)⁻¹ *
        ∑ stL : S, Pr[(B (a, stL, outs)).run fun x => pure (H x)])))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun outs _ => by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  · simp_rw [hstep]
    exact Finset.sum_comm.trans
      ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm)

end Cslib.Crypto.AIROM
