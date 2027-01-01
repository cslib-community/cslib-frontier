/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDRBG.Defs
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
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

/-- Sequence of `L + 1` DRBG states `(st_0, ..., st_L)` generated under oracle `H` and salt `a`. -/
@[expose] public def drbgTrace (H : K × S → S × Out) (a : K) : (L : ℕ) → S → Fin (L + 1) → S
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
@[expose] public def plantDrbg [DecidableEq K] [DecidableEq S] (a : K) :
    (L : ℕ) → (Fin (L + 1) → S) → (Fin L → Out) →
    (K × S → S × Out) → (K × S → S × Out)
  | 0, _, _, H => H
  | L + 1, xs, outs, H =>
    Function.update (plantDrbg a L (Fin.tail xs) (Fin.tail outs) H) (a, xs 0) (xs 1, outs 0)

/-- State trace `xs` is injective and none of its input slots `(a, xs i)` lies in `fixed`. -/
public abbrev GoodTrace (a : K) (fixed : Finset (K × S)) {L : ℕ}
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

private theorem sum_toPMF_update_eq {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R]
    {P : ℕ} (O : BitFixingOracle D R P) {x : D} (hx : x ∉ O.fixed) (y : R) (g : (D → R) → ℝ) :
    ∑ H : D → R, (O.toPMF H).toReal * g (Function.update H x y) =
      (Fintype.card R : ℝ) * ∑ H : D → R, (O.toPMF H).toReal * (if H x = y then g H else 0) := by
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hbind := congrArg (fun μ : PMF (D → R) =>
      ∑ H : D → R, (μ H).toReal * (if H x = y then g H else 0))
    (O.toPMF_bind_update_uniform hx)
  have hinner (H' : D → R) :
      ∑ H : D → R, (O.toPMF H').toReal *
        ((∑ r : R, if H = Function.update H' x r then (Fintype.card R : ℝ≥0∞)⁻¹ else 0).toReal) *
        (if H x = y then g H else 0) =
      (Fintype.card R : ℝ)⁻¹ * ((O.toPMF H').toReal * g (Function.update H' x y)) := by
    rw [Finset.sum_eq_single (Function.update H' x y)]
    · rw [Finset.sum_eq_single y]
      · simp [Function.update_self]
        ring
      · intro r _ hr
        have hne : Function.update H' x y ≠ Function.update H' x r := fun h =>
          hr (by simpa [Function.update_self] using (congrFun h x).symm)
        simp [hne]
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro H _ hH
      by_cases hHx : H x = y
      · rw [Finset.sum_eq_zero fun r _ => by
            split_ifs with heq
            · exact absurd ((by simpa [heq, Function.update_self] using hHx) ▸ heq) hH
            · rfl]
        simp
      · simp [hHx]
    · exact fun h => absurd (Finset.mem_univ _) h
  simp_rw [Probability.PMF.bind_apply_toReal, Finset.sum_mul, PMF.map_apply, tsum_fintype,
    PMF.uniformOfFintype_apply] at hbind
  rw [Finset.sum_comm] at hbind
  simp_rw [hinner, ← Finset.mul_sum] at hbind
  rw [← hbind, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]

/-- Exact sub-distribution identity for planting a good trace of length `L`. -/
public theorem sum_toPMF_plantDrbg [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S]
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
    rw [hs1, sum_toPMF_update_eq O h0_fx (xs 1, outs 0)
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
public theorem avg_good_planted_eq_real [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S]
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
  rw [Finset.sum_comm, show (∑ outs, ∑ xs, ∑ H, (O.toPMF H).toReal *
      (if GoodTrace a O.fixed xs ∧ ∀ i : Fin L, H (a, xs i.castSucc) = (xs i.succ, outs i)
        then φ H xs outs else 0)) = _ from
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))]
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

private theorem sum_uniform_map {α β : Type} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β]
    (f : α → β) (hf : (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β) (g : β → ℝ) :
    (Fintype.card α : ℝ)⁻¹ * ∑ a : α, g (f a) = (Fintype.card β : ℝ)⁻¹ * ∑ b : β, g b := by
  classical
  have h := congrArg (fun μ : PMF β => ∑ b : β, (μ b).toReal * g b) hf
  have hpull (b : β) : (((PMF.uniformOfFintype α).map f) b).toReal * g b =
      ∑ a : α, if b = f a then (Fintype.card α : ℝ)⁻¹ * g (f a) else 0 := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp), Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by
      by_cases hab : b = f a
      · subst hab
        simp
      · simp [hab]
  simp_rw [hpull, Probability.PMF.uniformOfFintype_apply_toReal] at h
  rw [Finset.sum_comm] at h
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum] using h

/-- Marginalize a uniform tuple over a single coordinate `i`. -/
public theorem sum_uniform_coord_eval [Fintype S] [Nonempty S] {L : ℕ}
    (i : Fin (L + 1)) (g : S → ℝ) :
    ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ * ∑ xs : Fin (L + 1) → S, g (xs i) =
      (Fintype.card S : ℝ)⁻¹ * ∑ s : S, g s := by
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
    sum_uniform_map (fun xs : Fin (L + 1) → S => xs i)
      (Probability.PMF.uniformOfFintype_pi_map_eval i) g

private theorem sum_uniform_pair_eval [Fintype S] [Nonempty S] {L : ℕ}
    {i j : Fin (L + 1)} (hij : i ≠ j) (g : S → S → ℝ) :
    ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ * ∑ xs : Fin (L + 1) → S, g (xs i) (xs j) =
      ((Fintype.card S : ℝ) ^ 2)⁻¹ * ∑ s₁ : S, ∑ s₂ : S, g s₁ s₂ := by
  let e : Fin 2 ↪ Fin (L + 1) :=
    ⟨fun k => if k = 0 then i else j, fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp_all [hij.symm]⟩
  have h := sum_uniform_map (fun xs : Fin (L + 1) → S => fun k => xs (e k))
    (Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := S) e) (fun v => g (v 0) (v 1))
  have he0 : e 0 = i := rfl
  have he1 : e 1 = j := rfl
  simp only [he0, he1, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
  rw [h, ← Fintype.sum_prod_type']
  exact congrArg _ (Fintype.sum_equiv (finTwoArrowEquiv S) _ _ fun _ => rfl)

private theorem card_lt_pairs (n : ℕ) :
    ((Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2).card : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have h1 : (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2).card =
      ∑ j : Fin (n + 1), j.val := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter, ← Finset.card_range j.val]
    exact Finset.card_bij (fun i _ => i.val)
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) j.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
  have h2 : (∑ j : Fin (n + 1), j.val) * 2 = n * (n + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id_mul_two]
    simp [Nat.mul_comm]
  have hr : ((Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2).card : ℝ) * 2 =
      (n : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast h1 ▸ h2
  linarith

private theorem badTrace_indicator_le [DecidableEq K] [DecidableEq S]
    (a : K) (fixed : Finset (K × S)) {L : ℕ} (xs : Fin (L + 1) → S) :
    (if GoodTrace a fixed xs then (0 : ℝ) else 1) ≤
      (∑ i : Fin L,
        if xs i.castSucc ∈ (fixed.filter fun x => x.1 = a).image Prod.snd then (1 : ℝ) else 0) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => p.1 < p.2),
        if xs p.1 = xs p.2 then (1 : ℝ) else 0 := by
  let Fa : Finset S := (fixed.filter fun x => x.1 = a).image Prod.snd
  let pairs := Finset.univ.filter fun p : Fin (L + 1) × Fin (L + 1) => p.1 < p.2
  have hnn1 : 0 ≤ ∑ i : Fin L, if xs i.castSucc ∈ Fa then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hnn2 : 0 ≤ ∑ p ∈ pairs, if xs p.1 = xs p.2 then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases hg : GoodTrace a fixed xs
  · rw [ite_eq_left hg]
    exact add_nonneg hnn1 hnn2
  rw [ite_eq_right hg]
  by_cases hinj : Function.Injective xs
  · simp only [GoodTrace, hinj, true_and, not_forall, not_not] at hg
    obtain ⟨i, hi⟩ := hg
    have hm : xs i.castSucc ∈ Fa :=
      Finset.mem_image.mpr ⟨(a, xs i.castSucc), Finset.mem_filter.mpr ⟨hi, rfl⟩, rfl⟩
    have hs := Finset.single_le_sum
      (f := fun j : Fin L => if xs j.castSucc ∈ Fa then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    rw [ite_eq_left hm] at hs
    exact le_add_of_le_of_nonneg hs hnn2
  simp only [Function.Injective, not_forall] at hinj
  obtain ⟨i, j, hij, hne⟩ := hinj
  obtain ⟨p, hp, hpeq⟩ : ∃ p ∈ pairs, xs p.1 = xs p.2 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hij⟩
    · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hij.symm⟩
  have hs := Finset.single_le_sum
    (f := fun q : Fin (L + 1) × Fin (L + 1) => if xs q.1 = xs q.2 then (1 : ℝ) else 0)
    (fun _ _ => by split_ifs <;> norm_num) hp
  rw [ite_eq_left hpeq] at hs
  exact le_add_of_nonneg_of_le hnn1 hs

/-- Upper bound on the fraction of bad (colliding or fixed-input) state traces of length `L`. -/
public theorem avg_bad_trace_le [Fintype S] [Nonempty S] [DecidableEq K] [DecidableEq S]
    (a : K) (fixed : Finset (K × S)) (L : ℕ) :
    ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ *
      ∑ xs : Fin (L + 1) → S, (if GoodTrace a fixed xs then (0 : ℝ) else 1) ≤
      ((L : ℝ) * (((fixed.filter fun x => x.1 = a).image Prod.snd).card : ℝ) +
        (L : ℝ) * ((L : ℝ) + 1) / 2) / (Fintype.card S : ℝ) := by
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  let Fa : Finset S := (fixed.filter fun x => x.1 = a).image Prod.snd
  let pairs := Finset.univ.filter fun p : Fin (L + 1) × Fin (L + 1) => p.1 < p.2
  have h1 : ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ *
      ∑ xs : Fin (L + 1) → S, ∑ i : Fin L, (if xs i.castSucc ∈ Fa then (1 : ℝ) else 0) =
      (L : ℝ) * (Fa.card : ℝ) / (Fintype.card S : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have ht (i : Fin L) : ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ *
        ∑ xs : Fin (L + 1) → S, (if xs i.castSucc ∈ Fa then (1 : ℝ) else 0) =
        (Fa.card : ℝ) / (Fintype.card S : ℝ) := by
      rw [sum_uniform_coord_eval i.castSucc (fun s => if s ∈ Fa then (1 : ℝ) else 0),
        Fintype.sum_ite_mem_const Fa (1 : ℝ) 0]
      ring
    simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2 : ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ *
      ∑ xs : Fin (L + 1) → S, ∑ p ∈ pairs, (if xs p.1 = xs p.2 then (1 : ℝ) else 0) =
      ((L : ℝ) * ((L : ℝ) + 1) / 2) / (Fintype.card S : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have ht (p : Fin (L + 1) × Fin (L + 1)) (hp : p ∈ pairs) :
        ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ *
          ∑ xs : Fin (L + 1) → S, (if xs p.1 = xs p.2 then (1 : ℝ) else 0) =
        (Fintype.card S : ℝ)⁻¹ := by
      rw [sum_uniform_pair_eval (ne_of_lt (Finset.mem_filter.mp hp).2)
        (fun s₁ s₂ => if s₁ = s₂ then (1 : ℝ) else 0)]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [hS.ne']
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, card_lt_pairs]
    ring
  exact (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun xs _ => badTrace_indicator_le a fixed xs) (by positivity)).trans_eq
    (by rw [Finset.sum_add_distrib, mul_add, h1, h2, add_div])

/-- Probability that `p` queries any slot in `bad` under deterministic oracle `H`. -/
public noncomputable def evalHit [DecidableEq K] [DecidableEq S]
    (H : K × S → S × Out) (bad : Finset (K × S)) (s : Bool)
    (p : ProbOracleComp (fun _ : K × S => S × Out) Bool) : ProbComp Bool :=
  (ProbOracleComp.runState p (fun q st => pure (H q, st || decide (q ∈ bad)))).run s >>=
    fun vh => pure vh.2

private theorem evalHit_query_inr [DecidableEq K] [DecidableEq S]
    (H : K × S → S × Out) (bad : Finset (K × S)) (s : Bool)
    (q : K × S) (cont : S × Out → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    evalHit H bad s (OracleComp.query (Sum.inr q) >>= cont) =
      evalHit H bad (s || decide (q ∈ bad)) (cont (H q)) := by
  change evalHit H bad s (ProbOracleComp.query q >>= cont) = _
  rw [evalHit, runState_bind, runState_query, evalHit]
  rfl

private theorem prob_evalHit_inl [DecidableEq K] [DecidableEq S]
    (H : K × S → S × Out) (bad : Finset (K × S)) (s : Bool) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    Pr[evalHit H bad s (OracleComp.query (Sum.inl m) >>= cont)] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[evalHit H bad s (cont c)] := by
  have heq : evalHit H bad s (OracleComp.query (Sum.inl m) >>= cont) =
      ProbComp.unifFin m >>= fun c => evalHit H bad s (cont c) := by
    simp only [evalHit, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
  rw [← Finset.mul_sum]

private theorem prob_evalHit_true [DecidableEq K] [DecidableEq S]
    (H : K × S → S × Out) (bad : Finset (K × S))
    (p : ProbOracleComp (fun _ : K × S => S × Out) Bool) : Pr[evalHit H bad true p] = 1 := by
  induction p using OracleComp.induction with
  | pure _ => simp [evalHit, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[evalHit H bad true (OracleComp.query (Sum.inl m) >>= cont)] = 1
      rw [prob_evalHit_inl]
      simp_rw [ih]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by positivity)
    | inr q =>
      change Pr[evalHit H bad true (OracleComp.query (Sum.inr q) >>= cont)] = 1
      rw [evalHit_query_inr, Bool.true_or]
      exact ih (H q)

private theorem abs_prob_sub_le_one (p q : ProbComp Bool) : |Pr[p] - Pr[q]| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := ProbComp.eval p true),
      Probability.PMF.toReal_apply_le_one (ProbComp.eval q) true],
    by linarith [ENNReal.toReal_nonneg (a := ProbComp.eval q true),
      Probability.PMF.toReal_apply_le_one (ProbComp.eval p) true]⟩

/-- Difference between runs on oracles agreeing outside `bad` is bounded by hitting `bad`. -/
public theorem abs_prob_run_sub_le_evalHit [DecidableEq K] [DecidableEq S]
    (H H' : K × S → S × Out) (bad : Finset (K × S))
    (hag : ∀ q, q ∉ bad → H' q = H q) (p : ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    |Pr[ProbOracleComp.run p fun q => pure (H' q)] -
      Pr[ProbOracleComp.run p fun q => pure (H q)]| ≤ Pr[evalHit H bad false p] := by
  induction p using OracleComp.induction with
  | pure _ => simp [evalHit, runState_pure]
  | query_bind q cont ih =>
    change |Pr[ProbOracleComp.run (OracleComp.query q >>= cont) _] -
      Pr[ProbOracleComp.run (OracleComp.query q >>= cont) _]| ≤
      Pr[evalHit H bad false (OracleComp.query q >>= cont)]
    cases q with
    | inl m =>
      rw [prob_run_query_inl, prob_run_query_inl, prob_evalHit_inl, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ih c))
        (by positivity)
    | inr q =>
      rw [prob_run_query_inr, prob_run_query_inr, evalHit_query_inr, Bool.false_or]
      by_cases hq : q ∈ bad
      · rw [decide_eq_true hq, prob_evalHit_true]
        exact abs_prob_sub_le_one _ _
      · rw [decide_eq_false hq, hag q hq]
        exact ih (H q)

/-- Union bound reducing hitting `bad` to hitting singleton slots. -/
public theorem prob_evalHit_le_sum_singleton [DecidableEq K] [DecidableEq S]
    (H : K × S → S × Out) (bad : Finset (K × S))
    (p : ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    Pr[evalHit H bad false p] ≤ ∑ q ∈ bad, Pr[evalHit H {q} false p] := by
  induction p using OracleComp.induction with
  | pure _ => simp [evalHit, runState_pure]
  | query_bind q₀ cont ih =>
    change Pr[evalHit H bad false (OracleComp.query q₀ >>= cont)] ≤
      ∑ q ∈ bad, Pr[evalHit H {q} false (OracleComp.query q₀ >>= cont)]
    cases q₀ with
    | inl m =>
      rw [prob_evalHit_inl H bad false m cont, show ∑ q ∈ bad, _ =
        ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), ∑ q ∈ bad, Pr[evalHit H {q} false (cont c)] by
          simp_rw [prob_evalHit_inl H _ false m cont]
          rw [← Finset.mul_sum, Finset.sum_comm]]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)
    | inr q₀ =>
      rw [evalHit_query_inr, Bool.false_or]
      by_cases hq : q₀ ∈ bad
      · rw [decide_eq_true hq, prob_evalHit_true]
        have hterm : Pr[evalHit H {q₀} false (OracleComp.query (Sum.inr q₀) >>= cont)] = 1 := by
          rw [evalHit_query_inr, Bool.false_or, decide_eq_true (Finset.mem_singleton_self q₀),
            prob_evalHit_true]
        linarith [Finset.single_le_sum
          (f := fun q => Pr[evalHit H {q} false (OracleComp.query (Sum.inr q₀) >>= cont)])
          (fun _ _ => ENNReal.toReal_nonneg) hq]
      · rw [decide_eq_false hq]
        refine (ih (H q₀)).trans_eq (Finset.sum_congr rfl fun q hq' => ?_)
        rw [evalHit_query_inr, Bool.false_or,
          decide_eq_false (by rw [Finset.mem_singleton]; exact fun h => hq (h ▸ hq'))]

/-- Sum of singleton hitting probabilities along slice `a` is bounded by query budget `n`. -/
public theorem sum_prob_evalHit_singleton_le [Fintype S] [DecidableEq K] [DecidableEq S]
    (H : K × S → S × Out) (a : K)
    {p : ProbOracleComp (fun _ : K × S => S × Out) Bool} {n : ℕ} (hp : p.IsQueryBounded n) :
    ∑ s : S, Pr[evalHit H {(a, s)} false p] ≤ (n : ℝ) := by
  induction hp with
  | pure b m =>
    have h0 (s : S) : Pr[evalHit H {(a, s)} false (pure b)] = 0 := by
      simp [evalHit, runState_pure]
    simp_rw [h0, Finset.sum_const_zero]
    exact Nat.cast_nonneg m
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      calc ∑ s : S, Pr[evalHit H {(a, s)} false (PFunctor.FreeM.liftBind (Sum.inl d) cont)]
          = ∑ s : S, ((d + 1 : ℕ) : ℝ)⁻¹ *
              ∑ c : Fin (d + 1), Pr[evalHit H {(a, s)} false (cont c)] :=
            Finset.sum_congr rfl fun s _ => prob_evalHit_inl H {(a, s)} false d cont
        _ = ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c, ∑ s : S, Pr[evalHit H {(a, s)} false (cont c)] := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ _c : Fin (d + 1), (m : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)
        _ = (m : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      simp only [Sum.elim_inr]
      have hrew (s : S) :
          Pr[evalHit H {(a, s)} false (OracleComp.query (Sum.inr q) >>= cont)] =
            if q = (a, s) then 1 else Pr[evalHit H {(a, s)} false (cont (H q))] := by
        rw [evalHit_query_inr, Bool.false_or]
        by_cases h : q = (a, s)
        · rw [decide_eq_true (Finset.mem_singleton.mpr h), ite_eq_left h, prob_evalHit_true]
        · rw [decide_eq_false (by rwa [Finset.mem_singleton]), ite_eq_right h]
      rw [Finset.sum_congr rfl fun s _ => hrew s, Nat.cast_add, Nat.cast_one]
      by_cases ha : q.1 = a
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q.2),
          ite_eq_left (Prod.ext ha rfl : q = (a, q.2))]
        have hrest : ∑ s ∈ Finset.univ.erase q.2,
            (if q = (a, s) then (1 : ℝ) else Pr[evalHit H {(a, s)} false (cont (H q))]) ≤ m := by
          calc _ = ∑ s ∈ Finset.univ.erase q.2, Pr[evalHit H {(a, s)} false (cont (H q))] :=
                Finset.sum_congr rfl fun s hs => ite_eq_right fun h =>
                  Finset.ne_of_mem_erase hs (congrArg Prod.snd h).symm
            _ ≤ ∑ s : S, Pr[evalHit H {(a, s)} false (cont (H q))] :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
            _ ≤ m := ih (H q)
        linarith
      · rw [Finset.sum_congr rfl fun s _ => ite_eq_right (show q ≠ (a, s) from fun h =>
            ha (congrArg Prod.fst h))]
        linarith [ih (H q)]

/-- Average difference between planted and unplanted runs is at most `L * T / |S|`. -/
public theorem avg_planted_sub_ideal_le [Fintype S] [Nonempty S] [DecidableEq K] [DecidableEq S]
    [Fintype Out] [Nonempty Out]
    {L T : ℕ} (H : K × S → S × Out) (a : K)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    drbgWt S Out L * |∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out,
        (Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
          Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])| ≤
      (L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ) := by
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have hO : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  have hpt (xs : Fin (L + 1) → S) (outs : Fin L → Out) :
      |Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
        Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)]| ≤
      ∑ i : Fin L, Pr[evalHit H {(a, xs i.castSucc)} false (B (a, xs (Fin.last L), outs))] := by
    let bad := Finset.univ.image fun i : Fin L => (a, xs i.castSucc)
    have hag : ∀ q, q ∉ bad → plantDrbg a L xs outs H q = H q := fun q hq =>
      plantDrbg_eq_of_notMem a L xs outs H q fun i hi =>
        hq (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
    exact (abs_prob_run_sub_le_evalHit H _ bad hag _).trans <|
      (prob_evalHit_le_sum_singleton H bad _).trans <|
        Finset.sum_image_le_of_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hhit (outs : Fin L → Out) :
      ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ * ∑ xs : Fin (L + 1) → S, ∑ i : Fin L,
        Pr[evalHit H {(a, xs i.castSucc)} false (B (a, xs (Fin.last L), outs))] ≤
      (L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc])
    rw [sum_uniform_pair_eval (Fin.castSucc_lt_last i).ne
      (fun s stL => Pr[evalHit H {(a, s)} false (B (a, stL, outs))]), Finset.sum_comm]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun stL _ =>
      sum_prob_evalHit_singleton_le H a (hB (a, stL, outs))) (by positivity)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hS.ne'])
  calc drbgWt S Out L * |∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out,
          (Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
            Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])|
      ≤ drbgWt S Out L * ∑ xs, ∑ outs,
          |Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
            Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)]| :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) (by positivity)
    _ ≤ ((Fintype.card Out : ℝ) ^ L)⁻¹ * ∑ outs : Fin L → Out,
          (((Fintype.card S : ℝ) ^ (L + 1))⁻¹ * ∑ xs : Fin (L + 1) → S, ∑ i : Fin L,
            Pr[evalHit H {(a, xs i.castSucc)} false (B (a, xs (Fin.last L), outs))]) := by
        rw [drbgWt, mul_comm ((Fintype.card S : ℝ) ^ (L + 1))⁻¹, mul_assoc, Finset.sum_comm,
          Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun outs _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xs _ => hpt xs outs) (by positivity))
          (by positivity)
    _ ≤ ((Fintype.card Out : ℝ) ^ L)⁻¹ *
          ∑ _outs : Fin L → Out, (L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun outs _ => hhit outs) (by positivity)
    _ = (L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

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
  have hR : (Fintype.card S : ℝ)⁻¹ * ((Fintype.card S : ℝ) * 1) = 1 := by field_simp [hS.ne']
  have hP : drbgWt S Out L * ((Fintype.card S : ℝ) ^ (L + 1) * ((Fintype.card Out : ℝ) ^ L * 1)) =
      1 := by
    rw [drbgWt]
    field_simp [hS.ne', hO.ne']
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
public theorem bfrom_saltedDrbg_real_planted_le [Fintype K] [DecidableEq K] [Fintype S]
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
  let realV (H : K × S → S × Out) (xs : Fin (L + 1) → S) (outs : Fin L → Out) : ℝ :=
    Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)]
  let badR : ℝ := (Fintype.card S : ℝ)⁻¹ * ∑ st₀, ∑ H, (O.toPMF H).toReal *
    (if GoodTrace a O.fixed (drbgTrace H a L st₀) then 0 else
      Pr[(B (a, saltedDrbg H a L st₀)).run fun x => pure (H x)])
  let badP : ℝ := drbgWt S Out L * ∑ xs, ∑ outs, ∑ H, (O.toPMF H).toReal *
    (if GoodTrace a O.fixed xs then 0 else
      Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)])
  let pBad : ℝ := drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ _outs : Fin L → Out,
    ∑ H, (O.toPMF H).toReal * (if GoodTrace a O.fixed xs then (0 : ℝ) else 1)
  have hgoodEq := avg_good_planted_eq_real O a realV
  have hP : drbgWt S Out L * ∑ xs, ∑ outs, ∑ H, (O.toPMF H).toReal *
        Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] =
      drbgWt S Out L * ∑ xs, ∑ outs, ∑ H, (O.toPMF H).toReal *
        (if GoodTrace a O.fixed xs then realV (plantDrbg a L xs outs H) xs outs else 0) +
      badP := by
    simp only [badP, realV, ← mul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun outs _ =>
      Finset.sum_congr rfl fun H _ => congrArg ((O.toPMF H).toReal * ·) (by
        by_cases hg : GoodTrace a O.fixed xs
        · rw [ite_eq_left hg, ite_eq_left hg, add_zero]
        · rw [ite_eq_right hg, ite_eq_right hg, zero_add]))
  have hR := split_good_bad_real O B a
  have hbadR_nn : 0 ≤ badR := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))
  have hbadP_nn : 0 ≤ badP := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))
  have hbad_pt (p : Prop) [Decidable p] (v : ProbComp Bool) :
      (if p then (0 : ℝ) else Pr[v]) ≤ if p then 0 else 1 := by
    split_ifs
    · exact le_rfl
    · exact Probability.PMF.toReal_apply_le_one _ _
  have hbadR_le : badR ≤ pBad := by
    rw [show pBad = _ from (real_prob_bad_eq_planted O a).symm]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left (hbad_pt _ _) ENNReal.toReal_nonneg) (by positivity)
  have hbadP_le : badP ≤ pBad := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left (hbad_pt _ _) ENNReal.toReal_nonneg) (by positivity)
  have hpBad_eq : pBad = ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ *
      ∑ xs : Fin (L + 1) → S, (if GoodTrace a O.fixed xs then (0 : ℝ) else 1) := by
    simp only [pBad, drbgWt, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, ← Finset.mul_sum]
    field_simp [(by exact_mod_cast Fintype.card_pos (α := Out) : (0 : ℝ) < Fintype.card Out).ne']
  rw [hR, hP, show _ - _ = badR - badP by linarith]
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (hpBad_eq ▸ avg_bad_trace_le a O.fixed L)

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
  let realAvg : ℝ := (Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
    Pr[(B (a, saltedDrbg H a L st₀)).run fun x => pure (H x)]
  let plantedAvg : ℝ := drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out,
    ∑ H, (O.toPMF H).toReal *
      Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)]
  let idealAvg : ℝ := drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out,
    ∑ H, (O.toPMF H).toReal *
      Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)]
  have h1 := bfrom_saltedDrbg_real_planted_le O B a
  have h2 : |plantedAvg - idealAvg| ≤ (L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ) := by
    have hrew : plantedAvg - idealAvg = drbgWt S Out L * ∑ H, (O.toPMF H).toReal *
        ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out,
        (Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
          Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)]) := by
      simp only [plantedAvg, idealAvg, ← mul_sub, ← Finset.sum_sub_distrib]
      refine congrArg _ ?_
      rw [Finset.sum_comm, show (∑ outs, ∑ xs, ∑ H, (O.toPMF H).toReal *
          (Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
            Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])) = _ from
        (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
          (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))]
      exact Finset.sum_congr rfl fun _ _ => by simp_rw [← Finset.mul_sum]
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
    calc drbgWt S Out L * |∑ H, (O.toPMF H).toReal * ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out,
            (Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
              Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])|
        ≤ ∑ H, (O.toPMF H).toReal * (drbgWt S Out L * |∑ xs, ∑ outs,
            (Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
              Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])|) :=
          (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq (by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              ring)
      _ ≤ ∑ H, (O.toPMF H).toReal * ((L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ)) :=
          Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
            (avg_planted_sub_ideal_le H a B hB) ENNReal.toReal_nonneg
      _ = (L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ) := by
          rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  have htri : |realAvg - idealAvg| ≤ |realAvg - plantedAvg| + |plantedAvg - idealAvg| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (realAvg - plantedAvg) (plantedAvg - idealAvg)
  rw [add_div]
  linarith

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
