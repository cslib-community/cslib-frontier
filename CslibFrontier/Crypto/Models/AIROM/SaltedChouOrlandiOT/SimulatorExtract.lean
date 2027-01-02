/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.SimulatorCoupling
public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.SimulatorExtractDefs
import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Helpers
import Mathlib.Tactic.Positivity

/-!
# Pointwise 5-Mode Square-DH Extraction Bound for Salted Chou-Orlandi OT

Proves `badSim_le_five_sq_sqDH`: for every fixed oracle `H` and every good challenge `(s, a)`
with `(a * a) smul g != 0`, the real-vs-simulator bad-event probability `Pr[saltedCoOtBadSimLoop]`
is bounded by `5 * T ^ 2` times the probability that the `2 * T`-query extractor `coOtSimToSqDH`
outputs `(a * a) smul g`.

## Main results

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.badSim_le_five_sq_sqDH`: pointwise `5 * T ^ 2`
  extraction bound from `saltedCoOtBadSimLoop` to `coOtSimToSqDH`.
-/

namespace Cslib.Crypto.AIROM.SaltedChouOrlandiOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

section ExtractionProof

variable {Salt G State : Type} {q mLen T : ℕ}

private theorem sum_swap_inner {ι₁ ι₂ ι₃ : Type} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (s₃ : Finset ι₃) (f : ι₁ → ι₂ → ι₃ → ℝ≥0∞) :
    ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ a ∈ s₃, f i j a = ∑ a ∈ s₃, ∑ i ∈ s₁, ∑ j ∈ s₂, f i j a := by
  calc ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ a ∈ s₃, f i j a
      = ∑ i ∈ s₁, ∑ a ∈ s₃, ∑ j ∈ s₂, f i j a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ s₃, ∑ i ∈ s₁, ∑ j ∈ s₂, f i j a := Finset.sum_comm

private theorem finset_sum_tsum {ι α : Type} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∑' a, f i a = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ih, tsum_add]

private theorem eval_bind_unifFin_apply {m : ℕ} (f : Fin (m + 1) → ProbComp Bool) :
    ProbComp.eval (ProbComp.unifFin m >>= f) true =
      (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) * ∑ a : Fin (m + 1), ProbComp.eval (f a) true := by
  rw [ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PMF.uniformOfFintype_apply, Fintype.card_fin]

private theorem coOtSimStage2Handler_some_eq [DecidableEq Salt] [DecidableEq G]
    (q0 q1 : SaltedCoOtDomain Salt G) (pad0 pad1 : BitString mLen) (c : Bool)
    (x : SaltedCoOtDomain Salt G) :
    let qF := if c then q1 else q0
    let pad := if c then pad1 else pad0
    coOtSimStage2Handler q0 q1 pad0 pad1 x (some c) =
      if x = qF then pure (pad, some c)
      else ProbOracleComp.query x >>= fun r => pure (r, some c) := by
  cases c with
  | false => rfl
  | true => rfl

private theorem coOtStage2Bad_some_eq [DecidableEq Salt] [DecidableEq G]
    (q0 q1 : SaltedCoOtDomain Salt G) (c : Bool) (x : SaltedCoOtDomain Salt G) :
    coOtStage2Bad q0 q1 (some c) x = decide (x = if c then q0 else q1) := by
  cases c with
  | false => rfl
  | true => rfl

private theorem stage2_some_le_sum_intercept [DecidableEq Salt] [DecidableEq G] {α : Type}
    (H : SaltedCoOtDomain Salt G → BitString mLen)
    (q0 q1 : SaltedCoOtDomain Salt G) (hne : q0 ≠ q1) (pad0 pad1 : BitString mLen)
    (c : Bool) (i t : ℕ)
    (p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α)
    {k : ℕ} (hp : p.IsQueryBounded k) (step : ℕ) (hstep : step + k ≤ t + 1) :
    let hbad := OracleComp.withLatch (coOtSimStage2Handler q0 q1 pad0 pad1)
      (fun extracted x _ _ => coOtStage2Bad q0 q1 extracted x)
    let qF := if c then q1 else q0
    let qS := if c then q0 else q1
    let pad := if c then pad1 else pad0
    ProbComp.eval (((ProbOracleComp.simulateState hbad p).run (some c, false) >>=
        fun (_, (_, bad)) => pure bad).run fun x => pure (H x)) true ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (t + 1) => step ≤ j.val),
        ProbComp.eval (((ProbOracleComp.simulateState (coOtInterceptHandler i j.val pad) p).run
          ⟨step, some qF, none⟩ >>= fun (_, st') =>
            pure (decide (st'.first = some qF ∧ st'.second = some qS))).run
              fun x => pure (H x)) true := by
  intro hbad qF qS pad
  have hneFS : qF ≠ qS := by
    cases c with
    | false => exact hne
    | true => exact hne.symm
  induction hp generalizing step with
  | pure a _ =>
    simp only [simulateState_pure, StateT.run_pure, pure_bind, run_pure, ProbComp.eval_pure,
      PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  | liftBind qx cont n _ ih =>
    cases qx with
    | inl m =>
      rw [show (OracleComp.query (Sum.inl m) >>= cont) =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont from rfl]
      simp only [simulateState_bind, simulateState_sample, StateT.run_bind, StateT.run_lift,
        bind_assoc, pure_bind, run_bind, run_sample, eval_bind_unifFin_apply]
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_right (Finset.sum_le_sum fun a _ => ?_) _
      simpa only [run_bind] using ih a step (by simpa using hstep)
    | inr x =>
      have hstep' : step + (n + 1) ≤ t + 1 := by simpa only [Sum.elim_inr] using hstep
      have hlt : step < t + 1 := by omega
      rw [show (OracleComp.query (Sum.inr x) >>= cont) =
          ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen) x >>=
            cont from rfl]
      simp only [simulateState_bind, simulateState_query, StateT.run_bind, bind_assoc]
      simp only [StateT.run, hbad, OracleComp.withLatch_apply, map_eq_pure_bind,
        coOtSimStage2Handler_some_eq, coOtStage2Bad_some_eq, coOtInterceptHandler, Bool.false_or]
      by_cases hxF : x = qF
      · subst hxF
        simp only [qF, qS, pad, ↓reduceIte, decide_eq_false hneFS, pure_bind]
        have hih := ih pad (step + 1) (by omega)
        simp only [StateT.run] at hih
        refine hih.trans (Finset.sum_le_sum_of_subset fun j hj => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        omega
      · by_cases hxS : x = qS
        · subst hxS
          have hmem : (⟨step, hlt⟩ : Fin (t + 1)) ∈
              Finset.univ.filter (fun j : Fin (t + 1) => step ≤ j.val) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_rfl]
          refine (PMF.coe_le_one _ _).trans (le_trans ?_
            (Finset.single_le_sum (fun _ _ => zero_le) hmem))
          simp only [qF, qS, pad, hxF, ↓reduceIte, bind_assoc, pure_bind, run_bind, run_query,
            ProbComp.eval_bind]
          have hpres := intercept_preserve_both H i step pad qF qS (cont (H qS)) (step + 1)
            (by omega)
          simp only [StateT.run, run_bind, ProbComp.eval_bind] at hpres
          rw [hpres, PMF.pure_apply_self]
        · simp only [qF, qS, pad, hxF, ↓reduceIte, decide_eq_false hxS, bind_assoc, pure_bind,
            run_bind, run_query, ProbComp.eval_bind]
          have hih := ih (H x) (step + 1) (by omega)
          simp only [StateT.run, run_bind, ProbComp.eval_bind] at hih
          refine hih.trans (le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
            (Finset.sum_le_sum_of_subset fun j hj => ?_))
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp only [show step ≠ j.val by omega, ↓reduceIte]
            rfl
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            omega

private theorem stage2_none_le_sum_intercept [DecidableEq Salt] [DecidableEq G] {α : Type}
    (H : SaltedCoOtDomain Salt G → BitString mLen)
    (q0 q1 : SaltedCoOtDomain Salt G) (hne : q0 ≠ q1) (pad0 pad1 : BitString mLen) (t : ℕ)
    (p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α)
    {k : ℕ} (hp : p.IsQueryBounded k) (step : ℕ) (hstep : step + k ≤ t + 1) :
    let hbad := OracleComp.withLatch (coOtSimStage2Handler q0 q1 pad0 pad1)
      (fun extracted x _ _ => coOtStage2Bad q0 q1 extracted x)
    ProbComp.eval (((ProbOracleComp.simulateState hbad p).run (none, false) >>=
        fun (_, (_, bad)) => pure bad).run fun x => pure (H x)) true ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (t + 1) => step ≤ i.val),
        ∑ j : Fin (t + 1),
          (ProbComp.eval (((ProbOracleComp.simulateState (coOtInterceptHandler i.val j.val pad0)
            p).run ⟨step, none, none⟩ >>= fun (_, st') =>
              pure (decide (st'.first = some q0 ∧ st'.second = some q1))).run
                fun x => pure (H x)) true +
          ProbComp.eval (((ProbOracleComp.simulateState (coOtInterceptHandler i.val j.val pad1)
            p).run ⟨step, none, none⟩ >>= fun (_, st') =>
              pure (decide (st'.first = some q1 ∧ st'.second = some q0))).run
                fun x => pure (H x)) true) := by
  intro hbad
  induction hp generalizing step with
  | pure _ _ => simp [simulateState_pure, StateT.run_pure]
  | liftBind qx cont n hcont ih =>
    cases qx with
    | inl m =>
      rw [show (OracleComp.query (Sum.inl m) >>= cont) =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont from rfl]
      simp only [simulateState_bind, simulateState_sample, StateT.run_bind, StateT.run_lift,
        bind_assoc, pure_bind, run_bind, run_sample, eval_bind_unifFin_apply]
      simp_rw [← mul_add, ← Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_swap_inner]
      exact mul_le_mul_right (Finset.sum_le_sum fun a _ => by
        simpa only [run_bind] using ih a step (by simpa using hstep)) _
    | inr x =>
      simp only [Sum.elim_inr] at hstep
      have hmem : (⟨step, by omega⟩ : Fin (t + 1)) ∈
          Finset.univ.filter (fun i : Fin (t + 1) => step ≤ i.val) := by simp
      rw [show (OracleComp.query (Sum.inr x) >>= cont) =
          ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen) x >>=
            cont from rfl]
      simp only [simulateState_bind, simulateState_query, StateT.run_bind, bind_assoc]
      simp only [StateT.run, hbad, OracleComp.withLatch_apply, map_eq_pure_bind,
        coOtSimStage2Handler, coOtStage2Bad, coOtInterceptHandler, Bool.false_or]
      by_cases hx0 : x = q0
      · have h0 := stage2_some_le_sum_intercept H q0 q1 hne pad0 pad1 false step t (cont pad0)
          (hcont pad0) (step + 1) (by omega)
        subst hx0
        simp only [StateT.run, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hmem)
        simp only [↓reduceIte, pure_bind]
        exact h0.trans ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
          (Finset.sum_le_sum fun _ _ => le_self_add))
      · by_cases hx1 : x = q1
        · have h1 := stage2_some_le_sum_intercept H q0 q1 hne pad0 pad1 true step t (cont pad1)
            (hcont pad1) (step + 1) (by omega)
          subst hx1
          simp only [StateT.run, hne.symm, ↓reduceIte] at h1 ⊢
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hmem)
          simp only [↓reduceIte, pure_bind]
          exact h1.trans ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
            (Finset.sum_le_sum fun _ _ => le_add_self))
        · simp only [hx0, hx1, ↓reduceIte, bind_assoc, pure_bind, run_bind, run_query,
            ProbComp.eval_bind]
          have hih := ih (H x) (step + 1) (by omega)
          simp only [StateT.run, run_bind, ProbComp.eval_bind] at hih
          refine hih.trans ((le_of_eq (Finset.sum_congr rfl fun i hi => ?_)).trans
            (Finset.sum_le_sum_of_subset fun i hi => ?_))
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [show step ≠ i.val by omega, ↓reduceIte, run_bind, run_query, run_pure,
              pure_bind, ProbComp.eval_pure, PMF.pure_bind]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            omega

private theorem five_sq_mul_unif_fin5_fin_fin (t : ℕ)
    (f : Fin 5 → Fin (t + 1) → Fin (t + 1) → PMF Bool) :
    ((5 : ℝ≥0∞) * ((t + 1 : ℕ) : ℝ≥0∞) ^ 2) *
        ((PMF.uniformOfFintype (Fin 5)).bind fun mode =>
          (PMF.uniformOfFintype (Fin (t + 1))).bind fun i =>
            (PMF.uniformOfFintype (Fin (t + 1))).bind fun j => f mode i j) true =
      ∑ mode : Fin 5, ∑ i : Fin (t + 1), ∑ j : Fin (t + 1), f mode i j true := by
  have htne0 : ((t + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin,
    Nat.cast_ofNat]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, sq, mul_right_comm (5 : ℝ≥0∞) _ (5 : ℝ≥0∞)⁻¹,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, mul_assoc ((t + 1 : ℕ) : ℝ≥0∞),
    ENNReal.mul_inv_cancel htne0 (ENNReal.natCast_ne_top _), mul_one,
    ENNReal.mul_inv_cancel htne0 (ENNReal.natCast_ne_top _), one_mul]

private theorem eval_latch_le_sum_trace_diff [DecidableEq Salt] [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] {α : Type}
    (g : G) (a : ZMod q) (H : SaltedCoOtDomain Salt G → BitString mLen)
    (q0 q1 : SaltedCoOtDomain Salt G) (hdiff : coOtDomDhElem q0 - coOtDomDhElem q1 = (a * a) • g)
    (t : ℕ) (p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α)
    (hp : p.IsQueryBounded (t + 1)) (flip : Bool) :
    let qHit := if flip then q0 else q1
    ProbComp.eval (((ProbOracleComp.simulateState
        (OracleComp.latchHandler
          (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
          (fun x _ => decide (x = qHit)))
        p).run false >>= fun (_, b) => pure b).run fun x => pure (H x)) true ≤
      ∑ j : Fin (t + 1),
        ProbComp.eval (((ProbOracleComp.simulateState coOtTrace p).run [] >>= fun (_, log2) =>
          let dhs2 := log2.map coOtDomDhElem
          pure (decide ((if flip then dhs2.getD j.val 0 - coOtDomDhElem q1
            else coOtDomDhElem q0 - dhs2.getD j.val 0) = (a * a) • g))).run
              fun x => pure (H x)) true := by
  intro qHit
  have hlat := run_latch_eq_map_trace H qHit p []
  simp only [List.not_mem_nil, decide_false] at hlat
  simp only [run_bind, hlat, map_eq_pure_bind, bind_assoc, pure_bind, run_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_apply]
  rw [finset_sum_tsum]
  refine tsum_le_tsum fun ⟨out, log2⟩ => ?_
  rw [← Finset.mul_sum]
  let μ := ProbComp.eval
    (((ProbOracleComp.simulateState coOtTrace p).run []).run fun x => pure (H x))
  by_cases hmem : (out, log2) ∈ μ.support
  · refine mul_le_mul_right ?_ _
    by_cases hq : qHit ∈ log2
    · rw [decide_eq_true hq, PMF.pure_apply_self]
      have hlen : log2.length ≤ t + 1 := support_len_coOtTrace_le H hp out log2 hmem
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hq
      let j : Fin (t + 1) := ⟨idx, lt_of_lt_of_le hidx hlen⟩
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
      have hdhs : (log2.map coOtDomDhElem).getD idx 0 = coOtDomDhElem qHit := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx,
          Option.map_some, Option.getD_some, hget]
      cases flip with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, j, qHit] at hdhs ⊢
        simp only [hdhs, hdiff, decide_true, PMF.pure_apply_self, le_rfl]
      | true =>
        simp only [↓reduceIte, j, qHit] at hdhs ⊢
        simp only [hdhs, hdiff, decide_true, PMF.pure_apply_self, le_rfl]
    · rw [decide_eq_false hq, PMF.pure_apply]
      simp only [Bool.true_eq_false, ↓reduceIte, zero_le]
  · have hz : μ (out, log2) = 0 := (μ.apply_eq_zero_iff _).mpr hmem
    change μ (out, log2) * _ ≤ μ (out, log2) * _
    rw [hz, zero_mul, zero_mul]

private theorem intercept_pair_le_diff [DecidableEq Salt] [Zero G] [Sub G]
    [DecidableEq G] {α : Type} (μ : PMF (α × CoOtInterceptState Salt G))
    (qF qS : SaltedCoOtDomain Salt G) (target : G)
    (hdiff : coOtDomDhElem qF - coOtDomDhElem qS = target) (swap : Bool) :
    (∑' x : α × CoOtInterceptState Salt G,
        μ x * (PMF.pure (decide (x.2.first = some (if swap then qS else qF) ∧
          x.2.second = some (if swap then qF else qS)))) true) ≤
      (∑' x : α × CoOtInterceptState Salt G,
        μ x * ∑' out : G, (PMF.pure (if swap then coOtOptDhElem x.2.second - coOtOptDhElem x.2.first
          else coOtOptDhElem x.2.first - coOtOptDhElem x.2.second)) out *
            (PMF.pure (decide (out = target))) true) := by
  refine tsum_le_tsum fun ⟨_, st'⟩ => mul_le_mul_right ?_ _
  rw [← PMF.bind_apply, PMF.pure_bind]
  by_cases hhit : st'.first = some (if swap then qS else qF) ∧
      st'.second = some (if swap then qF else qS)
  · rcases hhit with ⟨hf, hs⟩
    cases swap with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, hf, hs, coOtOptDhElem, hdiff, and_self,
        decide_true, PMF.pure_apply_self, le_rfl]
    | true => simp only [↓reduceIte, hf, hs, coOtOptDhElem, hdiff, and_self, decide_true,
        PMF.pure_apply_self, le_rfl]
  · simp only [decide_eq_false hhit, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]

private theorem eval_sample_le_sum {α ι : Type} [Fintype α] [Nonempty α] (s : Finset ι)
    (f : α → PMF Bool) (g : ι → α → PMF Bool) (h : ∀ a, f a true ≤ ∑ i ∈ s, g i a true) :
    ((PMF.uniformOfFintype α).bind f) true ≤
      ∑ i ∈ s, ((PMF.uniformOfFintype α).bind (g i)) true := by
  simp only [PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun a _ => by
    rw [← Finset.mul_sum]
    exact mul_le_mul_right (h a) _

private theorem eval_sample_le_sum_add {α ι₁ ι₂ : Type} [Fintype α] [Nonempty α]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (f : α → PMF Bool) (g₁ g₂ : ι₁ → ι₂ → α → PMF Bool)
    (h : ∀ a, f a true ≤ ∑ i ∈ s₁, ∑ j ∈ s₂, (g₁ i j a true + g₂ i j a true)) :
    ((PMF.uniformOfFintype α).bind f) true ≤
      ∑ i ∈ s₁, ∑ j ∈ s₂,
        (((PMF.uniformOfFintype α).bind (g₁ i j)) true +
          ((PMF.uniformOfFintype α).bind (g₂ i j)) true) := by
  simp only [PMF.bind_apply, tsum_fintype]
  simp_rw [← Finset.sum_add_distrib, ← mul_add]
  rw [sum_swap_inner]
  exact Finset.sum_le_sum fun a _ => by
    simp_rw [← Finset.mul_sum]
    exact mul_le_mul_right (h a) _

private theorem badSim_leaf_neither_le [DecidableEq Salt] [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G]
    (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (H : SaltedCoOtDomain Salt G → BitString mLen) (t : ℕ)
    (B : SaltedCoOtOnline Salt G State mLen) (hB : ∀ c, (B c).IsQueryBounded (t + 1))
    (out1 : SaltedCoOtStage1Out G State)
    (kvLog1 : List (SaltedCoOtDomain Salt G × BitString mLen))
    (hdiff : coOtDomDhElem (saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg) -
      coOtDomDhElem (saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg) = (a * a) • g)
    (hne : saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg ≠
      saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg) :
    ProbComp.eval ((ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
        ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
          (ProbOracleComp.simulateState (OracleComp.withLatch
            (coOtSimStage2Handler (saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg)
              (saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg)
              (ct0 + m0) (ct1 + m1))
            (fun extracted x _ _ => coOtStage2Bad
              (saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg)
              (saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg) extracted x))
            (B (Sum.inr ⟨s, saltedCoOtSenderMsg g a, out1.state, ⟨ct0, ct1⟩⟩))).run (none, false)
              >>= fun (_, (_, bad)) => pure bad).run fun x => pure (H x)) true ≤
      ∑ mode : Fin 5, ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
        ProbComp.eval ((coOtSimExtractMode m0 m1 B s (saltedCoOtSenderMsg g a) out1 kvLog1 mode
          i.val j.val >>= fun out => pure (decide (out = (a * a) • g))).run
            fun x => pure (H x)) true := by
  refine le_trans ?_ ((Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)).symm.trans_le
    (Finset.sum_le_sum_of_subset (Finset.subset_univ ({3, 4} : Finset (Fin 5)))))
  have h34 : (3 : Fin 5).val = 3 ∧ (4 : Fin 5).val = 4 := ⟨rfl, rfl⟩
  simp only [coOtSimExtractMode, h34.1, h34.2, bind_assoc, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform, ← Finset.sum_add_distrib]
  refine eval_sample_le_sum_add Finset.univ Finset.univ _ _ _ fun ct0 =>
    eval_sample_le_sum_add Finset.univ Finset.univ _ _ _ fun ct1 => ?_
  have h0 := stage2_none_le_sum_intercept H _ _ hne (ct0 + m0) (ct1 + m1) t
    (B (Sum.inr ⟨s, saltedCoOtSenderMsg g a, out1.state, ⟨ct0, ct1⟩⟩)) (hB _) 0 (by omega)
  simp only [Nat.zero_le, Finset.filter_true, run_bind, run_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_apply] at h0 ⊢
  exact h0.trans (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    add_le_add (intercept_pair_le_diff _ _ _ _ hdiff false)
      (intercept_pair_le_diff _ _ _ _ hdiff true))

private theorem badSim_leaf_single_mode [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (a : ZMod q) (H : SaltedCoOtDomain Salt G → BitString mLen)
    (q0 q1 : SaltedCoOtDomain Salt G) (hdiff : coOtDomDhElem q0 - coOtDomDhElem q1 = (a * a) • g)
    (t : ℕ) (flip : Bool)
    (prog : BitString mLen → ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen)
      (SaltedCoOtStage1Out G State ⊕ Bool))
    (hprog : ∀ ct, (prog ct).IsQueryBounded (t + 1)) :
    ProbComp.eval ((ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct =>
      (ProbOracleComp.simulateState
        (OracleComp.latchHandler
          (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
          (fun x _ => decide (x = if flip then q0 else q1)))
        (prog ct)).run false >>= fun (_, b) => pure b).run fun x => pure (H x)) true ≤
      ∑ j : Fin (t + 1), ProbComp.eval ((ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct =>
        (ProbOracleComp.simulateState coOtTrace (prog ct)).run [] >>= fun (_, log2) =>
          let dhs2 := log2.map coOtDomDhElem
          pure (decide ((if flip then dhs2.getD j.val 0 - coOtDomDhElem q1
            else coOtDomDhElem q0 - dhs2.getD j.val 0) = (a * a) • g))).run
              fun x => pure (H x)) true := by
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact eval_sample_le_sum Finset.univ _ _ fun ct => by
    simpa only [bind_assoc, run_bind, ProbComp.eval_bind] using
      eval_latch_le_sum_trace_diff g a H q0 q1 hdiff t (prog ct) (hprog ct) flip

private theorem badSim_leaf_le_five_sq_extract [DecidableEq Salt] [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G]
    (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q) (hsq : (a * a) • g ≠ 0)
    (H : SaltedCoOtDomain Salt G → BitString mLen) (t : ℕ)
    (B : SaltedCoOtOnline Salt G State mLen) (hB : ∀ c, (B c).IsQueryBounded (t + 1))
    (out1 : SaltedCoOtStage1Out G State) (log1 : List (SaltedCoOtDomain Salt G))
    (hlen : log1.length ≤ t + 1) :
    let A := saltedCoOtSenderMsg g a
    let q0 := saltedCoOtKey0Input s a A out1.recvMsg
    let q1 := saltedCoOtKey1Input s a A out1.recvMsg
    let kvLog1 := log1.map fun x => (x, H x)
    let badLeaf : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool :=
      if q0 ∈ log1 then
        if q1 ∈ log1 then pure true
        else
          ProbOracleComp.query q0 >>= fun k0 =>
            ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
              (ProbOracleComp.simulateState
                (OracleComp.latchHandler
                  (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
                  (fun x _ => decide (x = q1)))
                (B (Sum.inr ⟨s, A, out1.state, ⟨m0 + k0, ct1⟩⟩))).run false >>= fun (_, b) => pure b
      else if q1 ∈ log1 then
        ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
          ProbOracleComp.query q1 >>= fun k1 =>
            (ProbOracleComp.simulateState
              (OracleComp.latchHandler
                (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
                (fun x _ => decide (x = q0)))
              (B (Sum.inr ⟨s, A, out1.state, ⟨ct0, m1 + k1⟩⟩))).run false >>= fun (_, b) => pure b
      else
        ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
          ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
            (ProbOracleComp.simulateState
              (OracleComp.withLatch (coOtSimStage2Handler q0 q1 (ct0 + m0) (ct1 + m1))
                (fun extracted x _ _ => coOtStage2Bad q0 q1 extracted x))
              (B (Sum.inr ⟨s, A, out1.state, ⟨ct0, ct1⟩⟩))).run (none, false) >>=
                fun (_, (_, bad)) => pure bad
    ProbComp.eval (badLeaf.run fun x => pure (H x)) true ≤
      ∑ mode : Fin 5, ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
        ProbComp.eval ((coOtSimExtractMode m0 m1 B s A out1 kvLog1 mode i.val j.val >>=
          fun out => pure (decide (out = (a * a) • g))).run fun x => pure (H x)) true := by
  intro A q0 q1 kvLog1 badLeaf
  have hdiff : coOtDomDhElem q0 - coOtDomDhElem q1 = (a * a) • g :=
    saltedCoOt_dhElem_sub g out1.recvMsg a
  by_cases h0 : q0 ∈ log1
  · obtain ⟨i0, hi0, hget0⟩ := List.mem_iff_getElem.mp h0
    by_cases h1 : q1 ∈ log1
    · obtain ⟨i1, hi1, hget1⟩ := List.mem_iff_getElem.mp h1
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (0 : Fin 5)))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_univ (⟨i0, hi0.trans_le hlen⟩ : Fin (t + 1))))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_univ (⟨i1, hi1.trans_le hlen⟩ : Fin (t + 1))))
      simp [badLeaf, h0, h1, coOtSimExtractMode, kvLog1, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hi1, hget0, hget1, hdiff]
    · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (1 : Fin 5)))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_univ (⟨i0, hi0.trans_le hlen⟩ : Fin (t + 1))))
      simpa only [badLeaf, h0, h1, ↓reduceIte, Bool.false_eq_true, coOtSimExtractMode, Fin.val_one,
        kvLog1, List.getElem?_map, List.getElem?_eq_getElem hi0, Option.map_some, hget0, bind_assoc,
        run_bind, run_query, pure_bind] using badSim_leaf_single_mode g a H q0 q1 hdiff t false
          (fun ct1 => B (Sum.inr ⟨s, A, out1.state, ⟨m0 + H q0, ct1⟩⟩)) (fun _ => hB _)
  · by_cases h1 : q1 ∈ log1
    · obtain ⟨i1, hi1, hget1⟩ := List.mem_iff_getElem.mp h1
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (2 : Fin 5)))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_univ (⟨i1, hi1.trans_le hlen⟩ : Fin (t + 1))))
      simpa only [badLeaf, h0, h1, ↓reduceIte, coOtSimExtractMode, Fin.val_two, kvLog1,
        List.getElem?_map, List.getElem?_eq_getElem hi1, Option.map_some, hget1, bind_assoc,
        run_bind, run_query, pure_bind] using badSim_leaf_single_mode g a H q0 q1 hdiff t true
          (fun ct0 => B (Sum.inr ⟨s, A, out1.state, ⟨ct0, m1 + H q1⟩⟩)) (fun _ => hB _)
    · simpa only [badLeaf, h0, h1, ↓reduceIte] using badSim_leaf_neither_le g m0 m1 s a H t B hB
        out1 kvLog1 hdiff ((saltedCoOtKey0Input_ne_key1Input s g out1.recvMsg a).mpr hsq)

private theorem withLatch_zero_queries_false [DecidableEq Salt] [DecidableEq G] {α : Type}
    (H : SaltedCoOtDomain Salt G → BitString mLen) (q0 q1 : SaltedCoOtDomain Salt G)
    (pad0 pad1 : BitString mLen)
    (p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α)
    (hp : p.IsQueryBounded 0) :
    let hbad := OracleComp.withLatch (coOtSimStage2Handler q0 q1 pad0 pad1)
      (fun extracted x _ _ => coOtStage2Bad q0 q1 extracted x)
    ProbComp.eval (((ProbOracleComp.simulateState hbad p).run (none, false) >>=
      fun (_, (_, bad)) => pure bad).run fun x => pure (H x)) true = 0 := by
  intro hbad
  generalize h0 : (0 : ℕ) = k at hp
  induction hp with
  | pure _ _ => simp [simulateState_pure, StateT.run_pure]
  | liftBind qx cont _ _ ih =>
    cases qx with
    | inl m =>
      rw [show (OracleComp.query (Sum.inl m) >>= cont) =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont from rfl]
      simp only [simulateState_bind, simulateState_sample, StateT.run_bind, StateT.run_lift,
        bind_assoc, pure_bind, run_bind, run_sample, eval_bind_unifFin_apply,
        Finset.sum_eq_zero fun a _ => by simpa only [run_bind] using ih a (by simpa using h0),
        mul_zero]
    | inr _ => exact absurd h0 (by simp)

/-- **Pointwise 5-Mode Square-DH Extraction Bound.** For every oracle `H` and every good
challenge `(s, a)` with `(a * a) smul g != 0`, the real-vs-simulator bad event probability is
bounded by `5 * T ^ 2` times the probability that `coOtSimToSqDH` outputs `(a * a) smul g`. -/
public theorem badSim_le_five_sq_sqDH [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (hsq : (a * a) • g ≠ 0) (H : SaltedCoOtDomain Salt G → BitString mLen)
    {B : SaltedCoOtOnline Salt G State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    Pr[(saltedCoOtBadSimLoop g m0 m1 s a B).run fun x => pure (H x)] ≤
      5 * (T : ℝ) ^ 2 *
        Pr[(coOtSimToSqDH T m0 m1 B (s, a • g) >>= fun out =>
          pure (decide (out = (a * a) • g))).run fun x => pure (H x)] := by
  let μ1 := ProbComp.eval (((ProbOracleComp.simulateState coOtTrace
    (B (Sum.inl (s, saltedCoOtSenderMsg g a)))).run []).run fun x => pure (H x))
  have henn : ProbComp.eval ((saltedCoOtBadSimLoop g m0 m1 s a B).run fun x => pure (H x)) true ≤
      (5 * (T : ℝ≥0∞) ^ 2) * ProbComp.eval ((coOtSimToSqDH T m0 m1 B (s, a • g) >>= fun out =>
        pure (decide (out = (a * a) • g))).run fun x => pure (H x)) true := by
    cases T with
    | zero =>
      rw [saltedCoOtBadSimLoop, run_bind, ProbComp.eval_bind, PMF.bind_apply]
      refine (le_of_eq (tsum_eq_zero_iff.mpr fun ⟨r1, log1⟩ => ?_)).trans zero_le
      by_cases hmem : (r1, log1) ∈ μ1.support
      · cases r1 with
        | inr _ => simp
        | inl out1 =>
          have hnil := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (support_len_coOtTrace_le H
            (hB (Sum.inl (s, saltedCoOtSenderMsg g a))) (Sum.inl out1) log1 hmem))
          have hz (ct0 ct1 : BitString mLen) := withLatch_zero_queries_false H
            (saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg)
            (saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg) (ct0 + m0) (ct1 + m1)
            (B (Sum.inr ⟨s, saltedCoOtSenderMsg g a, out1.state, ⟨ct0, ct1⟩⟩)) (hB _)
          simp only [run_bind, ProbComp.eval_bind, PMF.bind_apply] at hz
          simp only [hnil, List.not_mem_nil, ↓reduceIte, run_bind, run_sample, ProbComp.eval_bind,
            ProbComp.eval_uniform, PMF.bind_apply, hz, mul_zero, tsum_zero]
      · rw [(μ1.apply_eq_zero_iff _).mpr hmem, zero_mul]
    | succ t =>
      have hkl := run_coOtKeyLog_eq_map_trace H (B (Sum.inl (s, a • g))) []
      simp only [List.map_nil] at hkl
      simp only [saltedCoOtBadSimLoop, coOtSimToSqDH, bind_assoc, run_bind, hkl,
        map_eq_pure_bind, pure_bind, ProbComp.eval_bind, PMF.bind_apply]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun ⟨r1, log1⟩ => ?_
      rw [← mul_assoc, mul_comm (5 * ((t + 1 : ℕ) : ℝ≥0∞) ^ 2), mul_assoc]
      by_cases hmem : (r1, log1) ∈ μ1.support
      · refine mul_le_mul_right ?_ _
        cases r1 with
        | inr _ => simp
        | inl out1 =>
          simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
          rw [← PMF.bind_apply]
          simp_rw [PMF.bind_bind, ← ProbComp.eval_bind, ← run_bind]
          rw [five_sq_mul_unif_fin5_fin_fin t]
          exact badSim_leaf_le_five_sq_extract g m0 m1 s a hsq H t B hB out1 log1
            (support_len_coOtTrace_le H (hB (Sum.inl (s, saltedCoOtSenderMsg g a))) (Sum.inl out1)
              log1 hmem)
      · change μ1 (r1, log1) * _ ≤ μ1 (r1, log1) * _
        rw [(μ1.apply_eq_zero_iff _).mpr hmem, zero_mul, zero_mul]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_pow,
    ENNReal.toReal_natCast] using ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top T)))
      (PMF.apply_ne_top _ _)) henn

end ExtractionProof

end Cslib.Crypto.AIROM.SaltedChouOrlandiOT
