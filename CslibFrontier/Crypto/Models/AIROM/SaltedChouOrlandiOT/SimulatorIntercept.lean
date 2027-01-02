/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.SimulatorExtractDefs
import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Helpers

/-!
# Stage-2 Interception and Latch-to-Trace Bounds for Salted Chou-Orlandi OT

Reusable stage-2 bounds consumed by `SimulatorExtract.lean`:

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.bind_apply_le_sum`: finite-sum `PMF.bind` monotonicity
  for any `mu : PMF alpha` (not restricted to uniform distributions).
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.stage2_some_le_sum_intercept` and
  `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.stage2_none_le_sum_intercept`: bound the stage-2
  `withLatch` both-key bad event by a sum over interception step indices `(i, j)`.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.intercept_pair_le_diff`: converts a successful
  interception pair into a Square-DH difference output match.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.stage2_neither_le_sum_diff`: combines
  `stage2_none_le_sum_intercept` and `intercept_pair_le_diff` across two uniform ciphertext samples
  for extractor modes 3 and 4.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.eval_latch_le_sum_trace_diff`: converts a single-key
  stage-2 latch hit into a sum over `coOtTrace` log indices.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.withLatch_zero_queries_false`: shows any `0`-query-bounded
  `SaltedCoOtDomain Salt G -> BitString mLen` program leaves `withLatch` unflagged with probability
  `0`.
-/

namespace Cslib.Crypto.AIROM.SaltedChouOrlandiOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

section Helpers

/-- Swap the innermost sum of a triple finite sum to the outside. -/
private theorem sum_swap_inner {ι₁ ι₂ ι₃ : Type} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (s₃ : Finset ι₃) (f : ι₁ → ι₂ → ι₃ → ℝ≥0∞) :
    ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ a ∈ s₃, f i j a = ∑ a ∈ s₃, ∑ i ∈ s₁, ∑ j ∈ s₂, f i j a := by
  calc ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ a ∈ s₃, f i j a
      = ∑ i ∈ s₁, ∑ a ∈ s₃, ∑ j ∈ s₂, f i j a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ s₃, ∑ i ∈ s₁, ∑ j ∈ s₂, f i j a := Finset.sum_comm

/-- Evaluate a `ProbComp.unifFin m` bind at `true` as a uniform average over `Fin (m + 1)`. -/
private theorem eval_bind_unifFin_apply {m : ℕ} (f : Fin (m + 1) → ProbComp Bool) :
    ProbComp.eval (ProbComp.unifFin m >>= f) true =
      (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) * ∑ a : Fin (m + 1), ProbComp.eval (f a) true := by
  rw [ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PMF.uniformOfFintype_apply, Fintype.card_fin]

/-- Generic `PMF.bind` finite-sum monotonicity: if `f a b <= sum_{i in s} g i a b` on the support
of `mu`, then `mu.bind f b <= sum_{i in s} mu.bind (g i) b`. -/
public theorem bind_apply_le_sum {α β ι : Type} (μ : PMF α) (s : Finset ι)
    (f : α → PMF β) (g : ι → α → PMF β) (b : β)
    (h : ∀ a ∈ μ.support, f a b ≤ ∑ i ∈ s, g i a b) :
    μ.bind f b ≤ ∑ i ∈ s, μ.bind (g i) b := by
  simp only [PMF.bind_apply]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [← Finset.mul_sum]
    exact mul_le_mul_right (h a ha) _
  · simp [(μ.apply_eq_zero_iff a).mpr ha]

/-- A `0`-query-bounded program over oracle `SaltedCoOtDomain Salt G -> BitString mLen` run under
`OracleComp.withLatch` from an unflagged state `(s0, false)` outputs `true` with probability `0`. -/
public theorem withLatch_zero_queries_false {Salt G α σ : Type} {mLen : ℕ}
    (H : SaltedCoOtDomain Salt G → BitString mLen)
    (handler : SaltedCoOtDomain Salt G →
      StateT σ (ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen))
        (BitString mLen))
    (bad : σ → SaltedCoOtDomain Salt G → BitString mLen → σ → Bool)
    (s0 : σ) (p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α)
    (hp : p.IsQueryBounded 0) :
    Pr[((ProbOracleComp.simulateState (OracleComp.withLatch handler bad) p).run
      (s0, false) >>= fun (_, (_, flag)) => pure flag).run fun x => pure (H x)] = 0 := by
  suffices h : ProbComp.eval (((ProbOracleComp.simulateState
      (OracleComp.withLatch handler bad) p).run (s0, false) >>=
      fun (_, (_, flag)) => pure flag).run fun x => pure (H x)) true = 0 by
    rw [h, ENNReal.toReal_zero]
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

end Helpers

section InterceptBounds

variable {Salt G : Type} {mLen : ℕ}

private theorem coOtSimStage2Handler_some_eq [DecidableEq Salt] [DecidableEq G]
    (q0 q1 : SaltedCoOtDomain Salt G) (pad0 pad1 : BitString mLen) (c : Bool)
    (x : SaltedCoOtDomain Salt G) :
    let qF := if c then q1 else q0
    let pad := if c then pad1 else pad0
    coOtSimStage2Handler q0 q1 pad0 pad1 x (some c) =
      if x = qF then pure (pad, some c)
      else ProbOracleComp.query x >>= fun r => pure (r, some c) := by
  cases c <;> rfl

private theorem coOtStage2Bad_some_eq [DecidableEq Salt] [DecidableEq G]
    (q0 q1 : SaltedCoOtDomain Salt G) (c : Bool) (x : SaltedCoOtDomain Salt G) :
    coOtStage2Bad q0 q1 (some c) x = decide (x = if c then q0 else q1) := by
  cases c <;> rfl

private theorem stage2_some_le_sum_intercept_ennreal [DecidableEq Salt] [DecidableEq G] {α : Type}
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
  have hneFS : qF ≠ qS := by cases c with | false => exact hne | true => exact hne.symm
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

/-- Given that branch `c` (`qF`) has already been latched in stage 2, the `withLatch` bad event
probability is bounded by summing `coOtInterceptHandler` hits over remaining step indices `j`. -/
public theorem stage2_some_le_sum_intercept [DecidableEq Salt] [DecidableEq G] {α : Type}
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
    Pr[((ProbOracleComp.simulateState hbad p).run (some c, false) >>=
        fun (_, (_, bad)) => pure bad).run fun x => pure (H x)] ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (t + 1) => step ≤ j.val),
        Pr[((ProbOracleComp.simulateState (coOtInterceptHandler i j.val pad) p).run
          ⟨step, some qF, none⟩ >>= fun (_, st') =>
            pure (decide (st'.first = some qF ∧ st'.second = some qS))).run
              fun x => pure (H x)] := by
  intro hbad qF qS pad
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _)
    (stage2_some_le_sum_intercept_ennreal H q0 q1 hne pad0 pad1 c i t p hp step hstep)).trans_eq
    ?_
  exact ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _

private theorem pr_le_double_sum_add {ι₁ ι₂ : Type} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (a : ProbComp Bool) (b₁ b₂ : ι₁ → ι₂ → ProbComp Bool)
    (h : ProbComp.eval a true ≤
      ∑ i ∈ s₁, ∑ j ∈ s₂, (ProbComp.eval (b₁ i j) true + ProbComp.eval (b₂ i j) true)) :
    Pr[a] ≤ ∑ i ∈ s₁, ∑ j ∈ s₂, (Pr[b₁ i j] + Pr[b₂ i j]) := by
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) h).trans_eq ?_
  rw [ENNReal.toReal_sum fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [ENNReal.toReal_sum fun _ _ =>
    ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩]
  exact Finset.sum_congr rfl fun _ _ =>
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

private theorem stage2_none_le_sum_intercept_ennreal [DecidableEq Salt] [DecidableEq G] {α : Type}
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
      · have h0 := stage2_some_le_sum_intercept_ennreal H q0 q1 hne pad0 pad1 false step t
          (cont pad0) (hcont pad0) (step + 1) (by omega)
        subst hx0
        simp only [StateT.run, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hmem)
        simp only [↓reduceIte, pure_bind]
        exact h0.trans ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
          (Finset.sum_le_sum fun _ _ => le_self_add))
      · by_cases hx1 : x = q1
        · have h1 := stage2_some_le_sum_intercept_ennreal H q0 q1 hne pad0 pad1 true step t
            (cont pad1) (hcont pad1) (step + 1) (by omega)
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

/-- Starting from `none` in stage 2, the `withLatch` both-key bad event probability is bounded by
summing ordered `coOtInterceptHandler` hits over all step pairs `(i, j)`. -/
public theorem stage2_none_le_sum_intercept [DecidableEq Salt] [DecidableEq G] {α : Type}
    (H : SaltedCoOtDomain Salt G → BitString mLen)
    (q0 q1 : SaltedCoOtDomain Salt G) (hne : q0 ≠ q1) (pad0 pad1 : BitString mLen) (t : ℕ)
    (p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α)
    {k : ℕ} (hp : p.IsQueryBounded k) (step : ℕ) (hstep : step + k ≤ t + 1) :
    let hbad := OracleComp.withLatch (coOtSimStage2Handler q0 q1 pad0 pad1)
      (fun extracted x _ _ => coOtStage2Bad q0 q1 extracted x)
    Pr[((ProbOracleComp.simulateState hbad p).run (none, false) >>=
        fun (_, (_, bad)) => pure bad).run fun x => pure (H x)] ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (t + 1) => step ≤ i.val),
        ∑ j : Fin (t + 1),
          (Pr[((ProbOracleComp.simulateState (coOtInterceptHandler i.val j.val pad0)
            p).run ⟨step, none, none⟩ >>= fun (_, st') =>
              pure (decide (st'.first = some q0 ∧ st'.second = some q1))).run
                fun x => pure (H x)] +
          Pr[((ProbOracleComp.simulateState (coOtInterceptHandler i.val j.val pad1)
            p).run ⟨step, none, none⟩ >>= fun (_, st') =>
              pure (decide (st'.first = some q1 ∧ st'.second = some q0))).run
                fun x => pure (H x)]) := by
  intro hbad
  exact pr_le_double_sum_add _ _ _ _ _
    (stage2_none_le_sum_intercept_ennreal H q0 q1 hne pad0 pad1 t p hp step hstep)

/-- A recorded interception pair `(qF, qS)` (or swapped `(qS, qF)`) yields the DH difference
`target = coOtDomDhElem qF - coOtDomDhElem qS`. -/
public theorem intercept_pair_le_diff [DecidableEq Salt] [Zero G] [Sub G] [DecidableEq G]
    {α : Type} (μ : PMF (α × CoOtInterceptState Salt G))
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
    cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte, hf, hs, coOtOptDhElem, hdiff,
      and_self, decide_true, PMF.pure_apply_self, le_rfl]
  · simp only [decide_eq_false hhit, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]

private theorem stage2_neither_le_sum_diff_ennreal [DecidableEq Salt] [Zero G] [Sub G]
    [DecidableEq G] {α : Type} (H : SaltedCoOtDomain Salt G → BitString mLen)
    (q0 q1 : SaltedCoOtDomain Salt G) (hne : q0 ≠ q1) (m0 m1 : BitString mLen)
    (target : G) (hdiff : coOtDomDhElem q0 - coOtDomDhElem q1 = target) (t : ℕ)
    (prog : SaltedCoOtCiphertext mLen →
      ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α)
    (hprog : ∀ ct, (prog ct).IsQueryBounded (t + 1)) :
    ProbComp.eval ((ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
        ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
          (ProbOracleComp.simulateState (OracleComp.withLatch
            (coOtSimStage2Handler q0 q1 (ct0 + m0) (ct1 + m1))
            (fun extracted x _ _ => coOtStage2Bad q0 q1 extracted x))
            (prog ⟨ct0, ct1⟩)).run (none, false) >>= fun (_, (_, bad)) => pure bad).run
              fun x => pure (H x)) true ≤
      ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
        (ProbComp.eval ((ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
          ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
            (ProbOracleComp.simulateState (coOtInterceptHandler i.val j.val (ct0 + m0))
              (prog ⟨ct0, ct1⟩)).run ⟨0, none, none⟩ >>= fun (_, st') =>
                pure (decide (coOtOptDhElem st'.first - coOtOptDhElem st'.second = target))).run
                  fun x => pure (H x)) true +
        ProbComp.eval ((ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
          ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
            (ProbOracleComp.simulateState (coOtInterceptHandler i.val j.val (ct1 + m1))
              (prog ⟨ct0, ct1⟩)).run ⟨0, none, none⟩ >>= fun (_, st') =>
                pure (decide (coOtOptDhElem st'.second - coOtOptDhElem st'.first = target))).run
                  fun x => pure (H x)) true) := by
  have hlift (f : BitString mLen → PMF Bool) (g1 g2 : Fin (t + 1) → Fin (t + 1) → _ → PMF Bool)
      (h : ∀ ct, f ct true ≤ ∑ i, ∑ j, (g1 i j ct true + g2 i j ct true)) :
      (PMF.uniformOfFintype (BitString mLen)).bind f true ≤
        ∑ i, ∑ j, ((PMF.uniformOfFintype _).bind (g1 i j) true +
          (PMF.uniformOfFintype _).bind (g2 i j) true) := by
    simpa [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib] using
      bind_apply_le_sum (PMF.uniformOfFintype _) Finset.univ f
        (Sum.elim (fun p : Fin (t + 1) × Fin (t + 1) => g1 p.1 p.2)
          (fun p : Fin (t + 1) × Fin (t + 1) => g2 p.1 p.2)) true fun ct _ =>
          (h ct).trans_eq (by
            simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib])
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine hlift _ _ _ fun ct0 => hlift _ _ _ fun ct1 => ?_
  have h0 := stage2_none_le_sum_intercept_ennreal H q0 q1 hne (ct0 + m0) (ct1 + m1) t
    (prog ⟨ct0, ct1⟩) (hprog ⟨ct0, ct1⟩) 0 (by omega)
  simp only [Nat.zero_le, Finset.filter_true, run_bind, run_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_apply] at h0 ⊢
  exact h0.trans (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => add_le_add
    (by simpa only [← PMF.bind_apply, PMF.pure_bind, Bool.false_eq_true, ↓reduceIte] using
      intercept_pair_le_diff _ q0 q1 target hdiff false)
    (by simpa only [← PMF.bind_apply, PMF.pure_bind, ↓reduceIte] using
      intercept_pair_le_diff _ q0 q1 target hdiff true))

/-- Bound the stage-2 `withLatch` both-key bad event under two uniform ciphertext samples by the
sum of ordered `coOtInterceptHandler` DH-difference hits (extractor modes 3 and 4). -/
public theorem stage2_neither_le_sum_diff [DecidableEq Salt] [Zero G] [Sub G] [DecidableEq G]
    {α : Type} (H : SaltedCoOtDomain Salt G → BitString mLen)
    (q0 q1 : SaltedCoOtDomain Salt G) (hne : q0 ≠ q1) (m0 m1 : BitString mLen)
    (target : G) (hdiff : coOtDomDhElem q0 - coOtDomDhElem q1 = target) (t : ℕ)
    (prog : SaltedCoOtCiphertext mLen →
      ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α)
    (hprog : ∀ ct, (prog ct).IsQueryBounded (t + 1)) :
    Pr[(ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
        ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
          (ProbOracleComp.simulateState (OracleComp.withLatch
            (coOtSimStage2Handler q0 q1 (ct0 + m0) (ct1 + m1))
            (fun extracted x _ _ => coOtStage2Bad q0 q1 extracted x))
            (prog ⟨ct0, ct1⟩)).run (none, false) >>= fun (_, (_, bad)) => pure bad).run
              fun x => pure (H x)] ≤
      ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
        (Pr[(ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
          ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
            (ProbOracleComp.simulateState (coOtInterceptHandler i.val j.val (ct0 + m0))
              (prog ⟨ct0, ct1⟩)).run ⟨0, none, none⟩ >>= fun (_, st') =>
                pure (decide (coOtOptDhElem st'.first - coOtOptDhElem st'.second = target))).run
                  fun x => pure (H x)] +
        Pr[(ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
          ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
            (ProbOracleComp.simulateState (coOtInterceptHandler i.val j.val (ct1 + m1))
              (prog ⟨ct0, ct1⟩)).run ⟨0, none, none⟩ >>= fun (_, st') =>
                pure (decide (coOtOptDhElem st'.second - coOtOptDhElem st'.first = target))).run
                  fun x => pure (H x)]) := by
  exact pr_le_double_sum_add _ _ _ _ _
    (stage2_neither_le_sum_diff_ennreal H q0 q1 hne m0 m1 target hdiff t prog hprog)

private theorem eval_latch_le_sum_trace_diff_ennreal [DecidableEq Salt] [Zero G] [Sub G]
    [DecidableEq G] {α : Type} (H : SaltedCoOtDomain Salt G → BitString mLen)
    (q0 q1 : SaltedCoOtDomain Salt G) (target : G)
    (hdiff : coOtDomDhElem q0 - coOtDomDhElem q1 = target)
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
            else coOtDomDhElem q0 - dhs2.getD j.val 0) = target))).run
              fun x => pure (H x)) true := by
  intro qHit
  have hlat := run_latch_eq_map_trace H qHit p []
  simp only [List.not_mem_nil, decide_false] at hlat
  simp only [run_bind, hlat, map_eq_pure_bind, bind_assoc, pure_bind, run_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_apply]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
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
      cases flip <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, j, qHit] at hdhs ⊢
         simp only [hdhs, hdiff, decide_true, PMF.pure_apply_self, le_rfl])
    · rw [decide_eq_false hq, PMF.pure_apply]
      simp only [Bool.true_eq_false, ↓reduceIte, zero_le]
  · have hz : μ (out, log2) = 0 := (μ.apply_eq_zero_iff _).mpr hmem
    change μ (out, log2) * _ ≤ μ (out, log2) * _
    rw [hz, zero_mul, zero_mul]

/-- Convert a stage-2 single-key `latchHandler` hit into a sum over `coOtTrace` log indices. -/
public theorem eval_latch_le_sum_trace_diff [DecidableEq Salt] [Zero G] [Sub G]
    [DecidableEq G] {α : Type} (H : SaltedCoOtDomain Salt G → BitString mLen)
    (q0 q1 : SaltedCoOtDomain Salt G) (target : G)
    (hdiff : coOtDomDhElem q0 - coOtDomDhElem q1 = target)
    (t : ℕ) (p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α)
    (hp : p.IsQueryBounded (t + 1)) (flip : Bool) :
    let qHit := if flip then q0 else q1
    Pr[((ProbOracleComp.simulateState
        (OracleComp.latchHandler
          (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
          (fun x _ => decide (x = qHit)))
        p).run false >>= fun (_, b) => pure b).run fun x => pure (H x)] ≤
      ∑ j : Fin (t + 1),
        Pr[((ProbOracleComp.simulateState coOtTrace p).run [] >>= fun (_, log2) =>
          let dhs2 := log2.map coOtDomDhElem
          pure (decide ((if flip then dhs2.getD j.val 0 - coOtDomDhElem q1
            else coOtDomDhElem q0 - dhs2.getD j.val 0) = target))).run
              fun x => pure (H x)] := by
  intro qHit
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _)
    (eval_latch_le_sum_trace_diff_ennreal H q0 q1 target hdiff t p hp flip)).trans_eq ?_
  exact ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _

end InterceptBounds

end Cslib.Crypto.AIROM.SaltedChouOrlandiOT
