/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.SaltEngine
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.LazyEngine
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.TwoChan
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Positivity

/-!
# Internal Exculpability Bad-Event Bounds for Salted TRS

Internal proof scaffolding (not re-exported from the public umbrella `SaltedTraceableRingSig.lean`)
proving the three-way split (`exculp_eval_le_three`), the adaptive unbound-signature bound
(`exculp_unbound_le`), and the adaptive `H_2` line-collision bound (`exculp_h2Bad_le`) for
`CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Exculp`.
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

section ExculpSplit

variable {Salt Issue M G State : Type} {q n : ℕ}
  [DecidableEq Issue] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

/-- Final-check callback signature for `exculpLoopWith`. -/
public abbrev ExculpCheckFn (Salt Issue M G : Type) (q n : ℕ) : Type :=
  List (SaltedTRSTag Issue G n × M) → SaltedTRSTag Issue G n → Fin n →
    M → SaltedTRSSig G q n → M → SaltedTRSSig G q n → SaltedTRSComp Salt Issue M G q n Bool

/-- Adaptive exculpability loop parameterized by its final `.frame` check `check`. -/
@[expose] public noncomputable def exculpLoopWith (g : G) (a : Salt) (skStar : ZMod q)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n)
    (check : ExculpCheckFn Salt Issue M G q n) :
    ℕ → List (SaltedTRSTag Issue G n × M) → Option (State × SaltedTRSSig G q n) →
      SaltedTRSComp Salt Issue M G q n Bool
  | 0, log, st => do
    match ← B ⟨a, skStar • g, st⟩ with
    | .sign _ _ _ _ => pure false
    | .frame tag iStar m₁ sig₁ m₂ sig₂ => check log tag iStar m₁ sig₁ m₂ sig₂
  | r + 1, log, st => do
    match ← B ⟨a, skStar • g, st⟩ with
    | .frame tag iStar m₁ sig₁ m₂ sig₂ => check log tag iStar m₁ sig₁ m₂ sig₂
    | .sign tag iStar m st' =>
      if tag.ring iStar = skStar • g then do
        let sig ← saltedTrsSignRand g a tag m iStar skStar
        exculpLoopWith g a skStar B check r ((tag, m) :: log) (some (st', sig))
      else pure false

private theorem exculpLoopWith_eq_saltedTrsExculpLoop (g : G) (a : Salt) (skStar : ZMod q)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) :
    ∀ r log st,
      saltedTrsExculpLoop g a skStar B r log st =
        exculpLoopWith g a skStar B (saltedTrsExculpCheck g a (skStar • g)) r log st
  | 0, _, _ => rfl
  | r + 1, log, st => by
    simp only [saltedTrsExculpLoop, exculpLoopWith]
    congr 1; funext act
    cases act with
    | frame => rfl
    | sign tag iStar m st' =>
      dsimp only; split_ifs
      · congr 1; funext sig; exact exculpLoopWith_eq_saltedTrsExculpLoop g a skStar B r _ _
      · rfl

omit [DecidableEq Issue] [DecidableEq M] in
private theorem isQueryBounded_exculpLoopWith {T : ℕ} (g : G) (a : Salt) (skStar : ZMod q)
    {B : SaltedTRSExculpOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    {check : ExculpCheckFn Salt Issue M G q n}
    (hcheck : ∀ log tag iStar m₁ s₁ m₂ s₂, (check log tag iStar m₁ s₁ m₂ s₂).IsQueryBounded 5) :
    ∀ r log st,
      (exculpLoopWith g a skStar B check r log st).IsQueryBounded ((r + 1) * T + 3 * r + 5)
  | 0, log, st =>
    ((hB _).bind (m := 5) fun act => by
      cases act with
      | sign => exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      | frame => exact hcheck log _ _ _ _ _ _).mono (by omega)
  | r + 1, log, st =>
    ((hB _).bind (m := 3 + ((r + 1) * T + 3 * r + 5)) fun act => by
      cases act with
      | frame => exact (hcheck log _ _ _ _ _ _).mono (by omega)
      | sign tag iStar m st' =>
        dsimp only; split_ifs
        · exact (isQueryBounded_saltedTrsSignRand g a tag m iStar skStar).bind fun sig =>
            isQueryBounded_exculpLoopWith g a skStar hB hcheck r _ (some (st', sig))
        · exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)).mono (by ring_nf; omega)

private theorem bind_apply_le_three {α β : Type} (μ : PMF α) (f g₁ g₂ g₃ : α → PMF β) (b : β)
    (h : ∀ x, f x b ≤ g₁ x b + g₂ x b + g₃ x b) :
    μ.bind f b ≤ μ.bind g₁ b + μ.bind g₂ b + μ.bind g₃ b := by
  simp only [PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun x => ?_
  simp only [← mul_add]
  exact mul_le_mul' le_rfl (h x)

omit [DecidableEq Issue] [DecidableEq M] in
private theorem eval_exculpLoopWith_le_three (g : G) (a : Salt) (skStar : ZMod q)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n)
    (c c₁ c₂ c₃ : ExculpCheckFn Salt Issue M G q n)
    (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (hc : ∀ log tag iStar m₁ s₁ m₂ s₂,
      ProbComp.eval ((c log tag iStar m₁ s₁ m₂ s₂).run fun d => pure (H d)) true ≤
        ProbComp.eval ((c₁ log tag iStar m₁ s₁ m₂ s₂).run fun d => pure (H d)) true +
          ProbComp.eval ((c₂ log tag iStar m₁ s₁ m₂ s₂).run fun d => pure (H d)) true +
          ProbComp.eval ((c₃ log tag iStar m₁ s₁ m₂ s₂).run fun d => pure (H d)) true) :
    ∀ r log st,
      ProbComp.eval ((exculpLoopWith g a skStar B c r log st).run fun d => pure (H d)) true ≤
        ProbComp.eval ((exculpLoopWith g a skStar B c₁ r log st).run fun d => pure (H d)) true +
          ProbComp.eval ((exculpLoopWith g a skStar B c₂ r log st).run fun d => pure (H d)) true +
          ProbComp.eval ((exculpLoopWith g a skStar B c₃ r log st).run fun d => pure (H d)) true
  | 0, log, st => by
    simp only [exculpLoopWith, run_bind, ProbComp.eval_bind]
    refine bind_apply_le_three _ _ _ _ _ true fun act => ?_
    cases act with
    | sign => simp [ProbComp.eval_pure]
    | frame => exact hc log _ _ _ _ _ _
  | r + 1, log, st => by
    simp only [exculpLoopWith, run_bind, ProbComp.eval_bind]
    refine bind_apply_le_three _ _ _ _ _ true fun act => ?_
    cases act with
    | frame => exact hc log _ _ _ _ _ _
    | sign tag iStar m st' =>
      dsimp only; split_ifs
      · simp only [run_bind, ProbComp.eval_bind]
        exact bind_apply_le_three _ _ _ _ _ true fun sig =>
          eval_exculpLoopWith_le_three g a skStar B c c₁ c₂ c₃ H hc r _ _
      · simp [ProbComp.eval_pure]

/-! ### The Three Check Callbacks and Deterministic Case Split -/

private noncomputable def decProp (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

private theorem decProp_eq_true {P : Prop} : decProp P = true ↔ P :=
  @decide_eq_true_iff P (Classical.propDecidable P)

private theorem decProp_eq_false {P : Prop} : decProp P = false ↔ ¬ P :=
  @decide_eq_false_iff_not P (Classical.propDecidable P)

/-- Single-entry `H_2` line collision predicate. -/
private def h2SingleBad (h1 : SaltedTRSTag Issue G n → ZMod q)
    (tag : SaltedTRSTag Issue G n) (a0 : G) : Prop :=
  ∃ i j : Fin n, j ≠ i ∧ trsLineEval q i j a0 (h1 tag • tag.ring j) = h1 tag • tag.ring i

/-- Pair-entry `H_2` line collision predicate (symmetric in `a0_1, a0_2`). -/
private def h2PairBad (h1 : SaltedTRSTag Issue G n → ZMod q)
    (tag : SaltedTRSTag Issue G n) (a0₁ a0₂ : G) : Prop :=
  ∃ i j₁ j₂ : Fin n, j₁ ≠ i ∧ j₂ ≠ i ∧
    trsLineEval q i j₁ a0₁ (h1 tag • tag.ring j₁) = trsLineEval q i j₂ a0₂ (h1 tag • tag.ring j₂)

/-- Bad-event 1 check: at least one of the two submitted signatures verifies while unbound. -/
public noncomputable def exculpCheckUnbound (g : G) (a : Salt) : ExculpCheckFn Salt Issue M G q n :=
  fun _ tag _ m₁ sig₁ m₂ sig₂ => do
    let hOut ← ProbOracleComp.query (a, .inl (.inl tag))
    let a0₁Out ← ProbOracleComp.query (a, .inl (.inr (tag, m₁)))
    let a0₂Out ← ProbOracleComp.query (a, .inl (.inr (tag, m₂)))
    let c₁Out ← ProbOracleComp.query (a, .inr ⟨tag, m₁, sig₁.a1, trsCommitG g tag sig₁,
      trsCommitH hOut.1 a0₁Out.1 sig₁⟩)
    let c₂Out ← ProbOracleComp.query (a, .inr ⟨tag, m₂, sig₂.a1, trsCommitG g tag sig₂,
      trsCommitH hOut.1 a0₂Out.1 sig₂⟩)
    pure (decProp ((c₁Out.2 = ∑ i, sig₁.chal i ∧
        ¬ SaltedTRSBinds q g hOut.1 a0₁Out.1 tag sig₁.a1) ∨
      (c₂Out.2 = ∑ i, sig₂.chal i ∧ ¬ SaltedTRSBinds q g hOut.1 a0₂Out.1 tag sig₂.a1)))

/-- Bad-event 2 check: the two queried `H_2` outputs are distinct and hit a line collision. -/
public noncomputable def exculpCheckH2Bad (a : Salt) (h1 : SaltedTRSTag Issue G n → ZMod q) :
    ExculpCheckFn Salt Issue M G q n :=
  fun _ tag _ m₁ _ m₂ _ => do
    let a0₁Out ← ProbOracleComp.query (a, .inl (.inr (tag, m₁)))
    let a0₂Out ← ProbOracleComp.query (a, .inl (.inr (tag, m₂)))
    pure (decProp (a0₁Out.1 ≠ a0₂Out.1 ∧
      (h2SingleBad h1 tag a0₁Out.1 ∨ h2SingleBad h1 tag a0₂Out.1 ∨
        h2PairBad h1 tag a0₁Out.1 a0₂Out.1)))

/-- Good-event check: the fresh signature `(m, sig)` verifies, hits `h1 tag * pkStar` at `iStar`,
and admits no competing line from any `j != iStar`. -/
@[expose] public def exculpCheckGood (g : G) (a : Salt) (pkStar : G)
    (h1 : SaltedTRSTag Issue G n → ZMod q) : ExculpCheckFn Salt Issue M G q n :=
  fun log tag iStar m₁ sig₁ m₂ sig₂ => do
    let (m, sig) := if (tag, m₁) ∉ log then (m₁, sig₁) else (m₂, sig₂)
    let hOut ← ProbOracleComp.query (a, .inl (.inl tag))
    let a0Out ← ProbOracleComp.query (a, .inl (.inr (tag, m)))
    let cOut ← ProbOracleComp.query (a, .inr ⟨tag, m, sig.a1, trsCommitG g tag sig,
      trsCommitH hOut.1 a0Out.1 sig⟩)
    pure (decide (tag.ring iStar = pkStar ∧ cOut.2 = ∑ i, sig.chal i ∧
      trsTagPoint q a0Out.1 sig.a1 iStar = h1 tag • pkStar ∧
      (∀ j : Fin n, j ≠ iStar →
        trsLineEval q iStar j a0Out.1 (h1 tag • tag.ring j) ≠ h1 tag • pkStar) ∧
      (tag, m) ∉ log))

omit [DecidableEq Issue] [DecidableEq M] [DecidableEq G] in
private theorem binds_line_eq (hnq : n < q) {g : G} {h1t : ZMod q} {a0 a1 : G}
    {tag : SaltedTRSTag Issue G n} {i j : Fin n} {x : ZMod q}
    (hb : SaltedTRSBindsAt g (h1t • g) a0 tag a1 j x) :
    trsTagPoint q a0 a1 i = trsLineEval q i j a0 (h1t • tag.ring j) :=
  trsTagPoint_eq_lineEval hnq i j (by rw [hb.2, hb.1, smul_comm])

private theorem exculp_split_pointwise (hnq : n < q) (g : G) (a : Salt) (pkStar : G)
    (h1 : SaltedTRSTag Issue G n → ZMod q)
    (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (hH1 : ∀ tag, trsTagBase H a tag = h1 tag • g)
    (log : List (SaltedTRSTag Issue G n × M)) (tag : SaltedTRSTag Issue G n) (iStar : Fin n)
    (m₁ : M) (sig₁ : SaltedTRSSig G q n) (m₂ : M) (sig₂ : SaltedTRSSig G q n)
    (hwin : ProbComp.eval ((saltedTrsExculpCheck g a pkStar log tag iStar m₁ sig₁ m₂ sig₂).run
      fun d => pure (H d)) true = 1)
    (hu : ProbComp.eval ((exculpCheckUnbound g a log tag iStar m₁ sig₁ m₂ sig₂).run
      fun d => pure (H d)) true ≠ 1)
    (hh : ProbComp.eval ((exculpCheckH2Bad a h1 log tag iStar m₁ sig₁ m₂ sig₂).run
      fun d => pure (H d)) true ≠ 1) :
    ProbComp.eval ((exculpCheckGood g a pkStar h1 log tag iStar m₁ sig₁ m₂ sig₂).run
      fun d => pure (H d)) true = 1 := by
  have htrue (b : Bool) : (PMF.pure b true : ℝ≥0∞) = 1 ↔ b = true := by cases b <;> simp
  simp only [run_saltedTrsExculpCheck, exculpCheckUnbound, exculpCheckH2Bad, exculpCheckGood,
    saltedTrsVerify, saltedTrsTrace, run_bind, run_query, pure_bind, run_pure, ProbComp.eval_pure,
    trsTagBase, trsMsgBase, trsChal] at hwin hu hh hH1 ⊢
  rw [htrue] at hwin ⊢
  rw [ne_eq, htrue, Bool.not_eq_true, decProp_eq_false] at hu hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin ⊢
  push Not at hu hh
  obtain ⟨⟨⟨⟨⟨hpk, hinj⟩, hfresh⟩, hv₁⟩, hv₂⟩, htr⟩ := hwin
  have hv₁ := of_decide_eq_true hv₁; have hv₂ := of_decide_eq_true hv₂
  obtain ⟨ha0_ne, hsig_eq⟩ := eq_of_trace_accused hnq hinj hpk (of_decide_eq_true htr)
  obtain ⟨j₁, x₁, hb₁⟩ := hu.1 hv₁
  obtain ⟨j₂, x₂, hb₂⟩ := hu.2 hv₂
  rw [hH1] at hb₁ hb₂
  have hl₁ := binds_line_eq hnq (i := iStar) hb₁
  have hl₂ := binds_line_eq hnq (i := iStar) hb₂
  have hclean := hh ha0_ne
  have hj₁ : j₁ = iStar := by
    by_contra h1ne
    by_cases h2eq : j₂ = iStar
    · rw [h2eq, trsLineEval_self hnq] at hl₂
      exact hclean.1 ⟨iStar, j₁, h1ne, hl₁.symm.trans (hsig_eq.trans hl₂)⟩
    · exact hclean.2.2 ⟨iStar, j₁, j₂, h1ne, h2eq, hl₁.symm.trans (hsig_eq.trans hl₂)⟩
  have hj₂ : j₂ = iStar := by
    by_contra h2ne
    rw [hj₁, trsLineEval_self hnq] at hl₁
    exact hclean.2.1 ⟨iStar, j₂, h2ne, hl₂.symm.trans (hsig_eq.symm.trans hl₁)⟩
  rw [hj₁, trsLineEval_self hnq, hpk] at hl₁
  rw [hj₂, trsLineEval_self hnq, hpk] at hl₂
  by_cases hf₁ : (tag, m₁) ∉ log
  · simp only [hf₁]
    exact ⟨hpk, hv₁, hl₁, fun j hj heq => hclean.1 ⟨iStar, j, hj, by rwa [hpk]⟩, hf₁⟩
  · simp only [hf₁]
    exact ⟨hpk, hv₂, hl₂, fun j hj heq => hclean.2.1 ⟨iStar, j, hj, by rwa [hpk]⟩,
      hfresh.resolve_left hf₁⟩

/-- Three-way pointwise split for `saltedTrsExculpLoop` when `H_1(a, tag) = h1 tag * g`. -/
public theorem exculp_eval_le_three (hnq : n < q) (g : G) (a : Salt) (skStar : ZMod q)
    (h1 : SaltedTRSTag Issue G n → ZMod q)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) (qSign : ℕ)
    (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (hH1 : ∀ tag, trsTagBase H a tag = h1 tag • g) :
    ProbComp.eval ((saltedTrsExculpLoop g a skStar B qSign [] none).run fun d => pure (H d)) true ≤
      ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckUnbound g a) qSign [] none).run
        fun d => pure (H d)) true +
      ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckH2Bad a h1) qSign [] none).run
        fun d => pure (H d)) true +
      ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckGood g a (skStar • g) h1)
        qSign [] none).run fun d => pure (H d)) true := by
  rw [exculpLoopWith_eq_saltedTrsExculpLoop]
  refine eval_exculpLoopWith_le_three g a skStar B _ _ _ _ H
    (fun log tag iStar m₁ s₁ m₂ s₂ => ?_) qSign [] none
  have h01 (b : Bool) : (PMF.pure b true : ℝ≥0∞) = 0 ∨ PMF.pure b true = 1 := by cases b <;> simp
  by_cases h1w : ProbComp.eval ((saltedTrsExculpCheck g a (skStar • g) log tag iStar m₁ s₁ m₂
      s₂).run fun d => pure (H d)) true = 1
  · by_cases hu : ProbComp.eval ((exculpCheckUnbound g a log tag iStar m₁ s₁ m₂ s₂).run
        fun d => pure (H d)) true = 1
    · rw [h1w, hu]; exact le_self_add.trans le_self_add
    · by_cases hh : ProbComp.eval ((exculpCheckH2Bad a h1 log tag iStar m₁ s₁ m₂ s₂).run
          fun d => pure (H d)) true = 1
      · rw [h1w, hh]; exact le_add_self.trans le_self_add
      · rw [h1w, exculp_split_pointwise hnq g a (skStar • g) h1 H hH1 log tag iStar m₁ s₁ m₂ s₂
          h1w hu hh]
        exact le_add_self
  · rw [run_saltedTrsExculpCheck, ProbComp.eval_pure] at h1w ⊢
    rcases h01 _ with h0 | h1'
    · rw [h0]; exact zero_le
    · exact absurd h1' h1w

/-! ### Shared Lazy Single-Query Support Helper -/

omit [DecidableEq Issue] [DecidableEq M] [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G]
  [Fact q.Prime] in
private theorem exculp_latch_le {K V : Type} [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    (route : SaltedTRSDomain Salt Issue M G n →
      ProbOracleComp (fun _ : K => V) (SaltedTRSOut G q))
    (plant : (K → V) → SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (loop : SaltedTRSComp Salt Issue M G q n Bool) {Q : ℕ}
    (hsim : ∀ f, loop.run (fun d => pure (plant f d)) =
      (ProbOracleComp.simulate route loop).run fun k => pure (f k))
    (hroute : ∀ d, (route d).IsQueryBounded 1) (hloop : loop.IsQueryBounded Q)
    (bad : List (K × V) → K → V → Bool) {δ : ℕ → ℝ} (hδ : ∀ j, 0 ≤ δ j)
    (hclean : ∀ res c', (res, (c', false)) ∈ (ProbOracleComp.runWith (memoizeFreshLatch bad)
      (ProbOracleComp.simulate route loop) ([], false)).support → res = false)
    (hstep : ∀ c k, Pr[PMF.uniformOfFintype V, {v | bad c k v = true}] ≤ δ c.length) :
    Pr[(uniformOracle K V).bind fun f => ProbComp.eval (loop.run fun d => pure (plant f d))] ≤
      ∑ j ∈ Finset.range Q, δ j := by
  simp_rw [show ∀ f, ProbComp.eval (loop.run fun d => pure (plant f d)) =
    ProbComp.eval ((ProbOracleComp.simulate route loop).run fun k => pure (f k)) from
      fun f => congrArg ProbComp.eval (hsim f)]
  rw [bind_uniform_eq_memoize]
  exact (prob_memoize_le_of_latch_flag bad (fun r _ => r) _ hclean).trans
    (prob_memoizeFreshLatch_le bad hδ hstep _ (IsQueryBounded.simulate hroute hloop))

private theorem mem_of_lookup {K V : Type} [DecidableEq K] {c : List (K × V)} {k : K} {v : V}
    (h : c.lookup k = some v) : (k, v) ∈ c := by
  obtain ⟨_, _, heq, _⟩ := List.lookup_eq_some_iff.mp h
  exact heq ▸ List.mem_append_right _ List.mem_cons_self

omit [DecidableEq Issue] [DecidableEq M] in
private theorem runWith_exculpLoopWith_true_support {K V : Type} [DecidableEq K] [Fintype V]
    [Nonempty V] (route : SaltedTRSDomain Salt Issue M G n →
      ProbOracleComp (fun _ : K => V) (SaltedTRSOut G q))
    (g : G) (a : Salt) (skStar : ZMod q) (B : SaltedTRSExculpOnline Salt Issue M G State q n)
    (check : ExculpCheckFn Salt Issue M G q n) :
    ∀ r log st c c',
      (true, c') ∈ (ProbOracleComp.runWith (memoize fun _ : K => PMF.uniformOfFintype V)
        (ProbOracleComp.simulate route (exculpLoopWith g a skStar B check r log st)) c).support →
      ∃ c₀ log' tag iStar m₁ s₁ m₂ s₂,
        (true, c') ∈ (ProbOracleComp.runWith (memoize fun _ : K => PMF.uniformOfFintype V)
          (ProbOracleComp.simulate route (check log' tag iStar m₁ s₁ m₂ s₂)) c₀).support
  | 0, log, st, c, c', hmem => by
    simp only [exculpLoopWith, ProbOracleComp.simulate_bind, ProbOracleComp.runWith_bind,
      PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨act, c₁⟩, -, hrest⟩ := hmem
    cases act with
    | sign =>
      simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq, Bool.true_eq_false, false_and] at hrest
    | frame tag iStar m₁ s₁ m₂ s₂ => exact ⟨c₁, log, tag, iStar, m₁, s₁, m₂, s₂, hrest⟩
  | r + 1, log, st, c, c', hmem => by
    simp only [exculpLoopWith, ProbOracleComp.simulate_bind, ProbOracleComp.runWith_bind,
      PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨act, c₁⟩, -, hrest⟩ := hmem
    cases act with
    | frame tag iStar m₁ s₁ m₂ s₂ => exact ⟨c₁, log, tag, iStar, m₁, s₁, m₂, s₂, hrest⟩
    | sign tag iStar m st' =>
      dsimp only at hrest; split_ifs at hrest
      · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.runWith_bind,
          PMF.mem_support_bind_iff] at hrest
        obtain ⟨⟨sig, c₂⟩, -, hrec⟩ := hrest
        exact runWith_exculpLoopWith_true_support route g a skStar B check r _ _ c₂ c' hrec
      · simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq, Bool.true_eq_false, false_and] at hrest

private theorem mem_fst_of_two_memoize {K V : Type} [DecidableEq K] [Fintype V] [Nonempty V]
    {k₁ k₂ : K} {c₀ c₁ c₂ : List (K × V)} {v₁ v₂ : V}
    (h₁ : (v₁, c₁) ∈ (memoize (fun _ : K => PMF.uniformOfFintype V) k₁ c₀).support)
    (h₂ : (v₂, c₂) ∈ (memoize (fun _ : K => PMF.uniformOfFintype V) k₂ c₁).support) :
    (k₁, v₁) ∈ c₂ := by
  cases hl : c₁.lookup k₂ with
  | some w =>
    rw [memoize_of_some _ _ _ _ hl, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at h₂
    rw [h₂.2]; exact mem_of_lookup (mem_support_memoize_single h₁)
  | none =>
    rw [memoize_of_none _ _ _ hl, PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at h₂
    obtain ⟨w, -, hw⟩ := h₂
    rw [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hw
    rw [hw.2]; exact List.mem_cons_of_mem _ (mem_of_lookup (mem_support_memoize_single h₁))

/-! ### Bad-Event 1: Unbound-Signature Bound -/

private theorem exculp_unbound_clean_false [DecidableEq Salt] (g : G) (a : Salt) (skStar : ZMod q)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) (qSign : ℕ)
    (res : Bool) (c' : List (SaltedTRSChalQuery Issue M G n × ZMod q))
    (hmem : (res, (c', false)) ∈ (ProbOracleComp.runWith
      (memoizeFreshLatch fun (_ : List _) => isUnboundHit g Hbase a)
      (ProbOracleComp.simulate (routeChalSnd a Hbase f₁)
        (exculpLoopWith g a skStar B (exculpCheckUnbound g a) qSign [] none))
      ([], false)).support) : res = false := by
  have hclean := mem_support_memoizeFreshLatch_inv (fun (_ : List _) => isUnboundHit g Hbase a)
    (fun c => ∀ p ∈ c, isUnboundHit g Hbase a p.1 p.2 = false)
    (fun _ _ _ hc _ hbf _ hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hbf) (hc _))
    _ [] false (fun _ _ hp => absurd hp List.not_mem_nil) hmem
  have hdrop : (res, c') ∈ (ProbOracleComp.runWith
      (memoize fun _ => PMF.uniformOfFintype (ZMod q))
      (ProbOracleComp.simulate (routeChalSnd a Hbase f₁)
        (exculpLoopWith g a skStar B (exculpCheckUnbound g a) qSign [] none)) []).support := by
    rw [← runWith_memoizeFreshLatch_map_drop _ _ [] false, PMF.mem_support_map_iff]
    exact ⟨(res, (c', false)), hmem, rfl⟩
  cases res with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨c₀, _, tag, _, m₁, s₁, m₂, s₂, hchk⟩ :=
      runWith_exculpLoopWith_true_support _ g a skStar B _ qSign [] none [] c' hdrop
    simp only [exculpCheckUnbound, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      routeChalSnd, ↓reduceIte, ProbOracleComp.simulate_pure, pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, pmf_norm, PMF.mem_support_bind_iff, Prod.map, id_eq] at hchk
    obtain ⟨⟨v₁, c₁⟩, hv₁, ⟨v₂, _⟩, hv₂, hres⟩ := hchk
    rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hres
    obtain ⟨hb, rfl⟩ := hres
    have hit (m : M) (s : SaltedTRSSig G q n) (v : ZMod q) (ch : SaltedTRSChalQuery Issue M G n)
        (hch : ch = ⟨tag, m, s.a1, trsCommitG g tag s, trsCommitH (Hbase (a, .inl (.inl tag))).1
          (Hbase (a, .inl (.inr (tag, m)))).1 s⟩) (hlu : (ch, v) ∈ c') (hc : v = ∑ i, s.chal i)
        (hnb : ¬ SaltedTRSBinds q g (Hbase (a, .inl (.inl tag))).1
          (Hbase (a, .inl (.inr (tag, m)))).1 tag s.a1) : False := by
      have ht : isUnboundHit g Hbase a ch v = true := by
        subst hch
        simp only [isUnboundHit, decide_eq_true_eq]
        exact ⟨hnb, s.chal, s.resp, hc.symm, rfl, rfl⟩
      exact Bool.noConfusion (ht.symm.trans (hclean _ hlu))
    rcases decProp_eq_true.mp hb.symm with ⟨hc, hnb⟩ | ⟨hc, hnb⟩
    · exact hit m₁ s₁ v₁ _ rfl (mem_fst_of_two_memoize hv₁ hv₂) hc hnb
    · exact hit m₂ s₂ v₂ _ rfl (mem_of_lookup (mem_support_memoize_single hv₂)) hc hnb

/-- Adaptive unbound-signature bound for exculpability (`<= Q / q`). -/
public theorem exculp_unbound_le [DecidableEq Salt] [Fintype Issue] [Fintype M] [Fintype G]
    {T : ℕ} (g : G) (a : Salt)
    (skStar : ZMod q) (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    {B : SaltedTRSExculpOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    (qSign : ℕ) :
    Pr[(uniformOracle (SaltedTRSChalQuery Issue M G n) (ZMod q)).bind fun f₂ =>
      ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckUnbound g a) qSign [] none).run
        fun d => pure (plantChal a Hbase f₁ f₂ d))] ≤
      (((qSign + 1) * T + 3 * qSign + 5 : ℕ) : ℝ) / (q : ℝ) := by
  refine (exculp_latch_le (routeChalSnd a Hbase f₁) (plantChal a Hbase f₁) _
    (fun f₂ => (run_simulate_routeChalSnd a Hbase f₁ f₂ _).symm)
    (fun d => by
      rcases d with ⟨a', _ | ch⟩
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
      · by_cases ha : a' = a
        · simp only [routeChalSnd, ha, ↓reduceIte, map_eq_pure_bind]
          exact ((IsQueryBounded.query ch).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        · simpa only [routeChalSnd, ha, ↓reduceIte] using
            (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1))
    (isQueryBounded_exculpLoopWith g a skStar hB (fun _ _ _ _ _ _ _ =>
      ((IsQueryBounded.query _).bind fun _ => (IsQueryBounded.query _).bind fun _ =>
        (IsQueryBounded.query _).bind fun _ => (IsQueryBounded.query _).bind fun _ =>
          (IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega))
      qSign [] none)
    _ (δ := fun _ => 1 / (q : ℝ)) (fun _ => by positivity)
    (exculp_unbound_clean_false g a skStar Hbase f₁ B qSign)
    (fun _ ch => prob_isUnboundHit_le g Hbase a ch)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]

/-! ### Bad-Event 2: `H_2` Line-Collision Bound -/

private noncomputable def h2BadInsert (h1 : SaltedTRSTag Issue G n → ZMod q)
    (cache : List ((SaltedTRSTag Issue G n × M) × G)) (km : SaltedTRSTag Issue G n × M)
    (v : G) : Bool :=
  decProp (h2SingleBad h1 km.1 v ∨
    ∃ p ∈ cache, let ((tag, _), pv) := p; tag = km.1 ∧ h2PairBad h1 km.1 v pv)

private def H2Clean (h1 : SaltedTRSTag Issue G n → ZMod q) :
    List ((SaltedTRSTag Issue G n × M) × G) → Prop
  | [] => True
  | ((tag, _), pv) :: rest => ¬ h2SingleBad h1 tag pv ∧
      (∀ r ∈ rest, let ((rtag, _), rv) := r; rtag = tag → ¬ h2PairBad h1 tag pv rv) ∧
      H2Clean h1 rest

omit [DecidableEq Issue] [DecidableEq M] [DecidableEq G] in
private theorem h2Clean_single {h1 : SaltedTRSTag Issue G n → ZMod q} :
    ∀ {c : List ((SaltedTRSTag Issue G n × M) × G)}, H2Clean h1 c →
      ∀ {tag m pv}, ((tag, m), pv) ∈ c → ¬ h2SingleBad h1 tag pv
  | [], _, _, _, _, hm => absurd hm List.not_mem_nil
  | ((_, _), _) :: _, ⟨hs, _, hrest⟩, _, _, _, hm =>
    (List.mem_cons.mp hm).elim (fun h => by cases h; exact hs) (h2Clean_single hrest)

omit [DecidableEq Issue] [DecidableEq M] [DecidableEq G] in
private theorem h2Clean_not_bad {h1 : SaltedTRSTag Issue G n → ZMod q} :
    ∀ {c : List ((SaltedTRSTag Issue G n × M) × G)}, H2Clean h1 c →
      ∀ {tag m₁ m₂ v₁ v₂}, ((tag, m₁), v₁) ∈ c → ((tag, m₂), v₂) ∈ c → v₁ ≠ v₂ →
        ¬ (h2SingleBad h1 tag v₁ ∨ h2SingleBad h1 tag v₂ ∨ h2PairBad h1 tag v₁ v₂)
  | [], _, _, _, _, _, _, h1m, _, _ => absurd h1m List.not_mem_nil
  | ((_, _), _) :: _, ⟨hs, hp, hrest⟩, _, _, _, _, _, h1m, h2m, hne => by
    rcases List.mem_cons.mp h1m with h1' | h1r <;> rcases List.mem_cons.mp h2m with h2' | h2r
    · cases h1'; cases h2'; exact absurd rfl hne
    · cases h1'
      exact fun h => h.elim hs fun h' => h'.elim (h2Clean_single hrest h2r) (hp _ h2r rfl)
    · cases h2'
      have hsym : ∀ {t a b}, h2PairBad h1 t a b → h2PairBad h1 t b a :=
        fun ⟨i, j₁, j₂, a1, a2, heq⟩ => ⟨i, j₂, j₁, a2, a1, heq.symm⟩
      exact fun h => h.elim (h2Clean_single hrest h1r) fun h' =>
        h'.elim hs fun hpb => hp _ h1r rfl (hsym hpb)
    · exact h2Clean_not_bad hrest h1r h2r hne

private theorem card_filter_lineEval_le [Fintype G] (hnq : n < q) {i j : Fin n} (hji : j ≠ i)
    (y z : G) :
    (Finset.univ.filter fun v : G => trsLineEval q i j v y = z).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro v₁ hv₁ v₂ hv₂
  exact trsLineEval_injective_left hnq hji.symm y
    ((Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm)

omit [DecidableEq Issue] [DecidableEq M] [DecidableEq G] in
private theorem prob_h2BadInsert_le [Fintype G] (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) (h1 : SaltedTRSTag Issue G n → ZMod q)
    (cache : List ((SaltedTRSTag Issue G n × M) × G)) (km : SaltedTRSTag Issue G n × M) :
    Pr[PMF.uniformOfFintype G, {v | h2BadInsert h1 cache km v = true}] ≤
      ((n * n + cache.length * (n * n * n) : ℕ) : ℝ) / (q : ℝ) := by
  classical
  have hGcard : Fintype.card G = q := by
    rw [← Fintype.card_congr (Equiv.ofBijective _ hg), ZMod.card]
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype, hGcard, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  let S₁ : Finset G := (Finset.univ.filter fun p : Fin n × Fin n => p.2 ≠ p.1).biUnion fun p =>
    Finset.univ.filter fun v => trsLineEval q p.1 p.2 v (h1 km.1 • km.1.ring p.2) =
      h1 km.1 • km.1.ring p.1
  let S₂ : Finset G := (cache.toFinset ×ˢ (Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
    let (i, j₁, j₂) := t; j₁ ≠ i ∧ j₂ ≠ i)).biUnion fun ⟨p, i, j₁, j₂⟩ =>
      Finset.univ.filter fun v => trsLineEval q i j₁ v (h1 km.1 • km.1.ring j₁) =
        trsLineEval q i j₂ p.2 (h1 km.1 • km.1.ring j₂)
  have hsub : ({x : G | x ∈ {v | h2BadInsert h1 cache km v = true}} : Finset G) ⊆ S₁ ∪ S₂ := by
    intro v hv
    rw [Finset.mem_union]
    rcases decProp_eq_true.mp (Finset.mem_filter.mp hv).2 with
        ⟨i, j, hji, heq⟩ | ⟨⟨⟨pt, pm⟩, pv⟩, hp, _, i, j₁, j₂, h1', h2', heq⟩
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨(i, j), by simp [hji], by simp [heq]⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr
        ⟨(((pt, pm), pv), i, j₁, j₂), by simp [hp, h1', h2'], by simp [heq]⟩)
  have hc₁ : S₁.card ≤ n * n := (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p hp =>
    card_filter_lineEval_le hnq (Finset.mem_filter.mp hp).2 _ _)).trans
    (by simpa [Finset.sum_const] using (Finset.card_filter_le _ _).trans_eq (by simp))
  have hc₂ : S₂.card ≤ cache.length * (n * n * n) := by
    refine (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum (g := fun _ => 1) fun x hx => ?_)).trans ?_
    · rcases x with ⟨_, i, j₁, j₂⟩
      exact card_filter_lineEval_le hnq
        (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2.1 _ _
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product]
    exact Nat.mul_le_mul (List.toFinset_card_le cache)
      ((Finset.card_filter_le _ _).trans_eq (by simp [mul_assoc]))
  exact_mod_cast (Finset.card_le_card hsub).trans
    ((Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hc₁ hc₂))

private theorem exculp_h2Bad_clean_false [Fintype G] [DecidableEq Salt]
    (g : G) (a : Salt) (skStar : ZMod q)
    (H' : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 : SaltedTRSTag Issue G n → ZMod q) (h2s : SaltedTRSTag Issue G n × M → ZMod q)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) (qSign : ℕ)
    (res : Bool) (c' : List ((SaltedTRSTag Issue G n × M) × G))
    (hmem : (res, (c', false)) ∈ (ProbOracleComp.runWith (memoizeFreshLatch (h2BadInsert h1))
      (ProbOracleComp.simulate (routeMsgFst a H' h2s)
        (exculpLoopWith g a skStar B (exculpCheckH2Bad a h1) qSign [] none))
      ([], false)).support) : res = false := by
  have hclean := mem_support_memoizeFreshLatch_inv (h2BadInsert h1) (H2Clean h1)
    (fun _ ⟨tag, m⟩ _ hc _ hbf => by
      simp only [h2BadInsert, decProp_eq_false, not_or, not_exists, not_and] at hbf
      exact ⟨hbf.1, fun ⟨⟨rt, rm⟩, rv⟩ hr => hbf.2 _ hr, hc⟩)
    _ [] false (fun _ => trivial) hmem
  have hdrop : (res, c') ∈ (ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype G)
      (ProbOracleComp.simulate (routeMsgFst a H' h2s)
        (exculpLoopWith g a skStar B (exculpCheckH2Bad a h1) qSign [] none)) []).support := by
    rw [← runWith_memoizeFreshLatch_map_drop _ _ [] false, PMF.mem_support_map_iff]
    exact ⟨(res, (c', false)), hmem, rfl⟩
  cases res with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨c₀, _, tag, _, m₁, _, m₂, _, hchk⟩ :=
      runWith_exculpLoopWith_true_support _ g a skStar B _ qSign [] none [] c' hdrop
    simp only [exculpCheckH2Bad, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      routeMsgFst, ↓reduceIte, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      pmf_norm, PMF.mem_support_bind_iff, Prod.map, id_eq] at hchk
    obtain ⟨⟨v₁, _⟩, hv₁, ⟨v₂, _⟩, hv₂, hres⟩ := hchk
    rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hres
    obtain ⟨hb, rfl⟩ := hres
    obtain ⟨hne, hbad⟩ := decProp_eq_true.mp hb.symm
    exact h2Clean_not_bad hclean (mem_fst_of_two_memoize hv₁ hv₂)
      (mem_of_lookup (mem_support_memoize_single hv₂)) hne hbad

/-- Adaptive `H_2` line-collision bound for exculpability: `<= Q * (n^2 + Q * n^3) / q`. -/
public theorem exculp_h2Bad_le [Fintype Issue] [Fintype M] [Fintype G] [DecidableEq Salt]
    (hnq : n < q) {g : G} (hg : Function.Bijective fun w : ZMod q => w • g) {T : ℕ}
    (a : Salt) (skStar : ZMod q) (H' : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 : SaltedTRSTag Issue G n → ZMod q) (h2s : SaltedTRSTag Issue G n × M → ZMod q)
    {B : SaltedTRSExculpOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    (qSign : ℕ) :
    let Q := (qSign + 1) * T + 3 * qSign + 5
    Pr[(uniformOracle (SaltedTRSTag Issue G n × M) G).bind fun h2 =>
      ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckH2Bad a h1) qSign [] none).run
        fun d => pure (plantMsg a H' h2 h2s d))] ≤
      ((Q * (n * n + Q * (n * n * n)) : ℕ) : ℝ) / (q : ℝ) := by
  intro Q
  refine (exculp_latch_le (routeMsgFst a H' h2s)
    (fun h2 => plantMsg a H' h2 h2s) _ (fun h2 => (run_simulate_routeMsgFst a H' h2 h2s _).symm)
    (fun d => by
      rcases d with ⟨a', (_ | km) | _⟩
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
      · by_cases ha : a' = a
        · simp only [routeMsgFst, ha, ↓reduceIte, map_eq_pure_bind]
          exact ((IsQueryBounded.query km).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        · simp only [routeMsgFst, ha, ↓reduceIte]
          exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1))
    (isQueryBounded_exculpLoopWith g a skStar hB (check := exculpCheckH2Bad a h1)
      (fun _ _ _ _ _ _ _ => ((IsQueryBounded.query _).bind fun _ =>
        (IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega))
      qSign [] none)
    (h2BadInsert h1) (δ := fun j => ((n * n + j * (n * n * n) : ℕ) : ℝ) / (q : ℝ))
    (fun _ => by positivity) (exculp_h2Bad_clean_false g a skStar H' h1 h2s B qSign)
    (fun c km => prob_h2BadInsert_le hnq hg h1 c km)).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => ((n * n + Q * (n * n * n) : ℕ) : ℝ) / (q : ℝ))
    fun j hj => div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Finset.mem_range.mp hj).le) _)) (Nat.cast_nonneg _)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc, Nat.cast_mul]

end ExculpSplit

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
