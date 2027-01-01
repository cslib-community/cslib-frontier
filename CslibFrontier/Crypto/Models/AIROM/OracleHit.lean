/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Query-Hitting Machinery for Deterministic Random Oracles

Shared `StateT Bool` oracle-query instrumentation for `ProbOracleComp (fun _ : D => R) α` against
deterministic oracles `H : D → R`:

* `Cslib.Crypto.AIROM.flagOracle`, `Cslib.Crypto.AIROM.evalHitCont`,
  `Cslib.Crypto.AIROM.evalHit`: record whether any query satisfies a predicate `bad : D → Prop`,
  short-circuiting to `true` on hit and continuing with `next` otherwise.
* `Cslib.Crypto.AIROM.prob_run_bind_le_add_evalHitCont`: one-sided bound comparing `p >>= c₁` on
  `H'` against `p >>= c₂` on `H` when `H'` agrees with `H` outside `bad`.
* `Cslib.Crypto.AIROM.abs_prob_run_sub_le_evalHit`: two-sided distance between runs of a Boolean
  program on oracles agreeing outside `bad`.
* `Cslib.Crypto.AIROM.prob_evalHit_le_sum_singleton`: union bound reducing hitting a finite set
  `bad : Finset D` to singleton slots.
* `Cslib.Crypto.AIROM.sum_prob_evalHitCont_le`, `Cslib.Crypto.AIROM.sum_prob_evalHit_le`:
  budget bounds across any finite family of pairwise-disjoint query predicates.
-/

public section

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-- Oracle transformer running deterministic oracle `H` while recording in a `Bool` state whether
any query satisfies `bad`. -/
@[expose] def flagOracle {D R : Type} (H : D → R) (bad : D → Prop) [DecidablePred bad] :
    D → StateT Bool ProbComp R :=
  fun q s => pure (H q, s || decide (bad q))

/-- Run `p` against deterministic oracle `H` starting with flag `s`, returning `true` if any
query satisfies `bad` (or `s = true`) and otherwise continuing with `next` on the return value. -/
@[expose] noncomputable def evalHitCont {D R α : Type}
    (H : D → R) (bad : D → Prop) [DecidablePred bad] (s : Bool)
    (p : ProbOracleComp (fun _ : D => R) α) (next : α → ProbComp Bool) : ProbComp Bool :=
  (ProbOracleComp.runState p (flagOracle H bad)).run s >>=
    fun vh => if vh.2 then pure true else next vh.1

/-- Run Boolean program `p` against deterministic oracle `H` starting with flag `s`, returning
whether any query satisfies `bad` (ignoring `p`'s Boolean return value). -/
noncomputable abbrev evalHit {D R : Type}
    (H : D → R) (bad : D → Prop) [DecidablePred bad] (s : Bool)
    (p : ProbOracleComp (fun _ : D => R) Bool) : ProbComp Bool :=
  evalHitCont H bad s p fun _ => pure false

/-- Evaluating `evalHitCont` on `pure v` returns `true` when `s = true` and `next v` otherwise. -/
@[simp] theorem evalHitCont_pure {D R α : Type} (H : D → R) (bad : D → Prop) [DecidablePred bad]
    (s : Bool) (v : α) (next : α → ProbComp Bool) :
    evalHitCont H bad s (pure v) next = if s then pure true else next v := by
  simp [evalHitCont, runState_pure]

/-- Unfold a deterministic oracle query `Sum.inr q` inside `evalHitCont`. -/
theorem evalHitCont_query_inr {D R α : Type} (H : D → R) (bad : D → Prop) [DecidablePred bad]
    (s : Bool) (q : D) (cont : R → ProbOracleComp (fun _ : D => R) α)
    (next : α → ProbComp Bool) :
    evalHitCont H bad s (OracleComp.query (Sum.inr q) >>= cont) next =
      evalHitCont H bad (s || decide (bad q)) (cont (H q)) next := by
  change evalHitCont H bad s (ProbOracleComp.query q >>= cont) next = _
  rw [evalHitCont, runState_bind, runState_query, evalHitCont]
  congr 1

/-- Unfold a coin-flip query `Sum.inl m` inside `Pr[evalHitCont ...]`. -/
theorem prob_evalHitCont_inl {D R α : Type} (H : D → R) (bad : D → Prop) [DecidablePred bad]
    (s : Bool) (m : ℕ) (cont : Fin (m + 1) → ProbOracleComp (fun _ : D => R) α)
    (next : α → ProbComp Bool) :
    Pr[evalHitCont H bad s (OracleComp.query (Sum.inl m) >>= cont) next] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[evalHitCont H bad s (cont c) next] := by
  have heq : evalHitCont H bad s (OracleComp.query (Sum.inl m) >>= cont) next =
      ProbComp.unifFin m >>= fun c => evalHitCont H bad s (cont c) next := by
    simp only [evalHitCont, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
  rw [← Finset.mul_sum]

/-- Once the hit flag is `true`, `evalHitCont` always accepts with probability `1`. -/
@[simp] theorem prob_evalHitCont_true {D R α : Type} (H : D → R) (bad : D → Prop)
    [DecidablePred bad] (p : ProbOracleComp (fun _ : D => R) α) (next : α → ProbComp Bool) :
    Pr[evalHitCont H bad true p next] = 1 := by
  induction p using OracleComp.induction with
  | pure _ => simp
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[evalHitCont H bad true (OracleComp.query (Sum.inl m) >>= cont) next] = 1
      rw [prob_evalHitCont_inl]
      simp_rw [ih]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by positivity)
    | inr q =>
      change Pr[evalHitCont H bad true (OracleComp.query (Sum.inr q) >>= cont) next] = 1
      rw [evalHitCont_query_inr, Bool.true_or]
      exact ih (H q)

/-- Acceptance probability of `evalHitCont` from flag `false` on an oracle query `Sum.inr q`. -/
theorem prob_evalHitCont_inr {D R α : Type} (H : D → R) (bad : D → Prop) [DecidablePred bad]
    (q : D) (cont : R → ProbOracleComp (fun _ : D => R) α) (next : α → ProbComp Bool) :
    Pr[evalHitCont H bad false (OracleComp.query (Sum.inr q) >>= cont) next] =
      if bad q then 1 else Pr[evalHitCont H bad false (cont (H q)) next] := by
  rw [evalHitCont_query_inr, Bool.false_or]
  by_cases h : bad q <;> simp [h]

/-- If `H'` agrees with `H` outside `bad`, running `p >>= c1` on `H'` exceeds running `p >>= c2`
on `H` by at most the probability that `p` queries `bad` (or continues with `h` if not). -/
theorem prob_run_bind_le_add_evalHitCont {D R α : Type}
    (H H' : D → R) (bad : D → Prop) [DecidablePred bad]
    (hag : ∀ q, ¬ bad q → H' q = H q)
    {p : ProbOracleComp (fun _ : D => R) α}
    (c₁ c₂ : α → ProbOracleComp (fun _ : D => R) Bool) (h : α → ProbComp Bool)
    (hbase : ∀ v, Pr[(c₁ v).run fun x => pure (H' x)] ≤
      Pr[(c₂ v).run fun x => pure (H x)] + Pr[h v]) :
    Pr[(p >>= c₁).run fun x => pure (H' x)] ≤
      Pr[(p >>= c₂).run fun x => pure (H x)] + Pr[evalHitCont H bad false p h] := by
  induction p using OracleComp.induction with
  | pure v => simpa using hbase v
  | query_bind q cont ih =>
    change Pr[ProbOracleComp.run ((OracleComp.query q >>= cont) >>= c₁) _] ≤
      Pr[ProbOracleComp.run ((OracleComp.query q >>= cont) >>= c₂) _] +
        Pr[evalHitCont H bad false (OracleComp.query q >>= cont) h]
    cases q with
    | inl m =>
      rw [bind_assoc, prob_run_query_inl, bind_assoc, prob_run_query_inl, prob_evalHitCont_inl,
        ← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)
    | inr q =>
      rw [bind_assoc, prob_run_query_inr, bind_assoc, prob_run_query_inr, prob_evalHitCont_inr]
      by_cases hq : bad q
      · rw [ite_eq_left hq]
        exact (Probability.PMF.toReal_apply_le_one _ _).trans
          (le_add_of_nonneg_of_le ENNReal.toReal_nonneg le_rfl)
      · rw [ite_eq_right hq, hag q hq]
        exact ih (H q)

/-- Difference between runs on oracles agreeing outside `bad` is bounded by hitting `bad`. -/
theorem abs_prob_run_sub_le_evalHit {D R : Type}
    (H H' : D → R) (bad : D → Prop) [DecidablePred bad]
    (hag : ∀ q, ¬ bad q → H' q = H q) (p : ProbOracleComp (fun _ : D => R) Bool) :
    |Pr[ProbOracleComp.run p fun q => pure (H' q)] -
      Pr[ProbOracleComp.run p fun q => pure (H q)]| ≤ Pr[evalHit H bad false p] := by
  induction p using OracleComp.induction with
  | pure _ => simp
  | query_bind q cont ih =>
    change |Pr[ProbOracleComp.run (OracleComp.query q >>= cont) _] -
      Pr[ProbOracleComp.run (OracleComp.query q >>= cont) _]| ≤
      Pr[evalHit H bad false (OracleComp.query q >>= cont)]
    cases q with
    | inl m =>
      rw [prob_run_query_inl, prob_run_query_inl, evalHit, prob_evalHitCont_inl, ← mul_sub,
        abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ih c))
        (by positivity)
    | inr q =>
      rw [prob_run_query_inr, prob_run_query_inr, evalHit, prob_evalHitCont_inr]
      by_cases hq : bad q
      · rw [ite_eq_left hq]
        simpa only [Game.coe_advantage, Game.coe_succProbability] using
          NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)
      · rw [ite_eq_right hq, hag q hq]
        exact ih (H q)

/-- Union bound reducing hitting a finite set `bad` to hitting singleton slots. -/
theorem prob_evalHit_le_sum_singleton {D R : Type} [DecidableEq D]
    (H : D → R) (bad : Finset D) (p : ProbOracleComp (fun _ : D => R) Bool) :
    Pr[evalHit H (· ∈ bad) false p] ≤ ∑ q ∈ bad, Pr[evalHit H (· = q) false p] := by
  induction p using OracleComp.induction with
  | pure _ => simp [evalHit]
  | query_bind q₀ cont ih =>
    change Pr[evalHit H (· ∈ bad) false (OracleComp.query q₀ >>= cont)] ≤
      ∑ q ∈ bad, Pr[evalHit H (· = q) false (OracleComp.query q₀ >>= cont)]
    cases q₀ with
    | inl m =>
      have hinl (P : D → Prop) [DecidablePred P] :
          Pr[evalHit H P false (OracleComp.query (Sum.inl m) >>= cont)] =
            ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[evalHit H P false (cont c)] :=
        prob_evalHitCont_inl H P false m cont _
      rw [hinl (· ∈ bad), show ∑ q ∈ bad, _ =
        ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), ∑ q ∈ bad, Pr[evalHit H (· = q) false (cont c)] by
          simp_rw [hinl]
          rw [← Finset.mul_sum, Finset.sum_comm]]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)
    | inr q₀ =>
      rw [evalHit, prob_evalHitCont_inr]
      by_cases hq : q₀ ∈ bad
      · rw [ite_eq_left hq]
        have hterm : Pr[evalHit H (· = q₀) false (OracleComp.query (Sum.inr q₀) >>= cont)] = 1 := by
          change Pr[evalHitCont H (· = q₀) false (OracleComp.query (Sum.inr q₀) >>= cont) _] = 1
          rw [prob_evalHitCont_inr, ite_eq_left rfl]
        linarith [Finset.single_le_sum
          (f := fun q => Pr[evalHit H (· = q) false (OracleComp.query (Sum.inr q₀) >>= cont)])
          (fun _ _ => ENNReal.toReal_nonneg) hq]
      · rw [ite_eq_right hq]
        refine (ih (H q₀)).trans_eq (Finset.sum_congr rfl fun q hq' => ?_)
        rw [evalHit, prob_evalHitCont_inr, ite_eq_right fun (h : q₀ = q) => hq (h ▸ hq')]

/-- Difference between runs on oracles agreeing outside the image of `g` is bounded by the sum
of singleton hitting probabilities over `Finset.univ`. -/
theorem abs_prob_run_sub_le_sum_evalHit_image {D R ι : Type} [Fintype ι] [DecidableEq D]
    (H H' : D → R) (g : ι → D) (hag : ∀ q, (∀ i, q ≠ g i) → H' q = H q)
    (p : ProbOracleComp (fun _ : D => R) Bool) :
    |Pr[ProbOracleComp.run p fun q => pure (H' q)] -
      Pr[ProbOracleComp.run p fun q => pure (H q)]| ≤
      ∑ i : ι, Pr[evalHit H (· = g i) false p] :=
  (abs_prob_run_sub_le_evalHit H H' (· ∈ Finset.univ.image g) (fun q hq =>
    hag q fun i hi => hq (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)) p).trans <|
    (prob_evalHit_le_sum_singleton H (Finset.univ.image g) p).trans <|
      Finset.sum_image_le_of_nonneg (f := fun q => Pr[evalHit H (· = q) false p])
        fun _ _ => ENNReal.toReal_nonneg

/-- Sum of hitting probabilities across pairwise-disjoint query predicates `bad i` is bounded by
the continuation budget `C` plus the query budget `n`. -/
theorem sum_prob_evalHitCont_le {D R α ι : Type} [Fintype ι]
    (H : D → R) (bad : ι → D → Prop) [∀ i, DecidablePred (bad i)]
    (hdisj : ∀ q i j, bad i q → bad j q → i = j)
    {p : ProbOracleComp (fun _ : D => R) α} {n : ℕ} (hp : p.IsQueryBounded n)
    (next : ι → α → ProbComp Bool) {C : ℝ} (hnext : ∀ v, ∑ i : ι, Pr[next i v] ≤ C) :
    ∑ i : ι, Pr[evalHitCont H (bad i) false p (next i)] ≤ C + (n : ℝ) := by
  classical
  induction hp with
  | pure v m =>
    have h := hnext v
    have hrew (i : ι) : Pr[evalHitCont H (bad i) false (pure v) (next i)] = Pr[next i v] := by
      simp [evalHitCont, runState_pure]
    simp_rw [hrew]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      have hrew (i : ι) : Pr[evalHitCont H (bad i) false (OracleComp.query (Sum.inl d) >>= cont)
          (next i)] = ((d + 1 : ℕ) : ℝ)⁻¹ *
            ∑ c : Fin (d + 1), Pr[evalHitCont H (bad i) false (cont c) (next i)] :=
        prob_evalHitCont_inl H (bad i) false d cont (next i)
      rw [Finset.sum_congr rfl fun i _ => hrew i, ← Finset.mul_sum, Finset.sum_comm]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      simp only [Sum.elim_inr]
      have hrew (i : ι) : Pr[evalHitCont H (bad i) false (OracleComp.query (Sum.inr q) >>= cont)
          (next i)] = if bad i q then 1 else
            Pr[evalHitCont H (bad i) false (cont (H q)) (next i)] :=
        prob_evalHitCont_inr H (bad i) q cont (next i)
      rw [Finset.sum_congr rfl fun i _ => hrew i]
      by_cases hhit : ∃ i₀ : ι, bad i₀ q
      · obtain ⟨i₀, hi₀⟩ := hhit
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ite_eq_left hi₀]
        have hrest : ∑ i ∈ Finset.univ.erase i₀,
            (if bad i q then (1 : ℝ) else Pr[evalHitCont H (bad i) false (cont (H q)) (next i)]) ≤
            C + (m : ℝ) := by
          calc _ = ∑ i ∈ Finset.univ.erase i₀,
                Pr[evalHitCont H (bad i) false (cont (H q)) (next i)] :=
                Finset.sum_congr rfl fun i hi => ite_eq_right fun hbi =>
                  Finset.ne_of_mem_erase hi (hdisj q i i₀ hbi hi₀)
            _ ≤ ∑ i : ι, Pr[evalHitCont H (bad i) false (cont (H q)) (next i)] :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
            _ ≤ C + (m : ℝ) := ih (H q)
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      · push Not at hhit
        calc ∑ i : ι, (if bad i q then (1 : ℝ) else
              Pr[evalHitCont H (bad i) false (cont (H q)) (next i)])
            = ∑ i : ι, Pr[evalHitCont H (bad i) false (cont (H q)) (next i)] :=
              Finset.sum_congr rfl fun i _ => ite_eq_right (hhit i)
          _ ≤ C + (m : ℝ) := ih (H q)
          _ ≤ C + ((m + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_one]
            linarith

/-- Sum of hitting probabilities across pairwise-disjoint query predicates `bad i` is bounded by
the query budget `n`. -/
theorem sum_prob_evalHit_le {D R ι : Type} [Fintype ι]
    (H : D → R) (bad : ι → D → Prop) [∀ i, DecidablePred (bad i)]
    (hdisj : ∀ q i j, bad i q → bad j q → i = j)
    {p : ProbOracleComp (fun _ : D => R) Bool} {n : ℕ} (hp : p.IsQueryBounded n) :
    ∑ i : ι, Pr[evalHit H (bad i) false p] ≤ (n : ℝ) := by
  simpa using sum_prob_evalHitCont_le H bad hdisj hp (fun _ _ => pure false) (C := 0) (by simp)

end Cslib.Crypto.AIROM
