/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.GGMOneMore.OMDL.Basic
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Adaptive One-More Discrete Logarithm (OMDL) Lower Bounds in the Generic Group Model

This module proves the tight information-theoretic lower bound for the adaptive One-More Discrete
Logarithm (`OMDL`) game `ggmOmdlGame` defined in `GGMOneMore.OMDL.Basic`, together with a closed
non-vacuous sharpness witness `omdlHelperGuessAdv`.

## Proof summary

1. By `Internal.detOmdlGame_eq_real` and `OracleComp.identicalUntilBad_withBadFlag`, the real game
   success probability is bounded by the sum of the symbolic winning probability and the symbolic
   bad-flag probability.
2. Both terms are bounded directly by structural induction on the deterministic primitive-oracle
   tree, using exact uniform disintegration over affine solution subspaces
   (`Internal.uniform_affSol_bind_disintegrate`):
   * `omdlSymBad_le`: each new table entry collides with existing entries with probability at most
     `tab.length / q`, summing to `C(3 * qG + qD + k + 1, 2) / q`.
   * `omdlSymWin_le`: each independent `.dlog` query reduces `affSol C` by a factor of `q`, so
     after at most `qD <= k` helper queries any final guess succeeds with probability at most
     `1 / q ^ (k - qD)`.
3. `omdlHelperGuessAdv` makes `0` `.group` queries and `qD` adaptive `.dlog` queries and wins
   `ggmOmdlGame k` with exact probability `1 / q ^ (k - qD)`.

## Main definitions

* `Cslib.Crypto.Models.GGMOneMore.omdlHelperGuessAdv`: sharp witness adversary querying `qD`
  challenges to `.dlog` and guessing `0` for the remaining `k - qD` exponents.

## Main results

* `Cslib.Crypto.Models.GGMOneMore.succProbability_ggmOmdlGame_le_choose`: sharp adaptive OMDL
  bound `C(3 * qG + qD + k + 1, 2) / q + 1 / q ^ (k - qD)` for all `qD <= k`.
* `Cslib.Crypto.Models.GGMOneMore.succProbability_ggmOmdlGame_le`: quadratic form
  `((3 * qG + qD + k + 1) ^ 2 / 2 + 1) / q` for `qD < k`.
* `Cslib.Crypto.Models.GGMOneMore.le_of_half_le_succProbability_ggmOmdlGame`: half-advantage
  order bound `q <= (3 * qG + qD + k + 1) ^ 2 + 2` when `qD < k`.
* `Cslib.Crypto.Models.GGMOneMore.isOmdlBounded_omdlHelperGuessAdv`,
  `Cslib.Crypto.Models.GGMOneMore.succProbability_ggmOmdlGame_omdlHelperGuessAdv`: non-vacuous
  sharpness witness achieving exact probability `1 / q ^ (k - qD)`.

## References

* Original formalization in this library's `GenericGroup` setting, extending the lazy-sampling
  symbolic-table framework of [D. Boneh, V. Shoup, *A Graduate Course in Applied
  Cryptography*][BonehShoup2023], Section 16.3, pp. 693-695, with adaptive discrete-logarithm
  helper oracle channels.
-/

public section

namespace Cslib.Crypto.Models.GGMOneMore

open Cslib Cslib.Crypto Cslib.Crypto.GenericGroup Cslib.Probability OracleComp
open Cslib.Crypto.Models.GGMOneMore.Internal
open scoped BigOperators ENNReal NNReal

/-! ### Inductive bad-flag and symbolic-win bounds -/

namespace Internal

section OmdlAnalysis

variable {k q : ℕ}

theorem withBadFlag_true_le {I α Q : Type} {spec : OracleSpec I}
    (step : (i : I) → Q → PMF (spec i × (Q × Bool))) (prog : OracleComp spec α) (s : Q)
    (b : Bool) :
    (((OracleComp.interpret (withBadFlag step) prog).run (s, b)).map fun ⟨_, _, flg⟩ => flg) true ≤
      (if b then (1 : ℝ≥0∞) else 0) +
        (((OracleComp.interpret (withBadFlag step) prog).run (s, false)).map
          fun ⟨_, _, flg⟩ => flg) true := by
  cases b
  · simp
  · exact (PMF.coe_le_one _ _).trans (by simp)

theorem prob_exists_tab_eval_eq_le [NeZero q] (hq : q.Prime)
    {C : List (AffForm k q × ZMod q)} (hne : (affSol C).Nonempty)
    (tab : List (AffForm k q × ZMod q)) (K : AffForm k q)
    (hneq : ∀ e ∈ tab, ¬ affEquiv C e.1 K) :
    (PMF.uniformOfFinset (affSol C) hne).toOuterMeasure
      {x | ∃ e ∈ tab, affEval x e.1 = affEval x K} ≤ (tab.length : ℝ≥0∞) / q := by
  induction tab with
  | nil => simp
  | cons e tab ih =>
    have hmono : {x | ∃ e' ∈ e :: tab, affEval x e'.1 = affEval x K} ⊆
        {x | affEval x e.1 = affEval x K} ∪ {x | ∃ e' ∈ tab, affEval x e'.1 = affEval x K} := by
      rintro x ⟨e', he', heq⟩
      rcases List.mem_cons.mp he' with rfl | ht
      · exact Or.inl heq
      · exact Or.inr ⟨e', ht, heq⟩
    refine (MeasureTheory.measure_mono hmono).trans ((MeasureTheory.measure_union_le _ _).trans ?_)
    have hhead := toOuterMeasure_uniform_affSol_eval_eq_le hq hne (hneq e (.head _))
    have htail := ih fun e' he' => hneq e' (.tail _ he')
    refine (add_le_add hhead htail).trans_eq ?_
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, ← ENNReal.add_div, add_comm]

theorem card_le_length_of_freshConsts_empty [NeZero q] {C : List (AffForm k q × ZMod q)}
    (hne : (affSol C).Nonempty) (tab : List (AffForm k q × ZMod q))
    (hemp : ¬ (omdlFreshConsts C tab).Nonempty) : q ≤ tab.length := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hall : ∀ b : ZMod q, ∃ e ∈ tab, affEquiv C e.1 (0, b) := by
    intro b
    by_contra h
    push Not at h
    exact hemp ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩⟩
  have hsub : (Finset.univ : Finset (ZMod q)) ⊆ (tab.map fun e => affEval x₀ e.1).toFinset := by
    intro b _
    obtain ⟨e, he, hequiv⟩ := hall b
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨e, he, by simpa using hequiv x₀ hx₀⟩
  calc q = (Finset.univ : Finset (ZMod q)).card := by simp [ZMod.card]
    _ ≤ (tab.map fun e => affEval x₀ e.1).toFinset.card := Finset.card_le_card hsub
    _ ≤ (tab.map fun e => affEval x₀ e.1).length := List.toFinset_card_le _
    _ = tab.length := List.length_map _

theorem choose_two_step (t n : ℕ) :
    t + ((t + 1 + n).choose 2 - (t + 1).choose 2) = (t + (n + 1)).choose 2 - t.choose 2 := by
  have h1 : (t + 1).choose 2 = t.choose 2 + t := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  have h2 : t + 1 + n = t + (n + 1) := by omega
  have h3 : (t + 1).choose 2 ≤ (t + (n + 1)).choose 2 := Nat.choose_le_choose 2 (by omega)
  have h4 : t.choose 2 ≤ (t + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  rw [h2]
  omega

theorem omdlSymBad_step_fwd [NeZero q] (hq : q.Prime) {st : OmdlSt k q}
    (hInd : AffIndep st.cons) {K : AffForm k q} (hlu : omdlFindEquiv st.cons st.tab K = none) :
    ((PMF.uniformOfFinset (affSol st.cons) (affSol_nonempty_of_affIndep hq hInd)).bind fun x =>
      PMF.pure (((omdlRep x st.tab).lookup (affEval x K)).isSome)) true ≤
      (st.tab.length : ℝ≥0∞) / q := by
  have hne := affSol_nonempty_of_affIndep hq hInd
  have hdec := PMF.bind_pure_decide_apply_true (PMF.uniformOfFinset (affSol st.cons) hne)
    (fun x => ((omdlRep x st.tab).lookup (affEval x K)).isSome = true)
  simp only [Bool.decide_eq_true] at hdec
  rw [hdec]
  refine (MeasureTheory.measure_mono fun x hx => ?_).trans
    (prob_exists_tab_eval_eq_le hq hne st.tab K fun e he => by
      have hlu' : st.tab.find? (fun e => decide (affEquiv st.cons e.1 K)) = none := hlu
      simpa using List.find?_eq_none.mp hlu' e he)
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_of_lookup_eq_some hm)
  exact ⟨e, he, (Prod.mk.inj heq).1⟩

theorem omdlSymBad_step_inv [NeZero q] (hq : q.Prime) {st : OmdlSt k q}
    (hInd : AffIndep st.cons) {b : ZMod q}
    (hb : b ∈ (draw (omdlFreshConsts st.cons st.tab)).support) :
    ((PMF.uniformOfFinset (affSol st.cons) (affSol_nonempty_of_affIndep hq hInd)).bind fun x =>
      PMF.pure (decide (b ∉ omdlFreshValues x st.tab))) true ≤
      (st.tab.length : ℝ≥0∞) / q := by
  have hne := affSol_nonempty_of_affIndep hq hInd
  by_cases hc : (omdlFreshConsts st.cons st.tab).Nonempty
  · have hdraw : draw (omdlFreshConsts st.cons st.tab) =
        PMF.uniformOfFinset (omdlFreshConsts st.cons st.tab) hc := dite_eq_left hc
    rw [hdraw, PMF.mem_support_uniformOfFinset_iff] at hb
    simp only [omdlFreshConsts, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [PMF.bind_pure_decide_apply_true]
    refine (MeasureTheory.measure_mono fun x hx => ?_).trans
      (prob_exists_tab_eval_eq_le hq hne st.tab (0, b) hb)
    simp only [Set.mem_ofPred_eq, omdlFreshValues, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not, List.mem_map] at hx
    obtain ⟨e, he, heq⟩ := hx
    exact ⟨e, he, by simpa using heq⟩
  · have hqle := card_le_length_of_freshConsts_empty hne st.tab hc
    refine (PMF.coe_le_one _ _).trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hq.ne_zero))
      (Or.inl (ENNReal.natCast_ne_top q)), one_mul]
    exact_mod_cast hqle

theorem omdlSymBad_branch_step [NeZero q] (hq : q.Prime) {α : Type}
    {st : OmdlSt k q} (hInd : AffIndep st.cons) {n : ℕ} (hn1 : 1 ≤ n)
    {K : AffForm k q} {ℓ : ZMod q} {flg : (Fin k → ZMod q) → Bool}
    {cont : OracleComp (OmdlPrimSpec k q) α}
    (hstep_bad : ((PMF.uniformOfFinset (affSol st.cons)
      (affSol_nonempty_of_affIndep hq hInd)).bind fun x => PMF.pure (flg x)) true ≤
      (st.tab.length : ℝ≥0∞) / q)
    (hcont : ((PMF.uniformOfFinset (affSol st.cons)
      (affSol_nonempty_of_affIndep hq hInd)).bind fun x =>
        ((OracleComp.interpret (withBadFlag (omdlSymStep x)) cont).run
          ({ st with tab := (K, ℓ) :: st.tab }, false)).map fun ⟨_, _, b⟩ => b) true ≤
      (((((K, ℓ) :: st.tab).length + (n - 1)).choose 2 -
        ((K, ℓ) :: st.tab).length.choose 2 : ℕ) : ℝ≥0∞) / q) :
    ((PMF.uniformOfFinset (affSol st.cons) (affSol_nonempty_of_affIndep hq hInd)).bind fun x =>
      ((OracleComp.interpret (withBadFlag (omdlSymStep x)) cont).run
        ({ st with tab := (K, ℓ) :: st.tab }, flg x)).map fun ⟨_, _, b⟩ => b) true ≤
      ((((st.tab.length + n).choose 2 - st.tab.length.choose 2) : ℕ) : ℝ≥0∞) / q := by
  have hadd := PMF.bind_apply_le_add_on_support
    (PMF.uniformOfFinset (affSol st.cons) (affSol_nonempty_of_affIndep hq hInd)) true
    (f := fun x => (((OracleComp.interpret (withBadFlag (omdlSymStep x)) cont).run
      ({ st with tab := (K, ℓ) :: st.tab }, flg x)).map fun ⟨_, _, b⟩ => b))
    (g₁ := fun x => PMF.pure (flg x))
    (g₂ := fun x => (((OracleComp.interpret (withBadFlag (omdlSymStep x)) cont).run
      ({ st with tab := (K, ℓ) :: st.tab }, false)).map fun ⟨_, _, b⟩ => b))
    (fun x _ => by
      have hstep := withBadFlag_true_le (omdlSymStep x) cont
        { st with tab := (K, ℓ) :: st.tab } (flg x)
      cases hflg : flg x
      · simp [PMF.pure_apply]
      · simpa [hflg, PMF.pure_apply] using hstep)
  refine (hadd.trans (add_le_add hstep_bad hcont)).trans_eq ?_
  rw [List.length_cons, ← ENNReal.add_div, ← Nat.cast_add]
  conv_rhs => rw [show n = (n - 1) + 1 by omega]
  rw [choose_two_step]

theorem omdlSymBad_evalDlog_step [NeZero q] (hq : q.Prime) {α : Type} {n : ℕ}
    {st : OmdlSt k q} (hInd : AffIndep st.cons) {K : AffForm k q}
    {cont : ZMod q → OracleComp (OmdlPrimSpec k q) α}
    (hconst : ∀ c,
      ((PMF.uniformOfFinset (affSol st.cons) (affSol_nonempty_of_affIndep hq hInd)).bind fun x =>
        ((OracleComp.interpret (withBadFlag (omdlSymStep x)) (cont c)).run (st, false)).map
          fun ⟨_, _, b⟩ => b) true ≤
        ((((st.tab.length + n).choose 2 - st.tab.length.choose 2) : ℕ) : ℝ≥0∞) / q)
    (hnonconst : ∀ (hc : ¬ affIsConst st.cons K) (y : ZMod q),
      ((PMF.uniformOfFinset (affSol ((K, y) :: st.cons))
        (affSol_nonempty_of_affIndep hq ⟨hInd, hc⟩)).bind fun x =>
        ((OracleComp.interpret (withBadFlag (omdlSymStep x)) (cont y)).run
          ({ st with cons := (K, y) :: st.cons }, false)).map fun ⟨_, _, b⟩ => b) true ≤
        ((((st.tab.length + n).choose 2 - st.tab.length.choose 2) : ℕ) : ℝ≥0∞) / q) :
    ((PMF.uniformOfFinset (affSol st.cons) (affSol_nonempty_of_affIndep hq hInd)).bind fun x =>
      (omdlSymStep x (.evalDlog K) st).bind fun y =>
        ((OracleComp.interpret (withBadFlag (omdlSymStep x)) (cont y.1)).run y.2).map
          fun ⟨_, _, b⟩ => b) true ≤
      ((((st.tab.length + n).choose 2 - st.tab.length.choose 2) : ℕ) : ℝ≥0∞) / q := by
  have hne := affSol_nonempty_of_affIndep hq hInd
  simp only [omdlSymStep, PMF.pure_bind]
  by_cases hc : affIsConst st.cons K
  · obtain ⟨c, hc_eq⟩ := hc
    simp only [show affIsConst st.cons K from ⟨c, hc_eq⟩, ↓reduceIte]
    rw [Cslib.Probability.PMF.bind_congr_on_support _ _
      (fun x => ((OracleComp.interpret (withBadFlag (omdlSymStep x)) (cont c)).run
        (st, false)).map fun ⟨_, _, b⟩ => b) fun x hx => by
        rw [PMF.mem_support_uniformOfFinset_iff] at hx
        rw [hc_eq x hx]]
    exact hconst c
  · simp only [hc, ↓reduceIte]
    rw [uniform_affSol_bind_disintegrate hq hne hc (fun y x =>
      ((OracleComp.interpret (withBadFlag (omdlSymStep x)) (cont y)).run
        ({ st with cons := (K, y) :: st.cons }, false)).map fun r => r.2.2)]
    exact PMF.bind_apply_le_on_support _ fun y _ => hnonconst hc y

theorem omdlSymBad_le [NeZero q] (hq : q.Prime) {α : Type}
    (prog : OracleComp (OmdlPrimSpec k q) α) :
    ∀ (n : ℕ), OracleComp.IsCostBounded omdlPrimTabCost prog n →
      ∀ (st : OmdlSt k q) (hInd : AffIndep st.cons),
        ((PMF.uniformOfFinset (affSol st.cons) (affSol_nonempty_of_affIndep hq hInd)).bind fun x =>
          ((OracleComp.interpret (withBadFlag (omdlSymStep x)) prog).run (st, false)).map
            fun ⟨_, _, b⟩ => b) true ≤
          ((((st.tab.length + n).choose 2 - st.tab.length.choose 2) : ℕ) : ℝ≥0∞) / q := by
  induction prog with
  | pure a =>
    intro n _ st hInd
    simp [interp_norm, pmf_norm]
  | liftBind p cont ih =>
    intro n hn st hInd
    rw [OracleComp.IsCostBounded.liftBind_iff] at hn
    have hbind_eq (x : Fin k → ZMod q) :
        ((OracleComp.interpret (withBadFlag (omdlSymStep x)) (.liftBind p cont)).run (st, false)) =
          (omdlSymStep x p st).bind fun y =>
            (OracleComp.interpret (withBadFlag (omdlSymStep x)) (cont y.1)).run y.2 := by
      change (OracleComp.interpret (withBadFlag (omdlSymStep x)) (OracleComp.query p >>= cont)).run
        (st, false) = _
      rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
      simp only [StateT.run, withBadFlag, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def,
        Bool.false_or]
      congr 1
    simp_rw [hbind_eq, PMF.map_bind]
    have hmono : ∀ m ≤ n,
        ((((st.tab.length + m).choose 2 - st.tab.length.choose 2) : ℕ) : ℝ≥0∞) / q ≤
          ((((st.tab.length + n).choose 2 - st.tab.length.choose 2) : ℕ) : ℝ≥0∞) / q :=
      fun _ hm => ENNReal.div_le_div_right (Nat.cast_le.mpr
        (Nat.sub_le_sub_right (Nat.choose_le_choose 2 (by omega)) _)) _
    cases p with
    | fwd K =>
      cases hlu : omdlFindEquiv st.cons st.tab K with
      | some e =>
        simp only [omdlSymStep, hlu, PMF.pure_bind]
        exact (ih e.2 (n - 1) (hn.2 e.2) st hInd).trans (hmono _ (Nat.sub_le n 1))
      | none =>
        simp only [omdlSymStep, hlu, PMF.bind_map]
        rw [PMF.bind_comm]
        exact PMF.bind_apply_le_on_support _ fun ℓ _ =>
          omdlSymBad_branch_step hq hInd hn.1 (omdlSymBad_step_fwd hq hInd hlu)
            (ih ℓ (n - 1) (hn.2 ℓ) { st with tab := (K, ℓ) :: st.tab } hInd)
    | inv ℓ =>
      cases hlu : omdlKeyOf st.tab ℓ with
      | some K =>
        simp only [omdlSymStep, hlu, PMF.pure_bind]
        exact (ih K (n - 1) (hn.2 K) st hInd).trans (hmono _ (Nat.sub_le n 1))
      | none =>
        simp only [omdlSymStep, hlu, PMF.bind_map]
        rw [PMF.bind_comm]
        exact PMF.bind_apply_le_on_support _ fun b hb =>
          omdlSymBad_branch_step hq hInd hn.1 (omdlSymBad_step_inv hq hInd hb)
            (ih (0, b) (n - 1) (hn.2 (0, b)) { st with tab := ((0, b), ℓ) :: st.tab } hInd)
    | evalDlog K =>
      exact omdlSymBad_evalDlog_step hq hInd
        (fun c => ih c n (by simpa [omdlPrimTabCost] using hn.2 c) st hInd)
        (fun hc y => ih y n (by simpa [omdlPrimTabCost] using hn.2 y)
          { st with cons := (K, y) :: st.cons } ⟨hInd, hc⟩)

theorem omdlSymWin_pure_le [NeZero q] (hq : q.Prime) {C : List (AffForm k q × ZMod q)}
    (hInd : AffIndep C) {d : ℕ} (hlen : C.length + d ≤ k) (guess : Fin k → ZMod q) :
    ((PMF.uniformOfFinset (affSol C) (affSol_nonempty_of_affIndep hq hInd)).bind fun x =>
      PMF.pure (decide (guess = x))) true ≤
      1 / (q : ℝ≥0∞) ^ (k - (C.length + d)) := by
  have hne := affSol_nonempty_of_affIndep hq hInd
  rw [PMF.bind_pure_decide_eq_apply_true, PMF.uniformOfFinset_apply]
  have hcard_sol : (affSol C).card = q ^ (k - C.length) := by
    have hmul := card_affSol_mul_pow hq C hInd
    have hle := length_le_of_affIndep hq hInd
    have hpow : q ^ k = q ^ (k - C.length) * q ^ C.length := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos _) hmul
  have hpow_le : (q : ℝ≥0∞) ^ (k - (C.length + d)) ≤ (q : ℝ≥0∞) ^ (k - C.length) :=
    pow_le_pow_right₀ (by exact_mod_cast hq.one_le) (by omega)
  split_ifs
  · rw [hcard_sol, Nat.cast_pow, one_div]
    exact ENNReal.inv_le_inv.mpr hpow_le
  · exact zero_le

theorem omdlSymWin_le [NeZero q] (hq : q.Prime)
    (prog : OracleComp (OmdlPrimSpec k q) (Fin k → ZMod q)) :
    ∀ (d : ℕ), OracleComp.IsCostBounded omdlPrimDlogCost prog d →
      ∀ (st : OmdlSt k q) (hInd : AffIndep st.cons), st.cons.length + d ≤ k →
        ((PMF.uniformOfFinset (affSol st.cons) (affSol_nonempty_of_affIndep hq hInd)).bind fun x =>
          ((OracleComp.interpret (omdlSymOracle x) prog).run st).bind fun r =>
            PMF.pure (decide (r.1 = x))) true ≤
          1 / (q : ℝ≥0∞) ^ (k - (st.cons.length + d)) := by
  induction prog with
  | pure guess =>
    intro d _ st hInd hlen
    simpa [interp_norm, pmf_norm] using omdlSymWin_pure_le hq hInd hlen guess
  | liftBind p cont ih =>
    intro d hd st hInd hlen
    rw [OracleComp.IsCostBounded.liftBind_iff] at hd
    have hne := affSol_nonempty_of_affIndep hq hInd
    have hbind_eq (x : Fin k → ZMod q) :
        ((OracleComp.interpret (omdlSymOracle x) (.liftBind p cont)).run st) =
          (omdlSymOracle x p st).bind fun y =>
            (OracleComp.interpret (omdlSymOracle x) (cont y.1)).run y.2 := by
      change (OracleComp.interpret (omdlSymOracle x) (OracleComp.query p >>= cont)).run st = _
      rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]; rfl
    simp_rw [hbind_eq, PMF.bind_bind]
    cases p with
    | fwd K =>
      cases hlu : omdlFindEquiv st.cons st.tab K with
      | some e =>
        simp only [omdlSymOracle, hlu, PMF.pure_bind]
        exact ih e.2 d (by simpa [omdlPrimDlogCost] using hd.2 e.2) st hInd hlen
      | none =>
        simp only [omdlSymOracle, hlu, PMF.bind_map]; rw [PMF.bind_comm]
        exact PMF.bind_apply_le_on_support _ fun ℓ _ =>
          ih ℓ d (by simpa [omdlPrimDlogCost] using hd.2 ℓ)
            { st with tab := (K, ℓ) :: st.tab } hInd hlen
    | inv ℓ =>
      cases hlu : omdlKeyOf st.tab ℓ with
      | some K =>
        simp only [omdlSymOracle, hlu, PMF.pure_bind]
        exact ih K d (by simpa [omdlPrimDlogCost] using hd.2 K) st hInd hlen
      | none =>
        simp only [omdlSymOracle, hlu, PMF.bind_map]; rw [PMF.bind_comm]
        exact PMF.bind_apply_le_on_support _ fun b _ =>
          ih (0, b) d (by simpa [omdlPrimDlogCost] using hd.2 (0, b))
            { st with tab := ((0, b), ℓ) :: st.tab } hInd hlen
    | evalDlog K =>
      have hd1 : 1 ≤ d := hd.1
      simp only [omdlSymOracle, PMF.pure_bind]
      by_cases hc : affIsConst st.cons K
      · obtain ⟨c, hc_eq⟩ := hc
        simp only [show affIsConst st.cons K from ⟨c, hc_eq⟩, ↓reduceIte]
        rw [Cslib.Probability.PMF.bind_congr_on_support _ _
          (fun x => ((OracleComp.interpret (omdlSymOracle x) (cont c)).run st).bind fun r =>
            PMF.pure (decide (r.1 = x))) fun x hx => by
            rw [PMF.mem_support_uniformOfFinset_iff] at hx; rw [hc_eq x hx]]
        exact (ih c (d - 1) (hd.2 c) st hInd (by omega)).trans
          (ENNReal.div_le_div_left (pow_le_pow_right₀ (by exact_mod_cast hq.one_le) (by omega)) 1)
      · simp only [hc, ↓reduceIte]
        rw [uniform_affSol_bind_disintegrate hq hne hc (fun y x =>
          ((OracleComp.interpret (omdlSymOracle x) (cont y)).run
            { st with cons := (K, y) :: st.cons }).bind fun r => PMF.pure (decide (r.1 = x)))]
        refine PMF.bind_apply_le_on_support _ fun y _ =>
          (ih y (d - 1) (hd.2 y) { st with cons := (K, y) :: st.cons } ⟨hInd, hc⟩
            (by simp; omega)).trans_eq (by congr 2; simp only [List.length_cons]; omega)

theorem detOmdlGame_apply_le [NeZero q] (hq : q.Prime) {qG qD : ℕ} (hqD : qD ≤ k)
    {D : ZMod q → (Fin k → ZMod q) → OracleComp (OmdlOracleSpec q (ZMod q)) (Fin k → ZMod q)}
    (hG : ∀ g u, OracleComp.IsCostBounded omdlGroupCost (D g u) qG)
    (hD : ∀ g u, OracleComp.IsCostBounded omdlDlogCost (D g u) qD) :
    detOmdlGame k D true ≤
      (((3 * qG + qD + k + 1).choose 2 : ℕ) : ℝ≥0∞) / q + 1 / (q : ℝ≥0∞) ^ (k - qD) := by
  rw [detOmdlGame_eq_real]
  have hpoint (x : Fin k → ZMod q) :
      (((OracleComp.interpret (withBadFlag (omdlRealStep x)) (omdlPrimGame D)).run
        (⟨[], []⟩, false)).bind fun r => PMF.pure (decide (r.1 = x))) true ≤
      (((OracleComp.interpret (omdlSymOracle x) (omdlPrimGame D)).run ⟨[], []⟩).bind fun r =>
        PMF.pure (decide (r.1 = x))) true +
      (((OracleComp.interpret (withBadFlag (omdlSymStep x)) (omdlPrimGame D)).run
        (⟨[], []⟩, false)).map fun ⟨_, _, b⟩ => b) true := by
    have hiub := OracleComp.identicalUntilBad_withBadFlag (omdlRealStep x) (omdlSymStep x)
      (omdlRealStep_agree x)
    have hfst := OracleComp.run_interpret_withBadFlag_map_fst (omdlSymStep x) (omdlSymOracle x)
      (omdlSymStep_map_fst x) (omdlPrimGame D) ⟨[], []⟩ false
    have hle := hiub.bind_apply_le (omdlPrimGame D) (⟨[], []⟩, false)
      (fun r => PMF.pure (decide (r.1 = x))) true
    rw [hiub.bad_eq] at hle
    have hsym : ((OracleComp.interpret (withBadFlag (omdlSymStep x)) (omdlPrimGame D)).run
        (⟨[], []⟩, false)).bind (fun r => PMF.pure (decide (r.1 = x))) =
        ((OracleComp.interpret (omdlSymOracle x) (omdlPrimGame D)).run ⟨[], []⟩).bind
          fun r => PMF.pure (decide (r.1 = x)) := by
      rw [← hfst, PMF.bind_map]; rfl
    rw [hsym] at hle
    have hbad_eq : ((OracleComp.interpret (withBadFlag (omdlSymStep x)) (omdlPrimGame D)).run
        (⟨[], []⟩, false)).toOuterMeasure {y | FlagBad y.2} =
        (((OracleComp.interpret (withBadFlag (omdlSymStep x)) (omdlPrimGame D)).run
          (⟨[], []⟩, false)).map fun ⟨_, _, b⟩ => b) true := by
      rw [← PMF.bind_pure_decide_apply_true]
      simp only [PMF.map, Function.comp_def, FlagBad, Bool.decide_eq_true]
    simpa only [hbad_eq] using hle
  have hunif : PMF.uniformOfFintype (Fin k → ZMod q) =
      PMF.uniformOfFinset (affSol (k := k) (q := q) [])
        (affSol_nonempty_of_affIndep hq (C := []) trivial) := by
    ext x; simp [affSol_nil, PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply]
  refine (PMF.bind_apply_le_add_on_support _ true fun x _ => hpoint x).trans ?_
  rw [add_comm, hunif]
  have hbad := omdlSymBad_le hq (omdlPrimGame D) (3 * qG + qD + k + 1)
    (isCostBounded_tab_omdlPrimGame hG hD) ⟨[], []⟩ trivial
  have hwin := omdlSymWin_le hq (omdlPrimGame D) qD
    (isCostBounded_dlog_omdlPrimGame hD) ⟨[], []⟩ trivial (by simpa using hqD)
  simpa using add_le_add hbad hwin

end OmdlAnalysis

end Internal

/-! ### Public adaptive OMDL lower bounds and sharp non-vacuous witness -/

section OmdlBounds

variable {q : ℕ} {S : Type}

/-- **Adaptive OMDL lower bound in the Generic Group Model, sharp binomial form.**
For prime `q`, `k` challenge handles, and any randomized adversary `A` making at most `qG`
generic-group queries and at most `qD <= k` adaptive discrete-logarithm helper queries on every
path, `(ggmOmdlGame k A).succProbability <= C(3 * qG + qD + k + 1, 2) / q + 1 / q ^ (k - qD)`. -/
theorem succProbability_ggmOmdlGame_le_choose [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (hq : q.Prime) {k qG qD : ℕ} (hqD : qD ≤ k)
    {A : S → (Fin k → S) → ProbOracleComp (OmdlOracleSpec q S) (Fin k → ZMod q)}
    (hA : ∀ g u, IsOmdlBounded qG qD (A g u)) :
    (ggmOmdlGame k A).succProbability ≤
      (((3 * qG + qD + k + 1).choose 2 : ℕ) : ℝ≥0) / q + 1 / (q : ℝ≥0) ^ (k - qD) := by
  have hle : ggmOmdlGame k A true ≤
      (((3 * qG + qD + k + 1).choose 2 : ℕ) : ℝ≥0∞) / q + 1 / (q : ℝ≥0∞) ^ (k - qD) := by
    rw [ggmOmdlGame_eq_bind_detOmdlGame]
    exact PMF.bind_apply_le_on_support _ fun j _ =>
      PMF.bind_apply_le_on_support _ fun Ω _ =>
        detOmdlGame_apply_le hq hqD
          (fun g u => ProbOracleComp.isCostBounded_fixCoins
            (isOmdlBounded_relabelOmdl j (hA _ _)).1 _)
          (fun g u => ProbOracleComp.isCostBounded_fixCoins
            (isOmdlBounded_relabelOmdl j (hA _ _)).2 _)
  ennreal_to_nnreal [Game.succProbability] using hle

/-- **Adaptive OMDL lower bound in the Generic Group Model, quadratic form.**
For prime `q`, `qD < k`, and any adversary making at most `qG` group queries and `qD` adaptive
`.dlog` helper queries,
`(ggmOmdlGame k A).succProbability <= ((3 * qG + qD + k + 1) ^ 2 / 2 + 1) / q`. -/
theorem succProbability_ggmOmdlGame_le [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (hq : q.Prime) {k qG qD : ℕ} (hqD : qD < k)
    {A : S → (Fin k → S) → ProbOracleComp (OmdlOracleSpec q S) (Fin k → ZMod q)}
    (hA : ∀ g u, IsOmdlBounded qG qD (A g u)) :
    (ggmOmdlGame k A).succProbability ≤
      ((3 * qG + qD + k + 1 : ℝ≥0) ^ 2 / 2 + 1) / q := by
  refine (succProbability_ggmOmdlGame_le_choose hq hqD.le hA).trans ?_
  have hch := Nat.choose_le_pow_div (α := ℝ≥0) 2 (3 * qG + qD + k + 1)
  rw [Nat.factorial_two] at hch
  have hpow : (q : ℝ≥0) ≤ (q : ℝ≥0) ^ (k - qD) := by
    calc (q : ℝ≥0) = (q : ℝ≥0) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℝ≥0) ^ (k - qD) := pow_le_pow_right₀ (by exact_mod_cast hq.one_le) (by omega)
  have hinv : (1 : ℝ≥0) / (q : ℝ≥0) ^ (k - qD) ≤ 1 / (q : ℝ≥0) :=
    div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr hq.pos) hpow
  push_cast at hch ⊢
  calc (((3 * qG + qD + k + 1).choose 2 : ℕ) : ℝ≥0) / q + 1 / (q : ℝ≥0) ^ (k - qD)
      ≤ ((3 * qG + qD + k + 1 : ℝ≥0) ^ 2 / 2) / q + 1 / q := add_le_add (by gcongr) hinv
    _ = ((3 * qG + qD + k + 1 : ℝ≥0) ^ 2 / 2 + 1) / q := (add_div _ _ _).symm

/-- **Half-advantage order bound for adaptive OMDL:** achieving success probability at least
`1 / 2` with `qD < k` adaptive `.dlog` queries requires `q <= (3 * qG + qD + k + 1) ^ 2 + 2`. -/
theorem le_of_half_le_succProbability_ggmOmdlGame [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (hq : q.Prime) {k qG qD : ℕ} (hqD : qD < k)
    {A : S → (Fin k → S) → ProbOracleComp (OmdlOracleSpec q S) (Fin k → ZMod q)}
    (hA : ∀ g u, IsOmdlBounded qG qD (A g u))
    (h : 1 / 2 ≤ (ggmOmdlGame k A).succProbability) :
    q ≤ (3 * qG + qD + k + 1) ^ 2 + 2 := by
  have h' := (le_div_iff₀ (Nat.cast_pos.mpr hq.pos)).mp
    (h.trans (succProbability_ggmOmdlGame_le hq hqD hA))
  have h'' : ((1 / 2 * q : ℝ≥0) : ℝ) ≤
      (((3 * qG + qD + k + 1 : ℝ≥0) ^ 2 / 2 + 1 : ℝ≥0) : ℝ) := h'
  exact_mod_cast (by cast_linarith : (q : ℝ) ≤ ((3 * qG + qD + k + 1) ^ 2 + 2 : ℕ))

/-! #### Sharp non-vacuous witness: querying `qD` challenges to `.dlog` and guessing the rest -/

/-- Query `.dlog` on the first `n` challenge handles and fill the remaining coordinates with `0`. -/
@[expose] def omdlQueryPrefix (k : ℕ) (u : Fin k → S) :
    ℕ → ProbOracleComp (OmdlOracleSpec q S) (Fin k → ZMod q)
  | 0 => pure 0
  | n + 1 => do
    let rest ← omdlQueryPrefix k u n
    if h : n < k then
      let r ← ProbOracleComp.query (spec := OmdlOracleSpec q S) (.dlog (u ⟨n, h⟩))
      return Function.update rest ⟨n, h⟩ (r.getD 0)
    else
      return rest

/-- Witness adversary for adaptive OMDL: queries `.dlog` on the first `qD` challenge handles and
guesses `0` for the remaining `k - qD` exponents (making `0` generic-group queries). -/
@[expose] def omdlHelperGuessAdv (k qD : ℕ) (_g : S) (u : Fin k → S) :
    ProbOracleComp (OmdlOracleSpec q S) (Fin k → ZMod q) :=
  omdlQueryPrefix k u qD

/-- `omdlHelperGuessAdv k qD` uses `0` `.group` queries and at most `qD` `.dlog` queries. -/
theorem isOmdlBounded_omdlHelperGuessAdv (k qD : ℕ) (g : S) (u : Fin k → S) :
    IsOmdlBounded 0 qD (omdlHelperGuessAdv (q := q) k qD g u) := by
  unfold omdlHelperGuessAdv
  induction qD with
  | zero => exact ⟨.pure _ 0, .pure _ 0⟩
  | succ n ih =>
    constructor
    · refine (ih.1.bind (m := 0) fun rest => ?_).mono (by omega)
      split_ifs with h
      · exact ((OracleComp.IsCostBounded.query
            (Sum.inr (OmdlQuery.dlog (u ⟨n, h⟩)))).bind_pure).mono (by simp [omdlGroupCost])
      · exact .pure _ 0
    · refine (ih.2.bind (m := 1) fun rest => ?_).mono (by omega)
      split_ifs with h
      · exact ((OracleComp.IsCostBounded.query
            (Sum.inr (OmdlQuery.dlog (u ⟨n, h⟩)))).bind_pure).mono (by simp [omdlDlogCost])
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem runOmdlLabeled_omdlQueryPrefix (L : ZMod q ↪ S) {k : ℕ} (x : Fin k → ZMod q) :
    ∀ n : ℕ, runOmdlLabeled L (omdlQueryPrefix k (fun i => L (x i)) n) =
      PMF.pure fun i : Fin k => if i.val < n then x i else 0
  | 0 => by simp [omdlQueryPrefix, runOmdlLabeled, interp_norm]; rfl
  | n + 1 => by
    simp only [omdlQueryPrefix, runOmdlLabeled, interp_norm, pmf_norm]
    rw [← runOmdlLabeled, runOmdlLabeled_omdlQueryPrefix L x n, PMF.pure_bind]
    split_ifs with h
    · simp only [interp_norm, pmf_norm, omdlAnswer,
        Function.partialInv_left L.injective, Option.getD_some]
      congr 1; funext i
      by_cases hi : i = ⟨n, h⟩
      · subst hi; simp
      · have hne : i.val ≠ n := fun hv => hi (Fin.ext hv)
        rw [Function.update_of_ne hi]
        by_cases hlt : i.val < n <;> simp [hlt, show i.val < n + 1 ↔ i.val < n by omega]
    · simp only [interp_norm, pmf_norm]
      congr 1; funext i
      have hi : i.val < n ↔ i.val < n + 1 := by omega
      simp [hi]

private theorem card_filter_prefix_eq [NeZero q] (k qD : ℕ) (hqD : qD ≤ k) :
    (Finset.univ.filter fun x : Fin k → ZMod q =>
      (fun i : Fin k => if i.val < qD then x i else 0) = x).card = q ^ qD := by
  let e : (Fin qD → ZMod q) → (Fin k → ZMod q) := fun y i =>
    if hi : i.val < qD then y ⟨i.val, hi⟩ else 0
  have hinj : Function.Injective e := fun y₁ y₂ h => funext fun j => by
    have hj := congrFun h ⟨j.val, lt_of_lt_of_le j.isLt hqD⟩
    simpa [e, j.isLt] using hj
  have himg : (Finset.univ : Finset (Fin qD → ZMod q)).image e =
      Finset.univ.filter fun x : Fin k → ZMod q =>
        (fun i : Fin k => if i.val < qD then x i else 0) = x := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨y, rfl⟩
      funext i; by_cases hi : i.val < qD <;> simp [e, hi]
    · intro hx
      refine ⟨fun j => x ⟨j.val, lt_of_lt_of_le j.isLt hqD⟩, funext fun i => ?_⟩
      have hi := congrFun hx i
      by_cases hlt : i.val < qD
      · simp [e, hlt]
      · simp only [e, hlt, ↓reduceDIte, ↓reduceIte] at hi ⊢; exact hi
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

/-- **Sharpness witness for adaptive OMDL:** `omdlHelperGuessAdv k qD` wins `ggmOmdlGame k` with
exact probability `1 / q ^ (k - qD)` for every `qD <= k`. -/
theorem succProbability_ggmOmdlGame_omdlHelperGuessAdv [NeZero q] [Fintype S]
    [Nonempty (ZMod q ↪ S)] (k qD : ℕ) (hqD : qD ≤ k) :
    (ggmOmdlGame k (omdlHelperGuessAdv (q := q) (S := S) k qD)).succProbability =
      1 / (q : ℝ≥0) ^ (k - qD) := by
  have hmass : ggmOmdlGame k (omdlHelperGuessAdv (q := q) (S := S) k qD) true =
      1 / (q : ℝ≥0∞) ^ (k - qD) := by
    unfold ggmOmdlGame omdlHelperGuessAdv
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    have hinner (L : ZMod q ↪ S) :
        ((PMF.uniformOfFintype (Fin k → ZMod q)).bind fun x =>
          (runOmdlLabeled L (omdlQueryPrefix k (fun i => L (x i)) qD)).bind fun guess =>
            PMF.pure (decide (guess = x))) true = 1 / (q : ℝ≥0∞) ^ (k - qD) := by
      simp_rw [runOmdlLabeled_omdlQueryPrefix L, PMF.pure_bind]
      rw [PMF.bind_pure_decide_apply_true, PMF.toOuterMeasure_apply, tsum_fintype]
      have hsum : ∑ x : Fin k → ZMod q,
          Set.indicator {x | (fun i : Fin k => if i.val < qD then x i else 0) = x}
            (PMF.uniformOfFintype (Fin k → ZMod q)) x =
          ((q ^ qD : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) ^ k)⁻¹ := by
        calc ∑ x : Fin k → ZMod q,
              Set.indicator {x | (fun i : Fin k => if i.val < qD then x i else 0) = x}
                (PMF.uniformOfFintype (Fin k → ZMod q)) x
            = ∑ x : Fin k → ZMod q,
                if x ∈ Finset.univ.filter fun x : Fin k → ZMod q =>
                  (fun i : Fin k => if i.val < qD then x i else 0) = x
                then ((q : ℝ≥0∞) ^ k)⁻¹ else 0 := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  by_cases hx : (fun i : Fin k => if i.val < qD then x i else 0) = x <;>
                    simp [Set.indicator, PMF.uniformOfFintype_apply, ZMod.card, hx]
          _ = ((q ^ qD : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) ^ k)⁻¹ := by
                rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
                  card_filter_prefix_eq k qD hqD]
      rw [hsum, Nat.cast_pow]
      conv_lhs => rw [← Nat.add_sub_cancel' hqD]
      rw [pow_add,
        ENNReal.mul_inv (Or.inl (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))))
          (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top q))),
        ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)), one_mul, div_eq_mul_inv, one_mul]
    rw [PMF.bind_apply]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability, hmass]
  simp

end OmdlBounds

end Cslib.Crypto.Models.GGMOneMore
