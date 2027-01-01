/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Log
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# BF-ROM and AI-ROM Security Bounds for Salted Hashed-ElGamal / ECIES

This module reduces single-challenge salted hashed-ElGamal / ECIES (`IND$-CPA` and left-vs-right
`IND-CPA`) in the `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` to the salted bit-fixing `CDH` game
`saltedCDHExp`. Asymptotic `Negligible` lifts live in
`CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Asymptotic`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedECIES.eciesToCDH`: black-box `2 * T`-query `CDH` reduction.

## Main results

* `Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_eciesToCDH`: query budget `2 * T`.
* `Cslib.Crypto.AIROM.SaltedECIES.bfrom_saltedECIESRealRand_le`,
  `Cslib.Crypto.AIROM.SaltedECIES.bfrom_saltedECIESLR_le`: concrete `(P, T)`-`BF-ROM` bounds.
* `Cslib.Crypto.AIROM.SaltedECIES.airom_saltedECIESRealRand_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedECIES.airom_saltedECIESRealRand_le`,
  `Cslib.Crypto.AIROM.SaltedECIES.airom_saltedECIESLR_le`: concrete `(S, T)`-`AI-ROM` bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedECIES

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### The `eciesToCDH` Reduction -/

/-- Black-box `2 * T`-query `CDH` reduction from a two-stage salted hashed-ElGamal adversary:
runs stage 1 logging queries, feeds stage 2 a fresh uniform ciphertext while continuing to log,
and outputs the fourth coordinate of a uniformly chosen logged query. -/
@[expose] public noncomputable def eciesToCDH {Salt G State Req : Type} [Zero G] {mLen : ℕ}
    (T : ℕ) (B : SaltedECIESOnline Salt G State Req mLen) :
    Salt × G × G → ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) G :=
  fun (a, pk, u) =>
    match T with
    | 0 => pure 0
    | t + 1 => do
      let (r1, l1) ← logExec (B (a, pk, none)) []
      (match r1 with
        | Sum.inr _ => pure l1
        | Sum.inl (_, st) => do
          let ct ← ProbOracleComp.sample ($ᵗ BitString mLen)
          let (_, l2) ← logExec (B (a, pk, some (st, (u, ct)))) l1
          pure l2) >>= fun log =>
        ProbOracleComp.sample ($ᵗ Fin (2 * t + 2)) >>= fun i =>
          pure (if hi : i.val < log.length then (log[i.val]).2.2.2 else 0)

/-- `eciesToCDH T B` makes at most `2 * T` random-oracle queries whenever `B` is `T`-query
bounded per stage. -/
public theorem isQueryBounded_eciesToCDH {Salt G State Req : Type} [Zero G] {mLen T : ℕ}
    {B : SaltedECIESOnline Salt G State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T)
    (c : Salt × G × G) :
    (eciesToCDH T B c).IsQueryBounded (2 * T) := by
  rcases c with ⟨a, pk, u⟩
  cases T with
  | zero => exact .pure 0 0
  | succ t =>
    unfold eciesToCDH
    have hpick (log : List (SaltedECIESDomain Salt G)) :
        (ProbOracleComp.sample ($ᵗ Fin (2 * t + 2)) >>= fun i =>
          (pure (if hi : i.val < log.length then (log[i.val]).2.2.2 else 0) :
            ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) G)
        ).IsQueryBounded 0 :=
      ((IsQueryBounded.sample _).bind fun _ => .pure _ 0).mono (Nat.zero_add _).le
    refine ((isQueryBounded_logExec (hB (a, pk, none)) []).bind (m := t + 1)
      fun ⟨r1, l1⟩ => ?_).mono (by omega)
    dsimp only
    cases r1 with
    | inr _ =>
      exact ((.pure l1 (t + 1) : (pure l1 : ProbOracleComp _ _).IsQueryBounded (t + 1)).bind
        (m := 0) hpick).mono (Nat.add_zero _).le
    | inl p =>
      exact (((IsQueryBounded.sample ($ᵗ BitString mLen)).bind (m := t + 1) fun ct =>
        ((isQueryBounded_logExec (hB (a, pk, some (p.2, (u, ct)))) l1).bind (m := 0)
          fun ⟨_, l2⟩ => .pure l2 0).mono (Nat.add_zero _).le).mono (Nat.zero_add _).le |>.bind
        (m := 0) hpick).mono (Nat.add_zero _).le

/-! ### Fixed-Challenge Reduction Helpers -/

section CoreReduction

variable {Salt G State Req : Type} {q mLen : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]

private noncomputable def pickLogW (t : ℕ) (log : List (SaltedECIESDomain Salt G)) :
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) G := do
  let i ← ProbOracleComp.sample ($ᵗ Fin (2 * t + 2))
  pure (if hi : i.val < log.length then (log[i.val]).2.2.2 else 0)

private theorem prob_pickLogW_eq_ge [DecidableEq G] (t : ℕ)
    (H : SaltedECIESDomain Salt G → BitString mLen)
    {log : List (SaltedECIESDomain Salt G)} (hlen : log.length ≤ 2 * (t + 1))
    {qStar : SaltedECIESDomain Salt G} (hmem : qStar ∈ log) :
    (2 * ((t + 1 : ℕ) : ℝ))⁻¹ ≤
      Pr[(fun w => decide (w = qStar.2.2.2)) <$>
        (pickLogW t log).run fun x => pure (H x)] := by
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  let idx : Fin (2 * t + 2) := ⟨j, by omega⟩
  have hcast : (Fintype.card (Fin (2 * t + 2)) : ℝ) = 2 * ((t + 1 : ℕ) : ℝ) := by
    rw [Fintype.card_fin]
    push_cast
    ring
  let g : Fin (2 * t + 2) → ℝ := fun i =>
    (2 * ((t + 1 : ℕ) : ℝ))⁻¹ *
      Pr[(pure (decide ((if hi : i.val < log.length then (log[i.val]).2.2.2 else 0) =
        qStar.2.2.2)) : ProbComp Bool)]
  have hterm : g idx = (2 * ((t + 1 : ℕ) : ℝ))⁻¹ := by
    simp [g, idx, hj, hget, ProbComp.eval_pure]
  have hsum : Pr[(fun w => decide (w = qStar.2.2.2)) <$>
      (pickLogW t log).run fun x => pure (H x)] = ∑ i : Fin (2 * t + 2), g i := by
    unfold pickLogW
    simp only [map_eq_pure_bind, bind_assoc, run_bind, run_sample, run_pure, pure_bind,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, hcast, g]
  rw [hsum, ← hterm]
  exact Finset.single_le_sum (f := g) (fun i _ => by
    dsimp only [g]
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
      ENNReal.toReal_nonneg) (Finset.mem_univ idx)

private noncomputable def fixedLoop (sel : Req → BitString mLen) (a : Salt) (pk u : G)
    (y : BitString mLen) (B : SaltedECIESOnline Salt G State Req mLen) :
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) Bool := do
  match ← B (a, pk, none) with
  | Sum.inr b => pure b
  | Sum.inl (req, st) =>
    match ← B (a, pk, some (st, (u, sel req + y))) with
    | Sum.inr b => pure b
    | Sum.inl _ => pure false

private noncomputable def randFixedLoop (a : Salt) (pk u : G)
    (B : SaltedECIESOnline Salt G State Req mLen) :
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) Bool := do
  match ← B (a, pk, none) with
  | Sum.inr b => pure b
  | Sum.inl (_, st) => do
    let ct ← ProbOracleComp.sample ($ᵗ BitString mLen)
    match ← B (a, pk, some (st, (u, ct))) with
    | Sum.inr b => pure b
    | Sum.inl _ => pure false

private noncomputable def twoStageLog (a : Salt) (pk u : G)
    (B : SaltedECIESOnline Salt G State Req mLen) :
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen)
      (Bool × List (SaltedECIESDomain Salt G)) := do
  let (r1, l1) ← logExec (B (a, pk, none)) []
  match r1 with
  | Sum.inr b => pure (b, l1)
  | Sum.inl (_, st) => do
    let ct ← ProbOracleComp.sample ($ᵗ BitString mLen)
    let (_, l2) ← logExec (B (a, pk, some (st, (u, ct)))) l1
    pure (false, l2)

private theorem run_realLoop_update_eq_fixedLoop [DecidableEq Salt] [DecidableEq G]
    (g : G) (sel : Req → BitString mLen) (a : Salt) (x r : ZMod q)
    (H : SaltedECIESDomain Salt G → BitString mLen) (y : BitString mLen)
    (B : SaltedECIESOnline Salt G State Req mLen) :
    let qStar : SaltedECIESDomain Salt G := (a, x • g, r • g, (r * x) • g)
    (saltedECIESRealLoop g sel a x r B).run (fun d => pure (Function.update H qStar y d)) =
      (fixedLoop sel a (x • g) (r • g) y B).run
        (fun d => pure (Function.update H qStar y d)) := by
  intro qStar
  unfold saltedECIESRealLoop fixedLoop
  simp only [run_bind]
  refine congrArg (Bind.bind _) (funext fun r1 => ?_)
  cases r1 with
  | inr b => rfl
  | inl p =>
    dsimp only
    rw [run_bind, run_query, Function.update_self, pure_bind]
    rfl

omit [AddCommGroup G] in
private theorem eval_bind_fixedLoop_eq_rand (sel : Req → BitString mLen)
    (a : Salt) (pk u : G) (H : SaltedECIESDomain Salt G → BitString mLen)
    (B : SaltedECIESOnline Salt G State Req mLen) :
    (PMF.uniformOfFintype (BitString mLen)).bind
      (fun y => ProbComp.eval ((fixedLoop sel a pk u y B).run fun d => pure (H d))) =
    ProbComp.eval ((randFixedLoop a pk u B).run fun d => pure (H d)) := by
  unfold fixedLoop randFixedLoop
  simp only [run_bind, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun r1 => ?_)
  cases r1 with
  | inr b => simp [run_pure, ProbComp.eval_pure, PMF.bind_const]
  | inl p =>
    dsimp only
    rw [run_bind, ProbComp.eval_bind, run_sample, ProbComp.eval_uniform]
    change ((PMF.uniformOfFintype (BitString mLen)).bind
      ((fun ct => ProbComp.eval (((B (a, pk, some (p.2, (u, ct)))) >>= fun
        | Sum.inr b => pure b
        | Sum.inl _ => pure false).run fun d => pure (H d))) ∘ (sel p.1 + ·))) = _
    rw [← PMF.bind_map, Probability.PMF.uniformOfFintype_map_add_left (sel p.1)]

omit [AddCommGroup G] in
private theorem abs_fixedLoop_update_sub_le [DecidableEq Salt] [DecidableEq G]
    (sel : Req → BitString mLen) (a : Salt) (pk u : G) (qStar : SaltedECIESDomain Salt G)
    (H : SaltedECIESDomain Salt G → BitString mLen) (y : BitString mLen)
    (B : SaltedECIESOnline Salt G State Req mLen) :
    |Pr[(fixedLoop sel a pk u y B).run fun d => pure (Function.update H qStar y d)] -
      Pr[(fixedLoop sel a pk u y B).run fun d => pure (H d)]| ≤
      ((ProbComp.eval ((logExec (fixedLoop sel a pk u y B) []).run
          fun d => pure (H d))).toOuterMeasure {z | qStar ∈ z.2}).toReal := by
  let p := fixedLoop sel a pk u y B
  let bad (d : SaltedECIESDomain Salt G) (_ : BitString mLen) : Bool := decide (d = qStar)
  have hiub := ProbOracleComp.identicalUntilBad_latchHandler
    (fun d => PMF.pure (Function.update H qStar y d)) (fun d => PMF.pure (H d)) bad
    fun d _ hd => by simp [Function.update_of_ne (show d ≠ qStar by simpa [bad] using hd)]
  have hdiff := hiub.abs_sub_le p false (fun x => PMF.pure x.1) true
  have hfst (K : SaltedECIESDomain Salt G → BitString mLen) :
      ((runWith (OracleComp.latchHandler (fun d => PMF.pure (K d)) bad) p false).bind
        fun x => PMF.pure x.1) = ProbComp.eval (p.run fun d => pure (K d)) := by
    rw [show ((runWith _ p false).bind fun x => PMF.pure x.1) = (runWith _ p false).map Prod.fst
        from rfl, runWith_latchHandler_map_fst, eval_run]
    simp [OracleComp.interpret]
  rw [hfst, hfst, hiub.bad_eq p false] at hdiff
  have hlat := prob_mem_logExec_eq_latch H qStar p []
  simp only [List.not_mem_nil, decide_false] at hlat
  exact hdiff.trans_eq hlat.symm

omit [AddCommGroup G] in
private theorem hitProb_fixedLoop_eq_log (sel : Req → BitString mLen)
    (a : Salt) (pk u : G) (H : SaltedECIESDomain Salt G → BitString mLen)
    (qStar : SaltedECIESDomain Salt G) (B : SaltedECIESOnline Salt G State Req mLen) :
    ∑ y : BitString mLen, (PMF.uniformOfFintype (BitString mLen) y).toReal *
      ((ProbComp.eval ((logExec (fixedLoop sel a pk u y B) []).run
        fun d => pure (H d))).toOuterMeasure {z | qStar ∈ z.2}).toReal =
      ((ProbComp.eval ((twoStageLog a pk u B).run fun d => pure (H d))).toOuterMeasure
        {z | qStar ∈ z.2}).toReal := by
  have hbind : (PMF.uniformOfFintype (BitString mLen)).bind
      (fun y => (ProbComp.eval ((logExec (fixedLoop sel a pk u y B) []).run
          fun d => pure (H d))).map Prod.snd) =
      (ProbComp.eval ((twoStageLog a pk u B).run fun d => pure (H d))).map Prod.snd := by
    unfold fixedLoop twoStageLog
    simp only [logExec_bind, run_bind, ProbComp.eval_bind, PMF.map_bind]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun ⟨r1, l1⟩ => ?_)
    cases r1 with
    | inr b => simp [logExec_pure, run_pure, ProbComp.eval_pure, PMF.bind_const]
    | inl p =>
      dsimp only
      rw [run_bind, ProbComp.eval_bind, run_sample, ProbComp.eval_uniform]
      have hlog (ct : BitString mLen) :
          (ProbComp.eval ((logExec (B (a, pk, some (p.2, (u, ct))) >>= fun
            | Sum.inr b => pure b | Sum.inl _ => pure false) l1).run
              fun d => pure (H d))).map Prod.snd =
          (ProbComp.eval ((logExec (B (a, pk, some (p.2, (u, ct)))) l1).run
            fun d => pure (H d))).map Prod.snd := by
        simp only [logExec_bind, run_bind, ProbComp.eval_bind, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun ⟨r2, l2⟩ => ?_)
        cases r2 with
        | inl _ =>
          simp only [logExec_pure, run_pure, ProbComp.eval_pure, pmf_norm, Function.comp_apply]
        | inr _ =>
          simp only [logExec_pure, run_pure, ProbComp.eval_pure, pmf_norm, Function.comp_apply]
      simp_rw [hlog]
      change ((PMF.uniformOfFintype (BitString mLen)).bind
        ((fun ct => (ProbComp.eval ((logExec (B (a, pk, some (p.2, (u, ct)))) l1).run
          fun d => pure (H d))).map Prod.snd) ∘ (sel p.1 + ·))) = _
      rw [← PMF.bind_map, Probability.PMF.uniformOfFintype_map_add_left (sel p.1)]
      simp only [run_bind, ProbComp.eval_bind, run_pure, ProbComp.eval_pure,
        pmf_norm, PMF.map]
  have heq := congrArg (fun μ : PMF (List (SaltedECIESDomain Salt G)) =>
    (μ.toOuterMeasure {l | qStar ∈ l}).toReal) hbind
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (Probability.PMF.toOuterMeasure_le_one _ _))] at heq
  simpa only [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq] using heq

omit [AddCommGroup G] in
private theorem length_twoStageLog_le {T : ℕ} (a : Salt) (pk u : G)
    (H : SaltedECIESDomain Salt G → BitString mLen)
    {B : SaltedECIESOnline Salt G State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T)
    {l : List (SaltedECIESDomain Salt G)}
    (hl : l ∈ ((ProbComp.eval ((twoStageLog a pk u B).run fun d => pure (H d))).map
      Prod.snd).support) :
    l.length ≤ 2 * T := by
  rw [PMF.mem_support_map_iff] at hl
  obtain ⟨⟨_, l'⟩, hz, rfl⟩ := hl
  unfold twoStageLog at hz
  rw [run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
  obtain ⟨⟨r1, l1⟩, h1, h2⟩ := hz
  have hl1 : l1.length ≤ T := by
    simpa only [List.length_nil, zero_add] using length_logExec_le H (hB (a, pk, none)) [] h1
  cases r1 with
  | inr _ =>
    simp only [run_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h2
    rcases Prod.mk.inj h2 with ⟨_, rfl⟩
    dsimp only
    omega
  | inl p =>
    rw [run_bind, run_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h2
    obtain ⟨ct, _, h3⟩ := h2
    rw [run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h3
    obtain ⟨⟨_, l2⟩, h4, h5⟩ := h3
    have hl2 : l2.length ≤ l1.length + T :=
      length_logExec_le H (hB (a, pk, some (p.2, (u, ct)))) l1 h4
    simp only [run_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h5
    rcases Prod.mk.inj h5 with ⟨_, rfl⟩
    dsimp only
    omega

private theorem eciesToCDH_succ_map_eq [DecidableEq G] (t : ℕ)
    (a : Salt) (pk u w : G) (H : SaltedECIESDomain Salt G → BitString mLen)
    (B : SaltedECIESOnline Salt G State Req mLen) :
    (ProbComp.eval ((eciesToCDH (t + 1) B (a, pk, u)).run fun d => pure (H d))).map
        (fun w' => decide (w' = w)) =
      ((ProbComp.eval ((twoStageLog a pk u B).run fun d => pure (H d))).map Prod.snd).bind
        fun l => (ProbComp.eval ((pickLogW t l).run fun d => pure (H d))).map
          (fun w' => decide (w' = w)) := by
  unfold eciesToCDH twoStageLog
  simp only [run_bind, ProbComp.eval_bind, PMF.map_bind, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨r1, l1⟩ => ?_)
  cases r1 with
  | inr _ =>
    simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind, pickLogW, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind, pmf_norm]
  | inl p =>
    dsimp only
    simp only [run_bind, ProbComp.eval_bind, run_sample, ProbComp.eval_uniform, run_pure,
      ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, pmf_norm, pickLogW]

private theorem prob_hit_le_eciesToCDH [DecidableEq G] {T : ℕ}
    (a : Salt) (pk u w : G) (H : SaltedECIESDomain Salt G → BitString mLen)
    {B : SaltedECIESOnline Salt G State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    ((ProbComp.eval ((twoStageLog a pk u B).run fun d => pure (H d))).toOuterMeasure
        {z | (a, pk, u, w) ∈ z.2}).toReal ≤
      2 * (T : ℝ) *
        Pr[(fun w' => decide (w' = w)) <$>
          (eciesToCDH T B (a, pk, u)).run fun d => pure (H d)] := by
  let qStar : SaltedECIESDomain Salt G := (a, pk, u, w)
  let μ := (ProbComp.eval ((twoStageLog a pk u B).run fun d => pure (H d))).map Prod.snd
  have hlhs_eq : (ProbComp.eval ((twoStageLog a pk u B).run fun d => pure (H d))).toOuterMeasure
      {z | qStar ∈ z.2} = μ.toOuterMeasure {l | qStar ∈ l} := by
    rw [show {z : Bool × List (SaltedECIESDomain Salt G) | qStar ∈ z.2} =
        Prod.snd ⁻¹' {l | qStar ∈ l} from rfl, ← PMF.toOuterMeasure_map_apply]
  cases T with
  | zero =>
    have h0 : μ.toOuterMeasure {l | qStar ∈ l} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro l hl hmem
      have hlen := length_twoStageLog_le a pk u H hB hl
      rw [List.length_eq_zero_iff.mp (by omega : l.length = 0)] at hmem
      exact absurd hmem (by simp)
    simp [qStar, hlhs_eq, h0]
  | succ t =>
    let pick (l : List (SaltedECIESDomain Salt G)) : ℝ≥0∞ :=
      (ProbComp.eval ((pickLogW t l).run fun d => pure (H d))).map
        (fun w' => decide (w' = w)) true
    have henn : μ.toOuterMeasure {l | qStar ∈ l} ≤
        ((2 * (t + 1) : ℕ) : ℝ≥0∞) *
          (ProbComp.eval ((eciesToCDH (t + 1) B (a, pk, u)).run fun d => pure (H d))).map
            (fun w' => decide (w' = w)) true := by
      rw [PMF.toOuterMeasure_apply, eciesToCDH_succ_map_eq, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun l => ?_
      by_cases hs : l ∈ μ.support
      · by_cases hm : qStar ∈ l
        · rw [Set.indicator_of_mem hm, mul_left_comm]
          have hp := prob_pickLogW_eq_ge t H (length_twoStageLog_le a pk u H hB hs) hm
          have hT_pos : (0 : ℝ) < 2 * ((t + 1 : ℕ) : ℝ) := by positivity
          have hle1 : (1 : ℝ) ≤ ((2 * (t + 1) : ℕ) : ℝ) * (pick l).toReal := by
            have := mul_le_mul_of_nonneg_left hp hT_pos.le
            rw [mul_inv_cancel₀ hT_pos.ne'] at this
            simpa [pick, run_map, ProbComp.eval_map, PMF.toOuterMeasure_map_apply,
              PMF.toOuterMeasure_apply_singleton, Nat.cast_mul, Nat.cast_ofNat] using this
          have h1 : (1 : ℝ≥0∞) ≤ ((2 * (t + 1) : ℕ) : ℝ≥0∞) * pick l :=
            (ENNReal.toReal_le_toReal ENNReal.one_ne_top
              (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _))).mp (by
                rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast]
                exact hle1)
          simpa only [mul_one] using mul_le_mul_right h1 (μ l)
        · rw [Set.indicator_of_notMem hm]
          exact bot_le
      · have hz : μ l = 0 := (PMF.apply_eq_zero_iff _ _).mpr hs
        exact Set.indicator_apply_le'
          (fun _ => by rw [hz, zero_mul, mul_zero])
          (fun _ => by rw [hz, zero_mul, mul_zero])
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) henn
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat] at hreal
    rw [hlhs_eq]
    simpa [run_map, ProbComp.eval_map, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply_singleton] using hreal

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem evalAgainstOracle_sample3 {P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype G] [DecidableEq G] [NeZero q]
    (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P)
    (loop : Salt → ZMod q → ZMod q →
      ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) Bool) :
    evalAgainstOracle O.toPMF (do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let x ← ProbOracleComp.sample ($ᵗ ZMod q)
      let r ← ProbOracleComp.sample ($ᵗ ZMod q)
      loop a x r) =
    (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (ZMod q)).bind fun r => evalAgainstOracle O.toPMF (loop a x r) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext fun x => PMF.bind_comm ..)

private theorem prob_fixed_hit_le {P : ℕ} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [DecidableEq G] [NeZero q] (g : G) (hg : Function.Injective (fun k : ZMod q => k • g))
    (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ x : ZMod q,
      (q : ℝ)⁻¹ * ∑ r : ZMod q,
        (if (a, x • g, r • g, (r * x) • g) ∈ O.fixed then (1 : ℝ) else 0) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) := by
  let f : Salt × ZMod q × ZMod q → SaltedECIESDomain Salt G :=
    fun (a, x, r) => (a, x • g, r • g, (r * x) • g)
  have hfinj : Function.Injective f := by
    rintro ⟨a₁, x₁, r₁⟩ ⟨a₂, x₂, r₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (hg h.2.1) (hg h.2.2.1))
  have hsum_le : ∑ a : Salt, ∑ x : ZMod q, ∑ r : ZMod q,
      (if f (a, x, r) ∈ O.fixed then (1 : ℝ) else 0) ≤ (O.fixed.card : ℝ) :=
    calc _ = ∑ t : Salt × ZMod q × ZMod q, (if f t ∈ O.fixed then (1 : ℝ) else 0) := by
            simp only [Fintype.sum_prod_type]
      _ = ((Finset.univ.filter fun t => f t ∈ O.fixed).card : ℝ) := by simp [Finset.sum_boole]
      _ = (((Finset.univ.filter fun t => f t ∈ O.fixed).image f).card : ℝ) := by
            rw [Finset.card_image_of_injective _ hfinj]
      _ ≤ (O.fixed.card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.image_subset_iff.mpr fun t ht =>
              (Finset.mem_filter.mp ht).2)
  rw [show (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ x : ZMod q,
      (q : ℝ)⁻¹ * ∑ r : ZMod q, (if f (a, x, r) ∈ O.fixed then (1 : ℝ) else 0) =
      (∑ a : Salt, ∑ x : ZMod q, ∑ r : ZMod q, (if f (a, x, r) ∈ O.fixed then (1 : ℝ) else 0)) /
      ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) by
        simp only [← Finset.mul_sum]
        ring]
  exact div_le_div_of_nonneg_right (hsum_le.trans (by exact_mod_cast O.card_le)) (by positivity)

private theorem bfrom_step_unfixed_le {T : ℕ} [DecidableEq Salt] [DecidableEq G]
    (sel : Req → BitString mLen) (a : Salt) (pk u w : G)
    (H : SaltedECIESDomain Salt G → BitString mLen)
    {B : SaltedECIESOnline Salt G State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    |Pr[(PMF.uniformOfFintype (BitString mLen)).bind fun y =>
          ProbComp.eval ((fixedLoop sel a pk u y B).run
            fun d => pure (Function.update H (a, pk, u, w) y d))] -
      Pr[(PMF.uniformOfFintype (BitString mLen)).bind fun y =>
          ProbComp.eval ((fixedLoop sel a pk u y B).run fun d => pure (H d))]| ≤
      2 * (T : ℝ) * Pr[((fun w' => decide (w' = w)) <$>
        eciesToCDH T B (a, pk, u)).run fun d => pure (H d)] := by
  let qStar : SaltedECIESDomain Salt G := (a, pk, u, w)
  rw [Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal,
    ← Finset.sum_sub_distrib]
  have hsum : |∑ y : BitString mLen,
        ((PMF.uniformOfFintype (BitString mLen) y).toReal *
          Pr[(fixedLoop sel a pk u y B).run fun d => pure (Function.update H qStar y d)] -
        (PMF.uniformOfFintype (BitString mLen) y).toReal *
          Pr[(fixedLoop sel a pk u y B).run fun d => pure (H d)])| ≤
      ∑ y : BitString mLen, (PMF.uniformOfFintype (BitString mLen) y).toReal *
        ((ProbComp.eval ((logExec (fixedLoop sel a pk u y B) []).run
          fun d => pure (H d))).toOuterMeasure {z | qStar ∈ z.2}).toReal := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (abs_fixedLoop_update_sub_le sel a pk u qStar H y B) ENNReal.toReal_nonneg
  exact hsum.trans ((hitProb_fixedLoop_eq_log sel a pk u H qStar B).trans_le
    (by simpa only [run_map] using prob_hit_le_eciesToCDH a pk u w H hB))

private theorem bfrom_step_le {P T : ℕ} [Fintype Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] (g : G) (sel : Req → BitString mLen)
    (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P)
    {B : SaltedECIESOnline Salt G State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (x r : ZMod q) :
    let qStar : SaltedECIESDomain Salt G := (a, x • g, r • g, (r * x) • g)
    (Game.advantage
      (evalAgainstOracle O.toPMF (saltedECIESRealLoop g sel a x r B))
      (evalAgainstOracle O.toPMF (saltedECIESRandLoop g a x r B)) : ℝ) ≤
    (if qStar ∈ O.fixed then (1 : ℝ) else 0) +
      2 * (T : ℝ) * Pr[evalAgainstOracle O.toPMF
        ((fun w => decide (w = (r * x) • g)) <$> eciesToCDH T B (a, x • g, r • g))] := by
  intro qStar
  by_cases hfix : qStar ∈ O.fixed
  · rw [ite_eq_left hfix]
    have h1 : (Game.advantage (evalAgainstOracle O.toPMF (saltedECIESRealLoop g sel a x r B))
        (evalAgainstOracle O.toPMF (saltedECIESRandLoop g a x r B)) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)
    have hnn : (0 : ℝ) ≤ 2 * (T : ℝ) * Pr[evalAgainstOracle O.toPMF
        ((fun w => decide (w = (r * x) • g)) <$> eciesToCDH T B (a, x • g, r • g))] :=
      mul_nonneg (by positivity) ENNReal.toReal_nonneg
    linarith
  · rw [ite_eq_right hfix, zero_add]
    have hupd : evalAgainstOracle O.toPMF (saltedECIESRealLoop g sel a x r B) =
        O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString mLen)).bind fun y =>
          ProbComp.eval ((fixedLoop sel a (x • g) (r • g) y B).run
            fun d => pure (Function.update H qStar y d)) := by
      unfold evalAgainstOracle
      conv_lhs => rw [← O.toPMF_bind_update_uniform hfix]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      exact congrArg (O.toPMF.bind ·) (funext fun H =>
        congrArg ((PMF.uniformOfFintype (BitString mLen)).bind ·) (funext fun y =>
          congrArg ProbComp.eval (run_realLoop_update_eq_fixedLoop g sel a x r H y B)))
    have hrand : evalAgainstOracle O.toPMF (saltedECIESRandLoop g a x r B) =
        O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString mLen)).bind fun y =>
          ProbComp.eval ((fixedLoop sel a (x • g) (r • g) y B).run fun d => pure (H d)) := by
      unfold evalAgainstOracle
      exact congrArg (O.toPMF.bind ·) (funext fun H =>
        (eval_bind_fixedLoop_eq_rand sel a (x • g) (r • g) H B).symm)
    rw [hupd, hrand, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun H => (O.toPMF H).toReal *
        (2 * (T : ℝ) * Pr[((fun w => decide (w = (r * x) • g)) <$>
          eciesToCDH T B (a, x • g, r • g)).run fun d => pure (H d)])) fun H _ => ?_).trans_eq ?_
    · rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left
        (bfrom_step_unfixed_le sel a (x • g) (r • g) ((r * x) • g) H hB) ENNReal.toReal_nonneg
    · simp only [evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
      exact Finset.sum_congr rfl fun H _ => by ring

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem advantage_sample3_le [Fintype Salt] [Nonempty Salt] [NeZero q]
    (f g : Salt → ZMod q → ZMod q → PMF Bool) :
    (Game.advantage
      ((PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r => f a x r)
      ((PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r => g a x r) : ℝ) ≤
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ x : ZMod q,
      (q : ℝ)⁻¹ * ∑ r : ZMod q, (Game.advantage (f a x r) (g a x r) : ℝ) := by
  have hstep1 := NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg
    (fun a : Salt => (PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (ZMod q)).bind fun r => f a x r)
    (fun a : Salt => (PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (ZMod q)).bind fun r => g a x r))
  push_cast [div_eq_inv_mul] at hstep1
  refine hstep1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have hstep2 := NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg
    (fun x : ZMod q => (PMF.uniformOfFintype (ZMod q)).bind fun r => f a x r)
    (fun x : ZMod q => (PMF.uniformOfFintype (ZMod q)).bind fun r => g a x r))
  push_cast [ZMod.card, div_eq_inv_mul] at hstep2
  refine hstep2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have hstep3 := NNReal.coe_le_coe.mpr
    (Game.advantage_bind_uniformOfFintype_le_avg (fun r : ZMod q => f a x r) (g a x))
  push_cast [ZMod.card, div_eq_inv_mul] at hstep3
  exact hstep3

private theorem bfrom_sel_rand_le {P T : ℕ} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [NeZero q] (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g)) (sel : Req → BitString mLen)
    (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P)
    {B : SaltedECIESOnline Salt G State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedECIESRealExp q g sel) B)
      (bfromGame O (saltedECIESRandExp q g) B) : ℝ) ≤
    (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      2 * (T : ℝ) *
        (Game.succProbability (bfromGame O (saltedCDHExp q g) (eciesToCDH T B)) : ℝ) := by
  have hC : Pr[bfromGame O (saltedCDHExp q g) (eciesToCDH T B)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ x : ZMod q,
        (q : ℝ)⁻¹ * ∑ r : ZMod q, Pr[evalAgainstOracle O.toPMF
          ((fun w => decide (w = (r * x) • g)) <$> eciesToCDH T B (a, x • g, r • g))] := by
    have hcdh_eq : saltedCDHExp q g (eciesToCDH T B) =
        ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
          ProbOracleComp.sample ($ᵗ ZMod q) >>= fun x =>
            ProbOracleComp.sample ($ᵗ ZMod q) >>= fun r =>
              (fun w => decide (w = (r * x) • g)) <$> eciesToCDH T B (a, x • g, r • g) := by
      unfold saltedCDHExp
      refine congrArg (Bind.bind _) (funext fun a =>
        congrArg (Bind.bind _) (funext fun x =>
          congrArg (Bind.bind _) (funext fun r => ?_)))
      rw [map_eq_pure_bind]
      exact congrArg (Bind.bind _) (funext fun w => congrArg pure (by simp))
    change Pr[evalAgainstOracle O.toPMF (saltedCDHExp q g (eciesToCDH T B))] = _
    rw [hcdh_eq, evalAgainstOracle_sample3]
    simp only [Probability.PMF.uniformOfFintype_bind_apply_toReal, ZMod.card, div_eq_inv_mul]
  rw [bfromGame_eq, bfromGame_eq, saltedECIESRealExp, saltedECIESRandExp,
    evalAgainstOracle_sample3, evalAgainstOracle_sample3, Game.coe_succProbability, hC]
  have htri := advantage_sample3_le (Salt := Salt) (q := q)
    (fun a x r => evalAgainstOracle O.toPMF (saltedECIESRealLoop g sel a x r B))
    (fun a x r => evalAgainstOracle O.toPMF (saltedECIESRandLoop g a x r B))
  have hsum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := (Finset.univ : Finset Salt)) fun a _ =>
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod q))) fun x _ =>
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod q))) fun r _ =>
              bfrom_step_le g sel O hB a x r) (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹))
        (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹))
    (by positivity : (0 : ℝ) ≤ (Fintype.card Salt : ℝ)⁻¹)
  simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum] at hsum
  have hfix_bd := prob_fixed_hit_le g hg O
  simp only [← Finset.mul_sum] at hfix_bd
  have heq_r : (Fintype.card Salt : ℝ)⁻¹ * ((q : ℝ)⁻¹ * ((q : ℝ)⁻¹ *
      (2 * (T : ℝ) * ∑ a : Salt, ∑ x : ZMod q, ∑ r : ZMod q, Pr[evalAgainstOracle O.toPMF
        ((fun w => decide (w = (r * x) • g)) <$> eciesToCDH T B (a, x • g, r • g))]))) =
      2 * (T : ℝ) * ((Fintype.card Salt : ℝ)⁻¹ * ((q : ℝ)⁻¹ * ((q : ℝ)⁻¹ *
        ∑ a : Salt, ∑ x : ZMod q, ∑ r : ZMod q, Pr[evalAgainstOracle O.toPMF
          ((fun w => decide (w = (r * x) • g)) <$> eciesToCDH T B (a, x • g, r • g))]))) := by ring
  simp only [← Finset.mul_sum] at htri ⊢
  linarith [htri, hsum, hfix_bd, heq_r]

end CoreReduction

/-! ### Public `BF-ROM` and `AI-ROM` Bounds -/

section Bounds

variable {Salt G State : Type} {q mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]

/-- **BF-ROM Salted Hashed-ElGamal `IND$-CPA` Bound.** -/
public theorem bfrom_saltedECIESRealRand_le {P T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P)
    (B : SaltedECIESOnline Salt G State (BitString mLen) mLen)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedECIESRealExp q g id) B)
      (bfromGame O (saltedECIESRandExp q g) B) : ℝ) ≤
    (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      2 * (T : ℝ) *
        (Game.succProbability (bfromGame O (saltedCDHExp q g) (eciesToCDH T B)) : ℝ) :=
  bfrom_sel_rand_le g hg id O hB

/-- **BF-ROM Salted Hashed-ElGamal Left-vs-Right `IND-CPA` Bound.** -/
public theorem bfrom_saltedECIESLR_le {P T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P)
    (B : SaltedECIESOnline Salt G State (BitString mLen × BitString mLen) mLen)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedECIESLRExp q g false) B)
      (bfromGame O (saltedECIESLRExp q g true) B) : ℝ) ≤
    2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      4 * (T : ℝ) *
        (Game.succProbability (bfromGame O (saltedCDHExp q g) (eciesToCDH T B)) : ℝ) := by
  have hL := bfrom_sel_rand_le g hg (fun p : BitString mLen × BitString mLen => p.1) O hB
  have hR := bfrom_sel_rand_le g hg (fun p : BitString mLen × BitString mLen => p.2) O hB
  have htri : (Game.advantage (bfromGame O (saltedECIESLRExp q g false) B)
      (bfromGame O (saltedECIESLRExp q g true) B) : ℝ) ≤
      (Game.advantage (bfromGame O (saltedECIESRealExp q g Prod.fst) B)
        (bfromGame O (saltedECIESRandExp q g) B) : ℝ) +
      (Game.advantage (bfromGame O (saltedECIESRealExp q g Prod.snd) B)
        (bfromGame O (saltedECIESRandExp q g) B) : ℝ) := by
    have h := Game.advantage_triangle
      (bfromGame O (saltedECIESRealExp q g Prod.fst) B)
      (bfromGame O (saltedECIESRandExp q g) B)
      (bfromGame O (saltedECIESRealExp q g Prod.snd) B)
    rw [Game.advantage_comm (bfromGame O (saltedECIESRandExp q g) B)] at h
    exact_mod_cast h
  have h2 : 2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) =
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) := by ring
  linarith [hL, hR, htri, h2]

/-- **AI-ROM Salted Hashed-ElGamal `IND$-CPA` Bound (universal `BF-ROM` `CDH` hypothesis).** -/
public theorem airom_saltedECIESRealRand_of_cdh_le {S T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : SaltedECIESAdversary Salt G State (BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hcdh : ∀ (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P)
      (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedCDHExp q g) (eciesToCDH T (A.online σ))) : ℝ) ≤ ε) :
    (Game.advantage (saltedECIESRealGame q g A) (saltedECIESRandGame q g A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + 2 * (T : ℝ) * ε) +
        2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedECIESRealExp q g id) (saltedECIESRandExp q g)
    (fun _ hB => isQueryBounded_saltedECIESRealExp g id hB)
    (fun _ hB => (isQueryBounded_saltedECIESRandExp g hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ => by
      have h := bfrom_saltedECIESRealRand_le g hg O (A.online σ) (hA.online_bounded σ)
      have hm := mul_le_mul_of_nonneg_left (hcdh O σ) (by positivity : (0 : ℝ) ≤ 2 * (T : ℝ))
      linarith

/-- **AI-ROM Salted Hashed-ElGamal `IND$-CPA` Bound (`bfromMaxSucc` form).** -/
public theorem airom_saltedECIESRealRand_le {S T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : SaltedECIESAdversary Salt G State (BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedECIESRealGame q g A) (saltedECIESRandGame q g A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        2 * (T : ℝ) *
          (bfromMaxSucc (SaltedECIESDomain Salt G) (BitString mLen) P (2 * T)
            (saltedCDHExp q g) : ℝ)) +
        2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedECIESRealRand_of_cdh_le g hg A hA hP hslack fun O σ => by
    exact_mod_cast le_bfromMaxSucc O (saltedCDHExp q g) (eciesToCDH T (A.online σ))
      (isQueryBounded_eciesToCDH (hA.online_bounded σ))

/-- **AI-ROM Salted Hashed-ElGamal Left-vs-Right `IND-CPA` Bound (`bfromMaxSucc` form).** -/
public theorem airom_saltedECIESLR_le {S T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : SaltedECIESAdversary Salt G State (BitString mLen × BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedECIESLRGame q g false A) (saltedECIESLRGame q g true A) : ℝ) ≤
      (2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        4 * (T : ℝ) *
          (bfromMaxSucc (SaltedECIESDomain Salt G) (BitString mLen) P (2 * T)
            (saltedCDHExp q g) : ℝ)) +
        2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedECIESLRExp q g false) (saltedECIESLRExp q g true)
    (fun _ hB => isQueryBounded_saltedECIESLRExp g false hB)
    (fun _ hB => isQueryBounded_saltedECIESLRExp g true hB)
    A hA hP hslack fun O σ => by
      have h := bfrom_saltedECIESLR_le g hg O (A.online σ) (hA.online_bounded σ)
      have hle : (Game.succProbability (bfromGame O (saltedCDHExp q g)
          (eciesToCDH T (A.online σ))) : ℝ) ≤
          (bfromMaxSucc (SaltedECIESDomain Salt G) (BitString mLen) P (2 * T)
            (saltedCDHExp q g) : ℝ) := by
        exact_mod_cast le_bfromMaxSucc O (saltedCDHExp q g) (eciesToCDH T (A.online σ))
          (isQueryBounded_eciesToCDH (hA.online_bounded σ))
      have hm := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4 * (T : ℝ))
      linarith

end Bounds

end Cslib.Crypto.AIROM.SaltedECIES
