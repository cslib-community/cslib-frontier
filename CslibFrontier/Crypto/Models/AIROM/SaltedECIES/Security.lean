/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Log
import CslibFrontier.Crypto.Game.CloseTo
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
          pure (if hi : i.val < log.length then
            match log[i.val] with | (_, _, _, w) => w else 0)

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
          (pure (if hi : i.val < log.length then
              match log[i.val] with | (_, _, _, w) => w else 0) :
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
  pure (if hi : i.val < log.length then
    match log[i.val] with | (_, _, _, w) => w else 0)

private noncomputable def coreLoop (sel : Req → BitString mLen) (a : Salt) (pk u : G)
    (y : BitString mLen) (B : SaltedECIESOnline Salt G State Req mLen) :
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) ((Req × State) ⊕ Bool) := do
  match ← B (a, pk, none) with
  | Sum.inr b => pure (Sum.inr b)
  | Sum.inl (req, st) => B (a, pk, some (st, (u, sel req + y)))

private noncomputable def twoStageLog (a : Salt) (pk u : G)
    (B : SaltedECIESOnline Salt G State Req mLen) :
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen)
      (List (SaltedECIESDomain Salt G)) := do
  let (r1, l1) ← logExec (B (a, pk, none)) []
  match r1 with
  | Sum.inr _ => pure l1
  | Sum.inl (_, st) => do
    let ct ← ProbOracleComp.sample ($ᵗ BitString mLen)
    let (_, l2) ← logExec (B (a, pk, some (st, (u, ct)))) l1
    pure l2

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem unif_bind_match_add {α β : Type} (μ : PMF α) (fst : α → Sum (Req × State) Bool)
    (sel : Req → BitString mLen) (gInr : α → Bool → PMF β)
    (gInl : α → State → BitString mLen → PMF β) :
    (PMF.uniformOfFintype (BitString mLen)).bind (fun y => μ.bind fun s =>
      match fst s with
      | Sum.inr b => gInr s b
      | Sum.inl (req, st) => gInl s st (sel req + y)) =
    μ.bind fun s => match fst s with
      | Sum.inr b => gInr s b
      | Sum.inl (_, st) => (PMF.uniformOfFintype (BitString mLen)).bind (gInl s st) := by
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  cases fst s with
  | inr b => simp [PMF.bind_const]
  | inl p => exact Probability.PMF.uniformOfFintype_bind_add_left (sel p.1) (gInl s p.2)

omit [AddCommGroup G] in
private theorem length_twoStageLog_le {T : ℕ} (a : Salt) (pk u : G)
    (H : SaltedECIESDomain Salt G → BitString mLen)
    {B : SaltedECIESOnline Salt G State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T)
    {l : List (SaltedECIESDomain Salt G)}
    (hl : l ∈ (ProbComp.eval ((twoStageLog a pk u B).run fun d => pure (H d))).support) :
    l.length ≤ 2 * T := by
  unfold twoStageLog at hl
  rw [run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hl
  obtain ⟨⟨r1, l1⟩, h1, h2⟩ := hl
  have hl1 : l1.length ≤ T := by
    simpa only [List.length_nil, zero_add] using length_logExec_le H (hB (a, pk, none)) [] h1
  cases r1 with
  | inr _ =>
    simp only [run_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h2
    subst h2
    omega
  | inl p =>
    rw [run_bind, run_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h2
    obtain ⟨ct, _, h3⟩ := h2
    rw [run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h3
    obtain ⟨⟨_, l2⟩, h4, h5⟩ := h3
    have hl2 := length_logExec_le H (hB (a, pk, some (p.2, (u, ct)))) l1 h4
    simp only [run_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h5
    subst h5
    dsimp only at hl2
    omega

private theorem prob_hit_le_eciesToCDH [DecidableEq G] {T : ℕ} (a : Salt) (pk u w : G)
    (H : SaltedECIESDomain Salt G → BitString mLen) {B : SaltedECIESOnline Salt G State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (ProbComp.eval ((twoStageLog a pk u B).run fun d => pure (H d))).toOuterMeasure
        {l | (a, pk, u, w) ∈ l} ≤ ((2 * T : ℕ) : ℝ≥0∞) *
      (ProbComp.eval ((eciesToCDH T B (a, pk, u)).run fun d => pure (H d))).map
        (fun w' => decide (w' = w)) true := by
  let μ := ProbComp.eval ((twoStageLog a pk u B).run fun d => pure (H d))
  cases T with
  | zero =>
    simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, nonpos_iff_eq_zero,
      PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro l hl hm
    have := length_twoStageLog_le a pk u H hB hl
    simp [List.length_eq_zero_iff.mp (by omega : l.length = 0)] at hm
  | succ t =>
    rw [PMF.toOuterMeasure_apply, show eciesToCDH (t + 1) B (a, pk, u) =
        twoStageLog a pk u B >>= pickLogW t by
      simp only [eciesToCDH, twoStageLog, bind_assoc]
      exact congrArg _ (funext fun ⟨r, _⟩ => by cases r <;> rfl),
      run_bind, ProbComp.eval_bind, PMF.map_bind, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun l => ?_
    change {l | (a, pk, u, w) ∈ l}.indicator μ l ≤ _
    by_cases hs : l ∈ μ.support
    · by_cases hm : l ∈ {l | (a, pk, u, w) ∈ l}
      · have := length_twoStageLog_le a pk u H hB hs
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hm
        rw [Set.indicator_of_mem hm, mul_left_comm]
        refine (mul_one (μ l)).symm.le.trans (mul_le_mul_right ?_ _)
        rw [pickLogW, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
          PMF.map_bind, Probability.PMF.uniformOfFintype_bind_apply, ← mul_assoc, Fintype.card_fin,
          show 2 * (t + 1) = 2 * t + 2 by omega,
          ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]
        exact (by simp [hj, hget, run_pure, pmf_norm] : (1 : ℝ≥0∞) ≤ _).trans
          (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ (⟨j, by omega⟩ : Fin _)))
      · simp [Set.indicator_of_notMem hm]
    · rw [Set.indicator_apply_eq_zero.mpr fun _ => (PMF.apply_eq_zero_iff μ l).mpr hs]
      exact bot_le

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
    (PMF.uniformOfFintype (Salt × ZMod q × ZMod q)).bind fun t =>
      evalAgainstOracle O.toPMF (loop t.1 t.2.1 t.2.2) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  have hprod (H : SaltedECIESDomain Salt G → BitString mLen) :
      ((PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          ProbComp.eval ((loop a x r).run fun d => pure (H d))) =
      (PMF.uniformOfFintype (Salt × ZMod q × ZMod q)).bind fun t =>
        ProbComp.eval ((loop t.1 t.2.1 t.2.2).run fun d => pure (H d)) := by
    refine (congrArg _ (funext fun a => Probability.PMF.uniformOfFintype_bind_bind_equiv
      (Equiv.refl (ZMod q × ZMod q))
      fun p => ProbComp.eval ((loop a p.1 p.2).run fun d => pure (H d)))).trans ?_
    exact Probability.PMF.uniformOfFintype_bind_bind_equiv
      (Equiv.refl (Salt × ZMod q × ZMod q))
      fun t => ProbComp.eval ((loop t.1 t.2.1 t.2.2).run fun d => pure (H d))
  exact (congrArg (O.toPMF.bind ·) (funext hprod)).trans (PMF.bind_comm ..)

private theorem bfrom_step_le {P T : ℕ} [Fintype Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] (g : G) (sel : Req → BitString mLen)
    (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P)
    {B : SaltedECIESOnline Salt G State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (x r : ZMod q) :
    let qStar : SaltedECIESDomain Salt G := (a, x • g, r • g, (r * x) • g)
    (Game.advantage (evalAgainstOracle O.toPMF (saltedECIESRealLoop g sel a x r B))
      (evalAgainstOracle O.toPMF (saltedECIESRandLoop g a x r B)) : ℝ) ≤
    (if qStar ∈ O.fixed then (1 : ℝ) else 0) + 2 * (T : ℝ) * Pr[evalAgainstOracle O.toPMF
      ((fun w => decide (w = (r * x) • g)) <$> eciesToCDH T B (a, x • g, r • g))] := by
  intro qStar
  split_ifs with hfix
  · exact le_add_of_le_of_nonneg (NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)) (by positivity)
  rw [zero_add]
  let U := PMF.uniformOfFintype (BitString mLen)
  let loop y := coreLoop sel a (x • g) (r • g) y B
  let post : (Req × State) ⊕ Bool → Bool := fun | .inr b => b | .inl _ => false
  let o (K : SaltedECIESDomain Salt G → BitString mLen) d := (pure (K d) : ProbComp _)
  have htail K (p : ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) _) :
      (ProbComp.eval (p.run (o K))).bind (fun r' => ProbComp.eval (((match r' with
        | .inr b => pure b | .inl _ => pure false) :
          ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) Bool).run (o K))) =
      (ProbComp.eval (p.run (o K))).map post := by
    rw [← PMF.bind_pure_comp]
    exact congrArg _ (funext fun r' => by cases r' <;> simp [post, run_pure])
  have hupd : evalAgainstOracle O.toPMF (saltedECIESRealLoop g sel a x r B) = O.toPMF.bind fun H =>
      U.bind fun y => (ProbComp.eval ((loop y).run (o (Function.update H qStar y)))).map post := by
    unfold evalAgainstOracle
    conv_lhs => rw [← O.toPMF_bind_update_uniform hfix]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, saltedECIESRealLoop, loop, coreLoop,
      run_bind, ProbComp.eval_bind, PMF.map_bind, U, o]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun
      | .inr _ => by simp [post, run_pure, pmf_norm]
      | .inl _ => by
        simp only [qStar, run_bind, run_query, Function.update_self, pure_bind, ProbComp.eval_bind]
        exact htail _ _)))
  have hrand : evalAgainstOracle O.toPMF (saltedECIESRandLoop g a x r B) =
      O.toPMF.bind fun H => U.bind fun y => (ProbComp.eval ((loop y).run (o H))).map post := by
    refine congrArg (O.toPMF.bind ·) (funext fun H => Eq.symm ?_)
    simp only [saltedECIESRandLoop, loop, coreLoop, run_bind, ProbComp.eval_bind, PMF.map_bind, o]
    refine (congrArg _ (funext fun _ => congrArg _ (funext fun
      | .inr _ => by simp [post, run_pure, pmf_norm] | .inl _ => rfl))).trans <|
      (unif_bind_match_add _ id sel (fun _ => PMF.pure) fun _ st ct =>
        (ProbComp.eval ((B (a, x • g, some (st, (r • g, ct)))).run (o H))).map post).trans <|
      congrArg (PMF.bind _) (funext fun
        | .inr _ => by simp [run_pure]
        | .inl _ => by
          dsimp only [id]
          simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
          exact congrArg (PMF.bind _) (funext fun _ => (htail H _).symm))
  rw [hupd, hrand, show ∀ g1 g2 : Game, (Game.advantage g1 g2 : ℝ) =
      (Game.advantage g1 g2 : ℝ≥0∞).toReal from fun _ _ => rfl]
  refine (ENNReal.toReal_mono (b := ((2 * T : ℕ) : ℝ≥0∞) * evalAgainstOracle O.toPMF
      ((fun w => decide (w = (r * x) • g)) <$> eciesToCDH T B (a, x • g, r • g)) true)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) ?_).trans_eq
    (by simp [ENNReal.toReal_mul, Nat.cast_mul, Nat.cast_ofNat])
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans <|
    (tsum_le_tsum fun H => mul_le_mul_right ?_ _).trans_eq (by
      simp only [evalAgainstOracle, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => mul_left_comm _ _ _)
  refine (Game.coe_advantage_bind_le_tsum U _ _).trans <|
    (tsum_le_tsum (g := fun y => U y * (ProbComp.eval ((logExec (loop y) []).run
      (o H))).toOuterMeasure {z | qStar ∈ z.2}) fun y => mul_le_mul_right ?_ _).trans ?_
  · have hc := ((ProbOracleComp.identicalUntilBad_latchHandler (fun d => PMF.pure (H d))
      (fun d => PMF.pure (Function.update H qStar y d)) (fun d _ => decide (d = qStar))
      fun d _ hd => by simp [Function.update_of_ne (show d ≠ qStar by simpa using hd)]
      ).closeTo_run (loop y) false).map Prod.fst
    rw [runWith_latchHandler_map_fst, runWith_latchHandler_map_fst, interpret_pure_eq_eval_run,
      interpret_pure_eq_eval_run] at hc
    exact (Game.coe_advantage_map_le_of_closeTo hc.symm post).trans_eq <|
      (ENNReal.toReal_eq_toReal_iff' (PMF.toOuterMeasure_ne_top _ _)
        (PMF.toOuterMeasure_ne_top _ _)).mp <| by
        simpa using (prob_mem_logExec_eq_latch H qStar (loop y) []).symm
  · have hlog : (U.bind fun y => (ProbComp.eval ((logExec (loop y) []).run (o H))).map Prod.snd)
        = ProbComp.eval ((twoStageLog a (x • g) (r • g) B).run (o H)) := by
      refine (congrArg (U.bind ·) (funext fun y => ?_)).trans
        ((unif_bind_match_add (ProbComp.eval ((logExec (B (a, x • g, none)) []).run (o H)))
          Prod.fst sel (fun z _ => PMF.pure z.2) fun z st ct =>
            (ProbComp.eval ((logExec (B (a, x • g, some (st, (r • g, ct))))
              z.2).run (o H))).map Prod.snd).trans ?_)
      · simp only [loop, coreLoop, logExec_bind, run_bind, ProbComp.eval_bind, PMF.map_bind]
        exact congrArg _ (funext fun p => by cases p.1 <;> simp [logExec_pure, run_pure, pmf_norm])
      · simp only [twoStageLog, run_bind, ProbComp.eval_bind]
        exact congrArg _ (funext fun p => by cases p.1 <;> simp [run_sample, run_pure, pmf_norm])
    refine (by
      rw [← hlog, PMF.toOuterMeasure_bind_apply]
      simp only [PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq] :
      _ = (ProbComp.eval ((twoStageLog a (x • g) (r • g) B).run (o H))).toOuterMeasure
        {l | qStar ∈ l}).le.trans ?_
    simpa [run_map, ProbComp.eval_map, o] using
      prob_hit_le_eciesToCDH a (x • g) (r • g) ((r * x) • g) H hB

private theorem bfrom_sel_rand_le {P T : ℕ} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [NeZero q] (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g)) (sel : Req → BitString mLen)
    (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P)
    {B : SaltedECIESOnline Salt G State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedECIESRealExp q g sel) B)
      (bfromGame O (saltedECIESRandExp q g) B) : ℝ) ≤
    (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + 2 * (T : ℝ) *
      (Game.succProbability (bfromGame O (saltedCDHExp q g) (eciesToCDH T B)) : ℝ) := by
  let f (t : Salt × ZMod q × ZMod q) := (t.1, t.2.1 • g, t.2.2 • g, (t.2.2 * t.2.1) • g)
  have hcard : (Fintype.card (Salt × ZMod q × ZMod q) : ℝ) =
      (Fintype.card Salt : ℝ) * (q : ℝ) ^ 2 := by simp [Fintype.card_prod, ZMod.card, sq]
  have hcdh : saltedCDHExp q g (eciesToCDH T B) = (do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let x ← ProbOracleComp.sample ($ᵗ ZMod q)
      let r ← ProbOracleComp.sample ($ᵗ ZMod q)
      (fun w => decide (w = (r * x) • g)) <$> eciesToCDH T B (a, x • g, r • g)) := by
    simp only [saltedCDHExp, map_eq_pure_bind]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun _ => congrArg pure (decide_eq_decide.mpr Iff.rfl)))))
  rw [bfromGame_eq, bfromGame_eq, saltedECIESRealExp, saltedECIESRandExp, evalAgainstOracle_sample3,
    evalAgainstOracle_sample3, Game.coe_succProbability, bfromGame_eq, hcdh,
    evalAgainstOracle_sample3, Probability.PMF.uniformOfFintype_bind_apply_toReal]
  refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg
    (fun t : Salt × ZMod q × ZMod q =>
      evalAgainstOracle O.toPMF (saltedECIESRealLoop g sel t.1 t.2.1 t.2.2 B))
    (fun t => evalAgainstOracle O.toPMF (saltedECIESRandLoop g t.1 t.2.1 t.2.2 B)))).trans ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum, hcard]
  refine (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun t _ => bfrom_step_le g sel O hB t.1 t.2.1 t.2.2)
    (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) le_rfl
  rw [Finset.sum_boole]
  exact_mod_cast (Finset.card_le_card_of_injOn f
    (s := Finset.univ.filter fun t => f t ∈ O.fixed)
    (t := O.fixed) (fun _ ht => (Finset.mem_filter.mp ht).2)
    fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h => by
      simp only [f, Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext (hg h.2.1) (hg h.2.2.1))).trans O.card_le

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
