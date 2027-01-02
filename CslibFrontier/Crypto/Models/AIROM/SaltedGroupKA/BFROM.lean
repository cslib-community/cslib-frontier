/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Defs
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Internal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bit-Fixing Random Oracle (`BF-ROM`) Bounds for Salted Group Key Agreement

Proves concrete `(P, T)`-`BF-ROM` session-key indistinguishability bounds for adaptive
multi-session salted Burmester-Desmedt group key agreement:

* **Unconditional `T = 0` bounds:** for zero-RO-query adversaries (`T = 0`) and any number `q` of
  adaptive honest `.execute` queries on `sid != testSid`, both real-vs-random and left-vs-right
  advantages are at most `P / |Salt|` (charging fixed salts `O.fixed.image SaltedGroupKADomain.salt`
  once, with no hardness assumption and no injectivity assumption on `k |-> k * g`).
* **Conditional `#25914` `(P, T)`-`BF-ROM` reduction steps:** for general `T`, bounds real-vs-random
  advantage by `P / |Salt| + epsHit` (via `saltedGroupKAHitExperiment`) and
  `P / |Salt| + ((q + 2) * T) * epsCdh` (via `saltedGroupKAExtractCDHExperiment`), and bounds
  left-vs-right advantage by `P / |Salt| + 2 * ((q + 2) * T) * epsCdh` (via
  `saltedGroupKALRExtractCDHExperiment`, charging fixed salts once before the triangle inequality).

**Scope disclosure (tracking issue #25914):** The conditional `*_of_hit_le` and `*_of_cdh_le`
theorems are intermediate reduction steps, not standalone computational security theorems: their
premises directly bound the proof-built hitting / query-extraction experiments
`saltedGroupKAHitExperiment`, `saltedGroupKAExtractCDHExperiment`, and
`saltedGroupKALRExtractCDHExperiment` for a computationally unbounded query-bounded adversary `B`
with no adversary efficiency class or reduction efficiency certificate. Standalone computational
BD-CDH security of salted group key agreement remains open.

## Main results

* `Cslib.Crypto.AIROM.SaltedGroupKA.bfrom_saltedGroupKARealRand_zero_le`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.bfrom_saltedGroupKALR_zero_le`: unconditional `T = 0`
  `BF-ROM` bounds `<= P / |Salt|`.
* `Cslib.Crypto.AIROM.SaltedGroupKA.bfrom_saltedGroupKARealRand_le_of_hit_le`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.bfrom_saltedGroupKARealRand_le_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.bfrom_saltedGroupKALR_le_of_cdh_le`: conditional `#25914`
  `(P, T)`-`BF-ROM` reduction steps.
-/

namespace Cslib.Crypto.AIROM.SaltedGroupKA

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Helpers

variable {G Salt Sid State : Type} {m kLen : ℕ}
  [AddCommGroup G] [NeZero m]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Sid] [DecidableEq Sid] [Fintype G] [DecidableEq G]

private theorem unif_bind_pairSide {α : Type} (side : Bool)
    (f : SessionKeyPair kLen → PMF α) :
    ((PMF.uniformOfFintype (BitString kLen)).bind fun u =>
      (PMF.uniformOfFintype (BitString kLen)).bind fun v =>
        f (if side then ⟨v, u⟩ else ⟨u, v⟩)) =
    (PMF.uniformOfFintype (SessionKeyPair kLen)).bind f := by
  cases side with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (Probability.PMF.uniformOfFintype_bind_bind_equiv (sessionKeyPairEquiv kLen).symm f)
  | true =>
    simp only [↓reduceIte]
    rw [PMF.bind_comm]
    exact (Probability.PMF.uniformOfFintype_bind_bind_equiv (sessionKeyPairEquiv kLen).symm f)

private theorem adv_bind_le_prob_bind {α : Type} (μ : PMF α) (f g h : α → PMF Bool)
    (hpt : ∀ a, (Game.advantage (f a) (g a) : ℝ) ≤ Pr[h a]) :
    (Game.advantage (μ.bind f) (μ.bind g) : ℝ) ≤ Pr[μ.bind h] := by
  rw [← ENNReal.coe_toReal]
  refine (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_).trans_eq rfl
  refine (Game.coe_advantage_bind_le_tsum μ f g).trans ?_
  rw [PMF.bind_apply]
  refine tsum_le_tsum fun a => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [← ENNReal.toReal_le_toReal ENNReal.coe_ne_top (PMF.apply_ne_top _ _), ENNReal.coe_toReal]
  exact hpt a

omit [Nonempty Salt] in
private theorem unfixed_realRand_point_le (F : Type) [CommRing F] [Fintype F] [Module F G]
    {P q : ℕ} (g : G) (testSid : Sid)
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    (B : SaltedGroupKAOnline Salt Sid m kLen G (BitString kLen) State)
    (a : Salt) (rStar : ZMod m → F)
    (hfree : (⟨a, ⟨testSid, bdTranscript g rStar⟩, bdSharedSecret g rStar⟩ :
      SaltedGroupKADomain Salt Sid m G) ∉ O.fixed) :
    let trStar : GroupKATranscript Sid m G := ⟨testSid, bdTranscript g rStar⟩
    let sStar := bdSharedSecret g rStar
    let trace := OracleComp.traceHandler
      (ProbOracleComp.query
        (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
      (bdTraceEmit a trStar)
    (Game.advantage
      (evalAgainstOracle O.toPMF (saltedGroupKAPreLoop F g a testSid trStar
        (ProbOracleComp.query ⟨a, trStar, sStar⟩) B q none none))
      (evalAgainstOracle O.toPMF (saltedGroupKAPreLoop F g a testSid trStar
        (ProbOracleComp.sample ($ᵗ BitString kLen)) B q none none)) : ℝ) ≤
    Pr[evalAgainstOracle O.toPMF (do
      let u ← ProbOracleComp.sample ($ᵗ BitString kLen)
      let (_, cands) ← (ProbOracleComp.simulateState trace
        (saltedGroupKAPreLoop F g a testSid trStar (pure u) B q none none)).run []
      return decide (sStar ∈ cands))] := by
  intro trStar sStar trace
  let qStar : SaltedGroupKADomain Salt Sid m G := ⟨a, trStar, sStar⟩
  let U := PMF.uniformOfFintype (BitString kLen)
  have hreal : evalAgainstOracle O.toPMF (saltedGroupKAPreLoop F g a testSid trStar
      (ProbOracleComp.query qStar) B q none none) =
      O.toPMF.bind fun H => U.bind fun u =>
        ProbComp.eval ((saltedGroupKAPreLoop F g a testSid trStar (pure u) B q none none).run
          fun d => pure (Function.update H qStar u d)) := by
    conv_lhs => rw [evalAgainstOracle, ← O.toPMF_bind_update_uniform hfree]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg (O.toPMF.bind ·) (funext fun H => congrArg (U.bind ·) (funext fun u => ?_))
    rw [eval_preLoop_eq_bind_pure]
    simp [qStar, trStar, sStar, run_query, ProbComp.eval_pure, PMF.pure_bind]
  have hrand : evalAgainstOracle O.toPMF (saltedGroupKAPreLoop F g a testSid trStar
      (ProbOracleComp.sample ($ᵗ BitString kLen)) B q none none) =
      O.toPMF.bind fun H => U.bind fun u =>
        ProbComp.eval ((saltedGroupKAPreLoop F g a testSid trStar (pure u) B q none none).run
          fun d => pure (H d)) := by
    refine congrArg (O.toPMF.bind ·) (funext fun H => ?_)
    rw [eval_preLoop_eq_bind_pure]
    simp [U, run_sample, ProbComp.eval_uniform]
  have hhit : evalAgainstOracle O.toPMF (do
      let u ← ProbOracleComp.sample ($ᵗ BitString kLen)
      let (_, cands) ← (ProbOracleComp.simulateState trace
        (saltedGroupKAPreLoop F g a testSid trStar (pure u) B q none none)).run []
      return decide (sStar ∈ cands)) =
      O.toPMF.bind fun H => U.bind fun u =>
        ProbComp.eval ((fun z : Bool × List G => decide (sStar ∈ z.2)) <$>
          ((ProbOracleComp.simulateState trace
            (saltedGroupKAPreLoop F g a testSid trStar (pure u) B q none none)).run []).run
              fun d => pure (H d)) := by
    refine congrArg (O.toPMF.bind ·) (funext fun H => ?_)
    simp only [U, run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    refine congrArg (U.bind ·) (funext fun u => ?_)
    rw [ProbComp.eval_map, PMF.map]
    rfl
  rw [hreal, hrand, hhit]
  refine adv_bind_le_prob_bind O.toPMF _ _ _ fun H =>
    adv_bind_le_prob_bind U _ _ _ fun u => ?_
  exact adv_preLoop_update_le_hit (q := q) F g a testSid trStar sStar u u H B

omit [Nonempty Salt] in
private theorem unfixed_lr_side_point_le (F : Type) [CommRing F] [Fintype F] [Module F G]
    {P q : ℕ} (g : G) (testSid : Sid) (side : Bool)
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    (B : SaltedGroupKAOnline Salt Sid m kLen G (SessionKeyPair kLen) State)
    (a : Salt) (rStar : ZMod m → F)
    (hfree : (⟨a, ⟨testSid, bdTranscript g rStar⟩, bdSharedSecret g rStar⟩ :
      SaltedGroupKADomain Salt Sid m G) ∉ O.fixed) :
    let trStar : GroupKATranscript Sid m G := ⟨testSid, bdTranscript g rStar⟩
    let sStar := bdSharedSecret g rStar
    let getKey : ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen)
        (SessionKeyPair kLen) := do
      let kReal ← ProbOracleComp.query ⟨a, trStar, sStar⟩
      let kRand ← ProbOracleComp.sample ($ᵗ BitString kLen)
      return if side then ⟨kRand, kReal⟩ else ⟨kReal, kRand⟩
    let trace := OracleComp.traceHandler
      (ProbOracleComp.query
        (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
      (bdTraceEmit a trStar)
    (Game.advantage
      (evalAgainstOracle O.toPMF (saltedGroupKAPreLoop F g a testSid trStar getKey B q none none))
      (evalAgainstOracle O.toPMF (saltedGroupKAPreLoop F g a testSid trStar
        (ProbOracleComp.sample ($ᵗ SessionKeyPair kLen)) B q none none)) : ℝ) ≤
    Pr[evalAgainstOracle O.toPMF (do
      let p ← ProbOracleComp.sample ($ᵗ SessionKeyPair kLen)
      let (_, cands) ← (ProbOracleComp.simulateState trace
        (saltedGroupKAPreLoop F g a testSid trStar (pure p) B q none none)).run []
      return decide (sStar ∈ cands))] := by
  intro trStar sStar getKey trace
  let qStar : SaltedGroupKADomain Salt Sid m G := ⟨a, trStar, sStar⟩
  let U := PMF.uniformOfFintype (BitString kLen)
  have hreal : evalAgainstOracle O.toPMF
      (saltedGroupKAPreLoop F g a testSid trStar getKey B q none none) =
      O.toPMF.bind fun H => U.bind fun u => U.bind fun v =>
        ProbComp.eval ((saltedGroupKAPreLoop F g a testSid trStar
          (pure (if side then ⟨v, u⟩ else ⟨u, v⟩)) B q none none).run
          fun d => pure (Function.update H qStar u d)) := by
    conv_lhs => rw [evalAgainstOracle, ← O.toPMF_bind_update_uniform hfree]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg (O.toPMF.bind ·) (funext fun H => congrArg (U.bind ·) (funext fun u => ?_))
    rw [eval_preLoop_eq_bind_pure]
    simp only [getKey, qStar, trStar, sStar, U, run_bind, run_query, run_sample, run_pure,
      pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, Function.update_self]
  have hboth : evalAgainstOracle O.toPMF (saltedGroupKAPreLoop F g a testSid trStar
      (ProbOracleComp.sample ($ᵗ SessionKeyPair kLen)) B q none none) =
      O.toPMF.bind fun H => U.bind fun u => U.bind fun v =>
        ProbComp.eval ((saltedGroupKAPreLoop F g a testSid trStar
          (pure (if side then ⟨v, u⟩ else ⟨u, v⟩)) B q none none).run fun d => pure (H d)) := by
    refine congrArg (O.toPMF.bind ·) (funext fun H => ?_)
    rw [eval_preLoop_eq_bind_pure]
    simp only [run_sample, ProbComp.eval_uniform]
    rw [← unif_bind_pairSide side]
  have hhit : evalAgainstOracle O.toPMF (do
      let p ← ProbOracleComp.sample ($ᵗ SessionKeyPair kLen)
      let (_, cands) ← (ProbOracleComp.simulateState trace
        (saltedGroupKAPreLoop F g a testSid trStar (pure p) B q none none)).run []
      return decide (sStar ∈ cands)) =
      O.toPMF.bind fun H => U.bind fun u => U.bind fun v =>
        ProbComp.eval ((fun z : Bool × List G => decide (sStar ∈ z.2)) <$>
          ((ProbOracleComp.simulateState trace
            (saltedGroupKAPreLoop F g a testSid trStar
              (pure (if side then ⟨v, u⟩ else ⟨u, v⟩)) B q none none)).run []).run
              fun d => pure (H d)) := by
    refine congrArg (O.toPMF.bind ·) (funext fun H => ?_)
    simp only [run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    rw [← unif_bind_pairSide side]
    refine congrArg (U.bind ·) (funext fun u => congrArg (U.bind ·) (funext fun v => ?_))
    rw [ProbComp.eval_map, PMF.map]
    rfl
  rw [hreal, hboth, hhit]
  refine adv_bind_le_prob_bind O.toPMF _ _ _ fun H =>
    adv_bind_le_prob_bind U _ _ _ fun u =>
      adv_bind_le_prob_bind U _ _ _ fun v => ?_
  dsimp only [qStar, trace]
  have h := adv_preLoop_update_le_hit (q := q) F g a testSid trStar sStar u
    (if side then ⟨v, u⟩ else ⟨u, v⟩) H B
  exact h

omit [Nonempty Salt] in
private theorem hit_body_le_mul_extract (F : Type) [CommRing F] [Fintype F] [Module F G]
    {Key : Type} [Fintype Key] [Nonempty Key] {P q T : ℕ} (g : G) (testSid : Sid)
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    {B : SaltedGroupKAOnline Salt Sid m kLen G Key State} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (rStar : ZMod m → F) :
    let trStar : GroupKATranscript Sid m G := ⟨testSid, bdTranscript g rStar⟩
    let sStar := bdSharedSecret g rStar
    let trace := OracleComp.traceHandler
      (ProbOracleComp.query
        (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
      (bdTraceEmit a trStar)
    Pr[evalAgainstOracle O.toPMF (do
      let kStar ← ProbOracleComp.sample ($ᵗ Key)
      let (_, cands) ← (ProbOracleComp.simulateState trace
        (saltedGroupKAPreLoop F g a testSid trStar (pure kStar) B q none none)).run []
      return decide (sStar ∈ cands))] ≤
    (((q + 2) * T : ℕ) : ℝ) *
      Pr[evalAgainstOracle O.toPMF
        ((if hT : 0 < T then
          haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (by omega) hT⟩⟩
          do
            let kStar ← ProbOracleComp.sample ($ᵗ Key)
            let (_, cands) ← (ProbOracleComp.simulateState trace
              (saltedGroupKAPreLoop F g a testSid trStar (pure kStar) B q none none)).run []
            let i ← ProbOracleComp.sample ($ᵗ Fin ((q + 2) * T))
            return cands.getD i.val 0
        else pure 0) >>= fun w => pure (decide (w = sStar)))] := by
  intro trStar sStar trace
  simp only [evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_bind_apply_toReal]
  by_cases hT : 0 < T
  · have : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (by omega) hT⟩⟩
    simp only [hT, ↓reduceDIte, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.bind_bind, Probability.PMF.uniformOfFintype_bind_apply_toReal, ← mul_div_assoc,
      Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun kStar _ => ?_) (by positivity)
    have hstep := hit_le_mul_extract (q := q) F g a testSid trStar rfl sStar kStar H hB
    simp only [hT, ↓reduceDIte] at hstep
    refine (le_of_eq ?_).trans (hstep.trans (le_of_eq ?_))
    · congr 2
      rw [ProbComp.eval_map]
      simp only [run_pure, ProbComp.eval_pure, trace]
      rfl
    · congr 2
      simp only [run_bind, run_sample, run_pure, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, trace]
  · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT
    subst hT0
    simp only [Nat.lt_irrefl, ↓reduceDIte, mul_zero, Nat.cast_zero, zero_mul]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    refine (Finset.sum_le_sum fun kStar _ => ?_).trans_eq Finset.sum_const_zero
    have hstep := hit_le_mul_extract (q := q) F g a testSid trStar rfl sStar kStar H hB
    simp only [mul_zero, Nat.cast_zero, zero_mul] at hstep
    refine (le_of_eq ?_).trans hstep
    congr 2
    rw [ProbComp.eval_map]
    simp only [run_pure, ProbComp.eval_pure, trace]
    rfl

omit [Nonempty Salt] in
private theorem bfrom_realRand_unfixed_salt_le (F : Type) [CommRing F] [Fintype F] [Module F G]
    {P q : ℕ} (g : G) (testSid : Sid)
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    (B : SaltedGroupKAOnline Salt Sid m kLen G (BitString kLen) State)
    (a : Salt) (ha : ∀ d ∈ O.fixed, d.salt ≠ a) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (do
        let rStar ← ProbOracleComp.sample ($ᵗ (ZMod m → F))
        let trStar : GroupKATranscript Sid m G := ⟨testSid, bdTranscript g rStar⟩
        saltedGroupKAPreLoop F g a testSid trStar
          (ProbOracleComp.query ⟨a, trStar, bdSharedSecret g rStar⟩) B q none none))
      (evalAgainstOracle O.toPMF (do
        let rStar ← ProbOracleComp.sample ($ᵗ (ZMod m → F))
        let trStar : GroupKATranscript Sid m G := ⟨testSid, bdTranscript g rStar⟩
        saltedGroupKAPreLoop F g a testSid trStar
          (ProbOracleComp.sample ($ᵗ BitString kLen)) B q none none)) : ℝ) ≤
    Pr[evalAgainstOracle O.toPMF (do
      let rStar ← ProbOracleComp.sample ($ᵗ (ZMod m → F))
      let trStar : GroupKATranscript Sid m G := ⟨testSid, bdTranscript g rStar⟩
      let u ← ProbOracleComp.sample ($ᵗ BitString kLen)
      let trace := OracleComp.traceHandler
        (ProbOracleComp.query
          (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
        (bdTraceEmit a trStar)
      let (_, cands) ← (ProbOracleComp.simulateState trace
        (saltedGroupKAPreLoop F g a testSid trStar (pure u) B q none none)).run []
      return decide (bdSharedSecret g rStar ∈ cands))] := by
  rw [evalAgainstOracle_sample, evalAgainstOracle_sample, evalAgainstOracle_sample,
    Probability.PMF.uniformOfFintype_bind_apply_toReal]
  refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg _ _)).trans ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => ?_) (by positivity)
  exact unfixed_realRand_point_le F g testSid O B a r fun hmem => ha _ hmem rfl

omit [Nonempty Salt] in
private theorem bfrom_lr_unfixed_salt_le (F : Type) [CommRing F] [Fintype F] [Module F G]
    {P q T : ℕ} (g : G) (testSid : Sid)
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    {B : SaltedGroupKAOnline Salt Sid m kLen G (SessionKeyPair kLen) State}
    (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (ha : ∀ d ∈ O.fixed, d.salt ≠ a) :
    let body (side : Bool) :
        ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Bool := do
      let rStar ← ProbOracleComp.sample ($ᵗ (ZMod m → F))
      let trStar : GroupKATranscript Sid m G := ⟨testSid, bdTranscript g rStar⟩
      let getKey : ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen)
          (SessionKeyPair kLen) := do
        let kReal ← ProbOracleComp.query ⟨a, trStar, bdSharedSecret g rStar⟩
        let kRand ← ProbOracleComp.sample ($ᵗ BitString kLen)
        return if side then ⟨kRand, kReal⟩ else ⟨kReal, kRand⟩
      saltedGroupKAPreLoop F g a testSid trStar getKey B q none none
    (Game.advantage (evalAgainstOracle O.toPMF (body false))
      (evalAgainstOracle O.toPMF (body true)) : ℝ) ≤
    2 * (((q + 2) * T : ℕ) : ℝ) *
      Pr[evalAgainstOracle O.toPMF (do
        let rStar ← ProbOracleComp.sample ($ᵗ (ZMod m → F))
        let trStar : GroupKATranscript Sid m G := ⟨testSid, bdTranscript g rStar⟩
        (if hT : 0 < T then
          haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (by omega) hT⟩⟩
          let trace := OracleComp.traceHandler
            (ProbOracleComp.query
              (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
            (bdTraceEmit a trStar)
          do
            let u ← ProbOracleComp.sample ($ᵗ SessionKeyPair kLen)
            let (_, cands) ← (ProbOracleComp.simulateState trace
              (saltedGroupKAPreLoop F g a testSid trStar (pure u) B q none none)).run []
            let i ← ProbOracleComp.sample ($ᵗ Fin ((q + 2) * T))
            return cands.getD i.val 0
        else pure 0) >>= fun w => pure (decide (w = bdSharedSecret g rStar)))] := by
  intro body
  dsimp only [body]
  rw [evalAgainstOracle_sample, evalAgainstOracle_sample, evalAgainstOracle_sample,
    Probability.PMF.uniformOfFintype_bind_apply_toReal, ← mul_div_assoc]
  refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg _ _)).trans ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => ?_) (by positivity)
  have hfree : (⟨a, ⟨testSid, bdTranscript g r⟩, bdSharedSecret g r⟩ :
      SaltedGroupKADomain Salt Sid m G) ∉ O.fixed := fun hmem => ha _ hmem rfl
  have hL := unfixed_lr_side_point_le (q := q) F g testSid false O B a r hfree
  have hR := unfixed_lr_side_point_le (q := q) F g testSid true O B a r hfree
  have hhit := hit_body_le_mul_extract (q := q) F (Key := SessionKeyPair kLen) g testSid O hB a r
  dsimp only at hL hR hhit
  let gSide (side : Bool) : Game :=
    evalAgainstOracle O.toPMF (saltedGroupKAPreLoop F g a testSid ⟨testSid, bdTranscript g r⟩
      (do
        let kReal ← ProbOracleComp.query ⟨a, ⟨testSid, bdTranscript g r⟩, bdSharedSecret g r⟩
        let kRand ← ProbOracleComp.sample ($ᵗ BitString kLen)
        return if side then ⟨kRand, kReal⟩ else ⟨kReal, kRand⟩) B q none none)
  let gUnif : Game :=
    evalAgainstOracle O.toPMF (saltedGroupKAPreLoop F g a testSid ⟨testSid, bdTranscript g r⟩
      (ProbOracleComp.sample ($ᵗ SessionKeyPair kLen)) B q none none)
  have ht : (Game.advantage (gSide false) (gSide true) : ℝ) ≤
      (Game.advantage (gSide false) gUnif : ℝ) + (Game.advantage (gSide true) gUnif : ℝ) := by
    have htri := Game.advantage_triangle (gSide false) gUnif (gSide true)
    rw [Game.advantage_comm gUnif (gSide true)] at htri
    exact_mod_cast htri
  change (Game.advantage (gSide false) (gSide true) : ℝ) ≤ _
  have hL' : (Game.advantage (gSide false) gUnif : ℝ) ≤ _ := hL
  have hR' : (Game.advantage (gSide true) gUnif : ℝ) ≤ _ := hR
  calc (Game.advantage (gSide false) (gSide true) : ℝ)
      ≤ (Game.advantage (gSide false) gUnif : ℝ) + (Game.advantage (gSide true) gUnif : ℝ) := ht
    _ ≤ _ + _ := add_le_add hL' hR'
    _ = 2 * _ := (two_mul _).symm
    _ ≤ 2 * ((((q + 2) * T : ℕ) : ℝ) * _) := mul_le_mul_of_nonneg_left hhit (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

private theorem bfrom_saltedGroupKARealRand_le_hit (F : Type) [CommRing F] [Fintype F]
    [Module F G] {P q : ℕ} (g : G) (testSid : Sid)
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    (B : SaltedGroupKAOnline Salt Sid m kLen G (BitString kLen) State) :
    (Game.advantage
      (bfromGame O (saltedGroupKARealExperiment F g testSid q) B)
      (bfromGame O (saltedGroupKARandExperiment F g testSid q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability
          (bfromGame O (saltedGroupKAHitExperiment F g testSid q) B) : ℝ) := by
  rw [bfromGame_eq, bfromGame_eq, Game.coe_succProbability, bfromGame_eq]
  unfold saltedGroupKARealExperiment saltedGroupKARandExperiment saltedGroupKAHitExperiment
  refine (bfrom_avg_salt_le O _ _ _ (fun _ => ENNReal.toReal_nonneg)
    (bfrom_realRand_unfixed_salt_le F g testSid O B)).trans_eq ?_
  rw [evalAgainstOracle_sample_salt, Probability.PMF.uniformOfFintype_bind_apply_toReal,
    div_eq_inv_mul (∑ a : Salt, _)]

private theorem bfrom_saltedGroupKARealRand_le_cdh (F : Type) [CommRing F] [Fintype F]
    [Module F G] {P q T : ℕ} (g : G) (testSid : Sid)
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    {B : SaltedGroupKAOnline Salt Sid m kLen G (BitString kLen) State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedGroupKARealExperiment F g testSid q) B)
      (bfromGame O (saltedGroupKARandExperiment F g testSid q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((q + 2) * T : ℕ) : ℝ) *
          (Game.succProbability
            (bfromGame O (saltedGroupKAExtractCDHExperiment F g testSid q T) B) : ℝ) := by
  refine (bfrom_saltedGroupKARealRand_le_hit F g testSid O B).trans ?_
  gcongr
  rw [Game.coe_succProbability, Game.coe_succProbability, bfromGame_eq, bfromGame_eq]
  unfold saltedGroupKAHitExperiment saltedGroupKAExtractCDHExperiment saltedBDCDHExperiment
  rw [evalAgainstOracle_sample_salt, evalAgainstOracle_sample_salt,
    Probability.PMF.uniformOfFintype_bind_apply_toReal,
    Probability.PMF.uniformOfFintype_bind_apply_toReal, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (by positivity)
  rw [evalAgainstOracle_sample, evalAgainstOracle_sample,
    Probability.PMF.uniformOfFintype_bind_apply_toReal,
    Probability.PMF.uniformOfFintype_bind_apply_toReal, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => ?_) (by positivity)
  exact hit_body_le_mul_extract (q := q) F (Key := BitString kLen) g testSid O hB a r

private theorem bfrom_saltedGroupKALR_le_cdh (F : Type) [CommRing F] [Fintype F]
    [Module F G] {P q T : ℕ} (g : G) (testSid : Sid)
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    {B : SaltedGroupKAOnline Salt Sid m kLen G (SessionKeyPair kLen) State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedGroupKALRExperiment F g testSid q false) B)
      (bfromGame O (saltedGroupKALRExperiment F g testSid q true) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        2 * (((q + 2) * T : ℕ) : ℝ) *
          (Game.succProbability
            (bfromGame O (saltedGroupKALRExtractCDHExperiment F g testSid q T) B) : ℝ) := by
  rw [bfromGame_eq, bfromGame_eq, Game.coe_succProbability, bfromGame_eq]
  unfold saltedGroupKALRExperiment saltedGroupKALRExtractCDHExperiment saltedBDCDHExperiment
  refine (bfrom_avg_salt_le O _ _ _ (fun _ => by positivity)
    (bfrom_lr_unfixed_salt_le F g testSid O hB)).trans_eq ?_
  rw [evalAgainstOracle_sample_salt, Probability.PMF.uniformOfFintype_bind_apply_toReal,
    ← Finset.mul_sum]
  by_cases hT : 0 < T <;> simp only [hT, ↓reduceDIte] <;> ring

end Helpers

/-! ### Public `BF-ROM` Unconditional `T = 0` and Conditional `#25914` Reduction Theorems -/

section PublicBFROM

variable {G Salt Sid State : Type} {m kLen : ℕ}
  [AddCommGroup G] [NeZero m]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Sid] [DecidableEq Sid] [Fintype G] [DecidableEq G]

/-- **Unconditional `T = 0` `BF-ROM` Real-vs-Random Bound.** For every `P`-bit-fixing oracle `O`
and every zero-RO-query adaptive adversary `B` making up to `q` honest `.execute` queries on
`sid != testSid`, the real-vs-random session-key distinguishing advantage is at most `P / |Salt|`
with no computational assumption and no injectivity assumption on `k |-> k * g`. -/
public theorem bfrom_saltedGroupKARealRand_zero_le (F : Type) [CommRing F] [Fintype F]
    [Module F G] {P q : ℕ} (g : G) (testSid : Sid)
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    {B : SaltedGroupKAOnline Salt Sid m kLen G (BitString kLen) State}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage
      (bfromGame O (saltedGroupKARealExperiment F g testSid q) B)
      (bfromGame O (saltedGroupKARandExperiment F g testSid q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
  simpa only [mul_zero, Nat.cast_zero, zero_mul, add_zero] using
    bfrom_saltedGroupKARealRand_le_cdh F g testSid O hB

/-- **Unconditional `T = 0` `BF-ROM` Left-vs-Right Bound.** For every `P`-bit-fixing oracle `O`
and every zero-RO-query adaptive left-vs-right adversary `B` making up to `q` honest `.execute`
queries on `sid != testSid`, the left-vs-right advantage is at most `P / |Salt|` (charging fixed
salts once) with no computational assumption and no injectivity assumption on `k |-> k * g`. -/
public theorem bfrom_saltedGroupKALR_zero_le (F : Type) [CommRing F] [Fintype F]
    [Module F G] {P q : ℕ} (g : G) (testSid : Sid)
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    {B : SaltedGroupKAOnline Salt Sid m kLen G (SessionKeyPair kLen) State}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage
      (bfromGame O (saltedGroupKALRExperiment F g testSid q false) B)
      (bfromGame O (saltedGroupKALRExperiment F g testSid q true) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
  simpa only [mul_zero, Nat.cast_zero, zero_mul, add_zero] using
    bfrom_saltedGroupKALR_le_cdh F g testSid O hB

/-- Conditional `(P, T)`-`BF-ROM` real-vs-random hitting reduction step (not a standalone
computational security theorem; tracking issue #25914): assumes `hHit` directly on the proof-built
blind hitting experiment `saltedGroupKAHitExperiment` for computationally unbounded `B` (no
adversary efficiency class or reduction efficiency certificate). Standalone computational BD-CDH
security remains open. -/
public theorem bfrom_saltedGroupKARealRand_le_of_hit_le (F : Type) [CommRing F] [Fintype F]
    [Module F G] {P q : ℕ} (g : G) (testSid : Sid)
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    (B : SaltedGroupKAOnline Salt Sid m kLen G (BitString kLen) State) {epsHit : ℝ}
    (hHit : (Game.succProbability
      (bfromGame O (saltedGroupKAHitExperiment F g testSid q) B) : ℝ) ≤ epsHit) :
    (Game.advantage
      (bfromGame O (saltedGroupKARealExperiment F g testSid q) B)
      (bfromGame O (saltedGroupKARandExperiment F g testSid q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + epsHit := by
  have := bfrom_saltedGroupKARealRand_le_hit (q := q) F g testSid O B
  linarith

/-- Conditional `(P, T)`-`BF-ROM` real-vs-random BD-CDH reduction step (not a standalone
computational security theorem; tracking issue #25914): assumes `hCdh` directly on the proof-built
trapdoor-free query-extraction experiment `saltedGroupKAExtractCDHExperiment` for computationally
unbounded `B` (no adversary efficiency class or reduction efficiency certificate). Standalone
computational BD-CDH security remains open. -/
public theorem bfrom_saltedGroupKARealRand_le_of_cdh_le (F : Type) [CommRing F] [Fintype F]
    [Module F G] {P q T : ℕ} (g : G) (testSid : Sid)
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    {B : SaltedGroupKAOnline Salt Sid m kLen G (BitString kLen) State}
    (hB : ∀ c, (B c).IsQueryBounded T) {epsCdh : ℝ}
    (hCdh : (Game.succProbability
      (bfromGame O (saltedGroupKAExtractCDHExperiment F g testSid q T) B) : ℝ) ≤ epsCdh) :
    (Game.advantage
      (bfromGame O (saltedGroupKARealExperiment F g testSid q) B)
      (bfromGame O (saltedGroupKARandExperiment F g testSid q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + (((q + 2) * T : ℕ) : ℝ) * epsCdh := by
  refine (bfrom_saltedGroupKARealRand_le_cdh F g testSid O hB).trans ?_
  gcongr

/-- Conditional `(P, T)`-`BF-ROM` left-vs-right BD-CDH reduction step (not a standalone
computational security theorem; tracking issue #25914): assumes `hCdh` directly on the proof-built
trapdoor-free query-extraction experiment `saltedGroupKALRExtractCDHExperiment` for
computationally unbounded `B` (no adversary efficiency class or reduction efficiency certificate).
Charges fixed salts once (`P / |Salt|`). Standalone computational BD-CDH security remains open. -/
public theorem bfrom_saltedGroupKALR_le_of_cdh_le (F : Type) [CommRing F] [Fintype F]
    [Module F G] {P q T : ℕ} (g : G) (testSid : Sid)
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    {B : SaltedGroupKAOnline Salt Sid m kLen G (SessionKeyPair kLen) State}
    (hB : ∀ c, (B c).IsQueryBounded T) {epsCdh : ℝ}
    (hCdh : (Game.succProbability
      (bfromGame O (saltedGroupKALRExtractCDHExperiment F g testSid q T) B) : ℝ) ≤ epsCdh) :
    (Game.advantage
      (bfromGame O (saltedGroupKALRExperiment F g testSid q false) B)
      (bfromGame O (saltedGroupKALRExperiment F g testSid q true) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 2 * (((q + 2) * T : ℕ) : ℝ) * epsCdh := by
  refine (bfrom_saltedGroupKALR_le_cdh F g testSid O hB).trans ?_
  gcongr

end PublicBFROM

end Cslib.Crypto.AIROM.SaltedGroupKA
