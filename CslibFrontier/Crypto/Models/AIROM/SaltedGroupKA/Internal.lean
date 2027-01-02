/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.UniformIndex
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Internal Proof Scaffolding for Salted Group Key Agreement (`BF-ROM` Reductions)

Shared trace, cost-bound, identical-until-bad, list-extraction, and salt-averaging lemmas used
internally by `CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.BFROM`. This module is hidden from
the public umbrella `CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA`.

## Main results

* `Cslib.Crypto.AIROM.SaltedGroupKA.eval_preLoop_eq_bind_pure`: commutes `getKey` out of
  `saltedGroupKAPreLoop` against any fixed deterministic oracle `H`.
* `Cslib.Crypto.AIROM.SaltedGroupKA.length_le_of_mem_support_tracePreLoop`: bounds the filtered
  candidate list length of `saltedGroupKAPreLoop` under `bdTraceEmit` by `(q + 2) * T`.
* `Cslib.Crypto.AIROM.SaltedGroupKA.adv_preLoop_update_le_hit`: identical-until-bad bound between
  `Function.update H qStar u` and `H` via `OracleComp.identicalUntilBad_traceHandler`.
* `Cslib.Crypto.AIROM.SaltedGroupKA.hit_le_mul_extract`: uniform-index extraction bound from hit
  probability to `(q + 2) * T` times extraction probability (valid for all `T : Nat`).
* `Cslib.Crypto.AIROM.SaltedGroupKA.bfrom_avg_salt_le`: salt-averaging bound charging fixed salts
  `O.fixed.image SaltedGroupKADomain.salt` at most `P / |Salt|`.
-/

namespace Cslib.Crypto.AIROM.SaltedGroupKA

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section LoopEval

variable {G Salt Sid Key State : Type} {m kLen : ℕ}
  [AddCommGroup G] [NeZero m] [DecidableEq Sid]

/-- Commute `getKey` outside `saltedGroupKAPreLoop` against any fixed deterministic oracle `H`. -/
public theorem eval_preLoop_eq_bind_pure (F : Type) [CommRing F] [Fintype F] [Module F G]
    (g : G) (a : Salt) (testSid : Sid) (trStar : GroupKATranscript Sid m G)
    (getKey : ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Key)
    (B : SaltedGroupKAOnline Salt Sid m kLen G Key State)
    (H : SaltedGroupKADomain Salt Sid m G → BitString kLen) :
    ∀ (rem : ℕ) (st : Option State) (lastExec : Option (SessionOutput Sid m kLen G)),
      ProbComp.eval ((saltedGroupKAPreLoop F g a testSid trStar getKey B rem st lastExec).run
          fun d => pure (H d)) =
        (ProbComp.eval (getKey.run fun d => pure (H d))).bind fun kStar =>
          ProbComp.eval ((saltedGroupKAPreLoop F g a testSid trStar (pure kStar) B rem st
            lastExec).run fun d => pure (H d))
  | rem, st, lastExec => by
    let μ := ProbComp.eval (getKey.run fun d => pure (H d))
    have hstep : ProbComp.eval ((saltedGroupKAPreLoop F g a testSid trStar getKey B rem st
        lastExec).run fun d => pure (H d)) =
        (ProbComp.eval ((B ⟨a, testSid, none, st, lastExec⟩).run fun d => pure (H d))).bind
          fun resp => μ.bind fun kStar => match resp with
            | .guess b => PMF.pure b
            | .test st' => ProbComp.eval ((saltedGroupKAPostLoop F g a testSid trStar kStar B rem
                (some st') none).run fun d => pure (H d))
            | .execute sid st' => match rem with
              | 0 => PMF.pure false
              | rem' + 1 =>
                if sid = testSid then PMF.pure false
                else (PMF.uniformOfFintype (ZMod m → F)).bind fun r =>
                  ProbComp.eval ((saltedGroupKAPreLoop F g a testSid trStar (pure kStar) B rem'
                    (some st') (some ⟨⟨sid, bdTranscript g r⟩,
                      H ⟨a, ⟨sid, bdTranscript g r⟩, bdSharedSecret g r⟩⟩)).run fun d =>
                      pure (H d)) := by
      rw [saltedGroupKAPreLoop, run_bind, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun resp => ?_)
      cases resp with
      | guess b => simp [run_pure, ProbComp.eval_pure, PMF.bind_const]
      | test st' => simp [μ, run_bind, ProbComp.eval_bind]
      | execute sid st' =>
        cases rem with
        | zero => simp [run_pure, ProbComp.eval_pure, PMF.bind_const]
        | succ rem' =>
          by_cases hsid : sid = testSid
          · simp [hsid, run_pure, ProbComp.eval_pure, PMF.bind_const]
          · simp only [hsid, ↓reduceIte, run_bind, run_sample, run_query, pure_bind,
              ProbComp.eval_bind, ProbComp.eval_uniform]
            exact (congrArg (PMF.bind _) (funext fun r =>
              eval_preLoop_eq_bind_pure F g a testSid trStar getKey B H rem' (some st') _)).trans
              (PMF.bind_comm _ μ _)
    rw [hstep, PMF.bind_comm]
    refine congrArg (PMF.bind μ) (funext fun kStar => ?_)
    rw [saltedGroupKAPreLoop, run_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | guess b => simp [run_pure, ProbComp.eval_pure]
    | test st' => simp [pure_bind]
    | execute sid st' =>
      cases rem with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ rem' =>
        by_cases hsid : sid = testSid
        · simp [hsid, run_pure, ProbComp.eval_pure]
        · simp [hsid, run_bind, run_sample, run_query, pure_bind, ProbComp.eval_bind,
            ProbComp.eval_uniform]

end LoopEval

section TraceAndHit

variable {G Salt Sid Key State : Type} {m kLen : ℕ}
  [NeZero m] [DecidableEq Salt] [DecidableEq Sid] [DecidableEq G]

private def bdTargetCost (a : Salt) (trStar : GroupKATranscript Sid m G)
    (d : SaltedGroupKADomain Salt Sid m G) : ℕ :=
  if d.salt = a ∧ d.transcript = trStar then 1 else 0

private theorem bdTraceEmit_length_le (a : Salt) (trStar : GroupKATranscript Sid m G)
    (d : SaltedGroupKADomain Salt Sid m G) (r : BitString kLen) :
    (bdTraceEmit a trStar d r).length ≤ bdTargetCost a trStar d := by
  unfold bdTraceEmit bdTargetCost
  split_ifs <;> simp

private theorem isCostBounded_of_isQueryBounded {α : Type} {T : ℕ}
    (a : Salt) (trStar : GroupKATranscript Sid m G)
    {p : ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) α}
    (hp : p.IsQueryBounded T) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (bdTargetCost a trStar)) p T :=
  hp.of_le fun q => by
    cases q with
    | inl _ => simp
    | inr d =>
      simp only [Sum.elim_inr, bdTargetCost]
      split_ifs <;> omega

private theorem isCostBounded_query_ne_sid
    (a : Salt) (trStar : GroupKATranscript Sid m G)
    (d : SaltedGroupKADomain Salt Sid m G) (hne : d.transcript.sid ≠ trStar.sid) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (bdTargetCost a trStar))
      (ProbOracleComp.query (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) d)
      0 := by
  have h0 : bdTargetCost a trStar d = 0 := by
    unfold bdTargetCost
    have htr : d.transcript ≠ trStar := fun h => hne (congrArg GroupKATranscript.sid h)
    simp [htr]
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (bdTargetCost a trStar))
    (OracleComp.query (Sum.inr d)) 0
  refine (OracleComp.IsCostBounded.query (Sum.inr d)).mono ?_
  simp [h0]

/-- Evaluating `simulateState (traceHandler query (bdTraceEmit a trStar))` against deterministic
oracle `H` matches `ProbOracleComp.runWith (traceHandler (fun d => PMF.pure (H d)) ...)`. -/
public theorem eval_run_bdTrace {α : Type} (a : Salt) (trStar : GroupKATranscript Sid m G)
    (H : SaltedGroupKADomain Salt Sid m G → BitString kLen)
    (p : ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) α)
    (init : List G) :
    ProbComp.eval (((ProbOracleComp.simulateState
        (OracleComp.traceHandler
          (ProbOracleComp.query
            (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
          (bdTraceEmit a trStar)) p).run init).run fun d => pure (H d)) =
      ProbOracleComp.runWith
        (OracleComp.traceHandler (fun d => PMF.pure (H d)) (bdTraceEmit a trStar)) p init := by
  rw [← ProbOracleComp.interpret_pure_eq_eval_run,
    ProbOracleComp.interpret_simulateState_traceHandler]
  simp only [ProbOracleComp.query, OracleComp.interpret_query]

variable [AddCommGroup G]

private theorem isCostBounded_executeBranch (F : Type) [CommRing F] [Fintype F] [Module F G]
    (g : G) (a : Salt) (testSid : Sid) (trStar : GroupKATranscript Sid m G)
    (htr : trStar.sid = testSid) (sid : Sid) {c : ℕ}
    {cont : SessionOutput Sid m kLen G →
      ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Bool}
    (hcont : ∀ out, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (bdTargetCost a trStar))
      (cont out) c) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (bdTargetCost a trStar))
      (if sid = testSid then pure false
        else do
          let r ← ProbOracleComp.sample ($ᵗ (ZMod m → F))
          let k ← ProbOracleComp.query
            (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen)
            ⟨a, ⟨sid, bdTranscript g r⟩, bdSharedSecret g r⟩
          cont ⟨⟨sid, bdTranscript g r⟩, k⟩) c := by
  by_cases hsid : sid = testSid
  · simp only [hsid, ↓reduceIte]
    exact .pure false _
  · simp only [hsid, ↓reduceIte]
    have hne : sid ≠ trStar.sid := htr.symm ▸ hsid
    have hsamp : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (bdTargetCost a trStar))
        (ProbOracleComp.sample ($ᵗ (ZMod m → F)) :
          ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen)
            (ZMod m → F)) 0 :=
      isCostBounded_of_isQueryBounded a trStar (IsQueryBounded.sample _)
    exact (hsamp.bind fun r =>
      (isCostBounded_query_ne_sid a trStar
        ⟨a, ⟨sid, bdTranscript g r⟩, bdSharedSecret g r⟩ hne).bind fun k =>
        hcont ⟨⟨sid, bdTranscript g r⟩, k⟩).mono (by omega)

private theorem isCostBounded_postLoop (F : Type) [CommRing F] [Fintype F] [Module F G]
    (g : G) (a : Salt) (testSid : Sid)
    (trStar : GroupKATranscript Sid m G) (htr : trStar.sid = testSid) (kStar : Key) {T : ℕ}
    {B : SaltedGroupKAOnline Salt Sid m kLen G Key State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option State) (lastExec : Option (SessionOutput Sid m kLen G)),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (bdTargetCost a trStar))
        (saltedGroupKAPostLoop F g a testSid trStar kStar B rem st lastExec) ((rem + 1) * T)
  | 0, st, lastExec => by
    unfold saltedGroupKAPostLoop
    refine ((isCostBounded_of_isQueryBounded a trStar (hB _)).bind (m := 0) fun resp => ?_).mono
      (by omega)
    cases resp <;> exact .pure _ 0
  | rem' + 1, st, lastExec => by
    unfold saltedGroupKAPostLoop
    have hsum : T + (rem' + 1) * T = (rem' + 2) * T := by ring
    refine ((isCostBounded_of_isQueryBounded a trStar (hB _)).bind fun resp => ?_).mono hsum.le
    cases resp with
    | guess b => exact .pure b _
    | test _ => exact .pure false _
    | execute sid st' =>
      exact isCostBounded_executeBranch F g a testSid trStar htr sid fun out =>
        isCostBounded_postLoop F g a testSid trStar htr kStar hB rem' (some st') (some out)

private theorem isCostBounded_preLoop_pure (F : Type) [CommRing F] [Fintype F] [Module F G]
    (g : G) (a : Salt) (testSid : Sid)
    (trStar : GroupKATranscript Sid m G) (htr : trStar.sid = testSid) (kStar : Key) {T : ℕ}
    {B : SaltedGroupKAOnline Salt Sid m kLen G Key State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option State) (lastExec : Option (SessionOutput Sid m kLen G)),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (bdTargetCost a trStar))
        (saltedGroupKAPreLoop F g a testSid trStar (pure kStar) B rem st lastExec) ((rem + 2) * T)
  | 0, st, lastExec => by
    unfold saltedGroupKAPreLoop
    have hsum : T + T = (0 + 2) * T := by ring
    refine ((isCostBounded_of_isQueryBounded a trStar (hB _)).bind fun resp => ?_).mono hsum.le
    cases resp with
    | guess b => exact .pure b _
    | execute _ _ => exact .pure false _
    | test st' =>
      simpa using (OracleComp.IsCostBounded.pure kStar 0).bind fun k =>
        isCostBounded_postLoop F g a testSid trStar htr k hB 0 (some st') none
  | rem' + 1, st, lastExec => by
    unfold saltedGroupKAPreLoop
    have hsum : T + (rem' + 2) * T = (rem' + 3) * T := by ring
    refine ((isCostBounded_of_isQueryBounded a trStar (hB _)).bind fun resp => ?_).mono hsum.le
    cases resp with
    | guess b => exact .pure b _
    | test st' =>
      simpa using (OracleComp.IsCostBounded.pure kStar 0).bind fun k =>
        isCostBounded_postLoop F g a testSid trStar htr k hB (rem' + 1) (some st') none
    | execute sid st' =>
      exact isCostBounded_executeBranch F g a testSid trStar htr sid fun out =>
        isCostBounded_preLoop_pure F g a testSid trStar htr kStar hB rem' (some st') (some out)

/-- Every logged candidate list produced by tracing `saltedGroupKAPreLoop ... (pure kStar)` with
`bdTraceEmit` has length at most `(q + 2) * T`. -/
public theorem length_le_of_mem_support_tracePreLoop (F : Type) [CommRing F] [Fintype F]
    [Module F G] {q T : ℕ}
    (g : G) (a : Salt) (testSid : Sid) (trStar : GroupKATranscript Sid m G)
    (htr : trStar.sid = testSid) (kStar : Key)
    (H : SaltedGroupKADomain Salt Sid m G → BitString kLen)
    {B : SaltedGroupKAOnline Salt Sid m kLen G Key State} (hB : ∀ c, (B c).IsQueryBounded T)
    {b : Bool} {cands : List G}
    (hmem : (b, cands) ∈ (ProbComp.eval (((ProbOracleComp.simulateState
      (OracleComp.traceHandler
        (ProbOracleComp.query
          (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
        (bdTraceEmit a trStar))
      (saltedGroupKAPreLoop F g a testSid trStar (pure kStar) B q none none)).run []).run
        fun d => pure (H d))).support) :
    cands.length ≤ (q + 2) * T := by
  rw [eval_run_bdTrace] at hmem
  simpa only [List.length_nil, zero_add] using
    length_le_of_mem_support_runWith_traceHandler
      (isCostBounded_preLoop_pure F g a testSid trStar htr kStar hB q none none)
      (fun d => PMF.pure (H d)) (bdTraceEmit a trStar) (bdTraceEmit_length_le a trStar) hmem

/-- Identical-until-bad bound: replacing `H` by
`Function.update H { salt := a, transcript := trStar, shared := sStar } u` changes the acceptance
probability of `saltedGroupKAPreLoop ... (pure kStar)` by at most the probability that `sStar`
appears in the filtered `bdTraceEmit` log. -/
public theorem adv_preLoop_update_le_hit (F : Type) [CommRing F] [Fintype F] [Module F G] {q : ℕ}
    (g : G) (a : Salt) (testSid : Sid) (trStar : GroupKATranscript Sid m G)
    (sStar : G) (u : BitString kLen) (kStar : Key)
    (H : SaltedGroupKADomain Salt Sid m G → BitString kLen)
    (B : SaltedGroupKAOnline Salt Sid m kLen G Key State) :
    (Game.advantage
      (ProbComp.eval ((saltedGroupKAPreLoop F g a testSid trStar (pure kStar) B q none none).run
        fun d => pure (Function.update H ⟨a, trStar, sStar⟩ u d)))
      (ProbComp.eval ((saltedGroupKAPreLoop F g a testSid trStar (pure kStar) B q none none).run
        fun d => pure (H d))) : ℝ) ≤
    Pr[(fun z : Bool × List G => decide (sStar ∈ z.2)) <$>
      ((ProbOracleComp.simulateState
        (OracleComp.traceHandler
          (ProbOracleComp.query
            (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
          (bdTraceEmit a trStar))
        (saltedGroupKAPreLoop F g a testSid trStar (pure kStar) B q none none)).run []).run
        fun d => pure (H d)] := by
  let prog := saltedGroupKAPreLoop F g a testSid trStar (pure kStar) B q none none
  let qStar : SaltedGroupKADomain Salt Sid m G := ⟨a, trStar, sStar⟩
  have hagree : ∀ (d : SaltedGroupKADomain Salt Sid m G) (r : BitString kLen),
      sStar ∉ bdTraceEmit a trStar d r →
      PMF.pure (H d) r = PMF.pure (Function.update H qStar u d) r := by
    intro d r hnot
    have hne : d ≠ qStar := by
      intro heq
      subst heq
      simp [qStar, bdTraceEmit] at hnot
    simp [Function.update_of_ne hne]
  have hc := ((OracleComp.identicalUntilBad_traceHandler (fun d => PMF.pure (H d))
    (fun d => PMF.pure (Function.update H qStar u d)) (bdTraceEmit a trStar) (sStar ∈ ·)
    (fun hsub hm => hsub hm) hagree).probOracleComp.closeTo_run prog []).map Prod.fst
  simp only [runWith_traceHandler_map_fst, interpret_pure_eq_eval_run] at hc
  have hadv := Game.coe_advantage_map_le_of_closeTo hc.symm id
  simp only [PMF.map_id] at hadv
  rw [← eval_run_bdTrace a trStar H prog []] at hadv
  have hmu : (ProbComp.eval (((ProbOracleComp.simulateState
      (OracleComp.traceHandler
        (ProbOracleComp.query
          (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
        (bdTraceEmit a trStar)) prog).run []).run fun d => pure (H d))).toOuterMeasure
        {z : Bool × List G | sStar ∈ z.2} =
      ProbComp.eval ((fun z : Bool × List G => decide (sStar ∈ z.2)) <$>
        ((ProbOracleComp.simulateState
          (OracleComp.traceHandler
            (ProbOracleComp.query
              (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
            (bdTraceEmit a trStar)) prog).run []).run fun d => pure (H d)) true := by
    rw [ProbComp.eval_map, ← Probability.PMF.bind_pure_decide_apply_true]
    rfl
  rw [hmu] at hadv
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hadv

/-- Uniform-index candidate extraction bound: the probability that `sStar` appears in the filtered
`bdTraceEmit` log of `saltedGroupKAPreLoop ... (pure kStar)` is at most `(q + 2) * T` times the
probability that a uniformly chosen index in `Fin ((q + 2) * T)` hits `sStar` (and `0` when
`T = 0`). -/
public theorem hit_le_mul_extract (F : Type) [CommRing F] [Fintype F] [Module F G] {q T : ℕ}
    (g : G) (a : Salt) (testSid : Sid) (trStar : GroupKATranscript Sid m G)
    (htr : trStar.sid = testSid) (sStar : G) (kStar : Key)
    (H : SaltedGroupKADomain Salt Sid m G → BitString kLen)
    {B : SaltedGroupKAOnline Salt Sid m kLen G Key State} (hB : ∀ c, (B c).IsQueryBounded T) :
    let trace := OracleComp.traceHandler
      (ProbOracleComp.query
        (spec := fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen))
      (bdTraceEmit a trStar)
    let traced := (ProbOracleComp.simulateState trace
      (saltedGroupKAPreLoop F g a testSid trStar (pure kStar) B q none none)).run []
    Pr[(fun z : Bool × List G => decide (sStar ∈ z.2)) <$> traced.run fun d => pure (H d)] ≤
      (((q + 2) * T : ℕ) : ℝ) *
        Pr[(if hT : 0 < T then
            haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (by omega) hT⟩⟩
            traced >>= fun (_, cands) =>
              ProbOracleComp.sample ($ᵗ Fin ((q + 2) * T)) >>= fun i =>
                pure (decide (cands.getD i.val 0 = sStar))
          else pure (decide ((0 : G) = sStar))).run fun d => pure (H d)] := by
  intro trace traced
  cases T with
  | zero =>
    have hzero : ProbComp.eval
        ((fun z : Bool × List G => decide (sStar ∈ z.2)) <$> traced.run fun d => pure (H d))
        true = 0 := by
      rw [ProbComp.eval_map, PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun z => ?_
      by_cases hmem : z ∈ (ProbComp.eval (traced.run fun d => pure (H d))).support
      · have hlen := length_le_of_mem_support_tracePreLoop F g a testSid trStar htr kStar H hB hmem
        simp only [mul_zero, Nat.le_zero, List.length_eq_zero_iff] at hlen
        simp [hlen]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
    change (ProbComp.eval
      ((fun z : Bool × List G => decide (sStar ∈ z.2)) <$> traced.run fun d => pure (H d))
      true).toReal ≤ _
    rw [hzero]
    simp
  | succ t =>
    have hT : 0 < t + 1 := Nat.succ_pos t
    have : Nonempty (Fin ((q + 2) * (t + 1))) := ⟨⟨0, Nat.mul_pos (by omega) hT⟩⟩
    have : NeZero ((q + 2) * (t + 1)) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) hT)⟩
    simp only [hT, ↓reduceDIte]
    have henn : ProbComp.eval
        ((fun z : Bool × List G => decide (sStar ∈ z.2)) <$> traced.run fun d => pure (H d))
        true ≤
      (((q + 2) * (t + 1) : ℕ) : ℝ≥0∞) *
        ProbComp.eval ((traced >>= fun (_, cands) =>
          ProbOracleComp.sample ($ᵗ Fin ((q + 2) * (t + 1))) >>= fun i =>
            pure (decide (cands.getD i.val 0 = sStar))).run fun d => pure (H d)) true := by
      rw [ProbComp.eval_map, ← PMF.bind_pure_comp, run_bind, ProbComp.eval_bind]
      refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun z hz => ?_
      by_cases hm : sStar ∈ z.2
      · have htake : sStar ∈ z.2.take ((q + 2) * (t + 1)) := by
          rw [List.take_of_length_le
            (length_le_of_mem_support_tracePreLoop F g a testSid trStar htr kStar H hB hz)]
          exact hm
        simp only [Function.comp_apply, hm, decide_true, PMF.pure_apply_self, run_bind, run_sample,
          run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
        have hmap : ((PMF.uniformOfFintype (Fin ((q + 2) * (t + 1)))).bind fun i =>
            PMF.pure (decide (z.2.getD i.val 0 = sStar))) =
          ((PMF.uniformOfFintype (Fin ((q + 2) * (t + 1)))).map
            (fun i : Fin ((q + 2) * (t + 1)) => z.2.getD i.val 0)).bind
            fun w => PMF.pure (decide (w = sStar)) := by
          rw [PMF.bind_map]
          rfl
        rw [hmap, Probability.PMF.bind_pure_decide_eq_apply_true']
        exact (ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne _))
          (ENNReal.natCast_ne_top _)).symm.le.trans <|
            mul_le_mul_of_nonneg_left (Probability.PMF.inv_le_map_uniformOfFintype_getD 0 htake)
              zero_le
      · simp [hm]
    refine (ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) henn).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

end TraceAndHit

section SaltAveraging

variable {G Salt Sid : Type} {m kLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Sid] [DecidableEq Sid] [NeZero m] [Fintype G] [DecidableEq G]

omit [Nonempty Salt] in
/-- Pull a uniform sample outside `evalAgainstOracle O.toPMF`. -/
public theorem evalAgainstOracle_sample {α : Type} [Fintype α] [Nonempty α] {P : ℕ}
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    (body : α →
      ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Bool) :
    evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ α) >>= body) =
      (PMF.uniformOfFintype α).bind fun x => evalAgainstOracle O.toPMF (body x) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact PMF.bind_comm ..

/-- Pull a uniform salt sample outside `evalAgainstOracle O.toPMF`. -/
public theorem evalAgainstOracle_sample_salt {P : ℕ}
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    (body : Salt →
      ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Bool) :
    evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= body) =
      (PMF.uniformOfFintype Salt).bind fun a => evalAgainstOracle O.toPMF (body a) :=
  evalAgainstOracle_sample O body

/-- Salt-averaging `BF-ROM` bound: split on whether `a` appears in
`O.fixed.image SaltedGroupKADomain.salt`, charging fixed salts at most `P / |Salt|` and averaging
the unfixed bound `bound a` over `Salt`. -/
public theorem bfrom_avg_salt_le {P : ℕ}
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
    (body₀ body₁ : Salt →
      ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Bool)
    (bound : Salt → ℝ) (hbound_nn : ∀ a, 0 ≤ bound a)
    (hunfixed : ∀ a, (∀ d ∈ O.fixed, d.salt ≠ a) →
      (Game.advantage (evalAgainstOracle O.toPMF (body₀ a))
        (evalAgainstOracle O.toPMF (body₁ a)) : ℝ) ≤ bound a) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= body₀))
      (evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= body₁)) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, bound a := by
  let badSalts : Finset Salt := O.fixed.image SaltedGroupKADomain.salt
  have hbadCard : badSalts.card ≤ P := Finset.card_image_le.trans O.card_le
  rw [evalAgainstOracle_sample_salt, evalAgainstOracle_sample_salt]
  refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg _ _)).trans ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum]
  have hsum : ∑ a : Salt, (Game.advantage (evalAgainstOracle O.toPMF (body₀ a))
        (evalAgainstOracle O.toPMF (body₁ a)) : ℝ) ≤
      (badSalts.card : ℝ) + ∑ a : Salt, bound a := by
    calc ∑ a : Salt, (Game.advantage (evalAgainstOracle O.toPMF (body₀ a))
            (evalAgainstOracle O.toPMF (body₁ a)) : ℝ)
        ≤ ∑ a : Salt, ((if a ∈ badSalts then (1 : ℝ) else 0) + bound a) := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha : a ∈ badSalts
          · simp only [ha, ↓reduceIte]
            linarith [NNReal.coe_le_one.mpr (Game.advantage_le_one
              (evalAgainstOracle O.toPMF (body₀ a)) (evalAgainstOracle O.toPMF (body₁ a))),
              hbound_nn a]
          · simp only [ha, ↓reduceIte, zero_add]
            refine hunfixed a fun d hd heq => ha (Finset.mem_image.mpr ⟨d, hd, heq⟩)
      _ = (badSalts.card : ℝ) + ∑ a : Salt, bound a := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
  have hcard_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Salt)
  calc (∑ a : Salt, (Game.advantage (evalAgainstOracle O.toPMF (body₀ a))
          (evalAgainstOracle O.toPMF (body₁ a)) : ℝ)) / (Fintype.card Salt : ℝ)
      ≤ ((badSalts.card : ℝ) + ∑ a : Salt, bound a) / (Fintype.card Salt : ℝ) :=
        div_le_div_of_nonneg_right hsum hcard_pos.le
    _ = (badSalts.card : ℝ) / (Fintype.card Salt : ℝ) +
          (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, bound a := by
        rw [add_div, div_eq_inv_mul (∑ a : Salt, bound a)]
    _ ≤ (P : ℝ) / (Fintype.card Salt : ℝ) +
          (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, bound a := by
        gcongr

end SaltAveraging

end Cslib.Crypto.AIROM.SaltedGroupKA
