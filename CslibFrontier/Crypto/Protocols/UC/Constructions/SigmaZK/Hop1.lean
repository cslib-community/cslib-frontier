/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Steps
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Map

/-!
# Shared Commitment Invariants, One-Shot Bounds, and Hop 1 Normalization

Internal proof machinery for `CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK.lean`:

* Protocol-independent one-shot bounds on `ProbOracleComp.runWith`: subsingleton outer-measure cap
  `toOuterMeasure_subsingleton_le`, one-shot approximate state simulation
  `closeTo_runWith_oneShot`, and query-count-independent bad-event bound `oneShotBad_le`.
* Consistency invariant `fcomValid` on `ValComState`, preserved by `ValComState.stepInput`,
  `ValComState.stepRouted`, and `ValComState.applyOpen` (with private
  `fcomRecDel`/`fcomChallenge` plumbing).
* Shared Hop 1 (`Real → RealNorm`, exact `0` error): pre-commits the Sigma response using the
  committed challenge stored inside `fcomVal`, yielding `runWith_real_eq_realNorm`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.ZKProverNormState`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.RealNormState`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.realNormStep`.

## Main results

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.closeTo_runWith_oneShot`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.oneShotBad_le`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.runWith_real_eq_realNorm`.
-/

open Cslib.Crypto.Protocols.UC
open Cslib.Probability (CloseTo)
open scoped ENNReal NNReal

namespace Cslib.Crypto.Protocols.UC.SigmaZKInternal

section Helpers

/-! ### Protocol-independent one-shot bounds -/

private theorem pmf_toOuterMeasure_le_one {α : Type} (μ : PMF α) (S : Set α) :
    μ.toOuterMeasure S ≤ 1 := by
  calc μ.toOuterMeasure S ≤ μ.toOuterMeasure Set.univ := μ.toOuterMeasure.mono (Set.subset_univ S)
    _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp only [Set.indicator_univ, PMF.tsum_coe]

private theorem oneShotBad_aux {Query : Type} {spec : Query → Type} {S α : Type}
    (step : (q : Query) → S → PMF (spec q × (S × Bool))) (good : S → Prop) (armed : S → Bool)
    (ε : ℝ≥0∞)
    (hstep : ∀ q s, good s →
      (∀ y ∈ (step q s).support,
        let (_, (s', b)) := y
        b = false ∧ good s' ∧ (armed s' = true → armed s = true)) ∨
      (armed s = true ∧
        (∀ y ∈ (step q s).support,
          let (_, (s', b)) := y
          b = false → good s' ∧ armed s' = false) ∧
        (step q s).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤ ε))
    (prog : ProbOracleComp spec α) (s : S) (b : Bool) (hs : b = false → good s) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag step) prog (s, b)).toOuterMeasure
      {x | OracleComp.FlagBad x.2} ≤
      if b then 1 else if armed s then ε else 0 := by
  induction prog using ProbOracleComp.induction generalizing s b with
  | pure a =>
    simp only [ProbOracleComp.runWith_pure, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq,
      OracleComp.FlagBad]
    cases b with
    | true => simp only [↓reduceIte, le_rfl]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, zero_le]
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
      PMF.toOuterMeasure_bind_apply, Function.comp_apply]
    calc ∑' i, (ProbComp.unifFin n).eval i *
          (ProbOracleComp.runWith (OracleComp.withBadFlag step) (cont i) (s, b)).toOuterMeasure
            {x | OracleComp.FlagBad x.2}
        ≤ ∑' i, (ProbComp.unifFin n).eval i * (if b then 1 else if armed s then ε else 0) :=
          tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (ih i s b hs) zero_le
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query_bind q cont ih =>
    cases b with
    | true =>
      simp only [↓reduceIte]
      exact pmf_toOuterMeasure_le_one _ _
    | false =>
      have hmap : PMF.map (Prod.map id (Prod.map id (fun x : Bool => false || x))) (step q s) =
          step q s := by
        have hid : Prod.map (id : spec q → spec q)
            (Prod.map (id : S → S) (fun x : Bool => false || x)) = id := by
          ext ⟨_, _, _⟩ <;> rfl
        rw [hid, PMF.map_id]
      simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, OracleComp.withBadFlag, hmap,
        PMF.toOuterMeasure_bind_apply]
      have hgs := hs rfl
      rcases hstep q s hgs with hsafe | ⟨harm, hdisarm, hbad⟩
      · calc ∑' x, step q s x *
              (ProbOracleComp.runWith (OracleComp.withBadFlag step) (cont x.1) x.2).toOuterMeasure
                {y | OracleComp.FlagBad y.2}
            ≤ ∑' x, step q s x * (if armed s then ε else 0) := by
              refine tsum_le_tsum fun ⟨a, s', bf⟩ => ?_
              by_cases hmem : (a, (s', bf)) ∈ (step q s).support
              · obtain ⟨rfl, hgs', hmon⟩ := hsafe (a, (s', bf)) hmem
                refine mul_le_mul_of_nonneg_left ?_ zero_le
                refine (ih a s' false (fun _ => hgs')).trans ?_
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases h1 : armed s' <;> cases h2 : armed s
                · simp only [Bool.false_eq_true, ↓reduceIte, le_rfl]
                · simp only [Bool.false_eq_true, ↓reduceIte, zero_le]
                · exact (Bool.false_ne_true (h2 ▸ hmon h1)).elim
                · simp only [↓reduceIte, le_rfl]
              · simp only [PMF.mem_support_iff, not_not] at hmem
                simp only [hmem, zero_mul, le_rfl]
          _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · simp only [harm, ↓reduceIte]
        calc ∑' x, step q s x *
              (ProbOracleComp.runWith (OracleComp.withBadFlag step) (cont x.1) x.2).toOuterMeasure
                {y | OracleComp.FlagBad y.2}
            ≤ ∑' x, Set.indicator {y : spec q × (S × Bool) | OracleComp.FlagBad y.2} (step q s) x :=
              by
                refine tsum_le_tsum fun ⟨a, s', bf⟩ => ?_
                by_cases hmem : (a, (s', bf)) ∈ (step q s).support
                · cases bf with
                  | true =>
                    simp only [Set.indicator_of_mem, Set.mem_ofPred_eq, OracleComp.FlagBad]
                    exact mul_le_of_le_one_right zero_le (pmf_toOuterMeasure_le_one _ _)
                  | false =>
                    obtain ⟨hgs', hna⟩ := hdisarm (a, (s', false)) hmem rfl
                    have hle := ih a s' false (fun _ => hgs')
                    simp only [Bool.false_eq_true, ↓reduceIte, hna] at hle
                    rw [nonpos_iff_eq_zero.mp hle, mul_zero]
                    exact zero_le
                · simp only [PMF.mem_support_iff, not_not] at hmem
                  rw [hmem, zero_mul]
                  exact zero_le
          _ = (step q s).toOuterMeasure {y | OracleComp.FlagBad y.2} :=
            (PMF.toOuterMeasure_apply _ _).symm
          _ ≤ ε := hbad

public section

/-- Outer-measure bound on any subsingleton event under a point-mass cap, without `[Fintype α]`. -/
theorem toOuterMeasure_subsingleton_le {α : Type} (μ : PMF α) {S : Set α}
    (hsub : S.Subsingleton) {c : ℝ≥0∞} (hμ : ∀ a, μ a ≤ c) : μ.toOuterMeasure S ≤ c := by
  rcases hsub.eq_empty_or_singleton with rfl | ⟨a, rfl⟩
  · rw [show μ.toOuterMeasure ∅ = 0 from μ.toOuterMeasure.empty]; exact zero_le
  · simpa only [PMF.toOuterMeasure_apply_singleton] using hμ a

/-- One-shot approximate state simulation: if at most one step transitions `spent : false → true`
within `CloseTo _ _ ε`, and every other step is exact, then the whole run is within `ε`. -/
theorem closeTo_runWith_oneShot {Query : Type} {spec : Query → Type}
    {S₁ S₂ α : Type} (o₁ : (q : Query) → S₁ → PMF (spec q × S₁))
    (o₂ : (q : Query) → S₂ → PMF (spec q × S₂)) (rep : S₁ → S₂) (inv : S₁ → Prop)
    (spent : S₁ → Bool) (ε : ℝ≥0∞)
    (hpres : ∀ q s, inv s → ∀ y ∈ (o₁ q s).support, inv y.2)
    (hmono : ∀ q s, inv s → spent s = true → ∀ y ∈ (o₁ q s).support, spent y.2 = true)
    (hspent : ∀ q s, inv s → spent s = true → (o₁ q s).map (Prod.map id rep) = o₂ q (rep s))
    (hunspent : ∀ q s, inv s → spent s = false →
      ((∀ y ∈ (o₁ q s).support, spent y.2 = false) ∧
        (o₁ q s).map (Prod.map id rep) = o₂ q (rep s)) ∨
      ((∀ y ∈ (o₁ q s).support, spent y.2 = true) ∧
        CloseTo ((o₁ q s).map (Prod.map id rep)) (o₂ q (rep s)) ε))
    (prog : ProbOracleComp spec α) (s : S₁) (hs : inv s) :
    CloseTo ((ProbOracleComp.runWith o₁ prog s).map Prod.fst)
      ((ProbOracleComp.runWith o₂ prog (rep s)).map Prod.fst)
      (if spent s then 0 else ε) := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact (CloseTo.refl (PMF.pure a)).mono zero_le
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
      PMF.map_bind]
    exact CloseTo.bind_right _ fun i _ => ih i s hs
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    cases hsp : spent s with
    | true =>
      simp only [↓reduceIte]
      have hstep := hspent q s hs hsp
      rw [← hstep, PMF.bind_map]
      refine CloseTo.bind_right (o₁ q s) fun ⟨a, s'⟩ hmem => ?_
      have hs' := hpres q s hs (a, s') hmem
      have hsp' := hmono q s hs hsp (a, s') hmem
      simpa only [Function.comp_apply, Prod.map_apply, id_eq, hsp', ↓reduceIte] using ih a s' hs'
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hunspent q s hs hsp with ⟨hkeep, heq⟩ | ⟨hflip, hcl⟩
      · rw [← heq, PMF.bind_map]
        refine CloseTo.bind_right (o₁ q s) fun ⟨a, s'⟩ hmem => ?_
        have hs' := hpres q s hs (a, s') hmem
        have hsp' := hkeep (a, s') hmem
        simpa only [Function.comp_apply, Prod.map_apply, id_eq, hsp', Bool.false_eq_true,
          ↓reduceIte] using ih a s' hs'
      · have h1 : CloseTo ((o₁ q s).bind fun x =>
            (ProbOracleComp.runWith o₁ (cont x.1) x.2).map Prod.fst)
            ((o₁ q s).bind fun x =>
              (ProbOracleComp.runWith o₂ (cont x.1) (rep x.2)).map Prod.fst) 0 := by
          refine CloseTo.bind_right (o₁ q s) fun x hmem => ?_
          have hs' := hpres q s hs x hmem
          have hsp' := hflip x hmem
          simpa only [hsp', ↓reduceIte] using ih x.1 x.2 hs'
        have h2 : CloseTo (((o₁ q s).map (Prod.map id rep)).bind fun y =>
            (ProbOracleComp.runWith o₂ (cont y.1) y.2).map Prod.fst)
            ((o₂ q (rep s)).bind fun y =>
              (ProbOracleComp.runWith o₂ (cont y.1) y.2).map Prod.fst) ε :=
          hcl.bind_left _
        rw [PMF.bind_map] at h2
        simpa only [zero_add] using h1.trans h2

/-- One-shot bad-event supermartingale bound on `withBadFlag` without query-count dependence. -/
theorem oneShotBad_le {Query : Type} {spec : Query → Type} {S α : Type}
    (step : (q : Query) → S → PMF (spec q × (S × Bool))) (good : S → Prop) (armed : S → Bool)
    (ε : ℝ≥0∞)
    (hstep : ∀ q s, good s →
      (∀ y ∈ (step q s).support,
        let (_, (s', b)) := y
        b = false ∧ good s' ∧ (armed s' = true → armed s = true)) ∨
      (armed s = true ∧
        (∀ y ∈ (step q s).support,
          let (_, (s', b)) := y
          b = false → good s' ∧ armed s' = false) ∧
        (step q s).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤ ε))
    (prog : ProbOracleComp spec α) (s : S) (hs : good s) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag step) prog (s, false)).toOuterMeasure
      {x | OracleComp.FlagBad x.2} ≤ if armed s then ε else 0 :=
  oneShotBad_aux step good armed ε hstep prog s false (fun _ => hs)

/-! ### Commitment-state invariants -/

/-- Consistency invariant for `ValComState`: an open receipt is never delivered before the
commitment is opened and the commit receipt is delivered. -/
@[expose] def fcomValid {E : Type} : ValComState E → Prop
  | .idle => True
  | .active _ ph => ph.openDelivered = true → ph.opened = true ∧ ph.recDelivered = true

/-- `ValComState.applyOpen` preserves `fcomValid`. -/
theorem fcomValid_applyOpen {E : Type} {fc : ValComState E} (h : fcomValid fc) :
    fcomValid (ValComState.applyOpen fc) := by
  cases fc with
  | idle => trivial
  | active e ph =>
    simp only [ValComState.applyOpen, fcomValid] at h ⊢
    intro hop; exact ⟨trivial, (h hop).2⟩

/-- `ValComState.stepInput` preserves `fcomValid`. -/
theorem fcomValid_stepInput {E : Type} (sender i : Fin 2) (cx : ValComInput E)
    {fc : ValComState E} (h : fcomValid fc) :
    fcomValid (ValComState.stepInput sender i cx fc).2 := by
  dsimp only [ValComState.stepInput]
  split_ifs
  · cases cx with
    | commit v => cases fc <;> [simp [ValComState.committed, fcomValid]; exact h]
    | openCom => exact fcomValid_applyOpen h
    | query => exact h
  · cases cx <;> exact h

private theorem fcomValid_stepBackdoor {E : Type} (bq : CommitmentBackdoor)
    {fc : ValComState E} (h : fcomValid fc) : fcomValid (ValComState.stepBackdoor bq fc).2 := by
  cases fc with
  | idle => cases bq <;> simp [ValComState.stepBackdoor, ValComState.applyDeliverCommit,
      ValComState.applyDeliverOpen, fcomValid]
  | active e ph =>
    cases bq with
    | query => exact h
    | deliverCommit =>
      simp only [ValComState.stepBackdoor, ValComState.applyDeliverCommit, fcomValid] at h ⊢
      intro hop; exact ⟨(h hop).1, trivial⟩
    | deliverOpen =>
      simp only [ValComState.stepBackdoor, ValComState.applyDeliverOpen]
      by_cases hbo : (ph.opened && ph.recDelivered) = true
      · simp only [hbo, ↓reduceIte, fcomValid]
        intro _; exact Bool.and_eq_true _ _ |>.mp hbo
      · simp only [hbo, Bool.false_eq_true, ↓reduceIte]; exact h

/-- `ValComState.stepRouted` preserves `fcomValid`. -/
theorem fcomValid_stepRouted {E : Type} (sender : Fin 2) (C : Finset (Fin 2))
    (rq : RoutedNetQ 2 (ValComInput E) CommitmentBackdoor) {fc : ValComState E}
    (h : fcomValid fc) : fcomValid (ValComState.stepRouted sender C rq fc).2 := by
  rcases rq with ⟨i, cx⟩ | bq
  · dsimp only [ValComState.stepRouted]
    split_ifs
    · exact fcomValid_stepInput sender i cx h
    · exact h
  · exact fcomValid_stepBackdoor bq h

/-- Exhaustive dichotomy for `Fin 2`. -/
theorem fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- When `fzkMembership` has no stored statement and the simulator has no cached transcript,
`simEnsureTranscriptPMF` is a no-op. -/
theorem simEnsureTranscriptPMF_of_stmt_none {X T E Z : Type}
    (simComp : ℕ → X → E → ProbComp (T × Z)) (κ : ℕ)
    (ss : SigmaZKSimState X T E Z) (sf : ZKState X)
    (htr : ss.simTranscript = none) (hs : sf.stmt = none) :
    simEnsureTranscriptPMF simComp κ ss sf = PMF.pure (none, ss) := by
  simp only [simEnsureTranscriptPMF, htr, hs]
  cases ss.fcom with
  | idle => rfl
  | active _ ph => cases ph.recDelivered <;> simp

/-! ### Shared Hop 1 (`Real → RealNorm`, exact `0` error for any `C` with `0 ∉ C`) -/

/-- Normalized prover state storing the pre-computed Sigma response `z` instead of internal
commitment randomness `st`. -/
inductive ZKProverNormState (W X T Z : Type) : Type
  /-- No valid `(x, w)` has been received yet. -/
  | idle
  /-- Received a valid `(x, w)` and waiting for the commitment receipt from `fcomVal`. -/
  | ready (x : X) (w : W)
  /-- Generated `(t, z)` for the committed challenge and ready to deliver `(x, t)` and later `z`.
  -/
  | sentCommitNorm (x : X) (t : T) (z : Z)
  /-- Delivered the response `z`. -/
  | sentResp (x : X) (t : T) (z : Z)

/-- Joint state of the normalized real-world oracle `realNormStep`. -/
abbrev RealNormState (W X T E Z : Type) : Type :=
  (ZKProverNormState W X T Z × ZKVerifierState X T E) × ValComState E

variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)

/-- Normalized prover commitment step sampling `(t, z)` directly from `(cfg.proto κ).transcript`.
-/
@[expose] noncomputable def ensureProverCommitNormPMF (κ : ℕ)
    (p : ZKProverNormState W X T Z) (fc : ValComState E) :
    PMF (Option (X × T) × ZKProverNormState W X T Z) :=
  match p with
  | .ready x w =>
    match fc with
    | .active e ph =>
      if ph.recDelivered then
        ((cfg.proto κ).transcript w x e).map fun tz =>
          (some (x, tz.1), .sentCommitNorm x tz.1 tz.2)
      else PMF.pure (none, .ready x w)
    | .idle => PMF.pure (none, .ready x w)
  | .sentCommitNorm x t z => PMF.pure (some (x, t), .sentCommitNorm x t z)
  | .sentResp x t z => PMF.pure (some (x, t), .sentResp x t z)
  | .idle => PMF.pure (none, .idle)

/-- Normalized prover response step releasing the pre-computed response `z` once `fcomVal` has
delivered its opening. -/
@[expose] def ensureProverRespNormVal (p : ZKProverNormState W X T Z) (fc : ValComState E) :
    Option Z × ZKProverNormState W X T Z :=
  match p with
  | .sentCommitNorm x t z =>
    match fc with
    | .active _ ph =>
      if ph.openDelivered then (some z, .sentResp x t z) else (none, .sentCommitNorm x t z)
    | .idle => (none, .sentCommitNorm x t z)
  | .sentResp x t z => (some z, .sentResp x t z)
  | .idle => (none, .idle)
  | .ready x w => (none, .ready x w)

/-- Normalized real-world oracle kernel replacing `(sampleCommit, respond)` by
`SigmaProtocol.transcript` evaluated at the committed challenge in `fcomVal`. -/
@[expose] noncomputable def realNormStep [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (C : Finset (Fin 2)) (q : ExecQ W X T E Z)
    (s : RealNormState W X T E Z) : PMF (ExecSpec W X T E Z q × RealNormState W X T E Z) :=
  let ((p, v), fc) := s
  match q with
  | .inl (i, inp) =>
    if i ∈ C then PMF.pure (none, s)
    else if i = 0 then
      match inp, p with
      | .prove x w, .idle =>
        if cfg.rel w x then PMF.pure (none, ((.ready x w, v), fc)) else PMF.pure (none, s)
      | _, _ => PMF.pure (none, s)
    else
      match inp, v with
      | .query, .done (some x) => PMF.pure (some (.verified x), s)
      | _, _ => PMF.pure (none, s)
  | .inr (.inl (_, _)) => PMF.pure (.inl none, s)
  | .inr (.inr (.inl .initChallenge)) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match v with
      | .idle => (cfg.sampleChallenge κ).eval.map fun e =>
          (.inr (.inl .ack), ((p, .committed e), (ValComState.stepInput 1 1 (.commit e) fc).2))
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl .readCommit)) =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.commitMsg none)), s)
    else (ensureProverCommitNormPMF cfg κ p fc).map fun mp =>
      (.inr (.inl (.commitMsg mp.1)), ((mp.2, v), fc))
  | .inr (.inr (.inl (.deliverCommit x t))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match v with
      | .committed e =>
        if (0 : Fin 2) ∈ C then
          PMF.pure (.inr (.inl .ack), ((p, .opened e x t), ValComState.applyOpen fc))
        else (ensureProverCommitNormPMF cfg κ p fc).map fun mp =>
          if mp.1 = some (x, t) then
            (.inr (.inl .ack), ((mp.2, .opened e x t), ValComState.applyOpen fc))
          else (.inr (.inl .ack), ((mp.2, .committed e), fc))
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl .readResp)) =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.respMsg none)), s)
    else let mp := ensureProverRespNormVal p fc
      PMF.pure (.inr (.inl (.respMsg mp.1)), ((mp.2, v), fc))
  | .inr (.inr (.inl (.deliverResp z))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match v with
      | .opened e x t =>
        if (0 : Fin 2) ∈ C then
          let out := if (cfg.proto κ).verify x t e z then some x else none
          PMF.pure (.inr (.inl .ack), ((p, .done out), fc))
        else let mp := ensureProverRespNormVal p fc
          if mp.1 = some z then
            let out := if (cfg.proto κ).verify x t e z then some x else none
            PMF.pure (.inr (.inl .ack), ((mp.2, .done out), fc))
          else PMF.pure (.inr (.inl .ack), ((mp.2, .opened e x t), fc))
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr rq)) =>
    let res := ValComState.stepRouted 1 C rq fc
    PMF.pure (.inr (.inr res.1), ((p, v), res.2))

end

private def fcomRecDel {E : Type} : ValComState E → Prop
  | .idle => False
  | .active _ ph => ph.recDelivered = true

private def fcomChallenge {E : Type} (e₀ : E) : ValComState E → E
  | .idle => e₀
  | .active e _ => e

private theorem fcomRecDel_applyOpen {E : Type} {fc : ValComState E} (h : fcomRecDel fc) :
    fcomRecDel (ValComState.applyOpen fc) := by
  cases fc <;> simp_all [ValComState.applyOpen, fcomRecDel]

private theorem fcomRecDel_stepInput {E : Type} (sender i : Fin 2) (cx : ValComInput E)
    {fc : ValComState E} (h : fcomRecDel fc) :
    fcomRecDel (ValComState.stepInput sender i cx fc).2 := by
  dsimp only [ValComState.stepInput]
  split_ifs
  · cases cx with
    | commit _ => cases fc <;> [exact h.elim; exact h]
    | openCom => exact fcomRecDel_applyOpen h
    | query => exact h
  · cases cx <;> exact h

private theorem fcomRecDel_stepBackdoor {E : Type} (bq : CommitmentBackdoor)
    {fc : ValComState E} (h : fcomRecDel fc) : fcomRecDel (ValComState.stepBackdoor bq fc).2 := by
  cases fc with
  | idle => exact h.elim
  | active _ _ =>
    cases bq with
    | query => exact h
    | deliverCommit => rfl
    | deliverOpen =>
      simp only [ValComState.stepBackdoor, ValComState.applyDeliverOpen]
      split_ifs <;> exact h

private theorem fcomRecDel_stepRouted {E : Type} (sender : Fin 2) (C : Finset (Fin 2))
    (rq : RoutedNetQ 2 (ValComInput E) CommitmentBackdoor) {fc : ValComState E}
    (h : fcomRecDel fc) : fcomRecDel (ValComState.stepRouted sender C rq fc).2 := by
  rcases rq with ⟨i, cx⟩ | bq
  · dsimp only [ValComState.stepRouted]
    split_ifs
    · exact fcomRecDel_stepInput sender i cx h
    · exact h
  · exact fcomRecDel_stepBackdoor bq h

private theorem fcomChallenge_applyOpen {E : Type} (e₀ : E) {fc : ValComState E}
    (h : fcomRecDel fc) : fcomChallenge e₀ (ValComState.applyOpen fc) = fcomChallenge e₀ fc := by
  cases fc <;> simp_all [ValComState.applyOpen, fcomRecDel, fcomChallenge]

private theorem fcomChallenge_stepInput {E : Type} (e₀ : E) (sender i : Fin 2)
    (cx : ValComInput E) {fc : ValComState E} (h : fcomRecDel fc) :
    fcomChallenge e₀ (ValComState.stepInput sender i cx fc).2 = fcomChallenge e₀ fc := by
  dsimp only [ValComState.stepInput]
  split_ifs
  · cases cx with
    | commit _ => cases fc <;> [exact h.elim; rfl]
    | openCom => exact fcomChallenge_applyOpen e₀ h
    | query => rfl
  · cases cx <;> rfl

private theorem fcomChallenge_stepBackdoor {E : Type} (e₀ : E) (bq : CommitmentBackdoor)
    {fc : ValComState E} (h : fcomRecDel fc) :
    fcomChallenge e₀ (ValComState.stepBackdoor bq fc).2 = fcomChallenge e₀ fc := by
  cases fc with
  | idle => exact h.elim
  | active _ _ =>
    cases bq with
    | query | deliverCommit => rfl
    | deliverOpen =>
      simp only [ValComState.stepBackdoor, ValComState.applyDeliverOpen]
      split_ifs <;> rfl

private theorem fcomChallenge_stepRouted {E : Type} (e₀ : E) (sender : Fin 2)
    (C : Finset (Fin 2)) (rq : RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
    {fc : ValComState E} (h : fcomRecDel fc) :
    fcomChallenge e₀ (ValComState.stepRouted sender C rq fc).2 = fcomChallenge e₀ fc := by
  rcases rq with ⟨i, cx⟩ | bq
  · dsimp only [ValComState.stepRouted]
    split_ifs
    · exact fcomChallenge_stepInput e₀ sender i cx h
    · rfl
  · exact fcomChallenge_stepBackdoor e₀ bq h

variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)

private def normProver (κ : ℕ) (e₀ : E) (fc : ValComState E) :
    ZKProverState W X T (cfg.proto κ).State Z → ZKProverNormState W X T Z
  | .idle => .idle
  | .ready x w => .ready x w
  | .sentCommit x w t st =>
    .sentCommitNorm x t ((cfg.proto κ).respond w x st (fcomChallenge e₀ fc))
  | .sentResp x t z => .sentResp x t z

private def normRealState (κ : ℕ) (e₀ : E) : RealState cfg κ → RealNormState W X T E Z
  | ((p, v), fc) => ((normProver cfg κ e₀ fc p, v), fc)

private def invNormReal {κ : ℕ} : RealState cfg κ → Prop
  | ((p, _), fc) =>
    fcomValid fc ∧
    match p with
    | .sentCommit _ _ _ _ => fcomRecDel fc
    | _ => True

private theorem normProver_of_eq_fcomChallenge (κ : ℕ) (e₀ : E) {fc fc' : ValComState E}
    {p : ZKProverState W X T (cfg.proto κ).State Z}
    (hp : match p with | .sentCommit _ _ _ _ => fcomRecDel fc | _ => True)
    (heq : fcomRecDel fc → fcomChallenge e₀ fc' = fcomChallenge e₀ fc) :
    normProver cfg κ e₀ fc' p = normProver cfg κ e₀ fc p := by
  cases p with
  | idle | ready _ _ | sentResp _ _ _ => rfl
  | sentCommit x w t st => simp only [normProver, heq hp]

private theorem ensureProverCommitPMF_norm (κ : ℕ) (e₀ : E)
    (hcom : (cfg.proto κ).CommitRealizedBy (cfg.sampleCommit κ))
    (p : ZKProverState W X T (cfg.proto κ).State Z) {fc : ValComState E}
    (hfc : fcomValid fc) :
    (ensureProverCommitPMF cfg κ p fc).map (Prod.map id (normProver cfg κ e₀ fc)) =
      ensureProverCommitNormPMF cfg κ (normProver cfg κ e₀ fc p) fc := by
  cases p with
  | idle | sentCommit _ _ _ _ | sentResp _ _ _ =>
    simp [ensureProverCommitPMF, ensureProverCommitNormPMF, normProver]
  | ready x w =>
    cases fc with
    | idle =>
      simp [ensureProverCommitPMF, ensureProverCommitNormPMF, normProver, ValComState.receiverView]
    | active e ph =>
      rcases ph with ⟨op, recDel, openDel⟩
      cases recDel
      · have hop : openDel = false := by
          cases openDel with
          | false => rfl
          | true => exact (Bool.false_ne_true (hfc rfl).2).elim
        subst hop
        simp [ensureProverCommitPMF, ensureProverCommitNormPMF, normProver,
          ValComState.receiverView]
      · cases openDel <;>
          simp [ensureProverCommitPMF, ensureProverCommitNormPMF, normProver,
            ValComState.receiverView, PMF.map_comp, Function.comp_def, SigmaProtocol.transcript,
            hcom w x, fcomChallenge]

private theorem ensureProverCommitPMF_support_inv (κ : ℕ)
    {p : ZKProverState W X T (cfg.proto κ).State Z} {fc : ValComState E}
    (hfc : fcomValid fc)
    (hp : match p with | .sentCommit _ _ _ _ => fcomRecDel fc | _ => True)
    {mp : Option (X × T) × ZKProverState W X T (cfg.proto κ).State Z}
    (hmem : mp ∈ (ensureProverCommitPMF cfg κ p fc).support) :
    match mp.2 with | .sentCommit _ _ _ _ => fcomRecDel fc | _ => True := by
  cases p with
  | idle | sentResp _ _ _ =>
    simp only [ensureProverCommitPMF, PMF.mem_support_pure_iff] at hmem
    subst hmem; trivial
  | sentCommit _ _ _ _ =>
    simp only [ensureProverCommitPMF, PMF.mem_support_pure_iff] at hmem
    subst hmem; exact hp
  | ready x w =>
    simp only [ensureProverCommitPMF] at hmem
    cases fc with
    | idle =>
      simp only [ValComState.receiverView, PMF.mem_support_pure_iff] at hmem
      subst hmem; trivial
    | active e ph =>
      cases hop : ph.openDelivered <;> cases hrec : ph.recDelivered
      · simp only [ValComState.receiverView, hop, hrec, Bool.false_eq_true, ↓reduceIte,
          PMF.mem_support_pure_iff] at hmem
        subst hmem; trivial
      · simp only [ValComState.receiverView, hop, hrec, Bool.false_eq_true, ↓reduceIte,
          PMF.mem_support_map_iff] at hmem
        rcases hmem with ⟨ts, _, rfl⟩; exact hrec
      · exact (Bool.false_ne_true (hrec ▸ (hfc hop).2)).elim
      · simp only [ValComState.receiverView, hop, ↓reduceIte, PMF.mem_support_map_iff] at hmem
        rcases hmem with ⟨ts, _, rfl⟩; exact hrec

private theorem ensureProverRespVal_norm (κ : ℕ) (e₀ : E)
    {p : ZKProverState W X T (cfg.proto κ).State Z} {fc : ValComState E} :
    Prod.map id (normProver cfg κ e₀ fc) (ensureProverRespVal cfg κ p fc) =
      ensureProverRespNormVal (normProver cfg κ e₀ fc p) fc := by
  cases p with
  | idle | ready _ _ | sentResp _ _ _ =>
    simp [ensureProverRespVal, ensureProverRespNormVal, normProver]
  | sentCommit x w t st =>
    cases fc with
    | idle =>
      simp [ensureProverRespVal, ensureProverRespNormVal, normProver, ValComState.receiverView]
    | active e ph =>
      cases hop : ph.openDelivered
      · cases hrec : ph.recDelivered <;>
          simp [ensureProverRespVal, ensureProverRespNormVal, normProver, ValComState.receiverView,
            hop, hrec]
      · simp [ensureProverRespVal, ensureProverRespNormVal, normProver, ValComState.receiverView,
          hop, fcomChallenge]

private theorem ensureProverRespVal_norm_fst (κ : ℕ) (e₀ : E)
    (p : ZKProverState W X T (cfg.proto κ).State Z) (fc : ValComState E) :
    (ensureProverRespVal cfg κ p fc).1 =
      (ensureProverRespNormVal (normProver cfg κ e₀ fc p) fc).1 := by
  simpa using congrArg Prod.fst (ensureProverRespVal_norm cfg κ e₀ (p := p) (fc := fc))

private theorem ensureProverRespVal_norm_snd (κ : ℕ) (e₀ : E)
    (p : ZKProverState W X T (cfg.proto κ).State Z) (fc : ValComState E) :
    normProver cfg κ e₀ fc (ensureProverRespVal cfg κ p fc).2 =
      (ensureProverRespNormVal (normProver cfg κ e₀ fc p) fc).2 := by
  simpa using congrArg Prod.snd (ensureProverRespVal_norm cfg κ e₀ (p := p) (fc := fc))

private theorem ensureProverRespVal_inv (κ : ℕ)
    {p : ZKProverState W X T (cfg.proto κ).State Z} {fc : ValComState E}
    (hp : match p with | .sentCommit _ _ _ _ => fcomRecDel fc | _ => True) :
    match (ensureProverRespVal cfg κ p fc).2 with
    | .sentCommit _ _ _ _ => fcomRecDel fc
    | _ => True := by
  cases p with
  | idle | ready _ _ | sentResp _ _ _ => trivial
  | sentCommit _ _ _ _ =>
    simp only [ensureProverRespVal]
    cases ValComState.receiverView fc <;> try exact hp
    rename_i rv; cases rv <;> [exact hp; trivial]

/-- Shared Hop 1 (`Real → RealNorm`): for every static corruption set `C` and any fallback
challenge `e₀ : E`, replacing `realStep` with `realNormStep` leaves the program output distribution
unchanged. -/
public theorem runWith_real_eq_realNorm [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (C : Finset (Fin 2)) (e₀ : E)
    (hcom : (cfg.proto κ).CommitRealizedBy (cfg.sampleCommit κ))
    (prog : ProbOracleComp (ExecSpec W X T E Z) Bool) :
    (ProbOracleComp.runWith (realStep cfg κ C) prog ((.idle, .idle), .idle)).map Prod.fst =
      (ProbOracleComp.runWith (realNormStep cfg κ C) prog ((.idle, .idle), .idle)).map Prod.fst
    := by
  have hsim : ∀ q s, invNormReal cfg s →
      (∀ x ∈ (realStep cfg κ C q s).support, invNormReal cfg x.2) ∧
      (realStep cfg κ C q s).map (Prod.map id (normRealState cfg κ e₀)) =
        realNormStep cfg κ C q (normRealState cfg κ e₀ s) := by
    intro q ⟨⟨p, v⟩, fc⟩ ⟨hfc, hp⟩
    rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | (oq | rq))
    · dsimp only [realStep, realNormStep, normRealState]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte, PMF.mem_support_pure_iff, PMF.pure_map]
        exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
      · by_cases hi0 : i = 0
        · subst hi0
          simp only [hi, ↓reduceIte]
          cases inp <;> cases p <;> dsimp only
          all_goals try exact ⟨fun _ hx => by
            rw [PMF.mem_support_pure_iff] at hx; subst hx; exact ⟨hfc, hp⟩,
            by simp [normRealState, normProver]⟩
          · rename_i x w; by_cases hR : cfg.rel w x
            · simp only [hR, ↓reduceIte, PMF.mem_support_pure_iff, PMF.pure_map, normProver,
                invNormReal]
              exact ⟨fun _ hx => by subst hx; exact ⟨hfc, trivial⟩, rfl⟩
            · simp only [hR, ↓reduceIte, PMF.mem_support_pure_iff, PMF.pure_map, normProver,
                invNormReal]
              exact ⟨fun _ hx => by subst hx; exact ⟨hfc, trivial⟩, rfl⟩
        · simp only [hi, hi0, ↓reduceIte]
          cases inp <;> cases v
          all_goals try exact ⟨fun _ hx => by
            rw [PMF.mem_support_pure_iff] at hx; subst hx; exact ⟨hfc, hp⟩,
            by simp [normRealState, normProver]⟩
          · rename_i ox; cases ox <;>
              exact ⟨fun _ hx => by
                rw [PMF.mem_support_pure_iff] at hx; subst hx; exact ⟨hfc, hp⟩,
                by simp [normRealState, normProver]⟩
    · simp only [realStep, realNormStep, normRealState, PMF.mem_support_pure_iff, PMF.pure_map]
      exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
    · cases oq with
      | initChallenge =>
        dsimp only [realStep, realNormStep, normRealState]
        by_cases h1 : (1 : Fin 2) ∈ C
        · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, PMF.pure_map]
          exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
        · simp only [h1, ↓reduceIte]
          cases v
          · refine ⟨fun x hx => ?_, ?_⟩
            · rw [PMF.mem_support_map_iff] at hx
              rcases hx with ⟨e, _, rfl⟩
              refine ⟨fcomValid_stepInput 1 1 (.commit e) hfc, ?_⟩
              cases p <;> try trivial
              exact fcomRecDel_stepInput 1 1 (.commit e) hp
            · simp only [PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
              congr 1; funext e
              have hnp := normProver_of_eq_fcomChallenge cfg κ e₀ hp
                (fun hr => fcomChallenge_stepInput e₀ 1 1 (.commit e) hr)
              simp only [normRealState, hnp]
          all_goals exact ⟨fun _ hx => by
            rw [PMF.mem_support_pure_iff] at hx; subst hx; exact ⟨hfc, hp⟩,
            by simp [normRealState]⟩
      | readCommit =>
        dsimp only [realStep, realNormStep, normRealState]
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [h0, ↓reduceIte, PMF.mem_support_pure_iff, PMF.pure_map]
          exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
        · simp only [h0, ↓reduceIte]
          refine ⟨fun x hx => ?_, ?_⟩
          · rw [PMF.mem_support_map_iff] at hx
            rcases hx with ⟨mp, hmp, rfl⟩
            exact ⟨hfc, ensureProverCommitPMF_support_inv cfg κ hfc hp hmp⟩
          · rw [← ensureProverCommitPMF_norm cfg κ e₀ hcom p hfc]
            simp only [normRealState, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
            rfl
      | deliverCommit x t =>
        dsimp only [realStep, realNormStep, normRealState]
        by_cases h1 : (1 : Fin 2) ∈ C
        · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, PMF.pure_map]
          exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
        · simp only [h1, ↓reduceIte]
          cases v with
          | committed e =>
            by_cases h0 : (0 : Fin 2) ∈ C
            · simp only [h0, ↓reduceIte, PMF.mem_support_pure_iff, PMF.pure_map]
              refine ⟨fun _ hx => ?_, ?_⟩
              · subst hx
                refine ⟨fcomValid_applyOpen hfc, ?_⟩
                cases p <;> try trivial
                exact fcomRecDel_applyOpen hp
              · have hnp := normProver_of_eq_fcomChallenge cfg κ e₀ hp
                  (fun hr => fcomChallenge_applyOpen e₀ hr)
                simp only [Prod.map_apply, id_eq, normRealState, hnp]
            · simp only [h0, ↓reduceIte]
              refine ⟨fun y hy => ?_, ?_⟩
              · rw [PMF.mem_support_map_iff] at hy
                rcases hy with ⟨mp, hmp, rfl⟩
                have hmp' := ensureProverCommitPMF_support_inv cfg κ hfc hp hmp
                split_ifs
                · refine ⟨fcomValid_applyOpen hfc, ?_⟩
                  cases hmp2 : mp.2 <;> simp_all [fcomRecDel_applyOpen]
                · exact ⟨hfc, hmp'⟩
              · rw [← ensureProverCommitPMF_norm cfg κ e₀ hcom p hfc]
                rw [PMF.map_comp, PMF.map_comp]
                apply Cslib.Probability.PMF.map_congr_on_support
                intro ⟨mo, p'⟩ hmp
                have hmp' := ensureProverCommitPMF_support_inv cfg κ hfc hp hmp
                have hnp := normProver_of_eq_fcomChallenge cfg κ e₀ hmp'
                  (fun hr => fcomChallenge_applyOpen e₀ hr)
                dsimp only [Function.comp_def, Prod.map_apply, id_eq]
                split_ifs <;> simp [normRealState, hnp]
          | idle | opened _ _ _ | done _ =>
            simp only [PMF.mem_support_pure_iff, PMF.pure_map]
            exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
      | readResp =>
        dsimp only [realStep, realNormStep, normRealState]
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [h0, ↓reduceIte, PMF.mem_support_pure_iff, PMF.pure_map]
          exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
        · simp only [h0, ↓reduceIte, PMF.mem_support_pure_iff, PMF.pure_map]
          refine ⟨fun _ hx => by subst hx; exact ⟨hfc, ensureProverRespVal_inv cfg κ hp⟩, ?_⟩
          simp only [Prod.map_apply, id_eq, normRealState,
            ensureProverRespVal_norm_fst cfg κ e₀ p fc,
            ensureProverRespVal_norm_snd cfg κ e₀ p fc]
      | deliverResp z =>
        dsimp only [realStep, realNormStep, normRealState]
        by_cases h1 : (1 : Fin 2) ∈ C
        · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, PMF.pure_map]
          exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
        · simp only [h1, ↓reduceIte]
          cases v with
          | opened e x t =>
            by_cases h0 : (0 : Fin 2) ∈ C
            · simp only [h0, ↓reduceIte, PMF.mem_support_pure_iff, PMF.pure_map]
              exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
            · simp only [h0, ↓reduceIte]
              have h1' := ensureProverRespVal_norm_fst cfg κ e₀ p fc
              have h2' := ensureProverRespVal_norm_snd cfg κ e₀ p fc
              have hinvResp := ensureProverRespVal_inv cfg κ hp
              by_cases hz : (ensureProverRespVal cfg κ p fc).1 = some z <;>
                (simp only [hz, ← h1', ↓reduceIte, PMF.mem_support_pure_iff, PMF.pure_map,
                    Prod.map_apply, id_eq, normRealState, h2'];
                  exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hinvResp⟩, trivial⟩)
          | idle | committed _ | done _ =>
            simp only [PMF.mem_support_pure_iff, PMF.pure_map]
            exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
    · dsimp only [realStep, realNormStep, normRealState]
      simp only [PMF.mem_support_pure_iff, PMF.pure_map]
      refine ⟨fun _ hx => ?_, ?_⟩
      · subst hx
        refine ⟨fcomValid_stepRouted 1 C rq hfc, ?_⟩
        cases p <;> try trivial
        exact fcomRecDel_stepRouted 1 C rq hp
      · have hnp := normProver_of_eq_fcomChallenge cfg κ e₀ hp
          (fun hr => fcomChallenge_stepRouted e₀ 1 C rq hr)
        simp only [Prod.map_apply, id_eq, normRealState, hnp]
  have hmap := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := realStep cfg κ C) (oracle' := realNormStep cfg κ C)
    (represent := normRealState cfg κ e₀) (invariant := invNormReal cfg)
    (fun q s hs a s' h => (hsim q s hs).1 (a, s') h) (fun q s hs => (hsim q s hs).2)
    prog ((.idle, .idle), .idle) ⟨trivial, trivial⟩
  have hfst := congrArg (PMF.map Prod.fst) hmap
  simpa [PMF.map_comp, Function.comp_def, normRealState, normProver] using hfst

end Helpers

end Cslib.Crypto.Protocols.UC.SigmaZKInternal
