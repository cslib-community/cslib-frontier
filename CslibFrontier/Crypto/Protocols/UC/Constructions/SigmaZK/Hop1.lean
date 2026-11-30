/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Steps

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Shared Commitment Invariants and Hop 1 Normalization for UC Sigma Zero-Knowledge

Internal proof machinery for `CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK.lean`:

* Invariants on the value-commitment state (`fcomValid`, `fcomRecDel`, `fcomChallenge`) preserved
  by `valComStepInput`, `valComStepBackdoor`, and `valComApplyOpen`.
* Pair-form wrappers `closeTo_runWith_oneShot_pair` and `oneShotBad_le_pair` around the one-shot
  simulation and bad-event bounds from `SigmaZK.Steps`.
* Shared Hop 1 (`Real → RealNorm`, exact `0` error): pre-commits the Sigma response using the
  committed challenge stored inside `fcomVal`, yielding `runWith_real_eq_realNorm`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.ZKProverNormState`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.RealNormState`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.realNormStep`.

## Main results

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.runWith_real_eq_realNorm`.
-/

open Cslib.Crypto.Protocols.UC
open Cslib.Probability (CloseTo)
open scoped ENNReal NNReal

namespace Cslib.Crypto.Protocols.UC.SigmaZKInternal

section Helpers

public section

/-! ### Commitment-state invariants -/

/-- Consistency invariant for `ValComState`: an open receipt is never delivered before the
commitment is opened and the commit receipt is delivered. -/
@[expose] def fcomValid {E : Type} : ValComState E → Prop
  | .idle => True
  | .active _ ph => ph.openDelivered = true → ph.opened = true ∧ ph.recDelivered = true

/-- Predicate asserting that the commitment receipt has already been delivered to the prover. -/
@[expose] def fcomRecDel {E : Type} : ValComState E → Prop
  | .idle => False
  | .active _ ph => ph.recDelivered = true

/-- Extracts the committed challenge from `ValComState`, falling back to `e₀` when idle. -/
@[expose] def fcomChallenge {E : Type} (e₀ : E) : ValComState E → E
  | .idle => e₀
  | .active e _ => e

/-- `valComStepInput` preserves `fcomValid`. -/
theorem fcomValid_valComStepInput {E : Type} (i : Fin 2) (cx : ValComInput E)
    {fc : ValComState E} (h : fcomValid fc) : fcomValid (valComStepInput i cx fc).2 := by
  cases fc with
  | idle => fin_cases i <;> cases cx <;> simp [valComStepInput, ValComState.committed, fcomValid]
  | active e ph =>
    fin_cases i <;> cases cx <;> simp only [valComStepInput, fcomValid] at h ⊢
    all_goals try exact h
    intro hop; exact ⟨rfl, (h hop).2⟩

/-- `valComStepBackdoor` preserves `fcomValid`. -/
theorem fcomValid_valComStepBackdoor {E : Type} (bq : CommitmentBackdoor)
    {fc : ValComState E} (h : fcomValid fc) : fcomValid (valComStepBackdoor bq fc).2 := by
  cases fc with
  | idle => cases bq <;> simp [valComStepBackdoor, valComApplyDeliverCommit,
      valComApplyDeliverOpen, fcomValid]
  | active e ph =>
    cases bq with
    | query => exact h
    | deliverCommit =>
      simp only [valComStepBackdoor, valComApplyDeliverCommit, fcomValid] at h ⊢
      intro hop; exact ⟨(h hop).1, trivial⟩
    | deliverOpen =>
      simp only [valComStepBackdoor, valComApplyDeliverOpen]
      by_cases hbo : (ph.opened && ph.recDelivered) = true
      · simp only [hbo, ↓reduceIte, fcomValid]
        intro _; exact Bool.and_eq_true _ _ |>.mp hbo
      · simp only [hbo, Bool.false_eq_true, ↓reduceIte]; exact h

/-- `valComApplyOpen` preserves `fcomValid`. -/
theorem fcomValid_valComApplyOpen {E : Type} {fc : ValComState E} (h : fcomValid fc) :
    fcomValid (valComApplyOpen fc) := by
  cases fc with
  | idle => trivial
  | active e ph =>
    simp only [valComApplyOpen, fcomValid] at h ⊢
    intro hop; exact ⟨trivial, (h hop).2⟩

/-- Pair-quantified wrapper around `closeTo_runWith_oneShot_of_invariant`. -/
theorem closeTo_runWith_oneShot_pair {Query : Type} {spec : Query → Type}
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
      (if spent s then 0 else ε) :=
  closeTo_runWith_oneShot_of_invariant o₁ o₂ rep inv spent ε
    (fun q s hs a s' h => hpres q s hs (a, s') h)
    (fun q s hs hsp a s' h => hmono q s hs hsp (a, s') h) hspent
    (fun q s hs hsp => by
      rcases hunspent q s hs hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨fun a s' h => h1 (a, s') h, h2⟩
      · exact Or.inr ⟨fun a s' h => h1 (a, s') h, h2⟩)
    prog s hs

/-- Pair-quantified wrapper around `oneShotBad_le`. -/
theorem oneShotBad_le_pair {Query : Type} {spec : Query → Type} {S α : Type}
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
  oneShotBad_le step good armed ε
    (fun q s hs a s' h => by
      rcases hstep q s hs with h1 | ⟨_, h2, _⟩
      · exact (h1 (a, (s', false)) h).2.1
      · exact (h2 (a, (s', false)) h rfl).1)
    (fun q s hs => by
      rcases hstep q s hs with h1 | ⟨ha, h2, h3⟩
      · exact Or.inl fun a s' b h => ⟨(h1 (a, (s', b)) h).1, (h1 (a, (s', b)) h).2.2⟩
      · exact Or.inr ⟨ha, fun a s' h => (h2 (a, (s', false)) h rfl).2, h3⟩)
    prog s false (fun _ => hs)

/-- `valComStepInput` preserves `fcomRecDel`. -/
theorem fcomRecDel_valComStepInput {E : Type} (i : Fin 2) (cx : ValComInput E)
    {fc : ValComState E} (h : fcomRecDel fc) : fcomRecDel (valComStepInput i cx fc).2 := by
  fin_cases i <;> cases cx <;> cases fc <;> simp_all [valComStepInput, fcomRecDel]

/-- `valComStepBackdoor` preserves `fcomRecDel`. -/
theorem fcomRecDel_valComStepBackdoor {E : Type} (bq : CommitmentBackdoor)
    {fc : ValComState E} (h : fcomRecDel fc) : fcomRecDel (valComStepBackdoor bq fc).2 := by
  cases fc with
  | idle => exact h.elim
  | active e ph =>
    cases bq with
    | query => exact h
    | deliverCommit => rfl
    | deliverOpen =>
      simp only [valComStepBackdoor, valComApplyDeliverOpen]
      split_ifs <;> exact h

/-- `valComApplyOpen` preserves `fcomRecDel`. -/
theorem fcomRecDel_valComApplyOpen {E : Type} {fc : ValComState E} (h : fcomRecDel fc) :
    fcomRecDel (valComApplyOpen fc) := by
  cases fc <;> simp_all [valComApplyOpen, fcomRecDel]

/-- Once the commitment receipt is delivered, `valComStepInput` leaves `fcomChallenge` unchanged.
-/
theorem fcomChallenge_valComStepInput {E : Type} (e₀ : E) (i : Fin 2) (cx : ValComInput E)
    {fc : ValComState E} (h : fcomRecDel fc) :
    fcomChallenge e₀ (valComStepInput i cx fc).2 = fcomChallenge e₀ fc := by
  fin_cases i <;> cases cx <;> cases fc <;> simp_all [valComStepInput, fcomRecDel, fcomChallenge]

/-- Once the commitment receipt is delivered, `valComStepBackdoor` leaves `fcomChallenge`
unchanged. -/
theorem fcomChallenge_valComStepBackdoor {E : Type} (e₀ : E) (bq : CommitmentBackdoor)
    {fc : ValComState E} (h : fcomRecDel fc) :
    fcomChallenge e₀ (valComStepBackdoor bq fc).2 = fcomChallenge e₀ fc := by
  cases fc with
  | idle => exact h.elim
  | active e ph =>
    cases bq with
    | query => rfl
    | deliverCommit => rfl
    | deliverOpen =>
      simp only [valComStepBackdoor, valComApplyDeliverOpen]
      split_ifs <;> rfl

/-- Once the commitment receipt is delivered, `valComApplyOpen` leaves `fcomChallenge` unchanged.
-/
theorem fcomChallenge_valComApplyOpen {E : Type} (e₀ : E) {fc : ValComState E}
    (h : fcomRecDel fc) : fcomChallenge e₀ (valComApplyOpen fc) = fcomChallenge e₀ fc := by
  cases fc <;> simp_all [valComApplyOpen, fcomRecDel, fcomChallenge]

/-- Exhaustive dichotomy for `Fin 2`. -/
theorem fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- Congruence for `PMF.map` restricted to the support of the distribution. -/
theorem pmf_map_congr_support {α β : Type} {μ : PMF α} {f g : α → β}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.map f = μ.map g := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

/-- When `fzk` has no stored statement and the simulator has no cached transcript,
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
          (.inr (.inl .ack), ((p, .committed e), (valComStepInput 1 (.commit e) fc).2))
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
          PMF.pure (.inr (.inl .ack), ((p, .opened e x t), valComApplyOpen fc))
        else (ensureProverCommitNormPMF cfg κ p fc).map fun mp =>
          if mp.1 = some (x, t) then
            (.inr (.inl .ack), ((mp.2, .opened e x t), valComApplyOpen fc))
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
  | .inr (.inr (.inr (.inl (i, cx)))) =>
    if i ∈ C then
      let res := valComStepInput i cx fc
      PMF.pure (.inr (.inr (.inl res.1)), ((p, v), res.2))
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr bq))) =>
    let res := valComStepBackdoor bq fc
    PMF.pure (.inr (.inr (.inr res.1)), ((p, v), res.2))

end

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
      simp [ensureProverCommitPMF, ensureProverCommitNormPMF, normProver, valComReceiverView]
    | active e ph =>
      rcases ph with ⟨op, recDel, openDel⟩
      cases recDel
      · have hop : openDel = false := by
          cases openDel with
          | false => rfl
          | true => exact (Bool.false_ne_true (hfc rfl).2).elim
        subst hop
        simp [ensureProverCommitPMF, ensureProverCommitNormPMF, normProver, valComReceiverView]
      · cases openDel <;>
          simp [ensureProverCommitPMF, ensureProverCommitNormPMF, normProver, valComReceiverView,
            PMF.map_comp, Function.comp_def, SigmaProtocol.transcript, hcom w x, fcomChallenge]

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
      simp only [valComReceiverView, PMF.mem_support_pure_iff] at hmem
      subst hmem; trivial
    | active e ph =>
      cases hop : ph.openDelivered <;> cases hrec : ph.recDelivered
      · simp only [valComReceiverView, hop, hrec, Bool.false_eq_true, ↓reduceIte,
          PMF.mem_support_pure_iff] at hmem
        subst hmem; trivial
      · simp only [valComReceiverView, hop, hrec, Bool.false_eq_true, ↓reduceIte,
          PMF.mem_support_map_iff] at hmem
        rcases hmem with ⟨ts, _, rfl⟩; exact hrec
      · exact (Bool.false_ne_true (hrec ▸ (hfc hop).2)).elim
      · simp only [valComReceiverView, hop, ↓reduceIte, PMF.mem_support_map_iff] at hmem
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
      simp [ensureProverRespVal, ensureProverRespNormVal, normProver, valComReceiverView]
    | active e ph =>
      cases hop : ph.openDelivered
      · cases hrec : ph.recDelivered <;>
          simp [ensureProverRespVal, ensureProverRespNormVal, normProver, valComReceiverView,
            hop, hrec]
      · simp [ensureProverRespVal, ensureProverRespNormVal, normProver, valComReceiverView,
          hop, fcomChallenge]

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
    rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | (oq | (⟨i, cx⟩ | bq)))
    · dsimp only [realStep, realNormStep, normRealState]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte, PMF.mem_support_pure_iff, pmf_map_pure]
        exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
      · by_cases hi0 : i = 0
        · subst hi0
          simp only [hi, ↓reduceIte]
          cases inp <;> cases p <;> dsimp only
          all_goals try exact ⟨fun _ hx => by
            rw [PMF.mem_support_pure_iff] at hx; subst hx; exact ⟨hfc, hp⟩,
            by simp [normRealState, normProver]⟩
          · rename_i x w; by_cases hR : cfg.rel w x
            · simp only [hR, ↓reduceIte, PMF.mem_support_pure_iff, pmf_map_pure, normProver,
                invNormReal]
              exact ⟨fun _ hx => by subst hx; exact ⟨hfc, trivial⟩, rfl⟩
            · simp only [hR, ↓reduceIte, PMF.mem_support_pure_iff, pmf_map_pure, normProver,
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
    · simp only [realStep, realNormStep, normRealState, PMF.mem_support_pure_iff, pmf_map_pure]
      exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
    · cases oq with
      | initChallenge =>
        dsimp only [realStep, realNormStep, normRealState]
        by_cases h1 : (1 : Fin 2) ∈ C
        · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, pmf_map_pure]
          exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
        · simp only [h1, ↓reduceIte]
          cases v
          · refine ⟨fun x hx => ?_, ?_⟩
            · rw [PMF.mem_support_map_iff] at hx
              rcases hx with ⟨e, _, rfl⟩
              refine ⟨fcomValid_valComStepInput 1 (.commit e) hfc, ?_⟩
              cases p <;> try trivial
              exact fcomRecDel_valComStepInput 1 (.commit e) hp
            · simp only [PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
              congr 1; funext e
              have hnp := normProver_of_eq_fcomChallenge cfg κ e₀ hp
                (fun hr => fcomChallenge_valComStepInput e₀ 1 (.commit e) hr)
              simp only [normRealState, hnp]
          all_goals exact ⟨fun _ hx => by
            rw [PMF.mem_support_pure_iff] at hx; subst hx; exact ⟨hfc, hp⟩,
            by simp [normRealState]⟩
      | readCommit =>
        dsimp only [realStep, realNormStep, normRealState]
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [h0, ↓reduceIte, PMF.mem_support_pure_iff, pmf_map_pure]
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
        · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, pmf_map_pure]
          exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
        · simp only [h1, ↓reduceIte]
          cases v with
          | committed e =>
            by_cases h0 : (0 : Fin 2) ∈ C
            · simp only [h0, ↓reduceIte, PMF.mem_support_pure_iff, pmf_map_pure]
              refine ⟨fun _ hx => ?_, ?_⟩
              · subst hx
                refine ⟨fcomValid_valComApplyOpen hfc, ?_⟩
                cases p <;> try trivial
                exact fcomRecDel_valComApplyOpen hp
              · have hnp := normProver_of_eq_fcomChallenge cfg κ e₀ hp
                  (fun hr => fcomChallenge_valComApplyOpen e₀ hr)
                simp only [Prod.map_apply, id_eq, normRealState, hnp]
            · simp only [h0, ↓reduceIte]
              refine ⟨fun y hy => ?_, ?_⟩
              · rw [PMF.mem_support_map_iff] at hy
                rcases hy with ⟨mp, hmp, rfl⟩
                have hmp' := ensureProverCommitPMF_support_inv cfg κ hfc hp hmp
                split_ifs
                · refine ⟨fcomValid_valComApplyOpen hfc, ?_⟩
                  cases hmp2 : mp.2 <;> simp_all [fcomRecDel_valComApplyOpen]
                · exact ⟨hfc, hmp'⟩
              · rw [← ensureProverCommitPMF_norm cfg κ e₀ hcom p hfc]
                rw [PMF.map_comp, PMF.map_comp]
                apply pmf_map_congr_support
                intro ⟨mo, p'⟩ hmp
                have hmp' := ensureProverCommitPMF_support_inv cfg κ hfc hp hmp
                have hnp := normProver_of_eq_fcomChallenge cfg κ e₀ hmp'
                  (fun hr => fcomChallenge_valComApplyOpen e₀ hr)
                dsimp only [Function.comp_def, Prod.map_apply, id_eq]
                split_ifs <;> simp [normRealState, hnp]
          | idle | opened _ _ _ | done _ =>
            simp only [PMF.mem_support_pure_iff, pmf_map_pure]
            exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
      | readResp =>
        dsimp only [realStep, realNormStep, normRealState]
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [h0, ↓reduceIte, PMF.mem_support_pure_iff, pmf_map_pure]
          exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
        · simp only [h0, ↓reduceIte, PMF.mem_support_pure_iff, pmf_map_pure]
          refine ⟨fun _ hx => ?_, ?_⟩
          · subst hx
            refine ⟨hfc, ?_⟩
            cases p with
            | idle | ready _ _ | sentResp _ _ _ => trivial
            | sentCommit _ _ _ _ =>
              simp only [ensureProverRespVal]
              cases valComReceiverView fc <;> try exact hp
              rename_i rv; cases rv <;> [exact hp; trivial]
          · have hnr := ensureProverRespVal_norm cfg κ e₀ (p := p) (fc := fc)
            have h1 : (ensureProverRespVal cfg κ p fc).1 =
                (ensureProverRespNormVal (normProver cfg κ e₀ fc p) fc).1 := by
              simpa using congrArg Prod.fst hnr
            have h2 : normProver cfg κ e₀ fc (ensureProverRespVal cfg κ p fc).2 =
                (ensureProverRespNormVal (normProver cfg κ e₀ fc p) fc).2 := by
              simpa using congrArg Prod.snd hnr
            simp only [Prod.map_apply, id_eq, normRealState, h1, h2]
      | deliverResp z =>
        dsimp only [realStep, realNormStep, normRealState]
        by_cases h1 : (1 : Fin 2) ∈ C
        · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, pmf_map_pure]
          exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
        · simp only [h1, ↓reduceIte]
          cases v with
          | opened e x t =>
            by_cases h0 : (0 : Fin 2) ∈ C
            · simp only [h0, ↓reduceIte, PMF.mem_support_pure_iff, pmf_map_pure]
              exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
            · simp only [h0, ↓reduceIte]
              have hnr := ensureProverRespVal_norm cfg κ e₀ (p := p) (fc := fc)
              have h1' : (ensureProverRespVal cfg κ p fc).1 =
                  (ensureProverRespNormVal (normProver cfg κ e₀ fc p) fc).1 := by
                simpa using congrArg Prod.fst hnr
              have h2' : normProver cfg κ e₀ fc (ensureProverRespVal cfg κ p fc).2 =
                  (ensureProverRespNormVal (normProver cfg κ e₀ fc p) fc).2 := by
                simpa using congrArg Prod.snd hnr
              have hinvResp : match (ensureProverRespVal cfg κ p fc).2 with
                  | .sentCommit _ _ _ _ => fcomRecDel fc | _ => True := by
                cases p with
                | idle | ready _ _ | sentResp _ _ _ => trivial
                | sentCommit _ _ _ _ =>
                  simp only [ensureProverRespVal]
                  cases valComReceiverView fc <;> try exact hp
                  rename_i rv; cases rv <;> [exact hp; trivial]
              by_cases hz : (ensureProverRespVal cfg κ p fc).1 = some z
              · simp only [hz, ← h1', ↓reduceIte, PMF.mem_support_pure_iff, pmf_map_pure,
                  Prod.map_apply, id_eq, normRealState, h2']
                exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hinvResp⟩, trivial⟩
              · simp only [hz, ← h1', ↓reduceIte, PMF.mem_support_pure_iff, pmf_map_pure,
                  Prod.map_apply, id_eq, normRealState, h2']
                exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hinvResp⟩, trivial⟩
          | idle | committed _ | done _ =>
            simp only [PMF.mem_support_pure_iff, pmf_map_pure]
            exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
    · dsimp only [realStep, realNormStep, normRealState]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte, PMF.mem_support_pure_iff, pmf_map_pure]
        refine ⟨fun _ hx => ?_, ?_⟩
        · subst hx
          refine ⟨fcomValid_valComStepInput i cx hfc, ?_⟩
          cases p <;> try trivial
          exact fcomRecDel_valComStepInput i cx hp
        · have hnp := normProver_of_eq_fcomChallenge cfg κ e₀ hp
            (fun hr => fcomChallenge_valComStepInput e₀ i cx hr)
          simp only [Prod.map_apply, id_eq, normRealState, hnp]
      · simp only [hi, ↓reduceIte, PMF.mem_support_pure_iff, pmf_map_pure]
        exact ⟨fun _ hx => by subst hx; exact ⟨hfc, hp⟩, rfl⟩
    · dsimp only [realStep, realNormStep, normRealState]
      simp only [PMF.mem_support_pure_iff, pmf_map_pure]
      refine ⟨fun _ hx => ?_, ?_⟩
      · subst hx
        refine ⟨fcomValid_valComStepBackdoor bq hfc, ?_⟩
        cases p <;> try trivial
        exact fcomRecDel_valComStepBackdoor bq hp
      · have hnp := normProver_of_eq_fcomChallenge cfg κ e₀ hp
          (fun hr => fcomChallenge_valComStepBackdoor e₀ bq hr)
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
