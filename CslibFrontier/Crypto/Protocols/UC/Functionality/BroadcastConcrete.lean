/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Zero-Error Security and Sharpness for Ideal Broadcast (`fbc`)

Original library infrastructure (no cited theorem) lifting the agreement (`fbc_agreement`) and
honest-sender validity (`fbc_validity_of_init`) guarantees of the ideal `n`-party single-sender
broadcast functionality `fbc` (`CslibFrontier/Crypto/Protocols/UC/Functionality/Broadcast.lean`)
to resource-indexed concrete `Game.SuccWithin` bounds with error `0`, together with explicit
query-bounded sharpness attacks refuting agreement and validity against broken variants.
(This module concerns the ideal functionality `fbc` and is disjoint from
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/Concrete.lean`.)

## Scope and model conventions

* **Call-bounded pull-port UC model (`#6043`, `#11047`):** All statements operate in the
  static-corruption, fixed-`n`-party, pull-based UC execution model of
  `CslibFrontier/Crypto/Protocols/UC/Execution.lean`, using `UCTest` and `execMachine`. Local
  computation is unbounded; `OracleComp.IsQueryBounded` (used by `ucWithinCalls`) charges `1` per
  external query and per private coin flip.
* **Unconditional `0`-error concrete guarantees:** `exec_fbcAudit_strict_eq_fbc` proves
  that `.strict` mode executes identically to `fbc` for all adversaries `A`, corruption sets `C`,
  environments `Z`, `κ`, and `z`. `fbc_agreement_succWithin` and `fbc_validity_succWithin`
  quantify over arbitrary adversary `A : ExecAdversary`, arbitrary corruption set
  `test.corrupted : Finset (Fin n)`, arbitrary `{Resource : Type*}`, and arbitrary resource
  predicate `Within`, with no `qA`/`hA` call budget and no `ucWithinCalls` restriction. Validity
  is checked whenever `!bc.senderCorrupt` (i.e., `sender ∉ test.corrupted`).
* **Ghost-instrumented functionality (`fbcAudit`):** `fbcAudit mode n sender` wraps
  `BroadcastState` transitions verbatim in `.strict` mode while recording two ghost flags
  (`equivocated` and `validityBroken`) across all `.poll` deliveries. Variant `.equivocating`
  lets `BroadcastBackQ.corruptBroadcast` overwrite `outcome` anytime; variant `.tampering` lets
  `BroadcastBackQ.corruptBroadcast` pre-empt or substitute `outcome` even when `!senderCorrupt`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.BroadcastAuditMode`: `.strict` (faithful `fbc`), `.equivocating`,
  and `.tampering` variants for `fbcAudit`.
* `Cslib.Crypto.Protocols.UC.BroadcastAuditState`,
  `Cslib.Crypto.Protocols.UC.BroadcastAuditState.onInput`,
  `Cslib.Crypto.Protocols.UC.BroadcastAuditState.onBackdoor`, `Cslib.Crypto.Protocols.UC.fbcAudit`:
  ghost-instrumented broadcast ideal functionality.
* `Cslib.Crypto.Protocols.UC.execAuditState`,
  `Cslib.Crypto.Protocols.UC.broadcastAgreementGame`,
  `Cslib.Crypto.Protocols.UC.broadcastValidityGame`: concrete UC agreement and validity `Game`s
  over arbitrary `ExecAdversary` and `UCTest`.
* `Cslib.Crypto.Protocols.UC.equivAttack`, `Cslib.Crypto.Protocols.UC.tamperAttack`: explicit
  query-bounded sharpness environments against `.equivocating` and `.tampering`.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fbcAudit_strict_eq_fbc`: exact execution equality between
  `fbcAudit .strict` and `fbc` for all adversaries `A`, corruption sets `C`, environments `Z`,
  `κ`, and `z`.
* `Cslib.Crypto.Protocols.UC.broadcastAgreementGame_strict_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fbc_agreement_succWithin`: unconditional `0`-error agreement of `fbc`
  for all adversaries `A`, corruption sets `C`, `{Resource}`, and `{Within}`.
* `Cslib.Crypto.Protocols.UC.broadcastValidityGame_strict_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fbc_validity_succWithin`: unconditional `0`-error honest-sender
  validity of `fbc` for all adversaries `A`, corruption sets `C`, `{Resource}`, and `{Within}`.
* `Cslib.Crypto.Protocols.UC.equivAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_broadcastAgreementGame_equivocating_equivAttack`:
  `6`-call agreement attack achieving probability `1` against `.equivocating` (composing directly
  with `Game.SuccWithin.not_of_lt`).
* `Cslib.Crypto.Protocols.UC.tamperAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_broadcastValidityGame_tampering_tamperAttack`:
  `4`-call validity attack achieving probability `1` against `.tampering` (composing directly with
  `Game.SuccWithin.not_of_lt`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  §1–§2 (pp. 656–659), single-sender broadcast agreement and validity.
* [L. Lamport, R. Shostak, M. Pease, *The Byzantine Generals Problem*][LamportShostakPease1982]:
  agreement and validity for single-sender broadcast.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Ghost-instrumented broadcast functionality and games -/

/-- Instrumentation mode for `fbcAudit`: `.strict` runs `fbc` verbatim, `.equivocating` lets
`corruptBroadcast` overwrite `outcome`, and `.tampering` lets `corruptBroadcast` latch `outcome`
even when `sender` is honest. -/
inductive BroadcastAuditMode : Type
  | strict
  | equivocating
  | tampering
  deriving DecidableEq, Repr

/-- `BroadcastState n M` extended with ghost monitors tracking agreement (`equivocated`) and
honest-sender validity (`validityBroken`) across party `.poll` deliveries. -/
structure BroadcastAuditState (n : ℕ) (M : Type) : Type where
  /-- Underlying state of `fbc n sender M`. -/
  bc : BroadcastState n M
  /-- First output returned on any party `.poll` query (`none` until first delivery). -/
  firstDelivered : Option (BroadcastOutput M) := none
  /-- Raised iff two party `.poll` replies disagree. -/
  equivocated : Bool := false
  /-- Raised iff, when `!bc.senderCorrupt`, a party `.poll` reply `.delivered v` mismatches
  `bc.submitted`. -/
  validityBroken : Bool := false
  deriving DecidableEq

/-- Party-port transition of `fbcAudit`, forwarding `(sender, i, x)` to `BroadcastState.onInput`
and updating ghost flags when `.poll` returns `some (.delivered v)`. -/
@[expose] def BroadcastAuditState.onInput {n : ℕ} {M : Type} [DecidableEq M]
    (sender i : Fin n) (x : BroadcastInput M) (s : BroadcastAuditState n M) :
    Option (BroadcastOutput M) × BroadcastAuditState n M :=
  let (out, bc') := s.bc.onInput sender i x
  match out with
  | none => (none, { s with bc := bc' })
  | some o =>
    let equiv' := s.equivocated ||
      match s.firstDelivered with
      | some o₀ => decide (o₀ ≠ o)
      | none => false
    let badValid' := s.validityBroken ||
      (!bc'.senderCorrupt &&
        match o with
        | .delivered v => decide (v ≠ bc'.submitted))
    (some o,
      { bc := bc'
        firstDelivered := s.firstDelivered.or (some o)
        equivocated := equiv'
        validityBroken := badValid' })

/-- Backdoor transition of `fbcAudit`: in `.strict` mode runs `BroadcastState.onBackdoor`;
`.equivocating` overwrites `outcome`; `.tampering` latches `outcome` even if `!senderCorrupt`. -/
@[expose] def BroadcastAuditState.onBackdoor {n : ℕ} {M : Type}
    (mode : BroadcastAuditMode) (q : BroadcastBackQ n M) (s : BroadcastAuditState n M) :
    BroadcastBackR n M × BroadcastAuditState n M :=
  match mode, q with
  | .equivocating, .corruptBroadcast m => (.ack, { s with bc := { s.bc with outcome := some m } })
  | .tampering, .corruptBroadcast m =>
    if s.bc.outcome.isNone then (.ack, { s with bc := { s.bc with outcome := some m } })
    else (.ack, s)
  | _, q =>
    let (r, bc') := s.bc.onBackdoor q
    (r, { s with bc := bc' })

/-- Ghost-instrumented `fbc` functionality sharing `(BroadcastInput, BroadcastOutput,
BroadcastBackQ, BroadcastBackR)` with `fbc`. At `mode = .strict`, all replies and `bc`
transitions match `fbc`. -/
@[expose] def fbcAudit {M : Type} [DecidableEq M]
    (mode : BroadcastAuditMode) (n : ℕ) (sender : Fin n) :
    IdealFunctionality n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) where
  State := BroadcastAuditState n M
  init _ C := pure { bc := { senderCorrupt := decide (sender ∈ C) } }
  onInput i x s := pure (s.onInput sender i x)
  onBackdoor q s := pure (s.onBackdoor mode q)

/-- **Faithfulness of `fbcAudit .strict` to `fbc`:** executing `fbcAudit` in `.strict` mode
produces the exact same distribution as executing `fbc` directly for all adversaries `A`,
corruption sets `C`, environments `Z`, security parameters `κ`, and auxiliary inputs `z`. -/
theorem exec_fbcAudit_strict_eq_fbc {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (Z : Environment n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    exec (fbcAudit (M := M) .strict n sender).toProtocol A C Z κ z =
      exec (fbc n sender M).toProtocol A C Z κ z := by
  rw [exec_eq_exec_dummy (fbcAudit (M := M) .strict n sender).toProtocol,
    exec_eq_exec_dummy (fbc n sender M).toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, IdealFunctionality.toProtocol, fbcAudit, fbc,
    corruptRouter, ProbOracleComp.sample_pure, pure_bind]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  refine Machine.runFrom_intertwine
    (corruptRouter C ((fbcAudit (M := M) .strict n sender).toProtocol κ C))
    (corruptRouter C ((fbc n sender M).toProtocol κ C))
    (fun _ => True) (fun s₀ s₁ => s₀.bc = s₁) (absorbAdversary C A Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (p := Sum.elim (fun _ => True) (fun _ => True))
      (fun q => by cases q <;> trivial) _)
    _ _ rfl _ _ (fun a _ _ _ => rfl) fun q s₀ s₁ _ _ _ hrel hcont => ?_
  subst hrel
  have hStep : ∀ q (s : BroadcastAuditState n M),
      (((fbc n sender M).toProtocol κ C).handle q).run s.bc =
        Prod.map _root_.id BroadcastAuditState.bc <$>
          (((fbcAudit (M := M) .strict n sender).toProtocol κ C).handle q).run s := by
    intro q s
    rcases q with ⟨i, x⟩ | bq
    · change ProbOracleComp.sample (pure (s.bc.onInput sender i x)) =
        Prod.map _root_.id BroadcastAuditState.bc <$>
          ProbOracleComp.sample (pure (s.onInput sender i x))
      rw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, map_pure]
      dsimp only [BroadcastAuditState.onInput, Prod.map]
      congr 1
      exact Prod.ext
        (by cases (s.bc.onInput sender i x).1 <;> simp)
        (by cases (s.bc.onInput sender i x).1 <;> rfl)
    · rfl
  erw [handle_corruptRouter_map_state C ((fbc n sender M).toProtocol κ C)
      ((fbcAudit (M := M) .strict n sender).toProtocol κ C) BroadcastAuditState.bc
      hStep q s₀, bind_map_left]
  exact bind_congr fun ⟨r, s'⟩ => hcont r s' s'.bc rfl

/-- Distribution of final `BroadcastAuditState` after running `test.env` against `fbcAudit` and
adversary `A` under corruption set `test.corrupted`. -/
@[expose] noncomputable def execAuditState {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (mode : BroadcastAuditMode) (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) :
    ProbComp (BroadcastAuditState n M) :=
  Machine.closeProgram
    (ProbOracleComp.sample
        (execMachine (fbcAudit (M := M) mode n sender).toProtocol A κ test.corrupted).init >>=
      fun st =>
        (fun (_, (_, st')) => st') <$>
          (execMachine (fbcAudit (M := M) mode n sender).toProtocol A κ test.corrupted).runFrom
            (test.env κ test.aux) st)

/-- Concrete UC agreement-violation game: outputs `true` iff two party `.poll` replies along the
execution disagree. -/
@[expose] noncomputable def broadcastAgreementGame {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (mode : BroadcastAuditMode) (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) : Game :=
  (execAuditState mode sender A test κ).eval.map BroadcastAuditState.equivocated

/-- Concrete UC honest-sender validity-violation game: outputs `true` iff, with `sender ∉ C`,
some party `.poll` reply mismatches the honest sender's `submitted` value (or occurs before any
submission). -/
@[expose] noncomputable def broadcastValidityGame {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (mode : BroadcastAuditMode) (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) : Game :=
  (execAuditState mode sender A test κ).eval.map BroadcastAuditState.validityBroken

/-! ### Unconditional `0`-error agreement and validity for `.strict` (`fbc`) -/

private structure BroadcastAuditInv {n : ℕ} {M : Type} (s : BroadcastAuditState n M) : Prop where
  equivocated_false : s.equivocated = false
  validityBroken_false : s.validityBroken = false
  firstDelivered_eq : ∀ o, s.firstDelivered = some o →
    ∃ v, o = .delivered v ∧ s.bc.outcome = some v
  honest_outcome : s.bc.senderCorrupt = false → ∀ v, s.bc.outcome = some v →
    ∃ m, s.bc.submitted = some m ∧ v = some m

private theorem broadcastAuditInv_onInput {n : ℕ} {M : Type} [DecidableEq M]
    (sender i : Fin n) (x : BroadcastInput M) {s : BroadcastAuditState n M}
    (hs : BroadcastAuditInv s) :
    BroadcastAuditInv (s.onInput sender i x).2 := by
  cases x with
  | broadcast m =>
    dsimp only [BroadcastAuditState.onInput, BroadcastState.onInput]
    split_ifs with h
    · refine ⟨hs.equivocated_false, hs.validityBroken_false, fun o ho => ?_, fun hhon v hv => ?_⟩
      · obtain ⟨v, rfl, hout⟩ := hs.firstDelivered_eq o ho
        simp_all
      · have : s.bc.outcome = none := by simpa [Option.isNone_iff_eq_none] using h.2.2
        simp_all
    · exact hs
  | poll =>
    dsimp only [BroadcastAuditState.onInput, BroadcastState.onInput]
    split_ifs with hmem
    · cases hout : s.bc.outcome with
      | none => simpa [hout] using hs
      | some v =>
        simp only [Option.map_some]
        refine ⟨?_, ?_, ?_, fun hhon w hw => hs.honest_outcome hhon w (hout ▸ hw)⟩
        · cases hf : s.firstDelivered with
          | none => simp [hs.equivocated_false]
          | some o₀ =>
            obtain ⟨v₀, rfl, hfv⟩ := hs.firstDelivered_eq o₀ hf
            simp [hs.equivocated_false, Option.some.inj (hfv.symm.trans hout)]
        · cases hcorr : s.bc.senderCorrupt with
          | true => simp [hs.validityBroken_false]
          | false =>
            obtain ⟨m, hsub, rfl⟩ := hs.honest_outcome hcorr v hout
            simp [hs.validityBroken_false, hsub]
        · intro o ho
          cases hf : s.firstDelivered <;> rw [hf] at ho <;> cases ho
          · exact ⟨v, rfl, hout⟩
          · obtain ⟨v₀, rfl, hfv⟩ := hs.firstDelivered_eq _ hf
            exact ⟨v₀, rfl, hout ▸ hfv⟩
    · exact hs

private theorem broadcastAuditInv_onBackdoor {n : ℕ} {M : Type}
    (q : BroadcastBackQ n M) {s : BroadcastAuditState n M} (hs : BroadcastAuditInv s) :
    BroadcastAuditInv (s.onBackdoor .strict q).2 := by
  cases q with
  | poll => exact hs
  | finalize =>
    dsimp only [BroadcastAuditState.onBackdoor, BroadcastState.onBackdoor]
    cases hsub : s.bc.submitted with
    | none => exact hs
    | some m =>
      split_ifs with h
      · have hnone : s.bc.outcome = none := by simpa [Option.isNone_iff_eq_none] using h.2
        refine ⟨hs.equivocated_false, hs.validityBroken_false, fun o ho => ?_, fun _ v hv => ?_⟩
        · obtain ⟨v, rfl, hout⟩ := hs.firstDelivered_eq o ho
          simp_all
        · simp only [Option.some.injEq] at hv
          exact ⟨m, by simp, hv.symm⟩
      · exact hs
  | corruptBroadcast m =>
    dsimp only [BroadcastAuditState.onBackdoor, BroadcastState.onBackdoor]
    split_ifs with h
    · have hnone : s.bc.outcome = none := by simpa [Option.isNone_iff_eq_none] using h.2
      refine ⟨hs.equivocated_false, hs.validityBroken_false, fun o ho => ?_,
        fun hhon => by dsimp only at hhon; simp [hhon] at h⟩
      obtain ⟨v, rfl, hout⟩ := hs.firstDelivered_eq o ho
      simp_all
    · exact hs
  | deliver i =>
    dsimp only [BroadcastAuditState.onBackdoor, BroadcastState.onBackdoor]
    split_ifs <;> exact ⟨hs.equivocated_false, hs.validityBroken_false,
      hs.firstDelivered_eq, hs.honest_outcome⟩

private theorem broadcastAuditInv_of_mem_support_execAuditState {n : ℕ} {M AdvQ AdvR : Type}
    [DecidableEq M] (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ)
    {s : BroadcastAuditState n M} (hs : s ∈ (execAuditState .strict sender A test κ).eval.support) :
    BroadcastAuditInv s := by
  let P := (fbcAudit (M := M) .strict n sender).toProtocol
  change s ∈ (Machine.closeEval _).support at hs
  rw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hs
  rcases hs with ⟨st₀, hst₀, hs⟩
  rw [Machine.closeEval_sample] at hst₀
  erw [Machine.closeEval_map, PMF.mem_support_map_iff] at hs
  rcases hs with ⟨⟨a, st₁⟩, hrun, rfl⟩
  have hinit : st₀.2 ∈ (P κ test.corrupted).init.eval.support :=
    (mem_support_execMachine_init hst₀).2
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hinit
  refine execMachine_invariant_of_mem_support_runFrom P A κ test.corrupted
    (fun a b => BroadcastAuditInv a → BroadcastAuditInv b) (fun _ h => h)
    (fun hab hbc h => hbc (hab h)) (fun q s' r hr hinv => ?_)
    (test.env κ test.aux) st₀ hrun (hinit ▸ ⟨rfl, rfl, by simp, by simp⟩)
  rcases q with ⟨i, x⟩ | bq <;>
    change r ∈ (Machine.closeEval (ProbOracleComp.sample (pure _))).support at hr <;>
    erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr <;>
    subst hr
  · exact broadcastAuditInv_onInput sender i x hinv
  · exact broadcastAuditInv_onBackdoor bq hinv

/-- **Exact `0`-error agreement distribution for `fbc`:** for all adversaries `A` and all tests
`test` (arbitrary corruption sets, environments, and auxiliary inputs), `broadcastAgreementGame`
against `.strict` returns `false` almost surely. -/
theorem broadcastAgreementGame_strict_eq_pure_false {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) :
    broadcastAgreementGame .strict sender A test κ = PMF.pure false :=
  PMF.map_eq_pure_iff.2 fun _ hs =>
    (broadcastAuditInv_of_mem_support_execAuditState sender A test κ hs).equivocated_false

/-- **Unconditional `0`-error concrete UC agreement of `fbc`:** `broadcastAgreementGame .strict`
satisfies `Game.SuccWithin` with error `0` for every adversary `A`, every `{Resource}`, and every
resource predicate `Within` on `UCTest` (covering all `C : Finset (Fin n)`). -/
theorem fbc_agreement_succWithin {n : ℕ} {M AdvQ AdvR : Type} {Resource : Type*} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR → Prop) :
    Game.SuccWithin (broadcastAgreementGame .strict sender A) Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    simp [broadcastAgreementGame_strict_eq_pure_false, Game.succProbability]

/-- **Exact `0`-error validity distribution for `fbc`:** for all adversaries `A` and all tests
`test`, `broadcastValidityGame` against `.strict` returns `false` almost surely. -/
theorem broadcastValidityGame_strict_eq_pure_false {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) :
    broadcastValidityGame .strict sender A test κ = PMF.pure false :=
  PMF.map_eq_pure_iff.2 fun _ hs =>
    (broadcastAuditInv_of_mem_support_execAuditState sender A test κ hs).validityBroken_false

/-- **Unconditional `0`-error concrete UC validity of `fbc`:** `broadcastValidityGame .strict`
satisfies `Game.SuccWithin` with error `0` for every adversary `A`, every `{Resource}`, and every
resource predicate `Within` on `UCTest`. -/
theorem fbc_validity_succWithin {n : ℕ} {M AdvQ AdvR : Type} {Resource : Type*} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR → Prop) :
    Game.SuccWithin (broadcastValidityGame .strict sender A) Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    simp [broadcastValidityGame_strict_eq_pure_false, Game.succProbability]

/-! ### Sharpness attacks against equivocating and tampering variants -/

private theorem closeEval_execMachine_dummy_inl {n : ℕ} {M : Type} [DecidableEq M]
    (mode : BroadcastAuditMode) (sender : Fin n) (κ : ℕ) {i : Fin n} (hi : i ∉ (∅ : Finset (Fin n)))
    (x : BroadcastInput M) (s : BroadcastAuditState n M) :
    Machine.closeEval
        (((execMachine (fbcAudit (M := M) mode n sender).toProtocol
          (dummyAdversary n _ _) κ ∅).handle (.inl (i, x))).run (PUnit.unit, s)) =
      PMF.pure ((s.onInput sender i x).1, (PUnit.unit, (s.onInput sender i x).2)) := by
  erw [execMachine_handle_inl_of_notMem _ _ κ ∅ hi x]
  dsimp only [IdealFunctionality.toProtocol, fbcAudit, StateT.run]
  simp only [Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_pure, PMF.map,
    PMF.pure_bind]
  rfl

private theorem closeEval_execMachine_dummy_inr {n : ℕ} {M : Type} [DecidableEq M]
    (mode : BroadcastAuditMode) (sender : Fin n) (κ : ℕ)
    (q : BroadcastBackQ n M) (s : BroadcastAuditState n M) :
    Machine.closeEval
        (((execMachine (fbcAudit (M := M) mode n sender).toProtocol
          (dummyAdversary n _ _) κ ∅).handle (.inr (.inr q))).run (PUnit.unit, s)) =
      PMF.pure (Sum.inr (s.onBackdoor mode q).1, (PUnit.unit, (s.onBackdoor mode q).2)) := by
  erw [execMachine_handle_inr]
  dsimp only [dummyAdversary, Machine.id, liftNet]
  erw [StateT.run_lift, bind_pure_comp, Machine.liftRightProgram_map,
    Machine.liftRightProgram_query, Machine.runFrom_map, Machine.runFrom_query,
    corruptRouter_handle_inr_inr, StateT.run_map, Machine.closeEval_map, Machine.closeEval_map]
  dsimp only [IdealFunctionality.toProtocol, fbcAudit, StateT.run]
  erw [Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_pure]
  dsimp only [PMF.map]
  erw [PMF.pure_bind, PMF.pure_bind, PMF.pure_bind]
  rfl

private theorem eval_execAuditState_dummy_empty {n : ℕ} {M : Type} [DecidableEq M]
    (mode : BroadcastAuditMode) (sender : Fin n) (κ : ℕ)
    (env : Environment n (BroadcastInput M) (BroadcastOutput M)
      (RoutedNetQ n (BroadcastInput M) (BroadcastBackQ n M))
      (RoutedNetR (BroadcastOutput M) (BroadcastBackR n M))) (z : List Bool) :
    (execAuditState mode sender (dummyAdversary n _ _) ⟨∅, env, z⟩ κ).eval =
      (Machine.closeEval
        ((execMachine (fbcAudit (M := M) mode n sender).toProtocol
          (dummyAdversary n _ _) κ ∅).runFrom (env κ z)
          (PUnit.unit, { bc := { senderCorrupt := false } }))).map (fun (_, (_, st')) => st') := by
  have hinit : Machine.closeEval
      (ProbOracleComp.sample
        (execMachine (fbcAudit (M := M) mode n sender).toProtocol
          (dummyAdversary n _ _) κ ∅).init) =
      PMF.pure (PUnit.unit, ({ bc := { senderCorrupt := false } } : BroadcastAuditState n M)) := by
    simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, dummyAdversary,
      Machine.id, corruptRouter, IdealFunctionality.toProtocol, fbcAudit]
  dsimp only [execAuditState]
  change Machine.closeEval _ = _
  erw [Machine.closeEval_bind, hinit, PMF.pure_bind, Machine.closeEval_map]
  rfl

/-- `6`-query UC attack environment breaking agreement against `fbcAudit .equivocating`:
latches `some false`, delivers and polls at party `0`, overwrites `outcome` to `some true`,
and delivers and polls at party `1`. -/
def equivAttack :
    Environment 2 (BroadcastInput Bool) (BroadcastOutput Bool)
      (RoutedNetQ 2 (BroadcastInput Bool) (BroadcastBackQ 2 Bool))
      (RoutedNetR (BroadcastOutput Bool) (BroadcastBackR 2 Bool)) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.corruptBroadcast (some false)))
    let _ ← queryAdv (.inr (.deliver 0))
    let _ ← queryParty 0 .poll
    let _ ← queryAdv (.inr (.corruptBroadcast (some true)))
    let _ ← queryAdv (.inr (.deliver 1))
    let _ ← queryParty 1 .poll
    pure true

/-- `equivAttack` makes at most `6` calls (each step is a single external oracle query). -/
theorem equivAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (equivAttack κ z) 6 :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => .pure _ 0

/-- **Sharpness of agreement:** against the equivocating variant `.equivocating`, `equivAttack`
breaks agreement with exact probability `1` for every `κ` and auxiliary input `z`. -/
theorem succProbability_broadcastAgreementGame_equivocating_equivAttack (κ : ℕ)
    (z : List Bool) :
    Game.succProbability
      (broadcastAgreementGame .equivocating 0 (dummyAdversary 2 _ _)
        ⟨∅, equivAttack, z⟩ κ) = 1 := by
  have hgame : broadcastAgreementGame .equivocating 0 (dummyAdversary 2 _ _)
      ⟨∅, equivAttack, z⟩ κ = PMF.pure true := by
    dsimp only [broadcastAgreementGame, equivAttack]
    rw [eval_execAuditState_dummy_empty]
    erw [Machine.closeEval_runFrom_query_pure _ _ _ _ _ _
        (closeEval_execMachine_dummy_inr _ _ _ _ _),
      Machine.closeEval_runFrom_query_pure _ _ _ _ _ _
        (closeEval_execMachine_dummy_inr _ _ _ _ _),
      Machine.closeEval_runFrom_query_pure _ _ _ _ _ _
        (closeEval_execMachine_dummy_inl _ _ κ (Finset.notMem_empty 0) _ _),
      Machine.closeEval_runFrom_query_pure _ _ _ _ _ _
        (closeEval_execMachine_dummy_inr _ _ _ _ _),
      Machine.closeEval_runFrom_query_pure _ _ _ _ _ _
        (closeEval_execMachine_dummy_inr _ _ _ _ _),
      Machine.closeEval_runFrom_query_pure _ _ _ _ _ _
        (closeEval_execMachine_dummy_inl _ _ κ (Finset.notMem_empty 1) _ _),
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp [BroadcastAuditState.onBackdoor, BroadcastAuditState.onInput,
      BroadcastState.onBackdoor, BroadcastState.onInput]
  simp [hgame, Game.succProbability]

/-- `4`-query UC attack environment breaking honest-sender validity against `fbcAudit .tampering`:
honest sender `0` broadcasts `false`, the backdoor substitutes `some true` via `corruptBroadcast`,
and receiver `1` delivers and polls `.delivered (some true)`. -/
def tamperAttack :
    Environment 2 (BroadcastInput Bool) (BroadcastOutput Bool)
      (RoutedNetQ 2 (BroadcastInput Bool) (BroadcastBackQ 2 Bool))
      (RoutedNetR (BroadcastOutput Bool) (BroadcastBackR 2 Bool)) :=
  fun _ _ => do
    let _ ← queryParty 0 (.broadcast false)
    let _ ← queryAdv (.inr (.corruptBroadcast (some true)))
    let _ ← queryAdv (.inr (.deliver 1))
    let _ ← queryParty 1 .poll
    pure true

/-- `tamperAttack` makes at most `4` calls (each step is a single external oracle query). -/
theorem tamperAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (tamperAttack κ z) 4 :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => .pure _ 0

/-- **Sharpness of honest-sender validity:** against the tampering variant `.tampering`,
`tamperAttack` breaks validity with exact probability `1` for every `κ` and auxiliary input `z`
even though `sender ∉ ∅`. -/
theorem succProbability_broadcastValidityGame_tampering_tamperAttack (κ : ℕ)
    (z : List Bool) :
    Game.succProbability
      (broadcastValidityGame .tampering 0 (dummyAdversary 2 _ _)
        ⟨∅, tamperAttack, z⟩ κ) = 1 := by
  have hgame : broadcastValidityGame .tampering 0 (dummyAdversary 2 _ _)
      ⟨∅, tamperAttack, z⟩ κ = PMF.pure true := by
    dsimp only [broadcastValidityGame, tamperAttack]
    rw [eval_execAuditState_dummy_empty]
    erw [Machine.closeEval_runFrom_query_pure _ _ _ _ _ _
        (closeEval_execMachine_dummy_inl _ _ κ (Finset.notMem_empty 0) _ _),
      Machine.closeEval_runFrom_query_pure _ _ _ _ _ _
        (closeEval_execMachine_dummy_inr _ _ _ _ _),
      Machine.closeEval_runFrom_query_pure _ _ _ _ _ _
        (closeEval_execMachine_dummy_inr _ _ _ _ _),
      Machine.closeEval_runFrom_query_pure _ _ _ _ _ _
        (closeEval_execMachine_dummy_inl _ _ κ (Finset.notMem_empty 1) _ _),
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp [BroadcastAuditState.onBackdoor, BroadcastAuditState.onInput,
      BroadcastState.onBackdoor, BroadcastState.onInput]
  simp [hgame, Game.succProbability]

end Cslib.Crypto.Protocols.UC
