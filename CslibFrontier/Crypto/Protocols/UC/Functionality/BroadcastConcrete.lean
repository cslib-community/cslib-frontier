/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Zero-Error Security for Ideal Broadcast (`fbc`)

Original library infrastructure (no cited theorem) lifting the agreement (`fbc_agreement`) and
honest-sender validity (`fbc_validity_of_init`) guarantees of the ideal `n`-party single-sender
broadcast functionality `fbc` (`CslibFrontier/Crypto/Protocols/UC/Functionality/Broadcast.lean`)
to resource-indexed concrete `Game.SuccWithin` bounds with error `0`. (This module concerns the
ideal functionality `fbc` and is disjoint from
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/Concrete.lean`.)

## Scope and model conventions

* **Call-bounded pull-port UC model (`#6043`, `#11047`):** All statements operate in the
  static-corruption, fixed-`n`-party, pull-based UC execution model of
  `CslibFrontier/Crypto/Protocols/UC/Execution.lean`, using `UCTest` and `execMachine`. Local
  computation is unbounded; `OracleComp.IsQueryBounded` (used by `ucWithinCalls`) charges `1` per
  external query and per private coin flip.
* **Unconditional `0`-error concrete guarantees:** `exec_fbcAudit_eq_fbc` proves that `fbcAudit`
  executes identically to `fbc` for all adversaries `A`, corruption sets `C`, environments `Z`,
  `κ`, and `z`. `fbc_agreement_succWithin` and `fbc_validity_succWithin` quantify over arbitrary
  adversary `A : ExecAdversary`, arbitrary corruption set `test.corrupted : Finset (Fin n)`,
  arbitrary `{Resource : Type*}`, and arbitrary resource predicate `Within`, with no `qA`/`hA`
  call budget and no `ucWithinCalls` restriction. Validity is checked whenever `!bc.senderCorrupt`
  (i.e., `sender ∉ test.corrupted`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.BroadcastAuditState`,
  `Cslib.Crypto.Protocols.UC.BroadcastAuditState.onInput`,
  `Cslib.Crypto.Protocols.UC.BroadcastAuditState.onBackdoor`, `Cslib.Crypto.Protocols.UC.fbcAudit`:
  ghost-instrumented broadcast ideal functionality wrapping `BroadcastState` verbatim while
  recording agreement (`equivocated`) and honest-sender validity (`validityBroken`) flags across
  party `.poll` deliveries.
* `Cslib.Crypto.Protocols.UC.execAuditState`,
  `Cslib.Crypto.Protocols.UC.broadcastAgreementGame`,
  `Cslib.Crypto.Protocols.UC.broadcastValidityGame`: concrete UC agreement and validity `Game`s
  over arbitrary `ExecAdversary` and `UCTest`.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fbcAudit_eq_fbc`: exact execution equality between
  `fbcAudit` and `fbc` for all adversaries `A`, corruption sets `C`, environments `Z`, `κ`, and `z`.
* `Cslib.Crypto.Protocols.UC.broadcastAgreementGame_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fbc_agreement_succWithin`: unconditional `0`-error agreement of `fbc`
  for all adversaries `A`, corruption sets `C`, `{Resource}`, and `{Within}`.
* `Cslib.Crypto.Protocols.UC.broadcastValidityGame_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fbc_validity_succWithin`: unconditional `0`-error honest-sender
  validity of `fbc` for all adversaries `A`, corruption sets `C`, `{Resource}`, and `{Within}`.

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

/-- `BroadcastState n M` extended with ghost monitors tracking agreement (`equivocated`) and
honest-sender validity (`validityBroken`) across party `.poll` deliveries. -/
structure BroadcastAuditState (n : ℕ) (M : Type) : Type where
  /-- Underlying state of `fbc n sender M`. -/
  bc : BroadcastState n M
  /-- First output returned on any party `.poll` query (`none` until first delivery). -/
  firstDelivered : Option (BroadcastOutput M) := none
  /-- Raised iff two party `.poll` replies disagree. -/
  equivocated : Bool := false
  /-- Raised iff, when `!bc.senderCorrupt`, a party `.poll` reply `.delivered v` either has
  `v = none` or mismatches `bc.submitted`. -/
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
        | .delivered v => v.isNone || decide (v ≠ bc'.submitted))
    (some o,
      { bc := bc'
        firstDelivered := s.firstDelivered.or (some o)
        equivocated := equiv'
        validityBroken := badValid' })

/-- Backdoor transition of `fbcAudit`, forwarding directly to `BroadcastState.onBackdoor`. -/
@[expose] def BroadcastAuditState.onBackdoor {n : ℕ} {M : Type}
    (q : BroadcastBackQ n M) (s : BroadcastAuditState n M) :
    BroadcastBackR n M × BroadcastAuditState n M :=
  let (r, bc') := s.bc.onBackdoor q
  (r, { s with bc := bc' })

/-- Ghost-instrumented `fbc` functionality sharing `(BroadcastInput, BroadcastOutput,
BroadcastBackQ, BroadcastBackR)` and all transitions verbatim with `fbc`. -/
@[expose] def fbcAudit {M : Type} [DecidableEq M] (n : ℕ) (sender : Fin n) :
    IdealFunctionality n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) where
  State := BroadcastAuditState n M
  init _ C := pure { bc := { senderCorrupt := decide (sender ∈ C) } }
  onInput i x s := pure (s.onInput sender i x)
  onBackdoor q s := pure (s.onBackdoor q)

/-- **Faithfulness of `fbcAudit` to `fbc`:** executing `fbcAudit` produces the exact same
distribution as executing `fbc` directly for all adversaries `A`, corruption sets `C`, environments
`Z`, security parameters `κ`, and auxiliary inputs `z`. -/
theorem exec_fbcAudit_eq_fbc {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (Z : Environment n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    exec (fbcAudit (M := M) n sender).toProtocol A C Z κ z =
      exec (fbc n sender M).toProtocol A C Z κ z := by
  rw [exec_eq_exec_dummy (fbcAudit (M := M) n sender).toProtocol,
    exec_eq_exec_dummy (fbc n sender M).toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, IdealFunctionality.toProtocol, fbcAudit, fbc,
    corruptRouter, ProbOracleComp.sample_pure, pure_bind]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  refine Machine.runFrom_intertwine
    (corruptRouter C ((fbcAudit (M := M) n sender).toProtocol κ C))
    (corruptRouter C ((fbc n sender M).toProtocol κ C))
    (fun _ => True) (fun s₀ s₁ => s₀.bc = s₁) (absorbAdversary C A Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (p := Sum.elim (fun _ => True) (fun _ => True))
      (fun q => by cases q <;> trivial) _)
    _ _ rfl _ _ (fun a _ _ _ => rfl) fun q s₀ s₁ _ _ _ hrel hcont => ?_
  subst hrel
  have hStep : ∀ q (s : BroadcastAuditState n M),
      (((fbc n sender M).toProtocol κ C).handle q).run s.bc =
        Prod.map _root_.id BroadcastAuditState.bc <$>
          (((fbcAudit (M := M) n sender).toProtocol κ C).handle q).run s := by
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
  have hmap := handle_corruptRouter_map_state C ((fbc n sender M).toProtocol κ C)
    ((fbcAudit (M := M) n sender).toProtocol κ C) BroadcastAuditState.bc hStep q s₀
  uc_norm [hmap]
  exact bind_congr fun ⟨r, s'⟩ => hcont r s' s'.bc rfl

/-- Distribution of final `BroadcastAuditState` after running `test.env` against `fbcAudit` and
adversary `A` under corruption set `test.corrupted`. -/
@[expose] noncomputable def execAuditState {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) :
    ProbComp (BroadcastAuditState n M) :=
  Machine.closeProgram
    (ProbOracleComp.sample
        (execMachine (fbcAudit (M := M) n sender).toProtocol A κ test.corrupted).init >>=
      fun st =>
        (fun (_, (_, st')) => st') <$>
          (execMachine (fbcAudit (M := M) n sender).toProtocol A κ test.corrupted).runFrom
            (test.env κ test.aux) st)

/-- Concrete UC agreement-violation game: outputs `true` iff two party `.poll` replies along the
execution disagree. -/
@[expose] noncomputable def broadcastAgreementGame {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) : Game :=
  (execAuditState sender A test κ).eval.map BroadcastAuditState.equivocated

/-- Concrete UC honest-sender validity-violation game: outputs `true` iff, with `sender ∉ C`,
some party `.poll` reply mismatches the honest sender's `submitted` value (or occurs before any
submission). -/
@[expose] noncomputable def broadcastValidityGame {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) : Game :=
  (execAuditState sender A test κ).eval.map BroadcastAuditState.validityBroken

/-! ### Unconditional `0`-error agreement and validity for `fbc` -/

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
    split_ifs with h <;> try exact hs
    refine ⟨hs.equivocated_false, hs.validityBroken_false, fun o ho =>
      absurd (hs.firstDelivered_eq o ho) (by simp_all [Option.isNone_iff_eq_none]), ?_⟩
    intro hhon v hv
    have : s.bc.outcome = none := by simpa [Option.isNone_iff_eq_none] using h.2.2
    simp_all
  | poll =>
    dsimp only [BroadcastAuditState.onInput, BroadcastState.onInput]
    split_ifs <;> try exact hs
    cases hout : s.bc.outcome with
    | none => simpa [hout] using hs
    | some v =>
      simp only [Option.map_some]
      have hfd : ∀ o₀, s.firstDelivered = some o₀ → o₀ = .delivered v := fun o₀ hf => by
        obtain ⟨v₀, rfl, hfv⟩ := hs.firstDelivered_eq o₀ hf
        exact congrArg BroadcastOutput.delivered (Option.some.inj (hfv.symm.trans hout))
      refine ⟨?_, ?_, fun o ho => ?_, fun hhon w hw => hs.honest_outcome hhon w (hout ▸ hw)⟩
      · cases hf : s.firstDelivered with
        | none => simp [hs.equivocated_false]
        | some o₀ => simp [hs.equivocated_false, hfd o₀ hf]
      · cases hcorr : s.bc.senderCorrupt with
        | true => simp [hs.validityBroken_false]
        | false =>
          obtain ⟨m, hsub, rfl⟩ := hs.honest_outcome hcorr v hout
          simp [hs.validityBroken_false, hsub]
      · cases hf : s.firstDelivered <;> simp_all

private theorem broadcastAuditInv_onBackdoor {n : ℕ} {M : Type}
    (q : BroadcastBackQ n M) {s : BroadcastAuditState n M} (hs : BroadcastAuditInv s) :
    BroadcastAuditInv (s.onBackdoor q).2 := by
  cases q with
  | poll => exact hs
  | finalize =>
    dsimp only [BroadcastAuditState.onBackdoor, BroadcastState.onBackdoor]
    cases hsub : s.bc.submitted <;> try exact hs
    split_ifs with h <;> try exact hs
    refine ⟨hs.equivocated_false, hs.validityBroken_false, fun o ho =>
      absurd (hs.firstDelivered_eq o ho) (by simp_all), by simp_all⟩
  | corruptBroadcast m =>
    dsimp only [BroadcastAuditState.onBackdoor, BroadcastState.onBackdoor]
    split_ifs with h <;> try exact hs
    refine ⟨hs.equivocated_false, hs.validityBroken_false, fun o ho =>
      absurd (hs.firstDelivered_eq o ho) (by simp_all), by simp_all⟩
  | deliver i =>
    dsimp only [BroadcastAuditState.onBackdoor, BroadcastState.onBackdoor]
    split_ifs <;> exact ⟨hs.equivocated_false, hs.validityBroken_false,
      hs.firstDelivered_eq, hs.honest_outcome⟩

private theorem broadcastAuditInv_of_mem_support_execAuditState {n : ℕ} {M AdvQ AdvR : Type}
    [DecidableEq M] (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ)
    {s : BroadcastAuditState n M} (hs : s ∈ (execAuditState sender A test κ).eval.support) :
    BroadcastAuditInv s := by
  let P := (fbcAudit (M := M) n sender).toProtocol
  change s ∈ (Machine.closeEval _).support at hs
  uc_norm at hs
  supp_cases hs with ⟨st₀, hst₀, ⟨a, st₁⟩, hrun, rfl⟩
  have hinit := (mem_support_execMachine_init hst₀).2
  supp_cases hinit [IdealFunctionality.toProtocol, fbcAudit]
  refine execMachine_invariant_of_mem_support_runFrom P A κ test.corrupted
    (fun a b => BroadcastAuditInv a → BroadcastAuditInv b) (fun _ h => h)
    (fun hab hbc h => hbc (hab h)) (fun q s' r hr hinv => ?_)
    (test.env κ test.aux) st₀ hrun (hinit ▸ ⟨rfl, rfl, by simp, by simp⟩)
  rcases q with ⟨i, x⟩ | bq <;> rw [Machine.mem_support_closeEval_pure.mp hr]
  · exact broadcastAuditInv_onInput sender i x hinv
  · exact broadcastAuditInv_onBackdoor bq hinv

/-- **Exact `0`-error agreement distribution for `fbc`:** for all adversaries `A` and all tests
`test` (arbitrary corruption sets, environments, and auxiliary inputs), `broadcastAgreementGame`
returns `false` almost surely. -/
theorem broadcastAgreementGame_eq_pure_false {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) :
    broadcastAgreementGame sender A test κ = PMF.pure false :=
  PMF.map_eq_pure_iff.2 fun _ hs =>
    (broadcastAuditInv_of_mem_support_execAuditState sender A test κ hs).equivocated_false

/-- **Unconditional `0`-error concrete UC agreement of `fbc`:** `broadcastAgreementGame` satisfies
`Game.SuccWithin` with error `0` for every adversary `A`, every `{Resource}`, and every resource
predicate `Within` on `UCTest` (covering all `C : Finset (Fin n)`). -/
theorem fbc_agreement_succWithin {n : ℕ} {M AdvQ AdvR : Type} {Resource : Type*} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR → Prop) :
    Game.SuccWithin (broadcastAgreementGame sender A) Within (fun _ _ => 0) :=
  fun _ _ _ _ => (Game.succProbability_eq_zero_iff.mpr
    (broadcastAgreementGame_eq_pure_false sender A _ _)).le

/-- **Exact `0`-error validity distribution for `fbc`:** for all adversaries `A` and all tests
`test`, `broadcastValidityGame` returns `false` almost surely. -/
theorem broadcastValidityGame_eq_pure_false {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (test : UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR) (κ : ℕ) :
    broadcastValidityGame sender A test κ = PMF.pure false :=
  PMF.map_eq_pure_iff.2 fun _ hs =>
    (broadcastAuditInv_of_mem_support_execAuditState sender A test κ hs).validityBroken_false

/-- **Unconditional `0`-error concrete UC validity of `fbc`:** `broadcastValidityGame` satisfies
`Game.SuccWithin` with error `0` for every adversary `A`, every `{Resource}`, and every resource
predicate `Within` on `UCTest`. -/
theorem fbc_validity_succWithin {n : ℕ} {M AdvQ AdvR : Type} {Resource : Type*} [DecidableEq M]
    (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR → Prop) :
    Game.SuccWithin (broadcastValidityGame sender A) Within (fun _ _ => 0) :=
  fun _ _ _ _ => (Game.succProbability_eq_zero_iff.mpr
    (broadcastValidityGame_eq_pure_false sender A _ _)).le

end Cslib.Crypto.Protocols.UC
