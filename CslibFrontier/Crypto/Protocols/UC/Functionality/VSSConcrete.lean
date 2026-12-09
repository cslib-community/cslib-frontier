/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Functionality.VSS
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Security, Faithfulness, and Privacy Lattice for `fvss`

Original library infrastructure (no cited theorem) lifting the deal-consistency, agreement,
binding, honest-dealer validity, and deal-phase privacy properties of `fvss`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean`, background in `[Canetti2020]` and
`[Pedersen1991]`) to resource-indexed concrete `Game.SuccWithin`, `Game.IndistinguishableWithin`,
and `UC.EmulatesWithin` bounds, together with exact `= 1` query-bounded sharpness attacks.

## Model and conventions

* **Call-bounded statistical UC model (`#6043`, `#11047`):** All statements operate in the
  static-corruption, pull-based UC execution model (`Execution.lean`) using `UCTest`,
  `execMachine`, and `ucWithinCalls`. Both `Machine.IsBounded` / `PolyBounded` and
  `OracleComp.IsQueryBounded` count external oracle queries and private coin flips; local
  computation is unbounded.
* **Unconditional `0`-error safety (`fvssAudit`, `exec_fvssAudit_strict_eq_fvss`):** `fvssAudit`
  monitors deal-phase consistency (`consistencyBroken`), reconstruction agreement
  (`agreementBroken`), and honest-dealer validity (`validityBroken`) across all `.poll` deliveries.
  In `.strict` mode, `exec_fvssAudit_strict_eq_fvss` proves identical `exec` distributions to `fvss`
  for every `A`, `C`, `Z`, `κ`, and `z`, and `fvss_consistency_succWithin`,
  `fvss_agreement_succWithin`, and `fvss_validity_succWithin` hold with error `0` over arbitrary
  `{Resource : Type*}`, `Within`, `A`, `C`, `env`, and `aux`.
* **Leakage-lattice emulation and deal-phase privacy:** `fvss_mapLeak_emulatesWithin` proves
  `UC.EmulatesWithin` with error `0` whenever one leakage map factors through another (`f ∘ leak`),
  while `fvss_dealPrivacy_indistinguishableWithin` lifts `fvss_deal_privacy` to arbitrary
  `ExecAdversary A`, `{Resource}`, and `Within` whenever `NoHonestOpenReq` holds.
* **Sharpness via exact `= 1` attacks:** Broken `.equivocating` and `.forgeValid` audit modes,
  non-constant deal leakage `leak s₀ ≠ leak s₁`, and a single honest `.openReq` query (`s₀ ≠ s₁`)
  yield explicit query-bounded environments achieving exact `1` success probability or advantage
  (and `1 ≤ adv₀ + adv₁` against any `fvssHiding` simulator), composing directly with
  `Game.SuccWithin.not_of_lt` and `Game.IndistinguishableWithin.not_of_lt`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VSSAuditMode`, `Cslib.Crypto.Protocols.UC.VSSAuditState`,
  `Cslib.Crypto.Protocols.UC.VSSAuditState.onInput`,
  `Cslib.Crypto.Protocols.UC.VSSAuditState.onBackdoor`, `Cslib.Crypto.Protocols.UC.fvssAudit`:
  computable ghost-monitored audit functionality and variants.
* `Cslib.Crypto.Protocols.UC.execVSSAuditState`,
  `Cslib.Crypto.Protocols.UC.vssConsistencyGame`, `Cslib.Crypto.Protocols.UC.vssAgreementGame`,
  `Cslib.Crypto.Protocols.UC.vssValidityGame`: concrete UC safety audit `Game`s.
* `Cslib.Crypto.Protocols.UC.vssConsistAttack`, `Cslib.Crypto.Protocols.UC.vssAgreeAttack`,
  `Cslib.Crypto.Protocols.UC.vssValidAttack`: `5`-, `7`-, and `4`-call safety attack environments.
* `Cslib.Crypto.Protocols.UC.EnvNoHonestOpenReq`, `Cslib.Crypto.Protocols.UC.vssDealEnv`,
  `Cslib.Crypto.Protocols.UC.vssDealGame`, `Cslib.Crypto.Protocols.UC.vssMapLeakSim`,
  `Cslib.Crypto.Protocols.UC.vssDealLeakBody`,
  `Cslib.Crypto.Protocols.UC.vssOpenBody`: deal-phase challenge games, leakage simulator, and
  `2`- / `5`-call privacy separation environments.

## Main results

* `Cslib.Crypto.Protocols.UC.fvssAudit_polyBounded`,
  `Cslib.Crypto.Protocols.UC.execMachine_fvss_isBounded`,
  `Cslib.Crypto.Protocols.UC.fvss_exec_isQueryBounded`: concrete call-budget bounds for `fvssAudit`
  and `fvss` executions.
* `Cslib.Crypto.Protocols.UC.exec_fvssAudit_strict_eq_fvss`: exact `exec` equivalence between
  `fvssAudit .strict` and `fvss`.
* `Cslib.Crypto.Protocols.UC.fvss_consistency_succWithin`,
  `Cslib.Crypto.Protocols.UC.fvss_agreement_succWithin`,
  `Cslib.Crypto.Protocols.UC.fvss_validity_succWithin`: unconditional `0`-error safety bounds.
* `Cslib.Crypto.Protocols.UC.succProbability_vssConsistencyGame_equivocating_eq_one`,
  `Cslib.Crypto.Protocols.UC.succProbability_vssAgreementGame_equivocating_eq_one`,
  `Cslib.Crypto.Protocols.UC.succProbability_vssValidityGame_forgeValid_eq_one`: exact `= 1`
  query-bounded safety breaks.
* `Cslib.Crypto.Protocols.UC.fvss_dealPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.vssMapLeakSim_polyBounded`,
  `Cslib.Crypto.Protocols.UC.fvss_mapLeak_emulatesWithin`: `0`-error deal-phase privacy and
  leakage-lattice `UC.EmulatesWithin` realization.
* `Cslib.Crypto.Protocols.UC.advantage_fvss_dealLeakBody_eq_one`,
  `Cslib.Crypto.Protocols.UC.one_le_sum_advantage_fvss_vs_fvssHiding`,
  `Cslib.Crypto.Protocols.UC.advantage_fvss_openBody_eq_one`: exact `= 1` leakage and
  honest-open separations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC framework.
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991]: hiding commitment context for `fvssHiding`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Ghost-instrumented audit monitor and concrete budgets -/

/-- Instrumentation mode for `fvssAudit`: `.strict` runs `fvss` verbatim, `.equivocating` lets
`corruptDeal` overwrite `dealOutcome` anytime, and `.forgeValid` lets `corruptDeal` latch
`dealOutcome` even when `dealer ∉ corrupt`. -/
inductive VSSAuditMode : Type
  | strict
  | equivocating
  | forgeValid
  deriving DecidableEq, Repr

/-- `VSSState n S` extended with ghost monitors tracking deal-phase consistency
(`consistencyBroken`), reconstruction agreement (`agreementBroken`), and honest-dealer validity
(`validityBroken`) across party `.poll` deliveries. -/
structure VSSAuditState (n : ℕ) (S : Type) : Type where
  /-- Underlying state of `fvss n dealer S L leak`. -/
  vss : VSSState n S
  /-- Whether any party `.poll` returned `.aborted`. -/
  seenAborted : Bool := false
  /-- Whether any party `.poll` returned `.dealt` or `.reconstructed _`. -/
  seenCommitted : Bool := false
  /-- Raised iff both `.aborted` and (`.dealt` or `.reconstructed _`) are delivered on `.poll`. -/
  consistencyBroken : Bool := false
  /-- First reconstructed secret returned on any party `.poll` query. -/
  firstOpened : Option S := none
  /-- Raised iff two `.reconstructed` replies disagree. -/
  agreementBroken : Bool := false
  /-- Raised iff `dealer ∉ vss.corrupt` and `.poll` returns `.aborted` or `.reconstructed v` with
  `vss.submitted ≠ some v`. -/
  validityBroken : Bool := false
  deriving DecidableEq

/-- Party-port transition of `fvssAudit`, forwarding `(dealer, i, x)` to `VSSState.onInput` and
updating consistency, agreement, and validity flags on `.poll` deliveries. -/
@[expose] def VSSAuditState.onInput {n : ℕ} {S : Type} [DecidableEq S]
    (dealer i : Fin n) (x : VSSInput S) (s : VSSAuditState n S) :
    Option (VSSOutput S) × VSSAuditState n S :=
  let (out, vss') := s.vss.onInput dealer i x
  match out with
  | none => (none, { s with vss := vss' })
  | some o =>
    let isAbort := match o with | .aborted => true | _ => false
    let isComm := match o with | .dealt => true | .reconstructed _ => true | .aborted => false
    let cons' := s.consistencyBroken ||
      (match o with | .aborted => s.seenCommitted | _ => s.seenAborted)
    let openVal := match o with | .reconstructed v => some v | _ => none
    let agree' := s.agreementBroken ||
      match o, s.firstOpened with
      | .reconstructed v, some v₀ => decide (v₀ ≠ v)
      | _, _ => false
    let valid' := s.validityBroken ||
      (decide (dealer ∉ vss'.corrupt) &&
        match o with
        | .aborted => true
        | .reconstructed v => decide (some v ≠ vss'.submitted)
        | .dealt => false)
    (some o,
      { vss := vss'
        seenAborted := s.seenAborted || isAbort
        seenCommitted := s.seenCommitted || isComm
        consistencyBroken := cons'
        firstOpened := s.firstOpened.or openVal
        agreementBroken := agree'
        validityBroken := valid' })

/-- Backdoor transition of `fvssAudit`: `.strict` runs `VSSState.onBackdoor`; `.equivocating`
overwrites `dealOutcome`; `.forgeValid` latches `dealOutcome` when `isNone` even if
`dealer ∉ corrupt`. -/
@[expose] def VSSAuditState.onBackdoor {n : ℕ} {S L : Type}
    (dealer : Fin n) (leak : S → L) (mode : VSSAuditMode) (q : VSSBackQ n S)
    (s : VSSAuditState n S) : VSSBackR n S L × VSSAuditState n S :=
  match mode, q with
  | .equivocating, .corruptDeal v => (.ack, { s with vss := { s.vss with dealOutcome := some v } })
  | .forgeValid, .corruptDeal v =>
    if s.vss.dealOutcome.isNone then (.ack, { s with vss := { s.vss with dealOutcome := some v } })
    else (.ack, s)
  | _, q =>
    let (r, vss') := s.vss.onBackdoor dealer leak q
    (r, { s with vss := vss' })

/-- Computable ghost-instrumented `fvss` functionality sharing `(VSSInput, VSSOutput, VSSBackQ,
VSSBackR)` with `fvss`. At `mode = .strict`, all replies and `vss` transitions match `fvss`. -/
@[expose] def fvssAudit {S L : Type} [DecidableEq S]
    (mode : VSSAuditMode) (n : ℕ) (dealer : Fin n) (leak : S → L) :
    IdealFunctionality n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) where
  State := VSSAuditState n S
  init _ C := pure { vss := { corrupt := C } }
  onInput i x s := pure (s.onInput dealer i x)
  onBackdoor q s := pure (s.onBackdoor dealer leak mode q)

/-- Every activation of `fvssAudit` makes `0` external or coin calls. -/
theorem fvssAudit_polyBounded {S L : Type} [DecidableEq S]
    (mode : VSSAuditMode) (n : ℕ) (dealer : Fin n) (leak : S → L) :
    (fvssAudit mode n dealer leak).toProtocol.PolyBounded 0 := fun _ _ => by
  simp only [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => ?_⟩
  rcases q with ⟨i, x⟩ | q <;> exact OracleComp.IsCostBounded.pure _ 0

/-- Concrete per-activation call budget for `execMachine (fvss n dealer S L leak).toProtocol A κ C`:
against any adversary with per-activation bound `qA`, the closed composed system uses at most
`qA + 1` calls per activation. -/
theorem execMachine_fvss_isBounded {n : ℕ} {S L AdvQ AdvR : Type} (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    {κ qA : ℕ} {C : Finset (Fin n)} (hA : (A κ C).IsBounded qA) :
    (execMachine (fvss n dealer S L leak).toProtocol A κ C).IsBounded (qA + 1) := by
  have hP : ((fvss n dealer S L leak).toProtocol κ C).IsBounded 0 := by
    simpa only [Polynomial.eval_zero] using fvss_polyBounded n dealer S L leak κ C
  have hCR : (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).IsBounded 0 :=
    isBounded_routeCorrupt C hP
  dsimp only [execMachine]
  simpa only [Nat.zero_add, Nat.mul_one] using
    (Machine.isBounded_liftRight (partySpec n (VSSInput S) (VSSOutput S)) hA).comp hCR

/-- Concrete total-call budget for running `test` against `fvss` and an adversary bounded by `qA`:
the closed execution program makes at most `ucAbsorbBound qZ qA` oracle and coin calls. -/
theorem fvss_exec_isQueryBounded {n : ℕ} {S L AdvQ AdvR : Type} (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    {κ qA qZ : ℕ} {test : UCTest n (VSSInput S) (VSSOutput S) AdvQ AdvR}
    (hA : (A κ test.corrupted).IsBounded qA) (hZ : ucWithinCalls κ qZ test) :
    (exec (fvss n dealer S L leak).toProtocol A test.corrupted test.env κ test.aux).IsQueryBounded
      (ucAbsorbBound qZ qA) :=
  Machine.isQueryBounded_closeProgram <|
    (Machine.isQueryBounded_link (execMachine_fvss_isBounded dealer leak A hA) hZ).mono <| by
      dsimp only [ucAbsorbBound]; rw [show qA + 1 + 1 = qA + 2 by omega]

/-- **Faithfulness of `fvssAudit .strict` to `fvss`:** executing `fvssAudit` in `.strict` mode
yields the exact same `exec` distribution as `fvss` for every `A`, `C`, `Z`, `κ`, and `z`. -/
theorem exec_fvssAudit_strict_eq_fvss {n : ℕ} {S L AdvQ AdvR : Type} [DecidableEq S]
    (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (Z : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    exec (fvssAudit .strict n dealer leak).toProtocol A C Z κ z =
      exec (fvss n dealer S L leak).toProtocol A C Z κ z := by
  rw [exec_eq_exec_dummy (fvssAudit .strict n dealer leak).toProtocol,
    exec_eq_exec_dummy (fvss n dealer S L leak).toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, IdealFunctionality.toProtocol, fvssAudit, fvss,
    corruptRouter, ProbOracleComp.sample_pure, pure_bind]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  refine Machine.runFrom_intertwine
    (corruptRouter C ((fvssAudit .strict n dealer leak).toProtocol κ C))
    (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C))
    (fun _ => True) (fun s₀ s₁ => s₀.vss = s₁) (absorbAdversary C A Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (p := Sum.elim (fun _ => True) (fun _ => True))
      (fun q => by cases q <;> trivial) _)
    _ _ rfl _ _ (fun a _ _ _ => rfl) fun q s₀ s₁ _ _ _ hrel hcont => ?_
  subst hrel
  have hStep : ∀ q (s : VSSAuditState n S),
      (((fvss n dealer S L leak).toProtocol κ C).handle q).run s.vss =
        Prod.map _root_.id VSSAuditState.vss <$>
          (((fvssAudit .strict n dealer leak).toProtocol κ C).handle q).run s := by
    intro q s
    rcases q with ⟨i, x⟩ | bq
    · change ProbOracleComp.sample (pure (s.vss.onInput dealer i x)) =
        Prod.map _root_.id VSSAuditState.vss <$>
          ProbOracleComp.sample (pure (s.onInput dealer i x))
      rw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, map_pure]
      dsimp only [VSSAuditState.onInput, Prod.map]
      congr 1
      exact Prod.ext
        (by cases (s.vss.onInput dealer i x).1 <;> simp)
        (by cases (s.vss.onInput dealer i x).1 <;> rfl)
    · rfl
  erw [handle_corruptRouter_map_state C ((fvss n dealer S L leak).toProtocol κ C)
      ((fvssAudit .strict n dealer leak).toProtocol κ C) VSSAuditState.vss
      hStep q s₀, bind_map_left]
  exact bind_congr fun ⟨r, s'⟩ => hcont r s' s'.vss rfl

/-- Distribution of final `VSSAuditState` after running `test.env` against `fvssAudit` and `A`. -/
@[expose] noncomputable def execVSSAuditState {n : ℕ} {S L AdvQ AdvR : Type} [DecidableEq S]
    (mode : VSSAuditMode) (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (test : UCTest n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ) :
    ProbComp (VSSAuditState n S) :=
  Machine.closeProgram
    (ProbOracleComp.sample
        (execMachine (fvssAudit mode n dealer leak).toProtocol A κ test.corrupted).init >>=
      fun st =>
        (fun (_, (_, st')) => st') <$>
          (execMachine (fvssAudit mode n dealer leak).toProtocol A κ test.corrupted).runFrom
            (test.env κ test.aux) st)

/-- Concrete UC consistency-violation game: `true` iff `.aborted` and (`.dealt` or
`.reconstructed _`) are both delivered. -/
@[expose] noncomputable def vssConsistencyGame {n : ℕ} {S L AdvQ AdvR : Type} [DecidableEq S]
    (mode : VSSAuditMode) (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (test : UCTest n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ) : Game :=
  (execVSSAuditState mode dealer leak A test κ).eval.map VSSAuditState.consistencyBroken

/-- Concrete UC agreement-violation game: `true` iff two `.reconstructed` replies disagree. -/
@[expose] noncomputable def vssAgreementGame {n : ℕ} {S L AdvQ AdvR : Type} [DecidableEq S]
    (mode : VSSAuditMode) (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (test : UCTest n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ) : Game :=
  (execVSSAuditState mode dealer leak A test κ).eval.map VSSAuditState.agreementBroken

/-- Concrete UC honest-dealer validity-violation game: `true` iff `dealer ∉ C` and `.poll`
delivers `.aborted` or `.reconstructed v` mismatching `submitted`. -/
@[expose] noncomputable def vssValidityGame {n : ℕ} {S L AdvQ AdvR : Type} [DecidableEq S]
    (mode : VSSAuditMode) (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (test : UCTest n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ) : Game :=
  (execVSSAuditState mode dealer leak A test κ).eval.map VSSAuditState.validityBroken

/-! ### Unconditional `0`-error safety bounds -/

private structure VSSAuditInv {n : ℕ} {S : Type} (dealer : Fin n) (s : VSSAuditState n S) :
    Prop where
  consistencyBroken_false : s.consistencyBroken = false
  agreementBroken_false : s.agreementBroken = false
  validityBroken_false : s.validityBroken = false
  aborted_eq : s.seenAborted = true → s.vss.dealOutcome = some none
  committed_eq : s.seenCommitted = true → ∃ v, s.vss.dealOutcome = some (some v)
  firstOpened_eq : ∀ v, s.firstOpened = some v → s.vss.dealOutcome = some (some v)
  honest_outcome : dealer ∉ s.vss.corrupt → ∀ v, s.vss.dealOutcome = some v →
    ∃ m, s.vss.submitted = some m ∧ v = some m

private theorem vssAuditInv_of_unchanged {n : ℕ} {S : Type} (dealer : Fin n)
    {s : VSSAuditState n S} (hs : VSSAuditInv dealer s) {vss' : VSSState n S}
    (hc : vss'.corrupt = s.vss.corrupt) (hdo : vss'.dealOutcome = s.vss.dealOutcome)
    (hsub : s.vss.submitted.isSome → vss'.submitted = s.vss.submitted) :
    VSSAuditInv dealer { s with vss := vss' } :=
  ⟨hs.consistencyBroken_false, hs.agreementBroken_false, hs.validityBroken_false,
    fun ha => hdo ▸ hs.aborted_eq ha, fun hcm => hdo ▸ hs.committed_eq hcm,
    fun u hu => hdo ▸ hs.firstOpened_eq u hu, fun hd u hu => by
      obtain ⟨m, hm, hmu⟩ := hs.honest_outcome (hc ▸ hd) u (hdo ▸ hu)
      exact ⟨m, (hsub (by simp [hm])).trans hm, hmu⟩⟩

private theorem vssAuditInv_setDealOutcome {n : ℕ} {S : Type} (dealer : Fin n)
    {s : VSSAuditState n S} (hs : VSSAuditInv dealer s) (hn : s.vss.dealOutcome = none)
    {vss' : VSSState n S} (hc : vss'.corrupt = s.vss.corrupt)
    (hsub : vss'.submitted = s.vss.submitted) {v : Option S} (hdo : vss'.dealOutcome = some v)
    (hh : dealer ∉ s.vss.corrupt → ∀ u, some v = some u →
      ∃ m, s.vss.submitted = some m ∧ u = some m) :
    VSSAuditInv dealer { s with vss := vss' } :=
  { consistencyBroken_false := hs.consistencyBroken_false
    agreementBroken_false := hs.agreementBroken_false
    validityBroken_false := hs.validityBroken_false
    aborted_eq := fun ha => absurd (hs.aborted_eq ha) (by simp [hn])
    committed_eq := fun hc => by
      obtain ⟨u, hu⟩ := hs.committed_eq hc
      exact absurd hu (by simp [hn])
    firstOpened_eq := fun u hu => absurd (hs.firstOpened_eq u hu) (by simp [hn])
    honest_outcome := fun hd u hu => by
      rw [hdo] at hu
      obtain ⟨m, hm, hum⟩ := hh (hc ▸ hd) u hu
      exact ⟨m, hsub.trans hm, hum⟩ }

private theorem vssAuditInv_onPoll {n : ℕ} {S : Type} [DecidableEq S]
    (dealer i : Fin n) {s : VSSAuditState n S} (hs : VSSAuditInv dealer s) :
    VSSAuditInv dealer (s.onInput dealer i .poll).2 := by
  dsimp only [VSSAuditState.onInput, VSSState.onInput, VSSState.partyView]
  rcases ho : s.vss.dealOutcome with _ | (_ | v)
  · simpa [ho] using hs
  · dsimp only
    split_ifs
    · have hc : s.seenCommitted = false := Bool.eq_false_iff.2 fun hc => by
        obtain ⟨v, hv⟩ := hs.committed_eq hc
        cases (ho ▸ hv)
      have hd : dealer ∈ s.vss.corrupt := Classical.byContradiction fun hd => by
        obtain ⟨_, _, hn⟩ := hs.honest_outcome hd none ho
        cases hn
      refine ⟨by simp [hs.consistencyBroken_false, hc],
        by cases hf : s.firstOpened <;> simp [hs.agreementBroken_false],
        by simp [hs.validityBroken_false, hd], fun _ => ho,
        fun hcm => by simp [hc] at hcm, fun u hu => ?_,
        fun hd' v hv => hs.honest_outcome hd' v (ho ▸ hv)⟩
      cases hf : s.firstOpened <;> rw [hf] at hu <;> cases hu
      cases (ho ▸ hs.firstOpened_eq _ hf)
    · exact hs
  · dsimp only
    have ha : s.seenAborted = false :=
      Bool.eq_false_iff.2 fun ha => by cases (ho ▸ hs.aborted_eq ha)
    split_ifs with hop hdel
    · refine ⟨by simp [hs.consistencyBroken_false, ha], ?_, ?_,
        fun ha' => by simp [ha] at ha', fun _ => ⟨v, ho⟩, fun u hu => ?_,
        fun hd u hu => hs.honest_outcome hd u (ho ▸ hu)⟩
      · cases hf : s.firstOpened with
        | none => simp [hs.agreementBroken_false]
        | some v₀ =>
          have := Option.some.inj (Option.some.inj (ho ▸ hs.firstOpened_eq v₀ hf))
          simp [hs.agreementBroken_false, this]
      · by_cases hd : dealer ∈ s.vss.corrupt
        · simp [hs.validityBroken_false, hd]
        · obtain ⟨m, hsm, hm⟩ := hs.honest_outcome hd (some v) ho
          cases hm
          simp [hs.validityBroken_false, hd, hsm.symm]
      · cases hf : s.firstOpened <;> rw [hf] at hu <;> cases hu
        · exact ho
        · exact ho ▸ hs.firstOpened_eq _ hf
    · refine ⟨by simp [hs.consistencyBroken_false, ha],
        by cases hf : s.firstOpened <;> simp [hs.agreementBroken_false],
        by simp [hs.validityBroken_false], fun ha' => by simp [ha] at ha',
        fun _ => ⟨v, ho⟩, fun u hu => ?_,
        fun hd u hu => hs.honest_outcome hd u (ho ▸ hu)⟩
      cases hf : s.firstOpened <;> rw [hf] at hu <;> cases hu
      exact ho ▸ hs.firstOpened_eq _ hf
    · exact hs

private theorem vssAuditInv_onInput {n : ℕ} {S : Type} [DecidableEq S]
    (dealer i : Fin n) (x : VSSInput S) {s : VSSAuditState n S} (hs : VSSAuditInv dealer s) :
    VSSAuditInv dealer (s.onInput dealer i x).2 := by
  cases x with
  | deal m =>
    dsimp only [VSSAuditState.onInput, VSSState.onInput]
    split_ifs with h
    · exact vssAuditInv_of_unchanged dealer hs rfl rfl fun hs' => by
        rw [Option.isNone_iff_eq_none.mp h.2.1] at hs'
        simp at hs'
    · exact hs
  | openReq =>
    rcases hdo : s.vss.dealOutcome with _ | (_ | v) <;>
      simp only [VSSAuditState.onInput, VSSState.onInput, hdo] <;> try exact hs
    split_ifs <;> exact vssAuditInv_of_unchanged dealer hs rfl (by simp [hdo]) fun _ => rfl
  | poll => exact vssAuditInv_onPoll dealer i hs

private theorem vssAuditInv_onBackdoor {n : ℕ} {S L : Type}
    (dealer : Fin n) (leak : S → L) (q : VSSBackQ n S) {s : VSSAuditState n S}
    (hs : VSSAuditInv dealer s) :
    VSSAuditInv dealer (s.onBackdoor dealer leak .strict q).2 := by
  cases q with
  | poll => exact hs
  | finalizeDeal =>
    dsimp only [VSSAuditState.onBackdoor, VSSState.onBackdoor]
    cases hsub : s.vss.submitted with
    | none => exact hs
    | some m =>
      split_ifs with h
      · exact vssAuditInv_setDealOutcome dealer hs (Option.isNone_iff_eq_none.mp h.2) rfl
          (by simp [hsub]) rfl fun _ _ hv => ⟨m, hsub, Option.some.inj (by simpa using hv.symm)⟩
      · exact hs
  | corruptDeal v =>
    dsimp only [VSSAuditState.onBackdoor, VSSState.onBackdoor]
    split_ifs with h
    · exact vssAuditInv_setDealOutcome dealer hs (Option.isNone_iff_eq_none.mp h.2) rfl rfl rfl
        fun hd => False.elim (hd h.1)
    · exact hs
  | deliverDeal i =>
    dsimp only [VSSAuditState.onBackdoor, VSSState.onBackdoor]
    split_ifs <;> exact vssAuditInv_of_unchanged dealer hs rfl rfl fun _ => rfl
  | deliverOpen i =>
    dsimp only [VSSAuditState.onBackdoor, VSSState.onBackdoor]
    rcases ho : s.vss.dealOutcome with _ | (_ | v)
    · simpa [ho] using hs
    · simpa [ho] using hs
    · dsimp only
      split_ifs <;> exact vssAuditInv_of_unchanged dealer hs rfl (by simp [ho]) fun _ => rfl

private theorem vssAuditInv_of_mem_support {n : ℕ} {S L AdvQ AdvR : Type} [DecidableEq S]
    (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (test : UCTest n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ)
    {s : VSSAuditState n S}
    (hs : s ∈ (execVSSAuditState .strict dealer leak A test κ).eval.support) :
    VSSAuditInv dealer s := by
  let P := (fvssAudit .strict n dealer leak).toProtocol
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
    (fun a b => VSSAuditInv dealer a → VSSAuditInv dealer b) (fun _ h => h)
    (fun hab hbc h => hbc (hab h)) (fun q s' r hr hinv => ?_)
    (test.env κ test.aux) st₀ hrun
    (hinit ▸ ⟨rfl, rfl, rfl, by simp, by simp, by simp, by simp⟩)
  rcases q with ⟨i, x⟩ | bq
  · change r ∈ (Machine.closeEval (ProbOracleComp.sample (pure _))).support at hr
    erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    exact vssAuditInv_onInput dealer i x hinv
  · change r ∈ (Machine.closeEval (ProbOracleComp.sample (pure _))).support at hr
    erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    exact vssAuditInv_onBackdoor dealer leak bq hinv

/-- **Unconditional `0`-error deal-phase consistency of `fvss`:** for all `A`, `C`, `{Resource}`,
and `Within`, `vssConsistencyGame .strict` succeeds with probability `0`. -/
theorem fvss_consistency_succWithin {n : ℕ} {S L AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq S] (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n (VSSInput S) (VSSOutput S) AdvQ AdvR → Prop) :
    Game.SuccWithin (vssConsistencyGame .strict dealer leak A) Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    have hp : vssConsistencyGame .strict dealer leak A test κ = PMF.pure false :=
      PMF.map_eq_pure_iff.2 fun _ hs =>
        (vssAuditInv_of_mem_support dealer leak A test κ hs).consistencyBroken_false
    simp [hp, Game.succProbability]

/-- **Unconditional `0`-error reconstruction agreement of `fvss`:** for all `A`, `C`, `{Resource}`,
and `Within`, `vssAgreementGame .strict` succeeds with probability `0`. -/
theorem fvss_agreement_succWithin {n : ℕ} {S L AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq S] (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n (VSSInput S) (VSSOutput S) AdvQ AdvR → Prop) :
    Game.SuccWithin (vssAgreementGame .strict dealer leak A) Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    have hp : vssAgreementGame .strict dealer leak A test κ = PMF.pure false :=
      PMF.map_eq_pure_iff.2 fun _ hs =>
        (vssAuditInv_of_mem_support dealer leak A test κ hs).agreementBroken_false
    simp [hp, Game.succProbability]

/-- **Unconditional `0`-error honest-dealer validity of `fvss`:** for all `A`, `C`, `{Resource}`,
and `Within`, `vssValidityGame .strict` succeeds with probability `0`. -/
theorem fvss_validity_succWithin {n : ℕ} {S L AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq S] (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n (VSSInput S) (VSSOutput S) AdvQ AdvR → Prop) :
    Game.SuccWithin (vssValidityGame .strict dealer leak A) Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    have hp : vssValidityGame .strict dealer leak A test κ = PMF.pure false :=
      PMF.map_eq_pure_iff.2 fun _ hs =>
        (vssAuditInv_of_mem_support dealer leak A test κ hs).validityBroken_false
    simp [hp, Game.succProbability]

/-! ### Sharp `= 1` safety breaks against equivocating and tampering variants -/

private theorem closeEval_fvssAudit_dummy_inl {n : ℕ} {S L : Type} [DecidableEq S]
    (mode : VSSAuditMode) (dealer : Fin n) (leak : S → L) (κ : ℕ) (C : Finset (Fin n))
    {i : Fin n} (hi : i ∉ C) (x : VSSInput S) (s : VSSAuditState n S) :
    Machine.closeEval
        (((execMachine (fvssAudit mode n dealer leak).toProtocol
          (dummyAdversary n _ _) κ C).handle (.inl (i, x))).run (PUnit.unit, s)) =
      PMF.pure ((s.onInput dealer i x).1, (PUnit.unit, (s.onInput dealer i x).2)) := by
  erw [execMachine_handle_inl_of_notMem _ _ κ C hi x]
  dsimp only [IdealFunctionality.toProtocol, fvssAudit, StateT.run]
  simp only [Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_pure, PMF.map,
    PMF.pure_bind]
  rfl

private theorem closeEval_fvssAudit_dummy_inr {n : ℕ} {S L : Type} [DecidableEq S]
    (mode : VSSAuditMode) (dealer : Fin n) (leak : S → L) (κ : ℕ) (C : Finset (Fin n))
    (q : VSSBackQ n S) (s : VSSAuditState n S) :
    Machine.closeEval
        (((execMachine (fvssAudit mode n dealer leak).toProtocol
          (dummyAdversary n _ _) κ C).handle (.inr (.inr q))).run (PUnit.unit, s)) =
      PMF.pure (Sum.inr (s.onBackdoor dealer leak mode q).1,
        (PUnit.unit, (s.onBackdoor dealer leak mode q).2)) := by
  erw [execMachine_handle_inr]
  dsimp only [dummyAdversary, Machine.id, liftNet]
  erw [StateT.run_lift, bind_pure_comp, Machine.liftRightProgram_map,
    Machine.liftRightProgram_query, Machine.runFrom_map, Machine.runFrom_query,
    corruptRouter_handle_inr_inr, StateT.run_map, Machine.closeEval_map, Machine.closeEval_map]
  dsimp only [IdealFunctionality.toProtocol, fvssAudit, StateT.run]
  erw [Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_pure]
  dsimp only [PMF.map]
  erw [PMF.pure_bind, PMF.pure_bind, PMF.pure_bind]
  rfl

private theorem closeEval_runFrom_fvssAudit_inl {n : ℕ} {S L α : Type} [DecidableEq S]
    (mode : VSSAuditMode) (dealer : Fin n) (leak : S → L) (κ : ℕ) (C : Finset (Fin n))
    {i : Fin n} (hi : i ∉ C) (x : VSSInput S) (s : VSSAuditState n S)
    (cont : Option (VSSOutput S) →
      ProbOracleComp (execSpec n (VSSInput S) (VSSOutput S)
        (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
        (RoutedNetR (VSSOutput S) (VSSBackR n S L))) α) :
    Machine.closeEval
        ((execMachine (fvssAudit mode n dealer leak).toProtocol (dummyAdversary n _ _) κ C).runFrom
          (queryParty i x >>= cont) (PUnit.unit, s)) =
      Machine.closeEval
        ((execMachine (fvssAudit mode n dealer leak).toProtocol (dummyAdversary n _ _) κ C).runFrom
          (cont (s.onInput dealer i x).1) (PUnit.unit, (s.onInput dealer i x).2)) := by
  dsimp only [queryParty]
  exact Machine.closeEval_runFrom_query_pure _ _ _ _ _ _
    (closeEval_fvssAudit_dummy_inl _ _ _ _ _ hi _ _)

private theorem closeEval_runFrom_fvssAudit_inr {n : ℕ} {S L α : Type} [DecidableEq S]
    (mode : VSSAuditMode) (dealer : Fin n) (leak : S → L) (κ : ℕ) (C : Finset (Fin n))
    (q : VSSBackQ n S) (s : VSSAuditState n S)
    (cont : RoutedNetR (VSSOutput S) (VSSBackR n S L) →
      ProbOracleComp (execSpec n (VSSInput S) (VSSOutput S)
        (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
        (RoutedNetR (VSSOutput S) (VSSBackR n S L))) α) :
    Machine.closeEval
        ((execMachine (fvssAudit mode n dealer leak).toProtocol (dummyAdversary n _ _) κ C).runFrom
          (queryAdv (.inr q) >>= cont) (PUnit.unit, s)) =
      Machine.closeEval
        ((execMachine (fvssAudit mode n dealer leak).toProtocol (dummyAdversary n _ _) κ C).runFrom
          (cont (Sum.inr (s.onBackdoor dealer leak mode q).1))
          (PUnit.unit, (s.onBackdoor dealer leak mode q).2)) := by
  dsimp only [queryAdv]
  exact Machine.closeEval_runFrom_query_pure _ _ _ _ _ _
    (closeEval_fvssAudit_dummy_inr _ _ _ _ _ _ _)

private theorem closeEval_runFrom_fvssAudit_pure {n : ℕ} {S L : Type} [DecidableEq S]
    (mode : VSSAuditMode) (dealer : Fin n) (leak : S → L) (κ : ℕ) (C : Finset (Fin n))
    (b : Bool) (s : VSSAuditState n S) :
    Machine.closeEval
        ((execMachine (fvssAudit mode n dealer leak).toProtocol (dummyAdversary n _ _) κ C).runFrom
          (pure b) (PUnit.unit, s)) = PMF.pure (b, (PUnit.unit, s)) := by
  erw [Machine.runFrom_pure, Machine.closeEval_pure]
  rfl

private theorem eval_execVSSAuditState_dummy {n : ℕ} {S L : Type} [DecidableEq S]
    (mode : VSSAuditMode) (dealer : Fin n) (leak : S → L) (κ : ℕ) (C : Finset (Fin n))
    (env : Environment n (VSSInput S) (VSSOutput S)
      (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
      (RoutedNetR (VSSOutput S) (VSSBackR n S L))) (z : List Bool) :
    (execVSSAuditState mode dealer leak (dummyAdversary n _ _) ⟨C, env, z⟩ κ).eval =
      (Machine.closeEval
        ((execMachine (fvssAudit mode n dealer leak).toProtocol
          (dummyAdversary n _ _) κ C).runFrom (env κ z)
          (PUnit.unit, { vss := { corrupt := C } }))).map (fun (_, (_, st')) => st') := by
  have hinit : Machine.closeEval
      (ProbOracleComp.sample
        (execMachine (fvssAudit mode n dealer leak).toProtocol
          (dummyAdversary n _ _) κ C).init) =
      PMF.pure (PUnit.unit, ({ vss := { corrupt := C } } : VSSAuditState n S)) := by
    simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, dummyAdversary,
      Machine.id, corruptRouter, IdealFunctionality.toProtocol, fvssAudit]
  dsimp only [execVSSAuditState]
  change Machine.closeEval _ = _
  erw [Machine.closeEval_bind, hinit, PMF.pure_bind, Machine.closeEval_map]
  rfl

/-- `5`-call UC attack environment breaking deal consistency against `fvssAudit .equivocating`:
commits to `some false`, delivers and polls `.dealt` at honest party `1`, overwrites
`dealOutcome := some none`, and polls `.aborted` at party `1`. -/
def vssConsistAttack :
    Environment 2 (VSSInput Bool) (VSSOutput Bool)
      (RoutedNetQ 2 (VSSInput Bool) (VSSBackQ 2 Bool))
      (RoutedNetR (VSSOutput Bool) (VSSBackR 2 Bool Unit)) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.corruptDeal (some false)))
    let _ ← queryAdv (.inr (.deliverDeal 1))
    let _ ← queryParty 1 .poll
    let _ ← queryAdv (.inr (.corruptDeal none))
    let _ ← queryParty 1 .poll
    pure true

/-- `vssConsistAttack` makes at most `5` calls. -/
theorem vssConsistAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (vssConsistAttack κ z) 5 :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => .pure _ 0

/-- Against `fvssAudit .equivocating`, `vssConsistAttack` breaks consistency with probability `1`
for every `κ` and `z`. -/
theorem succProbability_vssConsistencyGame_equivocating_eq_one (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (vssConsistencyGame .equivocating 0 (fun _ => ()) (dummyAdversary 2 _ _)
        ⟨{0}, vssConsistAttack, z⟩ κ) = 1 := by
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  dsimp only [vssConsistencyGame]
  rw [eval_execVSSAuditState_dummy]
  dsimp only [vssConsistAttack]
  rw [closeEval_runFrom_fvssAudit_inr, closeEval_runFrom_fvssAudit_inr,
    closeEval_runFrom_fvssAudit_inl (hi := h1), closeEval_runFrom_fvssAudit_inr,
    closeEval_runFrom_fvssAudit_inl (hi := h1), closeEval_runFrom_fvssAudit_pure]
  erw [PMF.pure_map, PMF.pure_map]
  simp [VSSAuditState.onBackdoor, VSSAuditState.onInput, VSSState.onBackdoor, VSSState.onInput,
    VSSState.partyView, Game.succProbability]

/-- `7`-call UC attack environment breaking reconstruction agreement against `fvssAudit
.equivocating`: commits to `some true`, delivers deal/open at honest party `1`, reconstructs
`true`, overwrites `dealOutcome := some (some false)`, and polls `.reconstructed false` at `1`. -/
def vssAgreeAttack :
    Environment 2 (VSSInput Bool) (VSSOutput Bool)
      (RoutedNetQ 2 (VSSInput Bool) (VSSBackQ 2 Bool))
      (RoutedNetR (VSSOutput Bool) (VSSBackR 2 Bool Unit)) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.corruptDeal (some true)))
    let _ ← queryAdv (.inr (.deliverDeal 1))
    let _ ← queryParty 1 .openReq
    let _ ← queryAdv (.inr (.deliverOpen 1))
    let _ ← queryParty 1 .poll
    let _ ← queryAdv (.inr (.corruptDeal (some false)))
    let _ ← queryParty 1 .poll
    pure true

/-- `vssAgreeAttack` makes at most `7` calls. -/
theorem vssAgreeAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (vssAgreeAttack κ z) 7 :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => .pure _ 0

/-- Against `fvssAudit .equivocating`, `vssAgreeAttack` breaks agreement with probability `1`
for every `κ` and `z`. -/
theorem succProbability_vssAgreementGame_equivocating_eq_one (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (vssAgreementGame .equivocating 0 (fun _ => ()) (dummyAdversary 2 _ _)
        ⟨{0}, vssAgreeAttack, z⟩ κ) = 1 := by
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  dsimp only [vssAgreementGame]
  rw [eval_execVSSAuditState_dummy]
  dsimp only [vssAgreeAttack]
  rw [closeEval_runFrom_fvssAudit_inr, closeEval_runFrom_fvssAudit_inr,
    closeEval_runFrom_fvssAudit_inl (hi := h1), closeEval_runFrom_fvssAudit_inr,
    closeEval_runFrom_fvssAudit_inl (hi := h1), closeEval_runFrom_fvssAudit_inr,
    closeEval_runFrom_fvssAudit_inl (hi := h1), closeEval_runFrom_fvssAudit_pure]
  erw [PMF.pure_map, PMF.pure_map]
  simp [VSSAuditState.onBackdoor, VSSAuditState.onInput, VSSState.onBackdoor, VSSState.onInput,
    VSSState.partyView, Game.succProbability]

/-- `4`-call UC attack environment breaking honest-dealer validity against `fvssAudit .forgeValid`:
honest dealer `0` deals `false`, backdoor forces `.corruptDeal none`, and receiver `1` delivers
and polls `.aborted`. -/
def vssValidAttack :
    Environment 2 (VSSInput Bool) (VSSOutput Bool)
      (RoutedNetQ 2 (VSSInput Bool) (VSSBackQ 2 Bool))
      (RoutedNetR (VSSOutput Bool) (VSSBackR 2 Bool Unit)) :=
  fun _ _ => do
    let _ ← queryParty 0 (.deal false)
    let _ ← queryAdv (.inr (.corruptDeal none))
    let _ ← queryAdv (.inr (.deliverDeal 1))
    let _ ← queryParty 1 .poll
    pure true

/-- `vssValidAttack` makes at most `4` calls. -/
theorem vssValidAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (vssValidAttack κ z) 4 :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => .pure _ 0

/-- Against `fvssAudit .forgeValid`, `vssValidAttack` breaks honest-dealer validity with
probability `1` even though `0 ∉ ∅`. -/
theorem succProbability_vssValidityGame_forgeValid_eq_one (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (vssValidityGame .forgeValid 0 (fun _ => ()) (dummyAdversary 2 _ _)
        ⟨∅, vssValidAttack, z⟩ κ) = 1 := by
  have h0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty 0
  have h1 : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty 1
  dsimp only [vssValidityGame]
  rw [eval_execVSSAuditState_dummy]
  dsimp only [vssValidAttack]
  rw [closeEval_runFrom_fvssAudit_inl (hi := h0), closeEval_runFrom_fvssAudit_inr,
    closeEval_runFrom_fvssAudit_inr, closeEval_runFrom_fvssAudit_inl (hi := h1),
    closeEval_runFrom_fvssAudit_pure]
  erw [PMF.pure_map, PMF.pure_map]
  simp [VSSAuditState.onBackdoor, VSSAuditState.onInput, VSSState.onBackdoor, VSSState.onInput,
    VSSState.partyView, Game.succProbability]

/-! ### Deal-phase privacy and leakage-lattice `EmulatesWithin` -/

/-- Environment query predicate excluding honest-party `.openReq` inputs (`i ∉ C`). -/
@[expose] def EnvNoHonestOpenReq {n : ℕ} {S AdvQ AdvR : Type} (C : Finset (Fin n))
    (Z : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) : Prop :=
  ∀ κ z, OracleComp.QueriesSatisfy
    (Sum.elim (fun _ => True) fun q => match q with
      | .inl (i, .openReq) => i ∈ C
      | _ => True)
    (Z κ z)

/-- Deal-phase challenge environment: honest `dealer` submits `s κ`, then `body κ z` interacts. -/
@[expose] def vssDealEnv {n : ℕ} {S AdvQ AdvR : Type} (dealer : Fin n) (s : ℕ → S)
    (body : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) :
    Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR :=
  fun κ z => do
    let _ ← queryParty dealer (.deal (s κ))
    body κ z

/-- Deal-phase privacy `Game` for a VSS protocol against `A`, `C`, `s`, and `body`. -/
@[expose] noncomputable def vssDealGame {n : ℕ} {S L AdvQ AdvR : Type}
    (F : IdealFunctionality n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L))
    (dealer : Fin n) (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L)
      AdvQ AdvR)
    (C : Finset (Fin n)) (s : ℕ → S)
    (body : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) (z : List Bool) (κ : ℕ) : Game :=
  (exec F.toProtocol A C (vssDealEnv dealer s body) κ z).eval

private theorem queriesSatisfy_absorbAdversary_noHonestOpenReq {n : ℕ} {S L AdvQ AdvR : Type}
    (C : Finset (Fin n))
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (Z : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR)
    (hZ : EnvNoHonestOpenReq C Z) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C) (absorbAdversary C A Z κ z) := by
  have hL : ∀ {ιL ιR : Type} {L : ιL → Type} {R : ιR → Type} {p : ιL ⊕ ιR → Prop}
      (hp : ∀ q, p (.inr q)) {α : Type} (prog : ProbOracleComp R α),
      ProbOracleComp.QueriesSatisfy p (Machine.liftRightProgram L prog) := by
    intro ιL ιR L R p hp α prog
    induction prog with
    | pure _ => exact OracleComp.QueriesSatisfy.pure _
    | liftBind op cont ih =>
      rcases op with k | q
      · change ProbOracleComp.QueriesSatisfy p
          (Machine.liftRightProgram L (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont))
        rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
        exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) ih
      · change ProbOracleComp.QueriesSatisfy p
          (Machine.liftRightProgram L (ProbOracleComp.query q >>= cont))
        rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
        exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query (hp q)) ih
  have hrun : ∀ (prog : ProbOracleComp (execSpec n (VSSInput S) (VSSOutput S) AdvQ AdvR) Bool)
      (_ : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q => match q with
        | .inl (i, .openReq) => i ∈ C | _ => True) prog)
      (s : (Machine.liftRight (partySpec n (VSSInput S) (VSSOutput S)) (A κ C)).State),
      ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C)
        ((Machine.liftRight (partySpec n (VSSInput S) (VSSOutput S)) (A κ C)).runFrom prog s) := by
    intro prog hq s
    induction prog generalizing s with
    | pure _ => exact OracleComp.QueriesSatisfy.pure _
    | liftBind op cont ih =>
      rw [OracleComp.QueriesSatisfy.liftBind_iff] at hq
      rcases op with k | q
      · change ProbOracleComp.QueriesSatisfy _ ((Machine.liftRight _ (A κ C)).runFrom
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s)
        rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
        exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
          fun a => ih a (hq.2 a) s
      · change ProbOracleComp.QueriesSatisfy _ ((Machine.liftRight _ (A κ C)).runFrom
          (ProbOracleComp.query q >>= cont) s)
        rw [Machine.runFrom_bind, Machine.runFrom_query]
        refine OracleComp.QueriesSatisfy.bind ?_ fun p => ih p.1 (hq.2 p.1) p.2
        rcases q with ⟨i, x⟩ | q
        · change OracleComp.QueriesSatisfy _
            ((fun a => (a, s)) <$> ProbOracleComp.query (Sum.inl (i, x)))
          rw [← bind_pure_comp]
          refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query ?_)
            fun _ => OracleComp.QueriesSatisfy.pure _
          cases x with
          | deal _ => trivial
          | poll => trivial
          | openReq => exact hq.1
        · exact hL (fun _ => trivial) _
  dsimp only [absorbAdversary, liftAdversary, Machine.link]
  refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun s => ?_
  rw [← bind_pure_comp Prod.fst]
  refine OracleComp.QueriesSatisfy.bind (hrun (Z κ z) (hZ κ z) s)
    fun _ => OracleComp.QueriesSatisfy.pure _

/-- **Deal-phase privacy of `fvss` under arbitrary `ExecAdversary`:** when `dealer ∉ C`,
`leak (s₀ κ) = leak (s₁ κ)`, and `body` issues no honest `.openReq` queries (`EnvNoHonestOpenReq`),
`exec` produces the exact same computation under secrets `s₀ κ` and `s₁ κ`. -/
theorem exec_fvss_dealEnv_eq {n : ℕ} {S L AdvQ AdvR : Type} (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    {C : Finset (Fin n)} (hd : dealer ∉ C) {s₀ s₁ : ℕ → S}
    (body : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR)
    (hbody : EnvNoHonestOpenReq C body) (κ : ℕ) (z : List Bool)
    (hleak : leak (s₀ κ) = leak (s₁ κ)) :
    exec (fvss n dealer S L leak).toProtocol A C (vssDealEnv dealer s₀ body) κ z =
      exec (fvss n dealer S L leak).toProtocol A C (vssDealEnv dealer s₁ body) κ z := by
  have hstep : ∀ (s : S),
      exec (fvss n dealer S L leak).toProtocol A C (vssDealEnv dealer (fun _ => s) body) κ z =
        Machine.closeProgram (Prod.fst <$>
          (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom
            (absorbAdversary C A body κ z)
            (({ corrupt := C } : VSSState n S).onInput dealer dealer (.deal s)).2) := by
    intro s
    have hinit : (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).init =
        pure ({ corrupt := C } :
          (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).State) :=
      rfl
    rw [exec_eq_exec_dummy, exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, vssDealEnv, absorbAdversary, liftAdversary]
    erw [hinit, ProbOracleComp.sample_pure, pure_bind]
    congr 1; congr 1
    erw [Machine.runFrom_bind, Machine.runFrom_sample, Machine.runFrom_bind, Machine.runFrom_sample,
      bind_map_left, bind_map_left]
    refine bind_congr fun sA => ?_
    erw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
    have hstepA : (Machine.liftRight (partySpec n (VSSInput S) (VSSOutput S)) (A κ C)).runFrom
        (do let _ ← queryParty dealer (VSSInput.deal s); body κ z) sA =
        (fun a => (a, sA)) <$> ProbOracleComp.query (.inl (dealer, VSSInput.deal s)) >>=
          fun x => (Machine.liftRight (partySpec n (VSSInput S) (VSSOutput S)) (A κ C)).runFrom
            (body κ z) x.2 := by
      rw [Machine.runFrom_bind, Machine.runFrom_query]; rfl
    erw [hstepA, bind_assoc, bind_map_left, Machine.runFrom_bind, Machine.runFrom_query,
      corruptRouter_handle_inl_of_notMem C _ hd]
    change (ProbOracleComp.sample (pure (VSSState.onInput dealer dealer (.deal s)
        { corrupt := C })) >>= fun x => _) = _
    erw [ProbOracleComp.sample_pure, pure_bind]
  change exec (fvss n dealer S L leak).toProtocol A C
      (vssDealEnv dealer (fun _ => s₀ κ) body) κ z = _
  rw [hstep (s₀ κ)]
  have hs1 : exec (fvss n dealer S L leak).toProtocol A C (vssDealEnv dealer s₁ body) κ z =
      Machine.closeProgram (Prod.fst <$>
        (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom
          (absorbAdversary C A body κ z)
          (({ corrupt := C } : VSSState n S).onInput dealer dealer (.deal (s₁ κ))).2) :=
    hstep (s₁ κ)
  rw [hs1, fvss_deal_privacy dealer leak κ C hleak (absorbAdversary C A body κ z)
    (queriesSatisfy_absorbAdversary_noHonestOpenReq C A body hbody κ z)]

/-- **Concrete `0`-error deal-phase privacy of `fvss` (`Game.IndistinguishableWithin`):**
whenever `∀ κ, leak (s₀ κ) = leak (s₁ κ)` (automatically true for `fvssHiding`) and `dealer ∉ C`,
any environment avoiding honest `.openReq` queries has distinguishing advantage `0` over
arbitrary `{Resource}`, `Within`, and `A`. -/
theorem fvss_dealPrivacy_indistinguishableWithin {n : ℕ} {S L AdvQ AdvR : Type}
    {Resource : Type*} (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    {C : Finset (Fin n)} (hd : dealer ∉ C) {s₀ s₁ : ℕ → S}
    (hleak : ∀ κ, leak (s₀ κ) = leak (s₁ κ))
    (Within : ℕ → Resource → Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR → Prop)
    (hWithin : ∀ κ r body, Within κ r body → EnvNoHonestOpenReq C body) (z : List Bool) :
    Game.IndistinguishableWithin
      (vssDealGame (fvss n dealer S L leak) dealer A C s₀ · z)
      (vssDealGame (fvss n dealer S L leak) dealer A C s₁ · z) Within (fun _ _ => 0) :=
  fun κ r body hW => by
    dsimp only [vssDealGame]
    rw [exec_fvss_dealEnv_eq dealer leak A hd body (hWithin κ r body hW) κ z (hleak κ)]
    exact (Game.advantage_self _).le

/-- Simulator mapping backdoor status `submittedLeak : Option L` via `f : L → L'`, realizing
`fvss ... (f ∘ leak)` from `fvss ... leak` (`1` external call per activation). -/
@[expose] def vssMapLeakSim {n : ℕ} {S L L' : Type} (f : L → L') :
    Adversary n (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
      (RoutedNetR (VSSOutput S) (VSSBackR n S L'))
      (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
      (RoutedNetR (VSSOutput S) (VSSBackR n S L)) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle := fun q () => do
        let r : RoutedNetR (VSSOutput S) (VSSBackR n S L) ← ProbOracleComp.query q
        let r' : RoutedNetR (VSSOutput S) (VSSBackR n S L') := match r with
          | .inl out => .inl out
          | .inr (.status st) => .inr (.status { st with submittedLeak := st.submittedLeak.map f })
          | .inr .ack => .inr .ack
        pure (r', PUnit.unit) }

/-- `vssMapLeakSim f` has constant per-activation call budget `1`. -/
theorem vssMapLeakSim_polyBounded {n : ℕ} {S L L' : Type} (f : L → L') :
    (vssMapLeakSim (n := n) (S := S) f).PolyBounded 1 := fun _ _ => by
  simp only [Polynomial.eval_one]
  refine ⟨(OracleComp.IsCostBounded.pure _ 0).mono (by simp), fun q () => ?_⟩
  dsimp only [vssMapLeakSim, ProbOracleComp.query, StateT.run]
  refine OracleComp.IsCostBounded.bind (m := 0)
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)) fun r => ?_
  rcases r with _ | (_ | _) <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem vssMapLeakSim_intertwine_step {n : ℕ} {S L L' : Type} (dealer : Fin n)
    (leak : S → L) (f : L → L') (C : Finset (Fin n)) (κ : ℕ)
    (q : Fin n × VSSInput S ⊕ RoutedNetQ n (VSSInput S) (VSSBackQ n S))
    (s₁ : (corruptRouter C ((fvss n dealer S L' (fun s => f (leak s))).toProtocol κ C)).State)
    (s₂ : (execMachine (fvss n dealer S L leak).toProtocol (vssMapLeakSim f) κ C).State)
    (k₁ k₂ : protocolSpec n (VSSInput S) (VSSOutput S)
        (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
        (RoutedNetR (VSSOutput S) (VSSBackR n S L')) q × _ → ProbOracleComp OracleSpec.empty Bool)
    (_ : True) (hrel : s₁ = s₂.2)
    (hcont : ∀ r s₁' s₂', s₁' = s₂'.2 → k₁ (r, s₁') = k₂ (r, s₂')) :
    ((corruptRouter C ((fvss n dealer S L' (fun s => f (leak s))).toProtocol κ C)).handle q).run
        s₁ >>= k₁ =
      ((execMachine (fvss n dealer S L leak).toProtocol (vssMapLeakSim f) κ C).handle q).run
        s₂ >>= k₂ := by
  rcases s₂ with ⟨u, s₂'⟩
  change VSSState n S at s₁
  subst hrel
  rcases q with ⟨i, x⟩ | netq
  · by_cases hi : i ∈ C
    · erw [corruptRouter_handle_inl_of_mem C _ hi, execMachine_handle_inl_of_mem _ _ κ C hi,
        StateT.run_pure, StateT.run_pure, pure_bind, pure_bind]
      exact hcont none s₁ (u, s₁) rfl
    · erw [corruptRouter_handle_inl_of_notMem C _ hi, execMachine_handle_inl_of_notMem _ _ κ C hi]
      dsimp only [corruptRouter, IdealFunctionality.toProtocol, fvss, StateT.run] at *
      simp only [ProbOracleComp.sample_pure, map_pure]
      erw [pure_bind, pure_bind]
      exact hcont _ _ _ rfl
  · erw [execMachine_handle_inr]
    dsimp only [vssMapLeakSim, liftNet]
    erw [Machine.liftRightProgram_bind, Machine.runFrom_bind,
      Machine.liftRightProgram_query, Machine.runFrom_query]
    rcases netq with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ C
      · erw [corruptRouter_handle_inr_inl_of_mem C _ hi,
          corruptRouter_handle_inr_inl_of_mem C _ hi, StateT.run_map, StateT.run_map]
        dsimp only [corruptRouter, IdealFunctionality.toProtocol, fvss, StateT.run] at *
        simp only [ProbOracleComp.sample_pure, map_pure, Machine.liftRightProgram_pure,
          Machine.runFrom_pure]
        erw [pure_bind, pure_bind]
        exact hcont _ _ _ rfl
      · erw [corruptRouter_handle_inr_inl_of_notMem C _ hi,
          corruptRouter_handle_inr_inl_of_notMem C _ hi, StateT.run_pure]
        dsimp only [corruptRouter, IdealFunctionality.toProtocol, fvss] at *
        simp only [Machine.liftRightProgram_pure, Machine.runFrom_pure]
        erw [pure_bind, pure_bind]
        exact hcont (.inl none) s₁ (PUnit.unit, s₁) rfl
    · erw [corruptRouter_handle_inr_inr, corruptRouter_handle_inr_inr,
        StateT.run_map, StateT.run_map]
      dsimp only [corruptRouter, IdealFunctionality.toProtocol, fvss, StateT.run] at *
      simp only [ProbOracleComp.sample_pure, map_pure, Machine.liftRightProgram_pure,
        Machine.runFrom_pure]
      erw [pure_bind, pure_bind]
      cases bq with
      | poll =>
        dsimp only [VSSState.onBackdoor, VSSState.status] at *
        simp only [Option.map_map]
        exact hcont _ s₁ (PUnit.unit, s₁) rfl
      | finalizeDeal =>
        dsimp only [VSSState.onBackdoor] at *
        cases s₁.submitted with
        | none => exact hcont (.inr .ack) _ (PUnit.unit, _) rfl
        | some _ => split_ifs <;> exact hcont (.inr .ack) _ (PUnit.unit, _) rfl
      | corruptDeal _ | deliverDeal _ =>
        dsimp only [VSSState.onBackdoor] at *
        split_ifs <;> exact hcont (.inr .ack) _ (PUnit.unit, _) rfl
      | deliverOpen _ =>
        dsimp only [VSSState.onBackdoor] at *
        rcases s₁.dealOutcome with _ | (_ | _)
        · exact hcont (.inr .ack) _ (PUnit.unit, _) rfl
        · exact hcont (.inr .ack) _ (PUnit.unit, _) rfl
        · split_ifs <;> exact hcont (.inr .ack) _ (PUnit.unit, _) rfl

/-- **Leakage-lattice `UC.EmulatesWithin`:** any `fvss` with coarsened leakage `f ∘ leak`
(including `fvssHiding`, where `f := fun _ => ()`) UC-emulates `fvss ... leak` (including
`fvssCommitted`) with simulator overhead `2 * Polynomial.X + 1` and exact error `0`. -/
theorem fvss_mapLeak_emulatesWithin {n : ℕ} {S L L' : Type} (dealer : Fin n)
    (leak : S → L) (f : L → L') :
    EmulatesWithin
      (fvss n dealer S L' (fun s => f (leak s))).toProtocol
      (fvss n dealer S L leak).toProtocol
      (2 * Polynomial.X + 1) (fun _ _ _ => 0) := by
  intro AdvQ AdvR A pA hA
  refine ⟨compSim (vssMapLeakSim f) A, pA * (1 + 1) + 1,
    compSim_polyBounded (vssMapLeakSim_polyBounded f) hA,
    fun κ => by simp [Polynomial.eval_mul, Polynomial.eval_add, mul_comm], fun C Z _ _ κ z => ?_⟩
  rw [advantage, exec_compSim]
  suffices h : exec (fvss n dealer S L' (fun s => f (leak s))).toProtocol A C Z κ z =
      exec (fvss n dealer S L leak).toProtocol (vssMapLeakSim f) C (absorbAdversary C A Z) κ z by
    rw [h, Game.advantage_self]
  have hinit₂ : (execMachine (fvss n dealer S L leak).toProtocol (vssMapLeakSim f) κ C).init =
      pure ((PUnit.unit, ({ corrupt := C } : VSSState n S)) :
        (execMachine (fvss n dealer S L leak).toProtocol (vssMapLeakSim f) κ C).State) := by
    simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, vssMapLeakSim,
      corruptRouter, IdealFunctionality.toProtocol, fvss]
  rw [exec_eq_exec_dummy _ A, exec_dummyAdversary]
  dsimp only [exec, Machine.run, Machine.link]
  erw [show (corruptRouter C ((fvss n dealer S L' (fun s => f (leak s))).toProtocol κ C)).init =
      pure { corrupt := C } from rfl, hinit₂, ProbOracleComp.sample_pure,
    ProbOracleComp.sample_pure, pure_bind, pure_bind]
  congr 1
  erw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  exact Machine.runFrom_intertwine
    (corruptRouter C ((fvss n dealer S L' (fun s => f (leak s))).toProtocol κ C))
    (execMachine (fvss n dealer S L leak).toProtocol (vssMapLeakSim f) κ C)
    (fun _ => True) (fun s₀ s₁ => s₀ = s₁.2) (absorbAdversary C A Z κ z)
    (.of_forall (fun q => by cases q <;> trivial) _) _ (PUnit.unit, { corrupt := C }) rfl
    (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl)
    (vssMapLeakSim_intertwine_step dealer leak f C κ)

/-! ### Sharp `= 1` deal-leakage and honest-open privacy breaks -/

/-- `1`-call body polling backdoor status and checking `submittedLeak = some (target κ)`.
Together with `vssDealEnv`, `vssDealEnv dealer s (vssDealLeakBody target)` is `2` calls. -/
@[expose] def vssDealLeakBody {n : ℕ} {S L : Type} [DecidableEq L] (target : ℕ → L) :
    Environment n (VSSInput S) (VSSOutput S) (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
      (RoutedNetR (VSSOutput S) (VSSBackR n S L)) :=
  fun κ _ => do
    let r ← queryAdv (.inr .poll)
    match r with
    | .inr (.status st) => return decide (st.submittedLeak = some (target κ))
    | _ => return false

private theorem isQueryBounded_vssDealEnv {n : ℕ} {S AdvQ AdvR : Type} (dealer : Fin n)
    (s : ℕ → S) (body : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) {m : ℕ}
    (hbody : ∀ κ z, OracleComp.IsQueryBounded (body κ z) m) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (vssDealEnv dealer s body κ z) (1 + m) := by
  dsimp only [vssDealEnv, queryParty, ProbOracleComp.query]
  exact OracleComp.IsCostBounded.bind (m := m)
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _) fun _ => hbody κ z

/-- `vssDealEnv dealer s (vssDealLeakBody target)` makes at most `2` calls and avoids honest
`.openReq`. -/
theorem vssDealLeakAttack_spec {n : ℕ} {S L : Type} [DecidableEq L] (dealer : Fin n)
    (s : ℕ → S) (target : ℕ → L) (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (vssDealEnv dealer s (vssDealLeakBody target) κ z) 2 ∧
      EnvNoHonestOpenReq C (vssDealLeakBody (n := n) (S := S) target) := by
  refine ⟨isQueryBounded_vssDealEnv dealer s (vssDealLeakBody target) (m := 1) (fun _ _ => ?_) κ z,
    fun _ _ => ?_⟩
  · dsimp only [vssDealLeakBody, queryAdv, ProbOracleComp.query]
    refine OracleComp.IsCostBounded.bind (m := 0)
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _) fun r => ?_
    rcases r with _ | (_ | _) <;> exact .pure _ 0
  · dsimp only [vssDealLeakBody, queryAdv, ProbOracleComp.query]
    refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query (by trivial))
      fun r => ?_
    rcases r with _ | (_ | _) <;> exact .pure _

private theorem eval_vssDealGame_dealLeakBody {n : ℕ} {S L : Type} [DecidableEq L]
    (dealer : Fin n) (leak : S → L) {C : Finset (Fin n)} (hd : dealer ∉ C)
    (s : ℕ → S) (target : ℕ → L) (z : List Bool) (κ : ℕ) :
    vssDealGame (fvss n dealer S L leak) dealer (dummyAdversary n _ _) C s
      (vssDealLeakBody target) z κ =
      PMF.pure (decide (some (leak (s κ)) = some (target κ))) := by
  have hinit : (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).init.eval =
      PMF.pure ({ corrupt := C } :
        (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).State) := ProbComp.eval_pure _
  dsimp only [vssDealGame, ucGame]
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, hinit]
  dsimp only [vssDealEnv, vssDealLeakBody, queryParty, queryAdv]
  erw [PMF.pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    corruptRouter_handle_inl_of_notMem C _ hd]
  change (Machine.closeEval (ProbOracleComp.sample (pure _) >>= fun x => _)).map Prod.fst = _
  erw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    corruptRouter_handle_inr_inr, StateT.run_map, Machine.closeEval_bind,
    Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map,
    PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp [IdealFunctionality.toProtocol, fvss, VSSState.onInput, VSSState.onBackdoor, VSSState.status]

/-- **Sharpness of deal-phase leakage:** whenever `leak (s₀ κ) ≠ leak (s₁ κ)`, the `2`-call
environment distinguishes `s₀` from `s₁` against `fvss` and `dummyAdversary` with exact
advantage `1`. -/
theorem advantage_fvss_dealLeakBody_eq_one {n : ℕ} {S L : Type} [DecidableEq L]
    (dealer : Fin n) (leak : S → L) {C : Finset (Fin n)} (hd : dealer ∉ C)
    (s₀ s₁ : ℕ → S) (z : List Bool) (κ : ℕ) (hne : leak (s₀ κ) ≠ leak (s₁ κ)) :
    Game.advantage
      (vssDealGame (fvss n dealer S L leak) dealer (dummyAdversary n _ _) C s₀
        (vssDealLeakBody (fun k => leak (s₀ k))) z κ)
      (vssDealGame (fvss n dealer S L leak) dealer (dummyAdversary n _ _) C s₁
        (vssDealLeakBody (fun k => leak (s₀ k))) z κ) = 1 := by
  rw [eval_vssDealGame_dealLeakBody dealer leak hd s₀ _ z κ,
    eval_vssDealGame_dealLeakBody dealer leak hd s₁ _ z κ]
  simp [hne.symm, Game.advantage_pure_false, Game.succProbability]

/-- **Non-realization lower bound (`fvss` vs `fvssHiding`):** whenever `leak (s₀ κ) ≠ leak (s₁ κ)`,
the `2`-call leakage check sums to at least `1` against ANY simulator `S` for `fvssHiding`,
refuting `EmulatesWithin` below error `1 / 2`. -/
theorem one_le_sum_advantage_fvss_vs_fvssHiding {n : ℕ} {S L : Type} [DecidableEq L]
    (dealer : Fin n) (leak : S → L) {C : Finset (Fin n)} (hd : dealer ∉ C)
    (s₀ s₁ : ℕ → S)
    (S_sim : Adversary n (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
      (RoutedNetR (VSSOutput S) (VSSBackR n S L))
      (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
      (RoutedNetR (VSSOutput S) (VSSBackR n S Unit)))
    (z : List Bool) (κ : ℕ) (hne : leak (s₀ κ) ≠ leak (s₁ κ)) :
    1 ≤
      advantage (fvss n dealer S L leak).toProtocol (fvssHiding n dealer S).toProtocol
        (dummyAdversary n _ _) S_sim C
        (vssDealEnv dealer s₀ (vssDealLeakBody (fun k => leak (s₀ k)))) κ z +
      advantage (fvss n dealer S L leak).toProtocol (fvssHiding n dealer S).toProtocol
        (dummyAdversary n _ _) S_sim C
        (vssDealEnv dealer s₁ (vssDealLeakBody (fun k => leak (s₀ k)))) κ z := by
  let env₀ := vssDealEnv dealer s₀ (vssDealLeakBody (fun k => leak (s₀ k)))
  let env₁ := vssDealEnv dealer s₁ (vssDealLeakBody (fun k => leak (s₀ k)))
  have h1 : Game.advantage
      (exec (fvss n dealer S L leak).toProtocol (dummyAdversary n _ _) C env₀ κ z).eval
      (exec (fvss n dealer S L leak).toProtocol (dummyAdversary n _ _) C env₁ κ z).eval = 1 :=
    advantage_fvss_dealLeakBody_eq_one dealer leak hd s₀ s₁ z κ hne
  have hid : exec (fvssHiding n dealer S).toProtocol S_sim C
      (vssDealEnv dealer s₀ (vssDealLeakBody (fun k => leak (s₀ k)))) κ z =
      exec (fvssHiding n dealer S).toProtocol S_sim C
        (vssDealEnv dealer s₁ (vssDealLeakBody (fun k => leak (s₀ k)))) κ z :=
    exec_fvss_dealEnv_eq dealer (fun _ => ()) S_sim hd _
      (vssDealLeakAttack_spec dealer s₀ (fun k => leak (s₀ k)) C κ z).2 κ z rfl
  calc 1 = Game.advantage
          (exec (fvss n dealer S L leak).toProtocol (dummyAdversary n _ _) C env₀ κ z).eval
          (exec (fvss n dealer S L leak).toProtocol (dummyAdversary n _ _) C env₁ κ z).eval :=
        h1.symm
    _ ≤ Game.advantage
          (exec (fvss n dealer S L leak).toProtocol (dummyAdversary n _ _) C env₀ κ z).eval
          (exec (fvssHiding n dealer S).toProtocol S_sim C env₀ κ z).eval +
        Game.advantage
          (exec (fvssHiding n dealer S).toProtocol S_sim C env₀ κ z).eval
          (exec (fvss n dealer S L leak).toProtocol (dummyAdversary n _ _) C env₁ κ z).eval :=
      Game.advantage_triangle _ _ _
    _ = _ := by
      simp only [advantage, env₀, env₁]
      rw [hid, Game.advantage_comm (exec (fvssHiding n dealer S).toProtocol S_sim C _ κ z).eval]

/-- `4`-call body environment triggering one honest `.openReq` after dealing and checking
`openedSecret = some (target κ)` via backdoor `.poll` (`5` total calls inside `vssDealEnv`). -/
@[expose] def vssOpenBody {S L : Type} [DecidableEq S] (target : ℕ → S) :
    Environment 2 (VSSInput S) (VSSOutput S) (RoutedNetQ 2 (VSSInput S) (VSSBackQ 2 S))
      (RoutedNetR (VSSOutput S) (VSSBackR 2 S L)) :=
  fun κ _ => do
    let _ ← queryAdv (.inr .finalizeDeal)
    let _ ← queryAdv (.inr (.deliverDeal 1))
    let _ ← queryParty 1 .openReq
    let r ← queryAdv (.inr .poll)
    match r with
    | .inr (.status st) => return decide (st.openedSecret = some (target κ))
    | _ => return false

/-- `vssDealEnv 0 s (vssOpenBody target)` makes at most `5` calls. -/
theorem vssOpenBody_isQueryBounded {S L : Type} [DecidableEq S] (s target : ℕ → S)
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (vssDealEnv 0 s (vssOpenBody (L := L) target) κ z) 5 := by
  refine isQueryBounded_vssDealEnv 0 s (vssOpenBody (L := L) target) (m := 4) (fun _ _ => ?_) κ z
  dsimp only [vssOpenBody, queryParty, queryAdv, ProbOracleComp.query]
  refine OracleComp.IsCostBounded.bind (m := 3)
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _) fun _ => ?_
  refine OracleComp.IsCostBounded.bind (m := 2)
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _) fun _ => ?_
  refine OracleComp.IsCostBounded.bind (m := 1)
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _) fun _ => ?_
  refine OracleComp.IsCostBounded.bind (m := 0)
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _) fun r => ?_
  rcases r with _ | (_ | _) <;> exact .pure _ 0

private theorem eval_vssDealGame_openBody {S L : Type} [DecidableEq S] (leak : S → L)
    (s target : ℕ → S) (z : List Bool) (κ : ℕ) :
    vssDealGame (fvss 2 0 S L leak) 0 (dummyAdversary 2 _ _) ∅ s (vssOpenBody target) z κ =
      PMF.pure (decide (some (s κ) = some (target κ))) := by
  have hinit : (corruptRouter ∅ ((fvss 2 0 S L leak).toProtocol κ ∅)).init.eval =
      PMF.pure ({ corrupt := ∅ } :
        (corruptRouter ∅ ((fvss 2 0 S L leak).toProtocol κ ∅)).State) := ProbComp.eval_pure _
  dsimp only [vssDealGame, ucGame]
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, hinit]
  dsimp only [vssDealEnv, vssOpenBody, queryParty, queryAdv]
  erw [PMF.pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty 0)]
  change (Machine.closeEval (ProbOracleComp.sample (pure _) >>= fun x => _)).map Prod.fst = _
  erw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    corruptRouter_handle_inr_inr, StateT.run_map]
  dsimp only [IdealFunctionality.toProtocol, fvss, StateT.run]
  erw [ProbOracleComp.sample_pure, map_pure, pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
  dsimp only [IdealFunctionality.toProtocol, fvss, StateT.run]
  erw [ProbOracleComp.sample_pure, map_pure, pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query,
    corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty 1)]
  change (Machine.closeEval (ProbOracleComp.sample (pure _) >>= fun x => _)).map Prod.fst = _
  erw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    corruptRouter_handle_inr_inr, StateT.run_map]
  dsimp only [IdealFunctionality.toProtocol, fvss, StateT.run]
  erw [Machine.closeEval_bind,
    Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map,
    PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp [VSSState.onInput, VSSState.onBackdoor, VSSState.status]

/-- **Sharpness of `NoHonestOpenReq`:** issuing a single honest `.openReq` breaks deal-phase
privacy even of `fvssHiding` with exact advantage `1` whenever `s₀ κ ≠ s₁ κ`. -/
theorem advantage_fvss_openBody_eq_one {S L : Type} [DecidableEq S] (leak : S → L)
    (s₀ s₁ : ℕ → S) (z : List Bool) (κ : ℕ) (hne : s₀ κ ≠ s₁ κ) :
    Game.advantage
      (vssDealGame (fvss 2 0 S L leak) 0 (dummyAdversary 2 _ _) ∅ s₀ (vssOpenBody s₀) z κ)
      (vssDealGame (fvss 2 0 S L leak) 0 (dummyAdversary 2 _ _) ∅ s₁ (vssOpenBody s₀) z κ) = 1 := by
  rw [eval_vssDealGame_openBody leak s₀ s₀ z κ, eval_vssDealGame_openBody leak s₁ s₀ z κ]
  simp [hne.symm, Game.advantage_pure_false, Game.succProbability]

end Cslib.Crypto.Protocols.UC
