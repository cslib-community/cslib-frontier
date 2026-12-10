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

Original library infrastructure (no cited theorem) lifting the deal-consistency, reconstruction
agreement, honest-dealer validity, and deal-phase privacy properties of `fvss`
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
  extends the `fvss` state with a history of the `.poll` replies delivered to parties and monitors
  three properties: deal-phase consistency (no party sees `.aborted` while another sees `.dealt`
  or `.reconstructed _`), reconstruction agreement (no two `.reconstructed` replies differ), and
  honest-dealer validity (with `dealer ∉ C`, no `.poll` reply is `.aborted` or reconstructs a value
  other than the submission). The latch facts come from `vssStepRel_onInput` and
  `vssStepRel_onBackdoor` in `VSS.lean`. In `.strict` mode, `exec_fvssAudit_strict_eq_fvss` gives
  identical `exec` distributions to `fvss`, and `fvss_consistency_succWithin`,
  `fvss_agreement_succWithin`, and `fvss_validity_succWithin` hold with error `0` over arbitrary
  `{Resource : Type*}`, `Within`, `A`, `C`, `env`, and `aux`.
* **Deal-phase privacy (shared core):** `fvss_dealPrivacy_eq` is the pointwise core: for every
  adversary and every environment whose run at the chosen `(κ, z)` satisfies `NoHonestOpenReq C`
  (constraining all syntactic continuations in the program tree not to issue `.openReq` to an
  honest party), the post-deal functionality `fvssAfterDeal` gives the same execution for dealer
  submissions with equal leakage. The query condition is transported through `liftAdversary` by
  `queriesSatisfy_liftAdversary_runFrom` (`Execution.lean`). `exec_fvss_dealEnv_eq` reduces the
  explicit `.deal` prefix to this core for an honest dealer, while for a corrupt dealer the prefix
  is discarded and the executions coincide for arbitrary secrets.
* **Leakage-lattice emulation:** `fvss_mapLeak_emulatesWithin` proves `UC.EmulatesWithin` with error
  `0` whenever one leakage map factors through another (`f ∘ leak`); only the backdoor `.poll`
  reply depends on the leakage map.
* **Sharpness via exact `= 1` attacks:** The `.equivocating` and `.forgeValid` audit modes,
  non-constant deal leakage `leak s₀ ≠ leak s₁`, and a single honest `.openReq` query (`s₀ ≠ s₁`)
  yield explicit query-bounded witness environments (`5`, `7`, `4`, `2`, and `5` calls) with exact
  success probability or advantage `1` (and `1 ≤ adv₀ + adv₁` against any `fvssHiding`
  simulator). These certify the witness budgets only; no lower bound over smaller budgets is
  claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VSSAuditMode`, `Cslib.Crypto.Protocols.UC.fvssAudit`:
  ghost-monitored audit functionality and its mutant modes.
* `Cslib.Crypto.Protocols.UC.vssConsistencyGame`, `Cslib.Crypto.Protocols.UC.vssAgreementGame`,
  `Cslib.Crypto.Protocols.UC.vssValidityGame`: concrete UC safety audit `Game`s.
* `Cslib.Crypto.Protocols.UC.vssConsistAttack`, `Cslib.Crypto.Protocols.UC.vssAgreeAttack`,
  `Cslib.Crypto.Protocols.UC.vssValidAttack`: `5`-, `7`-, and `4`-call safety attack environments.
* `Cslib.Crypto.Protocols.UC.fvssAfterDeal`, `Cslib.Crypto.Protocols.UC.vssDealEnv`,
  `Cslib.Crypto.Protocols.UC.vssDealGame`, `Cslib.Crypto.Protocols.UC.vssDealLeakBody`,
  `Cslib.Crypto.Protocols.UC.vssOpenBody`: preloaded functionality, challenge environment and
  game, and the `2`- / `5`-call privacy separation bodies.

## Main results

* `Cslib.Crypto.Protocols.UC.fvssAudit_polyBounded`,
  `Cslib.Crypto.Protocols.UC.exec_fvssAudit_strict_eq_fvss`: `0`-call budget of `fvssAudit` and
  exact `exec` equivalence between `fvssAudit .strict` and `fvss`.
* `Cslib.Crypto.Protocols.UC.fvss_consistency_succWithin`,
  `Cslib.Crypto.Protocols.UC.fvss_agreement_succWithin`,
  `Cslib.Crypto.Protocols.UC.fvss_validity_succWithin`: unconditional `0`-error safety bounds.
* `Cslib.Crypto.Protocols.UC.succProbability_vssConsistencyGame_equivocating_eq_one`,
  `Cslib.Crypto.Protocols.UC.succProbability_vssAgreementGame_equivocating_eq_one`,
  `Cslib.Crypto.Protocols.UC.succProbability_vssValidityGame_forgeValid_eq_one`: exact `= 1`
  query-bounded safety breaks.
* `Cslib.Crypto.Protocols.UC.fvss_dealPrivacy_eq`,
  `Cslib.Crypto.Protocols.UC.fvssAfterDeal_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.exec_fvss_dealEnv_eq`,
  `Cslib.Crypto.Protocols.UC.fvss_dealPrivacy_indistinguishableWithin`: `0`-error deal-phase privacy
  for the preloaded and the explicitly prefixed executions.
* `Cslib.Crypto.Protocols.UC.fvss_mapLeak_emulatesWithin`: leakage-lattice `UC.EmulatesWithin`.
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
private structure VSSAuditState (n : ℕ) (S : Type) : Type where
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

private def VSSAuditState.onInput {n : ℕ} {S : Type} [DecidableEq S]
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

private def VSSAuditState.onBackdoor {n : ℕ} {S L : Type}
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
def fvssAudit {S L : Type} [DecidableEq S]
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

/-- **Faithfulness of `fvssAudit .strict` to `fvss`:** executing `fvssAudit` in `.strict` mode
yields the exact same `exec` distribution as `fvss` for every `A`, `C`, `Z`, `κ`, and `z`. -/
theorem exec_fvssAudit_strict_eq_fvss {n : ℕ} {S L AdvQ AdvR : Type} [DecidableEq S]
    (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (Z : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    exec (fvssAudit .strict n dealer leak).toProtocol A C Z κ z =
      exec (fvss n dealer S L leak).toProtocol A C Z κ z := by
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
  rw [exec_eq_exec_dummy (fvssAudit .strict n dealer leak).toProtocol,
    exec_eq_exec_dummy (fvss n dealer S L leak).toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  dsimp only [Machine.run, Machine.link]
  erw [show (corruptRouter C ((fvssAudit .strict n dealer leak).toProtocol κ C)).init =
      pure { vss := { corrupt := C } } from rfl,
    show (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).init =
      pure { corrupt := C } from rfl,
    ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, pure_bind, pure_bind]
  refine congrArg Machine.closeProgram ?_
  have hmap := Machine.runFrom_map_state
    (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C))
    (corruptRouter C ((fvssAudit .strict n dealer leak).toProtocol κ C))
    VSSAuditState.vss
    (handle_corruptRouter_map_state C ((fvss n dealer S L leak).toProtocol κ C)
      ((fvssAudit .strict n dealer leak).toProtocol κ C) VSSAuditState.vss hStep)
    (absorbAdversary C A Z κ z) { vss := { corrupt := C } }
  rw [hmap, Functor.map_map]
  rfl

private noncomputable def execVSSAuditState {n : ℕ} {S L AdvQ AdvR : Type} [DecidableEq S]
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
noncomputable def vssConsistencyGame {n : ℕ} {S L AdvQ AdvR : Type} [DecidableEq S]
    (mode : VSSAuditMode) (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (test : UCTest n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ) : Game :=
  (execVSSAuditState mode dealer leak A test κ).eval.map VSSAuditState.consistencyBroken

/-- Concrete UC agreement-violation game: `true` iff two `.reconstructed` replies disagree. -/
noncomputable def vssAgreementGame {n : ℕ} {S L AdvQ AdvR : Type} [DecidableEq S]
    (mode : VSSAuditMode) (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (test : UCTest n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ) : Game :=
  (execVSSAuditState mode dealer leak A test κ).eval.map VSSAuditState.agreementBroken

/-- Concrete UC honest-dealer validity-violation game: `true` iff `dealer ∉ C` and `.poll`
delivers `.aborted` or `.reconstructed v` mismatching `submitted`. -/
noncomputable def vssValidityGame {n : ℕ} {S L AdvQ AdvR : Type} [DecidableEq S]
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

private theorem vssAuditInv_of_step {n : ℕ} {S : Type} (dealer : Fin n)
    {s : VSSAuditState n S} (hs : VSSAuditInv dealer s) {vss' : VSSState n S}
    (hrel : VSSStepRel dealer s.vss vss') : VSSAuditInv dealer { s with vss := vss' } :=
  ⟨hs.consistencyBroken_false, hs.agreementBroken_false, hs.validityBroken_false,
    fun ha => hrel.outcome_mono _ (hs.aborted_eq ha),
    fun hc => let ⟨v, hv⟩ := hs.committed_eq hc; ⟨v, hrel.outcome_mono _ hv⟩,
    fun u hu => hrel.outcome_mono _ (hs.firstOpened_eq u hu),
    fun hd => hrel.honest_outcome (hrel.honest_iff.mp hd)
      (hs.honest_outcome (hrel.honest_iff.mp hd))⟩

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
  have hstep := vssAuditInv_of_step dealer hs (vssStepRel_onInput dealer i x s.vss)
  revert hstep
  cases x with
  | deal m =>
    dsimp only [VSSAuditState.onInput, VSSState.onInput]
    split_ifs <;> exact id
  | openReq =>
    rcases hdo : s.vss.dealOutcome with _ | (_ | v) <;>
      simp only [VSSAuditState.onInput, VSSState.onInput, hdo] <;> (try split_ifs) <;> exact id
  | poll => exact fun _ => vssAuditInv_onPoll dealer i hs

private theorem vssAuditInv_onBackdoor {n : ℕ} {S L : Type}
    (dealer : Fin n) (leak : S → L) (q : VSSBackQ n S) {s : VSSAuditState n S}
    (hs : VSSAuditInv dealer s) :
    VSSAuditInv dealer (s.onBackdoor dealer leak .strict q).2 := by
  have hstep := vssAuditInv_of_step dealer hs (vssStepRel_onBackdoor dealer leak q s.vss)
  cases q <;> exact hstep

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

private theorem closeEval_runFrom_ideal_dummy_inl {n : ℕ} {In Out BackQ BackR α : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (onIn : Fin n → In → F.State → Option Out × F.State)
    (hIn : ∀ i x s, F.onInput i x s = pure (onIn i x s))
    (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C) (x : In) (s : F.State)
    (cont : Option Out →
      ProbOracleComp (execSpec n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR)) α) :
    Machine.closeEval
        ((execMachine F.toProtocol (dummyAdversary n _ _) κ C).runFrom
          (queryParty i x >>= cont) (PUnit.unit, s)) =
      Machine.closeEval
        ((execMachine F.toProtocol (dummyAdversary n _ _) κ C).runFrom
          (cont (onIn i x s).1) (PUnit.unit, (onIn i x s).2)) := by
  dsimp only [queryParty]
  refine Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ ?_
  erw [closeEval_execMachine_ideal_inl_of_notMem F (dummyAdversary n _ _) κ hi]
  change PMF.map _ ((F.onInput i x s).eval) = _
  rw [hIn, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem closeEval_runFrom_ideal_dummy_inr {n : ℕ} {In Out BackQ BackR α : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (onBack : BackQ → F.State → BackR × F.State)
    (hBack : ∀ q s, F.onBackdoor q s = pure (onBack q s))
    (κ : ℕ) (C : Finset (Fin n)) (q : BackQ) (s : F.State)
    (cont : RoutedNetR Out BackR →
      ProbOracleComp (execSpec n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR)) α) :
    Machine.closeEval
        ((execMachine F.toProtocol (dummyAdversary n _ _) κ C).runFrom
          (queryAdv (.inr q) >>= cont) (PUnit.unit, s)) =
      Machine.closeEval
        ((execMachine F.toProtocol (dummyAdversary n _ _) κ C).runFrom
          (cont (Sum.inr (onBack q s).1)) (PUnit.unit, (onBack q s).2)) := by
  dsimp only [queryAdv]
  refine Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ ?_
  erw [closeEval_execMachine_ideal_inr F (dummyAdversary n _ _) κ C (.inr q) PUnit.unit s]
  change (ProbOracleComp.runWith (idealNetOracle F C)
    ((fun r => (r, PUnit.unit)) <$> ProbOracleComp.query (.inr q)) s).map _ = _
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, idealNetOracle_inr]
  change (PMF.map _ (PMF.map _ ((F.onBackdoor q s).eval))).map _ = _
  erw [hBack, ProbComp.eval_pure, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  rfl

private theorem closeEval_runFrom_ideal_dummy_pure {n : ℕ} {In Out BackQ BackR α : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    (a : α) (s : F.State) :
    Machine.closeEval
        ((execMachine F.toProtocol (dummyAdversary n _ _) κ C).runFrom
          (pure a) (PUnit.unit, s)) = PMF.pure (a, (PUnit.unit, s)) := by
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
  erw [closeEval_runFrom_ideal_dummy_inr _ _ (fun _ _ => rfl),
    closeEval_runFrom_ideal_dummy_inr _ _ (fun _ _ => rfl),
    closeEval_runFrom_ideal_dummy_inl _ _ (fun _ _ _ => rfl) (hi := h1),
    closeEval_runFrom_ideal_dummy_inr _ _ (fun _ _ => rfl),
    closeEval_runFrom_ideal_dummy_inl _ _ (fun _ _ _ => rfl) (hi := h1),
    closeEval_runFrom_ideal_dummy_pure]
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
  erw [closeEval_runFrom_ideal_dummy_inr _ _ (fun _ _ => rfl),
    closeEval_runFrom_ideal_dummy_inr _ _ (fun _ _ => rfl),
    closeEval_runFrom_ideal_dummy_inl _ _ (fun _ _ _ => rfl) (hi := h1),
    closeEval_runFrom_ideal_dummy_inr _ _ (fun _ _ => rfl),
    closeEval_runFrom_ideal_dummy_inl _ _ (fun _ _ _ => rfl) (hi := h1),
    closeEval_runFrom_ideal_dummy_inr _ _ (fun _ _ => rfl),
    closeEval_runFrom_ideal_dummy_inl _ _ (fun _ _ _ => rfl) (hi := h1),
    closeEval_runFrom_ideal_dummy_pure]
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
  erw [closeEval_runFrom_ideal_dummy_inl _ _ (fun _ _ _ => rfl) (hi := h0),
    closeEval_runFrom_ideal_dummy_inr _ _ (fun _ _ => rfl),
    closeEval_runFrom_ideal_dummy_inr _ _ (fun _ _ => rfl),
    closeEval_runFrom_ideal_dummy_inl _ _ (fun _ _ _ => rfl) (hi := h1),
    closeEval_runFrom_ideal_dummy_pure]
  erw [PMF.pure_map, PMF.pure_map]
  simp [VSSAuditState.onBackdoor, VSSAuditState.onInput, VSSState.onBackdoor, VSSState.onInput,
    VSSState.partyView, Game.succProbability]

/-! ### Deal-phase privacy and leakage-lattice `EmulatesWithin` -/

/-- Post-deal `fvss` functionality, initialized right after dealer `dealer` submits `s`. -/
@[expose] def fvssAfterDeal (n : ℕ) (dealer : Fin n) (S L : Type) (leak : S → L) (s : S) :
    IdealFunctionality n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) :=
  { fvss n dealer S L leak with
    init := fun _ C => pure (VSSState.onInput dealer dealer (.deal s) { corrupt := C }).2 }

/-- Deal-phase challenge environment: `dealer` submits `s κ`, then `body κ z` interacts. -/
@[expose] def vssDealEnv {n : ℕ} {S AdvQ AdvR : Type} (dealer : Fin n) (s : ℕ → S)
    (body : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) :
    Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR :=
  fun κ z => do
    let _ ← queryParty dealer (.deal (s κ))
    body κ z

/-- Deal-phase privacy `Game` for a VSS functionality: `ucGame` on the test
`⟨C, vssDealEnv dealer s body, z⟩`. -/
@[expose] noncomputable def vssDealGame {n : ℕ} {S L AdvQ AdvR : Type}
    (F : IdealFunctionality n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L))
    (dealer : Fin n) (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L)
      AdvQ AdvR)
    (C : Finset (Fin n)) (s : ℕ → S)
    (body : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) (z : List Bool) (κ : ℕ) : Game :=
  ucGame F.toProtocol A ⟨C, vssDealEnv dealer s body, z⟩ κ

private theorem queriesSatisfy_absorbAdversary_noHonestOpenReq {n : ℕ} {S L AdvQ AdvR : Type}
    (C : Finset (Fin n))
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (Z : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C) (Z κ z)) :
    ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C) (absorbAdversary C A Z κ z) := by
  dsimp only [absorbAdversary, Machine.link]
  refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun s => ?_
  rw [← bind_pure_comp Prod.fst]
  refine OracleComp.QueriesSatisfy.bind ?_ fun _ => OracleComp.QueriesSatisfy.pure _
  exact queriesSatisfy_liftAdversary_runFrom (A κ C) (Q := NoHonestOpenReq C)
    (fun ⟨i, x⟩ h => by cases x <;> trivial) (fun _ => trivial) (Z κ z) hZ s

private theorem exec_fvssAfterDeal_eq {n : ℕ} {S L AdvQ AdvR : Type} (dealer : Fin n)
    (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ)
    (z : List Bool) (s : S) :
    exec (fvssAfterDeal n dealer S L leak s).toProtocol A C Z κ z =
      Machine.closeProgram (Prod.fst <$>
        (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom
          (absorbAdversary C A Z κ z)
          (({ corrupt := C } : VSSState n S).onInput dealer dealer (.deal s)).2) := by
  have hinit : (corruptRouter C ((fvssAfterDeal n dealer S L leak s).toProtocol κ C)).init =
      pure (({ corrupt := C } : VSSState n S).onInput dealer dealer (.deal s)).2 := rfl
  rw [exec_eq_exec_dummy, exec_dummyAdversary]
  dsimp only [Machine.run, Machine.link]
  erw [hinit, ProbOracleComp.sample_pure, pure_bind]
  rfl

/-- **Pointwise deal privacy of `fvss`:** for every adversary `A`, corruption set `C`, and
environment `Z` whose syntactic program tree at `(κ, z)` satisfies `NoHonestOpenReq C` (every
syntactic continuation avoids honest `.openReq` queries), post-deal executions (`fvssAfterDeal`)
from dealer submissions with equal leakage coincide. This holds whether or not the dealer is
corrupt, since the submission is already preloaded. -/
theorem fvss_dealPrivacy_eq {n : ℕ} {S L AdvQ AdvR : Type} (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {s₁ s₂ : S} (hleak : leak s₁ = leak s₂)
    (hZ : ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C) (Z κ z)) :
    exec (fvssAfterDeal n dealer S L leak s₁).toProtocol A C Z κ z =
      exec (fvssAfterDeal n dealer S L leak s₂).toProtocol A C Z κ z := by
  rw [exec_fvssAfterDeal_eq, exec_fvssAfterDeal_eq, fvss_deal_privacy dealer leak κ C hleak _
    (queriesSatisfy_absorbAdversary_noHonestOpenReq C A Z κ z hZ)]

/-- Concrete `0`-advantage deal privacy of the preloaded functionality `fvssAfterDeal` for every
adversary `A` and every test whose syntactic environment program avoids honest `.openReq`
queries. -/
theorem fvssAfterDeal_indistinguishableWithin {n : ℕ} {S L AdvQ AdvR : Type}
    {Resource : Type*} (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    {s₁ s₂ : S} (hleak : leak s₁ = leak s₂) :
    Game.IndistinguishableWithin
      (ucGame (fvssAfterDeal n dealer S L leak s₁).toProtocol A)
      (ucGame (fvssAfterDeal n dealer S L leak s₂).toProtocol A)
      (fun κ (_ : Resource) test => ProbOracleComp.QueriesSatisfy
        (NoHonestOpenReq test.corrupted) (test.env κ test.aux))
      (fun _ _ => 0) := by
  intro κ _ test hnoOpen
  simp only [ucGame]
  rw [fvss_dealPrivacy_eq dealer leak A test.corrupted test.env κ test.aux hleak hnoOpen,
    Game.advantage_self]

private theorem exec_fvss_dealEnv_eq_afterDeal {n : ℕ} {S L AdvQ AdvR : Type} (dealer : Fin n)
    (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    {C : Finset (Fin n)} (hd : dealer ∉ C) (s : ℕ → S)
    (body : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fvss n dealer S L leak).toProtocol A C (vssDealEnv dealer s body) κ z =
      exec (fvssAfterDeal n dealer S L leak (s κ)).toProtocol A C body κ z := by
  rw [exec_fvssAfterDeal_eq]
  change exec (fvss n dealer S L leak).toProtocol A C
      (vssDealEnv dealer (fun _ => s κ) body) κ z = _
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
      (do let _ ← queryParty dealer (VSSInput.deal (s κ)); body κ z) sA =
      (fun a => (a, sA)) <$> ProbOracleComp.query (.inl (dealer, VSSInput.deal (s κ))) >>=
        fun x => (Machine.liftRight (partySpec n (VSSInput S) (VSSOutput S)) (A κ C)).runFrom
          (body κ z) x.2 := by
    rw [Machine.runFrom_bind, Machine.runFrom_query]; rfl
  erw [hstepA, bind_assoc, bind_map_left, Machine.runFrom_bind, Machine.runFrom_query,
    corruptRouter_handle_inl_of_notMem C _ hd]
  change (ProbOracleComp.sample (pure (VSSState.onInput dealer dealer (.deal (s κ))
      { corrupt := C })) >>= fun x => _) = _
  erw [ProbOracleComp.sample_pure, pure_bind]

private theorem exec_fvss_dealEnv_of_mem {n : ℕ} {S L AdvQ AdvR : Type} (dealer : Fin n)
    (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    {C : Finset (Fin n)} (hd : dealer ∈ C) (s : ℕ → S)
    (body : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fvss n dealer S L leak).toProtocol A C (vssDealEnv dealer s body) κ z =
      exec (fvss n dealer S L leak).toProtocol A C body κ z := by
  simp only [exec, Machine.run, Machine.link, vssDealEnv]
  congr 1
  refine bind_congr fun st => congrArg (Prod.fst <$> ·) ?_
  erw [Machine.runFrom_bind, queryParty, Machine.runFrom_query,
    execMachine_handle_inl_of_mem _ A κ C hd, StateT.run_pure, pure_bind]

/-- **Deal-phase privacy of `fvss` with an explicit `.deal` prefix:** for every adversary `A`, if
the honest-dealer case has `leak (s₀ κ) = leak (s₁ κ)` and every syntactic continuation of
`body κ z` satisfies `NoHonestOpenReq C`, both challenge executions coincide (via
`fvss_dealPrivacy_eq`). For a corrupt dealer, `corruptRouter` discards the `.deal` prefix without
invoking the adversary, so the executions coincide for arbitrary secrets. -/
theorem exec_fvss_dealEnv_eq {n : ℕ} {S L AdvQ AdvR : Type} (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    {C : Finset (Fin n)} {s₀ s₁ : ℕ → S}
    (body : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hbody : ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C) (body κ z))
    (hleak : dealer ∉ C → leak (s₀ κ) = leak (s₁ κ)) :
    exec (fvss n dealer S L leak).toProtocol A C (vssDealEnv dealer s₀ body) κ z =
      exec (fvss n dealer S L leak).toProtocol A C (vssDealEnv dealer s₁ body) κ z := by
  by_cases hd : dealer ∈ C
  · rw [exec_fvss_dealEnv_of_mem dealer leak A hd, exec_fvss_dealEnv_of_mem dealer leak A hd]
  · rw [exec_fvss_dealEnv_eq_afterDeal dealer leak A hd,
      exec_fvss_dealEnv_eq_afterDeal dealer leak A hd]
    exact fvss_dealPrivacy_eq dealer leak A C body κ z (hleak hd) hbody

/-- **Concrete `0`-error deal-phase privacy of `fvss` (`Game.IndistinguishableWithin`):** whenever
the honest-dealer secrets have equal leakage (`dealer ∉ C → leak (s₀ κ) = leak (s₁ κ)`,
automatically true for `fvssHiding`), every admitted body whose syntactic program tree at `(κ, z)`
satisfies `NoHonestOpenReq C` has distinguishing advantage `0` over arbitrary `{Resource}`,
`Within`, and `A`. -/
theorem fvss_dealPrivacy_indistinguishableWithin {n : ℕ} {S L AdvQ AdvR : Type}
    {Resource : Type*} (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    {C : Finset (Fin n)} {s₀ s₁ : ℕ → S}
    (hleak : ∀ κ, dealer ∉ C → leak (s₀ κ) = leak (s₁ κ))
    (Within : ℕ → Resource → Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR → Prop)
    (z : List Bool)
    (hWithin : ∀ κ r body, Within κ r body →
      ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C) (body κ z)) :
    Game.IndistinguishableWithin
      (vssDealGame (fvss n dealer S L leak) dealer A C s₀ · z)
      (vssDealGame (fvss n dealer S L leak) dealer A C s₁ · z) Within (fun _ _ => 0) :=
  fun κ r body hW => by
    dsimp only [vssDealGame, ucGame]
    rw [exec_fvss_dealEnv_eq dealer leak A body κ z (hWithin κ r body hW) (hleak κ)]
    exact (Game.advantage_self _).le

private def VSSBackR.mapLeak {n : ℕ} {S L L' : Type} (f : L → L') :
    VSSBackR n S L → VSSBackR n S L'
  | .status st => .status { st with submittedLeak := st.submittedLeak.map f }
  | .ack => .ack

/-- Only `.poll` depends on the leakage map: every `fvss` backdoor step under `f ∘ leak` is the
step under `leak` with its reply relabeled by `VSSBackR.mapLeak f`. -/
private theorem VSSState.onBackdoor_mapLeak {n : ℕ} {S L L' : Type} (dealer : Fin n)
    (leak : S → L) (f : L → L') (q : VSSBackQ n S) (s : VSSState n S) :
    s.onBackdoor dealer (fun x => f (leak x)) q =
      ((s.onBackdoor dealer leak q).1.mapLeak f, (s.onBackdoor dealer leak q).2) := by
  cases q with
  | poll => simp only [VSSState.onBackdoor, VSSState.status, VSSBackR.mapLeak, Option.map_map]; rfl
  | finalizeDeal =>
    dsimp only [VSSState.onBackdoor]
    cases s.submitted with
    | none => rfl
    | some _ => split_ifs <;> rfl
  | corruptDeal _ | deliverDeal _ => dsimp only [VSSState.onBackdoor]; split_ifs <;> rfl
  | deliverOpen _ =>
    dsimp only [VSSState.onBackdoor]
    rcases s.dealOutcome with _ | (_ | _)
    · rfl
    · rfl
    · split_ifs <;> rfl

private def vssMapLeakSim {n : ℕ} {S L L' : Type} (f : L → L') :
    Adversary n (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
      (RoutedNetR (VSSOutput S) (VSSBackR n S L'))
      (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
      (RoutedNetR (VSSOutput S) (VSSBackR n S L)) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle := fun q () => do
        let r : RoutedNetR (VSSOutput S) (VSSBackR n S L) ← ProbOracleComp.query q
        pure (Sum.map _root_.id (VSSBackR.mapLeak f) r, PUnit.unit) }

private theorem vssMapLeakSim_polyBounded {n : ℕ} {S L L' : Type} (f : L → L') :
    (vssMapLeakSim (n := n) (S := S) f).PolyBounded 1 := fun _ _ => by
  simp only [Polynomial.eval_one]
  refine ⟨(OracleComp.IsCostBounded.pure _ 0).mono (by simp), fun q () => ?_⟩
  dsimp only [vssMapLeakSim, ProbOracleComp.query, StateT.run]
  refine OracleComp.IsCostBounded.bind (m := 0)
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)) fun _ =>
      OracleComp.IsCostBounded.pure _ 0

private theorem vssMapLeakSim_handle_map_state {n : ℕ} {S L L' : Type} (dealer : Fin n)
    (leak : S → L) (f : L → L') (C : Finset (Fin n)) (κ : ℕ)
    (q : Fin n × VSSInput S ⊕ RoutedNetQ n (VSSInput S) (VSSBackQ n S))
    (s : (execMachine (fvss n dealer S L leak).toProtocol (vssMapLeakSim f) κ C).State) :
    ((corruptRouter C ((fvss n dealer S L' (fun s => f (leak s))).toProtocol κ C)).handle q).run
        s.2 =
      Prod.map _root_.id Prod.snd <$>
        ((execMachine (fvss n dealer S L leak).toProtocol (vssMapLeakSim f) κ C).handle q).run
          s := by
  rcases s with ⟨u, s⟩
  rcases q with ⟨i, x⟩ | netq
  · by_cases hi : i ∈ C
    · erw [corruptRouter_handle_inl_of_mem C _ hi, execMachine_handle_inl_of_mem _ _ κ C hi,
        StateT.run_pure, StateT.run_pure, map_pure]
      rfl
    · erw [corruptRouter_handle_inl_of_notMem C _ hi, execMachine_handle_inl_of_notMem _ _ κ C hi]
      simp only [corruptRouter, IdealFunctionality.toProtocol, fvss, StateT.run,
        ProbOracleComp.sample_pure, map_pure]
      rfl
  · erw [execMachine_handle_inr]
    dsimp only [vssMapLeakSim, liftNet, StateT.run]
    rw [Machine.liftRightProgram_bind, Machine.runFrom_bind,
      Machine.liftRightProgram_query, Machine.runFrom_query]
    rcases netq with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ C
      · erw [corruptRouter_handle_inr_inl_of_mem C _ hi,
          corruptRouter_handle_inr_inl_of_mem C _ hi, StateT.run_map]
        simp only [corruptRouter, IdealFunctionality.toProtocol, fvss, StateT.run,
          ProbOracleComp.sample_pure, map_pure, Machine.liftRightProgram_pure, Machine.runFrom_pure]
        erw [pure_bind, map_pure]
        rfl
      · erw [corruptRouter_handle_inr_inl_of_notMem C _ hi,
          corruptRouter_handle_inr_inl_of_notMem C _ hi, StateT.run_pure]
        simp only [Machine.liftRightProgram_pure, Machine.runFrom_pure]
        erw [pure_bind, map_pure]
        rfl
    · erw [corruptRouter_handle_inr_inr, corruptRouter_handle_inr_inr, StateT.run_map]
      simp only [corruptRouter, IdealFunctionality.toProtocol, fvss, StateT.run,
        ProbOracleComp.sample_pure, map_pure, Machine.liftRightProgram_pure, Machine.runFrom_pure]
      dsimp only [Functor.map, StateT.map]
      erw [pure_bind, pure_bind]
      change VSSState n S at s
      rw [VSSState.onBackdoor_mapLeak dealer leak f bq s]
      rfl

/-- **Leakage-lattice `UC.EmulatesWithin`:** any `fvss` with coarsened leakage `f ∘ leak`
(including `fvssHiding`, where `f := fun _ => ()`) UC-emulates `fvss ... leak` (including
`fvssCommitted`) with simulator overhead `2 * Polynomial.X + 1` and exact error `0`. -/
theorem fvss_mapLeak_emulatesWithin {n : ℕ} {S L L' : Type} (dealer : Fin n)
    (leak : S → L) (f : L → L') :
    EmulatesWithin
      (fvss n dealer S L' (fun s => f (leak s))).toProtocol
      (fvss n dealer S L leak).toProtocol
      (2 * Polynomial.X + 1) (fun _ _ _ => 0) := by
  rw [show (2 * Polynomial.X + 1 : Polynomial ℕ) = compSimPoly 1 by
    simp only [compSimPoly, one_add_one_eq_two, mul_comm]]
  refine EmulatesDummyWithin.emulatesWithin (pD := 1) (ε := fun _ _ => 0)
    ⟨vssMapLeakSim f, vssMapLeakSim_polyBounded f, fun C Z _ _ κ z => ?_⟩
  suffices h : exec (fvss n dealer S L' (fun s => f (leak s))).toProtocol
      (dummyAdversary n _ _) C Z κ z =
    exec (fvss n dealer S L leak).toProtocol (vssMapLeakSim f) C Z κ z by
    rw [advantage, h, Game.advantage_self]
  rw [exec_dummyAdversary]
  dsimp only [exec, Machine.run, Machine.link]
  let M₁ := corruptRouter C ((fvss n dealer S L' (fun s => f (leak s))).toProtocol κ C)
  let M₂ := execMachine (fvss n dealer S L leak).toProtocol (vssMapLeakSim f) κ C
  have hInitL : M₁.init = pure { corrupt := C } := rfl
  have hInitR : M₂.init = pure ((PUnit.unit, ({ corrupt := C } : VSSState n S)) : M₂.State) := by
    simp [M₂, execMachine, Machine.comp, liftAdversary, Machine.liftRight, vssMapLeakSim,
      corruptRouter, IdealFunctionality.toProtocol, fvss]
  erw [hInitL, hInitR, ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, pure_bind, pure_bind]
  refine congrArg Machine.closeProgram ?_
  erw [Machine.runFrom_map_state M₁ M₂ Prod.snd (vssMapLeakSim_handle_map_state dealer leak f C κ)
    (Z κ z) (PUnit.unit, { corrupt := C }), Functor.map_map]
  rfl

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
      ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C)
        (vssDealLeakBody (n := n) (S := S) target κ z) := by
  refine ⟨isQueryBounded_vssDealEnv dealer s (vssDealLeakBody target) (m := 1) (fun _ _ => ?_) κ z,
    ?_⟩
  · dsimp only [vssDealLeakBody, queryAdv, ProbOracleComp.query]
    refine OracleComp.IsCostBounded.bind (m := 0)
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _) fun r => ?_
    rcases r with _ | (_ | _) <;> exact .pure _ 0
  · dsimp only [vssDealLeakBody, queryAdv, ProbOracleComp.query]
    refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query (by trivial))
      fun r => ?_
    rcases r with _ | (_ | _) <;> exact .pure _

private theorem eval_vssDealGame_dummy_honestDeal {n : ℕ} {S L : Type}
    (dealer : Fin n) (leak : S → L) {C : Finset (Fin n)} (hd : dealer ∉ C)
    (s : ℕ → S)
    (body : Environment n (VSSInput S) (VSSOutput S)
      (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
      (RoutedNetR (VSSOutput S) (VSSBackR n S L)))
    (z : List Bool) (κ : ℕ) :
    vssDealGame (fvss n dealer S L leak) dealer (dummyAdversary n _ _) C s body z κ =
      (Machine.closeEval
        ((execMachine (fvss n dealer S L leak).toProtocol (dummyAdversary n _ _) κ C).runFrom
          (body κ z)
          (PUnit.unit, (({ corrupt := C } : VSSState n S).onInput dealer dealer
            (.deal (s κ))).2))).map Prod.fst := by
  have hinit : (execMachine (fvss n dealer S L leak).toProtocol
      (dummyAdversary n _ _) κ C).init.eval =
      PMF.pure ((PUnit.unit, ({ corrupt := C } : VSSState n S)) :
        (execMachine (fvss n dealer S L leak).toProtocol (dummyAdversary n _ _) κ C).State) := by
    simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, dummyAdversary,
      Machine.id, corruptRouter, IdealFunctionality.toProtocol, fvss]
  dsimp only [vssDealGame, ucGame, exec]
  rw [Machine.eval_run_eq_bind_closeEval]
  erw [hinit, PMF.pure_bind]
  dsimp only [vssDealEnv]
  erw [closeEval_runFrom_ideal_dummy_inl (fvss n dealer S L leak) (VSSState.onInput dealer)
    (fun _ _ _ => rfl) κ C hd]

private theorem eval_vssDealGame_dealLeakBody {n : ℕ} {S L : Type} [DecidableEq L]
    (dealer : Fin n) (leak : S → L) {C : Finset (Fin n)} (hd : dealer ∉ C)
    (s : ℕ → S) (target : ℕ → L) (z : List Bool) (κ : ℕ) :
    vssDealGame (fvss n dealer S L leak) dealer (dummyAdversary n _ _) C s
      (vssDealLeakBody target) z κ =
      PMF.pure (decide (some (leak (s κ)) = some (target κ))) := by
  rw [eval_vssDealGame_dummy_honestDeal dealer leak hd]
  dsimp only [vssDealLeakBody]
  erw [closeEval_runFrom_ideal_dummy_inr (fvss n dealer S L leak)
      (VSSState.onBackdoor dealer leak) (fun _ _ => rfl) κ C,
    closeEval_runFrom_ideal_dummy_pure, PMF.pure_map]
  simp [VSSState.onInput, VSSState.status]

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
    exec_fvss_dealEnv_eq dealer (fun _ => ()) S_sim _ κ z
      (vssDealLeakAttack_spec dealer s₀ (fun k => leak (s₀ k)) C κ z).2 fun _ => rfl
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
  rw [eval_vssDealGame_dummy_honestDeal 0 leak (Finset.notMem_empty 0)]
  dsimp only [vssOpenBody]
  erw [closeEval_runFrom_ideal_dummy_inr (fvss 2 0 S L leak) (VSSState.onBackdoor 0 leak)
      (fun _ _ => rfl) κ ∅,
    closeEval_runFrom_ideal_dummy_inr (fvss 2 0 S L leak) (VSSState.onBackdoor 0 leak)
      (fun _ _ => rfl) κ ∅,
    closeEval_runFrom_ideal_dummy_inl (fvss 2 0 S L leak) (VSSState.onInput 0)
      (fun _ _ _ => rfl) κ ∅ (Finset.notMem_empty 1),
    closeEval_runFrom_ideal_dummy_inr (fvss 2 0 S L leak) (VSSState.onBackdoor 0 leak)
      (fun _ _ => rfl) κ ∅,
    closeEval_runFrom_ideal_dummy_pure, PMF.pure_map]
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
