/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Completeness
public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Invariant
public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Protocol
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Call-Budgeted UC Security, Completeness, and Separations for VOLE-ACT

This module equips the `(n + 1)`-party VOLE-ACT construction `voleACTHybrid` / `voleACTProtocol`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Protocol.lean`) and the
ideal anonymous credit token functionality `fact`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken/Core.lean`) with pointwise
and game-based concrete security results in the **statistical, unbounded-local-computation,
fixed-`(n + 1)`-party, static-corruption, pull-only UC port model** (`#6043`, `#11047`):

1. **Pointwise call budgets (`Machine.IsBounded`) and concrete NIZK composition:**
   `voleACTHybrid_isBounded_at` and `voleACTProtocol_isBounded_at` bound every activation at a
   single security parameter `κ` by `max (tCk + tKg) (tNf + tOpen + tSign + 1)` (plus `1` for
   `compose`), without requiring polynomial schedules across all `κ`.
   `voleACT_honestIssueSpend_succProbability_eq_one` and `voleACTHybrid_absorb_withinCalls_at`
   lift `eval_exec_voleACT_honestIssueSpend` and `voleACTHybrid_isBounded_at` to `ucDummyGame`
   and `ucAbsorbBound` call-budget preservation for `absorbHybrid` at fixed `κ`.
2. **Full-execution state invariant and `(V4)` spend-authorization soundness (`Game.SuccWithin`):**
   `mem_support_execMachine_voleACTProtocol_inv` lifts `VOLEACTState.Inv`, `NIZKState.Inv`, and
   honest-issuer spend witness tracking through arbitrary multi-step `execMachine` executions.
   `voleACT_spendAuthSoundness_succWithin` proves unconditional `0`-error concrete soundness: for
   arbitrary adversaries `A`, corruption sets `C`, and environments, any `.pendingSpend` accepted by
   issuer `0` satisfies `ctx.length ≤ cfg.ctxBound κ`, `debit < cfg.maxCredit κ`, and admits a valid
   `witBound`-bounded `(V4)` witness in `actNIZKRel` (hence certified `Conservation.wordTag` opening
   and balance arithmetic via `actNIZKRel_spend_iff`).
3. **Concrete immediate spend-view anonymity (`0`-error `Game.IndistinguishableWithin`) on `fact`:**
   `fact_spendOrderSwap_indistinguishableWithin` lifts `factOnInput_spendReq_swap_views` and
   `factOnInput_zero_spendRefund_mapSpendPrivate` to `0`-error multi-step execution
   indistinguishability under `FactPollSpendOnly` (`pollPendingSpend`, `spendRefund`, and backdoor
   `.poll`), preserving client-spend-order privacy against arbitrary resource predicates `Within`.
4. **Sharp UC realizability separations (`advantage = 1`, `¬ Game.IndistinguishableWithin`):**
   `advantage_voleACT_vs_fact_immediateIssue_eq_one` and
   `not_voleACT_fact_immediateIssue_indistinguishableWithin_lt` formalize Difference #1 of
   `Protocol.lean` (`actImmediateIssueEnv`, `2` queries): `voleACTProtocol` and `fact` are
   separated with exact advantage `1` against **every** simulator `S` whenever `n ≥ 1`, `0, 1 ∉ C`,
   and `(ctx, amt)` is admissible. `advantage_voleACT_vs_fact_stmtBound_eq_one` and
   `not_voleACT_fact_stmtBound_indistinguishableWithin_lt` formalize Difference #5
   (`actIssueAckEnv`, `1` query) when `cfg.stmtBound κ` rejects an otherwise `fact`-admissible
   issuance commitment statement.
* **Originality:** These concrete call-budget certificates, `(V4)` spend-authorization
  soundness bounds, immediate spend-view anonymity, and UC realizability separations are developed
  here for this library and are not taken from a cited source.

## Main definitions

* `VOLEACTFullInv`: combined `(κ, C)` execution invariant for `voleACTProtocol cfg n`.
* `voleACTSpendAuthGame`: `(V4)` spend-authorization soundness experiment.
* `FactPollSpendOnly`, `factSpendOrderGame`: immediate spend-order anonymity game on `fact`.
* `actImmediateIssueEnv`, `actIssueAckEnv`: minimal distinguishing environments separating
  `voleACTProtocol cfg n` and `fact`.

## Main results

* `voleACTHybrid_isBounded_at`, `voleACTProtocol_isBounded_at`: pointwise `(κ, C)` call budgets.
* `voleACT_honestIssueSpend_succProbability_eq_one`, `voleACTHybrid_absorb_withinCalls_at`: honest
  completeness (`1`) and pointwise `absorbHybrid` call-budget preservation (`ucAbsorbBound`).
* `voleACTProtocol_step_inl_preserves_fullInv`,
  `voleACTProtocol_step_inr_inl_other_preserves_fullInv`,
  `voleACTProtocol_step_inr_inl_issuerPollSpend_preserves_fullInv`,
  `voleACTProtocol_step_inr_inl_issuerFinishVerifySpend_preserves_fullInv`,
  `voleACTProtocol_step_inr_inl_preserves_fullInv`, `voleACTProtocol_step_preserves_fullInv`,
  `mem_support_execMachine_voleACTProtocol_inv`: party, network, combined protocol-step, and
  full-execution `VOLEACTFullInv` preservation.
* `voleACT_spendAuthSoundness_succWithin`: unconditional `0`-error `(V4)` soundness.
* `fact_spendOrderSwap_indistinguishableWithin`: `0`-error concrete spend-order anonymity on
  `fact`.
* `not_voleACT_fact_immediateIssue_indistinguishableWithin_lt`,
  `not_voleACT_fact_stmtBound_indistinguishableWithin_lt`: sharp `advantage = 1` realizability
  separations against arbitrary simulators under `ucWithinCalls`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and composition.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit token issuance, spending, and `(V4)` range bounds.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Game
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open scoped NNReal

/-! ### Pointwise call budgets and concrete NIZK composition -/

private theorem isQB_sample_pure {Query α β : Type} {spec : Query → Type} {m : ℕ}
    (p : ProbComp α) (hp : p.IsQueryBounded m) (g : α → β) :
    OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := spec) p >>= fun a => pure (g a))
      m :=
  ((Machine.isQueryBounded_sample hp).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono
    (by omega)

private theorem isQB_query_pure_at {Query β : Type} {spec : Query → Type}
    (q : Query) (f : spec q → β) :
    OracleComp.IsQueryBounded (ProbOracleComp.query (spec := spec) q >>= fun a => pure (f a)) 1 :=
  (OracleComp.IsCostBounded.query (spec := probOracleSpec spec) (Sum.inr q) |>.bind
    fun a => OracleComp.IsCostBounded.pure (f a) 0) |>.mono (by omega)

private theorem voleACTOnInput_isQB_at (cfg : VOLEACTConfig) {n κ tOpen tSign tNf : ℕ}
    (hopen : (cfg.com.openSample κ).IsQueryBounded tOpen)
    (hsign : ∀ sk msg, (cfg.sig.sign sk msg).IsQueryBounded tSign)
    (hnull : (cfg.nullifierSample κ).IsQueryBounded tNf)
    (i : Fin (n + 1)) (x : ACTInput) (s : VOLEACTState n) (hsec : s.secParam = κ) :
    OracleComp.IsQueryBounded ((voleACTOnInput cfg i x).run s) (tNf + tOpen + tSign + 1) := by
  have hsign1 : ∀ sk msg (g : _ → Option (ACTOutput n) × VOLEACTState n),
      OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := partySpec (n + 1) NIZKInput
        NIZKOutput) (cfg.sig.sign sk msg) >>= fun σ => pure (g σ)) (tNf + tOpen + tSign + 1) :=
    fun sk msg g => (isQB_sample_pure (cfg.sig.sign sk msg) (hsign sk msg) g).mono (by omega)
  have hclient : ∀ f : _ → _ → ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput)
      (Option (ACTOutput n) × VOLEACTState n), (∀ nf r, OracleComp.IsQueryBounded (f nf r) 1) →
      OracleComp.IsQueryBounded (ProbOracleComp.sample (cfg.nullifierSample s.secParam) >>=
        fun nf => ProbOracleComp.sample (cfg.com.openSample s.secParam) >>= f nf)
        (tNf + tOpen + tSign + 1) := fun f hf => hsec ▸
    ((Machine.isQueryBounded_sample hnull).bind fun nf =>
      (Machine.isQueryBounded_sample hopen).bind fun r => hf nf r).mono (by omega)
  by_cases hi : i = 0
  · subst hi
    cases x <;> dsimp only [voleACTOnInput, StateT.run] <;> simp only [↓reduceIte] <;>
      try exact .pure _ _
    case issueDecide reqId _ =>
      rcases s.issuerIssues[reqId]? with _ | ⟨_, _, _, _, _, ph⟩ <;> try exact .pure _ _
      cases ph <;> dsimp only <;> try exact .pure _ _
      split_ifs <;> try exact .pure _ _
      cases s.issuerSK <;> dsimp only <;> first | exact .pure _ _ | exact hsign1 _ _ _
    case spendRefund sid _ =>
      rcases s.issuerSpends[sid]? with _ | sp <;> try exact .pure _ _
      cases sp <;> dsimp only <;> try exact .pure _ _
      cases VOLEACTState.findSpentRecord _ _ s <;> try exact .pure _ _
      cases ‹Option ℕ› <;> dsimp only <;> try exact .pure _ _
      split_ifs <;> try exact .pure _ _
      cases s.issuerSK <;> dsimp only <;> first | exact .pure _ _ | exact hsign1 _ _ _
  · cases x <;> dsimp only [voleACTOnInput, StateT.run] <;> simp only [hi, ↓reduceIte] <;>
      try exact .pure _ _
    case issueReq =>
      split_ifs <;> first | exact hclient _ fun _ _ => isQB_query_pure_at _ _ | exact .pure _ _
    case spendReq noteId ctx _ =>
      split_ifs <;> try exact .pure _ _
      cases s.issuerPK <;> try exact .pure _ _
      cases findVOLEACTNoteIdx (s.wallets i) noteId ctx <;> dsimp only <;> try exact .pure _ _
      split_ifs <;> first | exact hclient _ fun _ _ => isQB_query_pure_at _ _ | exact .pure _ _

private theorem voleACTOnNet_isQB_at (cfg : VOLEACTConfig) {n : ℕ} (q : ACTNetQ n)
    (s : VOLEACTState n) :
    OracleComp.IsQueryBounded ((voleACTOnNet cfg q).run s) 1 := by
  cases q <;> dsimp only [voleACTOnNet, StateT.run] <;> try exact .pure _ 1
  case clientSendIssue reqId =>
    rcases s.clientIssues[reqId]? with _ | ⟨_, ph⟩ <;> try exact .pure _ 1
    cases ph <;> dsimp only <;> first | exact isQB_query_pure_at _ _ | exact .pure _ 1
  case deliverIssueReq reqId =>
    split_ifs <;> try exact .pure _ 1
    rcases s.clientIssues[reqId]? with _ | ⟨_, ph⟩ <;> try exact .pure _ 1
    cases ph <;> dsimp only <;> first | exact isQB_query_pure_at _ _ | exact .pure _ 1
  case corruptIssueReq => split_ifs <;> first | exact isQB_query_pure_at _ _ | exact .pure _ 1
  case issuerFinishVerifyIssue idx =>
    rcases s.issuerIssues[idx]? with _ | ⟨_, _, _, _, _, ph⟩ <;> try exact .pure _ 1
    cases ph <;> dsimp only <;> first | exact isQB_query_pure_at _ _ | exact .pure _ 1
  case clientSendSpend sid =>
    rcases s.clientSpends[sid]? with _ | ⟨_, ph⟩ <;> try exact .pure _ 1
    cases ph <;> dsimp only <;> first | exact isQB_query_pure_at _ _ | exact .pure _ 1
  case issuerPollSpend =>
    split_ifs <;> try exact .pure _ 1
    cases s.issuerPK <;> try exact .pure _ 1
    rcases (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0 .pollReq s.anon).1 with
      _ | ao <;> dsimp only <;> try exact .pure _ 1
    cases ao <;> dsimp only <;> try exact .pure _ 1
    split_ifs <;> try exact .pure _ 1
    cases VOLEACTState.findSpentRecord (spendReqWireDecoder.decode _).ctx
        (spendReqWireDecoder.decode _).nf s <;>
      first | exact isQB_query_pure_at _ _ | exact .pure _ 1
  case issuerFinishVerifySpend sid =>
    rcases s.issuerSpends[sid]? with _ | sp <;> try exact .pure _ 1
    cases sp <;> dsimp only <;> first | exact isQB_query_pure_at _ _ | exact .pure _ 1

/-- Pointwise-at-`(κ, C)` call budget for `voleACTHybrid cfg n κ C`: init makes at most
`tCk + tKg` private coin samples, and every activation makes at most `tNf + tOpen + tSign + 1`
calls (`≤ max (tCk + tKg) (tNf + tOpen + tSign + 1)`), without requiring polynomial schedules
across all `κ`. -/
theorem voleACTHybrid_isBounded_at (cfg : VOLEACTConfig) (n κ tCk tKg tOpen tSign tNf : ℕ)
    (C : Finset (Fin (n + 1)))
    (hck : (cfg.com.keyGen κ).IsQueryBounded tCk)
    (hkg : (cfg.sig.keyGen κ).IsQueryBounded tKg)
    (hopen : (cfg.com.openSample κ).IsQueryBounded tOpen)
    (hsign : ∀ sk msg, (cfg.sig.sign sk msg).IsQueryBounded tSign)
    (hnull : (cfg.nullifierSample κ).IsQueryBounded tNf) :
    (voleACTHybrid cfg n κ C).IsBounded (max (tCk + tKg) (tNf + tOpen + tSign + 1)) := by
  have hinit : (voleACTInit cfg n κ C).IsQueryBounded (tCk + tKg) := by
    dsimp only [voleACTInit]
    refine hck.bind fun _ => ?_
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ tKg
    · simpa only [Nat.add_zero] using hkg.bind fun _ => OracleComp.IsCostBounded.pure _ 0
  refine ⟨hinit.mono (le_max_left _ _), fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | qNet <;> dsimp only [voleACTHybrid, StateT.run] <;> split_ifs with hsec
  · exact (voleACTOnInput_isQB_at cfg hopen hsign hnull i x s hsec).mono (le_max_right _ _)
  · exact OracleComp.IsCostBounded.pure _ _
  · exact (voleACTOnNet_isQB_at cfg qNet s).mono (by omega)
  · exact OracleComp.IsCostBounded.pure _ _

/-- Pointwise-at-`(κ, C)` call budget for `voleACTProtocol cfg n κ C`: composing `voleACTHybrid`
with `0`-call `fnizk` adds `1` forwarded subroutine-network step. -/
theorem voleACTProtocol_isBounded_at (cfg : VOLEACTConfig) (n κ tCk tKg tOpen tSign tNf : ℕ)
    (C : Finset (Fin (n + 1)))
    (hck : (cfg.com.keyGen κ).IsQueryBounded tCk)
    (hkg : (cfg.sig.keyGen κ).IsQueryBounded tKg)
    (hopen : (cfg.com.openSample κ).IsQueryBounded tOpen)
    (hsign : ∀ sk msg, (cfg.sig.sign sk msg).IsQueryBounded tSign)
    (hnull : (cfg.nullifierSample κ).IsQueryBounded tNf) :
    (voleACTProtocol cfg n κ C).IsBounded
      (max (tCk + tKg) (tNf + tOpen + tSign + 1) + 1) := by
  have hfn : ((fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound cfg.witBound
      cfg.proofBound).toProtocol κ C).IsBounded 0 := by
    simpa only [Polynomial.eval_zero] using
      fnizk_polyBounded n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound cfg.witBound
        cfg.proofBound κ C
  have hc := (isBounded_hybridWrap (NQ := RoutedNetQ (n + 1) NIZKInput NIZKBackQ)
    (NR := RoutedNetR NIZKOutput NIZKBackR)
    (voleACTHybrid_isBounded_at cfg n κ tCk tKg tOpen tSign tNf C hck hkg hopen hsign hnull)).comp
    (isBounded_routeCorrupt C hfn)
  exact hc.mono (by omega)

/-- Exact probability-`1` concrete `Game.succProbability` view of
`eval_exec_voleACT_honestIssueSpend` in `ucDummyGame`. -/
theorem voleACT_honestIssueSpend_succProbability_eq_one (cfg : VOLEACTConfig) (n κ : ℕ)
    (client : Fin (n + 1)) (hclient : client ≠ 0) (ctx : List Bool) (amt debit ref : ℕ)
    (hadm : cfg.AdmitsHonestRun κ ctx amt debit ref) (z : List Bool) :
    Game.succProbability (ucDummyGame (voleACTProtocol cfg n)
      ⟨∅, honestIssueSpendEnv n client ctx amt debit ref, z⟩ κ) = 1 := by
  dsimp only [ucDummyGame, ucGame]
  rw [eval_exec_voleACT_honestIssueSpend cfg n κ client hclient ctx amt debit ref hadm z]
  simp [Game.succProbability]

/-- Pointwise-at-`κ` absorbed-environment call-budget preservation (`ucWithinCalls`) for
`voleACTHybrid cfg n`: any `ucWithinCalls κ qZ` test transformed by `absorbHybrid` satisfies
`ucWithinCalls κ (ucAbsorbBound qZ (max (tCk + tKg) (tNf + tOpen + tSign + 1)))` without
requiring polynomial schedules across all `κ`. -/
theorem voleACTHybrid_absorb_withinCalls_at (cfg : VOLEACTConfig)
    {n κ qZ tCk tKg tOpen tSign tNf : ℕ} {NQ NR : Type}
    (hck : (cfg.com.keyGen κ).IsQueryBounded tCk)
    (hkg : (cfg.sig.keyGen κ).IsQueryBounded tKg)
    (hopen : (cfg.com.openSample κ).IsQueryBounded tOpen)
    (hsign : ∀ sk msg, (cfg.sig.sign sk msg).IsQueryBounded tSign)
    (hnull : (cfg.nullifierSample κ).IsQueryBounded tNf)
    (test : UCTest (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (ACTNetQ n ⊕ RoutedNetQ (n + 1) NIZKInput NQ))
      (RoutedNetR (ACTOutput n) (ACTNetR n ⊕ RoutedNetR NIZKOutput NR)))
    (hZ : ucWithinCalls κ qZ test) :
    ucWithinCalls κ (ucAbsorbBound qZ (max (tCk + tKg) (tNf + tOpen + tSign + 1)))
      ⟨test.corrupted, absorbHybrid test.corrupted (voleACTHybrid cfg n) test.env,
        test.aux⟩ := by
  have hhyb := voleACTHybrid_isBounded_at cfg n κ tCk tKg tOpen tSign tNf test.corrupted
    hck hkg hopen hsign hnull
  exact Machine.isQueryBounded_link
    (isBounded_routeCorrupt test.corrupted (isBounded_hybridWrap hhyb)) hZ

/-! ### Full-execution state invariant and concrete `(V4)` spend-authorization soundness -/

private def NIZKVerifyEntryOK {n : ℕ} (R : ℕ → List Bool → List Bool → Bool) (witBound : ℕ → ℕ)
    (κ : ℕ) (stmt : List Bool) (s : NIZKState n) (hVer : ℕ) : Prop :=
  ∃ ev, s.verifyEntries[hVer]? = some ev ∧ ev.owner = 0 ∧
    match ev.phase with
    | .pending stmt' _ => stmt' = stmt
    | .settled true => ∃ w, w.length ≤ witBound κ ∧ R κ stmt w = true
    | .settled false => True

private theorem nizkVerifyEntryOK_onInput {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ} {κ : ℕ} {stmt : List Bool} {hVer : ℕ}
    {s : NIZKState n} (hs : NIZKVerifyEntryOK R witBound κ stmt s hVer)
    (j : Fin (n + 1)) (x : NIZKInput) :
    NIZKVerifyEntryOK R witBound κ stmt
      (fnizkOnInput R stmtBound witBound proofBound j x s).2 hVer := by
  rcases hs with ⟨ev, hev, hown, hph⟩
  refine ⟨ev, ?_, hown, hph⟩
  cases x <;> dsimp only [fnizkOnInput]
  · split_ifs <;> exact hev
  · cases s.proveEntries[‹_›]? with
    | none => exact hev
    | some ep => dsimp only; split_ifs <;> [cases ep.phase <;> exact hev; exact hev]
  · split_ifs
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hev).1]; exact hev
    · exact hev
  · cases s.verifyEntries[‹_›]? with
    | none => exact hev
    | some ev' => dsimp only; split_ifs <;> [cases ev'.phase <;> exact hev; exact hev]

private theorem nizkVerifyEntryOK_onBackdoor {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {witBound proofBound : ℕ → ℕ} {κ : ℕ} {stmt : List Bool} {hVer : ℕ}
    {s : NIZKState n} (hInv : s.Inv R witBound) (hsec : s.secParam = κ)
    (hs : NIZKVerifyEntryOK R witBound κ stmt s hVer) (q : NIZKBackQ) :
    NIZKVerifyEntryOK R witBound κ stmt (fnizkOnBackdoor R witBound proofBound q s).2 hVer := by
  rcases hs with ⟨ev, hev, hown, hph⟩
  cases q <;> dsimp only [fnizkOnBackdoor] <;> try exact ⟨ev, hev, hown, hph⟩
  case deliverProof h' pf =>
    rcases s.proveEntries[h']? with _ | ⟨_, epph⟩ <;> try exact ⟨ev, hev, hown, hph⟩
    cases epph <;> dsimp only <;> (try split_ifs) <;> exact ⟨ev, hev, hown, hph⟩
  case deliverVerify h' wit? =>
    by_cases heq : h' = hVer
    · subst heq; rw [hev]; dsimp only
      cases hpe : ev.phase with
      | settled _ => exact ⟨ev, hev, hown, hpe ▸ hph⟩
      | pending stmt' pf' =>
        dsimp only; rw [hpe] at hph
        refine ⟨{ ev with phase := .settled (s.verdict R witBound stmt' pf' wit?).1 },
          ?_, hown, ?_⟩
        · simp only [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hev).1]
        · cases hv : (s.verdict R witBound stmt' pf' wit?).1
          · trivial
          · rw [← hph, ← hsec]; exact hInv.extractable_of_verdict_true hv
    · rcases s.verifyEntries[h']? with _ | ⟨_, evph⟩ <;> try exact ⟨ev, hev, hown, hph⟩
      cases evph <;> dsimp only <;> try exact ⟨ev, hev, hown, hph⟩
      exact ⟨ev, by rw [List.getElem?_set_ne heq, hev], hown, hph⟩

private def OpenSpendEntryOK (cfg : VOLEACTConfig) {n : ℕ} (κ : ℕ) (ck pk : List Bool)
    (sN : NIZKState n) (ph : IssuerSpendPhase) : Prop :=
  match ph with
  | .verifying hVer d =>
    d.ctx.length ≤ cfg.ctxBound κ ∧ d.debit < cfg.maxCredit κ ∧
    NIZKVerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ
      (encActNIZKStmt (ck, .spend ⟨pk, d.ctx, d.nf, d.debit, d.changeCom⟩)) sN hVer
  | .queued d | .pending d =>
    d.ctx.length ≤ cfg.ctxBound κ ∧ d.debit < cfg.maxCredit κ ∧
    ∃ w, w.length ≤ cfg.witBound κ ∧
      actNIZKRel cfg.toVOLEACTRelConfig κ
        (encActNIZKStmt (ck, .spend ⟨pk, d.ctx, d.nf, d.debit, d.changeCom⟩)) w = true
  | .decided _ => True

/-- Combined full-execution invariant for `voleACTProtocol cfg n` at `(κ, C)`: preserves
`VOLEACTState.Inv`, `NIZKState.Inv`, `(κ, C)` capture, and (when `0 ∉ C`) tracks `actNIZKRel`
spend-witness existence for every open (`.verifying`, `.queued`, `.pending`) spend entry. -/
@[expose] def VOLEACTFullInv (cfg : VOLEACTConfig) {n : ℕ} (κ : ℕ) (C : Finset (Fin (n + 1)))
    (sP : VOLEACTState n) (sN : NIZKState n) : Prop :=
  sP.Inv cfg ∧ sP.secParam = κ ∧ sP.corrupt = C ∧
    sN.Inv (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound ∧ sN.secParam = κ ∧
    ((0 : Fin (n + 1)) ∉ C → ∃ pk, sP.issuerPK = some pk ∧
      ∀ ph ∈ sP.issuerSpends, match ph with
        | .verifying hVer d =>
          d.ctx.length ≤ cfg.ctxBound κ ∧ d.debit < cfg.maxCredit κ ∧
          ∃ ev, sN.verifyEntries[hVer]? = some ev ∧ ev.owner = 0 ∧
            match ev.phase with
            | .pending stmt' _ =>
              stmt' = encActNIZKStmt (sP.ck, .spend ⟨pk, d.ctx, d.nf, d.debit, d.changeCom⟩)
            | .settled true =>
              ∃ w, w.length ≤ cfg.witBound κ ∧ actNIZKRel cfg.toVOLEACTRelConfig κ
                (encActNIZKStmt (sP.ck, .spend ⟨pk, d.ctx, d.nf, d.debit, d.changeCom⟩)) w = true
            | .settled false => True
        | .queued d | .pending d =>
          d.ctx.length ≤ cfg.ctxBound κ ∧ d.debit < cfg.maxCredit κ ∧
          ∃ w, w.length ≤ cfg.witBound κ ∧ actNIZKRel cfg.toVOLEACTRelConfig κ
            (encActNIZKStmt (sP.ck, .spend ⟨pk, d.ctx, d.nf, d.debit, d.changeCom⟩)) w = true
        | .decided _ => True)

private theorem openSpendEntryOK_step_fnizk {cfg : VOLEACTConfig} {n κ : ℕ}
    {ck pk : List Bool} {sN sN' : NIZKState n}
    (hN : ∀ hVer stmt,
      NIZKVerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ stmt sN hVer →
      NIZKVerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ stmt sN' hVer)
    {sp : List IssuerSpendPhase} (hsp : ∀ ph ∈ sp, OpenSpendEntryOK cfg κ ck pk sN ph) :
    ∀ ph ∈ sp, OpenSpendEntryOK cfg κ ck pk sN' ph := fun ph hmem => by
  have h := hsp ph hmem
  cases ph with
  | verifying hVer d => exact ⟨h.1, h.2.1, hN hVer _ h.2.2⟩
  | queued _ | pending _ | decided _ => exact h

private theorem openSpendEntryOK_resolveSpent {cfg : VOLEACTConfig} {n κ : ℕ}
    {ck pk : List Bool} {sN : NIZKState n} {rec : SpentRecord} {an : AnonState n}
    {sp : List IssuerSpendPhase} (hsp : ∀ ph ∈ sp, OpenSpendEntryOK cfg κ ck pk sN ph) :
    ∀ ph ∈ (resolveSpentEntries cfg rec an sp).2, OpenSpendEntryOK cfg κ ck pk sN ph := by
  induction sp generalizing an with
  | nil => intro _ hm; exact absurd hm (by simp [resolveSpentEntries])
  | cons hd tl ih =>
    intro ph hm
    simp only [resolveSpentEntries, List.mem_cons] at hm
    rcases hm with rfl | htl
    · cases hd <;> dsimp only [IssuerSpendPhase.openData?] <;> try split_ifs
      all_goals try exact hsp _ List.mem_cons_self
      all_goals exact trivial
    · exact ih (fun p hp => hsp p (List.mem_cons_of_mem _ hp)) ph htl

private theorem openSpendEntryOK_promoteQueued {cfg : VOLEACTConfig} {n κ : ℕ}
    {ck pk : List Bool} {sN : NIZKState n} {ctx nf : List Bool}
    {sp : List IssuerSpendPhase} (hsp : ∀ ph ∈ sp, OpenSpendEntryOK cfg κ ck pk sN ph) :
    ∀ ph ∈ promoteQueuedNullifier ctx nf sp, OpenSpendEntryOK cfg κ ck pk sN ph := by
  induction sp with
  | nil => intro _ hm; exact absurd hm (by simp [promoteQueuedNullifier])
  | cons hd tl ih =>
    intro ph hm
    cases hd <;> dsimp only [promoteQueuedNullifier] at hm <;> (try split_ifs at hm) <;>
      rcases List.mem_cons.mp hm with rfl | htl
    all_goals first
      | exact hsp _ List.mem_cons_self
      | exact hsp (.queued _) List.mem_cons_self
      | exact hsp _ (List.mem_cons_of_mem _ ‹_›)
      | exact ih (fun p hp => hsp p (List.mem_cons_of_mem _ hp)) _ ‹_›

private theorem fnizkOnInput_secParam_eq {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ} {s : NIZKState n}
    (j : Fin (n + 1)) (x : NIZKInput) :
    (fnizkOnInput R stmtBound witBound proofBound j x s).2.secParam = s.secParam := by
  cases x <;> dsimp only [fnizkOnInput]
  · split_ifs <;> rfl
  · cases s.proveEntries[‹_›]? with
    | none => rfl | some e => dsimp only; split_ifs <;> [cases e.phase <;> rfl; rfl]
  · split_ifs <;> rfl
  · cases s.verifyEntries[‹_›]? with
    | none => rfl | some e => dsimp only; split_ifs <;> [cases e.phase <;> rfl; rfl]

private theorem fnizkOnBackdoor_secParam_eq {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {witBound proofBound : ℕ → ℕ} {s : NIZKState n} (q : NIZKBackQ) :
    (fnizkOnBackdoor R witBound proofBound q s).2.secParam = s.secParam := by
  cases q with
  | poll => rfl
  | deliverProof h _ =>
    dsimp only [fnizkOnBackdoor]; cases s.proveEntries[h]? with
    | none => rfl | some e => dsimp only; cases e.phase <;> [dsimp only; rfl]; split_ifs <;> rfl
  | deliverVerify h _ =>
    dsimp only [fnizkOnBackdoor]; cases s.verifyEntries[h]? with
    | none => rfl | some e => dsimp only; cases e.phase <;> rfl

private noncomputable def fnizkPartyCloseOracle (cfg : VOLEACTConfig) (n κ : ℕ)
    (C : Finset (Fin (n + 1))) (q : Fin (n + 1) × NIZKInput) (t : NIZKState n) :
    PMF (Option NIZKOutput × NIZKState n) :=
  Machine.closeEval (((corruptRouter C ((fnizk n (actNIZKRel cfg.toVOLEACTRelConfig)
    cfg.stmtBound cfg.witBound cfg.proofBound).toProtocol κ C)).handle (.inl q)).run t)

private theorem fnizkPartyCloseOracle_step {cfg : VOLEACTConfig} {n κ : ℕ}
    {C : Finset (Fin (n + 1))} {q : Fin (n + 1) × NIZKInput} {t t' : NIZKState n}
    {a : Option NIZKOutput}
    (ht : (a, t') ∈ (fnizkPartyCloseOracle cfg n κ C q t).support)
    (hInv : t.Inv (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound) (hsec : t.secParam = κ) :
    t'.Inv (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound ∧ t'.secParam = κ ∧
      (∀ hVer stmt,
        NIZKVerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ stmt t hVer →
        NIZKVerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ stmt t' hVer) ∧
      (q.1 ∈ C ∧ a = none ∧ t' = t ∨
        q.1 ∉ C ∧ (a, t') = fnizkOnInput (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound
          cfg.witBound cfg.proofBound q.1 q.2 t) := by
  dsimp only [fnizkPartyCloseOracle] at ht
  by_cases hq : q.1 ∈ C
  · erw [corruptRouter_handle_inl_of_mem C _ hq, StateT.run_pure,
      Machine.mem_support_closeEval_pure] at ht
    cases ht
    exact ⟨hInv, hsec, fun _ _ h => h, Or.inl ⟨hq, rfl, rfl⟩⟩
  · rw [corruptRouter_handle_inl_of_notMem C _ hq] at ht
    change (a, t') ∈ (Machine.closeEval (ProbOracleComp.sample (pure
      (fnizkOnInput _ cfg.stmtBound cfg.witBound cfg.proofBound q.1 q.2 t)))).support at ht
    rw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at ht
    have ht2 : t' = (fnizkOnInput (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound
        cfg.witBound cfg.proofBound q.1 q.2 t).2 := congrArg Prod.snd ht
    have hInv' := ht2 ▸ hInv.onInput q.1 q.2
    refine ⟨hInv', ?_, fun _ _ h => ?_, Or.inr ⟨hq, ht⟩⟩
    · rw [ht2]; exact (fnizkOnInput_secParam_eq q.1 q.2).trans hsec
    · rw [ht2]; exact nizkVerifyEntryOK_onInput h q.1 q.2

private theorem runWith_fnizk_preserves {cfg : VOLEACTConfig} {n κ : ℕ}
    {C : Finset (Fin (n + 1))} {α : Type}
    {prog : ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) α}
    {sN : NIZKState n} (hInvN : sN.Inv (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound)
    (hsecN : sN.secParam = κ) {res : α} {sN' : NIZKState n}
    (h : (res, sN') ∈ (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C) prog sN).support) :
    res ∈ OracleComp.support prog ∧
      sN'.Inv (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound ∧ sN'.secParam = κ ∧
      ∀ hVer stmt,
        NIZKVerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ stmt sN hVer →
        NIZKVerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ stmt sN' hVer :=
  ⟨ProbOracleComp.mem_support_of_mem _ h,
    ProbOracleComp.runWith_invariant (fnizkPartyCloseOracle cfg n κ C)
      (fun t => t.Inv (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound ∧ t.secParam = κ ∧
        ∀ hVer stmt,
          NIZKVerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ stmt sN hVer →
          NIZKVerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ stmt t hVer)
      (fun _ _ ⟨hI, hs, hv⟩ _ _ ht =>
        have hs' := fnizkPartyCloseOracle_step ht hI hs
        ⟨hs'.1, hs'.2.1, fun hV st hok => hs'.2.2.1 hV st (hv hV st hok)⟩)
      prog sN ⟨hInvN, hsecN, fun _ _ h => h⟩ res sN' h⟩

private theorem voleACTInit_fullInv (cfg : VOLEACTConfig) (n κ : ℕ) (C : Finset (Fin (n + 1)))
    {sP : VOLEACTState n} (hsP : sP ∈ (ProbComp.eval (voleACTInit cfg n κ C)).support) :
    VOLEACTFullInv cfg κ C sP { secParam := κ } := by
  have hInv := VOLEACTState.Inv.init cfg n κ C hsP
  dsimp only [voleACTInit] at hsP
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsP
  obtain ⟨ck, _, hsP⟩ := hsP
  by_cases hC : (0 : Fin (n + 1)) ∈ C
  · simp only [hC, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsP
    subst hsP; exact ⟨hInv, rfl, rfl, NIZKState.inv_init _ _ κ, rfl, fun h0 => absurd hC h0⟩
  · simp only [hC, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsP
    obtain ⟨keys, _, hsP⟩ := hsP
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsP
    subst hsP
    exact ⟨hInv, rfl, rfl, NIZKState.inv_init _ _ κ, rfl,
      fun _ => ⟨keys.1, rfl, fun _ hm => absurd hm (by simp)⟩⟩

private theorem openSpendEntryOK_set_decided {cfg : VOLEACTConfig} {n κ : ℕ}
    {ck pk : List Bool} {sN : NIZKState n} {sp : List IssuerSpendPhase}
    (hsp : ∀ ph ∈ sp, OpenSpendEntryOK cfg κ ck pk sN ph) (sid : ℕ) (r : Option ℕ) :
    ∀ ph ∈ sp.set sid (.decided r), OpenSpendEntryOK cfg κ ck pk sN ph := fun p hp => by
  rcases List.mem_or_eq_of_mem_set hp with h | rfl
  · exact hsp p h
  · trivial

private theorem fnizk_zero_query_step {cfg : VOLEACTConfig} {n κ : ℕ}
    {C : Finset (Fin (n + 1))} (h0 : (0 : Fin (n + 1)) ∉ C)
    {sN sN' : NIZKState n} (hN : sN.Inv (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound)
    (hsecN : sN.secParam = κ) (nq : NIZKInput) {α : Type}
    {k : Option NIZKOutput → α} {r : α}
    (hr : (r, sN') ∈ (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
      (ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) (0, nq) >>=
        fun out => pure (k out)) sN).support) :
    ∃ out, r = k out ∧ (out, sN') = fnizkOnInput (actNIZKRel cfg.toVOLEACTRelConfig)
      cfg.stmtBound cfg.witBound cfg.proofBound 0 nq sN := by
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure] at hr
  supp_cases hr with ⟨⟨out, stN1⟩, hout, hfin, rfl⟩
  obtain ⟨_, _, _, hst⟩ := fnizkPartyCloseOracle_step hout hN hsecN
  rcases hst with ⟨hmem, _⟩ | ⟨_, hfn⟩
  · exact absurd hmem h0
  · exact ⟨out, hfin, hfn⟩

private theorem voleACTOnInput_issuer_fields {cfg : VOLEACTConfig} {n κ : ℕ}
    {C : Finset (Fin (n + 1))} {sN : NIZKState n}
    (x : ACTInput) {sP : VOLEACTState n} (hsec : sP.secParam = κ) (hcor : sP.corrupt = C)
    (hsp : (0 : Fin (n + 1)) ∉ C → ∃ pk, sP.issuerPK = some pk ∧
      ∀ ph ∈ sP.issuerSpends, OpenSpendEntryOK cfg κ sP.ck pk sN ph)
    {y : Option (ACTOutput n) × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnInput cfg 0 x).run sP)) :
    y.2.secParam = κ ∧ y.2.corrupt = C ∧ y.2.ck = sP.ck ∧
      ((0 : Fin (n + 1)) ∉ C → ∃ pk, y.2.issuerPK = some pk ∧
        ∀ ph ∈ y.2.issuerSpends, OpenSpendEntryOK cfg κ sP.ck pk sN ph) := by
  have hpure : ∀ {r}, y ∈ OracleComp.support
      (pure (r, sP) : OracleComp (partySpec (n + 1) NIZKInput NIZKOutput)
        (Option (ACTOutput n) × VOLEACTState n)) →
      y.2.secParam = κ ∧ y.2.corrupt = C ∧ y.2.ck = sP.ck ∧
        ((0 : Fin (n + 1)) ∉ C → ∃ pk, y.2.issuerPK = some pk ∧
          ∀ ph ∈ y.2.issuerSpends, OpenSpendEntryOK cfg κ sP.ck pk sN ph) :=
    fun h => by rw [OracleComp.eq_of_mem_supportWith_pure h]; exact ⟨hsec, hcor, rfl, hsp⟩
  cases x <;> dsimp only [voleACTOnInput, StateT.run] at hy <;> simp only [↓reduceIte] at hy
  all_goals try exact hpure hy
  case issueDecide idx accept =>
    cases hget : sP.issuerIssues[idx]? <;> simp only [hget] at hy <;> try exact hpure hy
    cases hph : ‹IssuerIssueEntry n›.phase <;> simp only [hph] at hy <;> try exact hpure hy
    split_ifs at hy
    · cases hsk : sP.issuerSK <;> simp only [hsk] at hy <;> try exact hpure hy
      obtain ⟨_, _, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      rw [OracleComp.eq_of_mem_supportWith_pure hy']; exact ⟨hsec, hcor, rfl, hsp⟩
    · rw [OracleComp.eq_of_mem_supportWith_pure hy]; exact ⟨hsec, hcor, rfl, hsp⟩
  case spendRefund sid refund? =>
    cases hget : sP.issuerSpends[sid]? <;> simp only [hget] at hy <;> try exact hpure hy
    cases ‹IssuerSpendPhase› <;> try exact hpure hy
    case pending d =>
      cases hrec : sP.findSpentRecord d.ctx d.nf <;> simp only [hrec] at hy
      · cases refund?
        · rw [OracleComp.eq_of_mem_supportWith_pure hy]
          exact ⟨hsec, hcor, rfl, fun h0 => let ⟨pk, hpk, hok⟩ := hsp h0
            ⟨pk, hpk, openSpendEntryOK_promoteQueued (openSpendEntryOK_set_decided hok sid none)⟩⟩
        · dsimp only at hy; split_ifs at hy <;> try exact hpure hy
          cases hsk : sP.issuerSK <;> simp only [hsk] at hy <;> try exact hpure hy
          obtain ⟨_, _, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
          rw [OracleComp.eq_of_mem_supportWith_pure hy']
          split_ifs
          · exact ⟨hsec, hcor, rfl, fun h0 => let ⟨pk, hpk, hok⟩ := hsp h0
              ⟨pk, hpk, openSpendEntryOK_resolveSpent (openSpendEntryOK_set_decided hok sid _)⟩⟩
          · exact ⟨hsec, hcor, rfl, hsp⟩
      · rw [OracleComp.eq_of_mem_supportWith_pure hy]
        exact ⟨hsec, hcor, rfl, fun h0 => let ⟨pk, hpk, hok⟩ := hsp h0
          ⟨pk, hpk, openSpendEntryOK_set_decided hok sid _⟩⟩

private theorem voleACTOnInput_client_fields {cfg : VOLEACTConfig} {n : ℕ} {i : Fin (n + 1)}
    (hi : i ≠ 0) (x : ACTInput) {sP : VOLEACTState n}
    {y : Option (ACTOutput n) × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnInput cfg i x).run sP)) :
    y.2.secParam = sP.secParam ∧ y.2.corrupt = sP.corrupt ∧ y.2.ck = sP.ck ∧
      y.2.issuerPK = sP.issuerPK ∧ y.2.issuerIssues = sP.issuerIssues ∧
      y.2.issuerSpends = sP.issuerSpends := by
  have hrfl : ∀ {r}, y ∈ OracleComp.support
      (pure (r, sP) : OracleComp (partySpec (n + 1) NIZKInput NIZKOutput)
        (Option (ACTOutput n) × VOLEACTState n)) →
      y.2.secParam = sP.secParam ∧ y.2.corrupt = sP.corrupt ∧ y.2.ck = sP.ck ∧
        y.2.issuerPK = sP.issuerPK ∧ y.2.issuerIssues = sP.issuerIssues ∧
        y.2.issuerSpends = sP.issuerSpends := fun h => by
    rw [OracleComp.eq_of_mem_supportWith_pure h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hqp : ∀ {q : List Bool → List Bool → Fin (n + 1) × NIZKInput}
      {k : List Bool → List Bool → Option NIZKOutput → Option (ACTOutput n) × VOLEACTState n},
      (∀ nf r o, (k nf r o).2.secParam = sP.secParam ∧ (k nf r o).2.corrupt = sP.corrupt ∧
        (k nf r o).2.ck = sP.ck ∧ (k nf r o).2.issuerPK = sP.issuerPK ∧
        (k nf r o).2.issuerIssues = sP.issuerIssues ∧ (k nf r o).2.issuerSpends = sP.issuerSpends) →
      y ∈ OracleComp.support
        (ProbOracleComp.sample (cfg.nullifierSample sP.secParam) >>= fun nf =>
          ProbOracleComp.sample (cfg.com.openSample sP.secParam) >>= fun r =>
            ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) (q nf r) >>=
              fun o => pure (k nf r o)) →
        y.2.secParam = sP.secParam ∧ y.2.corrupt = sP.corrupt ∧ y.2.ck = sP.ck ∧
          y.2.issuerPK = sP.issuerPK ∧ y.2.issuerIssues = sP.issuerIssues ∧
          y.2.issuerSpends = sP.issuerSpends := fun hk hz => by
    simp only [OracleComp.mem_supportWith_bind_iff] at hz
    rcases hz with ⟨nf, _, r, _, o, _, hz⟩
    rw [OracleComp.eq_of_mem_supportWith_pure hz]; exact hk nf r o
  cases x with
  | issueReq _ _ =>
    dsimp only [voleACTOnInput, StateT.run] at hy
    simp only [hi, ↓reduceIte] at hy
    split_ifs at hy <;> try exact hrfl hy
    refine hqp (fun _ _ o => ?_) hy
    rcases o with _ | out <;> try cases out
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | spendReq noteId ctx _ =>
    dsimp only [voleACTOnInput, StateT.run] at hy
    simp only [hi, ↓reduceIte] at hy
    split_ifs at hy <;> try exact hrfl hy
    cases hpk : sP.issuerPK with
    | none => simp only [hpk] at hy; exact hpk ▸ hrfl hy
    | some _ =>
      simp only [hpk] at hy
      cases hf : findVOLEACTNoteIdx (sP.wallets i) noteId ctx with
      | none => simp only [hf] at hy; exact hpk ▸ hrfl hy
      | some _ =>
        simp only [hf] at hy
        split_ifs at hy <;> try exact hpk ▸ hrfl hy
        exact hpk ▸ hqp (fun _ _ o => by
          rcases o with _ | out <;> (try cases out) <;> first
            | exact ⟨rfl, rfl, rfl, hpk.symm, rfl, rfl⟩
            | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hy
  | _ =>
    dsimp only [voleACTOnInput, StateT.run] at hy
    simp only [hi, ↓reduceIte] at hy
    exact hrfl hy

private theorem voleACTOnInput_preserves_fullInv {cfg : VOLEACTConfig} {n κ : ℕ}
    {C : Finset (Fin (n + 1))} (i : Fin (n + 1)) (x : ACTInput)
    {sP : VOLEACTState n} {sN : NIZKState n} (hfull : VOLEACTFullInv cfg κ C sP sN)
    {r : Option (ACTOutput n) × VOLEACTState n} {sN' : NIZKState n}
    (hr : (r, sN') ∈ (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
      ((voleACTOnInput cfg i x).run sP) sN).support) :
    VOLEACTFullInv cfg κ C r.2 sN' := by
  rcases hfull with ⟨hP, hsecP, hcor, hN, hsecN, hsp⟩
  obtain ⟨hsup, hN', hsecN', hV⟩ := runWith_fnizk_preserves hN hsecN hr
  have hP' := voleACTOnInput_preserves_inv cfg i x hP hsup
  by_cases hi : i = 0
  · subst hi
    have hf := voleACTOnInput_issuer_fields x hsecP hcor hsp hsup
    exact ⟨hP', hf.1, hf.2.1, hN', hsecN', fun h0 => let ⟨pk, hpk, hok⟩ := hf.2.2.2 h0
      ⟨pk, hpk, fun ph hm => hf.2.2.1 ▸ openSpendEntryOK_step_fnizk hV hok ph hm⟩⟩
  · have hf := voleACTOnInput_client_fields hi x hsup
    refine ⟨hP', hf.1.trans hsecP, hf.2.1.trans hcor, hN', hsecN', fun h0 => ?_⟩
    obtain ⟨pk, hpk, hok⟩ := hsp h0
    exact ⟨pk, hf.2.2.2.1.trans hpk, fun ph hm =>
      hf.2.2.1 ▸ openSpendEntryOK_step_fnizk hV hok ph (hf.2.2.2.2.2 ▸ hm)⟩

/-- Party-port step preservation of `VOLEACTFullInv cfg κ C` on `voleACTProtocol cfg n`. -/
theorem voleACTProtocol_step_inl_preserves_fullInv {cfg : VOLEACTConfig} {n κ : ℕ}
    (C : Finset (Fin (n + 1))) (i : Fin (n + 1)) (x : ACTInput)
    (sP : VOLEACTState n) (sN : NIZKState n) (hs : VOLEACTFullInv cfg κ C sP sN)
    (out : protocolSpec (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n)
      (.inl (i, x)))
    (sP' : VOLEACTState n) (sN' : NIZKState n)
    (hr : (out, (sP', sN')) ∈ (Machine.closeEval
      (((voleACTProtocol cfg n κ C).handle (.inl (i, x))).run (sP, sN))).support) :
    VOLEACTFullInv cfg κ C sP' sN' := by
  erw [Machine.mem_support_closeEval_map] at hr
  obtain ⟨⟨⟨res, sP''⟩, sN''⟩, hz, hy⟩ := hr
  dsimp only [hybridWrap, hybridWrapWith] at hz
  erw [closeEval_runFrom_liftParty] at hz
  have hsp : (sP', sN') = (sP'', sN'') := congrArg Prod.snd hy.symm
  obtain ⟨hp1, hp2⟩ := Prod.mk.inj hsp
  erw [hp1, hp2]; dsimp only [voleACTHybrid, StateT.run] at hz; simp only [hs.2.1, ↓reduceIte] at hz
  exact voleACTOnInput_preserves_fullInv i x hs hz

private def NonSpendNetFieldEq {n : ℕ} (sP sP' : VOLEACTState n) : Prop :=
  sP'.secParam = sP.secParam ∧ sP'.corrupt = sP.corrupt ∧ sP'.ck = sP.ck ∧
    sP'.issuerSpends = sP.issuerSpends ∧
    ((0 : Fin (n + 1)) ∉ sP.corrupt → sP'.issuerPK = sP.issuerPK)

private theorem nonSpendNetFieldEq_refl {n : ℕ} (sP : VOLEACTState n) :
    NonSpendNetFieldEq sP sP :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem nonSpendNetFieldEq_pure {n : ℕ} {sP sP' : VOLEACTState n} {r : ACTNetR n}
    {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support
      (pure (r, sP') : OracleComp (partySpec (n + 1) NIZKInput NIZKOutput)
        (ACTNetR n × VOLEACTState n)))
    (h : NonSpendNetFieldEq sP sP') : NonSpendNetFieldEq sP y.2 := by
  rw [OracleComp.eq_of_mem_supportWith_pure hy]
  exact h

private theorem nonSpendNet_query_fields {n : ℕ} {sP : VOLEACTState n}
    {nq : Fin (n + 1) × NIZKInput} {k : Option NIZKOutput → ACTNetR n × VOLEACTState n}
    {y : ACTNetR n × VOLEACTState n}
    (hk : ∀ o, NonSpendNetFieldEq sP (k o).2)
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) nq >>=
        fun o => pure (k o))) :
    NonSpendNetFieldEq sP y.2 := by
  obtain ⟨o, _, hp⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  rw [OracleComp.eq_of_mem_supportWith_pure hp]
  exact hk o

private theorem settleClientIssue_fields {cfg : VOLEACTConfig} {n : ℕ} (sP : VOLEACTState n)
    (reqId : ℕ) (cl : Fin (n + 1)) (ctx : List Bool) (amt : ℕ) (nf o c : List Bool)
    (sg : Option (List Bool)) :
    NonSpendNetFieldEq sP (settleClientIssue cfg sP reqId cl ctx amt nf o c sg) := by
  dsimp only [settleClientIssue]
  cases hpk : sP.issuerPK <;> cases sg <;> dsimp only <;> (try split_ifs) <;>
    exact ⟨rfl, rfl, rfl, rfl, fun _ => hpk.symm⟩

private theorem settleClientSpend_fields {cfg : VOLEACTConfig} {n : ℕ} (sP : VOLEACTState n)
    (an' : AnonState n) (sid : ℕ) (cl : Fin (n + 1)) (nid : ℕ) (ctx newNf : List Bool)
    (newC : ℕ) (newO newCom : List Bool) (rep? : Option (ℕ × List Bool)) :
    NonSpendNetFieldEq sP (settleClientSpend cfg { sP with anon := an' } sid cl nid ctx
      newNf newC newO newCom rep?) := by
  dsimp only [settleClientSpend]
  cases hpk : sP.issuerPK <;> cases rep? <;>
    cases findVOLEACTNoteIdx (sP.wallets cl) nid ctx <;> dsimp only <;> (try split_ifs) <;>
    exact ⟨rfl, rfl, rfl, rfl, fun _ => hpk.symm⟩

private theorem voleACTOnNet_other_preserves_fields {cfg : VOLEACTConfig} {n : ℕ}
    (q : ACTNetQ n) (hq1 : q ≠ .issuerPollSpend)
    (hq2 : ∀ sid, q ≠ .issuerFinishVerifySpend sid)
    {sP : VOLEACTState n} {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg q).run sP)) :
    NonSpendNetFieldEq sP y.2 := by
  have hpure : NonSpendNetFieldEq sP sP := nonSpendNetFieldEq_refl sP
  cases q <;> dsimp only [voleACTOnNet, StateT.run] at hy
  all_goals try exact absurd rfl hq1
  all_goals try exact absurd rfl (hq2 _)
  all_goals try exact nonSpendNetFieldEq_pure hy hpure
  case setCorruptPK =>
    rw [OracleComp.eq_of_mem_supportWith_pure hy]
    split_ifs with hg <;> [exact ⟨rfl, rfl, rfl, rfl, fun h0 => absurd hg.1 h0⟩; exact hpure]
  case clientSendIssue reqId =>
    rcases hget : sP.clientIssues[reqId]? with _ | ⟨_, ph⟩ <;> simp only [hget] at hy <;>
      try exact nonSpendNetFieldEq_pure hy hpure
    cases ph <;> dsimp only at hy <;> try exact nonSpendNetFieldEq_pure hy hpure
    exact nonSpendNet_query_fields
      (fun o => by rcases o with _ | ⟨_ | _ | _ | _⟩ <;> exact hpure) hy
  case deliverIssueReq reqId =>
    by_cases h0 : (0 : Fin (n + 1)) ∉ sP.corrupt <;> simp only [h0] at hy <;>
      try exact nonSpendNetFieldEq_pure hy hpure
    rcases hget : sP.clientIssues[reqId]? with _ | ⟨_, ph⟩ <;> simp only [hget] at hy <;>
      try exact nonSpendNetFieldEq_pure hy hpure
    cases ph <;> dsimp only at hy <;> try exact nonSpendNetFieldEq_pure hy hpure
    exact nonSpendNet_query_fields
      (fun o => by rcases o with _ | ⟨_ | _ | _ | _⟩ <;> exact hpure) hy
  case corruptIssueReq =>
    split_ifs at hy <;> first
      | exact nonSpendNet_query_fields
          (fun o => by rcases o with _ | ⟨_ | _ | _ | _⟩ <;> exact hpure) hy
      | exact nonSpendNetFieldEq_pure hy hpure
  case issuerFinishVerifyIssue idx =>
    rcases hget : sP.issuerIssues[idx]? with _ | ⟨_, _, _, _, _, ph⟩ <;>
      simp only [hget] at hy <;> try exact nonSpendNetFieldEq_pure hy hpure
    cases ph <;> dsimp only at hy <;> try exact nonSpendNetFieldEq_pure hy hpure
    exact nonSpendNet_query_fields (fun o => by
      rcases o with _ | ⟨_ | _ | _ | (_ | _)⟩ <;> exact hpure) hy
  case deliverIssueReply reqId issuerIdx _ =>
    rw [OracleComp.eq_of_mem_supportWith_pure hy]
    rcases sP.clientIssues[reqId]? with _ | ⟨_, ph⟩ <;> try exact hpure
    cases ph <;> dsimp only <;> try exact hpure
    · split_ifs <;> first | exact settleClientIssue_fields _ _ _ _ _ _ _ _ _ | exact hpure
    · split_ifs <;> try exact settleClientIssue_fields _ _ _ _ _ _ _ _ _
      rcases sP.issuerIssues[issuerIdx]? with _ | ⟨rid?, _, _, _, _, iph⟩ <;> try exact hpure
      cases rid? <;> cases iph <;> dsimp only <;> (try split_ifs) <;>
        first | exact settleClientIssue_fields _ _ _ _ _ _ _ _ _ | exact hpure
  case clientSendSpend sid =>
    rcases hget : sP.clientSpends[sid]? with _ | ⟨_, ph⟩ <;> simp only [hget] at hy <;>
      try exact nonSpendNetFieldEq_pure hy hpure
    cases ph <;> dsimp only at hy <;> try exact nonSpendNetFieldEq_pure hy hpure
    exact nonSpendNet_query_fields (fun o => by
      rcases o with _ | out <;> (try cases out) <;> dsimp only <;> try exact hpure
      rcases (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) _ _ sP.anon).1 with
        _ | ao <;> try exact hpure
      cases ao <;> exact hpure) hy
  case clientFinishSpend sid =>
    rw [OracleComp.eq_of_mem_supportWith_pure hy]
    rcases sP.clientSpends[sid]? with _ | ⟨_, ph⟩ <;> try exact hpure
    cases ph <;> dsimp only <;> try exact hpure
    rcases (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) _ _ sP.anon).1 with
      _ | ao <;> try exact hpure
    cases ao <;> first | exact settleClientSpend_fields _ _ _ _ _ _ _ _ _ _ _ | exact hpure

private theorem voleACTProtocol_step_inr_inl_to_net {cfg : VOLEACTConfig} {n κ : ℕ}
    {C : Finset (Fin (n + 1))} (qAct : ACTNetQ n)
    {sP : VOLEACTState n} {sN : NIZKState n} (hs : VOLEACTFullInv cfg κ C sP sN)
    {out : protocolSpec (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n)
      (.inr (.inl qAct))}
    {sP' : VOLEACTState n} {sN' : NIZKState n}
    (hr : (out, (sP', sN')) ∈ (Machine.closeEval
      (((voleACTProtocol cfg n κ C).handle (.inr (.inl qAct))).run (sP, sN))).support) :
    ∃ rAct, sP'.Inv cfg ∧
      ((rAct, sP'), sN') ∈ (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
        ((voleACTOnNet cfg qAct).run sP) sN).support := by
  dsimp only [voleACTProtocol, compose] at hr
  erw [Machine.mem_support_closeEval_map] at hr
  obtain ⟨⟨⟨_, sP1⟩, sN1⟩, hz, hy⟩ := hr
  erw [hybridWrap_handle_inr_inl, Machine.runFrom_map, Machine.closeEval_map,
    PMF.mem_support_map_iff] at hz
  obtain ⟨⟨⟨rAct, sP''⟩, sN''⟩, hz', hpr⟩ := hz
  obtain ⟨hpr1, rfl⟩ := Prod.mk.inj hpr
  have hsnd : sP1 = sP'' := (congrArg Prod.snd hpr1).symm
  erw [closeEval_runFrom_liftParty] at hz'
  have hsp2 : (sP', sN') = (sP'', sN'') := hsnd ▸ congrArg Prod.snd hy.symm
  obtain ⟨hp1, hp2⟩ := Prod.mk.inj hsp2
  erw [← hp1, ← hp2] at hz'
  dsimp only [voleACTHybrid, StateT.run] at hz'; simp only [hs.2.1, ↓reduceIte] at hz'
  exact ⟨rAct, voleACTOnNet_preserves_inv cfg qAct hs.1
    (runWith_fnizk_preserves hs.2.2.2.1 hs.2.2.2.2.1 hz').1, hz'⟩

/-- Outer-network step preservation of `VOLEACTFullInv cfg κ C` for `ACTNetQ.issuerPollSpend`. -/
theorem voleACTProtocol_step_inr_inl_issuerPollSpend_preserves_fullInv {cfg : VOLEACTConfig}
    {n κ : ℕ} (C : Finset (Fin (n + 1)))
    (sP : VOLEACTState n) (sN : NIZKState n) (hs : VOLEACTFullInv cfg κ C sP sN)
    (out : protocolSpec (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n)
      (.inr (.inl .issuerPollSpend)))
    (sP' : VOLEACTState n) (sN' : NIZKState n)
    (hr : (out, (sP', sN')) ∈ (Machine.closeEval
      (((voleACTProtocol cfg n κ C).handle (.inr (.inl .issuerPollSpend))).run (sP, sN))).support) :
    VOLEACTFullInv cfg κ C sP' sN' := by
  obtain ⟨rAct, hP', hrN⟩ := voleACTProtocol_step_inr_inl_to_net .issuerPollSpend hs hr
  rcases hs with ⟨_, hsecP, hcor, hN, hsecN, hsp⟩
  obtain ⟨_, hN', hsecN', hV⟩ := runWith_fnizk_preserves hN hsecN hrN
  dsimp only [voleACTOnNet, StateT.run] at hrN
  by_cases h0 : (0 : Fin (n + 1)) ∉ C
  · obtain ⟨pk, hpk, hok⟩ := hsp h0
    have hok' := openSpendEntryOK_step_fnizk hV hok
    have hsame : ∀ {an : AnonState n} {seen : List ℕ} {sp : List IssuerSpendPhase},
        (rAct, sP') = (.ack, { sP with
          corrupt := C, issuerPK := some pk, anon := an, seenAnonHandles := seen,
          issuerSpends := sp }) →
        (∀ ph ∈ sp, OpenSpendEntryOK cfg κ sP.ck pk sN' ph) →
        VOLEACTFullInv cfg κ C sP' sN' := fun heq hsp' => by
      have hst := congrArg Prod.snd heq
      dsimp only at hst
      rw [hst]
      exact ⟨hst ▸ hP', hsecP, rfl, hN', hsecN', fun _ => ⟨pk, rfl, hsp'⟩⟩
    have hpure_eq : ∀ {st : VOLEACTState n},
        ((rAct, sP'), sN') ∈ (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
          (pure (ACTNetR.ack, st)) sN).support → (rAct, sP') = (.ack, st) := fun hp => by
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hp
      exact congrArg Prod.fst hp
    simp only [hcor, h0, not_false_eq_true, ↓reduceIte, hpk] at hrN
    cases han : (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0 .pollReq sP.anon).1 with
    | none =>
      simp only [han] at hrN
      exact hsame (hpure_eq hrN) hok'
    | some ao =>
      simp only [han] at hrN
      cases ao with
      | handle _ | reply _ => exact hsame (hpure_eq hrN) hok'
      | req hAnon payload =>
        dsimp only at hrN
        split_ifs at hrN with hseen hdom <;> try exact hsame (hpure_eq hrN) hok'
        cases hrec : VOLEACTState.findSpentRecord (spendReqWireDecoder.decode payload).ctx
            (spendReqWireDecoder.decode payload).nf sP <;> simp only [hrec] at hrN
        · obtain ⟨out, hfin, hfn⟩ := fnizk_zero_query_step (hcor ▸ h0) hN hsecN _ hrN
          rcases out with _ | out <;> try exact hsame hfin hok'
          cases out <;> try exact hsame hfin hok'
          dsimp only at hfin
          refine hsame hfin fun ph hm => ?_
          rcases List.mem_append.mp hm with hmem | hmem
          · exact hok' ph hmem
          · rw [List.mem_singleton.mp hmem]
            simp only [decide_eq_true_eq] at hdom
            refine ⟨hsecP ▸ hdom.2.1, hsecP ▸ hdom.2.2, ?_⟩
            dsimp only [fnizkOnInput] at hfn
            split_ifs at hfn with hbd
            · obtain ⟨heq1, hr2⟩ := Prod.mk.inj hfn
              obtain ⟨rfl⟩ := Option.some.inj heq1
              rw [hr2]
              exact ⟨⟨0, .pending _ (spendReqWireDecoder.decode payload).proof⟩, by simp, rfl, rfl⟩
            · cases hfn
        · exact hsame (hpure_eq hrN) hok'
  · simp only [hcor, h0, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hrN
    rw [hrN.1.2]
    exact ⟨hrN.1.2 ▸ hP', hsecP, hcor, hN', hsecN', fun hc => absurd hc h0⟩

/-- Outer-network step preservation of `VOLEACTFullInv cfg κ C` for
`ACTNetQ.issuerFinishVerifySpend`. -/
theorem voleACTProtocol_step_inr_inl_issuerFinishVerifySpend_preserves_fullInv
    {cfg : VOLEACTConfig} {n κ : ℕ} (C : Finset (Fin (n + 1))) (sid : ℕ)
    (sP : VOLEACTState n) (sN : NIZKState n) (hs : VOLEACTFullInv cfg κ C sP sN)
    (out : protocolSpec (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n)
      (.inr (.inl (.issuerFinishVerifySpend sid))))
    (sP' : VOLEACTState n) (sN' : NIZKState n)
    (hr : (out, (sP', sN')) ∈ (Machine.closeEval
      (((voleACTProtocol cfg n κ C).handle
        (.inr (.inl (.issuerFinishVerifySpend sid)))).run (sP, sN))).support) :
    VOLEACTFullInv cfg κ C sP' sN' := by
  obtain ⟨rAct, hP', hrN⟩ :=
    voleACTProtocol_step_inr_inl_to_net (.issuerFinishVerifySpend sid) hs hr
  rcases hs with ⟨_, hsecP, hcor, hN, hsecN, hsp⟩
  obtain ⟨_, hN', hsecN', hV⟩ := runWith_fnizk_preserves hN hsecN hrN
  have hkeep : ∀ {an : AnonState n} {sp : List IssuerSpendPhase},
      (rAct, sP') = (.ack, { sP with anon := an, issuerSpends := sp }) →
      ((0 : Fin (n + 1)) ∉ C → ∀ pk, sP.issuerPK = some pk →
        ∀ ph ∈ sp, OpenSpendEntryOK cfg κ sP.ck pk sN' ph) →
      VOLEACTFullInv cfg κ C sP' sN' := fun heq hok' => by
    have hst : sP' = { sP with anon := _, issuerSpends := _ } := congrArg Prod.snd heq
    rw [hst]
    exact ⟨hst ▸ hP', hsecP, hcor, hN', hsecN', fun h0 => let ⟨pk, hpk, _⟩ := hsp h0
      ⟨pk, hpk, hok' h0 pk hpk⟩⟩
  have hunch : (0 : Fin (n + 1)) ∉ C → ∀ pk, sP.issuerPK = some pk →
      ∀ ph ∈ sP.issuerSpends, OpenSpendEntryOK cfg κ sP.ck pk sN' ph := fun h0 pk' hpk' =>
    let ⟨pk, hpk, hok⟩ := hsp h0
    Option.some.inj (hpk.symm.trans hpk') ▸ openSpendEntryOK_step_fnizk hV hok
  dsimp only [voleACTOnNet, StateT.run] at hrN
  cases hget : sP.issuerSpends[sid]? <;> simp only [hget] at hrN
  · rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hrN
    exact hkeep (congrArg Prod.fst hrN) hunch
  · cases ‹IssuerSpendPhase› with
    | verifying hVer d =>
      by_cases h0 : (0 : Fin (n + 1)) ∉ C
      · obtain ⟨pk, hpk, hok⟩ := hsp h0
        have hver := hok (.verifying hVer d) (List.mem_of_getElem? hget)
        obtain ⟨out, hfin, hfn⟩ := fnizk_zero_query_step (hcor ▸ h0) hN hsecN _ hrN
        rcases out with _ | out <;> try exact hkeep hfin hunch
        cases out with
        | verified b =>
          cases b
          · exact hkeep hfin (fun _ pk' hpk' =>
              openSpendEntryOK_set_decided (hunch h0 pk' hpk') sid none)
          · dsimp only [fnizkOnInput] at hfn
            rcases hver.2.2 with ⟨ev, hev, hown, hevph⟩
            simp only [hev, hown, beq_self_eq_true, ↓reduceIte] at hfn
            cases hpe : ev.phase <;> simp [hpe] at hfn
            cases ‹Bool› <;> simp at hfn
            simp only [hpe] at hevph
            cases hrec : VOLEACTState.findSpentRecord d.ctx d.nf sP <;> simp only [hrec] at hfin
            · refine hkeep hfin fun _ pk' hpk' ph' hm' => ?_
              rcases List.mem_or_eq_of_mem_set hm' with hm0 | rfl
              · exact hunch h0 pk' hpk' ph' hm0
              · split_ifs <;>
                  exact Option.some.inj (hpk.symm.trans hpk') ▸ ⟨hver.1, hver.2.1, hevph⟩
            · exact hkeep hfin (fun _ pk' hpk' =>
                openSpendEntryOK_set_decided (hunch h0 pk' hpk') sid _)
        | _ => exact hkeep hfin hunch
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure] at hrN
        supp_cases hrN with ⟨⟨out, stN1⟩, hout, hfin, rfl⟩
        obtain ⟨_, _, _, hst⟩ := fnizkPartyCloseOracle_step hout hN hsecN
        rcases hst with ⟨_, rfl, _⟩ | ⟨hnot, _⟩
        · exact hkeep hfin (fun hc => absurd hc h0)
        · exact absurd (hcor ▸ hnot) h0
    | queued _ | pending _ | decided _ =>
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hrN
      exact hkeep (congrArg Prod.fst hrN) hunch

/-- Outer-network step preservation of `VOLEACTFullInv cfg κ C` for non-spend `ACTNetQ` queries. -/
theorem voleACTProtocol_step_inr_inl_other_preserves_fullInv {cfg : VOLEACTConfig} {n κ : ℕ}
    (C : Finset (Fin (n + 1))) (qAct : ACTNetQ n) (hq1 : qAct ≠ .issuerPollSpend)
    (hq2 : ∀ sid, qAct ≠ .issuerFinishVerifySpend sid)
    (sP : VOLEACTState n) (sN : NIZKState n) (hs : VOLEACTFullInv cfg κ C sP sN)
    (out : protocolSpec (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n)
      (.inr (.inl qAct)))
    (sP' : VOLEACTState n) (sN' : NIZKState n)
    (hr : (out, (sP', sN')) ∈ (Machine.closeEval
      (((voleACTProtocol cfg n κ C).handle (.inr (.inl qAct))).run (sP, sN))).support) :
    VOLEACTFullInv cfg κ C sP' sN' := by
  obtain ⟨_, hP', hrN⟩ := voleACTProtocol_step_inr_inl_to_net qAct hs hr
  rcases hs with ⟨_, hsecP, hcor, hN, hsecN, hsp⟩
  obtain ⟨hsup, hN', hsecN', hV⟩ := runWith_fnizk_preserves hN hsecN hrN
  have hf := voleACTOnNet_other_preserves_fields qAct hq1 hq2 hsup
  refine ⟨hP', hf.1.trans hsecP, hf.2.1.trans hcor, hN', hsecN', fun h0 => ?_⟩
  obtain ⟨pk, hpk, hok⟩ := hsp h0
  refine ⟨pk, (hf.2.2.2.2 (hcor ▸ h0)).trans hpk, fun ph hm => ?_⟩
  rw [hf.2.2.1]
  exact openSpendEntryOK_step_fnizk hV hok ph (hf.2.2.2.1 ▸ hm)

/-- Outer-network step preservation of `VOLEACTFullInv cfg κ C` on `voleACTProtocol cfg n`. -/
theorem voleACTProtocol_step_inr_inl_preserves_fullInv {cfg : VOLEACTConfig} {n κ : ℕ}
    (C : Finset (Fin (n + 1))) (qAct : ACTNetQ n)
    (sP : VOLEACTState n) (sN : NIZKState n) (hs : VOLEACTFullInv cfg κ C sP sN)
    (out : protocolSpec (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n)
      (.inr (.inl qAct)))
    (sP' : VOLEACTState n) (sN' : NIZKState n)
    (hr : (out, (sP', sN')) ∈ (Machine.closeEval
      (((voleACTProtocol cfg n κ C).handle (.inr (.inl qAct))).run (sP, sN))).support) :
    VOLEACTFullInv cfg κ C sP' sN' := by
  by_cases hq1 : qAct = .issuerPollSpend
  · subst hq1
    exact voleACTProtocol_step_inr_inl_issuerPollSpend_preserves_fullInv C sP sN hs out sP' sN' hr
  · by_cases hq2 : ∀ sid, qAct ≠ .issuerFinishVerifySpend sid
    · exact voleACTProtocol_step_inr_inl_other_preserves_fullInv C qAct hq1 hq2
        sP sN hs out sP' sN' hr
    · rw [not_forall_not] at hq2
      obtain ⟨sid, rfl⟩ := hq2
      exact voleACTProtocol_step_inr_inl_issuerFinishVerifySpend_preserves_fullInv C sid
        sP sN hs out sP' sN' hr

/-- Combined protocol-step preservation of `VOLEACTFullInv cfg κ C` across party, network, and
`fnizk` subroutine activations. -/
theorem voleACTProtocol_step_preserves_fullInv {cfg : VOLEACTConfig} {n κ : ℕ}
    (C : Finset (Fin (n + 1))) (q₀ : (Fin (n + 1) × ACTInput) ⊕ ACTFullNetQ n)
    (sP : VOLEACTState n) (sN : NIZKState n) (hs : VOLEACTFullInv cfg κ C sP sN)
    (out : protocolSpec (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) q₀)
    (sP' : VOLEACTState n) (sN' : NIZKState n)
    (hr : (out, (sP', sN')) ∈ (Machine.closeEval
      (((voleACTProtocol cfg n κ C).handle q₀).run (sP, sN))).support) :
    VOLEACTFullInv cfg κ C sP' sN' := by
  rcases q₀ with ⟨i, x⟩ | qAct | subQ
  · exact voleACTProtocol_step_inl_preserves_fullInv C i x sP sN hs out sP' sN' hr
  · exact voleACTProtocol_step_inr_inl_preserves_fullInv C qAct sP sN hs out sP' sN' hr
  · rcases hs with ⟨hP, hsecP, hcor, hN, hsecN, hsp⟩
    dsimp only [voleACTProtocol, compose] at hr
    erw [Machine.mem_support_closeEval_map] at hr
    obtain ⟨⟨⟨_, sP1⟩, sN1⟩, hz, hy⟩ := hr
    erw [hybridWrap_handle_inr_inr, Machine.runFrom_map, Machine.closeEval_map,
      PMF.mem_support_map_iff] at hz
    obtain ⟨⟨_, sN''⟩, hrun, hpr⟩ := hz
    obtain ⟨hpr1, rfl⟩ := Prod.mk.inj hpr
    have hsnd : sP1 = sP := (congrArg Prod.snd hpr1).symm
    have hsp2 : (sP', sN') = (sP, sN'') := hsnd ▸ congrArg Prod.snd hy.symm
    obtain ⟨hp1, hp2⟩ := Prod.mk.inj hsp2
    erw [hp1]
    erw [Machine.runFrom_query] at hrun
    dsimp only at hrun
    rcases subQ with ⟨j, xN⟩ | bq
    · by_cases hj : j ∈ C
      · erw [corruptRouter_handle_inr_inl_of_mem C _ hj, StateT.run_map, Machine.closeEval_map,
          PMF.mem_support_map_iff] at hrun
        obtain ⟨⟨_, sN'''⟩, hsub, hsubEq⟩ := hrun
        obtain ⟨_, rfl⟩ := Prod.mk.inj hsubEq
        erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsub
        erw [hp2.trans (congrArg Prod.snd hsub)]
        refine ⟨hP, hsecP, hcor, hN.onInput j xN, (fnizkOnInput_secParam_eq j xN).trans hsecN,
          fun h0 => let ⟨pk, hpk, hok⟩ := hsp h0; ⟨pk, hpk, openSpendEntryOK_step_fnizk
            (fun _ _ h => nizkVerifyEntryOK_onInput h j xN) hok⟩⟩
      · erw [corruptRouter_handle_inr_inl_of_notMem C _ hj, StateT.run_pure,
          Machine.mem_support_closeEval_pure] at hrun
        erw [hp2.trans (congrArg Prod.snd hrun)]; exact ⟨hP, hsecP, hcor, hN, hsecN, hsp⟩
    · erw [corruptRouter_handle_inr_inr, StateT.run_map, Machine.closeEval_map,
        PMF.mem_support_map_iff] at hrun
      obtain ⟨⟨_, sN'''⟩, hsub, hsubEq⟩ := hrun
      obtain ⟨_, rfl⟩ := Prod.mk.inj hsubEq
      erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsub
      erw [hp2.trans (congrArg Prod.snd hsub)]
      refine ⟨hP, hsecP, hcor, hN.onBackdoor bq, (fnizkOnBackdoor_secParam_eq bq).trans hsecN,
        fun h0 => let ⟨pk, hpk, hok⟩ := hsp h0; ⟨pk, hpk, openSpendEntryOK_step_fnizk
          (fun _ _ h => nizkVerifyEntryOK_onBackdoor hN hsecN h bq) hok⟩⟩

private theorem mem_support_voleACTProtocol_init {cfg : VOLEACTConfig} {n κ : ℕ}
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR)
    {C : Finset (Fin (n + 1))} {st₀ : (execMachine (voleACTProtocol cfg n) A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (voleACTProtocol cfg n) A κ C).init.eval.support) :
    VOLEACTFullInv cfg κ C st₀.2.1 st₀.2.2 ∧
      st₀.2.1.ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support ∧
      st₀.2.1.issuerIssues = [] ∧ st₀.2.2 = ({ secParam := κ } : NIZKState n) := by
  let s02 : VOLEACTState n × NIZKState n := st₀.2
  have hinitP : s02 ∈ (ProbComp.eval ((pure { secParam := κ } : ProbComp (NIZKState n)) >>=
      fun sN => voleACTInit cfg n κ C >>= fun sP => pure (sP, sN))).support :=
    (mem_support_execMachine_init hst₀).2
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hinitP
  rcases hinitP with ⟨sN₀, hsN₀, hinitP⟩
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hinitP
  rcases hinitP with ⟨sP₀, hsP₀, hinitP⟩
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsN₀ hinitP
  have hinv := voleACTInit_fullInv cfg n κ C hsP₀
  dsimp only [voleACTInit] at hsP₀
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsP₀
  rcases hsP₀ with ⟨ck, hck, hsP₀⟩
  have hck' : sP₀.ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support ∧ sP₀.issuerIssues = [] := by
    split_ifs at hsP₀
    · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsP₀; rw [hsP₀]; exact ⟨hck, rfl⟩
    · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsP₀
      rcases hsP₀ with ⟨keys, _, hsP₀⟩
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsP₀; rw [hsP₀]; exact ⟨hck, rfl⟩
  have hp1 : st₀.2.1 = sP₀ := congrArg Prod.fst hinitP
  have hp2 : st₀.2.2 = sN₀ := congrArg Prod.snd hinitP
  rw [hp1, hp2, hsN₀]; exact ⟨hinv, hck'.1, hck'.2, rfl⟩

/-- **Full-execution state invariant for `voleACTProtocol cfg n`:** starting from `init` under any
adversary `A`, corruption set `C`, and UC program `prog`, every reachable
`(VOLEACTState, NIZKState)` pair satisfies `VOLEACTFullInv cfg κ C`. -/
theorem mem_support_execMachine_voleACTProtocol_inv (cfg : VOLEACTConfig) {n κ : ℕ}
    {AdvQ AdvR α : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1)))
    (prog : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (voleACTProtocol cfg n) A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (voleACTProtocol cfg n) A κ C).init.eval.support)
    {a : α}
    (hx : (a, st₁) ∈
      (Machine.closeEval ((execMachine (voleACTProtocol cfg n) A κ C).runFrom prog st₀)).support) :
    let (_, (sP₁, sN₁)) := st₁
    VOLEACTFullInv cfg κ C sP₁ sN₁ :=
  execMachine_invariant_of_mem_support_runFrom (voleACTProtocol cfg n) A κ C
    (fun s₁ s₂ => VOLEACTFullInv cfg κ C s₁.1 s₁.2 → VOLEACTFullInv cfg κ C s₂.1 s₂.2)
    (fun _ h => h) (fun h1 h2 h => h2 (h1 h))
    (fun q₀ ⟨sP, sN⟩ ⟨out, sP', sN'⟩ hr hs =>
      voleACTProtocol_step_preserves_fullInv C q₀ sP sN hs out sP' sN' hr)
    prog st₀ hx (mem_support_voleACTProtocol_init A hst₀).1

private theorem exec_voleACT_queryParty_support {cfg : VOLEACTConfig} {n κ : ℕ}
    {AdvQ AdvR : Type}
    {A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR}
    {C : Finset (Fin (n + 1))} {i : Fin (n + 1)} (hi : i ∉ C) (x : ACTInput)
    {st : (execMachine (voleACTProtocol cfg n) A κ C).State} (hsec : st.2.1.secParam = κ)
    {out : Option (ACTOutput n)} {st' : (execMachine (voleACTProtocol cfg n) A κ C).State}
    (hp : (out, st') ∈ (Machine.closeEval ((execMachine (voleACTProtocol cfg n) A κ C).runFrom
      (queryParty i x) st)).support) :
    ((out, (st'.2.1 : VOLEACTState n)), (st'.2.2 : NIZKState n)) ∈
      (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
        ((voleACTOnInput cfg i x).run st.2.1) st.2.2).support := by
  rw [queryParty, Machine.runFrom_query] at hp
  erw [execMachine_handle_inl_of_notMem _ A κ C hi, Machine.closeEval_map,
    PMF.mem_support_map_iff] at hp
  obtain ⟨⟨out', sp'⟩, hp', hmk⟩ := hp
  erw [Machine.closeEval_map, PMF.mem_support_map_iff] at hp'
  obtain ⟨⟨⟨rep, sP1⟩, sN1⟩, hrunW, heq⟩ := hp'
  dsimp only [hybridWrap, hybridWrapWith] at hrunW
  erw [closeEval_runFrom_liftParty] at hrunW
  have h1 := congrArg Prod.fst hmk
  have h2 := congrArg Prod.snd hmk
  have he1 := congrArg Prod.fst heq
  have he2 := congrArg Prod.snd heq
  dsimp only at h1 h2 he1 he2
  have hsEq : st'.2 = (sP1, sN1) := by rw [← h2]; exact he2.symm
  rw [← h1, ← he1, hsEq]
  dsimp only [voleACTHybrid, StateT.run] at hrunW; simp only [hsec, ↓reduceIte] at hrunW
  exact hrunW

private theorem exec_voleACT_queryParty_pure {cfg : VOLEACTConfig} {n κ : ℕ}
    {AdvQ AdvR : Type}
    {A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR}
    {C : Finset (Fin (n + 1))} {i : Fin (n + 1)} (hi : i ∉ C) {x : ACTInput}
    {st : (execMachine (voleACTProtocol cfg n) A κ C).State} (hsec : st.2.1.secParam = κ)
    {r : Option (ACTOutput n) × VOLEACTState n}
    (hpure : (voleACTOnInput cfg i x).run st.2.1 = pure r)
    {out : Option (ACTOutput n)} {st' : (execMachine (voleACTProtocol cfg n) A κ C).State}
    (hp : (out, st') ∈ (Machine.closeEval ((execMachine (voleACTProtocol cfg n) A κ C).runFrom
      (queryParty i x) st)).support) :
    out = r.1 := by
  let sP : VOLEACTState n := st.2.1
  let sP' : VOLEACTState n := st'.2.1
  let sN : NIZKState n := st.2.2
  let sN' : NIZKState n := st'.2.2
  have hw : ((out, sP'), sN') ∈ (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
      ((voleACTOnInput cfg i x).run sP) sN).support :=
    exec_voleACT_queryParty_support hi x hsec hp
  rw [hpure, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hw
  exact (Prod.mk.inj (Prod.mk.inj hw).1).1

private theorem pmf_bool_eq_pure_false {p : PMF Bool} (h : p true = 0) : p = PMF.pure false := by
  ext b; cases b
  · have hsum : p false + p true = 1 := by
      simpa only [tsum_fintype, Fintype.sum_bool, add_comm] using p.tsum_coe
    rw [h, add_zero] at hsum; simp [hsum]
  · simp [h]

private theorem execMachine_voleACT_run_eq_pure_false (cfg : VOLEACTConfig) {n κ : ℕ}
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1)))
    (prog : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) Bool)
    (hcontra : ∀ st₀ stFin,
      st₀ ∈ (execMachine (voleACTProtocol cfg n) A κ C).init.eval.support →
      (true, stFin) ∈ (Machine.closeEval ((execMachine (voleACTProtocol cfg n) A κ C).runFrom
        prog st₀)).support → False) :
    ((execMachine (voleACTProtocol cfg n) A κ C).run prog).eval = PMF.pure false := by
  refine pmf_bool_eq_pure_false ((PMF.apply_eq_zero_iff _ true).mpr fun hmem => ?_)
  change true ∈ (Machine.closeEval (ProbOracleComp.sample (execMachine (voleACTProtocol cfg n)
    A κ C).init >>= fun st₀ =>
    Prod.fst <$> (execMachine (voleACTProtocol cfg n) A κ C).runFrom prog st₀)).support at hmem
  erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hmem
  obtain ⟨st₀, hst₀, hmap⟩ := hmem
  rw [Machine.closeEval_sample] at hst₀
  rw [Machine.closeEval_map, PMF.mem_support_map_iff] at hmap
  obtain ⟨⟨_, stFin⟩, hrun, hb⟩ := hmap
  dsimp only at hb
  subst hb
  exact hcontra st₀ stFin hst₀ hrun

/-- Concrete `(V4)` spend-authorization soundness experiment for `voleACTProtocol cfg n`: the
environment `env` runs arbitrarily against `A`, then issuer `0` polls `.pollPendingSpend`; the
experiment succeeds (`true`) iff `0` observes a `.pendingSpend _ ctx debit` failing
`ctx.length ≤ cfg.ctxBound κ`, `debit < cfg.maxCredit κ`, or lacking a `witBound`-bounded `(V4)`
witness in `actNIZKRel`. -/
@[expose] noncomputable def voleACTSpendAuthGame (cfg : VOLEACTConfig) (n : ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (env : ℕ → List Bool → ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) Unit)
    (κ : ℕ) : Game :=
  ((execMachine (voleACTProtocol cfg n) A κ C).run (do
    env κ z
    match ← queryParty (0 : Fin (n + 1)) .pollPendingSpend with
    | some (.pendingSpend _ ctx debit) =>
      letI := Classical.propDecidable
      return decide (¬ (ctx.length ≤ cfg.ctxBound κ ∧ debit < cfg.maxCredit κ ∧
        ∃ ck pk nf c' w, w.length ≤ cfg.witBound κ ∧
          actNIZKRel cfg.toVOLEACTRelConfig κ
            (encActNIZKStmt (ck, .spend ⟨pk, ctx, nf, debit, c'⟩)) w = true))
    | _ => return false)).eval

/-- **Unconditional `0`-error `(V4)` spend-authorization soundness (`Game.SuccWithin`):** over
arbitrary adversaries `A`, corruption sets `C`, resource predicates `Within`, and UC environments,
every `.pendingSpend` accepted by issuer `0` satisfies `(ctxBound, maxCredit)` bounds and admits a
valid `witBound`-bounded `(V4)` `actNIZKRel` witness (and certified `Conservation.wordTag` opening
via `actNIZKRel_spend_iff`). -/
theorem voleACT_spendAuthSoundness_succWithin (cfg : VOLEACTConfig) (n : ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) Unit) →
      Prop) :
    Game.SuccWithin (voleACTSpendAuthGame cfg n A C z) Within (fun _ _ => 0) := by
  intro κ _ env _
  have heq : voleACTSpendAuthGame cfg n A C z env κ = PMF.pure false := by
    refine execMachine_voleACT_run_eq_pure_false cfg A C _ fun st₀ stFin hst₀ hrun => ?_
    erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hrun
    obtain ⟨⟨_, st₁⟩, h1, h2⟩ := hrun
    have hfull := mem_support_execMachine_voleACTProtocol_inv cfg A C (env κ z) hst₀ h1
    erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at h2
    obtain ⟨⟨out, st₂⟩, hpoll, hfin⟩ := h2
    by_cases h0 : (0 : Fin (n + 1)) ∈ C
    · erw [queryParty, Machine.runFrom_query, execMachine_handle_inl_of_mem _ A κ C h0,
        StateT.run_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hpoll
      cases hpoll; erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff]
        at hfin
      cases (Prod.mk.inj hfin).1
    · let s1P : VOLEACTState n := st₁.2.1
      have hout : out = s1P.nextPendingSpend := exec_voleACT_queryParty_pure h0 hfull.2.1
        (show (voleACTOnInput cfg 0 .pollPendingSpend).run s1P =
          pure (s1P.nextPendingSpend, s1P) by simp [voleACTOnInput, StateT.run]) hpoll
      subst hout; cases hnp : s1P.nextPendingSpend with
      | none =>
        simp only [hnp] at hfin
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hfin
        cases (Prod.mk.inj hfin).1
      | some o => cases o with
        | pendingSpend sid ctx debit =>
          simp only [hnp] at hfin
          erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hfin
          have hdec := (Prod.mk.inj hfin).1
          dsimp only [VOLEACTState.nextPendingSpend] at hnp
          obtain ⟨l₁, ⟨ph, idx⟩, l₂, hEq, hm', _⟩ := List.findSome?_eq_some_iff.mp hnp
          have hm : (ph, idx) ∈ s1P.issuerSpends.zipIdx := by rw [hEq]; simp
          cases ph with
          | verifying _ _ | queued _ | decided _ => cases hm'
          | pending d =>
            simp only [Option.some.injEq, ACTOutput.pendingSpend.injEq] at hm'
            obtain ⟨_, rfl, rfl⟩ := hm'
            obtain ⟨pk, _, hsp⟩ := hfull.2.2.2.2.2 h0
            have hd := hsp (.pending d) (List.fst_mem_of_mem_zipIdx hm); dsimp only at hd
            have hne := @of_decide_eq_true _ (Classical.propDecidable _) hdec.symm
            exact hne ⟨hd.1, hd.2.1, s1P.ck, pk, d.nf, d.changeCom, hd.2.2⟩
        | _ =>
          simp only [hnp] at hfin
          erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hfin
          cases (Prod.mk.inj hfin).1
  simp [Game.succProbability, heq]

/-! ### Concrete immediate spend-view anonymity (`Game.IndistinguishableWithin`) on `fact` -/

/-- Query predicate restricting an adversary/environment suffix after two honest `spendReq`
submissions to issuer `pollPendingSpend`, issuer `spendRefund`, and backdoor `.poll`. -/
@[expose] def FactPollSpendOnly {n : ℕ} :
    ((Fin (n + 1) × ACTInput) ⊕ RoutedNetQ (n + 1) ACTInput ACTBackQ) → Prop
  | .inl (0, .pollPendingSpend) => True
  | .inl (0, .spendRefund _ _) => True
  | .inr (.inr .poll) => True
  | _ => False

/-- Two-client spend-order concrete game on `fact` from a state `s₀`: honest clients `i` and `j`
submit matched admissible spends `(nid₁, ctx, debit)` and `(nid₂, ctx, debit)` in order `(i, j)`
(`swapped = false`) or `(j, i)` (`swapped = true`), followed by an arbitrary `FactPollSpendOnly`
distinguishing suffix `prog κ z`. -/
@[expose] noncomputable def factSpendOrderGame (maxCredit ctxBound : ℕ → ℕ) {n : ℕ}
    (C : Finset (Fin (n + 1))) (s₀ : ACTState n) (i j : Fin (n + 1)) (nid₁ nid₂ : ℕ)
    (ctx : List Bool) (debit : ℕ) (swapped : Bool) (z : List Bool)
    (prog : ℕ → List Bool → ProbOracleComp
      (execSpec (n + 1) ACTInput (ACTOutput n)
        (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) Bool)
    (κ : ℕ) : Game :=
  let M := execMachine (fact n maxCredit ctxBound).toProtocol (dummyAdversary (n + 1) _ _) κ C
  (Machine.closeProgram (Prod.fst <$> M.runFrom (do
    if swapped then
      let _ ← queryParty j (.spendReq nid₂ ctx debit)
      let _ ← queryParty i (.spendReq nid₁ ctx debit)
    else
      let _ ← queryParty i (.spendReq nid₁ ctx debit)
      let _ ← queryParty j (.spendReq nid₂ ctx debit)
    prog κ z) (PUnit.unit, s₀))).eval

private theorem fact_spendOrder_prog_eq (maxCredit ctxBound : ℕ → ℕ) {n κ : ℕ}
    (C : Finset (Fin (n + 1))) (s₁₂ s₂₁ : ACTState n)
    (hrel0 : s₁₂.mapSpendPrivate (fun _ => 0) (fun _ => 0) =
      s₂₁.mapSpendPrivate (fun _ => 0) (fun _ => 0))
    (prog : ProbOracleComp
      (execSpec (n + 1) ACTInput (ACTOutput n)
        (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) Bool)
    (hq : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) FactPollSpendOnly) prog) :
    let M := execMachine (fact n maxCredit ctxBound).toProtocol (dummyAdversary (n + 1) _ _) κ C
    Prod.fst <$> M.runFrom prog (PUnit.unit, s₁₂) =
      Prod.fst <$> M.runFrom prog (PUnit.unit, s₂₁) := by
  intro M
  simp only [map_eq_pure_bind]
  refine Machine.runFrom_intertwine M M FactPollSpendOnly
    (fun p₁ p₂ => p₁.2.mapSpendPrivate (fun _ => 0) (fun _ => 0) =
      p₂.2.mapSpendPrivate (fun _ => 0) (fun _ => 0))
    prog hq (PUnit.unit, s₁₂) (PUnit.unit, s₂₁) hrel0 (fun p => pure p.1) (fun p => pure p.1)
    (fun _ _ _ _ => rfl) fun q ⟨_, s₁⟩ ⟨_, s₂⟩ k₁ k₂ hp hR hcont => ?_
  dsimp only [execMachine, Machine.comp, liftAdversary, dummyAdversary, corruptRouter,
    IdealFunctionality.toProtocol, fact] at hR s₁ s₂ ⊢
  rcases q with ⟨k, x⟩ | ⟨⟨_, _⟩ | bq⟩
  · cases k using Fin.cases with
    | succ _ => cases hp
    | zero =>
      by_cases h0 : (0 : Fin (n + 1)) ∈ C
      · cases x <;> cases hp <;>
          erw [execMachine_handle_inl_of_mem _ _ κ C h0, StateT.run_pure, pure_bind, pure_bind] <;>
          exact hcont none _ _ hR
      · cases x <;> cases hp <;>
          erw [execMachine_handle_inl_of_notMem _ _ κ C h0,
            execMachine_handle_inl_of_notMem _ _ κ C h0] <;>
          simp only [fact, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
            map_pure]
        · rw [show (factOnInput maxCredit ctxBound 0 .pollPendingSpend s₁).1 =
              (factOnInput maxCredit ctxBound 0 .pollPendingSpend s₂).1 by
            rw [← factOnInput_zero_pollPendingSpend_mapSpendPrivate maxCredit ctxBound
                (fun _ => 0) (fun _ => 0) s₁, hR,
              factOnInput_zero_pollPendingSpend_mapSpendPrivate]]
          exact hcont _ _ _ hR
        · have hfn := fun (t : ACTState n) => factOnInput_zero_spendRefund_mapSpendPrivate
            maxCredit ctxBound (fun _ => 0) (fun _ => 0) ‹ℕ› ‹Option ℕ› t
          have h1 := hfn s₁
          have h2 := hfn s₂
          rw [hR] at h1
          rw [← congrArg Prod.fst h1, congrArg Prod.fst h2]
          exact hcont _ _ _ ((congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2))
  · cases hp
  · cases bq <;> cases hp
    erw [execMachine_handle_inr, execMachine_handle_inr]
    dsimp only [dummyAdversary, Machine.liftRight, Machine.id, liftNet, StateT.run, StateT.lift,
      MonadLift.monadLift, liftM]
    erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_query,
      corruptRouter_handle_inr_inr, StateT.run_map, StateT.run_map]
    simp only [fact, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
      Machine.liftRightProgram_pure, Machine.runFrom_pure]
    erw [map_pure, map_pure, pure_bind, pure_bind]
    have hp' : (factOnBackdoor maxCredit .poll s₁).1 = (factOnBackdoor maxCredit .poll s₂).1 := by
      rw [← factOnBackdoor_poll_mapSpendPrivate maxCredit (fun _ => 0) (fun _ => 0) s₁, hR,
        factOnBackdoor_poll_mapSpendPrivate]
    exact Eq.trans (congrArg (fun v => k₁ (Sum.inr v, _)) hp') (hcont _ _ _ hR)

private theorem fact_spendOrder_pre_eq (maxCredit ctxBound : ℕ → ℕ) {n κ : ℕ}
    (C : Finset (Fin (n + 1))) (s₀ : ACTState n) {a b : Fin (n + 1)}
    (haC : a ∉ C) (hbC : b ∉ C) (ua ub : ℕ) (ctx : List Bool) (debit : ℕ)
    {α : Type} (cont : ProbOracleComp
      (execSpec (n + 1) ACTInput (ACTOutput n)
        (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) α) :
    let M := execMachine (fact n maxCredit ctxBound).toProtocol (dummyAdversary (n + 1) _ _) κ C
    let s₁ := (factOnInput maxCredit ctxBound a (.spendReq ua ctx debit) s₀).2
    let s₂ := (factOnInput maxCredit ctxBound b (.spendReq ub ctx debit) s₁).2
    M.runFrom (do let _ ← queryParty a (.spendReq ua ctx debit)
                  let _ ← queryParty b (.spendReq ub ctx debit)
                  cont) (PUnit.unit, s₀) =
      M.runFrom cont (PUnit.unit, s₂) := by
  intro M s₁ s₂; dsimp only [M]
  erw [Machine.runFrom_bind, queryParty, Machine.runFrom_query,
    execMachine_handle_inl_of_notMem _ _ κ C haC]
  simp only [fact, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure, map_pure,
    pure_bind]
  erw [Machine.runFrom_bind, queryParty, Machine.runFrom_query,
    execMachine_handle_inl_of_notMem _ _ κ C hbC]
  simp only [IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure, map_pure]; rfl

/-- **Concrete `0`-error immediate spend-view anonymity (`fact`):** lifting
`factOnInput_spendReq_swap_views`, `factOnInput_zero_pollPendingSpend_mapSpendPrivate`,
`factOnInput_zero_spendRefund_mapSpendPrivate`, and `factOnBackdoor_poll_mapSpendPrivate` across
arbitrary multi-step `FactPollSpendOnly` distinguishers & resource predicates `Within`. -/
theorem fact_spendOrderSwap_indistinguishableWithin (maxCredit ctxBound : ℕ → ℕ) {n : ℕ}
    (C : Finset (Fin (n + 1))) (s₀ : ACTState n) {i j : Fin (n + 1)} (hi : i ≠ 0) (hj : j ≠ 0)
    (hiC : i ∉ C) (hjC : j ∉ C) {nid₁ nid₂ : ℕ} {ctx : List Bool} {debit : ℕ}
    {note₁ note₂ : ACTNote n} (hctx : ctx.length ≤ ctxBound s₀.secParam)
    (hn₁ : s₀.noteOf i nid₁ ctx = some note₁) (hn₂ : s₀.noteOf j nid₂ ctx = some note₂)
    (hc₁ : note₁.canSpend (maxCredit s₀.secParam) debit = true)
    (hc₂ : note₂.canSpend (maxCredit s₀.secParam) debit = true) (z : List Bool) {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → List Bool → ProbOracleComp
      (execSpec (n + 1) ACTInput (ACTOutput n)
        (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) Bool) →
      Prop)
    (honly : ∀ κ r prog, Within κ r prog →
      OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) FactPollSpendOnly) (prog κ z)) :
    Game.IndistinguishableWithin
      (factSpendOrderGame maxCredit ctxBound C s₀ i j nid₁ nid₂ ctx debit false z)
      (factSpendOrderGame maxCredit ctxBound C s₀ i j nid₁ nid₂ ctx debit true z)
      Within (fun _ _ => 0) := by
  intro κ r prog hw
  let s₁₂ := (factOnInput maxCredit ctxBound j (.spendReq nid₂ ctx debit)
    (factOnInput maxCredit ctxBound i (.spendReq nid₁ ctx debit) s₀).2).2
  let s₂₁ := (factOnInput maxCredit ctxBound i (.spendReq nid₁ ctx debit)
    (factOnInput maxCredit ctxBound j (.spendReq nid₂ ctx debit) s₀).2).2
  have h2 : ∀ a u₁ nt₁ b u₂ nt₂, a ≠ 0 → b ≠ 0 →
      s₀.noteOf a u₁ ctx = some nt₁ → s₀.noteOf b u₂ ctx = some nt₂ →
      nt₁.canSpend (maxCredit s₀.secParam) debit = true →
      nt₂.canSpend (maxCredit s₀.secParam) debit = true →
      (factOnInput maxCredit ctxBound b (.spendReq u₂ ctx debit)
        (factOnInput maxCredit ctxBound a (.spendReq u₁ ctx debit) s₀).2).2 =
      { s₀ with spendReqs := s₀.spendReqs ++
        [{ phase := .pending u₁ ctx debit, client := a },
         { phase := .pending u₂ ctx debit, client := b }] } :=
    fun a u₁ nt₁ b u₂ nt₂ ha hb hna hnb c1 c2 => by
    have h1s : (factOnInput maxCredit ctxBound a (.spendReq u₁ ctx debit) s₀).2 =
        { s₀ with spendReqs :=
          s₀.spendReqs ++ [{ phase := .pending u₁ ctx debit, client := a }] } := by
      dsimp only [factOnInput]; simp [ha, hctx, hna, c1]
    have hn2' : ({ s₀ with spendReqs := s₀.spendReqs ++
        [{ phase := .pending u₁ ctx debit, client := a }] } : ACTState n).noteOf b u₂ ctx =
        some nt₂ := hnb
    rw [h1s]; dsimp only [factOnInput]; simp [hb, hctx, hn2', c2, List.append_assoc]
  have hrel0 : s₁₂.mapSpendPrivate (fun _ => 0) (fun _ => 0) =
      s₂₁.mapSpendPrivate (fun _ => 0) (fun _ => 0) := by
    dsimp only [s₁₂, s₂₁]
    rw [h2 i nid₁ note₁ j nid₂ note₂ hi hj hn₁ hn₂ hc₁ hc₂,
      h2 j nid₂ note₂ i nid₁ note₁ hj hi hn₂ hn₁ hc₂ hc₁]
    simp only [ACTState.mapSpendPrivate, ACTSpendPhase.mapNoteId, List.map_append, List.map_cons,
      List.map_nil]
  have heq : factSpendOrderGame maxCredit ctxBound C s₀ i j nid₁ nid₂ ctx debit false z prog κ =
      factSpendOrderGame maxCredit ctxBound C s₀ i j nid₁ nid₂ ctx debit true z prog κ := by
    dsimp only [factSpendOrderGame]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [fact_spendOrder_pre_eq maxCredit ctxBound C s₀ hiC hjC nid₁ nid₂ ctx debit (prog κ z),
      fact_spendOrder_pre_eq maxCredit ctxBound C s₀ hjC hiC nid₂ nid₁ ctx debit (prog κ z)]
    exact congrArg (fun p => (Machine.closeProgram p).eval)
      (fact_spendOrder_prog_eq maxCredit ctxBound C s₁₂ s₂₁ hrel0 (prog κ z) (honly κ r prog hw))
  rw [heq, Game.advantage_self]

/-! ### Sharp UC realizability separations (`advantage = 1`, `¬ Game.IndistinguishableWithin`) -/

/-- Minimal `2`-query UC environment separating `voleACTProtocol` and `fact` on Difference #1 of
`Protocol.lean` (immediate vs. adversary-delivered issuer issuance visibility): client `client`
submits `.issueReq ctx amt` and issuer `0` immediately calls `.pollPendingIssue`, without calling
the adversary port (`QueryBounded 2`). -/
@[expose] def actImmediateIssueEnv (n : ℕ) {AdvQ AdvR : Type} (client : Fin (n + 1))
    (ctx : List Bool) (amt : ℕ) : Environment (n + 1) ACTInput (ACTOutput n) AdvQ AdvR :=
  fun _ _ => do
    let _ ← queryParty client (.issueReq ctx amt)
    let out ← queryParty (0 : Fin (n + 1)) .pollPendingIssue
    return out.isSome

/-- Exact `2`-call concrete budget certificate (`ucWithinCalls`) for `actImmediateIssueEnv`. -/
theorem actImmediateIssueEnv_withinCalls (n : ℕ) {AdvQ AdvR : Type} (client : Fin (n + 1))
    (ctx : List Bool) (amt : ℕ) (C : Finset (Fin (n + 1))) (z : List Bool) (κ : ℕ) :
    ucWithinCalls κ 2
      ⟨C, actImmediateIssueEnv n (AdvQ := AdvQ) (AdvR := AdvR) client ctx amt, z⟩ := by
  dsimp only [ucWithinCalls, actImmediateIssueEnv]
  refine ((OracleComp.IsCostBounded.query (spec := probOracleSpec _)
    (Sum.inr (Sum.inl (client, ACTInput.issueReq ctx amt)))).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := probOracleSpec _)
      (Sum.inr (Sum.inl (0, ACTInput.pollPendingIssue)))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp)

/-- Minimal `1`-query UC environment separating `voleACTProtocol` and `fact` on Difference #5 of
`Protocol.lean` (word-length admission bounds): client `client` submits `.issueReq ctx amt` and
returns whether an issue handle was created (`QueryBounded 1`). -/
@[expose] def actIssueAckEnv (n : ℕ) {AdvQ AdvR : Type} (client : Fin (n + 1))
    (ctx : List Bool) (amt : ℕ) : Environment (n + 1) ACTInput (ACTOutput n) AdvQ AdvR :=
  fun _ _ => do
    let out ← queryParty client (.issueReq ctx amt)
    return out.isSome

/-- Exact `1`-call concrete budget certificate (`ucWithinCalls`) for `actIssueAckEnv`. -/
theorem actIssueAckEnv_withinCalls (n : ℕ) {AdvQ AdvR : Type} (client : Fin (n + 1))
    (ctx : List Bool) (amt : ℕ) (C : Finset (Fin (n + 1))) (z : List Bool) (κ : ℕ) :
    ucWithinCalls κ 1 ⟨C, actIssueAckEnv n (AdvQ := AdvQ) (AdvR := AdvR) client ctx amt, z⟩ := by
  dsimp only [ucWithinCalls, actIssueAckEnv]
  refine ((OracleComp.IsCostBounded.query (spec := probOracleSpec _)
    (Sum.inr (Sum.inl (client, ACTInput.issueReq ctx amt)))).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by simp)

private theorem eval_exec_fact_partyOnly {maxCredit ctxBound : ℕ → ℕ} {n κ : ℕ}
    {AdvQ AdvR : Type}
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1)))
    (prog : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) Bool)
    (hrun : ∀ sS : (liftAdversary (S κ C)).State,
      Machine.closeEval (Prod.fst <$>
        (execMachine (fact n maxCredit ctxBound).toProtocol S κ C).runFrom prog
          (sS, ({ secParam := κ, corrupt := C } :
            (corruptRouter C ((fact n maxCredit ctxBound).toProtocol κ C)).State))) =
        PMF.pure true) :
    ((execMachine (fact n maxCredit ctxBound).toProtocol S κ C).run prog).eval = PMF.pure true := by
  let M := execMachine (fact n maxCredit ctxBound).toProtocol S κ C
  let sFact : (corruptRouter C ((fact n maxCredit ctxBound).toProtocol κ C)).State :=
    { secParam := κ, corrupt := C }
  change Machine.closeEval (ProbOracleComp.sample M.init >>= fun st =>
    Prod.fst <$> M.runFrom prog st) = PMF.pure true
  rw [Machine.closeEval_bind, Machine.closeEval_sample]
  have hinit : M.init.eval = PMF.map (fun sS : (liftAdversary (S κ C)).State =>
      ((sS, sFact) : M.State)) (liftAdversary (S κ C)).init.eval := by
    dsimp only [M, execMachine, Machine.comp, corruptRouter, IdealFunctionality.toProtocol, fact]
    rw [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]; rfl
  rw [hinit]; erw [PMF.bind_map]
  have hconst : ((fun a => Machine.closeEval (Prod.fst <$> M.runFrom prog a)) ∘
      fun sS : (liftAdversary (S κ C)).State => (sS, sFact)) = fun _ => PMF.pure true :=
    funext fun sS => hrun sS
  rw [hconst, PMF.bind_const]

private theorem eval_exec_voleACT_dummy_eq_false (cfg : VOLEACTConfig) {n κ : ℕ}
    (C : Finset (Fin (n + 1)))
    (env : ℕ → List Bool → ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n))) Bool)
    (z : List Bool)
    (hcontra : ∀ st₀ stFin,
      st₀ ∈ (execMachine (voleACTProtocol cfg n)
        (dummyAdversary (n + 1) _ _) κ C).init.eval.support →
      (true, stFin) ∈ (Machine.closeEval ((execMachine (voleACTProtocol cfg n)
        (dummyAdversary (n + 1) _ _) κ C).runFrom (env κ z) st₀)).support → False) :
    (exec (voleACTProtocol cfg n) (dummyAdversary (n + 1) _ _) C env κ z).eval =
      PMF.pure false :=
  execMachine_voleACT_run_eq_pure_false cfg (dummyAdversary (n + 1) _ _) C (env κ z) hcontra

private theorem eval_exec_fact_immediateIssue (maxCredit ctxBound : ℕ → ℕ) {n κ : ℕ}
    {AdvQ AdvR : Type}
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (h0C : (0 : Fin (n + 1)) ∉ C)
    {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ}
    (hctx : ctx.length ≤ ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < maxCredit κ)
    (z : List Bool) :
    (exec (fact n maxCredit ctxBound).toProtocol S C
      (actImmediateIssueEnv n client ctx amt) κ z).eval = PMF.pure true :=
  eval_exec_fact_partyOnly S C (actImmediateIssueEnv n client ctx amt κ z) fun sS => by
    dsimp only [actImmediateIssueEnv]
    erw [Machine.runFrom_bind, queryParty, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ S κ C hcC]
    simp only [fact, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
      map_pure, pure_bind, factOnInput, hc0, ↓reduceIte, hctx, hamt₁, hamt₂, decide_true,
      List.nil_append]
    erw [Machine.runFrom_bind, queryParty, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ S κ C h0C]
    simp only [IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
      map_pure, pure_bind, ↓reduceIte, ACTState.nextPendingIssue,
      Machine.runFrom_pure, Machine.closeEval_pure]
    rfl

private theorem eval_exec_voleACT_immediateIssue (cfg : VOLEACTConfig) {n κ : ℕ}
    (C : Finset (Fin (n + 1))) (h0C : (0 : Fin (n + 1)) ∉ C)
    {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    (ctx : List Bool) (amt : ℕ) (z : List Bool) :
    (exec (voleACTProtocol cfg n) (dummyAdversary (n + 1) _ _) C
      (actImmediateIssueEnv n client ctx amt) κ z).eval = PMF.pure false := by
  refine eval_exec_voleACT_dummy_eq_false cfg C _ z fun st₀ stFin hst₀ hrun => ?_
  obtain ⟨hfull₀, _, hiss₀, _⟩ := mem_support_voleACTProtocol_init _ hst₀
  dsimp only [actImmediateIssueEnv] at hrun
  erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hrun
  obtain ⟨⟨_, st₁⟩, hq1, hq2⟩ := hrun
  have hf := voleACTOnInput_client_fields hc0 (.issueReq ctx amt) (ProbOracleComp.mem_support_of_mem
    _ (exec_voleACT_queryParty_support hcC (.issueReq ctx amt) hfull₀.2.1 hq1))
  have hiss1 : st₁.2.1.issuerIssues = [] := hf.2.2.2.2.1.trans hiss₀
  erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hq2
  obtain ⟨⟨out2, st₂⟩, hp2, hfin⟩ := hq2
  let s1P : VOLEACTState n := st₁.2.1
  have hout2 : out2 = none :=
    (exec_voleACT_queryParty_pure h0C (hf.1.trans hfull₀.2.1)
      (show (voleACTOnInput cfg 0 .pollPendingIssue).run s1P =
        pure (s1P.nextPendingIssue, s1P) by simp [voleACTOnInput, StateT.run]) hp2).trans
      (by rw [VOLEACTState.nextPendingIssue, show s1P.issuerIssues = [] from hiss1]; rfl)
  rw [hout2] at hfin
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hfin
  cases (Prod.mk.inj hfin).1

/-- Exact UC distinguishing advantage `1` separating `voleACTProtocol cfg n` and `fact` on the
`2`-query `actImmediateIssueEnv` whenever `0, client ∉ C`, `client ≠ 0`, and `(ctx, amt)` is
admissible under `fact` (for **every** simulator `S`). -/
theorem advantage_voleACT_vs_fact_immediateIssue_eq_one (cfg : VOLEACTConfig) {n κ : ℕ}
    {AdvQ AdvR : Type}
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (h0C : (0 : Fin (n + 1)) ∉ C)
    {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ}
    (hctx : ctx.length ≤ cfg.ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < cfg.maxCredit κ)
    (z : List Bool) :
    Game.advantage
      (ucDummyGame (voleACTProtocol cfg n) ⟨C, actImmediateIssueEnv n client ctx amt, z⟩ κ)
      (ucGame (fact n cfg.maxCredit cfg.ctxBound).toProtocol S
        ⟨C, actImmediateIssueEnv n client ctx amt, z⟩ κ) = 1 := by
  dsimp only [ucDummyGame, ucGame]
  rw [eval_exec_voleACT_immediateIssue cfg C h0C hc0 hcC ctx amt z,
    eval_exec_fact_immediateIssue cfg.maxCredit cfg.ctxBound S C h0C hc0 hcC hctx hamt₁ hamt₂ z,
    Game.advantage_comm, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- **Sharp UC realizability impossibility (`protocol` vs `fact`, Difference #1):** no simulator
`S` can make `fact` concretely `ε`-indistinguishable from `voleACTProtocol cfg n` under
`ucWithinCalls` whenever `n ≥ 1`, `(ctx, amt)` is admissible, `qZ ≥ 2`, and `ε κ qZ < 1`. -/
theorem not_voleACT_fact_immediateIssue_indistinguishableWithin_lt (cfg : VOLEACTConfig)
    {n κ qZ : ℕ} (hn : 1 ≤ n)
    (S : Adversary (n + 1)
      (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n))
      (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n)))
    {ctx : List Bool} {amt : ℕ}
    (hctx : ctx.length ≤ cfg.ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < cfg.maxCredit κ)
    (z : List Bool) (hq : 2 ≤ qZ) {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ qZ < 1) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (voleACTProtocol cfg n))
      (ucGame (fact n cfg.maxCredit cfg.ctxBound).toProtocol S)
      ucWithinCalls ε := by
  intro hind
  let client : Fin (n + 1) := ⟨1, by omega⟩
  have hadv := hind κ qZ ⟨∅, actImmediateIssueEnv n client ctx amt, z⟩
    ((actImmediateIssueEnv_withinCalls n client ctx amt ∅ z κ).mono hq)
  rw [advantage_voleACT_vs_fact_immediateIssue_eq_one cfg S ∅ (Finset.notMem_empty 0)
    (Fin.ne_of_val_ne Nat.one_ne_zero) (Finset.notMem_empty client) hctx hamt₁ hamt₂ z] at hadv
  exact not_lt_of_ge hadv hε

private theorem eval_exec_fact_stmtBound (maxCredit ctxBound : ℕ → ℕ) {n κ : ℕ}
    {AdvQ AdvR : Type}
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ}
    (hctx : ctx.length ≤ ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < maxCredit κ)
    (z : List Bool) :
    (exec (fact n maxCredit ctxBound).toProtocol S C (actIssueAckEnv n client ctx amt) κ z).eval =
      PMF.pure true :=
  eval_exec_fact_partyOnly S C (actIssueAckEnv n client ctx amt κ z) fun sS => by
    dsimp only [actIssueAckEnv]
    erw [Machine.runFrom_bind, queryParty, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ S κ C hcC]
    simp only [fact, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
      map_pure, pure_bind, factOnInput, hc0, ↓reduceIte, hctx, hamt₁, hamt₂, decide_true,
      Machine.runFrom_pure, Machine.closeEval_pure]
    rfl

private theorem eval_exec_voleACT_stmtBound (cfg : VOLEACTConfig) {n κ : ℕ}
    (C : Finset (Fin (n + 1)))
    {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ}
    (hctx : ctx.length ≤ cfg.ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < cfg.maxCredit κ)
    (hstmt : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support,
      ∀ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
      ∀ r ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
        cfg.stmtBound κ <
          (encActNIZKStmt (ck, .issue ⟨ctx, actCom cfg.toVOLEACTRelConfig κ ck nf ctx amt r,
            amt⟩)).length)
    (z : List Bool) :
    (exec (voleACTProtocol cfg n) (dummyAdversary (n + 1) _ _) C
      (actIssueAckEnv n client ctx amt) κ z).eval = PMF.pure false := by
  refine eval_exec_voleACT_dummy_eq_false cfg C _ z fun st₀ stFin hst₀ hrun => ?_
  obtain ⟨hfull₀, hck0, _, _⟩ := mem_support_voleACTProtocol_init _ hst₀
  dsimp only [actIssueAckEnv] at hrun
  erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hrun
  obtain ⟨⟨out, st₁⟩, hq1, hfin⟩ := hrun
  let s0P : VOLEACTState n := st₀.2.1
  let s1P : VOLEACTState n := st₁.2.1
  let s0N : NIZKState n := st₀.2.2
  let s1N : NIZKState n := st₁.2.2
  have hw : ((out, s1P), s1N) ∈ (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
      ((voleACTOnInput cfg client (.issueReq ctx amt)).run s0P) s0N).support :=
    exec_voleACT_queryParty_support hcC (.issueReq ctx amt) hfull₀.2.1 hq1
  dsimp only [voleACTOnInput, StateT.run] at hw
  have hsec0 : s0P.secParam = κ := hfull₀.2.1
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc0)] at hw
  simp only [hsec0, hctx, hamt₁, hamt₂, true_and, decide_true, Bool.and_self, ↓reduceIte] at hw
  rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hw
  rcases hw with ⟨nf, hnf, hw⟩
  rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hw
  rcases hw with ⟨hr, hro, hrunQ⟩
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure] at hrunQ
  supp_cases hrunQ with ⟨⟨outN, stN2⟩, houtN, hfinQ, _⟩
  obtain ⟨_, _, _, hst⟩ := fnizkPartyCloseOracle_step houtN hfull₀.2.2.2.1 hfull₀.2.2.2.2.1
  rcases hst with ⟨hmem, _⟩ | ⟨_, hfn⟩
  · exact absurd hmem hcC
  · have hnot : ¬ ((encActNIZKStmt (s0P.ck, .issue ⟨ctx,
        actCom cfg.toVOLEACTRelConfig κ s0P.ck nf ctx amt hr, amt⟩)).length ≤
          cfg.stmtBound κ) := Nat.not_le.mpr (hstmt s0P.ck hck0 nf hnf hr hro)
    dsimp only [fnizkOnInput] at hfn
    rw [show s0N.secParam = κ from hfull₀.2.2.2.2.1, hsec0] at hfn
    simp only [decide_eq_false hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq] at hfn
    have hout0 : out = none := by rw [hfn.1] at hfinQ; exact (Prod.mk.inj hfinQ).1
    rw [hout0] at hfin
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hfin
    cases (Prod.mk.inj hfin).1

/-- Exact UC distinguishing advantage `1` separating `voleACTProtocol cfg n` and `fact` on the
`1`-query `actIssueAckEnv` when `cfg.stmtBound κ` rejects an otherwise `fact`-admissible
issuance commitment statement (Difference #5 of `Protocol.lean`). -/
theorem advantage_voleACT_vs_fact_stmtBound_eq_one (cfg : VOLEACTConfig) {n κ : ℕ}
    {AdvQ AdvR : Type}
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1)))
    {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ}
    (hctx : ctx.length ≤ cfg.ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < cfg.maxCredit κ)
    (hstmt : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support,
      ∀ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
      ∀ r ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
        cfg.stmtBound κ <
          (encActNIZKStmt (ck, .issue ⟨ctx, actCom cfg.toVOLEACTRelConfig κ ck nf ctx amt r,
            amt⟩)).length)
    (z : List Bool) :
    Game.advantage
      (ucDummyGame (voleACTProtocol cfg n) ⟨C, actIssueAckEnv n client ctx amt, z⟩ κ)
      (ucGame (fact n cfg.maxCredit cfg.ctxBound).toProtocol S
        ⟨C, actIssueAckEnv n client ctx amt, z⟩ κ) = 1 := by
  dsimp only [ucDummyGame, ucGame]
  rw [eval_exec_voleACT_stmtBound cfg C hc0 hcC hctx hamt₁ hamt₂ hstmt z,
    eval_exec_fact_stmtBound cfg.maxCredit cfg.ctxBound S C hc0 hcC hctx hamt₁ hamt₂ z,
    Game.advantage_comm, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- **Sharp UC realizability impossibility (`protocol` vs `fact`, Difference #5):** no simulator
`S` can make `fact` concretely `ε`-indistinguishable from `voleACTProtocol cfg n` under
`ucWithinCalls` when `n ≥ 1`, `cfg.stmtBound κ` falls below the honest issuance statement length,
`1 ≤ qZ`, and `ε κ qZ < 1`. -/
theorem not_voleACT_fact_stmtBound_indistinguishableWithin_lt (cfg : VOLEACTConfig)
    {n κ qZ : ℕ} (hn : 1 ≤ n)
    (S : Adversary (n + 1)
      (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n))
      (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n)))
    {ctx : List Bool} {amt : ℕ}
    (hctx : ctx.length ≤ cfg.ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < cfg.maxCredit κ)
    (hstmt : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support,
      ∀ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
      ∀ r ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
        cfg.stmtBound κ <
          (encActNIZKStmt (ck, .issue ⟨ctx, actCom cfg.toVOLEACTRelConfig κ ck nf ctx amt r,
            amt⟩)).length)
    (z : List Bool) (hq : 1 ≤ qZ) {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ qZ < 1) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (voleACTProtocol cfg n))
      (ucGame (fact n cfg.maxCredit cfg.ctxBound).toProtocol S)
      ucWithinCalls ε := by
  intro hind
  let client : Fin (n + 1) := ⟨1, by omega⟩
  have hadv := hind κ qZ ⟨∅, actIssueAckEnv n client ctx amt, z⟩
    ((actIssueAckEnv_withinCalls n client ctx amt ∅ z κ).mono hq)
  rw [advantage_voleACT_vs_fact_stmtBound_eq_one cfg S ∅
    (Fin.ne_of_val_ne Nat.one_ne_zero) (Finset.notMem_empty client) hctx hamt₁ hamt₂ hstmt z]
    at hadv
  exact not_lt_of_ge hadv hε

end Cslib.Crypto.Protocols.UC.VOLEACT
