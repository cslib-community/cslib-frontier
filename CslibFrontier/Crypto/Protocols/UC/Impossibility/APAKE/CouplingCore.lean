/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE.Defs
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Shared Stepping and Parameterized Spy-Coupling Lemmas for Plain-Model UC aPAKE

Internal helper module shared across `RealEquiv`, `ServerCoupling`, and `ClientCoupling`.
Factors the `PlainAPAKEProtocol` and `fapake` stepping wrappers, write-once `firstGuess`
preservation for `fapakeSpyMachine` and composed simulator-spy machines via
`Machine.mem_support_closeEval_runFrom_invariant`, the unified 13-branch backdoor-compatibility
interface `SpyStepSpec`, and the parameterized single-activation coupling
`fapakeSpy_exec_handle_le` (reusing `corruptRouter_ideal_liftNet_invariant_of_mem_support_runFrom`
for trap absorption).

All definitions and results are original library infrastructure (no external theorem claimed).

## Main definitions

* `Cslib.Crypto.Protocols.UC.APAKE.plainSt`,
  `Cslib.Crypto.Protocols.UC.APAKE.fapakeRSt`,
  `Cslib.Crypto.Protocols.UC.APAKE.fapakeESt`: typed state wrappers for `corruptRouter` and
  `execMachine`.
* `Cslib.Crypto.Protocols.UC.APAKE.SpyStepSpec`: unified single-step compatibility invariants
  relating `fapake` state `sF` and spy state `sSpy` for any `target : Fin 2`.

## Main results

* `Cslib.Crypto.Protocols.UC.APAKE.close_plain_inl_one`,
  `Cslib.Crypto.Protocols.UC.APAKE.close_plain_net_client`,
  `Cslib.Crypto.Protocols.UC.APAKE.close_execMachine_fapake_inl`: shared closed stepping lemmas.
* `Cslib.Crypto.Protocols.UC.APAKE.fapakeOnInput_snd_eq_of_isCorrupt`,
  `Cslib.Crypto.Protocols.UC.APAKE.queriesSatisfy_noParty_of_isCostBounded`: shared support and
  zero-party-query helpers.
* `Cslib.Crypto.Protocols.UC.APAKE.compSpy_handle_mem_support_preserves_firstGuess`: write-once
  `firstGuess` preservation across a composed simulator-spy activation.
* `Cslib.Crypto.Protocols.UC.APAKE.fapakeSpy_exec_handle_le`: parameterized adversary-activation
  coupling between `execMachine fapake.toProtocol S` and `S.comp (fapakeSpyMachine target)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.APAKE

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE

/-! ### Typed state wrappers and shared stepping lemmas -/

/-- Typed state wrapper for `corruptRouter C (P.toProtocol k C)`. -/
@[expose] def plainSt {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) (C : Finset (Fin 2))
    (sS : P.ServerState) (sC : P.ClientState) :
    (corruptRouter C (P.toProtocol κ C)).State :=
  { server := sS, client := sC }

/-- Typed state wrapper for `corruptRouter C ((fapake sampleKey keyDom).toProtocol k C)`. -/
@[expose] def fapakeRSt {Key : Type} (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (κ : ℕ) (C : Finset (Fin 2)) (sF : APAKEState Key) :
    (corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).State :=
  sF

/-- Typed state wrapper for `execMachine (fapake sampleKey keyDom).toProtocol S k C`. -/
@[expose] def fapakeESt {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) (C : Finset (Fin 2))
    (sS : (S κ C).State) (sF : APAKEState Key) :
    (execMachine (fapake sampleKey keyDom).toProtocol S κ C).State :=
  (sS, sF)

/-- Stepping an honest client party input (`1 notin C`) through `corruptRouter C (P.toProtocol)`.
-/
theorem close_plain_inl_one {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (x : APAKEInput) (sS : P.ServerState) (sC : P.ClientState) :
    Machine.closeProgram
      (((corruptRouter C (P.toProtocol κ C)).handle (.inl (1, x))).run (plainSt P κ C sS sC)) =
    (fun r => (r.1, plainSt P κ C sS r.2)) <$> (P.clientInput κ x).run sC := by
  rw [corruptRouter_handle_inl_of_notMem _ _ h1]
  change Machine.closeProgram (do
      let res ← ProbOracleComp.sample ((P.clientInput κ x).run sC)
      pure (res.1, plainSt P κ C sS res.2)) = _
  uc_norm [map_eq_bind_pure_comp, Function.comp_def]

/-- Stepping a client network query through `corruptRouter C (P.toProtocol)`. -/
theorem close_plain_net_client {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) (C : Finset (Fin 2))
    (q1 : NetQ1) (sS : P.ServerState) (sC : P.ClientState) :
    Machine.closeProgram
      (((corruptRouter C (P.toProtocol κ C)).handle (.inr (.inr (.inr q1)))).run
        (plainSt P κ C sS sC)) =
    (fun r => ((.inr (.inr r.1) : PlainAPAKERoutedR Key NetR0 NetR1),
      plainSt P κ C sS r.2)) <$> (P.clientNet κ q1).run sC := by
  rw [corruptRouter_handle_inr_inr]
  change Machine.closeProgram (do
      let a ← (do
        let res ← ProbOracleComp.sample ((P.clientNet κ q1).run sC)
        pure ((.inr res.1 : NetR0 ⊕ NetR1), plainSt P κ C sS res.2))
      pure ((.inr a.1 : PlainAPAKERoutedR Key NetR0 NetR1), a.2)) = _
  uc_norm [map_eq_bind_pure_comp, Function.comp_def]

private theorem close_corruptRouter_fapake_inr_inl {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : APAKEInput)
    (sF : APAKEState Key) (hcor : i ∈ C → sF.isCorrupt i = true) :
    Machine.closeProgram
      (((corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).handle
        (.inr (.inl (i, x)))).run (fapakeRSt sampleKey keyDom κ C sF)) =
    pure ((.inl none : RoutedNetR (APAKEOutput Key) APAKEBackR),
      fapakeRSt sampleKey keyDom κ C sF) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
    change Machine.closeProgram (do
      let a ← ProbOracleComp.sample (pure (fapakeOnInput i x sF))
      pure ((.inl a.1 : RoutedNetR (APAKEOutput Key) APAKEBackR),
        fapakeRSt sampleKey keyDom κ C a.2)) = _
    simp only [fapakeOnInput, hcor hi, ↓reduceIte]
    uc_norm
  · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
    rfl

private theorem close_corruptRouter_fapake_inr_inr {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) (κ : ℕ) (C : Finset (Fin 2)) (bq : APAKEBackQ Key)
    (sF : APAKEState Key) :
    Machine.closeProgram
      (((corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).handle (.inr (.inr bq))).run
        (fapakeRSt sampleKey keyDom κ C sF)) =
    (fun p => ((.inr p.1 : RoutedNetR (APAKEOutput Key) APAKEBackR),
      fapakeRSt sampleKey keyDom κ C p.2)) <$> fapakeOnBackdoor sampleKey bq sF keyDom := by
  rw [corruptRouter_handle_inr_inr]
  change Machine.closeProgram (do
    let a ← ProbOracleComp.sample (fapakeOnBackdoor sampleKey bq sF keyDom)
    pure ((.inr a.1 : RoutedNetR (APAKEOutput Key) APAKEBackR),
      fapakeRSt sampleKey keyDom κ C a.2)) = _
  uc_norm [map_eq_bind_pure_comp, Function.comp_def]

/-- Stepping an honest party input (`i notin C`) through `execMachine fapake.toProtocol S`. -/
theorem close_execMachine_fapake_inl {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1) (κ : ℕ) {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : APAKEInput) (sS : (S κ C).State) (sF : APAKEState Key) :
    Machine.closeProgram
      (((execMachine (fapake sampleKey keyDom).toProtocol S κ C).handle (.inl (i, x))).run
        (fapakeESt sampleKey keyDom S κ C sS sF)) =
    pure ((fapakeOnInput i x sF).1,
      fapakeESt sampleKey keyDom S κ C sS (fapakeOnInput i x sF).2) := by
  change Machine.closeProgram (Equiv.prodAssoc _ _ _ <$>
    (corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).runFrom
      (queryParty i x >>= fun o => pure (o, sS))
      (fapakeRSt sampleKey keyDom κ C sF)) = _
  rw [Machine.runFrom_bind, queryParty, Machine.runFrom_query,
    corruptRouter_handle_inl_of_notMem _ _ hi]
  change Machine.closeProgram (Equiv.prodAssoc _ _ _ <$> (do
    let a ← ProbOracleComp.sample (pure (fapakeOnInput i x sF))
    pure ((a.1, sS), fapakeRSt sampleKey keyDom κ C a.2))) = _
  uc_norm [Equiv.prodAssoc_apply]

/-- Any supported `fapake.onInput` step on a corrupt party leaves the `APAKEState` unchanged. -/
theorem fapakeOnInput_snd_eq_of_isCorrupt {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) {i : Fin 2} {x : APAKEInput} {s : (fapake sampleKey keyDom).State}
    (hcor : (s : APAKEState Key).isCorrupt i = true)
    {r : Option (APAKEOutput Key) × (fapake sampleKey keyDom).State}
    (hr : r ∈ (((fapake sampleKey keyDom).onInput i x).run s).eval.support) :
    r.2 = s := by
  let s₀ : APAKEState Key := s
  let r₀ : Option (APAKEOutput Key) × APAKEState Key := r
  have hr' : r₀ ∈ (PMF.pure (fapakeOnInput i x s₀)).support := hr
  rw [PMF.mem_support_pure_iff] at hr'
  have hcor₀ : s₀.isCorrupt i = true := hcor
  change r₀.2 = s₀
  simpa only [fapakeOnInput, hcor₀, ↓reduceIte] using congrArg Prod.snd hr'

/-- Any program charging `0` to party queries makes no party queries. -/
theorem queriesSatisfy_noParty_of_isCostBounded {Key NetQ0 NetR0 NetQ1 NetR1 α : Type}
    {prog : ProbOracleComp
      (execSpec 2 APAKEInput (APAKEOutput Key)
        (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)) α}
    (h : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) prog 0) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun _ => True))) prog :=
  h.of_le fun u => by rcases u with _ | (_ | _) <;> simp

/-! ### Write-once `firstGuess` preservation and unified spy coupling -/

private theorem fapakeSpyStep_preserves_firstGuess {Key : Type} (target : Fin 2)
    (sid : PAKESessionId) (pw : List Bool) (q : RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
    (st : FapakeSpyState Key) (h : st.firstGuess = some pw) :
    (fapakeSpyStep target sid q st).2.firstGuess = some pw := by
  rcases q with _ | bq
  · exact h
  · cases bq with
    | testPwd s' p _ =>
      dsimp only [fapakeSpyStep]
      split_ifs
      · cases st.apake.getRecord target sid with
        | none => exact h
        | some _ => dsimp only; split_ifs <;> simp [h]
      · exact h
    | abort s' p | newKey s' p _ =>
      dsimp only [fapakeSpyStep]
      cases st.apake.getRecord p s' with
      | none => exact h
      | some _ => dsimp only; split_ifs <;> exact h
    | _ => exact h

private theorem fapakeSpyMachine_mem_support_preserves_firstGuess {Key α : Type}
    (target : Fin 2) (sid : PAKESessionId) (init : FapakeSpyState Key) (pw : List Bool)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
        (RoutedNetR (APAKEOutput Key) APAKEBackR)) α)
    {st : FapakeSpyState Key} (h : st.firstGuess = some pw)
    {x : α × (fapakeSpyMachine target sid init).State}
    (hx : x ∈ (Machine.closeEval
      ((fapakeSpyMachine target sid init).runFrom prog st)).support) :
    x.2.firstGuess = some pw :=
  Machine.mem_support_closeEval_runFrom_invariant (fapakeSpyMachine target sid init)
    (fun _ => True) (fun s₁ s₂ => s₁.firstGuess = some pw → s₂.firstGuess = some pw)
    (fun _ h => h) (fun h12 h23 h => h23 (h12 h)) prog
    (OracleComp.QueriesSatisfy.of_forall (fun u => by cases u <;> trivial) prog) st hx
    (fun q s' y _ hy hs => by
      let s : FapakeSpyState Key := s'
      let y' : RoutedNetR (APAKEOutput Key) APAKEBackR × FapakeSpyState Key := y
      have hy' : y' ∈ (PMF.pure (fapakeSpyStep target sid q s)).support := hy
      rw [PMF.mem_support_pure_iff] at hy'
      exact (congrArg Prod.snd hy') ▸ fapakeSpyStep_preserves_firstGuess target sid pw q s hs) h

/-- Once `fapakeSpyMachine` has latched `firstGuess = some pw`, every supported output state of an
activation of `(S k C).comp (fapakeSpyMachine target sid init)` preserves `firstGuess = some pw`.
-/
theorem compSpy_handle_mem_support_preserves_firstGuess {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1) (C : Finset (Fin 2)) (target : Fin 2)
    (sid : PAKESessionId) (init : FapakeSpyState Key) (κ : ℕ) (pw : List Bool)
    (q : PlainAPAKERoutedQ NetQ0 NetQ1)
    (st : ((S κ C).comp (fapakeSpyMachine target sid init)).State)
    (hG : st.2.firstGuess = some pw)
    {r : PlainAPAKERoutedR Key NetR0 NetR1}
    {st' : ((S κ C).comp (fapakeSpyMachine target sid init)).State}
    (hy : (r, st') ∈ (Machine.closeEval
      ((((S κ C).comp (fapakeSpyMachine target sid init)).handle q).run st)).support) :
    st'.2.firstGuess = some pw := by
  change (r, st') ∈ (Machine.closeProgram ((fun ⟨⟨r', sS'⟩, sC'⟩ => (r', (sS', sC'))) <$>
    (fapakeSpyMachine target sid init).runFrom (((S κ C).handle q).run st.1) st.2)).eval.support
    at hy
  rw [Machine.closeProgram_map, ProbComp.eval_map, PMF.mem_support_map_iff] at hy
  rcases hy with ⟨⟨⟨_, _⟩, sC''⟩, hmem, hmk⟩
  have heq : st'.2 = sC'' := congrArg (Prod.snd ∘ Prod.snd) hmk.symm
  exact heq ▸ fapakeSpyMachine_mem_support_preserves_firstGuess target sid init pw _ hG hmem

private theorem fapakeSpyMachine_runFrom_preserves_firstGuess {Key α : Type}
    (target : Fin 2) (sid : PAKESessionId) (init : FapakeSpyState Key) (pw : List Bool)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
        (RoutedNetR (APAKEOutput Key) APAKEBackR)) α)
    {st : FapakeSpyState Key} (h : st.firstGuess = some pw)
    (k : α × (fapakeSpyMachine target sid init).State → ProbComp Bool)
    (hk : ∀ a (st' : FapakeSpyState Key), st'.firstGuess = some pw → (k (a, st')).eval true = 1) :
    (Machine.closeProgram ((fapakeSpyMachine target sid init).runFrom prog st) >>= k).eval true =
      1 := by
  rw [ProbComp.eval_bind, PMF.bind_apply]
  exact PMF.tsum_mul_eq_const_of_support _ fun ⟨a, st'⟩ hmem =>
    hk a st' (fapakeSpyMachine_mem_support_preserves_firstGuess target sid init pw prog h hmem)

/-- Unified single-step compatibility invariants relating a real `fapake` state `sF` and a
password-independent `fapakeSpyMachine` state `sSpy` on a single session `(target, sid)`. -/
structure SpyStepSpec {Key : Type} (C : Finset (Fin 2)) (target : Fin 2) (sid : PAKESessionId)
    (pw : List Bool) (R : APAKEState Key → FapakeSpyState Key → Prop)
    (Trap : APAKEState Key → Prop) : Prop where
  /-- Every party in `C` is marked corrupt in `sF`. -/
  isCorrupt : ∀ sF sSpy, R sF sSpy → ∀ i ∈ C, sF.isCorrupt i = true
  /-- Neither side has pending registrations. -/
  pendingNil : ∀ sF sSpy, R sF sSpy → sF.pendingRegs = [] ∧ sSpy.apake.pendingRegs = []
  /-- File-table views agree, files are uncompromised, and `stealPwdFile`/`impersonate` no-op. -/
  filesCompat : ∀ sF sSpy, R sF sSpy →
    sF.fileViews = sSpy.apake.fileViews ∧
    (∀ u, (sF.getFile u).map APAKEFileRecord.compromised =
      (sSpy.apake.getFile u).map APAKEFileRecord.compromised) ∧
    (∀ u, sF.serverCorrupt = false ∨ sF.getFile u = none) ∧
    (∀ u f, sF.getFile u = some f → f.compromised = false) ∧
    (∀ u, sF.getFile u = none ∨ target = 0)
  /-- Both sides hold exactly one session at `(target, sid)` with matching public metadata, and
  wrong online guesses / aborts close into `Trap` or `R`. -/
  sessionsEq : ∀ sF sSpy, R sF sSpy →
    ∃ recF recS, sF.sessions = [({ party := target, sid := sid }, recF)] ∧
      sSpy.apake.sessions = [({ party := target, sid := sid }, recS)] ∧
      recF.uid = recS.uid ∧ recF.status = recS.status ∧ recF.outcome = recS.outcome ∧
      recF.status ≠ .compromised ∧ sF.sessionPassword target recF = some pw ∧
      (recF.status = .fresh → sSpy.firstGuess = none) ∧
      (∀ pwG, Trap (sF.setRecord target sid { recF with status := .interrupted }) ∨
        R (sF.setRecord target sid { recF with status := .interrupted })
          { apake := sSpy.apake.setRecord target sid { recS with status := .interrupted }
            firstGuess := sSpy.firstGuess.or (some pwG) }) ∧
      (Trap (sF.setRecord target sid { recF with outcome := some .abort }) ∨
        R (sF.setRecord target sid { recF with outcome := some .abort })
          { sSpy with apake := (sSpy.apake.setRecord target sid
              { recS with outcome := some .abort }) })

private theorem getRecord_singleton_ne {Key : Type} {s : APAKEState Key} {p target : Fin 2}
    {s' sid : PAKESessionId} {rec : APAKESessionRecord Key}
    (hs : s.sessions = [({ party := target, sid := sid }, rec)]) (hne : ¬ (p = target ∧ s' = sid)) :
    s.getRecord p s' = none := by
  have hne' : ({ party := p, sid := s' } : PAKESessionKey) ≠ { party := target, sid := sid } :=
    fun h => hne ⟨congrArg PAKESessionKey.party h, congrArg PAKESessionKey.sid h⟩
  simp [APAKEState.getRecord, hs, List.lookup, beq_false_of_ne hne']

private theorem partner_ne_self (t : Fin 2) : partner t ≠ t := by fin_cases t <;> decide

private theorem fapakeSpy_single_backdoor_le {Key : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    {C : Finset (Fin 2)} {target : Fin 2} {sid : PAKESessionId} {pw : List Bool}
    {R : APAKEState Key → FapakeSpyState Key → Prop} {Trap : APAKEState Key → Prop}
    (hSpec : SpyStepSpec C target sid pw R Trap) (bq : APAKEBackQ Key)
    {sF : APAKEState Key} {sSpy : FapakeSpyState Key} (hR : R sF sSpy)
    (k₁ : RoutedNetR (APAKEOutput Key) APAKEBackR × APAKEState Key → ProbComp Bool)
    (k₂ : RoutedNetR (APAKEOutput Key) APAKEBackR × FapakeSpyState Key → ProbComp Bool)
    (hTrap : ∀ r sF', Trap sF' → (k₁ (r, sF')).eval true = 0)
    (hGuess : ∀ r sSpy', sSpy'.firstGuess = some pw → (k₂ (r, sSpy')).eval true = 1)
    (hSync : ∀ r sF' sSpy', R sF' sSpy' → (k₁ (r, sF')).eval true ≤ (k₂ (r, sSpy')).eval true) :
    (fapakeOnBackdoor sampleKey bq sF keyDom >>= fun p => k₁ (.inr p.1, p.2)).eval true ≤
      (k₂ (fapakeSpyStep target sid (.inr bq) sSpy)).eval true := by
  rcases hSpec.pendingNil _ _ hR, hSpec.filesCompat _ _ hR, hSpec.sessionsEq _ _ hR with
    ⟨⟨hpF, hpS⟩, ⟨hfv, hrf, hstN, hfu, himp⟩,
      ⟨rF, rS, hsF, hsS, huid, hst, ho, hnc, hspw, hfr, hWrong, hAbort⟩⟩
  have hStep (r sF' sSpy') (h : Trap sF' ∨ R sF' sSpy') :=
    h.elim (fun hT => (hTrap r _ hT).symm ▸ zero_le) (hSync r _ _)
  have hne (p s') (he : ¬ (p = target ∧ s' = sid)) :=
    (⟨getRecord_singleton_ne hsF he, getRecord_singleton_ne hsS he⟩ : _ ∧ _)
  have hPNone := (hne (partner target) sid (partner_ne_self target ∘ And.left)).1
  rcases bq with _ | _ | _ | _ | _ | _ | ⟨s', p⟩ | u | ⟨u, _⟩ | ⟨s', p, pwG⟩ | ⟨s', u⟩ | ⟨s', p⟩
    | ⟨s', p, _⟩
  all_goals try simpa [fapakeOnBackdoor, fapakeSpyStep, hfv, hrf, hpF, hpS, hsF, hsS,
    APAKEState.pendingRegViews, APAKEState.sessionViews, APAKEState.getPendingReg,
    APAKESessionRecord.toView, huid, hst, ho] using hSync _ _ _ hR
  · by_cases he : p = target ∧ s' = sid
    · rcases he with ⟨rfl, rfl⟩
      simpa [fapakeOnBackdoor, fapakeSpyStep, APAKEState.getView, APAKEState.getRecord, hsF, hsS,
        APAKESessionRecord.toView, huid, hst, ho] using hSync _ _ _ hR
    · simpa [fapakeOnBackdoor, fapakeSpyStep, APAKEState.getView, hne p s' he] using hSync _ _ _ hR
  · rcases hstN u with h | h <;> simpa [fapakeOnBackdoor, fapakeSpyStep, h] using hSync _ _ _ hR
  · cases hf : sF.getFile u <;>
      simpa [fapakeOnBackdoor, fapakeSpyStep, hf, hfu u _] using hSync _ _ _ hR
  · by_cases he : p = target ∧ s' = sid
    · rcases he with ⟨rfl, rfl⟩
      simp only [fapakeOnBackdoor, fapakeSpyStep,
        show sF.hasPartnerKey p s' = false by simp [APAKEState.hasPartnerKey, hPNone],
        APAKEState.getRecord, hsF, hsS, List.lookup, beq_self_eq_true, hspw, hst, ho,
        Bool.not_false, Bool.and_true, and_self, ↓reduceIte, pure_bind]
      by_cases hc : (rS.status == .fresh && rS.outcome.isNone) = true
      · simp only [hc, ↓reduceIte]
        by_cases hpw : pwG = pw
        · exact (PMF.coe_le_one _ _).trans_eq (hGuess _ _ (by simp [hpw, hfr (hst.trans
            (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hc).1))])).symm
        · simpa only [ho, beq_false_of_ne hpw, Bool.false_eq_true, ↓reduceIte] using
            hStep _ _ _ (hWrong pwG)
      · simpa only [hc, Bool.false_eq_true, ↓reduceIte] using hSync _ _ _ hR
    · simpa [fapakeOnBackdoor, fapakeSpyStep, (hne p s' he).1, he] using hSync _ _ _ hR
  · rcases himp u with h | h
    · simpa [fapakeOnBackdoor, fapakeSpyStep, h] using hSync _ _ _ hR
    · simpa [fapakeOnBackdoor, fapakeSpyStep,
        (hne 1 s' fun he => absurd (h ▸ he.1) (by decide)).1] using hSync _ _ _ hR
  · by_cases he : p = target ∧ s' = sid
    · rcases he with ⟨rfl, rfl⟩
      simp only [fapakeOnBackdoor, fapakeSpyStep, APAKEState.getRecord, hsF, hsS, List.lookup,
        beq_self_eq_true, ho, pure_bind]
      split_ifs
      · simpa only [APAKESessionRecord.toView, huid, hst] using hStep _ _ _ hAbort
      · simpa [APAKESessionRecord.toView, huid, hst, ho] using hSync _ _ _ hR
    · simpa [fapakeOnBackdoor, fapakeSpyStep, hne p s' he] using hSync _ _ _ hR
  · by_cases he : p = target ∧ s' = sid
    · rcases he with ⟨rfl, rfl⟩
      simp only [fapakeOnBackdoor, fapakeSpyStep, APAKEState.getRecord, hsF, hsS, List.lookup,
        beq_self_eq_true, ho]
      split_ifs
      · simpa [APAKESessionRecord.toView, huid, hst, ho] using hSync _ _ _ hR
      · cases hs : rF.status <;> first | exact absurd hs hnc |
          simpa [hs, APAKEState.freshPartnerOutcome, hPNone, APAKESessionRecord.toView, huid,
            ← hst] using hStep _ _ _ hAbort
    · simpa [fapakeOnBackdoor, fapakeSpyStep, hne p s' he] using hSync _ _ _ hR

private theorem fapakeSpy_sim_runFrom_le {Key α : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (C : Finset (Fin 2)) (target : Fin 2) (sid : PAKESessionId)
    (init : FapakeSpyState Key) (κ : ℕ) (pw : List Bool)
    (R : APAKEState Key → FapakeSpyState Key → Prop) (Trap : APAKEState Key → Prop)
    (hSpec : SpyStepSpec C target sid pw R Trap)
    (hTrap_cor : ∀ sF, Trap sF → ∀ i ∈ C, sF.isCorrupt i = true)
    (hTrap_back : ∀ bq sF, Trap sF →
      ∀ r ∈ (fapakeOnBackdoor sampleKey bq sF keyDom).eval.support, Trap r.2)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
        (RoutedNetR (APAKEOutput Key) APAKEBackR)) α)
    (sF : APAKEState Key) (sSpy : FapakeSpyState Key) (hR : R sF sSpy)
    (k₁ : α × (corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).State → ProbComp Bool)
    (k₂ : α × (fapakeSpyMachine target sid init).State → ProbComp Bool)
    (hTrap : ∀ a (sF' : APAKEState Key), Trap sF' →
      (k₁ (a, fapakeRSt sampleKey keyDom κ C sF')).eval true = 0)
    (hGuess : ∀ a (sSpy' : FapakeSpyState Key), sSpy'.firstGuess = some pw →
      (k₂ (a, sSpy')).eval true = 1)
    (hSync : ∀ a (sF' : APAKEState Key) (sSpy' : FapakeSpyState Key), R sF' sSpy' →
      (k₁ (a, fapakeRSt sampleKey keyDom κ C sF')).eval true ≤ (k₂ (a, sSpy')).eval true) :
    (Machine.closeProgram
      ((corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).runFrom
        (liftNet prog) (fapakeRSt sampleKey keyDom κ C sF)) >>= k₁).eval true ≤
    (Machine.closeProgram
      ((fapakeSpyMachine target sid init).runFrom prog sSpy) >>= k₂).eval true := by
  let M₁ := corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)
  let M₂ := fapakeSpyMachine target sid init
  induction prog using OracleComp.induction generalizing sF sSpy with
  | pure a =>
    uc_norm [liftNet]
    exact hSync a sF sSpy hR
  | query_bind u cont ih =>
    rcases u with m | q
    · uc_norm [liftNet, PFunctor.FreeM.bind_eq_bind, ← ProbOracleComp.sample_unifFin]
      exact PMF.bind_apply_mono_on_support _ _ fun r _ => by
        simpa only [liftNet, ProbComp.eval_bind] using ih r sF sSpy hR
    · rw [PFunctor.FreeM.bind_eq_bind, liftNet, Machine.liftRightProgram_bind]
      erw [Machine.liftRightProgram_query, Machine.runFrom_call_bind]
      erw [(Machine.runFrom_call_bind M₂ q cont sSpy).trans (pure_bind _ _)]
      rw [Machine.closeProgram_bind, bind_assoc]
      rcases q with ⟨i, x⟩ | bq
      · rw [close_corruptRouter_fapake_inr_inl _ _ κ C i x sF (hSpec.isCorrupt _ _ hR i), pure_bind]
        exact ih (.inl none) sF sSpy hR
      · rw [close_corruptRouter_fapake_inr_inr, bind_map_left]
        exact fapakeSpy_single_backdoor_le sampleKey keyDom hSpec bq hR
          (fun x => Machine.closeProgram (M₁.runFrom (liftNet (cont x.1)) x.2) >>= k₁)
          (fun x => Machine.closeProgram (M₂.runFrom (cont x.1) x.2) >>= k₂)
          (fun r _ hT' => by
            rw [ProbComp.eval_bind, PMF.bind_apply]
            exact PMF.tsum_mul_eq_const_of_support _ fun ⟨a, _⟩ hm => hTrap a _
              (corruptRouter_ideal_liftNet_invariant_of_mem_support_runFrom _ κ C Trap
                (fun i _ _ hi hTs _ hr => (fapakeOnInput_snd_eq_of_isCorrupt _ _
                  (hTrap_cor _ hTs i hi) hr).symm ▸ hTs) hTrap_back (cont r) hT' hm))
          (fun _ _ hG' =>
            fapakeSpyMachine_runFrom_preserves_firstGuess _ sid init pw _ hG' k₂ hGuess) ih

/-- Single adversary-activation coupling between `execMachine fapake.toProtocol S k C` and
`(S k C).comp (fapakeSpyMachine target sid init)` for any `SpyStepSpec`. -/
theorem fapakeSpy_exec_handle_le {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1) (C : Finset (Fin 2))
    (target : Fin 2) (sid : PAKESessionId) (init : FapakeSpyState Key) (κ : ℕ)
    (pw : List Bool) (R : APAKEState Key → FapakeSpyState Key → Prop)
    (Trap : APAKEState Key → Prop) (hSpec : SpyStepSpec C target sid pw R Trap)
    (hTrap_cor : ∀ sF, Trap sF → ∀ i ∈ C, sF.isCorrupt i = true)
    (hTrap_back : ∀ bq sF, Trap sF →
      ∀ r ∈ (fapakeOnBackdoor sampleKey bq sF keyDom).eval.support, Trap r.2)
    (q : PlainAPAKERoutedQ NetQ0 NetQ1) (sS : (S κ C).State)
    (sF : APAKEState Key) (sSpy : FapakeSpyState Key) (hR : R sF sSpy)
    (k₁ : PlainAPAKERoutedR Key NetR0 NetR1 ×
      (execMachine (fapake sampleKey keyDom).toProtocol S κ C).State → ProbComp Bool)
    (k₂ : PlainAPAKERoutedR Key NetR0 NetR1 ×
      ((S κ C).comp (fapakeSpyMachine target sid init)).State → ProbComp Bool)
    (hTrap : ∀ r sS' (sF' : APAKEState Key), Trap sF' →
      (k₁ (r, fapakeESt sampleKey keyDom S κ C sS' sF')).eval true = 0)
    (hGuess : ∀ r sS' (sSpy' : FapakeSpyState Key), sSpy'.firstGuess = some pw →
      (k₂ (r, (sS', sSpy'))).eval true = 1)
    (hSync : ∀ r sS' (sF' : APAKEState Key) (sSpy' : FapakeSpyState Key), R sF' sSpy' →
      (k₁ (r, fapakeESt sampleKey keyDom S κ C sS' sF')).eval true ≤
        (k₂ (r, (sS', sSpy'))).eval true) :
    (Machine.closeProgram
      (((execMachine (fapake sampleKey keyDom).toProtocol S κ C).handle (.inr q)).run
        (fapakeESt sampleKey keyDom S κ C sS sF)) >>= k₁).eval true ≤
    (Machine.closeProgram
      ((((S κ C).comp (fapakeSpyMachine target sid init)).handle q).run
        (sS, sSpy)) >>= k₂).eval true := by
  change (Machine.closeProgram ((fun ⟨⟨r, sS'⟩, sF'⟩ => (r, fapakeESt _ _ _ _ _ sS' sF')) <$>
      (corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).runFrom
        (liftNet (((S κ C).handle q).run sS)) (fapakeRSt sampleKey keyDom κ C sF)) >>= k₁).eval
      true ≤
    (Machine.closeProgram ((fun ⟨⟨r, sS'⟩, sSpy'⟩ => (r, (sS', sSpy'))) <$>
      (fapakeSpyMachine target sid init).runFrom (((S κ C).handle q).run sS) sSpy) >>= k₂).eval true
  rw [Machine.closeProgram_map, Machine.closeProgram_map, bind_map_left, bind_map_left]
  exact fapakeSpy_sim_runFrom_le sampleKey keyDom C target sid init κ pw R Trap hSpec hTrap_cor
    hTrap_back (((S κ C).handle q).run sS) sF sSpy hR
    (fun ⟨⟨r, sS'⟩, sF'⟩ => k₁ (r, fapakeESt sampleKey keyDom S κ C sS' sF'))
    (fun ⟨⟨r, sS'⟩, sSpy'⟩ => k₂ (r, (sS', sSpy'))) (fun x => hTrap x.1 x.2)
    (fun x => hGuess x.1 x.2) (fun x => hSync x.1 x.2)

end Cslib.Crypto.Protocols.UC.APAKE
