/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSig
import CslibFrontier.Probability.PMF.Bool

/-!
# Concrete UC Integrity, Unforgeability, and Injection Attacks for `fsyncSig`

This module lifts the synchronous multi-signer PKI ideal functionality `fsyncSig`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/SyncSig.lean`) into concrete `Game.SuccWithin`
experiments over arbitrary UC environments and resource predicates `Within`, proves reachable chain
validity and `honestOutboxChains` integrity invariants, and provides matching concrete forgery
refutations (both end-to-end `readInbox` delivery and a literal `1`-query `.inject` forgery)
against a broken accept-all signature functionality `acceptAllSyncSig`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncSigReachableInv`: reachable-state invariant tracking
  `s.corrupt = C` and `SyncSigChain.isValid` across `outbox`, `injected`, and `delivered`.
* `Cslib.Crypto.Protocols.UC.syncSigForgeGame`: concrete party-I/O integrity game monitoring
  honest `sendRound` signatures and honest `readInbox` deliveries, returning `true` iff an invalid
  or forged chain is delivered.
* `Cslib.Crypto.Protocols.UC.syncSigInjectGame`: concrete backdoor-injection integrity game
  returning `true` iff `.inject j ch` succeeds on a chain violating `SyncSigChain.isValid`.
* `Cslib.Crypto.Protocols.UC.acceptAllSyncSig`, `Cslib.Crypto.Protocols.UC.syncSigOneQueryEnv`,
  `Cslib.Crypto.Protocols.UC.syncSigForgeEnv`: broken accept-all functionality and explicit
  forgery environments.

## Main results

* `Cslib.Crypto.Protocols.UC.fsyncSig_honestOutbox_isValid`,
  `Cslib.Crypto.Protocols.UC.fsyncSig_honestOutbox_sender_signed`,
  `Cslib.Crypto.Protocols.UC.fsyncSig_delivered_exists_honest_signer`: reachable chain validity and
  honest-outbox propagation guarantees for `fsyncSig`.
* `Cslib.Crypto.Protocols.UC.fsyncSig_unforgeable_succWithin`,
  `Cslib.Crypto.Protocols.UC.fsyncSig_inject_unforgeable_succWithin`: unconditional `0`-error
  `Game.SuccWithin` integrity bounds for `fsyncSig` under any `Within` predicate.
* `Cslib.Crypto.Protocols.UC.not_acceptAllSyncSig_inject_succWithin`,
  `Cslib.Crypto.Protocols.UC.not_acceptAllSyncSig_inject_succWithin_withinQueries`,
  `Cslib.Crypto.Protocols.UC.not_acceptAllSyncSig_forge_succWithin`: concrete forgery refutations
  against `acceptAllSyncSig` over arbitrary `Within` predicates admitting the explicit attacker.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

/-! ### Reachable invariants and honest outbox propagation -/

/-- Reachable-state invariant for `corruptRouter C ((fsyncSig n sender rounds M).toProtocol κ C)`:
all outbox, injected, and previously delivered chains are valid under `s.signed`. -/
@[expose] def SyncSigReachableInv {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (C : Finset (Fin n)) (s : SyncSigState n M) : Prop :=
  s.corrupt = C ∧
    (∀ i, i ∉ C → ∀ ch ∈ s.outbox i, ch.isValid sender C s.signed s.currentRound = true) ∧
    (∀ j, ∀ ch ∈ s.injected j, ch.isValid sender C s.signed s.currentRound = true) ∧
    (∀ r < s.currentRound, ∀ j, ∀ ch ∈ s.delivered r j, ch.isValid sender C s.signed r = true)

private theorem syncSigReachableInv_init {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (C : Finset (Fin n)) :
    SyncSigReachableInv sender C ({ corrupt := C } : SyncSigState n M) :=
  ⟨rfl, fun _ _ _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ hr => absurd hr (Nat.not_lt_zero _)⟩

private theorem syncSigReachableInv_onInput {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (C : Finset (Fin n)) (i : Fin n) (x : SyncSigIn n M)
    {s : SyncSigState n M} (hs : SyncSigReachableInv sender C s) :
    SyncSigReachableInv sender C (s.onInput sender rounds i x).2 := by
  rcases hs with ⟨hcor, hout, hinj, hdel⟩
  cases x with
  | readInbox => exact ⟨hcor, hout, hinj, hdel⟩
  | sendRound r chains =>
    dsimp only [SyncSigState.onInput]
    split_ifs with hif
    · refine ⟨hcor, fun p hp ch hmem => ?_, fun j ch hmem => ?_, fun r' hr' j ch hmem => ?_⟩
      · have hsub : ∀ q m, m ∈ s.signed q →
            m ∈ Function.update s.signed i (chains.map SyncSigChain.msg ++ s.signed i) q := by
          intro q m hm
          by_cases hqi : q = i
          · subst hqi; simp [hm]
          · simp [Function.update_of_ne hqi, hm]
        by_cases hpi : p = i
        · subst hpi
          simp only [Function.update_self, List.mem_filter] at hmem
          simpa [hcor] using hmem.2
        · simp only [Function.update_of_ne hpi] at hmem
          exact SyncSigChain.isValid_mono hsub (hout p hp ch hmem)
      · have hsub : ∀ q m, m ∈ s.signed q →
            m ∈ Function.update s.signed i (chains.map SyncSigChain.msg ++ s.signed i) q := by
          intro q m hm
          by_cases hqi : q = i
          · subst hqi; simp [hm]
          · simp [Function.update_of_ne hqi, hm]
        exact SyncSigChain.isValid_mono hsub (hinj j ch hmem)
      · have hsub : ∀ q m, m ∈ s.signed q →
            m ∈ Function.update s.signed i (chains.map SyncSigChain.msg ++ s.signed i) q := by
          intro q m hm
          by_cases hqi : q = i
          · subst hqi; simp [hm]
          · simp [Function.update_of_ne hqi, hm]
        exact SyncSigChain.isValid_mono hsub (hdel r' hr' j ch hmem)
    · exact ⟨hcor, hout, hinj, hdel⟩

private theorem syncSigReachableInv_onBackdoor {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (C : Finset (Fin n)) (q : SyncSigBackQ n M)
    {s : SyncSigState n M} (hs : SyncSigReachableInv sender C s) :
    SyncSigReachableInv sender C (s.onBackdoor sender rounds q).2 := by
  rcases hs with ⟨hcor, hout, hinj, hdel⟩
  cases q with
  | inspectParty i => exact ⟨hcor, hout, hinj, hdel⟩
  | inject recipient ch =>
    dsimp only [SyncSigState.onBackdoor]
    split_ifs with hif
    · refine ⟨hcor, hout, fun j ch' hmem => ?_, hdel⟩
      by_cases hj : j = recipient
      · subst hj
        simp only [Function.update_self, List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · simpa [hcor] using hif.2
        · exact hinj j ch' hmem'
      · simp only [Function.update_of_ne hj] at hmem
        exact hinj j ch' hmem
    · exact ⟨hcor, hout, hinj, hdel⟩
  | advanceRound =>
    dsimp only [SyncSigState.onBackdoor]
    split_ifs with hif
    · refine ⟨hcor, fun _ _ _ h => (by cases h), fun _ _ h => (by cases h),
        fun r hr j ch hmem => ?_⟩
      by_cases hrc : r = s.currentRound
      · subst hrc
        simp only [Function.update_self, List.mem_append, mem_honestOutboxChains_iff] at hmem
        rcases hmem with ⟨p, hp, hmem'⟩ | hmem'
        · exact hout p (hcor ▸ hp) ch hmem'
        · exact hinj j ch hmem'
      · simp only [Function.update_of_ne hrc] at hmem
        exact hdel r (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hrc) j ch hmem
    · exact ⟨hcor, hout, hinj, hdel⟩

/-- Any reachable state of `corruptRouter C ((fsyncSig n sender rounds M).toProtocol κ C)`
satisfies `SyncSigReachableInv`. -/
theorem fsyncSig_reachable_inv {n : ℕ} {M α : Type} [DecidableEq M]
    (sender : Fin n) (rounds κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (protocolSpec n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M))) α)
    {s : SyncSigState n M} (hs : SyncSigReachableInv sender C s)
    {x : α × SyncSigState n M}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fsyncSig n sender rounds M).toProtocol κ C)).runFrom prog s)).support) :
    SyncSigReachableInv sender C x.2 := by
  let P := (fsyncSig n sender rounds M).toProtocol κ C
  let R : SyncSigState n M → SyncSigState n M → Prop :=
    fun a b => SyncSigReachableInv sender C a → SyncSigReachableInv sender C b
  refine corruptRouter_invariant_of_mem_support_runFrom C P R (fun _ h => h)
    (fun hab hbc h => hbc (hab h)) ?_ prog s hx hs
  intro q s' r hr hs'
  rcases q with ⟨i, x'⟩ | bq
  · rw [Machine.mem_support_closeEval_pure.mp hr]
    exact syncSigReachableInv_onInput sender rounds C i x' hs'
  · rw [Machine.mem_support_closeEval_pure.mp hr]
    exact syncSigReachableInv_onBackdoor sender rounds C bq hs'

/-- Every chain in `honestOutboxChains C x.2.outbox` at any state reachable from init in `fsyncSig`
is round-valid for `x.2.currentRound` under `x.2.signed`. -/
theorem fsyncSig_honestOutbox_isValid {n : ℕ} {M α : Type} [DecidableEq M]
    (sender : Fin n) (rounds κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (protocolSpec n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M))) α)
    {x : α × SyncSigState n M}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fsyncSig n sender rounds M).toProtocol κ C)).runFrom prog
        { corrupt := C })).support)
    {ch : SyncSigChain n M} (hch : ch ∈ honestOutboxChains C x.2.outbox) :
    ch.isValid sender C x.2.signed x.2.currentRound = true := by
  obtain ⟨p, hp, hmem⟩ := mem_honestOutboxChains_iff.mp hch
  exact (fsyncSig_reachable_inv sender rounds κ C prog
    (syncSigReachableInv_init sender C) hx).2.1 p hp ch hmem

/-- When `sender ∉ C`, every chain propagated in `honestOutboxChains` carries an authentic
signature by `sender`. -/
theorem fsyncSig_honestOutbox_sender_signed {n : ℕ} {M α : Type} [DecidableEq M]
    (sender : Fin n) (rounds κ : ℕ) (C : Finset (Fin n)) (hs : sender ∉ C)
    (prog : ProbOracleComp (protocolSpec n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M))) α)
    {x : α × SyncSigState n M}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fsyncSig n sender rounds M).toProtocol κ C)).runFrom prog
        { corrupt := C })).support)
    {ch : SyncSigChain n M} (hch : ch ∈ honestOutboxChains C x.2.outbox) :
    ch.msg ∈ x.2.signed sender :=
  SyncSigChain.sender_signed_of_isValid
    (fsyncSig_honestOutbox_isValid sender rounds κ C prog hx hch) hs

/-- For any delivered chain at completed round `r < x.2.currentRound` with `C.card ≤ r`, `fsyncSig`
guarantees that some honest signer `p ∉ C` in `ch.signers` authentically signed `ch.msg`. -/
theorem fsyncSig_delivered_exists_honest_signer {n : ℕ} {M α : Type} [DecidableEq M]
    (sender : Fin n) (rounds κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (protocolSpec n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M))) α)
    {x : α × SyncSigState n M}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fsyncSig n sender rounds M).toProtocol κ C)).runFrom prog
        { corrupt := C })).support)
    {r : ℕ} (hr : r < x.2.currentRound) (hC : C.card ≤ r) (j : Fin n)
    {ch : SyncSigChain n M} (hch : ch ∈ x.2.delivered r j) :
    ∃ p ∈ ch.signers, p ∉ C ∧ ch.msg ∈ x.2.signed p :=
  SyncSigChain.exists_honest_signer_of_card_le
    ((fsyncSig_reachable_inv sender rounds κ C prog
      (syncSigReachableInv_init sender C) hx).2.2.2 r hr j ch hch) hC

/-! ### Zero-error `SuccWithin` unforgeability games for `fsyncSig` -/

/-- State of the party-I/O integrity monitor wrapping an execution machine `EM`. -/
structure SyncSigForgeState (n : ℕ) (M S : Type) : Type where
  /-- Messages authentically passed by honest parties via `SyncSigIn.sendRound`. -/
  honestSigned : Fin n → List M := fun _ => []
  /-- Flag raised if an honest `readInbox` delivers an invalid or forged chain. -/
  forged : Bool := false
  /-- Underlying state of the execution machine. -/
  inner : S

/-- Check whether a list of chains delivered in round view `r` is valid under `honestSigned`. -/
@[expose] def SyncSigChain.inboxValid {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (C : Finset (Fin n)) (honestSigned : Fin n → List M)
    (r : ℕ) (chains : List (SyncSigChain n M)) : Bool :=
  match r with
  | 0 => chains.isEmpty
  | r' + 1 => chains.all (SyncSigChain.isValid sender C honestSigned r')

/-- Execution monitor for `fsyncSig` party-I/O integrity: logs messages submitted by honest parties
via `sendRound` and flags any honest `readInbox` returning an invalid or forged chain. -/
@[expose] def syncSigForgeMonitor {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n) (C : Finset (Fin n))
    (EM : Machine OracleSpec.empty (execSpec n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR)) :
    Machine OracleSpec.empty (execSpec n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR) where
  State := SyncSigForgeState n M EM.State
  init := (fun s => { inner := s }) <$> EM.init
  handle
    | .inl (i, .sendRound r chains) => fun st => do
      let res ← (EM.handle (.inl (i, .sendRound r chains))).run st.inner
      let hs' := if i ∉ C then
        Function.update st.honestSigned i (chains.map SyncSigChain.msg ++ st.honestSigned i)
        else st.honestSigned
      return (res.1, { honestSigned := hs', forged := st.forged, inner := res.2 })
    | .inl (i, .readInbox) => fun st => do
      let res ← (EM.handle (.inl (i, .readInbox))).run st.inner
      let bad := if i ∉ C then
        match res.1 with
        | some (.inbox r chains) => !(SyncSigChain.inboxValid sender C st.honestSigned r chains)
        | _ => false
        else false
      return (res.1, { st with forged := st.forged || bad, inner := res.2 })
    | .inr aq => fun st => do
      let res ← (EM.handle (.inr aq)).run st.inner
      return (res.1, { st with inner := res.2 })

/-- Concrete party-I/O unforgeability/integrity game for any synchronous-signature protocol. -/
@[expose] noncomputable def syncSigForgeGame {n : ℕ} {M NetQ NetR AdvQ AdvR : Type}
    [DecidableEq M]
    (sender : Fin n) (π : Protocol n (SyncSigIn n M) (SyncSigOut n M) NetQ NetR)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M) NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (z : ℕ → List Bool)
    (Z : Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR) (κ : ℕ) : Game :=
  ProbComp.eval do
    let s ← (syncSigForgeMonitor sender C (execMachine π A κ C)).init
    let out ← Machine.closeProgram
      ((syncSigForgeMonitor sender C (execMachine π A κ C)).runFrom (Z κ (z κ)) s)
    return out.2.forged

private theorem succProbability_bind_eq_zero_ss {α : Type} (μ : PMF α) (f : α → PMF Bool)
    (h : ∀ a ∈ μ.support, f a true = 0) :
    Game.succProbability (μ.bind f) = 0 := by
  have hzero : (μ.bind f) true = 0 := by
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro a
    by_cases ha : a ∈ μ.support
    · exact mul_eq_zero_of_right _ (h a ha)
    · rw [PMF.mem_support_iff, not_not] at ha
      exact mul_eq_zero_of_left ha _
  simp [Game.succProbability, hzero]

private abbrev ForgeMonInv {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (st : SyncSigForgeState n M
      (execMachine (fsyncSig n sender rounds M).toProtocol A κ C).State) : Prop :=
  st.forged = false ∧ SyncSigReachableInv sender C st.inner.2 ∧
    ∀ p, p ∉ C → ∀ m, m ∈ st.inner.2.signed p → m ∈ st.honestSigned p

private theorem fsyncSig_forge_init_inv {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    {sender : Fin n} {rounds : ℕ}
    {A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR}
    {κ : ℕ} {C : Finset (Fin n)}
    {s : (execMachine (fsyncSig n sender rounds M).toProtocol A κ C).State}
    (hs_mem : s ∈ (execMachine (fsyncSig n sender rounds M).toProtocol A κ C).init.eval.support) :
    SyncSigReachableInv sender C s.2 ∧ ∀ p, p ∉ C → ∀ m, m ∈ s.2.signed p → False := by
  dsimp only [execMachine, Machine.comp, corruptRouter] at hs_mem
  dsimp only [IdealFunctionality.toProtocol, fsyncSig] at hs_mem
  erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs_mem
  obtain ⟨sP, hsP, hsA⟩ := hs_mem
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsP
  subst hsP
  erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsA
  obtain ⟨sA, _, hsEq⟩ := hsA
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsEq
  subst hsEq
  exact ⟨syncSigReachableInv_init sender C, fun _ _ _ hm => by cases hm⟩

private theorem fsyncSig_forge_backdoor_step {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds κ : ℕ) (C : Finset (Fin n))
    (q₀ : RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M)) (s : SyncSigState n M)
    (hinv : SyncSigReachableInv sender C s)
    {r : protocolSpec n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) (.inr q₀) × SyncSigState n M}
    (hr : r ∈ (Machine.closeEval
      (((corruptRouter C ((fsyncSig n sender rounds M).toProtocol κ C)).handle
        (.inr q₀)).run s)).support) :
    SyncSigReachableInv sender C r.2 ∧ ∀ p, p ∉ C → r.2.signed p = s.signed p := by
  rcases q₀ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptRouter_inr_inl_mem _ _ hi, PMF.mem_support_map_iff] at hr
      obtain ⟨r', hr', hEq⟩ := hr
      rw [Machine.mem_support_closeEval_pure.mp hr'] at hEq
      cases hEq
      refine ⟨syncSigReachableInv_onInput sender rounds C i x hinv, fun p hp => ?_⟩
      cases x with
      | readInbox => rfl
      | sendRound r chains =>
        dsimp only [IdealFunctionality.toProtocol, StateT.run, SyncSigState.onInput]
        simp only [hinv.1, hi, not_true_eq_false, false_and, ↓reduceIte]
    · erw [closeEval_corruptRouter_inr_inl_notMem _ _ hi, PMF.mem_support_pure_iff] at hr
      cases hr
      exact ⟨hinv, fun _ _ => rfl⟩
  · erw [closeEval_corruptRouter_inr_inr, PMF.mem_support_map_iff] at hr
    obtain ⟨r', hr', hEq⟩ := hr
    rw [Machine.mem_support_closeEval_pure.mp hr'] at hEq
    cases hEq
    refine ⟨syncSigReachableInv_onBackdoor sender rounds C bq hinv, fun p _ => ?_⟩
    cases bq with
    | inspectParty _ => rfl
    | inject recipient ch =>
      dsimp only [IdealFunctionality.toProtocol, StateT.run, SyncSigState.onBackdoor]
      split_ifs <;> rfl
    | advanceRound =>
      dsimp only [IdealFunctionality.toProtocol, StateT.run, SyncSigState.onBackdoor]
      split_ifs <;> rfl

private theorem queriesSatisfy_liftNet_ss {n : ℕ} {In Out NetQ NetR α : Type}
    (prog : ProbOracleComp (netSpec NetQ NetR) α) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun q => ∃ rq, q = Sum.inr rq))
      (liftNet (n := n) (In := In) (Out := Out) prog) := by
  induction prog using OracleComp.induction with
  | pure a =>
    dsimp only [liftNet]
    rw [Machine.liftRightProgram_pure]
    exact OracleComp.IsCostBounded.pure a _
  | query_bind q _ ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    dsimp only [liftNet]
    rw [Machine.liftRightProgram_bind]
    refine OracleComp.QueriesSatisfy.bind ?_ (fun a => ih a)
    rcases q with k | rq
    · dsimp only [Machine.liftRightProgram]
      rw [OracleComp.interpret_query]
      exact OracleComp.QueriesSatisfy.query (q := Sum.inl k) trivial
    · dsimp only [Machine.liftRightProgram]
      rw [OracleComp.interpret_query]
      exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inr rq)) ⟨rq, rfl⟩

private theorem fsyncSig_forge_liftNet_inv {n : ℕ} {M α : Type} [DecidableEq M]
    (sender : Fin n) (rounds κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (netSpec (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M))) α)
    (s : SyncSigState n M) {x : α × SyncSigState n M}
    (hx : x ∈ (Machine.closeEval ((corruptRouter C
      ((fsyncSig n sender rounds M).toProtocol κ C)).runFrom (liftNet prog) s)).support)
    (hinv : SyncSigReachableInv sender C s) :
    SyncSigReachableInv sender C x.2 ∧ ∀ p, p ∉ C → ∀ m, m ∈ x.2.signed p → m ∈ s.signed p := by
  let P := corruptRouter C ((fsyncSig n sender rounds M).toProtocol κ C)
  let R : P.State → P.State → Prop := fun a b => SyncSigReachableInv sender C a →
    SyncSigReachableInv sender C b ∧ ∀ p, p ∉ C → ∀ m, m ∈ b.signed p → m ∈ a.signed p
  refine Machine.mem_support_closeEval_runFrom_invariant P (fun q => ∃ rq, q = Sum.inr rq) R
    (fun _ _ => ⟨‹_›, fun _ _ _ hm => hm⟩) (fun hab hbc ha => ?_) (liftNet prog)
    (queriesSatisfy_liftNet_ss prog) s hx ?_ hinv
  · obtain ⟨hb1, hb2⟩ := hab ha
    obtain ⟨hc1, hc2⟩ := hbc hb1
    exact ⟨hc1, fun p hp m hm => hb2 p hp m (hc2 p hp m hm)⟩
  · intro q s' y hq' hy hs'
    obtain ⟨rq, rfl⟩ := hq'
    obtain ⟨hr1, hr2⟩ := fsyncSig_forge_backdoor_step sender rounds κ C rq s' hs' hy
    exact ⟨hr1, fun p hp m hm => (hr2 p hp) ▸ hm⟩

private theorem fsyncSig_forge_step_sendRound {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (r : ℕ) (chains : List (SyncSigChain n M))
    (st : SyncSigForgeState n M
      (execMachine (fsyncSig n sender rounds M).toProtocol A κ C).State)
    {y : Option (SyncSigOut n M) × SyncSigForgeState n M
      (execMachine (fsyncSig n sender rounds M).toProtocol A κ C).State}
    (hpre : ForgeMonInv sender rounds A κ C st)
    (hy : y ∈ (Machine.closeEval (((syncSigForgeMonitor sender C
      (execMachine (fsyncSig n sender rounds M).toProtocol A κ C)).handle
        (.inl (i, .sendRound r chains))).run st)).support) :
    ForgeMonInv sender rounds A κ C y.2 := by
  dsimp only [syncSigForgeMonitor, StateT.run] at hy
  erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨res, hres, hy⟩ := hy
  rw [Machine.mem_support_closeEval_pure.mp hy]
  by_cases hi : i ∈ C
  · change res ∈ (Machine.closeEval
      (((execMachine (fsyncSig n sender rounds M).toProtocol A κ C).handle
        (.inl (i, .sendRound r chains))).run st.inner)).support at hres
    erw [execMachine_handle_inl_of_mem _ _ _ _ hi, StateT.run_pure,
      Machine.mem_support_closeEval_pure] at hres
    subst hres; simp only [hi, not_true_eq_false, ↓reduceIte]; exact hpre
  · change res ∈ (Machine.closeEval
      (((execMachine (fsyncSig n sender rounds M).toProtocol A κ C).handle
        (.inl (i, .sendRound r chains))).run st.inner)).support at hres
    erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map,
      PMF.mem_support_map_iff] at hres
    obtain ⟨r', hr', hEq⟩ := hres
    rw [Machine.mem_support_closeEval_pure.mp hr'] at hEq
    cases hEq
    refine ⟨hpre.1, syncSigReachableInv_onInput sender rounds C i (.sendRound r chains) hpre.2.1,
      fun p hp m hm => ?_⟩
    dsimp only [IdealFunctionality.toProtocol, StateT.run, SyncSigState.onInput] at hm
    simp only [hi, not_false_eq_true, ↓reduceIte]
    split_ifs at hm with hif
    · by_cases hpi : p = i
      · subst hpi
        simp only [Function.update_self, List.mem_append] at hm ⊢
        exact hm.imp_right (hpre.2.2 p hp m)
      · simp only [Function.update_of_ne hpi] at hm ⊢
        exact hpre.2.2 p hp m hm
    · by_cases hpi : p = i
      · subst hpi; simp only [Function.update_self, List.mem_append]
        exact Or.inr (hpre.2.2 p hp m hm)
      · simp only [Function.update_of_ne hpi]; exact hpre.2.2 p hp m hm

private theorem fsyncSig_forge_step_readInbox {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (st : SyncSigForgeState n M
      (execMachine (fsyncSig n sender rounds M).toProtocol A κ C).State)
    {y : Option (SyncSigOut n M) × SyncSigForgeState n M
      (execMachine (fsyncSig n sender rounds M).toProtocol A κ C).State}
    (hpre : ForgeMonInv sender rounds A κ C st)
    (hy : y ∈ (Machine.closeEval (((syncSigForgeMonitor sender C
      (execMachine (fsyncSig n sender rounds M).toProtocol A κ C)).handle
        (.inl (i, .readInbox))).run st)).support) :
    ForgeMonInv sender rounds A κ C y.2 := by
  dsimp only [syncSigForgeMonitor, StateT.run] at hy
  erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨res, hres, hy⟩ := hy
  rw [Machine.mem_support_closeEval_pure.mp hy]
  by_cases hi : i ∈ C
  · change res ∈ (Machine.closeEval
      (((execMachine (fsyncSig n sender rounds M).toProtocol A κ C).handle
        (.inl (i, .readInbox))).run st.inner)).support at hres
    erw [execMachine_handle_inl_of_mem _ _ _ _ hi, StateT.run_pure,
      Machine.mem_support_closeEval_pure] at hres
    subst hres; simp only [hi, not_true_eq_false, ↓reduceIte, Bool.or_false]; exact hpre
  · change res ∈ (Machine.closeEval
      (((execMachine (fsyncSig n sender rounds M).toProtocol A κ C).handle
        (.inl (i, .readInbox))).run st.inner)).support at hres
    erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map,
      PMF.mem_support_map_iff] at hres
    obtain ⟨r', hr', hEq⟩ := hres
    rw [Machine.mem_support_closeEval_pure.mp hr'] at hEq
    cases hEq
    dsimp only [IdealFunctionality.toProtocol, StateT.run, SyncSigState.onInput]
    have hok : SyncSigChain.inboxValid sender C st.honestSigned st.inner.2.currentRound
        (if st.inner.2.currentRound = 0 then []
         else st.inner.2.delivered (st.inner.2.currentRound - 1) i) = true := by
      cases hcur : st.inner.2.currentRound with
      | zero => rfl
      | succ r' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, SyncSigChain.inboxValid, List.all_eq_true]
        intro ch hch
        have hv := (SyncSigChain.isValid_iff.mp
          (hpre.2.1.2.2.2 r' (hcur ▸ Nat.lt_succ_self r') i ch hch))
        refine SyncSigChain.isValid_iff.mpr ⟨hv.1, hv.2.1, hv.2.2.1, fun p hp => ?_⟩
        by_cases hpc : p ∈ C
        · exact Or.inl hpc
        · exact (hv.2.2.2 p hp).imp_right fun hm => hpre.2.2 p hpc ch.msg hm
    simp only [hi, not_false_eq_true, ↓reduceIte, hok, Bool.not_true, Bool.or_false]
    exact hpre

private theorem fsyncSig_forge_step {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × SyncSigIn n M) ⊕ AdvQ)
    (st : SyncSigForgeState n M
      (execMachine (fsyncSig n sender rounds M).toProtocol A κ C).State)
    {y : execSpec n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR q × SyncSigForgeState n M
      (execMachine (fsyncSig n sender rounds M).toProtocol A κ C).State}
    (hpre : ForgeMonInv sender rounds A κ C st)
    (hy : y ∈ (Machine.closeEval (((syncSigForgeMonitor sender C
      (execMachine (fsyncSig n sender rounds M).toProtocol A κ C)).handle q).run st)).support) :
    ForgeMonInv sender rounds A κ C y.2 := by
  cases q with
  | inl ix =>
    rcases ix with ⟨i, x⟩
    cases x with
    | sendRound r chains =>
      exact fsyncSig_forge_step_sendRound sender rounds A κ C i r chains st hpre hy
    | readInbox => exact fsyncSig_forge_step_readInbox sender rounds A κ C i st hpre hy
  | inr aq =>
    dsimp only [syncSigForgeMonitor, StateT.run] at hy
    erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨res, hres, hy⟩ := hy
    change res ∈ (Machine.closeEval
      (((execMachine (fsyncSig n sender rounds M).toProtocol A κ C).handle (.inr aq)).run
        st.inner)).support at hres
    erw [execMachine_handle_inr, Machine.closeEval_map, PMF.mem_support_map_iff] at hres
    obtain ⟨⟨⟨r, sA'⟩, sF'⟩, hx, hEq⟩ := hres
    rw [Machine.mem_support_closeEval_pure.mp hy]
    cases hEq
    obtain ⟨hr1, hr2⟩ := fsyncSig_forge_liftNet_inv sender rounds κ C _ st.inner.2 hx hpre.2.1
    exact ⟨hpre.1, hr1, fun p hp m hm => hpre.2.2 p hp m (hr2 p hp m hm)⟩

private theorem syncSigForgeMonitor_runFrom_fsyncSig_forged {n : ℕ} {M AdvQ AdvR : Type}
    [DecidableEq M] (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR) Bool)
    {s : (execMachine (fsyncSig n sender rounds M).toProtocol A κ C).State}
    (hs_mem : s ∈ (execMachine (fsyncSig n sender rounds M).toProtocol A κ C).init.eval.support)
    {x : Bool × SyncSigForgeState n M
      (execMachine (fsyncSig n sender rounds M).toProtocol A κ C).State}
    (hx : x ∈ (Machine.closeEval ((syncSigForgeMonitor sender C
      (execMachine (fsyncSig n sender rounds M).toProtocol A κ C)).runFrom prog
        { inner := s })).support) :
    x.2.forged = false := by
  let mon := syncSigForgeMonitor sender C
    (execMachine (fsyncSig n sender rounds M).toProtocol A κ C)
  let R : mon.State → mon.State → Prop := fun a b =>
    ForgeMonInv sender rounds A κ C a → ForgeMonInv sender rounds A κ C b
  have hinv := Machine.mem_support_closeEval_runFrom_invariant mon (fun _ => True) R
    (fun _ h => h) (fun hab hbc h => hbc (hab h)) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    { inner := s } hx
    (fun q s' {y} _ hy hpre => fsyncSig_forge_step sender rounds A κ C q s' hpre hy)
  obtain ⟨hr, hsig⟩ := fsyncSig_forge_init_inv hs_mem
  have hinit : ForgeMonInv sender rounds A κ C { inner := s } :=
    ⟨rfl, hr, fun p hp m hm => False.elim (hsig p hp m hm)⟩
  exact (hinv hinit).1

/-- **Concrete `0`-error party-I/O integrity / unforgeability of `fsyncSig`:** for every
adversary `A`, static corruption set `C`, auxiliary-input schedule `z`, and resource predicate
`Within`, `fsyncSig` fails `syncSigForgeGame` with probability `0`. -/
theorem fsyncSig_unforgeable_succWithin {n : ℕ} {sender : Fin n} {rounds : ℕ} {M AdvQ AdvR : Type}
    [DecidableEq M]
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (z : ℕ → List Bool)
    {Resource : Type*}
    (Within : ℕ → Resource → Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (fun Z κ => syncSigForgeGame sender (fsyncSig n sender rounds M).toProtocol A C z Z κ)
      Within (fun _ _ => 0) := by
  intro κ r Z _
  dsimp only [syncSigForgeGame, syncSigForgeMonitor]
  rw [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine le_of_eq (succProbability_bind_eq_zero_ss _ _ fun s hs_mem => ?_)
  erw [PMF.bind_apply, tsum_eq_zero_iff]
  intro x
  by_cases hx : x ∈ (Machine.closeEval ((syncSigForgeMonitor sender C
      (execMachine (fsyncSig n sender rounds M).toProtocol A κ C)).runFrom (Z κ (z κ))
      { inner := s })).support
  · have hforged := syncSigForgeMonitor_runFrom_fsyncSig_forged sender rounds A κ C (Z κ (z κ))
      hs_mem hx
    simp [hforged]
  · erw [PMF.mem_support_iff, not_not] at hx
    exact mul_eq_zero_of_left hx _

/-! ### Concrete `0`-error backdoor-injection security of `fsyncSig` -/

/-- State of the protocol-level backdoor-injection monitor wrapping a protocol machine `P`. -/
structure SyncSigInjectState (n : ℕ) (M S : Type) : Type where
  /-- Messages authentically passed by honest parties via `SyncSigIn.sendRound`. -/
  honestSigned : Fin n → List M := fun _ => []
  /-- Round counter tracked via `.advanced true` backdoor transitions. -/
  round : ℕ := 0
  /-- Flag raised if `.inject recipient ch` is accepted while `ch.isValid` fails under
  `honestSigned` and `round`. -/
  forged : Bool := false
  /-- Underlying state of the protocol machine. -/
  inner : S

/-- Protocol-level backdoor-injection monitor wrapping a synchronous-signature protocol machine `P`:
records authentic honest `sendRound` messages, tracks `.advanceRound` success, and flags any
accepted `.inject` query on an invalid/forged chain. -/
@[expose] def syncSigInjectMonitor {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (C : Finset (Fin n))
    (P : Machine OracleSpec.empty (protocolSpec n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M))) :
    Machine OracleSpec.empty (protocolSpec n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M)) where
  State := SyncSigInjectState n M P.State
  init := (fun s => { inner := s }) <$> P.init
  handle
    | .inl (i, .sendRound r chains) => fun st => do
      let res ← (P.handle (.inl (i, .sendRound r chains))).run st.inner
      let hs' := if i ∉ C then
        Function.update st.honestSigned i (chains.map SyncSigChain.msg ++ st.honestSigned i)
        else st.honestSigned
      return (res.1, { st with honestSigned := hs', inner := res.2 })
    | .inl (i, .readInbox) => fun st => do
      let res ← (P.handle (.inl (i, .readInbox))).run st.inner
      return (res.1, { st with inner := res.2 })
    | .inr (.inspectParty i) => fun st => do
      let res ← (P.handle (.inr (.inspectParty i))).run st.inner
      return (res.1, { st with inner := res.2 })
    | .inr (.inject recipient ch) => fun st => do
      let res ← (P.handle (.inr (.inject recipient ch))).run st.inner
      let bad := match res.1 with
        | .injected true => !(ch.isValid sender C st.honestSigned st.round)
        | _ => false
      return (res.1, { st with forged := st.forged || bad, inner := res.2 })
    | .inr .advanceRound => fun st => do
      let res ← (P.handle (.inr .advanceRound)).run st.inner
      let round' := match res.1 with
        | .advanced true => st.round + 1
        | _ => st.round
      return (res.1, { st with round := round', inner := res.2 })

/-- Extracts the monitor state from a `(result, adversaryState, monitorState)` output of
`execMachine (syncSigInjectMonitor ...)`. -/
abbrev execInjectMonitorState {n : ℕ} {R AdvS M S : Type}
    (out : R × AdvS × SyncSigInjectState n M S) : SyncSigInjectState n M S :=
  out.2.2

/-- Concrete backdoor-injection security game for any protocol speaking the `fsyncSig`
backdoor interface. -/
@[expose] noncomputable def syncSigInjectGame {n : ℕ} {M AdvQ AdvR : Type} [DecidableEq M]
    (sender : Fin n)
    (π : Protocol n (SyncSigIn n M) (SyncSigOut n M) (SyncSigBackQ n M) (SyncSigBackR n M))
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (z : ℕ → List Bool)
    (Z : Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR) (κ : ℕ) : Game :=
  ProbComp.eval do
    let EM := execMachine (fun κ' C' => syncSigInjectMonitor sender C' (π κ' C')) A κ C
    let s ← EM.init
    let out ← Machine.closeProgram (EM.runFrom (Z κ (z κ)) s)
    return (execInjectMonitorState out).forged

private abbrev InjectMonInv {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (C : Finset (Fin n))
    (st : SyncSigInjectState n M (SyncSigState n M)) : Prop :=
  st.forged = false ∧ st.round = st.inner.currentRound ∧ SyncSigReachableInv sender C st.inner ∧
    ∀ p, p ∉ C → ∀ m, m ∈ st.inner.signed p → m ∈ st.honestSigned p

private theorem fsyncSig_inject_step_sendRound {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (r : ℕ)
    (chains : List (SyncSigChain n M))
    (st : SyncSigInjectState n M (SyncSigState n M))
    {y : protocolSpec n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) (.inl (i, .sendRound r chains)) ×
      SyncSigInjectState n M (SyncSigState n M)}
    (hpre : InjectMonInv sender C st)
    (hy : y ∈ (Machine.closeEval (((syncSigInjectMonitor sender C
      ((fsyncSig n sender rounds M).toProtocol κ C)).handle
        (.inl (i, .sendRound r chains))).run st)).support) :
    InjectMonInv sender C y.2 := by
  dsimp only [syncSigInjectMonitor, StateT.run, IdealFunctionality.toProtocol] at hy
  erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨res, hres, hy⟩ := hy
  erw [Machine.mem_support_closeEval_pure] at hres hy
  rw [hres] at hy; rw [hy]
  refine ⟨hpre.1, ?_, syncSigReachableInv_onInput sender rounds C i (.sendRound r chains)
    hpre.2.2.1, fun p hp m hm => ?_⟩
  · dsimp only [SyncSigState.onInput]; split_ifs <;> exact hpre.2.1
  · dsimp only [SyncSigState.onInput] at hm
    by_cases hi : i ∈ C
    · have hni : ¬ (i ∉ C) := fun h => h hi
      simp only [hni, ↓reduceIte]
      split_ifs at hm with hif
      · exact False.elim (hni (hpre.2.2.1.1 ▸ hif.1))
      · exact hpre.2.2.2 p hp m hm
    · simp only [hi, not_false_eq_true, ↓reduceIte]
      split_ifs at hm with hif
      · by_cases hpi : p = i
        · subst hpi
          simp only [Function.update_self, List.mem_append] at hm ⊢
          exact hm.imp_right (hpre.2.2.2 p hp m)
        · simp only [Function.update_of_ne hpi] at hm ⊢
          exact hpre.2.2.2 p hp m hm
      · by_cases hpi : p = i
        · subst hpi; simp only [Function.update_self, List.mem_append]
          exact Or.inr (hpre.2.2.2 p hp m hm)
        · simp only [Function.update_of_ne hpi]; exact hpre.2.2.2 p hp m hm

private theorem fsyncSig_inject_step_inject {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds κ : ℕ) (C : Finset (Fin n)) (recipient : Fin n)
    (ch : SyncSigChain n M)
    (st : SyncSigInjectState n M (SyncSigState n M))
    {y : protocolSpec n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) (.inr (.inject recipient ch)) ×
      SyncSigInjectState n M (SyncSigState n M)}
    (hpre : InjectMonInv sender C st)
    (hy : y ∈ (Machine.closeEval (((syncSigInjectMonitor sender C
      ((fsyncSig n sender rounds M).toProtocol κ C)).handle
        (.inr (.inject recipient ch))).run st)).support) :
    InjectMonInv sender C y.2 := by
  dsimp only [syncSigInjectMonitor, StateT.run, IdealFunctionality.toProtocol] at hy
  erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨res, hres, hy⟩ := hy
  erw [Machine.mem_support_closeEval_pure] at hres hy
  rw [hres] at hy; rw [hy]
  dsimp only [SyncSigState.onBackdoor]
  have hreach := syncSigReachableInv_onBackdoor sender rounds C (.inject recipient ch) hpre.2.2.1
  dsimp only [SyncSigState.onBackdoor] at hreach
  by_cases hok : st.inner.currentRound < rounds ∧
      ch.isValid sender st.inner.corrupt st.inner.signed st.inner.currentRound = true
  · have hval : ch.isValid sender C st.honestSigned st.round = true := by
      rw [SyncSigChain.isValid_iff]
      have hv := SyncSigChain.isValid_iff.mp hok.2
      rw [hpre.2.1, ← hpre.2.2.1.1]
      refine ⟨hv.1, hv.2.1, hv.2.2.1, fun p hp => ?_⟩
      exact (hv.2.2.2 p hp).elim
        (fun hc => Or.inl (hpre.2.2.1.1 ▸ hc))
        (fun hm => by
          by_cases hpc : p ∈ st.inner.corrupt
          · exact Or.inl (hpre.2.2.1.1 ▸ hpc)
          · exact Or.inr (hpre.2.2.2 p (hpre.2.2.1.1 ▸ hpc) ch.msg hm))
    simp only [hok, and_self, ↓reduceIte, hval, Bool.not_true, Bool.or_false] at hreach ⊢
    exact ⟨hpre.1, hpre.2.1, hreach, hpre.2.2.2⟩
  · simp only [hok, ↓reduceIte, Bool.or_false]
    exact ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2⟩

private theorem fsyncSig_inject_step {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × SyncSigIn n M) ⊕ SyncSigBackQ n M)
    (st : SyncSigInjectState n M (SyncSigState n M))
    {y : protocolSpec n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) q × SyncSigInjectState n M (SyncSigState n M)}
    (hpre : InjectMonInv sender C st)
    (hy : y ∈ (Machine.closeEval (((syncSigInjectMonitor sender C
      ((fsyncSig n sender rounds M).toProtocol κ C)).handle q).run st)).support) :
    InjectMonInv sender C y.2 := by
  rcases q with ⟨i, x⟩ | bq
  · cases x with
    | sendRound r chains =>
      exact fsyncSig_inject_step_sendRound sender rounds κ C i r chains st hpre hy
    | readInbox =>
      dsimp only [syncSigInjectMonitor, StateT.run, IdealFunctionality.toProtocol] at hy
      erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
      obtain ⟨res, hres, hy⟩ := hy
      erw [Machine.mem_support_closeEval_pure] at hres hy
      rw [hres] at hy; rw [hy]; exact hpre
  · cases bq with
    | inspectParty i =>
      dsimp only [syncSigInjectMonitor, StateT.run, IdealFunctionality.toProtocol] at hy
      erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
      obtain ⟨res, hres, hy⟩ := hy
      erw [Machine.mem_support_closeEval_pure] at hres hy
      rw [hres] at hy; rw [hy]; exact hpre
    | inject recipient ch =>
      exact fsyncSig_inject_step_inject sender rounds κ C recipient ch st hpre hy
    | advanceRound =>
      dsimp only [syncSigInjectMonitor, StateT.run, IdealFunctionality.toProtocol] at hy
      erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
      obtain ⟨res, hres, hy⟩ := hy
      erw [Machine.mem_support_closeEval_pure] at hres hy
      rw [hres] at hy; rw [hy]
      dsimp only [SyncSigState.onBackdoor]
      have hreach := syncSigReachableInv_onBackdoor sender rounds C .advanceRound hpre.2.2.1
      dsimp only [SyncSigState.onBackdoor] at hreach
      split_ifs at hreach ⊢ with hcond
      · simp only [hpre.2.1]; exact ⟨hpre.1, rfl, hreach, hpre.2.2.2⟩
      · exact hpre

private theorem execMachine_invariant_of_step {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : Protocol n In Out NetQ NetR)
    (Inv : ∀ κ C, (P κ C).State → Prop)
    (hstep : ∀ κ C q s r,
      r ∈ (Machine.closeEval (((P κ C).handle q).run s)).support → Inv κ C s → Inv κ C r.2)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool)
    {s : (execMachine P A κ C).State} (hs : Inv κ C s.2)
    {x : Bool × (execMachine P A κ C).State}
    (hx : x ∈ (Machine.closeEval ((execMachine P A κ C).runFrom prog s)).support) :
    Inv κ C x.2.2 := by
  let EM := execMachine P A κ C
  let R : EM.State → EM.State → Prop := fun a b => Inv κ C a.2 → Inv κ C b.2
  refine Machine.mem_support_closeEval_runFrom_invariant EM (fun _ => True) R
    (fun _ h => h) (fun hab hbc h => hbc (hab h)) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    s hx (fun q st' {y} _ hy hpre => ?_) hs
  rcases q with ⟨i, inp⟩ | aq
  · by_cases hi : i ∈ C
    · erw [execMachine_handle_inl_of_mem _ _ _ _ hi, StateT.run_pure,
        Machine.mem_support_closeEval_pure] at hy
      subst hy; exact hpre
    · erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map,
        PMF.mem_support_map_iff] at hy
      obtain ⟨r, hr, hEq⟩ := hy
      subst hEq
      exact hstep κ C (.inl (i, inp)) st'.2 r hr hpre
  · erw [execMachine_handle_inr, Machine.closeEval_map, PMF.mem_support_map_iff] at hy
    obtain ⟨⟨⟨r, sA'⟩, sP'⟩, hx', hEq⟩ := hy
    subst hEq
    exact corruptRouter_invariant_of_mem_support_runFrom C (P κ C)
      (fun a b => Inv κ C a → Inv κ C b) (fun _ h => h) (fun hab hbc h => hbc (hab h))
      (hstep κ C) (liftNet ((A κ C).handle aq |>.run st'.1)) st'.2 hx' hpre

/-- **Concrete `0`-error backdoor-injection unforgeability of `fsyncSig`:** for every adversary
`A`, static corruption set `C`, auxiliary-input schedule `z`, and resource predicate `Within`,
`fsyncSig` never accepts an invalid/forged `.inject` chain (`SuccWithin` with error `0`). -/
theorem fsyncSig_inject_unforgeable_succWithin {n : ℕ} {sender : Fin n} {rounds : ℕ}
    {M AdvQ AdvR : Type} [DecidableEq M]
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (z : ℕ → List Bool)
    {Resource : Type*}
    (Within : ℕ → Resource → Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (fun Z κ => syncSigInjectGame sender (fsyncSig n sender rounds M).toProtocol A C z Z κ)
      Within (fun _ _ => 0) := by
  intro κ r Z _
  let P : Protocol n (SyncSigIn n M) (SyncSigOut n M) (SyncSigBackQ n M) (SyncSigBackR n M) :=
    fun κ' C' => syncSigInjectMonitor sender C' ((fsyncSig n sender rounds M).toProtocol κ' C')
  dsimp only [syncSigInjectGame]
  rw [ProbComp.eval_bind]
  refine le_of_eq (succProbability_bind_eq_zero_ss _ _ fun s hs_mem => ?_)
  have hs_inv : InjectMonInv sender C s.2 := by
    dsimp only [execMachine, Machine.comp, corruptRouter, P, syncSigInjectMonitor,
      IdealFunctionality.toProtocol, fsyncSig] at hs_mem
    erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs_mem
    obtain ⟨stP, hstP, hsA⟩ := hs_mem
    erw [ProbComp.eval_map, PMF.mem_support_map_iff] at hstP
    obtain ⟨sF, hsF, rfl⟩ := hstP
    erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsF
    subst hsF
    erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsA
    obtain ⟨sA, _, hsEq⟩ := hsA
    erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsEq
    subst hsEq
    exact ⟨rfl, rfl, syncSigReachableInv_init sender C, fun _ _ _ hm => by cases hm⟩
  rw [ProbComp.eval_bind]
  simp only [ProbComp.eval_pure]
  erw [PMF.bind_apply, tsum_eq_zero_iff]
  intro x
  by_cases hx : x ∈ (Machine.closeEval ((execMachine P A κ C).runFrom (Z κ (z κ)) s)).support
  · have hinv := execMachine_invariant_of_step P (fun _ C' st => InjectMonInv sender C' st)
      (fun _ C' q st' r hr hpre => fsyncSig_inject_step sender rounds κ C' q st' hpre hr)
      A κ C (Z κ (z κ)) hs_inv hx
    simp [hinv.1]
  · erw [PMF.mem_support_iff, not_not] at hx
    exact mul_eq_zero_of_left hx _

/-! ### Broken accept-all synchronous signature functionality and sharp forgery attacks -/

/-- Broken synchronous signature functionality `acceptAllSyncSig`: shares `fsyncSig`'s round
state and `sendRound`/`readInbox`/`advanceRound` interface, but `.inject` accepts arbitrary chains
without checking `SyncSigChain.isValid`. -/
@[expose] def acceptAllSyncSig (n : ℕ) (sender : Fin n) (rounds : ℕ) (M : Type) [DecidableEq M] :
    IdealFunctionality n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) where
  State := SyncSigState n M
  init _ C := pure { corrupt := C }
  onInput i x s := pure (s.onInput sender rounds i x)
  onBackdoor q s :=
    match q with
    | .inspectParty i => pure (.partyView s.currentRound (s.ready i) (s.outbox i), s)
    | .inject recipient ch =>
      pure (if s.currentRound < rounds then
        (.injected true,
          { s with injected := Function.update s.injected recipient (ch :: s.injected recipient) })
        else (.injected false, s))
    | .advanceRound => pure (s.onBackdoor sender rounds .advanceRound)

/-- `acceptAllSyncSig` has polynomial call budget `0`. -/
theorem acceptAllSyncSig_polyBounded (n : ℕ) (sender : Fin n) (rounds : ℕ) (M : Type)
    [DecidableEq M] :
    (acceptAllSyncSig n sender rounds M).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | bq
  · exact OracleComp.IsCostBounded.pure _ 0
  · cases bq <;> exact OracleComp.IsCostBounded.pure _ 0

/-- Literal `1`-query UC environment injecting a single chain `ch` to `recipient` via the routed
backdoor. -/
@[expose] def syncSigOneQueryEnv {n : ℕ} {M : Type}
    (recipient : Fin n) (ch : SyncSigChain n M) :
    Environment n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) := fun _ _ => do
  let _ ← queryAdv (In := SyncSigIn n M) (Out := SyncSigOut n M)
    (.inr (.inject recipient ch))
  return true

/-- `syncSigOneQueryEnv` makes at most `1` oracle call per execution. -/
theorem syncSigOneQueryEnv_isQueryBounded {n : ℕ} {M : Type}
    (recipient : Fin n) (ch : SyncSigChain n M) (κ : ℕ) (z : List Bool) :
    (syncSigOneQueryEnv recipient ch κ z).IsQueryBounded 1 := by
  dsimp only [syncSigOneQueryEnv, queryAdv]
  have h : (ProbOracleComp.query (spec := execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
        (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)))
        (.inr (.inr (.inject recipient ch))) >>= fun _ => pure true).IsQueryBounded (1 + 0) :=
    (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure true 0
  exact h.mono (by decide)

private theorem closeEval_syncSigInject_dummy_inject {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds κ : ℕ) (C : Finset (Fin n)) (hrounds : 0 < rounds)
    (recipient : Fin n) (ch : SyncSigChain n M)
    (u : (liftAdversary (n := n) (In := SyncSigIn n M) (Out := SyncSigOut n M)
      (dummyAdversary n (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
        (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) κ C)).State) :
    let EM := execMachine (fun κ' C' =>
      syncSigInjectMonitor sender C' ((acceptAllSyncSig n sender rounds M).toProtocol κ' C'))
      (dummyAdversary n _ _) κ C
    Machine.closeEval ((EM.handle (.inr (.inr (.inject recipient ch)))).run
      (u, { inner := { corrupt := C } })) =
      PMF.pure (Sum.inr (.injected true), (u,
        SyncSigInjectState.mk (fun _ => []) 0 (!(ch.isValid sender C (fun _ => []) 0))
          { corrupt := C, injected := Function.update (fun _ => []) recipient [ch] })) := by
  intro EM
  let P := syncSigInjectMonitor sender C ((acceptAllSyncSig n sender rounds M).toProtocol κ C)
  have h := Machine.closeEval_comp_handle (liftAdversary (dummyAdversary n _ _ κ C))
    (corruptRouter C P) (.inr (.inr (.inject recipient ch))) u { inner := { corrupt := C } }
  change Machine.closeEval ((EM.handle (.inr (.inr (.inject recipient ch)))).run
    (u, { inner := { corrupt := C } })) = _ at h
  rw [h]
  have h2 : (((liftAdversary (n := n) (In := SyncSigIn n M) (Out := SyncSigOut n M)
      (dummyAdversary n (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
        (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) κ C)).handle
      (Sum.inr (Sum.inr (.inject recipient ch) :
        RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M)))).run u) =
      (fun r => (r, u)) <$>
        liftNet (queryNet (NetQ := RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
          (NetR := RoutedNetR (SyncSigOut n M) (SyncSigBackR n M))
          (Sum.inr (.inject recipient ch) : RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))) := rfl
  erw [h2, Machine.runFrom_map, Machine.closeEval_map]
  change (PMF.map _ (Machine.closeEval ((corruptRouter C P).runFrom
    (ProbOracleComp.query (.inr (.inr (.inject recipient ch)))) _))).map _ = _
  erw [Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map, Machine.closeEval_map]
  dsimp only [P, syncSigInjectMonitor, IdealFunctionality.toProtocol, acceptAllSyncSig, StateT.run]
  erw [Machine.closeEval_bind, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_bind,
    Machine.closeEval_pure, PMF.pure_map]
  erw [PMF.pure_map]
  simp only [hrounds, ↓reduceIte, PMF.pure_map]
  rfl

/-- Against `acceptAllSyncSig` (`0 < rounds`), `syncSigOneQueryEnv` succeeds with probability `1`
on any invalid/forged chain `ch` (`ch.isValid sender C (fun _ => []) 0 = false`). -/
theorem succProbability_syncSigInjectGame_acceptAllSyncSig {n : ℕ} {sender : Fin n} {rounds : ℕ}
    {M : Type} [DecidableEq M] (hrounds : 0 < rounds) (C : Finset (Fin n)) (recipient : Fin n)
    {ch : SyncSigChain n M} (hbad : ch.isValid sender C (fun _ => []) 0 = false)
    (z : ℕ → List Bool) (κ : ℕ) :
    Game.succProbability (syncSigInjectGame sender
      (acceptAllSyncSig n sender rounds M).toProtocol (dummyAdversary n _ _) C z
      (syncSigOneQueryEnv recipient ch) κ) = 1 := by
  have hgame : syncSigInjectGame sender (acceptAllSyncSig n sender rounds M).toProtocol
      (dummyAdversary n _ _) C z (syncSigOneQueryEnv recipient ch) κ = PMF.pure true := by
    let P := syncSigInjectMonitor sender C ((acceptAllSyncSig n sender rounds M).toProtocol κ C)
    let EM := execMachine (fun κ' C' =>
      syncSigInjectMonitor sender C' ((acceptAllSyncSig n sender rounds M).toProtocol κ' C'))
      (dummyAdversary n _ _) κ C
    let u : (liftAdversary (n := n) (In := SyncSigIn n M) (Out := SyncSigOut n M)
      (dummyAdversary n (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
        (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) κ C)).State := PUnit.unit
    have hinit : EM.init.eval = PMF.pure (u, { inner := { corrupt := C } }) := by
      dsimp only [EM, execMachine, Machine.comp, corruptRouter, P, syncSigInjectMonitor,
        IdealFunctionality.toProtocol, acceptAllSyncSig, dummyAdversary, liftAdversary,
        Machine.liftRight, Machine.id]
      rw [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_pure]
    dsimp only [syncSigInjectGame]
    erw [ProbComp.eval_bind, hinit, PMF.pure_bind, ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    change (Machine.closeEval (EM.runFrom (syncSigOneQueryEnv recipient ch κ (z κ))
      (u, { inner := { corrupt := C } }))).bind (fun out => PMF.pure out.2.2.forged) =
      PMF.pure true
    dsimp only [syncSigOneQueryEnv, queryAdv]
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      closeEval_syncSigInject_dummy_inject sender rounds κ C hrounds recipient ch u,
      PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]
    simp [hbad]
  rw [hgame]
  simp [Game.succProbability]

/-- Over any resource predicate `Within` admitting the `1`-query environment `syncSigOneQueryEnv`,
`acceptAllSyncSig` fails `syncSigInjectGame` whenever `ε κ r < 1`. -/
theorem not_acceptAllSyncSig_inject_succWithin {n : ℕ} {sender : Fin n} {rounds : ℕ}
    {M : Type} [DecidableEq M] (hrounds : 0 < rounds) (C : Finset (Fin n)) (recipient : Fin n)
    {ch : SyncSigChain n M} (hbad : ch.isValid sender C (fun _ => []) 0 = false)
    (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource → Environment n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hZ : Within κ r (syncSigOneQueryEnv recipient ch)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (fun Z κ' => syncSigInjectGame sender
        (acceptAllSyncSig n sender rounds M).toProtocol (dummyAdversary n _ _) C z Z κ')
      Within ε := by
  intro hsucc
  have hle := hsucc κ r (syncSigOneQueryEnv recipient ch) hZ
  rw [succProbability_syncSigInjectGame_acceptAllSyncSig hrounds C recipient hbad z κ] at hle
  exact (not_lt_of_ge hle) hε

/-- Concrete `Game.WithinQueries 1` specialization refuting `acceptAllSyncSig` at `1` oracle query
against an unsigned chain `{ msg := m, signers := [sender] }` when `sender ∉ C`. -/
theorem not_acceptAllSyncSig_inject_succWithin_withinQueries {n : ℕ} {sender : Fin n}
    {rounds : ℕ} {M : Type} [DecidableEq M] (hrounds : 0 < rounds) {C : Finset (Fin n)}
    (hs : sender ∉ C) (recipient : Fin n) (m : M) (z : ℕ → List Bool)
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ) (hε : ε κ 1 < 1) :
    ¬ Game.SuccWithin (fun Z κ' => syncSigInjectGame sender
        (acceptAllSyncSig n sender rounds M).toProtocol (dummyAdversary n _ _) C z Z κ')
      Game.WithinQueries ε := by
  let ch : SyncSigChain n M := { msg := m, signers := [sender] }
  have hbad : ch.isValid sender C (fun _ => []) 0 = false := by
    simp [ch, SyncSigChain.isValid, hs]
  exact not_acceptAllSyncSig_inject_succWithin hrounds C recipient hbad z Game.WithinQueries κ 1
    (syncSigOneQueryEnv_isQueryBounded recipient ch κ []) hε

/-- Helper issuing one empty round-`0` `.sendRound` query for each party in `l`. -/
@[expose] def syncSigSendZeroAll {n : ℕ} {M : Type} : List (Fin n) →
    ProbOracleComp (execSpec n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M))) PUnit
  | [] => pure PUnit.unit
  | i :: tl => do
    let _ ← queryParty (In := SyncSigIn n M) (Out := SyncSigOut n M)
      (AdvQ := RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (AdvR := RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) i (.sendRound 0 [])
    syncSigSendZeroAll tl

/-- End-to-end `(n + 3)`-query UC environment forcing `acceptAllSyncSig` to deliver a forged
chain to an honest recipient's `readInbox` output. -/
@[expose] def syncSigForgeEnv (n : ℕ) {M : Type}
    (recipient : Fin n) (forgedChain : SyncSigChain n M) :
    Environment n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) := fun _ _ => do
  let _ ← syncSigSendZeroAll (List.finRange n)
  let _ ← queryAdv (In := SyncSigIn n M) (Out := SyncSigOut n M)
    (Sum.inr (.inject recipient forgedChain) : RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
  let _ ← queryAdv (In := SyncSigIn n M) (Out := SyncSigOut n M)
    (Sum.inr .advanceRound : RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
  let _ ← queryParty recipient .readInbox
  return true

private theorem isQueryBounded_syncSigSendZeroAll {n : ℕ} {M : Type} (l : List (Fin n)) :
    (syncSigSendZeroAll (n := n) (M := M) l).IsQueryBounded l.length := by
  induction l with
  | nil => exact OracleComp.IsCostBounded.pure PUnit.unit 0
  | cons i tl ih =>
    have hq : (syncSigSendZeroAll (n := n) (M := M) (i :: tl)).IsQueryBounded (1 + tl.length) := by
      dsimp only [syncSigSendZeroAll, queryParty]
      exact (OracleComp.IsCostBounded.query _).bind fun _ => ih
    simpa [Nat.add_comm] using hq

/-- `syncSigForgeEnv` makes at most `n + 3` oracle calls per execution. -/
theorem syncSigForgeEnv_isQueryBounded (n : ℕ) {M : Type}
    (recipient : Fin n) (forgedChain : SyncSigChain n M) (κ : ℕ) (z : List Bool) :
    (syncSigForgeEnv n recipient forgedChain κ z).IsQueryBounded (n + 3) := by
  dsimp only [syncSigForgeEnv]
  have hrest : (queryAdv (In := SyncSigIn n M) (Out := SyncSigOut n M)
        (Sum.inr (.inject recipient forgedChain) :
          RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M)) >>= fun _ =>
      queryAdv (In := SyncSigIn n M) (Out := SyncSigOut n M)
        (Sum.inr .advanceRound : RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M)) >>= fun _ =>
      queryParty (In := SyncSigIn n M) (Out := SyncSigOut n M)
        (AdvQ := RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
        (AdvR := RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) recipient .readInbox >>=
      fun _ => pure true).IsQueryBounded (1 + (1 + (1 + 0))) := by
    dsimp only [queryAdv, queryParty]
    exact (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure true 0
  have h := (isQueryBounded_syncSigSendZeroAll (M := M) (List.finRange n)).bind fun _ =>
    hrest.mono (by decide : 1 + (1 + (1 + 0)) ≤ 3)
  simpa [List.length_finRange] using h

private theorem closeEval_acceptAll_dummy_backdoor {n : ℕ} {sender : Fin n} {rounds : ℕ}
    {M : Type} [DecidableEq M] (κ : ℕ) (C : Finset (Fin n))
    (q : SyncSigBackQ n M) (s : SyncSigState n M)
    (u : (liftAdversary (n := n) (In := SyncSigIn n M) (Out := SyncSigOut n M)
      (dummyAdversary n (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
        (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) κ C)).State) :
    let EM := execMachine (acceptAllSyncSig n sender rounds M).toProtocol
      (dummyAdversary n _ _) κ C
    Machine.closeEval ((EM.handle (.inr (.inr q))).run (u, s)) =
      ((acceptAllSyncSig n sender rounds M).onBackdoor q s).eval.map fun (r, s') =>
        (Sum.inr r, (u, s')) := by
  intro EM
  have h := Machine.closeEval_comp_handle (liftAdversary (dummyAdversary n _ _ κ C))
    (corruptRouter C ((acceptAllSyncSig n sender rounds M).toProtocol κ C))
    (.inr (.inr q)) u s
  change Machine.closeEval ((EM.handle (.inr (.inr q))).run (u, s)) = _ at h
  rw [h]
  have h2 : (((liftAdversary (n := n) (In := SyncSigIn n M) (Out := SyncSigOut n M)
      (dummyAdversary n (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
        (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) κ C)).handle
      (Sum.inr (Sum.inr q : RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M)))).run u) =
      (fun r => (r, u)) <$>
        liftNet (queryNet (NetQ := RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
          (NetR := RoutedNetR (SyncSigOut n M) (SyncSigBackR n M))
          (Sum.inr q : RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))) := rfl
  erw [h2, Machine.runFrom_map, Machine.closeEval_map, closeEval_ideal_queryNet_inr]
  rw [PMF.map_comp, PMF.map_comp]
  rfl

private theorem runFrom_sendRound_empty_list {n : ℕ} {sender : Fin n} {rounds : ℕ}
    {M : Type} [DecidableEq M] (hrounds : 0 < rounds) (C : Finset (Fin n)) (κ : ℕ)
    (u : (liftAdversary (n := n) (In := SyncSigIn n M) (Out := SyncSigOut n M)
      (dummyAdversary n (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
        (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) κ C)).State)
    (l : List (Fin n)) (s : SyncSigState n M)
    (hs_cur : s.currentRound = 0) (hs_cor : s.corrupt = C)
    (hs_sig : s.signed = fun _ => []) (hs_out : s.outbox = fun _ => []) :
    let EM := execMachine (acceptAllSyncSig n sender rounds M).toProtocol
      (dummyAdversary n _ _) κ C
    let mon := syncSigForgeMonitor sender C EM
    Machine.closeEval (mon.runFrom (syncSigSendZeroAll (n := n) (M := M) l)
      { honestSigned := fun _ => [], forged := false, inner := (u, s) }) =
      PMF.pure (PUnit.unit, {
        honestSigned := fun _ => []
        forged := false
        inner := (u, { s with ready := fun j => decide (j ∈ l ∧ j ∉ C) || s.ready j }) }) := by
  induction l generalizing s with
  | nil =>
    intro EM mon
    erw [Machine.runFrom_pure, Machine.closeEval_pure]
    simp
  | cons i tl ih =>
    intro EM mon
    dsimp only [syncSigSendZeroAll, queryParty]
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
    let ready₁ := if i ∉ C ∧ s.ready i = false then Function.update s.ready i true else s.ready
    let s₁ : SyncSigState n M := { s with ready := ready₁ }
    have hstep : Machine.closeEval ((mon.handle (.inl (i, .sendRound 0 []))).run
        { honestSigned := fun _ => [], forged := false, inner := (u, s) }) =
        PMF.pure (if i ∈ C then none else some .ack,
          { honestSigned := fun _ => [], forged := false, inner := (u, s₁) }) := by
      dsimp only [mon, syncSigForgeMonitor, StateT.run]
      by_cases hi : i ∈ C
      · have hexec := execMachine_handle_inl_of_mem (acceptAllSyncSig n sender rounds M).toProtocol
          (dummyAdversary n _ _) κ C hi (.sendRound 0 [])
        erw [Machine.closeEval_bind]
        rw [hexec]
        erw [Machine.closeEval_pure, PMF.pure_bind, Machine.closeEval_pure]
        simp [s₁, ready₁, hi]
      · have hexec := execMachine_handle_inl_of_notMem
          (acceptAllSyncSig n sender rounds M).toProtocol (dummyAdversary n _ _) κ C hi
          (.sendRound 0 []) (u, s)
        dsimp only [StateT.run] at hexec
        erw [Machine.closeEval_bind, hexec, Machine.closeEval_map]
        dsimp only [acceptAllSyncSig, IdealFunctionality.toProtocol, StateT.run,
          SyncSigState.onInput]
        erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
          Machine.closeEval_pure]
        simp only [hi, not_false_eq_true, hs_cor, hs_cur, hrounds, true_and, ↓reduceIte,
          List.map_nil, List.nil_append, List.filter_nil, hs_sig, hs_out]
        by_cases hri : s.ready i = false
        · simp [hri, hi, ready₁, s₁, hs_sig, hs_out, hs_cor, hs_cur]
        · simp [hri, hi, ready₁, s₁, Function.update_eq_self]
    rw [hstep, PMF.pure_bind]
    have hih := ih s₁ hs_cur hs_cor hs_sig hs_out
    dsimp only [EM, mon] at hih ⊢
    rw [hih]
    have hready : (fun j => decide (j ∈ tl ∧ j ∉ C) || s₁.ready j) =
        (fun j => decide (j ∈ i :: tl ∧ j ∉ C) || s.ready j) := by
      funext j
      simp only [s₁, ready₁, List.mem_cons]
      by_cases hji : j = i
      · subst hji; by_cases hjc : j ∈ C <;> by_cases hsr : s.ready j = false <;>
          simp [hjc, hsr, Bool.eq_true_of_not_eq_false]
      · by_cases hsr : s.ready j = false <;> by_cases hc : i ∉ C ∧ s.ready i = false <;>
          simp [hji, hsr, hc]
    have hs_eq : ({ s₁ with ready := fun j => decide (j ∈ tl ∧ j ∉ C) || s₁.ready j } :
        SyncSigState n M) =
        { s with ready := fun j => decide (j ∈ i :: tl ∧ j ∉ C) || s.ready j } := by
      dsimp only [s₁]
      rw [hready]
    rw [hs_eq]

private theorem acceptAllSyncSig_forge_readInbox_step {n : ℕ} {sender : Fin n} {rounds : ℕ}
    {M : Type} [DecidableEq M] (hrounds : 0 < rounds) (C : Finset (Fin n)) {recipient : Fin n}
    (hrec : recipient ∉ C) {forgedChain : SyncSigChain n M}
    (hbad : forgedChain.isValid sender C (fun _ => []) 0 = false) (κ : ℕ)
    (u : (liftAdversary (n := n) (In := SyncSigIn n M) (Out := SyncSigOut n M)
      (dummyAdversary n (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
        (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) κ C)).State) :
    let s0 : SyncSigState n M := { corrupt := C }
    let s1 : SyncSigState n M := { s0 with ready := fun j => decide (j ∉ C) }
    let s2 : SyncSigState n M :=
      { s1 with injected := Function.update s1.injected recipient [forgedChain] }
    let s3 : SyncSigState n M := (s2.onBackdoor sender rounds .advanceRound).2
    let EM := execMachine (acceptAllSyncSig n sender rounds M).toProtocol (dummyAdversary n _ _) κ C
    let mon := syncSigForgeMonitor sender C EM
    Machine.closeEval ((mon.handle (.inl (recipient, .readInbox))).run
        { honestSigned := fun _ => [], forged := false, inner := (u, s3) }) =
      PMF.pure (some (.inbox 1 [forgedChain]),
        { honestSigned := fun _ => [], forged := true, inner := (u, s3) }) := by
  intro s0 s1 s2 s3 EM mon
  have hdel : s3.currentRound = 1 ∧ s3.delivered 0 recipient = [forgedChain] := by
    have hhon : honestOutboxChains C s2.outbox = [] := by
      simp [honestOutboxChains, s2, s1, s0, List.flatMap_eq_nil_iff]
    dsimp only [s3, SyncSigState.onBackdoor]
    simp [hrounds, s2, s1, s0, hhon]
  have hexec := execMachine_handle_inl_of_notMem
    (acceptAllSyncSig n sender rounds M).toProtocol (dummyAdversary n _ _) κ C hrec
    .readInbox (u, s3)
  dsimp only [StateT.run] at hexec
  dsimp only [mon, syncSigForgeMonitor, StateT.run]
  erw [Machine.closeEval_bind, hexec, Machine.closeEval_map]
  dsimp only [acceptAllSyncSig, IdealFunctionality.toProtocol, StateT.run, SyncSigState.onInput]
  erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
    Machine.closeEval_pure]
  simp [hdel.1, hdel.2, hrec, SyncSigChain.inboxValid, hbad]

private theorem acceptAllSyncSig_forge_inject_step {n : ℕ} (sender : Fin n) {rounds : ℕ}
    {M : Type} [DecidableEq M] (hrounds : 0 < rounds) (C : Finset (Fin n)) (recipient : Fin n)
    (forgedChain : SyncSigChain n M) (κ : ℕ)
    (u : (liftAdversary (n := n) (In := SyncSigIn n M) (Out := SyncSigOut n M)
      (dummyAdversary n (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
        (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) κ C)).State) :
    let s0 : SyncSigState n M := { corrupt := C }
    let s1 : SyncSigState n M := { s0 with ready := fun j => decide (j ∉ C) }
    let s2 : SyncSigState n M :=
      { s1 with injected := Function.update s1.injected recipient [forgedChain] }
    let EM := execMachine (acceptAllSyncSig n sender rounds M).toProtocol (dummyAdversary n _ _) κ C
    let mon := syncSigForgeMonitor sender C EM
    Machine.closeEval ((mon.handle (.inr (.inr (.inject recipient forgedChain)))).run
        { honestSigned := fun _ => [], forged := false, inner := (u, s1) }) =
      PMF.pure (Sum.inr (.injected true),
        { honestSigned := fun _ => [], forged := false, inner := (u, s2) }) := by
  intro s0 s1 s2 EM mon
  dsimp only [mon, syncSigForgeMonitor, StateT.run]
  erw [Machine.closeEval_bind, closeEval_acceptAll_dummy_backdoor]
  dsimp only [acceptAllSyncSig, StateT.run]
  erw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, Machine.closeEval_pure]
  simp [hrounds, s2, s1, s0]

private theorem acceptAllSyncSig_forge_advance_step {n : ℕ} (sender : Fin n) {rounds : ℕ}
    {M : Type} [DecidableEq M] (hrounds : 0 < rounds) (C : Finset (Fin n)) (recipient : Fin n)
    (forgedChain : SyncSigChain n M) (κ : ℕ)
    (u : (liftAdversary (n := n) (In := SyncSigIn n M) (Out := SyncSigOut n M)
      (dummyAdversary n (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
        (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) κ C)).State) :
    let s0 : SyncSigState n M := { corrupt := C }
    let s1 : SyncSigState n M := { s0 with ready := fun j => decide (j ∉ C) }
    let s2 : SyncSigState n M :=
      { s1 with injected := Function.update s1.injected recipient [forgedChain] }
    let s3 : SyncSigState n M := (s2.onBackdoor sender rounds .advanceRound).2
    let EM := execMachine (acceptAllSyncSig n sender rounds M).toProtocol (dummyAdversary n _ _) κ C
    let mon := syncSigForgeMonitor sender C EM
    Machine.closeEval ((mon.handle (.inr (.inr .advanceRound))).run
        { honestSigned := fun _ => [], forged := false, inner := (u, s2) }) =
      PMF.pure (Sum.inr (.advanced true),
        { honestSigned := fun _ => [], forged := false, inner := (u, s3) }) := by
  intro s0 s1 s2 s3 EM mon
  have hadv_eq : (s2.onBackdoor sender rounds .advanceRound).1 = .advanced true := by
    dsimp only [SyncSigState.onBackdoor]; simp [hrounds, s2, s1, s0]
  dsimp only [mon, syncSigForgeMonitor, StateT.run]
  erw [Machine.closeEval_bind, closeEval_acceptAll_dummy_backdoor]
  dsimp only [acceptAllSyncSig, StateT.run]
  erw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, hadv_eq, Machine.closeEval_pure]

/-- Against `acceptAllSyncSig` (`0 < rounds`), `syncSigForgeEnv` causes an honest recipient
`recipient ∉ C` to receive an invalid/forged chain via `readInbox` in `syncSigForgeGame` with
probability `1`. -/
theorem succProbability_syncSigForgeGame_acceptAllSyncSig {n : ℕ} {sender : Fin n} {rounds : ℕ}
    {M : Type} [DecidableEq M] (hrounds : 0 < rounds) (C : Finset (Fin n)) {recipient : Fin n}
    (hrec : recipient ∉ C) {forgedChain : SyncSigChain n M}
    (hbad : forgedChain.isValid sender C (fun _ => []) 0 = false)
    (z : ℕ → List Bool) (κ : ℕ) :
    Game.succProbability (syncSigForgeGame sender (acceptAllSyncSig n sender rounds M).toProtocol
      (dummyAdversary n _ _) C z (syncSigForgeEnv n recipient forgedChain) κ) = 1 := by
  have hgame : syncSigForgeGame sender (acceptAllSyncSig n sender rounds M).toProtocol
      (dummyAdversary n _ _) C z (syncSigForgeEnv n recipient forgedChain) κ = PMF.pure true := by
    let EM := execMachine (acceptAllSyncSig n sender rounds M).toProtocol (dummyAdversary n _ _) κ C
    let mon := syncSigForgeMonitor sender C EM
    let u : (liftAdversary (n := n) (In := SyncSigIn n M) (Out := SyncSigOut n M)
      (dummyAdversary n (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
        (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) κ C)).State := PUnit.unit
    let s0 : SyncSigState n M := { corrupt := C }
    let s1 : SyncSigState n M := { s0 with ready := fun j => decide (j ∉ C) }
    have hinit : mon.init.eval = PMF.pure { honestSigned := fun _ => [], inner := (u, s0) } := by
      dsimp only [mon, syncSigForgeMonitor, EM, execMachine, Machine.comp, dummyAdversary,
        liftAdversary, Machine.liftRight, Machine.id, corruptRouter, acceptAllSyncSig,
        IdealFunctionality.toProtocol]
      rw [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_pure, PMF.pure_map]
    have hfor : Machine.closeEval
        (mon.runFrom (syncSigSendZeroAll (n := n) (M := M) (List.finRange n))
          ({ honestSigned := fun _ => [], forged := false, inner := (u, s0) } :
            SyncSigForgeState n M EM.State)) =
        PMF.pure (PUnit.unit,
          { honestSigned := fun _ => [], forged := false, inner := (u, s1) }) := by
      simpa [s0, s1, List.mem_finRange] using
        runFrom_sendRound_empty_list (sender := sender) hrounds C κ u (List.finRange n) s0
          rfl rfl rfl rfl
    have hinj := acceptAllSyncSig_forge_inject_step sender hrounds C recipient forgedChain κ u
    have hadv := acceptAllSyncSig_forge_advance_step sender hrounds C recipient forgedChain κ u
    have hread := acceptAllSyncSig_forge_readInbox_step hrounds C hrec hbad κ u
    dsimp only [syncSigForgeGame]
    erw [ProbComp.eval_bind, hinit, PMF.pure_bind, ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    change (Machine.closeEval (mon.runFrom (syncSigForgeEnv n recipient forgedChain κ (z κ))
      { honestSigned := fun _ => [], forged := false, inner := (u, s0) })).bind
        (fun out => PMF.pure out.2.forged) = PMF.pure true
    dsimp only [syncSigForgeEnv, queryAdv, queryParty]
    erw [Machine.runFrom_bind, Machine.closeEval_bind, hfor, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hinj, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hadv, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hread, PMF.pure_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]
  rw [hgame]; simp [Game.succProbability]

/-- Over any resource predicate `Within` admitting `syncSigForgeEnv`, `acceptAllSyncSig` fails
`syncSigForgeGame` whenever `ε κ r < 1`. -/
theorem not_acceptAllSyncSig_forge_succWithin {n : ℕ} {sender : Fin n} {rounds : ℕ}
    {M : Type} [DecidableEq M] (hrounds : 0 < rounds) (C : Finset (Fin n)) {recipient : Fin n}
    (hrec : recipient ∉ C) {forgedChain : SyncSigChain n M}
    (hbad : forgedChain.isValid sender C (fun _ => []) 0 = false)
    (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource → Environment n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hZ : Within κ r (syncSigForgeEnv n recipient forgedChain)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (fun Z κ' => syncSigForgeGame sender
        (acceptAllSyncSig n sender rounds M).toProtocol (dummyAdversary n _ _) C z Z κ')
      Within ε := by
  intro hsucc
  have hle := hsucc κ r (syncSigForgeEnv n recipient forgedChain) hZ
  rw [succProbability_syncSigForgeGame_acceptAllSyncSig hrounds C hrec hbad z κ] at hle
  exact (not_lt_of_ge hle) hε

/-- `Game.WithinQueries (n + 3)` specialization refuting `acceptAllSyncSig` in `syncSigForgeGame`
on an honest sender's unsigned singleton chain `{ msg := m, signers := [sender] }`. -/
theorem not_acceptAllSyncSig_forge_succWithin_withinQueries {n : ℕ} {sender : Fin n} {rounds : ℕ}
    {M : Type} [DecidableEq M] (hrounds : 0 < rounds) {C : Finset (Fin n)} (hs : sender ∉ C)
    {recipient : Fin n} (hrec : recipient ∉ C) (m : M) (z : ℕ → List Bool)
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ) (hε : ε κ (n + 3) < 1) :
    ¬ Game.SuccWithin (fun Z κ' => syncSigForgeGame sender
        (acceptAllSyncSig n sender rounds M).toProtocol (dummyAdversary n _ _) C z Z κ')
      Game.WithinQueries ε := by
  let forgedChain : SyncSigChain n M := { msg := m, signers := [sender] }
  have hbad : forgedChain.isValid sender C (fun _ => []) 0 = false := by
    simp [forgedChain, SyncSigChain.isValid, hs]
  exact not_acceptAllSyncSig_forge_succWithin hrounds C hrec hbad z Game.WithinQueries κ (n + 3)
    (syncSigForgeEnv_isQueryBounded n recipient forgedChain κ []) hε

end Cslib.Crypto.Protocols.UC
