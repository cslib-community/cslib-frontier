/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Protocol
public import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine

/-!
# Exact 0-error UC realization of `fbc` by the `fsyncSig`-hybrid Dolev–Strong protocol

This module defines the unified straight-line dummy-adversary simulator `dsSim` for the uncapped
`fsyncSig`-hybrid UC broadcast protocol `dsProtocol n sender t M` (`Protocol.lean`, adapted from
`[DolevStrong1983]` §4, Theorem 3, pp. 662–663) against `fbc n sender M` (`Broadcast.lean`), and
proves exact 0-error UC emulation via `Machine.eval_run_eq_of_kernel` (`KernelIntertwine.lean`) for
`#8377`:

* `eval_exec_dolevStrong_eq_ideal`: for every static corruption set `C : Finset (Fin n)` with
  `C.card ≤ t ∨ C = Finset.univ`, every environment `Z`, security parameter `κ`, and auxiliary
  input `z`, running `dsProtocol n sender t M` with `dummyAdversary` has the exact same output
  distribution as running `fbc n sender M` with `dsSim n sender t M`.
* `emulatesDummyWithin_dolevStrong`, `realizesWithin_dolevStrong`, `realizes_dolevStrong`: setting
  `t = n - 1` yields unrestricted dishonest-majority UC realization across **all** static
  corruption sets `C : Finset (Fin n)` (every subset satisfies `C.card ≤ n - 1 ∨ C = Finset.univ`),
  with simulator call budget `2` and error `0`.

## Scope and model

`Realizes`, `RealizesWithin`, and `EmulatesDummyWithin` are this library's call-bounded,
statistical, static-corruption, pull-based UC notions (`#6043`;
`CslibFrontier/Crypto/Protocols/UC/Emulation.lean`), bounding oracle calls per activation while
leaving local computation unbounded; they are not Canetti's polynomial-time ITM UC notion
(`[Canetti2020]`, Definition 20). As documented in `Protocol.lean`, `dsProtocol` runs over the
novel `fsyncSig` hybrid and omits Theorem 3's two-value relay cap and per-round message
deduplication (so neither Theorem 3's `O(n²)` communication bound nor polynomial PPT message-size
bounds under `#6043` are claimed here). Non-triviality of `dsProtocol` against adversary-scheduled
delivery is established by `eval_exec_dolevStrong_honest_complete` in `Protocol.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.DSSimState`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsSim`: straight-line dummy-adversary simulator against
  `fbc`.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.dsSim_polyBounded`: `dsSim` makes at most `2` calls per
  activation.
* `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_dolevStrong_eq_ideal`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.advantage_dolevStrong_eq_zero`: exact 0-error UC
  simulation for all `C.card ≤ t ∨ C = Finset.univ`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.emulatesDummyWithin_dolevStrong`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.realizesWithin_dolevStrong`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.realizes_dolevStrong`: unrestricted dishonest-majority
  (`t = n - 1`) call-bounded UC realization of `fbc`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC emulation and dummy-adversary
  completeness.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto.Protocols.UC

/-- Private state of `dsSim`: an internal copy of the hybrid protocol state and `fsyncSig` state. -/
structure DSSimState (n : ℕ) (M : Type) : Type where
  /-- Simulated Dolev–Strong hybrid protocol state. -/
  hybrid : DSHybridState n M := {}
  /-- Simulated `fsyncSig` state. -/
  syncSig : SyncSigState n M

/-- Unified straight-line dummy-adversary simulator for `dsProtocol n sender t M` against
`fbc n sender M`: maintains an internal copy of `(DSHybridState, SyncSigState)`, polls `fbc` on
honest sender's round-`0` step (`poll`, and `finalize` once `submitted = some m`), and on any
honest party's final round-`(t + 1)` step calls `corruptBroadcast out` (a no-op when `sender ∉ C`)
followed by `deliver i`. -/
def dsSim (n : ℕ) (sender : Fin n) (t : ℕ) (M : Type) [DecidableEq M] :
    Adversary n
      (RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
      (RoutedNetR (BroadcastOutput M) (DSFullNetR n M))
      (RoutedNetQ n (BroadcastInput M) (BroadcastBackQ n M))
      (RoutedNetR (BroadcastOutput M) (BroadcastBackR n M)) := fun _ C => {
  State := DSSimState n M
  init := pure { syncSig := { corrupt := C } }
  handle
    | .inl _ => fun st => pure (.inl none, st)
    | .inr (.inl (.stepParty i)) => fun st =>
      if i ∈ C then pure (.inr (.inl .ack), st)
      else if st.syncSig.currentRound = 0 ∧ st.hybrid.nextRound i = 0 ∧ i = sender then do
        let rPoll ← queryNet (.inr .poll)
        match rPoll with
        | .inr (.status (some m) _ _) =>
          let _ ← queryNet (.inr .finalize)
          let stH₀ : DSHybridState n M := { st.hybrid with senderInput := some m }
          let res := stepHonestParty sender t i stH₀ st.syncSig
          return (.inr (.inl .ack), { hybrid := res.1, syncSig := res.2 })
        | _ => return (.inr (.inl .ack), st)
      else if st.syncSig.currentRound = t + 1 ∧ st.hybrid.nextRound i = t + 1 then do
        let res := stepHonestParty sender t i st.hybrid st.syncSig
        let out : Option M := (res.1.decided t i).getD none
        let _ ← queryNet (.inr (.corruptBroadcast out))
        let _ ← queryNet (.inr (.deliver i))
        return (.inr (.inl .ack), { hybrid := res.1, syncSig := res.2 })
      else
        let res := stepHonestParty sender t i st.hybrid st.syncSig
        pure (.inr (.inl .ack), { hybrid := res.1, syncSig := res.2 })
    | .inr (.inr subQ) => fun st =>
      let res := st.syncSig.stepRouted sender (t + 1) C subQ
      pure (.inr (.inr res.1), { st with syncSig := res.2 }) }

end Cslib.Crypto.Protocols.UC.DolevStrong

end

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto.Protocols.UC
open Polynomial
open scoped NNReal

/-! ### Simulator call budget -/

/-- Every activation of `dsSim` makes at most `2` calls to `fbc`'s routed network port. -/
theorem dsSim_polyBounded (n : ℕ) (sender : Fin n) (t : ℕ) (M : Type) [DecidableEq M] :
    (dsSim n sender t M).PolyBounded 2 := fun κ C => by
  rw [Polynomial.eval_ofNat]
  refine ⟨OracleComp.IsCostBounded.pure _ 2, fun q st => ?_⟩
  rcases q with p | qNet | subQ
  · exact OracleComp.IsCostBounded.pure _ 2
  · cases qNet with
    | stepParty i =>
      dsimp only [dsSim, StateT.run]
      split_ifs
      · exact OracleComp.IsCostBounded.pure _ 2
      · refine OracleComp.IsCostBounded.liftBind (cost := fun _ => 1) _ _ 1 fun rPoll => ?_
        cases rPoll with
        | inl _ => exact OracleComp.IsCostBounded.pure _ 1
        | inr br =>
          cases br with
          | ack => exact OracleComp.IsCostBounded.pure _ 1
          | status sub _ _ =>
            cases sub with
            | none => exact OracleComp.IsCostBounded.pure _ 1
            | some _ =>
              exact OracleComp.IsCostBounded.liftBind (cost := fun _ => 1) _ _ 0 fun _ =>
                OracleComp.IsCostBounded.pure _ 0
      · exact OracleComp.IsCostBounded.liftBind (cost := fun _ => 1) _ _ 1 fun _ =>
          OracleComp.IsCostBounded.liftBind (cost := fun _ => 1) _ _ 0 fun _ =>
            OracleComp.IsCostBounded.pure _ 0
      · exact OracleComp.IsCostBounded.pure _ 2
  · exact OracleComp.IsCostBounded.pure _ 2

/-! ### Exact 0-error UC simulation via `KernelIntertwine` -/

private theorem runFrom_fbc_backdoor_bind {n : ℕ} {M α : Type} (sender : Fin n) (κ : ℕ)
    (C : Finset (Fin n)) (bq : BroadcastBackQ n M)
    (k : RoutedNetR (BroadcastOutput M) (BroadcastBackR n M) →
      ProbOracleComp (netSpec (RoutedNetQ n (BroadcastInput M) (BroadcastBackQ n M))
        (RoutedNetR (BroadcastOutput M) (BroadcastBackR n M))) α)
    (stF : BroadcastState n M) :
    (corruptRouter C ((fbc n sender M).toProtocol κ C)).runFrom
        (liftNet (queryNet (.inr bq) >>= k)) stF =
      (corruptRouter C ((fbc n sender M).toProtocol κ C)).runFrom
        (liftNet (k (.inr (stF.onBackdoor bq).1))) (stF.onBackdoor bq).2 := by
  refine runFrom_liftNet_bind_of_pure _ k ?_
  change (corruptRouter C ((fbc n sender M).toProtocol κ C)).runFrom
    (ProbOracleComp.query (.inr (.inr bq))) stF = _
  erw [Machine.runFrom_query, corruptRouter_handle_inr_inr]
  simp only [fbc, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure]; rfl

section Coupling

variable {n : ℕ} {M : Type} [DecidableEq M]

/-- Deterministic specialization of `Machine.eval_run_eq_of_kernel` for two closed machines
related by a state map `f : M₂.State → M₁.State` on an invariant `Inv`. -/
private theorem eval_run_eq_of_det_map {ιE α : Type} {E : ιE → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (Inv : M₂.State → Prop) (f : M₂.State → M₁.State)
    (hinit : ∃ s₂, M₂.init.eval = PMF.pure s₂ ∧ M₁.init.eval = PMF.pure (f s₂) ∧ Inv s₂)
    (hstep : ∀ q s₂, Inv s₂ →
      ∃ r s₂',
        Machine.closeEval ((M₁.handle q).run (f s₂)) = PMF.pure (r, f s₂') ∧
        Machine.closeEval ((M₂.handle q).run s₂) = PMF.pure (r, s₂') ∧
        Inv s₂')
    (program : ProbOracleComp E α) :
    (M₁.run program).eval = (M₂.run program).eval := by
  obtain ⟨s₂₀, h2, h1, hinv0⟩ := hinit
  refine Machine.eval_run_eq_of_kernel M₁ M₂ Inv (fun s => PMF.pure (f s))
    (fun q s hs => ?_) (fun q s hs y hy => ?_) ?_ ?_ program
  · obtain ⟨r, s₂', h1', h2', _⟩ := hstep q s hs
    rw [PMF.pure_bind, h1', h2', PMF.pure_bind, PMF.pure_map]
  · obtain ⟨r, s₂', _, h2', hinv'⟩ := hstep q s hs
    rw [h2', PMF.mem_support_pure_iff] at hy; rw [hy]; exact hinv'
  · rw [h1, h2, PMF.pure_bind]
  · intro s hs; rw [h2, PMF.mem_support_pure_iff] at hs; rw [hs]; exact hinv0

/-- Unconditional state map from ideal states `(stSim, stF)` to real states `(stH, stS)`:
`fbc`'s `submitted` slot always equals the real protocol's `senderInput`. -/
private def realOfIdeal (s : DSSimState n M × BroadcastState n M) :
    DSHybridState n M × SyncSigState n M :=
  ({ s.1.hybrid with senderInput := s.2.submitted }, s.1.syncSig)

/-- Coupling invariant between ideal-world states `(stSim, stF)` and `realOfIdeal (stSim, stF)`. -/
private structure IdealInv (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (s : DSSimState n M × BroadcastState n M) : Prop where
  ds : DSInv sender t C (realOfIdeal s).1 (realOfIdeal s).2
  corrupt : s.2.senderCorrupt = decide (sender ∈ C)
  corrupt_submitted : sender ∈ C → s.2.submitted = none
  honest_outcome : sender ∉ C → ∀ v, s.2.outcome = some v →
    ∃ m, s.2.submitted = some m ∧ v = some m
  honest_started : sender ∉ C → 1 ≤ s.1.hybrid.nextRound sender →
    ∃ m, s.2.submitted = some m ∧ s.2.outcome = some (some m)
  corrupt_outcome : sender ∈ C → ∀ out₀, s.2.outcome = some out₀ →
    ∃ j : Fin n, j ∉ C ∧ s.1.hybrid.decided t j = some out₀
  delivered_iff : ∀ i, i ∉ C → (i ∈ s.2.delivered ↔ (s.1.hybrid.decided t i).isSome)
  decided_eq : ∀ i, i ∉ C → ∀ out, s.1.hybrid.decided t i = some out → s.2.outcome = some out

/-- Shared single-step coupling goal between `corruptRouter C (dsProtocol ...)` and
`execMachine fbc.toProtocol dsSim`. -/
private def StepCoupled (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × BroadcastInput M) ⊕ RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
    (s : DSSimState n M × BroadcastState n M) : Prop :=
  ∃ r s',
    Machine.closeEval (((corruptRouter C (dsProtocol n sender t M κ C)).handle q).run
      (realOfIdeal s)) = PMF.pure (r, realOfIdeal s') ∧
    Machine.closeEval (((execMachine (fbc n sender M).toProtocol (dsSim n sender t M) κ C).handle
      q).run s) = PMF.pure (r, s') ∧
    IdealInv sender t C s'

/-- `stepHonestParty` commutes with overwriting `senderInput` whenever it is not `sender`'s
round-`0` step. -/
private theorem stepHonestParty_with_senderInput (sender i : Fin n) (t : ℕ) (sub : Option M)
    (stH : DSHybridState n M) (stS : SyncSigState n M)
    (hnot0 : ¬ (stS.currentRound = 0 ∧ stH.nextRound i = 0 ∧ i = sender)) :
    stepHonestParty sender t i { stH with senderInput := sub } stS =
      ({ (stepHonestParty sender t i stH stS).1 with senderInput := sub },
        (stepHonestParty sender t i stH stS).2) := by
  dsimp only [stepHonestParty, dsRoundCompute]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd ⟨h2, by omega, h3⟩ hnot0
  · rfl
  · rfl
  · rfl

private theorem closeEval_sim_pure (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (q : RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
    (s : DSSimState n M × BroadcastState n M)
    (r : RoutedNetR (BroadcastOutput M) (DSFullNetR n M)) (stSim' : DSSimState n M)
    (h : ((dsSim n sender t M κ C).handle q).run s.1 = pure (r, stSim')) :
    Machine.closeEval
      (((execMachine (fbc n sender M).toProtocol (dsSim n sender t M) κ C).handle
        (.inr q)).run s) = PMF.pure (r, (stSim', s.2)) := by
  erw [execMachine_handle_inr, h, liftNet, Machine.liftRightProgram_pure, Machine.runFrom_pure,
    map_pure, Machine.closeEval_pure]; rfl

private theorem closeEval_sim_backdoor2 (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (q : RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M)) (bq₁ bq₂ : BroadcastBackQ n M)
    (s : DSSimState n M × BroadcastState n M)
    (r : RoutedNetR (BroadcastOutput M) (DSFullNetR n M)) (stSim' : DSSimState n M)
    (h : ((dsSim n sender t M κ C).handle q).run s.1 =
      (queryNet (.inr bq₁) >>= fun _ => queryNet (.inr bq₂) >>= fun _ => pure (r, stSim'))) :
    Machine.closeEval
      (((execMachine (fbc n sender M).toProtocol (dsSim n sender t M) κ C).handle
        (.inr q)).run s) =
      PMF.pure (r, (stSim', ((s.2.onBackdoor bq₁).2.onBackdoor bq₂).2)) := by
  erw [execMachine_handle_inr, h, runFrom_fbc_backdoor_bind sender κ C bq₁,
    runFrom_fbc_backdoor_bind sender κ C bq₂, liftNet, Machine.liftRightProgram_pure,
    Machine.runFrom_pure, map_pure, Machine.closeEval_pure]; rfl

private theorem closeEval_ideal_party (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n)) {i : Fin n}
    (hi : i ∉ C) (x : BroadcastInput M) (s : DSSimState n M × BroadcastState n M) :
    Machine.closeEval
      (((execMachine (fbc n sender M).toProtocol (dsSim n sender t M) κ C).handle
        (.inl (i, x))).run s) =
      PMF.pure ((s.2.onInput sender i x).1, (s.1, (s.2.onInput sender i x).2)) := by
  erw [execMachine_handle_inl_of_notMem _ _ _ _ hi]
  simp only [fbc, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
    map_pure, Machine.closeEval_pure]; rfl

private theorem ideal_step_party_broadcast (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    {i : Fin n} (hi : i ∉ C) (m : M) (s : DSSimState n M × BroadcastState n M)
    (hs : IdealInv sender t C s) : StepCoupled sender t κ C (.inl (i, .broadcast m)) s := by
  have hrealEq : realOfIdeal (s.1, (s.2.onInput sender i (.broadcast m)).2) =
      ((realOfIdeal s).1.recordSenderInput sender i m, (realOfIdeal s).2) := by
    dsimp only [realOfIdeal, DSHybridState.recordSenderInput, BroadcastState.onInput]
    by_cases his : i = sender
    · subst his
      cases hsub : s.2.submitted with
      | none =>
        have hout : s.2.outcome = none := by
          cases ho : s.2.outcome with
          | none => rfl
          | some v => obtain ⟨_, hm, _⟩ := hs.honest_outcome hi v ho; rw [hsub] at hm; cases hm
        simp [hout]
      | some _ => simp [hsub]
    · simp [his]
  refine ⟨none, (s.1, (s.2.onInput sender i (.broadcast m)).2), ?_, ?_, ?_⟩
  · rw [hrealEq]; erw [closeEval_real_party sender t κ C i (.broadcast m)]; simp [hi]; rfl
  · rw [closeEval_ideal_party sender t κ C hi]
    dsimp only [BroadcastState.onInput]; split_ifs <;> rfl
  · have hsubEq : ∀ h : sender ∈ C, (s.2.onInput sender i (.broadcast m)).2 = s.2 := fun hc => by
      have hne : i ≠ sender := fun h => hi (h ▸ hc)
      simp [BroadcastState.onInput, hne]
    refine { hs with
      ds := by rw [hrealEq]; exact hs.ds.recordSenderInput m
      corrupt := by dsimp only [BroadcastState.onInput]; split_ifs <;> exact hs.corrupt
      corrupt_submitted := fun hc => by rw [hsubEq hc]; exact hs.corrupt_submitted hc
      honest_outcome := fun h1 v h2 => by
        dsimp only [BroadcastState.onInput] at h2 ⊢
        split_ifs at h2 ⊢ with hc
        · dsimp only at h2; rw [Option.isNone_iff_eq_none.mp hc.2.2] at h2; cases h2
        · exact hs.honest_outcome h1 v h2
      honest_started := fun h1 h2 => by
        obtain ⟨m', hm', ho'⟩ := hs.honest_started h1 h2
        dsimp only [BroadcastState.onInput]
        split_ifs with hc
        · rw [Option.isNone_iff_eq_none.mp hc.2.1] at hm'; cases hm'
        · exact ⟨m', hm', ho'⟩
      corrupt_outcome := fun hc out₀ ho => by
        rw [hsubEq hc] at ho; exact hs.corrupt_outcome hc out₀ ho
      delivered_iff := fun p hp => by
        dsimp only [BroadcastState.onInput]; split_ifs <;> exact hs.delivered_iff p hp
      decided_eq := fun p hp out h2 => by
        dsimp only [BroadcastState.onInput]; split_ifs <;> exact hs.decided_eq p hp out h2 }

private theorem ideal_step_party_poll (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n)) {i : Fin n}
    (hi : i ∉ C) (s : DSSimState n M × BroadcastState n M) (hs : IdealInv sender t C s) :
    StepCoupled sender t κ C (.inl (i, .poll)) s := by
  have houtEq :
      ((realOfIdeal s).1.decided t i).map .delivered = (s.2.onInput sender i .poll).1 := by
    dsimp only [realOfIdeal, DSHybridState.decided, BroadcastState.onInput]
    cases hd : s.1.hybrid.decided t i with
    | none =>
      have hnot : i ∉ s.2.delivered := fun hm => by
        have := (hs.delivered_iff i hi).mp hm; rw [hd] at this; cases this
      simpa [DSHybridState.decided, hnot] using hd
    | some out =>
      have hmem : i ∈ s.2.delivered := (hs.delivered_iff i hi).mpr (by rw [hd]; rfl)
      have hd' : (if s.1.hybrid.nextRound i = t + 2 then
          some (decideSingleton (s.1.hybrid.extracted i)) else none) = some out := hd
      simp only [hmem, ↓reduceIte, hs.decided_eq i hi out hd, Option.map_some, hd']
  refine ⟨(s.2.onInput sender i .poll).1, s, ?_, ?_, hs⟩
  · rw [← houtEq]; erw [closeEval_real_party sender t κ C i .poll]; simp [hi]; rfl
  · rw [closeEval_ideal_party sender t κ C hi]
    dsimp only [BroadcastState.onInput]; split_ifs <;> rfl

private theorem ideal_step_party (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n)) {i : Fin n}
    (hi : i ∉ C) (x : BroadcastInput M) (s : DSSimState n M × BroadcastState n M)
    (hs : IdealInv sender t C s) : StepCoupled sender t κ C (.inl (i, x)) s :=
  match x with
  | .broadcast m => ideal_step_party_broadcast sender t κ C hi m s hs
  | .poll => ideal_step_party_poll sender t κ C hi s hs

private theorem ideal_step_sender_round0_some (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (hsC : sender ∉ C) (s : DSSimState n M × BroadcastState n M) (hs : IdealInv sender t C s)
    (hr0 : s.1.syncSig.currentRound = 0) (hnr : s.1.hybrid.nextRound sender = 0)
    {m : M} (hsub : s.2.submitted = some m) :
    StepCoupled sender t κ C (.inr (.inr (.inl (.stepParty sender)))) s := by
  set stH₀ : DSHybridState n M := { s.1.hybrid with senderInput := some m }
  set res := stepHonestParty sender t sender stH₀ s.1.syncSig
  have hreal0 : realOfIdeal s = (stH₀, s.1.syncSig) := by simp [realOfIdeal, stH₀, hsub]
  have hds' : DSInv sender t C res.1 res.2 := (hreal0 ▸ hs.ds).stepHonestParty hsC
  have hcorF : s.2.senderCorrupt = false := by rw [hs.corrupt]; simp [hsC]
  set stF' : BroadcastState n M := (s.2.onBackdoor .finalize).2
  have hstF' : stF'.submitted = some m ∧ stF'.delivered = s.2.delivered ∧
      stF'.senderCorrupt = s.2.senderCorrupt ∧ stF'.outcome = some (some m) := by
    dsimp only [stF', BroadcastState.onBackdoor]; rw [hsub]
    cases ho : s.2.outcome with
    | none => simp [hcorF]
    | some v =>
      obtain ⟨m', hm', rfl⟩ := hs.honest_outcome hsC v ho
      have := Option.some.inj (hm'.symm.trans hsub); subst this
      simp [hcorF, ho, hsub]
  have hresProps :
      res.1.senderInput = some m ∧ ∀ p, res.1.decided t p = s.1.hybrid.decided t p := by
    refine ⟨by dsimp only [res, stepHonestParty, dsRoundCompute, stH₀]; simp [hr0, hnr],
      fun p => ?_⟩
    dsimp only [res, stepHonestParty, dsRoundCompute, stH₀, DSHybridState.decided]
    simp only [hr0, hnr, ne_eq, not_true_eq_false, Nat.not_lt_zero, or_self, ↓reduceIte]
    rcases eq_or_ne p sender with rfl | hps <;> [simp [hnr]; simp [hps]]
  have hreal' : realOfIdeal ({ hybrid := res.1, syncSig := res.2 }, stF') = res := by
    dsimp only [realOfIdeal]; rw [hstF'.1, ← hresProps.1]
  refine ⟨.inr (.inl .ack), ({ hybrid := res.1, syncSig := res.2 }, stF'), ?_, ?_, ?_⟩
  · rw [hreal0, hreal']; erw [closeEval_real_stepParty sender t κ C sender]; simp [hsC]; rfl
  · erw [execMachine_handle_inr]; dsimp only [dsSim, StateT.run]
    simp only [hsC, hr0, hnr, ↓reduceIte, and_self]
    erw [runFrom_fbc_backdoor_bind sender κ C .poll]
    simp only [BroadcastState.onBackdoor, hsub]
    erw [runFrom_fbc_backdoor_bind sender κ C .finalize, liftNet, Machine.liftRightProgram_pure,
      Machine.runFrom_pure, map_pure, Machine.closeEval_pure]; rfl
  · refine {
      ds := by rw [hreal']; exact hds'
      corrupt := hstF'.2.2.1.trans hs.corrupt
      corrupt_submitted := fun hc => absurd hc hsC
      honest_outcome := fun _ v hv => ⟨m, hstF'.1, Option.some.inj (hv.symm.trans hstF'.2.2.2)⟩
      honest_started := fun _ _ => ⟨m, hstF'.1, hstF'.2.2.2⟩
      corrupt_outcome := fun hc => absurd hc hsC
      delivered_iff := fun p hp => by rw [hstF'.2.1, hresProps.2 p]; exact hs.delivered_iff p hp
      decided_eq := fun p hp out hdec => by
        rw [hresProps.2 p] at hdec
        obtain ⟨m', hm', rfl⟩ := hs.honest_outcome hsC out (hs.decided_eq p hp out hdec)
        rw [hstF'.2.2.2, Option.some.inj (hm'.symm.trans hsub)] }

private theorem ideal_step_sender_round0 (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (hsC : sender ∉ C) (s : DSSimState n M × BroadcastState n M) (hs : IdealInv sender t C s)
    (hr0 : s.1.syncSig.currentRound = 0) (hnr : s.1.hybrid.nextRound sender = 0) :
    StepCoupled sender t κ C (.inr (.inr (.inl (.stepParty sender)))) s := by
  cases hsub : s.2.submitted with
  | none =>
    have hnoop : stepHonestParty sender t sender (realOfIdeal s).1 (realOfIdeal s).2 =
        realOfIdeal s := by
      unfold stepHonestParty dsRoundCompute
      simp only [realOfIdeal, hr0, hnr, hsub, ne_eq, not_true_eq_false, Nat.not_lt_zero, or_self,
        ↓reduceIte]
    refine ⟨.inr (.inl .ack), s, ?_, ?_, hs⟩
    · erw [closeEval_real_stepParty sender t κ C sender, hnoop]; simp [hsC]; rfl
    · erw [execMachine_handle_inr]; dsimp only [dsSim, StateT.run]
      simp only [hsC, hr0, hnr, ↓reduceIte, and_self]
      erw [runFrom_fbc_backdoor_bind sender κ C .poll]
      simp only [BroadcastState.onBackdoor, hsub]
      erw [liftNet, Machine.liftRightProgram_pure, Machine.runFrom_pure, map_pure,
        Machine.closeEval_pure]; rfl
  | some m => exact ideal_step_sender_round0_some sender t κ C hsC s hs hr0 hnr hsub

private theorem final_corruptBroadcast_outcome {sender i : Fin n} {t : ℕ} {C : Finset (Fin n)}
    (hCcard : C.card ≤ t) (hi : i ∉ C) {s : DSSimState n M × BroadcastState n M}
    (hs : IdealInv sender t C s) (hr : s.1.syncSig.currentRound = t + 1)
    (hnr : s.1.hybrid.nextRound i = t + 1) {out : Option M}
    (hds' : DSInv sender t C ({ (stepHonestParty sender t i s.1.hybrid s.1.syncSig).1 with
      senderInput := s.2.submitted }) (stepHonestParty sender t i s.1.hybrid s.1.syncSig).2)
    (hout : (stepHonestParty sender t i s.1.hybrid s.1.syncSig).1.decided t i = some out)
    (hother : ∀ p, p ≠ i →
      (stepHonestParty sender t i s.1.hybrid s.1.syncSig).1.decided t p = s.1.hybrid.decided t p) :
    (s.2.onBackdoor (.corruptBroadcast out)).2.outcome = some out := by
  by_cases hsC : sender ∈ C
  · have hcorT : s.2.senderCorrupt = true := by rw [hs.corrupt]; simp [hsC]
    dsimp only [BroadcastState.onBackdoor]
    cases ho : s.2.outcome with
    | none => simp [hcorT]
    | some out₀ =>
      simp only [hcorT, ho, Option.isNone_some, Bool.false_eq_true, and_false, ↓reduceIte]
      obtain ⟨j, hjC, hjDec⟩ := hs.corrupt_outcome hsC out₀ ho
      have hji : j ≠ i := fun heq => by
        subst heq; dsimp only [DSHybridState.decided] at hjDec; simp [hnr] at hjDec
      rw [hds'.agreement hCcard hi hjC hout ((hother j hji).trans hjDec)]
  · have hcorF : s.2.senderCorrupt = false := by rw [hs.corrupt]; simp [hsC]
    have hnoop : (s.2.onBackdoor (.corruptBroadcast out)).2 = s.2 := by
      dsimp only [BroadcastState.onBackdoor]; simp [hcorF]
    rw [hnoop]
    obtain ⟨m, hm, houtEq⟩ := hds'.validity_exists hsC hi hout
    obtain ⟨m', hm', ho'⟩ := hs.honest_started hsC (by
      have hge := (hs.ds.party sender hsC).nextRound_ge
      dsimp only [realOfIdeal] at hge; omega)
    rw [ho', houtEq, Option.some.inj (hm'.symm.trans hm)]

/-- Unified step equivalence on honest-party finalization at round `t + 1` (covers both
`sender ∈ C` via `DSInv.agreement` and `sender ∉ C` via `DSInv.validity_exists`). -/
private theorem ideal_step_final (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (hC : C.card ≤ t ∨ C = Finset.univ) {i : Fin n} (hi : i ∉ C)
    (s : DSSimState n M × BroadcastState n M) (hs : IdealInv sender t C s)
    (hr : s.1.syncSig.currentRound = t + 1) (hnr : s.1.hybrid.nextRound i = t + 1) :
    StepCoupled sender t κ C (.inr (.inr (.inl (.stepParty i)))) s := by
  have hCcard : C.card ≤ t := hC.resolve_right fun hu => hi (hu ▸ Finset.mem_univ i)
  set res := stepHonestParty sender t i s.1.hybrid s.1.syncSig
  have hcomm : stepHonestParty sender t i (realOfIdeal s).1 (realOfIdeal s).2 =
      ({ res.1 with senderInput := s.2.submitted }, res.2) :=
    stepHonestParty_with_senderInput sender i t s.2.submitted s.1.hybrid s.1.syncSig (by omega)
  have hds' : DSInv sender t C ({ res.1 with senderInput := s.2.submitted }) res.2 := by
    have := hs.ds.stepHonestParty hi; rwa [hcomm] at this
  have hresEq : res.1.nextRound i = t + 2 ∧
      ∀ p, p ≠ i → res.1.decided t p = s.1.hybrid.decided t p := by
    dsimp only [res, stepHonestParty, dsRoundCompute]
    simp only [hr, hnr, ne_eq, not_true_eq_false, Nat.lt_irrefl, or_self, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte]
    exact ⟨Function.update_self .., fun p hp => by simp [DSHybridState.decided, hp]⟩
  let out : Option M := decideSingleton (res.1.extracted i)
  have hout : res.1.decided t i = some out := by simp [DSHybridState.decided, hresEq.1, out]
  set stF₁ := (s.2.onBackdoor (.corruptBroadcast out)).2
  set stF₂ := (stF₁.onBackdoor (.deliver i)).2
  have hstF₁_meta : stF₁.submitted = s.2.submitted ∧ stF₁.delivered = s.2.delivered ∧
      stF₁.senderCorrupt = s.2.senderCorrupt := by
    dsimp only [stF₁, BroadcastState.onBackdoor]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  have houtF₁ : stF₁.outcome = some out :=
    final_corruptBroadcast_outcome hCcard hi hs hr hnr hds' hout hresEq.2
  have hstF₂ : stF₂ = { stF₁ with delivered := insert i stF₁.delivered } := by
    dsimp only [stF₂, BroadcastState.onBackdoor]; simp [houtF₁]
  have hreal' : realOfIdeal ({ hybrid := res.1, syncSig := res.2 }, stF₂) =
      ({ res.1 with senderInput := s.2.submitted }, res.2) := by
    dsimp only [realOfIdeal]; rw [hstF₂]; dsimp only; rw [hstF₁_meta.1]
  refine ⟨.inr (.inl .ack), ({ hybrid := res.1, syncSig := res.2 }, stF₂), ?_, ?_, ?_⟩
  · erw [closeEval_real_stepParty sender t κ C i, hcomm, hreal']; simp [hi]; rfl
  · refine closeEval_sim_backdoor2 sender t κ C (.inr (.inl (.stepParty i)))
      (.corruptBroadcast out) (.deliver i) s (.inr (.inl .ack))
      { hybrid := res.1, syncSig := res.2 } ?_
    dsimp only [dsSim, StateT.run]
    simp only [hi, hr, hnr, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte,
      and_self]
    rw [show ((stepHonestParty sender t i s.1.hybrid s.1.syncSig).1.decided t i).getD none = out by
      rw [hout]; rfl]
  · have hsub₂ : stF₂.submitted = s.2.submitted := by rw [hstF₂]; exact hstF₁_meta.1
    refine {
      ds := by rw [hreal']; exact hds'
      corrupt := by rw [hstF₂]; exact hstF₁_meta.2.2.trans hs.corrupt
      corrupt_submitted := fun hc => hsub₂.trans (hs.corrupt_submitted hc)
      honest_outcome := fun hsC v hv => by
        rw [hstF₂] at hv
        obtain ⟨m, hm, houtEq⟩ := hds'.validity_exists hsC hi hout
        exact ⟨m, hsub₂.trans hm, (Option.some.inj (hv.symm.trans houtF₁)).trans houtEq⟩
      honest_started := fun hsC _ => by
        obtain ⟨m, hm, houtEq⟩ := hds'.validity_exists hsC hi hout
        exact ⟨m, hsub₂.trans hm, by rw [hstF₂]; dsimp only; rw [houtF₁, houtEq]⟩
      corrupt_outcome := fun _ out' ho' => by
        rw [hstF₂] at ho'; rw [← Option.some.inj (houtF₁.symm.trans ho')]; exact ⟨i, hi, hout⟩
      delivered_iff := fun p hp => by
        rw [hstF₂]; dsimp only; rw [hstF₁_meta.2.1]
        rcases eq_or_ne p i with rfl | hpi <;>
          [simp [hout]; (rw [hresEq.2 p hpi]; simp [hpi, hs.delivered_iff p hp])]
      decided_eq := fun p hp out' hdec' => by
        rw [hstF₂]; dsimp only; rw [houtF₁]
        rcases eq_or_ne p i with rfl | hpi <;>
          [exact congrArg some (Option.some.inj (hout.symm.trans hdec'));
            rw [hds'.agreement hCcard hi hp hout hdec']] }

private theorem ideal_step_other (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n)) {i : Fin n}
    (hi : i ∉ C) (s : DSSimState n M × BroadcastState n M) (hs : IdealInv sender t C s)
    (hnot0 : ¬ (s.1.syncSig.currentRound = 0 ∧ s.1.hybrid.nextRound i = 0 ∧ i = sender))
    (hnotF : ¬ (s.1.syncSig.currentRound = t + 1 ∧ s.1.hybrid.nextRound i = t + 1)) :
    StepCoupled sender t κ C (.inr (.inr (.inl (.stepParty i)))) s := by
  set res := stepHonestParty sender t i s.1.hybrid s.1.syncSig
  have hcomm : stepHonestParty sender t i (realOfIdeal s).1 (realOfIdeal s).2 =
      realOfIdeal ({ hybrid := res.1, syncSig := res.2 }, s.2) :=
    stepHonestParty_with_senderInput sender i t s.2.submitted s.1.hybrid s.1.syncSig hnot0
  have hkeep : (∀ p, res.1.decided t p = s.1.hybrid.decided t p) ∧
      (1 ≤ res.1.nextRound sender → 1 ≤ s.1.hybrid.nextRound sender) := by
    have hle := hs.ds.round_le
    dsimp only [res, stepHonestParty, dsRoundCompute, DSHybridState.decided]
    split_ifs with h1 h2 h3 h4
    · exact ⟨fun _ => rfl, id⟩
    · exact absurd ⟨h2, by omega, h3⟩ hnot0
    · refine ⟨fun p => ?_, fun h => by simpa [Ne.symm h3] using h⟩
      rcases eq_or_ne p i with rfl | hpi
      · simp [show s.1.hybrid.nextRound p ≠ t + 2 by omega]
      · simp [hpi]
    · refine ⟨fun p => ?_, fun h => ?_⟩
      · rcases eq_or_ne p i with rfl | hpi
        · simp [show s.1.syncSig.currentRound ≠ t + 1 by omega,
            show s.1.hybrid.nextRound p ≠ t + 2 by omega]
        · simp [hpi]
      · rcases eq_or_ne sender i with rfl | hsi
        · omega
        · simpa [hsi] using h
    · exact absurd ⟨by omega, by omega⟩ hnotF
  refine ⟨.inr (.inl .ack), ({ hybrid := res.1, syncSig := res.2 }, s.2), ?_, ?_, ?_⟩
  · erw [closeEval_real_stepParty sender t κ C i, hcomm]; simp [hi]; rfl
  · refine closeEval_sim_pure sender t κ C (.inr (.inl (.stepParty i))) s _ _ ?_
    dsimp only [dsSim, StateT.run]; simp only [hi, hnot0, hnotF, ↓reduceIte]; rfl
  · refine { hs with
      ds := by rw [← hcomm]; exact hs.ds.stepHonestParty hi
      honest_started := fun h1 h2 => hs.honest_started h1 (hkeep.2 h2)
      corrupt_outcome := fun h1 out₀ h2 => by
        obtain ⟨j, hjC, hj⟩ := hs.corrupt_outcome h1 out₀ h2
        exact ⟨j, hjC, (hkeep.1 j).trans hj⟩
      delivered_iff := fun p hp => by rw [hkeep.1 p]; exact hs.delivered_iff p hp
      decided_eq := fun p hp out h2 => hs.decided_eq p hp out ((hkeep.1 p).symm.trans h2) }

private theorem ideal_step_syncSig (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
    (s : DSSimState n M × BroadcastState n M) (hs : IdealInv sender t C s) :
    StepCoupled sender t κ C (.inr (.inr (.inr subQ))) s := by
  set res := s.1.syncSig.stepRouted sender (t + 1) C subQ
  refine ⟨.inr (.inr res.1), ({ s.1 with syncSig := res.2 }, s.2),
    closeEval_real_syncSig sender t κ C subQ (realOfIdeal s).1 s.1.syncSig,
    closeEval_sim_pure sender t κ C (.inr (.inr subQ)) s _ _ rfl,
    { hs with ds := hs.ds.stepRouted subQ }⟩

/-- Exact 0-error UC simulation of `dsProtocol n sender t M` (the uncapped `fsyncSig`-hybrid UC
adaptation after `[DolevStrong1983]` §4, Theorem 3, pp. 662–663; `#8377`, call-bounded model
`#6043`): for every static corruption set `C : Finset (Fin n)` with `C.card ≤ t ∨ C = Finset.univ`,
every environment `Z`, security parameter `κ`, and auxiliary input `z`, running
`dsProtocol n sender t M` with `dummyAdversary` has the exact same output distribution as running
`fbc n sender M` with `dsSim n sender t M`. -/
theorem eval_exec_dolevStrong_eq_ideal (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (BroadcastInput M) (BroadcastOutput M)
      (RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
      (RoutedNetR (BroadcastOutput M) (DSFullNetR n M)))
    (κ : ℕ) (z : List Bool) :
    (exec (dsProtocol n sender t M) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (fbc n sender M).toProtocol (dsSim n sender t M) C Z κ z).eval := by
  rw [exec_dummyAdversary]
  refine eval_run_eq_of_det_map (corruptRouter C (dsProtocol n sender t M κ C))
    (execMachine (fbc n sender M).toProtocol (dsSim n sender t M) κ C)
    (IdealInv sender t C) realOfIdeal ?_ ?_ (Z κ z)
  · refine ⟨({ syncSig := { corrupt := C } }, { senderCorrupt := decide (sender ∈ C) }),
      ?_, ?_, ?_⟩
    · simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, dsSim, fbc,
        corruptRouter, IdealFunctionality.toProtocol, pure_bind, ProbComp.eval_pure]
    · simp only [corruptRouter, dsProtocol, compose, Machine.comp, hybridWrap, dsHybrid, fsyncSig,
        IdealFunctionality.toProtocol, pure_bind, ProbComp.eval_pure, realOfIdeal]
    · refine {
        ds := DSInv.init sender t C
        corrupt := rfl
        corrupt_submitted := fun _ => rfl
        honest_outcome := fun _ _ h => by cases h
        honest_started := fun _ h => by dsimp only at h; omega
        corrupt_outcome := fun _ _ h => by cases h
        delivered_iff := fun _ _ => by simp [DSHybridState.decided]
        decided_eq := fun _ _ _ h => by simp [DSHybridState.decided] at h }
  · intro q s hs
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | qNet | subQ
    · by_cases hi : i ∈ C
      · refine ⟨none, s, ?_, ?_, hs⟩
        · erw [closeEval_real_party sender t κ C i x]; simp [hi]; rfl
        · erw [execMachine_handle_inl_of_mem _ _ _ _ hi]; exact Machine.closeEval_pure _
      · exact ideal_step_party sender t κ C hi x s hs
    · exact ⟨.inl none, s, closeEval_real_routed_party sender t κ C i x _ _,
        closeEval_sim_pure sender t κ C (.inl (i, x)) s _ _ rfl, hs⟩
    · cases qNet with
      | stepParty i =>
        by_cases hi : i ∈ C
        · refine ⟨.inr (.inl .ack), s, ?_,
            closeEval_sim_pure sender t κ C (.inr (.inl (.stepParty i))) s _ _ ?_, hs⟩
          · erw [closeEval_real_stepParty sender t κ C i]; simp [hi]; rfl
          · dsimp only [dsSim, StateT.run]; simp only [hi, ↓reduceIte]
        · by_cases h0 : s.1.syncSig.currentRound = 0 ∧ s.1.hybrid.nextRound i = 0 ∧ i = sender
          · obtain ⟨hr0, hnr, his⟩ := h0; subst his
            exact ideal_step_sender_round0 i t κ C hi s hs hr0 hnr
          · by_cases hF : s.1.syncSig.currentRound = t + 1 ∧ s.1.hybrid.nextRound i = t + 1
            · exact ideal_step_final sender t κ C hC hi s hs hF.1 hF.2
            · exact ideal_step_other sender t κ C hi s hs h0 hF
    · exact ideal_step_syncSig sender t κ C subQ s hs

/-- Zero distinguishing advantage for every `C.card ≤ t ∨ C = Finset.univ`. -/
theorem advantage_dolevStrong_eq_zero (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (BroadcastInput M) (BroadcastOutput M)
      (RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
      (RoutedNetR (BroadcastOutput M) (DSFullNetR n M)))
    (κ : ℕ) (z : List Bool) :
    advantage (dsProtocol n sender t M) (fbc n sender M).toProtocol
      (dummyAdversary n _ _) (dsSim n sender t M) C Z κ z = 0 := by
  rw [advantage, eval_exec_dolevStrong_eq_ideal sender t C hC Z κ z, Game.advantage_self]

private theorem card_le_pred_or_eq_univ (C : Finset (Fin n)) :
    C.card ≤ n - 1 ∨ C = Finset.univ := by
  by_cases hu : C = Finset.univ
  · exact Or.inr hu
  · left
    have hlt : C.card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C, hu⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hlt; omega

/-- Unrestricted dishonest-majority dummy-adversary emulation (`t = n - 1`) for the uncapped
`fsyncSig`-hybrid UC adaptation after `[DolevStrong1983]` §4, Theorem 3 (`#8377`, `#6043`):
`dsProtocol n sender (n - 1) M` UC-emulates `fbc n sender M` against `dummyAdversary` with
simulator call budget `2` and error `0`, for every static corruption set `C : Finset (Fin n)`. -/
theorem emulatesDummyWithin_dolevStrong (sender : Fin n) :
    EmulatesDummyWithin (dsProtocol n sender (n - 1) M) (fbc n sender M).toProtocol 2
      (fun _ _ => 0) :=
  ⟨dsSim n sender (n - 1) M, dsSim_polyBounded n sender (n - 1) M, fun C Z _ _ κ z =>
    le_of_eq (advantage_dolevStrong_eq_zero sender (n - 1) C (card_le_pred_or_eq_univ C) Z κ z)⟩

/-- Concrete unrestricted dishonest-majority UC realization (`t = n - 1`; `#8377`, `#6043`):
`dsProtocol n sender (n - 1) M` concretely UC-realizes `fbc n sender M` with simulator overhead
`compSimPoly 2` and error `0`. -/
theorem realizesWithin_dolevStrong (sender : Fin n) :
    RealizesWithin (dsProtocol n sender (n - 1) M) (fbc n sender M) (compSimPoly 2)
      (fun _ _ _ => 0) :=
  (emulatesDummyWithin_dolevStrong sender).emulatesWithin

/-- Unrestricted dishonest-majority call-bounded UC realization (`t = n - 1`) of `fbc n sender M`
by the uncapped `fsyncSig`-hybrid UC adaptation `dsProtocol n sender (n - 1) M` (after
`[DolevStrong1983]` §4, Theorem 3, pp. 662–663; `#8377`, omitting Theorem 3's two-value relay cap
and `O(n²)` communication bound): holds across all static corruption sets `C : Finset (Fin n)`
(tolerating up to `n - 1` Byzantine corruptions) in this library's call-bounded, statistical,
static-corruption UC model (`#6043`, `Emulation.lean`). -/
theorem realizes_dolevStrong (sender : Fin n) :
    Realizes (dsProtocol n sender (n - 1) M) (fbc n sender M) :=
  (realizesWithin_dolevStrong sender).emulates fun _ _ => negligible_zero

end Coupling

end Cslib.Crypto.Protocols.UC.DolevStrong
