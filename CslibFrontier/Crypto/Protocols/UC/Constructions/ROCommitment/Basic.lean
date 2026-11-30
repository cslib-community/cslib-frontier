/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

/-!
# Random-Oracle UC Commitment: Protocol, Simulator, and Shared Infrastructure

This module defines the two-party random-oracle bit-commitment protocol `roCommitProtocol` in
the local $\mathcal{F}_{\mathrm{ro}}$-hybrid model, its unified dummy-adversary simulator
`roCommitSim` covering all four static corruption sets `C ⊆ Fin 2`, polynomial call-budget bounds,
concrete distinguishing error bounds, shared execution-to-`runWith` evaluation lemmas, and the
exact-equivalence proof for `C = {0, 1}` (`eval_exec_roCommit_corruptBoth`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.ROCommitQuery`, `Cslib.Crypto.Protocols.UC.ROReceiverState`,
  `Cslib.Crypto.Protocols.UC.ROCommitNetQ`, `Cslib.Crypto.Protocols.UC.ROCommitNetR`,
  `Cslib.Crypto.Protocols.UC.ROCommitFullNetQ`, `Cslib.Crypto.Protocols.UC.ROCommitFullNetR`.
* `Cslib.Crypto.Protocols.UC.roCommitHybrid`, `Cslib.Crypto.Protocols.UC.roCommitProtocol`:
  the `F_ro`-hybrid commitment protocol and its composition with `froDyadic`.
* `Cslib.Crypto.Protocols.UC.ROCommitSim`, `Cslib.Crypto.Protocols.UC.ROCommitSimRec`,
  `Cslib.Crypto.Protocols.UC.ROCommitSimState`, `Cslib.Crypto.Protocols.UC.findPreimageBit`,
  `Cslib.Crypto.Protocols.UC.simROEval`, `Cslib.Crypto.Protocols.UC.roCommitSim`.
* `Cslib.Crypto.Protocols.UC.roCommitDummyError`, `Cslib.Crypto.Protocols.UC.roCommitError`.

## Main results

* `Cslib.Crypto.Protocols.UC.roCommitHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.roCommitProtocol_polyBounded`,
  `Cslib.Crypto.Protocols.UC.roCommitSim_polyBounded`: constant polynomial call budgets.
* `Cslib.Crypto.Protocols.UC.roCommitError_mono`: monotonicity of `roCommitError`.
* `Cslib.Crypto.Protocols.UC.closeEval_real_inl_pure`,
  `Cslib.Crypto.Protocols.UC.closeEval_real_inl_commit`,
  `Cslib.Crypto.Protocols.UC.closeEval_real_deliverOpen_query`,
  `Cslib.Crypto.Protocols.UC.closeEval_ideal_inl`,
  `Cslib.Crypto.Protocols.UC.closeEval_fcom_queryNet_inr`: single-step evaluation laws of the
  real and of the ideal execution, shared by the proofs for the corruption sets.
* `Cslib.Crypto.Protocols.UC.eval_exec_roCommit_corruptBoth`: exact equivalence for `C = {0, 1}`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Probability
open scoped ENNReal NNReal

/-! ### Protocol types and hybrid commitment construction -/

/-- Random oracle query `(b, r)` committing to bit `b` with salt `r`. -/
abbrev ROCommitQuery : Type := Bool × ℕ

/-- Local state of honest receiver `1` in `roCommitHybrid`.
Unlike `PlainCommitmentScheme`'s `ReceiverState.finished none`, an invalid opening leaves the
receiver in `.committed h` so it continues reporting `some .receipt`, matching `fcom`. -/
inductive ROReceiverState : Type
  | waiting
  | committed (h : ℕ)
  | opened (b : Bool)
  deriving DecidableEq, Repr

/-- Network queries of `roCommitHybrid` (reusing `PlainNetQ`). -/
abbrev ROCommitNetQ : Type := PlainNetQ ℕ ROCommitQuery

/-- Network replies of `roCommitHybrid` (reusing `PlainNetR`). -/
abbrev ROCommitNetR : Type := PlainNetR ℕ ROCommitQuery

/-- Full network queries of `roCommitProtocol` (`roCommitHybrid` composed with `froDyadic`). -/
abbrev ROCommitFullNetQ : Type :=
  ROCommitNetQ ⊕ RoutedNetQ 2 ROCommitQuery ROCommitQuery

/-- Full network replies of `roCommitProtocol` (`roCommitHybrid` composed with `froDyadic`). -/
abbrev ROCommitFullNetR : Type :=
  ROCommitNetR ⊕ RoutedNetR ℕ ℕ

/-- Environment oracle signature for executing `roCommitProtocol` with `dummyAdversary`. -/
abbrev ROExecSpec :
    (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ → Type :=
  execSpec 2 CommitmentInput CommitmentOutput
    (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (RoutedNetR CommitmentOutput ROCommitFullNetR)

/-- Two-party commitment hybrid protocol in the `F_ro`-hybrid model. Committer `0` samples a
`saltBits κ`-bit salt `r` and queries `F_ro` at `(b, r)`; receiver `1` verifies delivered openings
against `F_ro`. When `0 ∉ C`, delivery models an authenticated channel from `0` to `1`. -/
def roCommitHybrid (saltBits : ℕ → ℕ) :
    HybridProtocol 2 CommitmentInput CommitmentOutput ROCommitNetQ ROCommitNetR ROCommitQuery ℕ :=
  fun κ C => {
    State := CommitterState ℕ ROCommitQuery × ROReceiverState
    init := pure (.idle, .waiting)
    handle q s :=
      match q with
      | .inl (i, x) =>
          if i = 0 then
            if (0 : Fin 2) ∈ C then pure (none, s)
            else match x, s.1 with
              | .commit b, .idle => do
                  let r ← ProbOracleComp.sample (dyadicSample saltBits κ)
                  match ← ProbOracleComp.query (spec := partySpec 2 ROCommitQuery ℕ)
                      (0, (b, r)) with
                  | some h => return (none, (.committed h (b, r), s.2))
                  | none => return (none, (.idle, s.2))
              | .openCom, .committed h o => pure (none, (.opened h o, s.2))
              | _, _ => pure (none, s)
          else
            if (1 : Fin 2) ∈ C then pure (none, s)
            else match x, s.2 with
              | .query, .committed _ => pure (some .receipt, s)
              | .query, .opened b => pure (some (.opened b), s)
              | _, _ => pure (none, s)
      | .inr .readCommit =>
          match s.1 with
          | .idle => pure (.commitMsg none, s)
          | .committed h _ | .opened h _ => pure (.commitMsg (some h), s)
      | .inr .readOpen =>
          match s.1 with
          | .opened _ o => pure (.openMsg (some o), s)
          | _ => pure (.openMsg none, s)
      | .inr (.deliverCommit c) =>
          if (1 : Fin 2) ∈ C then pure (.ack, s)
          else match s.2 with
            | .waiting =>
                if (0 : Fin 2) ∈ C then pure (.ack, (s.1, .committed c))
                else match s.1 with
                  | .committed h _ | .opened h _ =>
                      pure (.ack, (s.1, if c = h then .committed c else .waiting))
                  | .idle => pure (.ack, (s.1, .waiting))
            | _ => pure (.ack, s)
      | .inr (.deliverOpen o) =>
          if (1 : Fin 2) ∈ C then pure (.ack, s)
          else match s.2 with
            | .committed h =>
                let valid :=
                  if (0 : Fin 2) ∈ C then true
                  else match s.1 with
                    | .opened _ o' => decide (o = o')
                    | _ => false
                if valid then do
                  let mh ← ProbOracleComp.query (spec := partySpec 2 ROCommitQuery ℕ) (1, o)
                  let (b, _) := o
                  return (.ack, (s.1, if mh = some h then .opened b else .committed h))
                else pure (.ack, (s.1, .committed h))
            | _ => pure (.ack, s) }

/-- The composed random-oracle commitment protocol `(roCommitHybrid saltBits)^(froDyadic ...)`. -/
def roCommitProtocol (saltBits outBits : ℕ → ℕ) :
    Protocol 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR :=
  compose (roCommitHybrid saltBits) (froDyadic 2 ROCommitQuery outBits).toProtocol

/-- `roCommitHybrid` makes at most `2` calls per activation (`1` salt draw + `1` RO query). -/
theorem roCommitHybrid_polyBounded (saltBits : ℕ → ℕ) :
    (roCommitHybrid saltBits).PolyBounded 2 := by
  intro κ C
  rw [Polynomial.eval_ofNat]
  refine ⟨OracleComp.IsCostBounded.pure _ 2, fun q ⟨comm, rState⟩ => ?_⟩
  have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
  rcases q with ⟨i, x⟩ | q
  · fin_cases i
    · by_cases h0 : (0 : Fin 2) ∈ C <;> [skip; cases x <;> cases comm] <;>
        simp only [roCommitHybrid, StateT.run, Fin.isValue, h0, ↓reduceIte]
      all_goals
        first
        | exact OracleComp.IsCostBounded.pure _ 2
        | exact ((Machine.isQueryBounded_sample (dyadicSample_isQueryBounded saltBits κ)).bind
            (m := 1) fun r =>
              ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
                (Sum.inr ((0 : Fin 2), (_, r)))).bind (m := 0) fun mh => match mh with
                  | some _ => OracleComp.IsCostBounded.pure _ 0
                  | none => OracleComp.IsCostBounded.pure _ 0).mono (by omega)).mono
            (by omega)
    · by_cases h1 : (1 : Fin 2) ∈ C <;> [skip; cases x <;> cases rState] <;>
        simp only [roCommitHybrid, StateT.run, h10, h1, ↓reduceIte] <;>
        exact OracleComp.IsCostBounded.pure _ 2
  · cases q with
    | readCommit | readOpen => cases comm <;> exact OracleComp.IsCostBounded.pure _ 2
    | deliverCommit c =>
      by_cases h1 : (1 : Fin 2) ∈ C <;> [skip; cases rState <;> cases comm] <;>
        simp only [roCommitHybrid, StateT.run, h1, ↓reduceIte] <;>
        (try split_ifs) <;> exact OracleComp.IsCostBounded.pure _ 2
    | deliverOpen o =>
      by_cases h1 : (1 : Fin 2) ∈ C <;> [skip; cases rState <;> cases comm] <;>
        simp only [roCommitHybrid, StateT.run, h1, ↓reduceIte] <;>
        (try split_ifs) <;>
        first
        | exact OracleComp.IsCostBounded.pure _ 2
        | exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- `roCommitProtocol` has polynomial call budget `7` (via `compose_polyBounded`). -/
theorem roCommitProtocol_polyBounded (saltBits outBits : ℕ → ℕ) :
    (roCommitProtocol saltBits outBits).PolyBounded 7 := by
  have h := compose_polyBounded (roCommitHybrid_polyBounded saltBits)
    (froDyadic_polyBounded 2 ROCommitQuery outBits)
  have hpoly : ((2 : Polynomial ℕ) + 1) * (1 + 1) + 1 = 7 := by norm_num
  rwa [hpoly] at h

/-! ### Unified dummy-adversary simulator for all static corruption sets -/

/-- Type of a dummy-adversary simulator facing `fcom` on the network port of `roCommitProtocol`. -/
abbrev ROCommitSim : Type 1 :=
  FcomAdversary (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (RoutedNetR CommitmentOutput ROCommitFullNetR)

/-- Receiver delivery status tracked inside `roCommitSim`. -/
inductive ROCommitSimRec : Type
  | waiting
  | committed (h : ℕ)
  | opened
  deriving DecidableEq, Repr

/-- Internal state of `roCommitSim`: simulated lazy random-oracle cache, lazily sampled honest
commitment/opening messages, receiver delivery status, and extracted committer bit. -/
structure ROCommitSimState : Type where
  /-- Association list simulating the local random oracle cache. -/
  cache : List (ROCommitQuery × ℕ) := []
  /-- Lazily sampled commitment tag for honest committer `0`. -/
  simCommit : Option ℕ := none
  /-- Lazily sampled opening `(b, r)` for honest committer `0`. -/
  simOpen : Option ROCommitQuery := none
  /-- Delivery status tracked for honest receiver `1`. -/
  recState : ROCommitSimRec := .waiting
  /-- Extracted bit when corrupted committer `0` delivers a commitment tag. -/
  extracted : Option Bool := none
  deriving DecidableEq, Repr

/-- Look up the first cached random-oracle preimage whose digest equals `h`, returning its bit. -/
def findPreimageBit (cache : List (ROCommitQuery × ℕ)) (h : ℕ) : Option Bool :=
  (cache.find? fun (_, v) => v == h).map fun ((b, _), _) => b

/-- Evaluate the simulator's lazy local random oracle on `q` in at most `1` private sample. -/
def simROEval (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery) :
    StateT ROCommitSimState
      (ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput)))) ℕ := fun s => do
  let (v, cache') ←
    ProbOracleComp.sample ((memoize (fun _ => dyadicSample outBits κ) q).run s.cache)
  return (v, { s with cache := cache' })

/-- Unified dummy-adversary simulator for `roCommitProtocol` against `fcom` covering all four
static corruption sets `C ⊆ Fin 2`:
- `C = {0, 1}`: pure local random-oracle relay;
- `C = {0}`: straight-line extraction via `findPreimageBit` on `deliverCommit`;
- `0 ∉ C` (`C = ∅`, `{1}`): lazy commitment-tag sampling and lazy random-oracle programming on
  first reveal (`readOpen` or `deliverOpen` after honest opening). -/
def roCommitSim (saltBits outBits : ℕ → ℕ) : ROCommitSim :=
  fun κ C => {
    State := ROCommitSimState
    init := pure {}
    handle q s :=
      match q with
      | .inl _ => pure (.inl none, s)
      | .inr (.inl .readCommit) =>
          if (0 : Fin 2) ∈ C then pure (.inr (.inl (.commitMsg none)), s)
          else match s.simCommit with
            | some h => pure (.inr (.inl (.commitMsg (some h))), s)
            | none => do
                match ← queryNet (.inr CommitmentBackdoor.query) with
                | .inr (some _) =>
                    let h ← ProbOracleComp.sample (dyadicSample outBits κ)
                    return (.inr (.inl (.commitMsg (some h))), { s with simCommit := some h })
                | _ => return (.inr (.inl (.commitMsg none)), s)
      | .inr (.inl .readOpen) =>
          if (0 : Fin 2) ∈ C then pure (.inr (.inl (.openMsg none)), s)
          else match s.simOpen with
            | some o => pure (.inr (.inl (.openMsg (some o))), s)
            | none => do
                match ← queryNet (.inr CommitmentBackdoor.query) with
                | .inr (some (.opened b)) =>
                    let h ← match s.simCommit with
                      | some h => pure h
                      | none => ProbOracleComp.sample (dyadicSample outBits κ)
                    let r ← ProbOracleComp.sample (dyadicSample saltBits κ)
                    return (.inr (.inl (.openMsg (some (b, r)))),
                      { s with
                          cache := ((b, r), h) :: s.cache
                          simCommit := some h
                          simOpen := some (b, r) })
                | _ => return (.inr (.inl (.openMsg none)), s)
      | .inr (.inl (.deliverCommit c)) =>
          if (1 : Fin 2) ∈ C then pure (.inr (.inl .ack), s)
          else match s.recState with
            | .waiting =>
                if (0 : Fin 2) ∈ C then do
                  let ext := findPreimageBit s.cache c
                  let _ ← queryNet (.inl ((0 : Fin 2), CommitmentInput.commit (ext.getD false)))
                  let _ ← queryNet (.inr CommitmentBackdoor.deliverCommit)
                  return (.inr (.inl .ack), { s with recState := .committed c, extracted := ext })
                else match s.simCommit with
                  | some h =>
                      if c = h then do
                        let _ ← queryNet (.inr CommitmentBackdoor.deliverCommit)
                        return (.inr (.inl .ack), { s with recState := .committed c })
                      else pure (.inr (.inl .ack), s)
                  | none => do
                      match ← queryNet (.inr CommitmentBackdoor.query) with
                      | .inr (some _) =>
                          let h ← ProbOracleComp.sample (dyadicSample outBits κ)
                          if c = h then do
                            let _ ← queryNet (.inr CommitmentBackdoor.deliverCommit)
                            return (.inr (.inl .ack),
                              { s with simCommit := some h, recState := .committed c })
                          else
                            return (.inr (.inl .ack), { s with simCommit := some h })
                      | _ => return (.inr (.inl .ack), s)
            | _ => pure (.inr (.inl .ack), s)
      | .inr (.inl (.deliverOpen o)) =>
          if (1 : Fin 2) ∈ C then pure (.inr (.inl .ack), s)
          else match s.recState with
            | .committed hRec =>
                if (0 : Fin 2) ∈ C then do
                  let (v, s₁) ← (simROEval outBits κ o).run s
                  let (b, _) := o
                  if v = hRec ∧ s.extracted = some b then do
                    let _ ← queryNet (.inl ((0 : Fin 2), CommitmentInput.openCom))
                    let _ ← queryNet (.inr CommitmentBackdoor.deliverOpen)
                    return (.inr (.inl .ack), { s₁ with recState := .opened })
                  else return (.inr (.inl .ack), s₁)
                else match s.simOpen with
                  | some o' =>
                      if o = o' then do
                        let _ ← queryNet (.inr CommitmentBackdoor.deliverOpen)
                        return (.inr (.inl .ack), { s with recState := .opened })
                      else pure (.inr (.inl .ack), s)
                  | none => do
                      match ← queryNet (.inr CommitmentBackdoor.query) with
                      | .inr (some (.opened b)) =>
                          let r ← ProbOracleComp.sample (dyadicSample saltBits κ)
                          let s₁ := {
                            s with
                              cache := ((b, r), hRec) :: s.cache
                              simOpen := some (b, r) }
                          if o = (b, r) then do
                            let _ ← queryNet (.inr CommitmentBackdoor.deliverOpen)
                            return (.inr (.inl .ack), { s₁ with recState := .opened })
                          else return (.inr (.inl .ack), s₁)
                      | _ => return (.inr (.inl .ack), s)
            | _ => pure (.inr (.inl .ack), s)
      | .inr (.inr (.inl (i, q))) =>
          if i ∈ C then do
            let (v, s') ← (simROEval outBits κ q).run s
            return (.inr (.inr (.inl (some v))), s')
          else pure (.inr (.inr (.inl none)), s)
      | .inr (.inr (.inr q)) => do
          let (v, s') ← (simROEval outBits κ q).run s
          return (.inr (.inr (.inr v)), s') }

/-- `simROEval` makes at most `1` call on every simulator state. -/
private theorem simROEval_isQueryBounded (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery)
    (s : ROCommitSimState) :
    OracleComp.IsQueryBounded ((simROEval outBits κ q).run s) 1 := by
  change OracleComp.IsQueryBounded
    (ProbOracleComp.sample (memoize (fun _ => dyadicSample outBits κ) q s.cache) >>= _) 1
  cases h : s.cache.lookup q with
  | some v =>
    rw [memoize_of_some _ _ _ _ h]
    exact ((Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)).bind (m := 0)
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | none =>
    rw [memoize_of_none _ _ _ h]
    exact ((Machine.isQueryBounded_sample ((dyadicSample_isQueryBounded outBits κ).bind (m := 0)
      fun _ => OracleComp.IsCostBounded.pure _ 0)).bind (m := 0) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- `roCommitSim` has unconditional polynomial call budget `3` across all corruption sets. -/
theorem roCommitSim_polyBounded (saltBits outBits : ℕ → ℕ) :
    (roCommitSim saltBits outBits).PolyBounded 3 := by
  intro κ C
  rw [Polynomial.eval_ofNat]
  refine ⟨OracleComp.IsCostBounded.pure _ 3, fun q s => ?_⟩
  have hqNet : ∀ q', OracleComp.IsQueryBounded
      (queryNet (NetQ := RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (NetR := RoutedNetR CommitmentOutput (Option CommitmentOutput)) q') 1 :=
    fun q' => OracleComp.IsCostBounded.query (cost := fun _ => 1) _
  rcases q with _ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩
  · exact OracleComp.IsCostBounded.pure _ 3
  · cases q with
    | readCommit =>
      dsimp only [roCommitSim, StateT.run]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ 3
      · simp only [h0, ↓reduceIte]
        cases s.simCommit with
        | some _ => exact OracleComp.IsCostBounded.pure _ 3
        | none =>
          refine ((hqNet _).bind (m := 1) fun r => ?_).mono (by omega)
          rcases r with _ | (_ | _)
          · exact OracleComp.IsCostBounded.pure _ 1
          · exact OracleComp.IsCostBounded.pure _ 1
          · exact ((Machine.isQueryBounded_sample (dyadicSample_isQueryBounded outBits κ)).bind
              (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | readOpen =>
      dsimp only [roCommitSim, StateT.run]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ 3
      · simp only [h0, ↓reduceIte]
        cases s.simOpen with
        | some _ => exact OracleComp.IsCostBounded.pure _ 3
        | none =>
          refine ((hqNet _).bind (m := 2) fun r => ?_).mono (by omega)
          rcases r with _ | (_ | (_ | b))
          · exact OracleComp.IsCostBounded.pure _ 2
          · exact OracleComp.IsCostBounded.pure _ 2
          · exact OracleComp.IsCostBounded.pure _ 2
          · have hcont : ∀ h : ℕ, OracleComp.IsQueryBounded
                (ProbOracleComp.sample (spec := netSpec
                    (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
                    (RoutedNetR CommitmentOutput (Option CommitmentOutput)))
                  (dyadicSample saltBits κ) >>= fun r =>
                  pure ((.inr (.inl (.openMsg (some (b, r)))) :
                      RoutedNetR CommitmentOutput ROCommitFullNetR),
                    { s with
                        cache := ((b, r), h) :: s.cache
                        simCommit := some h
                        simOpen := some (b, r) })) 1 :=
              fun _ =>
                ((Machine.isQueryBounded_sample (dyadicSample_isQueryBounded saltBits κ)).bind
                  (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
            cases s.simCommit with
            | some h =>
              exact ((OracleComp.IsCostBounded.pure h 0).bind hcont).mono (by omega)
            | none =>
              exact ((Machine.isQueryBounded_sample (dyadicSample_isQueryBounded outBits κ)).bind
                hcont).mono (by omega)
    | deliverCommit c =>
      dsimp only [roCommitSim, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ 3
      · simp only [h1, ↓reduceIte]
        cases s.recState <;> try exact OracleComp.IsCostBounded.pure _ 3
        dsimp only
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [h0, ↓reduceIte]
          exact ((hqNet _).bind (m := 1) fun _ => ((hqNet _).bind (m := 0) fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega)).mono (by omega)
        · simp only [h0, ↓reduceIte]
          cases s.simCommit with
          | some h =>
            dsimp only
            split_ifs
            · exact ((hqNet _).bind (m := 0) fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)
            · exact OracleComp.IsCostBounded.pure _ 3
          | none =>
            refine ((hqNet _).bind (m := 2) fun r => ?_).mono (by omega)
            rcases r with _ | (_ | _)
            · exact OracleComp.IsCostBounded.pure _ 2
            · exact OracleComp.IsCostBounded.pure _ 2
            · refine ((Machine.isQueryBounded_sample (dyadicSample_isQueryBounded outBits κ)).bind
                (m := 1) fun h => ?_).mono (by omega)
              split_ifs
              · exact ((hqNet _).bind (m := 0) fun _ =>
                  OracleComp.IsCostBounded.pure _ 0).mono (by omega)
              · exact OracleComp.IsCostBounded.pure _ 1
    | deliverOpen o =>
      dsimp only [roCommitSim, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ 3
      · simp only [h1, ↓reduceIte]
        cases s.recState <;> try exact OracleComp.IsCostBounded.pure _ 3
        dsimp only
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [h0, ↓reduceIte]
          refine ((simROEval_isQueryBounded outBits κ o s).bind (m := 2) fun p => ?_).mono
            (by omega)
          split_ifs
          · exact ((hqNet _).bind (m := 1) fun _ => ((hqNet _).bind (m := 0) fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)).mono (by omega)
          · exact OracleComp.IsCostBounded.pure _ 2
        · simp only [h0, ↓reduceIte]
          cases s.simOpen with
          | some o' =>
            dsimp only
            split_ifs
            · exact ((hqNet _).bind (m := 0) fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)
            · exact OracleComp.IsCostBounded.pure _ 3
          | none =>
            refine ((hqNet _).bind (m := 2) fun r => ?_).mono (by omega)
            rcases r with _ | (_ | (_ | b))
            · exact OracleComp.IsCostBounded.pure _ 2
            · exact OracleComp.IsCostBounded.pure _ 2
            · exact OracleComp.IsCostBounded.pure _ 2
            · refine ((Machine.isQueryBounded_sample (dyadicSample_isQueryBounded saltBits κ)).bind
                (m := 1) fun r => ?_).mono (by omega)
              split_ifs
              · exact ((hqNet _).bind (m := 0) fun _ =>
                  OracleComp.IsCostBounded.pure _ 0).mono (by omega)
              · exact OracleComp.IsCostBounded.pure _ 1
  · dsimp only [roCommitSim, StateT.run]
    split_ifs
    · exact ((simROEval_isQueryBounded outBits κ q s).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact OracleComp.IsCostBounded.pure _ 3
  · dsimp only [roCommitSim, StateT.run]
    exact ((simROEval_isQueryBounded outBits κ q s).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-! ### Concrete distinguishing error bounds -/

/-- Concrete dummy-adversary distinguishing error at environment call budget `pZ` and `κ`. -/
noncomputable def roCommitDummyError (saltBits outBits : ℕ → ℕ)
    (pZ : Polynomial ℕ) (κ : ℕ) : ℝ≥0 :=
  max (((pZ.eval κ - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltBits κ)
      (((pZ.eval κ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ outBits κ)

/-- Concrete UC realization error for adversary budget `pA` and environment budget `pZ`. -/
noncomputable def roCommitError (saltBits outBits : ℕ → ℕ)
    (pA pZ : Polynomial ℕ) (κ : ℕ) : ℝ≥0 :=
  roCommitDummyError saltBits outBits (absorbPoly pZ pA) κ

/-- `roCommitError` is monotone in the adversary budget polynomial. -/
theorem roCommitError_mono (saltBits outBits : ℕ → ℕ)
    (p p' pZ : Polynomial ℕ) (κ : ℕ) (h : ∀ κ', p.eval κ' ≤ p'.eval κ') :
    roCommitError saltBits outBits p pZ κ ≤ roCommitError saltBits outBits p' pZ κ := by
  have hab : (absorbPoly pZ p).eval κ ≤ (absorbPoly pZ p').eval κ :=
    eval_absorbPoly_mono le_rfl (h κ)
  refine max_le_max ?_ ?_
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hab 1)) (by positivity)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hab)) (by positivity)

/-! ### Shared execution-to-`runWith`, until-bad, and step-evaluation lemmas -/

/-- Closed execution of `M.runFrom` equals `ProbOracleComp.runWith` of the closed step handler. -/
private theorem closeEval_runFrom_eq_runWith {ιE α : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (prog : ProbOracleComp E α) (s : M.State) :
    Machine.closeEval (M.runFrom prog s) =
      ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st)) prog s := by
  induction prog generalizing s with
  | pure a => rfl
  | liftBind q cont ih =>
    rcases q with n | q
    · have hprog : PFunctor.FreeM.liftBind (Sum.inl n) cont =
          ProbOracleComp.sample (ProbComp.unifFin n) >>= cont := rfl
      rw [hprog, Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeEval_bind,
        Machine.closeEval_map, Machine.closeEval_sample, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun x => ih x s)
    · have hprog : PFunctor.FreeM.liftBind (Sum.inr q) cont =
          ProbOracleComp.query q >>= cont := rfl
      rw [hprog, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      exact congrArg (PMF.bind _) (funext fun p => ih p.1 p.2)

/-- Closed execution of `M.run` when `M.init` is deterministic at `s₀`. -/
theorem eval_machine_run_of_pure_init {ιE α : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (s₀ : M.State) (hinit : M.init.eval = PMF.pure s₀)
    (prog : ProbOracleComp E α) :
    (M.run prog).eval =
      (ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st)) prog s₀).map
        Prod.fst := by
  change Machine.closeEval (M.link prog) = _
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_map,
    Machine.closeEval_sample, hinit, PMF.pure_bind, closeEval_runFrom_eq_runWith]

/-- Output marginal of `ProbOracleComp.runWith_map_state_of_invariant`: if a state map `rep`
carries every step of `h₁` from a state that satisfies the invariant to the step of `h₂` from
the image state, then the two runs have the same output distribution. -/
theorem runWith_map_fst_of_invariant {ι σ τ α : Type} {spec : ι → Type}
    (h₁ : (q : ι) → StateT σ PMF (spec q)) (h₂ : (q : ι) → StateT τ PMF (spec q))
    (rep : σ → τ) (inv : σ → Prop)
    (hpres : ∀ q s, inv s → ∀ a s', (a, s') ∈ (h₁ q s).support → inv s')
    (hstep : ∀ q s, inv s → (h₁ q s).map (fun (a, s') => (a, rep s')) = h₂ q (rep s))
    (prog : ProbOracleComp spec α) (s : σ) (hs : inv s) :
    (ProbOracleComp.runWith h₁ prog s).map Prod.fst =
      (ProbOracleComp.runWith h₂ prog (rep s)).map Prod.fst := by
  have hfst := congrArg (PMF.map Prod.fst)
    (ProbOracleComp.runWith_map_state_of_invariant h₁ h₂ rep inv hpres hstep prog s hs)
  have hcomp : Prod.fst ∘ (fun (x : α × σ) => match x with | (a, s') => (a, rep s')) =
      Prod.fst := funext fun ⟨_, _⟩ => rfl
  erw [PMF.map_comp, hcomp] at hfst
  exact hfst

/-- Forget the random-draw cost when converting `OracleComp.IsQueryBounded` to
`ProbOracleComp.IsQueryBounded`. -/
theorem probIsQueryBounded_of_polyBounded {ι α : Type} {spec : ι → Type}
    {prog : ProbOracleComp spec α} {n : ℕ} (h : OracleComp.IsQueryBounded prog n) :
    ProbOracleComp.IsQueryBounded prog n :=
  h.of_le fun | .inl _ => Nat.zero_le 1 | .inr _ => le_rfl

/-- Invariant-restricted identical-until-bad bound for `ProbOracleComp.runWith`. -/
theorem closeTo_runWith_of_untilBad_inv {ι σ α : Type} {spec : ι → Type}
    (h₁ h₂ : (q : ι) → StateT σ PMF (spec q)) (inv bad : σ → Prop)
    (hinv₁ : ∀ q s, inv s → ¬bad s → ∀ a s', (a, s') ∈ (h₁ q s).support → ¬bad s' → inv s')
    (habsorb₁ : ∀ q s, bad s → ∀ x ∈ (h₁ q s).support, bad x.2)
    (hagree : ∀ q s, inv s → ¬bad s → ∀ a s', ¬bad s' → h₁ q s (a, s') = h₂ q s (a, s'))
    (prog : ProbOracleComp spec α) {s₀ : σ} (hi₀ : inv s₀) (hb₀ : ¬bad s₀) :
    CloseTo (ProbOracleComp.runWith h₁ prog s₀) (ProbOracleComp.runWith h₂ prog s₀)
      ((ProbOracleComp.runWith h₁ prog s₀).toOuterMeasure {x | bad x.2}) := by
  classical
  let Good : Type := { p : σ × Bool // p.2 = true → inv p.1 ∧ ¬bad p.1 }
  let lift (h : (q : ι) → StateT σ PMF (spec q)) : (q : ι) → StateT Good PMF (spec q) :=
    fun q p => (h q p.1.1).map fun (a, s') =>
      (a, ⟨(s', p.1.2 && decide (inv s' ∧ ¬bad s')), fun hok =>
        of_decide_eq_true ((Bool.and_eq_true _ _).mp hok).2⟩)
  let badG : Good → Prop := fun p => p.1.2 = false
  have hiub : ProbOracleComp.IdenticalUntilBad (lift h₁) (lift h₂) badG := by
    refine ProbOracleComp.identicalUntilBad_iff.mpr ⟨?_, ?_, ?_⟩
    · intro q p hp a p' hp'
      have hok : p.1.2 = true := Bool.eq_true_of_not_eq_false hp
      have hok' : p'.1.2 = true := Bool.eq_true_of_not_eq_false hp'
      obtain ⟨his, hnbs⟩ := p.2 hok
      obtain ⟨his', hnbs'⟩ := p'.2 hok'
      have hdec : decide (inv p'.1.1 ∧ ¬bad p'.1.1) = true := decide_eq_true ⟨his', hnbs'⟩
      have hval (h : (q : ι) → StateT σ PMF (spec q)) :
          lift h q p (a, p') = h q p.1.1 (a, p'.1.1) := by
        rw [PMF.map_apply, tsum_eq_single (a, p'.1.1)]
        · have heq : (a, p') =
              (a, ⟨(p'.1.1, p.1.2 && decide (inv p'.1.1 ∧ ¬bad p'.1.1)), fun hok =>
                of_decide_eq_true ((Bool.and_eq_true _ _).mp hok).2⟩) := by
            refine Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_))
            simp [hok, hok', hdec]
          simp [heq]
        · intro x hx
          split_ifs with h
          · exact False.elim (hx (Prod.ext (congrArg Prod.fst h).symm
              (congrArg (fun z : spec q × Good => z.2.1.1) h).symm))
          · rfl
      rw [hval h₁, hval h₂]
      exact hagree q p.1.1 his hnbs a p'.1.1 hnbs'
    · intro q p hp x hx
      obtain ⟨⟨a, s'⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      have hp2 : p.1.2 = false := hp
      cases heq
      simp only [badG, hp2, Bool.false_and]
    · intro q p hp x hx
      obtain ⟨⟨a, s'⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      have hp2 : p.1.2 = false := hp
      cases heq
      simp only [badG, hp2, Bool.false_and]
  let p₀ : Good := ⟨(s₀, true), fun _ => ⟨hi₀, hb₀⟩⟩
  have hproj (h : (q : ι) → StateT σ PMF (spec q)) :
      (ProbOracleComp.runWith (lift h) prog p₀).map (Prod.map id fun p : Good => p.1.1) =
        ProbOracleComp.runWith h prog s₀ := by
    refine ProbOracleComp.runWith_map_state (lift h) h (fun p : Good => p.1.1) (fun q p => ?_)
      prog p₀
    simp only [lift, PMF.map_comp]
    exact PMF.map_id _
  have hclose := (hiub.closeTo_run prog p₀).map (Prod.map id fun p : Good => p.1.1)
  rw [hproj h₁, hproj h₂] at hclose
  let eqvInv : Good → Prop := fun p => p.1.2 = false ↔ bad p.1.1
  have hpres : ∀ q p, eqvInv p → ∀ a p', (a, p') ∈ (lift h₁ q p).support → eqvInv p' := by
    intro q p hp a p' hmem
    obtain ⟨⟨a', s'⟩, hs', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    have hs'eq : p'.1.1 = s' := (congrArg (fun z : spec q × Good => z.2.1.1) heq).symm
    have hok' : p'.1.2 = (p.1.2 && decide (inv s' ∧ ¬bad s')) :=
      (congrArg (fun z : spec q × Good => z.2.1.2) heq).symm
    dsimp only [eqvInv]
    rw [hs'eq, hok']
    cases hflag : p.1.2
    · have hb : bad p.1.1 := hp.mp hflag
      simp only [Bool.false_and, true_iff]
      exact habsorb₁ q p.1.1 hb (a', s') hs'
    · obtain ⟨his, hnbs⟩ := p.2 hflag
      simp only [Bool.true_and, decide_eq_false_iff_not, not_and, not_not]
      constructor
      · intro h
        by_contra hnbs'
        exact hnbs' (h (hinv₁ q p.1.1 his hnbs a' s' hs' hnbs'))
      · intro hbs' _
        exact hbs'
  have hbadEq : (ProbOracleComp.runWith (lift h₁) prog p₀).toOuterMeasure {x | badG x.2} =
      (ProbOracleComp.runWith h₁ prog s₀).toOuterMeasure {x | bad x.2} := by
    have hsupp : ∀ x ∈ (ProbOracleComp.runWith (lift h₁) prog p₀).support, eqvInv x.2 := by
      rintro ⟨a, p⟩ hx
      exact ProbOracleComp.runWith_invariant (lift h₁) eqvInv hpres prog p₀
        (by simp [eqvInv, p₀, hb₀]) a p hx
    rw [← hproj h₁, PMF.toOuterMeasure_map_apply]
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ (ProbOracleComp.runWith (lift h₁) prog p₀).support
    · have heqv := hsupp x hx
      by_cases hb : badG x.2
      · have hb1 : x ∈ {y : α × Good | badG y.2} := hb
        have hb2 : x ∈ (Prod.map id fun p : Good => p.1.1) ⁻¹' {y : α × σ | bad y.2} :=
          heqv.mp hb
        rw [Set.indicator_of_mem hb1, Set.indicator_of_mem hb2]
      · have hb1 : x ∉ {y : α × Good | badG y.2} := hb
        have hb2 : x ∉ (Prod.map id fun p : Good => p.1.1) ⁻¹' {y : α × σ | bad y.2} :=
          mt heqv.mpr hb
        rw [Set.indicator_of_notMem hb1, Set.indicator_of_notMem hb2]
    · have h0 : ProbOracleComp.runWith (lift h₁) prog p₀ x = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr hx
      simp [Set.indicator_apply, h0]
  rwa [hbadEq] at hclose

/-- Convert a `CloseTo` bound of the form `m * (2 ^ k)⁻¹` in `ℝ≥0∞` to a `Game.advantage` bound
`m / 2 ^ k` in `ℝ≥0`. -/
theorem advantage_le_of_closeTo_div_two_pow {σ : Type} {μ ν : PMF (Bool × σ)}
    {m k : ℕ} (h : CloseTo μ ν ((m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ k)⁻¹)) :
    Game.advantage (μ.map Prod.fst) (ν.map Prod.fst) ≤ (m : ℝ≥0) / (2 : ℝ≥0) ^ k := by
  have h1 : (Game.advantage (μ.map Prod.fst) (ν.map Prod.fst) : ℝ≥0∞) ≤
      (m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ k)⁻¹ :=
    Game.coe_advantage_map_le_of_closeTo h Prod.fst
  have hpow : ((2 : ℝ≥0) ^ k : ℝ≥0) ≠ 0 := by positivity
  have hcoe : (((m : ℝ≥0) / (2 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) =
      (m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ k)⁻¹ := by
    rw [div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_inv hpow, ENNReal.coe_pow]
    simp
  exact ENNReal.coe_le_coe.mp (hcoe ▸ h1)

/-- `liftParty` preserves `pure`. -/
private theorem liftParty_pure {n : ℕ} {In Out NetQ NetR α : Type} (a : α) :
    liftParty (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (pure a) =
      pure a := rfl

/-- `liftParty` commutes with bind. -/
private theorem liftParty_bind {n : ℕ} {In Out NetQ NetR α β : Type}
    (p : ProbOracleComp (partySpec n In Out) α)
    (f : α → ProbOracleComp (partySpec n In Out) β) :
    liftParty (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (p >>= f) =
      liftParty p >>= fun a => liftParty (f a) :=
  OracleComp.interpret_bind _ _ _

/-- `liftParty` commutes with `ProbOracleComp.sample`. -/
private theorem liftParty_sample {n : ℕ} {In Out NetQ NetR α : Type} (p : ProbComp α) :
    liftParty (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (ProbOracleComp.sample p) = ProbOracleComp.sample p := by
  rw [liftParty, ProbOracleComp.interpret_sample]
  exact (OracleComp.substitute_eq_interpret _ _).symm

/-- `liftParty` sends a party query to `queryParty`. -/
private theorem liftParty_query {n : ℕ} {In Out NetQ NetR : Type} (i : Fin n) (x : In) :
    liftParty (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (ProbOracleComp.query (spec := partySpec n In Out) (i, x)) = queryParty i x :=
  OracleComp.interpret_query _ _

/-- `Machine.closeEval` of a `StateT` `pure` is `PMF.pure`. -/
theorem closeEval_statePure {σ α : Type} (a : α) (s : σ) :
    Machine.closeEval ((pure a : StateT σ (ProbOracleComp OracleSpec.empty) α).run s) =
      PMF.pure (a, s) := rfl

/-- `Machine.closeEval` of a `StateT` `Functor.map` maps the `PMF`. -/
theorem closeEval_stateMap {σ α β : Type} (f : α → β)
    (p : StateT σ (ProbOracleComp OracleSpec.empty) α) (s : σ) :
    Machine.closeEval ((f <$> p).run s) =
      (Machine.closeEval (p.run s)).map (Prod.map f id) := by
  rw [StateT.run_map, Machine.closeEval_map]
  rfl

/-- Evaluating one activation of `IdealFunctionality.toProtocol` on a party input reduces to
`onInput`. -/
theorem closeEval_toProtocol_inl {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : In) (s : F.State) :
    Machine.closeEval (((F.toProtocol κ C).handle (.inl (i, x))).run s) =
      ((F.onInput i x).run s).eval := by
  exact Machine.closeEval_sample ((F.onInput i x).run s)

/-- Evaluating one activation of `IdealFunctionality.toProtocol` on a backdoor query reduces to
`onBackdoor`. -/
private theorem closeEval_toProtocol_inr {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    (q : BackQ) (s : F.State) :
    Machine.closeEval (((F.toProtocol κ C).handle (.inr q)).run s) =
      ((F.onBackdoor q).run s).eval := by
  exact Machine.closeEval_sample ((F.onBackdoor q).run s)

/-- Evaluating one activation of `Machine.comp A P` equals `PMF.map` of `P.runFrom`. -/
theorem closeEval_comp_handle {ιJ ιE : Type} {J : ιJ → Type} {E : ιE → Type}
    (A : Machine J E) (P : Machine OracleSpec.empty J) (q : ιE) (sA : A.State) (sP : P.State) :
    Machine.closeEval (((A.comp P).handle q).run (sA, sP)) =
      (Machine.closeEval (P.runFrom ((A.handle q).run sA) sP)).map (Equiv.prodAssoc _ _ _) := by
  exact Machine.closeEval_map (Equiv.prodAssoc _ _ _) (P.runFrom ((A.handle q).run sA) sP)

/-- Initial state distribution of `corruptRouter C (roCommitProtocol ... κ C)`. -/
theorem closeEval_real_init (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (roCommitProtocol saltBits outBits κ C)).init.eval =
      PMF.pure ((.idle, .waiting), { secParam := κ, cache := [] }) := by
  simp only [corruptRouter, roCommitProtocol, compose, Machine.comp, hybridWrap, roCommitHybrid,
    IdealFunctionality.toProtocol, froDyadic, fro, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind]

/-- Initial state distribution of `execMachine fcom.toProtocol (roCommitSim ...) κ C`. -/
theorem closeEval_ideal_init (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (execMachine fcom.toProtocol (roCommitSim saltBits outBits) κ C).init.eval =
      PMF.pure ({}, .idle) := by
  simp only [execMachine, liftAdversary, Machine.liftRight, Machine.comp, corruptRouter,
    IdealFunctionality.toProtocol, fcom, roCommitSim, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind]

/-- Evaluating `simROEval` inside `execMachine fcom.toProtocol` reduces to `memoize`. -/
theorem closeEval_simROEval (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : ROCommitQuery) (s : ROCommitSimState) (sF : CommitmentState) :
    Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 CommitmentInput CommitmentOutput)
        ((simROEval outBits κ q).run s)) sF) =
      (memoize (fun _ => (dyadicSample outBits κ).eval) q s.cache).map fun (v, cache') =>
        ((v, { s with cache := cache' }), sF) := by
  change Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
    (Machine.liftRightProgram _ (ProbOracleComp.sample _ >>= _)) sF) = _
  rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
  erw [Machine.runFrom_bind, Machine.runFrom_sample]
  simp only [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_bind,
    Machine.closeEval_map, Machine.closeEval_sample, Machine.closeEval_pure, StateT.run,
    ProbComp.eval_memoize, PMF.bind_map]
  rfl

/-- Evaluating one `fro.onInput` activation reduces directly to `memoize`. -/
private theorem eval_fro_onInput {n : ℕ} {Query Value : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) (i : Fin n) (q : Query)
    (s : RandomOracleState Query Value) :
    (((fro n sample).onInput i q).run s).eval =
      (memoize (fun q' => (sample s.secParam q').eval) q s.cache).map
        fun (v, cache') => (some v, { s with cache := cache' }) := by
  change (((evalRandomOracle sample q).run s) >>= fun (v, s') => pure (some v, s')).eval = _
  rw [ProbComp.eval_bind, eval_evalRandomOracle, PMF.bind_map]
  simp only [ProbComp.eval_pure]
  rfl

/-- Every step of `corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C)` preserves
`secParam`. -/
private theorem froDyadic_corruptRouter_preserves_secParam (outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q) (ro : RandomOracleState ROCommitQuery ℕ) (a) (ro' : RandomOracleState ROCommitQuery ℕ)
    (hm : (a, ro') ∈ (Machine.closeEval
      (((corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C)).handle q).run
        ro)).support) :
    ro'.secParam = ro.secParam := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | q⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi] at hm
      erw [closeEval_statePure, PMF.mem_support_pure_iff] at hm
      cases hm; rfl
    · rw [corruptRouter_handle_inl_of_notMem _ _ hi] at hm
      have hdist : Machine.closeEval
          ((((froDyadic 2 ROCommitQuery outBits).toProtocol κ C).handle (.inl (i, x))).run ro) =
          (memoize (fun _ => (dyadicSample outBits ro.secParam).eval) x ro.cache).map
            fun (v, cache') => (some v, { ro with cache := cache' }) := by
        erw [closeEval_toProtocol_inl]; exact eval_fro_onInput _ i x ro
      have hm' : (a, ro') ∈ ((memoize (fun _ => (dyadicSample outBits ro.secParam).eval)
          x ro.cache).map fun (v, cache') => (some v, { ro with cache := cache' })).support :=
        hdist ▸ hm
      obtain ⟨⟨_, _⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm'
      cases heq; rfl
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi] at hm
      have hdist : Machine.closeEval
          (((Sum.inl : Option ℕ → RoutedNetR ℕ ℕ) <$>
            ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C).handle (.inl (i, x))).run ro) =
          (memoize (fun _ => (dyadicSample outBits ro.secParam).eval) x ro.cache).map
            fun (v, cache') =>
              ((Sum.inl (some v) : RoutedNetR ℕ ℕ), { ro with cache := cache' }) := by
        erw [closeEval_stateMap, closeEval_toProtocol_inl, eval_fro_onInput, PMF.map_comp]; rfl
      have hm' : (a, ro') ∈ ((memoize (fun _ => (dyadicSample outBits ro.secParam).eval)
          x ro.cache).map fun (v, cache') =>
            ((Sum.inl (some v) : RoutedNetR ℕ ℕ), { ro with cache := cache' })).support :=
        hdist ▸ hm
      obtain ⟨⟨_, _⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm'
      cases heq; rfl
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi] at hm
      erw [closeEval_statePure, PMF.mem_support_pure_iff] at hm
      cases hm; rfl
  · rw [corruptRouter_handle_inr_inr] at hm
    have hdist : Machine.closeEval
        (((Sum.inr : ℕ → RoutedNetR ℕ ℕ) <$>
          ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C).handle (.inr q)).run ro) =
        (memoize (fun _ => (dyadicSample outBits ro.secParam).eval) q ro.cache).map
          fun (v, cache') =>
            ((Sum.inr v : RoutedNetR ℕ ℕ), { ro with cache := cache' }) := by
      erw [closeEval_stateMap, closeEval_toProtocol_inr]
      simp only [froDyadic, fro, eval_evalRandomOracle]
      erw [PMF.map_comp]; rfl
    have hm' : (a, ro') ∈ ((memoize (fun _ => (dyadicSample outBits ro.secParam).eval)
        q ro.cache).map fun (v, cache') =>
          ((Sum.inr v : RoutedNetR ℕ ℕ), { ro with cache := cache' })).support :=
      hdist ▸ hm
    obtain ⟨⟨_, _⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm'
    cases heq; rfl

/-- Every step of `corruptRouter C (roCommitProtocol ...)` preserves `secParam`. -/
theorem roCommitProtocol_preserves_secParam (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (q) (comm : CommitterState ℕ ROCommitQuery)
    (rState : ROReceiverState) (ro : RandomOracleState ROCommitQuery ℕ)
    (a) (s' : (CommitterState ℕ ROCommitQuery × ROReceiverState) ×
      RandomOracleState ROCommitQuery ℕ)
    (hm : (a, s') ∈ (Machine.closeEval
      (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle q).run
        ((comm, rState), ro))).support) :
    s'.2.secParam = ro.secParam := by
  have hcomp : ∀ (q' : _) (a' : _) (s'' : (CommitterState ℕ ROCommitQuery × ROReceiverState) ×
      RandomOracleState ROCommitQuery ℕ),
      (a', s'') ∈ (Machine.closeEval (((roCommitProtocol saltBits outBits κ C).handle q').run
        ((comm, rState), ro))).support → s''.2.secParam = ro.secParam := by
    intro q' a' s'' hq'
    erw [closeEval_comp_handle, PMF.mem_support_map_iff] at hq'
    obtain ⟨⟨⟨_, _⟩, ro'⟩, hrun, heq⟩ := hq'
    have hsec : ro'.secParam = ro.secParam :=
      Machine.mem_support_closeEval_runFrom_invariant
        (corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C)) (fun _ => True)
        (fun s t => t.secParam = s.secParam) (fun _ => rfl) (fun h₁ h₂ => h₂.trans h₁) _
        (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) ro hrun
        fun q s' y _ hy =>
          froDyadic_corruptRouter_preserves_secParam outBits κ C q s' y.1 y.2 hy
    cases heq; exact hsec
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | q⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi] at hm
      erw [closeEval_statePure, PMF.mem_support_pure_iff] at hm
      cases hm; rfl
    · rw [corruptRouter_handle_inl_of_notMem _ _ hi] at hm
      exact hcomp (.inl (i, x)) (a : Option CommitmentOutput) s' hm
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi] at hm
      erw [closeEval_stateMap, PMF.mem_support_map_iff] at hm
      obtain ⟨⟨a', s''⟩, hmem, heq⟩ := hm
      cases heq; exact hcomp (.inl (i, x)) a' s'' hmem
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi] at hm
      erw [closeEval_statePure, PMF.mem_support_pure_iff] at hm
      cases hm; rfl
  · rw [corruptRouter_handle_inr_inr] at hm
    erw [closeEval_stateMap, PMF.mem_support_map_iff] at hm
    obtain ⟨⟨a', s''⟩, hmem, heq⟩ := hm
    cases heq; exact hcomp (.inr q) a' s'' hmem

/-! ### Shared per-port evaluation laws for `roCommitProtocol` and `roCommitSim` -/

/-- Corrupted-party port queries `.inr (.inl (i, x))` to `roCommitProtocol` always return
`.inl none` without changing state, for every corruption set `C`. -/
theorem closeEval_real_inr_inl (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : CommitmentInput)
    (st : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inr (.inl (i, x)))).run (st, ro)) =
      PMF.pure ((.inl none : RoutedNetR CommitmentOutput ROCommitFullNetR), (st, ro)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
    erw [closeEval_stateMap, closeEval_comp_handle]
    fin_cases i
    · have h0 : (0 : Fin 2) ∈ C := hi
      simp only [hybridWrap, roCommitHybrid, h0, ↓reduceIte, StateT.run]
      erw [liftParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map,
        PMF.pure_map]; rfl
    · have h1 : (1 : Fin 2) ∈ C := hi
      have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
      simp only [hybridWrap, roCommitHybrid, h1, h10, Fin.isValue, ↓reduceIte, StateT.run]
      erw [liftParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map,
        PMF.pure_map]; rfl
  · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
    erw [closeEval_statePure]; rfl

/-- Corrupted-party port queries `.inr (.inl (i, x))` to `execMachine fcom.toProtocol
(roCommitSim ...)` always return `.inl none` without changing state. -/
theorem closeEval_ideal_inr_inl (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : CommitmentInput) (s : ROCommitSimState) (sF : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim saltBits outBits) κ C).handle
        (.inr (.inl (i, x)))).run (s, sF)) =
      PMF.pure ((.inl none : RoutedNetR CommitmentOutput ROCommitFullNetR), (s, sF)) := by
  erw [closeEval_comp_handle]
  simp only [liftAdversary, Machine.liftRight, roCommitSim, StateT.run,
    Machine.liftRightProgram_pure]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl

/-- Evaluating a subroutine-network query `.inr (.inr (.inr q))` on `roCommitProtocol` delegates
directly to the inner `corruptRouter C ((froDyadic ...).toProtocol κ C)` leaving outer state
untouched. -/
private theorem closeEval_real_subNet (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 ROCommitQuery ROCommitQuery)
    (st : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inr (.inr (.inr q)))).run (st, ro)) =
      (Machine.closeEval (((corruptRouter C
        ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C)).handle (.inr q)).run ro)).map
        fun (r, ro') =>
          ((.inr (.inr r) : RoutedNetR CommitmentOutput ROCommitFullNetR), (st, ro')) := by
  rw [corruptRouter_handle_inr_inr]
  erw [closeEval_stateMap, closeEval_comp_handle]
  change PMF.map (Prod.map Sum.inr id)
    (PMF.map (Equiv.prodAssoc _ _ _)
      (Machine.closeEval ((corruptRouter C
        ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C)).runFrom
        ((Sum.inr <$> queryAdv q) >>= fun r => pure (r, st)) ro))) = _
  erw [Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query]
  simp only [Machine.runFrom_pure, Machine.closeEval_bind, Machine.closeEval_map,
    Machine.closeEval_pure, PMF.bind_map]
  erw [PMF.map_comp, PMF.map_comp]; rfl

/-- Evaluating an `F_ro` corrupted-party port query `.inr (.inr (.inr (.inl (i, q))))` on
`roCommitProtocol` runs `memoize` if `i ∈ C` and returns `none` otherwise. -/
theorem closeEval_real_roParty (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (q : ROCommitQuery)
    (st : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inr (.inr (.inr (.inl (i, q)))))).run (st, ro)) =
      if i ∈ C then
        (memoize (fun _ => (dyadicSample outBits ro.secParam).eval) q ro.cache).map
          fun (v, cache') =>
            ((.inr (.inr (.inl (some v))) : RoutedNetR CommitmentOutput ROCommitFullNetR),
              (st, { ro with cache := cache' }))
      else
        PMF.pure ((.inr (.inr (.inl none)) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          (st, ro)) := by
  rw [closeEval_real_subNet]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
    rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
    erw [closeEval_stateMap, closeEval_toProtocol_inl, eval_fro_onInput, PMF.map_comp,
      PMF.map_comp]
    rfl
  · simp only [hi, ↓reduceIte]
    rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
    erw [closeEval_statePure, PMF.pure_map]; rfl

/-- Evaluating an `F_ro` backdoor query `.inr (.inr (.inr (.inr q)))` on `roCommitProtocol` runs
`memoize`. -/
theorem closeEval_real_roBackdoor (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : ROCommitQuery)
    (st : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inr (.inr (.inr (.inr q))))).run (st, ro)) =
      (memoize (fun _ => (dyadicSample outBits ro.secParam).eval) q ro.cache).map
        fun (v, cache') =>
          ((.inr (.inr (.inr v)) : RoutedNetR CommitmentOutput ROCommitFullNetR),
            (st, { ro with cache := cache' })) := by
  rw [closeEval_real_subNet, corruptRouter_handle_inr_inr]
  erw [closeEval_stateMap, closeEval_toProtocol_inr]
  simp only [froDyadic, fro, eval_evalRandomOracle]
  erw [PMF.map_comp, PMF.map_comp]; rfl

/-- Evaluating a plain-network query `.inr (.inr (.inl q))` on `roCommitProtocol` when
`roCommitHybrid` returns a pure response `(r, st')` leaves the `F_ro` state `ro` untouched. -/
theorem closeEval_real_plainNet_pure (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : PlainNetQ ℕ ROCommitQuery)
    (st st' : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ)
    (r : ROCommitNetR)
    (h : ((roCommitHybrid saltBits κ C).handle (.inr q)).run st = pure (r, st')) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inr (.inr (.inl q)))).run (st, ro)) =
      PMF.pure ((.inr (.inl r) : RoutedNetR CommitmentOutput ROCommitFullNetR), (st', ro)) := by
  rw [corruptRouter_handle_inr_inr]
  erw [closeEval_stateMap, closeEval_comp_handle]
  have hl : ((hybridWrap (NQ := RoutedNetQ 2 ROCommitQuery ROCommitQuery)
      (NR := RoutedNetR ℕ ℕ) (roCommitHybrid saltBits κ C)).handle (.inr (.inl q))).run st =
      pure ((.inl r : ROCommitFullNetR), st') := by
    change liftParty ((Sum.inl <$> (roCommitHybrid saltBits κ C).handle (.inr q)).run st) = _
    erw [StateT.run_map, h, map_pure, liftParty_pure]; rfl
  erw [hl, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
  rfl

/-- Evaluating an `F_ro` corrupted-party port query on `execMachine fcom.toProtocol
(roCommitSim ...)` runs `memoize` if `i ∈ C` and returns `none` otherwise. -/
theorem closeEval_ideal_roParty (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (q : ROCommitQuery) (s : ROCommitSimState) (sF : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim saltBits outBits) κ C).handle
        (.inr (.inr (.inr (.inl (i, q)))))).run (s, sF)) =
      if i ∈ C then
        (memoize (fun _ => (dyadicSample outBits κ).eval) q s.cache).map fun (v, cache') =>
          ((.inr (.inr (.inl (some v))) : RoutedNetR CommitmentOutput ROCommitFullNetR),
            ({ s with cache := cache' }, sF))
      else
        PMF.pure ((.inr (.inr (.inl none)) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          (s, sF)) := by
  erw [closeEval_comp_handle]
  by_cases hi : i ∈ C
  · simp only [liftAdversary, Machine.liftRight, roCommitSim, hi, ↓reduceIte, StateT.run,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_pure]
    erw [Machine.runFrom_bind]
    simp only [Machine.runFrom_pure, Machine.closeEval_bind, Machine.closeEval_pure]
    erw [closeEval_simROEval]
    simp only [PMF.map_bind, PMF.bind_map, Function.comp_apply, PMF.pure_map]
    rfl
  · simp only [liftAdversary, Machine.liftRight, roCommitSim, hi, ↓reduceIte, StateT.run,
      Machine.liftRightProgram_pure]
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl

/-- Evaluating an `F_ro` backdoor query on `execMachine fcom.toProtocol (roCommitSim ...)` runs
`memoize`. -/
theorem closeEval_ideal_roBackdoor (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : ROCommitQuery) (s : ROCommitSimState) (sF : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim saltBits outBits) κ C).handle
        (.inr (.inr (.inr (.inr q))))).run (s, sF)) =
      (memoize (fun _ => (dyadicSample outBits κ).eval) q s.cache).map fun (v, cache') =>
        ((.inr (.inr (.inr v)) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          ({ s with cache := cache' }, sF)) := by
  erw [closeEval_comp_handle]
  simp only [liftAdversary, Machine.liftRight, roCommitSim, StateT.run,
    Machine.liftRightProgram_bind, Machine.liftRightProgram_pure]
  erw [Machine.runFrom_bind]
  simp only [Machine.runFrom_pure, Machine.closeEval_bind, Machine.closeEval_pure]
  erw [closeEval_simROEval]
  simp only [PMF.map_bind, PMF.bind_map, Function.comp_apply, PMF.pure_map]
  rfl

/-- Evaluating an honest-party input on `roCommitProtocol` when `roCommitHybrid` returns a
pure value leaves `F_ro` untouched. -/
theorem closeEval_real_inl_pure (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C) (x : CommitmentInput)
    (st st' : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) (r : Option CommitmentOutput)
    (h : ((roCommitHybrid saltBits κ C).handle (.inl (i, x))).run st = pure (r, st')) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inl (i, x))).run (st, ro)) = PMF.pure (r, (st', ro)) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ hi]
  erw [closeEval_comp_handle]
  have hl : ((hybridWrap (NQ := RoutedNetQ 2 ROCommitQuery ROCommitQuery)
      (NR := RoutedNetR ℕ ℕ) (roCommitHybrid saltBits κ C)).handle (.inl (i, x))).run st =
      pure (r, st') := by
    change liftParty (((roCommitHybrid saltBits κ C).handle (.inl (i, x))).run st) = _
    erw [h, liftParty_pure]; rfl
  erw [hl, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

/-- Evaluating honest committer `.commit b` on `roCommitProtocol` samples a salt and runs
`memoize` on `F_ro`. -/
theorem closeEval_real_inl_commit (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (b : Bool) (rState : ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) (hsec : ro.secParam = κ) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inl (0, .commit b))).run ((.idle, rState), ro)) =
      (dyadicSample saltBits κ).eval.bind fun r =>
        (memoize (fun _ => (dyadicSample outBits κ).eval) (b, r) ro.cache).map
          fun (h, cache') =>
            ((none : Option CommitmentOutput),
              ((.committed h (b, r), rState), { ro with cache := cache' })) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ h0]
  erw [closeEval_comp_handle]
  have hhyb : ((hybridWrap (NQ := RoutedNetQ 2 ROCommitQuery ROCommitQuery)
      (NR := RoutedNetR ℕ ℕ) (roCommitHybrid saltBits κ C)).handle
        (.inl (0, .commit b))).run (.idle, rState) =
      ProbOracleComp.sample (dyadicSample saltBits κ) >>= fun r =>
        queryParty (0 : Fin 2) (b, r) >>= fun mh =>
          match mh with
          | some h => pure ((none : Option CommitmentOutput), (.committed h (b, r), rState))
          | none => pure ((none : Option CommitmentOutput), (.idle, rState)) := by
    change liftParty (((roCommitHybrid saltBits κ C).handle (.inl (0, .commit b))).run
      (.idle, rState)) = _
    simp only [roCommitHybrid, h0, ↓reduceIte, StateT.run, liftParty_bind, liftParty_sample,
      liftParty_query]
    congr 1 with r
    congr 1 with mh
    cases mh <;> rfl
  erw [hhyb, Machine.runFrom_bind, Machine.runFrom_sample]
  simp only [Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
    PMF.map_bind, PMF.bind_map, Function.comp_apply]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  rw [corruptRouter_handle_inl_of_notMem _ _ h0]
  simp only [Machine.closeEval_bind, PMF.map_bind]
  erw [closeEval_toProtocol_inl, eval_fro_onInput]
  erw [hsec, PMF.bind_map]
  rw [PMF.map]
  refine congrArg (PMF.bind _) (funext fun ⟨h, cache'⟩ => ?_)
  erw [Function.comp_apply]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

/-- Evaluating `.deliverOpen o` on `roCommitProtocol` when receiver `1` is honest and
verifies against `F_ro` runs `memoize` on `F_ro`. -/
theorem closeEval_real_deliverOpen_query (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C) (comm : CommitterState ℕ ROCommitQuery)
    (h : ℕ) (o : ROCommitQuery) (ro : RandomOracleState ROCommitQuery ℕ)
    (hsec : ro.secParam = κ)
    (hcond : (0 : Fin 2) ∈ C ∨ ∃ h', comm = .opened h' o) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inr (.inr (.inl (.deliverOpen o))))).run ((comm, .committed h), ro)) =
      (memoize (fun _ => (dyadicSample outBits κ).eval) o ro.cache).map fun (v, cache') =>
        ((.inr (.inl .ack) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          ((comm, if v = h then .opened o.1 else .committed h), { ro with cache := cache' })) := by
  rw [corruptRouter_handle_inr_inr]
  erw [closeEval_stateMap, closeEval_comp_handle]
  have hhyb : ((hybridWrap (NQ := RoutedNetQ 2 ROCommitQuery ROCommitQuery)
      (NR := RoutedNetR ℕ ℕ) (roCommitHybrid saltBits κ C)).handle
        (.inr (.inl (.deliverOpen o)))).run (comm, .committed h) =
      queryParty (1 : Fin 2) o >>= fun mh =>
        pure ((.inl .ack : ROCommitFullNetR),
          (comm, if mh = some h then .opened o.1 else .committed h)) := by
    change liftParty ((Sum.inl <$> (roCommitHybrid saltBits κ C).handle
      (.inr (.deliverOpen o))).run (comm, .committed h)) = _
    have hinner : ((roCommitHybrid saltBits κ C).handle (.inr (.deliverOpen o))).run
        (comm, .committed h) =
        ProbOracleComp.query (spec := partySpec 2 ROCommitQuery ℕ) (1, o) >>= fun mh =>
          pure (.ack, (comm, if mh = some h then .opened o.1 else .committed h)) := by
      rcases hcond with h0 | ⟨h', rfl⟩
      · simp [roCommitHybrid, h1, h0, StateT.run]
      · by_cases h0 : (0 : Fin 2) ∈ C <;> simp [roCommitHybrid, h1, h0, StateT.run]
    erw [StateT.run_map, hinner, map_bind]
    simp only [liftParty_bind, liftParty_query]
    rfl
  erw [hhyb, Machine.runFrom_bind, Machine.runFrom_query]
  rw [corruptRouter_handle_inl_of_notMem _ _ h1]
  simp only [Machine.closeEval_bind, PMF.map_bind]
  erw [closeEval_toProtocol_inl, eval_fro_onInput]
  erw [hsec, PMF.bind_map, PMF.map_bind]
  rw [PMF.map]
  refine congrArg (PMF.bind _) (funext fun ⟨v, cache'⟩ => ?_)
  erw [Function.comp_apply]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
  simp only [Option.some.injEq]
  rfl

/-- Evaluating an honest-party input on `execMachine fcom.toProtocol (roCommitSim ...)`
reduces directly to `fcom.onInput`. -/
theorem closeEval_ideal_inl (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (x : CommitmentInput) (s : ROCommitSimState) (sF : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim saltBits outBits) κ C).handle
        (.inl (i, x))).run (s, sF)) =
      (((fcom.onInput i x).run sF).eval).map fun (r, sF') => (r, (s, sF')) := by
  erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map]
  erw [closeEval_toProtocol_inl]
  rfl

/-- Evaluating a backdoor `queryNet (.inr q)` against `corruptRouter C fcom`. -/
theorem closeEval_fcom_queryNet_inr (κ : ℕ) (C : Finset (Fin 2))
    (q : CommitmentBackdoor) (sF : CommitmentState) :
    Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 CommitmentInput CommitmentOutput)
        (queryNet (.inr q))) sF) =
      (((fcom.onBackdoor q).run sF).eval).map fun (r, sF') => ((.inr r), sF') := by
  change Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
    (ProbOracleComp.query (.inr (.inr q))) sF) = _
  erw [Machine.runFrom_query, corruptRouter_handle_inr_inr]
  erw [closeEval_stateMap, closeEval_toProtocol_inr]; rfl

/-! ### Case `C = {0, 1}`: exact equivalence -/

/-- When both parties are corrupted (`C = {0, 1}`), `roCommitProtocol` and `fcom` with
`roCommitSim` produce identical execution distributions (distinguishing advantage `0`). -/
theorem eval_exec_roCommit_corruptBoth (saltBits outBits : ℕ → ℕ)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) {0, 1} Z κ z).eval =
      (exec fcom.toProtocol (roCommitSim saltBits outBits) {0, 1} Z κ z).eval := by
  rw [exec_dummyAdversary,
    eval_machine_run_of_pure_init _ _ (closeEval_real_init saltBits outBits κ {0, 1}),
    exec, eval_machine_run_of_pure_init _ _ (closeEval_ideal_init saltBits outBits κ {0, 1})]
  let rep : (CommitterState ℕ ROCommitQuery × ROReceiverState) ×
      RandomOracleState ROCommitQuery ℕ → ROCommitSimState × CommitmentState :=
    fun s => ({ cache := s.2.cache }, .idle)
  let inv : (CommitterState ℕ ROCommitQuery × ROReceiverState) ×
      RandomOracleState ROCommitQuery ℕ → Prop :=
    fun s => s.1 = (.idle, .waiting) ∧ s.2.secParam = κ
  have h0 : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by simp
  have hall : ∀ i : Fin 2, i ∈ ({0, 1} : Finset (Fin 2)) := fun i => by fin_cases i <;> simp
  have hstep : ∀ q s, inv s →
      (Machine.closeEval (((corruptRouter {0, 1}
        (roCommitProtocol saltBits outBits κ {0, 1})).handle q).run s)).map
        (fun (a, s') => (a, rep s')) =
      Machine.closeEval (((execMachine fcom.toProtocol
        (roCommitSim saltBits outBits) κ {0, 1}).handle q).run (rep s)) := by
    intro q ⟨⟨comm, rState⟩, ro⟩ ⟨h1s, hsec⟩
    dsimp only at hsec
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1s
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rw [corruptRouter_handle_inl_of_mem _ _ (hall i),
        execMachine_handle_inl_of_mem _ _ _ _ (hall i)]
      erw [closeEval_statePure, closeEval_statePure, PMF.pure_map]
    · erw [closeEval_real_inr_inl, closeEval_ideal_inr_inl, PMF.pure_map]; rfl
    · cases q <;> (
        erw [closeEval_real_plainNet_pure saltBits outBits κ {0, 1} _ (.idle, .waiting)
          (.idle, .waiting) ro _ (by simp [roCommitHybrid, h1, StateT.run]; rfl),
          closeEval_comp_handle]
        simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, h1, ↓reduceIte, StateT.run,
          Machine.liftRightProgram_pure, rep]
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]; rfl)
    · erw [closeEval_real_roParty, closeEval_ideal_roParty]
      simp only [hall i, ↓reduceIte, hsec, rep]
      erw [PMF.map_comp]; rfl
    · erw [closeEval_real_roBackdoor, closeEval_ideal_roBackdoor]
      simp only [hsec, rep]
      erw [PMF.map_comp]; rfl
  have hpres : ∀ q s, inv s → ∀ a s',
      (a, s') ∈ (Machine.closeEval (((corruptRouter {0, 1}
        (roCommitProtocol saltBits outBits κ {0, 1})).handle q).run s)).support → inv s' := by
    intro q ⟨⟨comm, rState⟩, ro⟩ ⟨h1s, hsec⟩ a s' hmem
    refine ⟨?_, (roCommitProtocol_preserves_secParam saltBits outBits κ {0, 1} q comm rState ro a
      s' hmem).trans hsec⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1s
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | q⟩⟩
    · rw [corruptRouter_handle_inl_of_mem _ _ (hall i)] at hmem
      erw [closeEval_statePure, PMF.mem_support_pure_iff] at hmem
      cases hmem; rfl
    · have hmem' := (closeEval_real_inr_inl saltBits outBits κ {0, 1} i x (.idle, .waiting) ro) ▸
        hmem
      cases (PMF.mem_support_pure_iff _ _).mp hmem'; rfl
    · obtain ⟨r, hr⟩ : ∃ r, ((roCommitHybrid saltBits κ {0, 1}).handle (.inr q)).run
          (.idle, .waiting) = pure (r, (.idle, .waiting)) := by
        cases q <;> exact ⟨_, by simp [roCommitHybrid, h1, StateT.run]; rfl⟩
      have hmem' := (closeEval_real_plainNet_pure saltBits outBits κ {0, 1} q (.idle, .waiting)
        (.idle, .waiting) ro r hr) ▸ hmem
      cases (PMF.mem_support_pure_iff _ _).mp hmem'; rfl
    · have hmem' := (closeEval_real_subNet saltBits outBits κ {0, 1} q (.idle, .waiting) ro) ▸ hmem
      obtain ⟨⟨_, _⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem'
      cases heq; rfl
  exact runWith_map_fst_of_invariant
    (fun q st => Machine.closeEval (((corruptRouter {0, 1}
      (roCommitProtocol saltBits outBits κ {0, 1})).handle q).run st))
    (fun q st => Machine.closeEval (((execMachine fcom.toProtocol
      (roCommitSim saltBits outBits) κ {0, 1}).handle q).run st))
    rep inv hpres hstep (Z κ z)
    ((.idle, .waiting), { secParam := κ, cache := [] }) ⟨rfl, rfl⟩

end Cslib.Crypto.Protocols.UC

end
