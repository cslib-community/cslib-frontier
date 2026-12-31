/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Plain-Model Two-Party Homomorphic Commitment Schemes (Definitions)

Definitions for plain-model two-party multi-slot XOR-homomorphic bit commitment schemes matching
the party interface of `fHCom 0 cap`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/HomomorphicCommitment.lean`), with no trusted
setup, no common reference string, and no shared secret state between committer `0` and receiver
`1`.

The committer `0` commits bits into slots `id < cap kappa` via `commit` (producing a public
commitment message `c : CommitMsg` and private decommitment `d : Decom`) and opens linear
combinations `ids : List Nat` via `openLin` (producing an opening message `o : OpenMsg`). The
receiver `1` verifies a delivered opening against its locally stored commitment messages via
`verifyLin`, returning `some v` on acceptance and `none` on rejection.

When committer `0` is honest (`0 not in C`), the adversary may read posted messages (`readCommit`,
`readOpen`) and forward only matching messages to receiver `1`. When committer `0` is corrupted
(`0 in C`), the adversary may deliver arbitrary commitment and opening messages to honest receiver
`1`, independently of the honest-side committer state. Receiver `1` has no abort channel and no
backdoor overwriting its local outputs.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComImpossibility.PlainHComNetQ`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.PlainHComNetR`: plain-model network query and
  response types for multi-slot commitment and linear-combination opening delivery.
* `Cslib.Crypto.Protocols.UC.HComImpossibility.HComSenderState`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.HComReceiverState`: independent local states of
  committer `0` and receiver `1`.
* `Cslib.Crypto.Protocols.UC.HComImpossibility.HComSim`: dummy-adversary simulator type targeting
  `fHCom 0 cap` from a plain-model `PlainHComNetQ`/`PlainHComNetR` network interface.
* `Cslib.Crypto.Protocols.UC.HComImpossibility.PlainHComScheme`: plain-model multi-slot
  homomorphic bit-commitment scheme (`commit`, `openLin`, `verifyLin`).
* `Cslib.Crypto.Protocols.UC.HComImpossibility.PlainHComScheme.IsPolyBounded`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.PlainHComScheme.stepSender`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.PlainHComScheme.stepReceiver`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.PlainHComScheme.deliverCommit`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.PlainHComScheme.deliverOpen`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.PlainHComScheme.toProtocol`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.PlainHComScheme.acceptGame`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.PlainHComScheme.acceptProb`,
  `Cslib.Crypto.Protocols.UC.HComImpossibility.PlainHComScheme.PerfectlyComplete`: polynomial call
  bounds, transition helpers, plain-model UC protocol compilation, single-slot completeness game
  and probability, and perfect completeness.

## Main results

* `Cslib.Crypto.Protocols.UC.HComImpossibility.PlainHComScheme.toProtocol_polyBounded`:
  call-budget preservation from `PlainHComScheme.IsPolyBounded` to `Protocol.PolyBounded`.
-/

namespace Cslib.Crypto.Protocols.UC.HComImpossibility

open scoped NNReal

/-- Plain-model network queries for a two-party multi-slot commitment protocol: the adversary may
read commitment messages and linear-combination opening messages posted by honest committer `0`,
and deliver commitment or opening messages to receiver `1`. -/
public inductive PlainHComNetQ (CommitMsg OpenMsg : Type) : Type
  | readCommit (id : ℕ)
  | readOpen (ids : List ℕ)
  | deliverCommit (id : ℕ) (c : CommitMsg)
  | deliverOpen (ids : List ℕ) (o : OpenMsg)
  deriving DecidableEq, Repr

/-- Plain-model network responses for a two-party multi-slot commitment protocol. -/
public inductive PlainHComNetR (CommitMsg OpenMsg : Type) : Type
  | commitMsg (c : Option CommitMsg)
  | openMsg (o : Option OpenMsg)
  | ack
  deriving DecidableEq, Repr

/-- Local state of honest committer `0` in a plain-model multi-slot commitment protocol. -/
public structure HComSenderState (CommitMsg Decom OpenMsg : Type) : Type where
  /-- Dynamic slot capacity `cap kappa` fixed at initialization. -/
  cap : ℕ
  /-- Write-once committed `(commitment, decommitment)` pairs indexed by slot `id < cap`. -/
  com : ℕ → Option (CommitMsg × Decom) := fun _ => none
  /-- Opening messages produced by `.openLin ids`. -/
  openMsg : List ℕ → Option OpenMsg := fun _ => none

/-- Local state of honest receiver `1` in a plain-model multi-slot commitment protocol. -/
public structure HComReceiverState (CommitMsg : Type) : Type where
  /-- Dynamic slot capacity `cap kappa` fixed at initialization. -/
  cap : ℕ
  /-- Write-once received commitment messages indexed by slot `id < cap`. -/
  com : ℕ → Option CommitMsg := fun _ => none
  /-- Write-once accepted XOR-opening values indexed by slot list `ids`. -/
  opened : List ℕ → Option Bool := fun _ => none

/-- Simulator for the dummy adversary of a plain-model `PlainHComScheme` against `fHCom 0 cap`. -/
public abbrev HComSim (CommitMsg OpenMsg : Type) : Type 1 :=
  ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
    (RoutedNetQ 2 HComInput (PlainHComNetQ CommitMsg OpenMsg))
    (RoutedNetR HComOutput (PlainHComNetR CommitMsg OpenMsg))

/-- A plain-model two-party multi-slot XOR-homomorphic bit-commitment scheme:
- `commit kappa id b` samples the commitment message `c` and private decommitment `d` for bit `b`
  at slot `id` and security parameter `kappa`.
- `openLin kappa ids cds` samples an opening message for the XOR linear combination of slots `ids`,
  given the committed `(c, d)` pairs along `ids`.
- `verifyLin kappa ids cs o` verifies opening message `o` against the received commitment messages
  `cs` along `ids`, returning `some v` if accepted for XOR value `v` and `none` otherwise. -/
public structure PlainHComScheme (CommitMsg Decom OpenMsg : Type) : Type where
  /-- Committer's per-slot commit and decommitment sampler. -/
  commit : ℕ → ℕ → Bool → ProbComp (CommitMsg × Decom)
  /-- Committer's linear-combination opening sampler. -/
  openLin : ℕ → List ℕ → List (CommitMsg × Decom) → ProbComp OpenMsg
  /-- Receiver's linear-combination verification algorithm. -/
  verifyLin : ℕ → List ℕ → List CommitMsg → OpenMsg → ProbComp (Option Bool)

namespace PlainHComScheme

variable {CommitMsg Decom OpenMsg : Type}

/-- Polynomial call budgets `pC`, `pO`, and `pV` for `commit`, `openLin`, and `verifyLin`. -/
public structure IsPolyBounded (scheme : PlainHComScheme CommitMsg Decom OpenMsg)
    (pC pO pV : Polynomial ℕ) : Prop where
  /-- Every commitment at security parameter `kappa` makes at most `pC.eval kappa` calls. -/
  commit : ∀ κ id b, (scheme.commit κ id b).IsQueryBounded (pC.eval κ)
  /-- Every linear opening at security parameter `kappa` makes at most `pO.eval kappa` calls. -/
  openLin : ∀ κ ids cds, (scheme.openLin κ ids cds).IsQueryBounded (pO.eval κ)
  /-- Every linear verification at security parameter `kappa` makes at most `pV.eval kappa`
  calls. -/
  verifyLin : ∀ κ ids cs o, (scheme.verifyLin κ ids cs o).IsQueryBounded (pV.eval κ)

/-- Single-slot completeness experiment at security parameter `kappa` and slot `id`: commit to `b`,
open `[id]`, verify `[id]`, and check whether the receiver accepts `some b`. -/
@[expose] public noncomputable def acceptGame (scheme : PlainHComScheme CommitMsg Decom OpenMsg)
    (κ id : ℕ) (b : Bool) : Game :=
  ProbComp.eval do
    let cd ← scheme.commit κ id b
    let o ← scheme.openLin κ [id] [cd]
    let res ← scheme.verifyLin κ [id] [cd.1] o
    return decide (res = some b)

/-- Probability that an honest single-slot commitment and opening at `(kappa, id)` for bit `b` is
accepted by the receiver. -/
@[expose] public noncomputable def acceptProb (scheme : PlainHComScheme CommitMsg Decom OpenMsg)
    (κ id : ℕ) (b : Bool) : ℝ≥0 :=
  Game.succProbability (scheme.acceptGame κ id b)

/-- Perfect single-slot completeness across all in-capacity slots `id < cap kappa` and both
bits. -/
@[expose] public def PerfectlyComplete (scheme : PlainHComScheme CommitMsg Decom OpenMsg)
    (cap : ℕ → ℕ) : Prop :=
  ∀ κ id, id < cap κ → ∀ b, scheme.acceptProb κ id b = 1

/-- Honest committer `0`'s party-input transition for `PlainHComScheme.toProtocol`. -/
@[expose] public def stepSender (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (κ : ℕ)
    (x : HComInput) (s : HComSenderState CommitMsg Decom OpenMsg) :
    ProbComp (Option HComOutput × HComSenderState CommitMsg Decom OpenMsg) :=
  match x with
  | .commit id b =>
    if id < s.cap && (s.com id).isNone then do
      let cd ← scheme.commit κ id b
      return (none, { s with com := Function.update s.com id (some cd) })
    else pure (none, s)
  | .openLin ids =>
    match ids.mapM s.com with
    | some cds => do
      let o ← scheme.openLin κ ids cds
      return (none, { s with openMsg := Function.update s.openMsg ids (some o) })
    | none => pure (none, s)
  | .queryCommit _ | .queryOpen _ => pure (none, s)

/-- Honest receiver `1`'s party-input poll for `PlainHComScheme.toProtocol`. -/
@[expose] public def stepReceiver (x : HComInput) (s : HComReceiverState CommitMsg) :
    Option HComOutput × HComReceiverState CommitMsg :=
  match x with
  | .queryCommit id => (if (s.com id).isSome then some (.committed id) else none, s)
  | .queryOpen ids => ((s.opened ids).map (.openedLin ids), s)
  | .commit _ _ | .openLin _ => (none, s)

/-- Delivery of a commitment message `c` for slot `id` to honest receiver `1`. -/
@[expose] public def deliverCommit [DecidableEq CommitMsg] (C : Finset (Fin 2))
    (id : ℕ) (c : CommitMsg) (s : HComSenderState CommitMsg Decom OpenMsg ×
      HComReceiverState CommitMsg) :
    PlainHComNetR CommitMsg OpenMsg ×
      (HComSenderState CommitMsg Decom OpenMsg × HComReceiverState CommitMsg) :=
  if id < s.2.cap && (s.2.com id).isNone then
    if (0 : Fin 2) ∈ C then
      (.ack, (s.1, { s.2 with com := Function.update s.2.com id (some c) }))
    else
      match s.1.com id with
      | some (c', _) =>
        if c = c' then
          (.ack, (s.1, { s.2 with com := Function.update s.2.com id (some c) }))
        else (.ack, s)
      | none => (.ack, s)
  else (.ack, s)

/-- Delivery and verification of a linear opening message `o` for slot list `ids` to honest
receiver `1`. -/
@[expose] public def deliverOpen [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg)
    (κ : ℕ) (C : Finset (Fin 2)) (ids : List ℕ) (o : OpenMsg)
    (s : HComSenderState CommitMsg Decom OpenMsg × HComReceiverState CommitMsg) :
    ProbComp (PlainHComNetR CommitMsg OpenMsg ×
      (HComSenderState CommitMsg Decom OpenMsg × HComReceiverState CommitMsg)) :=
  match ids.mapM s.2.com with
  | some cs =>
    if (s.2.opened ids).isNone && ((0 : Fin 2) ∈ C || s.1.openMsg ids == some o) then do
      let res ← scheme.verifyLin κ ids cs o
      let opened' := match res with
        | some v => Function.update s.2.opened ids (some v)
        | none => s.2.opened
      return (.ack, (s.1, { s.2 with opened := opened' }))
    else pure (.ack, s)
  | none => pure (.ack, s)

/-- Compile a `PlainHComScheme` into a two-party plain-model UC `Protocol` matching `fHCom 0 cap`:
- Committer `0` and receiver `1` hold independent local states `HComSenderState` and
  `HComReceiverState` with no shared secret state or setup.
- When `0 not in C`, the adversary can read posted commitments and openings and forward only
  matching messages to receiver `1`; when `0 in C`, the adversary may inject arbitrary commitments
  and openings to honest receiver `1`.
- Receiver `1` runs `scheme.verifyLin` on delivered openings and stores accepted results write-once
  without any backdoor over its local I/O outputs. -/
@[expose] public def toProtocol [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (cap : ℕ → ℕ) :
    Protocol 2 HComInput HComOutput
      (PlainHComNetQ CommitMsg OpenMsg) (PlainHComNetR CommitMsg OpenMsg) := fun κ C => {
  State := HComSenderState CommitMsg Decom OpenMsg × HComReceiverState CommitMsg
  init := pure ({ cap := cap κ }, { cap := cap κ })
  handle q s :=
    match q with
    | .inl (i, x) =>
      if i = 0 then
        if (0 : Fin 2) ∈ C then pure (none, s)
        else do
          let res ← ProbOracleComp.sample (scheme.stepSender κ x s.1)
          return (res.1, (res.2, s.2))
      else
        if (1 : Fin 2) ∈ C then pure (none, s)
        else
          let res := stepReceiver x s.2
          pure (res.1, (s.1, res.2))
    | .inr (.readCommit id) => pure (.commitMsg ((s.1.com id).map Prod.fst), s)
    | .inr (.readOpen ids) => pure (.openMsg (s.1.openMsg ids), s)
    | .inr (.deliverCommit id c) => pure (deliverCommit C id c s)
    | .inr (.deliverOpen ids o) => ProbOracleComp.sample (deliverOpen scheme κ C ids o s)
}

private theorem isQueryBounded_stepSender (scheme : PlainHComScheme CommitMsg Decom OpenMsg)
    {pC pO pV : Polynomial ℕ} (hb : scheme.IsPolyBounded pC pO pV) (κ : ℕ)
    (x : HComInput) (s : HComSenderState CommitMsg Decom OpenMsg) :
    (scheme.stepSender κ x s).IsQueryBounded ((pC + pO + pV).eval κ) := by
  have hC : pC.eval κ ≤ (pC + pO + pV).eval κ := by
    simp only [Polynomial.eval_add]
    omega
  have hO : pO.eval κ ≤ (pC + pO + pV).eval κ := by
    simp only [Polynomial.eval_add]
    omega
  cases x with
  | commit id b =>
    dsimp only [stepSender]
    split_ifs
    · exact ((hb.commit κ id b).mono hC).bind_pure
    · exact OracleComp.IsCostBounded.pure _ _
  | openLin ids =>
    dsimp only [stepSender]
    cases ids.mapM s.com with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some cds => exact ((hb.openLin κ ids cds).mono hO).bind_pure
  | queryCommit _ | queryOpen _ => exact OracleComp.IsCostBounded.pure _ _

private theorem isQueryBounded_deliverOpen [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg)
    {pC pO pV : Polynomial ℕ} (hb : scheme.IsPolyBounded pC pO pV) (κ : ℕ)
    (C : Finset (Fin 2)) (ids : List ℕ) (o : OpenMsg)
    (s : HComSenderState CommitMsg Decom OpenMsg × HComReceiverState CommitMsg) :
    (deliverOpen scheme κ C ids o s).IsQueryBounded ((pC + pO + pV).eval κ) := by
  have hV : pV.eval κ ≤ (pC + pO + pV).eval κ := by
    simp only [Polynomial.eval_add]
    omega
  dsimp only [deliverOpen]
  cases ids.mapM s.2.com with
  | none => exact OracleComp.IsCostBounded.pure _ _
  | some cs =>
    split_ifs
    · exact ((hb.verifyLin κ ids cs o).mono hV).bind_pure
    · exact OracleComp.IsCostBounded.pure _ _

/-- If `scheme` has polynomial call budgets `(pC, pO, pV)`, then `scheme.toProtocol cap` has
polynomial call budget `pC + pO + pV` for every capacity schedule `cap`. -/
public theorem toProtocol_polyBounded [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainHComScheme CommitMsg Decom OpenMsg} {pC pO pV : Polynomial ℕ}
    (hb : scheme.IsPolyBounded pC pO pV) (cap : ℕ → ℕ) :
    (scheme.toProtocol cap).PolyBounded (pC + pO + pV) := fun κ C => by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | netQ
  · dsimp only [toProtocol]
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ _
    · exact (Machine.isQueryBounded_sample (isQueryBounded_stepSender scheme hb κ x s.1)).bind_pure
    · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
  · cases netQ with
    | readCommit _ | readOpen _ | deliverCommit _ _ => exact OracleComp.IsCostBounded.pure _ _
    | deliverOpen ids o =>
      exact Machine.isQueryBounded_sample (isQueryBounded_deliverOpen scheme hb κ C ids o s)

end PlainHComScheme

end Cslib.Crypto.Protocols.UC.HComImpossibility
