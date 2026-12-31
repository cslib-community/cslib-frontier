/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.VSS
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.PMFSwap

/-!
# 6-Node Hexagon Coupling for 3-Party Plain-Model UC Verifiable Secret Sharing

This module defines the plain-model 3-party synchronous point-to-point VSS protocol class
`PlainVSSProtocol`, the 6-node double-cover hexagon game `hexGame`
(`0_A - 1_A - 2_B - 0_B - 1_B - 2_A - 0_A`, with crossing edge `(1, 2)`), the three
single-corrupt-party attack environments (`hexBadC2Env`, `hexBadC1Env`, `hexSplitC0Env`),
their exact external-query and total-call budgets, and the exact real-world execution coupling
identities relating `exec P.toProtocol (dummyAdversary 3 _ _) {c}` to `hexGame P s0 s1 k`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PlainVSSNetQ`, `PlainVSSNetR`, `PlainVSSState`, `PlainVSSProtocol`,
  `PlainVSSSpec`, `PlainVSSEnv`, `PlainVSSTest`, `PlainVSSSim`: plain-model 3-party synchronous
  point-to-point VSS protocol interface and UC compilation (`PlainVSSProtocol.toProtocol`).
* `Cslib.Crypto.Protocols.UC.vssIsTerminal`, `vssIsInvalidTerminal`, `HexState`, `hexGame`,
  `PlainVSSProtocol.termProb1`, `PlainVSSProtocol.termProb2`: terminal/invalidity predicates,
  6-node hexagon distribution, and 1-corrupt honest-receiver termination probabilities.
* `Cslib.Crypto.Protocols.UC.hexEnvExtQueries`, `hexEnvCalls`, `hexEnvPoly`, `hexBadC2Env`,
  `hexBadC1Env`, `hexSplitC0Env`, `hexTermC2Env`, `hexTermC1Env`, `hexBadC2Test`, `hexBadC1Test`,
  `hexSplitC0Test`: single-corrupt-party attack environments, tests, and query/call budgets.

## Main results

* `Cslib.Crypto.Protocols.UC.PlainVSSProtocol.toProtocol_isBounded`,
  `Cslib.Crypto.Protocols.UC.PlainVSSProtocol.toProtocol_polyBounded`: call-budget preservation.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_hexBadC2Env`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_hexBadC1Env`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_hexSplitC0Env`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_hexBadC2Env`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_hexBadC1Env`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_hexSplitC0Env`,
  `Cslib.Crypto.Protocols.UC.hexBadC2Env_polyBounded`,
  `Cslib.Crypto.Protocols.UC.hexBadC1Env_polyBounded`,
  `Cslib.Crypto.Protocols.UC.hexSplitC0Env_polyBounded`: exact external-query and total-call
  budgets of the three hexagon attack environments.
* `Cslib.Crypto.Protocols.UC.eval_exec_real_hexBadC2Env`,
  `Cslib.Crypto.Protocols.UC.eval_exec_real_hexBadC1Env`,
  `Cslib.Crypto.Protocols.UC.eval_exec_real_hexSplitC0Env`,
  `Cslib.Crypto.Protocols.UC.eval_exec_real_hexTermC2Env`,
  `Cslib.Crypto.Protocols.UC.eval_exec_real_hexTermC1Env`: exact real-world hexagon coupling laws.

## References

* [M. J. Fischer, N. A. Lynch, M. Merritt, *Easy impossibility proofs for distributed consensus
  problems*][FischerLynchMerritt1985]: Section 3.1 (double-cover / hexagon context).
* [M. Pease, R. Shostak, L. Lamport, *Reaching agreement in the presence of
  faults*][PeaseShostakLamport1980]: Section 4 (3-party broadcast impossibility context).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Plain-model 3-party synchronous point-to-point VSS protocols -/

/-- Construct a `Fin 3`-indexed map from three explicit values. -/
@[expose] def mkFin3 {α : Type} (a0 a1 a2 : α) : Fin 3 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2

/-- Construct a `Fin 4`-indexed map from four explicit values. -/
@[expose] def mkFin4 {α : Type} (a0 a1 a2 a3 : α) : Fin 4 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3

/-- Network queries for a 3-party plain-model synchronous point-to-point VSS protocol. -/
inductive PlainVSSNetQ (Msg : Type) : Type
  | readMsg (sender recipient : Fin 3)
  | injectMsg (sender recipient : Fin 3) (msg : Option Msg)
  | advanceRound
  deriving DecidableEq, Repr

/-- Network replies for a 3-party plain-model synchronous point-to-point VSS protocol. -/
inductive PlainVSSNetR (Msg : Type) : Type
  | msg (m : Option Msg)
  | ack
  deriving DecidableEq, Repr

/-- State of a compiled 3-party plain-model synchronous point-to-point VSS protocol. -/
structure PlainVSSState (PartyState Msg : Type) : Type where
  /-- Per-party local states (`0` = dealer, `1` and `2` = receivers). -/
  parties : Fin 3 → PartyState
  /-- Current synchronous round (`0` initially). -/
  round : ℕ := 0
  /-- Write-once guard for dealer `0`'s `.deal` input. -/
  dealt : Bool := false
  /-- Per-party write-once guard for `.openReq`. -/
  opened : Fin 3 → Bool := fun _ => false
  /-- Current-round messages injected from corrupt senders to honest recipients. -/
  injected : Fin 3 → Fin 3 → Option Msg := fun _ _ => none

/-- A 3-party plain-model synchronous point-to-point VSS protocol (no PKI, CRS, or broadcast). -/
structure PlainVSSProtocol (S PartyState Msg : Type) : Type where
  /-- Synchronous point-to-point rounds during dealing. -/
  dealRounds : ℕ
  /-- Synchronous point-to-point rounds during reconstruction. -/
  openRounds : ℕ
  /-- Independent local state and private-coin initializer for party `i`. -/
  initParty : ℕ → Fin 3 → ProbComp PartyState
  /-- Dealer `0`'s local state update on `.deal s`. -/
  onDeal : ℕ → PartyState → S → ProbComp PartyState
  /-- Party `i`'s local state update on `.openReq`. -/
  onOpen : ℕ → Fin 3 → PartyState → ProbComp PartyState
  /-- Party `i`'s round-`r` outgoing point-to-point message to `j`. -/
  send : ℕ → Fin 3 → PartyState → Fin 3 → Option Msg
  /-- Party `i`'s round-`r` local state update given its state and received inbox. -/
  step : ℕ → ℕ → Fin 3 → PartyState → (Fin 3 → Option Msg) → ProbComp PartyState
  /-- Party `i`'s current poll output from its local state. -/
  output : Fin 3 → PartyState → Option (VSSOutput S)

/-- Execution oracle spec for a `PlainVSSProtocol`. -/
abbrev PlainVSSSpec (S Msg : Type) :=
  execSpec 3 (VSSInput S) (VSSOutput S)
    (RoutedNetQ 3 (VSSInput S) (PlainVSSNetQ Msg)) (RoutedNetR (VSSOutput S) (PlainVSSNetR Msg))

/-- Environment type for a `PlainVSSProtocol`. -/
abbrev PlainVSSEnv (S Msg : Type) :=
  Environment 3 (VSSInput S) (VSSOutput S)
    (RoutedNetQ 3 (VSSInput S) (PlainVSSNetQ Msg)) (RoutedNetR (VSSOutput S) (PlainVSSNetR Msg))

/-- Concrete `UCTest` bundle type for a `PlainVSSProtocol`. -/
abbrev PlainVSSTest (S Msg : Type) :=
  UCTest 3 (VSSInput S) (VSSOutput S)
    (RoutedNetQ 3 (VSSInput S) (PlainVSSNetQ Msg)) (RoutedNetR (VSSOutput S) (PlainVSSNetR Msg))

/-- Dummy-adversary simulator facing `fvss 3 0 S L leak` for a `PlainVSSProtocol`. -/
abbrev PlainVSSSim (S L Msg : Type) : Type 1 :=
  ExecAdversary 3 (VSSInput S) (VSSOutput S) (VSSBackQ 3 S) (VSSBackR 3 S L)
    (RoutedNetQ 3 (VSSInput S) (PlainVSSNetQ Msg)) (RoutedNetR (VSSOutput S) (PlainVSSNetR Msg))

namespace PlainVSSProtocol

variable {S PartyState Msg : Type}

/-- Pointwise sampling-call budgets for the probabilistic components of `P` at `k`. -/
structure IsCallBounded (P : PlainVSSProtocol S PartyState Msg)
    (κ bInit bDeal bOpen bStep : ℕ) : Prop where
  /-- Party initializer budget. -/
  initParty : ∀ i, (P.initParty κ i).IsQueryBounded bInit
  /-- Dealer `.deal` budget. -/
  onDeal : ∀ st s, (P.onDeal κ st s).IsQueryBounded bDeal
  /-- Party `.openReq` budget. -/
  onOpen : ∀ i st, (P.onOpen κ i st).IsQueryBounded bOpen
  /-- Round-step budget. -/
  step : ∀ r i st inbox, (P.step κ r i st inbox).IsQueryBounded bStep

/-- Polynomial sampling-call budgets for `P`. -/
structure IsPolyBounded (P : PlainVSSProtocol S PartyState Msg)
    (pInit pDeal pOpen pStep : Polynomial ℕ) : Prop where
  /-- Pointwise call bounds at every security parameter. -/
  atParam : ∀ κ, P.IsCallBounded κ (pInit.eval κ) (pDeal.eval κ) (pOpen.eval κ) (pStep.eval κ)

/-- Point-to-point inbox received by party `j` in the current round under corruption set `C`. -/
@[expose] def inboxOf (P : PlainVSSProtocol S PartyState Msg) (C : Finset (Fin 3))
    (st : PlainVSSState PartyState Msg) (j i : Fin 3) : Option Msg :=
  if i ∈ C then st.injected i j else P.send st.round i (st.parties i) j

/-- Single-party round step under corruption set `C`: corrupt parties stay unchanged. -/
@[expose] def stepPartyAt (P : PlainVSSProtocol S PartyState Msg) (κ : ℕ) (C : Finset (Fin 3))
    (st : PlainVSSState PartyState Msg) (j : Fin 3) : ProbComp PartyState :=
  if j ∈ C then pure (st.parties j) else P.step κ st.round j (st.parties j) (P.inboxOf C st j)

/-- Advance one synchronous round for all honest parties `j not in C` and clear `injected`. -/
@[expose] def advanceRoundComp (P : PlainVSSProtocol S PartyState Msg) (κ : ℕ)
    (C : Finset (Fin 3)) (st : PlainVSSState PartyState Msg) :
    ProbComp (PlainVSSNetR Msg × PlainVSSState PartyState Msg) := do
  let s0 ← P.stepPartyAt κ C st 0; let s1 ← P.stepPartyAt κ C st 1; let s2 ← P.stepPartyAt κ C st 2
  return (.ack, { st with
    parties := mkFin3 s0 s1 s2, round := st.round + 1, injected := fun _ _ => none })

/-- Compile a `PlainVSSProtocol` into a 3-party static-corruption UC `Protocol`. -/
@[expose] def toProtocol (P : PlainVSSProtocol S PartyState Msg) :
    Protocol 3 (VSSInput S) (VSSOutput S) (PlainVSSNetQ Msg) (PlainVSSNetR Msg) := fun κ C => {
  State := PlainVSSState PartyState Msg
  init := do
    let s0 ← P.initParty κ 0; let s1 ← P.initParty κ 1; let s2 ← P.initParty κ 2
    return { parties := mkFin3 s0 s1 s2 }
  handle q st := match q with
    | .inl (i, x) =>
      if i ∈ C then pure (none, st)
      else match x with
      | .deal s =>
        if i = 0 ∧ !st.dealt ∧ st.round = 0 then do
          let s0' ← ProbOracleComp.sample (P.onDeal κ (st.parties 0) s)
          return (none, { st with parties := Function.update st.parties 0 s0', dealt := true })
        else pure (none, st)
      | .openReq =>
        if !st.opened i then do
          let si' ← ProbOracleComp.sample (P.onOpen κ i (st.parties i))
          return (none, { st with
            parties := Function.update st.parties i si'
            opened := Function.update st.opened i true })
        else pure (none, st)
      | .poll => pure (P.output i (st.parties i), st)
    | .inr nq => match nq with
      | .readMsg i c =>
        if i ∉ C ∧ c ∈ C then pure (.msg (P.send st.round i (st.parties i) c), st)
        else pure (.msg none, st)
      | .injectMsg c j m =>
        if c ∈ C ∧ j ∉ C then
          pure (.ack, { st with
            injected := Function.update st.injected c (Function.update (st.injected c) j m) })
        else pure (.ack, st)
      | .advanceRound => ProbOracleComp.sample (P.advanceRoundComp κ C st) }

/-- Pointwise per-activation call budget of `P.toProtocol k C`. -/
theorem toProtocol_isBounded {P : PlainVSSProtocol S PartyState Msg}
    {κ bInit bDeal bOpen bStep : ℕ} (hP : P.IsCallBounded κ bInit bDeal bOpen bStep)
    (C : Finset (Fin 3)) :
    (P.toProtocol κ C).IsBounded (3 * bInit + bDeal + bOpen + 3 * bStep) := by
  refine ⟨((hP.initParty 0).bind fun _ => (hP.initParty 1).bind fun _ =>
      (hP.initParty 2).bind_pure).mono (by omega), fun q st => ?_⟩
  rcases q with ⟨i, x⟩ | nq
  · dsimp only [toProtocol, StateT.run]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]; exact .pure _ _
    · simp only [hi, ↓reduceIte]; cases x <;> dsimp only
      · split_ifs
        · exact (Machine.isQueryBounded_sample (hP.onDeal _ _)).bind_pure.mono (by omega)
        · exact .pure _ _
      · split_ifs
        · exact (Machine.isQueryBounded_sample (hP.onOpen _ _)).bind_pure.mono (by omega)
        · exact .pure _ _
      · exact .pure _ _
  · cases nq <;> dsimp only [toProtocol, StateT.run]
    · split_ifs <;> exact .pure _ _
    · split_ifs <;> exact .pure _ _
    · have hstep (j : Fin 3) : (P.stepPartyAt κ C st j).IsQueryBounded bStep := by
        dsimp only [stepPartyAt]; split_ifs
        · exact .pure _ _
        · exact hP.step st.round j (st.parties j) (P.inboxOf C st j)
      exact (Machine.isQueryBounded_sample ((hstep 0).bind fun _ => (hstep 1).bind fun _ =>
        (hstep 2).bind_pure)).mono (by omega)

/-- Polynomial call-budget preservation for `P.toProtocol`. -/
theorem toProtocol_polyBounded {P : PlainVSSProtocol S PartyState Msg}
    {pInit pDeal pOpen pStep : Polynomial ℕ} (hP : P.IsPolyBounded pInit pDeal pOpen pStep) :
    P.toProtocol.PolyBounded (3 * pInit + pDeal + pOpen + 3 * pStep) := fun κ C => by
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] using
    P.toProtocol_isBounded (hP.atParam κ) C

end PlainVSSProtocol

/-! ### Terminal outputs and 6-node hexagon game -/

/-- Whether a party's `fvss` poll output is terminal (`.aborted` or `.reconstructed v`). -/
@[expose] def vssIsTerminal {S : Type} : Option (VSSOutput S) → Bool
  | some .aborted | some (.reconstructed _) => true | _ => false

/-- Whether a party's `fvss` poll output violates honest-dealer validity for secret `s`. -/
@[expose] def vssIsInvalidTerminal {S : Type} [DecidableEq S] (s : S) : Option (VSSOutput S) → Bool
  | some .aborted => true | some (.reconstructed v) => decide (v ≠ s) | _ => false

/-- Crossing predicate of the 6-node hexagon: only edge `(1, 2)` crosses copies `A` and `B`. -/
@[expose] def hexCross (i j : Fin 3) : Bool := decide ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))

/-- Neighbor of node `(i, b)` of role `j` in the 6-node hexagon. -/
@[expose] def hexNbr (u : Fin 3 × Bool) (j : Fin 3) : Fin 3 × Bool :=
  (j, xor u.2 (hexCross u.1 j))

/-- Copy (`false` = `A`, `true` = `B`) assigned to honest party `i != c` when `c` is corrupt. -/
@[expose] def viewCopy : Fin 3 → Fin 3 → Bool
  | ⟨2, _⟩, _ => false | ⟨1, _⟩, _ => true | ⟨0, _⟩, i => decide (i = 2)

/-- First honest party distinct from corrupt party `c`. -/
@[expose] def hon0 : Fin 3 → Fin 3 | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0

/-- Second honest party distinct from corrupt party `c`. -/
@[expose] def hon1 : Fin 3 → Fin 3 | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1

/-- First honest hexagon node when `c` is corrupt. -/
@[expose] def honNode0 (c : Fin 3) : Fin 3 × Bool := (hon0 c, viewCopy c (hon0 c))

/-- Second honest hexagon node when `c` is corrupt. -/
@[expose] def honNode1 (c : Fin 3) : Fin 3 × Bool := (hon1 c, viewCopy c (hon1 c))

/-- The four hexagon nodes simulated internally by the environment when `c` is corrupt. -/
@[expose] def simNode : Fin 3 → Fin 4 → Fin 3 × Bool
  | ⟨2, _⟩ => mkFin4 (2, false) (0, true) (1, true) (2, true)
  | ⟨1, _⟩ => mkFin4 (0, false) (1, false) (2, false) (1, true)
  | ⟨0, _⟩ => mkFin4 (0, false) (2, false) (0, true) (1, true)

/-- Inverse lookup from a hexagon node `u` to its index in `simNode c`. -/
@[expose] def simIdx (c : Fin 3) (u : Fin 3 × Bool) : Option (Fin 4) :=
  if u = simNode c 0 then some 0 else if u = simNode c 1 then some 1
  else if u = simNode c 2 then some 2 else if u = simNode c 3 then some 3 else none

/-- State of all six nodes in the hexagon `0_A - 1_A - 2_B - 0_B - 1_B - 2_A - 0_A`. -/
structure HexState (PartyState : Type) : Type where
  /-- Node `0_A` (dealer with secret `s0`). -/
  p0A : PartyState
  /-- Node `1_A`. -/
  p1A : PartyState
  /-- Node `2_A`. -/
  p2A : PartyState
  /-- Node `0_B` (dealer with secret `s1`). -/
  p0B : PartyState
  /-- Node `1_B`. -/
  p1B : PartyState
  /-- Node `2_B`. -/
  p2B : PartyState

/-- Look up node `(i, b)` in a `HexState`. -/
@[expose] def HexState.get {PartyState : Type} (h : HexState PartyState) :
    Fin 3 × Bool → PartyState
  | (⟨0, _⟩, false) => h.p0A | (⟨1, _⟩, false) => h.p1A | (⟨2, _⟩, false) => h.p2A
  | (⟨0, _⟩, true) => h.p0B  | (⟨1, _⟩, true) => h.p1B  | (⟨2, _⟩, true) => h.p2B

/-- Extract the four simulated nodes from a `HexState` for corrupt party `c`. -/
@[expose] def extractSim {PartyState : Type} (c : Fin 3) (h : HexState PartyState) :
    Fin 4 → PartyState :=
  mkFin4 (h.get (simNode c 0)) (h.get (simNode c 1)) (h.get (simNode c 2)) (h.get (simNode c 3))

/-- Reconstruct the real `PlainVSSState` aligned with hexagon state `h` for corrupt party `c`. -/
@[expose] def mkRealState {PartyState Msg : Type} (c : Fin 3) (s_c : PartyState) (r : ℕ)
    (dealt : Bool) (opened : Fin 3 → Bool) (h : HexState PartyState) :
    PlainVSSState PartyState Msg where
  parties := mkFin3
    (if (0 : Fin 3) = c then s_c else h.get (0, viewCopy c 0))
    (if (1 : Fin 3) = c then s_c else h.get (1, viewCopy c 1))
    (if (2 : Fin 3) = c then s_c else h.get (2, viewCopy c 2))
  round := r; dealt := dealt; opened := opened; injected := fun _ _ => none

/-- Canonical round-`r` inbox of hexagon node `u` in `HexState`. -/
@[expose] def hexInbox {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (r : ℕ) (h : HexState PartyState) (u : Fin 3 × Bool) (j : Fin 3) : Option Msg :=
  P.send r j (h.get (hexNbr u j)) u.1

/-- Canonical initialization of the 6-node hexagon (`0_A` deals `s0`, `0_B` deals `s1`). -/
@[expose] def hexInit {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (s₀ s₁ : S) (κ : ℕ) : ProbComp (HexState PartyState) := do
  let p0A ← P.initParty κ 0 >>= fun st => P.onDeal κ st s₀
  let p1A ← P.initParty κ 1; let p2A ← P.initParty κ 2
  let p0B ← P.initParty κ 0 >>= fun st => P.onDeal κ st s₁
  let p1B ← P.initParty κ 1; let p2B ← P.initParty κ 2
  return ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩

/-- One synchronous round of the 6-node hexagon at round `r`. -/
@[expose] def hexStep {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (κ r : ℕ) (h : HexState PartyState) : ProbComp (HexState PartyState) := do
  let p0A ← P.step κ r 0 h.p0A (hexInbox P r h (0, false))
  let p1A ← P.step κ r 1 h.p1A (hexInbox P r h (1, false))
  let p2A ← P.step κ r 2 h.p2A (hexInbox P r h (2, false))
  let p0B ← P.step κ r 0 h.p0B (hexInbox P r h (0, true))
  let p1B ← P.step κ r 1 h.p1B (hexInbox P r h (1, true))
  let p2B ← P.step κ r 2 h.p2B (hexInbox P r h (2, true))
  return ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩

/-- Run `k` synchronous hexagon rounds starting from round `r`. -/
@[expose] def hexRounds {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (κ : ℕ) : ℕ → ℕ → HexState PartyState → ProbComp (HexState PartyState)
  | _, 0, h => pure h
  | r, k + 1, h => hexStep P κ r h >>= hexRounds P κ (r + 1) k

/-- Apply `.openReq` to all six hexagon nodes independently. -/
@[expose] def hexOpen {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (κ : ℕ) (h : HexState PartyState) : ProbComp (HexState PartyState) := do
  let p0A ← P.onOpen κ 0 h.p0A; let p1A ← P.onOpen κ 1 h.p1A; let p2A ← P.onOpen κ 2 h.p2A
  let p0B ← P.onOpen κ 0 h.p0B; let p1B ← P.onOpen κ 1 h.p1B; let p2B ← P.onOpen κ 2 h.p2B
  return ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩

/-- Post-initialization hexagon execution returning final hexagon state `h3`. -/
@[expose] def hexAfterInit {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (κ : ℕ) (h₀ : HexState PartyState) : ProbComp (HexState PartyState) := do
  let h₁ ← hexRounds P κ 0 P.dealRounds h₀
  let h₂ ← hexOpen P κ h₁
  hexRounds P κ P.dealRounds P.openRounds h₂

/-- Canonical 6-node hexagon experiment returning final poll outputs `(out1, out2)`. -/
@[expose] def hexGame {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (s₀ s₁ : S) (κ : ℕ) : ProbComp (Option (VSSOutput S) × Option (VSSOutput S)) := do
  let h₀ ← hexInit P s₀ s₁ κ
  let h₃ ← hexAfterInit P κ h₀
  return (P.output 1 h₃.p1A, P.output 2 h₃.p2B)

/-- Honest-receiver termination probability of party `1` in the `C = {2}` hexagon execution. -/
@[expose] noncomputable def PlainVSSProtocol.termProb1 {S PartyState Msg : Type}
    (P : PlainVSSProtocol S PartyState Msg) (s₀ s₁ : S) (κ : ℕ) : ℝ≥0 :=
  Game.succProbability ((fun p => vssIsTerminal p.1) <$> hexGame P s₀ s₁ κ).eval

/-- Honest-receiver termination probability of party `2` in the `C = {1}` hexagon execution. -/
@[expose] noncomputable def PlainVSSProtocol.termProb2 {S PartyState Msg : Type}
    (P : PlainVSSProtocol S PartyState Msg) (s₀ s₁ : S) (κ : ℕ) : ℝ≥0 :=
  Game.succProbability ((fun p => vssIsTerminal p.2) <$> hexGame P s₀ s₁ κ).eval

/-! ### Single-corrupt-party hexagon environments and call budgets -/

/-- Exact external query count `5 * (P.dealRounds + P.openRounds) + 4` of each hexagon env. -/
@[expose] def hexEnvExtQueries {S PartyState Msg : Type}
    (P : PlainVSSProtocol S PartyState Msg) : ℕ :=
  5 * (P.dealRounds + P.openRounds) + 4

/-- Uniform total-call budget (external queries + private samples) for all three hexagon envs. -/
@[expose] def hexEnvCalls (R bInit bDeal bOpen bStep : ℕ) : ℕ :=
  5 * R + 4 + 4 * bInit + 2 * bDeal + 4 * bOpen + 4 * R * bStep

/-- Polynomial total-call budget of all three hexagon environments. -/
@[expose] noncomputable def hexEnvPoly (R : ℕ) (pInit pDeal pOpen pStep : Polynomial ℕ) :
    Polynomial ℕ :=
  Polynomial.C (5 * R + 4) + 4 * pInit + 2 * pDeal + 4 * pOpen + Polynomial.C (4 * R) * pStep

/-- Inbox reconstructed by the environment for simulated node `u` in round `r`. -/
@[expose] def simInbox {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (c : Fin 3) (r : ℕ) (sim : Fin 4 → PartyState) (m0 m1 : Option Msg)
    (u : Fin 3 × Bool) (j : Fin 3) : Option Msg :=
  let v := hexNbr u j
  if v = honNode0 c then m0 else if v = honNode1 c then m1
  else match simIdx c v with | some k => P.send r v.1 (sim k) u.1 | none => none

/-- Message sent by simulated corrupt copy `hexNbr hon c` to honest node `hon`. -/
@[expose] def simMsgToHon {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (c : Fin 3) (r : ℕ) (sim : Fin 4 → PartyState) (hon : Fin 3 × Bool) : Option Msg :=
  match simIdx c (hexNbr hon c) with | some k => P.send r c (sim k) hon.1 | none => none

/-- Initialize a single simulated hexagon node `u` (applying `onDeal` if `u.1 = 0`). -/
@[expose] def initSimNode {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (s₀ s₁ : S) (κ : ℕ) (u : Fin 3 × Bool) : ProbComp PartyState := do
  let st ← P.initParty κ u.1
  if u.1 = 0 then P.onDeal κ st (if u.2 then s₁ else s₀) else pure st

/-- Initialize all four simulated hexagon nodes for corrupt party `c`. -/
@[expose] def initSim4 {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (s₀ s₁ : S) (κ : ℕ) (c : Fin 3) : ProbComp (Fin 4 → PartyState) := do
  let a0 ← initSimNode P s₀ s₁ κ (simNode c 0); let a1 ← initSimNode P s₀ s₁ κ (simNode c 1)
  let a2 ← initSimNode P s₀ s₁ κ (simNode c 2); let a3 ← initSimNode P s₀ s₁ κ (simNode c 3)
  return mkFin4 a0 a1 a2 a3

/-- Advance all four simulated hexagon nodes through round `r`. -/
@[expose] def stepSim4 {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (c : Fin 3) (κ r : ℕ) (sim : Fin 4 → PartyState) (m0 m1 : Option Msg) :
    ProbComp (Fin 4 → PartyState) := do
  let a0 ← P.step κ r (simNode c 0).1 (sim 0) (simInbox P c r sim m0 m1 (simNode c 0))
  let a1 ← P.step κ r (simNode c 1).1 (sim 1) (simInbox P c r sim m0 m1 (simNode c 1))
  let a2 ← P.step κ r (simNode c 2).1 (sim 2) (simInbox P c r sim m0 m1 (simNode c 2))
  let a3 ← P.step κ r (simNode c 3).1 (sim 3) (simInbox P c r sim m0 m1 (simNode c 3))
  return mkFin4 a0 a1 a2 a3

/-- Apply `.openReq` to all four simulated hexagon nodes. -/
@[expose] def openSim4 {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (c : Fin 3) (κ : ℕ) (sim : Fin 4 → PartyState) : ProbComp (Fin 4 → PartyState) := do
  let a0 ← P.onOpen κ (simNode c 0).1 (sim 0); let a1 ← P.onOpen κ (simNode c 1).1 (sim 1)
  let a2 ← P.onOpen κ (simNode c 2).1 (sim 2); let a3 ← P.onOpen κ (simNode c 3).1 (sim 3)
  return mkFin4 a0 a1 a2 a3

/-- Extract message payload from a routed network reply. -/
@[expose] def extractNetMsg {S Msg : Type} :
    RoutedNetR (VSSOutput S) (PlainVSSNetR Msg) → Option Msg
  | .inr (.msg m) => m | _ => none

/-- Environment sub-program executing one synchronous hexagon round `r` for corrupt party `c`. -/
@[expose] def hexRoundProg {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (c : Fin 3) (κ r : ℕ) (sim : Fin 4 → PartyState) :
    ProbOracleComp (PlainVSSSpec S Msg) (Fin 4 → PartyState) := do
  let r0 ← queryAdv (.inr (.readMsg (hon0 c) c))
  let r1 ← queryAdv (.inr (.readMsg (hon1 c) c))
  let _ ← queryAdv (.inr (.injectMsg c (hon0 c) (simMsgToHon P c r sim (honNode0 c))))
  let _ ← queryAdv (.inr (.injectMsg c (hon1 c) (simMsgToHon P c r sim (honNode1 c))))
  let _ ← queryAdv (.inr .advanceRound)
  ProbOracleComp.sample (stepSim4 P c κ r sim (extractNetMsg r0) (extractNetMsg r1))

/-- Environment sub-program running `k` synchronous hexagon rounds starting from round `r`. -/
@[expose] def hexRoundsProg {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (c : Fin 3) (κ : ℕ) : ℕ → ℕ → (Fin 4 → PartyState) →
    ProbOracleComp (PlainVSSSpec S Msg) (Fin 4 → PartyState)
  | _, 0, sim => pure sim
  | r, k + 1, sim => hexRoundProg P c κ r sim >>= hexRoundsProg P c κ (r + 1) k

/-- Environment sub-program opening honest parties and all four simulated nodes. -/
@[expose] def hexOpenProg {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (c : Fin 3) (κ : ℕ) (sim : Fin 4 → PartyState) :
    ProbOracleComp (PlainVSSSpec S Msg) (Fin 4 → PartyState) := do
  let _ ← queryParty (hon0 c) .openReq
  let _ ← queryParty (hon1 c) .openReq
  ProbOracleComp.sample (openSim4 P c κ sim)

/-- Common post-deal body of the hexagon environment for corrupt party `c`. -/
@[expose] def hexBodyProg {S PartyState Msg : Type} (P : PlainVSSProtocol S PartyState Msg)
    (c : Fin 3) (s₀ s₁ : S) (κ : ℕ) : ProbOracleComp (PlainVSSSpec S Msg) Unit := do
  let sim₀ ← ProbOracleComp.sample (initSim4 P s₀ s₁ κ c)
  let sim₁ ← hexRoundsProg P c κ 0 P.dealRounds sim₀
  let sim₂ ← hexOpenProg P c κ sim₁
  let _ ← hexRoundsProg P c κ P.dealRounds P.openRounds sim₂
  return ()

/-- `C = {2}` validity-attack environment (honest dealer `0` deals `s0`). -/
@[expose] def hexBadC2Env {S PartyState Msg : Type} [DecidableEq S]
    (P : PlainVSSProtocol S PartyState Msg) (s₀ s₁ : S) : PlainVSSEnv S Msg := fun κ _ => do
  let _ ← queryParty 0 (.deal s₀); hexBodyProg P 2 s₀ s₁ κ
  vssIsInvalidTerminal s₀ <$> queryParty 1 .poll

/-- `C = {1}` validity-attack environment (honest dealer `0` deals `s1`). -/
@[expose] def hexBadC1Env {S PartyState Msg : Type} [DecidableEq S]
    (P : PlainVSSProtocol S PartyState Msg) (s₀ s₁ : S) : PlainVSSEnv S Msg := fun κ _ => do
  let _ ← queryParty 0 (.deal s₁); hexBodyProg P 1 s₀ s₁ κ
  vssIsInvalidTerminal s₁ <$> queryParty 2 .poll

/-- `C = {0}` dealer-equivocation environment (corrupt dealer `0`). -/
@[expose] def hexSplitC0Env {S PartyState Msg : Type} [DecidableEq S]
    (P : PlainVSSProtocol S PartyState Msg) (s₀ s₁ : S) : PlainVSSEnv S Msg := fun κ _ => do
  hexBodyProg P 0 s₀ s₁ κ
  let o₁ ← queryParty 1 .poll; let o₂ ← queryParty 2 .poll
  return decide (o₁ = some (.reconstructed s₀) ∧ o₂ = some (.reconstructed s₁))

/-- Termination-measurement environment for `C = {2}` (honest dealer `0` dealing `s0`). -/
@[expose] def hexTermC2Env {S PartyState Msg : Type}
    (P : PlainVSSProtocol S PartyState Msg) (s₀ s₁ : S) : PlainVSSEnv S Msg := fun κ _ => do
  let _ ← queryParty 0 (.deal s₀); hexBodyProg P 2 s₀ s₁ κ; vssIsTerminal <$> queryParty 1 .poll

/-- Termination-measurement environment for `C = {1}` (honest dealer `0` dealing `s1`). -/
@[expose] def hexTermC1Env {S PartyState Msg : Type}
    (P : PlainVSSProtocol S PartyState Msg) (s₀ s₁ : S) : PlainVSSEnv S Msg := fun κ _ => do
  let _ ← queryParty 0 (.deal s₁); hexBodyProg P 1 s₀ s₁ κ; vssIsTerminal <$> queryParty 2 .poll

/-- Concrete `UCTest` bundle for `hexBadC2Env` at `C = {2}`. -/
@[expose] def hexBadC2Test {S PartyState Msg : Type} [DecidableEq S]
    (P : PlainVSSProtocol S PartyState Msg) (s₀ s₁ : S) (z : List Bool := []) :
    PlainVSSTest S Msg := ⟨{2}, hexBadC2Env P s₀ s₁, z⟩

/-- Concrete `UCTest` bundle for `hexBadC1Env` at `C = {1}`. -/
@[expose] def hexBadC1Test {S PartyState Msg : Type} [DecidableEq S]
    (P : PlainVSSProtocol S PartyState Msg) (s₀ s₁ : S) (z : List Bool := []) :
    PlainVSSTest S Msg := ⟨{1}, hexBadC1Env P s₀ s₁, z⟩

/-- Concrete `UCTest` bundle for `hexSplitC0Env` at `C = {0}`. -/
@[expose] def hexSplitC0Test {S PartyState Msg : Type} [DecidableEq S]
    (P : PlainVSSProtocol S PartyState Msg) (s₀ s₁ : S) (z : List Bool := []) :
    PlainVSSTest S Msg := ⟨{0}, hexSplitC0Env P s₀ s₁, z⟩

/-! ### Query and total-call budgets for the hexagon environments -/

section QueryBudgets

variable {S PartyState Msg : Type}

private theorem isExtQueryBounded_sample {ι : Type} {spec : ι → Type} {α : Type}
    (p : ProbComp α) :
    ProbOracleComp.IsQueryBounded (ProbOracleComp.sample (spec := spec) p) 0 := by
  induction p using OracleComp.induction with
  | pure a => exact .pure a 0
  | query_bind k cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.sample_bind]
    exact ((OracleComp.IsCostBounded.query (Sum.inl k)).mono (by simp)).bind fun a => ih a

private theorem isCostBounded_hexBodyProg
    {cost : (ℕ ⊕ ((Fin 3 × VSSInput S) ⊕ RoutedNetQ 3 (VSSInput S) (PlainVSSNetQ Msg))) → ℕ}
    (hQ : ∀ q, cost (.inr q) ≤ 1)
    {P : PlainVSSProtocol S PartyState Msg} {c : Fin 3} {s₀ s₁ : S} {κ bI bO bS : ℕ}
    (hInit : OracleComp.IsCostBounded cost
      (ProbOracleComp.sample (spec := PlainVSSSpec S Msg) (initSim4 P s₀ s₁ κ c)) bI)
    (hOpen : ∀ sim, OracleComp.IsCostBounded cost
      (ProbOracleComp.sample (spec := PlainVSSSpec S Msg) (openSim4 P c κ sim)) bO)
    (hStep : ∀ r sim m0 m1, OracleComp.IsCostBounded cost
      (ProbOracleComp.sample (spec := PlainVSSSpec S Msg) (stepSim4 P c κ r sim m0 m1)) bS) :
    OracleComp.IsCostBounded cost (hexBodyProg P c s₀ s₁ κ)
      (5 * (P.dealRounds + P.openRounds) + 2 + bI + bO + (P.dealRounds + P.openRounds) * bS) := by
  have hq : ∀ q, OracleComp.IsCostBounded cost
      (ProbOracleComp.query (spec := PlainVSSSpec S Msg) q) 1 := fun q =>
    (OracleComp.IsCostBounded.query (Sum.inr q)).mono (hQ q)
  have hrounds : ∀ r k sim,
      OracleComp.IsCostBounded cost (hexRoundsProg P c κ r k sim) (k * (5 + bS)) := by
    intro r k; induction k generalizing r with
    | zero => exact fun _ => .pure _ _
    | succ k ih =>
      intro sim
      have h1 : OracleComp.IsCostBounded cost (hexRoundProg P c κ r sim) (5 + bS) :=
        ((hq _).bind fun _ => (hq _).bind fun _ => (hq _).bind fun _ => (hq _).bind fun _ =>
          (hq _).bind fun _ => hStep r sim _ _).mono (by omega)
      exact (h1.bind fun sim' => ih (r + 1) sim').mono (by ring_nf; omega)
  exact (hInit.bind fun sim₀ => (hrounds 0 P.dealRounds sim₀).bind fun sim₁ =>
    ((hq _).bind fun _ => (hq _).bind fun _ => hOpen sim₁).bind fun sim₂ =>
    (hrounds P.dealRounds P.openRounds sim₂).bind_pure).mono (by ring_nf; omega)

private theorem isQueryBounded_hexBodyProg_call {P : PlainVSSProtocol S PartyState Msg}
    {κ bInit bDeal bOpen bStep : ℕ} (hP : P.IsCallBounded κ bInit bDeal bOpen bStep)
    (c : Fin 3) (s₀ s₁ : S) :
    OracleComp.IsQueryBounded (hexBodyProg P c s₀ s₁ κ)
      (5 * (P.dealRounds + P.openRounds) + 2 + 4 * bInit + 2 * bDeal + 4 * bOpen +
        4 * (P.dealRounds + P.openRounds) * bStep) := by
  have hnode (u : Fin 3 × Bool) :
      (initSimNode P s₀ s₁ κ u).IsQueryBounded (bInit + if u.1 = 0 then bDeal else 0) :=
    (hP.initParty u.1).bind fun st => by
      by_cases h0 : u.1 = 0
      · simp only [h0, ↓reduceIte]; exact hP.onDeal st _
      · simp only [h0, ↓reduceIte]; exact .pure _ _
  have hinit4 : (initSim4 P s₀ s₁ κ c).IsQueryBounded (4 * bInit + 2 * bDeal) := by
    have hsum : (if (simNode c 0).1 = 0 then bDeal else 0) +
        (if (simNode c 1).1 = 0 then bDeal else 0) + (if (simNode c 2).1 = 0 then bDeal else 0) +
        (if (simNode c 3).1 = 0 then bDeal else 0) ≤ 2 * bDeal := by
      fin_cases c <;> simp [simNode, mkFin4] <;> omega
    exact ((hnode _).bind fun _ => (hnode _).bind fun _ => (hnode _).bind fun _ =>
      (hnode _).bind_pure).mono (by omega)
  have hopen4 (sim : Fin 4 → PartyState) : (openSim4 P c κ sim).IsQueryBounded (4 * bOpen) :=
    ((hP.onOpen _ _).bind fun _ => (hP.onOpen _ _).bind fun _ => (hP.onOpen _ _).bind fun _ =>
      (hP.onOpen _ _).bind_pure).mono (by omega)
  have hstep4 (r : ℕ) (sim : Fin 4 → PartyState) (m0 m1 : Option Msg) :
      (stepSim4 P c κ r sim m0 m1).IsQueryBounded (4 * bStep) :=
    ((hP.step _ _ _ _).bind fun _ => (hP.step _ _ _ _).bind fun _ =>
      (hP.step _ _ _ _).bind fun _ => (hP.step _ _ _ _).bind_pure).mono (by omega)
  exact (isCostBounded_hexBodyProg (fun _ => le_rfl) (Machine.isQueryBounded_sample hinit4)
    (fun sim => Machine.isQueryBounded_sample (hopen4 sim))
    (fun r sim m0 m1 => Machine.isQueryBounded_sample (hstep4 r sim m0 m1))).mono
      (by ring_nf; omega)

private theorem isExtQueryBounded_execQuery (q : (Fin 3 × VSSInput S) ⊕
    RoutedNetQ 3 (VSSInput S) (PlainVSSNetQ Msg)) :
    ProbOracleComp.IsQueryBounded (ProbOracleComp.query (spec := PlainVSSSpec S Msg) q) 1 :=
  (OracleComp.IsCostBounded.query (Sum.inr q)).mono (by simp)

/-- `hexBadC2Env` makes at most `hexEnvExtQueries P` external queries. -/
theorem isExtQueryBounded_hexBadC2Env [DecidableEq S] (P : PlainVSSProtocol S PartyState Msg)
    (s₀ s₁ : S) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (hexBadC2Env P s₀ s₁ κ z) (hexEnvExtQueries P) :=
  ((isExtQueryBounded_execQuery _).bind fun _ =>
    (isCostBounded_hexBodyProg (fun _ => le_rfl) (isExtQueryBounded_sample _)
      (fun _ => isExtQueryBounded_sample _) (fun _ _ _ _ => isExtQueryBounded_sample _)).bind
    fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (isExtQueryBounded_execQuery _)).mono
      (by simp only [hexEnvExtQueries]; omega)

/-- `hexBadC1Env` makes at most `hexEnvExtQueries P` external queries. -/
theorem isExtQueryBounded_hexBadC1Env [DecidableEq S] (P : PlainVSSProtocol S PartyState Msg)
    (s₀ s₁ : S) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (hexBadC1Env P s₀ s₁ κ z) (hexEnvExtQueries P) :=
  ((isExtQueryBounded_execQuery _).bind fun _ =>
    (isCostBounded_hexBodyProg (fun _ => le_rfl) (isExtQueryBounded_sample _)
      (fun _ => isExtQueryBounded_sample _) (fun _ _ _ _ => isExtQueryBounded_sample _)).bind
    fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (isExtQueryBounded_execQuery _)).mono
      (by simp only [hexEnvExtQueries]; omega)

/-- `hexSplitC0Env` makes at most `hexEnvExtQueries P` external queries. -/
theorem isExtQueryBounded_hexSplitC0Env [DecidableEq S] (P : PlainVSSProtocol S PartyState Msg)
    (s₀ s₁ : S) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (hexSplitC0Env P s₀ s₁ κ z) (hexEnvExtQueries P) :=
  ((isCostBounded_hexBodyProg (fun _ => le_rfl) (isExtQueryBounded_sample _)
      (fun _ => isExtQueryBounded_sample _) (fun _ _ _ _ => isExtQueryBounded_sample _)).bind
    fun _ => (isExtQueryBounded_execQuery _).bind fun _ =>
      (isExtQueryBounded_execQuery _).bind_pure).mono (by simp only [hexEnvExtQueries]; omega)

/-- Total-call budget of `hexBadC2Env` at security parameter `kappa`. -/
theorem isQueryBounded_hexBadC2Env [DecidableEq S] {P : PlainVSSProtocol S PartyState Msg}
    {κ bInit bDeal bOpen bStep : ℕ} (hP : P.IsCallBounded κ bInit bDeal bOpen bStep)
    (s₀ s₁ : S) (z : List Bool) :
    OracleComp.IsQueryBounded (hexBadC2Env P s₀ s₁ κ z)
      (hexEnvCalls (P.dealRounds + P.openRounds) bInit bDeal bOpen bStep) :=
  ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (isQueryBounded_hexBodyProg_call hP 2 s₀ s₁).bind fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)).mono
      (by simp only [hexEnvCalls]; omega)

/-- Total-call budget of `hexBadC1Env` at security parameter `kappa`. -/
theorem isQueryBounded_hexBadC1Env [DecidableEq S] {P : PlainVSSProtocol S PartyState Msg}
    {κ bInit bDeal bOpen bStep : ℕ} (hP : P.IsCallBounded κ bInit bDeal bOpen bStep)
    (s₀ s₁ : S) (z : List Bool) :
    OracleComp.IsQueryBounded (hexBadC1Env P s₀ s₁ κ z)
      (hexEnvCalls (P.dealRounds + P.openRounds) bInit bDeal bOpen bStep) :=
  ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (isQueryBounded_hexBodyProg_call hP 1 s₀ s₁).bind fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)).mono
      (by simp only [hexEnvCalls]; omega)

/-- Total-call budget of `hexSplitC0Env` at security parameter `kappa`. -/
theorem isQueryBounded_hexSplitC0Env [DecidableEq S] {P : PlainVSSProtocol S PartyState Msg}
    {κ bInit bDeal bOpen bStep : ℕ} (hP : P.IsCallBounded κ bInit bDeal bOpen bStep)
    (s₀ s₁ : S) (z : List Bool) :
    OracleComp.IsQueryBounded (hexSplitC0Env P s₀ s₁ κ z)
      (hexEnvCalls (P.dealRounds + P.openRounds) bInit bDeal bOpen bStep) :=
  ((isQueryBounded_hexBodyProg_call hP 0 s₀ s₁).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind_pure).mono (by simp only [hexEnvCalls]; omega)

private theorem eval_hexEnvPoly (R : ℕ) (pInit pDeal pOpen pStep : Polynomial ℕ) (κ : ℕ) :
    (hexEnvPoly R pInit pDeal pOpen pStep).eval κ =
      hexEnvCalls R (pInit.eval κ) (pDeal.eval κ) (pOpen.eval κ) (pStep.eval κ) := by
  simp only [hexEnvPoly, hexEnvCalls, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_ofNat]

/-- Polynomial call budget of `hexBadC2Env`. -/
theorem hexBadC2Env_polyBounded [DecidableEq S] {P : PlainVSSProtocol S PartyState Msg}
    {pInit pDeal pOpen pStep : Polynomial ℕ} (hP : P.IsPolyBounded pInit pDeal pOpen pStep)
    (s₀ s₁ : S) :
    (hexBadC2Env P s₀ s₁).PolyBounded
      (hexEnvPoly (P.dealRounds + P.openRounds) pInit pDeal pOpen pStep) := fun κ z => by
  rw [eval_hexEnvPoly]; exact isQueryBounded_hexBadC2Env (hP.atParam κ) s₀ s₁ z

/-- Polynomial call budget of `hexBadC1Env`. -/
theorem hexBadC1Env_polyBounded [DecidableEq S] {P : PlainVSSProtocol S PartyState Msg}
    {pInit pDeal pOpen pStep : Polynomial ℕ} (hP : P.IsPolyBounded pInit pDeal pOpen pStep)
    (s₀ s₁ : S) :
    (hexBadC1Env P s₀ s₁).PolyBounded
      (hexEnvPoly (P.dealRounds + P.openRounds) pInit pDeal pOpen pStep) := fun κ z => by
  rw [eval_hexEnvPoly]; exact isQueryBounded_hexBadC1Env (hP.atParam κ) s₀ s₁ z

/-- Polynomial call budget of `hexSplitC0Env`. -/
theorem hexSplitC0Env_polyBounded [DecidableEq S] {P : PlainVSSProtocol S PartyState Msg}
    {pInit pDeal pOpen pStep : Polynomial ℕ} (hP : P.IsPolyBounded pInit pDeal pOpen pStep)
    (s₀ s₁ : S) :
    (hexSplitC0Env P s₀ s₁).PolyBounded
      (hexEnvPoly (P.dealRounds + P.openRounds) pInit pDeal pOpen pStep) := fun κ z => by
  rw [eval_hexEnvPoly]; exact isQueryBounded_hexSplitC0Env (hP.atParam κ) s₀ s₁ z

end QueryBudgets

/-! ### Real-world hexagon coupling and execution identities -/

section RealCoupling

variable {S PartyState Msg : Type}

private theorem corruptRouter_plainVSS_init (P : PlainVSSProtocol S PartyState Msg)
    (κ : ℕ) (C : Finset (Fin 3)) :
    (corruptRouter C (P.toProtocol κ C)).init = do
      let s0 ← P.initParty κ 0; let s1 ← P.initParty κ 1; let s2 ← P.initParty κ 2
      return { parties := mkFin3 s0 s1 s2 } := rfl

private theorem mkRealState_parties_hon (c : Fin 3) (s_c : PartyState) (r : ℕ)
    (dealt : Bool) (opened : Fin 3 → Bool) (h : HexState PartyState)
    {i : Fin 3} (hi : i ≠ c) :
    (mkRealState (Msg := Msg) c s_c r dealt opened h).parties i = h.get (i, viewCopy c i) := by
  fin_cases c <;> fin_cases i <;> simp_all [mkRealState, mkFin3]

private theorem handle_plainVSS_readMsg (P : PlainVSSProtocol S PartyState Msg)
    (κ : ℕ) {c i : Fin 3} (hi : i ≠ c) (st : PlainVSSState PartyState Msg) :
    ((corruptRouter {c} (P.toProtocol κ {c})).handle (.inr (.inr (.readMsg i c)))).run st =
      pure (.inr (.msg (P.send st.round i (st.parties i) c)), st) := by
  have hmem : i ∉ ({c} : Finset (Fin 3)) ∧ c ∈ ({c} : Finset (Fin 3)) :=
    ⟨by simpa using hi, Finset.mem_singleton_self c⟩
  uc_norm [corruptRouter_handle_inr_inr]
  uc_norm [PlainVSSProtocol.toProtocol, StateT.run, hmem]

private theorem handle_plainVSS_injectMsg (P : PlainVSSProtocol S PartyState Msg)
    (κ : ℕ) {c j : Fin 3} (hj : j ≠ c) (m : Option Msg) (st : PlainVSSState PartyState Msg) :
    ((corruptRouter {c} (P.toProtocol κ {c})).handle (.inr (.inr (.injectMsg c j m)))).run st =
      pure (.inr .ack, { st with
        injected := Function.update st.injected c (Function.update (st.injected c) j m) }) := by
  have hmem : c ∈ ({c} : Finset (Fin 3)) ∧ j ∉ ({c} : Finset (Fin 3)) :=
    ⟨Finset.mem_singleton_self c, by simpa using hj⟩
  uc_norm [corruptRouter_handle_inr_inr]
  uc_norm [PlainVSSProtocol.toProtocol, StateT.run, hmem]

private theorem handle_plainVSS_advanceRound (P : PlainVSSProtocol S PartyState Msg)
    (κ : ℕ) (c : Fin 3) (st : PlainVSSState PartyState Msg) :
    ((corruptRouter {c} (P.toProtocol κ {c})).handle (.inr (.inr .advanceRound))).run st =
      (fun p => (.inr p.1, p.2)) <$> ProbOracleComp.sample (P.advanceRoundComp κ {c} st) := by
  uc_norm [corruptRouter_handle_inr_inr]

private theorem handle_plainVSS_openReq (P : PlainVSSProtocol S PartyState Msg)
    (κ : ℕ) {c i : Fin 3} (hi : i ≠ c) {st : PlainVSSState PartyState Msg}
    (hop : st.opened i = false) :
    ((corruptRouter {c} (P.toProtocol κ {c})).handle (.inl (i, .openReq))).run st =
      (fun si' => (none, { st with
        parties := Function.update st.parties i si'
        opened := Function.update st.opened i true })) <$>
        ProbOracleComp.sample (P.onOpen κ i (st.parties i)) := by
  have hni : i ∉ ({c} : Finset (Fin 3)) := by simpa using hi
  uc_norm [corruptRouter_handle_inl_of_notMem {c} _ hni, PlainVSSProtocol.toProtocol, StateT.run,
    hni, hop, bind_pure_comp]

private theorem handle_plainVSS_poll (P : PlainVSSProtocol S PartyState Msg)
    (κ : ℕ) {c i : Fin 3} (hi : i ≠ c) (st : PlainVSSState PartyState Msg) :
    ((corruptRouter {c} (P.toProtocol κ {c})).handle (.inl (i, .poll))).run st =
      pure (P.output i (st.parties i), st) := by
  have hni : i ∉ ({c} : Finset (Fin 3)) := by simpa using hi
  uc_norm [corruptRouter_handle_inl_of_notMem {c} _ hni, PlainVSSProtocol.toProtocol, StateT.run,
    hni]

private theorem handle_plainVSS_deal (P : PlainVSSProtocol S PartyState Msg)
    (κ : ℕ) {c : Fin 3} (h0 : (0 : Fin 3) ≠ c) (s : S) (s0 s1 s2 : PartyState) :
    ((corruptRouter {c} (P.toProtocol κ {c})).handle (.inl (0, .deal s))).run
        { parties := mkFin3 s0 s1 s2 } =
      (fun p0 => (none, { parties := Function.update (mkFin3 s0 s1 s2) 0 p0, dealt := true })) <$>
        ProbOracleComp.sample (P.onDeal κ s0 s) := by
  have hni : (0 : Fin 3) ∉ ({c} : Finset (Fin 3)) := by simpa using h0
  uc_norm [corruptRouter_handle_inl_of_notMem {c} _ hni, PlainVSSProtocol.toProtocol, StateT.run,
    hni, mkFin3, bind_pure_comp]

private theorem inboxOf_injected_eq_hexInbox (P : PlainVSSProtocol S PartyState Msg)
    (c : Fin 3) (s_c : PartyState) (r : ℕ) (dealt : Bool) (opened : Fin 3 → Bool)
    (h : HexState PartyState) {j : Fin 3} (hj : j ≠ c) :
    let st₀ : PlainVSSState PartyState Msg := mkRealState c s_c r dealt opened h
    let inj1 := Function.update st₀.injected c
      (Function.update (st₀.injected c) (hon0 c)
        (simMsgToHon P c r (extractSim c h) (honNode0 c)))
    let st₂ : PlainVSSState PartyState Msg := { st₀ with
      injected := Function.update inj1 c
        (Function.update (inj1 c) (hon1 c) (simMsgToHon P c r (extractSim c h) (honNode1 c))) }
    P.inboxOf {c} st₂ j = hexInbox P r h (j, viewCopy c j) := by
  funext i; fin_cases c <;> fin_cases j <;> fin_cases i <;>
    simp_all [PlainVSSProtocol.inboxOf, mkRealState, hon0, hon1, honNode0, honNode1,
      simMsgToHon, simIdx, simNode, extractSim, mkFin3, mkFin4, hexInbox, hexNbr, hexCross,
      viewCopy, HexState.get]

private theorem simInbox_eq_hexInbox (P : PlainVSSProtocol S PartyState Msg)
    (c : Fin 3) (r : ℕ) (h : HexState PartyState) (k : Fin 4) :
    simInbox P c r (extractSim c h) (P.send r (hon0 c) (h.get (honNode0 c)) c)
      (P.send r (hon1 c) (h.get (honNode1 c)) c) (simNode c k) = hexInbox P r h (simNode c k) := by
  funext j; fin_cases c <;> fin_cases k <;> fin_cases j <;>
    simp [simInbox, simIdx, simNode, extractSim, hon0, hon1, honNode0, honNode1,
      mkFin4, hexInbox, hexNbr, hexCross, viewCopy, HexState.get]

private theorem closeEval_hexRoundProg (P : PlainVSSProtocol S PartyState Msg)
    (c : Fin 3) (κ r : ℕ) (s_c : PartyState) (dealt : Bool) (opened : Fin 3 → Bool)
    (h : HexState PartyState) :
    Machine.closeEval ((corruptRouter {c} (P.toProtocol κ {c})).runFrom
        (hexRoundProg P c κ r (extractSim c h)) (mkRealState c s_c r dealt opened h)) =
      (hexStep P κ r h).eval.map fun h' =>
        (extractSim c h', mkRealState c s_c (r + 1) dealt opened h') := by
  have h0ne : hon0 c ≠ c := by fin_cases c <;> decide
  have h1ne : hon1 c ≠ c := by fin_cases c <;> decide
  have hinb0 := inboxOf_injected_eq_hexInbox P c s_c r dealt opened h h0ne
  have hinb1 := inboxOf_injected_eq_hexInbox P c s_c r dealt opened h h1ne
  have hsim := simInbox_eq_hexInbox P c r h
  uc_norm [hexRoundProg, handle_plainVSS_readMsg P κ h0ne, handle_plainVSS_readMsg P κ h1ne,
    handle_plainVSS_injectMsg P κ h0ne, handle_plainVSS_injectMsg P κ h1ne,
    handle_plainVSS_advanceRound P κ c, PlainVSSProtocol.advanceRoundComp,
    PlainVSSProtocol.stepPartyAt, extractNetMsg, stepSim4, hexStep,
    mkRealState_parties_hon c s_c r dealt opened h h0ne,
    mkRealState_parties_hon c s_c r dealt opened h h1ne]
  have hr : (mkRealState (Msg := Msg) c s_c r dealt opened h).round = r := rfl
  simp only [hr, show (hon0 c, viewCopy c (hon0 c)) = honNode0 c from rfl,
    show (hon1 c, viewCopy c (hon1 c)) = honNode1 c from rfl, hsim]
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;>
    (dsimp only [hon0, hon1] at hinb0 hinb1 ⊢
     simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte,
       mkRealState, simNode, extractSim, mkFin3, mkFin4, viewCopy, HexState.get] at hinb0 hinb1 ⊢
     rw [hinb0, hinb1]
     pmf_swap)

private theorem closeEval_hexRoundsProg (P : PlainVSSProtocol S PartyState Msg)
    (c : Fin 3) (κ r k : ℕ) (s_c : PartyState) (dealt : Bool) (opened : Fin 3 → Bool)
    (h : HexState PartyState) :
    Machine.closeEval ((corruptRouter {c} (P.toProtocol κ {c})).runFrom
        (hexRoundsProg P c κ r k (extractSim c h)) (mkRealState c s_c r dealt opened h)) =
      (hexRounds P κ r k h).eval.map fun h' =>
        (extractSim c h', mkRealState c s_c (r + k) dealt opened h') := by
  induction k generalizing r h with
  | zero => uc_norm [hexRoundsProg, hexRounds]
  | succ k ih =>
    uc_norm [hexRoundsProg, hexRounds, closeEval_hexRoundProg]
    refine congrArg (PMF.bind _) (funext fun h' => ?_)
    simpa only [Nat.add_assoc, Nat.add_comm 1 k] using ih (r + 1) h'

private theorem closeEval_hexOpenProg (P : PlainVSSProtocol S PartyState Msg)
    (c : Fin 3) (κ r : ℕ) (s_c : PartyState) (dealt : Bool) (h : HexState PartyState) :
    Machine.closeEval ((corruptRouter {c} (P.toProtocol κ {c})).runFrom
        (hexOpenProg P c κ (extractSim c h))
        (mkRealState c s_c r dealt (fun _ => false) h)) =
      (hexOpen P κ h).eval.map fun h' =>
        (extractSim c h',
          mkRealState c s_c r dealt
            (Function.update (Function.update (fun _ => false) (hon0 c) true) (hon1 c) true)
            h') := by
  have h0ne : hon0 c ≠ c := by fin_cases c <;> decide
  have h1ne : hon1 c ≠ c := by fin_cases c <;> decide
  have h10 : hon1 c ≠ hon0 c := by fin_cases c <;> decide
  uc_norm [hexOpenProg, handle_plainVSS_openReq P κ h0ne, handle_plainVSS_openReq P κ h1ne,
    mkRealState, Function.update_of_ne h10, openSim4, hexOpen]
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;>
    (simp only [hon0, hon1, simNode, extractSim, mkFin3, mkFin4, viewCopy, HexState.get,
       Fin.reduceEq, ↓reduceIte, decide_true, decide_false]
     pmf_swap
     congr 3; funext i; fin_cases i <;> rfl)

private theorem eval_exec_real_hex_poll (P : PlainVSSProtocol S PartyState Msg)
    (c : Fin 3) (κ : ℕ) (poll : ProbOracleComp (PlainVSSSpec S Msg) Bool)
    (f : HexState PartyState → Bool)
    (hpoll : ∀ s_c dealt opened h₃,
      (Machine.closeEval ((corruptRouter {c} (P.toProtocol κ {c})).runFrom poll
        (mkRealState c s_c (P.dealRounds + P.openRounds) dealt opened h₃))).map Prod.fst =
        PMF.pure (f h₃))
    (s_c : PartyState) (dealt : Bool) (h₀ : HexState PartyState) :
    (Machine.closeEval ((corruptRouter {c} (P.toProtocol κ {c})).runFrom
        (do
          let sim₁ ← hexRoundsProg P c κ 0 P.dealRounds (extractSim c h₀)
          let sim₂ ← hexOpenProg P c κ sim₁
          let _ ← hexRoundsProg P c κ P.dealRounds P.openRounds sim₂
          poll)
        (mkRealState c s_c 0 dealt (fun _ => false) h₀))).map Prod.fst =
      (f <$> hexAfterInit P κ h₀).eval := by
  uc_norm [hexAfterInit, closeEval_hexRoundsProg, closeEval_hexOpenProg, Nat.zero_add]
  exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
    congrArg (PMF.bind _) (funext fun h₃ => hpoll s_c dealt _ h₃)))

private theorem pmf_bind_swap2 {α β γ δ : Type} (p : PMF α) (q : PMF β) (r : PMF γ)
    (f : α → β → γ → PMF δ) :
    (p.bind fun a => q.bind fun b => r.bind fun c => f a b c) =
      (r.bind fun c => p.bind fun a => q.bind fun b => f a b c) := by
  conv_lhs => arg 2; ext a; rw [PMF.bind_comm]
  rw [PMF.bind_comm]

private theorem eval_exec_real_hex_c2 (P : PlainVSSProtocol S PartyState Msg)
    (s₀ s₁ : S) (pred : Option (VSSOutput S) → Bool) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 3 _ _) {2}
        (fun κ' _ => do
          let _ ← queryParty 0 (.deal s₀); hexBodyProg P 2 s₀ s₁ κ'
          pred <$> queryParty 1 .poll) κ z).eval =
      ((fun p => pred p.1) <$> hexGame P s₀ s₁ κ).eval := by
  have htail := eval_exec_real_hex_poll P 2 κ (pred <$> queryParty 1 .poll)
    (fun h₃ => pred (P.output 1 h₃.p1A))
    (fun s_c dealt opened h₃ => by
      uc_norm [handle_plainVSS_poll P κ (by decide : (1 : Fin 3) ≠ 2), mkRealState, mkFin3,
        viewCopy, HexState.get])
  rw [exec_dummyAdversary, Machine.run, Machine.link, corruptRouter_plainVSS_init]
  uc_norm [hexBodyProg, hexGame, hexInit, handle_plainVSS_deal P κ (by decide : (0 : Fin 3) ≠ 2),
    initSim4, initSimNode, simNode, mkFin3, mkFin4, Fin.reduceEq, ↓reduceIte, Bool.false_eq_true]
  trans ((P.initParty κ 0).eval.bind fun p0A₀ => (P.initParty κ 1).eval.bind fun p1A =>
      (P.initParty κ 2).eval.bind fun _ => (P.onDeal κ p0A₀ s₀).eval.bind fun p0A =>
      (P.initParty κ 2).eval.bind fun p2A => (P.initParty κ 0).eval.bind fun p0B₀ =>
      (P.onDeal κ p0B₀ s₁).eval.bind fun p0B => (P.initParty κ 1).eval.bind fun p1B =>
      (P.initParty κ 2).eval.bind fun p2B =>
      ((fun h₃ => pred (P.output 1 h₃.p1A)) <$>
        hexAfterInit P κ ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩).eval)
  · refine congrArg (PMF.bind _) (funext fun p0A₀ => congrArg (PMF.bind _) (funext fun p1A =>
      congrArg (PMF.bind _) (funext fun s_c => congrArg (PMF.bind _) (funext fun p0A =>
      congrArg (PMF.bind _) (funext fun p2A => congrArg (PMF.bind _) (funext fun p0B₀ =>
      congrArg (PMF.bind _) (funext fun p0B => congrArg (PMF.bind _) (funext fun p1B =>
      congrArg (PMF.bind _) (funext fun p2B => ?_)))))))))
    have hst : ({ parties := Function.update (mkFin3 p0A₀ p1A s_c) 0 p0A, dealt := true } :
        PlainVSSState PartyState Msg) =
        mkRealState 2 s_c 0 true (fun _ => false) ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩ := by
      congr 1; funext i; fin_cases i <;> rfl
    have h1 := htail s_c true ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩
    rw [← hst] at h1
    uc_norm [extractSim, simNode, mkFin4, HexState.get] at h1
    simpa only [Machine.closeEval, ProbComp.eval_map] using h1
  · simp only [PMF.bind_const, ProbComp.eval_map, PMF.map]
    refine congrArg (PMF.bind _) (funext fun p0A₀ => ?_)
    rw [PMF.bind_comm]; rfl

private theorem eval_exec_real_hex_c1 (P : PlainVSSProtocol S PartyState Msg)
    (s₀ s₁ : S) (pred : Option (VSSOutput S) → Bool) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 3 _ _) {1}
        (fun κ' _ => do
          let _ ← queryParty 0 (.deal s₁); hexBodyProg P 1 s₀ s₁ κ'
          pred <$> queryParty 2 .poll) κ z).eval =
      ((fun p => pred p.2) <$> hexGame P s₀ s₁ κ).eval := by
  have htail := eval_exec_real_hex_poll P 1 κ (pred <$> queryParty 2 .poll)
    (fun h₃ => pred (P.output 2 h₃.p2B))
    (fun s_c dealt opened h₃ => by
      uc_norm [handle_plainVSS_poll P κ (by decide : (2 : Fin 3) ≠ 1), mkRealState, mkFin3,
        viewCopy, HexState.get])
  rw [exec_dummyAdversary, Machine.run, Machine.link, corruptRouter_plainVSS_init]
  uc_norm [hexBodyProg, hexGame, hexInit, handle_plainVSS_deal P κ (by decide : (0 : Fin 3) ≠ 1),
    initSim4, initSimNode, simNode, mkFin3, mkFin4, Fin.reduceEq, ↓reduceIte, Bool.false_eq_true]
  let d0 := (P.initParty κ 0).eval.bind fun st => (P.onDeal κ st s₀).eval
  let d1 := (P.initParty κ 0).eval.bind fun st => (P.onDeal κ st s₁).eval
  let f (h₀ : HexState PartyState) :=
    ((fun h₃ => pred (P.output 2 h₃.p2B)) <$> hexAfterInit P κ h₀).eval
  trans ((P.initParty κ 0).eval.bind fun p0B₀ => (P.initParty κ 1).eval.bind fun _ =>
      (P.initParty κ 2).eval.bind fun p2B => (P.onDeal κ p0B₀ s₁).eval.bind fun p0B =>
      d0.bind fun p0A => (P.initParty κ 1).eval.bind fun p1A =>
      (P.initParty κ 2).eval.bind fun p2A => (P.initParty κ 1).eval.bind fun p1B =>
      f ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩)
  · simp only [d0, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun p0B₀ => congrArg (PMF.bind _) (funext fun s_c =>
      congrArg (PMF.bind _) (funext fun p2B => congrArg (PMF.bind _) (funext fun p0B =>
      congrArg (PMF.bind _) (funext fun p0A₀ => congrArg (PMF.bind _) (funext fun p0A =>
      congrArg (PMF.bind _) (funext fun p1A => congrArg (PMF.bind _) (funext fun p2A =>
      congrArg (PMF.bind _) (funext fun p1B => ?_)))))))))
    have hst : ({ parties := Function.update (mkFin3 p0B₀ s_c p2B) 0 p0B, dealt := true } :
        PlainVSSState PartyState Msg) =
        mkRealState 1 s_c 0 true (fun _ => false) ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩ := by
      congr 1; funext i; fin_cases i <;> rfl
    have h1 := htail s_c true ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩
    rw [← hst] at h1
    uc_norm [extractSim, simNode, mkFin4, HexState.get] at h1
    simpa only [Machine.closeEval, f, ProbComp.eval_map] using h1
  · simp only [PMF.bind_const]
    have hstep1 : ((P.initParty κ 0).eval.bind fun p0B₀ => (P.initParty κ 2).eval.bind fun p2B =>
        (P.onDeal κ p0B₀ s₁).eval.bind fun p0B => d0.bind fun p0A => (P.initParty κ 1).eval.bind
          fun p1A => (P.initParty κ 2).eval.bind fun p2A => (P.initParty κ 1).eval.bind fun p1B =>
          f ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩) =
        (d1.bind fun p0B => (P.initParty κ 2).eval.bind fun p2B => d0.bind fun p0A =>
          (P.initParty κ 1).eval.bind fun p1A => (P.initParty κ 2).eval.bind fun p2A =>
          (P.initParty κ 1).eval.bind fun p1B => f ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩) := by
      simp only [d1, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun p0B₀ => ?_); rw [PMF.bind_comm]
    rw [hstep1, pmf_bind_swap2]
    have hreorder : (d0.bind fun p0A => d1.bind fun p0B => (P.initParty κ 2).eval.bind fun p2B =>
        (P.initParty κ 1).eval.bind fun p1A => (P.initParty κ 2).eval.bind fun p2A =>
        (P.initParty κ 1).eval.bind fun p1B => f ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩) =
        (d0.bind fun p0A => (P.initParty κ 1).eval.bind fun p1A => (P.initParty κ 2).eval.bind
          fun p2A => d1.bind fun p0B => (P.initParty κ 1).eval.bind fun p1B =>
          (P.initParty κ 2).eval.bind fun p2B => f ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩) := by
      refine congrArg (PMF.bind _) (funext fun p0A => ?_); rw [pmf_bind_swap2]
      refine congrArg (PMF.bind _) (funext fun p1A => ?_); rw [pmf_bind_swap2]
      refine congrArg (PMF.bind _) (funext fun p2A => congrArg (PMF.bind _) (funext fun p0B => ?_))
      rw [PMF.bind_comm]
    rw [hreorder]; simp only [d0, d1, f, ProbComp.eval_map, PMF.map, PMF.bind_bind]; rfl

/-- Exact real-world execution law of `hexBadC2Env` (`C = {2}`) against `dummyAdversary`. -/
theorem eval_exec_real_hexBadC2Env [DecidableEq S] (P : PlainVSSProtocol S PartyState Msg)
    (s₀ s₁ : S) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 3 _ _) {2} (hexBadC2Env P s₀ s₁) κ z).eval =
      ((fun p => vssIsInvalidTerminal s₀ p.1) <$> hexGame P s₀ s₁ κ).eval :=
  eval_exec_real_hex_c2 P s₀ s₁ (vssIsInvalidTerminal s₀) κ z

/-- Exact real-world execution law of `hexTermC2Env` (`C = {2}`). -/
theorem eval_exec_real_hexTermC2Env (P : PlainVSSProtocol S PartyState Msg)
    (s₀ s₁ : S) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 3 _ _) {2} (hexTermC2Env P s₀ s₁) κ z).eval =
      ((fun p => vssIsTerminal p.1) <$> hexGame P s₀ s₁ κ).eval :=
  eval_exec_real_hex_c2 P s₀ s₁ vssIsTerminal κ z

/-- Exact real-world execution law of `hexBadC1Env` (`C = {1}`) against `dummyAdversary`. -/
theorem eval_exec_real_hexBadC1Env [DecidableEq S] (P : PlainVSSProtocol S PartyState Msg)
    (s₀ s₁ : S) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 3 _ _) {1} (hexBadC1Env P s₀ s₁) κ z).eval =
      ((fun p => vssIsInvalidTerminal s₁ p.2) <$> hexGame P s₀ s₁ κ).eval :=
  eval_exec_real_hex_c1 P s₀ s₁ (vssIsInvalidTerminal s₁) κ z

/-- Exact real-world execution law of `hexTermC1Env` (`C = {1}`). -/
theorem eval_exec_real_hexTermC1Env (P : PlainVSSProtocol S PartyState Msg)
    (s₀ s₁ : S) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 3 _ _) {1} (hexTermC1Env P s₀ s₁) κ z).eval =
      ((fun p => vssIsTerminal p.2) <$> hexGame P s₀ s₁ κ).eval :=
  eval_exec_real_hex_c1 P s₀ s₁ vssIsTerminal κ z

/-- Exact real-world execution law of `hexSplitC0Env` (`C = {0}`) against `dummyAdversary`. -/
theorem eval_exec_real_hexSplitC0Env [DecidableEq S] (P : PlainVSSProtocol S PartyState Msg)
    (s₀ s₁ : S) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 3 _ _) {0} (hexSplitC0Env P s₀ s₁) κ z).eval =
      ((fun p => decide (p.1 = some (.reconstructed s₀) ∧ p.2 = some (.reconstructed s₁))) <$>
        hexGame P s₀ s₁ κ).eval := by
  let poll : ProbOracleComp (PlainVSSSpec S Msg) Bool := do
    let o₁ ← queryParty 1 .poll; let o₂ ← queryParty 2 .poll
    return decide (o₁ = some (.reconstructed s₀) ∧ o₂ = some (.reconstructed s₁))
  let f (h₃ : HexState PartyState) :=
    decide (P.output 1 h₃.p1A = some (VSSOutput.reconstructed s₀) ∧
      P.output 2 h₃.p2B = some (VSSOutput.reconstructed s₁))
  have htail := eval_exec_real_hex_poll P 0 κ poll f (fun s_c dealt opened h₃ => by
    uc_norm [poll, f, handle_plainVSS_poll P κ (by decide : (1 : Fin 3) ≠ 0),
      handle_plainVSS_poll P κ (by decide : (2 : Fin 3) ≠ 0), mkRealState, mkFin3, viewCopy,
      HexState.get])
  rw [exec_dummyAdversary, Machine.run, Machine.link, corruptRouter_plainVSS_init]
  uc_norm [hexSplitC0Env, hexBodyProg, hexGame, hexInit, initSim4, initSimNode, simNode, mkFin3,
    mkFin4, Fin.reduceEq, ↓reduceIte, Bool.false_eq_true]
  let d0 := (P.initParty κ 0).eval.bind fun st => (P.onDeal κ st s₀).eval
  let d1 := (P.initParty κ 0).eval.bind fun st => (P.onDeal κ st s₁).eval
  let tail (h₀ : HexState PartyState) := (f <$> hexAfterInit P κ h₀).eval
  trans ((P.initParty κ 0).eval.bind fun _ => (P.initParty κ 1).eval.bind fun p1A =>
      (P.initParty κ 2).eval.bind fun p2B => d0.bind fun p0A => (P.initParty κ 2).eval.bind
      fun p2A => d1.bind fun p0B => (P.initParty κ 1).eval.bind fun p1B =>
      tail ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩)
  · simp only [d0, d1, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun s_c => congrArg (PMF.bind _) (funext fun p1A =>
      congrArg (PMF.bind _) (funext fun p2B => congrArg (PMF.bind _) (funext fun p0A₀ =>
      congrArg (PMF.bind _) (funext fun p0A => congrArg (PMF.bind _) (funext fun p2A =>
      congrArg (PMF.bind _) (funext fun p0B₀ => congrArg (PMF.bind _) (funext fun p0B =>
      congrArg (PMF.bind _) (funext fun p1B => ?_)))))))))
    have hst : ({ parties := mkFin3 s_c p1A p2B } : PlainVSSState PartyState Msg) =
        mkRealState 0 s_c 0 false (fun _ => false) ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩ := by
      congr 1
    have h1 := htail s_c false ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩
    rw [← hst] at h1
    uc_norm [poll, extractSim, simNode, mkFin4, HexState.get] at h1
    simpa only [Machine.closeEval, tail, ProbComp.eval_map] using h1
  · rw [PMF.bind_const, pmf_bind_swap2]
    have hreorder : (d0.bind fun p0A => (P.initParty κ 1).eval.bind fun p1A =>
        (P.initParty κ 2).eval.bind fun p2B => (P.initParty κ 2).eval.bind fun p2A =>
        d1.bind fun p0B => (P.initParty κ 1).eval.bind fun p1B =>
        tail ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩) =
        (d0.bind fun p0A => (P.initParty κ 1).eval.bind fun p1A => (P.initParty κ 2).eval.bind
          fun p2A => d1.bind fun p0B => (P.initParty κ 1).eval.bind fun p1B =>
          (P.initParty κ 2).eval.bind fun p2B => tail ⟨p0A, p1A, p2A, p0B, p1B, p2B⟩) := by
      refine congrArg (PMF.bind _) (funext fun p0A => congrArg (PMF.bind _) (funext fun p1A => ?_))
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun p2A => ?_); rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun p0B => ?_); rw [PMF.bind_comm]
    rw [hreorder]; simp only [d0, d1, tail, f, ProbComp.eval_map, PMF.map, PMF.bind_bind]; rfl

end RealCoupling

end Cslib.Crypto.Protocols.UC

end
