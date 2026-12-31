/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.StringOT.Basic
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.Support

/-!
# Plain-Model UC Impossibility of Fixed-Length 1-out-of-2 String Oblivious Transfer

This module proves an adaptation and quantitative trade-off for plain-model Universal
Composability (UC) impossibility of 1-out-of-2 fixed-length string oblivious transfer
(`fotFixedLen len` in `CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT`), motivated by
Canetti-Fischlin (2001) and Canetti-Kushilevitz-Lindell (2003).

Building on `CslibFrontier.Crypto.Protocols.UC.Impossibility.StringOT.Basic` (which generalizes
`PlainSenderOT` in `ObliviousTransfer.lean` to arbitrary fixed string length `len : N -> N` and
arbitrary finite alternating round count `n : N`), we pair two dummy-adversary experiments:
1. **Corrupted-sender receiver privacy (`C = {0}`, `corruptStringOTSenderEnv`):** Honest receiver
   `1` submits `b`, and the environment runs honest sender steps on uniform `len k`-bit `(m0, m1)`.
   By `runFrom_fotFixedLen_corruptSender`, any simulator `S0` must commit its extracted pair
   `(m0*, m1*)` to `fotFixedLen` straight-line without knowing `b`.
2. **Corrupted-receiver straight-line attack (`C = {1}`, `corruptStringOTReceiverEnv`):** Running
   `S0` once (zero rewinding) against `fotFixedLenSenderView (len k)` while relaying messages to
   honest sender `0` recovers the submitted pair `senderMsgs`. In the real world (`C = {1}`), this
   matches the `C = {0}` ideal transcript law and recovers both strings with probability at least
   `Pr[ideal_0(false)] + Pr[ideal_0(true)] - 1`. In the ideal world (`C = {1}`), sender privacy
   limits any simulator `S1` to probability at most `2 ^ (-len k)`.

## Model and scope

Original formalization in the library's call-bounded, static-corruption, pull-based UC model (not
the full ITM-based theorems of [CanettiFischlin2001] or Canetti-Kushilevitz-Lindell 2003):
- `PlainStringOT n` fixes `n` alternating receiver-then-sender exchanges plus an initial sender
  message `InitMsg`, independent local states, and no shared setup; data-dependent round counts
  and non-alternating schedules are out of scope.
- `Realizes` fixes `S k C` before the environment; environment-dependent simulators and rewinding
  simulators in standalone security are not ruled out.
- `OracleComp.IsQueryBounded` / `PolyBounded` count oracle queries and private samples (charging
  `1` per `BitString.uniformBits` draw) with unbounded local computation; computational
  polynomial-time ITM UC impossibility is not claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.honestStringOTRounds`,
  `Cslib.Crypto.Protocols.UC.honestStringOTEnv`,
  `Cslib.Crypto.Protocols.UC.simOTStep`,
  `Cslib.Crypto.Protocols.UC.corruptSenderRounds`,
  `Cslib.Crypto.Protocols.UC.corruptStringOTSenderEnv`,
  `Cslib.Crypto.Protocols.UC.corruptReceiverRounds`,
  `Cslib.Crypto.Protocols.UC.corruptStringOTReceiverEnv`: completeness and attack environments.
* `Cslib.Crypto.Protocols.UC.simTranscriptRounds`,
  `Cslib.Crypto.Protocols.UC.simulatedOTTranscript`,
  `Cslib.Crypto.Protocols.UC.senderViewReceiverOutput`,
  `Cslib.Crypto.Protocols.UC.corruptReceiverNetRounds`: shared transcript and network reduction.
* `Cslib.Crypto.Protocols.UC.trivialPlainStringOT`: 2-message receiver-then-sender witness scheme.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_honestStringOTEnv`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_simOTStep`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_corruptStringOTSenderEnv`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_corruptStringOTReceiverEnv`: pointwise call budgets.
* `Cslib.Crypto.Protocols.UC.eval_exec_honestStringOTEnv`,
  `Cslib.Crypto.Protocols.UC.eval_exec_real_corruptStringOTSenderEnv`,
  `Cslib.Crypto.Protocols.UC.exec_ideal_corruptStringOTSenderEnv_eq`,
  `Cslib.Crypto.Protocols.UC.exec_real_corruptStringOTReceiverEnv_eq`: exact execution laws.
* `Cslib.Crypto.Protocols.UC.succProb_ideal_corruptSender_add_sub_one_le_real`,
  `Cslib.Crypto.Protocols.UC.succProb_exec_fotFixedLen_corruptReceiverEnv_le`: extraction lower
  bound and ideal `2 ^ (-len k)` upper bound.
* `Cslib.Crypto.Protocols.UC.acceptProb_add_le_one_add_inv_two_pow_add_advantage`,
  `Cslib.Crypto.Protocols.UC.acceptProb_add_le_of_indistinguishableWithin_fotFixedLen`:
  quantitative plain-model trade-offs.
* `Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_fotFixedLen`,
  `Cslib.Crypto.Protocols.UC.not_realizesWithin_fotFixedLen`,
  `Cslib.Crypto.Protocols.UC.not_realizes_fotFixedLen_of_tendsto`,
  `Cslib.Crypto.Protocols.UC.not_realizes_fotFixedLen`,
  `Cslib.Crypto.Protocols.UC.not_realizes_fotFixedLen_of_perfectlyComplete`: concrete and
  asymptotic plain-model UC impossibility theorems for `fotFixedLen len`.
* `Cslib.Crypto.Protocols.UC.trivialPlainStringOT_senderBoundedAt`,
  `Cslib.Crypto.Protocols.UC.trivialPlainStringOT_perfectlyComplete`: witness lemmas.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Section 4.
* R. Canetti, E. Kushilevitz, Y. Lindell, *On the Limitations of Universally Composable Two-Party
  Computation without Set-up Assumptions*, EUROCRYPT 2003.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open scoped NNReal

section Environments

variable {n : ℕ} {SState RState InitMsg RMsg SMsg : Type}

/-! ### 1. Honest completeness, corrupted-sender, and straight-line receiver environments -/

/-- Recursive honest relay loop for `k` remaining exchanges starting at round `j`. -/
@[expose] def honestStringOTRounds (k j : ℕ) (hjk : j + k = n) :
    ProbOracleComp (execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
      (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg))) Bool :=
  match k with
  | 0 => pure true
  | k + 1 => do
    let rj : Fin n := ⟨j, by omega⟩
    let rRep ← queryAdv (.inr (.readRecv rj))
    match rRep with
    | .inr (.recvMsg (some r)) =>
      let _ ← queryAdv (.inr (.deliverRecv rj r))
      let sRep ← queryAdv (.inr (.readSender rj))
      match sRep with
      | .inr (.senderMsg (some sm)) =>
        let _ ← queryAdv (.inr (.deliverSender rj sm))
        honestStringOTRounds k (j + 1) (by omega)
      | _ => pure false
    | _ => pure false

/-- Honest execution environment (`C = empty`) for `PlainStringOT n` against `dummyAdversary`. -/
@[expose] def honestStringOTEnv (len : ℕ → ℕ) (b : Bool) :
    Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
      (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg)) := fun κ _ => do
  let msgs ← ProbOracleComp.sample (sampleOTMessages (len κ))
  let _ ← queryParty 0 (.send msgs)
  let _ ← queryParty 1 (.choose b)
  let rInit ← queryAdv (.inr .readInit)
  match rInit with
  | .inr (.initMsg (some m)) =>
    let _ ← queryAdv (.inr (.deliverInit m))
    let ok ← honestStringOTRounds n 0 (Nat.zero_add n)
    if ok then
      let out ← queryParty 1 .query
      return decide (out = some (.delivered (msgs.select b)))
    else return false
  | _ => return false

/-- `honestStringOTEnv len b k z` makes at most `4 * n + 7` queries. -/
theorem isQueryBounded_honestStringOTEnv (len : ℕ → ℕ) (b : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded
      (honestStringOTEnv (n := n) (InitMsg := InitMsg) (RMsg := RMsg) (SMsg := SMsg) len b κ z)
      (4 * n + 7) := by
  have hrounds (k j : ℕ) (hjk : j + k = n) :
      OracleComp.IsQueryBounded
        (honestStringOTRounds (InitMsg := InitMsg) (RMsg := RMsg) (SMsg := SMsg) k j hjk)
        (4 * k) := by
    induction k generalizing j with
    | zero => exact .pure _ 0
    | succ k ih =>
      simp only [honestStringOTRounds]
      rw [show 4 * (k + 1) = 1 + (1 + (1 + (1 + 4 * k))) by omega]
      refine (OracleComp.IsCostBounded.query _).bind fun rRep => ?_
      rcases rRep with _ | ⟨_ | (_ | r) | _ | _⟩ <;> try exact .pure _ _
      refine (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun sRep => ?_
      rcases sRep with _ | ⟨_ | _ | (_ | sm) | _⟩ <;> try exact .pure _ _
      exact (OracleComp.IsCostBounded.query _).bind fun _ => ih (j + 1) (by omega)
  simp only [honestStringOTEnv]
  rw [show 4 * n + 7 = 2 + (1 + (1 + (1 + (1 + (4 * n + 1))))) by omega]
  refine (Machine.isQueryBounded_sample (sampleOTMessages_isQueryBounded (len κ))).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun rInit => ?_
  rcases rInit with _ | ⟨(_ | m) | _ | _ | _⟩ <;> try exact .pure _ _
  refine (OracleComp.IsCostBounded.query _).bind fun _ =>
    (hrounds n 0 (Nat.zero_add n)).bind fun ok => ?_
  cases ok
  · exact .pure _ _
  · exact (OracleComp.IsCostBounded.query _).bind_pure

private theorem mem_support_sampleOTMessages_length {l : ℕ} {msgs : OTMessages (List Bool)}
    (h : msgs ∈ (sampleOTMessages l).eval.support) :
    msgs.m₀.length = l ∧ msgs.m₁.length = l := by
  simp only [sampleOTMessages, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_uniformBits,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at h
  obtain ⟨m₀, hm₀, m₁, hm₁, rfl⟩ := h
  exact ⟨BitString.length_of_mem_support_uniformList hm₀,
    BitString.length_of_mem_support_uniformList hm₁⟩

private theorem eval_exec_dummy_eq
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
      (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg)))
    (κ : ℕ) (z : List Bool) :
    (exec (scheme.toProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter C (scheme.toProtocol len κ C)).runFrom (Z κ z) {})).eval := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have hi : (corruptRouter C (scheme.toProtocol len κ C)).init.eval =
      PMF.pure ({} : PlainStringOT.State SState RState InitMsg RMsg SMsg) := by
    change (pure ({} : PlainStringOT.State SState RState InitMsg RMsg SMsg) : ProbComp _).eval = _
    exact ProbComp.eval_pure _
  rw [hi]
  exact PMF.pure_bind _ _ |>.trans (by rw [ProbComp.eval_map, Machine.closeEval])

private theorem handle_plain_readRecv
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (j : Fin n)
    (st : PlainStringOT.State SState RState InitMsg RMsg SMsg)
    (hrr : st.recvRound = j.val + 1) :
    ((corruptRouter C (scheme.toProtocol len κ C)).handle (.inr (.inr (.readRecv j)))).run st =
      pure (.inr (.recvMsg st.recvPending), st) := by
  uc_norm [corruptRouter_handle_inr_inr]
  simp only [PlainStringOT.toProtocol, PlainStringOT.handleNet, StateT.run, hrr, ↓reduceIte]
  exact map_pure _ _

private theorem handle_plain_deliverRecv
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (j : Fin n) (stS : SState) (r : RMsg)
    (st : PlainStringOT.State SState RState InitMsg RMsg SMsg)
    (hs : st.senderSt = some stS) (hsr : st.senderRound = j.val)
    (hOK : (1 : Fin 2) ∈ C ∨ (st.recvRound = j.val + 1 ∧ st.recvPending = some r)) :
    ((corruptRouter C (scheme.toProtocol len κ C)).handle
      (.inr (.inr (.deliverRecv j r)))).run st =
      (fun ms => (.inr .ack, { st with senderOut := some ms.1, senderSt := some ms.2,
                                       senderRound := j.val + 1 })) <$>
        ProbOracleComp.sample (scheme.sendStep κ j stS r) := by
  uc_norm [corruptRouter_handle_inr_inr]
  rcases hOK with h1 | ⟨hrr, hrp⟩
  · simp only [PlainStringOT.toProtocol, PlainStringOT.handleNet, StateT.run, h0, hs, hsr, h1,
      beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte,
      true_or, bind_pure_comp]
    erw [Functor.map_map]
  · simp only [PlainStringOT.toProtocol, PlainStringOT.handleNet, StateT.run, h0, hs, hsr, hrr, hrp,
      beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_true, or_true,
      ↓reduceIte, bind_pure_comp]
    erw [Functor.map_map]

private theorem handle_plain_readSender
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (j : Fin n)
    (st : PlainStringOT.State SState RState InitMsg RMsg SMsg)
    (hsr : st.senderRound = j.val + 1) :
    ((corruptRouter C (scheme.toProtocol len κ C)).handle (.inr (.inr (.readSender j)))).run st =
      pure (.inr (.senderMsg st.senderOut), st) := by
  uc_norm [corruptRouter_handle_inr_inr]
  simp only [PlainStringOT.toProtocol, PlainStringOT.handleNet, StateT.run, hsr, ↓reduceIte]
  exact map_pure _ _

private theorem handle_plain_deliverSender
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (j : Fin n) (b : Bool) (sm : SMsg)
    (st : PlainStringOT.State SState RState InitMsg RMsg SMsg)
    (hc : st.recvChoice = some b) (ho : st.recvOut = none) (hrr : st.recvRound = j.val + 1)
    (hOK : (0 : Fin 2) ∈ C ∨ (st.senderRound = j.val + 1 ∧ st.senderOut = some sm)) :
    ((corruptRouter C (scheme.toProtocol len κ C)).handle
      (.inr (.inr (.deliverSender j sm)))).run st =
      (fun p => (.inr .ack, p.2)) <$> scheme.deliverToReceiver κ b (j.val + 1) (.inr sm) st := by
  uc_norm [corruptRouter_handle_inr_inr]
  rcases hOK with h0 | ⟨hsr, hso⟩
  · by_cases h : j.val + 1 < n <;>
      simp only [PlainStringOT.toProtocol, PlainStringOT.handleNet, StateT.run, hc, ho, hrr, h0, h,
        beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ↓reduceDIte,
        PlainStringOT.deliverToReceiver, bind_pure_comp] <;>
      (erw [Functor.map_map]; symm; erw [Functor.map_map]; rfl)
  · by_cases h : j.val + 1 < n <;>
      simp only [PlainStringOT.toProtocol, PlainStringOT.handleNet, StateT.run, hc, ho, hrr, hsr,
        hso, h, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_true,
        or_true, ↓reduceIte, ↓reduceDIte, PlainStringOT.deliverToReceiver, bind_pure_comp] <;>
      (erw [Functor.map_map]; symm; erw [Functor.map_map]; rfl)

private theorem eval_runFrom_bind_of_map_eq {ιE : Type} {E : ιE → Type} {α β γ : Type}
    {M : Machine OracleSpec.empty E} {a : ProbOracleComp E α}
    {k : α → ProbOracleComp E β} {s : M.State} {p : ProbComp γ} {f : γ → β}
    (h : (Prod.fst <$> Machine.closeProgram (M.runFrom (a >>= k) s)).eval = (f <$> p).eval) :
    (Machine.closeProgram (M.runFrom a s)).eval.bind
      (fun r => PMF.map Prod.fst (Machine.closeProgram (M.runFrom (k r.1) r.2)).eval) =
      p.eval.bind fun c => PMF.pure (f c) := by
  rw [ProbComp.eval_map, ProbComp.eval_map] at h
  erw [Machine.runFrom_bind, Machine.closeProgram_bind, ProbComp.eval_bind, PMF.map_bind] at h
  exact h.trans (by simp only [PMF.map, Function.comp_def])

private theorem handle_plain_send
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C)
    {msgs : OTMessages (List Bool)} (hmsgs : msgs ∈ (sampleOTMessages (len κ)).eval.support) :
    ((corruptRouter C (scheme.toProtocol len κ C)).handle (.inl (0, .send msgs))).run {} =
      (fun ms => (none, ({ senderInit := some ms.1, senderSt := some ms.2,
                           senderRound := 0, senderOut := none } :
        PlainStringOT.State SState RState InitMsg RMsg SMsg))) <$>
        ProbOracleComp.sample (scheme.sendInit κ msgs) := by
  have ⟨hl₀, hl₁⟩ := mem_support_sampleOTMessages_length hmsgs
  rw [corruptRouter_handle_inl_of_notMem _ _ h0]
  simp only [PlainStringOT.toProtocol, PlainStringOT.handleParty, StateT.run, hl₀, hl₁,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, h0]
  exact bind_pure_comp _ _

private theorem handle_plain_deliverInit_zero
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT 0 SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (b : Bool) (m : InitMsg)
    (st : PlainStringOT.State SState RState InitMsg RMsg SMsg)
    (hc : st.recvChoice = some b) (ho : st.recvOut = none) (hrr : st.recvRound = 0)
    (hr : st.recvSt = none) (hOK : (0 : Fin 2) ∈ C ∨ st.senderInit = some m) :
    ((corruptRouter C (scheme.toProtocol len κ C)).handle (.inr (.inr (.deliverInit m)))).run st =
      (fun out => (.inr .ack, { st with recvRound := 1, recvOut := some out })) <$>
        ProbOracleComp.sample (scheme.recvOut κ b none (.inl m)) := by
  uc_norm [corruptRouter_handle_inr_inr]
  rcases hOK with h0 | hsi
  · simp only [PlainStringOT.toProtocol, PlainStringOT.handleNet,
      PlainStringOT.deliverToReceiver, StateT.run, hc, ho, hrr, hr, h0,
      beq_self_eq_true, Bool.true_and, Nat.lt_irrefl, ↓reduceDIte, bind_pure_comp]
    erw [Functor.map_map]
  · simp only [PlainStringOT.toProtocol, PlainStringOT.handleNet,
      PlainStringOT.deliverToReceiver, StateT.run, hc, ho, hrr, hr, hsi,
      beq_self_eq_true, Bool.true_and, Bool.or_true, Nat.lt_irrefl, ↓reduceDIte, bind_pure_comp]
    erw [Functor.map_map]

private theorem handle_plain_deliverInit_succ
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    {k : ℕ} (scheme : PlainStringOT (k + 1) SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (b : Bool) (m : InitMsg)
    (st : PlainStringOT.State SState RState InitMsg RMsg SMsg)
    (hc : st.recvChoice = some b) (ho : st.recvOut = none) (hrr : st.recvRound = 0)
    (hr : st.recvSt = none) (hOK : (0 : Fin 2) ∈ C ∨ st.senderInit = some m) :
    ((corruptRouter C (scheme.toProtocol len κ C)).handle (.inr (.inr (.deliverInit m)))).run st =
      (fun rs => (.inr .ack, { st with recvSt := some rs.2, recvRound := 1,
                                       recvPending := some rs.1, recvOut := none })) <$>
        ProbOracleComp.sample (scheme.recvStep κ b ⟨0, Nat.succ_pos k⟩ none (.inl m)) := by
  uc_norm [corruptRouter_handle_inr_inr]
  rcases hOK with h0 | hsi
  · simp only [PlainStringOT.toProtocol, PlainStringOT.handleNet,
      PlainStringOT.deliverToReceiver, StateT.run, hc, ho, hrr, hr, h0,
      beq_self_eq_true, Bool.true_and, Nat.succ_pos, ↓reduceDIte, bind_pure_comp]
    erw [Functor.map_map]
  · simp only [PlainStringOT.toProtocol, PlainStringOT.handleNet,
      PlainStringOT.deliverToReceiver, StateT.run, hc, ho, hrr, hr, hsi,
      beq_self_eq_true, Bool.true_and, Bool.or_true, Nat.succ_pos, ↓reduceDIte, bind_pure_comp]
    erw [Functor.map_map]

private theorem handle_plain_query_recvOut
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C) (out : List Bool)
    (st : PlainStringOT.State SState RState InitMsg RMsg SMsg) (ho : st.recvOut = some out) :
    ((corruptRouter C (scheme.toProtocol len κ C)).handle (.inl (1, .query))).run st =
      pure (some (.delivered out), st) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ h1]
  simp only [PlainStringOT.toProtocol, PlainStringOT.handleParty, StateT.run, ho, Option.map_some,
    show (1 : Fin 2) ≠ 0 by decide, h1, ↓reduceIte]
  rfl

private theorem execMachine_fotFixedLen_init_eval
    (len : ℕ → ℕ) (S : PlainStringOTSim n InitMsg RMsg SMsg) (κ : ℕ) (C : Finset (Fin 2)) :
    (execMachine (fotFixedLen len).toProtocol S κ C).init.eval =
      (S κ C).init.eval.bind fun st => PMF.pure (st, ({ msgLen := len κ } : FixedLenOTState)) := by
  simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    fotFixedLen, IdealFunctionality.toProtocol, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]

private theorem eval_plain_deliverSender_zero
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C) (b : Bool)
    (msgs : OTMessages (List Bool)) (j : ℕ) (hj : j < n) (hl : ¬ (j + 1 < n))
    (sm : SMsg) (stR : RState) (st : PlainStringOT.State SState RState InitMsg RMsg SMsg)
    (hc : st.recvChoice = some b) (ho : st.recvOut = none) (hrr : st.recvRound = j + 1)
    (hr : st.recvSt = some stR)
    (hOK : (0 : Fin 2) ∈ C ∨ (st.senderRound = j + 1 ∧ st.senderOut = some sm)) :
    (Machine.closeProgram
      (((corruptRouter C (scheme.toProtocol len κ C)).handle
        (.inr (.inr (.deliverSender ⟨j, hj⟩ sm)))).run st)).eval.bind (fun a =>
      PMF.map Prod.fst (Machine.closeProgram
        ((corruptRouter C (scheme.toProtocol len κ C)).runFrom
          (queryParty 1 .query >>= fun out =>
            pure (decide (out = some (.delivered (msgs.select b))))) a.2)).eval) =
      (scheme.recvOut κ b (some stR) (.inr sm)).eval.bind
        fun out => PMF.pure (decide (out = msgs.select b)) := by
  have hds := handle_plain_deliverSender scheme len κ C ⟨j, hj⟩ b sm st hc ho hrr hOK
  uc_norm! [hds, PlainStringOT.deliverToReceiver, hr, hl]
  simp only [↓reduceDIte]
  uc_norm!
  refine congrArg (PMF.bind _) (_root_.funext fun out => ?_)
  have hq := handle_plain_query_recvOut scheme len κ C h1 out
    { st with recvSt := some stR, recvOut := some out, recvRound := j + 2 } rfl
  erw [hq]
  uc_norm!
  simp only [Option.some.injEq, OTOutput.delivered.injEq]

private theorem eval_plain_deliverSender_succ
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (b : Bool) (msgs : OTMessages (List Bool))
    (j : ℕ) (hj : j < n) (hl : j + 1 < n) (sm : SMsg) (stR : RState)
    (st : PlainStringOT.State SState RState InitMsg RMsg SMsg)
    (hc : st.recvChoice = some b) (ho : st.recvOut = none) (hrr : st.recvRound = j + 1)
    (hr : st.recvSt = some stR)
    (hOK : (0 : Fin 2) ∈ C ∨ (st.senderRound = j + 1 ∧ st.senderOut = some sm))
    (next : ProbOracleComp (execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
      (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg))) Bool)
    (tail : RMsg → RState → ProbComp (List Bool))
    (ht : ∀ rs' : RMsg × RState, (Prod.fst <$> Machine.closeProgram
      ((corruptRouter C (scheme.toProtocol len κ C)).runFrom
        (next >>= fun ok => if ok then queryParty 1 .query >>= fun out =>
          pure (decide (out = some (.delivered (msgs.select b)))) else pure false)
        { st with recvSt := some rs'.2, recvRound := j + 2,
                  recvPending := some rs'.1, recvOut := none })).eval =
      ((fun out => decide (out = msgs.select b)) <$> tail rs'.1 rs'.2).eval) :
    (Machine.closeProgram
      (((corruptRouter C (scheme.toProtocol len κ C)).handle
        (.inr (.inr (.deliverSender ⟨j, hj⟩ sm)))).run st)).eval.bind (fun a =>
      PMF.map Prod.fst (Machine.closeProgram
        ((corruptRouter C (scheme.toProtocol len κ C)).runFrom
          (next >>= fun ok => if ok then queryParty 1 .query >>= fun out =>
            pure (decide (out = some (.delivered (msgs.select b)))) else pure false) a.2)).eval) =
      (scheme.recvStep κ b ⟨j + 1, hl⟩ (some stR) (.inr sm)).eval.bind
        fun rs' => PMF.map (fun out => decide (out = msgs.select b)) (tail rs'.1 rs'.2).eval := by
  have hds := handle_plain_deliverSender scheme len κ C ⟨j, hj⟩ b sm st hc ho hrr hOK
  uc_norm! [hds, PlainStringOT.deliverToReceiver, hr, hl]
  simp only [↓reduceDIte]
  uc_norm!
  refine congrArg (PMF.bind _) (_root_.funext fun rs' => ?_)
  simpa only [ho, PMF.map, Function.comp_def] using eval_runFrom_bind_of_map_eq (ht rs')

private theorem eval_honestStringOTRounds_tail
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (κ : ℕ) (b : Bool) (msgs : OTMessages (List Bool)) (k j : ℕ) (hjk : j + k + 1 = n)
    (sInit : InitMsg) (stS : SState) (sOut : Option SMsg) (r : RMsg) (stR : RState) :
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol len κ ∅)).runFrom
        (honestStringOTRounds (k + 1) j (by omega) >>= fun ok =>
          if ok then queryParty 1 .query >>= fun out =>
            pure (decide (out = some (.delivered (msgs.select b))))
          else pure false)
        { senderInit := some sInit, senderSt := some stS, senderRound := j, senderOut := sOut,
          recvChoice := some b, recvSt := some stR, recvRound := j + 1,
          recvPending := some r, recvOut := none })).eval =
      ((fun out => decide (out = msgs.select b)) <$>
        scheme.runHonestTail κ b k j hjk stS r stR).eval := by
  let st : PlainStringOT.State SState RState InitMsg RMsg SMsg :=
    { senderInit := some sInit, senderSt := some stS, senderRound := j, senderOut := sOut,
      recvChoice := some b, recvSt := some stR, recvRound := j + 1,
      recvPending := some r, recvOut := none }
  have hrr := handle_plain_readRecv scheme len κ ∅ ⟨j, by omega⟩ st rfl
  have hdl := handle_plain_deliverRecv scheme len κ ∅ (Finset.notMem_empty 0)
    ⟨j, by omega⟩ stS r st rfl rfl (Or.inr ⟨rfl, rfl⟩)
  dsimp only [st] at hrr hdl
  cases k with
  | zero =>
    uc_norm! [honestStringOTRounds, PlainStringOT.runHonestTail, hrr, hdl]
    refine congrArg (PMF.bind _) (_root_.funext fun ms => ?_)
    let st1 := { st with senderOut := some ms.1, senderSt := some ms.2, senderRound := j + 1 }
    have hrs := handle_plain_readSender scheme len κ ∅ ⟨j, by omega⟩ st1 rfl
    dsimp only [st1, st] at hrs
    uc_norm! [hrs]
    simp only [↓reduceIte]
    exact eval_plain_deliverSender_zero scheme len κ ∅ (Finset.notMem_empty 1) b msgs j
      (by omega) (by omega) ms.1 stR st1 rfl rfl rfl rfl (Or.inr ⟨rfl, rfl⟩)
  | succ k =>
    uc_norm! [honestStringOTRounds, PlainStringOT.runHonestTail, hrr, hdl]
    refine congrArg (PMF.bind _) (_root_.funext fun ms => ?_)
    let st1 := { st with senderOut := some ms.1, senderSt := some ms.2, senderRound := j + 1 }
    have hrs := handle_plain_readSender scheme len κ ∅ ⟨j, by omega⟩ st1 rfl
    dsimp only [st1, st] at hrs
    uc_norm! [hrs]
    have hstep := eval_plain_deliverSender_succ scheme len κ ∅ b msgs j (by omega) (by omega)
      ms.1 stR st1 rfl rfl rfl rfl (Or.inr ⟨rfl, rfl⟩)
      (honestStringOTRounds (k + 1) (j + 1) (by omega))
      (fun r' stR' => scheme.runHonestTail κ b k (j + 1) (by omega) ms.2 r' stR')
      (fun rs' => eval_honestStringOTRounds_tail scheme len κ b msgs k (j + 1) (by omega)
        sInit ms.2 (some ms.1) rs'.1 rs'.2)
    uc_norm! [honestStringOTRounds] at hstep
    exact hstep
termination_by k

/-- In the real execution with `C = empty` and `dummyAdversary`, `honestStringOTEnv len b` evaluates
exactly to `scheme.acceptGame len k b`. -/
theorem eval_exec_honestStringOTEnv
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (scheme.toProtocol len) (dummyAdversary 2 _ _) ∅
      (honestStringOTEnv len b) κ z).eval = scheme.acceptGame len κ b := by
  rw [eval_exec_dummy_eq, honestStringOTEnv, PlainStringOT.acceptGame]
  uc_norm
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun msgs hmsgs => ?_
  uc_norm [handle_plain_send scheme len κ ∅ (Finset.notMem_empty 0) hmsgs]
  refine congrArg (PMF.bind _) (funext fun ms => ?_)
  let st0 : PlainStringOT.State SState RState InitMsg RMsg SMsg :=
    { senderInit := some ms.1, senderSt := some ms.2, senderRound := 0,
      senderOut := none, recvChoice := some b }
  have hch : ((corruptRouter ∅ (scheme.toProtocol len κ ∅)).handle (.inl (1, .choose b))).run
      { senderInit := some ms.1, senderSt := some ms.2, senderRound := 0, senderOut := none } =
      pure (none, st0) := rfl
  have hri : ((corruptRouter ∅ (scheme.toProtocol len κ ∅)).handle (.inr (.inr .readInit))).run
      st0 = pure (.inr (.initMsg (some ms.1)), st0) := rfl
  uc_norm [hch, hri]
  cases n with
  | zero =>
    have hdi := handle_plain_deliverInit_zero scheme len κ ∅ b ms.1 st0 rfl rfl rfl rfl (Or.inr rfl)
    dsimp only [st0] at hdi ⊢
    uc_norm! [hdi, honestStringOTRounds, PlainStringOT.runHonestRounds]
    simp only [↓reduceIte]; uc_norm!
    refine congrArg (PMF.bind _) (_root_.funext fun out => ?_)
    have hq := handle_plain_query_recvOut scheme len κ ∅ (Finset.notMem_empty 1) out
      { st0 with recvRound := 1, recvOut := some out } rfl
    dsimp only [st0] at hq; uc_norm! [hq]
    simp only [Option.some.injEq, OTOutput.delivered.injEq]
  | succ k =>
    have hdi := handle_plain_deliverInit_succ scheme len κ ∅ b ms.1 st0 rfl rfl rfl rfl (Or.inr rfl)
    dsimp only [st0] at hdi ⊢
    rw [PlainStringOT.runHonestRounds_succ_eq_tail scheme κ b k 0 (Nat.zero_add _) ms.2 none
      (.inl ms.1)]
    uc_norm! [hdi]
    exact congrArg (PMF.bind _) (_root_.funext fun ⟨r, stR⟩ => by
      simpa only [Nat.zero_add, PMF.map, Function.comp_def] using eval_runFrom_bind_of_map_eq
        (eval_honestStringOTRounds_tail scheme len κ b msgs k 0 (by omega) ms.1 ms.2 none r stR))

/-- Run one activation of a `C = {0}` simulator `S0` against `fotFixedLenSenderView l`. -/
@[expose] def simOTStep (S₀ : PlainStringOTSim n InitMsg RMsg SMsg) (l κ : ℕ)
    (q : RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
    (st : (S₀ κ {0}).State) (v : OTSenderViewState (List Bool)) :
    ProbComp ((RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg) ×
      (S₀ κ {0}).State) × OTSenderViewState (List Bool)) :=
  Machine.closeProgram ((fotFixedLenSenderView l).runFrom (((S₀ κ {0}).handle q).run st) v)

/-- If `S0 k {0}` is `t`-bounded, then `simOTStep S0 l k q st v` makes at most `t` calls. -/
theorem isQueryBounded_simOTStep {S₀ : PlainStringOTSim n InitMsg RMsg SMsg} {l κ t : ℕ}
    (hS : (S₀ κ {0}).IsBounded t)
    (q : RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
    (st : (S₀ κ {0}).State) (v : OTSenderViewState (List Bool)) :
    (simOTStep S₀ l κ q st v).IsQueryBounded t :=
  (Machine.isQueryBounded_closeProgram
    (Machine.isQueryBounded_runFrom (fotFixedLenSenderView_isBounded l) (hS.2 q st) v)).mono
    (by simp)

/-- Corrupted-sender round loop (`C = {0}`): queries receiver messages and replies honestly. -/
@[expose] def corruptSenderRounds
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (κ : ℕ) :
    (k j : ℕ) → j + k = n → SState →
    ProbOracleComp (execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
      (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg))) Bool
  | 0, _, _, _ => pure true
  | k + 1, j, hjk, stS => do
    let rj : Fin n := ⟨j, by omega⟩
    let rep ← queryAdv (.inr (.readRecv rj))
    match rep with
    | .inr (.recvMsg (some r)) =>
      let (sm, stS') ← ProbOracleComp.sample (scheme.sendStep κ rj stS r)
      let _ ← queryAdv (.inr (.deliverSender rj sm))
      corruptSenderRounds scheme κ k (j + 1) (by omega) stS'
    | _ => pure false

/-- **Corrupted-sender environment (`C = {0}`):** honest receiver `1` chooses `b`, the environment
runs honest sender steps on uniform `len k`-bit `(m0, m1)`, and checks receiver `1`'s output. -/
@[expose] def corruptStringOTSenderEnv
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ) (b : Bool) :
    Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
      (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg)) := fun κ _ => do
  let _ ← queryParty 1 (.choose b)
  let msgs ← ProbOracleComp.sample (sampleOTMessages (len κ))
  let (sInit, stS) ← ProbOracleComp.sample (scheme.sendInit κ msgs)
  let _ ← queryAdv (.inr (.deliverInit sInit))
  let ok ← corruptSenderRounds scheme κ n 0 (Nat.zero_add n) stS
  if ok then
    let out ← queryParty 1 .query
    return decide (out = some (.delivered (msgs.select b)))
  else return false

/-- If `scheme` is `pS`-sender-bounded at `k`, then `corruptStringOTSenderEnv scheme len b k z`
makes at most `(n + 1) * pS + 2 * n + 5` calls. -/
theorem isQueryBounded_corruptStringOTSenderEnv
    {scheme : PlainStringOT n SState RState InitMsg RMsg SMsg} {κ pS : ℕ}
    (hS : scheme.SenderBoundedAt κ pS) (len : ℕ → ℕ) (b : Bool) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptStringOTSenderEnv scheme len b κ z)
      ((n + 1) * pS + 2 * n + 5) := by
  have hrounds (k j : ℕ) (hjk : j + k = n) (stS : SState) :
      OracleComp.IsQueryBounded (corruptSenderRounds scheme κ k j hjk stS) (k * (pS + 2)) := by
    induction k generalizing j stS with
    | zero =>
      rw [Nat.zero_mul]
      exact OracleComp.IsCostBounded.pure true 0
    | succ k ih =>
      simp only [corruptSenderRounds]
      rw [show (k + 1) * (pS + 2) = 1 + (pS + (1 + k * (pS + 2))) by ring]
      refine (OracleComp.IsCostBounded.query _).bind fun rep => ?_
      rcases rep with _ | ⟨_ | (_ | r) | _ | _⟩ <;> try exact .pure _ _
      exact (Machine.isQueryBounded_sample (hS.sendStep _ stS r)).bind fun ⟨_, stS'⟩ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => ih (j + 1) (by omega) stS'
  simp only [corruptStringOTSenderEnv]
  rw [show (n + 1) * pS + 2 * n + 5 = 1 + (2 + (pS + (1 + (n * (pS + 2) + 1)))) by ring]
  refine (OracleComp.IsCostBounded.query _).bind fun _ =>
    (Machine.isQueryBounded_sample (sampleOTMessages_isQueryBounded (len κ))).bind fun _ =>
    (Machine.isQueryBounded_sample (hS.sendInit _)).bind fun ⟨_, stS⟩ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (hrounds n 0 (Nat.zero_add n) stS).bind fun ok => ?_
  cases ok
  · exact .pure _ _
  · exact (OracleComp.IsCostBounded.query _).bind_pure

/-- Straight-line corrupted-receiver round loop (`C = {1}`): invokes `S0` once per message against
`fotFixedLenSenderView l` while relaying messages to honest sender `0`. -/
@[expose] def corruptReceiverRounds
    (S₀ : PlainStringOTSim n InitMsg RMsg SMsg) (l κ : ℕ) :
    (k j : ℕ) → j + k = n → (S₀ κ {0}).State → OTSenderViewState (List Bool) →
    ProbOracleComp (execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
      (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg)))
      (Option (OTSenderViewState (List Bool)))
  | 0, _, _, _, v => pure (some v)
  | k + 1, j, hjk, st, v => do
    let rj : Fin n := ⟨j, by omega⟩
    let ((rep, st'), v') ← ProbOracleComp.sample (simOTStep S₀ l κ (.inr (.readRecv rj)) st v)
    match rep with
    | .inr (.recvMsg (some r)) =>
      let _ ← queryAdv (.inr (.deliverRecv rj r))
      let sRep ← queryAdv (.inr (.readSender rj))
      match sRep with
      | .inr (.senderMsg (some sm)) =>
        let ((_, st''), v'') ←
          ProbOracleComp.sample (simOTStep S₀ l κ (.inr (.deliverSender rj sm)) st' v')
        corruptReceiverRounds S₀ l κ k (j + 1) (by omega) st'' v''
      | _ => pure none
    | _ => pure none

/-- **Straight-line corrupted-receiver environment (`C = {1}`):** samples uniform `len k`-bit
`(m0, m1)`, sends them to honest sender `0`, runs `S0` once straight-line against
`fotFixedLenSenderView (len k)`, and checks whether `S0`'s `senderMsgs` equals `(m0, m1)`. -/
@[expose] def corruptStringOTReceiverEnv
    (S₀ : PlainStringOTSim n InitMsg RMsg SMsg) (len : ℕ → ℕ) :
    Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
      (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg)) := fun κ _ => do
  let msgs ← ProbOracleComp.sample (sampleOTMessages (len κ))
  let _ ← queryParty 0 (.send msgs)
  let rInit ← queryAdv (.inr .readInit)
  match rInit with
  | .inr (.initMsg (some sInit)) =>
    let st₀ ← ProbOracleComp.sample (S₀ κ {0}).init
    let ((_, st₁), v₁) ← ProbOracleComp.sample
      (simOTStep S₀ (len κ) κ (.inr (.deliverInit sInit)) st₀ ⟨none, false, false⟩)
    let vOpt ← corruptReceiverRounds S₀ (len κ) κ n 0 (Nat.zero_add n) st₁ v₁
    return match vOpt with
      | some v => stringOTGuessMatch msgs.m₀ msgs.m₁ v.senderMsgs
      | none => false
  | _ => return false

/-- If `S0 k {0}` is `tS`-bounded, then `corruptStringOTReceiverEnv S0 len k z` makes at most
`(2 * n + 2) * tS + 2 * n + 4` calls. -/
theorem isQueryBounded_corruptStringOTReceiverEnv
    {S₀ : PlainStringOTSim n InitMsg RMsg SMsg} {κ tS : ℕ}
    (hS : (S₀ κ {0}).IsBounded tS) (len : ℕ → ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptStringOTReceiverEnv S₀ len κ z)
      ((2 * n + 2) * tS + 2 * n + 4) := by
  have hrounds (k j : ℕ) (hjk : j + k = n) (st : (S₀ κ {0}).State)
      (v : OTSenderViewState (List Bool)) :
      OracleComp.IsQueryBounded (corruptReceiverRounds S₀ (len κ) κ k j hjk st v)
        (k * (2 * tS + 2)) := by
    induction k generalizing j st v with
    | zero =>
      rw [Nat.zero_mul]
      exact OracleComp.IsCostBounded.pure (some v) 0
    | succ k ih =>
      simp only [corruptReceiverRounds]
      rw [show (k + 1) * (2 * tS + 2) = tS + (1 + (1 + (tS + k * (2 * tS + 2)))) by ring]
      refine (Machine.isQueryBounded_sample (isQueryBounded_simOTStep hS _ st v)).bind
        fun ⟨⟨rep, st'⟩, v'⟩ => ?_
      rcases rep with _ | ⟨_ | (_ | r) | _ | _⟩ <;> try exact .pure _ _
      refine (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun sRep => ?_
      rcases sRep with _ | ⟨_ | _ | (_ | sm) | _⟩ <;> try exact .pure _ _
      exact (Machine.isQueryBounded_sample (isQueryBounded_simOTStep hS _ st' v')).bind
        fun ⟨⟨_, st''⟩, v''⟩ => ih (j + 1) (by omega) st'' v''
  simp only [corruptStringOTReceiverEnv]
  rw [show (2 * n + 2) * tS + 2 * n + 4 = 2 + (1 + (1 + (tS + (tS + n * (2 * tS + 2))))) by ring]
  refine (Machine.isQueryBounded_sample (sampleOTMessages_isQueryBounded (len κ))).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun rInit => ?_
  rcases rInit with _ | ⟨(_ | sInit) | _ | _ | _⟩ <;> try exact .pure _ _
  exact (Machine.isQueryBounded_sample hS.1).bind fun st₀ =>
    (Machine.isQueryBounded_sample (isQueryBounded_simOTStep hS _ st₀ _)).bind
      fun ⟨⟨_, st₁⟩, v₁⟩ => (hrounds n 0 (Nat.zero_add n) st₁ v₁).bind_pure

/-! ### 2. Shared transcript law, `C = {0}` / `C = {1}` swap, and guessing bound -/

/-- Recursive closed transcript sampler shared by `C = {0}` ideal and `C = {1}` real runs. -/
@[expose] def simTranscriptRounds
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (S₀ : PlainStringOTSim n InitMsg RMsg SMsg) (l κ : ℕ) :
    (k j : ℕ) → j + k = n → SState → (S₀ κ {0}).State → OTSenderViewState (List Bool) →
    ProbComp (Option (OTSenderViewState (List Bool)))
  | 0, _, _, _, _, v => pure (some v)
  | k + 1, j, hjk, stS, st, v => do
    let rj : Fin n := ⟨j, by omega⟩
    let ((rep, st'), v') ← simOTStep S₀ l κ (.inr (.readRecv rj)) st v
    match rep with
    | .inr (.recvMsg (some r)) =>
      let (sm, stS') ← scheme.sendStep κ rj stS r
      let ((_, st''), v'') ← simOTStep S₀ l κ (.inr (.deliverSender rj sm)) st' v'
      simTranscriptRounds scheme S₀ l κ k (j + 1) (by omega) stS' st'' v''
    | _ => pure none

/-- Shared closed transcript distribution over `(msgs, vOpt)`. -/
@[expose] def simulatedOTTranscript
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (S₀ : PlainStringOTSim n InitMsg RMsg SMsg) (len : ℕ → ℕ) (κ : ℕ) :
    ProbComp (OTMessages (List Bool) × Option (OTSenderViewState (List Bool))) := do
  let msgs ← sampleOTMessages (len κ)
  let (sInit, stS) ← scheme.sendInit κ msgs
  let st₀ ← (S₀ κ {0}).init
  let ((_, st₁), v₁) ← simOTStep S₀ (len κ) κ (.inr (.deliverInit sInit)) st₀ ⟨none, false, false⟩
  let vOpt ← simTranscriptRounds scheme S₀ (len κ) κ n 0 (Nat.zero_add n) stS st₁ v₁
  return (msgs, vOpt)

/-- Receiver `1`'s observable output from a `fotFixedLenSenderView` state and choice bit `b`. -/
@[expose] def senderViewReceiverOutput (v : OTSenderViewState (List Bool)) (b : Bool) :
    Option (OTOutput (List Bool)) :=
  if v.aborted then some .aborted
  else if v.delivered then
    match v.senderMsgs with
    | some msgs => some (.delivered (msgs.select b))
    | none => none
  else none

private theorem handle_execMachine_fotFixedLen_corruptSender_inr
    (len : ℕ → ℕ) (S₀ : PlainStringOTSim n InitMsg RMsg SMsg) (κ : ℕ) (b : Bool)
    (q : RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
    (st : (S₀ κ {0}).State) (v : OTSenderViewState (List Bool)) :
    ((execMachine (fotFixedLen len).toProtocol S₀ κ {0}).handle (.inr q)).run
      (st, ({ msgLen := len κ,
              ot := { senderMsgs := v.senderMsgs, receiverChoice := some b,
                      delivered := v.delivered, aborted := v.aborted } } : FixedLenOTState)) =
      (fun x : (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg) ×
          (S₀ κ {0}).State) × OTSenderViewState (List Bool) =>
        (x.1.1,
          (x.1.2, ({ msgLen := len κ,
                     ot := { senderMsgs := x.2.senderMsgs, receiverChoice := some b,
                             delivered := x.2.delivered, aborted := x.2.aborted } } :
            FixedLenOTState)))) <$>
        ((fotFixedLenSenderView (len κ)).runFrom (((S₀ κ {0}).handle q).run st) v) := by
  erw [execMachine_handle_inr (fotFixedLen len).toProtocol S₀ κ {0} q]
  rw [runFrom_fotFixedLen_corruptSender len κ b]
  uc_norm

private theorem eval_corruptSenderRounds_ideal
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (S₀ : PlainStringOTSim n InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (b : Bool) (κ : ℕ) (msgs : OTMessages (List Bool))
    (k j : ℕ) (hjk : j + k = n) (stS : SState)
    (st : (S₀ κ {0}).State) (v : OTSenderViewState (List Bool)) :
    (Prod.fst <$> Machine.closeProgram
      ((execMachine (fotFixedLen len).toProtocol S₀ κ {0}).runFrom
        (corruptSenderRounds scheme κ k j hjk stS >>= fun ok =>
          if ok then queryParty 1 .query >>= fun out =>
            pure (decide (out = some (.delivered (msgs.select b))))
          else pure false)
        (st, ({ msgLen := len κ,
                ot := { senderMsgs := v.senderMsgs, receiverChoice := some b,
                        delivered := v.delivered, aborted := v.aborted } } :
          FixedLenOTState)))).eval =
      ((fun vOpt => match vOpt with
        | some v' => decide (senderViewReceiverOutput v' b = some (.delivered (msgs.select b)))
        | none => false) <$>
        simTranscriptRounds scheme S₀ (len κ) κ k j hjk stS st v).eval := by
  induction k generalizing j stS st v with
  | zero =>
    let sOT : FixedLenOTState :=
      { msgLen := len κ, ot := { senderMsgs := v.senderMsgs, receiverChoice := some b,
                                 delivered := v.delivered, aborted := v.aborted } }
    have hq : ((execMachine (fotFixedLen len).toProtocol S₀ κ {0}).handle
        (.inl (1, .query))).run (st, sOT) = pure (senderViewReceiverOutput v b, (st, sOT)) := by
      rcases v with ⟨_ | m, _ | _, _ | _⟩ <;>
        simp [sOT, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
          routeNet, IdealFunctionality.toProtocol, fotFixedLen, fotFixedLenInput,
          senderViewReceiverOutput, OTState.receiverOutput] <;> rfl
    simp only [corruptSenderRounds, simTranscriptRounds, pure_bind, ↓reduceIte]
    dsimp only [sOT] at hq
    uc_norm! [hq]
  | succ k ih =>
    have hrr := handle_execMachine_fotFixedLen_corruptSender_inr len S₀ κ b
      (.inr (.readRecv ⟨j, by omega⟩)) st v
    uc_norm! [corruptSenderRounds, simTranscriptRounds, simOTStep, hrr]
    refine congrArg (PMF.bind _) (_root_.funext fun ⟨⟨rep, st'⟩, v'⟩ => ?_)
    have hfalse (s : (execMachine (fotFixedLen len).toProtocol S₀ κ {0}).State) :
        (Machine.closeProgram ((execMachine (fotFixedLen len).toProtocol S₀ κ {0}).runFrom
          (pure false) s)).eval.bind (fun a => PMF.map Prod.fst (Machine.closeProgram
          ((execMachine (fotFixedLen len).toProtocol S₀ κ {0}).runFrom
            (if a.1 = true then queryParty 1 .query >>= fun out =>
              pure (decide (out = some (.delivered (msgs.select b)))) else pure false)
            a.2)).eval) = PMF.pure false := by
      erw [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_bind]
      simp only [Bool.false_eq_true, ↓reduceIte]
      erw [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map]
    rcases rep with _ | ⟨_ | (_ | r) | _ | _⟩ <;> first
      | (dsimp only; exact (hfalse _).trans (by simp only [ProbComp.eval_pure, PMF.pure_map]))
      | uc_norm!
    refine congrArg (PMF.bind _) (_root_.funext fun ms => ?_)
    erw [handle_execMachine_fotFixedLen_corruptSender_inr len S₀ κ b
      (.inr (.deliverSender ⟨j, by omega⟩ ms.1)) st' v']
    uc_norm! [simOTStep]
    exact congrArg (PMF.bind _) (_root_.funext fun y : (RoutedNetR _ _ × _) × _ =>
      eval_runFrom_bind_of_map_eq (ih (j + 1) (by omega) ms.2 y.1.2 y.2))

/-- **Ideal `C = {0}` execution law:** running `corruptStringOTSenderEnv scheme len b` against
`fotFixedLen len` with any `S0` projects `simulatedOTTranscript` through
`senderViewReceiverOutput`. -/
theorem exec_ideal_corruptStringOTSenderEnv_eq
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (S₀ : PlainStringOTSim n InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (fotFixedLen len).toProtocol S₀ {0}
      (corruptStringOTSenderEnv scheme len b) κ z).eval =
      ((fun mv => match mv.2 with
        | some v => decide (senderViewReceiverOutput v b = some (.delivered (mv.1.select b)))
        | none => false) <$>
        simulatedOTTranscript scheme S₀ len κ).eval := by
  rw [exec, Machine.eval_run_eq_bind_closeEval, execMachine_fotFixedLen_init_eval]
  erw [PMF.bind_bind]
  rw [corruptStringOTSenderEnv, simulatedOTTranscript]
  simp only [ProbComp.eval_map, Machine.closeEval]
  have hch' (st₀ : (S₀ κ {0}).State) :
      (Machine.closeProgram (((execMachine (fotFixedLen len).toProtocol S₀ κ {0}).handle
        (.inl (1, .choose b))).run (st₀, { msgLen := len κ }))).eval =
      PMF.pure (none, (st₀, { msgLen := len κ, ot := { receiverChoice := some b } })) :=
    (congrArg ProbComp.eval (Machine.closeProgram_pure _)).trans (ProbComp.eval_pure _)
  uc_norm! [hch']
  rw [PMF.bind_comm ((S₀ κ {0}).init.eval) ((sampleOTMessages (len κ)).eval)]
  refine congrArg (PMF.bind _) (funext fun msgs => ?_)
  rw [PMF.bind_comm ((S₀ κ {0}).init.eval) ((scheme.sendInit κ msgs).eval)]
  refine congrArg (PMF.bind _) (funext fun ms => congrArg (PMF.bind _) (funext fun st₀ => ?_))
  erw [handle_execMachine_fotFixedLen_corruptSender_inr len S₀ κ b
    (.inr (.deliverInit ms.1)) st₀ ⟨none, false, false⟩]
  uc_norm! [simOTStep]
  refine congrArg (PMF.bind _) (_root_.funext fun x : (RoutedNetR _ _ × _) × _ => ?_)
  exact eval_runFrom_bind_of_map_eq
    (eval_corruptSenderRounds_ideal scheme S₀ len b κ msgs n 0 (Nat.zero_add n) ms.2 x.1.2 x.2)

private theorem eval_corruptReceiverRounds_real
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (S₀ : PlainStringOTSim n InitMsg RMsg SMsg) (len : ℕ → ℕ) (κ : ℕ)
    (k j : ℕ) (hjk : j + k = n) (sInit : InitMsg) (stS : SState) (sOut : Option SMsg)
    (st : (S₀ κ {0}).State) (v : OTSenderViewState (List Bool)) :
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2)) (scheme.toProtocol len κ {1})).runFrom
        (corruptReceiverRounds S₀ (len κ) κ k j hjk st v)
        { senderInit := some sInit, senderSt := some stS,
          senderRound := j, senderOut := sOut })).eval =
      (simTranscriptRounds scheme S₀ (len κ) κ k j hjk stS st v).eval := by
  induction k generalizing j stS sOut st v with
  | zero => uc_norm [corruptReceiverRounds, simTranscriptRounds]
  | succ k ih =>
    let sP : PlainStringOT.State SState RState InitMsg RMsg SMsg :=
      { senderInit := some sInit, senderSt := some stS, senderRound := j, senderOut := sOut }
    uc_norm [corruptReceiverRounds, simTranscriptRounds]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨rep, st'⟩, v'⟩ => ?_)
    rcases rep with _ | ⟨_ | (_ | r) | _ | _⟩ <;> uc_norm
    have hdl := handle_plain_deliverRecv scheme len κ {1} (by decide)
      ⟨j, by omega⟩ stS r sP rfl rfl (Or.inl (Finset.mem_singleton_self 1))
    dsimp only [sP] at hdl
    uc_norm! [hdl]
    refine congrArg (PMF.bind _) (funext fun ms => ?_)
    let sP1 := { sP with senderOut := some ms.1, senderSt := some ms.2, senderRound := j + 1 }
    have hrs := handle_plain_readSender scheme len κ {1} ⟨j, by omega⟩ sP1 rfl
    dsimp only [sP1, sP] at hrs
    uc_norm! [hrs]
    exact congrArg (PMF.bind _) (_root_.funext fun y =>
      by simpa only [ProbComp.eval_map] using ih (j + 1) (by omega) ms.2 (some ms.1) y.1.2 y.2)

/-- **Real `C = {1}` execution law:** running `corruptStringOTReceiverEnv S0 len` with
`dummyAdversary` against `scheme.toProtocol len` projects `simulatedOTTranscript` through
`stringOTGuessMatch`. -/
theorem exec_real_corruptStringOTReceiverEnv_eq
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (S₀ : PlainStringOTSim n InitMsg RMsg SMsg) (len : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    (exec (scheme.toProtocol len) (dummyAdversary 2 _ _) {1}
      (corruptStringOTReceiverEnv S₀ len) κ z).eval =
      ((fun mv => match mv.2 with
        | some v => stringOTGuessMatch mv.1.m₀ mv.1.m₁ v.senderMsgs
        | none => false) <$>
        simulatedOTTranscript scheme S₀ len κ).eval := by
  rw [eval_exec_dummy_eq, corruptStringOTReceiverEnv, simulatedOTTranscript]
  uc_norm
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun msgs hmsgs => ?_
  uc_norm [handle_plain_send scheme len κ {1} (by decide) hmsgs]
  refine congrArg (PMF.bind _) (funext fun ms => ?_)
  have hri : ((corruptRouter {1} (scheme.toProtocol len κ {1})).handle (.inr (.inr .readInit))).run
      { senderInit := some ms.1, senderSt := some ms.2, senderRound := 0, senderOut := none } =
      pure (.inr (.initMsg (some ms.1)),
        { senderInit := some ms.1, senderSt := some ms.2, senderRound := 0, senderOut := none }) :=
    rfl
  uc_norm [hri]
  refine congrArg (PMF.bind _) (funext fun st₀ =>
    congrArg (PMF.bind _) (funext fun x => ?_))
  have hm := congrArg (PMF.map fun vOpt => match vOpt with
    | some v => stringOTGuessMatch msgs.m₀ msgs.m₁ v.senderMsgs
    | none => false)
    (eval_corruptReceiverRounds_real scheme S₀ len κ n 0 (Nat.zero_add n)
      ms.1 ms.2 none x.1.2 x.2)
  simpa only [ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hm

/-- **Straight-line extraction lower bound:** the real `C = {1}` probability that
`corruptStringOTReceiverEnv S0 len` recovers both `(m0, m1)` is at least the sum of the two
ideal `C = {0}` success probabilities minus `1`. -/
theorem succProb_ideal_corruptSender_add_sub_one_le_real
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (S₀ : PlainStringOTSim n InitMsg RMsg SMsg) (len : ℕ → ℕ) (κ : ℕ) (z₀ z₁ : List Bool) :
    (Game.succProbability (exec (fotFixedLen len).toProtocol S₀ {0}
        (corruptStringOTSenderEnv scheme len false) κ z₀).eval : ℝ) +
      Game.succProbability (exec (fotFixedLen len).toProtocol S₀ {0}
        (corruptStringOTSenderEnv scheme len true) κ z₀).eval - 1 ≤
      Game.succProbability (exec (scheme.toProtocol len) (dummyAdversary 2 _ _) {1}
        (corruptStringOTReceiverEnv S₀ len) κ z₁).eval := by
  let P := (simulatedOTTranscript scheme S₀ len κ).eval
  let evB (b : Bool) (mv : OTMessages (List Bool) × Option (OTSenderViewState (List Bool))) :
      Bool :=
    match mv.2 with
    | some v => decide (senderViewReceiverOutput v b = some (.delivered (mv.1.select b)))
    | none => false
  let evBoth (mv : OTMessages (List Bool) × Option (OTSenderViewState (List Bool))) : Bool :=
    match mv.2 with
    | some v => stringOTGuessMatch mv.1.m₀ mv.1.m₁ v.senderMsgs
    | none => false
  have hsum_map (h : _ → Bool) :
      (Game.succProbability (P.map h) : ℝ) = ∑' mv, if h mv then (P mv).toReal else 0 := by
    rw [Game.coe_succProbability, PMF.map_apply,
      ENNReal.tsum_toReal_eq fun mv => by split_ifs <;> simp [P.apply_ne_top]]
    exact tsum_congr fun mv => by cases h mv <;> simp
  have hs (h : _ → Bool) : Summable (fun mv => if h mv then (P mv).toReal else 0) :=
    Summable.of_nonneg_of_le (fun mv => by split_ifs <;> simp [ENNReal.toReal_nonneg])
      (fun mv => by split_ifs <;> simp [ENNReal.toReal_nonneg])
      (Probability.PMF.summable_toReal P)
  have hpt (mv) : (if evB false mv then (P mv).toReal else 0) +
      (if evB true mv then (P mv).toReal else 0) - (P mv).toReal ≤
      if evBoth mv then (P mv).toReal else 0 := by
    have hnn : 0 ≤ (P mv).toReal := ENNReal.toReal_nonneg
    rcases mv with ⟨⟨m₀, m₁⟩, _ | ⟨_ | ⟨g₀, g₁⟩, _ | _, _ | _⟩⟩ <;>
      simp only [evB, evBoth, senderViewReceiverOutput, stringOTGuessMatch, OTMessages.select,
        Bool.false_eq_true, ↓reduceIte, decide_false, reduceCtorEq,
        Option.some.injEq, OTOutput.delivered.injEq] <;>
      first
      | (by_cases h0 : g₀ = m₀ <;> by_cases h1 : g₁ = m₁ <;> simp [h0, h1])
      | (linarith)
  rw [exec_ideal_corruptStringOTSenderEnv_eq scheme S₀ len false κ z₀,
    exec_ideal_corruptStringOTSenderEnv_eq scheme S₀ len true κ z₀,
    exec_real_corruptStringOTReceiverEnv_eq scheme S₀ len κ z₁,
    ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_map,
    hsum_map (evB false), hsum_map (evB true), hsum_map evBoth,
    ← Probability.PMF.tsum_toReal P, ← (hs (evB false)).tsum_add (hs (evB true)),
    ← ((hs (evB false)).add (hs (evB true))).tsum_sub (Probability.PMF.summable_toReal P)]
  exact (((hs (evB false)).add (hs (evB true))).sub
    (Probability.PMF.summable_toReal P)).tsum_le_tsum hpt (hs evBoth)

/-- Network-side execution of `corruptReceiverRounds` directly against `S1` (no party queries). -/
@[expose] def corruptReceiverNetRounds
    (S₀ S₁ : PlainStringOTSim n InitMsg RMsg SMsg) (l κ : ℕ) :
    (k j : ℕ) → j + k = n → (S₁ κ {1}).State → (S₀ κ {0}).State →
    OTSenderViewState (List Bool) →
    ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply))
      (Option (OTSenderViewState (List Bool)))
  | 0, _, _, _, _, v => pure (some v)
  | k + 1, j, hjk, stA, st, v => do
    let rj : Fin n := ⟨j, by omega⟩
    let ((rep, st'), v') ← ProbOracleComp.sample (simOTStep S₀ l κ (.inr (.readRecv rj)) st v)
    match rep with
    | .inr (.recvMsg (some r)) =>
      let (_, stA₁) ← ((S₁ κ {1}).handle (.inr (.deliverRecv rj r))).run stA
      let (sRep, stA₂) ← ((S₁ κ {1}).handle (.inr (.readSender rj))).run stA₁
      match sRep with
      | .inr (.senderMsg (some sm)) =>
        let ((_, st''), v'') ←
          ProbOracleComp.sample (simOTStep S₀ l κ (.inr (.deliverSender rj sm)) st' v')
        corruptReceiverNetRounds S₀ S₁ l κ k (j + 1) (by omega) stA₂ st'' v''
      | _ => pure none
    | _ => pure none

private theorem eval_corruptReceiverRounds_ideal
    (S₀ S₁ : PlainStringOTSim n InitMsg RMsg SMsg) (len : ℕ → ℕ) (κ : ℕ)
    (k j : ℕ) (hjk : j + k = n) (stA : (S₁ κ {1}).State) (sP : FixedLenOTState)
    (st : (S₀ κ {0}).State) (v : OTSenderViewState (List Bool)) :
    (Prod.fst <$> Machine.closeProgram
      ((execMachine (fotFixedLen len).toProtocol S₁ κ {1}).runFrom
        (corruptReceiverRounds S₀ (len κ) κ k j hjk st v) (stA, sP))).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({1} : Finset (Fin 2)) ((fotFixedLen len).toProtocol κ {1})).runFrom
          (liftNet (corruptReceiverNetRounds S₀ S₁ (len κ) κ k j hjk stA st v)) sP)).eval := by
  induction k generalizing j stA sP st v with
  | zero => uc_norm [corruptReceiverRounds, corruptReceiverNetRounds, liftNet]
  | succ k ih =>
    uc_norm [corruptReceiverRounds, corruptReceiverNetRounds, liftNet]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨rep, st'⟩, v'⟩ => ?_)
    rcases rep with _ | ⟨_ | (_ | r) | _ | _⟩ <;> uc_norm
    dsimp only
    uc_norm! [execMachine_handle_inr (fotFixedLen len).toProtocol S₁ κ {1}
      (.inr (.deliverRecv ⟨j, by omega⟩ r)) (stA, sP)]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨_, stA₁⟩, sP₁⟩ => ?_)
    uc_norm! [execMachine_handle_inr (fotFixedLen len).toProtocol S₁ κ {1}
      (.inr (.readSender ⟨j, by omega⟩)) (stA₁, sP₁)]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨sRep, stA₂⟩, sP₂⟩ => ?_)
    rcases sRep with _ | ⟨_ | _ | (_ | sm) | _⟩ <;> uc_norm
    exact congrArg (PMF.bind _) (_root_.funext fun x : (RoutedNetR _ _ × _) × _ =>
      by simpa only [ProbComp.eval_map] using ih (j + 1) (by omega) stA₂ sP₂ x.1.2 x.2)

/-- **Ideal `C = {1}` guessing bound for `corruptStringOTReceiverEnv`:** against `fotFixedLen len`,
every simulator `S1` recovers both uniform `len k`-bit strings with probability at most
`(1/2 : R>=0) ^ (len k)`. -/
theorem succProb_exec_fotFixedLen_corruptReceiverEnv_le
    (S₀ S₁ : PlainStringOTSim n InitMsg RMsg SMsg) (len : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    Game.succProbability (exec (fotFixedLen len).toProtocol S₁ {1}
      (corruptStringOTReceiverEnv S₀ len) κ z).eval ≤ (2⁻¹ : ℝ≥0) ^ (len κ) := by
  let M := execMachine (fotFixedLen len).toProtocol S₁ κ {1}
  rw [exec, Machine.eval_run_eq_bind_closeEval, execMachine_fotFixedLen_init_eval]
  erw [PMF.bind_bind]; simp only [Machine.closeEval, ← ProbComp.eval_map]
  refine Game.succProbability_bind_le_of_support _ _ fun (stA : (S₁ κ {1}).State) _ => ?_
  let prog := ((S₁ κ {1}).handle (.inr .readInit)).run stA >>= fun (rInit, stA₁) =>
    match rInit with
    | .inr (.initMsg (some sInit)) => ProbOracleComp.sample (S₀ κ {0}).init >>= fun st₀ =>
      ProbOracleComp.sample (simOTStep S₀ (len κ) κ (.inr (.deliverInit sInit)) st₀
        ⟨none, false, false⟩) >>= fun ((_, st₁), v₁) =>
        corruptReceiverNetRounds S₀ S₁ (len κ) κ n 0 (Nat.zero_add n) stA₁ st₁ v₁
    | _ => pure none
  refine le_trans (le_of_eq (congrArg Game.succProbability ?_))
    (succProb_preChoice_fotFixedLen len κ false prog (fun o => pure (o.bind (·.senderMsgs))))
  rw [corruptStringOTReceiverEnv, plainStringOTGuessGame]
  have hL {α : Type} (p : ProbComp α) (f : α → ProbOracleComp _ Bool) :
      (Prod.fst <$> Machine.closeProgram (M.runFrom (ProbOracleComp.sample p >>= f)
        (stA, { msgLen := len κ }))).eval = p.eval.bind fun a =>
        (Prod.fst <$> Machine.closeProgram (M.runFrom (f a) (stA, { msgLen := len κ }))).eval :=
    by uc_norm
  simp only [sampleOTMessages, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
    bind_assoc, pure_bind]
  erw [PMF.pure_bind, hL, BitString.eval_uniformBits]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun m₀ hm₀ => ?_
  erw [hL, BitString.eval_uniformBits]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun m₁ hm₁ => ?_
  have hsend : (M.handle (.inl (0, .send ⟨m₀, m₁⟩))).run (stA, { msgLen := len κ }) =
      pure (none, (stA, { msgLen := len κ, ot := { senderMsgs := some ⟨m₀, m₁⟩ } })) := by
    erw [execMachine_handle_inl_of_notMem (fotFixedLen len).toProtocol S₁ κ {1}
      (i := 0) (by decide) (.send ⟨m₀, m₁⟩) (stA, { msgLen := len κ })]
    simp only [fotFixedLen, fotFixedLenInput, BitString.length_of_mem_support_uniformList hm₀,
      BitString.length_of_mem_support_uniformList hm₁, IdealFunctionality.toProtocol, StateT.run,
      Option.isNone_none, beq_self_eq_true, Bool.true_and, ↓reduceIte]; rfl
  uc_norm! [hsend, prog, liftNet]
  erw [execMachine_handle_inr (fotFixedLen len).toProtocol S₁ κ {1} (.inr .readInit)]; uc_norm
  refine congrArg (PMF.bind _) (funext fun ⟨⟨rInit, stA₁⟩, sP₁⟩ => ?_)
  rcases rInit with _ | ⟨(_ | sInit) | _ | _ | _⟩ <;> uc_norm! [stringOTGuessMatch]
  refine congrArg (PMF.bind _) (funext fun st₀ => congrArg (PMF.bind _) (funext fun x => ?_))
  have hm := congrArg (PMF.map fun vOpt => match vOpt with
    | some v => stringOTGuessMatch m₀ m₁ v.senderMsgs | none => false)
    (eval_corruptReceiverRounds_ideal S₀ S₁ len κ n 0 (Nat.zero_add n) stA₁ sP₁ x.1.2 x.2)
  simp only [ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] at hm
  exact hm.trans (congrArg (PMF.bind _) (funext fun y => by
    cases y.1 <;> simp only [Option.bind_none, Option.bind_some, stringOTGuessMatch]))

private theorem eval_corruptSenderRounds_real_tail
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (κ : ℕ) (b : Bool) (msgs : OTMessages (List Bool)) (k j : ℕ) (hjk : j + k + 1 = n)
    (stS : SState) (r : RMsg) (stR : RState) :
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({0} : Finset (Fin 2)) (scheme.toProtocol len κ {0})).runFrom
        (corruptSenderRounds scheme κ (k + 1) j (by omega) stS >>= fun ok =>
          if ok then queryParty 1 .query >>= fun out =>
            pure (decide (out = some (.delivered (msgs.select b))))
          else pure false)
        { recvChoice := some b, recvSt := some stR, recvRound := j + 1,
          recvPending := some r, recvOut := none })).eval =
      ((fun out => decide (out = msgs.select b)) <$>
        scheme.runHonestTail κ b k j hjk stS r stR).eval := by
  induction k generalizing j stS r stR with
  | zero =>
    let st : PlainStringOT.State SState RState InitMsg RMsg SMsg :=
      { recvChoice := some b, recvSt := some stR, recvRound := j + 1,
        recvPending := some r, recvOut := none }
    have hrr := handle_plain_readRecv scheme len κ {0} ⟨j, by omega⟩ st rfl
    dsimp only [st] at hrr
    uc_norm! [corruptSenderRounds, PlainStringOT.runHonestTail, hrr]
    refine congrArg (PMF.bind _) (_root_.funext fun ms => ?_)
    simp only [↓reduceIte]
    exact eval_plain_deliverSender_zero scheme len κ {0} (by decide) b msgs j
      (by omega) (by omega) ms.1 stR st rfl rfl rfl rfl (Or.inl (Finset.mem_singleton_self 0))
  | succ k ih =>
    let st : PlainStringOT.State SState RState InitMsg RMsg SMsg :=
      { recvChoice := some b, recvSt := some stR, recvRound := j + 1,
        recvPending := some r, recvOut := none }
    have hrr := handle_plain_readRecv scheme len κ {0} ⟨j, by omega⟩ st rfl
    dsimp only [st] at hrr
    uc_norm! [corruptSenderRounds, PlainStringOT.runHonestTail, hrr]
    refine congrArg (PMF.bind _) (_root_.funext fun ms => ?_)
    have hstep := eval_plain_deliverSender_succ scheme len κ {0} b msgs j (by omega) (by omega)
      ms.1 stR st rfl rfl rfl rfl (Or.inl (Finset.mem_singleton_self 0))
      (corruptSenderRounds scheme κ (k + 1) (j + 1) (by omega) ms.2)
      (fun r' stR' => scheme.runHonestTail κ b k (j + 1) (by omega) ms.2 r' stR')
      (fun rs' => ih (j + 1) (by omega) ms.2 rs'.1 rs'.2)
    uc_norm! [corruptSenderRounds] at hstep
    exact hstep

/-- In the real execution with `C = {0}` and `dummyAdversary`, `corruptStringOTSenderEnv`
evaluates exactly to `scheme.acceptGame len k b`. -/
theorem eval_exec_real_corruptStringOTSenderEnv
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (scheme.toProtocol len) (dummyAdversary 2 _ _) {0}
      (corruptStringOTSenderEnv scheme len b) κ z).eval = scheme.acceptGame len κ b := by
  rw [eval_exec_dummy_eq, corruptStringOTSenderEnv, PlainStringOT.acceptGame]
  have hch : ((corruptRouter {0} (scheme.toProtocol len κ {0})).handle (.inl (1, .choose b))).run
      {} = pure (none, ({ recvChoice := some b } :
        PlainStringOT.State SState RState InitMsg RMsg SMsg)) := rfl
  uc_norm [hch]
  refine congrArg (PMF.bind _) (funext fun msgs => congrArg (PMF.bind _) (funext fun ms => ?_))
  cases n with
  | zero =>
    have hdi := handle_plain_deliverInit_zero scheme len κ {0} b ms.1
      ({ recvChoice := some b } : PlainStringOT.State SState RState InitMsg RMsg SMsg)
      rfl rfl rfl rfl (Or.inl (Finset.mem_singleton_self 0))
    uc_norm! [hdi, corruptSenderRounds, PlainStringOT.runHonestRounds]
    simp only [↓reduceIte]
    uc_norm!
    refine congrArg (PMF.bind _) (_root_.funext fun out => ?_)
    have hq := handle_plain_query_recvOut scheme len κ {0} (by decide) out
      ({ recvChoice := some b, recvRound := 1, recvOut := some out } :
        PlainStringOT.State SState RState InitMsg RMsg SMsg) rfl
    uc_norm! [hq]
    simp only [Option.some.injEq, OTOutput.delivered.injEq]
  | succ k =>
    have hdi := handle_plain_deliverInit_succ scheme len κ {0} b ms.1
      ({ recvChoice := some b } : PlainStringOT.State SState RState InitMsg RMsg SMsg)
      rfl rfl rfl rfl (Or.inl (Finset.mem_singleton_self 0))
    rw [PlainStringOT.runHonestRounds_succ_eq_tail scheme κ b k 0 (Nat.zero_add _) ms.2 none
      (.inl ms.1)]
    uc_norm! [hdi]
    refine congrArg (PMF.bind _) (_root_.funext fun rs => ?_)
    simpa only [Nat.zero_add, PMF.map, Function.comp_def] using eval_runFrom_bind_of_map_eq
      (eval_corruptSenderRounds_real_tail scheme len κ b msgs k 0 (by omega) ms.2 rs.1 rs.2)

/-! ### 3. Quantitative trade-off and plain-model UC impossibility theorems -/

/-- **Quantitative Plain-Model UC String-OT Trade-Off:** for any `n`-exchange plain-model string OT
scheme `scheme`, length schedule `len`, `C = {0}` simulator `S0`, and `C = {1}` simulator `S1`,
`acceptProb false + acceptProb true <= 1 + 2 ^ (-len k) + adv0(false) + adv0(true) + adv1`. -/
theorem acceptProb_add_le_one_add_inv_two_pow_add_advantage
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (S₀ S₁ : PlainStringOTSim n InitMsg RMsg SMsg)
    (len : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    (scheme.acceptProb len κ false : ℝ) + scheme.acceptProb len κ true ≤
      1 + (2⁻¹ : ℝ) ^ (len κ) +
      advantage (scheme.toProtocol len) (fotFixedLen len).toProtocol
        (dummyAdversary 2 _ _) S₀ {0} (corruptStringOTSenderEnv scheme len false) κ z +
      advantage (scheme.toProtocol len) (fotFixedLen len).toProtocol
        (dummyAdversary 2 _ _) S₀ {0} (corruptStringOTSenderEnv scheme len true) κ z +
      advantage (scheme.toProtocol len) (fotFixedLen len).toProtocol
        (dummyAdversary 2 _ _) S₁ {1} (corruptStringOTReceiverEnv S₀ len) κ z := by
  have hacc (b : Bool) : (scheme.acceptProb len κ b : ℝ) ≤
      Game.succProbability (exec (fotFixedLen len).toProtocol S₀ {0}
        (corruptStringOTSenderEnv scheme len b) κ z).eval +
      advantage (scheme.toProtocol len) (fotFixedLen len).toProtocol
        (dummyAdversary 2 _ _) S₀ {0} (corruptStringOTSenderEnv scheme len b) κ z := by
    have h := Game.succProbability_le_add_of_advantage_le
      (g₀ := (exec (scheme.toProtocol len) (dummyAdversary 2 _ _) {0}
        (corruptStringOTSenderEnv scheme len b) κ z).eval)
      (g₁ := (exec (fotFixedLen len).toProtocol S₀ {0}
        (corruptStringOTSenderEnv scheme len b) κ z).eval) le_rfl
    have hreal : Game.succProbability (exec (scheme.toProtocol len) (dummyAdversary 2 _ _) {0}
        (corruptStringOTSenderEnv scheme len b) κ z).eval = scheme.acceptProb len κ b := by
      rw [eval_exec_real_corruptStringOTSenderEnv]; rfl
    rw [hreal] at h
    simpa only [advantage, NNReal.coe_add] using NNReal.coe_le_coe.mpr h
  have hrec : (Game.succProbability (exec (scheme.toProtocol len) (dummyAdversary 2 _ _) {1}
        (corruptStringOTReceiverEnv S₀ len) κ z).eval : ℝ) ≤
      (2⁻¹ : ℝ) ^ (len κ) +
      advantage (scheme.toProtocol len) (fotFixedLen len).toProtocol
        (dummyAdversary 2 _ _) S₁ {1} (corruptStringOTReceiverEnv S₀ len) κ z := by
    have h1 := NNReal.coe_le_coe.mpr (Game.succProbability_le_add_of_advantage_le
      (g₀ := (exec (scheme.toProtocol len) (dummyAdversary 2 _ _) {1}
        (corruptStringOTReceiverEnv S₀ len) κ z).eval)
      (g₁ := (exec (fotFixedLen len).toProtocol S₁ {1}
        (corruptStringOTReceiverEnv S₀ len) κ z).eval) le_rfl)
    have h2 : (Game.succProbability (exec (fotFixedLen len).toProtocol S₁ {1}
        (corruptStringOTReceiverEnv S₀ len) κ z).eval : ℝ) ≤ (2⁻¹ : ℝ) ^ (len κ) := by
      simpa only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat] using
        NNReal.coe_le_coe.mpr (succProb_exec_fotFixedLen_corruptReceiverEnv_le S₀ S₁ len κ z)
    rw [NNReal.coe_add] at h1; dsimp only [advantage]; linarith
  linarith [hacc false, hacc true, hrec,
    succProb_ideal_corruptSender_add_sub_one_le_real scheme S₀ len κ z z]

/-- **Concrete `Game.IndistinguishableWithin` Trade-Off:** at a single security parameter `k`,
concrete dummy-adversary security bounds `eps0` (`C = {0}`) and `eps1` (`C = {1}`) bound
`acceptProb false + acceptProb true` by
`1 + 2^(-len k) + 2 * eps0 k ((n+1)*pS + 2*n + 5) + eps1 k ((2*n+2)*tS + 2*n + 4)`. -/
theorem acceptProb_add_le_of_indistinguishableWithin_fotFixedLen
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    {scheme : PlainStringOT n SState RState InitMsg RMsg SMsg}
    {S₀ S₁ : PlainStringOTSim n InitMsg RMsg SMsg} {len : ℕ → ℕ} {κ pS tS : ℕ} (z : List Bool)
    (hS : scheme.SenderBoundedAt κ pS) (hS₀ : (S₀ κ {0}).IsBounded tS)
    {ε₀ ε₁ : ℕ → ℕ → ℝ≥0}
    (h0 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
        (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg))) κ' =>
        (exec (scheme.toProtocol len) (dummyAdversary 2 _ _) {0} Z κ' z).eval)
      (fun Z κ' => (exec (fotFixedLen len).toProtocol S₀ {0} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₀)
    (h1 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
        (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg))) κ' =>
        (exec (scheme.toProtocol len) (dummyAdversary 2 _ _) {1} Z κ' z).eval)
      (fun Z κ' => (exec (fotFixedLen len).toProtocol S₁ {1} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₁) :
    (scheme.acceptProb len κ false : ℝ) + scheme.acceptProb len κ true ≤
      1 + (2⁻¹ : ℝ) ^ (len κ) +
      2 * ε₀ κ ((n + 1) * pS + 2 * n + 5) +
      ε₁ κ ((2 * n + 2) * tS + 2 * n + 4) := by
  have htr := acceptProb_add_le_one_add_inv_two_pow_add_advantage scheme S₀ S₁ len κ z
  have h0F := NNReal.coe_le_coe.mpr
    (h0 κ ((n + 1) * pS + 2 * n + 5) _ (isQueryBounded_corruptStringOTSenderEnv hS len false z))
  have h0T := NNReal.coe_le_coe.mpr
    (h0 κ ((n + 1) * pS + 2 * n + 5) _ (isQueryBounded_corruptStringOTSenderEnv hS len true z))
  have h1R := NNReal.coe_le_coe.mpr
    (h1 κ ((2 * n + 2) * tS + 2 * n + 4) _ (isQueryBounded_corruptStringOTReceiverEnv hS₀ len z))
  dsimp only [advantage] at htr; linarith

private theorem senderEnv_polyBounded
    {scheme : PlainStringOT n SState RState InitMsg RMsg SMsg} {pS : Polynomial ℕ}
    (hS : ∀ κ, scheme.SenderBoundedAt κ (pS.eval κ)) (len : ℕ → ℕ) (b : Bool) :
    (corruptStringOTSenderEnv scheme len b).PolyBounded
      (C (n + 1) * pS + C (2 * n + 5)) := fun κ z => by
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, ← add_assoc]
  exact isQueryBounded_corruptStringOTSenderEnv (hS κ) len b z

private theorem receiverEnv_polyBounded
    {S₀ : PlainStringOTSim n InitMsg RMsg SMsg} {pD : Polynomial ℕ}
    (hS : ∀ κ, (S₀ κ {0}).IsBounded (pD.eval κ)) (len : ℕ → ℕ) :
    (corruptStringOTReceiverEnv S₀ len).PolyBounded
      (C (2 * n + 2) * pD + C (2 * n + 4)) := fun κ z => by
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, ← add_assoc]
  exact isQueryBounded_corruptStringOTReceiverEnv (hS κ) len z

/-- **Concrete Impossibility against the Dummy Adversary (`EmulatesDummyWithin`).** -/
theorem not_emulatesDummyWithin_fotFixedLen
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    {scheme : PlainStringOT n SState RState InitMsg RMsg SMsg} {len : ℕ → ℕ}
    {pS : Polynomial ℕ} (hS : ∀ κ, scheme.SenderBoundedAt κ (pS.eval κ))
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + (2⁻¹ : ℝ) ^ (len κ) +
      2 * (ε (C (n + 1) * pS + C (2 * n + 5)) κ : ℝ) +
      (ε (C (2 * n + 2) * pD + C (2 * n + 4)) κ : ℝ) <
      (scheme.acceptProb len κ false : ℝ) + scheme.acceptProb len κ true) :
    ¬ EmulatesDummyWithin (scheme.toProtocol len) (fotFixedLen len).toProtocol pD ε := by
  rintro ⟨S, hSp, hadv⟩
  have htr := acceptProb_add_le_one_add_inv_two_pow_add_advantage scheme S S len κ []
  have h0F := NNReal.coe_le_coe.mpr (hadv {0} _ _ (senderEnv_polyBounded hS len false) κ [])
  have h0T := NNReal.coe_le_coe.mpr (hadv {0} _ _ (senderEnv_polyBounded hS len true) κ [])
  have h1R := NNReal.coe_le_coe.mpr
    (hadv {1} _ _ (receiverEnv_polyBounded (fun κ' => hSp κ' {0}) len) κ [])
  linarith

/-- **Concrete Impossibility of Plain-Model UC String OT (`RealizesWithin`).** -/
theorem not_realizesWithin_fotFixedLen
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    {scheme : PlainStringOT n SState RState InitMsg RMsg SMsg} {len : ℕ → ℕ}
    {pS : Polynomial ℕ} (hS : ∀ κ, scheme.SenderBoundedAt κ (pS.eval κ))
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ∀ pD, SimPolyBound g 1 pD →
      1 + (2⁻¹ : ℝ) ^ (len κ) +
        2 * (ε 1 (C (n + 1) * pS + C (2 * n + 5)) κ : ℝ) +
        (ε 1 (C (2 * n + 2) * pD + C (2 * n + 4)) κ : ℝ) <
      (scheme.acceptProb len κ false : ℝ) + scheme.acceptProb len κ true) :
    ¬ RealizesWithin (scheme.toProtocol len) (fotFixedLen len) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨hg, hd⟩ =>
    not_emulatesDummyWithin_fotFixedLen hS pD (ε 1) κ (hgap pD hg) hd

/-- **Asymptotic Impossibility of Plain-Model UC String OT (growing length):** if `len k -> infty`
and honest acceptance probabilities eventually sum to at least `1 + c` for some `c > 0`, no
polynomial-sender-bounded `PlainStringOT n` scheme UC-realizes `fotFixedLen len`. -/
theorem not_realizes_fotFixedLen_of_tendsto
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    {scheme : PlainStringOT n SState RState InitMsg RMsg SMsg} {len : ℕ → ℕ}
    {pS : Polynomial ℕ} (hS : ∀ κ, scheme.SenderBoundedAt κ (pS.eval κ))
    (hlen : Filter.Tendsto len Filter.atTop Filter.atTop)
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      (1 : ℝ) + c ≤ scheme.acceptProb len κ false + scheme.acceptProb len κ true) :
    ¬ Realizes (scheme.toProtocol len) (fotFixedLen len) := by
  intro hreal
  obtain ⟨S, pD, hSp, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim (C (n + 1) * pS + C (2 * n + 5))
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim (C (2 * n + 2) * pD + C (2 * n + 4))
  have hpow : Filter.Tendsto (fun κ => (2⁻¹ : ℝ≥0) ^ (len κ)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (2⁻¹ : ℝ≥0) < 1)).comp hlen
  have h0t : Filter.Tendsto (fun κ => 2 * ε₀ κ) Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using (hε₀_neg.const_mul 2) 0
  have h1t : Filter.Tendsto ε₁ Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using hε₁_neg 0
  have ht : Filter.Tendsto (fun κ => (2⁻¹ : ℝ≥0) ^ (len κ) + 2 * ε₀ κ + ε₁ κ)
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using (hpow.add h0t).add h1t
  obtain ⟨κ, hκ_comp, hκ_lt⟩ := (hcomplete.and (ht.eventually_lt_const hc)).exists
  have htr := acceptProb_add_le_one_add_inv_two_pow_add_advantage scheme S S len κ []
  have h0F := NNReal.coe_le_coe.mpr (hε₀ {0} _ (senderEnv_polyBounded hS len false) κ [])
  have h0T := NNReal.coe_le_coe.mpr (hε₀ {0} _ (senderEnv_polyBounded hS len true) κ [])
  have h1R := NNReal.coe_le_coe.mpr
    (hε₁ {1} _ (receiverEnv_polyBounded (fun κ' => hSp κ' {0}) len) κ [])
  have hltR : ((2⁻¹ : ℝ) ^ (len κ)) + 2 * (ε₀ κ : ℝ) + (ε₁ κ : ℝ) < (c : ℝ) := by
    simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv,
      NNReal.coe_ofNat] using NNReal.coe_lt_coe.mpr hκ_lt
  linarith

/-- **Asymptotic Impossibility of Plain-Model UC String OT (`len k >= 1`):** if `len k >= 1`
eventually and honest acceptance probabilities eventually sum to at least `3 / 2 + c` for some
`c > 0`, no polynomial-sender-bounded `PlainStringOT n` scheme UC-realizes `fotFixedLen len`. -/
theorem not_realizes_fotFixedLen
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    {scheme : PlainStringOT n SState RState InitMsg RMsg SMsg} {len : ℕ → ℕ}
    {pS : Polynomial ℕ} (hS : ∀ κ, scheme.SenderBoundedAt κ (pS.eval κ))
    (hlen : ∀ᶠ κ in Filter.atTop, 1 ≤ len κ)
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      (3 / 2 : ℝ) + c ≤ scheme.acceptProb len κ false + scheme.acceptProb len κ true) :
    ¬ Realizes (scheme.toProtocol len) (fotFixedLen len) := by
  intro hreal
  obtain ⟨S, pD, hSp, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim (C (n + 1) * pS + C (2 * n + 5))
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim (C (2 * n + 2) * pD + C (2 * n + 4))
  have h0t : Filter.Tendsto (fun κ => 2 * ε₀ κ) Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using (hε₀_neg.const_mul 2) 0
  have h1t : Filter.Tendsto ε₁ Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using hε₁_neg 0
  have ht : Filter.Tendsto (fun κ => 2 * ε₀ κ + ε₁ κ) Filter.atTop (nhds 0) := by
    simpa only [add_zero] using h0t.add h1t
  obtain ⟨κ, ⟨hκ_len, hκ_comp⟩, hκ_lt⟩ :=
    ((hlen.and hcomplete).and (ht.eventually_lt_const hc)).exists
  have htr := acceptProb_add_le_one_add_inv_two_pow_add_advantage scheme S S len κ []
  have h0F := NNReal.coe_le_coe.mpr (hε₀ {0} _ (senderEnv_polyBounded hS len false) κ [])
  have h0T := NNReal.coe_le_coe.mpr (hε₀ {0} _ (senderEnv_polyBounded hS len true) κ [])
  have h1R := NNReal.coe_le_coe.mpr
    (hε₁ {1} _ (receiverEnv_polyBounded (fun κ' => hSp κ' {0}) len) κ [])
  have hpow : (2⁻¹ : ℝ) ^ (len κ) ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hκ_len).trans_eq (by norm_num)
  have hltR : 2 * (ε₀ κ : ℝ) + (ε₁ κ : ℝ) < (c : ℝ) := by
    simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat] using NNReal.coe_lt_coe.mpr hκ_lt
  linarith

/-- **Impossibility for Perfectly Complete Plain-Model String OT:** no perfectly complete,
polynomial-sender-bounded `PlainStringOT n` scheme UC-realizes `fotFixedLen len` whenever
`len k >= 1` eventually. -/
theorem not_realizes_fotFixedLen_of_perfectlyComplete
    [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    {scheme : PlainStringOT n SState RState InitMsg RMsg SMsg} {len : ℕ → ℕ}
    {pS : Polynomial ℕ} (hS : ∀ κ, scheme.SenderBoundedAt κ (pS.eval κ))
    (hlen : ∀ᶠ κ in Filter.atTop, 1 ≤ len κ)
    (hcomplete : scheme.PerfectlyComplete len) :
    ¬ Realizes (scheme.toProtocol len) (fotFixedLen len) :=
  not_realizes_fotFixedLen hS hlen (c := 1 / 2) (by norm_num)
    (Filter.Eventually.of_forall fun κ => by
      rw [hcomplete κ false, hcomplete κ true]; norm_num)

/-! ### 4. Closed non-vacuous witnesses (2-message receiver-then-sender OT) -/

/-- Trivial 2-message receiver-then-sender (`n = 1`, `InitMsg = Unit`) plain-model string OT
scheme (insecure, perfectly complete, zero oracle calls) witnessing non-vacuity. -/
@[expose] def trivialPlainStringOT :
    PlainStringOT 1 (List Bool × List Bool) Unit Unit Bool (List Bool × List Bool) where
  sendInit _ msgs := pure ((), (msgs.m₀, msgs.m₁))
  recvStep _ b _ _ _ := pure (b, ())
  sendStep _ _ st _ := pure (st, st)
  recvOut _ b _ msg :=
    match msg with
    | .inr (m₀, m₁) => pure (if b then m₁ else m₀)
    | .inl () => pure []

/-- `trivialPlainStringOT` is `0`-sender-bounded at every security parameter. -/
theorem trivialPlainStringOT_senderBoundedAt (κ : ℕ) :
    trivialPlainStringOT.SenderBoundedAt κ 0 :=
  ⟨fun _ => .pure _ 0, fun _ _ _ => .pure _ 0⟩

/-- `trivialPlainStringOT` is perfectly complete for every length schedule `len`. -/
theorem trivialPlainStringOT_perfectlyComplete (len : ℕ → ℕ) :
    trivialPlainStringOT.PerfectlyComplete len := by
  intro κ b
  have hg : trivialPlainStringOT.acceptGame len κ b = PMF.pure true := by
    simp only [PlainStringOT.acceptGame, PlainStringOT.runHonestRounds, trivialPlainStringOT,
      pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun msgs _ => ?_
    cases b <;> simp [OTMessages.select]
  rw [PlainStringOT.acceptProb, hg, Game.succProbability_pure_true]

private example : ¬ Realizes (trivialPlainStringOT.toProtocol (fun _ => 1))
    (fotFixedLen (fun _ => 1)) :=
  not_realizes_fotFixedLen_of_perfectlyComplete
    (pS := 0) (fun κ => by simpa using trivialPlainStringOT_senderBoundedAt κ)
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (trivialPlainStringOT_perfectlyComplete (fun _ => 1))

private example : ¬ Realizes (trivialPlainStringOT.toProtocol id) (fotFixedLen id) :=
  not_realizes_fotFixedLen_of_tendsto
    (pS := 0) (fun κ => by simpa using trivialPlainStringOT_senderBoundedAt κ)
    Filter.tendsto_id (c := 1) zero_lt_one
    (Filter.Eventually.of_forall fun κ => by
      rw [trivialPlainStringOT_perfectlyComplete id κ false,
        trivialPlainStringOT_perfectlyComplete id κ true]
      norm_num)

private example :
    (exec (trivialPlainStringOT.toProtocol (fun _ => 2)) (dummyAdversary 2 _ _) ∅
      (honestStringOTEnv (fun _ => 2) true) 0 []).eval = PMF.pure true := by
  rw [eval_exec_honestStringOTEnv]
  have h := trivialPlainStringOT_perfectlyComplete (fun _ => 2) 0 true
  rw [PlainStringOT.acceptProb, Game.succProbability_eq_one_iff] at h
  exact h

end Environments

end Cslib.Crypto.Protocols.UC
