/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.WordRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Realize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Certificates
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Dolev–Strong Broadcast from EUF-CMA Signatures

Intermediate step toward `#1212`, advancing `#10521`. This module removes the ideal signature
functionality from the word-state Dolev–Strong protocol `dsWordProtocol` (adapted from
[DolevStrong1983], §4, Theorem 3, pp. 662–663). The protocol `dsWordProtocolOfEUFCMA S n sender t`
runs `dsHybrid` over the signature-based protocol `syncSigProtocol S n sender (t + 1)`, for an
arbitrary `WordSignatureScheme` `S`.

**This module does not prove `Computational.EmulatesOn`.** It proves that the real execution is
computationally close to the execution of `fbc` with the explicit simulator `dsWordSimOfEUFCMA`. It
does not prove that this simulator is strict PPT.

## Proof structure

* **Closeness.** The hybrid protocol, the adversary, and the environment are absorbed into one
  environment of `syncSigProtocol`. The real execution is then an execution of `syncSigProtocol`
  (`exec_dsWordProtocolOfEUFCMA_eq`). The ideal execution is an execution of `fSyncSigWord` with
  `syncSigSim` (`eval_exec_fbc_dsWordSimOfEUFCMA_eq`), by the perfect emulation of `fbc` in
  `CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/WordRealize.lean`. The gap is the
  EUF-CMA advantage of `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/Realize.lean`.
* **Polynomial time of the absorbed environment.** `syncSig_close` requires a strict-PPT environment
  and a cap on the replies of `syncSigProtocol` to it. In general the absorbed environment does not
  satisfy `HasPolyRequestCost`, because an honest party forwards the chains that it receives. The
  proof uses a different bound. Every execution has at most `n * (t + 2)` active round steps, and
  each one enlarges the joint state by a fixed polynomial (`dsHybrid_stepParty_fits`). All other
  activations add a number of bits that depends only on the request length. This bounds every reply
  by a polynomial-time computable cap (`replyCaps_compose_dsHybrid`).

## Scope and model boundary

* **Remaining work under `#1212`.** `Computational.EmulatesOn` needs an eligible simulator, hence
  strict PPT of the composed simulator. When a round ends, `syncSigSim` verifies and forwards all
  buffered injections in one activation, so it is not `SteadyAdversaryAdmissible` and
  `isPPT_compSim_dsWordSim` does not apply to it. The following are not proved here: strict
  PPT of the simulator, `Computational.EmulatesOn`, ideal-side `Computational.ExecCap`, the closed
  `IsPPT` law of the ideal execution, and emulation into a `Computational.Profile.execCut` target.
  `Protocol.IsPPT` for `dsWordProtocolOfEUFCMA` itself is not claimed either.
* **Hypotheses.** `S.EUFCMA` is used only for asymptotic closeness. The adversary must be strict PPT
  and satisfy `AdversaryRequestCostBounded`, and the environment must be strict PPT and satisfy
  `HasPolyRequestCost`. Both request-cost premises quantify over untruncated replies (`#5293`,
  `#10521`). The concrete advantage bound needs none of these premises.
* **Corruption.** Corruption is static. Closeness holds for every threshold parameter `t` when
  `C.card ≤ t` or all parties are corrupted, and for every `C : Finset (Fin n)` when `t = n - 1`.
  Corrupted parties may register arbitrary public keys in round `0`.
* **Fixed parameters.** `n ≥ 1`, `sender`, and `t` are constants, not functions of the security
  parameter. The polynomial bounds have degree and coefficients that grow with `n` and `t`.
* **Communication.** `dsHybrid` omits the cap of two relayed values in [DolevStrong1983] (§4,
  Theorem 3). The `O(n²)` communication bound of that theorem is not claimed.
* **Model.** All statements live in this library's pull-based, adversary-scheduled, word-port UC
  model over the synchronous network `fSyncNet`. No equivalence with interactive Turing machine UC
  [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordProtocolOfEUFCMA`: the signature-based protocol, with
  full network port `Cslib.Crypto.Protocols.UC.DolevStrong.dsSigFullNetPort` and routed network port
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsSigRoutedNetPort`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordSimOfEUFCMA`: the straight-line simulator against
  `fbc`, composed from `dsWordSim` and `syncSigSim`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsRelayLen`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsActiveSize`: length bounds for one active round step.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsRoutedHybrid`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsHybridIface`: `dsHybrid` prepared for composition with a
  subroutine, and its environment-facing word interface.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.exec_dsWordProtocolOfEUFCMA_eq`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_fbc_dsWordSimOfEUFCMA_eq`: exact reductions of
  the real and ideal executions to `syncSigProtocol` and `fSyncSigWord`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.advantage_dsWordProtocolOfEUFCMA_le_eufCma_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.advantage_dsWordProtocolOfEUFCMA_le_eufCma`: the
  distinguishing advantage is at most `n - C.card` times the success probability of an explicit
  EUF-CMA forger, for threshold `t` and for a dishonest majority (`t = n - 1`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordOfEUFCMA_close_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordOfEUFCMA_close`: asymptotic `Computational.Close`
  under `S.EUFCMA`, for threshold `t` and for a dishonest majority.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsHybrid_stepParty_fits`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsHybrid_routed_fits`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.replyCaps_dsHybrid_of_activationBounds`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.replyCaps_compose_dsHybrid`: reply bounds for `dsHybrid`
  over an arbitrary subroutine with `ActivationBounds`, in particular over every strict-PPT
  subroutine.
* `Cslib.Crypto.Protocols.UC.DolevStrong.execCap_dsWordProtocolOfEUFCMA_of_cost`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_absorbHybrid_dsHybrid`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_real_exec_dsWordOfEUFCMA`: real-side
  `Computational.ExecCap`, strict PPT of the absorbed environment, and the closed strict-PPT law of
  the real execution. These hold for every `S` and every static corruption set.

## References

* [D. Dolev and H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3, pp. 662–663.
* [R. Canetti, *Universally Composable Security*][Canetti2020], for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Cslib.Probability.ControlTime
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Protocol, ports, and simulator -/

/-- Full network query type of `dsWordProtocolOfEUFCMA`: party activations beside the routed network
port of `syncSigProtocol`. -/
abbrev DSSigFullNetQ (n : ℕ) : Type := DSNetQ n ⊕ SyncSigRealQ n

/-- Full network reply type of `dsWordProtocolOfEUFCMA`. -/
abbrev DSSigFullNetR (n : ℕ) : Type := DSNetR ⊕ SyncSigRealR n

/-- Dolev–Strong broadcast over `List Bool` payloads with every signature-chain call answered by the
signature-based protocol `syncSigProtocol S n sender (t + 1)`. -/
@[expose] def dsWordProtocolOfEUFCMA (S : WordSignatureScheme) (n : ℕ) (sender : Fin n) (t : ℕ) :
    Protocol n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSSigFullNetQ n) (DSSigFullNetR n) :=
  compose (dsHybrid n sender t (List Bool)) (syncSigProtocol S n sender (t + 1))

/-- Straight-line dummy-adversary simulator for `dsWordProtocolOfEUFCMA` against `fbc`. It runs
`syncSigSim` below the Dolev–Strong simulator `dsWordSim`. No strict-PPT certificate for it is
proved in this module. -/
@[expose] def dsWordSimOfEUFCMA (S : WordSignatureScheme) (n : ℕ) (sender : Fin n) (t : ℕ) :
    ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (BroadcastBackQ n (List Bool)) (BroadcastBackR n (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)) :=
  compSim (dsWordSim n sender t) (hybridSim (syncSigSim S n sender (t + 1)))

/-! ### Concrete reduction to EUF-CMA -/

variable {n : ℕ} {AdvQ AdvR : Type}

/-- The real execution is `syncSigProtocol` run with the hybrid protocol and the adversary absorbed
into the environment. -/
theorem exec_dsWordProtocolOfEUFCMA_eq (S : WordSignatureScheme) (sender : Fin n) (t : ℕ)
    (A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (dsWordProtocolOfEUFCMA S n sender t) A C Z κ z =
      exec (syncSigProtocol S n sender (t + 1)) (dummyAdversary n _ _) C
        (absorbHybrid C (dsHybrid n sender t (List Bool)) (absorbAdversary C A Z)) κ z := by
  rw [exec_eq_exec_dummy, dsWordProtocolOfEUFCMA, exec_compose_dummy]

/-- The ideal broadcast execution is `fSyncSigWord` run with `syncSigSim` and the same absorbed
environment, whenever `C.card ≤ t ∨ C = Finset.univ`. -/
theorem eval_exec_fbc_dsWordSimOfEUFCMA_eq (S : WordSignatureScheme) (sender : Fin n) (t : ℕ)
    (A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fbc n sender (List Bool)).toProtocol (compSim (dsWordSimOfEUFCMA S n sender t) A)
        C Z κ z).eval =
      (exec (fSyncSigWord n sender (t + 1)).toProtocol (syncSigSim S n sender (t + 1)) C
        (absorbHybrid C (dsHybrid n sender t (List Bool)) (absorbAdversary C A Z)) κ z).eval := by
  rw [exec_compSim, dsWordSimOfEUFCMA, ← eval_exec_dsWordProtocol_eq_ideal_adv sender t _ C hC,
    dsWordProtocol, eval_exec_compose_hybridSim]

/-- Concrete EUF-CMA advantage bound with loss `n - C.card` for `dsWordProtocolOfEUFCMA` against
`fbc n sender (List Bool)`, whenever `C.card ≤ t ∨ C = Finset.univ`. It holds for every signature
scheme, adversary, environment, and auxiliary-input sampler, without efficiency hypotheses. It
bounds the distance to one explicit simulator and is not `Computational.EmulatesOn` (`#1212`). -/
theorem advantage_dsWordProtocolOfEUFCMA_le_eufCma_of_card_le (S : WordSignatureScheme)
    (sender : Fin n) (t : ℕ)
    (A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
        (Computational.sampled (exec (dsWordProtocolOfEUFCMA S n sender t) A C Z) draw κ)
        (Computational.sampled (exec (fbc n sender (List Bool)).toProtocol
          (compSim (dsWordSimOfEUFCMA S n sender t) A) C Z) draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability (S.eufCmaGame (syncSigForger S n sender (t + 1) C
          (absorbHybrid C (dsHybrid n sender t (List Bool)) (absorbAdversary C A Z)) draw)
          κ).eval := by
  let Z' := absorbHybrid C (dsHybrid n sender t (List Bool)) (absorbAdversary C A Z)
  have h := advantage_syncSigProtocol_le_eufCma S sender (t + 1) (dummyAdversary n _ _) C Z' draw κ
  have hreal : exec (dsWordProtocolOfEUFCMA S n sender t) A C Z =
      exec (syncSigProtocol S n sender (t + 1)) (dummyAdversary n _ _) C Z' :=
    funext₂ (exec_dsWordProtocolOfEUFCMA_eq S sender t A C Z)
  have hideal : Computational.sampled (exec (fbc n sender (List Bool)).toProtocol
        (compSim (dsWordSimOfEUFCMA S n sender t) A) C Z) draw κ =
      Computational.sampled (exec (fSyncSigWord n sender (t + 1)).toProtocol
        (compSim (syncSigSim S n sender (t + 1)) (dummyAdversary n _ _)) C Z') draw κ :=
    congrArg (PMF.bind _) (funext fun z =>
      (eval_exec_fbc_dsWordSimOfEUFCMA_eq S sender t A C hC Z κ z).trans
        (by rw [exec_compSim, absorbAdversary_dummy]))
  rw [hreal, hideal]
  simpa only [absorbAdversary_dummy] using h

/-- Dishonest-majority case `t = n - 1` of `advantage_dsWordProtocolOfEUFCMA_le_eufCma_of_card_le`:
the bound holds for every static corruption set `C : Finset (Fin n)`. -/
theorem advantage_dsWordProtocolOfEUFCMA_le_eufCma (S : WordSignatureScheme) (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
        (Computational.sampled (exec (dsWordProtocolOfEUFCMA S n sender (n - 1)) A C Z) draw κ)
        (Computational.sampled (exec (fbc n sender (List Bool)).toProtocol
          (compSim (dsWordSimOfEUFCMA S n sender (n - 1)) A) C Z) draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability (S.eufCmaGame (syncSigForger S n sender (n - 1 + 1) C
          (absorbHybrid C (dsHybrid n sender (n - 1) (List Bool)) (absorbAdversary C A Z)) draw)
          κ).eval :=
  advantage_dsWordProtocolOfEUFCMA_le_eufCma_of_card_le S sender (n - 1) A C
    (card_le_pred_or_eq_univ C) Z draw κ

/-! ### Reachable reply caps below `dsHybrid` -/

section Reachable

variable {t : ℕ} [NeZero n] {SQ SR : Type} {subNet : WordPort SQ SR}
  {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
  {P : Machine I (protocolSpec n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) SQ SR)}
  {size : P.State → ℕ} {rep : ℕ → ℕ}

/-- Length bound for the `sendRound` request of one active round step from a joint state of size at
most `x`, over a subroutine with `ActivationBounds` function `rep`. -/
@[expose] def dsRelayLen (n t : ℕ) (rep : ℕ → ℕ) (x : ℕ) : ℕ :=
  4 * x + (2 * n + 2) * rep (2 * n + 1 + x) + 6 * n + 2 * t + 10

/-- Bound for the joint state size after one active round step from a joint state of size at most
`x`. The last summand also bounds the replies to forwarded requests of length at most `u`. -/
@[expose] def dsActiveSize (n t : ℕ) (rep : ℕ → ℕ) (u x : ℕ) : ℕ :=
  7 * x + 3 * rep (2 * n + 1 + x) + 4 +
    rep (dsRelayLen n t rep x + (x + rep (2 * n + 1 + x))) + rep (u + x)

private theorem length_sendRound_query_le {rd : ℕ} (i : Fin n) (hrd : rd ≤ t + 1)
    (chains : Finset (SyncSigChain n (List Bool))) :
    ((syncSigPartyPort n).query (i, .sendRound rd chains)).length ≤
      (encChainSet n chains).length + 2 * n + 2 * t + 5 := by
  have hi : i.val < n := i.isLt
  have hlen : (encNat rd).length ≤ t + 1 := (length_encNat_le_self rd).trans hrd
  change (encProd (encFinEnum (Fin n)) (encSilentOption (encProd encNat (encChainSet n)))
    (i, some (rd, chains))).length ≤ _
  enc_len [encFinEnum_fin_apply]

/-- One `stepParty` activation of `dsHybrid` over a subroutine with `ActivationBounds`. Either the
hybrid state is unchanged and the subroutine state grows by a constant, or one of the at most
`n * (t + 2)` active round steps is consumed and the joint state size is at most `dsActiveSize`. -/
theorem dsHybrid_stepParty_fits {b L κ : ℕ}
    (hP : ActivationBounds P iI (WordInterface.protocol (syncSigPartyPort n) subNet) b size rep)
    (sender i : Fin n) (C : Finset (Fin n)) (sH : DSHybridState n (List Bool)) (sP : P.State)
    {x u : ℕ} (hx : (encDSHybridState n sH).length + size sP ≤ x)
    (hL : dsActiveSize n t rep u x ≤ L) :
    RepliesFitPost P iI (WordInterface.protocol (syncSigPartyPort n) subNet) b L
      (liftParty (((dsHybrid n sender t (List Bool) κ C).handle (.inr (.stepParty i))).run sH)) sP
      fun y s =>
        (y.2 = sH ∧ size s ≤ size sP + rep (2 * n + 1)) ∨
        (dsStepsLeft n t y.2 + 1 ≤ dsStepsLeft n t sH ∧
          (encDSHybridState n y.2).length + size s ≤ dsActiveSize n t rep u x) := by
  have hn : i.val < n := i.isLt
  dsimp only [dsActiveSize] at hL ⊢
  set J := rep (2 * n + 1 + x)
  have hread : ((syncSigPartyPort n).query (i, .readInbox)).length ≤ 2 * n + 1 := by
    change (encProd (encFinEnum (Fin n)) (encSilentOption (encProd encNat (encChainSet n)))
      (i, none)).length ≤ _
    enc_len [encFinEnum_fin_apply]
  have hJ₁ : rep (2 * n + 1) ≤ J := hP.mono (Nat.le_add_right _ _)
  have hJ₂ : rep (2 * n + 1 + size sP) ≤ J := hP.mono (by omega)
  dsimp only [dsHybrid, StateT.run]
  split_ifs
  · exact .pure (.inl ⟨rfl, Nat.le_add_right _ _⟩)
  rw [liftParty_bind, liftParty_query]
  refine (hP.query_fits (q := .inl (i, .readInbox)) hread le_rfl
    (hJ₂.trans (by omega))).bind fun r s ⟨hr, hs⟩ => ?_
  rcases r with _ | (⟨rd, inbox⟩ | _)
  · exact .pure (.inl ⟨rfl, hs⟩)
  · have hinb : (encChainSet n inbox).length ≤ J := by
      change ((syncSigPartyPort n).reply _).length ≤ _ at hr
      rw [length_syncSigPartyPort_reply] at hr
      dsimp only at hr
      omega
    dsimp only
    rcases length_dsRoundCompute_le (t := t) sender i rd inbox sH with h | ⟨hdrop, hrd, hH, hch⟩
    · rw [h]
      exact .pure (.inl ⟨rfl, hs⟩)
    cases hres : (dsRoundCompute sender t i rd inbox sH).2 with
    | none => exact .pure (.inr (by constructor <;> dsimp only <;> omega))
    | some chains =>
      have hmul := Nat.mul_le_mul_left (2 * n + 2) hinb
      have hc := hch chains hres
      have hz : ((syncSigPartyPort n).query (i, .sendRound rd chains)).length ≤
          dsRelayLen n t rep x := by
        have hz := length_sendRound_query_le i hrd chains
        change _ ≤ 4 * x + (2 * n + 2) * J + 6 * n + 2 * t + 10
        omega
      have hm : rep (dsRelayLen n t rep x) ≤ rep (dsRelayLen n t rep x + (x + J)) :=
        hP.mono (Nat.le_add_right _ _)
      dsimp only
      rw [liftParty_bind, liftParty_query]
      exact (hP.query_fits (q := .inl (i, .sendRound rd chains)) hz (by omega : size s ≤ x + J)
        (by omega)).bind fun _ s' ⟨_, hs'⟩ => .pure
          (.inr (by constructor <;> dsimp only <;> omega))
  · exact .pure (.inl ⟨rfl, hs⟩)

/-- `dsHybrid` wrapped for composition with a subroutine whose network port has queries `SQ` and
replies `SR`, behind static-corruption routing. -/
abbrev dsRoutedHybrid (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n)) (SQ SR : Type) :=
  routeCorrupt C (hybridWrap (NQ := SQ) (NR := SR) (dsHybrid n sender t (List Bool) κ C))

/-- Environment-facing word interface of `dsHybrid` composed with a subroutine network port. -/
abbrev dsHybridIface (subNet : WordPort SQ SR) :=
  WordInterface.exec (broadcastPartyPort n .bits)
    (WordPort.sum (broadcastPartyPort n .bits) (WordPort.sum (dsNetPort n) subNet))

private theorem forward_fits {b L κ : ℕ}
    (hP : ActivationBounds P iI (WordInterface.protocol (syncSigPartyPort n) subNet) b size rep)
    (sender : Fin n) (C : Finset (Fin n)) (sq : SQ) (sH : DSHybridState n (List Bool))
    (sP : P.State) (hL : rep (((WordInterface.protocol (syncSigPartyPort n) subNet).request
      (.inr sq)).length + size sP) + 2 ≤ L) :
    RepliesFitPost P iI (WordInterface.protocol (syncSigPartyPort n) subNet) b L
      (((dsRoutedHybrid sender t κ C SQ SR).handle (.inr (.inr (.inr sq)))).run sH) sP fun y s =>
        ((dsHybridIface (n := n) subNet).reply (.inr (.inr (.inr sq))) y.1).length ≤ L ∧ y.2 = sH ∧
          size s ≤ size sP + rep ((WordInterface.protocol (syncSigPartyPort n) subNet).request
            (.inr sq)).length := by
  have hrun : ((dsRoutedHybrid sender t κ C SQ SR).handle (.inr (.inr (.inr sq)))).run sH =
      (fun a => (Sum.inr (Sum.inr a), sH)) <$> ProbOracleComp.query (Sum.inr sq) :=
    (StateT.run_map _ _ _).trans
      ((congrArg _ (hybridWrap_handle_inr_inr _ _ _)).trans (Functor.map_map _ _ _))
  rw [hrun]
  exact .map ((hP.query_fits le_rfl le_rfl (by omega)).mono fun r s ⟨hr, hs⟩ =>
    ⟨(Nat.add_le_add_right hr 2).trans hL, rfl, hs⟩)

/-- One routed activation of `dsHybrid` over a subroutine with `ActivationBounds`. Its reply fits.
Moreover, either the joint state grows by a bound that depends only on the request length, or one
active round step is consumed and the joint state size is at most `dsActiveSize`. -/
theorem dsHybrid_routed_fits {b L κ : ℕ}
    (hP : ActivationBounds P iI (WordInterface.protocol (syncSigPartyPort n) subNet) b size rep)
    (sender : Fin n) (C : Finset (Fin n)) (q) (sH : DSHybridState n (List Bool)) (sP : P.State)
    {x u : ℕ} (hx : (encDSHybridState n sH).length + size sP ≤ x)
    (hu : (dsHybridIface subNet).requestCost (.inr q) ≤ u)
    (hL : dsActiveSize n t rep u x + 3 ≤ L) :
    RepliesFitPost P iI (WordInterface.protocol (syncSigPartyPort n) subNet) b L
      (((dsRoutedHybrid sender t κ C SQ SR).handle q).run sH) sP fun y s =>
        ((dsHybridIface subNet).reply q y.1).length ≤ L ∧
        ((dsStepsLeft n t y.2 ≤ dsStepsLeft n t sH ∧
            (encDSHybridState n y.2).length + size s ≤ (encDSHybridState n sH).length + size sP +
              (dsHybridIface subNet).requestCost (.inr q) * (rep (u + 2 * n + 1) + 2)) ∨
          (dsStepsLeft n t y.2 + 1 ≤ dsStepsLeft n t sH ∧
            (encDSHybridState n y.2).length + size s ≤ dsActiveSize n t rep u x)) := by
  have hxL : x + rep (u + x) + 3 ≤ L := by
    dsimp only [dsActiveSize] at hL
    omega
  have hcost : rep (u + 2 * n + 1) + 2 ≤
      (dsHybridIface subNet).requestCost (.inr q) * (rep (u + 2 * n + 1) + 2) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rcases q with ⟨i, y⟩ | (⟨i, y⟩ | (⟨⟨i⟩⟩ | sq))
  · by_cases hi : i ∈ C
    · simp only [dsRoutedHybrid, routeCorrupt, hi, ↓reduceIte]
      exact .pure ⟨Nat.zero_le _, .inl ⟨le_rfl, Nat.le_add_right _ _⟩⟩
    · simp only [dsRoutedHybrid, routeCorrupt, hi, ↓reduceIte]
      obtain ⟨r, hr, hst, hrep, hlen⟩ := dsHybrid_handle_party (t := t) (κ := κ) sender i y C sH
      refine (congrArg (fun p => RepliesFitPost P iI _ b L (liftParty p) sP _) hr).mpr
        (.pure ⟨hrep.trans (by omega), .inl ⟨hst.le, ?_⟩⟩)
      have hc := Nat.mul_le_mul_left (((broadcastPartyPort n .bits).query (i, y)).length + 1)
        (Nat.le_add_left 2 (rep (u + 2 * n + 1)))
      change _ ≤ _ + (((broadcastPartyPort n .bits).query (i, y)).length + 1) * _
      omega
  · have hrun : ((dsRoutedHybrid sender t κ C SQ SR).handle (.inr (.inl (i, y)))).run sH =
        pure (.inl none, sH) := by
      change StateT.run (if i ∈ C then Sum.inl <$> (hybridWrap (NQ := SQ) (NR := SR)
        (dsHybrid n sender t (List Bool) κ C)).handle (.inl (i, y)) else pure (.inl none)) sH = _
      split_ifs with hi
      · have hidle : ((dsHybrid n sender t (List Bool) κ C).handle (.inl (i, y))).run sH =
            pure (none, sH) := by
          simp only [dsHybrid, hi, ↓reduceIte]
          rfl
        exact (StateT.run_map _ _ _).trans (congrArg (fun p => _ <$> liftParty p) hidle)
      · rfl
    rw [hrun]
    exact .pure ⟨(show _ ≤ 1 from le_rfl).trans (by omega), .inl ⟨le_rfl, Nat.le_add_right _ _⟩⟩
  · have hrun : ((dsRoutedHybrid sender t κ C SQ SR).handle (.inr (.inr (.inl (.stepParty i))))).run
        sH = (fun p => (Sum.inr (Sum.inl p.1), p.2)) <$>
          liftParty (((dsHybrid n sender t (List Bool) κ C).handle (.inr (.stepParty i))).run sH) :=
      (StateT.run_map _ _ _).trans
        ((congrArg _ (hybridWrap_handle_inr_inl _ _ _)).trans (Functor.map_map _ _ _))
    rw [hrun]
    have h1 : rep (2 * n + 1) ≤ rep (u + 2 * n + 1) := hP.mono (by omega)
    refine .map ((dsHybrid_stepParty_fits hP sender i C sH sP hx (u := u)
      ((Nat.le_add_right _ 3).trans hL)).mono
      fun r s hr => ⟨(show _ ≤ 2 from le_rfl).trans (by omega), hr.imp_left fun ⟨h, hs⟩ =>
        ⟨(congrArg _ h).le, ?_⟩⟩)
    dsimp only
    rw [h]
    omega
  · have hq : ((WordInterface.protocol (syncSigPartyPort n) subNet).request (.inr sq)).length + 3 ≤
        u := hu
    have h1 := hP.mono (Nat.add_le_add ((Nat.le_add_right _ 3).trans hq)
      ((Nat.le_add_left _ _).trans hx))
    have h2 := hP.mono (((Nat.le_add_right _ 3).trans hq).trans (Nat.le_add_right u (2 * n + 1)))
    refine (forward_fits hP sender C sq sH sP (by omega)).mono fun y s ⟨hr, hy, hs⟩ =>
      ⟨hr, .inl ⟨(congrArg _ hy).le, ?_⟩⟩
    rw [hy]
    simp only [← Nat.add_assoc] at h2
    omega

omit [NeZero n] in
/-- One activation preserves the invariant `size + remaining cost * G ≤ X (N - steps left)`. -/
private theorem next_potential {X : ℕ → ℕ} {N B l l' p p' k c G : ℕ}
    (hXm : Monotone X) (hX : ∀ j, dsActiveSize n t rep B (X j) + X j ≤ X (j + 1)) (hl : l ≤ N)
    (hp : p + (k + c) * G ≤ X (N - l))
    (h : (l' ≤ l ∧ p' ≤ p + c * G) ∨ (l' + 1 ≤ l ∧ p' ≤ dsActiveSize n t rep B (X (N - l)))) :
    p' + k * G ≤ X (N - l') := by
  rw [Nat.add_mul] at hp
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hXm (show N - l ≤ N - l' by omega)
    omega
  · have h3 := hXm (show N - l + 1 ≤ N - l' by omega)
    have h4 := hX (N - l)
    omega

/-- `dsActiveSize` is polynomial-time computable in the activation parameters whenever its arguments
and the bound function `rep` are. -/
theorem computable_dsActiveSize (n t : ℕ) {rep : EnvParam → ℕ → ℕ}
    (hrep : ∀ z : EnvParam → ℕ, ComputableInPolyTime z encEnvParam encUnary →
      ComputableInPolyTime (fun e => rep e (z e)) encEnvParam encUnary)
    {u x : EnvParam → ℕ} (hu : ComputableInPolyTime u encEnvParam encUnary)
    (hx : ComputableInPolyTime x encEnvParam encUnary) :
    ComputableInPolyTime (fun e => dsActiveSize n t (rep e) (u e) (x e)) encEnvParam encUnary := by
  have hadd {J K : EnvParam → ℕ} (hJ : ComputableInPolyTime J encEnvParam encUnary)
      (hK : ComputableInPolyTime K encEnvParam encUnary) :
      ComputableInPolyTime (fun e => J e + K e) encEnvParam encUnary := by
    clear hrep
    fun_prop
  have hrelay {J : EnvParam → ℕ} (hJ : ComputableInPolyTime J encEnvParam encUnary) :
      ComputableInPolyTime (fun e => 4 * x e + (2 * n + 2) * J e + 6 * n + 2 * t + 10)
        encEnvParam encUnary := by
    clear hrep
    fun_prop
  have hactive {J K U : EnvParam → ℕ} (hJ : ComputableInPolyTime J encEnvParam encUnary)
      (hK : ComputableInPolyTime K encEnvParam encUnary)
      (hU : ComputableInPolyTime U encEnvParam encUnary) :
      ComputableInPolyTime (fun e => 7 * x e + 3 * J e + 4 + K e + U e) encEnvParam encUnary := by
    clear hrep
    fun_prop
  have h₁ := hrep (fun e => 2 * n + 1 + x e) (hadd (.const _) hx)
  exact hactive h₁ (hrep _ (hadd (hrelay h₁) (hadd hx h₁))) (hrep _ (hadd hu hx))

/-- Reachable reply caps for `dsHybrid` over any family of subroutine machines `P` with
`ActivationBounds`, for an environment `Z` with `HasPolyRequestCost`: on the replies of `P` to
`dsHybrid`, and on the replies of the composition to `Z`. The bound function `rep` may depend on the
activation parameters, but must be polynomial-time computable in them. -/
theorem replyCaps_dsHybrid_of_activationBounds {P : ℕ → Finset (Fin n) → Machine I
      (protocolSpec n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) SQ SR)}
    (sender : Fin n) (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSNetQ n ⊕ SQ))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSNetR ⊕ SR))}
    (hZ : HasPolyRequestCost (broadcastPartyPort n .bits)
      (WordPort.sum (broadcastPartyPort n .bits) (WordPort.sum (dsNetPort n) subNet)) Z)
    {rep : EnvParam → ℕ → ℕ} {i₀ : EnvParam → ℕ}
    (hrep : ∀ z : EnvParam → ℕ, ComputableInPolyTime z encEnvParam encUnary →
      ComputableInPolyTime (fun e => rep e (z e)) encEnvParam encUnary)
    (hi₀ : ComputableInPolyTime i₀ encEnvParam encUnary) (size : ∀ κ, (P κ C).State → ℕ)
    (hinit : ∀ e : EnvParam, ∀ s ∈ (P e.secParam C).init.eval.support, size e.secParam s ≤ i₀ e)
    (hP : ∀ e : EnvParam, ActivationBounds (P e.secParam C) iI
      (WordInterface.protocol (syncSigPartyPort n) subNet) e.replyBound (size e.secParam)
      (rep e)) :
    Computational.ReplyCap P iI (syncSigPartyPort n) subNet C
        (fun κ z => (dsRoutedHybrid sender t κ C SQ SR).link (Z κ z)) ∧
      Computational.ReplyCap (fun κ set => (dsRoutedHybrid sender t κ set SQ SR).comp (P κ set))
        iI (broadcastPartyPort n .bits)
        (WordPort.sum (broadcastPartyPort n .bits) (WordPort.sum (dsNetPort n) subNet)) C Z := by
  obtain ⟨B, hB, hZB⟩ := hZ
  let b (e : EnvParam) := B (e.secParam, e.aux)
  let N := n * (t + 2)
  let x₀ (e : EnvParam) := (encDSHybridState n {}).length + i₀ e +
    b e * (rep e (b e + 2 * n + 1) + 2)
  let X (e : EnvParam) (j : ℕ) := (fun x => dsActiveSize n t (rep e) (b e) x + x)^[j] (x₀ e)
  let cap (e : EnvParam) := X e (N + 1) + 3
  have hb : ComputableInPolyTime b encEnvParam encUnary := by realize_ppt [b]
  have hcap : ComputableInPolyTime cap encEnvParam encUnary := by
    have _ := hrep (fun e => b e + 2 * n + 1) (by fun_prop)
    have hx₀ : ComputableInPolyTime x₀ encEnvParam encUnary := by realize_ppt [x₀]
    have hX (j : ℕ) : ComputableInPolyTime (fun e => X e j) encEnvParam encUnary := by
      induction j with
      | zero => exact hx₀
      | succ j ih =>
        simp only [X, Function.iterate_succ_apply'] at ih ⊢
        have _ := computable_dsActiveSize n t hrep hb ih
        clear hrep
        fun_prop
    have _ := hX (N + 1)
    realize_ppt [cap]
  have hXm (e) : Monotone (X e) := fun _ _ h => Function.monotone_iterate_of_id_le
    (f := fun x => dsActiveSize n t (rep e) (b e) x + x) (fun x => Nat.le_add_left x _) h (x₀ e)
  have hXs (e j) : dsActiveSize n t (rep e) (b e) (X e j) + X e j ≤ X e (j + 1) :=
    (Function.iterate_succ_apply' (fun x => dsActiveSize n t (rep e) (b e) x + x) j (x₀ e)).ge
  let inv (e : EnvParam) (k : ℕ) (sH : DSHybridState n (List Bool)) (sP : (P e.secParam C).State) :=
    k ≤ b e ∧ (encDSHybridState n sH).length + size e.secParam sP +
      k * (rep e (b e + 2 * n + 1) + 2) ≤ X e (N - dsStepsLeft n t sH)
  have hfit (e : EnvParam) (sP) (hs : sP ∈ (P e.secParam C).init.eval.support) :=
    RepliesFitPost.runFrom_comp_of_inv (L := cap e)
      (W := dsRoutedHybrid sender t e.secParam C SQ SR) (inv e) (fun k q sH sP ⟨hk, hpot⟩ =>
        (dsHybrid_routed_fits (hP e) sender C q sH sP ((Nat.le_add_right _ _).trans hpot) (u := b e)
          ((Nat.le_add_left _ _).trans hk) (by
            have h1 := hXs e (N - dsStepsLeft n t sH)
            have h2 := hXm e (Nat.add_le_add_right (Nat.sub_le N (dsStepsLeft n t sH)) 1)
            change dsActiveSize n t (rep e) (b e) _ + 3 ≤ X e (N + 1) + 3
            omega)).mono fun y s ⟨hr, hy⟩ =>
              ⟨hr, (Nat.le_add_right _ _).trans hk, next_potential (hXm e) (hXs e)
                (dsStepsLeft_le n t sH) hpot hy⟩)
      (hZB e.secParam e.aux) ({} : DSHybridState n (List Bool)) sP
      ⟨le_rfl, le_trans (Nat.add_le_add_right (Nat.add_le_add_left (hinit e sP hs) _) _)
        (hXm e (Nat.zero_le _))⟩
  refine ⟨⟨cap, hcap, fun e State oracle sO s0 hs0 => ?_⟩,
    ⟨cap, hcap, fun e State oracle sO s0 hs0 => ?_⟩⟩
  · dsimp only
    rw [show (dsRoutedHybrid sender t e.secParam C SQ SR).link (Z e.secParam e.aux) = _ from
      pure_bind _ _]
    exact (RepliesFitPost.map (post := fun _ _ => True) (hfit e s0 hs0).1).1 State oracle sO
  · obtain ⟨sH, sP⟩ := s0
    supp_cases hs0 [Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure] with ⟨_, hsP, _, hsH, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hsH
    exact (hfit e sP hsP).2 State oracle sO

/-- Reply-length and state-growth bound read off a closed strict-PPT certificate, with the
parameter-dependent offset `a`. -/
private def subRep (cD dD cG dG a z : ℕ) : ℕ :=
  gluePoly cD dD (a + 2 * z) + gluePoly cG dG (a + 2 * z)

private theorem subRep_mono (cD dD cG dG a : ℕ) : Monotone (subRep cD dD cG dG a) := fun _ _ h =>
  Nat.add_le_add (gluePoly_mono_right cD dD (by omega)) (gluePoly_mono_right cG dG (by omega))

private theorem computable_subRep (cD dD cG dG : ℕ) {a z : EnvParam → ℕ}
    (ha : ComputableInPolyTime a encEnvParam encUnary)
    (hz : ComputableInPolyTime z encEnvParam encUnary) :
    ComputableInPolyTime (fun e => subRep cD dD cG dG (a e) (z e)) encEnvParam encUnary := by
  realize_ppt [subRep, gluePoly]

/-- Reachable reply caps for `dsHybrid` over any strict-PPT subroutine `σ`, for an environment `Z`
with `HasPolyRequestCost`: the replies of `σ` to the absorbed environment, and the replies of
`compose (dsHybrid ..) σ` to `Z`. The absorbed environment has no request-cost bound of its own,
because honest parties forward the chains they receive. The proof uses that at most `n * (t + 2)`
round steps are active and that each one enlarges the joint state by a fixed polynomial. -/
theorem replyCaps_compose_dsHybrid {NQ NR : Type} {nq : WordPort NQ NR}
    {σ : Protocol n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) NQ NR}
    (hσ : σ.IsPPT (syncSigPartyPort n) nq) (sender : Fin n) (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool))
        (DSNetQ n ⊕ RoutedNetQ n (SyncSigIn n (List Bool)) NQ))
      (RoutedNetR (BroadcastOutput (List Bool))
        (DSNetR ⊕ RoutedNetR (SyncSigOut n (List Bool)) NR))}
    (hZ : HasPolyRequestCost (broadcastPartyPort n .bits) (WordPort.sum (broadcastPartyPort n .bits)
      (WordPort.sum (dsNetPort n) (WordPort.sum (syncSigPartyPort n) nq))) Z) :
    Computational.ReplyCap (fun κ set => corruptRouter set (σ κ set)) WordInterface.empty
        (syncSigPartyPort n) (WordPort.sum (syncSigPartyPort n) nq) C
        (absorbHybrid C (dsHybrid n sender t (List Bool)) Z) ∧
      Computational.ReplyCap
        (fun κ set => corruptRouter set (compose (dsHybrid n sender t (List Bool)) σ κ set))
        WordInterface.empty (broadcastPartyPort n .bits) (WordPort.sum (broadcastPartyPort n .bits)
          (WordPort.sum (dsNetPort n) (WordPort.sum (syncSigPartyPort n) nq))) C Z := by
  let iJ := WordInterface.protocol (syncSigPartyPort n) (WordPort.sum (syncSigPartyPort n) nq)
  obtain ⟨d⟩ : Machine.IsPPTFamily (fun κ C => corruptRouter C (σ κ C)) WordInterface.empty iJ :=
    hσ.corruptRouter (WordPort.computable_partyIndex (syncSigInPort n))
  obtain ⟨cI, dI, -, -, hinit⟩ := d.init_length_le
  obtain ⟨cD, dD, cG, dG, -, -, -, -, hact⟩ := d.exists_empty_handle_bounds
  let N := Nat.card (Finset (Fin n))
  let a (e : EnvParam) := 4 * e.secParam + 2 * N + 4 * Nat.card iJ.Channel + 8
  have hcaps := replyCaps_dsHybrid_of_activationBounds (t := t)
    (P := fun κ C => corruptRouter C (σ κ C)) sender C hZ
    (rep := fun e => subRep cD dD cG dG (a e))
    (i₀ := fun e => gluePoly cI dI (2 * e.secParam + N + 2))
    (fun z hz => computable_subRep cD dD cG dG (by realize_ppt [a]) hz) (by realize_ppt [gluePoly])
    (fun κ s => ((d.codec κ C).enc s).length)
    (fun e s hs => hinit e.secParam C s hs) fun e =>
      ⟨subRep_mono cD dD cG dG (a e), fun q s y hy => by
        obtain ⟨h1, h2⟩ := hact ⟨e.secParam, e.replyBound, C⟩ q s y hy
        dsimp only [iJ] at h1 h2
        refine ⟨(h1.trans (gluePoly_mono_right cD dD ?_)).trans (Nat.le_add_right _ _),
          h2.trans (Nat.add_le_add_left ((gluePoly_mono_right cG dG ?_).trans
            (Nat.le_add_left _ _)) _)⟩ <;> dsimp only [a, N, iJ] <;> omega⟩
  refine ⟨hcaps.1, ?_⟩
  simpa only [compose, corruptRouter_comp] using hcaps.2

end Reachable

/-! ### Asymptotic closeness and closed strict-PPT real execution -/

section Asymptotic

variable [NeZero n] {t : ℕ}

/-- Full network word port of `dsWordProtocolOfEUFCMA`. -/
abbrev dsSigFullNetPort (n : ℕ) [NeZero n] : WordPort (DSSigFullNetQ n) (DSSigFullNetR n) :=
  WordPort.sum (dsNetPort n) (syncSigRealNetPort n)

/-- Statically routed network word port of `dsWordProtocolOfEUFCMA`. -/
abbrev dsSigRoutedNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)) :=
  WordPort.sum (broadcastPartyPort n .bits) (dsSigFullNetPort n)

variable {control : WordPort AdvQ AdvR}
  {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
    (DSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR}
  {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) AdvQ AdvR}

/-- Real-side `Computational.ExecCap` for `dsWordProtocolOfEUFCMA`, for every signature scheme,
static corruption set, and threshold parameter. Neither `S.EUFCMA` nor strict PPT of `Z` is needed.
The ideal-side counterpart is not proved in this module (`#1212`, `#10521`). -/
theorem execCap_dsWordProtocolOfEUFCMA_of_cost (S : WordSignatureScheme) (sender : Fin n) (t : ℕ)
    (hA : A.IsPPT (dsSigRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (dsSigRoutedNetPort n) control A)
    (C : Finset (Fin n)) (hZ : HasPolyRequestCost (broadcastPartyPort n .bits) control Z) :
    Computational.ExecCap (broadcastPartyPort n .bits) (dsSigFullNetPort n) control
      (dsWordProtocolOfEUFCMA S n sender t) A C Z :=
  ⟨(hA.liftAdversary (party := broadcastPartyPort n .bits)).replyCapOn_of_cost C Z hZ,
    (replyCaps_compose_dsHybrid (syncSigProtocol_isPPT S n sender (t + 1)) sender C
      (hasPolyRequestCost_absorbAdversary (broadcastPartyPort n .bits) (dsSigRoutedNetPort n)
        control hA_cost C Z hZ)).2⟩

/-- The environment of `syncSigProtocol` that runs `dsHybrid`, the adversary `A`, and the
environment `Z` is strict PPT, for every static corruption set and threshold parameter. -/
theorem isPPT_absorbHybrid_dsHybrid (sender : Fin n) (t : ℕ)
    (hA : A.IsPPT (dsSigRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (dsSigRoutedNetPort n) control A)
    (C : Finset (Fin n)) (hZ : Z.IsPPT (broadcastPartyPort n .bits) control)
    (hZ_cost : HasPolyRequestCost (broadcastPartyPort n .bits) control Z) :
    (absorbHybrid C (dsHybrid n sender t (List Bool)) (absorbAdversary C A Z)).IsPPT
      (syncSigPartyPort n) (syncSigRealNetPort n) := by
  have hparty := WordPort.computable_partyIndex (n := n) (broadcastInputPort (.bits))
  have hρ := dsHybrid_isPPT n sender t
  obtain ⟨cap, hcap, hreach⟩ := ((hρ.hybridWrap (nq := syncSigRealNetPort n)).routeCorrupt
    hparty).replyCapOn_of_cost C (absorbAdversary C A Z)
      (hasPolyRequestCost_absorbAdversary (broadcastPartyPort n .bits) (dsSigRoutedNetPort n)
        control hA_cost C Z hZ_cost)
  exact Environment.IsPPT.absorbHybrid_of_reachable hparty
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := broadcastPartyPort n .bits)).replyCapOn_of_cost C Z hZ_cost))
    hρ C cap hcap hreach

/-- Intermediate step toward `#1212`, weaker than `Computational.EmulatesOn`: under `S.EUFCMA`, the
real execution of `dsWordProtocolOfEUFCMA` is computationally close to the execution of
`fbc n sender (List Bool)` with the simulator `dsWordSimOfEUFCMA`, whenever
`C.card ≤ t ∨ C = Finset.univ`. No ideal signature functionality occurs in the real execution. Fixed
`n ≥ 1` and `t`, static corruption, `AdversaryRequestCostBounded` adversary, `HasPolyRequestCost`
environment (`#5293`, `#10521`), without the two-value relay cap of [DolevStrong1983], not ITM UC
[Canetti2020]. Strict PPT of the simulator is not claimed. -/
theorem dsWordOfEUFCMA_close_of_card_le (S : WordSignatureScheme) (hS : S.EUFCMA)
    (sender : Fin n) (t : ℕ) (hA : A.IsPPT (dsSigRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (dsSigRoutedNetPort n) control A)
    (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ)
    (hZ : Z.IsPPT (broadcastPartyPort n .bits) control)
    (hZ_cost : HasPolyRequestCost (broadcastPartyPort n .bits) control Z) :
    Computational.Close (exec (dsWordProtocolOfEUFCMA S n sender t) A C Z)
      (exec (fbc n sender (List Bool)).toProtocol
        (compSim (dsWordSimOfEUFCMA S n sender t) A) C Z) := by
  let Z' := absorbHybrid C (dsHybrid n sender t (List Bool)) (absorbAdversary C A Z)
  have hcap := (replyCaps_compose_dsHybrid (t := t)
    (syncSigProtocol_isPPT S n sender (t + 1)) sender C
    (hasPolyRequestCost_absorbAdversary (broadcastPartyPort n .bits) (dsSigRoutedNetPort n)
      control hA_cost C Z hZ_cost)).1
  have h := syncSig_close S hS n sender (t + 1) (dummyAdversary n _ _) C Z'
    (by simpa only [absorbAdversary_dummy] using
      isPPT_absorbHybrid_dsHybrid sender t hA hA_cost C hZ hZ_cost)
    (by simpa only [Computational.ProtocolCap, absorbAdversary_dummy] using hcap)
  rw [show exec (dsWordProtocolOfEUFCMA S n sender t) A C Z = _ from
    funext₂ (exec_dsWordProtocolOfEUFCMA_eq S sender t A C Z)]
  refine h.trans (Computational.Close.of_eval_eq fun κ z => ?_)
  rw [eval_exec_fbc_dsWordSimOfEUFCMA_eq S sender t A C hC, exec_compSim, absorbAdversary_dummy]

/-- Dishonest-majority case `t = n - 1` of `dsWordOfEUFCMA_close_of_card_le`, with the same model
boundary: closeness holds for every static corruption set `C : Finset (Fin n)`. This is weaker than
`Computational.EmulatesOn`, since strict PPT of the simulator is not claimed (`#1212`). -/
theorem dsWordOfEUFCMA_close (S : WordSignatureScheme) (hS : S.EUFCMA) (sender : Fin n)
    (hA : A.IsPPT (dsSigRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (dsSigRoutedNetPort n) control A)
    (C : Finset (Fin n)) (hZ : Z.IsPPT (broadcastPartyPort n .bits) control)
    (hZ_cost : HasPolyRequestCost (broadcastPartyPort n .bits) control Z) :
    Computational.Close (exec (dsWordProtocolOfEUFCMA S n sender (n - 1)) A C Z)
      (exec (fbc n sender (List Bool)).toProtocol
        (compSim (dsWordSimOfEUFCMA S n sender (n - 1)) A) C Z) :=
  dsWordOfEUFCMA_close_of_card_le S hS sender (n - 1) hA hA_cost C (card_le_pred_or_eq_univ C) hZ
    hZ_cost

/-- The output law of the untruncated real execution of `dsWordProtocolOfEUFCMA` is realized by one
uniform closed strict-PPT machine in `(1^κ, z)`, for every signature scheme, static corruption set,
and threshold parameter (fixed `(S, n, sender, t, control, A, C, Z)`, no `S.EUFCMA`). The law of the
ideal execution is not covered (`#1212`). -/
theorem isPPT_real_exec_dsWordOfEUFCMA (S : WordSignatureScheme) (sender : Fin n) (t : ℕ)
    (hA : A.IsPPT (dsSigRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (dsSigRoutedNetPort n) control A)
    (C : Finset (Fin n)) (hZ : Z.IsPPT (broadcastPartyPort n .bits) control)
    (hZ_cost : HasPolyRequestCost (broadcastPartyPort n .bits) control Z) :
    IsPPT encBool (fun κ z => exec (dsWordProtocolOfEUFCMA S n sender t) A C Z κ z) :=
  ((isPPT_absorbHybrid_dsHybrid sender t hA hA_cost C hZ hZ_cost).isPPT_run_of_reachable
    ((syncSigProtocol_isPPT S n sender (t + 1)).corruptRouter
      (WordPort.computable_partyIndex (syncSigInPort n))) C
    (replyCaps_compose_dsHybrid (syncSigProtocol_isPPT S n sender (t + 1)) sender C
      (hasPolyRequestCost_absorbAdversary (broadcastPartyPort n .bits) (dsSigRoutedNetPort n)
        control hA_cost C Z hZ_cost)).1).congr fun κ z => by
          rw [exec_dsWordProtocolOfEUFCMA_eq, exec_dummyAdversary]

end Asymptotic

end Cslib.Crypto.Protocols.UC.DolevStrong

end
