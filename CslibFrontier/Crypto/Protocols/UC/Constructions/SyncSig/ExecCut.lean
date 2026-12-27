/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Realize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Certificates
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped Target Hardening for `syncSigProtocol`

Intermediate step toward `#1212`, advancing `#10521` (and still subject to `#5293`; see the model
boundary below).

In `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/Realize.lean`, the signature-based
protocol `syncSigProtocol S n sender rounds` (running over `fSyncNet n rounds (SyncSignedChain n)`)
emulates `fSyncSigWord n sender rounds` and `fsyncSig n sender rounds (List Bool)` under
`WordSignatureScheme.EUFCMA` into the uncapped target profile `syncSigTarget n Q R`. Because
`syncSigTarget` imposes no `Computational.ExecCap` (`Computational.AdversaryCap` or
`Computational.ProtocolCap`) on untruncated `exec`, it does not exclude environment–simulator
echo-doubling interactions on unbounded control ports and does not supply
`Computational.Witness.isPPT_ideal_exec` or `Computational.BoundedEmulation` (`#10521`).

Mirroring `CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/ExecCut.lean`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiExecCut.lean`, and
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Realize.lean`, this module
adds:

* the simulator-independent (and scheme-, sender-, and round-independent) source profile
  `syncSigExecCutSource`, requiring `SteadyAdversaryAdmissible` on adversaries and
  `HasPolyRequestCost` on environments;
* the `Computational.Profile.execCut`-hardened ideal target profiles `syncSigExecCutTarget` (over
  `fSyncSigWord n sender rounds`) and `fsyncSigExecCutTarget` (over
  `fsyncSig n sender rounds (List Bool)`);
* real-side `Computational.ExecCap` (`execCap_syncSigProtocol_of_cost`) and ideal-side
  `Computational.ExecCap` for both `syncSigSim` (`execCap_fSyncSigWord_syncSigSim_of_cost`) and
  `compSim (syncSigSim ...) A` (`execCap_fSyncSigWord_compSim_syncSigSim_of_cost`), none of which
  assume `S.EUFCMA`, `Environment.IsPPT`, or `SteadyAdversaryAdmissible` (requiring only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` on `A`);
* `Computational.Profile.execCut`-hardened dummy and admissible-adversary `Computational.Witness`
  and `Computational.EmulatesOn` theorems under `S.EUFCMA` for both `fSyncSigWord` and `fsyncSig`;
* uniform closed strict-PPT output-law theorems (`IsPPT encBool`) for untruncated ideal
  (`isPPT_ideal_exec_syncSig_execCut`, `isPPT_ideal_exec_fsyncSig_execCut`) and real
  (`isPPT_real_exec_syncSig_execCut`) executions, without assuming `S.EUFCMA` or
  `SteadyAdversaryAdmissible`.

## Proof structure

* **Real-side `ExecCap`:** `execCap_syncSigProtocol_of_cost` combines
  `Machine.IsPPTFamily.replyCapOn_of_cost` on `Adversary.IsPPT.liftAdversary` and on
  `(syncSigProtocol_isPPT ...).corruptRouter` after transporting `HasPolyRequestCost` through
  `absorbAdversary C A` via `hasPolyRequestCost_absorbAdversary`.
* **Ideal-side `ExecCap` for `syncSigSim`:** `syncSigSim` does not satisfy universal-state
  `AdversaryRequestCostBounded` because `advanceRound` flushes its buffered `SyncNetState.injected`
  packets to `fSyncSigWord`. However, `SyncNetState.injected` is never populated from `fSyncSigWord`
  replies: only `.inject j pkt` inserts a packet (taken directly from the incoming request),
  `advanceRound` resets `injected` to `∅`, and all other activations leave `injected` unchanged.
  Tracking the summed encoded length of `SyncNetState.injected` as a potential with growth factor
  `2` lets `isCostBounded_absorbAdversary_of_growth` (with `OracleComp.isCostBounded_pi` and
  `OracleComp.IsCostBounded.mapM`) transport `HasPolyRequestCost` through
  `absorbAdversary C (syncSigSim ...)` across all static corruption sets `C`, and
  `fSyncSigWord_isPPT` with `Machine.IsPPTFamily.replyCapOn_of_cost` yields `ProtocolCap`.
* **Composed simulator `compSim (syncSigSim ...) A`:** `ProtocolCap` reduces to `syncSigSim` via
  `absorbAdversary_compSim` and `hasPolyRequestCost_absorbAdversary`. For `AdversaryCap`, tracking
  the `PPTCertificate` state lengths of `syncSigSim` and `A` jointly along `Z`'s `requestCost`
  budget (via `PPTCertificate.init_length_le` and `PPTCertificate.exists_handle_activation_bounds`)
  bounds every intermediate reply of `syncSigSim` to `A` and hence every reply of `A` to `Z` using
  only `Adversary.IsPPT` and `AdversaryRequestCostBounded` (without `SteadyAdversaryAdmissible`).
* **Transfer to `fsyncSig`:** a deterministic state-correspondence relation between
  `SyncSigWordState` and `SyncSigState` transports `ProtocolCap` from `fSyncSigWord` to
  `fsyncSig`, and `eval_exec_fSyncSigWord_eq` transports `Computational.Close` and closed `IsPPT`.
  Because `fsyncSig` has uncountable state (`not_fsyncSig_isPPT`), `Witness.isPPT_ideal_exec`
  applies directly to `syncSigExecCutTarget` (`fSyncSigWord`), while
  `isPPT_ideal_exec_fsyncSig_execCut` transfers `isPPT_ideal_exec_syncSig_execCut` along
  `eval_exec_fSyncSigWord_eq`.

## Scope and model boundary (`#1212`, `#5293`, `#10521`)

Every statement lives in this library's fixed-party, single-session, static-corruption, pull-based,
adversary-scheduled, uniform strict-PPT word-port UC model over the signature-free synchronous
channel and round-`0` PKI `fSyncNet n rounds (SyncSignedChain n)`. No equivalence with interactive
Turing machine UC [Canetti2020] is claimed.

* **Hardness assumption and PKI:** all `Computational.Witness` and `Computational.EmulatesOn`
  theorems assume `S.EUFCMA` (`WordSignatureScheme.EUFCMA`) for a stateless `WordSignatureScheme`
  `S`. Corrupted parties may register arbitrary (including rogue) keys in round `0`; `fSyncNet`
  provides no signatures or unforgeability. The `ExecCap` and closed `IsPPT` theorems are
  unconditional (no `S.EUFCMA` hypothesis).
* **Fixed `(n, rounds)` and exponential padding (`#1212`):** `n ≥ 1` and `rounds : ℕ` are fixed
  constants, not functions of `κ`. The underlying `syncSigProtocol_isPPT` and `syncSigSim_isPPT`
  certificates carry a potential-padding factor exponential in `n * rounds` (constant in `κ`,
  `replyBound`, and message/request lengths). Composing `syncSigProtocol` underneath
  `dsWordProtocol` remains outside this module under `#1212`.
* **Adversary restriction (`#5293`):** `syncSigExecCutSource` restricts general adversaries to
  `SteadyAdversaryAdmissible` so that `compSim (syncSigSim ...) A` carries a strict-PPT certificate
  (`isPPT_compSim_syncSigSim`), required for target eligibility in `Witness` and `EmulatesOn`.
  `dummyAdversary` is eligible directly (`syncSigExecCutSource_eligible_dummy`). The standalone
  `ExecCap` and closed `IsPPT` execution theorems drop steadiness and require only `Adversary.IsPPT`
  and `AdversaryRequestCostBounded` (for `isPPT_ideal_exec_syncSig_execCut`, via `exec_compSim`).
* **Environment request-cost bound and remaining `#10521` gap:** `syncSigExecCutSource` requires
  `HasPolyRequestCost`, a uniform polynomial-time computable bound on `Z`'s total per-run
  `WordInterface.requestCost` over all (possibly untruncated) oracle replies. This implies the
  real-side `ExecCap` of `syncSigSource` for every eligible adversary (via
  `execCap_syncSigProtocol_of_cost`), while excluding strict-PPT environments whose outgoing
  request lengths depend on untruncated oracle replies (including iterative echo-doubling
  environments and environments that forward an untruncated `inspectKey` reply verbatim into
  `inject`). Full `Computational.BoundedEmulation` and unrestricted `Computational.Realizes`
  without `SteadyAdversaryAdmissible` or `HasPolyRequestCost` remain open under `#5293` and
  `#10521`.
* **Closed execution laws and auxiliary input:** `isPPT_ideal_exec_syncSig_execCut`,
  `isPPT_ideal_exec_fsyncSig_execCut`, and `isPPT_real_exec_syncSig_execCut` certify that the
  untruncated output law (`ProbComp.eval`) is realized by one uniform closed strict-PPT machine in
  `(1^κ, z)` for each fixed `(S, n, sender, rounds, control, A, C, Z)`. `Computational.Close`
  quantifies over uniform strict-PPT auxiliary-input samplers rather than non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.syncSigExecCutSource`: simulator-independent `HasPolyRequestCost`
  source profile for `syncSigProtocol`.
* `Cslib.Crypto.Protocols.UC.syncSigExecCutTarget`,
  `Cslib.Crypto.Protocols.UC.fsyncSigExecCutTarget`: `Computational.Profile.execCut`-hardened ideal
  target profiles over `fSyncSigWord` and `fsyncSig`.

## Main results

* `Cslib.Crypto.Protocols.UC.syncSigExecCutSource_eligible_dummy`: scheme-free eligibility of
  `dummyAdversary` for `syncSigExecCutSource`.
* `Cslib.Crypto.Protocols.UC.execCap_syncSigProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fSyncSigWord_syncSigSim_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fSyncSigWord_compSim_syncSigSim_of_cost`: real-side and
  ideal-side `Computational.ExecCap` theorems under `HasPolyRequestCost` (requiring only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` on `A`, with no `S.EUFCMA` assumption).
* `Cslib.Crypto.Protocols.UC.syncSig_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.syncSig_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.syncSig_emulatesOn_execCut_admissible`:
  `Computational.Profile.execCut`-hardened witnesses and emulation of `fSyncSigWord` under
  `WordSignatureScheme.EUFCMA`.
* `Cslib.Crypto.Protocols.UC.syncSig_execCut_fsyncSig_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.syncSig_execCut_fsyncSig_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.syncSig_emulatesOn_fsyncSig_execCut_admissible`:
  `Computational.Profile.execCut`-hardened witnesses and emulation of `fsyncSig` under
  `WordSignatureScheme.EUFCMA`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_syncSig_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_fsyncSig_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_syncSig_execCut`: uniform closed strict-PPT output
  laws for untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  Sections 2.2–2.3: UC signatures from EUF-CMA (background; original multi-party model here).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4: UC framework
  and polynomial-time context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4 (pp. 661–663): synchronous authenticated signature-chain model.
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: EUF-CMA security context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM

/-! ### Execution-capped source and ideal target profiles -/

/-- Library construction (no cited definition): simulator-independent (and scheme-, sender-, and
round-independent) execution-capped source profile for `syncSigProtocol` over control port `control`
(`#1212`, `#5293`, `#10521`). Shares `syncSigRealNetPort n` and `SteadyAdversaryAdmissible` with
`syncSigSource`, imposes no restriction on the static corruption set `C : Finset (Fin n)`, and
requires `HasPolyRequestCost` on every admitted environment (which entails real-side
`Computational.ExecCap` for every eligible adversary via `execCap_syncSigProtocol_of_cost`). -/
@[expose] def syncSigExecCutSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R where
  network := syncSigRealNetPort n
  adversary A := SteadyAdversaryAdmissible (syncSigRealNetPort n) control A
  tester _ _ Z := HasPolyRequestCost (syncSigPartyPort n) control Z

/-- Library construction (no cited definition): `Computational.Profile.execCut`-hardened ideal
target profile for `(fSyncSigWord n sender rounds).toProtocol` over control port `control` (`#1212`,
`#10521`). Enforces full ideal-side `Computational.ExecCap` (`Computational.AdversaryCap` and
`Computational.ProtocolCap`) on every admitted test, supplying the premise of
`Computational.Witness.isPPT_ideal_exec` together with `fSyncSigWord_isPPT`. -/
@[expose] def syncSigExecCutTarget (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) Q R :=
  Computational.Profile.execCut (syncSigPartyPort n) (syncSigBackPort n) control
    (fSyncSigWord n sender rounds).toProtocol

/-- Library construction (no cited definition): `Computational.Profile.execCut`-hardened ideal
target profile for `(fsyncSig n sender rounds (List Bool)).toProtocol` over control port `control`
(`#1212`, `#10521`), matching the `fsyncSig` endpoint of `Computational.Profile.execCut`. Because
`fsyncSig` has uncountable state and admits no `IdealFunctionality.IsPPT` certificate
(`not_fsyncSig_isPPT`), `Computational.Witness.isPPT_ideal_exec` does not apply directly to
`fsyncSig`; use `isPPT_ideal_exec_fsyncSig_execCut` (transferred from `fSyncSigWord` via
`eval_exec_fSyncSigWord_eq`) for the closed strict-PPT ideal output law. -/
@[expose] def fsyncSigExecCutTarget (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) Q R :=
  Computational.Profile.execCut (syncSigPartyPort n) (syncSigBackPort n) control
    (fsyncSig n sender rounds (List Bool)).toProtocol

/-- `dummyAdversary` is eligible for `syncSigExecCutSource` over `syncSigRealNetPort n`, without
fixing a signature scheme, sender, or round count. -/
theorem syncSigExecCutSource_eligible_dummy (n : ℕ) [NeZero n] :
    (syncSigExecCutSource n (syncSigRealNetPort n)).Eligible (syncSigRealNetPort n)
      (dummyAdversary n (SyncSigRealQ n) (SyncSigRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (syncSigRealNetPort n),
    steadyAdversaryAdmissible_dummy n (syncSigRealNetPort n)⟩

/-! ### Injection-buffer potential and request-cost transport for `syncSigSim` -/

private def injectedSize {n : ℕ} (st : SyncSigSimState n) : ℕ :=
  ∑ j : Fin n, (encSignedChainSet n (st.net.injected j)).length

private theorem injectedSize_of_empty {n : ℕ} (st : SyncSigSimState n)
    (h : st.net.injected = fun _ => ∅) : injectedSize st = 0 := by
  simp only [injectedSize, h, encSignedChainSet, length_encSortedFinset_empty,
    Finset.sum_const_zero]

private theorem length_encSyncSigChain_toChain_le {n : ℕ} (sc : SyncSignedChain n) :
    (encSyncSigChain n sc.toChain).length ≤ (encSyncSignedChain n sc).length := by
  rw [length_encSyncSigChain, length_encSyncSignedChain]
  dsimp only [SyncSignedChain.toChain]
  have hlist : (encList (encFinEnum (Fin n)) (sc.entries.map SyncSignedEntry.signer)).length ≤
      (encList (encSyncSignedEntry n) sc.entries).length := by
    rw [length_encList, length_encList, List.map_map]
    refine List.sum_le_sum fun e _ => ?_
    dsimp only [Function.comp_apply]
    enc_len [encFinEnum_fin_apply, length_encSyncSignedEntry]
  omega

private theorem length_ideal_inspectParty_le {n : ℕ} [NeZero n] (i : Fin n) :
    ((syncSigIdealNetPort n).query (.inr (.inspectParty i))).length ≤ n + 3 := by
  have hi := i.isLt
  change (encSum (syncSigPartyPort n).query
    (encSilentOption (encSum (encFinEnum (Fin n))
      (encProd (encFinEnum (Fin n)) (encSyncSigChain n))))
    (.inr (some (.inl i)))).length ≤ n + 3
  enc_len [encFinEnum_fin_apply]

private theorem length_ideal_inject_le {n : ℕ} [NeZero n] (j : Fin n)
    (ch : SyncSigChain n (List Bool)) :
    ((syncSigIdealNetPort n).query (.inr (.inject j ch))).length ≤
      (encSyncSigChain n ch).length + 2 * n + 4 := by
  have hj := j.isLt
  change (encSum (syncSigPartyPort n).query
    (encSilentOption (encSum (encFinEnum (Fin n))
      (encProd (encFinEnum (Fin n)) (encSyncSigChain n))))
    (.inr (some (.inr (j, ch))))).length ≤ _
  enc_len [encFinEnum_fin_apply]

private theorem length_ideal_advanceRound_eq {n : ℕ} [NeZero n] :
    ((syncSigIdealNetPort n).query (.inr .advanceRound)).length = 1 := by
  change (encSum (syncSigPartyPort n).query
    (encSilentOption (encSum (encFinEnum (Fin n))
      (encProd (encFinEnum (Fin n)) (encSyncSigChain n))))
    (.inr none)).length = 1
  enc_len

private theorem length_real_inject_ge {n : ℕ} [NeZero n] (j : Fin n) (pkt : SyncSignedChain n) :
    (encSyncSignedChain n pkt).length ≤
      ((syncSigRealNetPort n).query (.inr (.inr (.inr (.inject j pkt))))).length := by
  change _ ≤ ((syncNetBackPort n).query (.inject j pkt)).length + 3
  have h : (encSyncSignedChain n pkt).length ≤
      ((syncNetBackPort n).query (.inject j pkt)).length := by
    change _ ≤ (encSilentOption (encSum (encFinEnum (Fin n))
      (encSum (encFinEnum (Fin n)) (encProd (encFinEnum (Fin n)) (encSyncSignedChain n))))
      (some (.inr (.inr (j, pkt))))).length
    enc_len
  omega

private theorem isCostBounded_pollSyncSigParties (n : ℕ) [NeZero n] :
    OracleComp.IsCostBounded (WordInterface.net (syncSigIdealNetPort n)).requestCost
      (pollSyncSigParties n) (n * (n + 4)) :=
  OracleComp.isCostBounded_pi fun i =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
      (OracleComp.IsCostBounded.query
        (cost := (WordInterface.net (syncSigIdealNetPort n)).requestCost)
        (Sum.inr (.inr (.inspectParty i)))).mono <|
        Nat.succ_le_succ (length_ideal_inspectParty_le i)

private theorem verifiedInjections_bounds {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (pks : Fin n → Option (List Bool)) (curR : ℕ) (st : SyncSigSimState n) :
    let injs := syncSigVerifiedInjections S sender pks curR st.net.injected
    injs.length ≤ injectedSize st ∧
      ∀ p ∈ injs, (encSyncSigChain n p.2).length ≤ injectedSize st := by
  intro injs
  constructor
  · rw [show injs = syncSigVerifiedInjections S sender pks curR st.net.injected from rfl,
      syncSigVerifiedInjections, List.length_flatMap]
    refine (List.sum_le_sum (g := fun j => (encSignedChainSet n (st.net.injected j)).length)
      fun j _ => ?_).trans_eq ?_
    · rw [List.length_map]
      have hlen : ∀ s : Finset (SyncSignedChain n),
          (sortedFinsetList (encSyncSignedChain n) s).length ≤ (encSignedChainSet n s).length :=
        fun s => by
          rw [encSignedChainSet, encSortedFinset_apply, Cslib.Encoding.length_encList]
          omega
      exact (hlen _).trans (length_encSortedFinset_subset _ (Finset.filter_subset _ _))
    · rw [← List.sum_toFinset _ (List.nodup_finRange n),
        show (List.finRange n).toFinset = Finset.univ from Finset.ext fun _ => by simp,
        injectedSize]
  · intro p hp
    obtain ⟨j, -, hpj⟩ := List.mem_flatMap.mp hp
    obtain ⟨sc, hsc, rfl⟩ := List.mem_map.mp hpj
    have hmem : sc ∈ st.net.injected j :=
      (Finset.mem_filter.mp ((mem_sortedFinsetList _ _ _).mp hsc)).1
    have h1 := Finset.single_le_sum
      (f := fun c => 2 * (encSyncSignedChain n c).length + 1)
      (fun _ _ => Nat.zero_le _) hmem
    rw [← length_encSortedFinset] at h1
    have h2 := Finset.single_le_sum
      (f := fun k => (encSignedChainSet n (st.net.injected k)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have htc := length_encSyncSigChain_toChain_le sc
    dsimp only [encSignedChainSet, injectedSize] at h2 ⊢
    omega

private theorem isCostBounded_syncSigSim {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (sender : Fin n) (rounds κ : ℕ) (C : Finset (Fin n)) (q : SyncSigRealQ n)
    (st : SyncSigSimState n) :
    OracleComp.IsCostBounded (WordInterface.net (syncSigIdealNetPort n)).requestCost
      (((syncSigSim S n sender rounds κ C).handle q).run st)
      (n * (n + 4) + injectedSize st * (injectedSize st + 2 * n + 5) + 2) := by
  let cost := (WordInterface.net (syncSigIdealNetPort n)).requestCost
  have hn : n + 4 ≤ n * (n + 4) := Nat.le_mul_of_pos_left _ (NeZero.pos n)
  have hinsp (i : Fin n) :
      OracleComp.IsCostBounded cost
        (queryNet (NetR := SyncSigIdealR n) (.inr (.inspectParty i))) (n + 4) :=
    (OracleComp.IsCostBounded.query (cost := cost) (Sum.inr (.inr (.inspectParty i)))).mono
      (Nat.succ_le_succ (length_ideal_inspectParty_le i))
  rcases q with _ | ⟨⟨i⟩⟩ | ⟨i, x⟩ | (i | i | ⟨j, pkt⟩ | _) <;>
    dsimp only [syncSigSim, StateT.run]
  · exact .pure _ _
  · split_ifs <;> exact .pure _ _
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · cases x with
      | registerKey _ | sendRound _ _ => exact .pure _ _
      | readInbox => exact (isCostBounded_pollSyncSigParties n).bind_pure.mono (by omega)
    · exact .pure _ _
  · split_ifs
    · exact .pure _ _
    · exact (hinsp i).bind_pure.mono (by omega)
  · split_ifs
    · refine ((hinsp i).bind_zero_right fun r => ?_).mono (by omega)
      split_ifs
      · exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
      · exact .pure _ 0
    · exact .pure _ _
  · exact .pure _ _
  · split_ifs
    · refine ((isCostBounded_pollSyncSigParties n).bind
        (m := injectedSize st * (injectedSize st + 2 * n + 5) + 2) fun views => ?_).mono
        (by omega)
      split_ifs
      · obtain ⟨hlen, hmem⟩ := verifiedInjections_bounds S sender
          (fun j => if j ∉ C then some (st.keys j).pk else st.net.pks j) st.net.currentRound st
        have hmap := (OracleComp.IsCostBounded.mapM (cost := cost)
          (program := fun p : Fin n × SyncSigChain n (List Bool) =>
            queryNet (NetR := SyncSigIdealR n) (.inr (.inject p.1 p.2)))
          (n := injectedSize st + 2 * n + 5) fun p hp =>
            (OracleComp.IsCostBounded.query (cost := cost)
              (Sum.inr (.inr (.inject p.1 p.2)))).mono <| by
                have h2 := hmem p hp
                exact Nat.succ_le_succ ((length_ideal_inject_le p.1 p.2).trans (by omega))).mono
          (Nat.mul_le_mul_right _ hlen)
        have hadv : OracleComp.IsCostBounded cost
            (queryNet (NetR := SyncSigIdealR n) (.inr .advanceRound)) 2 :=
          (OracleComp.IsCostBounded.query (cost := cost) (Sum.inr (.inr .advanceRound))).mono
            (by
              change ((syncSigIdealNetPort n).query (.inr .advanceRound)).length + 1 ≤ 2
              rw [length_ideal_advanceRound_eq])
        exact hmap.bind fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ => hadv.bind_pure
      · exact .pure _ _
    · exact .pure _ _

private theorem injectedSize_inject_le {n : ℕ} [NeZero n] (rounds : ℕ)
    (st : SyncSigSimState n) (j : Fin n) (pkt : SyncSignedChain n) :
    injectedSize { st with net := (st.net.onBackdoor rounds (.inject j pkt)).2 } ≤
      injectedSize st +
        (((syncSigRealNetPort n).query (.inr (.inr (.inr (.inject j pkt))))).length + 1) * 2 := by
  dsimp only [SyncNetState.onBackdoor]
  split_ifs
  · have hins := length_encSortedFinset_insert_le (encSyncSignedChain n) pkt (st.net.injected j)
    have hq := length_real_inject_ge j pkt
    dsimp only [injectedSize, encSignedChainSet]
    rw [Finset.sum_congr rfl fun k _ =>
        Function.apply_update (fun _ s => (encSortedFinset (encSyncSignedChain n) s).length)
          st.net.injected j (insert pkt (st.net.injected j)) k,
      Finset.sum_update_of_mem (Finset.mem_univ j),
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j)
        (fun k => (encSortedFinset (encSyncSignedChain n) (st.net.injected k)).length)]
    omega
  · exact Nat.le_add_right _ _

private theorem injectedSize_syncSigSim_step_le {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (sender : Fin n) (rounds κ : ℕ) (C : Finset (Fin n)) (q : SyncSigRealQ n)
    (st : SyncSigSimState n) (y : SyncSigRealR n × SyncSigSimState n)
    (hy : y ∈ OracleComp.support (((syncSigSim S n sender rounds κ C).handle q).run st)) :
    injectedSize y.2 ≤ injectedSize st + (((syncSigRealNetPort n).query q).length + 1) * 2 := by
  have hsame : ∀ s' : SyncSigSimState n, s'.net.injected = st.net.injected →
      injectedSize s' ≤ injectedSize st + (((syncSigRealNetPort n).query q).length + 1) * 2 :=
    fun s' hs' => by
      simp only [injectedSize, hs']
      exact Nat.le_add_right _ _
  rcases q with _ | ⟨⟨i⟩⟩ | ⟨i, x⟩ | (i | i | ⟨j, pkt⟩ | _) <;>
    dsimp only [syncSigSim, StateT.run] at hy
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact hsame _ rfl
  · split_ifs at hy <;> obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    · exact hsame _ rfl
    · exact hsame _ (SyncNetState.registerKey_injected _ _ _)
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy
    · cases x with
      | registerKey _ =>
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        exact hsame _ (SyncNetState.registerKey_injected _ _ _)
      | sendRound _ _ =>
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        exact hsame _ rfl
      | readInbox =>
        supp_cases hy with ⟨_, -, rfl⟩
        exact hsame _ rfl
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact hsame _ rfl
  · split_ifs at hy
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact hsame _ rfl
    · supp_cases hy with ⟨_, -, rfl⟩
      exact hsame _ rfl
  · split_ifs at hy
    · obtain ⟨_, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      split_ifs at hy'
      · supp_cases hy' with ⟨_, -, rfl⟩
        exact hsame _ (SyncNetState.registerKey_injected _ _ _)
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
        exact hsame _ rfl
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact hsame _ rfl
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact injectedSize_inject_le rounds st j pkt
  · split_ifs at hy
    · obtain ⟨_, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      split_ifs at hy'
      · supp_cases hy' with ⟨_, -, _, -, _, -, rfl⟩
        rw [injectedSize_of_empty _ rfl]
        exact Nat.zero_le _
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
        exact hsame _ rfl
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact hsame _ rfl

private theorem hasPolyRequestCost_absorbAdversary_syncSigSim (S : WordSignatureScheme)
    (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n))
    (hZ : HasPolyRequestCost (syncSigPartyPort n) (syncSigRealNetPort n) Z) :
    HasPolyRequestCost (syncSigPartyPort n) (syncSigIdealNetPort n)
      (absorbAdversary C (syncSigSim S n sender rounds) Z) := by
  obtain ⟨B, hB, hZB⟩ := hZ
  let mStep (p : ℕ × List Bool) : ℕ :=
    n * (n + 4) + (B p * 2) * (B p * 2 + 2 * n + 5) + 2
  refine ⟨fun p => B p * max 1 (mStep p), by realize_ppt [mStep], fun κ z =>
    isCostBounded_absorbAdversary_of_growth (syncSigPartyPort n) (syncSigIdealNetPort n)
      (syncSigRealNetPort n) (syncSigSim S n sender rounds) C Z κ z
      (B (κ, z)) 2 (B (κ, z) * 2) (mStep (κ, z)) injectedSize
      (fun st hst => ?_) (fun q st hst => ⟨?_, injectedSize_syncSigSim_step_le S sender rounds κ C
        q st⟩) (hZB κ z)⟩
  · dsimp only [syncSigSim] at hst
    rw [ProbComp.eval_map] at hst
    obtain ⟨_, -, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hst
    rw [injectedSize_of_empty st (hEq ▸ rfl)]
    omega
  · refine (isCostBounded_syncSigSim S sender rounds κ C q st).mono ?_
    have hmul : injectedSize st * (injectedSize st + 2 * n + 5) ≤
        (B (κ, z) * 2) * (B (κ, z) * 2 + 2 * n + 5) :=
      Nat.mul_le_mul hst (by omega)
    dsimp only [mStep]
    omega

/-! ### Steadiness-free `AdversaryCap` for `compSim` under `AdversaryRequestCostBounded` -/

private theorem runFrom_lowerWith_of_cost {NQ₁ NR₁ NQ₂ NR₂ α : Type}
    (net₁ : WordPort NQ₁ NR₁) (net₂ : WordPort NQ₂ NR₂)
    (D : Machine (netSpec NQ₂ NR₂) (netSpec NQ₁ NR₁))
    {b L G M Smax : ℕ} (pot : D.State → ℕ)
    (hstep : ∀ q s (y : NR₁ × D.State), pot s ≤ Smax → (net₁.query q).length + 1 ≤ M →
      y ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net net₂) b ((D.handle q).run s)) →
      (net₁.reply y.1).length ≤ L ∧ pot y.2 ≤ pot s + G)
    {prog : ProbOracleComp (netSpec NQ₁ NR₁) α} {k : ℕ}
    (hk : OracleComp.IsCostBounded (WordInterface.net net₁).requestCost prog k) :
    ∀ (s : D.State) (y : α × D.State), k ≤ M → pot s + k * G ≤ Smax →
      y ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net net₂) b (D.runFrom prog s)) →
      y.1 ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net₁) L prog) ∧
        pot y.2 ≤ pot s + k * G := by
  induction hk with
  | pure a k =>
    intro s y _ _ hy
    have hEq : y = (a, s) := OracleComp.eq_of_mem_supportWith_pure
      (by simpa only [Machine.runFrom_pure, ProbOracleComp.lowerWith_pure] using hy)
    subst hEq
    exact ⟨by simp [ProbOracleComp.lowerWith_pure], Nat.le_add_right _ _⟩
  | liftBind op cont k _ ih =>
    intro s y hkM hs hy
    rcases op with m' | q
    · change y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net₂) b
        (D.runFrom (ProbOracleComp.sample (ProbComp.unifFin m') >>= cont) s)) at hy
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left,
        ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample] at hy
      obtain ⟨u, hu, hyu⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      have h0 : k + (WordInterface.net net₁).requestCost (Sum.inl m') = k := Nat.add_zero k
      obtain ⟨hy1, hy2⟩ := ih u s y (h0 ▸ hkM) (h0 ▸ hs) hyu
      refine ⟨?_, h0.symm ▸ hy2⟩
      change y.1 ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net₁) L
        (ProbOracleComp.sample (ProbComp.unifFin m') >>= cont))
      rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample]
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨u, by simpa only [ProbOracleComp.support_sample] using hu, hy1⟩
    · change y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net₂) b
        (D.runFrom (ProbOracleComp.query q >>= cont) s)) at hy
      rw [Machine.runFrom_bind, Machine.runFrom_query, ProbOracleComp.lowerWith_bind] at hy
      obtain ⟨z, hz, hyz⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      have hqM : k + ((net₁.query q).length + 1) ≤ M := hkM
      have hqs : pot s + (k + ((net₁.query q).length + 1)) * G ≤ Smax := hs
      obtain ⟨hrL, hzG⟩ := hstep q s z (by omega) (by omega) hz
      have hmul : k * G + G ≤ (k + ((net₁.query q).length + 1)) * G := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right G (by omega)
      obtain ⟨hy1, hy2⟩ := ih z.1 z.2 y (by omega) (by omega) hyz
      refine ⟨?_, by
        change pot y.2 ≤ pot s + (k + ((net₁.query q).length + 1)) * G
        omega⟩
      change y.1 ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net₁) L
        (ProbOracleComp.query q >>= cont))
      rw [ProbOracleComp.lowerWith_bind]
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨z.1, (WordInterface.net net₁).mem_support_lowerWith_query q z.1 L hrL, hy1⟩

private theorem repliesFitOn_compSim_of_pot {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ Q R α σ : Type}
    (party : WordPort (Fin n × In) (Option Out))
    (net₁ : WordPort NQ₁ NR₁) (net₂ : WordPort NQ₂ NR₂) (control : WordPort Q R)
    (D : Machine (netSpec NQ₂ NR₂) (netSpec NQ₁ NR₁))
    (A : Machine (netSpec NQ₁ NR₁) (netSpec Q R))
    {b B M L_D G_D Smax_D G_A Smax_A cap : ℕ}
    (potD : D.State → ℕ) (potA : A.State → ℕ)
    (hparty : ∀ pq r, r ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.exec party net₂) b
        (ProbOracleComp.query (Sum.inl pq))) → (party.reply r).length ≤ cap)
    (hD : ∀ q s (y : NR₁ × D.State), potD s ≤ Smax_D → (net₁.query q).length + 1 ≤ M →
      y ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net net₂) b ((D.handle q).run s)) →
      (net₁.reply y.1).length ≤ L_D ∧ potD y.2 ≤ potD s + G_D)
    (hA : ∀ q s, potA s ≤ Smax_A → (control.query q).length + 1 ≤ B →
      OracleComp.IsCostBounded (WordInterface.net net₁).requestCost ((A.handle q).run s) M ∧
      ∀ y ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net net₁) L_D ((A.handle q).run s)),
        (control.reply y.1).length ≤ cap ∧ potA y.2 ≤ potA s + G_A)
    (oracle : (WordInterface.exec party net₂).Channel × List Bool → StateT σ PMF (List Bool))
    {prog : ProbOracleComp (execSpec n In Out Q R) α} {k : ℕ}
    (hk : OracleComp.IsCostBounded (WordInterface.exec party control).requestCost prog k) :
    ∀ (sA : A.State) (sD : D.State) (sO : σ), k ≤ B →
      potD sD + k * (M * G_D) ≤ Smax_D → potA sA + k * G_A ≤ Smax_A →
      RepliesFitOn (liftAdversary (A.comp D)) (WordInterface.exec party net₂)
        (WordInterface.exec party control) b cap oracle prog (sA, sD) sO := by
  induction hk with
  | pure a _ => exact fun sA sD sO _ _ _ => .pure (m := liftAdversary (A.comp D)) a (sA, sD) sO
  | liftBind op cont k _ ih =>
    intro sA sD sO hkB hsD hsA
    rcases op with _ | (pq | q)
    · exact .coin fun u => ih u sA sD sO hkB hsD hsA
    · have hstep : ∀ r s' sO', ((r, s'), sO') ∈ (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith (WordInterface.exec party net₂) b
            (((liftAdversary (Out := Out) (A.comp D)).handle (.inl pq)).run (sA, sD))) sO).support →
          (party.reply r).length ≤ cap ∧ s' = (sA, sD) := fun r s' sO' hx => by
        have hm := Eq.mp (congrArg (fun c => (r, s') ∈ OracleComp.support c)
          ((congrArg (ProbOracleComp.lowerWith (WordInterface.exec party net₂) b)
            (liftAdversary_handle_inl (Out := Out) (A.comp D) pq (sA, sD))).trans
            (ProbOracleComp.lowerWith_map (WordInterface.exec party net₂) b _ _)))
          (ProbOracleComp.mem_support_of_mem oracle hx)
        obtain ⟨r₀, hr, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hm
        obtain ⟨hr₀, hs₀⟩ := Prod.mk.inj heq
        exact ⟨hr₀ ▸ hparty pq r₀ hr, hs₀.symm⟩
      have hle : k ≤ k + ((party.query pq).length + 1) := Nat.le_add_right _ _
      refine .query (fun ⟨⟨r, s'⟩, sO'⟩ hx => (hstep r s' sO' hx).1)
        fun ⟨⟨r, s'⟩, sO'⟩ hx => ?_
      have hst : s' = (sA, sD) := (hstep r s' sO' hx).2
      subst hst
      exact ih r sA sD sO' (hle.trans hkB)
        ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _).trans hsD)
        ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _).trans hsA)
    · have hqB : k + ((control.query q).length + 1) ≤ B := hkB
      have hsD' : potD sD + (k + ((control.query q).length + 1)) * (M * G_D) ≤ Smax_D := hsD
      have hsA' : potA sA + (k + ((control.query q).length + 1)) * G_A ≤ Smax_A := hsA
      have hmD : k * (M * G_D) + M * G_D ≤ (k + ((control.query q).length + 1)) * (M * G_D) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have hmA : k * G_A + G_A ≤ (k + ((control.query q).length + 1)) * G_A := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      obtain ⟨hcostA, hbdA⟩ := hA q sA (by omega) (by omega)
      have hstep : ∀ r sA' sD' sO', ((r, (sA', sD')), sO') ∈ (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith (WordInterface.exec party net₂) b
            (((liftAdversary (Out := Out) (A.comp D)).handle (.inr q)).run (sA, sD))) sO).support →
          (control.reply r).length ≤ cap ∧
            potD sD' + k * (M * G_D) ≤ Smax_D ∧ potA sA' + k * G_A ≤ Smax_A := by
        intro r sA' sD' sO' hx
        have hm := (Set.ext_iff.mp (support_lowerWith_liftRightProgram (WordInterface.net party)
          (WordInterface.net net₂) b (((A.comp D).handle q).run (sA, sD))) (r, (sA', sD'))).mp
          (ProbOracleComp.mem_support_of_mem oracle hx)
        change (r, (sA', sD')) ∈ OracleComp.support (ProbOracleComp.lowerWith
          (WordInterface.net net₂) b (Equiv.prodAssoc _ _ _ <$>
            D.runFrom ((A.handle q).run sA) sD)) at hm
        rw [ProbOracleComp.lowerWith_map] at hm
        obtain ⟨⟨⟨r₀, sA₀⟩, sD₀⟩, hy, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hm
        cases heq
        obtain ⟨hyA, hyD⟩ := runFrom_lowerWith_of_cost net₁ net₂ D potD hD hcostA sD
          ((r₀, sA₀), sD₀) le_rfl (by omega) hy
        obtain ⟨hr, hAs⟩ := hbdA (r₀, sA₀) hyA
        dsimp only at hyD hAs ⊢
        exact ⟨hr, by omega, by omega⟩
      exact .query (fun ⟨⟨r, sA', sD'⟩, sO'⟩ hx => (hstep r sA' sD' sO' hx).1)
        fun ⟨⟨r, sA', sD'⟩, sO'⟩ hx =>
          ih r sA' sD' sO' (by omega) (hstep r sA' sD' sO' hx).2.1 (hstep r sA' sD' sO' hx).2.2

private theorem exists_net_step_bounds {n : ℕ} {QI RI QO RO : Type}
    {netIn : WordPort QI RI} {netOut : WordPort QO RO} {M : Adversary n QO RO QI RI}
    (cert : PPTCertificate M (WordInterface.net netIn) (WordInterface.net netOut)) :
    ∃ cI dI cH dH cG dG : ℕ,
      (∀ κ C s, s ∈ (M κ C).init.eval.support →
        ((cert.codec κ C).enc s).length ≤
          gluePoly cI dI (2 * κ + Nat.card (Finset (Fin n)) + 2)) ∧
      ∀ (κ b Qmax Smax : ℕ) (C : Finset (Fin n)) (q : QO) (s : (M κ C).State)
        (y : RO × (M κ C).State),
        ((cert.codec κ C).enc s).length ≤ Smax →
        (netOut.query q).length + 1 ≤ Qmax →
        y ∈ OracleComp.support
          (ProbOracleComp.lowerWith (WordInterface.net netIn) b (((M κ C).handle q).run s)) →
        (netOut.reply y.1).length ≤ gluePoly cH dH
          (4 * κ + 4 * b + 2 * Nat.card (Finset (Fin n)) + 2 * Qmax + Smax + 12) ∧
        ((cert.codec κ C).enc y.2).length ≤ ((cert.codec κ C).enc s).length +
          gluePoly cG dG (4 * κ + 4 * b + 2 * Nat.card (Finset (Fin n)) + Qmax + 6) := by
  obtain ⟨cI, dI, _, _, hinit⟩ := cert.init_length_le
  obtain ⟨cH, dH, cG, dG, _, _, _, _, hact⟩ := cert.exists_handle_activation_bounds
  refine ⟨cI, dI, cH, dH, cG, dG, hinit, fun κ b Qmax Smax C q s y hs hq hy => ?_⟩
  let p : PPTParam n := ⟨κ, b, C⟩
  have hm : ((WordInterface.net netOut).reply q y.1, (cert.codec p.secParam p.corrupted).enc y.2) ∈
      OracleComp.support (wordHandle M (WordInterface.net netIn) (WordInterface.net netOut)
        cert.codec p ((WordInterface.net netOut).channel q, (WordInterface.net netOut).request q)
        ((cert.codec p.secParam p.corrupted).enc s)) := by
    rw [wordHandle_canonical]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨y, hy, rfl⟩
  obtain ⟨-, -, hrep, hgr⟩ := hact p ((WordInterface.net netOut).channel q)
    ((WordInterface.net netOut).request q) ((cert.codec κ C).enc s)
  have hch : Nat.card (WordInterface.net netOut).Channel = 1 :=
    show Nat.card Unit = 1 from Nat.card_unique
  have hreq : ((WordInterface.net netOut).request q).length + 1 ≤ Qmax := hq
  refine ⟨(hrep _ hm).1.trans (gluePoly_mono_right cH dH ?_),
    (cert.preserve p ((WordInterface.net netOut).channel q, (WordInterface.net netOut).request q)
      s _ hm).trans (Nat.add_le_add_left (hgr.trans (gluePoly_mono_right cG dG ?_)) _)⟩ <;>
    dsimp only [p] <;> omega

private theorem adversaryCap_compSim_of_cost {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ Q R : Type}
    (party : WordPort (Fin n × In) (Option Out))
    (net₁ : WordPort NQ₁ NR₁) (net₂ : WordPort NQ₂ NR₂) (control : WordPort Q R)
    {D : Adversary n NQ₁ NR₁ NQ₂ NR₂} {A : Adversary n Q R NQ₁ NR₁}
    (hD : D.IsPPT net₂ net₁) (hA : A.IsPPT net₁ control)
    (hA_cost : AdversaryRequestCostBounded net₁ control A)
    (C : Finset (Fin n)) (Z : Environment n In Out Q R)
    (hZ : HasPolyRequestCost party control Z) :
    Computational.AdversaryCap party net₂ control (compSim D A) C Z := by
  obtain ⟨certD⟩ := hD
  obtain ⟨certA⟩ := hA
  obtain ⟨cDI, dDI, cDH, dDH, cDG, dDG, hinitD, hstepD⟩ := exists_net_step_bounds certD
  obtain ⟨cAI, dAI, cAH, dAH, cAG, dAG, hinitA, hstepA⟩ := exists_net_step_bounds certA
  obtain ⟨bP, hbP, hleP⟩ := (WordInterface.exec party net₂).exists_polyBounded_reply_take (n := n)
  obtain ⟨cP, dP, hcdP⟩ := hbP.exists_le
  obtain ⟨budget, hpoly, hsends⟩ := hA_cost
  obtain ⟨cM, dM, hcdM⟩ := hpoly.exists_le
  obtain ⟨B, hB, hZB⟩ := hZ
  let KC := Nat.card (Finset (Fin n))
  let M (e : EnvParam) := cM * (4 * e.secParam + (2 * KC + 6) + B (e.secParam, e.aux)) ^ dM
  let S0D (e : EnvParam) := gluePoly cDI dDI (2 * e.secParam + KC + 2)
  let GD (e : EnvParam) := gluePoly cDG dDG (4 * e.secParam + 4 * e.replyBound + 2 * KC + M e + 6)
  let SmaxD (e : EnvParam) := S0D e + B (e.secParam, e.aux) * (M e * GD e)
  let LD (e : EnvParam) :=
    gluePoly cDH dDH (4 * e.secParam + 4 * e.replyBound + 2 * KC + 2 * M e + SmaxD e + 12)
  let S0A (e : EnvParam) := gluePoly cAI dAI (2 * e.secParam + KC + 2)
  let GA (e : EnvParam) :=
    gluePoly cAG dAG (4 * e.secParam + 4 * LD e + 2 * KC + B (e.secParam, e.aux) + 6)
  let SmaxA (e : EnvParam) := S0A e + B (e.secParam, e.aux) * GA e
  let LA (e : EnvParam) := gluePoly cAH dAH
    (4 * e.secParam + 4 * LD e + 2 * KC + 2 * B (e.secParam, e.aux) + SmaxA e + 12)
  let LP (e : EnvParam) := cP * (2 * e.secParam + 2 * e.replyBound + KC + 3) ^ dP
  let cap (e : EnvParam) := max (LP e) (LA e)
  refine ⟨cap, by realize_ppt [cap, LP, LA, SmaxA, GA, S0A, LD, SmaxD, GD, S0D, M, KC, gluePoly],
    fun e _ oracle sO ⟨sA0, sD0⟩ hs0 => ?_⟩
  supp_cases hs0 [liftAdversary, compSim, Machine.liftRight, Machine.comp,
    ProbComp.eval_bind, ProbComp.eval_pure] with ⟨_, hsD0, _, hsA0, hEq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  have hcor : (encFinite (Finset (Fin n)) C).length < KC := length_encFinite_lt C
  refine repliesFitOn_compSim_of_pot party net₁ net₂ control (D e.secParam C) (A e.secParam C)
    (M := M e) (L_D := LD e) (G_D := GD e) (Smax_D := SmaxD e) (G_A := GA e) (Smax_A := SmaxA e)
    (fun s => ((certD.codec e.secParam C).enc s).length)
    (fun s => ((certA.codec e.secParam C).enc s).length)
    (fun pq r hr => ?_)
    (fun q s y hs hq hy => hstepD e.secParam e.replyBound (M e) (SmaxD e) C q s y hs hq hy)
    (fun q s hs hq => ⟨?_, fun y hy =>
      let ⟨hr, hg⟩ := hstepA e.secParam (LD e) (B (e.secParam, e.aux)) (SmaxA e) C q s y hs hq hy
      ⟨hr.trans (le_max_right _ _), hg⟩⟩)
    oracle (hZB e.secParam e.aux) sA0 sD0 sO le_rfl
    (Nat.add_le_add_right (hinitD e.secParam C sD0 hsD0) _)
    (Nat.add_le_add_right (hinitA e.secParam C sA0 hsA0) _)
  · obtain ⟨u, hu, rfl⟩ :=
      (WordInterface.exec party net₂).exists_word_of_mem_support_lowerWith_query e.replyBound _ hr
    have h1 := hleP ⟨e.secParam, e.replyBound, C⟩ (Sum.inl pq) u
    rw [List.take_of_length_le hu] at h1
    refine (h1.trans ((hcdP _).trans (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left ?_ dP)))).trans
      (le_max_left _ _)
    enc_len [encPPTParam_apply, encPPTParamFields]
  · have hst := hsends ⟨e.secParam, 0, C⟩ (control.query q) s
    rw [control.queryDecoder.decode_enc] at hst
    refine hst.mono ((hcdM (⟨e.secParam, 0, C⟩, control.query q)).trans
      (Nat.mul_le_mul_left cM (Nat.pow_le_pow_left ?_ dM)))
    enc_len [encPPTParam_apply, encPPTParamFields]

/-! ### Real-side and ideal-side `Computational.ExecCap` -/

/-- Library theorem: real-side `Computational.ExecCap` for `syncSigProtocol S n sender rounds`
against any strict-PPT adversary `A` satisfying `AdversaryRequestCostBounded` (no
`SteadyAdversaryAdmissible` or `S.EUFCMA` required) and any environment `Z` satisfying
`HasPolyRequestCost` (no `Z.IsPPT` required), for every fixed `n ≥ 1`, `sender : Fin n`,
`rounds : ℕ`, and static corruption set `C : Finset (Fin n)` (`#1212`, `#10521`). -/
theorem execCap_syncSigProtocol_of_cost (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (sender : Fin n) (rounds : ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R}
    (hA : A.IsPPT (syncSigRealNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (syncSigRealNetPort n) control A)
    (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R)
    (hZ : HasPolyRequestCost (syncSigPartyPort n) control Z) :
    Computational.ExecCap (syncSigPartyPort n) (syncSigFullNetPort n) control
      (syncSigProtocol S n sender rounds) A C Z :=
  ⟨(hA.liftAdversary (party := syncSigPartyPort n)).replyCapOn_of_cost C Z hZ,
    ((syncSigProtocol_isPPT S n sender rounds).corruptRouter
      (WordPort.computable_partyIndex (syncSigInPort n))).replyCapOn_of_cost C
      (absorbAdversary C A Z)
      (hasPolyRequestCost_absorbAdversary (syncSigPartyPort n) (syncSigRealNetPort n)
        control hA_cost C Z hZ)⟩

/-- Library theorem: ideal-side `Computational.ExecCap` for `fSyncSigWord n sender rounds` paired
with the straight-line lazy-signing simulator `syncSigSim S n sender rounds` against any environment
`Z` satisfying `HasPolyRequestCost` (no `S.EUFCMA` or `Z.IsPPT` required), across all static
corruption sets `C : Finset (Fin n)` (`#1212`, `#10521`). -/
theorem execCap_fSyncSigWord_syncSigSim_of_cost (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (sender : Fin n) (rounds : ℕ) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n))
    (hZ : HasPolyRequestCost (syncSigPartyPort n) (syncSigRealNetPort n) Z) :
    Computational.ExecCap (syncSigPartyPort n) (syncSigBackPort n) (syncSigRealNetPort n)
      (fSyncSigWord n sender rounds).toProtocol (syncSigSim S n sender rounds) C Z :=
  ⟨((syncSigSim_isPPT S n sender rounds).liftAdversary
      (party := syncSigPartyPort n)).replyCapOn_of_cost C Z hZ,
    ((fSyncSigWord_isPPT n sender rounds).toProtocol.corruptRouter
      (WordPort.computable_partyIndex (syncSigInPort n))).replyCapOn_of_cost C
      (absorbAdversary C (syncSigSim S n sender rounds) Z)
      (hasPolyRequestCost_absorbAdversary_syncSigSim S n sender rounds C Z hZ)⟩

/-- Library theorem: ideal-side `Computational.ExecCap` for `fSyncSigWord n sender rounds` paired
with `compSim (syncSigSim S n sender rounds) A` against any strict-PPT adversary `A` satisfying
`AdversaryRequestCostBounded` (no `SteadyAdversaryAdmissible` or `S.EUFCMA` required) and any
environment `Z` satisfying `HasPolyRequestCost` (no `Z.IsPPT` required), across all static
corruption sets `C : Finset (Fin n)` (`#1212`, `#10521`). -/
theorem execCap_fSyncSigWord_compSim_syncSigSim_of_cost (S : WordSignatureScheme)
    (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R}
    (hA : A.IsPPT (syncSigRealNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (syncSigRealNetPort n) control A)
    (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R)
    (hZ : HasPolyRequestCost (syncSigPartyPort n) control Z) :
    Computational.ExecCap (syncSigPartyPort n) (syncSigBackPort n) control
      (fSyncSigWord n sender rounds).toProtocol (compSim (syncSigSim S n sender rounds) A) C Z := by
  refine ⟨adversaryCap_compSim_of_cost (syncSigPartyPort n) (syncSigRealNetPort n)
    (syncSigIdealNetPort n) control (syncSigSim_isPPT S n sender rounds) hA hA_cost C Z hZ, ?_⟩
  change Computational.ReplyCap _ _ _ _ _
    (absorbAdversary C (compSim (syncSigSim S n sender rounds) A) Z)
  rw [absorbAdversary_compSim]
  exact (execCap_fSyncSigWord_syncSigSim_of_cost S n sender rounds C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (syncSigPartyPort n) (syncSigRealNetPort n)
      control hA_cost C Z hZ)).2

/-! ### Transporting `ProtocolCap` from `fSyncSigWord` to `fsyncSig` -/

private structure SyncSigStateRel {n : ℕ} (sW : SyncSigWordState n)
    (sF : SyncSigState n (List Bool)) : Prop where
  corrupt : sW.corrupt = sF.corrupt
  currentRound : sW.currentRound = sF.currentRound
  signed : sW.signed = sF.signed
  ready : sW.ready = sF.ready
  outbox : sW.outbox = sF.outbox
  injected : sW.injected = sF.injected
  prev : sW.currentRound ≠ 0 → ∀ i, sW.prevInbox i = sF.delivered (sF.currentRound - 1) i

private theorem syncSigStateRel_onInput {n : ℕ} (sender : Fin n) (rounds : ℕ) (i : Fin n)
    (x : SyncSigIn n (List Bool)) {sW : SyncSigWordState n} {sF : SyncSigState n (List Bool)}
    (h : SyncSigStateRel sW sF) :
    (sW.onInput sender rounds i x).1 = (sF.onInput sender rounds i x).1 ∧
      SyncSigStateRel (sW.onInput sender rounds i x).2 (sF.onInput sender rounds i x).2 := by
  cases x with
  | readInbox =>
    refine ⟨?_, h⟩
    dsimp only [SyncSigWordState.onInput, SyncSigState.onInput]
    by_cases hr : sW.currentRound = 0
    · simp [hr, h.currentRound.symm]
    · simp [hr, ← h.currentRound, h.prev hr i]
  | sendRound r chains =>
    have hcan : ∀ ch, sW.canSendChain sender i ch = sF.canSendChain sender i ch := fun ch => by
      dsimp only [SyncSigWordState.canSendChain, SyncSigState.canSendChain]
      by_cases hr : sW.currentRound = 0
      · simp [hr, ← h.currentRound]
      · simp [hr, ← h.currentRound, h.prev hr i]
    dsimp only [SyncSigWordState.onInput, SyncSigState.onInput]
    simp only [hcan, h.corrupt, h.currentRound, h.ready]
    split_ifs
    · exact ⟨rfl, rfl, rfl, by rw [h.signed], rfl, by rw [h.outbox], h.injected,
        fun hr => h.prev (h.currentRound.symm ▸ hr)⟩
    · exact ⟨rfl, h⟩

private theorem syncSigStateRel_onBackdoor {n : ℕ} (sender : Fin n) (rounds : ℕ)
    (q : SyncSigBackQ n (List Bool)) {sW : SyncSigWordState n} {sF : SyncSigState n (List Bool)}
    (h : SyncSigStateRel sW sF) :
    (sW.onBackdoor sender rounds q).1 = (sF.onBackdoor sender rounds q).1 ∧
      SyncSigStateRel (sW.onBackdoor sender rounds q).2 (sF.onBackdoor sender rounds q).2 := by
  cases q with
  | inspectParty i =>
    exact ⟨by simp [SyncSigWordState.onBackdoor, SyncSigState.onBackdoor,
      h.currentRound, h.ready, h.outbox], h⟩
  | inject j ch =>
    dsimp only [SyncSigWordState.onBackdoor, SyncSigState.onBackdoor]
    simp only [h.corrupt, h.currentRound, h.signed]
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, h.ready, h.outbox, by rw [h.injected],
        fun hr => h.prev (h.currentRound.symm ▸ hr)⟩
    · exact ⟨rfl, h⟩
  | advanceRound =>
    dsimp only [SyncSigWordState.onBackdoor, SyncSigState.onBackdoor]
    simp only [h.corrupt, h.currentRound, h.ready]
    split_ifs
    · refine ⟨rfl, rfl, rfl, h.signed, rfl, rfl, rfl, fun _ j => ?_⟩
      simp [SyncSigWordState.prevInbox, h.outbox, h.injected]
    · exact ⟨rfl, h⟩

private theorem syncSigStateRel_routed_step {n : ℕ} (sender : Fin n) (rounds κ : ℕ)
    (C : Finset (Fin n))
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕
      RoutedNetQ n (SyncSigIn n (List Bool)) (SyncSigBackQ n (List Bool)))
    {sW : SyncSigWordState n} {sF : SyncSigState n (List Bool)}
    (hrel : SyncSigStateRel sW sF) :
    ∃ r sW' sF',
      ((corruptRouter C ((fSyncSigWord n sender rounds).toProtocol κ C)).handle q).run sW =
        pure (r, sW') ∧
      ((corruptRouter C ((fsyncSig n sender rounds (List Bool)).toProtocol κ C)).handle q).run sF =
        pure (r, sF') ∧
      SyncSigStateRel sW' sF' := by
  rcases q with ⟨i, x⟩ | nq
  · have hlW := (fSyncSigWord n sender rounds).corruptRouter_handle_inl_run_pure κ C
      (onIn := SyncSigWordState.onInput sender rounds) (fun _ _ _ => rfl) i x sW
    have hlF := (fsyncSig n sender rounds (List Bool)).corruptRouter_handle_inl_run_pure κ C
      (onIn := SyncSigState.onInput sender rounds) (fun _ _ _ => rfl) i x sF
    by_cases hi : i ∈ C
    · exact ⟨none, sW, sF, hlW.trans (congrArg pure (ite_eq_left hi)),
        hlF.trans (congrArg pure (ite_eq_left hi)), hrel⟩
    · obtain ⟨hr, hrel'⟩ := syncSigStateRel_onInput sender rounds i x hrel
      exact ⟨(sW.onInput sender rounds i x).1, (sW.onInput sender rounds i x).2,
        (sF.onInput sender rounds i x).2, hlW.trans (congrArg pure (ite_eq_right hi)),
        hlF.trans (congrArg pure ((ite_eq_right hi).trans (Prod.ext hr.symm rfl))), hrel'⟩
  · have hrW := (fSyncSigWord n sender rounds).corruptRouter_handle_inr_run_pure κ C
      (onIn := SyncSigWordState.onInput sender rounds)
      (onBack := SyncSigWordState.onBackdoor sender rounds)
      (fun _ _ _ => rfl) (fun _ _ => rfl) nq sW
    have hrF := (fsyncSig n sender rounds (List Bool)).corruptRouter_handle_inr_run_pure κ C
      (onIn := SyncSigState.onInput sender rounds)
      (onBack := SyncSigState.onBackdoor sender rounds)
      (fun _ _ _ => rfl) (fun _ _ => rfl) nq sF
    rcases nq with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ C
      · obtain ⟨hr, hrel'⟩ := syncSigStateRel_onInput sender rounds i x hrel
        exact ⟨.inl (sW.onInput sender rounds i x).1, _, _,
          hrW.trans (congrArg pure (routedPure_inl_of_mem _ _ hi x sW)),
          hrF.trans (congrArg pure ((routedPure_inl_of_mem _ _ hi x sF).trans
            (Prod.ext (congrArg Sum.inl hr.symm) rfl))), hrel'⟩
      · exact ⟨.inl none, sW, sF,
          hrW.trans (congrArg pure (routedPure_inl_of_notMem _ _ hi x sW)),
          hrF.trans (congrArg pure (routedPure_inl_of_notMem _ _ hi x sF)), hrel⟩
    · obtain ⟨hr, hrel'⟩ := syncSigStateRel_onBackdoor sender rounds bq hrel
      exact ⟨.inr (sW.onBackdoor sender rounds bq).1, _, _,
        hrW.trans (congrArg pure (routedPure_inr _ _ _ bq sW)),
        hrF.trans (congrArg pure ((routedPure_inr _ _ _ bq sF).trans
          (Prod.ext (congrArg Sum.inr hr.symm) rfl))), hrel'⟩

private theorem protocolCap_fsyncSig_of_word {n : ℕ} [NeZero n] (sender : Fin n) (rounds : ℕ)
    {Q R : Type}
    {Sim : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) Q R}
    {C : Finset (Fin n)}
    {Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R}
    (hcap : Computational.ProtocolCap (syncSigPartyPort n) (syncSigBackPort n)
      (fSyncSigWord n sender rounds).toProtocol Sim C Z) :
    Computational.ProtocolCap (syncSigPartyPort n) (syncSigBackPort n)
      (fsyncSig n sender rounds (List Bool)).toProtocol Sim C Z := by
  obtain ⟨cap, hcapPoly, hreach⟩ := hcap
  refine ⟨cap, hcapPoly, fun e σ oracle sO sF0 hsF0 => ?_⟩
  let mW := corruptRouter C ((fSyncSigWord n sender rounds).toProtocol e.secParam C)
  let mF := corruptRouter C ((fsyncSig n sender rounds (List Bool)).toProtocol e.secParam C)
  have htr : ∀ {α : Type} {prog : ProbOracleComp _ α} {sW : mW.State} {t : σ},
      RepliesFitOn mW WordInterface.empty
        (WordInterface.exec (syncSigPartyPort n) (syncSigIdealNetPort n))
        e.replyBound (cap e) oracle prog sW t →
      ∀ sF : mF.State, SyncSigStateRel sW sF →
      RepliesFitOn mF WordInterface.empty
        (WordInterface.exec (syncSigPartyPort n) (syncSigIdealNetPort n))
        e.replyBound (cap e) oracle prog sF t := by
    intro α prog sW t hfit
    induction hfit with
    | pure a _ t => exact fun sF _ => .pure a sF t
    | coin _ ih => exact fun sF hrel => .coin fun u => ih u sF hrel
    | @query q _ sW t fits _ ih =>
      intro sF hrel
      obtain ⟨r, sW', sF', hW, hF, hrel'⟩ :=
        syncSigStateRel_routed_step sender rounds e.secParam C q hrel
      have hmem : ((r, sW'), t) ∈ (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith WordInterface.empty e.replyBound
            ((mW.handle q).run sW)) t).support := by
        rw [runWith_lowerWith_empty, hW, Machine.closeEval_pure, PMF.pure_map]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      exact .query_of_run_eq_pure q sF sF' hF (fits _ hmem) (ih _ hmem sF' hrel')
  obtain rfl : sF0 = ({ corrupt := C } : SyncSigState n (List Bool)) :=
    (PMF.mem_support_pure_iff _ sF0).mp hsF0
  exact htr (hreach e σ oracle sO ({ corrupt := C } : SyncSigWordState n)
    ((PMF.mem_support_pure_iff _ _).mpr rfl)) _
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => (h rfl).elim⟩

private theorem witness_to_fsyncSig {n : ℕ} [NeZero n] {S : WordSignatureScheme}
    {sender : Fin n} {rounds : ℕ} {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R}
    {Sim : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) Q R}
    (w : Computational.Witness (syncSigPartyPort n) control
      (syncSigExecCutSource n control) (syncSigExecCutTarget n sender rounds control)
      (syncSigProtocol S n sender rounds) (fSyncSigWord n sender rounds).toProtocol A Sim) :
    Computational.Witness (syncSigPartyPort n) control
      (syncSigExecCutSource n control) (fsyncSigExecCutTarget n sender rounds control)
      (syncSigProtocol S n sender rounds) (fsyncSig n sender rounds (List Bool)).toProtocol
      A Sim where
  eligible := w.eligible
  carry C Z hZ :=
    let ⟨hZp, hAcap, hPcap⟩ := w.carry C Z hZ
    ⟨hZp, hAcap, protocolCap_fsyncSig_of_word sender rounds hPcap⟩
  close C Z hZ :=
    (w.close C Z hZ).trans
      (Computational.Close.of_eval_eq fun κ z =>
        eval_exec_fSyncSigWord_eq sender rounds Sim C Z κ z)

/-! ### `Profile.execCut`-hardened witnesses and `EmulatesOn` under `S.EUFCMA` -/

/-- Intermediate step toward `#1212`, advancing `#10521` (fixed `(n, rounds)` over `fSyncNet` with
exponential-in-`n * rounds` padding; `dummyAdversary` only; `HasPolyRequestCost` on environments;
static-corruption pull-based word-port UC under `S.EUFCMA`, not ITM UC [Canetti2020]):
`Computational.Profile.execCut`-hardened witness pairing `dummyAdversary` directly with
`syncSigSim S n sender rounds` into `syncSigExecCutTarget` (`fSyncSigWord`). -/
theorem syncSig_execCut_dummy_witness (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ) :
    Computational.Witness (syncSigPartyPort n) (syncSigRealNetPort n)
      (syncSigExecCutSource n (syncSigRealNetPort n))
      (syncSigExecCutTarget n sender rounds (syncSigRealNetPort n))
      (syncSigProtocol S n sender rounds) (fSyncSigWord n sender rounds).toProtocol
      (dummyAdversary n _ _) (syncSigSim S n sender rounds) :=
  (syncSig_dummy_witness S hS n sender rounds).mono id
    (fun C Z hZ => ⟨hZ.1, execCap_syncSigProtocol_of_cost S n sender rounds (syncSigRealNetPort n)
      (Adversary.isPPT_dummyAdversary n (syncSigRealNetPort n))
      (steadyAdversaryAdmissible_dummy n (syncSigRealNetPort n)).requestCostBounded C Z hZ.2⟩)
    (fun C Z hZ _ => ⟨hZ.1, execCap_fSyncSigWord_syncSigSim_of_cost S n sender rounds C Z hZ.2⟩)

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, rounds)` over `fSyncNet`
with exponential-in-`n * rounds` padding; `SteadyAdversaryAdmissible`, `#5293`; `HasPolyRequestCost`
on environments; static-corruption pull-based word-port UC under `S.EUFCMA`, not ITM UC
[Canetti2020]): `Computational.Profile.execCut`-hardened witness pairing any
`syncSigExecCutSource`-eligible adversary `A` with `compSim (syncSigSim S n sender rounds) A` into
`syncSigExecCutTarget` (`fSyncSigWord`). -/
theorem syncSig_execCut_admissible_witness (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R}
    (hA : (syncSigExecCutSource n control).Eligible control A) :
    Computational.Witness (syncSigPartyPort n) control
      (syncSigExecCutSource n control) (syncSigExecCutTarget n sender rounds control)
      (syncSigProtocol S n sender rounds) (fSyncSigWord n sender rounds).toProtocol
      A (compSim (syncSigSim S n sender rounds) A) :=
  (syncSig_witness S hS n sender rounds control A hA).mono id
    (fun C Z hZ => ⟨hZ.1, execCap_syncSigProtocol_of_cost S n sender rounds control
      hA.1 hA.2.requestCostBounded C Z hZ.2⟩)
    (fun C Z hZ _ => ⟨hZ.1, execCap_fSyncSigWord_compSim_syncSigSim_of_cost S n sender rounds
      control hA.1 hA.2.requestCostBounded C Z hZ.2⟩)

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, rounds)` over `fSyncNet`
with exponential-in-`n * rounds` padding; `SteadyAdversaryAdmissible`, `#5293`; `HasPolyRequestCost`
on environments; static-corruption pull-based word-port UC under `S.EUFCMA`, not ITM UC
[Canetti2020]): `Computational.Profile.execCut`-hardened uniform strict-PPT
`Computational.EmulatesOn` of `(fSyncSigWord n sender rounds).toProtocol` by
`syncSigProtocol S n sender rounds` across all static corruption sets `C : Finset (Fin n)`. -/
theorem syncSig_emulatesOn_execCut_admissible (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (syncSigPartyPort n) control
      (syncSigExecCutSource n control) (syncSigExecCutTarget n sender rounds control)
      (syncSigProtocol S n sender rounds) (fSyncSigWord n sender rounds).toProtocol :=
  fun _ hA => ⟨_, syncSig_execCut_admissible_witness S hS n sender rounds control hA⟩

/-- Intermediate step toward `#1212`, advancing `#10521` (same model boundary as
`syncSig_execCut_dummy_witness`; `fsyncSig` itself is not `IdealFunctionality.IsPPT` by
`not_fsyncSig_isPPT`, see `isPPT_ideal_exec_fsyncSig_execCut`):
`Computational.Profile.execCut`-hardened witness pairing `dummyAdversary` directly with
`syncSigSim S n sender rounds` into `fsyncSigExecCutTarget` (`fsyncSig`). -/
theorem syncSig_execCut_fsyncSig_dummy_witness (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ) :
    Computational.Witness (syncSigPartyPort n) (syncSigRealNetPort n)
      (syncSigExecCutSource n (syncSigRealNetPort n))
      (fsyncSigExecCutTarget n sender rounds (syncSigRealNetPort n))
      (syncSigProtocol S n sender rounds) (fsyncSig n sender rounds (List Bool)).toProtocol
      (dummyAdversary n _ _) (syncSigSim S n sender rounds) :=
  witness_to_fsyncSig (syncSig_execCut_dummy_witness S hS n sender rounds)

/-- Intermediate step toward `#1212`, advancing `#10521` (same model boundary as
`syncSig_execCut_admissible_witness`; `fsyncSig` itself is not `IdealFunctionality.IsPPT` by
`not_fsyncSig_isPPT`, see `isPPT_ideal_exec_fsyncSig_execCut`):
`Computational.Profile.execCut`-hardened witness pairing any `syncSigExecCutSource`-eligible
adversary `A` with `compSim (syncSigSim S n sender rounds) A` into `fsyncSigExecCutTarget`
(`fsyncSig`). -/
theorem syncSig_execCut_fsyncSig_admissible_witness (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R}
    (hA : (syncSigExecCutSource n control).Eligible control A) :
    Computational.Witness (syncSigPartyPort n) control
      (syncSigExecCutSource n control) (fsyncSigExecCutTarget n sender rounds control)
      (syncSigProtocol S n sender rounds) (fsyncSig n sender rounds (List Bool)).toProtocol
      A (compSim (syncSigSim S n sender rounds) A) :=
  witness_to_fsyncSig (syncSig_execCut_admissible_witness S hS n sender rounds control hA)

/-- Intermediate step toward `#1212`, advancing `#10521` (same model boundary as
`syncSig_emulatesOn_execCut_admissible`; `fsyncSig` itself is not `IdealFunctionality.IsPPT` by
`not_fsyncSig_isPPT`, see `isPPT_ideal_exec_fsyncSig_execCut`):
`Computational.Profile.execCut`-hardened uniform strict-PPT `Computational.EmulatesOn` of
`(fsyncSig n sender rounds (List Bool)).toProtocol` by `syncSigProtocol S n sender rounds` across
all static corruption sets `C : Finset (Fin n)` under `S.EUFCMA`. -/
theorem syncSig_emulatesOn_fsyncSig_execCut_admissible (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (syncSigPartyPort n) control
      (syncSigExecCutSource n control) (fsyncSigExecCutTarget n sender rounds control)
      (syncSigProtocol S n sender rounds) (fsyncSig n sender rounds (List Bool)).toProtocol :=
  fun _ hA => ⟨_, syncSig_execCut_fsyncSig_admissible_witness S hS n sender rounds control hA⟩

/-! ### Uniform closed strict-PPT execution output laws -/

/-- For every strict-PPT adversary `A` satisfying `AdversaryRequestCostBounded` and every
`syncSigExecCutSource`-admitted test `(C, Z)`, the output law (`ProbComp.eval`) of the untruncated
ideal execution of `(fSyncSigWord n sender rounds).toProtocol` with
`compSim (syncSigSim S n sender rounds) A` is realized by one uniform closed strict-PPT machine in
`(1^κ, z)` (`#1212`, `#5293`, `#10521`; fixed `(S, n, sender, rounds, control, A, C, Z)`, no
`S.EUFCMA` or `SteadyAdversaryAdmissible` required, not ITM UC [Canetti2020]). Proved by absorbing
`A` into `Z` via `exec_compSim` and applying `isPPT_exec_of_reachable` to `fSyncSigWord_isPPT`,
`syncSigSim_isPPT`, and `execCap_fSyncSigWord_syncSigSim_of_cost`. -/
theorem isPPT_ideal_exec_syncSig_execCut (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (sender : Fin n) (rounds : ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R}
    (hA : A.IsPPT (syncSigRealNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (syncSigRealNetPort n) control A)
    (C : Finset (Fin n))
    {Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R}
    (hZ : (syncSigExecCutSource n control).Tests (syncSigPartyPort n) control A C Z) :
    IsPPT encBool (fun κ z => exec (fSyncSigWord n sender rounds).toProtocol
      (compSim (syncSigSim S n sender rounds) A) C Z κ z) := by
  have hcapA := (hA.liftAdversary (party := syncSigPartyPort n)).replyCapOn_of_cost C Z hZ.2
  have hAZ := hZ.1.absorbAdversary_of_reachable hA C hcapA
  have hcostAZ := hasPolyRequestCost_absorbAdversary (syncSigPartyPort n) (syncSigRealNetPort n)
    control hA_cost C Z hZ.2
  have hcapI := execCap_fSyncSigWord_syncSigSim_of_cost S n sender rounds C _ hcostAZ
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex (syncSigInPort n))
    (fSyncSigWord_isPPT n sender rounds).toProtocol (syncSigSim_isPPT S n sender rounds)
    hAZ C hcapI.1 hcapI.2).congr fun κ z => by rw [exec_compSim]

/-- `fsyncSig` counterpart of `isPPT_ideal_exec_syncSig_execCut`, transferred along
`eval_exec_fSyncSigWord_eq` (bypassing `not_fsyncSig_isPPT`; `#1212`, `#5293`, `#10521`; fixed
`(S, n, sender, rounds, control, A, C, Z)`, no `S.EUFCMA` or `SteadyAdversaryAdmissible` required,
not ITM UC [Canetti2020]). -/
theorem isPPT_ideal_exec_fsyncSig_execCut (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (sender : Fin n) (rounds : ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R}
    (hA : A.IsPPT (syncSigRealNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (syncSigRealNetPort n) control A)
    (C : Finset (Fin n))
    {Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R}
    (hZ : (syncSigExecCutSource n control).Tests (syncSigPartyPort n) control A C Z) :
    IsPPT encBool (fun κ z => exec (fsyncSig n sender rounds (List Bool)).toProtocol
      (compSim (syncSigSim S n sender rounds) A) C Z κ z) :=
  (isPPT_ideal_exec_syncSig_execCut S n sender rounds control hA hA_cost C hZ).congr fun κ z =>
    eval_exec_fSyncSigWord_eq sender rounds (compSim (syncSigSim S n sender rounds) A) C Z κ z

/-- For every strict-PPT adversary `A` satisfying `AdversaryRequestCostBounded` and every
`syncSigExecCutSource`-admitted test `(C, Z)`, the output law (`ProbComp.eval`) of the untruncated
real execution of `syncSigProtocol S n sender rounds` with `A` is realized by one uniform closed
strict-PPT machine in `(1^κ, z)` (`#1212`, `#5293`, `#10521`; fixed
`(S, n, sender, rounds, control, A, C, Z)`, no `S.EUFCMA` or `SteadyAdversaryAdmissible` required,
not ITM UC [Canetti2020]). -/
theorem isPPT_real_exec_syncSig_execCut (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (sender : Fin n) (rounds : ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R}
    (hA : A.IsPPT (syncSigRealNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (syncSigRealNetPort n) control A)
    (C : Finset (Fin n))
    {Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R}
    (hZ : (syncSigExecCutSource n control).Tests (syncSigPartyPort n) control A C Z) :
    IsPPT encBool (fun κ z => exec (syncSigProtocol S n sender rounds) A C Z κ z) :=
  have hCap := execCap_syncSigProtocol_of_cost S n sender rounds control hA hA_cost C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (syncSigInPort n))
    (syncSigProtocol_isPPT S n sender rounds) hA hZ.1 C hCap.1 hCap.2

end Cslib.Crypto.Protocols.UC

end
