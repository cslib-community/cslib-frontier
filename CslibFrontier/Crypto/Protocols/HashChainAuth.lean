/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Probability.PMF.Bool

/-!
# Lamport Hash-Chain Authentication (S/KEY) and TESLA Broadcast Authentication

This module formalizes hash-chain one-time password authentication (`S/KEY`, Lamport, CACM 1981)
and delayed key-disclosure broadcast authentication (`TESLA`, Perrig, Canetti, Tygar, and Song,
IEEE S&P 2000 / IEEE/ACM Transactions on Networking 2002) over an arbitrary transition map
`f : H → H`.

Both protocols authenticate future tokens or disclosed keys backward along a one-way chain
`chain f seed k := f^[k] seed` anchored at `anchor f seed n := chain f seed n`:
* **Stateful S/KEY verifier (`VerifierState H`):** maintains the latest accepted token `current`
  and step counter `step`, advancing either one step (`verifyNext` / `advanceNext` /
  `authenticateSeq`) or across lost tokens (`verifySkip` / `advanceSkip`).
* **Anti-replay and orbit acyclicity (`ChainAcyclic`):** any prefix without collisions rejects
  replays of previously consumed tokens or the current anchor once `n - i' + skip` stays within the
  acyclic bound; conversely, short cycles permit replay even when `f` is injective.
* **Preimage reductions:** any accepted skip token (`skip ≥ 1`) immediately yields a one-step
  `f`-preimage `f^[skip - 1] tok` of `st.current`, lifting pointwise to a `PMF`/`ProbComp`
  inequality (`pmf_map_verifySkip_le_preimage`, `probComp_verifySkip_le_preimage`).
* **TESLA delayed key disclosure (`Packet M T`, `teslaAuthenticate`):** buffers packets arriving
  strictly before `discloseTime pkt.interval` (`teslaBufferOk`) and verifies disclosed keys
  backward against `(anchorInterval, anchorVal)` (`teslaVerifyKey`), yielding a sharp security
  dichotomy (`tesla_forgery_dichotomy`): any accepted pre-disclosure packet yields either a valid
  MAC tag under the undisclosed honest interval key `otp f seed n pkt.interval` or a strict
  second-preimage collision against an honest link of the chain.

## Main definitions

* `Cslib.Crypto.Protocols.HashChainAuth.chain`,
  `Cslib.Crypto.Protocols.HashChainAuth.anchor`,
  `Cslib.Crypto.Protocols.HashChainAuth.otp`: hash-chain iterates `f^[k] seed`, root commitment
  `f^[n] seed`, and `i`-th one-time token `f^[n - i] seed`.
* `Cslib.Crypto.Protocols.HashChainAuth.VerifierState`,
  `Cslib.Crypto.Protocols.HashChainAuth.initState`,
  `Cslib.Crypto.Protocols.HashChainAuth.verifyNext`,
  `Cslib.Crypto.Protocols.HashChainAuth.advanceNext`,
  `Cslib.Crypto.Protocols.HashChainAuth.verifySkip`,
  `Cslib.Crypto.Protocols.HashChainAuth.advanceSkip`,
  `Cslib.Crypto.Protocols.HashChainAuth.authenticateSeq`: stateful single-step, multi-skip, and
  sequential S/KEY verification.
* `Cslib.Crypto.Protocols.HashChainAuth.ChainAcyclic`: absence of collisions on `{0, ..., m}`.
* `Cslib.Crypto.Protocols.HashChainAuth.Packet`,
  `Cslib.Crypto.Protocols.HashChainAuth.teslaMakePacket`,
  `Cslib.Crypto.Protocols.HashChainAuth.teslaBufferOk`,
  `Cslib.Crypto.Protocols.HashChainAuth.teslaVerifyKey`,
  `Cslib.Crypto.Protocols.HashChainAuth.teslaAuthenticate`: TESLA delayed-disclosure packet
  structure, sender construction, arrival buffering check, key-chain verification, and receiver
  authentication.

## Main results

* `Cslib.Crypto.Protocols.HashChainAuth.verifyNext_otp`,
  `Cslib.Crypto.Protocols.HashChainAuth.verifySkip_otp`,
  `Cslib.Crypto.Protocols.HashChainAuth.authenticateSeq_otp`: completeness for single-step,
  multi-skip, and `N`-step sequences walking `anchor f seed n` down to `seed`.
* `Cslib.Crypto.Protocols.HashChainAuth.not_verifySkip_replay`: acyclicity up to `n - i' + skip`
  strictly rejects replays of consumed tokens and the anchor (`i' ≤ s ≤ n`).
* `Cslib.Crypto.Protocols.HashChainAuth.preimage_of_verifySkip`,
  `Cslib.Crypto.Protocols.HashChainAuth.pmf_map_verifySkip_le_preimage`,
  `Cslib.Crypto.Protocols.HashChainAuth.probComp_verifySkip_le_preimage`: deterministic and
  randomized `ProbComp` reductions from `verifySkip` forgery to one-step `f`-preimage inversion.
* `Cslib.Crypto.Protocols.HashChainAuth.teslaAuthenticate_makePacket`,
  `Cslib.Crypto.Protocols.HashChainAuth.tesla_forgery_dichotomy`,
  `Cslib.Crypto.Protocols.HashChainAuth.tesla_of_injective`,
  `Cslib.Crypto.Protocols.HashChainAuth.tesla_late_packet_rejected`: TESLA completeness, exact
  MAC-vs-collision forgery dichotomy, injective-chain unforgeability, and late-packet rejection.

## Scope

* This module is complementary to `Cslib.Crypto.lamportScheme` (Lamport one-time bit-signatures)
  and `Cslib.Crypto.repeatedIterateExperiment` (asymptotic multi-chain inversion games).
* Computational one-wayness / collision resistance of `f`, existential EUF-CMA MAC games, clock
  synchronization drift tolerances, and PPT machine encodings are out of scope.
* Anti-replay of the root anchor or skipped tokens with `skip > i'` applies `f` past iterate `n`,
  so `not_verifySkip_replay` requires acyclicity up to `n - i' + skip` rather than `n` alone (a
  cycle entered at step `n + 1`, even for bijective `f`, permits anchor replay). Late TESLA
  packets arriving at `discloseTime pkt.interval ≤ arrivalTime` fail `teslaBufferOk`, whereas
  dropping that timing check allows arbitrary post-disclosure forgery.
-/

public section

namespace Cslib.Crypto.Protocols.HashChainAuth

open Cslib

section ChainsAndSKey

variable {H : Type*}

/-- `k`-th hash-chain iterate `f^[k] seed` forward from `seed`. -/
@[expose] def chain (f : H → H) (seed : H) (k : ℕ) : H :=
  f^[k] seed

/-- Trusted root commitment `anchor f seed n = f^[n] seed` for a length-`n` chain. -/
@[expose] def anchor (f : H → H) (seed : H) (n : ℕ) : H :=
  chain f seed n

/-- `i`-th S/KEY one-time password `f^[n - i] seed` (`1 ≤ i ≤ n`, with `i = 0` giving
`anchor f seed n`). -/
@[expose] def otp (f : H → H) (seed : H) (n i : ℕ) : H :=
  chain f seed (n - i)

/-- Stateful S/KEY verifier state holding the last accepted token `current` and consumed step count
`step`. -/
@[ext] structure VerifierState (H : Type*) where
  /-- Current trusted hash-chain value (initially the commitment `anchor`). -/
  current : H
  /-- Number of authentication steps consumed so far. -/
  step : ℕ

instance [DecidableEq H] : DecidableEq (VerifierState H)
  | ⟨c₁, s₁⟩, ⟨c₂, s₂⟩ =>
      if hc : c₁ = c₂ then
        if hs : s₁ = s₂ then isTrue (by cases hc; cases hs; rfl)
        else isFalse fun h => hs (congrArg VerifierState.step h)
      else isFalse fun h => hc (congrArg VerifierState.current h)

/-- Initial verifier state anchored at `anchor f seed n` with `step = 0`. -/
@[expose] def initState (f : H → H) (seed : H) (n : ℕ) : VerifierState H :=
  ⟨anchor f seed n, 0⟩

/-- Single-step S/KEY verification checking `f tok = st.current`. -/
@[expose] def verifyNext [DecidableEq H] (f : H → H) (st : VerifierState H) (tok : H) : Bool :=
  decide (f tok = st.current)

/-- Advance the verifier state by one accepted token. -/
@[expose] def advanceNext (tok : H) (st : VerifierState H) : VerifierState H :=
  ⟨tok, st.step + 1⟩

/-- Multi-skip S/KEY verification checking `0 < skip` and `f^[skip] tok = st.current`. -/
@[expose] def verifySkip [DecidableEq H] (f : H → H) (st : VerifierState H) (skip : ℕ)
    (tok : H) : Bool :=
  decide (0 < skip ∧ f^[skip] tok = st.current)

/-- Advance the verifier state across `skip` authentication steps. -/
@[expose] def advanceSkip (skip : ℕ) (tok : H) (st : VerifierState H) : VerifierState H :=
  ⟨tok, st.step + skip⟩

/-- Run a sequence of single-step S/KEY tokens starting from `st`, returning `none` if any check
fails. -/
@[expose] def authenticateSeq [DecidableEq H] (f : H → H) (st : VerifierState H) :
    List H → Option (VerifierState H)
  | [] => some st
  | tok :: rest =>
      if verifyNext f st tok then authenticateSeq f (advanceNext tok st) rest else none

/-- Prefix acyclicity up to `m`: distinct indices `a < b ≤ m` never collide along the chain. -/
@[expose] def ChainAcyclic (f : H → H) (seed : H) (m : ℕ) : Prop :=
  ∀ ⦃a b : ℕ⦄, a < b → b ≤ m → chain f seed a ≠ chain f seed b

/-- Single-step S/KEY completeness: token `otp f seed n (s + 1)` passes `verifyNext` from state
`⟨otp f seed n s, s⟩` whenever `s < n`. -/
theorem verifyNext_otp [DecidableEq H] (f : H → H) (seed : H) {n s : ℕ} (hs : s < n) :
    verifyNext f ⟨otp f seed n s, s⟩ (otp f seed n (s + 1)) = true := by
  have heq : (n - (s + 1)).succ = n - s := by omega
  simp only [verifyNext, decide_eq_true_eq, otp, chain, ← Function.iterate_succ_apply' f]
  exact congrArg (fun k => f^[k] seed) heq

/-- Multi-skip S/KEY completeness: token `otp f seed n (s + skip)` passes `verifySkip` with
`0 < skip` from `⟨otp f seed n s, s⟩` whenever `s + skip ≤ n`. -/
theorem verifySkip_otp [DecidableEq H] (f : H → H) (seed : H) {n s skip : ℕ} (hpos : 0 < skip)
    (hle : s + skip ≤ n) :
    verifySkip f ⟨otp f seed n s, s⟩ skip (otp f seed n (s + skip)) = true := by
  have heq : skip + (n - (s + skip)) = n - s := by omega
  simp only [verifySkip, decide_eq_true_eq, otp, chain, ← Function.iterate_add_apply f, heq]
  exact ⟨hpos, trivial⟩

/-- Inductive multi-step S/KEY completeness: authenticating `N` consecutive tokens starting after
step `s` (`s + N ≤ n`) advances `⟨otp f seed n s, s⟩` to `⟨otp f seed n (s + N), s + N⟩` (in
particular from `initState f seed n` down to `⟨seed, n⟩` when `s = 0, N = n`). -/
theorem authenticateSeq_otp [DecidableEq H] (f : H → H) (seed : H) (n : ℕ) :
    ∀ N s : ℕ, s + N ≤ n →
      authenticateSeq f ⟨otp f seed n s, s⟩
          ((List.range N).map fun k => otp f seed n (s + k + 1)) =
        some ⟨otp f seed n (s + N), s + N⟩
  | 0, s, _ => by simp [authenticateSeq]
  | N + 1, s, hle => by
    have hstep := verifyNext_otp f seed (n := n) (s := s) (by omega)
    have hih := authenticateSeq_otp f seed n N (s + 1) (by omega)
    have hmap :
        ((List.range (N + 1)).map fun k => otp f seed n (s + k + 1)) =
          otp f seed n (s + 1) ::
            (List.range N).map fun k => otp f seed n (s + 1 + k + 1) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ (· :: ·) rfl (List.map_congr_left fun k _ => ?_)
      exact congrArg (otp f seed n) (by omega)
    simp only [hmap, authenticateSeq, hstep, ↓reduceIte, advanceNext]
    rw [show s + (N + 1) = s + 1 + N by omega]
    exact hih

/-- Anti-replay under chain acyclicity: if the chain from `seed` has no cycle up to index `m` with
`n - i' + skip ≤ m`, replaying any already-consumed token or root anchor `otp f seed n i'`
(`i' ≤ s ≤ n`) is strictly rejected by `verifySkip`. -/
theorem not_verifySkip_replay [DecidableEq H] (f : H → H) (seed : H) {n m s i' skip : ℕ}
    (hi' : i' ≤ s) (hs : s ≤ n) (hm : n - i' + skip ≤ m) (hacyc : ChainAcyclic f seed m) :
    verifySkip f ⟨otp f seed n s, s⟩ skip (otp f seed n i') = false := by
  refine Bool.eq_false_iff.mpr fun hacc => ?_
  rw [verifySkip, decide_eq_true_eq] at hacc
  obtain ⟨hpos, heq⟩ := hacc
  have hlt : n - s < skip + (n - i') := by omega
  have hbm : skip + (n - i') ≤ m := by omega
  have hcol : chain f seed (n - s) = chain f seed (skip + (n - i')) := by
    rw [chain, chain, Function.iterate_add_apply]
    exact heq.symm
  exact hacyc hlt hbm hcol

end ChainsAndSKey

section PreimageReduction

variable {H : Type}

/-- Every accepting `verifySkip` token directly yields a one-step preimage `f^[skip - 1] tok` of
`st.current` under `f` (together with `0 < skip`). -/
theorem preimage_of_verifySkip [DecidableEq H] (f : H → H) (st : VerifierState H) (skip : ℕ)
    (tok : H) (hacc : verifySkip f st skip tok = true) :
    0 < skip ∧ f (f^[skip - 1] tok) = st.current := by
  rw [verifySkip, decide_eq_true_eq] at hacc
  obtain ⟨hpos, heq⟩ := hacc
  have hsub : (skip - 1).succ = skip := by omega
  refine ⟨hpos, ?_⟩
  rw [← Function.iterate_succ_apply' f (skip - 1), hsub]
  exact heq

/-- Distributional reduction from `verifySkip` forgery to one-step `f`-preimage inversion. -/
theorem pmf_map_verifySkip_le_preimage [DecidableEq H] (f : H → H) (st : VerifierState H)
    (skip : ℕ) (p : PMF H) :
    (p.map fun tok => verifySkip f st skip tok) true ≤
      ((p.map (f^[skip - 1])).map fun w => decide (f w = st.current)) true := by
  rw [PMF.map_comp]
  exact Cslib.Probability.PMF.map_true_mono p fun tok _ hacc =>
    decide_eq_true (preimage_of_verifySkip f st skip tok hacc).right

/-- Randomized `ProbComp` preimage reduction: any `ProbComp H` forger's `verifySkip` acceptance
probability is bounded above by wrapping its output in `f^[skip - 1]` for one-step `f`-inversion
of `st.current`. -/
theorem probComp_verifySkip_le_preimage [DecidableEq H] (f : H → H) (st : VerifierState H)
    (skip : ℕ) (A : ProbComp H) :
    (ProbComp.eval (verifySkip f st skip <$> A)) true ≤
      (ProbComp.eval ((fun w => decide (f w = st.current)) <$> (f^[skip - 1] <$> A))) true := by
  rw [ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_map]
  exact pmf_map_verifySkip_le_preimage f st skip (ProbComp.eval A)

end PreimageReduction

section TESLA

variable {H M T : Type*}

/-- TESLA broadcast authentication packet pairing an interval index, message, and MAC tag. -/
@[ext] structure Packet (M T : Type*) where
  /-- Key-disclosure interval `i` under which `tag` was computed. -/
  interval : ℕ
  /-- Broadcast payload. -/
  msg : M
  /-- MAC tag `mac k_i msg`. -/
  tag : T

instance [DecidableEq M] [DecidableEq T] : DecidableEq (Packet M T)
  | ⟨i₁, m₁, t₁⟩, ⟨i₂, m₂, t₂⟩ =>
      if hi : i₁ = i₂ then
        if hm : m₁ = m₂ then
          if ht : t₁ = t₂ then isTrue (by cases hi; cases hm; cases ht; rfl)
          else isFalse fun h => ht (congrArg Packet.tag h)
        else isFalse fun h => hm (congrArg Packet.msg h)
      else isFalse fun h => hi (congrArg Packet.interval h)

/-- Construct a TESLA packet for interval `interval`, key `key`, and payload `msg`. -/
@[expose] def teslaMakePacket (mac : H → M → T) (interval : ℕ) (key : H) (msg : M) :
    Packet M T :=
  ⟨interval, msg, mac key msg⟩

/-- TESLA timing / buffering safety check: accept packets only before key disclosure for their
interval. -/
@[expose] def teslaBufferOk (discloseTime : ℕ → ℕ) (arrivalTime : ℕ) (pkt : Packet M T) : Bool :=
  decide (arrivalTime < discloseTime pkt.interval)

/-- Disclosed-key verification against a trusted earlier hash-chain anchor `(anchorInterval,
anchorVal)`. -/
@[expose] def teslaVerifyKey [DecidableEq H] (f : H → H) (anchorInterval : ℕ) (anchorVal : H)
    (interval : ℕ) (disclosedKey : H) : Bool :=
  decide (anchorInterval < interval ∧ f^[interval - anchorInterval] disclosedKey = anchorVal)

/-- Full TESLA authentication: packet arrived before key disclosure, disclosed key hashes back to
the trusted anchor, and MAC verifies under the disclosed key. -/
@[expose] def teslaAuthenticate [DecidableEq H] [DecidableEq T] (f : H → H) (mac : H → M → T)
    (discloseTime : ℕ → ℕ) (anchorInterval : ℕ) (anchorVal : H) (arrivalTime : ℕ)
    (pkt : Packet M T) (disclosedKey : H) : Bool :=
  teslaBufferOk discloseTime arrivalTime pkt &&
    teslaVerifyKey f anchorInterval anchorVal pkt.interval disclosedKey &&
    decide (mac disclosedKey pkt.msg = pkt.tag)

private theorem iterate_collision_of_ne (f : H → H) :
    ∀ d : ℕ, ∀ x y : H, x ≠ y → f^[d] x = f^[d] y →
      ∃ m < d, f^[m] x ≠ f^[m] y ∧ f (f^[m] x) = f (f^[m] y)
  | 0, x, y, hxy, heq => absurd heq hxy
  | d + 1, x, y, hxy, heq => by
    by_cases hstep : f x = f y
    · exact ⟨0, Nat.zero_lt_succ d, hxy, hstep⟩
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at heq
      obtain ⟨m, hm, hne, hcol⟩ := iterate_collision_of_ne f d (f x) (f y) hstep heq
      refine ⟨m + 1, Nat.succ_lt_succ hm, ?_, ?_⟩
      · simpa only [Function.iterate_succ_apply] using hne
      · simpa only [Function.iterate_succ_apply] using hcol

/-- Honest TESLA completeness: any packet created under `otp f seed n interval` (`j < interval ≤ n`)
that arrives before `discloseTime interval` authenticates against anchor `otp f seed n j`. -/
theorem teslaAuthenticate_makePacket [DecidableEq H] [DecidableEq T] (f : H → H)
    (mac : H → M → T) (discloseTime : ℕ → ℕ) (seed : H) {n j interval arrivalTime : ℕ}
    (hj : j < interval) (hle : interval ≤ n) (htime : arrivalTime < discloseTime interval)
    (msg : M) :
    teslaAuthenticate f mac discloseTime j (otp f seed n j) arrivalTime
        (teslaMakePacket mac interval (otp f seed n interval) msg) (otp f seed n interval) =
      true := by
  have heq : interval - j + (n - interval) = n - j := by omega
  simp only [teslaAuthenticate, teslaBufferOk, teslaVerifyKey, teslaMakePacket, Bool.and_eq_true]
  refine ⟨⟨decide_eq_true htime, decide_eq_true ⟨hj, ?_⟩⟩, decide_eq_true trivial⟩
  simp only [otp, chain]
  rw [← Function.iterate_add_apply f, heq]

/-- Exact TESLA security dichotomy: any packet authenticated before its key-disclosure time against
trusted anchor `(j, otp f seed n j)` yields either a valid MAC tag under the honest undisclosed key
`otp f seed n pkt.interval`, or a distinct key `k ≠ otp f seed n pkt.interval` giving a preimage of
the trusted anchor `otp f seed n j` and a strict second-preimage collision against an honest
hash-chain node `otp f seed n (pkt.interval - m - 1)`. -/
theorem tesla_forgery_dichotomy [DecidableEq H] [DecidableEq T] (f : H → H) (mac : H → M → T)
    (discloseTime : ℕ → ℕ) (seed : H) {n j arrivalTime : ℕ} (pkt : Packet M T) (k : H)
    (hle : pkt.interval ≤ n)
    (hauth : teslaAuthenticate f mac discloseTime j (otp f seed n j) arrivalTime pkt k = true) :
    (arrivalTime < discloseTime pkt.interval ∧ j < pkt.interval) ∧
      (mac (otp f seed n pkt.interval) pkt.msg = pkt.tag ∨
        (k ≠ otp f seed n pkt.interval ∧
          f (f^[pkt.interval - j - 1] k) = otp f seed n j ∧
          ∃ m < pkt.interval - j,
            f^[m] k ≠ otp f seed n (pkt.interval - m) ∧
              f (f^[m] k) = otp f seed n (pkt.interval - m - 1))) := by
  simp only [teslaAuthenticate, teslaBufferOk, teslaVerifyKey, Bool.and_eq_true,
    decide_eq_true_eq] at hauth
  obtain ⟨⟨htime, hj, hchain⟩, hmac⟩ := hauth
  refine ⟨⟨htime, hj⟩, ?_⟩
  by_cases hk : k = otp f seed n pkt.interval
  · subst hk
    exact Or.inl hmac
  · refine Or.inr ⟨hk, ?_, ?_⟩
    · have hsub : (pkt.interval - j - 1).succ = pkt.interval - j := by omega
      rw [← Function.iterate_succ_apply' f (pkt.interval - j - 1), hsub]
      exact hchain
    · have hexp : pkt.interval - j + (n - pkt.interval) = n - j := by omega
      have hdiff : f^[pkt.interval - j] k = f^[pkt.interval - j] (otp f seed n pkt.interval) := by
        rw [otp, chain, ← Function.iterate_add_apply f, hexp]
        exact hchain
      obtain ⟨m, hm, hne, hcol⟩ := iterate_collision_of_ne f (pkt.interval - j) k
        (otp f seed n pkt.interval) hk hdiff
      have hstep1 : m + (n - pkt.interval) = n - (pkt.interval - m) := by omega
      have hstep2 : (n - (pkt.interval - m)).succ = n - (pkt.interval - m - 1) := by omega
      refine ⟨m, hm, ?_, ?_⟩
      · simpa only [otp, chain, ← Function.iterate_add_apply f, hstep1] using hne
      · rw [hcol, otp, chain, otp, chain, ← Function.iterate_add_apply f, hstep1,
          ← Function.iterate_succ_apply' f, hstep2]

/-- On an injective hash map `f`, no second-preimage collision exists, so any accepted
pre-disclosure TESLA packet carries a genuine MAC tag under the honest undisclosed key. -/
theorem tesla_of_injective [DecidableEq H] [DecidableEq T] (f : H → H) (hinj : Function.Injective f)
    (mac : H → M → T) (discloseTime : ℕ → ℕ) (seed : H) {n j arrivalTime : ℕ}
    (pkt : Packet M T) (k : H) (hle : pkt.interval ≤ n)
    (hauth : teslaAuthenticate f mac discloseTime j (otp f seed n j) arrivalTime pkt k = true) :
    arrivalTime < discloseTime pkt.interval ∧ j < pkt.interval ∧
      mac (otp f seed n pkt.interval) pkt.msg = pkt.tag := by
  obtain ⟨⟨htime, hj⟩, hbranch⟩ :=
    tesla_forgery_dichotomy f mac discloseTime seed pkt k hle hauth
  refine ⟨htime, hj, ?_⟩
  rcases hbranch with hmac | ⟨_, _, m, _, hne, hcol⟩
  · exact hmac
  · refine absurd (hinj ?_) hne
    have hadd : (n - (pkt.interval - m)).succ = n - (pkt.interval - m - 1) := by omega
    rw [hcol, otp, chain, otp, chain, ← Function.iterate_succ_apply' f, hadd]

/-- Late-packet rejection: any TESLA packet arriving at or after key disclosure fails
authentication regardless of key or tag validity. -/
theorem tesla_late_packet_rejected [DecidableEq H] [DecidableEq T] (f : H → H) (mac : H → M → T)
    (discloseTime : ℕ → ℕ) (anchorInterval : ℕ) (anchorVal : H) {arrivalTime : ℕ}
    (pkt : Packet M T) (k : H) (hlate : discloseTime pkt.interval ≤ arrivalTime) :
    teslaAuthenticate f mac discloseTime anchorInterval anchorVal arrivalTime pkt k = false := by
  refine Bool.eq_false_iff.mpr fun hauth => ?_
  simp only [teslaAuthenticate, teslaBufferOk, Bool.and_eq_true, decide_eq_true_eq] at hauth
  obtain ⟨⟨htime, -⟩, -⟩ := hauth
  exact absurd htime (Nat.not_lt.mpr hlate)

end TESLA

end Cslib.Crypto.Protocols.HashChainAuth
