/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.PartialSynchrony.Model

/-!
# Unauthenticated Byzantine 6-Subround View-Locking Protocol (`3 * t < |P|`)

Operational definition of the original six-subround rotating-coordinator unauthenticated Byzantine
quorum-locking consensus protocol (`byzQuorumProtocol`) for the basic round model of
[Dwork, Lynch and Stockmeyer, §3.1][DworkLynchStockmeyer1988].

Unconditional pre-`GST` safety proofs live in
`CslibFrontier.Computability.Distributed.PartialSynchrony.ByzantineSafety`, single-honest-view
termination lives in `CslibFrontier.Computability.Distributed.PartialSynchrony.Termination`, and
post-`GST` bounded termination lives in
`CslibFrontier.Computability.Distributed.PartialSynchrony.Liveness`.

## Main definitions

* `Cslib.Distributed.PartialSynchrony.ByzViewMsg`, `ByzViewState`, `byzInit`: wire messages and
  local state across the six subrounds of each view.
* `Cslib.Distributed.PartialSynchrony.computeProperReport`, `computeCertPairs`,
  `certSupportCount`, `properSupportCount`, `acceptsProposal`: two-round unauthenticated `t + 1` vs.
  `n - t` status and input-properness amplification.
* `Cslib.Distributed.PartialSynchrony.byzSend`, `byzUpdate`, `byzQuorumProtocol`, `byzIncoming`:
  six-subround transition functions and protocol record.

## References

* [C. Dwork, N. Lynch, L. Stockmeyer, *Consensus in the presence of partial
  synchrony*][DworkLynchStockmeyer1988]
-/

public section

namespace Cslib.Distributed.PartialSynchrony

open Finset

/-! ### Unauthenticated Byzantine 6-subround view-locking protocol (`3 * t < Fintype.card P`) -/

/-- Messages exchanged by `byzQuorumProtocol` across the 6 subrounds of each view `v`. -/
inductive ByzViewMsg (V : Type*) where
  /-- Subround 0: initial value and history of Stage-2 `ViewLock` votes emitted by the sender. -/
  | rawStatus (initVal : V) (votedViews : List (ViewLock V))
  /-- Subround 1: amplified properness report and `(t + 1)`-witnessed past `ViewLock` votes. -/
  | certStatus (proper : ProperReport V) (certPairs : List (ViewLock V))
  /-- Subround 2: coordinator proposal for view `v`. -/
  | propose (view : ℕ) (prop : Proposal V)
  /-- Subround 3: Stage-1 echo/prevote for `(view, val)`. -/
  | echo (view : ℕ) (val : V)
  /-- Subround 4: Stage-2 vote for `(view, val)` (emitted after `n - t` echoes). -/
  | vote (view : ℕ) (val : V)
  /-- Subround 5: Stage-3 commit for `(view, val)` (emitted after `n - t` votes, upon locking). -/
  | commit (view : ℕ) (val : V)
  /-- Placeholder sent by non-leaders in Subround 2 or silent voters in Subrounds 3–5. -/
  | idle
  deriving @[expose] DecidableEq

/-- Local state of a process running `byzQuorumProtocol`. -/
structure ByzViewState (V : Type*) where
  /-- Process's initial input value. -/
  input : V
  /-- Highest `(view, val)` lock acquired after `n - t` Stage-2 votes (`none` initially). -/
  locked : Option (ViewLock V)
  /-- Write-once consensus decision (`none` until `n - t` Stage-3 commits are observed). -/
  decided : Option V
  /-- Append-only record of `(view, val)` Stage-2 votes emitted by this process. -/
  votedViews : List (ViewLock V)
  /-- Subround 0 → 1 properness summary. -/
  properReport : ProperReport V
  /-- Subround 0 → 1 `(t + 1)`-witnessed past vote pairs. -/
  certPairs : List (ViewLock V)
  /-- Subround 1 → 2 received properness reports for voter check. -/
  properSnapshot : List (ProperReport V)
  /-- Subround 1 → 2 `(t + 1)`-amplified view certificates accepted by a voter. -/
  voterCerts : List (ViewLock V)
  /-- Subround 1 → 2 proposal prepared if this process is the view coordinator. -/
  leaderProposal : Option (Proposal V)
  /-- Subround 2 → 3 Stage-1 echo value, if accepted. -/
  myEcho : Option V
  /-- Subround 3 → 4 Stage-2 vote value, if `n - t` echoes were observed. -/
  myVote : Option V
  /-- Subround 4 → 5 Stage-3 commit value, if `n - t` votes were observed. -/
  myCommit : Option V
  deriving @[expose] DecidableEq

/-- Initial local state of `byzQuorumProtocol` on input `v`. -/
@[expose] def byzInit {V : Type*} (v : V) : ByzViewState V where
  input := v
  locked := none
  decided := none
  votedViews := []
  properReport := ⟨false, []⟩
  certPairs := []
  properSnapshot := []
  voterCerts := []
  leaderProposal := none
  myEcho := none
  myVote := none
  myCommit := none

/-- Extracts the initial value from a Subround-0 `.rawStatus` message. -/
@[expose] def extractRawInit {V : Type*} : Option (ByzViewMsg V) → Option V
  | some (.rawStatus w _) => some w
  | _ => none

/-- Extracts the `votedViews` list from a Subround-0 `.rawStatus` message. -/
@[expose] def extractRawVotes {V : Type*} : Option (ByzViewMsg V) → List (ViewLock V)
  | some (.rawStatus _ vs) => vs
  | _ => []

/-- Number of distinct senders in `procs.dedup` reporting `lk` in Subround 0 for `lk.view < v`. -/
@[expose] def rawVoteCount {P V : Type*} [DecidableEq P] [DecidableEq V]
    (procs : List P) (v : ℕ) (m : P → Option (ByzViewMsg V)) (lk : ViewLock V) : ℕ :=
  if lk.view < v then
    (procs.dedup.filter fun j => decide (lk ∈ extractRawVotes (m j))).length
  else 0

/-- Subround 0 properness computation from received `.rawStatus` messages. -/
@[expose] def computeProperReport {P V : Type*} [DecidableEq P] [DecidableEq V]
    (procs : List P) (t : ℕ) (m : P → Option (ByzViewMsg V)) : ProperReport V :=
  let initFrom := fun j => extractRawInit (m j)
  let reported := procs.dedup.filter fun j => (initFrom j).isSome
  let allProp := decide (2 * t + 1 ≤ reported.length ∧
    ∀ j ∈ reported, t + 1 ≤ (reported.filter fun k => decide (initFrom k ≠ initFrom j)).length)
  let cands := (procs.dedup.filterMap initFrom).dedup
  let freq := cands.filter fun w => decide (t + 1 ≤ countVal procs initFrom w)
  ⟨allProp, freq⟩

/-- Subround 0 `(t + 1)`-witnessed `ViewLock` pairs for view `v`. -/
@[expose] def computeCertPairs {P V : Type*} [DecidableEq P] [DecidableEq V]
    (procs : List P) (t v : ℕ) (m : P → Option (ByzViewMsg V)) : List (ViewLock V) :=
  let cands := (procs.dedup.flatMap fun j => extractRawVotes (m j)).dedup
  cands.filter fun lk => decide (t + 1 ≤ rawVoteCount procs v m lk)

/-- Extracts `(proper, certPairs)` from a Subround-1 `.certStatus` message. -/
@[expose] def extractCertStatus {V : Type*} :
    Option (ByzViewMsg V) → Option (ProperReport V × List (ViewLock V))
  | some (.certStatus rep cp) => some (rep, cp)
  | _ => none

/-- Count of distinct senders in `procs.dedup` whose `.certStatus` carries `lk` (`lk.view < v`). -/
@[expose] def certSupportCount {P V : Type*} [DecidableEq P] [DecidableEq V]
    (procs : List P) (v : ℕ) (m : P → Option (ByzViewMsg V)) (lk : ViewLock V) : ℕ :=
  if lk.view < v then
    (procs.dedup.filter fun j =>
      match extractCertStatus (m j) with
      | some (_, cp) => decide (lk ∈ cp)
      | none => false).length
  else 0

/-- Number of `ProperReport` entries in `snaps` vouching for `w`. -/
@[expose] def properSupportCount {V : Type*} [DecidableEq V]
    (snaps : List (ProperReport V)) (w : V) : ℕ :=
  (snaps.filter fun rep => rep.allProper || decide (w ∈ rep.freqVals)).length

/-- Length of a filtered `filterMap` of `Prod.fst` over `(ProperReport, certPairs)` pairs. -/
theorem filterMap_fst_filter_length {P V : Type*}
    (l : List P) (f : P → Option (ProperReport V × List (ViewLock V)))
    (pred : ProperReport V → Bool) :
    ((l.filterMap fun j => (f j).map Prod.fst).filter pred).length =
      (l.filter fun j => match f j with | some (rep, _) => pred rep | none => false).length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rcases hfa : f a with _ | ⟨rep, _⟩
    · simp [hfa, ih]
    · cases hp : pred rep <;> simp [hfa, hp, ih]

/-- Whether `prop : Proposal V` is acceptable to a voter holding state `st`. -/
@[expose] def acceptsProposal {V : Type*} [DecidableEq V]
    (t : ℕ) (st : ByzViewState V) (prop : Proposal V) : Bool :=
  match prop.certView with
  | none =>
    st.locked.isNone && decide (t + 1 ≤ properSupportCount st.properSnapshot prop.val)
  | some u =>
    decide (⟨u, prop.val⟩ ∈ st.voterCerts) &&
      match st.locked with
      | none => true
      | some lk => decide (prop.val = lk.val ∨ lk.view ≤ u)

/-- Outgoing message of `byzQuorumProtocol` in round `r` (`v = r / 6`, subround `r % 6`). -/
@[expose] def byzSend {P V : Type*} [DecidableEq P]
    (leader : ℕ → P) (r : ℕ) (i : P) (st : ByzViewState V) : ByzViewMsg V :=
  let v := r / 6
  match r % 6 with
  | 0 => .rawStatus st.input st.votedViews
  | 1 => .certStatus st.properReport st.certPairs
  | 2 =>
    if i = leader v then
      match st.leaderProposal with
      | some prop => .propose v prop
      | none => .idle
    else .idle
  | 3 =>
    match st.myEcho with
    | some val => .echo v val
    | none => .idle
  | 4 =>
    match st.myVote with
    | some val => .vote v val
    | none => .idle
  | _ =>
    match st.myCommit with
    | some val => .commit v val
    | none => .idle

/-- Extracts a view-`v` `.echo` payload. -/
@[expose] def extractEcho {V : Type*} (v : ℕ) : Option (ByzViewMsg V) → Option V
  | some (.echo v' val) => if v' = v then some val else none
  | _ => none

/-- Extracts a view-`v` `.vote` payload. -/
@[expose] def extractVote {V : Type*} (v : ℕ) : Option (ByzViewMsg V) → Option V
  | some (.vote v' val) => if v' = v then some val else none
  | _ => none

/-- Extracts a view-`v` `.commit` payload. -/
@[expose] def extractCommit {V : Type*} (v : ℕ) : Option (ByzViewMsg V) → Option V
  | some (.commit v' val) => if v' = v then some val else none
  | _ => none

/-- Local state transition of `byzQuorumProtocol` at the end of round `r`. -/
@[expose] def byzUpdate {P V : Type*} [DecidableEq P] [DecidableEq V]
    (procs : List P) (leader : ℕ → P) (t r : ℕ) (st : ByzViewState V)
    (m : P → Option (ByzViewMsg V)) : ByzViewState V :=
  let n := procs.dedup.length
  let q := n - t
  let v := r / 6
  match r % 6 with
  | 0 =>
    { st with
      properReport := computeProperReport procs t m
      certPairs := computeCertPairs procs t v m }
  | 1 =>
    let snaps := procs.dedup.filterMap fun j => (extractCertStatus (m j)).map Prod.fst
    let allCands := (procs.dedup.flatMap fun j =>
      ((extractCertStatus (m j)).map Prod.snd).getD []).dedup
    let vCerts := allCands.filter fun lk => decide (t + 1 ≤ certSupportCount procs v m lk)
    let lCerts := allCands.filter fun lk => decide (q ≤ certSupportCount procs v m lk)
    let lProp : Option (Proposal V) :=
      match pickMaxLock lCerts with
      | some best => some ⟨best.val, some best.view⟩
      | none =>
        let valCands := (st.input :: snaps.flatMap ProperReport.freqVals).dedup
        (valCands.find? fun w => decide (q ≤ properSupportCount snaps w)).map fun w => ⟨w, none⟩
    { st with
      properSnapshot := snaps
      voterCerts := vCerts
      leaderProposal := lProp }
  | 2 =>
    let echoVal : Option V :=
      match m (leader v) with
      | some (.propose v' prop) =>
        if v' = v ∧ acceptsProposal t st prop then some prop.val else none
      | _ => none
    { st with myEcho := echoVal }
  | 3 =>
    match findQuorumVal procs q (fun j => extractEcho v (m j)) with
    | some val =>
      let lk : ViewLock V := ⟨v, val⟩
      { st with
        myVote := some val
        votedViews := if lk ∈ st.votedViews then st.votedViews else lk :: st.votedViews }
    | none => { st with myVote := none }
  | 4 =>
    match findQuorumVal procs q (fun j => extractVote v (m j)) with
    | some val =>
      { st with
        locked := some ⟨v, val⟩
        myCommit := some val }
    | none => { st with myCommit := none }
  | _ =>
    match findQuorumVal procs q (fun j => extractCommit v (m j)) with
    | some val => { st with decided := st.decided.or (some val) }
    | none => st

/-- Original six-subround rotating-coordinator unauthenticated Byzantine quorum-locking
consensus protocol (`3 * t < Fintype.card P`) for the basic round model of
[Dwork, Lynch and Stockmeyer, §3.1][DworkLynchStockmeyer1988] (replacing Algorithm 3's alternating
trying/lock-release phases, monotone `PROPER`-set piggybacking, and continuous Srikanth–Toueg
broadcast in [§3.2.3][DworkLynchStockmeyer1988] with a two-round `t + 1` / `n - t` status and
input-properness relay plus echo, vote/lock, and commit quorums). `procs` enumerates `P`
(`∀ p : P, p ∈ procs`) so quorum thresholds and candidate selection are computable without
`[Fintype V]` or `Classical.choice`. -/
@[expose] def byzQuorumProtocol (P V : Type*) [DecidableEq P] [DecidableEq V]
    (procs : List P) (leader : ℕ → P) (t : ℕ) :
    PartialSyncProtocol P V (ByzViewState V) (ByzViewMsg V) where
  init _ v := byzInit v
  send r i st _ := byzSend leader r i st
  update r _ st m := byzUpdate procs leader t r st m
  output _ st := st.decided

/-- Incoming message function for recipient `i` in round `r` of a `byzQuorumProtocol` run. -/
@[expose] def byzIncoming {P V : Type*} [DecidableEq P] [DecidableEq V]
    (procs : List P) (leader : ℕ → P) (t : ℕ)
    (F : Finset P) (deliver : ℕ → P → P → Bool) (adv : ℕ → P → P → Option (ByzViewMsg V))
    (x : P → V) (r : ℕ) (i : P) (j : P) : Option (ByzViewMsg V) :=
  if j ∈ F then adv r j i
  else if deliver r j i then
    some (byzSend leader r j
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r j))
  else none

/-- One-step unfolding equation for `byzQuorumProtocol`'s `byzantineState`. -/
theorem byzQuorum_state_succ {P V : Type*} [DecidableEq P] [DecidableEq V]
    {procs : List P} (leader : ℕ → P) {t : ℕ}
    (F : Finset P) (deliver : ℕ → P → P → Bool)
    (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V) (r : ℕ) (i : P) :
    (byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x (r + 1) i =
      byzUpdate procs leader t r
        ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r i)
        (byzIncoming procs leader t F deliver adv x r i) := rfl

end Cslib.Distributed.PartialSynchrony
