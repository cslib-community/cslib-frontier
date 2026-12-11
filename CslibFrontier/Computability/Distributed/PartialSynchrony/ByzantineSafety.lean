/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.PartialSynchrony.ByzantineProtocol
import CslibFrontier.Tactic.FinsetCard

/-!
# Unconditional Pre-GST Safety of `byzQuorumProtocol` (`3 * t < |P|`)

Unconditional safety proofs (holding for every delivery schedule `deliver`, even without `GST`)
for the six-subround unauthenticated Byzantine quorum-locking protocol defined in
`CslibFrontier.Computability.Distributed.PartialSynchrony.ByzantineProtocol`.

## Main results

* `Cslib.Distributed.PartialSynchrony.voterCerts_sound`: unforgeability of unauthenticated view
  certificates (`|F| ≤ t`).
* `Cslib.Distributed.PartialSynchrony.byzState_locked_witness`: every lock is backed by at least
  `n - 2 * t` correct Stage-2 voters.
* `Cslib.Distributed.PartialSynchrony.byzQuorum_lock_preservation`: once `val₀` is decided in view
  `v₀`, at least `n - 2 * t` correct processes hold locks on `val₀` at views `≥ v₀` across all
  higher views and no correct process ever Stage-2 votes for `val ≠ val₀`.
* `Cslib.Distributed.PartialSynchrony.byzQuorum_irrevocable`, `byzQuorum_agreement`,
  `byzQuorum_validity`: unconditional pre-GST irrevocability, global agreement, and strong
  correct-input validity.

## References

* [C. Dwork, N. Lynch, L. Stockmeyer, *Consensus in the presence of partial
  synchrony*][DworkLynchStockmeyer1988]
-/

public section

namespace Cslib.Distributed.PartialSynchrony

open Finset

/-! ### Unconditional pre-GST safety of `byzQuorumProtocol` -/

section ByzSafety

variable {P V : Type*} [DecidableEq P] [DecidableEq V]
variable {procs : List P} (leader : ℕ → P) {t : ℕ}

/-- `input` is invariant across all rounds of `byzQuorumProtocol`. -/
theorem byzState_input_eq (F : Finset P) (deliver : ℕ → P → P → Bool)
    (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V) :
    ∀ r i, ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r i).input = x i
  | 0, _ => rfl
  | r + 1, i => by
    rw [byzQuorum_state_succ]
    simp only [byzUpdate]
    split <;> (try split) <;> exact byzState_input_eq F deliver adv x r i

private theorem byzState_decided_unchanged_of_ne_five (F : Finset P)
    (deliver : ℕ → P → P → Bool) (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V)
    (r : ℕ) (h : r % 6 ≠ 5) (i : P) :
    ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x (r + 1) i).decided =
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r i).decided := by
  rw [byzQuorum_state_succ]
  rcases (by omega : r % 6 = 0 ∨ r % 6 = 1 ∨ r % 6 = 2 ∨ r % 6 = 3 ∨ r % 6 = 4) with
    h | h | h | h | h <;> simp only [byzUpdate, h] <;> split <;> rfl

/-- Decisions of `byzQuorumProtocol` are write-once across all rounds. -/
theorem byzQuorum_irrevocable (F : Finset P) (deliver : ℕ → P → P → Bool)
    (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (i : P) (val : V)
    (hdec : (byzQuorumProtocol P V procs leader t).byzantineDecision F deliver adv x r₁ i =
      some val) :
    (byzQuorumProtocol P V procs leader t).byzantineDecision F deliver adv x r₂ i = some val := by
  induction hr with
  | refl => exact hdec
  | @step m _ ih =>
    by_cases hm5 : m % 6 = 5
    · rw [PartialSyncProtocol.byzantineDecision, byzQuorum_state_succ]
      simp only [byzUpdate, hm5]
      split
      · next w _ => exact congrArg (Option.or · (some w)) ih
      · exact ih
    · exact (byzState_decided_unchanged_of_ne_five leader F deliver adv x m hm5 i).trans ih

private theorem byzState_votedViews_unchanged_of_ne_three (F : Finset P)
    (deliver : ℕ → P → P → Bool) (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V)
    (r : ℕ) (h : r % 6 ≠ 3) (i : P) :
    ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x (r + 1) i).votedViews =
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r i).votedViews := by
  rw [byzQuorum_state_succ]
  simp only [byzUpdate]
  split <;> (try split) <;> first | rfl | omega

/-- `votedViews` is monotone (append-only) across rounds of `byzQuorumProtocol`. -/
private theorem byzState_votedViews_mono (F : Finset P) (deliver : ℕ → P → P → Bool)
    (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (i : P) {lk : ViewLock V}
    (hlk : lk ∈
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r₁ i).votedViews) :
    lk ∈
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r₂ i).votedViews := by
  induction hr with
  | refl => exact hlk
  | @step m _ ih =>
    by_cases h3 : m % 6 = 3
    · rw [byzQuorum_state_succ]
      simp only [byzUpdate, h3]
      split <;> (try split_ifs) <;> simp [ih]
    · rwa [byzState_votedViews_unchanged_of_ne_three leader F deliver adv x m h3]

/-- `locked` is unchanged outside Subround 4 (`r % 6 ≠ 4`). -/
theorem byzState_locked_unchanged_of_ne_four (F : Finset P)
    (deliver : ℕ → P → P → Bool) (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V)
    (r : ℕ) (h : r % 6 ≠ 4) (i : P) :
    ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x (r + 1) i).locked =
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r i).locked := by
  rw [byzQuorum_state_succ]
  simp only [byzUpdate]
  split <;> (try split) <;> first | rfl | omega

/-- `locked` is unchanged during Subrounds 0–3 of each view. -/
private theorem byzState_locked_eq_view_start (F : Finset P) (deliver : ℕ → P → P → Bool)
    (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V) {v k : ℕ} (hk : k ≤ 4) (i : P) :
    ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x (6 * v + k) i).locked =
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x (6 * v) i).locked := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih (by omega)]
    exact byzState_locked_unchanged_of_ne_four leader F deliver adv x (6 * v + k) (by omega) i

/-- Every entry `lk ∈ st.votedViews` at round `r` was added in Subround 3 (`6 * lk.view + 3 < r`)
from a quorum of `n - t` `.echo lk.view lk.val` messages. -/
private theorem votedViews_origin [Fintype P] {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) :
    ∀ r i {lk : ViewLock V},
      lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r i).votedViews →
      6 * lk.view + 3 < r ∧
        Fintype.card P - t ≤
          (Finset.univ.filter fun j =>
            extractEcho lk.view
              (byzIncoming procs leader t F deliver adv x (6 * lk.view + 3) i j) =
                some lk.val).card
  | 0, _, _, hlk => by
    simp only [PartialSyncProtocol.byzantineState, byzQuorumProtocol, byzInit,
      List.not_mem_nil] at hlk
  | r + 1, i, lk, hlk => by
    by_cases hr3 : r % 6 = 3
    · rw [byzQuorum_state_succ] at hlk
      simp only [byzUpdate, hr3] at hlk
      split at hlk
      · next val hfq =>
        split_ifs at hlk
        · exact (votedViews_origin hprocs hn r i hlk).imp_left Nat.lt_succ_of_lt
        · rcases List.mem_cons.1 hlk with rfl | hold
          · refine ⟨by dsimp only; omega, ?_⟩
            simpa only [show 6 * (r / 6) + 3 = r by omega] using
              (findQuorumVal_eq_some_iff hprocs (by omega) _ _).1
                (dedup_length_eq_card hprocs ▸ hfq)
          · exact (votedViews_origin hprocs hn r i hold).imp_left Nat.lt_succ_of_lt
      · exact (votedViews_origin hprocs hn r i hlk).imp_left Nat.lt_succ_of_lt
    · rw [byzState_votedViews_unchanged_of_ne_three leader F deliver adv x r hr3 i] at hlk
      exact (votedViews_origin hprocs hn r i hlk).imp_left Nat.lt_succ_of_lt

private theorem byzIncoming_honest_deliver {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    {r : ℕ} {i h : P} (hhF : h ∉ F) {g : Option (ByzViewMsg V) → Option V}
    (hnone : g none = none) {w : V}
    (hg : g (byzIncoming procs leader t F deliver adv x r i h) = some w) :
    g (some (byzSend leader r h
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r h))) = some w := by
  simp only [byzIncoming, hhF, ↓reduceIte] at hg
  split_ifs at hg
  · exact hg
  · simp only [hnone, reduceCtorEq] at hg

/-- A view-`v` echo received from a correct sender `h` is `h`'s `myEcho`. -/
private theorem honest_echo_eq {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V} {v : ℕ} {i h : P} {w : V}
    (hhF : h ∉ F)
    (hw : extractEcho v (byzIncoming procs leader t F deliver adv x (6 * v + 3) i h) = some w) :
    ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x (6 * v + 3) h).myEcho =
      some w := by
  have hw := byzIncoming_honest_deliver leader hhF rfl hw
  simp only [byzSend, show (6 * v + 3) % 6 = 3 by omega, show (6 * v + 3) / 6 = v by omega] at hw
  split at hw <;> simp_all [extractEcho]

/-- At most one value can ever appear in `votedViews` at a given view `u` across all processes
(even across distinct processes and arbitrary rounds). -/
private theorem votedViews_unique_in_view [Fintype P] {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    {r₁ r₂ : ℕ} {i₁ i₂ : P} {u : ℕ} {v₁ v₂ : V}
    (h₁ : ⟨u, v₁⟩ ∈
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r₁ i₁).votedViews)
    (h₂ : ⟨u, v₂⟩ ∈
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r₂ i₂).votedViews) :
    v₁ = v₂ :=
  prevoteQuorum_unique hn hF (fun _ hhF _ hw => honest_echo_eq leader hhF hw)
    (fun _ hhF _ hw => honest_echo_eq leader hhF hw)
    (votedViews_origin leader hprocs hn r₁ i₁ h₁).2 (votedViews_origin leader hprocs hn r₂ i₂ h₂).2

omit [DecidableEq P] in
/-- A duplicate-free list of more than `t ≥ F.card` processes contains a correct one. -/
private theorem exists_mem_notMem_of_lt_length {F : Finset P} (hF : F.card ≤ t) {l : List P}
    (hl : l.Nodup) (h : t < l.length) : ∃ j ∈ l, j ∉ F := by
  classical
  rw [← List.toFinset_card_of_nodup hl] at h
  obtain ⟨j, hj, hjF⟩ := Finset.exists_mem_notMem_of_card_lt_card (hF.trans_lt h)
  exact ⟨j, List.mem_toFinset.1 hj, hjF⟩

/-- Soundness of Subround-0 `certPairs`: if `lk ∈ certPairs` after Subround 0 of view `v`,
then `lk.view < v` and some correct process `h ∉ F` already held `lk ∈ votedViews` at `6 * v`. -/
private theorem certPairs_sound {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hF : F.card ≤ t) (v : ℕ) (i : P) {lk : ViewLock V}
    (hlk : lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (6 * v + 1) i).certPairs) :
    lk.view < v ∧ ∃ h ∉ F, lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (6 * v) h).votedViews := by
  have hd0 : 6 * v / 6 = v := by omega
  rw [byzQuorum_state_succ] at hlk
  simp only [byzUpdate, Nat.mul_mod_right, hd0, computeCertPairs, List.mem_filter,
    decide_eq_true_eq, rawVoteCount] at hlk
  obtain ⟨-, hcnt⟩ := hlk
  split_ifs at hcnt with hlt
  · obtain ⟨h, hh, hhF⟩ :=
      exists_mem_notMem_of_lt_length hF ((List.nodup_dedup procs).filter _) hcnt
    simp only [List.mem_filter, byzIncoming, hhF, ↓reduceIte, decide_eq_true_eq] at hh
    split_ifs at hh <;>
      simp only [byzSend, Nat.mul_mod_right, extractRawVotes, List.not_mem_nil, and_false] at hh
    exact ⟨hlt, h, hhF, hh.2⟩
  · omega

/-- **Unforgeability of unauthenticated view certificates (`voterCerts_sound`):** if `lk` is in
`voterCerts` at the end of Subround 1 of view `v` (`6 * v + 2`), then `lk.view < v` and some
correct process `h ∉ F` held `lk ∈ votedViews` at round `6 * v`. -/
theorem voterCerts_sound {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hF : F.card ≤ t) (v : ℕ) (i : P) {lk : ViewLock V}
    (hlk : lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (6 * v + 2) i).voterCerts) :
    lk.view < v ∧ ∃ h ∉ F, lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (6 * v) h).votedViews := by
  have hm1 : (6 * v + 1) % 6 = 1 := by omega
  rw [show 6 * v + 2 = (6 * v + 1) + 1 by omega, byzQuorum_state_succ] at hlk
  simp only [byzUpdate, hm1, show (6 * v + 1) / 6 = v by omega, List.mem_filter,
    decide_eq_true_eq, certSupportCount] at hlk
  obtain ⟨-, hcnt⟩ := hlk
  split_ifs at hcnt with hlt
  · obtain ⟨r, hr, hrF⟩ :=
      exists_mem_notMem_of_lt_length hF ((List.nodup_dedup procs).filter _) hcnt
    simp only [List.mem_filter, byzIncoming, hrF, ↓reduceIte] at hr
    split_ifs at hr <;> simp only [byzSend, hm1, extractCertStatus, decide_eq_true_eq,
      Bool.false_eq_true, and_false] at hr
    exact certPairs_sound leader hF v r hr.2
  · omega

/-- Every lock `locked = some lk` held at round `r` satisfies `6 * lk.view + 4 < r` and is backed
by at least `n - 2 * t` correct processes `h ∉ F` holding `lk ∈ votedViews` at round `r`. -/
theorem byzState_locked_witness [Fintype P] {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t) :
    ∀ r i {lk : ViewLock V},
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r i).locked =
        some lk →
      6 * lk.view + 4 < r ∧
        Fintype.card P - 2 * t ≤
          ((Finset.univ \ F).filter fun h =>
            lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
              F deliver adv x r h).votedViews).card
  | 0, _, _, hlk => by
    simp only [PartialSyncProtocol.byzantineState, byzQuorumProtocol, byzInit, reduceCtorEq] at hlk
  | r + 1, i, lk, hlk => by
    -- Correct witnesses persist from round `r` to `r + 1`.
    have hmono (lk : ViewLock V) := Finset.card_le_card
      (Finset.monotone_filter_right (Finset.univ \ F) fun h _ hm =>
        byzState_votedViews_mono (procs := procs) leader (t := t) F deliver adv x
          (Nat.le_add_right r 1) h (lk := lk) hm)
    by_cases hkeep :
        ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r i).locked = some lk
    · obtain ⟨hlt, hcard⟩ := byzState_locked_witness hprocs hn hF r i hkeep
      exact ⟨by omega, hcard.trans (hmono lk)⟩
    have hr4 : r % 6 = 4 := by_contra fun hr4 =>
      hkeep (by rwa [byzState_locked_unchanged_of_ne_four leader F deliver adv x r hr4 i] at hlk)
    rw [byzQuorum_state_succ] at hlk
    simp only [byzUpdate, hr4] at hlk
    split at hlk
    · next val hfq =>
      cases hlk
      -- Each correct sender of a view-`r / 6` vote for `val` recorded `⟨r / 6, val⟩` in Subround 3.
      have hsub : (Finset.univ.filter fun j =>
          extractVote (r / 6) (byzIncoming procs leader t F deliver adv x r i j) = some val) \ F ⊆
          (Finset.univ \ F).filter fun h => (⟨r / 6, val⟩ : ViewLock V) ∈
            ((byzQuorumProtocol P V procs leader t).byzantineState
              F deliver adv x r h).votedViews := by
        intro h hh
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        refine ⟨hh.2, ?_⟩
        have hv := byzIncoming_honest_deliver leader hh.2 rfl hh.1
        simp only [byzSend, hr4] at hv
        split at hv
        · next w hmv =>
          simp only [extractVote, ↓reduceIte, Option.some.injEq] at hv
          subst hv
          obtain ⟨v, rfl⟩ : ∃ v, r = 6 * v + 3 + 1 := ⟨r / 6, by omega⟩
          rw [byzQuorum_state_succ] at hmv ⊢
          simp only [byzUpdate, show (6 * v + 3) % 6 = 3 by omega,
            show (6 * v + 3) / 6 = v by omega, show (6 * v + 3 + 1) / 6 = v by omega] at hmv ⊢
          split at hmv
          · cases hmv
            split_ifs with hm
            exacts [hm, List.mem_cons_self]
          · cases hmv
        · simp [extractVote] at hv
      have := (findQuorumVal_eq_some_iff hprocs (by omega) _ _).1
        (dedup_length_eq_card hprocs ▸ hfq)
      have := (Finset.card_le_card hsub).trans (hmono _)
      exact ⟨by dsimp only; omega, by finset_card⟩
    · exact absurd hlk hkeep

/-- A lock held by any process is backed by a correct process's Stage-2 vote. -/
private theorem byzState_locked_voter [Fintype P] {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t) {r : ℕ} {i : P}
    {lk : ViewLock V}
    (hlk : ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r i).locked =
      some lk) :
    ∃ h ∉ F, lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x r h).votedViews := by
  obtain ⟨_, hwit⟩ := byzState_locked_witness leader hprocs hn hF r i hlk
  obtain ⟨h, hh⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by omega) hwit)
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hh
  exact ⟨h, hh⟩

/-- Every first decision `some val₀` at step `r → r + 1` occurs in Subround 5 (`r % 6 = 5`) of view
`v₀ = r / 6` and yields a set of at least `n - 2 * t` correct processes holding
`locked = some ⟨v₀, val₀⟩` at round `r + 1`. -/
private theorem decision_step_locks [Fintype P] {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    {r : ℕ} {i : P} {val₀ : V}
    (hnone : ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x r i).decided = none)
    (hsome : ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (r + 1) i).decided = some val₀) :
    r % 6 = 5 ∧
      Fintype.card P - 2 * t ≤
        ((Finset.univ \ F).filter fun q =>
          ((byzQuorumProtocol P V procs leader t).byzantineState
            F deliver adv x (r + 1) q).locked = some ⟨r / 6, val₀⟩).card := by
  have hr5 : r % 6 = 5 := by_contra fun hne => by
    simp [byzState_decided_unchanged_of_ne_five leader F deliver adv x r hne i, hnone] at hsome
  refine ⟨hr5, ?_⟩
  rw [byzQuorum_state_succ] at hsome
  simp only [byzUpdate, hr5] at hsome
  split at hsome
  · next w hfq =>
    simp only [hnone, Option.none_or, Option.some.injEq] at hsome
    subst hsome
    -- Every correct sender of a view-`r / 6` commit for `w` locked `⟨r / 6, w⟩` in Subround 4.
    have hsub : (Finset.univ.filter fun j =>
        extractCommit (r / 6) (byzIncoming procs leader t F deliver adv x r i j) = some w) \ F ⊆
        (Finset.univ \ F).filter fun q =>
          ((byzQuorumProtocol P V procs leader t).byzantineState
            F deliver adv x (r + 1) q).locked = some ⟨r / 6, w⟩ := by
      intro q hq
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨hq.2, ?_⟩
      rw [byzState_locked_unchanged_of_ne_four leader F deliver adv x r (by omega) q]
      have hc := byzIncoming_honest_deliver leader hq.2 rfl hq.1
      simp only [byzSend, hr5] at hc
      split at hc
      · next u hmc =>
        simp only [extractCommit, ↓reduceIte, Option.some.injEq] at hc
        subst hc
        obtain ⟨v, rfl⟩ : ∃ v, r = 6 * v + 4 + 1 := ⟨r / 6, by omega⟩
        rw [byzQuorum_state_succ] at hmc ⊢
        simp only [byzUpdate, show (6 * v + 4) % 6 = 4 by omega,
          show (6 * v + 4) / 6 = v by omega, show (6 * v + 4 + 1) / 6 = v by omega] at hmc ⊢
        split at hmc
        · cases hmc
          rfl
        · cases hmc
      · simp [extractCommit] at hc
    have := (findQuorumVal_eq_some_iff hprocs (by omega) _ _).1
      (dedup_length_eq_card hprocs ▸ hfq)
    have := Finset.card_le_card hsub
    finset_card
  · simp only [hnone, reduceCtorEq] at hsome

/-- Any `.echo v val` received from a correct sender `h ∉ F` in Subround 3 (`6 * v + 3`) came from a
proposal `prop` with `prop.val = val` accepted by `h` at round `6 * v + 2`. -/
private theorem honest_echo_accepted {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    {v : ℕ} {p h : P} {val : V} (hhF : h ∉ F)
    (hecho : extractEcho v (byzIncoming procs leader t F deliver adv x (6 * v + 3) p h) =
      some val) :
    ∃ prop : Proposal V, prop.val = val ∧
      acceptsProposal t ((byzQuorumProtocol P V procs leader t).byzantineState
        F deliver adv x (6 * v + 2) h) prop = true := by
  have hme := honest_echo_eq leader hhF hecho
  rw [show 6 * v + 3 = (6 * v + 2) + 1 from rfl, byzQuorum_state_succ] at hme
  simp only [byzUpdate, show (6 * v + 2) % 6 = 2 by omega,
    show (6 * v + 2) / 6 = v by omega] at hme
  split at hme
  · split_ifs at hme with hacc
    cases hme
    exact ⟨_, rfl, hacc.2⟩
  · simp only [reduceCtorEq] at hme

/-- **Cross-view lock preservation (`byzQuorum_lock_preservation`):** suppose
`3 * t < Fintype.card P`, `F.card ≤ t`, and a set `L₀ ⊆ Finset.univ \ F` of at least `n - 2 * t`
correct processes holds `locked = some ⟨v₀, val₀⟩` at the end of view `v₀` (`6 * (v₀ + 1)`). Then
across all views `v ≥ v₀` and all rounds `r`:
1. Every Stage-2 vote `⟨v, val⟩ ∈ votedViews` with `v₀ ≤ v` has `val = val₀`.
2. At the end of every view `v ≥ v₀` (`6 * (v + 1)`), every `q ∈ L₀` holds `locked = some lk` with
   `v₀ ≤ lk.view` and `lk.val = val₀`. -/
theorem byzQuorum_lock_preservation [Fintype P] {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    {v₀ : ℕ} {val₀ : V} {L₀ : Finset P}
    (hL₀_sub : L₀ ⊆ Finset.univ \ F) (hL₀_card : Fintype.card P - 2 * t ≤ L₀.card)
    (hL₀_lock : ∀ q ∈ L₀, ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (6 * (v₀ + 1)) q).locked = some ⟨v₀, val₀⟩) :
    ∀ d : ℕ,
      (∀ r p val, ⟨v₀ + d, val⟩ ∈
        ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r p).votedViews →
        val = val₀) ∧
      (∀ q ∈ L₀, ∃ u_q, v₀ ≤ u_q ∧
        ((byzQuorumProtocol P V procs leader t).byzantineState
          F deliver adv x (6 * (v₀ + d + 1)) q).locked = some ⟨u_q, val₀⟩) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hv_vote : ∀ r p val, ⟨v₀ + d, val⟩ ∈
        ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r p).votedViews →
        val = val₀ := by
      intro r p val hmem
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · obtain ⟨q₀, hq₀⟩ := Finset.card_pos.1 (by omega : 0 < L₀.card)
        obtain ⟨h₀, -, hh₀⟩ := byzState_locked_voter leader hprocs hn hF (hL₀_lock q₀ hq₀)
        exact votedViews_unique_in_view leader hprocs hn hF hmem hh₀
      by_contra hne_val
      obtain ⟨_, hq_echo⟩ := votedViews_origin leader hprocs hn r p hmem
      dsimp only at hq_echo
      set v := v₀ + d
      -- Some correct process `qStar ∈ L₀` echoed `val`, so it accepted a proposal for `val`.
      obtain ⟨qStar, hqInter⟩ : ((Finset.univ.filter fun j =>
          extractEcho v (byzIncoming procs leader t F deliver adv x (6 * v + 3) p j) = some val) ∩
          L₀).Nonempty := by finset_card
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hqInter
      rcases hqInter with ⟨hqE, hqL₀⟩
      have hqF : qStar ∉ F := (Finset.mem_sdiff.1 (hL₀_sub hqL₀)).2
      obtain ⟨u_q, hu_ge, hqlk0⟩ := (ih (d - 1) (by omega)).2 qStar hqL₀
      rw [show v₀ + (d - 1) + 1 = v by omega] at hqlk0
      have hqlk2 := (byzState_locked_eq_view_start leader F deliver adv x (k := 2) (by omega)
        qStar).trans hqlk0
      obtain ⟨prop, rfl, hacc⟩ := honest_echo_accepted leader hqF hqE
      simp only [acceptsProposal, hqlk2] at hacc
      cases hcv : prop.certView with
      | none => simp only [hcv, Option.isNone_some, Bool.false_and, Bool.false_eq_true] at hacc
      | some u_cert =>
        simp only [hcv, Bool.and_eq_true, decide_eq_true_eq] at hacc
        have hu_le : u_q ≤ u_cert := hacc.2.resolve_left hne_val
        -- The certificate is backed by a correct vote from an earlier view `u_cert ≥ v₀`.
        obtain ⟨hu_lt, h', -, hh'mem⟩ := voterCerts_sound leader hF v qStar hacc.1
        have hu_lt' : u_cert < v₀ + d := hu_lt
        refine hne_val ((ih (u_cert - v₀) (by omega)).1 (6 * v) h' prop.val ?_)
        rwa [show v₀ + (u_cert - v₀) = u_cert by omega]
    refine ⟨hv_vote, fun q hq => ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exact ⟨v₀, le_rfl, hL₀_lock q hq⟩
    set v := v₀ + d
    obtain ⟨u_prev, hu_prev, hlk_prev⟩ := (ih (d - 1) (by omega)).2 q hq
    rw [show v₀ + (d - 1) + 1 = v by omega] at hlk_prev
    have hlk4 := (byzState_locked_eq_view_start leader F deliver adv x (k := 4) (by omega)
      q).trans hlk_prev
    have hm4 : (6 * v + 4) % 6 = 4 := by omega
    have hd4 : (6 * v + 4) / 6 = v := by omega
    rw [show 6 * (v + 1) = 6 * v + 4 + 1 + 1 by omega,
      byzState_locked_unchanged_of_ne_four leader F deliver adv x _ (by omega)]
    cases hfq4 : findQuorumVal procs (procs.dedup.length - t)
        (fun j => extractVote v (byzIncoming procs leader t F deliver adv x (6 * v + 4) q j)) with
    | none =>
      rw [byzQuorum_state_succ]
      simp only [byzUpdate, hm4, hd4, hfq4]
      exact ⟨u_prev, hu_prev, hlk4⟩
    | some w =>
      -- A fresh view-`v` lock is backed by correct Stage-2 votes, which must carry `val₀`.
      have hw_lk : ((byzQuorumProtocol P V procs leader t).byzantineState
          F deliver adv x (6 * v + 4 + 1) q).locked = some ⟨v, w⟩ := by
        rw [byzQuorum_state_succ]
        simp only [byzUpdate, hm4, hd4, hfq4]
      obtain ⟨h, -, hh⟩ := byzState_locked_voter leader hprocs hn hF hw_lk
      exact ⟨v, by omega, by rw [hw_lk, hv_vote _ h w hh]⟩

/-- **Unconditional pre-GST global agreement (`byzQuorum_agreement`):** for `3 * t < Fintype.card P`
and `F.card ≤ t`, no two processes ever decide distinct values in `byzQuorumProtocol` (even under
arbitrary pre-GST message loss and without `GST` ever holding). -/
theorem byzQuorum_agreement [Fintype P] {F : Finset P} (hprocs : ∀ p : P, p ∈ procs)
    (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    (deliver : ℕ → P → P → Bool) (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V)
    {r₁ r₂ : ℕ} {i j : P} {v₁ v₂ : V}
    (h₁ : (byzQuorumProtocol P V procs leader t).byzantineDecision F deliver adv x r₁ i = some v₁)
    (h₂ : (byzQuorumProtocol P V procs leader t).byzantineDecision F deliver adv x r₂ j = some v₂) :
    v₁ = v₂ := by
  have hfirst (r : ℕ) (p : P) {v : V}
      (h : (byzQuorumProtocol P V procs leader t).byzantineDecision F deliver adv x r p = some v) :=
    exists_first_some
      (f := fun k => ((byzQuorumProtocol P V procs leader t).byzantineState
        F deliver adv x k p).decided)
      rfl (fun m w hm => byzQuorum_irrevocable leader F deliver adv x m.le_succ p w hm) h
  obtain ⟨m₁, -, hm₁n, hm₁s⟩ := hfirst r₁ i h₁
  obtain ⟨m₂, -, hm₂n, hm₂s⟩ := hfirst r₂ j h₂
  obtain ⟨hr₁5, hL₁⟩ := decision_step_locks leader hprocs hn hF hm₁n hm₁s
  obtain ⟨hr₂5, hL₂⟩ := decision_step_locks leader hprocs hn hF hm₂n hm₂s
  rw [show m₁ + 1 = 6 * (m₁ / 6 + 1) by omega] at hL₁
  rw [show m₂ + 1 = 6 * (m₂ / 6 + 1) by omega] at hL₂
  obtain ⟨q₁, hq₁⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by omega) hL₁)
  obtain ⟨q₂, hq₂⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by omega) hL₂)
  obtain ⟨h₁', -, hh₁'⟩ := byzState_locked_voter leader hprocs hn hF (Finset.mem_filter.1 hq₁).2
  obtain ⟨h₂', -, hh₂'⟩ := byzState_locked_voter leader hprocs hn hF (Finset.mem_filter.1 hq₂).2
  rcases le_total (m₁ / 6) (m₂ / 6) with hle | hle
  · exact ((byzQuorum_lock_preservation leader hprocs hn hF (Finset.filter_subset _ _) hL₁
      (fun q hq => (Finset.mem_filter.1 hq).2) (m₂ / 6 - m₁ / 6)).1 (6 * (m₂ / 6 + 1)) h₂' v₂
      (by rwa [Nat.add_sub_of_le hle])).symm
  · exact (byzQuorum_lock_preservation leader hprocs hn hF (Finset.filter_subset _ _) hL₂
      (fun q hq => (Finset.mem_filter.1 hq).2) (m₁ / 6 - m₂ / 6)).1 (6 * (m₁ / 6 + 1)) h₁' v₁
      (by rwa [Nat.add_sub_of_le hle])

/-- When all correct processes start with `val₀` (`∀ h ∉ F, x h = val₀`) and `F.card ≤ t`, every
process's Subround-0 `properReport` has `allProper = false` and `freqVals ⊆ {val₀}`. -/
private theorem properReport_unanimous {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V} {val₀ : V}
    (hF : F.card ≤ t) (hx : ∀ h ∉ F, x h = val₀) (v : ℕ) (i : P) :
    let rep := ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (6 * v + 1) i).properReport
    rep.allProper = false ∧ ∀ w ∈ rep.freqVals, w = val₀ := by
  have hd0 : 6 * v / 6 = v := by omega
  rw [byzQuorum_state_succ]
  simp only [byzUpdate, Nat.mul_mod_right, hd0, computeProperReport]
  let initFrom := fun j =>
    extractRawInit (byzIncoming procs leader t F deliver adv x (6 * v) i j)
  have hhonest_val : ∀ h ∉ F, ∀ w, initFrom h = some w → w = val₀ := fun h hhF w hw => by
    have hw' := byzIncoming_honest_deliver (g := extractRawInit) leader hhF rfl hw
    simpa [byzSend, Nat.mul_mod_right, extractRawInit, byzState_input_eq, hx h hhF] using hw'.symm
  constructor
  · rw [decide_eq_false_iff_not]
    rintro ⟨hrep_len, hall⟩
    change 2 * t + 1 ≤ (procs.dedup.filter fun j => (initFrom j).isSome).length at hrep_len
    have hnd_rep := (List.nodup_dedup procs).filter fun j => (initFrom j).isSome
    obtain ⟨h₀, hh₀, hh₀F⟩ := exists_mem_notMem_of_lt_length hF hnd_rep (by omega)
    obtain ⟨w₀, hw₀⟩ := Option.isSome_iff_exists.1 (List.mem_filter.1 hh₀).2
    -- More than `t` reporters disagree with the correct `h₀`, so one of them is correct.
    obtain ⟨k, hk, hkF⟩ := exists_mem_notMem_of_lt_length hF (hnd_rep.filter _) (hall h₀ hh₀)
    simp only [List.mem_filter, decide_eq_true_eq] at hk
    obtain ⟨wk, hwk⟩ := Option.isSome_iff_exists.1 hk.1.2
    exact hk.2 (show initFrom k = initFrom h₀ by
      rw [hwk, hw₀, hhonest_val k hkF wk hwk, hhonest_val h₀ hh₀F w₀ hw₀])
  · intro w hw
    simp only [List.mem_filter, decide_eq_true_eq] at hw
    obtain ⟨h, hh, hhF⟩ :=
      exists_mem_notMem_of_lt_length hF ((List.nodup_dedup procs).filter _) hw.2
    simp only [List.mem_filter, decide_eq_true_eq] at hh
    exact hhonest_val h hhF w hh.2

/-- **Unconditional strong validity (`byzQuorum_validity`):** when `3 * t < Fintype.card P`,
`F.card ≤ t`, and every correct process starts with `val₀` (`∀ h ∉ F, x h = val₀`), no process ever
decides any value `w ≠ val₀` in `byzQuorumProtocol` (even without `GST`). -/
theorem byzQuorum_validity [Fintype P] {F : Finset P} (hprocs : ∀ p : P, p ∈ procs)
    (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    (deliver : ℕ → P → P → Bool) (adv : ℕ → P → P → Option (ByzViewMsg V))
    {x : P → V} {val₀ : V} (hx : ∀ h ∉ F, x h = val₀) :
    ∀ r i {w : V},
      (byzQuorumProtocol P V procs leader t).byzantineDecision F deliver adv x r i = some w →
      w = val₀ := by
  have hvote_valid : ∀ u r p w,
      ⟨u, w⟩ ∈
        ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r p).votedViews →
      w = val₀ := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro r p w hmem
      obtain ⟨_, hq⟩ := votedViews_origin leader hprocs hn r p hmem
      dsimp only at hq
      obtain ⟨h, hh, hhF⟩ : ∃ h ∈ (Finset.univ.filter fun j =>
          extractEcho u (byzIncoming procs leader t F deliver adv x (6 * u + 3) p j) = some w),
          h ∉ F := by finset_card
      rw [Finset.mem_filter] at hh
      obtain ⟨prop, hprop_val, hacc⟩ := honest_echo_accepted leader hhF hh.2
      subst hprop_val
      simp only [acceptsProposal] at hacc
      cases hcv : prop.certView with
      | none =>
        simp only [hcv, Bool.and_eq_true, decide_eq_true_eq] at hacc
        have hcnt := hacc.2
        have hm1 : (6 * u + 1) % 6 = 1 := by omega
        rw [show 6 * u + 2 = (6 * u + 1) + 1 by omega, byzQuorum_state_succ] at hcnt
        simp only [byzUpdate, hm1, properSupportCount, filterMap_fst_filter_length] at hcnt
        -- A correct process vouched for `prop.val` in its Subround-0 properness report.
        obtain ⟨r', hr', hr'F⟩ :=
          exists_mem_notMem_of_lt_length hF ((List.nodup_dedup procs).filter _) hcnt
        simp only [List.mem_filter, byzIncoming, hr'F, ↓reduceIte] at hr'
        split_ifs at hr' <;> simp only [byzSend, hm1, extractCertStatus, Bool.or_eq_true,
          decide_eq_true_eq, Bool.false_eq_true, and_false] at hr'
        obtain ⟨hap, hfv⟩ := properReport_unanimous leader hF hx u r'
        exact hfv prop.val (hr'.2.resolve_left (by simp [hap]))
      | some u_cert =>
        simp only [hcv, Bool.and_eq_true, decide_eq_true_eq] at hacc
        obtain ⟨hu_lt, h', -, hh'mem⟩ := voterCerts_sound leader hF u h hacc.1
        exact ih u_cert hu_lt (6 * u) h' prop.val hh'mem
  intro r i w hdec
  obtain ⟨m, -, hmn, hms⟩ := exists_first_some
    (f := fun k => ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x k i).decided)
    rfl (fun k u hk => byzQuorum_irrevocable leader F deliver adv x k.le_succ i u hk) hdec
  obtain ⟨_, hL⟩ := decision_step_locks leader hprocs hn hF hmn hms
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by omega) hL)
  obtain ⟨h, -, hh⟩ := byzState_locked_voter leader hprocs hn hF (Finset.mem_filter.1 hq).2
  exact hvote_valid (m / 6) (m + 1) h w hh

end ByzSafety

end Cslib.Distributed.PartialSynchrony
