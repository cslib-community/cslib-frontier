/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Transactions.AdyaDSG
public import CslibFrontier.Computability.Distributed.AtomicCommit.TwoPhaseCommit
import CslibFrontier.Foundations.Relation.Acyclic
import Mathlib.Data.Finset.Max

/-!
# Serializable Snapshot Isolation (SSI), Strict 2PL, and Distributed 2PC + S2PL

This module proves three concurrency-control theorems built on the Adya DSG hierarchy
(`CslibFrontier.Computability.Distributed.Transactions.AdyaDSG`) and the existing fail-stop
Two-Phase Commit (`2PC`) formalization
(`CslibFrontier.Computability.Distributed.AtomicCommit.TwoPhaseCommit`):

1. **Fekete / Cahill–Röhm–Fekete Dangerous-Structure Theorem (`si_cycle_has_consecutive_rw`) &
   SSI Correctness (`ssi_implies_serializable`):**
   In any well-formed `IsSnapshotIsolation` history `H`, every `WWEdge` or `WREdge` satisfies
   `commitPos t₁ < snapPos t₂ ≤ commitPos t₂`, whereas every `RWEdge` satisfies
   `snapPos t₁ < commitPos t₂`. Taking the earliest-committing transaction `t₃` in any `DSGEdge`
   cycle forces its two incoming cycle edges to form a **dangerous structure** — two consecutive
   anti-dependency edges `t₁ —rw→ t₂ —rw→ t₃` with `t₁ ≠ t₂`, `t₂ ≠ t₃`, `commitPos t₃ < commitPos
   t₂`, and `commitPos t₃ ≤ commitPos t₁` ([FeketeEtAl2005]; [CahillRohmFekete2009]). Consequently,
   any Snapshot Isolation history free of dangerous structures (`¬ HasDangerousStructure H`) is
   fully item-level Serializable (`ssi_implies_serializable`).
2. **Strict Two-Phase Locking (`IsS2PL`, `s2pl_implies_strictSerializable`):**
   Under shared read locks and exclusive write locks held until commit (disjoint write–write and
   read–write lock intervals, lock-handover version order, and committed latest-version reads;
   [Gray1978]), every `DSGEdge` strictly increases `commitPos` and respects `RealTimeOrder`,
   establishing `IsStrictSerializable H`.
3. **Distributed `2PC` + Per-Shard `S2PL` Bridge (`DistributedTwoPCS2PL`,
   `distributed_2pc_s2pl_strictSerializable`):**
   Over a finite type of shards `Shard` partitioning keys via `shardOf : K → Shard`, each
   transaction executes an instance of `Cslib.Distributed.AtomicCommit.twoPCLts` (reusing
   `twoPC_agreement_failStop` for `UniformAgreement` and `twoPC_abort_of_vote_no_failStop` for
   `AbortValidity` without re-proving `2PC`). When each shard locally enforces `LocalShardS2PL`
   holding locks through the `2PC` uncertain phase until the global commit point and gating local
   read visibility on its own `2PC` `.commit` decision, `UniformAgreement` guarantees cross-shard
   commit agreement and lifts the local shard protocols to global `IsS2PL` and hence
   `IsStrictSerializable`.

## Main definitions

* `Cslib.Distributed.Transactions.HasDangerousStructure`: existence of two consecutive
  anti-dependency edges `t₁ —rw→ t₂ —rw→ t₃`.
* `Cslib.Distributed.Transactions.IsS2PL`: Strict Two-Phase Locking protocol predicate on a
  multi-version history.
* `Cslib.Distributed.Transactions.LocalShardS2PL`: per-shard local S2PL invariant holding locks
  until the `2PC` decision and checking local shard `2PC` `.commit` decisions on reads.
* `Cslib.Distributed.Transactions.DistributedTwoPCS2PL`: composed multi-shard `2PC + per-shard
  S2PL` execution configuration parameterized by `Cslib.Distributed.AtomicCommit.TwoPCReachable`.

## Main results

* `Cslib.Distributed.Transactions.si_cycle_has_consecutive_rw`: every `DSGEdge` cycle in a
  well-formed Snapshot Isolation history contains a consecutive `rw`-pair `t₁ —rw→ t₂ —rw→ t₃`
  whose sink `t₃` commits strictly before `t₂` and no later than `t₁`.
* `Cslib.Distributed.Transactions.ssi_implies_serializable`: Snapshot Isolation with no dangerous
  structure implies `IsSerializable`.
* `Cslib.Distributed.Transactions.s2pl_implies_strictSerializable`: every well-formed `IsS2PL`
  history satisfies `IsStrictSerializable`.
* `Cslib.Distributed.Transactions.DistributedTwoPCS2PL.uniformAgreement`,
  `Cslib.Distributed.Transactions.DistributedTwoPCS2PL.not_committed_of_vote_no`: direct atomic
  commitment guarantees inherited from `Cslib.Distributed.AtomicCommit.TwoPhaseCommit`.
* `Cslib.Distributed.Transactions.distributed_2pc_s2pl_strictSerializable`: composed multi-shard
  `2PC + per-shard S2PL` histories satisfy `IsStrictSerializable`.

## References

* [A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil, D. Shasha, *Making Snapshot Isolation
  Serializable*][FeketeEtAl2005]
* [M. J. Cahill, U. Röhm, A. D. Fekete, *Serializable Isolation for Snapshot
  Databases*][CahillRohmFekete2009]
* [J. Gray, *Notes on Data Base Operating Systems*][Gray1978]
-/

public section

namespace Cslib.Distributed.Transactions

open Relation TxnHistory Cslib.Distributed.AtomicCommit

variable {T K V : Type*}

/-! ### 1. Serializable Snapshot Isolation (SSI) and the Dangerous-Structure Theorem -/

/-- A **dangerous structure** ([FeketeEtAl2005]; [CahillRohmFekete2009]): two
consecutive anti-dependency (`rw`) edges `t₁ —rw→ t₂ —rw→ t₃` (with `t₁ ≠ t₂` and `t₂ ≠ t₃`;
note `t₁ = t₃` is possible in a 2-cycle such as Write-Skew). -/
@[expose] def HasDangerousStructure (H : TxnHistory T K V) : Prop :=
  ∃ t₁ t₂ t₃, RWEdge H t₁ t₂ ∧ RWEdge H t₂ t₃

/-- In any nonempty closed chain `(c : Cycle α).Chain r`, every element `x ∈ c` has a predecessor
`y ∈ c` with `r y x`. -/
private theorem exists_pred_of_cycle_chain {α : Type*} {r : α → α → Prop}
    {c : List α} (hch : (c : Cycle α).Chain r) {x : α} (hx : x ∈ c) :
    ∃ y ∈ c, r y x := by
  cases c with
  | nil => cases hx
  | cons a l =>
    have hchain : ((a :: l) ++ [a]).IsChain r := by
      rw [List.cons_append]
      rwa [Cycle.chain_coe_cons] at hch
    have hget := List.isChain_iff_getElem.mp hchain
    rcases List.mem_cons.mp hx with hxa | hxl
    · subst hxa
      have hlen : l.length < (x :: l).length := by simp
      have hlen2 : l.length + 1 < ((x :: l) ++ [x]).length := by simp
      refine ⟨(x :: l)[l.length]'hlen, List.getElem_mem _, ?_⟩
      have hrel := hget l.length hlen2
      have hl1 : ((x :: l) ++ [x])[l.length]'(Nat.lt_of_succ_lt hlen2) = (x :: l)[l.length]'hlen :=
        List.getElem_append_left hlen
      have hl2 : ((x :: l) ++ [x])[l.length + 1]'hlen2 = x := by simp
      rwa [hl1, hl2] at hrel
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxl
      have hk1 : k < (a :: l).length := Nat.lt_succ_of_lt hk
      have hk2 : k + 1 < ((a :: l) ++ [a]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      refine ⟨(a :: l)[k]'hk1, List.getElem_mem _, ?_⟩
      have hrel := hget k hk2
      have hl1 : ((a :: l) ++ [a])[k]'(Nat.lt_of_succ_lt hk2) = (a :: l)[k]'hk1 :=
        List.getElem_append_left hk1
      have hl2 : ((a :: l) ++ [a])[k + 1]'hk2 = l[k] := by
        rw [List.getElem_append_left (Nat.succ_lt_succ hk)]
        rfl
      rwa [hl1, hl2] at hrel

/-- **Fekete / Cahill–Röhm–Fekete Dangerous-Structure Theorem** ([FeketeEtAl2005];
[CahillRohmFekete2009]): any `DSGEdge` cycle in a well-formed `IsSnapshotIsolation` history
contains two consecutive anti-dependency edges `t₁ —rw→ t₂ —rw→ t₃` whose third transaction `t₃`
commits strictly before `t₂` and no later than `t₁` (with `t₃` earliest-committing in the cycle). -/
theorem si_cycle_has_consecutive_rw [DecidableEq T] {H : TxnHistory T K V}
    (hwf : H.WellFormed) (hsi : IsSnapshotIsolation H) (hcyc : HasG2Item H) :
    ∃ t₁ t₂ t₃ c₁ c₂ c₃,
      RWEdge H t₁ t₂ ∧ RWEdge H t₂ t₃ ∧
      H.commitPos t₁ = some c₁ ∧ H.commitPos t₂ = some c₂ ∧ H.commitPos t₃ = some c₃ ∧
      c₃ < c₂ ∧ c₃ ≤ c₁ := by
  rcases hsi with ⟨snapPos, hsw⟩
  rcases hcyc with ⟨t₀, ht₀⟩
  obtain ⟨c, ht₀c, hch⟩ := exists_cycle_chain_of_transGen ht₀
  have hS_ne : c.toFinset.Nonempty := ⟨t₀, List.mem_toFinset.mpr ht₀c⟩
  obtain ⟨t₃, ht₃S, hmin⟩ := c.toFinset.exists_min_image H.commitRank hS_ne
  have ht₃ : t₃ ∈ c := List.mem_toFinset.mp ht₃S
  obtain ⟨t₂, ht₂, h₂₃⟩ := exists_pred_of_cycle_chain hch ht₃
  obtain ⟨t₁, ht₁, h₁₂⟩ := exists_pred_of_cycle_chain hch ht₂
  obtain ⟨c₁, hc₁⟩ := exists_commitPos_iff.mpr h₁₂.committed_and_ne.1
  obtain ⟨c₂, hc₂⟩ := exists_commitPos_iff.mpr h₂₃.committed_and_ne.1
  obtain ⟨c₃, hc₃⟩ := exists_commitPos_iff.mpr h₂₃.committed_and_ne.2.1
  have hle₂ : c₃ ≤ c₂ := by
    simpa [commitRank_of_commitPos hc₃, commitRank_of_commitPos hc₂] using
      hmin t₂ (List.mem_toFinset.mpr ht₂)
  have hle₁ : c₃ ≤ c₁ := by
    simpa [commitRank_of_commitPos hc₃, commitRank_of_commitPos hc₁] using
      hmin t₁ (List.mem_toFinset.mpr ht₁)
  have hrw₂₃ : RWEdge H t₂ t₃ := by
    rcases dsgEdge_iff_ww_wr_or_rw.mp h₂₃ with hww_wr | hrw
    · obtain ⟨c₂', c₃', hc₂', hc₃', hlt⟩ := hsw.commitPos_lt_commitPos_of_ww_wr hwf hww_wr
      rw [hc₂, Option.some.injEq] at hc₂'
      rw [hc₃, Option.some.injEq] at hc₃'
      omega
    · exact hrw
  have hlt₃₂ : c₃ < c₂ := Nat.lt_of_le_of_ne hle₂ fun heq =>
    hrw₂₃.2.2.1 (commitPos_inj hc₂ (heq ▸ hc₃))
  obtain ⟨c₃', hc₃', hsnap₂⟩ := hsw.snapPos_lt_commitPos_of_rw hwf hrw₂₃
  rw [hc₃, Option.some.injEq] at hc₃'
  have hrw₁₂ : RWEdge H t₁ t₂ := by
    rcases dsgEdge_iff_ww_wr_or_rw.mp h₁₂ with hww_wr | hrw
    · obtain ⟨c₁', _, hc₁', _, hlt, _⟩ := hsw.commitPos_lt_snapPos_of_ww_wr hwf hww_wr
      rw [hc₁, Option.some.injEq] at hc₁'
      omega
    · exact hrw
  exact ⟨t₁, t₂, t₃, c₁, c₂, c₃, hrw₁₂, hrw₂₃, hc₁, hc₂, hc₃, hlt₃₂, hle₁⟩

/-- **Serializable Snapshot Isolation (SSI) Correctness** ([CahillRohmFekete2009];
[FeketeEtAl2005]): any well-formed Snapshot Isolation history with no dangerous structure
(`¬ HasDangerousStructure H`) is item-level Serializable. -/
theorem ssi_implies_serializable [DecidableEq T] {H : TxnHistory T K V}
    (hwf : H.WellFormed) (hsi : IsSnapshotIsolation H)
    (hno : ¬ HasDangerousStructure H) : IsSerializable H := by
  have ⟨hno1a, hno1b, _⟩ := hsi.toNoG1 hwf
  refine ⟨hno1a, hno1b, fun hcyc => ?_⟩
  obtain ⟨t₁, t₂, t₃, _, _, _, h₁₂, h₂₃, _⟩ := si_cycle_has_consecutive_rw hwf hsi hcyc
  exact hno ⟨t₁, t₂, t₃, h₁₂, h₂₃⟩

/-! ### 2. Strict Two-Phase Locking (`S2PL`) -/

/-- **Strict Two-Phase Locking (`S2PL`)** ([Gray1978]): transactions acquire shared locks
before reads and exclusive locks before writes, holding all locks until commit:
* distinct committed writers of key `k` have disjoint `[writePos, commitPos]` lock intervals,
* distinct committed readers and writers of key `k` have disjoint `[readPos, commitPos]` and
  `[writePos, commitPos]` lock intervals,
* per-key version order respects exclusive-lock handover (`c₁ < w₂ → .written t₁ ≪ .written t₂`),
* every non-self read by a committed transaction sees a committed writer whose commit occurred
  strictly before the read with its final write value, and observes the latest committed version
  of `k` prior to the read. -/
structure IsS2PL [DecidableEq T] (H : TxnHistory T K V) : Prop where
  /-- Exclusive write locks are mutually exclusive until commit. -/
  ww_lock_disjoint :
    ∀ (k : K) (t₁ t₂ : T) (w₁ w₂ : ℕ) (v₁ v₂ : V) (c₁ c₂ : ℕ),
      t₁ ≠ t₂ →
      H.events[w₁]? = some (.write t₁ k v₁) → H.events[w₂]? = some (.write t₂ k v₂) →
      H.commitPos t₁ = some c₁ → H.commitPos t₂ = some c₂ →
      c₁ < w₂ ∨ c₂ < w₁
  /-- Shared read locks and exclusive write locks are mutually exclusive until commit. -/
  rw_lock_disjoint :
    ∀ (k : K) (t₁ t₂ : T) (r₁ w₂ : ℕ) (ver : Version T) (v₁ v₂ : V) (c₁ c₂ : ℕ),
      t₁ ≠ t₂ →
      H.events[r₁]? = some (.read t₁ k ver v₁) → H.events[w₂]? = some (.write t₂ k v₂) →
      H.commitPos t₁ = some c₁ → H.commitPos t₂ = some c₂ →
      c₁ < w₂ ∨ c₂ < r₁
  /-- Version order respects exclusive write-lock handover. -/
  verOrder_of_lock_handover :
    ∀ (k : K) (t₁ t₂ : T) (w₂ : ℕ) (v₂ : V) (c₁ : ℕ),
      H.WritesKey t₁ k → H.commitPos t₁ = some c₁ →
      H.events[w₂]? = some (.write t₂ k v₂) → H.Committed t₂ →
      c₁ < w₂ → H.verOrder k (.written t₁) (.written t₂)
  /-- Non-self reads by committed transactions observe a writer committed strictly before the read
  with its final value (no dirty or intermediate reads). -/
  read_from_committed :
    ∀ (t : T) (r : ℕ) (k : K) (w : T) (v : V),
      H.Committed t → H.events[r]? = some (.read t k (.written w) v) → w ≠ t →
      ∃ c_w, H.commitPos w = some c_w ∧ c_w < r ∧ H.FinalWriteVal w k v
  /-- Non-self reads observe the latest version of `k` committed strictly before the read. -/
  read_latest :
    ∀ (t : T) (r : ℕ) (k : K) (ver : Version T) (v : V) (w : T) (c_w : ℕ),
      H.Committed t → H.events[r]? = some (.read t k ver v) → ver ≠ .written t →
      H.WritesKey w k → H.commitPos w = some c_w → c_w < r →
      ¬ H.verOrder k ver (.written w)

namespace IsS2PL

variable [DecidableEq T] {H : TxnHistory T K V}

/-- Under `IsS2PL`, commit order implies per-key version order on committed writers. -/
theorem verOrder_of_commitPos_lt (hs2pl : IsS2PL H) (hwf : H.WellFormed)
    {k : K} {t₁ t₂ : T} {c₁ c₂ : ℕ}
    (hw₁ : H.WritesKey t₁ k) (hw₂ : H.WritesKey t₂ k)
    (hc₁ : H.commitPos t₁ = some c₁) (hc₂ : H.commitPos t₂ = some c₂)
    (hlt : c₁ < c₂) : H.verOrder k (.written t₁) (.written t₂) := by
  have hne : t₁ ≠ t₂ := fun h => by
    subst h
    rw [hc₁, Option.some.injEq] at hc₂
    omega
  rcases hw₁ with ⟨w₁, v₁, hw₁'⟩
  rcases hw₂ with ⟨w₂, v₂, hw₂'⟩
  have hle₁ : w₁ ≤ c₁ := hwf.le_commitPos_of_getElem? hc₁ hw₁' rfl
  rcases hs2pl.ww_lock_disjoint k t₁ t₂ w₁ w₂ v₁ v₂ c₁ c₂ hne hw₁' hw₂' hc₁ hc₂ with h | h
  · exact hs2pl.verOrder_of_lock_handover k t₁ t₂ w₂ v₂ c₁ ⟨w₁, v₁, hw₁'⟩ hc₁ hw₂'
      (exists_commitPos_iff.mp ⟨c₂, hc₂⟩) h
  · omega

/-- Under `IsS2PL`, per-key version order on committed writers implies commit order. -/
theorem commitPos_lt_of_verOrder (hs2pl : IsS2PL H) (hwf : H.WellFormed)
    {k : K} {t₁ t₂ : T} {c₁ c₂ : ℕ}
    (hw₁ : H.WritesKey t₁ k) (hw₂ : H.WritesKey t₂ k)
    (hc₁ : H.commitPos t₁ = some c₁) (hc₂ : H.commitPos t₂ = some c₂)
    (hord : H.verOrder k (.written t₁) (.written t₂)) : c₁ < c₂ := by
  rcases Nat.lt_trichotomy c₁ c₂ with hlt | heq | hgt
  · exact hlt
  · subst heq
    have : t₁ = t₂ := commitPos_inj hc₁ hc₂
    subst this
    exact (hwf.verOrder_irrefl k (.written t₁) hord).elim
  · exact (hwf.verOrder_asymm hord
      (hs2pl.verOrder_of_commitPos_lt hwf hw₂ hw₁ hc₂ hc₁ hgt)).elim

/-- Under `IsS2PL`, every `DSGEdge H t₁ t₂` strictly increases `commitPos`. -/
theorem commitPos_lt_of_dsgEdge (hs2pl : IsS2PL H) (hwf : H.WellFormed)
    {t₁ t₂ : T} (he : DSGEdge H t₁ t₂) :
    ∃ c₁ c₂, H.commitPos t₁ = some c₁ ∧ H.commitPos t₂ = some c₂ ∧ c₁ < c₂ := by
  rcases he with ⟨hcom₁, hcom₂, _, k, hw₁, hw₂, hord⟩ |
      ⟨_, hcom₂, hne, k, _, r, v, hr⟩ |
      ⟨hcom₁, hcom₂, hne, k, ver, ⟨r₁, v₁, hr₁⟩, ⟨w₂, v₂, hw₂⟩, hord⟩
  · obtain ⟨c₁, hc₁⟩ := exists_commitPos_iff.mpr hcom₁
    obtain ⟨c₂, hc₂⟩ := exists_commitPos_iff.mpr hcom₂
    exact ⟨c₁, c₂, hc₁, hc₂, hs2pl.commitPos_lt_of_verOrder hwf hw₁ hw₂ hc₁ hc₂ hord⟩
  · obtain ⟨c₁, hc₁, hlt, _⟩ := hs2pl.read_from_committed t₂ r k t₁ v hcom₂ hr hne
    obtain ⟨c₂, hc₂⟩ := exists_commitPos_iff.mpr hcom₂
    have hle : r ≤ c₂ := hwf.le_commitPos_of_getElem? hc₂ hr rfl
    exact ⟨c₁, c₂, hc₁, hc₂, by omega⟩
  · obtain ⟨c₁, hc₁⟩ := exists_commitPos_iff.mpr hcom₁
    obtain ⟨c₂, hc₂⟩ := exists_commitPos_iff.mpr hcom₂
    refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
    by_cases hself : ver = .written t₁
    · subst hself
      exact hs2pl.commitPos_lt_of_verOrder hwf (hwf.writesKey_of_read_written hr₁)
        ⟨w₂, v₂, hw₂⟩ hc₁ hc₂ hord
    · rcases hs2pl.rw_lock_disjoint k t₁ t₂ r₁ w₂ ver v₁ v₂ c₁ c₂ hne hr₁ hw₂ hc₁ hc₂ with h | h
      · have hle : w₂ ≤ c₂ := hwf.le_commitPos_of_getElem? hc₂ hw₂ rfl
        omega
      · exact (hs2pl.read_latest t₁ r₁ k ver v₁ t₂ c₂ hcom₁ hr₁ hself ⟨w₂, v₂, hw₂⟩ hc₂ h hord).elim

end IsS2PL

/-- **Strict Two-Phase Locking (`S2PL`) implies Strict Serializability** ([Gray1978]):
in any well-formed `IsS2PL` history, `G1a` and `G1b` cannot occur and `commitRank` strictly
increases along every edge of `DSGEdge ∪ RealTimeOrder`. -/
theorem s2pl_implies_strictSerializable [DecidableEq T] {H : TxnHistory T K V}
    (hwf : H.WellFormed) (hs2pl : IsS2PL H) : IsStrictSerializable H := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t₁, t₂, k, hcom₂, hab₁, r, v, hr⟩
    by_cases heq : t₁ = t₂
    · subst heq
      exact hwf.not_committed_and_aborted hcom₂ hab₁
    · obtain ⟨c₁, hc₁, _, _⟩ := hs2pl.read_from_committed t₂ r k t₁ v hcom₂ hr heq
      exact hwf.not_committed_and_aborted (exists_commitPos_iff.mp ⟨c₁, hc₁⟩) hab₁
  · rintro ⟨t₁, t₂, k, v, r, hcom₂, hne, hr, hnotFinal | ⟨w, v', hrw, hwEv⟩⟩
    · obtain ⟨_, _, _, hfin⟩ := hs2pl.read_from_committed t₂ r k t₁ v hcom₂ hr hne
      exact hnotFinal hfin
    · obtain ⟨c₁, hc₁, hlt, _⟩ := hs2pl.read_from_committed t₂ r k t₁ v hcom₂ hr hne
      have hwc : w ≤ c₁ := hwf.le_commitPos_of_getElem? hc₁ hwEv rfl
      omega
  · refine acyclic_of_rank (f := H.commitRank) fun t₁ t₂ he => ?_
    rcases he with hdsg | hrt
    · obtain ⟨c₁, c₂, hc₁, hc₂, hlt⟩ := hs2pl.commitPos_lt_of_dsgEdge hwf hdsg
      rw [commitRank_of_commitPos hc₁, commitRank_of_commitPos hc₂]
      exact hlt
    · exact commitRank_lt_of_realTimeOrder hrt

/-! ### 3. Distributed `2PC` + Per-Shard `S2PL` Bridge -/

/-- Local per-shard Strict Two-Phase Locking protocol invariant on shard `s : Shard`:
* locks on keys owned by `s` (`shardOf k = s`) are held through the `2PC` uncertain phase until
  the global commit point,
* version order on `s`'s keys respects exclusive-lock handover,
* a committed transaction reading key `k` (`shardOf k = s`) from `.written w` (`w ≠ t`) observes
  only writes for which shard `s` locally reached `2PC` decision `.commit`
  (`(twoPCState w).decision s = some .commit`), with lock release before `r` and final value `v`,
* non-self reads on `s` see the latest committed version prior to the read. -/
structure LocalShardS2PL {Shard : Type*} [DecidableEq T] (H : TxnHistory T K V)
    (shardOf : K → Shard) (twoPCState : T → TwoPCState Shard) (s : Shard) : Prop where
  /-- Exclusive write locks on shard `s` are held until commit and mutually exclusive. -/
  ww_lock_disjoint :
    ∀ (k : K) (t₁ t₂ : T) (w₁ w₂ : ℕ) (v₁ v₂ : V) (c₁ c₂ : ℕ),
      shardOf k = s → t₁ ≠ t₂ →
      H.events[w₁]? = some (.write t₁ k v₁) → H.events[w₂]? = some (.write t₂ k v₂) →
      H.commitPos t₁ = some c₁ → H.commitPos t₂ = some c₂ →
      c₁ < w₂ ∨ c₂ < w₁
  /-- Shared read locks and exclusive write locks on shard `s` are mutually exclusive until
  commit. -/
  rw_lock_disjoint :
    ∀ (k : K) (t₁ t₂ : T) (r₁ w₂ : ℕ) (ver : Version T) (v₁ v₂ : V) (c₁ c₂ : ℕ),
      shardOf k = s → t₁ ≠ t₂ →
      H.events[r₁]? = some (.read t₁ k ver v₁) → H.events[w₂]? = some (.write t₂ k v₂) →
      H.commitPos t₁ = some c₁ → H.commitPos t₂ = some c₂ →
      c₁ < w₂ ∨ c₂ < r₁
  /-- Per-key version order on shard `s` respects write-lock handover. -/
  verOrder_of_lock_handover :
    ∀ (k : K) (t₁ t₂ : T) (w₂ : ℕ) (v₂ : V) (c₁ : ℕ),
      shardOf k = s →
      H.WritesKey t₁ k → H.commitPos t₁ = some c₁ →
      H.events[w₂]? = some (.write t₂ k v₂) → H.Committed t₂ →
      c₁ < w₂ → H.verOrder k (.written t₁) (.written t₂)
  /-- Local read visibility on shard `s`: a committed transaction reading `.written w` (`w ≠ t`)
  on a key of shard `s` only sees `w` after shard `s` locally decided `.commit` in `2PC`, with
  any global commit of `w` preceding `r` and observing `w`'s final write value. -/
  local_read_from_shard_committed :
    ∀ (t : T) (r : ℕ) (k : K) (w : T) (v : V),
      shardOf k = s → H.Committed t →
      H.events[r]? = some (.read t k (.written w) v) → w ≠ t →
      (twoPCState w).decision s = some .commit ∧
        (∀ c_w, H.commitPos w = some c_w → c_w < r) ∧ H.FinalWriteVal w k v
  /-- Non-self reads on shard `s` observe the latest committed version prior to `r`. -/
  local_read_latest :
    ∀ (t : T) (r : ℕ) (k : K) (ver : Version T) (v : V) (w : T) (c_w : ℕ),
      shardOf k = s → H.Committed t →
      H.events[r]? = some (.read t k ver v) → ver ≠ .written t →
      H.WritesKey w k → H.commitPos w = some c_w → c_w < r →
      ¬ H.verOrder k ver (.written w)

/-- Composed distributed `2PC` + per-shard `S2PL` system over a finite set of shards `Shard`:
each transaction runs a fail-stop `twoPCLts` instance from `Cslib.Distributed.AtomicCommit`, the
global history commits a transaction iff its `2PC` coordinator decided `.commit`, every shard
committing `t` witnesses that `coord t` has reached a decision, and every shard enforces
`LocalShardS2PL` holding locks through the `2PC` uncertain phase. -/
structure DistributedTwoPCS2PL (Shard : Type*) [DecidableEq Shard] [Fintype Shard]
    [DecidableEq T] (H : TxnHistory T K V) where
  /-- Key-to-shard partition map. -/
  shardOf : K → Shard
  /-- Designated `2PC` coordinator shard for each transaction. -/
  coord : T → Shard
  /-- Initial `2PC` shard vote profile for each transaction. -/
  votes : T → Shard → Vote
  /-- Reachable `2PC` protocol state for each transaction. -/
  twoPCState : T → TwoPCState Shard
  /-- Each transaction's `2PC` state is reachable in `twoPCLts`. -/
  twoPC_reachable : ∀ t, TwoPCReachable (coord t) (votes t) (twoPCState t)
  /-- Whenever a shard has locally decided `.commit` for `t`, `t`'s coordinator has reached a
  decision (guaranteed in `2PC` because cohorts only receive `.verdict .commit` after coordinator
  commit). -/
  coord_decided_of_shard_commit :
    ∀ t s, (twoPCState t).decision s = some .commit →
      ∃ d, (twoPCState t).decision (coord t) = some d
  /-- Global transaction commitment in `H` coincides with coordinator `.commit` in `2PC`. -/
  committed_iff_coord_commit :
    ∀ t, H.Committed t ↔ (twoPCState t).decision (coord t) = some .commit
  /-- Every shard enforces local `S2PL` holding locks until the `2PC` commit point. -/
  shard_s2pl : ∀ s : Shard, LocalShardS2PL H shardOf twoPCState s

namespace DistributedTwoPCS2PL

variable {Shard : Type*} [DecidableEq Shard] [Fintype Shard] [DecidableEq T]
  {H : TxnHistory T K V}

/-- Every transaction's `2PC` instance satisfies `UniformAgreement` (`AC1`), directly inherited
from `Cslib.Distributed.AtomicCommit.twoPC_agreement_failStop`. -/
theorem uniformAgreement (cfg : DistributedTwoPCS2PL Shard H) (t : T) :
    UniformAgreement (cfg.twoPCState t).decision :=
  twoPC_agreement_failStop (cfg.twoPC_reachable t)

/-- If any shard votes `.no` for transaction `t`, then `t` cannot commit globally (directly
inherited from `Cslib.Distributed.AtomicCommit.twoPC_abort_of_vote_no_failStop`). -/
theorem not_committed_of_vote_no (cfg : DistributedTwoPCS2PL Shard H) {t : T}
    (hno : ∃ s, cfg.votes t s = .no) : ¬ H.Committed t := by
  intro hcom
  exact twoPC_abort_of_vote_no_failStop (cfg.twoPC_reachable t) hno (cfg.coord t)
    ((cfg.committed_iff_coord_commit t).mp hcom)

/-- `UniformAgreement` across shards lifts per-shard `LocalShardS2PL` to global `IsS2PL H`. -/
theorem toIsS2PL (cfg : DistributedTwoPCS2PL Shard H) : IsS2PL H where
  ww_lock_disjoint k t₁ t₂ w₁ w₂ v₁ v₂ c₁ c₂ :=
    (cfg.shard_s2pl (cfg.shardOf k)).ww_lock_disjoint k t₁ t₂ w₁ w₂ v₁ v₂ c₁ c₂ rfl
  rw_lock_disjoint k t₁ t₂ r₁ w₂ ver v₁ v₂ c₁ c₂ :=
    (cfg.shard_s2pl (cfg.shardOf k)).rw_lock_disjoint k t₁ t₂ r₁ w₂ ver v₁ v₂ c₁ c₂ rfl
  verOrder_of_lock_handover k t₁ t₂ w₂ v₂ c₁ :=
    (cfg.shard_s2pl (cfg.shardOf k)).verOrder_of_lock_handover k t₁ t₂ w₂ v₂ c₁ rfl
  read_from_committed t r k w v hcom hr hne := by
    obtain ⟨hshard, hlt, hfin⟩ :=
      (cfg.shard_s2pl (cfg.shardOf k)).local_read_from_shard_committed t r k w v rfl hcom hr hne
    obtain ⟨d, hd⟩ := cfg.coord_decided_of_shard_commit w (cfg.shardOf k) hshard
    have hd_com : d = .commit :=
      (cfg.uniformAgreement w (cfg.shardOf k) (cfg.coord w) .commit d hshard hd).symm
    have hw_com : H.Committed w := (cfg.committed_iff_coord_commit w).mpr (hd_com ▸ hd)
    obtain ⟨c_w, hc_w⟩ := exists_commitPos_iff.mpr hw_com
    exact ⟨c_w, hc_w, hlt c_w hc_w, hfin⟩
  read_latest t r k ver v w c_w :=
    (cfg.shard_s2pl (cfg.shardOf k)).local_read_latest t r k ver v w c_w rfl

end DistributedTwoPCS2PL

/-- **Distributed `2PC` + Per-Shard `S2PL` Strict Serializability:** if keys are partitioned
across shards running fail-stop `twoPCLts` (`Cslib.Distributed.AtomicCommit.TwoPhaseCommit`) and
every shard enforces local `S2PL` holding locks through the `2PC` uncertain phase until the commit
decision, then the composed global multi-shard history satisfies `IsStrictSerializable`. -/
theorem distributed_2pc_s2pl_strictSerializable {Shard : Type*} [DecidableEq Shard] [Fintype Shard]
    [DecidableEq T] {H : TxnHistory T K V}
    (hwf : H.WellFormed) (cfg : DistributedTwoPCS2PL Shard H) :
    IsStrictSerializable H :=
  s2pl_implies_strictSerializable hwf cfg.toIsS2PL

end Cslib.Distributed.Transactions
