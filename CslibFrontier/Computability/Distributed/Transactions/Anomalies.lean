/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Transactions.AdyaDSG
import CslibFrontier.Foundations.Relation.Acyclic

/-!
# Strict Isolation Hierarchy Separations and Concrete Anomalies

This module constructs explicit finite well-formed multi-version histories establishing strict
separations across the transactional isolation hierarchy ([BerensonEtAl1995]; [Adya1999];
[FeketeEtAl2005]):

1. **Lost Update (`P4` / `G-single`):** `lostUpdateHistory` satisfies `IsReadCommitted` yet
   exhibits a `G-single` cycle (`0 —ww→ 1 —rw→ 0`), refuting `IsSnapshotIsolation`
   (`exists_readCommitted_not_snapshotIsolation`).
2. **Write-Skew (`A5B` / `G2-item`):** `writeSkewHistory` is a 2-transaction, 2-key history with
   disjoint write sets satisfying `IsSnapshotIsolation` while exhibiting the 2-cycle
   `0 —rw→ 1 —rw→ 0`, refuting `IsSerializable`
   (`exists_snapshotIsolation_not_serializable_writeSkew`).
3. **Fekete Read-Only Anomaly:** `readOnlyAnomalyHistory` is a 3-transaction, 2-key history under
   `IsSnapshotIsolation` whose transaction `2` is purely read-only (`∀ k, ¬ WritesKey 2 k`) yet
   participates in the 3-cycle `0 —wr→ 2 —rw→ 1 —rw→ 0`, refuting `IsSerializable`
   (`exists_snapshotIsolation_readOnlyAnomaly`).
4. **Stale Read After Real-Time Commit:** `nonStrictSerializableHistory` satisfies `IsSerializable`
   (acyclic `DSGEdge`) yet has a 2-cycle `0 —RT→ 1 —rw→ 0` in `StrictDSGEdge`, refuting
   `IsStrictSerializable` (`exists_serializable_not_strictSerializable`).

## Main definitions

* `Cslib.Distributed.Transactions.lostUpdateHistory`: 2-transaction, 1-key Lost Update witness.
* `Cslib.Distributed.Transactions.writeSkewHistory`: 2-transaction, 2-key Write-Skew witness.
* `Cslib.Distributed.Transactions.readOnlyAnomalyHistory`: 3-transaction, 2-key Read-Only
  Anomaly witness.
* `Cslib.Distributed.Transactions.nonStrictSerializableHistory`: 2-transaction, 1-key
  Serializable but non-Strict-Serializable witness.

## Main results

* `Cslib.Distributed.Transactions.exists_readCommitted_not_snapshotIsolation`: Read Committed
  does not imply Snapshot Isolation.
* `Cslib.Distributed.Transactions.exists_snapshotIsolation_not_serializable_writeSkew`: Snapshot
  Isolation does not imply Serializability (via Write-Skew with disjoint write sets).
* `Cslib.Distributed.Transactions.exists_snapshotIsolation_readOnlyAnomaly`: Snapshot Isolation
  admits a non-serializable cycle involving a read-only transaction.
* `Cslib.Distributed.Transactions.exists_serializable_not_strictSerializable`: Serializability
  does not imply Strict Serializability.

## References

* [A. Adya, *Weak Consistency: A Generalized Theory and Optimistic Implementations for
  Distributed Transactions*][Adya1999]
* [H. Berenson, P. Bernstein, J. Gray, J. Melton, E. O'Neil, P. O'Neil, *A Critique of ANSI SQL
  Isolation Levels*][BerensonEtAl1995]
* [A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil, D. Shasha, *Making Snapshot Isolation
  Serializable*][FeketeEtAl2005]
-/

public section

namespace Cslib.Distributed.Transactions

open Relation TxnHistory

/-! ### Shared finite-trace elimination helpers -/

private theorem not_hasG1a_of_all {T K V : Type*} {H : TxnHistory T K V}
    (h : H.events.all (fun e => match e with | .abort _ => false | _ => true) = true) :
    ¬ HasG1a H := by
  rintro ⟨t₁, _, _, _, ⟨i, hi⟩, _⟩
  have hm := List.all_eq_true.mp h (.abort t₁) (List.mem_of_getElem? hi)
  simp at hm

private theorem not_hasG1b_of_all {T K V : Type*} {H : TxnHistory T K V}
    (h : H.events.all (fun e => match e with | .read _ _ (.written _) _ => false | _ => true) =
      true) :
    ¬ HasG1b H := by
  rintro ⟨t₁, t₂, k, v, r, _, _, hr, _⟩
  have hm := List.all_eq_true.mp h (.read t₂ k (.written t₁) v) (List.mem_of_getElem? hr)
  simp at hm

private theorem not_wr_of_all {T K V : Type*} {H : TxnHistory T K V}
    (h : H.events.all (fun e => match e with | .read _ _ (.written _) _ => false | _ => true) =
      true)
    {t₁ t₂ : T} : ¬ WREdge H t₁ t₂ := by
  rintro ⟨_, _, _, k, _, i, v, hi⟩
  have hm := List.all_eq_true.mp h (.read t₂ k (.written t₁) v) (List.mem_of_getElem? hi)
  simp at hm

private theorem disjoint_writes_of_all {T K V : Type*} [DecidableEq T] [DecidableEq K]
    {H : TxnHistory T K V}
    (h : H.events.all (fun e₁ => H.events.all fun e₂ =>
      match e₁, e₂ with
      | .write t₁ k₁ _, .write t₂ k₂ _ => if k₁ == k₂ then decide (t₁ = t₂) else true
      | _, _ => true) = true)
    {t₁ t₂ : T} {k : K} (hne : t₁ ≠ t₂)
    (hw₁ : H.WritesKey t₁ k) (hw₂ : H.WritesKey t₂ k) : False := by
  rcases hw₁ with ⟨_, v₁, hi⟩
  rcases hw₂ with ⟨_, v₂, hj⟩
  have h1 := List.all_eq_true.mp h (.write t₁ k v₁) (List.mem_of_getElem? hi)
  have h2 := List.all_eq_true.mp h1 (.write t₂ k v₂) (List.mem_of_getElem? hj)
  simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
  exact hne h2

/-! ### 1. Lost Update (`P4`): Read Committed but not Snapshot Isolation -/

/-- Lost Update (`P4`) history on 2 transactions and 1 key: both transactions read `.init` (`0`),
then `0` writes `1` and commits, then `1` writes `2` and commits. -/
@[expose] def lostUpdateHistory : TxnHistory (Fin 2) (Fin 1) ℕ where
  events :=
    [ .read 0 0 .init 0,
      .read 1 0 .init 0,
      .write 0 0 1,
      .commit 0,
      .write 1 0 2,
      .commit 1 ]
  verOrder := finVerOrder

/-- `lostUpdateHistory` is well-formed. -/
theorem lostUpdateHistory_wellFormed : lostUpdateHistory.WellFormed :=
  WellFormed.of_checkTraceWF_fin (by decide)

/-- `lostUpdateHistory` satisfies Read Committed. -/
theorem lostUpdateHistory_readCommitted : IsReadCommitted lostUpdateHistory := by
  refine ⟨not_hasG1a_of_all (by decide), not_hasG1b_of_all (by decide), ?_⟩
  rw [not_hasG1c_iff_acyclic]
  refine acyclic_of_rank (f := Fin.val) fun t₁ t₂ he => ?_
  rcases he with ⟨_, _, _, _, _, _, hord⟩ | hwr
  · exact Nat.succ_lt_succ_iff.mp hord
  · exact (not_wr_of_all (by decide) hwr).elim

/-- `lostUpdateHistory` exhibits a `G-single` cycle (`0 —ww→ 1 —rw→ 0`). -/
theorem lostUpdateHistory_hasGSingle : HasGSingle lostUpdateHistory := by
  have hcom0 : lostUpdateHistory.Committed 0 := ⟨3, rfl⟩
  have hcom1 : lostUpdateHistory.Committed 1 := ⟨5, rfl⟩
  have hrw : RWEdge lostUpdateHistory 1 0 :=
    ⟨hcom1, hcom0, by decide, 0, .init, ⟨1, 0, rfl⟩, ⟨2, 1, rfl⟩, Nat.zero_lt_succ 0⟩
  have hww : WWEdge lostUpdateHistory 0 1 :=
    ⟨hcom0, hcom1, by decide, 0, ⟨2, 1, rfl⟩, ⟨4, 2, rfl⟩, Nat.succ_lt_succ (by decide)⟩
  exact ⟨1, 0, hrw, TransGen.single (Or.inl hww)⟩

/-- **Strict separation (`Read Committed ⊄ Snapshot Isolation`):** there exists a finite
well-formed history satisfying `IsReadCommitted` that violates `IsSnapshotIsolation`. -/
theorem exists_readCommitted_not_snapshotIsolation :
    ∃ H : TxnHistory (Fin 2) (Fin 1) ℕ,
      H.WellFormed ∧ IsReadCommitted H ∧ ¬ IsSnapshotIsolation H :=
  ⟨lostUpdateHistory, lostUpdateHistory_wellFormed, lostUpdateHistory_readCommitted,
    fun hsi => hsi.toNoGSingle lostUpdateHistory_wellFormed lostUpdateHistory_hasGSingle⟩

/-! ### 2. Write-Skew (`A5B`): Snapshot Isolation but not Serializable -/

/-- Write-Skew history ([BerensonEtAl1995]) on 2 transactions and 2 keys:
`0` reads `x=1, y=1` and writes `x=0`; `1` reads `x=1, y=1` and writes `y=0`. Their write sets
are disjoint, so Snapshot Isolation admits the execution, yet `0 —rw→ 1 —rw→ 0` forms a cycle. -/
@[expose] def writeSkewHistory : TxnHistory (Fin 2) (Fin 2) ℕ where
  events :=
    [ .read 0 0 .init 1,
      .read 1 0 .init 1,
      .read 0 1 .init 1,
      .read 1 1 .init 1,
      .write 0 0 0,
      .write 1 1 0,
      .commit 0,
      .commit 1 ]
  verOrder := finVerOrder

/-- `writeSkewHistory` is well-formed. -/
theorem writeSkewHistory_wellFormed : writeSkewHistory.WellFormed :=
  WellFormed.of_checkTraceWF_fin (by decide)

/-- Transactions `0` and `1` have disjoint write sets in `writeSkewHistory`. -/
theorem writeSkewHistory_disjoint_writes {t₁ t₂ : Fin 2} {k : Fin 2}
    (hne : t₁ ≠ t₂) (hw₁ : writeSkewHistory.WritesKey t₁ k)
    (hw₂ : writeSkewHistory.WritesKey t₂ k) : False :=
  disjoint_writes_of_all (by decide) hne hw₁ hw₂

/-- `writeSkewHistory` satisfies operational Snapshot Isolation. -/
theorem writeSkewHistory_snapshotIsolation : IsSnapshotIsolation writeSkewHistory := by
  refine ⟨fun t => t.val, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t _
    match t with
    | ⟨0, _⟩ => exact ⟨.read 0 0 .init 1, rfl, rfl⟩
    | ⟨1, _⟩ => exact ⟨.read 1 0 .init 1, rfl, rfl⟩
  · intro t r k ver v _ hr
    have hchk : (List.range writeSkewHistory.events.length).all (fun i =>
        match writeSkewHistory.events[i]? with
        | some (.read tx _ _ _) => decide (tx.val ≤ i)
        | _ => true) = true := by decide
    have hr_lt : r < writeSkewHistory.events.length := by
      by_contra h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hr
      cases hr
    have hm := List.all_eq_true.mp hchk r (List.mem_range.mpr hr_lt)
    simp only [hr, decide_eq_true_eq] at hm
    exact hm
  · intro k t₁ t₂ c₁ c₂ hw₁ hw₂ hc₁ hc₂ hlt
    have hne : t₁ ≠ t₂ := fun h => by
      subst h
      rw [hc₁] at hc₂
      cases hc₂
      omega
    exact (writeSkewHistory_disjoint_writes hne hw₁ hw₂).elim
  · intro t r k w v _ hr _
    have hno : writeSkewHistory.events.all
        (fun e => match e with | .read _ _ (.written _) _ => false | _ => true) = true := by
      decide
    have hm := List.all_eq_true.mp hno (.read t k (.written w) v) (List.mem_of_getElem? hr)
    simp at hm
  · intro t r k ver v w c_w _ _ _ _ hc_w hlt
    match w with
    | 0 =>
      have hc0 : writeSkewHistory.commitPos 0 = some 6 := by decide
      rw [hc0, Option.some.injEq] at hc_w
      omega
    | 1 =>
      have hc1 : writeSkewHistory.commitPos 1 = some 7 := by decide
      rw [hc1, Option.some.injEq] at hc_w
      omega
  · intro k t₁ t₂ _ _ hne hw₁ hw₂ _ _
    exact (writeSkewHistory_disjoint_writes hne hw₁ hw₂).elim

/-- `writeSkewHistory` exhibits the 2-cycle `0 —rw→ 1 —rw→ 0`. -/
theorem writeSkewHistory_rw_cycle :
    RWEdge writeSkewHistory 0 1 ∧ RWEdge writeSkewHistory 1 0 := by
  have hcom0 : writeSkewHistory.Committed 0 := ⟨6, rfl⟩
  have hcom1 : writeSkewHistory.Committed 1 := ⟨7, rfl⟩
  exact
    ⟨⟨hcom0, hcom1, by decide, 1, .init, ⟨2, 1, rfl⟩, ⟨5, 0, rfl⟩, Nat.zero_lt_succ 1⟩,
     ⟨hcom1, hcom0, by decide, 0, .init, ⟨1, 1, rfl⟩, ⟨4, 0, rfl⟩, Nat.zero_lt_succ 0⟩⟩

/-- **Strict separation (`Snapshot Isolation ⊄ Serializability` via Write-Skew):** there exists a
finite well-formed 2-transaction, 2-key history with disjoint write sets satisfying
`IsSnapshotIsolation` while exhibiting a 2-cycle `0 —rw→ 1 —rw→ 0`, refuting `IsSerializable`. -/
theorem exists_snapshotIsolation_not_serializable_writeSkew :
    ∃ H : TxnHistory (Fin 2) (Fin 2) ℕ,
      H.WellFormed ∧ IsSnapshotIsolation H ∧
      RWEdge H 0 1 ∧ RWEdge H 1 0 ∧ ¬ IsSerializable H := by
  obtain ⟨h01, h10⟩ := writeSkewHistory_rw_cycle
  refine ⟨writeSkewHistory, writeSkewHistory_wellFormed, writeSkewHistory_snapshotIsolation,
    h01, h10, fun hser => hser.2.2 ⟨0, TransGen.head (Or.inr (Or.inr h01))
      (TransGen.single (Or.inr (Or.inr h10)))⟩⟩

/-! ### 3. Fekete Read-Only Anomaly under Snapshot Isolation -/

/-- Fekete Read-Only Anomaly history ([FeketeEtAl2005]) on 3 transactions
(`0 = T₁`, `1 = T₂`, `2 = T_ro`) and 2 keys (`0 = x`, `1 = y`): `T₁` updates `y` and commits;
concurrent `T₂` reads initial `x, y` and later updates `x`; read-only `T_ro` starts between the
two commits, reading initial `x` and `T₁`'s `y`, creating the cycle
`0 —wr→ 2 —rw→ 1 —rw→ 0`. -/
@[expose] def readOnlyAnomalyHistory : TxnHistory (Fin 3) (Fin 2) ℕ where
  events :=
    [ .read 0 1 .init 0,
      .read 1 0 .init 0,
      .read 1 1 .init 0,
      .write 0 1 20,
      .commit 0,
      .read 2 0 .init 0,
      .read 2 1 (.written 0) 20,
      .commit 2,
      .write 1 0 11,
      .commit 1 ]
  verOrder := finVerOrder

/-- `readOnlyAnomalyHistory` is well-formed. -/
theorem readOnlyAnomalyHistory_wellFormed : readOnlyAnomalyHistory.WellFormed :=
  WellFormed.of_checkTraceWF_fin (by decide)

/-- Transaction `2` is read-only in `readOnlyAnomalyHistory`. -/
theorem readOnlyAnomalyHistory_readOnly (k : Fin 2) :
    ¬ readOnlyAnomalyHistory.WritesKey 2 k := by
  rintro ⟨_, v, hi⟩
  have hno : readOnlyAnomalyHistory.events.all
      (fun e => match e with | .write 2 _ _ => false | _ => true) = true := by decide
  have hm := List.all_eq_true.mp hno (.write 2 k v) (List.mem_of_getElem? hi)
  simp at hm

private def roSnap : Fin 3 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 5

private theorem readOnlyAnomalyHistory_read_latest
    (t : Fin 3) (r : ℕ) (k : Fin 2) (ver : Version (Fin 3)) (v : ℕ) (w : Fin 3) (c_w : ℕ)
    (hr : readOnlyAnomalyHistory.events[r]? = some (.read t k ver v))
    (hw : readOnlyAnomalyHistory.WritesKey w k)
    (hc_w : readOnlyAnomalyHistory.commitPos w = some c_w)
    (hlt : c_w < roSnap t) :
    ¬ readOnlyAnomalyHistory.verOrder k ver (.written w) := by
  match w with
  | 0 =>
    have hc0 : readOnlyAnomalyHistory.commitPos 0 = some 4 := by decide
    rw [hc0, Option.some.injEq] at hc_w
    have ht2 : t = 2 := by
      match t with
      | 0 | 1 =>
        simp only [roSnap] at hlt
        omega
      | 2 => rfl
    subst ht2
    have hchk : readOnlyAnomalyHistory.events.all (fun e =>
        match e with
        | .read 2 key version _ => decide ((key = 0 ∧ version = .init) ∨
            (key = 1 ∧ version = .written 0))
        | _ => true) = true := by decide
    have hm := List.all_eq_true.mp hchk (.read 2 k ver v) (List.mem_of_getElem? hr)
    simp only [decide_eq_true_eq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hw with ⟨_, v', hi⟩
      have hno : readOnlyAnomalyHistory.events.all
          (fun e => match e with | .write 0 0 _ => false | _ => true) = true := by decide
      have hm' := List.all_eq_true.mp hno (.write 0 0 v') (List.mem_of_getElem? hi)
      simp at hm'
    · exact Nat.lt_irrefl _
  | 1 =>
    have hc1 : readOnlyAnomalyHistory.commitPos 1 = some 9 := by decide
    rw [hc1, Option.some.injEq] at hc_w
    match t with
    | 0 | 1 | 2 =>
      simp only [roSnap] at hlt
      omega
  | 2 =>
    have hc2 : readOnlyAnomalyHistory.commitPos 2 = some 7 := by decide
    rw [hc2, Option.some.injEq] at hc_w
    match t with
    | 0 | 1 | 2 =>
      simp only [roSnap] at hlt
      omega

/-- `readOnlyAnomalyHistory` satisfies operational Snapshot Isolation. -/
theorem readOnlyAnomalyHistory_snapshotIsolation : IsSnapshotIsolation readOnlyAnomalyHistory := by
  have hdisj : ∀ {t₁ t₂ : Fin 3} {k : Fin 2}, t₁ ≠ t₂ →
      readOnlyAnomalyHistory.WritesKey t₁ k → readOnlyAnomalyHistory.WritesKey t₂ k → False :=
    fun hne hw₁ hw₂ => disjoint_writes_of_all (by decide) hne hw₁ hw₂
  refine ⟨roSnap, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t _
    match t with
    | ⟨0, _⟩ => exact ⟨.read 0 1 .init 0, rfl, rfl⟩
    | ⟨1, _⟩ => exact ⟨.read 1 0 .init 0, rfl, rfl⟩
    | ⟨2, _⟩ => exact ⟨.read 2 0 .init 0, rfl, rfl⟩
  · intro t r k ver v _ hr
    have hchk : (List.range readOnlyAnomalyHistory.events.length).all (fun i =>
        match readOnlyAnomalyHistory.events[i]? with
        | some (.read tx _ _ _) => decide (roSnap tx ≤ i)
        | _ => true) = true := by decide
    have hr_lt : r < readOnlyAnomalyHistory.events.length := by
      by_contra h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hr
      cases hr
    have hm := List.all_eq_true.mp hchk r (List.mem_range.mpr hr_lt)
    simp only [hr, decide_eq_true_eq] at hm
    exact hm
  · intro k t₁ t₂ c₁ c₂ hw₁ hw₂ hc₁ hc₂ hlt
    have hne : t₁ ≠ t₂ := fun h => by
      subst h
      rw [hc₁] at hc₂
      cases hc₂
      omega
    exact (hdisj hne hw₁ hw₂).elim
  · intro t r k w v _ hr _
    have hchk : readOnlyAnomalyHistory.events.all (fun e =>
        match e with
        | .read tx key (.written wr) val => decide (tx = 2 ∧ key = 1 ∧ wr = 0 ∧ val = 20)
        | _ => true) = true := by decide
    have hm := List.all_eq_true.mp hchk (.read t k (.written w) v) (List.mem_of_getElem? hr)
    simp only [decide_eq_true_eq] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨4, by decide, by decide, 3, rfl, fun j v' hj => ?_⟩
    have hfin : (List.range readOnlyAnomalyHistory.events.length).all (fun i =>
        match readOnlyAnomalyHistory.events[i]? with
        | some (.write 0 1 _) => decide (i ≤ 3)
        | _ => true) = true := by decide
    have hj_lt : j < readOnlyAnomalyHistory.events.length := by
      by_contra h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj
      cases hj
    have hm' := List.all_eq_true.mp hfin j (List.mem_range.mpr hj_lt)
    simp only [hj, decide_eq_true_eq] at hm'
    exact hm'
  · intro t r k ver v w c_w _ hr _ hw hc_w hlt
    exact readOnlyAnomalyHistory_read_latest t r k ver v w c_w hr hw hc_w hlt
  · intro k t₁ t₂ _ _ hne hw₁ hw₂ _ _
    exact (hdisj hne hw₁ hw₂).elim

/-- **Fekete Read-Only Anomaly under Snapshot Isolation** ([FeketeEtAl2005]): there exists a
finite well-formed 3-transaction Snapshot Isolation history containing a committed read-only
transaction `t_ro` that participates in a `G2-item` DSG cycle, refuting `IsSerializable`. -/
theorem exists_snapshotIsolation_readOnlyAnomaly :
    ∃ (H : TxnHistory (Fin 3) (Fin 2) ℕ) (t_ro : Fin 3),
      H.WellFormed ∧ IsSnapshotIsolation H ∧
      H.Committed t_ro ∧ (∀ k, ¬ H.WritesKey t_ro k) ∧
      TransGen (DSGEdge H) t_ro t_ro ∧ ¬ IsSerializable H := by
  have hcom0 : readOnlyAnomalyHistory.Committed 0 := ⟨4, rfl⟩
  have hcom1 : readOnlyAnomalyHistory.Committed 1 := ⟨9, rfl⟩
  have hcom2 : readOnlyAnomalyHistory.Committed 2 := ⟨7, rfl⟩
  have hwr02 : WREdge readOnlyAnomalyHistory 0 2 :=
    ⟨hcom0, hcom2, by decide, 1, ⟨3, 20, rfl⟩, ⟨6, 20, rfl⟩⟩
  have hrw21 : RWEdge readOnlyAnomalyHistory 2 1 :=
    ⟨hcom2, hcom1, by decide, 0, .init, ⟨5, 0, rfl⟩, ⟨8, 11, rfl⟩, Nat.zero_lt_succ 1⟩
  have hrw10 : RWEdge readOnlyAnomalyHistory 1 0 :=
    ⟨hcom1, hcom0, by decide, 1, .init, ⟨2, 0, rfl⟩, ⟨3, 20, rfl⟩, Nat.zero_lt_succ 0⟩
  have hcyc : TransGen (DSGEdge readOnlyAnomalyHistory) 2 2 :=
    TransGen.head (Or.inr (Or.inr hrw21))
      (TransGen.head (Or.inr (Or.inr hrw10)) (TransGen.single (Or.inr (Or.inl hwr02))))
  exact ⟨readOnlyAnomalyHistory, 2, readOnlyAnomalyHistory_wellFormed,
    readOnlyAnomalyHistory_snapshotIsolation, hcom2, readOnlyAnomalyHistory_readOnly,
    hcyc, fun hser => hser.2.2 ⟨2, hcyc⟩⟩

/-! ### 4. Serializable but not Strict Serializable -/

/-- Stale-read history on 2 transactions and 1 key: `0` writes `x=1` and commits before `1` starts,
yet `1` reads the initial version `.init` (`0`). Its DSG contains only `1 —rw→ 0` (acyclic),
while `DSGEdge ∪ RealTimeOrder` has the 2-cycle `0 —RT→ 1 —rw→ 0`. -/
@[expose] def nonStrictSerializableHistory : TxnHistory (Fin 2) (Fin 1) ℕ where
  events :=
    [ .write 0 0 1,
      .commit 0,
      .read 1 0 .init 0,
      .commit 1 ]
  verOrder := finVerOrder

/-- `nonStrictSerializableHistory` is well-formed. -/
theorem nonStrictSerializableHistory_wellFormed : nonStrictSerializableHistory.WellFormed :=
  WellFormed.of_checkTraceWF_fin (by decide)

/-- `nonStrictSerializableHistory` is Serializable (`DSGEdge` has only `1 → 0`). -/
theorem nonStrictSerializableHistory_serializable :
    IsSerializable nonStrictSerializableHistory := by
  refine ⟨not_hasG1a_of_all (by decide), not_hasG1b_of_all (by decide), ?_⟩
  rw [not_hasG2Item_iff_acyclic]
  refine acyclic_of_rank (f := fun t : Fin 2 => 1 - t.val) fun t₁ t₂ he => ?_
  rcases he with ⟨_, _, hne, k, hw₁, hw₂, _⟩ | hwr | ⟨_, _, _, k, ver, hr, hw, _⟩
  · exact (disjoint_writes_of_all (by decide) hne hw₁ hw₂).elim
  · exact (not_wr_of_all (by decide) hwr).elim
  · rcases hr with ⟨i, v₁, hi⟩
    rcases hw with ⟨j, v₂, hj⟩
    have h1 : t₁ = 1 := by
      have hall : nonStrictSerializableHistory.events.all
          (fun e => match e with | .read tx _ _ _ => decide (tx = 1) | _ => true) = true := by
        decide
      simpa using List.all_eq_true.mp hall (.read t₁ k ver v₁) (List.mem_of_getElem? hi)
    have h2 : t₂ = 0 := by
      have hall : nonStrictSerializableHistory.events.all
          (fun e => match e with | .write tx _ _ => decide (tx = 0) | _ => true) = true := by
        decide
      simpa using List.all_eq_true.mp hall (.write t₂ k v₂) (List.mem_of_getElem? hj)
    subst h1
    subst h2
    decide

/-- **Strict separation (`Serializability ⊄ Strict Serializability`):** there exists a finite
well-formed history satisfying `IsSerializable` whose `DSGEdge ∪ RealTimeOrder` has a cycle,
refuting `IsStrictSerializable`. -/
theorem exists_serializable_not_strictSerializable :
    ∃ H : TxnHistory (Fin 2) (Fin 1) ℕ,
      H.WellFormed ∧ IsSerializable H ∧ ¬ IsStrictSerializable H := by
  have hrt : nonStrictSerializableHistory.RealTimeOrder 0 1 :=
    ⟨1, 2, by decide, by decide, by omega⟩
  have hrw : RWEdge nonStrictSerializableHistory 1 0 :=
    ⟨⟨3, rfl⟩, ⟨1, rfl⟩, by decide, 0, .init, ⟨2, 0, rfl⟩, ⟨0, 1, rfl⟩, Nat.zero_lt_succ 0⟩
  refine ⟨nonStrictSerializableHistory, nonStrictSerializableHistory_wellFormed,
    nonStrictSerializableHistory_serializable, fun hss => ?_⟩
  exact hss.2.2.irrefl 0
    (TransGen.head (Or.inr hrt) (TransGen.single (Or.inl (Or.inr (Or.inr hrw)))))

end Cslib.Distributed.Transactions
