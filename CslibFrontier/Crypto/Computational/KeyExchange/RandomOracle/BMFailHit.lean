/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BMFail

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Ring

/-!
# One-Step Hitting Factorization for Failure Events

This module provides unified (`party : Bool`) turn-by-turn query-hitting factorizations for
`ROMKeyAgreement.execPrefix` and `fullPrefixLaw`, factored out toward the Barak–Mahmoody '09
failure bound tracked at https://github.com/cslib-community/cslib-frontier/issues/13735:

* `execPrefix_succ_hit`: expresses the turn-`k` hitting probability of `party` on `S` against
  any fixed oracle `H` via `roFirstQueryProb`.
* `execPrefix_hit_eq`: lifts `execPrefix_succ_hit` to the full execution `execPrefix P P.rounds`
  marginalized onto good pairs `(vA, vB)` at turn `r`.
* `fiber_hit_of_execPrefix_eq`: averages any fixed-oracle hitting identity against `fullPrefixLaw`
  into sums against `realRunWithCacheProb`.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

namespace ROMKeyAgreement

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal

variable {Query Digest Msg Key : Type}

/-! ### Prefix Truncation, Extension, and Turn-Log Helpers -/

/-- Truncating `v.snoc s' L` back by one turn recovers `v`. -/
private theorem partyRun_truncate_snoc {P : ROMKeyAgreement Query Digest Msg Key} {party : Bool}
    {k : ℕ} {hk : k + 1 ≤ P.rounds}
    (v : PartyRun P party k (Nat.le_of_succ_le hk)) (s' : P.partyState party)
    (L : BoundedLog Query Digest (P.partyTurnBound party ⟨k, hk⟩)) :
    (v.snoc s' L).truncate (Nat.le_succ k) hk = v := by
  cases v
  simp only [PartyRun.truncate, PartyRun.snoc]
  refine congrArg₂ PartyRun.mk (funext fun i => ?_) (funext fun r => ?_)
  · exact Fin.snoc_castSucc (α := fun _ : Fin (k + 1 + 1) => P.partyState party) s' _ i
  · exact Fin.snoc_castSucc
      (α := fun r : Fin (k + 1) =>
        BoundedLog Query Digest (P.partyTurnBound party ⟨r.val, lt_of_lt_of_le r.isLt hk⟩))
      L _ r

/-- Truncating `extendRuns vA_k vB_k sp s' L` back by one turn recovers `(vA_k, vB_k)`. -/
private theorem extendRuns_truncate {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds}
    (vA_k : PartyRun P false k (Nat.le_of_succ_le hk))
    (vB_k : PartyRun P true k (Nat.le_of_succ_le hk))
    (sp : Bool) (s' : P.partyState sp)
    (L : BoundedLog Query Digest (P.partyTurnBound sp ⟨k, hk⟩)) :
    (extendRuns vA_k vB_k sp s' L).1.truncate (Nat.le_succ k) hk = vA_k ∧
      (extendRuns vA_k vB_k sp s' L).2.truncate (Nat.le_succ k) hk = vB_k := by
  cases sp <;> simp [extendRuns, partyRun_truncate_snoc]

/-- Queries issued by `party` on the final turn of a `(k + 1)`-turn prefix. -/
@[expose] def activeTurnQueries {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk1 : k + 1 ≤ P.rounds} (party : Bool) [DecidableEq Query]
    (vA : PartyRun P false (k + 1) hk1) (vB : PartyRun P true (k + 1) hk1) : Finset Query :=
  if party then roLogQueries (vB.log (Fin.last k)).entries
  else roLogQueries (vA.log (Fin.last k)).entries

/-- On `extendRuns vA_k vB_k party s' L`, `activeTurnQueries party` extracts `roLogQueries L`. -/
private theorem activeTurnQueries_extendRuns {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk1 : k + 1 ≤ P.rounds} (party : Bool) [DecidableEq Query]
    (vA_k : PartyRun P false k (Nat.le_of_succ_le hk1))
    (vB_k : PartyRun P true k (Nat.le_of_succ_le hk1))
    (s' : P.partyState party)
    (L : BoundedLog Query Digest (P.partyTurnBound party ⟨k, hk1⟩)) :
    activeTurnQueries party (extendRuns vA_k vB_k party s' L).1
        (extendRuns vA_k vB_k party s' L).2 =
      roLogQueries L.entries := by
  cases party <;> simp [activeTurnQueries, extendRuns, PartyRun.snoc, Fin.snoc_last]

/-! ### One-Step Hitting Factorization -/

/-- Split a sum over full transcripts extending `T_k` by the next message `m : Msg`. -/
private theorem sum_fullTranscript_split_msg (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Msg] {k : ℕ} (hk : k + 1 ≤ P.rounds) (T_k : Fin k → Msg)
    (f : (Fin P.rounds → Msg) → ℝ) :
    open scoped Classical in
    (∑ T : Fin P.rounds → Msg,
      if truncateTranscript (Nat.le_of_succ_le hk) T = T_k then f T else 0) =
    ∑ m : Msg, ∑ T : Fin P.rounds → Msg,
      if truncateTranscript hk T = Fin.snoc T_k m then f T else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_eq_single (T ⟨k, hk⟩)]
  · have hiff : truncateTranscript hk T = Fin.snoc T_k (T ⟨k, hk⟩) ↔
        truncateTranscript (Nat.le_of_succ_le hk) T = T_k := by
      constructor
      · intro h
        ext i
        simpa [truncateTranscript, Fin.snoc_castSucc] using congrFun h i.castSucc
      · intro h
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [truncateTranscript, Fin.snoc_last]
        · simpa [truncateTranscript, Fin.snoc_castSucc] using congrFun h j
    simp only [hiff]
  · intro m _ hne
    have hnot : truncateTranscript hk T ≠ Fin.snoc T_k m := fun h =>
      hne (by simpa [truncateTranscript, Fin.snoc_last] using (congrFun h (Fin.last k)).symm)
    simp [hnot]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Splitting a sum over length-`(k + 1)` transcripts with fixed `Fin.init = T_k` by last message.
-/
private theorem sum_transcript_init_eq {k : ℕ} [Fintype Msg]
    (T_k : Fin k → Msg) (f : (Fin (k + 1) → Msg) → ℝ) :
    open scoped Classical in
    (∑ T1 : Fin (k + 1) → Msg, if Fin.init T1 = T_k then f T1 else 0) =
      ∑ m : Msg, f (Fin.snoc T_k m) := by
  classical
  have h1 : ∀ T1 : Fin (k + 1) → Msg,
      (if Fin.init T1 = T_k then f T1 else 0) =
        ∑ m : Msg, if T1 = Fin.snoc T_k m then f T1 else 0 := fun T1 => by
    rw [Finset.sum_eq_single (T1 (Fin.last k))]
    · have hiff : Fin.init T1 = T_k ↔ T1 = Fin.snoc T_k (T1 (Fin.last k)) :=
        ⟨fun h => h ▸ (Fin.snoc_init_self T1).symm, fun h => by rw [h, Fin.init_snoc]⟩
      simp [hiff]
    · intro m _ hne
      have hnot : T1 ≠ Fin.snoc T_k m := fun h =>
        hne (by simpa [Fin.snoc_last] using (congrFun h (Fin.last k)).symm)
      simp [hnot]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single (Fin.snoc T_k m)]
  · simp
  · intro _ _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Rewrite a turn-`k + 1` indicator sum over `(m, vA1, vB1)` via `toOuterMeasure`. -/
private theorem execPrefix_succ_event_toOuterMeasure (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [Fintype Digest] [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk1 : k + 1 ≤ P.rounds) (H : Query → Digest)
    (T_k : Fin k → Msg) (vA_k : PartyRun P false k (Nat.le_of_succ_le hk1))
    (vB_k : PartyRun P true k (Nat.le_of_succ_le hk1))
    (Q : PartyRun P false (k + 1) hk1 → PartyRun P true (k + 1) hk1 → Prop) :
    open scoped Classical in
    (∑ m : Msg, ∑ vA1 : PartyRun P false (k + 1) hk1, ∑ vB1 : PartyRun P true (k + 1) hk1,
      if vA1.truncate (Nat.le_succ k) hk1 = vA_k ∧
          vB1.truncate (Nat.le_succ k) hk1 = vB_k ∧ Q vA1 vB1 then
        (execPrefix P (k + 1) hk1 H (Fin.snoc T_k m, vA1, vB1)).toReal else 0) =
    ((execPrefix P (k + 1) hk1 H).toOuterMeasure
      {y | Fin.init y.1 = T_k ∧ y.2.1.truncate (Nat.le_succ k) hk1 = vA_k ∧
        y.2.2.truncate (Nat.le_succ k) hk1 = vB_k ∧ Q y.2.1 y.2.2}).toReal := by
  classical
  have hsum := sum_transcript_init_eq T_k fun T1 => ∑ vA1, ∑ vB1,
    if vA1.truncate (Nat.le_succ k) hk1 = vA_k ∧
        vB1.truncate (Nat.le_succ k) hk1 = vB_k ∧ Q vA1 vB1 then
      (execPrefix P (k + 1) hk1 H (T1, vA1, vB1)).toReal else 0
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by congr 1).trans (hsum.symm.trans
    (Finset.sum_congr rfl fun T1 _ => ?_))
  rw [Fintype.sum_prod_type]
  by_cases hT : Fin.init T1 = T_k
  · simp only [hT, Set.mem_ofPred_eq, true_and, ↓reduceIte]
  · simp [hT]

/-- Off-diagonal terms in the `execPrefix` bind vanish when `y ≠ (T_k, vA_k, vB_k)`. -/
private theorem execPrefix_succ_offdiag_zero (P : ROMKeyAgreement Query Digest Msg Key)
    {k : ℕ} {hk1 : k + 1 ≤ P.rounds}
    {T_k : Fin k → Msg} {vA_k : PartyRun P false k (Nat.le_of_succ_le hk1)}
    {vB_k : PartyRun P true k (Nat.le_of_succ_le hk1)}
    {Q : PartyRun P false (k + 1) hk1 → PartyRun P true (k + 1) hk1 → Prop}
    {y : (Fin k → Msg) × PartyRun P false k (Nat.le_of_succ_le hk1) ×
      PartyRun P true k (Nat.le_of_succ_le hk1)}
    (hne : y ≠ (T_k, vA_k, vB_k)) {α : Type*} (μ : PMF α)
    (f : α → (Fin (k + 1) → Msg) × PartyRun P false (k + 1) hk1 × PartyRun P true (k + 1) hk1)
    (hinit : ∀ p, Fin.init (f p).1 = y.1 ∧
      (f p).2.1.truncate (Nat.le_succ k) hk1 = y.2.1 ∧
      (f p).2.2.truncate (Nat.le_succ k) hk1 = y.2.2) :
    (μ.map f).toOuterMeasure
      {z | Fin.init z.1 = T_k ∧ z.2.1.truncate (Nat.le_succ k) hk1 = vA_k ∧
        z.2.2.truncate (Nat.le_succ k) hk1 = vB_k ∧ Q z.2.1 z.2.2} = 0 := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
  intro p
  have hnot : ¬ (y.1 = T_k ∧ y.2.1 = vA_k ∧ y.2.2 = vB_k) := fun ⟨h1, h2, h3⟩ =>
    hne (Prod.ext h1 (Prod.ext h2 h3))
  rw [Set.indicator_apply_eq_zero]
  rintro ⟨h1, h2, h3, _⟩
  have ⟨i1, i2, i3⟩ := hinit p
  rw [i1] at h1
  rw [i2] at h2
  rw [i3] at h3
  exact absurd ⟨h1, h2, h3⟩ hnot

/-- Unified one-step hitting probability for `party` on turn `r = ⟨k, hk1⟩`. -/
theorem execPrefix_succ_hit (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (party : Bool) (k : ℕ) (hk1 : k + 1 ≤ P.rounds) (hsp : P.speaker ⟨k, hk1⟩ = party)
    (hb1 : P.stepBound ⟨k, hk1⟩ ≤ 1) (H : Query → Digest)
    (T_k : Fin k → Msg) (vA_k : PartyRun P false k (Nat.le_of_succ_le hk1))
    (vB_k : PartyRun P true k (Nat.le_of_succ_le hk1)) (S : Finset Query) :
    open scoped Classical in
    (∑ m : Msg, ∑ vA1 : PartyRun P false (k + 1) hk1, ∑ vB1 : PartyRun P true (k + 1) hk1,
      if vA1.truncate (Nat.le_succ k) hk1 = vA_k ∧
          vB1.truncate (Nat.le_succ k) hk1 = vB_k ∧
          (∃ q ∈ activeTurnQueries party vA1 vB1, q ∈ S) then
        (execPrefix P (k + 1) hk1 H (Fin.snoc T_k m, vA1, vB1)).toReal else 0) =
    (execPrefix P k (Nat.le_of_succ_le hk1) H (T_k, vA_k, vB_k)).toReal *
      ∑ q ∈ S, (roFirstQueryProb (P.partyStep party ⟨k, hk1⟩
        (activeState vA_k vB_k party) (List.ofFn T_k)) q).toReal := by
  classical
  have hLHS : (∑ m : Msg, ∑ vA1 : PartyRun P false (k + 1) hk1,
      ∑ vB1 : PartyRun P true (k + 1) hk1,
        if vA1.truncate (Nat.le_succ k) hk1 = vA_k ∧
            vB1.truncate (Nat.le_succ k) hk1 = vB_k ∧
            (∃ q ∈ activeTurnQueries party vA1 vB1, q ∈ S) then
          (execPrefix P (k + 1) hk1 H (Fin.snoc T_k m, vA1, vB1)).toReal else 0) =
      ((execPrefix P (k + 1) hk1 H).toOuterMeasure
        {y | Fin.init y.1 = T_k ∧ y.2.1.truncate (Nat.le_succ k) hk1 = vA_k ∧
          y.2.2.truncate (Nat.le_succ k) hk1 = vB_k ∧
          ∃ q ∈ activeTurnQueries party y.2.1 y.2.2, q ∈ S}).toReal :=
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by congr 1).trans
      (execPrefix_succ_event_toOuterMeasure P k hk1 H T_k vA_k vB_k
        (fun vA1 vB1 => ∃ q ∈ activeTurnQueries party vA1 vB1, q ∈ S))
  have hstepB : (P.partyStep party ⟨k, hk1⟩
      (activeState vA_k vB_k party) (List.ofFn T_k)).IsQueryBounded (P.stepBound ⟨k, hk1⟩) := by
    cases party with
    | false => exact P.aliceStep_bounded ⟨k, hk1⟩ _ _ hsp
    | true => exact P.bobStep_bounded ⟨k, hk1⟩ _ _ hsp
  subst hsp
  rw [hLHS, execPrefix, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    Finset.sum_eq_single (T_k, vA_k, vB_k)]
  · simp only [PMF.toOuterMeasure_map_apply, ENNReal.toReal_mul]
    congr 1
    refine Eq.trans ?_ (eval_runLog_hit_toReal_of_isQueryBounded_le_one H hstepB hb1 S)
    congr 1
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun p => ?_
    by_cases hmem : p ∈ (ProbComp.eval ((P.partyStep (P.speaker ⟨k, hk1⟩) ⟨k, hk1⟩
        (activeState vA_k vB_k (P.speaker ⟨k, hk1⟩)) (List.ofFn T_k)).runLog
        fun q => pure (H q))).support
    · have hlen : p.2.length ≤ P.partyTurnBound (P.speaker ⟨k, hk1⟩) ⟨k, hk1⟩ := by
        simpa [partyTurnBound] using hstepB.length_runLog_le _ _ hmem
      simp [Set.indicator_apply, Fin.init_snoc, extendRuns_truncate, activeTurnQueries_extendRuns,
        hlen]
    · simp [Set.indicator_apply, (PMF.apply_eq_zero_iff _ _).mpr hmem]
  · intro y _ hne
    rw [execPrefix_succ_offdiag_zero P hne
      (Q := fun vA1 vB1 =>
        ∃ q ∈ activeTurnQueries (P.speaker ⟨k, hk1⟩) vA1 vB1, q ∈ S)]
    · exact mul_zero _
    · intro p
      exact ⟨Fin.init_snoc _ _, extendRuns_truncate y.2.1 y.2.2 _ _ _⟩
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Reindex a 5-fold finite sum by moving the inner two indices to the outside. -/
private theorem sum5_swap_32 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] (f : α → β → γ → δ → ε → ℝ) :
    (∑ m, ∑ a, ∑ b, ∑ c, ∑ d, f m a b c d) = ∑ c, ∑ d, ∑ m, ∑ a, ∑ b, f m a b c d := by
  have h1 : ∀ m a, (∑ b, ∑ c, ∑ d, f m a b c d) = ∑ c, ∑ d, ∑ b, f m a b c d := fun _ _ => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h2 : ∀ m, (∑ a, ∑ c, ∑ d, ∑ b, f m a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f m a b c d :=
    fun _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Expand an indicator on `(vA1, vB1)` by grouping over their `(r.1)`-turn truncations. -/
private theorem execPrefix_hit_indicator_group (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (E : ROCache Query Digest)
    (Q : PartyRun P false (r.val + 1) r.isLt → PartyRun P true (r.val + 1) r.isLt → Prop)
    (w : ℝ) (vA1 : PartyRun P false (r.val + 1) r.isLt)
    (vB1 : PartyRun P true (r.val + 1) r.isLt) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.isLt
    w * (if ¬ HasIntersection (vA1.truncate (Nat.le_succ r.val) r.isLt).queries
        (vB1.truncate (Nat.le_succ r.val) r.isLt).queries (roCacheDom E) ∧ Q vA1 vB1
        then (1 : ℝ) else 0) =
      ∑ vA : PartyRun P false r.val hk, ∑ vB : PartyRun P true r.val hk,
        if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
          if vA1.truncate (Nat.le_succ r.val) r.isLt = vA ∧
              vB1.truncate (Nat.le_succ r.val) r.isLt = vB ∧ Q vA1 vB1 then w else 0
        else 0 := by
  classical
  intro hk
  rw [Finset.sum_eq_single (vA1.truncate (Nat.le_succ r.val) r.isLt)]
  · rw [Finset.sum_eq_single (vB1.truncate (Nat.le_succ r.val) r.isLt)]
    · by_cases hG : HasIntersection (vA1.truncate (Nat.le_succ r.val) r.isLt).queries
          (vB1.truncate (Nat.le_succ r.val) r.isLt).queries (roCacheDom E) <;> simp [hG]
    · intro vB _ hne
      by_cases hG : HasIntersection (vA1.truncate (Nat.le_succ r.val) r.isLt).queries
          vB.queries (roCacheDom E) <;> simp [hG, Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro vA _ hne
    refine Finset.sum_eq_zero fun vB _ => ?_
    by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E) <;> simp [hG, Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Marginalize a turn-`r` full-execution event onto pairs `(vA, vB)` at turn `r.val`. -/
private theorem execPrefix_hit_marginal_group (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (H : Query → Digest) (T_k : Fin r.val → Msg) (E : ROCache Query Digest)
    (Q : PartyRun P false (r.val + 1) r.isLt → PartyRun P true (r.val + 1) r.isLt → Prop) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.isLt
    (∑ T : Fin P.rounds → Msg, ∑ vA : PartyRun P false P.rounds le_rfl,
      ∑ vB : PartyRun P true P.rounds le_rfl,
        if truncateTranscript hk T = T_k ∧
            ¬ HasIntersection (vA.truncate hk le_rfl).queries
              (vB.truncate hk le_rfl).queries (roCacheDom E) ∧
            Q (vA.truncate r.isLt le_rfl) (vB.truncate r.isLt le_rfl) then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0) =
    ∑ vA : PartyRun P false r.val hk, ∑ vB : PartyRun P true r.val hk,
      if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
        ∑ m : Msg, ∑ vA1 : PartyRun P false (r.val + 1) r.isLt,
          ∑ vB1 : PartyRun P true (r.val + 1) r.isLt,
            if vA1.truncate (Nat.le_succ r.val) r.isLt = vA ∧
                vB1.truncate (Nat.le_succ r.val) r.isLt = vB ∧ Q vA1 vB1 then
              (execPrefix P (r.val + 1) r.isLt H (Fin.snoc T_k m, vA1, vB1)).toReal else 0
      else 0 := by
  classical
  intro hk
  let g : PartyRun P false (r.val + 1) r.isLt → PartyRun P true (r.val + 1) r.isLt → ℝ :=
    fun vA1 vB1 =>
      if ¬ HasIntersection (vA1.truncate (Nat.le_succ r.val) r.isLt).queries
          (vB1.truncate (Nat.le_succ r.val) r.isLt).queries (roCacheDom E) ∧ Q vA1 vB1 then 1
      else 0
  have h1 : (∑ T, ∑ vA, ∑ vB, if truncateTranscript hk T = T_k ∧
        ¬ HasIntersection (vA.truncate hk le_rfl).queries
          (vB.truncate hk le_rfl).queries (roCacheDom E) ∧
        Q (vA.truncate r.isLt le_rfl) (vB.truncate r.isLt le_rfl) then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0) =
      ∑ m : Msg, ∑ vA1 : PartyRun P false (r.val + 1) r.isLt,
        ∑ vB1 : PartyRun P true (r.val + 1) r.isLt,
          (execPrefix P (r.val + 1) r.isLt H (Fin.snoc T_k m, vA1, vB1)).toReal * g vA1 vB1 := by
    have hs := sum_fullTranscript_split_msg P r.isLt T_k (fun T => ∑ vA, ∑ vB,
      (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal *
        g (vA.truncate r.isLt le_rfl) (vB.truncate r.isLt le_rfl))
    refine (Finset.sum_congr rfl fun T _ => ?_).trans
      (hs.trans (Finset.sum_congr rfl fun m _ => ?_))
    · by_cases hT : truncateTranscript hk T = T_k
      · simp only [hT, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun vA _ => Finset.sum_congr rfl fun vB _ => ?_
        have hAeq : (vA.truncate r.isLt le_rfl).truncate (Nat.le_succ r.val) r.isLt =
            vA.truncate hk le_rfl := rfl
        have hBeq : (vB.truncate r.isLt le_rfl).truncate (Nat.le_succ r.val) r.isLt =
            vB.truncate hk le_rfl := rfl
        simp only [g, hAeq, hBeq]
        split_ifs <;> ring
      · simp [hT]
    · rw [← execPrefix_marginal_sum P (r.val + 1) r.isLt H (Fin.snoc T_k m) g]
      exact Finset.sum_congr rfl fun T _ => by
        by_cases hT : truncateTranscript r.isLt T = Fin.snoc T_k m <;> simp [hT]
  rw [h1]
  simp_rw [g, execPrefix_hit_indicator_group P r E Q]
  rw [sum5_swap_32]
  refine Finset.sum_congr rfl fun vA _ => Finset.sum_congr rfl fun vB _ => ?_
  by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E) <;> simp [hG]

/-- Unified fixed-oracle marginalization of a turn-`r` hit onto `(vA_k, vB_k)`. -/
theorem execPrefix_hit_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (party : Bool) (r : Fin P.rounds) (hsp : P.speaker r = party) (hb1 : P.stepBound r ≤ 1)
    (H : Query → Digest) (T_k : Fin r.val → Msg) (E : ROCache Query Digest) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.isLt
    let S := fun (vA : PartyRun P false r.val hk) (vB : PartyRun P true r.val hk) =>
      if party then vA.queries \ roCacheDom E else vB.queries \ roCacheDom E
    (∑ T : Fin P.rounds → Msg, ∑ vA : PartyRun P false P.rounds le_rfl,
      ∑ vB : PartyRun P true P.rounds le_rfl,
        if truncateTranscript hk T = T_k ∧
            ¬ HasIntersection (vA.truncate hk le_rfl).queries
              (vB.truncate hk le_rfl).queries (roCacheDom E) ∧
            (∃ q ∈ activeTurnQueries party (vA.truncate r.isLt le_rfl)
              (vB.truncate r.isLt le_rfl),
              q ∈ S (vA.truncate hk le_rfl) (vB.truncate hk le_rfl)) then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0) =
    ∑ vA : PartyRun P false r.val hk, ∑ vB : PartyRun P true r.val hk,
      if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
        (execPrefix P r.val hk H (T_k, vA, vB)).toReal *
          ∑ q ∈ S vA vB, (roFirstQueryProb (P.partyStep party r
            (activeState vA vB party) (List.ofFn T_k)) q).toReal
      else 0 := by
  classical
  intro hk S
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by congr 1).trans
    ((execPrefix_hit_marginal_group P r H T_k E (fun vA1 vB1 =>
      ∃ q ∈ activeTurnQueries party vA1 vB1,
        q ∈ S (vA1.truncate (Nat.le_succ r.val) r.isLt)
          (vB1.truncate (Nat.le_succ r.val) r.isLt))).trans ?_)
  refine Finset.sum_congr rfl fun vA _ => Finset.sum_congr rfl fun vB _ => ?_
  by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E)
  · simp [hG]
  · simp only [hG, not_false_eq_true, ↓reduceIte]
    rw [← execPrefix_succ_hit P party r.val r.isLt hsp hb1 H T_k vA vB (S vA vB)]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun vA1 _ =>
      Finset.sum_congr rfl fun vB1 _ => ?_
    by_cases hA : vA1.truncate (Nat.le_succ r.val) r.isLt = vA <;>
      by_cases hB : vB1.truncate (Nat.le_succ r.val) r.isLt = vB <;>
      simp [hA, hB]

/-- Express `realRunWithCacheProb` as a sum over oracles `H` agreeing with `E`. -/
private theorem realRunWithCacheProb_eq_sum_oracle (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Finite Msg] [Finite P.StateA] [Finite P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg)
    (vA : PartyRun P false k hk) (vB : PartyRun P true k hk) :
    open scoped Classical in
    (∑ H : Query → Digest, if roAgreesCache H E then
        (PMF.uniformOfFintype (Query → Digest) H).toReal *
          (execPrefix P k hk H (T_k, vA, vB)).toReal
      else 0) =
    realRunWithCacheProb P k hk E T_k vA vB := by
  classical
  have := Fintype.ofFinite Msg
  have := Fintype.ofFinite P.StateA
  have := Fintype.ofFinite P.StateB
  unfold realRunWithCacheProb
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_eq_single (T_k, vA, vB)]
  · simp only [Set.mem_ofPred_eq, and_true, fullPrefixLaw,
      Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
  · intro y _ hy
    simp [hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Pull `(PMF.uniformOfFintype (Query → Digest) H).toReal` out of a fixed-oracle sum. -/
private theorem fullPrefixLaw_fixed_oracle_pull (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (H : Query → Digest)
    (Q : (Fin P.rounds → Msg) → PartyRun P false P.rounds le_rfl →
      PartyRun P true P.rounds le_rfl → Prop)
    [∀ T vA vB, Decidable (Q T vA vB)] :
    (∑ T, ∑ vA, ∑ vB, if Q T vA vB then
        (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0) =
      (PMF.uniformOfFintype (Query → Digest) H).toReal *
        ∑ T, ∑ vA, ∑ vB, if Q T vA vB then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0 := by
  simp_rw [Finset.mul_sum, fullPrefixLaw, Cslib.Probability.PMF.bind_map_prodMk_apply,
    ENNReal.toReal_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

open scoped Classical in
/-- Lift a fixed-oracle turn-`r` hitting identity to an expectation over `fullPrefixLaw`. -/
theorem fiber_hit_of_execPrefix_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (T_k : Fin r.val → Msg) (E : ROCache Query Digest)
    (Q : PartyRun P false P.rounds le_rfl → PartyRun P true P.rounds le_rfl → Prop)
    (f : PartyRun P false r.val (Nat.le_of_lt r.isLt) →
      PartyRun P true r.val (Nat.le_of_lt r.isLt) → ℝ)
    (hExec : ∀ H : Query → Digest,
      (∑ T : Fin P.rounds → Msg, ∑ vA : PartyRun P false P.rounds le_rfl,
        ∑ vB : PartyRun P true P.rounds le_rfl,
          if truncateTranscript (Nat.le_of_lt r.isLt) T = T_k ∧
              ¬ HasIntersection (vA.truncate (Nat.le_of_lt r.isLt) le_rfl).queries
                (vB.truncate (Nat.le_of_lt r.isLt) le_rfl).queries (roCacheDom E) ∧ Q vA vB then
            (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0) =
      ∑ vA : PartyRun P false r.val (Nat.le_of_lt r.isLt),
        ∑ vB : PartyRun P true r.val (Nat.le_of_lt r.isLt),
          if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
            (execPrefix P r.val (Nat.le_of_lt r.isLt) H (T_k, vA, vB)).toReal * f vA vB else 0) :
    let hk := Nat.le_of_lt r.isLt
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      open Classical in
      if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧
          ¬ HasIntersection (vA.truncate hk le_rfl).queries
            (vB.truncate hk le_rfl).queries (roCacheDom E) ∧ Q vA vB then
        (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) =
    ∑ vA : PartyRun P false r.val hk, ∑ vB : PartyRun P true r.val hk,
      if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
        realRunWithCacheProb P r.val hk E T_k vA vB * f vA vB else 0 := by
  intro hk
  simp only [Fintype.sum_prod_type]
  have hH (H : Query → Digest) :
      (∑ T, ∑ vA, ∑ vB, if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧
          ¬ HasIntersection (vA.truncate hk le_rfl).queries
            (vB.truncate hk le_rfl).queries (roCacheDom E) ∧ Q vA vB then
        (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0) =
      ∑ vA : PartyRun P false r.val hk, ∑ vB : PartyRun P true r.val hk,
        if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
          (if roAgreesCache H E then (PMF.uniformOfFintype (Query → Digest) H).toReal *
            (execPrefix P r.val hk H (T_k, vA, vB)).toReal else 0) * f vA vB else 0 := by
    by_cases hAg : roAgreesCache H E
    · simp only [hAg, true_and, ↓reduceIte]
      rw [fullPrefixLaw_fixed_oracle_pull P H, hExec H, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).trans
        (Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring)
    · simp [hAg]
  rw [Finset.sum_congr rfl fun H _ => (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      dsimp only).trans (hH H),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun vA _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun vB _ => ?_)
  by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E)
  · simp [hG]
  · simp only [hG, not_false_eq_true, ↓reduceIte, ← Finset.sum_mul,
      realRunWithCacheProb_eq_sum_oracle]

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
