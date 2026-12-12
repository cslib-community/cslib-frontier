/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BipartiteGraph
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.HeavyQuery

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barak–Mahmoody Good-Views Graph Factorization and Independent-Intersection Bound

This module develops prefix marginalization, good-views bipartite graph factorization, and the
independent-intersection bound on non-heavy positive good-views fibers toward the Barak–Mahmoody
'09 multi-round random-oracle attack tracked at
https://github.com/cslib-community/cslib-frontier/issues/13735:

1. **Seminormal Protocols and Prefix Marginalization**: `IsSeminormal` (`∀ r, P.stepBound r ≤ 1`),
   `execPrefix_truncate_fiber`, `execPrefix_marginal_sum`, and `prefix_fiber_eq_realRun_sum`.
2. **Good-Views Prefix Weights and Graph Factorization**: `bmPrefixGoodProb`,
   `bmPrefixGoodQueryProb`, `bmPrefixGoodProb_eq_graph`, and `bmGood_side_query_sum_le`.
3. **Unified Non-Adjacency and Independent-Intersection Bound** (`bmGood_indepIntersection_le`):
   applying `bmGraph_minDegree_ge` with a single `party : Bool` non-adjacency lemma shows that on
   any non-heavy positive-good-mass fiber `(E, T)`, every `vB` has
   `indepIntersectionCondProb P E T vB ≤ 2 * P.totalBudget * δ`.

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

/-- A protocol is in seminormal form if at most one oracle query is made in each turn. -/
@[expose] def IsSeminormal (P : ROMKeyAgreement Query Digest Msg Key) : Prop :=
  ∀ r : Fin P.rounds, P.stepBound r ≤ 1

/-! ### Prefix Marginalization and Good-Views Graph Weights -/

/-- Single-fiber marginalization of `execPrefix P P.rounds` onto `(T_k, vA, vB)`. -/
theorem execPrefix_truncate_fiber (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [Fintype Digest] [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (H : Query → Digest) (T_k : Fin k → Msg)
    (vA : PartyRun P false k hk) (vB : PartyRun P true k hk) :
    open scoped Classical in
    (∑ T : Fin P.rounds → Msg, ∑ vA' : PartyRun P false P.rounds le_rfl,
      ∑ vB' : PartyRun P true P.rounds le_rfl,
        if truncateTranscript hk T = T_k ∧ vA'.truncate hk le_rfl = vA ∧
            vB'.truncate hk le_rfl = vB then
          (execPrefix P P.rounds le_rfl H (T, vA', vB')).toReal else 0) =
      (execPrefix P k hk H (T_k, vA, vB)).toReal := by
  classical
  have heq := congrArg (fun p => (p (T_k, vA, vB)).toReal) (map_truncate_execPrefix P hk le_rfl H)
  rw [Cslib.Probability.PMF.map_apply_toReal] at heq
  simp only [Fintype.sum_prod_type] at heq
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_).trans heq
  simp only [Prod.mk.injEq]
  congr 1
  exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩⟩

/-- Fixed-oracle marginalization of `execPrefix P P.rounds` onto `(T_k, vA, vB)`. -/
theorem execPrefix_marginal_sum (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [Fintype Digest] [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (H : Query → Digest) (T_k : Fin k → Msg)
    (g : PartyRun P false k hk → PartyRun P true k hk → ℝ) :
    open scoped Classical in
    (∑ T : Fin P.rounds → Msg, ∑ vA : PartyRun P false P.rounds le_rfl,
      ∑ vB : PartyRun P true P.rounds le_rfl,
        if truncateTranscript hk T = T_k then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal *
            g (vA.truncate hk le_rfl) (vB.truncate hk le_rfl)
        else 0) =
    ∑ vA : PartyRun P false k hk, ∑ vB : PartyRun P true k hk,
      (execPrefix P k hk H (T_k, vA, vB)).toReal * g vA vB := by
  classical
  have hexpand : ∀ (T : Fin P.rounds → Msg) (vA' : PartyRun P false P.rounds le_rfl)
      (vB' : PartyRun P true P.rounds le_rfl),
      (if truncateTranscript hk T = T_k then
        (execPrefix P P.rounds le_rfl H (T, vA', vB')).toReal *
          g (vA'.truncate hk le_rfl) (vB'.truncate hk le_rfl) else 0) =
      ∑ vA : PartyRun P false k hk, ∑ vB : PartyRun P true k hk,
        if truncateTranscript hk T = T_k ∧ vA'.truncate hk le_rfl = vA ∧
            vB'.truncate hk le_rfl = vB then
          (execPrefix P P.rounds le_rfl H (T, vA', vB')).toReal * g vA vB else 0 := by
    intro T vA' vB'
    rw [Finset.sum_eq_single (vA'.truncate hk le_rfl)]
    · rw [Finset.sum_eq_single (vB'.truncate hk le_rfl)]
      · by_cases hT : truncateTranscript hk T = T_k
        · simp [hT]
        · simp only [hT, false_and, ↓reduceIte]
      · intro _ _ hne
        simp [Ne.symm hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro _ _ hne
      exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hexpand]
  have hswap : ∀ (f : (Fin P.rounds → Msg) → PartyRun P false P.rounds le_rfl →
      PartyRun P true P.rounds le_rfl → PartyRun P false k hk → PartyRun P true k hk → ℝ),
      (∑ T, ∑ vA', ∑ vB', ∑ vA, ∑ vB, f T vA' vB' vA vB) =
      ∑ vA, ∑ vB, ∑ T, ∑ vA', ∑ vB', f T vA' vB' vA vB := fun f => by
    have h1 : ∀ T vA', (∑ vB', ∑ vA, ∑ vB, f T vA' vB' vA vB) =
        ∑ vA, ∑ vB, ∑ vB', f T vA' vB' vA vB := fun T vA' => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have h2 : ∀ T, (∑ vA', ∑ vA, ∑ vB, ∑ vB', f T vA' vB' vA vB) =
        ∑ vA, ∑ vB, ∑ vA', ∑ vB', f T vA' vB' vA vB := fun T => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun vA _ => Finset.sum_congr rfl fun vB _ => ?_
  rw [← execPrefix_truncate_fiber P k hk H T_k vA vB, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

/-- Prefix fiber marginalization: any prefix-level observable `g` on `(E, T_k)` averages against
`realRunWithCacheProb P k hk E T_k vA vB`. -/
theorem prefix_fiber_eq_realRun_sum (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg) (E : ROCache Query Digest)
    (g : PartyRun P false k hk → PartyRun P true k hk → ℝ) :
    open scoped Classical in
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      if roAgreesCache H E ∧ truncateTranscript hk T = T_k then
        (fullPrefixLaw P P.rounds le_rfl x).toReal *
          g (vA.truncate hk le_rfl) (vB.truncate hk le_rfl) else 0) =
    ∑ vA : PartyRun P false k hk, ∑ vB : PartyRun P true k hk,
      realRunWithCacheProb P k hk E T_k vA vB * g vA vB := by
  classical
  simp only [Fintype.sum_prod_type]
  have hH (H : Query → Digest) :
      (∑ T, ∑ vA', ∑ vB', if roAgreesCache H E ∧ truncateTranscript hk T = T_k then
        (fullPrefixLaw P P.rounds le_rfl (H, T, vA', vB')).toReal *
          g (vA'.truncate hk le_rfl) (vB'.truncate hk le_rfl) else 0) =
      ∑ vA : PartyRun P false k hk, ∑ vB : PartyRun P true k hk,
        if roAgreesCache H E then (PMF.uniformOfFintype (Query → Digest) H).toReal *
          (execPrefix P k hk H (T_k, vA, vB)).toReal * g vA vB else 0 := by
    by_cases hE : roAgreesCache H E
    · simp only [hE, true_and, ↓reduceIte]
      have hpull : (∑ T, ∑ vA', ∑ vB', if truncateTranscript hk T = T_k then
          (fullPrefixLaw P P.rounds le_rfl (H, T, vA', vB')).toReal *
            g (vA'.truncate hk le_rfl) (vB'.truncate hk le_rfl) else 0) =
          (PMF.uniformOfFintype (Query → Digest) H).toReal *
            ∑ T, ∑ vA', ∑ vB', if truncateTranscript hk T = T_k then
              (execPrefix P P.rounds le_rfl H (T, vA', vB')).toReal *
                g (vA'.truncate hk le_rfl) (vB'.truncate hk le_rfl) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        simp only [fullPrefixLaw, Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
        split_ifs <;> ring
      rw [hpull, execPrefix_marginal_sum P k hk H T_k g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp [hE]
  simp_rw [hH]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun vA _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun vB _ => ?_
  unfold realRunWithCacheProb
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_eq_single (T_k, vA, vB)]
  · simp only [Set.mem_ofPred_eq, and_true, fullPrefixLaw,
      Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
    split_ifs <;> ring
  · intro y _ hy
    simp [hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Total probability of good (intersection-free outside `E`) runs on prefix fiber `(E, T_k)`. -/
@[expose] noncomputable def bmPrefixGoodProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) : ℝ :=
  ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
    let (H, T, vA, vB) := x
    open Classical in
    if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧
        ¬ HasIntersection (vA.truncate hk le_rfl).queries
            (vB.truncate hk le_rfl).queries (roCacheDom E) then
      (fullPrefixLaw P P.rounds le_rfl x).toReal else 0

/-- Total probability of good runs on prefix fiber `(E, T_k)` in which `q` was queried by Alice or
Bob through turn `k`. -/
@[expose] noncomputable def bmPrefixGoodQueryProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) (q : Query) : ℝ :=
  ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
    let (H, T, vA, vB) := x
    open Classical in
    if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧
        ¬ HasIntersection (vA.truncate hk le_rfl).queries
            (vB.truncate hk le_rfl).queries (roCacheDom E) ∧
        q ∈ (vA.truncate hk le_rfl).queries ∪ (vB.truncate hk le_rfl).queries then
      (fullPrefixLaw P P.rounds le_rfl x).toReal else 0

/-- `bmPrefixGoodProb` is nonnegative and bounded by `realPrefixCacheProb`. -/
theorem bmPrefixGoodProb_bounds (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) :
    0 ≤ bmPrefixGoodProb P k hk E T_k ∧
      bmPrefixGoodProb P k hk E T_k ≤ realPrefixCacheProb P k hk E T_k := by
  classical
  refine ⟨Finset.sum_nonneg fun ⟨_, _, _, _⟩ _ => by
      dsimp only; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl],
    Finset.sum_le_sum fun ⟨H, T, vA, vB⟩ _ => ?_⟩
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.1⟩ h2
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- `bmPrefixGoodQueryProb` is bounded by `realPrefixQueryProb`. -/
theorem bmPrefixGoodQueryProb_le_real (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) (q : Query) :
    bmPrefixGoodQueryProb P k hk E T_k q ≤ realPrefixQueryProb P k hk E T_k q := by
  classical
  refine Finset.sum_le_sum fun ⟨H, T, vA, vB⟩ _ => ?_
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    refine ⟨h1.1, h1.2.1, ?_⟩
    rcases mem_union.mp h1.2.2.2 with hA | hB
    · exact mem_union_left _ (PartyRun.truncate_queries_subset hk le_rfl vA hA)
    · exact mem_union_right _ (PartyRun.truncate_queries_subset hk le_rfl vB hB)
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- `roAgreesCache` probability is strictly positive for any nonempty digest type. -/
theorem roAgreesCache_prob_toReal_pos [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest] (E : ROCache Query Digest) :
    0 < ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure
      {H | roAgreesCache H E}).toReal := by
  rw [roAgreesCache_prob_toReal]
  have hd : (0 : ℝ) < Fintype.card Digest := Nat.cast_pos.mpr Fintype.card_pos
  positivity

private theorem partyIndepWeight_nonneg (P : ROMKeyAgreement Query Digest Msg Key)
    (party : Bool) [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [DecidableEq Digest] [DecidableEq Msg] [DecidableEq (P.partyState party)]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest)
    (T_k : Fin k → Msg) (v : PartyRun P party k hk) :
    0 ≤ partyIndepWeight P party k hk E T_k v :=
  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem hasIntersection_comm (S₁ S₂ Q : Finset Query) :
    HasIntersection S₁ S₂ Q ↔ HasIntersection S₂ S₁ Q :=
  ⟨fun ⟨q, h1, h2, hq⟩ => ⟨q, h2, h1, hq⟩, fun ⟨q, h1, h2, hq⟩ => ⟨q, h2, h1, hq⟩⟩

/-- Exact bipartite-graph factorization of `bmPrefixGoodProb` using
`posterior_eq_prod_on_disjoint`. -/
theorem bmPrefixGoodProb_eq_graph (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) :
    open scoped Classical in
    bmPrefixGoodProb P k hk E T_k =
      ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure {H | roAgreesCache H E}).toReal *
        ∑ vA : PartyRun P false k hk, ∑ vB : PartyRun P true k hk,
          if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
            partyIndepWeight P false k hk E T_k vA * partyIndepWeight P true k hk E T_k vB
          else 0 := by
  classical
  have h1 : bmPrefixGoodProb P k hk E T_k =
      ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
        (fullPrefixLaw P P.rounds le_rfl x).toReal *
          (if ¬ HasIntersection (x.2.2.1.truncate hk le_rfl).queries
              (x.2.2.2.truncate hk le_rfl).queries (roCacheDom E) then 1 else 0) else 0 := by
    unfold bmPrefixGoodProb
    refine Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
    dsimp only
    by_cases h1 : roAgreesCache H E <;> by_cases h2 : truncateTranscript hk T = T_k <;>
      by_cases h3 : ¬ HasIntersection (vA.truncate hk le_rfl).queries
        (vB.truncate hk le_rfl).queries (roCacheDom E) <;> simp [h1, h2, h3]
  have h2 := h1.trans ((Finset.sum_congr rfl fun _ _ => by congr 1).trans
    (prefix_fiber_eq_realRun_sum P k hk T_k E
      (fun vA vB => if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then 1 else 0)))
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun vA _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun vB _ => ?_
  by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E)
  · simp [hG]
  · simp only [hG, not_false_eq_true, ↓reduceIte, mul_one,
      posterior_eq_prod_on_disjoint P k hk E T_k vA vB hG]
    ring

/-- Exact bipartite-graph factorization of `bmPrefixGoodQueryProb`. -/
private theorem bmPrefixGoodQueryProb_eq_graph (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) (q : Query) :
    open scoped Classical in
    bmPrefixGoodQueryProb P k hk E T_k q =
      ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure {H | roAgreesCache H E}).toReal *
        ∑ vA : PartyRun P false k hk, ∑ vB : PartyRun P true k hk,
          if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) ∧
              q ∈ vA.queries ∪ vB.queries then
            partyIndepWeight P false k hk E T_k vA * partyIndepWeight P true k hk E T_k vB
          else 0 := by
  classical
  have h1 : bmPrefixGoodQueryProb P k hk E T_k q =
      ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
        (fullPrefixLaw P P.rounds le_rfl x).toReal *
          (if ¬ HasIntersection (x.2.2.1.truncate hk le_rfl).queries
              (x.2.2.2.truncate hk le_rfl).queries (roCacheDom E) ∧
              q ∈ (x.2.2.1.truncate hk le_rfl).queries ∪
                (x.2.2.2.truncate hk le_rfl).queries then 1 else 0) else 0 := by
    unfold bmPrefixGoodQueryProb
    refine Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
    dsimp only
    by_cases h1 : roAgreesCache H E <;> by_cases h2 : truncateTranscript hk T = T_k <;>
      by_cases h3 : ¬ HasIntersection (vA.truncate hk le_rfl).queries
        (vB.truncate hk le_rfl).queries (roCacheDom E) <;>
      by_cases h4 : q ∈ (vA.truncate hk le_rfl).queries ∪
        (vB.truncate hk le_rfl).queries <;> simp [h1, h2, h3, h4]
  have h2 := h1.trans ((Finset.sum_congr rfl fun _ _ => by congr 1).trans
    (prefix_fiber_eq_realRun_sum P k hk T_k E
      (fun vA vB => if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) ∧
        q ∈ vA.queries ∪ vB.queries then 1 else 0)))
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun vA _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun vB _ => ?_
  by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E) <;>
    by_cases hq : q ∈ vA.queries ∪ vB.queries <;>
    simp [hG, hq, posterior_eq_prod_on_disjoint P k hk E T_k vA vB, mul_assoc]

/-- Relating Alice-side and Bob-side bipartite query weights to `bmPrefixGoodQueryProb`. -/
theorem bmGood_side_query_sums_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) (q : Query) :
    open scoped Classical in
    let pE := ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure
      {H | roAgreesCache H E}).toReal
    let w := partyIndepWeight P false k hk E T_k
    let u := partyIndepWeight P true k hk E T_k
    let Eadj := fun (vA : PartyRun P false k hk) (vB : PartyRun P true k hk) =>
      ¬ HasIntersection vA.queries vB.queries (roCacheDom E)
    (pE * ∑ vA, if q ∈ vA.queries then w vA * (∑ vB, if Eadj vA vB then u vB else 0) else 0) ≤
      bmPrefixGoodQueryProb P k hk E T_k q ∧
    (pE * ∑ vB, if q ∈ vB.queries then u vB * (∑ vA, if Eadj vA vB then w vA else 0) else 0) ≤
      bmPrefixGoodQueryProb P k hk E T_k q := by
  classical
  intro pE w u Eadj
  rw [bmPrefixGoodQueryProb_eq_graph P k hk E T_k q]
  have hpE_nn : 0 ≤ pE := (roAgreesCache_prob_toReal_pos E).le
  constructor
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun vA _ => ?_) hpE_nn
    by_cases hq : q ∈ vA.queries
    · simp only [hq, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_le_sum fun vB _ => ?_
      by_cases hG : Eadj vA vB <;> simp [hG, mem_union_left vB.queries hq, Eadj, w, u]
    · simp only [hq, ↓reduceIte]
      exact Finset.sum_nonneg fun vB _ => by
        split_ifs
        · exact mul_nonneg (partyIndepWeight_nonneg P false _ _ _ _ vA)
            (partyIndepWeight_nonneg P true _ _ _ _ vB)
        · exact le_rfl
  · refine mul_le_mul_of_nonneg_left ?_ hpE_nn
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun vB _ => ?_
    by_cases hq : q ∈ vB.queries
    · simp only [hq, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_le_sum fun vA _ => ?_
      by_cases hG : Eadj vA vB <;> simp [hG, mem_union_right vA.queries hq, mul_comm, Eadj, w, u]
    · simp only [hq, ↓reduceIte]
      exact Finset.sum_nonneg fun vA _ => by
        split_ifs
        · exact mul_nonneg (partyIndepWeight_nonneg P false _ _ _ _ vA)
            (partyIndepWeight_nonneg P true _ _ _ _ vB)
        · exact le_rfl

/-- Unified Alice/Bob non-adjacency bound for `bmGraph_minDegree_ge` on a non-heavy fiber. -/
private theorem bmGood_nonAdj_party_le (P : ROMKeyAgreement Query Digest Msg Key) (party : Bool)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg]
    [Fintype (P.partyState party)] [DecidableEq (P.partyState party)]
    [Fintype (P.partyState (!party))] [DecidableEq (P.partyState (!party))]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hside : ∀ q ∉ roCacheDom E,
      (∑ u : PartyRun P (!party) k hk, if q ∈ u.queries then
        partyIndepWeight P (!party) k hk E T_k u *
          ∑ v' : PartyRun P party k hk,
            if ¬ HasIntersection v'.queries u.queries (roCacheDom E) then
              partyIndepWeight P party k hk E T_k v' else 0 else 0) ≤
      δ * ∑ v' : PartyRun P party k hk, ∑ u : PartyRun P (!party) k hk,
        if ¬ HasIntersection v'.queries u.queries (roCacheDom E) then
          partyIndepWeight P party k hk E T_k v' * partyIndepWeight P (!party) k hk E T_k u
        else 0)
    (v : PartyRun P party k hk) :
    open scoped Classical in
    let w := partyIndepWeight P party k hk E T_k
    let u := partyIndepWeight P (!party) k hk E T_k
    let Eadj := fun (a : PartyRun P party k hk) (b : PartyRun P (!party) k hk) =>
      ¬ HasIntersection a.queries b.queries (roCacheDom E)
    (∑ b, if ¬ Eadj v b then u b * (∑ a', if Eadj a' b then w a' else 0) else 0) ≤
      ((P.totalBudget : ℝ) * δ) * ∑ a', ∑ b, if Eadj a' b then w a' * u b else 0 := by
  classical
  intro w u Eadj
  let WE := ∑ a', ∑ b, if Eadj a' b then w a' * u b else 0
  have hWE_nn : 0 ≤ WE := Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b _ => by
    split_ifs <;> [exact mul_nonneg (partyIndepWeight_nonneg P party _ _ _ _ a')
      (partyIndepWeight_nonneg P (!party) _ _ _ _ b); exact le_rfl]
  have hun (b : PartyRun P (!party) k hk) :
      (if ¬ Eadj v b then u b * (∑ a', if Eadj a' b then w a' else 0) else 0) ≤
      ∑ q ∈ v.queries \ roCacheDom E,
        if q ∈ b.queries then u b * (∑ a', if Eadj a' b then w a' else 0) else 0 := by
    have hnn : 0 ≤ u b * (∑ a', if Eadj a' b then w a' else 0) :=
      mul_nonneg (partyIndepWeight_nonneg P (!party) _ _ _ _ b) (Finset.sum_nonneg fun a' _ => by
        split_ifs <;> [exact partyIndepWeight_nonneg P party _ _ _ _ a'; exact le_rfl])
    by_cases hG : Eadj v b
    · simp only [hG, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hnn; exact le_rfl]
    · simp only [hG, not_false_eq_true, ↓reduceIte]
      rcases not_not.mp hG with ⟨q, hqv, hqb, hqE⟩
      simpa [hqb] using Finset.single_le_sum
        (f := fun q => if q ∈ b.queries then u b * (∑ a', if Eadj a' b then w a' else 0) else 0)
        (fun _ _ => by split_ifs <;> [exact hnn; exact le_rfl]) (mem_sdiff.mpr ⟨hqv, hqE⟩)
  have hbudget : P.partyBudget party ≤ P.totalBudget := by
    rw [← P.partyBudget_add]; cases party <;> omega
  calc _ ≤ ∑ b, ∑ q ∈ v.queries \ roCacheDom E,
            if q ∈ b.queries then u b * (∑ a', if Eadj a' b then w a' else 0) else 0 :=
          Finset.sum_le_sum fun b _ => hun b
    _ = ∑ q ∈ v.queries \ roCacheDom E,
            ∑ b, if q ∈ b.queries then u b * (∑ a', if Eadj a' b then w a' else 0) else 0 :=
          Finset.sum_comm
    _ ≤ ∑ q ∈ v.queries \ roCacheDom E, δ * WE :=
          Finset.sum_le_sum fun q hq => hside q (mem_sdiff.mp hq).2
    _ = ((v.queries \ roCacheDom E).card : ℝ) * (δ * WE) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((P.totalBudget : ℝ) * δ) * WE := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hδ hWE_nn)
          exact_mod_cast ((Finset.card_le_card Finset.sdiff_subset).trans v.card_queries_le).trans
            hbudget

/-- Pointwise independent-intersection bound on any positive-good-mass non-heavy fiber `(E, T)`:
`indepIntersectionCondProb P E T vB ≤ 2 * P.totalBudget * δ`. -/
theorem bmGood_indepIntersection_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB]
    (E : ROCache Query Digest) (T : Fin P.rounds → Msg)
    (δ : ℝ) (hδ : 0 ≤ δ) (hpos : 0 < bmPrefixGoodProb P P.rounds le_rfl E T)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P P.rounds le_rfl E T q ≤ δ * bmPrefixGoodProb P P.rounds le_rfl E T)
    (vB : PartyRun P true P.rounds le_rfl) :
    indepIntersectionCondProb P E T vB ≤ 2 * ((P.totalBudget : ℝ) * δ) := by
  classical
  let : Fintype (P.partyState !false) := inferInstanceAs (Fintype P.StateB)
  let : Fintype (P.partyState !true) := inferInstanceAs (Fintype P.StateA)
  let w := partyIndepWeight P false P.rounds le_rfl E T
  let u := partyIndepWeight P true P.rounds le_rfl E T
  have hpE := roAgreesCache_prob_toReal_pos E
  have hG := bmPrefixGoodProb_eq_graph P P.rounds le_rfl E T
  have hWE_pos : 0 < ∑ vA : PartyRun P false P.rounds le_rfl,
      ∑ vB' : PartyRun P true P.rounds le_rfl,
        if ¬ HasIntersection vA.queries vB'.queries (roCacheDom E) then w vA * u vB' else 0 :=
    pos_of_mul_pos_right (hG ▸ hpos) hpE.le
  have hsideA : ∀ q ∉ roCacheDom E, _ := fun q hq => by
    have h := (bmGood_side_query_sums_le P P.rounds le_rfl E T q).2.trans
      ((hnoHeavy q hq).trans_eq (congrArg (δ * ·) hG))
    rw [mul_left_comm δ] at h
    exact le_of_mul_le_mul_left h hpE
  have hsideB : ∀ q ∉ roCacheDom E,
      (∑ vA, if q ∈ vA.queries then w vA * ∑ vB',
          if ¬ HasIntersection vB'.queries vA.queries (roCacheDom E) then u vB' else 0 else 0) ≤
      δ * ∑ vB', ∑ vA, if ¬ HasIntersection vB'.queries vA.queries (roCacheDom E) then
        u vB' * w vA else 0 := fun q hq => by
    have h := (bmGood_side_query_sums_le P P.rounds le_rfl E T q).1.trans
      ((hnoHeavy q hq).trans_eq (congrArg (δ * ·) hG))
    rw [mul_left_comm δ] at h
    refine (le_of_eq (Finset.sum_congr rfl fun vA _ => ?_)).trans
      ((le_of_mul_le_mul_left h hpE).trans_eq ?_)
    · by_cases hq' : q ∈ vA.queries <;>
        simp [hq', hasIntersection_comm vA.queries _ (roCacheDom E), w, u]
    · rw [Finset.sum_comm]
      exact congrArg (δ * ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        simp [hasIntersection_comm _ _ (roCacheDom E), mul_comm, w, u])
  have hA := bmGood_nonAdj_party_le P false P.rounds le_rfl E T δ hδ hsideA
  have ⟨_, hdB⟩ := bmGraph_minDegree_ge w u
    (fun vA vB' => ¬ HasIntersection vA.queries vB'.queries (roCacheDom E))
    (partyIndepWeight_nonneg P false _ _ _ _) (partyIndepWeight_nonneg P true _ _ _ _)
    ((P.totalBudget : ℝ) * δ) (mul_nonneg (Nat.cast_nonneg _) hδ) hWE_pos hA fun vB' => by
      have h := bmGood_nonAdj_party_le P true P.rounds le_rfl E T δ hδ hsideB vB'
      dsimp only [Bool.not_true] at h
      refine (le_of_eq (Finset.sum_congr (congrArg (fun f => @Finset.univ _ f)
          (Subsingleton.elim _ _)) fun vA _ => ?_)).trans (h.trans_eq ?_)
      · simp only [hasIntersection_comm vB'.queries vA.queries]
        split_ifs <;> [rfl; exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ => by
          simp [hasIntersection_comm vA.queries, u])]
      · rw [Finset.sum_comm]
        exact congrArg (((P.totalBudget : ℝ) * δ) * ·) (Finset.sum_congr (congrArg
          (fun f => @Finset.univ _ f) (Subsingleton.elim _ _)) fun vB'' _ =>
          Finset.sum_congr rfl fun vA _ => by
            have hw : partyIndepWeight P (!true) P.rounds le_rfl E T vB'' = w vB'' := rfl
            simp [hasIntersection_comm vA.queries vB''.queries, hw, mul_comm, u])
  unfold indepIntersectionCondProb aliceIndepTotal
  dsimp only
  split_ifs with ha0
  · positivity
  · have haPos : 0 < ∑ vA, w vA := lt_of_le_of_ne (Finset.sum_nonneg fun vA _ =>
      partyIndepWeight_nonneg P false _ _ _ _ vA) (Ne.symm ha0)
    have hsplit : (∑ vA, if HasIntersection vA.queries vB.queries (roCacheDom E) then w vA else 0) +
        (∑ vA, if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then w vA else 0) =
        ∑ vA, w vA :=
      Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring)
    rw [div_le_iff₀ haPos]
    linarith [hdB vB]

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
