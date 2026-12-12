/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BMFailHit

import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Ring

/-!
# Barak–Mahmoody Per-Turn and Total Failure Probability Bound

This module bounds the probability of the failure event `BMFail P δ` for any seminormal-form
key-agreement protocol `P` (`P.IsSeminormal`) toward the roadmap tracked at
https://github.com/cslib-community/cslib-frontier/issues/13735:

* **Per-Turn Failure Bound (`bmHeavyQueryEve_failAt_le`)**: combining the unified one-step
  hitting factorization (`execPrefix_hit_eq`), the bipartite graph conditioning bound
  (`bmGraph_query_cond_right_le`), and `roFirstQueryProb_sum_toReal_le` yields
  `Pr[BMFailAt P δ r] ≤ P.stepBound r * (δ / (1 - 2 * η) ^ 2)`.
* **Total Failure Bound (`bmHeavyQueryEve_fail_le`)**: summing over all turns gives
  `Pr[BMFail P δ] ≤ (P.totalBudget * δ) / (1 - 2 * P.totalBudget * δ) ^ 2`.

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

/-! ### Per-Fiber Reindexing and Query-Sum Bounds -/

/-- Rewriting a sum over `q ∈ Q \ S` as a full sum over `Query` with indicators. -/
private theorem sum_sdiff_eq_univ_ite [Fintype Query] [DecidableEq Query]
    (Q S : Finset Query) (f : Query → ℝ) :
    (∑ q ∈ Q \ S, f q) = ∑ q : Query, if q ∉ S then if q ∈ Q then f q else 0 else 0 := by
  rw [← Finset.sum_filter]
  have h1 : (∑ q ∈ Q \ S, f q) = ∑ q ∈ Q \ S, if q ∈ Q then f q else 0 :=
    Finset.sum_congr rfl fun q hq => by simp [(mem_sdiff.mp hq).1]
  rw [h1]
  refine Finset.sum_subset (fun q hq => mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp hq).2⟩) ?_
  intro q hq1 hq2
  rw [mem_filter] at hq1
  by_cases hmem : q ∈ Q
  · exact absurd (mem_sdiff.mpr ⟨hmem, hq1.2⟩) hq2
  · simp [hmem]

/-- Unified algebraic reindexing for turn-`r` failure on either party's turn. -/
private theorem bmFailAt_rew_general (P : ROMKeyAgreement Query Digest Msg Key) (party : Bool)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg]
    [Fintype (P.partyState party)] [DecidableEq (P.partyState party)]
    [Fintype (P.partyState (!party))] [DecidableEq (P.partyState (!party))]
    (r : Fin P.rounds) (T_k : Fin r.val → Msg) (E : ROCache Query Digest)
    (R : PartyRun P party r.val (Nat.le_of_lt r.isLt) →
      PartyRun P (!party) r.val (Nat.le_of_lt r.isLt) → ℝ)
    (step : PartyRun P party r.val (Nat.le_of_lt r.isLt) → Query → ℝ)
    (hR : ∀ v o, ¬ HasIntersection v.queries o.queries (roCacheDom E) →
      R v o =
        ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure {H | roAgreesCache H E}).toReal *
          partyIndepWeight P party r.val (Nat.le_of_lt r.isLt) E T_k v *
          partyIndepWeight P (!party) r.val (Nat.le_of_lt r.isLt) E T_k o) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.isLt
    let pE :=
      ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure {H | roAgreesCache H E}).toReal
    let w := partyIndepWeight P party r.val hk E T_k
    let u := partyIndepWeight P (!party) r.val hk E T_k
    let Eadj := fun (v : PartyRun P party r.val hk) (o : PartyRun P (!party) r.val hk) =>
      ¬ HasIntersection v.queries o.queries (roCacheDom E)
    (∑ v : PartyRun P party r.val hk, ∑ o : PartyRun P (!party) r.val hk,
      if Eadj v o then R v o * ∑ q ∈ o.queries \ roCacheDom E, step v q else 0) =
    pE * ∑ v : PartyRun P party r.val hk, w v * ∑ q : Query, if q ∉ roCacheDom E then
      step v q * (∑ o : PartyRun P (!party) r.val hk,
        if q ∈ o.queries ∧ Eadj v o then u o else 0) else 0 := by
  classical
  intro hk pE w u Eadj
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hinner : (∑ o : PartyRun P (!party) r.val hk, if Eadj v o then
        R v o * ∑ q ∈ o.queries \ roCacheDom E, step v q else 0) =
      ∑ o : PartyRun P (!party) r.val hk, ∑ q : Query, if q ∉ roCacheDom E then
        pE * w v * step v q * (if q ∈ o.queries ∧ Eadj v o then u o else 0) else 0 :=
    Finset.sum_congr rfl fun o _ => by
      by_cases hG : Eadj v o
      · simp only [hG, ↓reduceIte, hR v o hG, Finset.mul_sum, sum_sdiff_eq_univ_ite]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hqE : q ∈ roCacheDom E
        · simp [hqE]
        · by_cases hqo : q ∈ o.queries
          · simp [hqE, hqo, pE, w, u]
            ring
          · simp [hqE, hqo]
      · simp [hG]
  rw [hinner, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ roCacheDom E
  · simp [hq]
  · simp only [hq, not_false_eq_true, ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private lemma sum_ite_not_hasIntersection_mul_comm {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq Query] (qA : α → Finset Query) (qB : β → Finset Query) (Q : Finset Query)
    (f : α → ℝ) (g : β → ℝ) :
    (∑ a : α, ∑ b : β, if ¬ HasIntersection (qA a) (qB b) Q then f a * g b else 0) =
      ∑ b : β, ∑ a : α, if ¬ HasIntersection (qB b) (qA a) Q then g b * f a else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases hI : HasIntersection (qA a) (qB b) Q
  · have hI' := (hasIntersection_comm (qA a) (qB b) Q).mp hI
    simp [hI, hI']
  · have hI' : ¬ HasIntersection (qB b) (qA a) Q :=
      fun h => hI ((hasIntersection_comm _ _ _).mp h)
    simp only [hI, hI', not_false_eq_true, ↓reduceIte]
    rw [mul_comm]

private theorem bmGood_side_party_le (P : ROMKeyAgreement Query Digest Msg Key) (party : Bool)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [instFA : Fintype P.StateA] [instFB : Fintype P.StateB]
    [instFp : Fintype (P.partyState party)] [instDp : DecidableEq (P.partyState party)]
    [instFo : Fintype (P.partyState (!party))] [instDo : DecidableEq (P.partyState (!party))]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) (δ : ℝ)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P k hk E T_k q ≤ δ * bmPrefixGoodProb P k hk E T_k) :
    open scoped Classical in
    ∀ q ∉ roCacheDom E,
      (∑ o : PartyRun P (!party) k hk, if q ∈ o.queries then
        partyIndepWeight P (!party) k hk E T_k o *
          ∑ v' : PartyRun P party k hk,
            if ¬ HasIntersection v'.queries o.queries (roCacheDom E) then
              partyIndepWeight P party k hk E T_k v' else 0 else 0) ≤
      δ * ∑ v' : PartyRun P party k hk, ∑ o : PartyRun P (!party) k hk,
        if ¬ HasIntersection v'.queries o.queries (roCacheDom E) then
          partyIndepWeight P party k hk E T_k v' *
            partyIndepWeight P (!party) k hk E T_k o else 0 := by
  classical
  intro q hq
  have hpE := roAgreesCache_prob_toReal_pos E
  cases party
  · obtain rfl : instFA = instFp := Subsingleton.elim _ _
    obtain rfl : instFB = instFo := Subsingleton.elim _ _
    let : DecidableEq P.StateA := instDp
    let : DecidableEq P.StateB := instDo
    have h1 := ((hnoHeavy q hq).trans_eq (congrArg (δ * ·)
      (bmPrefixGoodProb_eq_graph P k hk E T_k))).trans_eq (mul_left_comm δ _ _)
    exact le_of_mul_le_mul_left ((bmGood_side_query_sums_le P k hk E T_k q).2.trans h1) hpE
  · obtain rfl : instFA = instFo := Subsingleton.elim _ _
    obtain rfl : instFB = instFp := Subsingleton.elim _ _
    let : DecidableEq P.StateA := instDo
    let : DecidableEq P.StateB := instDp
    have h1 := ((hnoHeavy q hq).trans_eq (congrArg (δ * ·)
      (bmPrefixGoodProb_eq_graph P k hk E T_k))).trans_eq (mul_left_comm δ _ _)
    have h2 :=
      le_of_mul_le_mul_left ((bmGood_side_query_sums_le P k hk E T_k q).1.trans h1) hpE
    refine (Finset.sum_congr rfl fun o _ => ?_).le.trans (h2.trans_eq ?_)
    · congr 2
      exact Finset.sum_congr rfl fun v' _ => by
        simp only [hasIntersection_comm v'.queries o.queries (roCacheDom E)]
    · exact congrArg (δ * ·) (sum_ite_not_hasIntersection_mul_comm
        (fun v : PartyRun P false k hk => v.queries)
        (fun o : PartyRun P true k hk => o.queries) (roCacheDom E)
        (partyIndepWeight P false k hk E T_k) (partyIndepWeight P true k hk E T_k))

/-- Unified inner query-sum bound for a fixed active-party prefix run `v` on turn `r`. -/
private theorem bmGood_nonAdj_opp_le (P : ROMKeyAgreement Query Digest Msg Key) (party : Bool)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [instFA : Fintype P.StateA] [instFB : Fintype P.StateB]
    [instFp : Fintype (P.partyState party)] [instDp : DecidableEq (P.partyState party)]
    [instFo : Fintype (P.partyState (!party))] [instDo : DecidableEq (P.partyState (!party))]
    (r : Fin P.rounds) (T_k : Fin r.val → Msg) (E : ROCache Query Digest)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P r.val (Nat.le_of_lt r.isLt) E T_k q ≤
        δ * bmPrefixGoodProb P r.val (Nat.le_of_lt r.isLt) E T_k) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.isLt
    let u := partyIndepWeight P (!party) r.val hk E T_k
    let w := partyIndepWeight P party r.val hk E T_k
    let Eadj := fun (a : PartyRun P party r.val hk) (b : PartyRun P (!party) r.val hk) =>
      ¬ HasIntersection a.queries b.queries (roCacheDom E)
    ∀ o : PartyRun P (!party) r.val hk,
      (∑ b, if ¬ Eadj b o then w b * (∑ a', if Eadj b a' then u a' else 0) else 0) ≤
        ((P.totalBudget : ℝ) * δ) * ∑ a', ∑ b, if Eadj a' b then w a' * u b else 0 := by
  classical
  intro hk u w Eadj o
  have hNB0 :
      (∑ b : PartyRun P party r.val hk,
        if ¬¬HasIntersection o.queries b.queries (roCacheDom E) then
          partyIndepWeight P party r.val hk E T_k b *
            ∑ a' : PartyRun P (!party) r.val hk,
              if ¬HasIntersection a'.queries b.queries (roCacheDom E) then
                partyIndepWeight P (!party) r.val hk E T_k a' else 0 else 0) ≤
        ((P.totalBudget : ℝ) * δ) *
          ∑ a' : PartyRun P (!party) r.val hk, ∑ b : PartyRun P party r.val hk,
            if ¬HasIntersection a'.queries b.queries (roCacheDom E) then
              partyIndepWeight P (!party) r.val hk E T_k a' *
                partyIndepWeight P party r.val hk E T_k b else 0 := by
    cases party
    · obtain rfl : instFA = instFp := Subsingleton.elim _ _
      obtain rfl : instFB = instFo := Subsingleton.elim _ _
      let : DecidableEq P.StateA := instDp
      let : DecidableEq P.StateB := instDo
      let : Fintype (P.partyState (!true)) := instFA
      let : DecidableEq (P.partyState (!true)) := instDp
      exact bmGood_nonAdj_party_le P true r.val hk E T_k δ hδ
        (bmGood_side_party_le P true r.val hk E T_k δ hnoHeavy) o
    · obtain rfl : instFA = instFo := Subsingleton.elim _ _
      obtain rfl : instFB = instFp := Subsingleton.elim _ _
      let : DecidableEq P.StateA := instDo
      let : DecidableEq P.StateB := instDp
      let : Fintype (P.partyState (!false)) := instFB
      let : DecidableEq (P.partyState (!false)) := instDp
      exact bmGood_nonAdj_party_le P false r.val hk E T_k δ hδ
        (bmGood_side_party_le P false r.val hk E T_k δ hnoHeavy) o
  refine (Finset.sum_congr rfl fun b _ => ?_).le.trans (hNB0.trans_eq (congrArg _ ?_))
  · dsimp only [Eadj, w, u]
    by_cases hI : HasIntersection b.queries o.queries (roCacheDom E)
    · have hI' := (hasIntersection_comm b.queries o.queries (roCacheDom E)).mp hI
      simp only [hI, hI', not_true_eq_false, not_false_eq_true, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun a' _ => ?_
      simp only [hasIntersection_comm b.queries a'.queries (roCacheDom E)]
    · have hI' : ¬ HasIntersection o.queries b.queries (roCacheDom E) :=
        fun h => hI ((hasIntersection_comm _ _ _).mp h)
      simp [hI, hI']
  · exact sum_ite_not_hasIntersection_mul_comm
      (fun a' : PartyRun P (!party) r.val hk => a'.queries)
      (fun b : PartyRun P party r.val hk => b.queries) (roCacheDom E) u w

private theorem bmFailAt_query_sum_general (P : ROMKeyAgreement Query Digest Msg Key) (party : Bool)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [Fintype P.StateB]
    [Fintype (P.partyState party)] [DecidableEq (P.partyState party)]
    [Fintype (P.partyState (!party))] [DecidableEq (P.partyState (!party))]
    (r : Fin P.rounds) (T_k : Fin r.val → Msg) (E : ROCache Query Digest)
    (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1)
    (hWE_pos : 0 < ∑ v : PartyRun P party r.val (Nat.le_of_lt r.isLt),
      ∑ o : PartyRun P (!party) r.val (Nat.le_of_lt r.isLt),
        if ¬ HasIntersection v.queries o.queries (roCacheDom E) then
          partyIndepWeight P party r.val (Nat.le_of_lt r.isLt) E T_k v *
            partyIndepWeight P (!party) r.val (Nat.le_of_lt r.isLt) E T_k o else 0)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P r.val (Nat.le_of_lt r.isLt) E T_k q ≤
        δ * bmPrefixGoodProb P r.val (Nat.le_of_lt r.isLt) E T_k)
    (s : P.partyState party)
    (hstep : (P.partyStep party r s (List.ofFn T_k)).IsQueryBounded (P.stepBound r))
    (v : PartyRun P party r.val (Nat.le_of_lt r.isLt)) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.isLt
    let u := partyIndepWeight P (!party) r.val hk E T_k
    let Eadj := fun (a : PartyRun P party r.val hk) (b : PartyRun P (!party) r.val hk) =>
      ¬ HasIntersection a.queries b.queries (roCacheDom E)
    let c := δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2
    (∑ q : Query, if q ∉ roCacheDom E then
      (roFirstQueryProb (P.partyStep party r s (List.ofFn T_k)) q).toReal *
        (∑ o, if q ∈ o.queries ∧ Eadj v o then u o else 0) else 0) ≤
    (P.stepBound r : ℝ) * (c * ∑ o, if Eadj v o then u o else 0) := by
  classical
  intro hk u Eadj c
  let w := partyIndepWeight P party r.val hk E T_k
  have hS_p := bmGood_side_party_le P party r.val hk E T_k δ hnoHeavy
  have hNA := bmGood_nonAdj_party_le P party r.val hk E T_k δ hδ hS_p
  have hNB := bmGood_nonAdj_opp_le P party r T_k E δ hδ hnoHeavy
  have hfac_nn : 0 ≤ c * ∑ o, if Eadj v o then u o else 0 :=
    mul_nonneg (div_nonneg hδ (sq_nonneg _)) (Finset.sum_nonneg fun o _ => by
      split_ifs <;> [exact partyIndepWeight_nonneg P (!party) _ _ _ _ o; exact le_rfl])
  calc _ ≤ ∑ q : Query, (roFirstQueryProb (P.partyStep party r s (List.ofFn T_k)) q).toReal *
          (c * ∑ o, if Eadj v o then u o else 0) := Finset.sum_le_sum fun q _ => by
        by_cases hq : q ∈ roCacheDom E
        · simp [hq, mul_nonneg ENNReal.toReal_nonneg hfac_nn]
        · simp only [hq, not_false_eq_true, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (bmGraph_query_cond_right_le w u Eadj
            (partyIndepWeight_nonneg P party _ _ _ _)
            (partyIndepWeight_nonneg P (!party) _ _ _ _)
            ((P.totalBudget : ℝ) * δ) δ (mul_nonneg (Nat.cast_nonneg _) hδ) hη hδ hWE_pos
            hNA hNB (fun o => q ∈ o.queries) (hS_p q hq) v) ENNReal.toReal_nonneg
    _ = (∑ q : Query, (roFirstQueryProb (P.partyStep party r s (List.ofFn T_k)) q).toReal) *
          (c * ∑ o, if Eadj v o then u o else 0) := (Finset.sum_mul _ _ _).symm
    _ ≤ (P.stepBound r : ℝ) * (c * ∑ o, if Eadj v o then u o else 0) :=
        mul_le_mul_of_nonneg_right (roFirstQueryProb_sum_toReal_le hstep) hfac_nn

/-- Unified per-fiber failure bound when `P.speaker r = party`. -/
private theorem partyStep_isQueryBounded (P : ROMKeyAgreement Query Digest Msg Key) (party : Bool)
    (r : Fin P.rounds) (hsp : P.speaker r = party)
    (s : P.partyState party) (pref : List Msg) :
    (P.partyStep party r s pref).IsQueryBounded (P.stepBound r) := by
  cases party with
  | false => exact P.aliceStep_bounded r s pref hsp
  | true => exact P.bobStep_bounded r s pref hsp

private theorem bmFailAt_fiber_core (P : ROMKeyAgreement Query Digest Msg Key) (party : Bool)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [Fintype P.StateB]
    [Fintype (P.partyState party)] [DecidableEq (P.partyState party)]
    [Fintype (P.partyState (!party))] [DecidableEq (P.partyState (!party))]
    (r : Fin P.rounds) (hsp : P.speaker r = party)
    (T_k : Fin r.val → Msg) (E : ROCache Query Digest)
    (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P r.val (Nat.le_of_lt r.isLt) E T_k q ≤
        δ * bmPrefixGoodProb P r.val (Nat.le_of_lt r.isLt) E T_k)
    (R : PartyRun P party r.val (Nat.le_of_lt r.isLt) →
      PartyRun P (!party) r.val (Nat.le_of_lt r.isLt) → ℝ)
    (hR : ∀ v o, ¬ HasIntersection v.queries o.queries (roCacheDom E) →
      R v o =
        ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure {H | roAgreesCache H E}).toReal *
          partyIndepWeight P party r.val (Nat.le_of_lt r.isLt) E T_k v *
          partyIndepWeight P (!party) r.val (Nat.le_of_lt r.isLt) E T_k o)
    (hWE_p : 0 < ∑ v : PartyRun P party r.val (Nat.le_of_lt r.isLt),
      ∑ o : PartyRun P (!party) r.val (Nat.le_of_lt r.isLt),
        if ¬ HasIntersection v.queries o.queries (roCacheDom E) then
          partyIndepWeight P party r.val (Nat.le_of_lt r.isLt) E T_k v *
            partyIndepWeight P (!party) r.val (Nat.le_of_lt r.isLt) E T_k o else 0) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.isLt
    let pE :=
      ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure {H | roAgreesCache H E}).toReal
    let w := partyIndepWeight P party r.val hk E T_k
    let u := partyIndepWeight P (!party) r.val hk E T_k
    let c := δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2
    (∑ v : PartyRun P party r.val hk, ∑ o : PartyRun P (!party) r.val hk,
      if ¬ HasIntersection v.queries o.queries (roCacheDom E) then
        R v o * ∑ q ∈ o.queries \ roCacheDom E,
          (roFirstQueryProb (P.partyStep party r v.lastState (List.ofFn T_k)) q).toReal
      else 0) ≤
    (P.stepBound r : ℝ) * c * (pE * ∑ v, ∑ o,
      if ¬ HasIntersection v.queries o.queries (roCacheDom E) then w v * u o else 0) := by
  classical
  intro hk pE w u c
  have hpE := roAgreesCache_prob_toReal_pos E
  have hrew := bmFailAt_rew_general P party r T_k E R
    (fun v q => (roFirstQueryProb (P.partyStep party r v.lastState (List.ofFn T_k)) q).toReal) hR
  dsimp only at hrew
  rw [hrew, show (P.stepBound r : ℝ) * c * (pE * ∑ v, ∑ o, _) = pE * ∑ v, w v *
      ((P.stepBound r : ℝ) * (c * ∑ o, if ¬ HasIntersection v.queries o.queries (roCacheDom E)
        then u o else 0)) by
      rw [mul_left_comm ((P.stepBound r : ℝ) * c) pE, Finset.mul_sum]
      refine congrArg (pE * ·) (Finset.sum_congr rfl fun _ _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (bmFailAt_query_sum_general P party r T_k E δ hδ hη hWE_p hnoHeavy
      v.lastState (partyStep_isQueryBounded P party r hsp _ _) v)
    (partyIndepWeight_nonneg P party _ _ _ _ v)) hpE.le

private theorem bmFailAt_fiber_party_le (P : ROMKeyAgreement Query Digest Msg Key) (party : Bool)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (hsp : P.speaker r = party) (hb1 : P.stepBound r ≤ 1)
    (T_k : Fin r.val → Msg) (E : ROCache Query Digest)
    (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1)
    (hpos : 0 < bmPrefixGoodProb P r.val (Nat.le_of_lt r.isLt) E T_k)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P r.val (Nat.le_of_lt r.isLt) E T_k q ≤
        δ * bmPrefixGoodProb P r.val (Nat.le_of_lt r.isLt) E T_k) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.isLt
    let S := fun (vA : PartyRun P false r.val hk) (vB : PartyRun P true r.val hk) =>
      if party then vA.queries \ roCacheDom E else vB.queries \ roCacheDom E
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k ∧
        ¬ HasIntersection (x.2.2.1.truncate hk le_rfl).queries
            (x.2.2.2.truncate hk le_rfl).queries (roCacheDom E) ∧
        (∃ q ∈ activeTurnQueries party (x.2.2.1.truncate r.isLt le_rfl)
            (x.2.2.2.truncate r.isLt le_rfl),
          q ∈ S (x.2.2.1.truncate hk le_rfl) (x.2.2.2.truncate hk le_rfl)) then
      (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) ≤
    (P.stepBound r : ℝ) * (δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2) *
      bmPrefixGoodProb P r.val hk E T_k := by
  classical
  let : DecidableEq Digest := Classical.decEq _
  let : DecidableEq P.StateA := Classical.decEq _
  let : DecidableEq P.StateB := Classical.decEq _
  intro hk S
  have hfib := fiber_hit_of_execPrefix_eq P r T_k E
    (fun vA vB => ∃ q ∈ activeTurnQueries party (vA.truncate r.isLt le_rfl)
      (vB.truncate r.isLt le_rfl), q ∈ S (vA.truncate hk le_rfl) (vB.truncate hk le_rfl))
    (fun vA vB => ∑ q ∈ S vA vB,
      (roFirstQueryProb (P.partyStep party r (activeState vA vB party) (List.ofFn T_k)) q).toReal)
    (fun H => (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by congr 1).trans
      (execPrefix_hit_eq P party r hsp hb1 H T_k E))
  dsimp only at hfib
  refine (le_of_eq ((Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by
    dsimp only; congr 1).trans hfib)).trans ?_
  rw [bmPrefixGoodProb_eq_graph P r.val hk E T_k]
  have hpE := roAgreesCache_prob_toReal_pos E
  rw [bmPrefixGoodProb_eq_graph P r.val hk E T_k] at hpos
  have h0 := pos_of_mul_pos_right hpos hpE.le
  cases party
  · let : Fintype (P.partyState (!false)) := inferInstanceAs (Fintype P.StateB)
    let : DecidableEq (P.partyState (!false)) := inferInstanceAs (DecidableEq P.StateB)
    have hWE_f : 0 < ∑ v : PartyRun P false r.val hk, ∑ o : PartyRun P (!false) r.val hk,
        if ¬ HasIntersection v.queries o.queries (roCacheDom E) then
          partyIndepWeight P false r.val hk E T_k v *
            partyIndepWeight P (!false) r.val hk E T_k o else 0 := h0
    refine (le_of_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        simp only [S, activeState, Bool.false_eq_true, ↓reduceIte])).trans
      ((bmFailAt_fiber_core P false r hsp T_k E δ hδ hη hnoHeavy
        (realRunWithCacheProb P r.val hk E T_k)
        (fun v o hG => posterior_eq_prod_on_disjoint P r.val hk E T_k v o hG) hWE_f).trans_eq rfl)
  · rw [Finset.sum_comm]
    let : Fintype (P.partyState (!true)) := inferInstanceAs (Fintype P.StateA)
    let : DecidableEq (P.partyState (!true)) := inferInstanceAs (DecidableEq P.StateA)
    have hWE_t : 0 < ∑ v : PartyRun P true r.val hk, ∑ o : PartyRun P (!true) r.val hk,
        if ¬ HasIntersection v.queries o.queries (roCacheDom E) then
          partyIndepWeight P true r.val hk E T_k v *
            partyIndepWeight P (!true) r.val hk E T_k o else 0 :=
      lt_of_lt_of_eq h0 (sum_ite_not_hasIntersection_mul_comm PartyRun.queries PartyRun.queries
        (roCacheDom E) (partyIndepWeight P false r.val hk E T_k)
        (partyIndepWeight P true r.val hk E T_k))
    have hcore := bmFailAt_fiber_core P true r hsp T_k E δ hδ hη hnoHeavy
      (fun vB vA => realRunWithCacheProb P r.val hk E T_k vA vB)
      (fun v o hG => by
        rw [hasIntersection_comm] at hG
        exact (posterior_eq_prod_on_disjoint P r.val hk E T_k o v hG).trans (mul_right_comm _ _ _))
      hWE_t
    refine (le_of_eq (Finset.sum_congr rfl fun vB _ => Finset.sum_congr rfl fun vA _ => by
        simp only [S, activeState, ↓reduceIte,
          hasIntersection_comm vA.queries vB.queries (roCacheDom E)])).trans
      (hcore.trans_eq (congrArg _ (congrArg _ (sum_ite_not_hasIntersection_mul_comm
        PartyRun.queries PartyRun.queries (roCacheDom E)
        (partyIndepWeight P false r.val hk E T_k)
        (partyIndepWeight P true r.val hk E T_k)).symm)))

/-- Any turn-`r` failure indicator on fiber `(T_k, E)` is bounded above by `bmPrefixGoodProb`. -/
private theorem bmFailAt_fiber_le_goodProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (T_k : Fin r.val → Msg) (E : ROCache Query Digest) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.isLt
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
      (fullPrefixLaw P P.rounds le_rfl x).toReal *
        (if ¬ HasIntersection (x.2.2.1.truncate hk le_rfl).queries
            (x.2.2.2.truncate hk le_rfl).queries (roCacheDom E) ∧
          (if P.speaker r = false then
            ∃ q ∈ roLogQueries (x.2.2.1.log r).entries,
              q ∈ (x.2.2.2.truncate hk le_rfl).queries \ roCacheDom E
          else ∃ q ∈ roLogQueries (x.2.2.2.log r).entries,
              q ∈ (x.2.2.1.truncate hk le_rfl).queries \ roCacheDom E) then 1 else 0) else 0) ≤
    bmPrefixGoodProb P r.val hk E T_k := by
  classical
  intro hk
  unfold bmPrefixGoodProb
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hA : roAgreesCache x.1 E
  · by_cases hT : truncateTranscript hk x.2.1 = T_k
    · by_cases h3 : HasIntersection (x.2.2.1.truncate hk le_rfl).queries
        (x.2.2.2.truncate hk le_rfl).queries (roCacheDom E)
      · simp [hA, hT, h3]
      · simp only [hA, hT, h3, not_false_eq_true, true_and, ↓reduceIte]
        have hle1 : ∀ (q : Prop) [Decidable q], (if q then (1 : ℝ) else 0) ≤ 1 := fun q _ => by
          by_cases h : q <;> simp [h]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hle1 _)
    · simp [hA, hT]
  · simp [hA]

/-- Valid-fiber bound for `bmHeavyQueryEve_failAt_le` on a nonempty prefix (`0 < r.1`). -/
private theorem bmFailAt_valid_fiber_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hsemi : P.IsSeminormal) (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1)
    (r : Fin P.rounds) (hk0 : 0 < r.val) (T_k : Fin r.val → Msg) (E : ROCache Query Digest)
    (hex : ∃ T, truncateTranscript (Nat.le_of_lt r.isLt) T = T_k ∧
      bmValid P δ T r.val (Nat.le_of_lt r.isLt) E false) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.isLt
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
      (fullPrefixLaw P P.rounds le_rfl x).toReal *
        (if ¬ HasIntersection (x.2.2.1.truncate hk le_rfl).queries
            (x.2.2.2.truncate hk le_rfl).queries (roCacheDom E) ∧
          (if P.speaker r = false then
            ∃ q ∈ roLogQueries (x.2.2.1.log r).entries,
              q ∈ (x.2.2.2.truncate hk le_rfl).queries \ roCacheDom E
          else ∃ q ∈ roLogQueries (x.2.2.2.log r).entries,
              q ∈ (x.2.2.1.truncate hk le_rfl).queries \ roCacheDom E) then 1 else 0) else 0) ≤
    (P.stepBound r : ℝ) * (δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2) *
      realPrefixCacheProb P r.val hk E T_k := by
  classical
  let : DecidableEq Msg := Classical.decEq _
  intro hk
  let c := (P.stepBound r : ℝ) * (δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2)
  have hc_nn : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hδ (sq_nonneg _))
  rcases hex with ⟨T, hT, hv⟩
  let H0 : Query → Digest := fun q => (E q).getD (Classical.choice inferInstance)
  have hst0 : bmPrefixState P δ H0 T r.val hk = (E, false) :=
    (bmPrefixState_eq_iff P δ H0 T r.val hk E false).mpr ⟨hv, fun q d hq => by simp [H0, hq]⟩
  have hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P r.val hk E T_k q ≤ δ * bmPrefixGoodProb P r.val hk E T_k := by
    have h := (bmPrefixState_not_ab_no_heavy P δ H0 T r.val hk0 hk (by rw [hst0])).2
    simpa [hst0, hT] using h
  refine (?_ : _ ≤ c * bmPrefixGoodProb P r.val hk E T_k).trans
    (mul_le_mul_of_nonneg_left (bmPrefixGoodProb_bounds P r.val hk E T_k).2 hc_nn)
  by_cases hpos : 0 < bmPrefixGoodProb P r.val hk E T_k
  · have hfp := bmFailAt_fiber_party_le P (P.speaker r) r rfl (hsemi r) T_k E δ hδ hη hpos hnoHeavy
    refine (Finset.sum_le_sum fun x _ => ?_).trans hfp
    have hlogA : (x.2.2.1.truncate r.isLt le_rfl).log (Fin.last r.val) = x.2.2.1.log r := rfl
    have hlogB : (x.2.2.2.truncate r.isLt le_rfl).log (Fin.last r.val) = x.2.2.2.log r := rfl
    by_cases hA : roAgreesCache x.1 E <;> by_cases hTk : truncateTranscript hk x.2.1 = T_k <;>
      by_cases h3 : HasIntersection (x.2.2.1.truncate hk le_rfl).queries
        (x.2.2.2.truncate hk le_rfl).queries (roCacheDom E) <;>
      cases P.speaker r <;> simp [hA, hTk, h3, activeTurnQueries, hlogA, hlogB]
  · have hG0 : bmPrefixGoodProb P r.val hk E T_k = 0 :=
      le_antisymm (not_lt.mp hpos) (bmPrefixGoodProb_bounds P r.val hk E T_k).1
    rw [hG0, mul_zero]
    exact (bmFailAt_fiber_le_goodProb P r T_k E).trans hG0.le

/-! ### Per-Turn and Total Failure Probability Bounds -/

/-- Valid prefix-`k` fiber probabilities `realPrefixCacheProb` sum to `1`. -/
private theorem bmValid_prefix_prob_sum_eq_one (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ) (hk : k ≤ P.rounds) :
    open scoped Classical in
    (∑ T_k : Fin k → Msg, ∑ E : ROCache Query Digest, ∑ ab : Bool,
      if ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab then
        realPrefixCacheProb P k hk E T_k else 0) = 1 := by
  classical
  let μ := fullPrefixLaw P P.rounds le_rfl
  have hp := bmPrefix_fiber_partition P δ k hk (fun _ _ _ _ _ _ => (1 : ℝ))
  dsimp only at hp
  have h1 : (∑ x, (μ x).toReal * (1 : ℝ)) = 1 := by
    simp only [mul_one, ← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
      show (∑ x, μ x) = 1 from by simpa [tsum_fintype] using μ.tsum_coe, ENNReal.toReal_one]
  rw [← h1, hp]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by
      split_ifs
      · unfold realPrefixCacheProb
        exact Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by
          dsimp only; split_ifs <;> ring
      · rfl

/-- Weighted sum of valid prefix-`k` fiber probabilities equals the scalar factor `c`. -/
private theorem bmValid_prefix_const_prob_sum (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ c : ℝ) (k : ℕ) (hk : k ≤ P.rounds) :
    open scoped Classical in
    (∑ T_k : Fin k → Msg, ∑ E : ROCache Query Digest, ∑ ab : Bool,
      if ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab then
        c * realPrefixCacheProb P k hk E T_k else 0) = c := by
  classical
  have hpull : ∀ T_k E ab,
      (if ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab then
        c * realPrefixCacheProb P k hk E T_k else 0) =
      c * (if ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab then
        realPrefixCacheProb P k hk E T_k else 0) := fun _ _ _ => by split_ifs <;> ring
  simp_rw [hpull, ← Finset.mul_sum]
  rw [bmValid_prefix_prob_sum_eq_one P δ k hk, mul_one]

/-- Failure cannot occur on turn `0` because prior query sets are empty. -/
private theorem not_bmFailAt_of_turn_zero (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (r : Fin P.rounds) (hr0 : r.val = 0)
    (x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl) :
    ¬ BMFailAt P δ r x := by
  intro hf
  have hA0 : (x.2.2.1.truncate (Nat.le_of_lt r.isLt) le_rfl).queries = ∅ := by
    cases r with
    | mk rv hr =>
      dsimp only at hr0
      subst hr0
      exact partyRun_truncate_queries_zero _ _
  have hB0 : (x.2.2.2.truncate (Nat.le_of_lt r.isLt) le_rfl).queries = ∅ := by
    cases r with
    | mk rv hr =>
      dsimp only at hr0
      subst hr0
      exact partyRun_truncate_queries_zero _ _
  rcases hf with ⟨_, _, hhit⟩
  cases hsp : P.speaker r <;> simp [hsp, hA0, hB0] at hhit

/-- **Per-Turn Failure Bound**: on any turn `r` of a seminormal protocol,
`Pr[BMFailAt P δ r] ≤ P.stepBound r * (δ / (1 - 2 * η) ^ 2)`. -/
theorem bmHeavyQueryEve_failAt_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hsemi : P.IsSeminormal) (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1)
    (r : Fin P.rounds) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, if BMFailAt P δ r x then (μ x).toReal else 0) ≤
      (P.stepBound r : ℝ) * (δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2) := by
  classical
  intro μ
  let c := (P.stepBound r : ℝ) * (δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2)
  have hc_nn : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hδ (sq_nonneg _))
  by_cases hr0 : r.val = 0
  · simp only [not_bmFailAt_of_turn_zero P δ r hr0, ↓reduceIte, Finset.sum_const_zero]
    exact hc_nn
  · have hk0 : 0 < r.val := Nat.pos_of_ne_zero hr0
    let hk := Nat.le_of_lt r.isLt
    have hL : (∑ x, if BMFailAt P δ r x then (μ x).toReal else 0) =
        ∑ x, (fullPrefixLaw P P.rounds le_rfl x).toReal *
          if (bmPrefixState P δ x.1 x.2.1 r.val hk).2 = false ∧
            ¬ HasIntersection (x.2.2.1.truncate hk le_rfl).queries
                (x.2.2.2.truncate hk le_rfl).queries
                (roCacheDom (bmPrefixState P δ x.1 x.2.1 r.val hk).1) ∧
            (if P.speaker r = false then
              ∃ q ∈ roLogQueries (x.2.2.1.log r).entries,
                q ∈ (x.2.2.2.truncate hk le_rfl).queries \
                  roCacheDom (bmPrefixState P δ x.1 x.2.1 r.val hk).1
            else ∃ q ∈ roLogQueries (x.2.2.2.log r).entries,
                q ∈ (x.2.2.1.truncate hk le_rfl).queries \
                  roCacheDom (bmPrefixState P δ x.1 x.2.1 r.val hk).1)
          then 1 else 0 := Finset.sum_congr rfl fun x _ => by unfold BMFailAt; split_ifs <;> ring
    have hpL := bmPrefix_fiber_partition P δ r.val hk (fun _ _ E ab vA vB =>
      if ab = false ∧ ¬ HasIntersection (vA.truncate hk le_rfl).queries
          (vB.truncate hk le_rfl).queries (roCacheDom E) ∧
        (if P.speaker r = false then
          ∃ q ∈ roLogQueries (vA.log r).entries, q ∈ (vB.truncate hk le_rfl).queries \ roCacheDom E
        else ∃ q ∈ roLogQueries (vB.log r).entries,
          q ∈ (vA.truncate hk le_rfl).queries \ roCacheDom E) then 1 else 0)
    dsimp only at hpL
    rw [hL, hpL]
    refine (Finset.sum_le_sum fun T_k _ => Finset.sum_le_sum fun E _ =>
      Finset.sum_le_sum fun ab _ => ?_).trans_eq (bmValid_prefix_const_prob_sum P δ c r.val hk)
    by_cases hex : ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T r.val hk E ab
    · simp only [hex, ↓reduceIte]
      cases ab with
      | true =>
        simp only [Bool.true_eq_false, false_and, ↓reduceIte, mul_zero, ite_self,
          Finset.sum_const_zero]
        exact mul_nonneg hc_nn ((bmPrefixGoodProb_bounds P r.val hk E T_k).1.trans
          (bmPrefixGoodProb_bounds P r.val hk E T_k).2)
      | false =>
        exact (le_of_eq (Finset.sum_congr rfl fun _ _ => by simp)).trans
          (bmFailAt_valid_fiber_le P hsemi δ hδ hη r hk0 T_k E hex)
    · simp [hex]

/-- **Total Failure Bound**: for any seminormal protocol `P`,
`Pr[BMFail P δ] ≤ (P.totalBudget * δ) / (1 - 2 * P.totalBudget * δ) ^ 2`. -/
theorem bmHeavyQueryEve_fail_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hsemi : P.IsSeminormal) (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, if BMFail P δ x then (μ x).toReal else 0) ≤
      ((P.totalBudget : ℝ) * δ) / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2 := by
  classical
  intro μ
  have hunion : (∑ x, if BMFail P δ x then (μ x).toReal else 0) ≤
      ∑ r : Fin P.rounds, ∑ x, if BMFailAt P δ r x then (μ x).toReal else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hf : BMFail P δ x
    · simp only [hf, ↓reduceIte]
      rcases hf with ⟨r, _, hfr⟩
      simpa [hfr] using Finset.single_le_sum
        (f := fun r : Fin P.rounds => if BMFailAt P δ r x then (μ x).toReal else 0)
        (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) (mem_univ r)
    · simp only [hf, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  calc _ ≤ ∑ r : Fin P.rounds,
            (P.stepBound r : ℝ) * (δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2) :=
          hunion.trans (Finset.sum_le_sum fun r _ => bmHeavyQueryEve_failAt_le P hsemi δ hδ hη r)
    _ = (∑ r : Fin P.rounds, (P.stepBound r : ℝ)) *
          (δ / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2) := (Finset.sum_mul _ _ _).symm
    _ = ((P.totalBudget : ℝ) * δ) / (1 - 2 * ((P.totalBudget : ℝ) * δ)) ^ 2 := by
          rw [show (∑ r : Fin P.rounds, (P.stepBound r : ℝ)) = (P.totalBudget : ℝ) from by
            rw [totalBudget]; exact_mod_cast rfl, mul_div_assoc]

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
