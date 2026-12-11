/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BMFailBound

import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.HeavyQuery
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barak–Mahmoody '09 Arbitrary-Round Quadratic Attack in the ROM

This module proves the arbitrary-round random-oracle key-exchange separation attack for every
seminormal-form key-agreement protocol `P : ROMKeyAgreement Query Digest Msg Key` tracked at
https://github.com/cslib-community/cslib-frontier/issues/13735:

* **Key-Recovery Inequalities (`barakMahmoody_success_ge`, `barakMahmoody_success_ge_six`)**:
  `Pr[k_E = k_B] ≥ P.agreementProb - 2 * η / (1 - 2 * η) ^ 2 - 2 * η` where
  `η = P.totalBudget * δ`, and `Pr[k_E = k_B] ≥ P.agreementProb - 6 * P.totalBudget * δ` whenever
  `P.totalBudget * δ ≤ 1 / 8`.
* **Truncated Query-Bounded Attack (`barakMahmoody_attack`, `barakMahmoody_attack_of_pos`)**:
  Markov truncation of `bmHeavyQueryEve` at `Q_max = ⌈48 * q ^ 2 / ε ^ 2⌉` produces an explicit
  strictly `ProbOracleComp.IsQueryBounded Q_max` eavesdropper achieving
  `Pr[k_E = k_B] ≥ P.agreementProb - ε`.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [R. Impagliazzo, S. Rudich, *Limits on the Provable Consequences of One-Way
  Permutations*][ImpagliazzoRudich1989], STOC 1989, 44–61.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

namespace ROMKeyAgreement

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal NNReal

variable {Query Digest Msg Key : Type}

/-! ### Per-Fiber Key-Recovery Inequalities -/

/-- Independent-intersection fiber bound on any valid non-aborted final fiber `(T, E, false)`. -/
private theorem barakMahmoody_indep_fiber_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 ≤ δ)
    (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (hv : bmValid P δ T P.rounds le_rfl E false) :
    open scoped Classical in
    (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
      indepIntersectionCondProb P E T vB) ≤
    2 * ((P.totalBudget : ℝ) * δ) * realPrefixCacheProb P P.rounds le_rfl E T := by
  classical
  have hZ_eq : (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB * (1 : ℝ)) =
      realPrefixCacheProb P P.rounds le_rfl E T := by
    rw [← prefix_fiber_eq_realRun_sum P P.rounds le_rfl T E _]
    unfold realPrefixCacheProb
    exact Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by dsimp only; split_ifs <;> ring
  by_cases hR0 : P.rounds = 0
  · have hzero : ∀ vB, indepIntersectionCondProb P E T vB = 0 := fun vB => by
      unfold indepIntersectionCondProb
      dsimp only
      split_ifs
      · rfl
      · refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun vA _ => ?_))
        have hq0 : vA.queries = ∅ := by
          ext q'
          simp only [PartyRun.queries, PartyRun.allLog, roLogQueries, List.mem_toFinset,
            List.mem_map, List.mem_flatMap, List.mem_finRange, true_and, notMem_empty, iff_false]
          rintro ⟨_, ⟨r, _⟩, _⟩
          exact absurd r.isLt (by omega)
        simp [HasIntersection, hq0]
    simp only [hzero, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg (by positivity) ((bmPrefixGoodProb_bounds P P.rounds le_rfl E T).1.trans
      (bmPrefixGoodProb_bounds P P.rounds le_rfl E T).2)
  · have hRpos : 0 < P.rounds := Nat.pos_of_ne_zero hR0
    have htrT : truncateTranscript le_rfl T = T := funext fun _ => rfl
    let H0 : Query → Digest := fun q => (E q).getD (Classical.choice inferInstance)
    have hst0 : bmPrefixState P δ H0 T P.rounds le_rfl = (E, false) :=
      (bmPrefixState_eq_iff P δ H0 T P.rounds le_rfl E false).mpr
        ⟨hv, fun q d hq => by simp [H0, hq]⟩
    have hnh := bmPrefixState_not_ab_no_heavy P δ H0 T P.rounds hRpos le_rfl (by rw [hst0])
    rw [hst0, htrT] at hnh
    by_cases hpos : 0 < bmPrefixGoodProb P P.rounds le_rfl E T
    · calc _ ≤ ∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
              (2 * ((P.totalBudget : ℝ) * δ)) :=
            Finset.sum_le_sum fun vA _ => Finset.sum_le_sum fun vB _ =>
              mul_le_mul_of_nonneg_left
                (bmGood_indepIntersection_le P E T δ hδ hpos hnh.2 vB) ENNReal.toReal_nonneg
        _ = 2 * ((P.totalBudget : ℝ) * δ) * realPrefixCacheProb P P.rounds le_rfl E T := by
            rw [← hZ_eq, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
    · have hG0 : bmPrefixGoodProb P P.rounds le_rfl E T = 0 :=
        le_antisymm (not_lt.mp hpos) (bmPrefixGoodProb_bounds P P.rounds le_rfl E T).1
      have hC0 : realPrefixCacheProb P P.rounds le_rfl E T = 0 :=
        le_antisymm (by linarith [hnh.1])
          ((bmPrefixGoodProb_bounds P P.rounds le_rfl E T).1.trans
            (bmPrefixGoodProb_bounds P P.rounds le_rfl E T).2)
      have hzero : ∀ vA vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB = 0 := fun vA vB => by
        have hsum0 : (∑ vA', ∑ vB', realRunWithCacheProb P P.rounds le_rfl E T vA' vB') = 0 := by
          simpa only [mul_one] using hZ_eq.trans hC0
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg).mp hsum0 vA (mem_univ vA)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => ENNReal.toReal_nonneg).mp h1 vB
          (mem_univ vB)
      simp [hzero, hC0]

/-- Real intersection on a valid non-aborted final fiber `(T, E, false)` implies `BMFail`. -/
private theorem bmFail_of_valid_fiber_inter (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (hv : bmValid P δ T P.rounds le_rfl E false)
    (x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl)
    (h : roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T)
    (h1 : HasIntersection (x.2.2.1.truncate le_rfl le_rfl).queries
      (x.2.2.2.truncate le_rfl le_rfl).queries (roCacheDom E)) :
    BMFail P δ x := by
  have hTx : x.2.1 = T := funext fun i => congrFun h.2 i
  have hst : bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl = (E, false) :=
    (bmPrefixState_eq_iff P δ x.1 x.2.1 P.rounds le_rfl E false).mpr ⟨hTx ▸ hv, h.1⟩
  refine not_good_imp_bmFailPrefix P δ x P.rounds le_rfl E (fun j hj => ?_) (fun j hj => ?_) h1
  · by_contra hne
    have htr := bmPrefixState_ab_mono P δ x.1 x.2.1 (Nat.le_of_lt hj) le_rfl
      (Bool.eq_true_of_not_eq_false hne)
    rw [hst] at htr
    cases htr
  · have hsub := bmPrefixState_dom_mono P δ x.1 x.2.1 (Nat.le_of_lt hj) le_rfl
    rw [hst] at hsub
    exact hsub

/-- Aborted (`ab = true`) case of the per-fiber recovery inequality. -/
private theorem barakMahmoody_agree_fiber_true (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (δ : ℝ) (hδ : 0 ≤ δ) (T : Fin P.rounds → Msg) (E : ROCache Query Digest) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (μ x).toReal * (if P.aliceKey x.2.2.1.lastState (List.ofFn x.2.1) =
          P.bobKey x.2.2.2.lastState (List.ofFn x.2.1) then 1 else 0) else 0) ≤
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (μ x).toReal * alicePosteriorKeyProb P E x.2.1
          (P.bobKey x.2.2.2.lastState (List.ofFn x.2.1)) else 0) +
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (μ x).toReal * (if true = true then 1 else 0) else 0) +
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (μ x).toReal * (if BMFail P δ x ∧ true = false then 1 else 0) else 0) +
    2 * ((P.totalBudget : ℝ) * δ) * realPrefixCacheProb P P.rounds le_rfl E T := by
  classical
  intro μ
  have h1 : (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (μ x).toReal * (if P.aliceKey x.2.2.1.lastState (List.ofFn x.2.1) =
          P.bobKey x.2.2.2.lastState (List.ofFn x.2.1) then 1 else 0) else 0) ≤
      ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (μ x).toReal * (if true = true then 1 else 0) else 0 :=
    Finset.sum_le_sum fun x _ => by
      by_cases h : roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T
      · by_cases hk : P.aliceKey x.2.2.1.lastState (List.ofFn x.2.1) =
          P.bobKey x.2.2.2.lastState (List.ofFn x.2.1) <;> simp [h, hk, ENNReal.toReal_nonneg]
      · simp [h]
  have h2 : 0 ≤ ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
      (μ x).toReal * alicePosteriorKeyProb P E x.2.1
        (P.bobKey x.2.2.2.lastState (List.ofFn x.2.1)) else 0 :=
    Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact mul_nonneg ENNReal.toReal_nonneg (alicePosteriorKeyProb_bounds P E x.2.1 _).1
      · exact le_rfl
  have h3 : 0 ≤ 2 * ((P.totalBudget : ℝ) * δ) * realPrefixCacheProb P P.rounds le_rfl E T :=
    mul_nonneg (by positivity) ((bmPrefixGoodProb_bounds P P.rounds le_rfl E T).1.trans
      (bmPrefixGoodProb_bounds P P.rounds le_rfl E T).2)
  have h4 : (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
      (μ x).toReal * (if BMFail P δ x ∧ true = false then 1 else 0) else 0) = 0 := by simp
  linarith

/-- Reindex a full-round `(T, E)` fiber sum of a function of `(T, vA, vB)` onto
`realRunWithCacheProb`. -/
private theorem full_fiber_sum_eq_realRun (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (f : (Fin P.rounds → Msg) →
      PartyRun P false P.rounds le_rfl → PartyRun P true P.rounds le_rfl → ℝ) :
    open scoped Classical in
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (fullPrefixLaw P P.rounds le_rfl x).toReal * f x.2.1 x.2.2.1 x.2.2.2 else 0) =
      ∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB * f T vA vB := by
  classical
  refine (Finset.sum_congr rfl fun x _ => ?_).trans
    (prefix_fiber_eq_realRun_sum P P.rounds le_rfl T E (fun vA vB => f T vA vB))
  by_cases h : roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T
  · have hT : x.2.1 = T := funext fun i => congrFun h.2 i
    have hA : x.2.2.1.truncate le_rfl le_rfl = x.2.2.1 := by cases x.2.2.1; rfl
    have hB : x.2.2.2.truncate le_rfl le_rfl = x.2.2.2 := by cases x.2.2.2; rfl
    simp [h, hT, hA, hB]
  · simp [h]

/-- Non-aborted (`ab = false`) case of the per-fiber recovery inequality. -/
private theorem barakMahmoody_agree_fiber_false (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (δ : ℝ) (hδ : 0 ≤ δ) (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (hv : bmValid P δ T P.rounds le_rfl E false) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (μ x).toReal * (if P.aliceKey x.2.2.1.lastState (List.ofFn x.2.1) =
          P.bobKey x.2.2.2.lastState (List.ofFn x.2.1) then 1 else 0) else 0) ≤
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (μ x).toReal * alicePosteriorKeyProb P E x.2.1
          (P.bobKey x.2.2.2.lastState (List.ofFn x.2.1)) else 0) +
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (μ x).toReal * (if false = true then 1 else 0) else 0) +
    (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (μ x).toReal * (if BMFail P δ x ∧ false = false then 1 else 0) else 0) +
    2 * ((P.totalBudget : ℝ) * δ) * realPrefixCacheProb P P.rounds le_rfl E T := by
  classical
  intro μ
  have hA_eq := full_fiber_sum_eq_realRun P T E fun T' vA vB =>
    if P.aliceKey vA.lastState (List.ofFn T') = P.bobKey vB.lastState (List.ofFn T') then 1 else 0
  have hE_eq := full_fiber_sum_eq_realRun P T E fun T' _ vB =>
    alicePosteriorKeyProb P E T' (P.bobKey vB.lastState (List.ofFn T'))
  have hR_le : (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
        if HasIntersection vA.queries vB.queries (roCacheDom E) then 1 else 0) ≤
      ∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
        (μ x).toReal * (if BMFail P δ x ∧ false = false then 1 else 0) else 0 := by
    rw [← prefix_fiber_eq_realRun_sum P P.rounds le_rfl T E _]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h : roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T
    · by_cases h1 : HasIntersection (x.2.2.1.truncate le_rfl le_rfl).queries
        (x.2.2.2.truncate le_rfl le_rfl).queries (roCacheDom E)
      · simp [h, h1, bmFail_of_valid_fiber_inter P δ T E hv x h h1, μ]
      · by_cases hf : BMFail P δ x <;> simp [h, h1, hf, ENNReal.toReal_nonneg, μ]
    · simp [h]
  have hI_le := barakMahmoody_indep_fiber_le P δ hδ T E hv
  have hrec := eve_fiber_recovery_le P T E
  rw [show (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
      (μ x).toReal * (if P.aliceKey x.2.2.1.lastState (List.ofFn x.2.1) =
        P.bobKey x.2.2.2.lastState (List.ofFn x.2.1) then 1 else 0) else 0) = _ from
      (Finset.sum_congr rfl fun _ _ => by congr 1).trans hA_eq,
    show (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
      (μ x).toReal * alicePosteriorKeyProb P E x.2.1
        (P.bobKey x.2.2.2.lastState (List.ofFn x.2.1)) else 0) = _ from
      (Finset.sum_congr rfl fun _ _ => by congr 1).trans hE_eq]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, ite_self, Finset.sum_const_zero] at hR_le ⊢
  linarith

/-- Partitioned agreement bound summing `barakMahmoody_agree_fiber_true` and `_false`. -/
private theorem barakMahmoody_agree_partition_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key] (δ : ℝ) (hδ : 0 ≤ δ) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, (μ x).toReal * (if P.aliceKey x.2.2.1.lastState (List.ofFn x.2.1) =
        P.bobKey x.2.2.2.lastState (List.ofFn x.2.1) then 1 else 0)) ≤
      (∑ x, (μ x).toReal * alicePosteriorKeyProb P (bmHeavyQueryEve P δ x.1 x.2.1).1 x.2.1
        (P.bobKey x.2.2.2.lastState (List.ofFn x.2.1))) +
      (∑ x, if (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 = true then (μ x).toReal else 0) +
      (∑ x, if BMFail P δ x ∧ (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 = false then
        (μ x).toReal else 0) + 2 * ((P.totalBudget : ℝ) * δ) := by
  classical
  intro μ
  have hAbEq : (∑ x, if (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 = true then
        (μ x).toReal else 0) =
      ∑ x, (fullPrefixLaw P P.rounds le_rfl x).toReal *
        if (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 = true then 1 else 0 :=
    Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  have hFNEq : (∑ x, if BMFail P δ x ∧ (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 = false
        then (μ x).toReal else 0) =
      ∑ x, (fullPrefixLaw P P.rounds le_rfl x).toReal * if BMFail P δ x ∧
        (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 = false then 1 else 0 :=
    Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  have hpA := bmPrefix_fiber_partition P δ P.rounds le_rfl (fun _ T _ _ vA vB =>
    if P.aliceKey vA.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T) then 1 else 0)
  have hpE := bmPrefix_fiber_partition P δ P.rounds le_rfl (fun _ T E _ _ vB =>
    alicePosteriorKeyProb P E T (P.bobKey vB.lastState (List.ofFn T)))
  have hpAb := bmPrefix_fiber_partition P δ P.rounds le_rfl (fun _ _ _ ab _ _ =>
    if ab = true then 1 else 0)
  have hpFN := bmPrefix_fiber_partition P δ P.rounds le_rfl (fun H T _ ab vA vB =>
    if BMFail P δ (H, T, vA, vB) ∧ ab = false then 1 else 0)
  dsimp only [bmHeavyQueryEve] at hpA hpE hpAb hpFN ⊢
  rw [hAbEq, hFNEq,
    ← bmValid_prefix_const_prob_sum P δ (2 * ((P.totalBudget : ℝ) * δ)) P.rounds le_rfl,
    hpA, hpE, hpAb, hpFN]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun E _ =>
    Finset.sum_le_sum fun ab _ => ?_
  by_cases hex : ∃ T', truncateTranscript le_rfl T' = T ∧ bmValid P δ T' P.rounds le_rfl E ab
  · simp only [hex, ↓reduceIte]
    rcases hex with ⟨T', hT', hv⟩
    have hTeq : T' = T := funext fun i => congrFun hT' i
    have hfb :
        (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
            (μ x).toReal * (if P.aliceKey x.2.2.1.lastState (List.ofFn x.2.1) =
              P.bobKey x.2.2.2.lastState (List.ofFn x.2.1) then 1 else 0) else 0) ≤
        (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
            (μ x).toReal * alicePosteriorKeyProb P E x.2.1
              (P.bobKey x.2.2.2.lastState (List.ofFn x.2.1)) else 0) +
        (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
            (μ x).toReal * (if ab = true then 1 else 0) else 0) +
        (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript le_rfl x.2.1 = T then
            (μ x).toReal * (if BMFail P δ x ∧ ab = false then 1 else 0) else 0) +
        2 * ((P.totalBudget : ℝ) * δ) * realPrefixCacheProb P P.rounds le_rfl E T := by
      cases ab
      · exact barakMahmoody_agree_fiber_false P δ hδ T E (hTeq ▸ hv)
      · exact barakMahmoody_agree_fiber_true P δ hδ T E
    exact (le_of_eq (Finset.sum_congr rfl fun _ _ => by congr 1)).trans
      (hfb.trans (le_of_eq (congrArg (· + _) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by congr 1)
          (Finset.sum_congr rfl fun _ _ => by congr 1))
        (Finset.sum_congr rfl fun _ _ => by congr 1)))))
  · simp [hex]

/-! ### Main Theorems: Key-Recovery Bound and `O(q^2 / ε^2)`-Query Attack -/

/-- **Barak–Mahmoody Key-Recovery Inequality** (arbitrary-round seminormal protocols):
for `η = P.totalBudget * δ` with `2 * η < 1`,
`Pr[k_E = k_B] ≥ P.agreementProb - 2 * η / (1 - 2 * η) ^ 2 - 2 * η`. -/
theorem barakMahmoody_success_ge (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hsemi : P.IsSeminormal) (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    let η := (P.totalBudget : ℝ) * δ
    let prEve := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal * alicePosteriorKeyProb P (bmHeavyQueryEve P δ H T).1 T
        (P.bobKey vB.lastState (List.ofFn T))
    prEve ≥ P.agreementProb - 2 * η / (1 - 2 * η) ^ 2 - 2 * η := by
  classical
  intro μ η prEve
  have hpr : prEve = ∑ x, (μ x).toReal *
      alicePosteriorKeyProb P (bmHeavyQueryEve P δ x.1 x.2.1).1 x.2.1
        (P.bobKey x.2.2.2.lastState (List.ofFn x.2.1)) :=
    Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => rfl
  have hagr := agreementProb_eq_fullPrefixLaw_sum P
  have hpartSum := barakMahmoody_agree_partition_le P δ hδ
  have hab := bmHeavyQueryEve_abort_le P δ P.rounds le_rfl
  have hfail := bmHeavyQueryEve_fail_le P hsemi δ hδ hη
  dsimp only [μ] at hagr hpartSum hab hfail hpr ⊢
  change (1 / 2 : ℝ) * (∑ x, if (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 = true then
      (μ x).toReal else 0) ≤
    ∑ x, if BMFail P δ x ∧ (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 = true then
      (μ x).toReal else 0 at hab
  change (∑ x, if BMFail P δ x then (μ x).toReal else 0) ≤ η / (1 - 2 * η) ^ 2 at hfail
  have hsplitFail : (∑ x, if BMFail P δ x ∧
        (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 = true then (μ x).toReal else 0) +
      (∑ x, if BMFail P δ x ∧
        (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 = false then (μ x).toReal else 0) =
      ∑ x, if BMFail P δ x then (μ x).toReal else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by
      cases (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 <;>
        by_cases h : BMFail P δ x <;> simp [h]
  have hfn_nn : 0 ≤ ∑ x, if BMFail P δ x ∧
      (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 = false then (μ x).toReal else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hmul2 : 2 * (η / (1 - 2 * η) ^ 2) = 2 * η / (1 - 2 * η) ^ 2 := by ring
  linarith

/-- Clean linear recovery bound: for `P.totalBudget * δ ≤ 1 / 8`,
`Pr[k_E = k_B] ≥ P.agreementProb - 6 * P.totalBudget * δ`. -/
theorem barakMahmoody_success_ge_six (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hsemi : P.IsSeminormal) (δ : ℝ) (hδ : 0 ≤ δ)
    (hη8 : (P.totalBudget : ℝ) * δ ≤ 1 / 8) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    let prEve := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal * alicePosteriorKeyProb P (bmHeavyQueryEve P δ H T).1 T
        (P.bobKey vB.lastState (List.ofFn T))
    prEve ≥ P.agreementProb - 6 * ((P.totalBudget : ℝ) * δ) := by
  intro μ prEve
  let η := (P.totalBudget : ℝ) * δ
  have hη0 : 0 ≤ η := mul_nonneg (Nat.cast_nonneg _) hδ
  have hbase := barakMahmoody_success_ge P hsemi δ hδ (by linarith)
  dsimp only at hbase
  have hsq : (1 / 2 : ℝ) ≤ (1 - 2 * η) ^ 2 := by nlinarith
  have hdiv : 2 * η / (1 - 2 * η) ^ 2 ≤ 4 * η := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

private theorem bmHeavyQueryEve_markov_tail (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 < δ) (Q_max : ℕ) (hQ : 0 < Q_max) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (μ.toOuterMeasure
      {x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl |
        let (H, T, _, _) := x
        Q_max < (roCacheDom (bmHeavyQueryEve P δ H T).1).card}).toReal ≤
      2 * (P.totalBudget : ℝ) / (δ * (Q_max : ℝ)) := by
  intro μ
  have hQR : (0 : ℝ) < Q_max := Nat.cast_pos.mpr hQ
  have hmarkov : (Q_max : ℝ≥0∞) * μ.toOuterMeasure
        {x | let (H, T, _, _) := x; Q_max < (roCacheDom (bmHeavyQueryEve P δ H T).1).card} ≤
      ∑ x, μ x * ((roCacheDom (bmHeavyQueryEve P δ x.1 x.2.1).1).card : ℝ≥0∞) := by
    calc (Q_max : ℝ≥0∞) * μ.toOuterMeasure
          {x | let (H, T, _, _) := x; Q_max < (roCacheDom (bmHeavyQueryEve P δ H T).1).card}
        ≤ (Q_max : ℝ≥0∞) * μ.toOuterMeasure
            {x | (Q_max : ℝ≥0∞) ≤
              ((roCacheDom (bmHeavyQueryEve P δ x.1 x.2.1).1).card : ℝ≥0∞)} :=
          mul_le_mul_of_nonneg_left (μ.toOuterMeasure.mono fun _ hx =>
            show (Q_max : ℝ≥0∞) ≤ ((roCacheDom _).card : ℝ≥0∞) from
              Nat.cast_le.mpr (Nat.le_of_lt hx)) zero_le
      _ ≤ ∑' x, μ x * ((roCacheDom (bmHeavyQueryEve P δ x.1 x.2.1).1).card : ℝ≥0∞) :=
          Cslib.Probability.PMF.mul_toOuterMeasure_le_tsum μ
            (fun x => ((roCacheDom (bmHeavyQueryEve P δ x.1 x.2.1).1).card : ℝ≥0∞)) Q_max
      _ = ∑ x, μ x * ((roCacheDom (bmHeavyQueryEve P δ x.1 x.2.1).1).card : ℝ≥0∞) :=
          tsum_fintype _
  have hne : ∑ x, μ x * ((roCacheDom (bmHeavyQueryEve P δ x.1 x.2.1).1).card : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.natCast_ne_top _)
  ennreal_to_real at hmarkov
  rw [← div_div, le_div_iff₀ hQR, mul_comm]
  exact hmarkov.trans (bmHeavyQueryEve_expected_queries_le P δ hδ)

/-- **Barak–Mahmoody '09 Key-Exchange Attack (`barakMahmoody_attack`)**:
for every seminormal ROM key-agreement protocol `P` with total query budget `q = P.totalBudget > 0`
and every `0 < ε ≤ 1`, setting `δ = ε / (12 * q)` and `Q_max = ⌈48 * q ^ 2 / ε ^ 2⌉` yields an
explicit strictly `ProbOracleComp.IsQueryBounded Q_max` eavesdropper `bmTruncatedOracleComp`
achieving `Pr[k_E = k_B] ≥ P.agreementProb - ε`. -/
theorem barakMahmoody_attack (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hsemi : P.IsSeminormal) (hq : 0 < P.totalBudget)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    open scoped Classical in
    let δ := ε / (12 * (P.totalBudget : ℝ))
    let Q_max := Nat.ceil (48 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2)
    let μ := fullPrefixLaw P P.rounds le_rfl
    let prTruncEve := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        ∑ E' : ROCache Query Digest,
          (((ProbComp.eval ((bmTruncatedOracleComp P δ T Q_max).runLog
            fun q => pure (H q))).map Prod.fst) E').toReal *
            alicePosteriorKeyProb P E' T (P.bobKey vB.lastState (List.ofFn T))
    (∀ T, (bmTruncatedOracleComp P δ T Q_max).IsQueryBounded Q_max) ∧
      prTruncEve ≥ P.agreementProb - ε := by
  classical
  intro δ Q_max μ prTruncEve
  refine ⟨fun T => bmTruncatedOracleComp_isQueryBounded P δ T Q_max, ?_⟩
  have hqR : (0 : ℝ) < P.totalBudget := Nat.cast_pos.mpr hq
  have hδ : 0 < δ := div_pos hε0 (by positivity)
  have hη : (P.totalBudget : ℝ) * δ = ε / 12 := by simp only [δ]; field_simp
  have hQ_ge : 48 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2 ≤ (Q_max : ℝ) := Nat.le_ceil _
  have hQ_pos : 0 < Q_max := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hQ_ge)
  have hsucc := barakMahmoody_success_ge_six P hsemi δ hδ.le (by linarith)
  have hsucc' : P.agreementProb - 6 * (ε / 12) ≤
      ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal * alicePosteriorKeyProb P (bmHeavyQueryEve P δ H T).1 T
        (P.bobKey vB.lastState (List.ofFn T)) := by
    dsimp only at hsucc
    rw [← hη]
    exact hsucc.trans_eq (Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => rfl)
  have htail : _ ≤ ε / 2 := (bmHeavyQueryEve_markov_tail P δ hδ Q_max hQ_pos).trans (by
    rw [div_le_iff₀ (mul_pos hδ (Nat.cast_pos.mpr hQ_pos))]
    have h1 : 2 * (P.totalBudget : ℝ) / (ε / 2) =
        48 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2 * δ := by
      simp only [δ]; field_simp; ring
    have h2 := mul_le_mul_of_nonneg_right hQ_ge hδ.le
    have h3 : 2 * (P.totalBudget : ℝ) ≤ (ε / 2) * ((Q_max : ℝ) * δ) := by
      rw [← div_le_iff₀' (by positivity : (0 : ℝ) < ε / 2)]; linarith
    linarith)
  have hdiff := truncated_eve_recovery_loss_le P (fun H T => (bmHeavyQueryEve P δ H T).1)
    (fun T => bmTruncatedOracleComp P δ T Q_max) Q_max
    (fun H T hfit => bmTruncatedOracleComp_eq_of_card_le P δ H T Q_max hfit)
  have hsingle : (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        (((ProbComp.eval ((bmTruncatedOracleComp P δ T Q_max).runLog
          fun q => pure (H q))).map Prod.fst) (bmHeavyQueryEve P δ H T).1).toReal *
          alicePosteriorKeyProb P (bmHeavyQueryEve P δ H T).1 T
            (P.bobKey vB.lastState (List.ofFn T))) ≤ prTruncEve := by
    dsimp only [prTruncEve]
    refine Finset.sum_le_sum fun ⟨H, T, _, vB⟩ _ => ?_
    dsimp only
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun E' _ =>
      mul_nonneg ENNReal.toReal_nonneg (alicePosteriorKeyProb_bounds P E' T _).1)
      (Finset.mem_univ (bmHeavyQueryEve P δ H T).1)) ENNReal.toReal_nonneg
  dsimp only [μ] at hdiff hsingle
  linarith

/-- Unconditional form of `barakMahmoody_attack` for any `ε > 0` (clamping `ε' = min ε 1`). -/
theorem barakMahmoody_attack_of_pos (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hsemi : P.IsSeminormal) (hq : 0 < P.totalBudget) (ε : ℝ) (hε : 0 < ε) :
    open scoped Classical in
    let ε' := min ε 1
    let δ := ε' / (12 * (P.totalBudget : ℝ))
    let Q_max := Nat.ceil (48 * (P.totalBudget : ℝ) ^ 2 / ε' ^ 2)
    let μ := fullPrefixLaw P P.rounds le_rfl
    let prTruncEve := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        ∑ E' : ROCache Query Digest,
          (((ProbComp.eval ((bmTruncatedOracleComp P δ T Q_max).runLog
            fun q => pure (H q))).map Prod.fst) E').toReal *
            alicePosteriorKeyProb P E' T (P.bobKey vB.lastState (List.ofFn T))
    (∀ T, (bmTruncatedOracleComp P δ T Q_max).IsQueryBounded Q_max) ∧
      prTruncEve ≥ P.agreementProb - ε := by
  intro ε' δ Q_max μ prTruncEve
  have ⟨hb, hrec⟩ := barakMahmoody_attack P hsemi hq ε' (lt_min hε zero_lt_one) (min_le_right ε 1)
  exact ⟨hb, by linarith [min_le_left ε 1]⟩

/-! ### Non-Vacuity Witness -/

/-- Minimal 1-turn seminormal `ROMKeyAgreement` over `Fin 2 → Bool` for witness verification. -/
private abbrev bmWitnessROKA : ROMKeyAgreement (Fin 2) Bool Unit Bool where
  rounds := 1
  speaker _ := false
  StateA := Unit
  StateB := Unit
  initA := ()
  initB := ()
  aliceStep _ _ _ := ProbOracleComp.query 0 >>= fun _ => pure ((), ())
  bobStep _ _ _ := ProbOracleComp.query 0 >>= fun _ => pure ((), ())
  aliceKey _ _ := true
  bobKey _ _ := true
  stepBound _ := 1
  aliceStep_bounded _ _ _ _ := by
    simpa using (ProbOracleComp.IsQueryBounded.query
      (spec := ROSpec (Fin 2) Bool) 0).bind fun _ => OracleComp.IsCostBounded.pure ((), ()) 0
  bobStep_bounded _ _ _ _ := by
    simpa using (ProbOracleComp.IsQueryBounded.query
      (spec := ROSpec (Fin 2) Bool) 0).bind fun _ => OracleComp.IsCostBounded.pure ((), ()) 0

/-- Concrete non-vacuity witness for `barakMahmoody_attack` (`ε = 1 / 4`, `Q_max = 768`):
every hypothesis is inhabited and the recovery bound `≥ 3 / 4` strictly beats random guessing. -/
private example :
    let δ := (1 / 4 : ℝ) / (12 * (bmWitnessROKA.totalBudget : ℝ))
    let Q_max := Nat.ceil (48 * (bmWitnessROKA.totalBudget : ℝ) ^ 2 / (1 / 4 : ℝ) ^ 2)
    let μ := bmWitnessROKA.fullPrefixLaw bmWitnessROKA.rounds le_rfl
    Q_max = 768 ∧
    (∀ T, (bmWitnessROKA.bmTruncatedOracleComp δ T Q_max).IsQueryBounded Q_max) ∧
    (∑ x : (Fin 2 → Bool) × (Fin 1 → Unit) ×
        bmWitnessROKA.PartyRun false 1 le_rfl × bmWitnessROKA.PartyRun true 1 le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        ∑ E' : ROCache (Fin 2) Bool,
          (((ProbComp.eval ((bmWitnessROKA.bmTruncatedOracleComp δ T Q_max).runLog
            fun q => pure (H q))).map Prod.fst) E').toReal *
            bmWitnessROKA.alicePosteriorKeyProb E' T
              (bmWitnessROKA.bobKey vB.lastState (List.ofFn T))) ≥ 3 / 4 := by
  intro δ Q_max μ
  have hbud : bmWitnessROKA.totalBudget = 1 := by decide
  have hbudR : (bmWitnessROKA.totalBudget : ℝ) = 1 := by exact_mod_cast hbud
  have hQ : Q_max = 768 := by simp only [Q_max, hbudR]; norm_num
  have hagree : bmWitnessROKA.agreementProb = 1 :=
    (bmWitnessROKA.toKeyExchange_correct_iff).mp fun _ _ hmem => by
      simp only [toKeyExchange, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨⟨_, _, _⟩, _, rfl⟩
      rfl
  have ⟨hb, hrec⟩ := bmWitnessROKA.barakMahmoody_attack (fun _ => le_rfl) (by decide)
    (1 / 4) (by norm_num) (by norm_num)
  dsimp only [δ, Q_max, μ] at hrec ⊢
  rw [hagree] at hrec
  exact ⟨hQ, hb, by linarith⟩

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
