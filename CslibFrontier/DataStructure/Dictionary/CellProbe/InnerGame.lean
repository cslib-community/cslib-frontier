/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.CellProbe.Consistency
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.Coding.PrefixFreeEntropy
import CslibFrontier.Probability.Coding.SetSeparator
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.LRATTauto
import CslibFrontier.Tactic.LinarithCast
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Inner Communication Game and Consistency Probability Bound

Section 5's single-segment inner communication game and entropy compression argument from Li, Liang,
Yu, and Zhou ([LiLiangYuZhou2023]; locators follow `arXiv:2306.02253v3`, printed page `p` = PDF page
`p + 1`), proving Lemma 5.1, Lemma 4.4, and Claim 4.2's far-candidate expectation bound.

Pinned source: [LiLiangYuZhou2023] (`arXiv:2306.02253v3`), Section 4.2, pp. 14–16 (PDF pp. 15–17);
Section 4.3, Claim 4.2, pp. 17–18 (PDF pp. 18–19), Definition 4.3, p. 17 (PDF p. 18), and
Lemma 4.4, p. 18 (PDF p. 19); Section 5, Lemma 5.1, p. 21 (PDF p. 22); Section 5.1, Steps 1–6 and
Eq. (10), pp. 22–23 (PDF pp. 23–24); Section 5.2, Eqs. (11)–(14) and binomial log estimates,
pp. 24–25 (PDF pp. 25–26).

Original formalization adaptations: (1) `IsCappedConsistent` and `IsSeedConsistent` incorporate the
deterministic `c = 1` probe cap `|S_A|, |S_B| ≤ m * t` on `{W = 1}`, avoiding conditional probe
inflation in Eq. (11); (2) Step 3 uses `exists_prefixFree_separator_code` (`β = 2`, expected length
`≤ 4 * m * t + 7`), yielding `6 * m * t` in `hbudget`; (3) key-value assignments are tracked on
`Fin V` (`1 ≤ V`) so the `+ (n + m) * log₂ V` value entropy cancels in Eq. (12).

## Main definitions

* `IsSeedConsistent`: single-segment probe-capped consistency on `HardKeyValSeed`.
* `innerPoolDist`, `section5Dist`, `section5LtHalfDist`, `segmentRestDist`,
  `segmentRestLtHalfDist`: generic and specialized conditional `(seed, B)` candidate-pool
  distributions.

## Main results

* `toReal_innerPoolDist_apply`, `prob_innerPoolDist_eq`,
  `prob_and_expect_innerPoolDist_lt_half_le`: generic density, event-probability, and `< m / 2`
  intersection aggregation laws for `innerPoolDist`.
* `prob_isCappedConsistent_section5_le`, `prob_isCappedConsistent_section5_lt_half_le`: Lemma 5.1
  and Lemma 4.4 over `Finset.univ \ K`.
* `prob_isCappedConsistent_segmentRest_le`, `prob_isCappedConsistent_segmentRest_lt_half_le`,
  `expected_card_cappedConsistent_segmentRest_lt_half_le`: Lemma 5.1, Lemma 4.4, and Claim 4.2 over
  the remaining multi-round pool `s.insertedSet t₀ r_rest`.

## References

* [T. Li, J. Liang, H. Yu and R. Zhou, *Tight Cell-Probe Lower Bounds for Dynamic Succinct
  Dictionaries*][LiLiangYuZhou2023], Sections 4.2, 4.3, and 5 (`arXiv:2306.02253v3`).
-/

public section

namespace Cslib.DataStructure.Dictionary.CellProbe

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.BitString Cslib.Probability Cslib.Probability.Coding InformationTheory
open Finset (orderSubset orderSubset_apply image_orderSubset orderSubset_congr
  orderSubset_eq_of_embSetPermEquiv_fst image_perm_trans embSetPermEquiv
  embSetPermEquiv_symm_apply embSetPermEquiv_fst embSetPermEquiv_perm_trans)
open scoped BigOperators ENNReal

private def candPrefix {U V m : ℕ} (d b : Fin m → Fin U) (kv : Fin U → Fin V) (r : ℕ) :
    List (Dynamic.Op U) :=
  ((List.finRange m).take r).flatMap fun i =>
    [Dynamic.Op.query (d i), Dynamic.Op.delete (d i), Dynamic.Op.insert (b i) (kv (b i)).val]

private theorem length_candPrefix {U V m r : ℕ} (d b : Fin m → Fin U) (kv : Fin U → Fin V)
    (hr : r ≤ m) : (candPrefix d b kv r).length = 3 * r := by
  rw [candPrefix, List.length_flatMap_of_forall_length_eq (k := 3) (fun _ _ => rfl),
    List.length_take, List.length_finRange, Nat.min_eq_left hr, Nat.mul_comm]

private theorem candPrefix_succ {U V m r : ℕ} (d b : Fin m → Fin U) (kv : Fin U → Fin V)
    (hr : r < m) : candPrefix d b kv (r + 1) = candPrefix d b kv r ++
      [Dynamic.Op.query (d ⟨r, hr⟩), Dynamic.Op.delete (d ⟨r, hr⟩),
        Dynamic.Op.insert (b ⟨r, hr⟩) (kv (b ⟨r, hr⟩)).val] := by
  have hget : (List.finRange m)[r]'(by simpa using hr) = ⟨r, hr⟩ := by simp
  rw [candPrefix, List.take_add_one, List.getElem?_eq_getElem (by simpa using hr), hget]
  simp [candPrefix]

private def queryOutAt {U : ℕ} (outs : List (Σ o : Dynamic.Op U, Dynamic.Op.Result o)) (r : ℕ) :
    Option ℕ :=
  match outs[3 * r]? with | some ⟨.query _, res⟩ => res | _ => none

private theorem queryOutAt_runInterval {U V m cells w : ℕ}
    (D : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (t_start : ℕ) (mem : Mem cells w)
    (d b : Fin m → Fin U) (kv : Fin U → Fin V) (r : Fin m) :
    queryOutAt (D.runInterval t_start mem (candidateQueryDeleteInsertOps d b kv)).1 r.val =
      ((D.step (t_start + 3 * r.val) (.query (d r))).run
        (D.runInterval t_start mem (candPrefix d b kv r.val)).2).1 := by
  have hsplit : candidateQueryDeleteInsertOps d b kv = candPrefix d b kv r.val ++
      ([Dynamic.Op.query (d r), Dynamic.Op.delete (d r), Dynamic.Op.insert (b r) (kv (b r)).val] ++
        ((List.finRange m).drop (r.val + 1)).flatMap fun i =>
          [.query (d i), .delete (d i), .insert (b i) (kv (b i)).val]) := by
    have hfr : List.finRange m = (List.finRange m).take r.val ++
        (r :: (List.finRange m).drop (r.val + 1)) := by
      conv_lhs => rw [← List.take_append_drop r.val (List.finRange m)]
      rw [List.drop_eq_getElem_cons (by simp [r.isLt])]; simp
    simp only [candidateQueryDeleteInsertOps, candPrefix]
    conv_lhs => rw [hfr]
    rw [List.flatMap_append, List.flatMap_cons]
  rw [hsplit, IndexedScheme.runInterval_append]
  have hlen_c := length_candPrefix d b kv r.isLt.le
  have hlen_l : (D.runInterval t_start mem (candPrefix d b kv r.val)).1.length = 3 * r.val :=
    (D.length_runInterval_fst t_start mem _).trans hlen_c
  rw [hlen_c, queryOutAt, List.getElem?_append_right hlen_l.le]
  simp [hlen_l, IndexedScheme.runInterval_cons]

private noncomputable def passesDeletionTest {U V m cells w : ℕ}
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (step₀ : ℕ)
    (C_mix : Mem cells w) (mask : Finset (Fin cells)) (B : Finset (Fin U)) (hB : B.card = m)
    (π σ : Equiv.Perm (Fin m)) (kv : Fin U → Fin V)
    (D_cand : Finset (Fin U)) (hD : D_cand.card = m) : Prop :=
  let ops_cand := candidateQueryDeleteInsertOps (orderSubset D_cand hD σ) (orderSubset B hB π) kv
  D_det.probedCellsInterval step₀ C_mix ops_cand ⊆ mask ∧
    ∀ r : Fin m, (queryOutAt (D_det.runInterval step₀ C_mix ops_cand).1 r.val).isSome

private theorem step_candPrefix {U V n m k : ℕ}
    {pref_bef : List (Dynamic.Op U)} {d b : Fin m → Fin U} {kv : Fin U → Fin V} (hk : k < m)
    (hvh_k : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U)
      (pref_bef ++ candPrefix d b kv k))
    (hcard_k : (Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U)
      (pref_bef ++ candPrefix d b kv k)).1).card ≤ n)
    (hd_some : (((Dynamic.spec U V n).run (Dictionary.empty U)
      (pref_bef ++ candPrefix d b kv k)).1 (d ⟨k, hk⟩)).isSome) :
    let s_k := ((Dynamic.spec U V n).run (Dictionary.empty U) (pref_bef ++ candPrefix d b kv k)).1
    (Dynamic.spec U V n).ValidHistory (Dictionary.empty U)
        (pref_bef ++ candPrefix d b kv (k + 1)) ∧
      ((Dynamic.spec U V n).run (Dictionary.empty U) (pref_bef ++ candPrefix d b kv (k + 1))).1 =
        Function.update (Function.update s_k (d ⟨k, hk⟩) none) (b ⟨k, hk⟩)
          (some (kv (b ⟨k, hk⟩)).val) ∧
      (Dictionary.dom (Function.update (Function.update s_k (d ⟨k, hk⟩) none) (b ⟨k, hk⟩)
        (some (kv (b ⟨k, hk⟩)).val))).card ≤ n := by
  set pref_k := pref_bef ++ candPrefix d b kv k
  set s_k := ((Dynamic.spec U V n).run (Dictionary.empty U) pref_k).1
  obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp hd_some
  have hpos : 1 ≤ (Dictionary.dom s_k).card :=
    Finset.card_pos.mpr ⟨d ⟨k, hk⟩, Dictionary.mem_dom_iff.mpr ⟨v₀, hv₀⟩⟩
  have hcard_del : (Dictionary.dom (Function.update s_k (d ⟨k, hk⟩) none)).card < n := by
    rw [Dynamic.card_dom_delete_eq_of_isSome hd_some]; omega
  have hupd_le (s : Dictionary.State U) (u : Fin U) (v : ℕ) :
      (Dictionary.dom (Function.update s u (some v))).card ≤ (Dictionary.dom s).card + 1 := by
    refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_insert_le u (Dictionary.dom s))
    by_cases hxu : x = u
    · subst hxu; exact Finset.mem_insert_self _ _
    · rw [Dictionary.mem_dom_iff, Function.update_of_ne hxu, ← Dictionary.mem_dom_iff] at hx
      exact Finset.mem_insert_of_mem hx
  dsimp only; rw [candPrefix_succ d b kv hk, ← List.append_assoc,
    StateTransitionSpec.validHistory_append,
    (Dynamic.spec U V n).run_append (Dictionary.empty U) pref_k]
  dsimp only
  exact ⟨⟨hvh_k, trivial, trivial, ⟨Or.inl hcard_del, (kv (b ⟨k, hk⟩)).isLt⟩, trivial⟩, rfl,
    (hupd_le _ _ _).trans (by omega)⟩

private theorem queryOutAt_candPrefix_eq {U V n t₀ m cells w : ℕ}
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    {pref_bef : List (Dynamic.Op U)} (hlen_bef : pref_bef.length = n + 3 * t₀)
    (ht : t₀ + m ≤ n) {d b : Fin m → Fin U} {kv : Fin U → Fin V} (r : Fin m)
    (hvh : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U)
      (pref_bef ++ candPrefix d b kv r.val)) :
    queryOutAt (D_det.runInterval (n + 3 * t₀) (D_det.runSeq pref_bef).2
        (candidateQueryDeleteInsertOps d b kv)).1 r.val =
      ((Dynamic.spec U V n).run (Dictionary.empty U)
        (pref_bef ++ candPrefix d b kv r.val)).1 (d r) := by
  have hlen : (pref_bef ++ candPrefix d b kv r.val).length = n + 3 * t₀ + 3 * r.val := by
    rw [List.length_append, hlen_bef, length_candPrefix d b kv r.isLt.le]
  have hmem : (D_det.runSeq (pref_bef ++ candPrefix d b kv r.val)).2 =
      (D_det.runInterval (n + 3 * t₀) (D_det.runSeq pref_bef).2
        (candPrefix d b kv r.val)).2 := by
    rw [IndexedScheme.runSeq, IndexedScheme.runInterval_append, Nat.zero_add, hlen_bef]; rfl
  have hdec := congrFun (decodeDict_runSeq_eq (M := 4 * n) hcorr hvh (by omega)) (d r)
  dsimp only [decodeDict] at hdec
  rw [queryOutAt_runInterval, ← hmem, ← hlen, hdec]

private theorem subset_union_of_passesDeletionTest {U V n t₀ m cells w : ℕ}
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    {pref_bef : List (Dynamic.Op U)}
    (hvh_bef : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_bef)
    (hlen_bef : pref_bef.length = n + 3 * t₀) (ht : t₀ + m ≤ n)
    (hK_le : (Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1).card ≤ n)
    {C_after : Mem cells w} {mask : Finset (Fin cells)} {B D_cand : Finset (Fin U)}
    (hB : B.card = m) (hD : D_cand.card = m) {π σ : Equiv.Perm (Fin m)} {kv : Fin U → Fin V}
    (hpass : passesDeletionTest D_det (n + 3 * t₀)
      (mixMem (D_det.runSeq pref_bef).2 C_after mask) mask B hB π σ kv D_cand hD) :
    D_cand ⊆ Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1 ∪ B := by
  set s₀ := ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1
  set d_c := orderSubset D_cand hD σ; set b_c := orderSubset B hB π
  obtain ⟨hsub_mask, hqs⟩ := hpass
  have hrun_eq := (D_det.runInterval_eq_of_eq_on_probedCellsInterval (n + 3 * t₀)
    (candidateQueryDeleteInsertOps d_c b_c kv) fun _ hj => (mixMem_of_mem (hsub_mask hj)).symm).1
  have hind : ∀ k ≤ m,
      let pref_k := pref_bef ++ candPrefix d_c b_c kv k
      let s_k := ((Dynamic.spec U V n).run (Dictionary.empty U) pref_k).1
      (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_k ∧
        (Dictionary.dom s_k).card ≤ n ∧ Dictionary.dom s_k ⊆ Dictionary.dom s₀ ∪ B ∧
        ∀ r : Fin m, r.val < k → d_c r ∈ Dictionary.dom s₀ ∪ B := fun k hk => by
    induction k with
    | zero =>
      simp only [candPrefix, List.take_zero, List.flatMap_nil, List.append_nil]
      exact ⟨hvh_bef, hK_le, Finset.subset_union_left, fun _ hr => (Nat.not_lt_zero _ hr).elim⟩
    | succ k ih =>
      obtain ⟨hvh_k, hcard_k, hdom_k, hmem_k⟩ := ih (Nat.le_of_succ_le hk)
      let r₀ : Fin m := ⟨k, hk⟩
      have hsk_some : (((Dynamic.spec U V n).run (Dictionary.empty U)
          (pref_bef ++ candPrefix d_c b_c kv k)).1 (d_c r₀)).isSome := by
        rw [← queryOutAt_candPrefix_eq hcorr hlen_bef ht r₀ hvh_k, hrun_eq]; exact hqs r₀
      have hd_in_sk : d_c r₀ ∈ Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U)
          (pref_bef ++ candPrefix d_c b_c kv k)).1 :=
        Dictionary.mem_dom_iff.mpr (Option.isSome_iff_exists.mp hsk_some)
      obtain ⟨hvh_s, hrun_s, hcard_s⟩ := step_candPrefix hk hvh_k hcard_k hsk_some
      dsimp only; rw [hrun_s]; refine ⟨hvh_s, hcard_s, fun x hx => ?_, fun r hr =>
        (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (hmem_k r)
          fun heq => (Fin.ext heq : r = r₀) ▸ hdom_k hd_in_sk⟩
      by_cases hxb : x = b_c r₀
      · exact hxb ▸ Finset.mem_union_right _
          (by rw [orderSubset_apply]; exact Finset.orderEmbOfFin_mem _ _ _)
      · rw [Dictionary.mem_dom_iff, Function.update_of_ne hxb] at hx
        by_cases hxd : x = d_c r₀
        · subst hxd; rw [Function.update_self] at hx; obtain ⟨_, hx⟩ := hx; cases hx
        · rw [Function.update_of_ne hxd, ← Dictionary.mem_dom_iff] at hx; exact hdom_k hx
  intro x hx; rw [← image_orderSubset D_cand hD σ, Finset.mem_image] at hx
  obtain ⟨r, _, rfl⟩ := hx; exact (hind m le_rfl).2.2.2 r r.isLt

private theorem passesDeletionTest_and_queryOutAt_eq {U V n t₀ m cells w : ℕ}
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    {pref_bef : List (Dynamic.Op U)}
    (hvh_bef : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_bef)
    (hlen_bef : pref_bef.length = n + 3 * t₀) (ht : t₀ + m ≤ n)
    (hK_le : (Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1).card ≤ n)
    {B D : Finset (Fin U)} (hB : B.card = m) (hD : D.card = m)
    (hDK : D ⊆ Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1)
    (hBK : Disjoint B (Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1))
    {kv : Fin U → Fin V}
    (hs₀_val : ∀ u ∈ Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1,
      ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1 u = some (kv u).val)
    {C_after : Mem cells w} {mask : Finset (Fin cells)} {π σ : Equiv.Perm (Fin m)}
    (hmask : D_det.probedCellsInterval (n + 3 * t₀) (D_det.runSeq pref_bef).2
      (candidateQueryDeleteInsertOps (orderSubset D hD σ) (orderSubset B hB π) kv) ⊆ mask) :
    let C_mix := mixMem (D_det.runSeq pref_bef).2 C_after mask
    let ops_B := candidateQueryDeleteInsertOps (orderSubset D hD σ) (orderSubset B hB π) kv
    passesDeletionTest D_det (n + 3 * t₀) C_mix mask B hB π σ kv D hD ∧
      ∀ r : Fin m, queryOutAt (D_det.runInterval (n + 3 * t₀) C_mix ops_B).1 r.val =
        some (kv (orderSubset D hD σ r)).val := by
  dsimp only
  set C_bef := (D_det.runSeq pref_bef).2; set C_mix := mixMem C_bef C_after mask
  set d := orderSubset D hD σ; set b := orderSubset B hB π
  set ops_B := candidateQueryDeleteInsertOps d b kv
  obtain ⟨hout_eq, _, hcells_eq, _⟩ :=
    runInterval_mixMem_eq_of_probedCellsInterval_subset D_det (n + 3 * t₀) C_bef C_after mask
      ops_B hmask
  have hind : ∀ k ≤ m,
      let pref_k := pref_bef ++ candPrefix d b kv k
      let s_k := ((Dynamic.spec U V n).run (Dictionary.empty U) pref_k).1
      (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_k ∧
        (Dictionary.dom s_k).card ≤ n ∧
        ∀ r : Fin m, k ≤ r.val → s_k (d r) = some (kv (d r)).val := fun k hk => by
    induction k with
    | zero =>
      simp only [candPrefix, List.take_zero, List.flatMap_nil, List.append_nil, Nat.zero_le,
        forall_const]
      exact ⟨hvh_bef, hK_le, fun r =>
        hs₀_val (d r) (hDK (by rw [orderSubset_apply]; exact Finset.orderEmbOfFin_mem D hD (σ r)))⟩
    | succ k ih =>
      obtain ⟨hvh_k, hcard_k, hval_k⟩ := ih (Nat.le_of_succ_le hk)
      let r₀ : Fin m := ⟨k, hk⟩
      have hsk_some : (((Dynamic.spec U V n).run (Dictionary.empty U)
          (pref_bef ++ candPrefix d b kv k)).1 (d r₀)).isSome := by rw [hval_k r₀ le_rfl]; rfl
      obtain ⟨hvh_s, hrun_s, hcard_s⟩ := step_candPrefix hk hvh_k hcard_k hsk_some
      dsimp only; rw [hrun_s]; refine ⟨hvh_s, hcard_s, fun r hr => ?_⟩
      have hne_d : d r ≠ d r₀ := fun heq => by
        have := congrArg Fin.val (d.injective heq); dsimp [r₀] at this; omega
      have hbr₀ : b r₀ ∈ B := by rw [orderSubset_apply]; exact Finset.orderEmbOfFin_mem B hB (π r₀)
      have hdr : d r ∈ D := by rw [orderSubset_apply]; exact Finset.orderEmbOfFin_mem D hD (σ r)
      have hne_b : d r ≠ b r₀ := fun heq => Finset.disjoint_left.mp hBK (heq ▸ hbr₀) (hDK hdr)
      rw [Function.update_of_ne hne_b, Function.update_of_ne hne_d]
      exact hval_k r (Nat.le_of_succ_le hr)
  have hq_eq : ∀ r : Fin m,
      queryOutAt (D_det.runInterval (n + 3 * t₀) C_mix ops_B).1 r.val = some (kv (d r)).val := by
    intro r; obtain ⟨hvh_r, _, hval_r⟩ := hind r.val r.isLt.le
    rw [hout_eq, queryOutAt_candPrefix_eq hcorr hlen_bef ht r hvh_r]
    exact hval_r r le_rfl
  exact ⟨⟨hcells_eq ▸ hmask, fun r => by rw [hq_eq r]; rfl⟩, hq_eq⟩

@[ext]
private structure InnerKeyConfig (U n m g : ℕ) where
  K : Finset (Fin U)
  D : Finset (Fin U)
  A : Finset (Fin U)
  B : Finset (Fin U)
  card_K : K.card = n
  D_sub : D ⊆ K
  card_D : D.card = m
  disj_AK : Disjoint A K
  card_A : A.card = m
  disj_BK : Disjoint B K
  card_B : B.card = m
  card_inter : (A ∩ B).card = g
  deriving DecidableEq

private abbrev innerKeySigma (U n m g : ℕ) :=
  Σ (K : ↥((Finset.univ : Finset (Fin U)).powersetCard n)),
    ↥(K.val.powersetCard m) ×
      Σ (A : ↥((Finset.univ \ K.val).powersetCard m)),
        ↥(((Finset.univ \ K.val).powersetCard m).filter fun B => (A.val ∩ B).card = g)

private def innerKeyEquivSigma (U n m g : ℕ) :
    InnerKeyConfig U n m g ≃ innerKeySigma U n m g where
  toFun c :=
    ⟨⟨c.K, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c.card_K⟩⟩,
      ⟨c.D, Finset.mem_powersetCard.mpr ⟨c.D_sub, c.card_D⟩⟩,
      ⟨c.A, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, c.disj_AK⟩, c.card_A⟩⟩,
      ⟨c.B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, c.disj_BK⟩, c.card_B⟩, c.card_inter⟩⟩⟩
  invFun s :=
    match s with
    | ⟨⟨K, hK⟩, ⟨D, hD⟩, ⟨A, hA⟩, ⟨B, hB⟩⟩ =>
      let ⟨_, hKc⟩ := Finset.mem_powersetCard.mp hK
      let ⟨hDK, hDc⟩ := Finset.mem_powersetCard.mp hD
      let ⟨hAs, hAc⟩ := Finset.mem_powersetCard.mp hA
      let ⟨hBm, hBi⟩ := Finset.mem_filter.mp hB
      let ⟨hBs, hBc⟩ := Finset.mem_powersetCard.mp hBm
      ⟨K, D, A, B, hKc, hDK, hDc, (Finset.subset_sdiff.mp hAs).2, hAc,
        (Finset.subset_sdiff.mp hBs).2, hBc, hBi⟩
  left_inv c := by cases c; rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl

private instance (U n m g : ℕ) : Fintype (InnerKeyConfig U n m g) :=
  Fintype.ofEquiv (innerKeySigma U n m g) (innerKeyEquivSigma U n m g).symm

private abbrev InnerTarget (U V n m g : ℕ) :=
  Σ c : InnerKeyConfig U n m g, (↥(c.K ∪ c.B) → Fin V)

private theorem card_innerTarget (U V n m g : ℕ) (_hn : n ≤ U) :
    Fintype.card (InnerTarget U V n m g) = U.choose n * n.choose m * (U - n).choose m *
      m.choose g * (U - n - m).choose (m - g) * V ^ (n + m) := by
  have hcfg : Fintype.card (InnerKeyConfig U n m g) =
      U.choose n * n.choose m * (U - n).choose m * m.choose g * (U - n - m).choose (m - g) := by
    rw [Fintype.card_congr (innerKeyEquivSigma U n m g), Fintype.card_sigma]
    have hK (K : ↥((Finset.univ : Finset (Fin U)).powersetCard n)) :
        Fintype.card (↥(K.val.powersetCard m) × Σ (A : ↥((Finset.univ \ K.val).powersetCard m)),
          ↥(((Finset.univ \ K.val).powersetCard m).filter fun B => (A.val ∩ B).card = g)) =
        n.choose m * ((U - n).choose m * (m.choose g * (U - n - m).choose (m - g))) := by
      have hKc := (Finset.mem_powersetCard.mp K.property).2
      have hsdiff : (Finset.univ \ K.val).card = U - n := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K.val)
        simp only [Finset.card_univ, Fintype.card_fin, hKc] at h; omega
      rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, hKc, Fintype.card_sigma]
      have hA (A : ↥((Finset.univ \ K.val).powersetCard m)) :
          Fintype.card ↥(((Finset.univ \ K.val).powersetCard m).filter
            fun B => (A.val ∩ B).card = g) = m.choose g * (U - n - m).choose (m - g) := by
        obtain ⟨hAsub, hAc⟩ := Finset.mem_powersetCard.mp A.property
        rw [Fintype.card_coe, card_inter_filter_powersetCard hAsub hAc, hsdiff]
      simp_rw [hA, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_coe,
        Finset.card_powersetCard, hsdiff]
    simp_rw [hK, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    ring
  rw [Fintype.card_sigma]
  have hval (c : InnerKeyConfig U n m g) : Fintype.card (↥(c.K ∪ c.B) → Fin V) = V ^ (n + m) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Finset.card_union_of_disjoint c.disj_BK.symm, c.card_K, c.card_B]
  simp_rw [hval, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcfg]

private def InnerKeyConfig.perm {U n m g : ℕ} (τ : Equiv.Perm (Fin U))
    (c : InnerKeyConfig U n m g) : InnerKeyConfig U n m g where
  K := c.K.map τ.toEmbedding
  D := c.D.map τ.toEmbedding
  A := c.A.map τ.toEmbedding
  B := c.B.map τ.toEmbedding
  card_K := by simp [c.card_K]
  D_sub := Finset.map_subset_map.mpr c.D_sub
  card_D := by simp [c.card_D]
  disj_AK := (Finset.disjoint_map τ.toEmbedding).mpr c.disj_AK
  card_A := by simp [c.card_A]
  disj_BK := (Finset.disjoint_map τ.toEmbedding).mpr c.disj_BK
  card_B := by simp [c.card_B]
  card_inter := by rw [← Finset.map_inter, Finset.card_map, c.card_inter]

private def cfgTag {U n m g : ℕ} (c : InnerKeyConfig U n m g) (x : Fin U) :
    Bool × Bool × Bool × Bool :=
  (decide (x ∈ c.K), decide (x ∈ c.D), decide (x ∈ c.A), decide (x ∈ c.B))

private def cfgFiberCard (U n m g : ℕ) : Bool × Bool × Bool × Bool → ℕ
  | (true, true, false, false) => m
  | (true, false, false, false) => n - m
  | (false, false, true, true) => g
  | (false, false, true, false) => m - g
  | (false, false, false, true) => m - g
  | (false, false, false, false) => U - (n + (2 * m - g))
  | _ => 0

private theorem card_cfgTag_fiber {U n m g : ℕ} (c : InnerKeyConfig U n m g)
    (b : Bool × Bool × Bool × Bool) :
    Fintype.card {x : Fin U // cfgTag c x = b} = cfgFiberCard U n m g b := by
  rw [Fintype.card_subtype]
  have hS (S : Finset (Fin U)) {b₁ b₂ b₃ b₄ : Bool}
      (h : ∀ x, (x ∈ c.D → x ∈ c.K) → (x ∈ c.A → x ∉ c.K) → (x ∈ c.B → x ∉ c.K) →
        (cfgTag c x = (b₁, b₂, b₃, b₄) ↔ x ∈ S) := by
        intro x; simp only [cfgTag, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not,
          Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, Finset.mem_univ]; tauto) :
      (Finset.univ.filter fun x => cfgTag c x = (b₁, b₂, b₃, b₄)).card = S.card :=
    congrArg Finset.card (Finset.ext fun x => by
      simpa using h x (fun h => c.D_sub h) (fun h => Finset.disjoint_left.mp c.disj_AK h)
        (fun h => Finset.disjoint_left.mp c.disj_BK h))
  have hAB := Finset.card_union_add_card_inter c.A c.B
  have hAB' := Finset.card_le_card (Finset.inter_subset_left (s₁ := c.A) (s₂ := c.B))
  simp only [c.card_A, c.card_B, c.card_inter] at hAB hAB'
  rcases b with ⟨bK, bD, bA, bB⟩
  cases bK <;> cases bD <;> cases bA <;> cases bB
  all_goals try exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ h => by
    simp only [cfgTag, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at h
    first
      | exact h.1 (c.D_sub h.2.1)
      | exact Finset.disjoint_left.mp c.disj_AK h.2.2.1 h.1
      | exact Finset.disjoint_left.mp c.disj_BK h.2.2.2 h.1)
  · refine (hS (Finset.univ \ (c.K ∪ (c.A ∪ c.B)))).trans ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint
      (Finset.disjoint_union_right.mpr ⟨c.disj_AK.symm, c.disj_BK.symm⟩), c.card_K,
      Finset.card_univ, Fintype.card_fin, cfgFiberCard]
    omega
  · refine (hS (c.B \ (c.A ∩ c.B))).trans ?_
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, c.card_B, c.card_inter]; rfl
  · refine (hS (c.A \ (c.A ∩ c.B))).trans ?_
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, c.card_A, c.card_inter]; rfl
  · exact (hS (c.A ∩ c.B)).trans c.card_inter
  · refine (hS (c.K \ c.D)).trans ?_
    rw [Finset.card_sdiff_of_subset c.D_sub, c.card_K, c.card_D]; rfl
  · exact (hS c.D).trans c.card_D

private theorem exists_perm_innerKeyConfig {U n m g : ℕ}
    (c₁ c₂ : InnerKeyConfig U n m g) : ∃ τ : Equiv.Perm (Fin U), c₁.perm τ = c₂ := by
  have hc (b : Bool × Bool × Bool × Bool) :
      Fintype.card {x // cfgTag c₁ x = b} = Fintype.card {x // cfgTag c₂ x = b} :=
    (card_cfgTag_fiber c₁ b).trans (card_cfgTag_fiber c₂ b).symm
  let τ : Equiv.Perm (Fin U) :=
    (Equiv.sigmaFiberEquiv (cfgTag c₁)).symm.trans
      ((Equiv.sigmaCongrRight fun b => Fintype.equivOfCardEq (hc b)).trans
        (Equiv.sigmaFiberEquiv (cfgTag c₂)))
  have htag (x : Fin U) : cfgTag c₂ (τ x) = cfgTag c₁ x :=
    ((Fintype.equivOfCardEq (hc (cfgTag c₁ x))) ⟨x, rfl⟩).property
  have hiff (y : Fin U) :
      (τ.symm y ∈ c₁.K ↔ y ∈ c₂.K) ∧ (τ.symm y ∈ c₁.D ↔ y ∈ c₂.D) ∧
        (τ.symm y ∈ c₁.A ↔ y ∈ c₂.A) ∧ (τ.symm y ∈ c₁.B ↔ y ∈ c₂.B) := by
    have h := htag (τ.symm y); rw [τ.apply_symm_apply] at h
    simpa only [cfgTag, Prod.mk.injEq, decide_eq_decide] using h.symm
  refine ⟨τ, InnerKeyConfig.ext ?_ ?_ ?_ ?_⟩ <;> ext y <;>
    simp only [InnerKeyConfig.perm, Finset.mem_map_equiv, hiff]

private def offsetEmb {N : ℕ} (off m : ℕ) (h : off + m ≤ N) : Fin m ↪ Fin N where
  toFun r := ⟨off + r.val, by omega⟩
  inj' _ _ heq := Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)

@[simp]
private theorem offsetEmb_apply {N : ℕ} (off m : ℕ) (h : off + m ≤ N) (r : Fin m) :
    offsetEmb off m h r = ⟨off + r.val, by omega⟩ := rfl

private def slotEmb {n : ℕ} (t₀ m : ℕ) (ht : t₀ + m ≤ n) : Fin m ⊕ Fin m ↪ Fin (2 * n) where
  toFun := Sum.elim (offsetEmb t₀ m (by omega)) (offsetEmb (n + t₀) m (by omega))
  inj' a b h := by
    rcases a with a | a <;> rcases b with b | b <;>
      have hv := congrArg Fin.val h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, offsetEmb_apply] at hv
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))

private noncomputable def slotPerm {n : ℕ} (t₀ m : ℕ) (ht : t₀ + m ≤ n)
    (α β : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (2 * n)) :=
  Equiv.Perm.viaEmbeddingHom (slotEmb t₀ m ht) (Equiv.sumCongr α β)

private theorem slotPerm_del {n : ℕ} (t₀ m : ℕ) (ht : t₀ + m ≤ n)
    (α β : Equiv.Perm (Fin m)) (r : Fin m) :
    slotPerm t₀ m ht α β ⟨t₀ + r.val, by omega⟩ = ⟨t₀ + (α r).val, by omega⟩ :=
  Equiv.Perm.viaEmbedding_apply (Equiv.sumCongr α β) (slotEmb t₀ m ht) (Sum.inl r)

private theorem slotPerm_ins {n : ℕ} (t₀ m : ℕ) (ht : t₀ + m ≤ n)
    (α β : Equiv.Perm (Fin m)) (r : Fin m) :
    slotPerm t₀ m ht α β ⟨n + t₀ + r.val, by omega⟩ = ⟨n + t₀ + (β r).val, by omega⟩ :=
  Equiv.Perm.viaEmbedding_apply (Equiv.sumCongr α β) (slotEmb t₀ m ht) (Sum.inr r)

private theorem slotPerm_symm {n : ℕ} (t₀ m : ℕ) (ht : t₀ + m ≤ n)
    (α β : Equiv.Perm (Fin m)) :
    (slotPerm t₀ m ht α β).symm = slotPerm t₀ m ht α.symm β.symm :=
  (map_inv (Equiv.Perm.viaEmbeddingHom (slotEmb t₀ m ht)) (Equiv.sumCongr α β)).symm

private theorem slotPerm_mem_Ico {n : ℕ} (t₀ m : ℕ) (ht : t₀ + m ≤ n)
    (α β : Equiv.Perm (Fin m)) {L R : ℕ}
    (h₁ : (∀ r : Fin m, L ≤ t₀ + r.val ∧ t₀ + r.val < R) ∨
      (∀ r : Fin m, ¬(L ≤ t₀ + r.val ∧ t₀ + r.val < R)))
    (h₂ : (∀ r : Fin m, L ≤ n + t₀ + r.val ∧ n + t₀ + r.val < R) ∨
      (∀ r : Fin m, ¬(L ≤ n + t₀ + r.val ∧ n + t₀ + r.val < R)))
    (i : Fin (2 * n)) :
    (L ≤ (slotPerm t₀ m ht α β i).val ∧ (slotPerm t₀ m ht α β i).val < R) ↔
      (L ≤ i.val ∧ i.val < R) := by
  by_cases hi : i ∈ Set.range (slotEmb t₀ m ht)
  · rcases hi with ⟨r | r, rfl⟩
    · rw [slotPerm, Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
      change (L ≤ t₀ + (α r).val ∧ t₀ + (α r).val < R) ↔ (L ≤ t₀ + r.val ∧ t₀ + r.val < R)
      rcases h₁ with h | h <;> simp [h]
    · rw [slotPerm, Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
      change (L ≤ n + t₀ + (β r).val ∧ n + t₀ + (β r).val < R) ↔
        (L ≤ n + t₀ + r.val ∧ n + t₀ + r.val < R)
      rcases h₂ with h | h <;> simp [h]
  · rw [slotPerm, Equiv.Perm.viaEmbeddingHom_apply,
      Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hi]

private theorem image_offsetEmb_perm_eq {U N L k : ℕ} (h : L + k ≤ N) (γ : Equiv.Perm (Fin N))
    (hγ : ∀ i : Fin N, (L ≤ (γ i).val ∧ (γ i).val < L + k) ↔ (L ≤ i.val ∧ i.val < L + k))
    (pk : Fin N ↪ Fin U) :
    Finset.univ.image ((offsetEmb L k h).trans (γ.toEmbedding.trans pk)) =
      Finset.univ.image ((offsetEmb L k h).trans pk) := by
  ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    offsetEmb_apply, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨r, rfl⟩
    have hi := (hγ ⟨L + r.val, by omega⟩).mpr (by dsimp; omega)
    exact ⟨⟨(γ ⟨L + r.val, by omega⟩).val - L, by omega⟩, congrArg pk (Fin.ext (by dsimp; omega))⟩
  · rintro ⟨r, rfl⟩
    let j := γ.symm ⟨L + r.val, by omega⟩
    have hj : L ≤ j.val ∧ j.val < L + k := by
      rw [← hγ j]; dsimp [j]; rw [Equiv.apply_symm_apply]; dsimp; omega
    refine ⟨⟨j.val - L, by omega⟩, ?_⟩
    have heq : (⟨L + (j.val - L), by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
    rw [heq]; dsimp [j]; rw [Equiv.apply_symm_apply]

/-- Pushforward invariance under an equivariant bijection preserving real point masses of `μ`. -/
theorem toReal_map_apply_equiv {Ω β : Type*} [Finite Ω]
    (μ : PMF Ω) (f : Ω → β) (eΩ : Ω ≃ Ω) (eβ : β ≃ β)
    (hμ : ∀ ω, (μ (eΩ ω)).toReal = (μ ω).toReal)
    (hcomm : ∀ ω, f (eΩ ω) = eβ (f ω)) (b : β) :
    ((μ.map f) (eβ b)).toReal = ((μ.map f) b).toReal := by
  classical
  let _ := Fintype.ofFinite Ω
  rw [PMF.map_apply_toReal, PMF.map_apply_toReal, ← eΩ.sum_comp]
  exact Finset.sum_congr rfl fun ω _ => by simp [hμ ω, hcomm ω, eβ.injective.eq_iff]

/-- A finite `PMF` with constant real point mass has mass `(Fintype.card β)⁻¹` everywhere. -/
theorem toReal_eq_inv_card_of_const {β : Type*} [Fintype β] (q : PMF β)
    (hconst : ∀ y₁ y₂, (q y₁).toReal = (q y₂).toReal) (y₀ : β) :
    (q y₀).toReal = (Fintype.card β : ℝ)⁻¹ := by
  have hsum := PMF.sum_toReal q
  simp_rw [fun y => hconst y y₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

open Classical in
/-- Pointwise indicator form of `windowDict` for a `HardKeyValSeed`. -/
theorem HardKeyValSeed.windowDict_eq_ite {U V n t : ℕ} (s : HardKeyValSeed U V n)
    (ht : t ≤ n) :
    (windowDict s.permKeyEmb (fun idx => s.kv (s.permKeyEmb idx)) t ht).val =
      fun u => if u ∈ s.activeKeys t ht then some (s.kv u).val else none := by
  rw [windowDict_coe]; funext u; split_ifs with hu
  · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hu
    rw [dictOfEmb_apply_self, windowVals_apply, windowEmb_apply]
  · exact dictOfEmb_apply_eq_none _ _ fun k heq =>
      hu (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, heq⟩)

open Classical in
/-- Decoded dictionary at meta-step `t ≤ n` of `s.modeOps withQueries`. -/
theorem HardKeyValSeed.decodeDict_memAt_modeOps (withQueries : Bool) {U V n t cells w : ℕ}
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (modeHorizon withQueries n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (s : HardKeyValSeed U V n) (ht : t ≤ n) :
    decodeDict D_det (n + modeStride withQueries * t)
        (memAt D_det (s.modeOps withQueries) (n + modeStride withQueries * t)) =
      fun u => if u ∈ s.activeKeys t ht then some (s.kv u).val else none := by
  have hlen := s.length_take_modeOps withQueries ht
  have hdec := decodeDict_runSeq_eq hcorr (s.validHistory_take_modeOps withQueries ht)
    (by rw [hlen]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) n)
  rw [hlen] at hdec
  exact hdec.trans ((s.run_take_modeOps_fst withQueries ht).trans (s.windowDict_eq_ite ht))

open Classical in
/-- Three-piece prefix-free difference code `(I_AB, Δ_set, C_A|_{Δ_set})` recovering the true
post-segment memory `C_A` from `(mixMem C_bef C_A mask, ops_B)`. -/
noncomputable def postMemDiffCode {Op : Type*} {Result : Op → Type} {cells w : ℕ}
    (D : IndexedScheme Op Result cells w) (step₀ : ℕ) (C_bef : Mem cells w)
    (mask : Finset (Fin cells)) (ops_A ops_B : List Op) : List Bool :=
  let C_A := (D.runInterval step₀ C_bef ops_A).2
  let C_mix := mixMem C_bef C_A mask
  let SB_sim := D.probedCellsInterval step₀ C_mix ops_B
  let CB_sim := (D.runInterval step₀ C_mix ops_B).2
  let I_AB := D.probedCellsInterval step₀ C_bef ops_A ∩ SB_sim
  let Δ_set := I_AB.filter fun j => C_A j ≠ CB_sim j
  encodeRestr SB_sim (fun j => decide (j ∈ I_AB)) ++
    (encodeRestr I_AB (fun j => decide (j ∈ Δ_set)) ++ encodeRestr Δ_set C_A)

open Classical in
/-- Given matching mixed memories `C_mix` and candidate operations `ops_B`, a prefix relation on
`postMemDiffCode ... ++ tail` equates the difference codes, preserves the tail prefix, equates
`S_B`, and recovers `C_A`. -/
theorem postMemDiffCode_prefix_imp {Op : Type*} {Result : Op → Type} {cells w : ℕ}
    (D : IndexedScheme Op Result cells w) (step₀ : ℕ)
    {C_bef₁ C_bef₂ : Mem cells w} {mask₁ mask₂ : Finset (Fin cells)}
    {ops_A₁ ops_A₂ ops_B₁ ops_B₂ : List Op} {tail₁ tail₂ : List Bool}
    (hcm : mixMem C_bef₁ (D.runInterval step₀ C_bef₁ ops_A₁).2 mask₁ =
      mixMem C_bef₂ (D.runInterval step₀ C_bef₂ ops_A₂).2 mask₂)
    (hopsB : ops_B₁ = ops_B₂)
    (hsub₁ : D.probedCellsInterval step₀ C_bef₁ ops_B₁ ⊆ mask₁)
    (hsub₂ : D.probedCellsInterval step₀ C_bef₂ ops_B₂ ⊆ mask₂)
    (hdisj₁ : Disjoint (D.probedCellsInterval step₀ C_bef₁ ops_A₁ \
      D.probedCellsInterval step₀ C_bef₁ ops_B₁) mask₁)
    (hdisj₂ : Disjoint (D.probedCellsInterval step₀ C_bef₂ ops_A₂ \
      D.probedCellsInterval step₀ C_bef₂ ops_B₂) mask₂)
    (hpref : postMemDiffCode D step₀ C_bef₁ mask₁ ops_A₁ ops_B₁ ++ tail₁ <+:
      postMemDiffCode D step₀ C_bef₂ mask₂ ops_A₂ ops_B₂ ++ tail₂) :
    postMemDiffCode D step₀ C_bef₁ mask₁ ops_A₁ ops_B₁ =
      postMemDiffCode D step₀ C_bef₂ mask₂ ops_A₂ ops_B₂ ∧
      tail₁ <+: tail₂ ∧
      D.probedCellsInterval step₀ C_bef₁ ops_B₁ = D.probedCellsInterval step₀ C_bef₂ ops_B₂ ∧
      (D.runInterval step₀ C_bef₁ ops_A₁).2 = (D.runInterval step₀ C_bef₂ ops_A₂).2 := by
  set C_A₁ := (D.runInterval step₀ C_bef₁ ops_A₁).2
  set C_A₂ := (D.runInterval step₀ C_bef₂ ops_A₂).2
  set C_mix₁ := mixMem C_bef₁ C_A₁ mask₁; set C_mix₂ := mixMem C_bef₂ C_A₂ mask₂
  set SB₁ := D.probedCellsInterval step₀ C_mix₁ ops_B₁
  set SB₂ := D.probedCellsInterval step₀ C_mix₂ ops_B₂
  set CB₁ := (D.runInterval step₀ C_mix₁ ops_B₁).2
  set CB₂ := (D.runInterval step₀ C_mix₂ ops_B₂).2
  set I₁ := D.probedCellsInterval step₀ C_bef₁ ops_A₁ ∩ SB₁
  set I₂ := D.probedCellsInterval step₀ C_bef₂ ops_A₂ ∩ SB₂
  set Δ₁ := I₁.filter fun j => C_A₁ j ≠ CB₁ j
  set Δ₂ := I₂.filter fun j => C_A₂ j ≠ CB₂ j
  have hSB_sim : SB₁ = SB₂ := by dsimp only [SB₁, SB₂]; rw [hcm, hopsB]
  have hSB_eq₁ := (runInterval_mixMem_eq_of_probedCellsInterval_subset D step₀ C_bef₁ C_A₁ mask₁
    ops_B₁ hsub₁).2.2.1
  have hSB_eq₂ := (runInterval_mixMem_eq_of_probedCellsInterval_subset D step₀ C_bef₂ C_A₂ mask₂
    ops_B₂ hsub₂).2.2.1
  change encodeRestr SB₁ (fun j => decide (j ∈ I₁)) ++
      (encodeRestr I₁ (fun j => decide (j ∈ Δ₁)) ++ encodeRestr Δ₁ C_A₁) ++ tail₁ <+:
    encodeRestr SB₂ (fun j => decide (j ∈ I₂)) ++
      (encodeRestr I₂ (fun j => decide (j ∈ Δ₂)) ++ encodeRestr Δ₂ C_A₂) ++ tail₂ at hpref
  simp only [List.append_assoc] at hpref
  obtain ⟨hm₁, hp2⟩ := prefix_append_of_length_eq (by simp [length_encodeRestr, hSB_sim]) hpref
  have hI : I₁ = I₂ :=
    encodeRestr_subset_inj Finset.inter_subset_right Finset.inter_subset_right hSB_sim hm₁
  obtain ⟨hm₂, hp3⟩ := prefix_append_of_length_eq (by simp [length_encodeRestr, hI]) hp2
  have hΔ : Δ₁ = Δ₂ :=
    encodeRestr_subset_inj (Finset.filter_subset _ _) (Finset.filter_subset _ _) hI hm₂
  obtain ⟨hm₃, htail⟩ := prefix_append_of_length_eq (by simp [length_encodeRestr, hΔ]) hp3
  refine ⟨show encodeRestr SB₁ _ ++ (encodeRestr I₁ _ ++ encodeRestr Δ₁ C_A₁) = _ by
      rw [hm₁, hm₂, hm₃]; rfl,
    htail, hSB_eq₁.symm.trans (hSB_sim.trans hSB_eq₂), funext fun j => ?_⟩
  by_cases hjΔ : j ∈ Δ₁
  · exact encodeRestr_inj hΔ hm₃ j hjΔ
  · by_cases hjI : j ∈ I₁
    · have h1 : C_A₁ j = CB₁ j := of_not_not fun hne => hjΔ (Finset.mem_filter.mpr ⟨hjI, hne⟩)
      have h2 : C_A₂ j = CB₂ j :=
        of_not_not fun hne => (hΔ ▸ hjΔ) (Finset.mem_filter.mpr ⟨hI ▸ hjI, hne⟩)
      simp only [h1, h2, CB₁, CB₂, hcm, hopsB]
    · have hrec {C_bef : Mem cells w} {mask : Finset (Fin cells)} {ops_A ops_B : List Op}
          (hsub : D.probedCellsInterval step₀ C_bef ops_B ⊆ mask)
          (hdisj : Disjoint (D.probedCellsInterval step₀ C_bef ops_A \
            D.probedCellsInterval step₀ C_bef ops_B) mask)
          (hnot : j ∉ D.probedCellsInterval step₀ C_bef ops_A ∩
            D.probedCellsInterval step₀ (mixMem C_bef (D.runInterval step₀ C_bef ops_A).2 mask)
              ops_B) :
          (D.runInterval step₀ C_bef ops_A).2 j =
            mixMem C_bef (D.runInterval step₀ C_bef ops_A).2 mask j := by
        have hSB_eq := (runInterval_mixMem_eq_of_probedCellsInterval_subset D step₀ C_bef
          (D.runInterval step₀ C_bef ops_A).2 mask ops_B hsub).2.2.1
        have hsep : mask ∩ D.probedCellsInterval step₀ C_bef ops_A ⊆
            D.probedCellsInterval step₀ C_bef ops_B := fun x hx => by
          obtain ⟨hxm, hxA⟩ := Finset.mem_inter.mp hx; by_contra hnxB
          exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hxA, hnxB⟩) hxm
        exact (mixMem_eq_postMem_of_notMem_inter D step₀ C_bef ops_A mask _ hsep
          (by rwa [hSB_eq] at hnot)).symm
      exact (hrec hsub₁ hdisj₁ hjI).trans ((congrFun hcm j).trans
        (hrec hsub₂ hdisj₂ (show j ∉ I₂ from hI ▸ hjI)).symm)

open Classical in
/-- Under `IsCappedConsistent` and `S_B ⊆ mask`, the 3-piece post-memory difference code has
length at most `2 * m * t + γ * m * w`. -/
theorem length_postMemDiffCode_le {Op : Type*} {Result : Op → Type} {cells w m : ℕ} {γ t : ℝ}
    (D : IndexedScheme Op Result cells w) (step₀ : ℕ) (C_bef : Mem cells w)
    (mask : Finset (Fin cells)) (ops_A ops_B : List Op)
    (hcons : IsCappedConsistent D step₀ C_bef γ m t ops_A ops_B)
    (hsub : D.probedCellsInterval step₀ C_bef ops_B ⊆ mask) :
    ((postMemDiffCode D step₀ C_bef mask ops_A ops_B).length : ℝ) ≤
      2 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) := by
  obtain ⟨hΔ_le, _, hSB_cap⟩ := hcons
  set C_A := (D.runInterval step₀ C_bef ops_A).2
  set C_mix := mixMem C_bef C_A mask
  obtain ⟨_, _, hSB_eq, hCB_on⟩ :=
    runInterval_mixMem_eq_of_probedCellsInterval_subset D step₀ C_bef C_A mask ops_B hsub
  have hΔ_eq :
      ((D.probedCellsInterval step₀ C_bef ops_A ∩
          D.probedCellsInterval step₀ C_mix ops_B).filter fun j =>
          C_A j ≠ (D.runInterval step₀ C_mix ops_B).2 j).card =
      ((D.probedCellsInterval step₀ C_bef ops_A ∩
          D.probedCellsInterval step₀ C_bef ops_B).filter fun j =>
          C_A j ≠ (D.runInterval step₀ C_bef ops_B).2 j).card := by
    rw [hSB_eq]; congr 1
    exact Finset.filter_congr fun j hj => by rw [hCB_on j (Finset.inter_subset_right hj)]
  have hI_le : (((D.probedCellsInterval step₀ C_bef ops_A ∩
      D.probedCellsInterval step₀ C_mix ops_B).card : ℕ) : ℝ) ≤ (m : ℝ) * t := by
    rw [hSB_eq]
    exact (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans hSB_cap
  have hΔ_w : (((w * ((D.probedCellsInterval step₀ C_bef ops_A ∩
      D.probedCellsInterval step₀ C_mix ops_B).filter fun j =>
      C_A j ≠ (D.runInterval step₀ C_mix ops_B).2 j).card : ℕ) : ℝ)) ≤
      γ * (m : ℝ) * (w : ℝ) := by
    rw [hΔ_eq, Nat.cast_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hΔ_le (Nat.cast_nonneg w)
  simp only [postMemDiffCode, List.length_append, length_encodeRestr_bool,
    length_encodeRestr_fin_two_pow, Nat.cast_add]
  linarith [hSB_eq ▸ hSB_cap]

/-- Single-segment probe-capped consistency on `HardKeyValSeed` ([LiLiangYuZhou2023], Definition 4.3
and Section 5.1, adapted with the deterministic `c = 1` probe cap `|S_A|, |S_B| ≤ m * t`). -/
@[expose] def IsSeedConsistent {U V n cells w : ℕ}
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n) (γ t : ℝ) (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    Prop :=
  ∃ hB : B.card = m,
    IsCappedConsistent D_det (n + 3 * t₀) (D_det.runSeq (s.ops.take (n + 3 * t₀))).2 γ m t
      (elemSlice n 3 s.ops t₀ (t₀ + m)) (s.candidateOps t₀ m ht₀ B hB)

private def pkeyActive {U n : ℕ} (pk : Fin (2 * n) ↪ Fin U) (t₀ : ℕ) (ht : t₀ ≤ n) :
    Finset (Fin U) := Finset.univ.map (windowEmb pk t₀ ht)

private def pkeyDelEmb {U n : ℕ} (pk : Fin (2 * n) ↪ Fin U) (t₀ m : ℕ) (ht : t₀ + m ≤ n) :
    Fin m ↪ Fin U := segDeletedKeys pk (1 : Equiv.Perm (Fin n)) t₀ m ht

private def pkeyInsEmb {U n : ℕ} (pk : Fin (2 * n) ↪ Fin U) (t₀ r : ℕ) (ht : t₀ + r ≤ n) :
    Fin r ↪ Fin U := (offsetEmb (n + t₀) r (by omega)).trans pk

private theorem segInsertedKeys_eq_pkeyInsEmb {U V n t₀ r : ℕ} (s : HardKeyValSeed U V n)
    (ht : t₀ + r ≤ n) :
    segInsertedKeys s.keys t₀ r ht = pkeyInsEmb s.permKeyEmb t₀ r ht := by
  apply Function.Embedding.ext; intro j
  simp only [pkeyInsEmb, HardKeyValSeed.permKeyEmb, segInsertedKeys_apply,
    Function.Embedding.trans_apply, offsetEmb_apply, Equiv.coe_toEmbedding]
  rw [liftDelPerm_apply_ge s.delPerm (by omega) (by omega)]
  exact congrArg s.keys (Fin.ext (by dsimp; omega))

private theorem segDeletedKeys_eq_pkeyDelEmb {U V n t₀ m : ℕ} (s : HardKeyValSeed U V n)
    (ht : t₀ + m ≤ n) :
    segDeletedKeys s.keys s.delPerm t₀ m ht = pkeyDelEmb s.permKeyEmb t₀ m ht := by
  apply Function.Embedding.ext; intro r
  simp only [pkeyDelEmb, HardKeyValSeed.permKeyEmb, segDeletedKeys_apply, Equiv.Perm.coe_one,
    id_eq, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  rw [liftDelPerm_apply_lt s.delPerm (by omega)]

private theorem insertedSet_eq_pkeyInsEmb {U V n t₀ r : ℕ} (s : HardKeyValSeed U V n)
    (ht : t₀ + r ≤ n) :
    s.insertedSet t₀ r ht = Finset.univ.image (pkeyInsEmb s.permKeyEmb t₀ r ht) := by
  rw [HardKeyValSeed.insertedSet, segInsertedKeys_eq_pkeyInsEmb]

/-- Advancing the active window by `m` meta-operations deletes `segDeletedKeys` and inserts
`insertedSet`. -/
theorem HardKeyValSeed.activeKeys_add {U V n t₀ m : ℕ} (s : HardKeyValSeed U V n)
    (ht₀ : t₀ + m ≤ n) :
    s.activeKeys (t₀ + m) ht₀ =
      (s.activeKeys t₀ (by omega) \
        Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)) ∪
      s.insertedSet t₀ m ht₀ := by
  rw [insertedSet_eq_pkeyInsEmb, segDeletedKeys_eq_pkeyDelEmb]
  ext u
  simp only [HardKeyValSeed.activeKeys, pkeyDelEmb, pkeyInsEmb, Finset.mem_map, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, windowEmb_apply,
    segDeletedKeys_apply, Equiv.Perm.coe_one, id_eq, Function.Embedding.trans_apply,
    offsetEmb_apply]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k.val < n - m
    · refine Or.inl ⟨⟨⟨m + k.val, by omega⟩, congrArg s.permKeyEmb (Fin.ext (by dsimp; omega))⟩,
        fun ⟨r, hr⟩ => by
          have := congrArg Fin.val (s.permKeyEmb.injective hr); dsimp at this; omega⟩
    · exact Or.inr ⟨⟨k.val - (n - m), by omega⟩,
        congrArg s.permKeyEmb (Fin.ext (by dsimp; omega))⟩
  · rintro (⟨⟨k, rfl⟩, hnotD⟩ | ⟨r, rfl⟩)
    · have hge : m ≤ k.val := by
        by_contra hlt; exact hnotD ⟨⟨k.val, by omega⟩, congrArg s.permKeyEmb (Fin.ext rfl)⟩
      exact ⟨⟨k.val - m, by omega⟩, congrArg s.permKeyEmb (Fin.ext (by dsimp; omega))⟩
    · exact ⟨⟨n - m + r.val, by omega⟩, congrArg s.permKeyEmb (Fin.ext (by dsimp; omega))⟩

private theorem pkeyActive_eq_image_offsetEmb {U n : ℕ} (pk : Fin (2 * n) ↪ Fin U) (t₀ : ℕ)
    (ht : t₀ ≤ n) :
    pkeyActive pk t₀ ht = Finset.univ.image ((offsetEmb t₀ n (by omega)).trans pk) := by
  ext u; simp [pkeyActive]

open Classical in
/-- Joint `(seed, B)` distribution drawing `s` uniformly from `HardKeyValSeed U V n` and `B`
uniformly from a nonempty candidate pool `F s`. -/
noncomputable def innerPoolDist {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (F : HardKeyValSeed U V n → Finset (Finset (Fin U))) (hne : ∀ s, (F s).Nonempty) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  (PMF.uniformOfFintype (HardKeyValSeed U V n)).bind fun s =>
    letI : Nonempty ↥(F s) := (hne s).to_subtype
    (PMF.uniformOfFintype ↥(F s)).map fun B => (s, B.val)

open Classical in
/-- Event probability under `innerPoolDist` when every pool `F s` has constant cardinality `C`. -/
theorem prob_innerPoolDist_eq {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (F : HardKeyValSeed U V n → Finset (Finset (Fin U))) {C : ℕ}
    (hC : ∀ s, (F s).card = C) (hne : ∀ s, (F s).Nonempty)
    (ev : HardKeyValSeed U V n → Finset (Fin U) → Prop) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    (((innerPoolDist hU hV F hne).map fun sb => decide (ev sb.1 sb.2)) true).toReal =
      (C : ℝ)⁻¹ * ∑ s, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
        (((F s).filter (ev s)).card : ℝ) := by
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  rw [innerPoolDist, _root_.PMF.map_bind, PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : Nonempty ↥(F s) := (hne s).to_subtype
  rw [_root_.PMF.map_comp, PMF.map_apply_toReal]
  have hinner : (∑ b : ↥(F s),
      if true = decide (ev s b.val) then ((PMF.uniformOfFintype ↥(F s)) b).toReal else 0) =
      (C : ℝ)⁻¹ * (((F s).filter (ev s)).card : ℝ) := by
    simp only [PMF.uniformOfFintype_apply, Fintype.card_coe, hC s, ENNReal.toReal_inv,
      true_eq_decide_iff]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 1; norm_cast
    rw [Finset.card_filter, Finset.sum_coe_sort (F s) fun B => if ev s B then 1 else 0,
      Finset.card_filter]
  dsimp only [Function.comp_def]; rw [hinner]; ring

open Classical in
/-- Pointwise probability mass of `innerPoolDist` at `(s, B)`. -/
theorem toReal_innerPoolDist_apply {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (F : HardKeyValSeed U V n → Finset (Finset (Fin U))) (hne : ∀ s, (F s).Nonempty)
    (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    ((innerPoolDist hU hV F hne) (s, B)).toReal =
      if B ∈ F s then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / ((F s).card : ℝ)
      else 0 := by
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  rw [innerPoolDist, PMF.bind_apply_toReal, Finset.sum_eq_single s (fun s' _ hs' => by
    have : Nonempty ↥(F s') := (hne s').to_subtype
    simp [Ne.symm hs']) (by simp)]
  have : Nonempty ↥(F s) := (hne s).to_subtype
  rw [PMF.map_apply_toReal]
  split_ifs with hB
  · rw [Finset.sum_eq_single ⟨B, hB⟩
      (fun b _ hb => by simp [show B ≠ b.val from fun h => hb (Subtype.ext h.symm)]) (by simp)]
    simp [div_eq_mul_inv]
  · rw [Finset.sum_eq_zero fun b _ => by simp [show B ≠ b.val from fun h => hB (h ▸ b.property)],
      mul_zero]

private theorem sdiff_union_sdiff_cancel {α : Type*} [DecidableEq α] {K D A : Finset α}
    (hDK : D ⊆ K) (hAK : Disjoint A K) : (((K \ D) ∪ A) \ A) ∪ D = K := by
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
  lrat_tauto [(Finset.disjoint_left.mp hAK) (a := x), @hDK x]

private theorem innerTarget_mk_eq {U V n m g : ℕ} {c₁ c₂ : InnerKeyConfig U n m g}
    {kv₁ kv₂ : Fin U → Fin V} (hc : c₁ = c₂) (hv : ∀ u ∈ c₁.K ∪ c₁.B, kv₁ u = kv₂ u) :
    (⟨c₁, fun u => kv₁ u.val⟩ : InnerTarget U V n m g) = ⟨c₂, fun u => kv₂ u.val⟩ := by
  subst hc; exact congrArg (Sigma.mk c₁) (funext fun ⟨u, hu⟩ => hv u hu)

private theorem logb_card_innerTarget {U V n m g : ℕ} (hU : 4 * n ≤ U) (hV : 1 ≤ V)
    (hm_n : 2 * m ≤ n) (hg : g < m / 2) :
    Real.logb 2 (Fintype.card (InnerTarget U V n m g)) =
      Real.logb 2 (U.choose n) + Real.logb 2 (n.choose m) + Real.logb 2 ((U - n).choose m) +
        Real.logb 2 (m.choose g) + Real.logb 2 ((U - n - m).choose (m - g)) +
        ((n + m : ℕ) : ℝ) * Real.logb 2 V := by
  rw [card_innerTarget U V n m g (by omega)]
  have hc1 : (0 : ℝ) < (U.choose n : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc2 : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc3 : (0 : ℝ) < ((U - n).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc4 : (0 : ℝ) < (m.choose g : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc5 : (0 : ℝ) < ((U - n - m).choose (m - g) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hcV : (0 : ℝ) < (V : ℝ) ^ (n + m) := pow_pos (by exact_mod_cast hV) _
  push_cast
  rw [Real.logb_mul (by positivity) hcV.ne', Real.logb_mul (by positivity) hc5.ne',
    Real.logb_mul (by positivity) hc4.ne', Real.logb_mul (by positivity) hc3.ne',
    Real.logb_mul hc1.ne' hc2.ne', Real.logb_pow]
  push_cast; ring

private theorem log_innerPool_budget_le {U V n m g w : ℕ} {γ R t pW : ℝ}
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm_n : 2 * m ≤ n) (hg : g < m / 2)
    (hγ : 0 < γ) (hm_lo : (n : ℝ) ^ (1 - γ / 2) ≤ (m : ℝ))
    (hbudget : R + 11 * (m : ℝ) + 6 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) +
      (3 / 2) * γ * (m : ℝ) * Real.logb 2 U ≤ ((m : ℝ) / 2) * Real.logb 2 ((U : ℝ) / (n : ℝ)))
    (hpW_pos : 0 < pW)
    (hineq : Real.logb 2 pW + Real.logb 2 (Fintype.card (InnerTarget U V n m g)) ≤
      Real.logb 2 (U.choose m) + Real.logb 2 (U.choose n) + ((n + m : ℕ) : ℝ) * Real.logb 2 V +
        R + Real.logb 2 ((n + m).choose m) + Real.logb 2 (n.choose m) +
        6 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) + 11) :
    pW ≤ (U : ℝ) ^ (-γ * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hlog_tgt := logb_card_innerTarget hU hV hm_n hg
  have h_mg : (0 : ℝ) ≤ Real.logb 2 (m.choose g) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.choose_pos (by omega))
  have h_Um : Real.logb 2 (U.choose m) - Real.logb 2 ((U - n).choose m) ≤ (m : ℝ) :=
    logb_choose_sub_logb_choose_sub_le (by omega) (by omega)
  have h_Umg1 : Real.logb 2 ((U - m).choose (m - g)) -
      Real.logb 2 ((U - n - m).choose (m - g)) ≤ ((m - g : ℕ) : ℝ) := by
    simpa [Nat.sub_right_comm U m n] using
      logb_choose_sub_logb_choose_sub_le (U := U - m) (d := n) (k := m - g) (by omega) (by omega)
  have h_Umg2 : ((m - g : ℕ) : ℝ) * (Real.logb 2 U - 1 - Real.logb 2 m) ≤
      Real.logb 2 ((U - m).choose (m - g)) := by
    have h1 := mul_logb_div_le_logb_choose (k := m - g) (N := U - m) (by omega) (by omega)
    have hmg_pos : (0 : ℝ) < ((m - g : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - g by omega)
    have h2 : (U : ℝ) / (2 * (m : ℝ)) ≤ ((U - m : ℕ) : ℝ) / ((m - g : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hmg_pos]
      have hUm : (U : ℝ) ≤ 2 * ((U - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; cast_linarith [show 2 * m ≤ U by omega]
      calc (U : ℝ) * ((m - g : ℕ) : ℝ) ≤ (2 * ((U - m : ℕ) : ℝ)) * (m : ℝ) := by
            gcongr; exact_mod_cast Nat.sub_le m g
        _ = ((U - m : ℕ) : ℝ) * (2 * (m : ℝ)) := by ring
    have hlog2 := Real.logb_le_logb_of_le one_lt_two (by positivity) h2
    rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul (by norm_num) hm_pos.ne',
      Real.logb_self_eq_one one_lt_two] at hlog2
    exact (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg (m - g))).trans h1
  have h_nm : Real.logb 2 ((n + m).choose m) ≤
      (m : ℝ) * Real.logb 2 n - (m : ℝ) * Real.logb 2 m + 3 * (m : ℝ) := by
    have h := logb_add_choose_le (n := n) (m := m) (by omega) (by omega)
    rw [Real.logb_div hn_pos.ne' hm_pos.ne'] at h; linarith
  have hlog_Um_ge : 0 ≤ Real.logb 2 U - 1 - Real.logb 2 m := by
    have hl := Real.logb_le_logb_of_le one_lt_two (by positivity)
      (show 4 * (m : ℝ) ≤ (U : ℝ) by exact_mod_cast (show 4 * m ≤ U by omega))
    rw [Real.logb_mul (by norm_num) hm_pos.ne', show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two] at hl
    norm_num at hl; linarith
  have hhalf_Umg := mul_le_mul_of_nonneg_right
    (show (m : ℝ) / 2 ≤ ((m - g : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; cast_linarith [show 2 * g + 1 ≤ m by omega]) hlog_Um_ge
  have hlog_m_ge : (1 - γ / 2) * Real.logb 2 n ≤ Real.logb 2 m := by
    have hl := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos hn_pos _) hm_lo
    rwa [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hl
  have hm_logm := mul_le_mul_of_nonneg_left hlog_m_ge (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)
  rw [Real.logb_div hU_pos.ne' hn_pos.ne'] at hbudget
  have hγ_nU := mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le one_lt_two hn_pos
      (show (n : ℝ) ≤ (U : ℝ) by exact_mod_cast (show n ≤ U by omega)))
    (mul_pos hγ hm_pos).le
  have hγ_U := mul_nonneg (mul_pos hγ hm_pos).le
    (Real.logb_nonneg (b := 2) (by norm_num)
      (show (1 : ℝ) ≤ (U : ℝ) by exact_mod_cast (show 1 ≤ U by omega)))
  have hlog_pW : Real.logb 2 pW ≤ (-γ * (m : ℝ)) * Real.logb 2 U := by
    cast_linarith [hineq, hlog_tgt, h_mg, h_Um, h_Umg1, h_Umg2, hhalf_Umg, h_nm, hm_logm, hbudget,
      hγ_nU, hγ_U, show 2 ≤ m by omega, Nat.sub_le m g]
  rw [← Real.logb_rpow_eq_mul_logb_of_pos hU_pos] at hlog_pW
  have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_pW
  rwa [Real.rpow_logb (by norm_num) (by norm_num) hpW_pos,
    Real.rpow_logb (by norm_num) (by norm_num) (Real.rpow_pos_of_pos hU_pos _)] at hrpow

open Classical in
private theorem prob_innerPool_eq_le {U V n t₀ m g cells w : ℕ} {γ R t : ℝ}
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm_n : 2 * m ≤ n) (hg : g < m / 2) (ht₀ : t₀ + m ≤ n)
    (hγ : 0 < γ) (hm_lo : (n : ℝ) ^ (1 - γ / 2) ≤ (m : ℝ))
    (hspace : ((cells * w : ℕ) : ℝ) ≤ Real.logb 2 (U.choose n) + (n : ℝ) * Real.logb 2 V + R)
    (hbudget : R + 11 * (m : ℝ) + 6 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) +
      (3 / 2) * γ * (m : ℝ) * Real.logb 2 U ≤ ((m : ℝ) / 2) * Real.logb 2 ((U : ℝ) / (n : ℝ)))
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (poolPk : (Fin (2 * n) ↪ Fin U) → Finset (Fin U)) {P : ℕ}
    (hcard_pool : ∀ pk, (poolPk pk).card = P)
    (hA_pool : ∀ pk, Finset.univ.image (pkeyInsEmb pk t₀ m ht₀) ⊆ poolPk pk)
    (hdisj_pool : ∀ pk, Disjoint (poolPk pk) (pkeyActive pk t₀ (by omega)))
    (hslot_pool : ∀ (α β : Equiv.Perm (Fin m)) pk,
      poolPk ((slotPerm t₀ m ht₀ α β).toEmbedding.trans pk) = poolPk pk)
    (huniv_pool : ∀ (τ : Equiv.Perm (Fin U)) pk,
      poolPk (pk.trans τ.toEmbedding) = (poolPk pk).map τ.toEmbedding)
    (_hP_ge : 2 * m - g ≤ P) :
    let F_s : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
      ((poolPk s.permKeyEmb).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g
    ∀ hne : ∀ s, (F_s s).Nonempty,
      (((innerPoolDist (by omega) hV F_s hne).map fun sb =>
        decide (IsSeedConsistent D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal ≤
        (U : ℝ) ^ (-γ * (m : ℝ)) := by
  dsimp only; intro hne
  set F_s : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
    ((poolPk s.permKeyEmb).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
  let F_pk (pk : Fin (2 * n) ↪ Fin U) : Finset (Finset (Fin U)) :=
    ((poolPk pk).powersetCard m).filter fun B =>
      (Finset.univ.image (pkeyInsEmb pk t₀ m ht₀) ∩ B).card = g
  have hFs_eq (s : HardKeyValSeed U V n) : F_s s = F_pk s.permKeyEmb := by
    simp only [F_s, F_pk, insertedSet_eq_pkeyInsEmb]
  set cg := m.choose g * (P - m).choose (m - g)
  have hcard_Fpk (pk : Fin (2 * n) ↪ Fin U) : (F_pk pk).card = cg := by
    rw [card_inter_filter_powersetCard (hA_pool pk)
      (by simp [Finset.card_image_of_injective _ (pkeyInsEmb pk t₀ m ht₀).injective]), hcard_pool]
  let Ω := Σ s : HardKeyValSeed U V n, ↥(F_s s)
  have : Nonempty Ω := ⟨⟨Classical.arbitrary _, ⟨(hne _).choose, (hne _).choose_spec⟩⟩⟩
  have omega_ext {s₁ s₂ : HardKeyValSeed U V n} {b₁ : ↥(F_s s₁)} {b₂ : ↥(F_s s₂)}
      (hs : s₁ = s₂) (hb : b₁.val = b₂.val) : (⟨s₁, b₁⟩ : Ω) = ⟨s₂, b₂⟩ := by
    cases hs; exact congrArg (Sigma.mk s₁) (Subtype.ext hb)
  let μ : PMF Ω := PMF.uniformOfFintype Ω
  let cfgOfPk (pk : Fin (2 * n) ↪ Fin U) (B : ↥(F_pk pk)) : InnerKeyConfig U n m g :=
    have hBm := Finset.mem_filter.mp B.property
    have hBp := Finset.mem_powersetCard.mp hBm.1
    { K := pkeyActive pk t₀ (by omega), D := Finset.univ.image (pkeyDelEmb pk t₀ m ht₀)
      A := Finset.univ.image (pkeyInsEmb pk t₀ m ht₀), B := B.val
      card_K := by simp [pkeyActive]
      D_sub := fun u hu => by
        simp only [pkeyDelEmb, pkeyActive, Finset.mem_image, Finset.mem_map, Finset.mem_univ,
          true_and, segDeletedKeys_apply, windowEmb_apply, Equiv.Perm.coe_one, id_eq] at hu ⊢
        obtain ⟨r, rfl⟩ := hu; exact ⟨⟨r.val, by have := r.isLt; omega⟩, rfl⟩
      card_D := by simp [Finset.card_image_of_injective _ (pkeyDelEmb pk t₀ m ht₀).injective]
      disj_AK := Finset.disjoint_of_subset_left (hA_pool pk) (hdisj_pool pk)
      card_A := by simp [Finset.card_image_of_injective _ (pkeyInsEmb pk t₀ m ht₀).injective]
      disj_BK := Finset.disjoint_of_subset_left hBp.1 (hdisj_pool pk)
      card_B := hBp.2, card_inter := hBm.2 }
  let cfg (ω : Ω) : InnerKeyConfig U n m g :=
    cfgOfPk ω.1.permKeyEmb ⟨ω.2.val, hFs_eq ω.1 ▸ ω.2.property⟩
  let π (ω : Ω) := (embSetPermEquiv (Fin U) m (segInsertedKeys ω.1.keys t₀ m ht₀)).2
  let σ (ω : Ω) := (embSetPermEquiv (Fin U) m (segDeletedKeys ω.1.keys ω.1.delPerm t₀ m ht₀)).2
  let pref_bef (ω : Ω) := ω.1.ops.take (n + 3 * t₀)
  have hod_eq (ω : Ω) : orderSubset (cfg ω).D (cfg ω).card_D (σ ω) =
      segDeletedKeys ω.1.keys ω.1.delPerm t₀ m ht₀ :=
    orderSubset_eq_of_embSetPermEquiv_fst (Subtype.ext (by
      rw [embSetPermEquiv_fst]; dsimp [cfg, cfgOfPk]; rw [segDeletedKeys_eq_pkeyDelEmb]))
  have hoa_eq (ω : Ω) :
      orderSubset (cfg ω).A (cfg ω).card_A (π ω) = segInsertedKeys ω.1.keys t₀ m ht₀ :=
    orderSubset_eq_of_embSetPermEquiv_fst (Subtype.ext (by
      rw [embSetPermEquiv_fst]; dsimp [cfg, cfgOfPk]; rw [segInsertedKeys_eq_pkeyInsEmb]))
  let ObsT := Equiv.Perm (Fin m) × Equiv.Perm (Fin m)
  let TgtT := InnerTarget U V n m g
  let obs (ω : Ω) : ObsT := (π ω, σ ω)
  let target (ω : Ω) : TgtT := ⟨cfg ω, fun u => ω.1.kv u.val⟩
  let g_ot (ω : Ω) : ObsT × TgtT := (obs ω, target ω)
  let q : PMF (ObsT × TgtT) := μ.map g_ot
  have hμ_inv (e : Ω ≃ Ω) (ω : Ω) : (μ (e ω)).toReal = (μ ω).toReal := by
    simp [μ, PMF.uniformOfFintype_apply]
  -- Symmetry argument showing `q` is uniform over `ObsT × TgtT`
  have hmass : ∀ ot, (q ot).toReal ≤ (Fintype.card (ObsT × TgtT) : ℝ)⁻¹ := by
    have hval_eq (o₀ : ObsT) (c₀ : InnerKeyConfig U n m g) (v₁ v₂ : ↥(c₀.K ∪ c₀.B) → Fin V) :
        (q (o₀, ⟨c₀, v₂⟩)).toReal = (q (o₀, ⟨c₀, v₁⟩)).toReal := by
      let ψ (u : Fin U) : Equiv.Perm (Fin V) :=
        if hu : u ∈ c₀.K ∪ c₀.B then Equiv.swap (v₁ ⟨u, hu⟩) (v₂ ⟨u, hu⟩) else Equiv.refl _
      let fV : Ω → Ω := fun ⟨s, b⟩ => ⟨⟨s.keys, fun u => ψ u (s.kv u), s.delPerm⟩, b⟩
      have hfV_inv : Function.Involutive fV := fun ⟨s, _⟩ => omega_ext
        (HardKeyValSeed.ext rfl (funext fun u => by dsimp [ψ]; split_ifs <;> simp) rfl) rfl
      let eβ₁ : (ObsT × TgtT) ≃ (ObsT × TgtT) := Equiv.prodCongr (Equiv.refl ObsT)
        (Equiv.sigmaCongrRight fun c => Equiv.piCongrRight fun u : ↥(c.K ∪ c.B) => ψ u.val)
      have hb : eβ₁ (o₀, ⟨c₀, v₁⟩) = (o₀, ⟨c₀, v₂⟩) := by
        change (o₀, (⟨c₀, fun u : ↥(c₀.K ∪ c₀.B) => ψ u.val (v₁ u)⟩ : TgtT)) =
          (o₀, (⟨c₀, v₂⟩ : TgtT))
        congr 2; funext ⟨u, hu⟩; simp only [ψ, hu, ↓reduceDIte, Equiv.swap_apply_left]
      rw [← hb]
      exact toReal_map_apply_equiv μ g_ot hfV_inv.toPerm eβ₁ (hμ_inv _) (fun ⟨_, _⟩ => rfl) _
    have hslot_eq (o₁ o₂ : ObsT) (tgt : TgtT) : (q (o₂, tgt)).toReal = (q (o₁, tgt)).toReal := by
      let α := o₂.2.trans o₁.2.symm; let β := o₂.1.trans o₁.1.symm
      let slSeed (γp : Equiv.Perm (Fin (2 * n))) (s : HardKeyValSeed U V n) :
          HardKeyValSeed U V n :=
        ⟨((liftDelPerm s.delPerm).symm.trans (γp.trans (liftDelPerm s.delPerm))).toEmbedding.trans
          s.keys, s.kv, s.delPerm⟩
      have hsl_pk (γp : Equiv.Perm (Fin (2 * n))) (s : HardKeyValSeed U V n) :
          (slSeed γp s).permKeyEmb = γp.toEmbedding.trans s.permKeyEmb :=
        Function.Embedding.ext fun i => by
          change s.keys ((liftDelPerm s.delPerm) (γp
            ((liftDelPerm s.delPerm).symm ((liftDelPerm s.delPerm) i)))) = _
          rw [Equiv.symm_apply_apply]; rfl
      have hsl_inv (γp : Equiv.Perm (Fin (2 * n))) (s : HardKeyValSeed U V n) :
          slSeed γp.symm (slSeed γp s) = s :=
        HardKeyValSeed.ext (Function.Embedding.ext fun i => by
          change s.keys ((liftDelPerm s.delPerm) (γp
            ((liftDelPerm s.delPerm).symm ((liftDelPerm s.delPerm)
              (γp.symm ((liftDelPerm s.delPerm).symm i)))))) = s.keys i
          rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]) rfl rfl
      have hdel_s (α' β' : Equiv.Perm (Fin m)) (pk : Fin (2 * n) ↪ Fin U) :
          pkeyDelEmb ((slotPerm t₀ m ht₀ α' β').toEmbedding.trans pk) t₀ m ht₀ =
            α'.toEmbedding.trans (pkeyDelEmb pk t₀ m ht₀) :=
        Function.Embedding.ext fun r => by
          simp only [pkeyDelEmb, segDeletedKeys_apply, Equiv.Perm.coe_one, id_eq,
            Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
          exact congrArg pk (slotPerm_del t₀ m ht₀ α' β' r)
      have hins_s (α' β' : Equiv.Perm (Fin m)) (pk : Fin (2 * n) ↪ Fin U) :
          pkeyInsEmb ((slotPerm t₀ m ht₀ α' β').toEmbedding.trans pk) t₀ m ht₀ =
            β'.toEmbedding.trans (pkeyInsEmb pk t₀ m ht₀) :=
        Function.Embedding.ext fun r => by
          simp only [pkeyInsEmb, Function.Embedding.trans_apply, offsetEmb_apply,
            Equiv.coe_toEmbedding]
          exact congrArg pk (slotPerm_ins t₀ m ht₀ α' β' r)
      have hFs_sl (α' β' : Equiv.Perm (Fin m)) (s : HardKeyValSeed U V n) {B : Finset (Fin U)}
          (hB : B ∈ F_s s) : B ∈ F_s (slSeed (slotPerm t₀ m ht₀ α' β') s) := by
        rw [hFs_eq] at hB ⊢; rw [hsl_pk]
        obtain ⟨hBp, hBi⟩ := Finset.mem_filter.mp hB
        exact Finset.mem_filter.mpr ⟨by rwa [hslot_pool α' β'],
          by rw [hins_s α' β', image_perm_trans]; exact hBi⟩
      let eΩ₂ : Ω ≃ Ω :=
        { toFun := fun ⟨s, ⟨B, hB⟩⟩ =>
            ⟨slSeed (slotPerm t₀ m ht₀ α β) s, ⟨B, hFs_sl α β s hB⟩⟩
          invFun := fun ⟨s, ⟨B, hB⟩⟩ =>
            ⟨slSeed (slotPerm t₀ m ht₀ α.symm β.symm) s, ⟨B, hFs_sl α.symm β.symm s hB⟩⟩
          left_inv := fun ⟨s, _⟩ => omega_ext (by rw [← slotPerm_symm]; exact hsl_inv _ s) rfl
          right_inv := fun ⟨s, _⟩ => omega_ext (by
            simpa [slotPerm_symm] using hsl_inv (slotPerm t₀ m ht₀ α β).symm s) rfl }
      let eβ₂ : (ObsT × TgtT) ≃ (ObsT × TgtT) :=
        Equiv.prodCongr (Equiv.prodCongr (Equiv.mulRight β) (Equiv.mulRight α)) (Equiv.refl TgtT)
      have hcomm (ω : Ω) : g_ot (eΩ₂ ω) = eβ₂ (g_ot ω) := by
        rcases ω with ⟨s, ⟨B, hB⟩⟩
        have hact_s : pkeyActive ((slotPerm t₀ m ht₀ α β).toEmbedding.trans s.permKeyEmb) t₀
            (by omega) = pkeyActive s.permKeyEmb t₀ (by omega) := by
          rw [pkeyActive_eq_image_offsetEmb, pkeyActive_eq_image_offsetEmb]
          exact image_offsetEmb_perm_eq _ _ (slotPerm_mem_Ico t₀ m ht₀ α β
            (Or.inl fun _ => by omega) (Or.inr fun _ => by omega)) s.permKeyEmb
        have hc_eq : cfg (eΩ₂ ⟨s, ⟨B, hB⟩⟩) = cfg ⟨s, ⟨B, hB⟩⟩ := by
          refine InnerKeyConfig.ext ?_ ?_ ?_ rfl
          · change pkeyActive (slSeed _ s).permKeyEmb t₀ _ = _; rw [hsl_pk, hact_s]
          · change Finset.univ.image (pkeyDelEmb (slSeed _ s).permKeyEmb t₀ m ht₀) = _
            rw [hsl_pk, hdel_s, image_perm_trans]
          · change Finset.univ.image (pkeyInsEmb (slSeed _ s).permKeyEmb t₀ m ht₀) = _
            rw [hsl_pk, hins_s, image_perm_trans]
        refine Prod.ext (Prod.ext ?_ ?_) (innerTarget_mk_eq hc_eq fun _ _ => rfl)
        · change (embSetPermEquiv (Fin U) m (segInsertedKeys (slSeed _ s).keys t₀ m ht₀)).2 =
            β.trans (embSetPermEquiv (Fin U) m (segInsertedKeys s.keys t₀ m ht₀)).2
          rw [segInsertedKeys_eq_pkeyInsEmb, segInsertedKeys_eq_pkeyInsEmb, hsl_pk, hins_s,
            embSetPermEquiv_perm_trans]
        · change (embSetPermEquiv (Fin U) m
              (segDeletedKeys (slSeed _ s).keys s.delPerm t₀ m ht₀)).2 =
            α.trans (embSetPermEquiv (Fin U) m (segDeletedKeys s.keys s.delPerm t₀ m ht₀)).2
          rw [segDeletedKeys_eq_pkeyDelEmb, segDeletedKeys_eq_pkeyDelEmb, hsl_pk, hdel_s,
            embSetPermEquiv_perm_trans]
      have hb : eβ₂ (o₁, tgt) = (o₂, tgt) :=
        Prod.ext (Prod.ext (by change β.trans o₁.1 = o₂.1; ext r; simp [β])
          (by change α.trans o₁.2 = o₂.2; ext r; simp [α])) rfl
      rw [← hb]; exact toReal_map_apply_equiv μ g_ot eΩ₂ eβ₂ (hμ_inv _) hcomm _
    have hcfg_eq (c₁ c₂ : InnerKeyConfig U n m g) :
        ((μ.map cfg) c₂).toReal = ((μ.map cfg) c₁).toReal := by
      obtain ⟨τ, rfl⟩ := exists_perm_innerKeyConfig c₁ c₂
      let unSeed (τ' : Equiv.Perm (Fin U)) (s : HardKeyValSeed U V n) : HardKeyValSeed U V n :=
        ⟨s.keys.trans τ'.toEmbedding, s.kv ∘ τ'.symm, s.delPerm⟩
      have hFs_u (τ' : Equiv.Perm (Fin U)) (s : HardKeyValSeed U V n) {B : Finset (Fin U)}
          (hB : B ∈ F_s s) : B.map τ'.toEmbedding ∈ F_s (unSeed τ' s) := by
        rw [hFs_eq] at hB ⊢
        change B.map τ'.toEmbedding ∈ F_pk (s.permKeyEmb.trans τ'.toEmbedding)
        obtain ⟨hBp, hBi⟩ := Finset.mem_filter.mp hB
        obtain ⟨hBsub, hBc⟩ := Finset.mem_powersetCard.mp hBp
        have himg : Finset.univ.image (pkeyInsEmb (s.permKeyEmb.trans τ'.toEmbedding) t₀ m ht₀) =
            (Finset.univ.image (pkeyInsEmb s.permKeyEmb t₀ m ht₀)).map τ'.toEmbedding := by
          rw [Finset.map_eq_image, Finset.image_image]; rfl
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨by rw [huniv_pool]; exact Finset.map_subset_map.mpr hBsub, by simp [hBc]⟩, ?_⟩
        rw [himg, ← Finset.map_inter, Finset.card_map, hBi]
      let eΩ₃ : Ω ≃ Ω :=
        { toFun := fun ⟨s, ⟨B, hB⟩⟩ => ⟨unSeed τ s, ⟨B.map τ.toEmbedding, hFs_u τ s hB⟩⟩
          invFun := fun ⟨s, ⟨B, hB⟩⟩ =>
            ⟨unSeed τ.symm s, ⟨B.map τ.symm.toEmbedding, hFs_u τ.symm s hB⟩⟩
          left_inv := fun ⟨s, _⟩ => omega_ext (by ext i <;> simp [unSeed]) (by ext x; simp)
          right_inv := fun ⟨s, _⟩ => omega_ext (by ext i <;> simp [unSeed]) (by ext x; simp) }
      let eCfg : InnerKeyConfig U n m g ≃ InnerKeyConfig U n m g :=
        { toFun := InnerKeyConfig.perm τ, invFun := InnerKeyConfig.perm τ.symm
          left_inv := fun c => by ext <;> simp [InnerKeyConfig.perm]
          right_inv := fun c => by ext <;> simp [InnerKeyConfig.perm] }
      have hcomm_c (ω : Ω) : cfg (eΩ₃ ω) = eCfg (cfg ω) := by
        rcases ω with ⟨s, ⟨B, hB⟩⟩
        refine InnerKeyConfig.ext ?_ ?_ ?_ rfl <;> ext x <;>
          simp [cfg, cfgOfPk, eΩ₃, eCfg, unSeed, InnerKeyConfig.perm, pkeyActive, pkeyDelEmb,
            pkeyInsEmb, HardKeyValSeed.permKeyEmb, ← Equiv.eq_symm_apply]
      exact toReal_map_apply_equiv μ cfg eΩ₃ eCfg (hμ_inv _) hcomm_c c₁
    have hmul_cfg (o₀ : ObsT) (c₀ : InnerKeyConfig U n m g) (v₀ : ↥(c₀.K ∪ c₀.B) → Fin V) :
        ((Fintype.card ObsT * V ^ (n + m) : ℕ) : ℝ) * (q (o₀, ⟨c₀, v₀⟩)).toReal =
          ((μ.map cfg) c₀).toReal := by
      have hmap_c : q.map (fun ot => ot.2.1) = μ.map cfg := by
        dsimp [q]; rw [_root_.PMF.map_comp]; rfl
      rw [← hmap_c, PMF.map_apply_toReal q, Fintype.sum_prod_type]
      have hinner (o : ObsT) :
          (∑ cv : TgtT, if c₀ = cv.1 then (q (o, cv)).toReal else 0) =
            (V ^ (n + m) : ℝ) * (q (o₀, ⟨c₀, v₀⟩)).toReal := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single c₀
          (fun c _ hc => Finset.sum_eq_zero fun _ _ => by simp only [hc.symm, ↓reduceIte])
          (fun h => (h (Finset.mem_univ c₀)).elim)]
        simp only [↓reduceIte, fun v => (hval_eq o c₀ v₀ v).trans (hslot_eq o₀ o _),
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, Finset.card_union_of_disjoint c₀.disj_BK.symm, c₀.card_K, c₀.card_B,
          Nat.cast_pow]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_pow, mul_assoc]
    have hpos_m : (0 : ℝ) < ((Fintype.card ObsT * V ^ (n + m) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; positivity
    exact fun ot => (toReal_eq_inv_card_of_const q (fun ⟨o₁, ⟨c₁, v₁⟩⟩ ⟨o₂, ⟨c₂, v₂⟩⟩ =>
      mul_left_cancel₀ hpos_m.ne' ((hmul_cfg o₁ c₁ v₁).trans
        ((hcfg_eq c₂ c₁).trans (hmul_cfg o₂ c₂ v₂).symm))) ot).le
  set step₀ := n + 3 * t₀
  let ops_A (ω : Ω) := candidateQueryDeleteInsertOps
    (orderSubset (cfg ω).D (cfg ω).card_D (σ ω)) (orderSubset (cfg ω).A (cfg ω).card_A (π ω)) ω.1.kv
  let ops_B (ω : Ω) := candidateQueryDeleteInsertOps
    (orderSubset (cfg ω).D (cfg ω).card_D (σ ω)) (orderSubset (cfg ω).B (cfg ω).card_B (π ω)) ω.1.kv
  have hopsA_eq (ω : Ω) : ops_A ω = elemSlice n 3 ω.1.ops t₀ (t₀ + m) := by
    dsimp only [ops_A, HardKeyValSeed.ops]
    rw [hod_eq, hoa_eq, elemSlice_insertQueryDeleteSeq_eq_candidate]
  have hopsB_eq (ω : Ω) : ops_B ω = ω.1.candidateOps t₀ m ht₀ ω.2.val (cfg ω).card_B := by
    dsimp only [ops_B]; rw [HardKeyValSeed.candidateOps_eq, hod_eq]
  let W (ω : Ω) : Bool := decide (IsCappedConsistent D_det step₀
    (D_det.runSeq (pref_bef ω)).2 γ m t (ops_A ω) (ops_B ω))
  have hprob_μ : (((innerPoolDist (by omega) hV F_s hne).map fun sb =>
      decide (IsSeedConsistent D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal =
      ((μ.map W) true).toReal := by
    have hcard_Ω : Fintype.card Ω = Fintype.card (HardKeyValSeed U V n) * cg := by
      simp [Ω, Fintype.card_sigma, hFs_eq, hcard_Fpk]
    rw [prob_innerPoolDist_eq (by omega) hV F_s (fun s => by rw [hFs_eq, hcard_Fpk]) hne,
      PMF.map_apply_toReal μ, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hw_iff (b : ↥(F_s s)) :
        (true = W ⟨s, b⟩) ↔ IsSeedConsistent D_det t₀ m ht₀ γ t s b.val := by
      simp only [W, true_eq_decide_iff, IsSeedConsistent, hopsA_eq ⟨s, b⟩, hopsB_eq ⟨s, b⟩]
      exact ⟨fun h => ⟨(cfg ⟨s, b⟩).card_B, h⟩, fun ⟨_, h⟩ => h⟩
    simp only [μ, PMF.uniformOfFintype_apply, hcard_Ω, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      hw_iff]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun b : ↥(F_s s) =>
          IsSeedConsistent D_det t₀ m ht₀ γ t s b.val).card =
        ((F_s s).filter (IsSeedConsistent D_det t₀ m ht₀ γ t s)).card by
          rw [Finset.card_filter, Finset.sum_coe_sort (F_s s) fun B =>
            if IsSeedConsistent D_det t₀ m ht₀ γ t s B then 1 else 0, ← Finset.card_filter]]
    push_cast; rw [mul_inv]; ring
  rw [hprob_μ]
  by_cases hW0 : (μ.map W) true = 0
  · rw [hW0, ENNReal.toReal_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg U) _
  have hW_mem : true ∈ ((μ.map fun ω => (W ω, ω)).map Prod.fst).support := by
    rw [_root_.PMF.map_comp]; exact (_root_.PMF.mem_support_iff _ _).mpr hW0
  set p : PMF Ω := PMF.conditionalSnd (μ.map fun ω => (W ω, ω)) true
  have hp_supp (ω : Ω) (hω : ω ∈ p.support) :
      IsCappedConsistent D_det step₀ (D_det.runSeq (pref_bef ω)).2 γ m t (ops_A ω) (ops_B ω) := by
    have hmem := (PMF.mem_support_conditionalSnd_iff (μ.map fun ω => (W ω, ω)) true hW_mem ω).mp hω
    obtain ⟨_, _, heq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hmem
    rcases Prod.mk.inj heq with ⟨hw, rfl⟩
    exact of_decide_eq_true (by simpa [W] using hw.symm)
  let C_bef (ω : Ω) := (D_det.runSeq (pref_bef ω)).2
  let S_A (ω : Ω) := D_det.probedCellsInterval step₀ (C_bef ω) (ops_A ω)
  let C_A (ω : Ω) := (D_det.runInterval step₀ (C_bef ω) (ops_A ω)).2
  let S_B (ω : Ω) := D_det.probedCellsInterval step₀ (C_bef ω) (ops_B ω)
  let K_after (ω : Ω) := Dictionary.dom (decodeDict D_det (n + 3 * (t₀ + m)) (C_A ω))
  have hstate (ω : Ω) :
      let s₀ := ((Dynamic.spec U V n).run (Dictionary.empty U) (pref_bef ω)).1
      (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) (pref_bef ω) ∧
        (pref_bef ω).length = n + 3 * t₀ ∧ Dictionary.dom s₀ = (cfg ω).K ∧
        (∀ u ∈ (cfg ω).K, s₀ u = some (ω.1.kv u).val) ∧
        decodeDict D_det (n + 3 * (t₀ + m)) (C_A ω) =
          (fun u => if u ∈ ((cfg ω).K \ (cfg ω).D) ∪ (cfg ω).A
            then some (ω.1.kv u).val else none) := by
    have hK_eq : ω.1.activeKeys t₀ (by omega) = (cfg ω).K := rfl
    have hst₀ : ((Dynamic.spec U V n).run (Dictionary.empty U) (pref_bef ω)).1 =
        fun u => if u ∈ (cfg ω).K then some (ω.1.kv u).val else none :=
      (ω.1.run_take_ops_fst (by omega)).trans (hK_eq ▸ ω.1.windowDict_eq_ite (by omega))
    have hCA_mem : C_A ω = memAt D_det (ω.1.modeOps true) (n + 3 * (t₀ + m)) := by
      dsimp only [C_A, C_bef]; rw [hopsA_eq]
      exact (memAt_eq_runInterval_elemSlice D_det n 3 ω.1.ops (Nat.le_add_right t₀ m)).symm
    have hdec_A : decodeDict D_det (n + 3 * (t₀ + m)) (C_A ω) =
        fun u => if u ∈ ((cfg ω).K \ (cfg ω).D) ∪ (cfg ω).A then some (ω.1.kv u).val else none := by
      rw [hCA_mem]
      have hd := ω.1.decodeDict_memAt_modeOps true
        (by simpa [modeHorizon, modeStride, show n + 3 * n = 4 * n by ring] using hcorr) ht₀
      simpa only [modeStride, ↓reduceIte, ω.1.activeKeys_add ht₀, hK_eq,
        segDeletedKeys_eq_pkeyDelEmb, insertedSet_eq_pkeyInsEmb] using hd
    refine ⟨ω.1.validHistory_take_modeOps true (by omega),
      ω.1.length_take_modeOps true (by omega),
      by rw [hst₀]; exact Finset.ext fun u => by by_cases hu : u ∈ (cfg ω).K <;> simp [hu],
      fun u hu => by dsimp only; rw [congrFun hst₀ u, ite_eq_left hu], hdec_A⟩
  obtain ⟨enc_sep, sep, hpf_sep, hsep_corr, hsep_len⟩ :=
    exists_prefixFree_separator_code cells (p.map fun ω => (S_B ω, S_A ω \ S_B ω)) (by
      rintro ab hab; obtain ⟨_, _, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hab
      exact Finset.disjoint_sdiff)
  let mask (ω : Ω) := sepSet sep (enc_sep (S_B ω, S_A ω \ S_B ω))
  let C_mix (ω : Ω) := mixMem (C_bef ω) (C_A ω) (mask ω)
  have hmask_prop (ω : Ω) : S_B ω ⊆ mask ω ∧ Disjoint (S_A ω \ S_B ω) (mask ω) :=
    let hs := hsep_corr (S_B ω) (S_A ω \ S_B ω) Finset.disjoint_sdiff
    subset_sepSet_and_disjoint hs.1 hs.2
  let F_pass (ω : Ω) : Finset (Finset (Fin U)) :=
    ((Finset.univ : Finset (Fin U)).powersetCard m).filter fun D_c =>
      ∃ hD : D_c.card = m, passesDeletionTest D_det step₀ (C_mix ω) (mask ω)
        (cfg ω).B (cfg ω).card_B (π ω) (σ ω) ω.1.kv D_c hD
  have hpass_all (ω : Ω) :
      (cfg ω).D ∈ F_pass ω ∧ (F_pass ω).card ≤ (n + m).choose m ∧
        ∀ r : Fin m, queryOutAt (D_det.runInterval step₀ (C_mix ω) (ops_B ω)).1 r.val =
          some (ω.1.kv (orderSubset (cfg ω).D (cfg ω).card_D (σ ω) r)).val := by
    obtain ⟨hvh_b, hlen_b, hdom_b, hval_b, _⟩ := hstate ω
    have hK_le :
        (Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U) (pref_bef ω)).1).card ≤ n :=
      by rw [hdom_b, (cfg ω).card_K]
    obtain ⟨hpass_D, hq_D⟩ := passesDeletionTest_and_queryOutAt_eq hcorr hvh_b hlen_b ht₀ hK_le
      (cfg ω).card_B (cfg ω).card_D (by rw [hdom_b]; exact (cfg ω).D_sub)
      (by rw [hdom_b]; exact (cfg ω).disj_BK) (by rwa [hdom_b]) (hmask_prop ω).1
    have hsub_KB : F_pass ω ⊆ ((cfg ω).K ∪ (cfg ω).B).powersetCard m := fun D_c hDc => by
      simp only [F_pass, Finset.mem_filter, Finset.mem_powersetCard] at hDc ⊢
      obtain ⟨⟨_, hDc_m⟩, _, hpc⟩ := hDc
      exact ⟨hdom_b ▸ subset_union_of_passesDeletionTest hcorr hvh_b hlen_b ht₀ hK_le
        (cfg ω).card_B hDc_m hpc, hDc_m⟩
    have hcard_KB : ((cfg ω).K ∪ (cfg ω).B).card = n + m := by
      rw [Finset.card_union_of_disjoint (cfg ω).disj_BK.symm, (cfg ω).card_K, (cfg ω).card_B]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (cfg ω).card_D⟩, ⟨(cfg ω).card_D, hpass_D⟩⟩,
      (Finset.card_le_card hsub_KB).trans_eq (by rw [Finset.card_powersetCard, hcard_KB]), hq_D⟩
  let m₁ (ω : Ω) :=
    encodeMemFinset ((Finset.univ : Finset (Fin U)).powersetCard m) (U.choose m) (cfg ω).B
  let m₂ (ω : Ω) := encodeRestr (cfg ω).B ω.1.kv
  let m₃ (ω : Ω) := encodeFintype (C_mix ω)
  let m₄ (ω : Ω) := enc_sep (S_B ω, S_A ω \ S_B ω)
  let m₅ (ω : Ω) := encodeMemFinset (F_pass ω) ((n + m).choose m) (cfg ω).D
  let m_diff (ω : Ω) := postMemDiffCode D_det step₀ (C_bef ω) (mask ω) (ops_A ω) (ops_B ω)
  let m₉ (ω : Ω) := encodeMemFinset ((K_after ω).powersetCard m) (n.choose m) (cfg ω).A
  let msg (ω : Ω) := m₁ ω ++ (m₂ ω ++ (m₃ ω ++ (m₄ ω ++ (m₅ ω ++ (m_diff ω ++ m₉ ω)))))
  have hdecode : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support,
      obs ω₁ = obs ω₂ → msg ω₁ <+: msg ω₂ → msg ω₁ = msg ω₂ ∧ target ω₁ = target ω₂ := by
    intro ω₁ _ ω₂ _ hobs hp_all
    rcases Prod.mk.inj hobs with ⟨hπ, hσ⟩
    obtain ⟨hm₁, hp2⟩ := prefix_append_of_length_eq (by simp [m₁, length_encodeMemFinset]) hp_all
    obtain ⟨hm₂, hp3⟩ := prefix_append_of_length_eq
      (by simp [m₂, length_encodeRestr, (cfg ω₁).card_B, (cfg ω₂).card_B]) hp2
    obtain ⟨hm₃, hp4⟩ := prefix_append_of_length_eq (by simp [m₃, length_encodeFintype]) hp3
    obtain ⟨hm₄, hp5⟩ := prefix_append_of_isPrefixFree hpf_sep ⟨_, rfl⟩ ⟨_, rfl⟩ hp4
    obtain ⟨hm₅, hp6⟩ := prefix_append_of_length_eq (by simp [m₅, length_encodeMemFinset]) hp5
    have hB : (cfg ω₁).B = (cfg ω₂).B := encodeMemFinset_inj
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (cfg ω₁).card_B⟩)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (cfg ω₂).card_B⟩) (by simp) hm₁
    have hkvB : ∀ x ∈ (cfg ω₁).B, ω₁.1.kv x = ω₂.1.kv x := encodeRestr_inj hB hm₂
    have hcm : C_mix ω₁ = C_mix ω₂ := encodeFintype_injective hm₃
    have hmask_eq : mask ω₁ = mask ω₂ := congrArg (sepSet sep) hm₄
    have hF_eq : F_pass ω₁ = F_pass ω₂ := by
      ext D_c; simp only [F_pass, Finset.mem_filter]; refine and_congr_right fun _ => ?_
      refine exists_congr fun hD => ?_
      have hc : candidateQueryDeleteInsertOps (orderSubset D_c hD (σ ω₁))
          (orderSubset (cfg ω₁).B (cfg ω₁).card_B (π ω₁)) ω₁.1.kv =
          candidateQueryDeleteInsertOps (orderSubset D_c hD (σ ω₂))
          (orderSubset (cfg ω₂).B (cfg ω₂).card_B (π ω₂)) ω₂.1.kv := by
        rw [candidateQueryDeleteInsertOps_congr _ (cfg ω₁).card_B (π ω₁) hkvB,
          orderSubset_congr rfl hσ, orderSubset_congr hB hπ]
      simp only [passesDeletionTest, hc, hcm, hmask_eq]
    obtain ⟨hD₁, hFcard₁, hq₁_all⟩ := hpass_all ω₁; obtain ⟨hD₂, _, hq₂_all⟩ := hpass_all ω₂
    have hD : (cfg ω₁).D = (cfg ω₂).D := encodeMemFinset_inj hD₁ (hF_eq ▸ hD₂) hFcard₁
      (by simpa only [m₅, hF_eq] using hm₅)
    have hopsB : ops_B ω₁ = ops_B ω₂ := by
      dsimp only [ops_B]; rw [candidateQueryDeleteInsertOps_congr _ (cfg ω₁).card_B (π ω₁) hkvB,
        orderSubset_congr hD hσ, orderSubset_congr hB hπ]
    obtain ⟨hmdiff, hp9, _, hCA⟩ := postMemDiffCode_prefix_imp D_det step₀ hcm hopsB
      (hmask_prop ω₁).1 (hmask_prop ω₂).1 (hmask_prop ω₁).2 (hmask_prop ω₂).2 hp6
    have hm₉ : m₉ ω₁ = m₉ ω₂ := (prefix_append_of_length_eq (v₁ := []) (v₂ := [])
      (by simp [m₉, length_encodeMemFinset]) (by simpa using hp9)).1
    have hKa_eq : K_after ω₁ = K_after ω₂ := congrArg
      (fun C => Dictionary.dom (decodeDict D_det (n + 3 * (t₀ + m)) C)) hCA
    have hKa_prop (ω : Ω) :
        (cfg ω).A ∈ (K_after ω).powersetCard m ∧ ((K_after ω).powersetCard m).card ≤ n.choose m ∧
          (cfg ω).K = (K_after ω \ (cfg ω).A) ∪ (cfg ω).D := by
      have hKa : K_after ω = ((cfg ω).K \ (cfg ω).D) ∪ (cfg ω).A := by
        dsimp only [K_after]; rw [(hstate ω).2.2.2.2]
        exact Finset.ext fun u => by
          by_cases hu : u ∈ ((cfg ω).K \ (cfg ω).D) ∪ (cfg ω).A <;>
            simp only [Dictionary.mem_dom_iff, hu, ↓reduceIte, Option.some.injEq, exists_eq',
              reduceCtorEq, exists_false]
      have hKa_card : (K_after ω).card = n := by
        have hs := Finset.card_sdiff_add_card_eq_card (cfg ω).D_sub
        rw [(cfg ω).card_D, (cfg ω).card_K] at hs
        rw [hKa, Finset.card_union_of_disjoint
          (Finset.disjoint_of_subset_left Finset.sdiff_subset (cfg ω).disj_AK.symm),
          (cfg ω).card_A]; omega
      refine ⟨Finset.mem_powersetCard.mpr ⟨hKa ▸ Finset.subset_union_right, (cfg ω).card_A⟩,
        by rw [Finset.card_powersetCard, hKa_card],
        by rw [hKa, sdiff_union_sdiff_cancel (cfg ω).D_sub (cfg ω).disj_AK]⟩
    obtain ⟨hA₁, hKcard₁, hKeq₁⟩ := hKa_prop ω₁; obtain ⟨hA₂, _, hKeq₂⟩ := hKa_prop ω₂
    have hA : (cfg ω₁).A = (cfg ω₂).A := encodeMemFinset_inj hA₁ (hKa_eq ▸ hA₂) hKcard₁
      (by simpa only [m₉, hKa_eq] using hm₉)
    have hK : (cfg ω₁).K = (cfg ω₂).K := by rw [hKeq₁, hKeq₂, hKa_eq, hA, hD]
    have hcfg : cfg ω₁ = cfg ω₂ := InnerKeyConfig.ext hK hD hA hB
    have hvals : ∀ u ∈ (cfg ω₁).K ∪ (cfg ω₁).B, ω₁.1.kv u = ω₂.1.kv u := fun u hu => by
      by_cases huB : u ∈ (cfg ω₁).B
      · exact hkvB u huB
      · have huK : u ∈ (cfg ω₁).K := (Finset.mem_union.mp hu).resolve_right huB
        by_cases huD : u ∈ (cfg ω₁).D
        · obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp (by rwa [Finset.image_orderSubset] :
            u ∈ Finset.univ.image (orderSubset (cfg ω₁).D (cfg ω₁).card_D (σ ω₁)))
          have hq₂ := hq₂_all r₁
          rw [← orderSubset_congr (h₁ := (cfg ω₁).card_D) hD hσ, ← hcm, ← hopsB] at hq₂
          exact Fin.ext (Option.some.inj ((hq₁_all r₁).symm.trans hq₂))
        · have hdec_eq := congrFun (congrArg (decodeDict D_det (n + 3 * (t₀ + m))) hCA) u
          rw [(hstate ω₁).2.2.2.2, (hstate ω₂).2.2.2.2] at hdec_eq
          have hmem₁ : u ∈ ((cfg ω₁).K \ (cfg ω₁).D) ∪ (cfg ω₁).A :=
            Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huK, huD⟩)
          have hmem₂ : u ∈ ((cfg ω₂).K \ (cfg ω₂).D) ∪ (cfg ω₂).A := hcfg ▸ hmem₁
          simp only [hmem₁, hmem₂, ↓reduceIte, Option.some.injEq] at hdec_eq
          exact Fin.ext hdec_eq
    exact ⟨by simp only [msg, hm₁, hm₂, hm₃, show m₄ ω₁ = m₄ ω₂ from hm₄, hm₅,
        show m_diff ω₁ = m_diff ω₂ from hmdiff, hm₉],
      innerTarget_mk_eq hcfg hvals⟩
  let joint_ot : PMF (ObsT × TgtT) := p.map fun ω => (obs ω, target ω)
  have hcomp_bound :
      PMF.conditionalEntropy joint_ot ≤ ∑ ω : Ω, (p ω).toReal * ((msg ω).length : ℝ) :=
    conditionalEntropy_map_le_expected_length_of_isPrefixFree p obs target msg
      (fun _ _ ⟨ω₁, ⟨hω₁, ho₁⟩, hy₁⟩ _ ⟨ω₂, ⟨hω₂, ho₂⟩, hy₂⟩ hp => by
        subst hy₁; subst hy₂; exact (hdecode _ hω₁ _ hω₂ (ho₁.trans ho₂.symm) hp).1)
      (fun ω₁ hω₁ ω₂ hω₂ hobs heq =>
        (hdecode _ hω₁ _ hω₂ hobs ⟨[], by simpa using heq⟩).2)
  have : Nonempty TgtT := ⟨target (Classical.arbitrary _)⟩
  have hent_lo : Real.logb 2 (((μ.map W) true).toReal) + Real.logb 2 (Fintype.card TgtT) ≤
      PMF.conditionalEntropy joint_ot :=
    logb_prob_add_logb_card_le_conditionalEntropy μ W obs target hW0 hmass
  have hlen_rest (ω : Ω) (hω : ω ∈ p.support) :
      ((msg ω).length : ℝ) ≤ Real.logb 2 (U.choose m) + (m : ℝ) * Real.logb 2 V +
        ((cells * w : ℕ) : ℝ) + ((m₄ ω).length : ℝ) + Real.logb 2 ((n + m).choose m) +
        Real.logb 2 (n.choose m) + 2 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) + 4 := by
    have hm2 : ((m₂ ω).length : ℝ) ≤ (m : ℝ) * Real.logb 2 V + 1 := by
      simpa only [m₂, length_encodeRestr, Fintype.card_fin, (cfg ω).card_B, Nat.cast_pow,
        Real.logb_pow] using (clog_two_lt_logb_add_one (pow_pos (by omega : 0 < V) m)).le
    have hm3 : ((m₃ ω).length : ℝ) = ((cells * w : ℕ) : ℝ) := by
      simp only [m₃, length_encodeFintype, card_mem, ← pow_mul, Nat.clog_pow _ _ Nat.one_lt_two,
        mul_comm]
    have hmdiff := length_postMemDiffCode_le D_det step₀ (C_bef ω) (mask ω) (ops_A ω) (ops_B ω)
      (hp_supp ω hω) (hmask_prop ω).1
    simp only [msg, m₁, m₅, m₉, List.length_append, length_encodeMemFinset, Nat.cast_add]
    linarith [clog_two_lt_logb_add_one (Nat.choose_pos (show m ≤ U by omega)),
      clog_two_lt_logb_add_one (Nat.choose_pos (Nat.le_add_left m n)),
      clog_two_lt_logb_add_one (Nat.choose_pos (show m ≤ n by omega))]
  have hsep_exp : ∑ ω : Ω, (p ω).toReal * ((m₄ ω).length : ℝ) ≤ 4 * (m : ℝ) * t + 7 := by
    have hcard : ∑ ω : Ω, (p ω).toReal * (((S_B ω).card + (S_A ω \ S_B ω).card : ℕ) : ℝ) ≤
        2 * (m : ℝ) * t := by
      refine (PMF.sum_toReal_mul_mono_support p (g := fun _ => 2 * (m : ℝ) * t)
        fun ω hω => ?_).trans_eq (by rw [← Finset.sum_mul, PMF.sum_toReal p, one_mul])
      obtain ⟨_, hSA_c, hSB_c⟩ := hp_supp ω hω
      cast_linarith [Finset.card_le_card (Finset.sdiff_subset : S_A ω \ S_B ω ⊆ S_A ω),
        hSA_c, hSB_c]
    rw [PMF.sum_map_mul, PMF.sum_map_mul] at hsep_len
    dsimp only at hsep_len
    linarith
  have hexp_msg : ∑ ω : Ω, (p ω).toReal * ((msg ω).length : ℝ) ≤
      Real.logb 2 (U.choose m) + Real.logb 2 (U.choose n) + ((n + m : ℕ) : ℝ) * Real.logb 2 V +
        R + Real.logb 2 ((n + m).choose m) + Real.logb 2 (n.choose m) +
        6 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) + 11 := by
    set C_const := Real.logb 2 (U.choose m) + (m : ℝ) * Real.logb 2 V + ((cells * w : ℕ) : ℝ) +
      Real.logb 2 ((n + m).choose m) + Real.logb 2 (n.choose m) +
      2 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) + 4
    have hpt := PMF.sum_toReal_mul_mono_support p (f := fun ω => ((msg ω).length : ℝ))
      (g := fun ω => C_const + ((m₄ ω).length : ℝ))
      fun ω hω => by have := hlen_rest ω hω; dsimp only [C_const]; linarith
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal p, one_mul] at hpt
    push_cast; dsimp [C_const] at hpt; linarith [hspace, hsep_exp]
  exact log_innerPool_budget_le hU hV hm_n hg hγ hm_lo hbudget
    (ENNReal.toReal_pos hW0 (PMF.apply_ne_top (μ.map W) true))
    (hent_lo.trans (hcomp_bound.trans hexp_msg))

private theorem nonempty_pool_eq {U n t₀ m g P : ℕ} (ht₀ : t₀ + m ≤ n) (hg_le : g ≤ m)
    (hP_ge : 2 * m - g ≤ P) (poolPk : (Fin (2 * n) ↪ Fin U) → Finset (Fin U))
    (hcard_pool : ∀ pk, (poolPk pk).card = P)
    (hA_pool : ∀ pk, Finset.univ.image (pkeyInsEmb pk t₀ m ht₀) ⊆ poolPk pk)
    (pk : Fin (2 * n) ↪ Fin U) :
    (((poolPk pk).powersetCard m).filter fun B =>
      (Finset.univ.image (pkeyInsEmb pk t₀ m ht₀) ∩ B).card = g).Nonempty := by
  rw [← Finset.card_pos, card_inter_filter_powersetCard (hA_pool pk)
    (by simp [Finset.card_image_of_injective _ (pkeyInsEmb pk t₀ m ht₀).injective]), hcard_pool]
  exact mul_pos (Nat.choose_pos hg_le) (Nat.choose_pos (by omega))

private theorem nonempty_pool_lt {U n t₀ m P : ℕ} (ht₀ : t₀ + m ≤ n) (hm : 2 ≤ m)
    (hP_ge : 2 * m ≤ P) (poolPk : (Fin (2 * n) ↪ Fin U) → Finset (Fin U))
    (hcard_pool : ∀ pk, (poolPk pk).card = P)
    (hA_pool : ∀ pk, Finset.univ.image (pkeyInsEmb pk t₀ m ht₀) ⊆ poolPk pk)
    (pk : Fin (2 * n) ↪ Fin U) :
    (((poolPk pk).powersetCard m).filter fun B =>
      (Finset.univ.image (pkeyInsEmb pk t₀ m ht₀) ∩ B).card < m / 2).Nonempty := by
  obtain ⟨B, hB⟩ := nonempty_pool_eq ht₀ (Nat.zero_le m) (by omega) poolPk hcard_pool hA_pool pk
  exact ⟨B, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1,
    by rw [(Finset.mem_filter.mp hB).2]; omega⟩⟩

open Classical in
/-- Generic `< m / 2` intersection aggregation over `innerPoolDist`: if an event `ev` has
probability at most `Bnd` on every fixed-intersection slice `|A ∩ B| = g` (`g < m / 2`) of
`(pool s).powersetCard m` (`(pool s).card = P_size ≥ 2 * m`, `A ⊆ pool s`), then `ev` has
probability at most `Bnd` on the `< m / 2` pool and expected count at most `C(P_size, m) * Bnd`. -/
theorem prob_and_expect_innerPoolDist_lt_half_le {U V n t₀ m P_size : ℕ} {Bnd : ℝ}
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) (ht₀ : t₀ + m ≤ n)
    (hP_ge : 2 * m ≤ P_size) (hBnd_nn : 0 ≤ Bnd)
    (pool : HardKeyValSeed U V n → Finset (Fin U))
    (hcard_pool : ∀ s, (pool s).card = P_size)
    (hA_pool : ∀ s, s.insertedSet t₀ m ht₀ ⊆ pool s)
    (ev : HardKeyValSeed U V n → Finset (Fin U) → Prop)
    (hprob_eq : ∀ g (_hg : g < m / 2)
      (hne_g : ∀ s, (((pool s).powersetCard m).filter
        fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g).Nonempty),
      (((innerPoolDist hU hV
        (fun s => ((pool s).powersetCard m).filter
          fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g) hne_g).map
          fun sb => decide (ev sb.1 sb.2)) true).toReal ≤ Bnd) :
    let F_lt : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
      ((pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    ∀ hne : ∀ s, (F_lt s).Nonempty,
      (((innerPoolDist hU hV F_lt hne).map fun sb => decide (ev sb.1 sb.2)) true).toReal ≤ Bnd ∧
      (∑ s : HardKeyValSeed U V n, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
        (((F_lt s).filter (ev s)).card : ℝ)) ≤ (P_size.choose m : ℝ) * Bnd := by
  dsimp only; intro hne
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  set F_lt : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
    ((pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2
  let Fg (g : ℕ) (s : HardKeyValSeed U V n) : Finset (Finset (Fin U)) :=
    ((pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g
  let cg (g : ℕ) : ℕ := m.choose g * (P_size - m).choose (m - g)
  have hFg_card (g : ℕ) (s : HardKeyValSeed U V n) : (Fg g s).card = cg g := by
    rw [card_inter_filter_powersetCard (hA_pool s)
      ((Finset.card_image_of_injective _ (segInsertedKeys s.keys t₀ m ht₀).injective).trans
        (by simp)), hcard_pool]
  have hFlt_biUnion (s : HardKeyValSeed U V n) :
      F_lt s = (Finset.range (m / 2)).biUnion fun g => Fg g s := by
    ext B; simp only [F_lt, Fg, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun ⟨hB, hlt⟩ => ⟨_, hlt, hB, rfl⟩, fun ⟨_, hg, hB, heq⟩ => ⟨hB, heq ▸ hg⟩⟩
  have hdisj_g (s : HardKeyValSeed U V n) :
      ((Finset.range (m / 2) : Set ℕ)).PairwiseDisjoint (fun g => Fg g s) :=
    fun _ _ _ _ hne_g => Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      hne_g ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  let clt : ℕ := ∑ g ∈ Finset.range (m / 2), cg g
  have hcard_Flt (s : HardKeyValSeed U V n) : (F_lt s).card = clt := by
    rw [hFlt_biUnion s, Finset.card_biUnion (hdisj_g s)]
    exact Finset.sum_congr rfl fun g _ => hFg_card g s
  obtain ⟨s₀⟩ := ‹Nonempty (HardKeyValSeed U V n)›
  have hclt_pos : (0 : ℝ) < (clt : ℝ) := by
    rw [← hcard_Flt s₀]; exact Nat.cast_pos.mpr (Finset.card_pos.mpr (hne s₀))
  have hclt_le : (clt : ℝ) ≤ (P_size.choose m : ℝ) := by
    rw [← hcard_Flt s₀]
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by rw [Finset.card_powersetCard, hcard_pool])
  have hexp_g (g : ℕ) (hg : g ∈ Finset.range (m / 2)) :
      (∑ s, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
        (((Fg g s).filter (ev s)).card : ℝ)) ≤ (cg g : ℝ) * Bnd := by
    have hg_lt : g < m / 2 := Finset.mem_range.mp hg
    have hne_g : ∀ s, (Fg g s).Nonempty := fun s => by
      rw [← Finset.card_pos, hFg_card g s]
      exact mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    have hcg_pos : (0 : ℝ) < (cg g : ℝ) := by
      rw [← hFg_card g s₀]; exact Nat.cast_pos.mpr (Finset.card_pos.mpr (hne_g s₀))
    have h1 := hprob_eq g hg_lt hne_g
    rw [prob_innerPoolDist_eq hU hV (Fg g) (hFg_card g) hne_g] at h1
    exact (inv_mul_le_iff₀ hcg_pos).mp h1
  have hexp_lt :
      (∑ s, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
        (((F_lt s).filter (ev s)).card : ℝ)) ≤ (clt : ℝ) * Bnd := by
    have hdecomp (s : HardKeyValSeed U V n) :
        (((F_lt s).filter (ev s)).card : ℝ) =
          ∑ g ∈ Finset.range (m / 2), (((Fg g s).filter (ev s)).card : ℝ) := by
      rw [hFlt_biUnion s, Finset.filter_biUnion]
      exact_mod_cast Finset.card_biUnion fun g₁ hg₁ g₂ hg₂ hne_g =>
        (hdisj_g s hg₁ hg₂ hne_g).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    simp_rw [hdecomp, Finset.mul_sum]; rw [Finset.sum_comm]
    exact (Finset.sum_le_sum hexp_g).trans_eq (by rw [← Finset.sum_mul]; simp [clt])
  refine ⟨?_, hexp_lt.trans (mul_le_mul_of_nonneg_right hclt_le hBnd_nn)⟩
  rw [prob_innerPoolDist_eq hU hV F_lt hcard_Flt hne]
  exact (inv_mul_le_iff₀ hclt_pos).mpr hexp_lt

open Classical in
private theorem prob_and_expect_innerPool_lt_half_le {U V n t₀ m cells w : ℕ} {γ R t : ℝ}
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm_n : 2 * m ≤ n) (ht₀ : t₀ + m ≤ n)
    (hγ : 0 < γ) (hm_lo : (n : ℝ) ^ (1 - γ / 2) ≤ (m : ℝ))
    (hspace : ((cells * w : ℕ) : ℝ) ≤ Real.logb 2 (U.choose n) + (n : ℝ) * Real.logb 2 V + R)
    (hbudget : R + 11 * (m : ℝ) + 6 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) +
      (3 / 2) * γ * (m : ℝ) * Real.logb 2 U ≤ ((m : ℝ) / 2) * Real.logb 2 ((U : ℝ) / (n : ℝ)))
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (poolPk : (Fin (2 * n) ↪ Fin U) → Finset (Fin U)) {P : ℕ}
    (hcard_pool : ∀ pk, (poolPk pk).card = P)
    (hA_pool : ∀ pk, Finset.univ.image (pkeyInsEmb pk t₀ m ht₀) ⊆ poolPk pk)
    (hdisj_pool : ∀ pk, Disjoint (poolPk pk) (pkeyActive pk t₀ (by omega)))
    (hslot_pool : ∀ (α β : Equiv.Perm (Fin m)) pk,
      poolPk ((slotPerm t₀ m ht₀ α β).toEmbedding.trans pk) = poolPk pk)
    (huniv_pool : ∀ (τ : Equiv.Perm (Fin U)) pk,
      poolPk (pk.trans τ.toEmbedding) = (poolPk pk).map τ.toEmbedding)
    (hP_ge : 2 * m ≤ P) :
    let F_lt : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
      ((poolPk s.permKeyEmb).powersetCard m).filter
        fun B => (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    ∀ hne : ∀ s, (F_lt s).Nonempty,
      (((innerPoolDist (by omega) hV F_lt hne).map fun sb =>
        decide (IsSeedConsistent D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal ≤
          (U : ℝ) ^ (-γ * (m : ℝ)) ∧
        (∑ s : HardKeyValSeed U V n, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
          (((F_lt s).filter (IsSeedConsistent D_det t₀ m ht₀ γ t s)).card : ℝ)) ≤
          (P.choose m : ℝ) * (U : ℝ) ^ (-γ * (m : ℝ)) :=
  prob_and_expect_innerPoolDist_lt_half_le (by omega) hV ht₀ hP_ge
    (Real.rpow_nonneg (Nat.cast_nonneg U) _)
    (fun s => poolPk s.permKeyEmb) (fun s => hcard_pool s.permKeyEmb)
    (fun s => by rw [insertedSet_eq_pkeyInsEmb]; exact hA_pool s.permKeyEmb)
    (IsSeedConsistent D_det t₀ m ht₀ γ t)
    (fun g hg hne_g => prob_innerPool_eq_le hU hV hm_n hg ht₀ hγ hm_lo hspace hbudget hcorr
      poolPk hcard_pool hA_pool hdisj_pool hslot_pool huniv_pool (by omega) hne_g)

private def sdiffPoolPk {U n : ℕ} (t₀ : ℕ) (ht : t₀ ≤ n) (pk : Fin (2 * n) ↪ Fin U) :
    Finset (Fin U) := Finset.univ \ pkeyActive pk t₀ ht

private def segRestPoolPk {U n : ℕ} (t₀ r_rest : ℕ) (hrest : t₀ + r_rest ≤ n)
    (pk : Fin (2 * n) ↪ Fin U) : Finset (Fin U) :=
  Finset.univ.image (pkeyInsEmb pk t₀ r_rest hrest)

private theorem activeKeys_eq_pkeyActive {U V n : ℕ} (s : HardKeyValSeed U V n)
    (t₀ : ℕ) (ht : t₀ ≤ n) : s.activeKeys t₀ ht = pkeyActive s.permKeyEmb t₀ ht := by
  simp [HardKeyValSeed.activeKeys, pkeyActive]

open Classical in
private theorem toReal_map_innerPoolDist_congr {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    {F₁ F₂ : HardKeyValSeed U V n → Finset (Finset (Fin U))} (hF : F₁ = F₂)
    (hne₁ : ∀ s, (F₁ s).Nonempty) (hne₂ : ∀ s, (F₂ s).Nonempty)
    (f : HardKeyValSeed U V n × Finset (Fin U) → Bool) :
    (((innerPoolDist hU hV F₁ hne₁).map f) true).toReal =
      (((innerPoolDist hU hV F₂ hne₂).map f) true).toReal := by subst hF; rfl

private theorem sdiff_active_props {U n t₀ m : ℕ} (_hU : 2 * n ≤ U) (ht₀ : t₀ + m ≤ n) :
    have ht₀_n : t₀ ≤ n := Nat.le_of_add_right_le ht₀
    (∀ pk : Fin (2 * n) ↪ Fin U, (sdiffPoolPk t₀ ht₀_n pk).card = U - n) ∧
      (∀ pk : Fin (2 * n) ↪ Fin U,
        Finset.univ.image (pkeyInsEmb pk t₀ m ht₀) ⊆ sdiffPoolPk t₀ ht₀_n pk) ∧
      (∀ pk : Fin (2 * n) ↪ Fin U, Disjoint (sdiffPoolPk t₀ ht₀_n pk) (pkeyActive pk t₀ ht₀_n)) ∧
      (∀ (α β : Equiv.Perm (Fin m)) (pk : Fin (2 * n) ↪ Fin U),
        sdiffPoolPk t₀ ht₀_n ((slotPerm t₀ m ht₀ α β).toEmbedding.trans pk) =
          sdiffPoolPk t₀ ht₀_n pk) ∧
      (∀ (τ : Equiv.Perm (Fin U)) (pk : Fin (2 * n) ↪ Fin U),
        sdiffPoolPk t₀ ht₀_n (pk.trans τ.toEmbedding) =
          (sdiffPoolPk t₀ ht₀_n pk).map τ.toEmbedding) := by
  have ht₀_n : t₀ ≤ n := Nat.le_of_add_right_le ht₀
  refine ⟨fun pk => ?_, fun pk u hu => ?_, fun _ => Finset.sdiff_disjoint,
    fun α β pk => ?_, fun τ pk => ?_⟩
  · have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (pkeyActive pk t₀ ht₀_n))
    rw [Finset.card_univ, Fintype.card_fin, pkeyActive, Finset.card_map, Finset.card_univ,
      Fintype.card_fin] at h
    dsimp only [sdiffPoolPk, pkeyActive]; omega
  · rw [sdiffPoolPk, Finset.mem_sdiff]; refine ⟨Finset.mem_univ u, ?_⟩
    simp only [pkeyInsEmb, pkeyActive, Finset.mem_image, Finset.mem_map, Finset.mem_univ,
      true_and, windowEmb_apply, Function.Embedding.trans_apply, offsetEmb_apply] at hu ⊢
    obtain ⟨r, rfl⟩ := hu; rintro ⟨k, hk⟩
    have := congrArg Fin.val (pk.injective hk); dsimp at this; omega
  · dsimp only [sdiffPoolPk]; congr 1
    rw [pkeyActive_eq_image_offsetEmb, pkeyActive_eq_image_offsetEmb]
    exact image_offsetEmb_perm_eq _ _ (slotPerm_mem_Ico t₀ m ht₀ α β
      (Or.inl fun _ => by omega) (Or.inr fun _ => by omega)) pk
  · ext x; simp only [sdiffPoolPk, pkeyActive, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_map, windowEmb_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact ⟨fun hn => ⟨τ.symm x, fun ⟨k, hk⟩ => hn ⟨k, by rw [hk, τ.apply_symm_apply]⟩,
      τ.apply_symm_apply x⟩, fun ⟨y, hy, hyx⟩ ⟨k, hk⟩ => hy ⟨k, τ.injective (hk.trans hyx.symm)⟩⟩

private theorem segRest_props {U n t₀ m r_rest : ℕ} (ht₀ : t₀ + m ≤ n)
    (hm_rest : m ≤ r_rest) (hrest : t₀ + r_rest ≤ n) :
    have ht₀_n : t₀ ≤ n := Nat.le_of_add_right_le ht₀
    (∀ pk : Fin (2 * n) ↪ Fin U, (segRestPoolPk t₀ r_rest hrest pk).card = r_rest) ∧
      (∀ pk : Fin (2 * n) ↪ Fin U,
        Finset.univ.image (pkeyInsEmb pk t₀ m ht₀) ⊆ segRestPoolPk t₀ r_rest hrest pk) ∧
      (∀ pk : Fin (2 * n) ↪ Fin U,
        Disjoint (segRestPoolPk t₀ r_rest hrest pk) (pkeyActive pk t₀ ht₀_n)) ∧
      (∀ (α β : Equiv.Perm (Fin m)) (pk : Fin (2 * n) ↪ Fin U),
        segRestPoolPk t₀ r_rest hrest ((slotPerm t₀ m ht₀ α β).toEmbedding.trans pk) =
          segRestPoolPk t₀ r_rest hrest pk) ∧
      (∀ (τ : Equiv.Perm (Fin U)) (pk : Fin (2 * n) ↪ Fin U),
        segRestPoolPk t₀ r_rest hrest (pk.trans τ.toEmbedding) =
          (segRestPoolPk t₀ r_rest hrest pk).map τ.toEmbedding) := by
  refine ⟨fun pk => by
      simp [segRestPoolPk,
        Finset.card_image_of_injective _ (pkeyInsEmb pk t₀ r_rest hrest).injective],
    fun pk u hu => ?_, fun pk => Finset.disjoint_left.mpr fun u hu hk => ?_,
    fun α β pk => image_offsetEmb_perm_eq _ _ (slotPerm_mem_Ico t₀ m ht₀ α β
      (Or.inr fun _ => by omega) (Or.inl fun _ => by omega)) pk, fun τ pk => ?_⟩
  · simp only [segRestPoolPk, pkeyInsEmb, Finset.mem_image, Finset.mem_univ, true_and,
      Function.Embedding.trans_apply, offsetEmb_apply] at hu ⊢
    obtain ⟨r, rfl⟩ := hu; exact ⟨⟨r.val, by omega⟩, rfl⟩
  · simp only [segRestPoolPk, pkeyInsEmb, pkeyActive, Finset.mem_image, Finset.mem_map,
      Finset.mem_univ, true_and, windowEmb_apply, Function.Embedding.trans_apply,
      offsetEmb_apply] at hu hk
    obtain ⟨j, rfl⟩ := hu; obtain ⟨k, hk⟩ := hk
    have := congrArg Fin.val (pk.injective hk); dsimp at this; omega
  · rw [segRestPoolPk, segRestPoolPk, Finset.map_eq_image, Finset.image_image]; rfl

open Classical in
/-- Conditional joint distribution of `(seed, B)` in the Section 5 Inner Game ([LiLiangYuZhou2023],
Section 5, p. 21 / PDF p. 22): `seed` is uniform on `HardKeyValSeed U V n` and `B` is
uniform among size-`m` subsets of `Finset.univ \ s.activeKeys t₀` with `|A ∩ B| = g`. -/
noncomputable def section5Dist {U V n : ℕ} (t₀ m g : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (_hm_n : 2 * m ≤ n) (hg : g < m / 2) (ht₀ : t₀ + m ≤ n) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  innerPoolDist (by omega) hV
    (fun s => (((Finset.univ \ s.activeKeys t₀ (by omega)).powersetCard m).filter fun B =>
      (s.insertedSet t₀ m ht₀ ∩ B).card = g))
    (fun s => by
      have hp := sdiff_active_props (U := U) (by omega) ht₀
      simpa only [sdiffPoolPk, activeKeys_eq_pkeyActive, insertedSet_eq_pkeyInsEmb] using
        nonempty_pool_eq ht₀ (by omega) (by omega) _ hp.1 hp.2.1 s.permKeyEmb)

open Classical in
/-- Conditional joint distribution of `(seed, B)` in the Section 5 Inner Game conditioned on
`|A ∩ B| < m / 2` ([LiLiangYuZhou2023], Section 4.3, Lemma 4.4, p. 18 / PDF p. 19 and Section 5,
p. 20 / PDF p. 21). -/
noncomputable def section5LtHalfDist {U V n : ℕ} (t₀ m : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm : 2 ≤ m) (_hm_n : 2 * m ≤ n) (ht₀ : t₀ + m ≤ n) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  innerPoolDist (by omega) hV
    (fun s => (((Finset.univ \ s.activeKeys t₀ (by omega)).powersetCard m).filter fun B =>
      (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2))
    (fun s => by
      have hp := sdiff_active_props (U := U) (by omega) ht₀
      simpa only [sdiffPoolPk, activeKeys_eq_pkeyActive, insertedSet_eq_pkeyInsEmb] using
        nonempty_pool_lt ht₀ hm (by omega) _ hp.1 hp.2.1 s.permKeyEmb)

open Classical in
/-- Conditional joint distribution of `(seed, B)` when `B` is drawn uniformly from size-`m` subsets
of the remaining multi-round pool `s.insertedSet t₀ r_rest` with `|A ∩ B| = g`
([LiLiangYuZhou2023], Section 4.2, p. 15 / PDF p. 16 and Section 4.3, Lemma 4.4, p. 18 /
PDF p. 19). -/
noncomputable def segmentRestDist {U V n : ℕ} (t₀ m r_rest g : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hg : g < m / 2) (_hrest_ge : 2 * m ≤ r_rest)
    (hrest : t₀ + r_rest ≤ n) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  innerPoolDist (by omega) hV
    (fun s => (((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B =>
      (s.insertedSet t₀ m (by omega) ∩ B).card = g))
    (fun s => by
      have hp := segRest_props (U := U) (m := m) (by omega) (by omega) hrest
      simpa only [segRestPoolPk, insertedSet_eq_pkeyInsEmb] using
        nonempty_pool_eq (by omega) (by omega) (by omega) _ hp.1 hp.2.1 s.permKeyEmb)

open Classical in
/-- Conditional joint distribution of `(seed, B)` when `B` is drawn uniformly from size-`m` subsets
of `s.insertedSet t₀ r_rest` with `|A ∩ B| < m / 2` ([LiLiangYuZhou2023], Section 4.3, Lemma 4.4,
p. 18 / PDF p. 19). -/
noncomputable def segmentRestLtHalfDist {U V n : ℕ} (t₀ m r_rest : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm : 2 ≤ m) (hrest_ge : 2 * m ≤ r_rest)
    (hrest : t₀ + r_rest ≤ n) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  innerPoolDist (by omega) hV
    (fun s => (((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B =>
      (s.insertedSet t₀ m (by omega) ∩ B).card < m / 2))
    (fun s => by
      have hp := segRest_props (U := U) (m := m) (by omega) (by omega) hrest
      simpa only [segRestPoolPk, insertedSet_eq_pkeyInsEmb] using
        nonempty_pool_lt (by omega) hm hrest_ge _ hp.1 hp.2.1 s.permKeyEmb)

open Classical in
/-- Pointwise probability density of `section5Dist` on seed-candidate pair `(s, B)`. -/
theorem toReal_section5Dist_apply {U V n : ℕ} (t₀ m g : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm_n : 2 * m ≤ n) (hg : g < m / 2) (ht₀ : t₀ + m ≤ n)
    (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    let pool := ((Finset.univ \ s.activeKeys t₀ (by omega)).powersetCard m).filter fun B' =>
      (s.insertedSet t₀ m ht₀ ∩ B').card = g
    ((section5Dist t₀ m g hU hV hm_n hg ht₀) (s, B)).toReal =
      if B ∈ pool then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / (pool.card : ℝ)
      else 0 :=
  toReal_innerPoolDist_apply (by omega) hV _ _ s B

open Classical in
/-- Pointwise probability density of `section5LtHalfDist` on seed-candidate pair `(s, B)`. -/
theorem toReal_section5LtHalfDist_apply {U V n : ℕ} (t₀ m : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm : 2 ≤ m) (hm_n : 2 * m ≤ n) (ht₀ : t₀ + m ≤ n)
    (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    let pool := ((Finset.univ \ s.activeKeys t₀ (by omega)).powersetCard m).filter fun B' =>
      (s.insertedSet t₀ m ht₀ ∩ B').card < m / 2
    ((section5LtHalfDist t₀ m hU hV hm hm_n ht₀) (s, B)).toReal =
      if B ∈ pool then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / (pool.card : ℝ)
      else 0 :=
  toReal_innerPoolDist_apply (by omega) hV _ _ s B

open Classical in
/-- Pointwise probability density of `segmentRestDist` on seed-candidate pair `(s, B)`. -/
theorem toReal_segmentRestDist_apply {U V n : ℕ} (t₀ m r_rest g : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hg : g < m / 2) (hrest_ge : 2 * m ≤ r_rest)
    (hrest : t₀ + r_rest ≤ n) (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    let pool := ((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B' =>
      (s.insertedSet t₀ m (by omega) ∩ B').card = g
    ((segmentRestDist t₀ m r_rest g hU hV hg hrest_ge hrest) (s, B)).toReal =
      if B ∈ pool then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / (pool.card : ℝ)
      else 0 :=
  toReal_innerPoolDist_apply (by omega) hV _ _ s B

open Classical in
/-- Pointwise probability density of `segmentRestLtHalfDist` on seed-candidate pair `(s, B)`. -/
theorem toReal_segmentRestLtHalfDist_apply {U V n : ℕ} (t₀ m r_rest : ℕ)
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm : 2 ≤ m) (hrest_ge : 2 * m ≤ r_rest)
    (hrest : t₀ + r_rest ≤ n) (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    let pool := ((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B' =>
      (s.insertedSet t₀ m (by omega) ∩ B').card < m / 2
    ((segmentRestLtHalfDist t₀ m r_rest hU hV hm hrest_ge hrest) (s, B)).toReal =
      if B ∈ pool then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / (pool.card : ℝ)
      else 0 :=
  toReal_innerPoolDist_apply (by omega) hV _ _ s B

section PublicBounds

variable {U V n t₀ m cells w : ℕ} {γ R t : ℝ}
  (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm_n : 2 * m ≤ n)
  (hγ : 0 < γ) (hm_lo : (n : ℝ) ^ (1 - γ / 2) ≤ (m : ℝ))
  (hspace : ((cells * w : ℕ) : ℝ) ≤ Real.logb 2 (U.choose n) + (n : ℝ) * Real.logb 2 V + R)
  (hbudget : R + 11 * (m : ℝ) + 6 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) +
    (3 / 2) * γ * (m : ℝ) * Real.logb 2 U ≤ ((m : ℝ) / 2) * Real.logb 2 ((U : ℝ) / (n : ℝ)))
  {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
  (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
    (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)

include hU hV hm_n hγ hm_lo hspace hbudget hcorr

open Classical in
/-- Inner Lemma ([LiLiangYuZhou2023], Section 5, Lemma 5.1, p. 21 / PDF p. 22, adapted with the
`c = 1` deterministic probe cap and Elias-gamma `β = 2` separator): conditioned on `|A ∩ B| = g`
(`g < m / 2`) for uniform size-`m` `B ⊆ Finset.univ \ K`, `Pr[IsSeedConsistent] ≤ U ^ (-γ * m)`.

In the paper setting where `w = Θ(log U)`, hypothesis `hbudget` corresponds
to Lemma 5.1's premise `(1/2) * γ * m * log₂ U ≥ R + 5 * m + 2 * (β + 1) * m * t` (p. 21 / PDF
p. 22) and Eq. (14) (p. 24 / PDF p. 25) with `6 * m * t + 11 * m` separator and prefix-free
overhead, which holds for sufficiently small constant `γ > 0`. -/
theorem prob_isCappedConsistent_section5_le {g : ℕ} (hg : g < m / 2) (ht₀ : t₀ + m ≤ n) :
    (((section5Dist t₀ m g hU hV hm_n hg ht₀).map fun sb =>
      decide (IsSeedConsistent D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal ≤
      (U : ℝ) ^ (-γ * (m : ℝ)) := by
  have hp := sdiff_active_props (U := U) (by omega) ht₀
  have hne : ∀ s : HardKeyValSeed U V n,
      (((sdiffPoolPk t₀ (by omega) s.permKeyEmb).powersetCard m).filter fun B =>
        (s.insertedSet t₀ m ht₀ ∩ B).card = g).Nonempty := fun s => by
    simpa only [insertedSet_eq_pkeyInsEmb] using
      nonempty_pool_eq ht₀ (by omega) (by omega) _ hp.1 hp.2.1 s.permKeyEmb
  rw [section5Dist, toReal_map_innerPoolDist_congr (by omega) hV
    (funext fun s => by simp only [sdiffPoolPk, activeKeys_eq_pkeyActive]) _ hne]
  exact prob_innerPool_eq_le hU hV hm_n hg ht₀ hγ hm_lo hspace hbudget hcorr
    (sdiffPoolPk t₀ (by omega)) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 (by omega) hne

open Classical in
/-- Inner Lemma for `|A ∩ B| < m / 2` ([LiLiangYuZhou2023], Section 4.3, Lemma 4.4, p. 18 /
PDF p. 19 and Section 5.2, p. 25 / PDF p. 26): over `B ⊆ Finset.univ \ K` conditioned on
`|A ∩ B| < m / 2`, `Pr[IsSeedConsistent] ≤ U ^ (-γ * m)`.

Under `w = Θ(log U)`, `hbudget` reflects Lemma 5.1's premise
`(1/2) * γ * m * log₂ U ≥ R + 5 * m + 2 * (β + 1) * m * t` (p. 21 / PDF p. 22) and Eq. (14)
(p. 24 / PDF p. 25). -/
theorem prob_isCappedConsistent_section5_lt_half_le (hm : 2 ≤ m) (ht₀ : t₀ + m ≤ n) :
    (((section5LtHalfDist t₀ m hU hV hm hm_n ht₀).map fun sb =>
      decide (IsSeedConsistent D_det t₀ m ht₀ γ t sb.1 sb.2)) true).toReal ≤
      (U : ℝ) ^ (-γ * (m : ℝ)) := by
  have hp := sdiff_active_props (U := U) (by omega) ht₀
  have hne : ∀ s : HardKeyValSeed U V n,
      (((sdiffPoolPk t₀ (by omega) s.permKeyEmb).powersetCard m).filter fun B =>
        (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2).Nonempty := fun s => by
    simpa only [insertedSet_eq_pkeyInsEmb] using
      nonempty_pool_lt ht₀ hm (by omega) _ hp.1 hp.2.1 s.permKeyEmb
  rw [section5LtHalfDist, toReal_map_innerPoolDist_congr (by omega) hV
    (funext fun s => by simp only [sdiffPoolPk, activeKeys_eq_pkeyActive]) _ hne]
  exact (prob_and_expect_innerPool_lt_half_le hU hV hm_n ht₀ hγ hm_lo hspace hbudget hcorr
    (sdiffPoolPk t₀ (by omega)) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 (by omega) hne).1

open Classical in
/-- Inner Lemma on the multi-round remaining pool ([LiLiangYuZhou2023], Section 4.2, p. 15 /
PDF p. 16 and Section 5, Lemma 5.1, p. 21 / PDF p. 22): conditioned on `|A ∩ B| = g` (`g < m / 2`)
for uniform `B ⊆ s.insertedSet t₀ r_rest` (`2 * m ≤ r_rest`),
`Pr[IsSeedConsistent] ≤ U ^ (-γ * m)`. -/
theorem prob_isCappedConsistent_segmentRest_le {r_rest g : ℕ} (hg : g < m / 2)
    (hrest_ge : 2 * m ≤ r_rest) (hrest : t₀ + r_rest ≤ n) :
    (((segmentRestDist t₀ m r_rest g hU hV hg hrest_ge hrest).map fun sb =>
      decide (IsSeedConsistent D_det t₀ m (by omega) γ t sb.1 sb.2)) true).toReal ≤
      (U : ℝ) ^ (-γ * (m : ℝ)) := by
  have ht₀ : t₀ + m ≤ n := by omega
  have hp := segRest_props (U := U) ht₀ (by omega) hrest
  have hne : ∀ s : HardKeyValSeed U V n,
      (((segRestPoolPk t₀ r_rest hrest s.permKeyEmb).powersetCard m).filter fun B =>
        (s.insertedSet t₀ m ht₀ ∩ B).card = g).Nonempty := fun s => by
    simpa only [insertedSet_eq_pkeyInsEmb] using
      nonempty_pool_eq ht₀ (by omega) (by omega) _ hp.1 hp.2.1 s.permKeyEmb
  rw [segmentRestDist, toReal_map_innerPoolDist_congr (by omega) hV
    (funext fun s => by simp only [segRestPoolPk, insertedSet_eq_pkeyInsEmb]) _ hne]
  exact prob_innerPool_eq_le hU hV hm_n hg ht₀ hγ hm_lo hspace hbudget hcorr
    (segRestPoolPk t₀ r_rest hrest) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 (by omega) hne

open Classical in
/-- Inner Lemma on the multi-round remaining pool for `|A ∩ B| < m / 2` ([LiLiangYuZhou2023],
Section 4.3, Lemma 4.4, p. 18 / PDF p. 19): conditioned on `|A ∩ B| < m / 2` for uniform
`B ⊆ s.insertedSet t₀ r_rest` (`2 * m ≤ r_rest`), `Pr[IsSeedConsistent] ≤ U ^ (-γ * m)`. -/
theorem prob_isCappedConsistent_segmentRest_lt_half_le {r_rest : ℕ} (hm : 2 ≤ m)
    (hrest_ge : 2 * m ≤ r_rest) (hrest : t₀ + r_rest ≤ n) :
    (((segmentRestLtHalfDist t₀ m r_rest hU hV hm hrest_ge hrest).map fun sb =>
      decide (IsSeedConsistent D_det t₀ m (by omega) γ t sb.1 sb.2)) true).toReal ≤
      (U : ℝ) ^ (-γ * (m : ℝ)) := by
  have ht₀ : t₀ + m ≤ n := by omega
  have hp := segRest_props (U := U) ht₀ (by omega) hrest
  have hne : ∀ s : HardKeyValSeed U V n,
      (((segRestPoolPk t₀ r_rest hrest s.permKeyEmb).powersetCard m).filter fun B =>
        (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2).Nonempty := fun s => by
    simpa only [insertedSet_eq_pkeyInsEmb] using
      nonempty_pool_lt ht₀ hm hrest_ge _ hp.1 hp.2.1 s.permKeyEmb
  rw [segmentRestLtHalfDist, toReal_map_innerPoolDist_congr (by omega) hV
    (funext fun s => by simp only [segRestPoolPk, insertedSet_eq_pkeyInsEmb]) _ hne]
  exact (prob_and_expect_innerPool_lt_half_le hU hV hm_n ht₀ hγ hm_lo hspace hbudget hcorr
    (segRestPoolPk t₀ r_rest hrest) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hrest_ge hne).1

open Classical in
/-- Expected far-consistent candidate count ([LiLiangYuZhou2023], Section 4.3, Claim 4.2 and
Lemma 4.4, pp. 17–18 / PDF pp. 18–19): over uniform `s : HardKeyValSeed U V n`, the expected
number of size-`m` subsets `B ⊆ s.insertedSet t₀ r_rest` with `|A ∩ B| < m / 2` that satisfy
`IsSeedConsistent` is at most `(r_rest.choose m : ℝ) * (U : ℝ) ^ (-γ * m)`. -/
theorem expected_card_cappedConsistent_segmentRest_lt_half_le {r_rest : ℕ} (hm : 2 ≤ m)
    (hrest_ge : 2 * m ≤ r_rest) (hrest : t₀ + r_rest ≤ n) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
    (∑ s : HardKeyValSeed U V n, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
      ((((((s.insertedSet t₀ r_rest hrest).powersetCard m).filter fun B =>
        (s.insertedSet t₀ m (by omega) ∩ B).card < m / 2)).filter
          (IsSeedConsistent D_det t₀ m (by omega) γ t s)).card : ℝ)) ≤
      (r_rest.choose m : ℝ) * (U : ℝ) ^ (-γ * (m : ℝ)) := by
  have ht₀ : t₀ + m ≤ n := by omega
  have hp := segRest_props (U := U) ht₀ (by omega) hrest
  have hne : ∀ s : HardKeyValSeed U V n,
      (((segRestPoolPk t₀ r_rest hrest s.permKeyEmb).powersetCard m).filter fun B =>
        (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2).Nonempty := fun s => by
    simpa only [insertedSet_eq_pkeyInsEmb] using
      nonempty_pool_lt ht₀ hm hrest_ge _ hp.1 hp.2.1 s.permKeyEmb
  have h2 := (prob_and_expect_innerPool_lt_half_le hU hV hm_n ht₀ hγ hm_lo hspace hbudget
    hcorr (segRestPoolPk t₀ r_rest hrest) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hrest_ge hne).2
  simpa only [segRestPoolPk, insertedSet_eq_pkeyInsEmb] using h2

end PublicBounds

end Cslib.DataStructure.Dictionary.CellProbe
