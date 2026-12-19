/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.CellProbe.InnerGame.PoolDist
public import CslibFrontier.Probability.Entropy
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Probability.Coding.PrefixFreeEntropy
import CslibFrontier.Probability.PMF.Symmetry
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Internal Engine for Section 5 Inner Game

Candidate-prefix deletion test, seed geometry, and orbit-averaging conditional-entropy lower bound
shared privately by `InnerGame.Section5`. Not re-exported by `InnerGame`.
-/

public section

namespace Cslib.DataStructure.Dictionary.CellProbe.InnerGame.Internal

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.Probability Cslib.Probability.Coding InformationTheory
open Finset (orderSubset orderSubset_apply image_orderSubset embSetPermEquiv embSetPermEquiv_fst)
open scoped BigOperators ENNReal

/-! ### Candidate-prefix replay and deletion test -/

/-- Resulting dynamic dictionary state after replaying `ops` from the empty dictionary. -/
abbrev specState (U V n : ℕ) (ops : List (Dynamic.Op U)) : Dictionary.State U :=
  ((Dynamic.spec U V n).run (Dictionary.empty U) ops).1

private theorem orderSubset_mem {α : Type*} [LinearOrder α] (S : Finset α) {m : ℕ}
    (hS : S.card = m) (π : Equiv.Perm (Fin m)) (r : Fin m) : orderSubset S hS π r ∈ S :=
  orderSubset_apply S hS π r ▸ Finset.orderEmbOfFin_mem S hS (π r)

private def candPrefix {U V m : ℕ} (d b : Fin m → Fin U) (kv : Fin U → Fin V) (r : ℕ) :
    List (Dynamic.Op U) :=
  ((List.finRange m).take r).flatMap fun i =>
    [.query (d i), .delete (d i), .insert (b i) (kv (b i)).val]

/-- Query result at index `r` (position `3 * r`) of a candidate `(query, delete, insert)` trace. -/
@[expose] def queryOutAt {U : ℕ} (outs : List (Σ o : Dynamic.Op U, Dynamic.Op.Result o))
    (r : ℕ) : Option ℕ :=
  match outs[3 * r]? with | some ⟨.query _, res⟩ => res | _ => none

/-- Deletion test for a candidate deleted key set `D_cand` against mixed memory `C_mix` and
separator mask `mask`. -/
@[expose] noncomputable def passesDeletionTest {U V m cells w : ℕ}
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (step₀ : ℕ)
    (C_mix : Mem cells w) (mask : Finset (Fin cells)) (B : Finset (Fin U)) (hB : B.card = m)
    (π σ : Equiv.Perm (Fin m)) (kv : Fin U → Fin V)
    (D_cand : Finset (Fin U)) (hD : D_cand.card = m) : Prop :=
  let ops := candidateQueryDeleteInsertOps (orderSubset D_cand hD σ) (orderSubset B hB π) kv
  D_det.probedCellsInterval step₀ C_mix ops ⊆ mask ∧
    ∀ r : Fin m, (queryOutAt (D_det.runInterval step₀ C_mix ops).1 r.val).isSome

private theorem candPrefix_run_inv {U V n m : ℕ} {pref_bef : List (Dynamic.Op U)}
    {d b : Fin m → Fin U} {kv : Fin U → Fin V}
    (hvh₀ : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_bef)
    (hcard₀ : (Dictionary.dom (specState U V n pref_bef)).card ≤ n)
    (P : ℕ → Dictionary.State U → Prop) (hP₀ : P 0 (specState U V n pref_bef))
    (hstep : ∀ (k : ℕ) (hk : k < m),
      let pref_k := pref_bef ++ candPrefix d b kv k
      (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_k →
        (Dictionary.dom (specState U V n pref_k)).card ≤ n → P k (specState U V n pref_k) →
        (specState U V n pref_k (d ⟨k, hk⟩)).isSome ∧
          P (k + 1) (Function.update (Function.update (specState U V n pref_k) (d ⟨k, hk⟩) none)
            (b ⟨k, hk⟩) (some (kv (b ⟨k, hk⟩)).val))) :
    ∀ k ≤ m,
      let pref_k := pref_bef ++ candPrefix d b kv k
      (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_k ∧
        (Dictionary.dom (specState U V n pref_k)).card ≤ n ∧ P k (specState U V n pref_k) := by
  intro k hk
  induction k with
  | zero =>
    simpa only [candPrefix, List.take_zero, List.flatMap_nil, List.append_nil] using
      ⟨hvh₀, hcard₀, hP₀⟩
  | succ k ih =>
    obtain ⟨hvh_k, hcard_k, hP_k⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨hd_some, hP_s⟩ := hstep k hk hvh_k hcard_k hP_k
    set pref_k := pref_bef ++ candPrefix d b kv k
    set s_k := specState U V n pref_k
    have hpos : 1 ≤ (Dictionary.dom s_k).card :=
      Finset.card_pos.mpr ⟨d ⟨k, hk⟩, Dictionary.mem_dom_iff_isSome.mpr hd_some⟩
    have hcard_del : (Dictionary.dom (Function.update s_k (d ⟨k, hk⟩) none)).card < n := by
      rw [Dynamic.card_dom_delete_eq_of_isSome hd_some]
      omega
    have hsucc : candPrefix d b kv (k + 1) = candPrefix d b kv k ++
        [.query (d ⟨k, hk⟩), .delete (d ⟨k, hk⟩), .insert (b ⟨k, hk⟩) (kv (b ⟨k, hk⟩)).val] := by
      rw [candPrefix, List.take_add_one, List.getElem?_eq_getElem (by simpa using hk)]
      simp [candPrefix]
    dsimp only [specState]
    rw [hsucc, ← List.append_assoc, StateTransitionSpec.validHistory_append,
      (Dynamic.spec U V n).run_append (Dictionary.empty U) pref_k]
    refine ⟨⟨hvh_k, trivial, trivial, ⟨Or.inl hcard_del, (kv (b ⟨k, hk⟩)).isLt⟩, trivial⟩,
      (Dictionary.card_dom_insert_le (Function.update s_k (d ⟨k, hk⟩) none) (b ⟨k, hk⟩)
        (kv (b ⟨k, hk⟩)).val).trans hcard_del, hP_s⟩

section DeletionTest

variable {U V n t₀ m cells w : ℕ}
  {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
  (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
    (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
  {pref_bef : List (Dynamic.Op U)} (hlen_bef : pref_bef.length = n + 3 * t₀) (ht : t₀ + m ≤ n)

include hcorr hlen_bef ht

private theorem queryOutAt_candPrefix_eq {d b : Fin m → Fin U} {kv : Fin U → Fin V} (r : Fin m)
    (hvh : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U)
      (pref_bef ++ candPrefix d b kv r.val)) :
    queryOutAt (D_det.runInterval (n + 3 * t₀) (D_det.runSeq pref_bef).2
        (candidateQueryDeleteInsertOps d b kv)).1 r.val =
      specState U V n (pref_bef ++ candPrefix d b kv r.val) (d r) := by
  have hlen_c : (candPrefix d b kv r.val).length = 3 * r.val := by
    rw [candPrefix, List.length_flatMap_of_forall_length_eq (k := 3) (fun _ _ => rfl),
      List.length_take, List.length_finRange, min_eq_left r.isLt.le, Nat.mul_comm]
  have hsplit : candidateQueryDeleteInsertOps d b kv = candPrefix d b kv r.val ++
      ([.query (d r), .delete (d r), .insert (b r) (kv (b r)).val] ++
        ((List.finRange m).drop (r.val + 1)).flatMap fun i =>
          [.query (d i), .delete (d i), .insert (b i) (kv (b i)).val]) := by
    simp only [candidateQueryDeleteInsertOps, candPrefix]
    conv_lhs => rw [← List.take_append_drop r.val (List.finRange m),
      List.drop_eq_getElem_cons (by simp [r.isLt])]
    simp [List.flatMap_append]
  have hlen_l := (D_det.length_runInterval_fst (n + 3 * t₀) (D_det.runSeq pref_bef).2
    (candPrefix d b kv r.val)).trans hlen_c
  have hmem : (D_det.runSeq (pref_bef ++ candPrefix d b kv r.val)).2 =
      (D_det.runInterval (n + 3 * t₀) (D_det.runSeq pref_bef).2 (candPrefix d b kv r.val)).2 := by
    rw [IndexedScheme.runSeq, IndexedScheme.runInterval_append, Nat.zero_add, hlen_bef]
    rfl
  have hdec := congrFun (decodeDict_runSeq_eq (M := 4 * n) hcorr hvh (by
    rw [List.length_append, hlen_bef, hlen_c]
    omega)) (d r)
  dsimp only [decodeDict] at hdec
  rw [hsplit, IndexedScheme.runInterval_append, hlen_c, queryOutAt,
    List.getElem?_append_right hlen_l.le]
  simpa [hlen_l, IndexedScheme.runInterval_cons, ← hmem, List.length_append, hlen_bef, hlen_c]
    using hdec

variable (hvh_bef : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_bef)
  (hK_le : (Dictionary.dom (specState U V n pref_bef)).card ≤ n)

include hvh_bef hK_le

/-- Any candidate deleted set passing `passesDeletionTest` lies inside `dom s₀ ∪ B`. -/
theorem subset_union_of_passesDeletionTest
    {C_after : Mem cells w} {mask : Finset (Fin cells)} {B D_cand : Finset (Fin U)}
    (hB : B.card = m) (hD : D_cand.card = m) {π σ : Equiv.Perm (Fin m)} {kv : Fin U → Fin V}
    (hpass : passesDeletionTest D_det (n + 3 * t₀)
      (mixMem (D_det.runSeq pref_bef).2 C_after mask) mask B hB π σ kv D_cand hD) :
    D_cand ⊆ Dictionary.dom (specState U V n pref_bef) ∪ B := by
  set d_c := orderSubset D_cand hD σ
  have hrun_eq := (D_det.runInterval_eq_of_eq_on_probedCellsInterval (n + 3 * t₀)
    (candidateQueryDeleteInsertOps d_c (orderSubset B hB π) kv)
    fun _ hj => (mixMem_of_mem (hpass.1 hj)).symm).1
  have hind := candPrefix_run_inv (d := d_c) (b := orderSubset B hB π) (kv := kv) hvh_bef hK_le
    (P := fun k s => Dictionary.dom s ⊆ Dictionary.dom (specState U V n pref_bef) ∪ B ∧
      ∀ r : Fin m, r.val < k → d_c r ∈ Dictionary.dom (specState U V n pref_bef) ∪ B)
    ⟨Finset.subset_union_left, fun _ hr => (Nat.not_lt_zero _ hr).elim⟩
    (fun k hk hvh_k _ ⟨hdom_k, hmem_k⟩ => by
      let r₀ : Fin m := ⟨k, hk⟩
      have hsome : (specState U V n (pref_bef ++ candPrefix d_c (orderSubset B hB π) kv k)
          (d_c r₀)).isSome := by
        rw [← queryOutAt_candPrefix_eq hcorr hlen_bef ht r₀ hvh_k, hrun_eq]
        exact hpass.2 r₀
      refine ⟨hsome, ?_, fun r hr => (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (hmem_k r) fun heq =>
        (Fin.ext heq : r = r₀) ▸ hdom_k (Dictionary.mem_dom_iff_isSome.mpr hsome)⟩
      rw [Dictionary.dom_insert, Dynamic.dom_delete]
      exact Finset.insert_subset (Finset.mem_union_right _ (orderSubset_mem B hB π r₀))
        ((Finset.erase_subset _ _).trans hdom_k)) m le_rfl
  intro x hx
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (image_orderSubset D_cand hD σ ▸ hx)
  exact hind.2.2.2 r r.isLt

/-- The true deleted set passes `passesDeletionTest` and its queries recover `kv` on `D`. -/
theorem passesDeletionTest_and_queryOutAt_eq
    {B D : Finset (Fin U)} (hB : B.card = m) (hD : D.card = m)
    (hDK : D ⊆ Dictionary.dom (specState U V n pref_bef))
    (hBK : Disjoint B (Dictionary.dom (specState U V n pref_bef)))
    {kv : Fin U → Fin V}
    (hs₀_val : ∀ u ∈ Dictionary.dom (specState U V n pref_bef),
      specState U V n pref_bef u = some (kv u).val)
    {C_after : Mem cells w} {mask : Finset (Fin cells)} {π σ : Equiv.Perm (Fin m)}
    (hmask : D_det.probedCellsInterval (n + 3 * t₀) (D_det.runSeq pref_bef).2
      (candidateQueryDeleteInsertOps (orderSubset D hD σ) (orderSubset B hB π) kv) ⊆ mask) :
    let C_mix := mixMem (D_det.runSeq pref_bef).2 C_after mask
    let ops_B := candidateQueryDeleteInsertOps (orderSubset D hD σ) (orderSubset B hB π) kv
    passesDeletionTest D_det (n + 3 * t₀) C_mix mask B hB π σ kv D hD ∧
      ∀ r : Fin m, queryOutAt (D_det.runInterval (n + 3 * t₀) C_mix ops_B).1 r.val =
        some (kv (orderSubset D hD σ r)).val := by
  dsimp only
  set d := orderSubset D hD σ
  set ops_B := candidateQueryDeleteInsertOps d (orderSubset B hB π) kv
  obtain ⟨hout_eq, _, hcells_eq, _⟩ :=
    runInterval_mixMem_eq_of_probedCellsInterval_subset D_det (n + 3 * t₀)
      (D_det.runSeq pref_bef).2 C_after mask ops_B hmask
  have hind := candPrefix_run_inv (d := d) (b := orderSubset B hB π) (kv := kv) hvh_bef hK_le
    (P := fun k s => ∀ r : Fin m, k ≤ r.val → s (d r) = some (kv (d r)).val)
    (fun r _ => hs₀_val (d r) (hDK (orderSubset_mem D hD σ r)))
    (fun k hk _ _ hval_k => by
      let r₀ : Fin m := ⟨k, hk⟩
      refine ⟨(hval_k r₀ le_rfl).symm ▸ rfl, fun r hr => ?_⟩
      have hne_d : d r ≠ d r₀ := fun heq => Nat.ne_of_gt hr (congrArg Fin.val (d.injective heq))
      have hne_b : d r ≠ orderSubset B hB π r₀ := fun heq =>
        Finset.disjoint_left.mp hBK (heq ▸ orderSubset_mem B hB π r₀)
          (hDK (orderSubset_mem D hD σ r))
      rw [Function.update_of_ne hne_b, Function.update_of_ne hne_d]
      exact hval_k r (Nat.le_of_succ_le hr))
  have hq_eq (r : Fin m) :
      queryOutAt (D_det.runInterval (n + 3 * t₀)
        (mixMem (D_det.runSeq pref_bef).2 C_after mask) ops_B).1 r.val = some (kv (d r)).val := by
    obtain ⟨hvh_r, _, hval_r⟩ := hind r.val r.isLt.le
    rw [hout_eq, queryOutAt_candPrefix_eq hcorr hlen_bef ht r hvh_r]
    exact hval_r r le_rfl
  exact ⟨⟨hcells_eq ▸ hmask, fun r => (hq_eq r).symm ▸ rfl⟩, hq_eq⟩

end DeletionTest

/-! ### Seed geometry and orbit-averaging entropy lower bound -/

/-- The active key set at round `t₀` has cardinality `n`. -/
theorem card_activeKeys_eq {U V n t₀ : ℕ} (s : HardKeyValSeed U V n) (ht : t₀ ≤ n) :
    (s.activeKeys t₀ ht).card = n := by simp [HardKeyValSeed.activeKeys]

/-- The inserted key set over a window of length `r` has cardinality `r`. -/
theorem card_insertedSet_eq {U V n t₀ r : ℕ} (s : HardKeyValSeed U V n) (hr : t₀ + r ≤ n) :
    (s.insertedSet t₀ r hr).card = r := by
  simp [HardKeyValSeed.insertedSet, Finset.card_image_of_injective _ (segInsertedKeys ..).injective]

/-- The segment deleted key set has cardinality `m`. -/
theorem card_deletedSet_eq {U V n t₀ m : ℕ} (s : HardKeyValSeed U V n) (ht : t₀ + m ≤ n) :
    (Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht)).card = m := by
  simp [Finset.card_image_of_injective _ (segDeletedKeys ..).injective]

/-- All keys deleted during `[t₀, t₀ + m)` are active at round `t₀`. -/
theorem deletedSet_subset_activeKeys {U V n t₀ m : ℕ} (s : HardKeyValSeed U V n)
    (ht : t₀ + m ≤ n) :
    Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht) ⊆
      s.activeKeys t₀ (Nat.le_of_add_right_le ht) := fun _ hu => by
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
  refine Finset.mem_map.mpr ⟨⟨r.val, by omega⟩, Finset.mem_univ _, ?_⟩
  simp only [windowEmb_apply, HardKeyValSeed.permKeyEmb, segDeletedKeys_apply,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  rw [liftDelPerm_apply_lt s.delPerm (by omega)]

/-- Keys inserted during `[t₀, t₀ + r)` are disjoint from the keys active at round `t₀`. -/
theorem disjoint_insertedSet_activeKeys {U V n t₀ r : ℕ} (s : HardKeyValSeed U V n)
    (hr : t₀ + r ≤ n) :
    Disjoint (s.insertedSet t₀ r hr) (s.activeKeys t₀ (Nat.le_of_add_right_le hr)) :=
  Finset.disjoint_left.mpr fun _ hI hK => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hK
    simp only [windowEmb_apply, HardKeyValSeed.permKeyEmb, segInsertedKeys_apply,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hk
    have hv := congrArg Fin.val (s.keys.injective hk)
    by_cases hlt : t₀ + k.val < n
    · rw [liftDelPerm_apply_lt s.delPerm hlt] at hv
      dsimp at hv
      omega
    · rw [liftDelPerm_apply_ge s.delPerm (by omega) (by omega)] at hv
      dsimp at hv
      omega

/-- Publicly shared insertion/deletion order permutations in the Section 5 encoding game. -/
abbrev InnerObs (m : ℕ) := Equiv.Perm (Fin m) × Equiv.Perm (Fin m)

/-- Target tuple `(K, D, A, B, kv|_{K ∪ B})` reconstructed by the Section 5 decoder. -/
abbrev InnerTgt (U V : ℕ) :=
  Finset (Fin U) × Finset (Fin U) × Finset (Fin U) × Finset (Fin U) × (Fin U → Option (Fin V))

/-- Shared order observation `(π, σ)` extracted from `(s, B)`. -/
@[expose] noncomputable def innerObs {U V n : ℕ} (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n) :
    HardKeyValSeed U V n × Finset (Fin U) → InnerObs m
  | (s, _) =>
    ((embSetPermEquiv (Fin U) m (segInsertedKeys s.keys t₀ m ht₀)).2,
      (embSetPermEquiv (Fin U) m (segDeletedKeys s.keys s.delPerm t₀ m ht₀)).2)

open Classical in
/-- Reconstructed target `(K, D, A, B, kv|_{K ∪ B})` extracted from `(s, B)`. -/
@[expose] def innerTgt {U V n : ℕ} (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n) :
    HardKeyValSeed U V n × Finset (Fin U) → InnerTgt U V
  | (s, B) =>
    let K := s.activeKeys t₀ (Nat.le_of_add_right_le ht₀)
    (K, Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀),
      s.insertedSet t₀ m ht₀, B,
      fun u => if u ∈ K ∪ B then some (s.kv u) else none)

/-- Symmetry action of `Equiv.Perm (Fin U) × (Fin U → Fin V)` on `HardKeyValSeed U V n`. -/
def actSeed {U V n : ℕ} [NeZero V] (τ : Equiv.Perm (Fin U)) (δ : Fin U → Fin V) :
    HardKeyValSeed U V n ≃ HardKeyValSeed U V n where
  toFun s := ⟨s.keys.trans τ.toEmbedding, fun u => s.kv (τ.symm u) + δ u, s.delPerm⟩
  invFun s := ⟨s.keys.trans τ.symm.toEmbedding, fun u => s.kv (τ u) - δ (τ u), s.delPerm⟩
  left_inv s := by
    cases s
    exact HardKeyValSeed.ext (Function.Embedding.ext fun _ => Equiv.symm_apply_apply τ _)
      (funext fun _ => by simp) rfl
  right_inv s := by
    cases s
    exact HardKeyValSeed.ext (Function.Embedding.ext fun _ => Equiv.apply_symm_apply τ _)
      (funext fun _ => by simp) rfl

private theorem actSeed_segInserted {U V n t₀ r : ℕ} [NeZero V] (τ : Equiv.Perm (Fin U))
    (δ : Fin U → Fin V) (s : HardKeyValSeed U V n) (hr : t₀ + r ≤ n) :
    segInsertedKeys (actSeed τ δ s).keys t₀ r hr =
      (segInsertedKeys s.keys t₀ r hr).trans τ.toEmbedding :=
  Function.Embedding.ext fun _ => by simp [actSeed]

private theorem actSeed_segDeleted {U V n t₀ m : ℕ} [NeZero V] (τ : Equiv.Perm (Fin U))
    (δ : Fin U → Fin V) (s : HardKeyValSeed U V n) (ht : t₀ + m ≤ n) :
    segDeletedKeys (actSeed τ δ s).keys (actSeed τ δ s).delPerm t₀ m ht =
      (segDeletedKeys s.keys s.delPerm t₀ m ht).trans τ.toEmbedding :=
  Function.Embedding.ext fun _ => by simp [actSeed]

/-- `actSeed τ δ` maps `activeKeys` by `τ`. -/
theorem actSeed_activeKeys {U V n t₀ : ℕ} [NeZero V] (τ : Equiv.Perm (Fin U))
    (δ : Fin U → Fin V) (s : HardKeyValSeed U V n) (ht : t₀ ≤ n) :
    (actSeed τ δ s).activeKeys t₀ ht = (s.activeKeys t₀ ht).map τ.toEmbedding := by
  rw [HardKeyValSeed.activeKeys, HardKeyValSeed.activeKeys, Finset.map_map]
  congr 1
  ext k
  simp [HardKeyValSeed.permKeyEmb, actSeed]

/-- `actSeed τ δ` maps `insertedSet` by `τ`. -/
theorem actSeed_insertedSet {U V n t₀ r : ℕ} [NeZero V] (τ : Equiv.Perm (Fin U))
    (δ : Fin U → Fin V) (s : HardKeyValSeed U V n) (hr : t₀ + r ≤ n) :
    (actSeed τ δ s).insertedSet t₀ r hr = (s.insertedSet t₀ r hr).map τ.toEmbedding := by
  rw [HardKeyValSeed.insertedSet, actSeed_segInserted, Finset.map_eq_image,
    HardKeyValSeed.insertedSet, Finset.image_image]
  rfl

private theorem actSeed_deletedSet {U V n t₀ m : ℕ} [NeZero V] (τ : Equiv.Perm (Fin U))
    (δ : Fin U → Fin V) (s : HardKeyValSeed U V n) (ht : t₀ + m ≤ n) :
    Finset.univ.image (segDeletedKeys (actSeed τ δ s).keys (actSeed τ δ s).delPerm t₀ m ht) =
      (Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht)).map τ.toEmbedding := by
  rw [actSeed_segDeleted, Finset.map_eq_image, Finset.image_image]
  rfl

/-- Equivariant candidate-pool specification unifying the `Finset.univ \ K` and `insertedSet`
pools in Section 5. -/
structure PoolSpec (U V n t₀ m P : ℕ) (ht₀ : t₀ + m ≤ n) where
  /-- Candidate pool of universe keys for a given seed. -/
  pool : HardKeyValSeed U V n → Finset (Fin U)
  /-- Every seed's pool has constant cardinality `P`. -/
  card : ∀ s, (pool s).card = P
  /-- The segment's inserted key set lies inside the pool. -/
  ins_sub : ∀ s, s.insertedSet t₀ m ht₀ ⊆ pool s
  /-- The pool is disjoint from the active key set at round `t₀`. -/
  disj : ∀ s, Disjoint (pool s) (s.activeKeys t₀ (Nat.le_of_add_right_le ht₀))
  /-- Equivariance of the pool under `actSeed`. -/
  map_act : ∀ [NeZero V] (τ : Equiv.Perm (Fin U)) (δ : Fin U → Fin V) (s : HardKeyValSeed U V n),
    pool (actSeed τ δ s) = (pool s).map τ.toEmbedding

private theorem inner_orbit_card_mul_eq {U V n m g : ℕ}
    (hU : 4 * n ≤ U) (hm_n : 2 * m ≤ n) (hg : g < m / 2) :
    ((n - m).factorial * (m - g).factorial * (U - (n + 2 * m - g)).factorial * V ^ (U - (n + m))) *
        (m.factorial * m.factorial *
          (U.choose n * n.choose m * (U - n).choose m * (U - n - m).choose (m - g) * V ^ (n + m))) =
      U.factorial * V ^ U := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ U by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ n by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show m ≤ U - n by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show m - g ≤ U - n - m by omega)
  rw [show U - n - m - (m - g) = U - (n + 2 * m - g) by omega] at h4
  have hV : V ^ (U - (n + m)) * V ^ (n + m) = V ^ U := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  calc
    _ = (U.choose n * (n.choose m * m.factorial * (n - m).factorial) *
          ((U - n).choose m * m.factorial *
            ((U - n - m).choose (m - g) * (m - g).factorial *
              (U - (n + 2 * m - g)).factorial))) *
        (V ^ (U - (n + m)) * V ^ (n + m)) := by ring
    _ = U.factorial * V ^ U := by rw [h4, h3, h2, h1, hV]

private theorem eq_on_emb_of_map_eq {U m : ℕ} {e : Fin m ↪ Fin U} {τ₁ τ₂ : Equiv.Perm (Fin U)}
    (himg : (Finset.univ.image e).map τ₁.toEmbedding = (Finset.univ.image e).map τ₂.toEmbedding)
    (hp : (embSetPermEquiv (Fin U) m (e.trans τ₁.toEmbedding)).2 =
      (embSetPermEquiv (Fin U) m (e.trans τ₂.toEmbedding)).2) (r : Fin m) :
    τ₁ (e r) = τ₂ (e r) :=
  DFunLike.congr_fun ((embSetPermEquiv (Fin U) m).injective (Prod.ext (Subtype.ext (by
    rw [embSetPermEquiv_fst, embSetPermEquiv_fst]
    simpa only [Finset.map_eq_image, Finset.image_image, Function.Embedding.coe_trans,
      Equiv.coe_toEmbedding] using himg)) hp)) r

open Classical in
private theorem card_innerOrbit_filter_le {U V n t₀ m g : ℕ} [NeZero V] (ht₀ : t₀ + m ≤ n)
    (s : HardKeyValSeed U V n) {B₀ : Finset (Fin U)} (hB₀_c : B₀.card = m)
    (hB₀K₀ : Disjoint B₀ (s.activeKeys t₀ (Nat.le_of_add_right_le ht₀)))
    (hAB₀ : (s.insertedSet t₀ m ht₀ ∩ B₀).card = g) (ot : InnerObs m × InnerTgt U V)
    (γ₀ : Equiv.Perm (Fin U) × (Fin U → Fin V))
    (hγ₀ : (innerObs t₀ m ht₀ (actSeed γ₀.1 γ₀.2 s, B₀.map γ₀.1.toEmbedding),
        innerTgt t₀ m ht₀ (actSeed γ₀.1 γ₀.2 s, B₀.map γ₀.1.toEmbedding)) = ot) :
    (Finset.univ.filter fun γ : Equiv.Perm (Fin U) × (Fin U → Fin V) =>
      (innerObs t₀ m ht₀ (actSeed γ.1 γ.2 s, B₀.map γ.1.toEmbedding),
        innerTgt t₀ m ht₀ (actSeed γ.1 γ.2 s, B₀.map γ.1.toEmbedding)) = ot).card ≤
      (n - m).factorial * (m - g).factorial * (U - (n + 2 * m - g)).factorial *
        V ^ (U - (n + m)) := by
  set K₀ := s.activeKeys t₀ (Nat.le_of_add_right_le ht₀)
  set D₀ := Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)
  set A₀ := s.insertedSet t₀ m ht₀
  have hKD₀ : (K₀ \ D₀).card = n - m := by
    rw [Finset.card_sdiff_of_subset (deletedSet_subset_activeKeys s ht₀),
      card_activeKeys_eq s _, card_deletedSet_eq s ht₀]
  have hBA₀ : (B₀ \ A₀).card = m - g := by
    rw [← Finset.sdiff_inter_self_left, Finset.inter_comm,
      Finset.card_sdiff_of_subset Finset.inter_subset_right, hB₀_c, hAB₀]
  have hABu : (A₀ ∪ B₀).card = 2 * m - g := by
    have h := Finset.card_union_add_card_inter A₀ B₀
    rw [card_insertedSet_eq s ht₀, hB₀_c, hAB₀] at h
    omega
  have hU₀ : (Finset.univ \ (K₀ ∪ (A₀ ∪ B₀))).card = U - (n + 2 * m - g) := by
    have hg_le : g ≤ 2 * m :=
      (hAB₀ ▸ Finset.card_le_card Finset.inter_subset_right).trans (by omega)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨(disjoint_insertedSet_activeKeys s ht₀).symm, hB₀K₀.symm⟩),
      card_activeKeys_eq s _, hABu, ← Nat.add_sub_assoc hg_le]
  have hKB₀ : (Finset.univ \ (K₀ ∪ B₀)).card = U - (n + m) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hB₀K₀.symm, card_activeKeys_eq s _, hB₀_c]
  set F := Finset.univ.filter fun γ : Equiv.Perm (Fin U) × (Fin U → Fin V) =>
    (innerObs t₀ m ht₀ (actSeed γ.1 γ.2 s, B₀.map γ.1.toEmbedding),
      innerTgt t₀ m ht₀ (actSeed γ.1 γ.2 s, B₀.map γ.1.toEmbedding)) = ot
  have hmap {γ₁ γ₂ : Equiv.Perm (Fin U) × (Fin U → Fin V)} (h₁ : γ₁ ∈ F) (h₂ : γ₂ ∈ F) := by
    have htgt :=
      (Prod.mk.inj ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)).2
    simp only [innerTgt, actSeed_activeKeys, actSeed_deletedSet, actSeed_insertedSet,
      Prod.mk.injEq] at htgt
    exact htgt
  have hγ₀F : γ₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ₀⟩
  have hstab {S : Finset (Fin U)} {τ : Equiv.Perm (Fin U)}
      (h : S.map τ.toEmbedding = S.map γ₀.1.toEmbedding) (x : Fin U) :
      (τ.trans γ₀.1.symm) x ∈ S ↔ x ∈ S := by
    simp only [Equiv.trans_apply, ← Finset.mem_map_equiv, ← h]
    exact Finset.mem_map' τ.toEmbedding
  let mkEnc : ↥F →
      Equiv.Perm ↥(K₀ \ D₀) × Equiv.Perm ↥(B₀ \ A₀) ×
        Equiv.Perm ↥(Finset.univ \ (K₀ ∪ (A₀ ∪ B₀))) × (↥(Finset.univ \ (K₀ ∪ B₀)) → Fin V)
    | ⟨γ, hγ⟩ =>
      let hm := hmap hγ hγ₀F
      let ρ : Equiv.Perm (Fin U) := γ.1.trans γ₀.1.symm
      (Equiv.Perm.subtypePerm ρ fun _ => by
          simp only [ρ, K₀, D₀, Finset.mem_sdiff, hstab hm.1, hstab hm.2.1],
        Equiv.Perm.subtypePerm ρ fun _ => by
          simp only [ρ, A₀, Finset.mem_sdiff, hstab hm.2.2.2.1, hstab hm.2.2.1],
        Equiv.Perm.subtypePerm ρ fun _ => by
          simp only [ρ, K₀, A₀, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            hstab hm.1, hstab hm.2.2.1, hstab hm.2.2.2.1],
        fun u => γ.2 (γ₀.1 u.val))
  have hinj : Function.Injective mkEnc := fun ⟨γ₁, hf₁⟩ ⟨γ₂, hf₂⟩ heq => by
    simp only [mkEnc, Prod.mk.injEq] at heq
    obtain ⟨hkd, hba, hout, hδout⟩ := heq
    have h12 := hmap hf₁ hf₂
    have hobs_eq := (Prod.mk.inj ((Finset.mem_filter.mp hf₁).2.trans
      (Finset.mem_filter.mp hf₂).2.symm)).1
    have hτ : γ₁.1 = γ₂.1 := Equiv.ext fun x => by
      by_cases hxD : x ∈ D₀
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxD
        exact eq_on_emb_of_map_eq h12.2.1
          (by simpa only [innerObs, actSeed_segDeleted] using congrArg Prod.snd hobs_eq) r
      · by_cases hxA : x ∈ A₀
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxA
          exact eq_on_emb_of_map_eq h12.2.2.1
            (by simpa only [innerObs, actSeed_segInserted] using congrArg Prod.fst hobs_eq) r
        · refine γ₀.1.symm.injective ?_
          by_cases hxK : x ∈ K₀
          · exact congrArg Subtype.val
              (DFunLike.congr_fun hkd ⟨x, Finset.mem_sdiff.mpr ⟨hxK, hxD⟩⟩)
          · by_cases hxB : x ∈ B₀
            · exact congrArg Subtype.val
                (DFunLike.congr_fun hba ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxA⟩⟩)
            · exact congrArg Subtype.val (DFunLike.congr_fun hout ⟨x,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxK, hxA, hxB]⟩⟩)
    refine Subtype.ext (Prod.ext hτ (funext fun u => ?_))
    by_cases hu : u ∈ K₀.map γ₁.1.toEmbedding ∪ B₀.map γ₁.1.toEmbedding
    · have hkv := congrFun h12.2.2.2.2 u
      dsimp only [actSeed] at hkv
      rw [← h12.1, ← h12.2.2.2.1, ite_eq_left hu, ite_eq_left hu, hτ] at hkv
      exact add_left_cancel (Option.some.inj hkv)
    · have hu₀ : γ₀.1.symm u ∉ K₀ ∪ B₀ := by
        rw [(hmap hf₁ hγ₀F).1, (hmap hf₁ hγ₀F).2.2.2.1, ← Finset.map_union] at hu
        simpa [Finset.mem_map_equiv] using hu
      simpa only [Equiv.apply_symm_apply] using
        congrFun hδout ⟨γ₀.1.symm u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀⟩⟩
  refine (Fintype.card_coe F ▸ Fintype.card_le_of_injective mkEnc hinj).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, hKD₀, hBA₀, hU₀, hKB₀, mul_assoc]

open Classical in
/-- Orbit-averaging conditional-entropy lower bound for `innerTgt` given `innerObs` after
conditioning an equivariant fixed-intersection pool slice on any positive-probability event `W`. -/
theorem logb_prob_add_logb_innerPool_le_conditionalEntropy {U V n t₀ m g P : ℕ}
    (hU : 4 * n ≤ U) (hV : 1 ≤ V) (hm_n : 2 * m ≤ n) (hg : g < m / 2) {ht₀ : t₀ + m ≤ n}
    (ps : PoolSpec U V n t₀ m P ht₀)
    (hne : ∀ s, (((ps.pool s).powersetCard m).filter
      fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g).Nonempty)
    (W : HardKeyValSeed U V n × Finset (Fin U) → Bool)
    (hW0 : ((innerPoolDist (by omega) hV
      (fun s => ((ps.pool s).powersetCard m).filter
        fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g) hne).map W) true ≠ 0) :
    let μ := innerPoolDist (by omega) hV
      (fun s => ((ps.pool s).powersetCard m).filter
        fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g) hne
    let p := PMF.conditionalSnd (μ.map fun sb => (W sb, sb)) true
    Real.logb 2 (((μ.map W) true).toReal) + Real.logb 2
        ((U.choose n * n.choose m * (U - n).choose m *
          (U - n - m).choose (m - g) * V ^ (n + m) : ℕ) : ℝ) ≤
      PMF.conditionalEntropy (p.map fun sb => (innerObs t₀ m ht₀ sb, innerTgt t₀ m ht₀ sb)) := by
  dsimp only
  let _ : NeZero V := ⟨by omega⟩
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
  set F_g : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
    ((ps.pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g
  set μ := innerPoolDist (by omega) hV F_g hne
  set M_nat :=
    U.choose n * n.choose m * (U - n).choose m * (U - n - m).choose (m - g) * V ^ (n + m)
  set M_all := m.factorial * m.factorial * M_nat
  have hM_nat : 0 < M_nat :=
    mul_pos (mul_pos (mul_pos (mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
      (Nat.choose_pos (by omega))) (Nat.choose_pos (by omega))) (Nat.pow_pos hV)
  have hM_all : 0 < M_all :=
    mul_pos (mul_pos (Nat.factorial_pos m) (Nat.factorial_pos m)) hM_nat
  let act (γ : Equiv.Perm (Fin U) × (Fin U → Fin V)) :
      (HardKeyValSeed U V n × Finset (Fin U)) ≃ (HardKeyValSeed U V n × Finset (Fin U)) :=
    (actSeed γ.1 γ.2).prodCongr γ.1.finsetCongr
  have hFg_card (s : HardKeyValSeed U V n) :
      (F_g s).card = m.choose g * (P - m).choose (m - g) := by
    rw [card_inter_filter_powersetCard (ps.ins_sub s) (card_insertedSet_eq s ht₀), ps.card]
  have hμ_inv (γ : Equiv.Perm (Fin U) × (Fin U → Fin V))
      (sb : HardKeyValSeed U V n × Finset (Fin U)) (_ : () = ()) :
      (μ (act γ sb)).toReal = (μ sb).toReal := by
    rcases sb with ⟨s, B⟩
    have hmem : B.map γ.1.toEmbedding ∈ F_g (actSeed γ.1 γ.2 s) ↔ B ∈ F_g s := by
      simp only [F_g, ps.map_act, actSeed_insertedSet, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.card_map, ← Finset.map_inter, Finset.map_subset_map]
    simp only [μ, act, Equiv.prodCongr_apply, Prod.map_apply, Equiv.finsetCongr_apply,
      toReal_innerPoolDist_apply, PMF.uniformOfFintype_apply_toReal, hFg_card, hmem]
  have h1 := logb_prob_add_logb_le_conditionalEntropy_of_fiber_le μ W (fun _ => ())
    (fun sb => (innerObs t₀ m ht₀ sb, innerTgt t₀ m ht₀ sb)) (Nat.cast_pos.mpr hM_all) hW0
    fun () ot => PMF.toReal_map_pair_le_div_nat_of_orbit_bound μ (fun _ => ())
      (fun sb => (innerObs t₀ m ht₀ sb, innerTgt t₀ m ht₀ sb)) () ot act hM_all hμ_inv
      fun ⟨s, B₀⟩ hsupp ⟨γ₀, _, hγ₀⟩ => by
        simp only [true_and, Finset.filter_true, Finset.card_univ]
        obtain ⟨hB₀_pow, hAB₀⟩ := Finset.mem_filter.mp (mem_support_innerPoolDist_iff.mp hsupp)
        obtain ⟨hB₀_pool, hB₀_c⟩ := Finset.mem_powersetCard.mp hB₀_pow
        refine (Nat.mul_le_mul_right M_all (card_innerOrbit_filter_le ht₀ s hB₀_c
          ((ps.disj s).mono_left hB₀_pool) hAB₀ ot γ₀ hγ₀)).trans_eq ?_
        rw [inner_orbit_card_mul_eq hU hm_n hg, Fintype.card_prod, Fintype.card_perm,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  dsimp only at h1
  set p := PMF.conditionalSnd (μ.map fun sb => (W sb, sb)) true
  have hce : PMF.conditionalEntropy
        (p.map fun sb => ((), (innerObs t₀ m ht₀ sb, innerTgt t₀ m ht₀ sb))) =
      PMF.entropy (p.map fun sb => (innerObs t₀ m ht₀ sb, innerTgt t₀ m ht₀ sb)) := by
    simpa only [_root_.PMF.map_comp, Function.comp_def] using
      PMF.conditionalEntropy_map_const
        (p.map fun sb => (innerObs t₀ m ht₀ sb, innerTgt t₀ m ht₀ sb)) ()
  have hlog : Real.logb 2 (M_all : ℝ) =
      Real.logb 2 (Fintype.card (InnerObs m) : ℝ) + Real.logb 2 (M_nat : ℝ) := by
    rw [show (M_all : ℝ) = (Fintype.card (InnerObs m) : ℝ) * (M_nat : ℝ) by
        simp [M_all, Fintype.card_perm],
      Real.logb_mul (by positivity) (Nat.cast_pos.mpr hM_nat).ne']
  rw [hce, hlog] at h1
  rw [PMF.conditionalEntropy]
  linarith [PMF.entropy_le_log_card
    ((p.map fun sb => (innerObs t₀ m ht₀ sb, innerTgt t₀ m ht₀ sb)).map Prod.fst)]

end Cslib.DataStructure.Dictionary.CellProbe.InnerGame.Internal
