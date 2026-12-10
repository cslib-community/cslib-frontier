/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.ORAM.PathORAM.Core
public import CslibFrontier.Init

import CslibFrontier.Tactic.FinsetCard

/-!
# Post-Processing Coupling (Lemma 1) and Rooted-Subtree Characterization (Lemma 2)

Deterministic reduction from capacity-`Z` Path ORAM to bottom-up post-processing of infinite-bucket
ORAM (`pathORAM_eq_postProcess_infORAM`, corresponding to Lemma 1 of [StefanovEtAl2013] /
[StefanovEtAl2018], `arXiv:1202.5150v3` §5.1, pp. 11–12), together with the exact rooted-subtree
characterization of post-processed stash overflow (`postProcess_stash_gt_iff_exists_rootSubtree`,
corresponding to Lemma 2, `arXiv:1202.5150v3` §5.2, p. 12).

## Main definitions

* `Cslib.Crypto.Protocols.ORAM.PathORAM.postProcessPool`, `postProcess`: bottom-up greedy
  re-bucketing capping each node at `Z` and pushing overflow toward the root/stash.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.initPathORAMState`: capacity-`Z` initial state obtained by
  post-processing `initInfState`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.subtreeOverflow`, `overflow`: numeric bottom-up overflow
  counts matching `(postProcess Z st).stash.length`.

## Main results

* `Cslib.Crypto.Protocols.ORAM.PathORAM.postProcess_stash_gt_iff_exists_rootSubtree`: bottom-up
  overflow exceeds `R` iff some nonempty rooted subtree `T` has total load strictly exceeding
  `Z * T.card + R` (`arXiv:1202.5150v3` §5.2, Lemma 2, p. 12).
* `Cslib.Crypto.Protocols.ORAM.PathORAM.initPathORAMState_invariant`: `initPathORAMState`
  satisfies `PathORAMInvariant`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.pathORAM_eq_postProcess_infORAM`: step-by-step equality of
  accesses, outputs, position maps, bucket lengths, and stash length between `Z`-Path ORAM and
  post-processed infinite-bucket ORAM (`arXiv:1202.5150v3` §5.1, Lemma 1, pp. 11–12).

## Scope

In `arXiv:1202.5150v3` §3.4 (p. 6) and §5 (p. 10), the server tree and client stash start empty and
blocks are inserted lazily on first access. Here `initPathORAMState Z pm₀ mem₀` instead initializes
the capacity-`Z` state by post-processing the pre-populated `initInfState pm₀ mem₀` (which places
all `N` blocks at their mapped leaves, so `initPathORAMState` may start with a nonempty stash when
leaf collisions exceed capacity), and Lemma 1 (`pathORAM_eq_postProcess_infORAM`) couples the two
protocols from these pre-populated initial states.

## References

* [StefanovEtAl2013] Emil Stefanov, Marten van Dijk, Elaine Shi, Christopher W. Fletcher,
  Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely Simple Oblivious RAM
  Protocol*, ACM CCS 2013, pp. 299–310.
* [StefanovEtAl2018] Emil Stefanov, Marten van Dijk, Elaine Shi, T.-H. Hubert Chan,
  Christopher W. Fletcher, Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely
  Simple Oblivious RAM Protocol*, J. ACM 65(4), Art. 18, 2018 (`arXiv:1202.5150v3` §§5.1–5.2).
-/

public section

namespace Cslib.Crypto.Protocols.ORAM.PathORAM

open scoped BigOperators

/-! ### Bottom-Up Post-Processing and Overflow Counts -/

/-- Bottom-up overflow pool at node `v` when capping every descendant bucket at `Z`. -/
@[expose] def postProcessPool {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Block N Val)) (v : PathNode L) : List (Block N Val) :=
  if h : v.level.val < L then
    tree v ++ (postProcessPool Z tree (leftChild v h)).drop Z ++
      (postProcessPool Z tree (rightChild v h)).drop Z
  else
    tree v
termination_by L - v.level.val
decreasing_by
  all_goals
    simp only [leftChild, rightChild]
    omega

private lemma postProcessPool_of_lt {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Block N Val)) {v : PathNode L} (h : v.level.val < L) :
    postProcessPool Z tree v = tree v ++ (postProcessPool Z tree (leftChild v h)).drop Z ++
      (postProcessPool Z tree (rightChild v h)).drop Z := by
  rw [postProcessPool]
  simp only [h, ↓reduceDIte]

private lemma postProcessPool_of_eq {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Block N Val)) {v : PathNode L} (h : v.level.val = L) :
    postProcessPool Z tree v = tree v := by
  have hlt : ¬ v.level.val < L := by omega
  rw [postProcessPool]
  simp only [hlt, ↓reduceDIte]

/-- Bottom-up deterministic post-processing capping each bucket at `Z` and pushing excess up. -/
@[expose] def postProcess {L N : ℕ} {Val : Type*} (Z : ℕ)
    (st : PathORAMState L N Val) : PathORAMState L N Val where
  posMap := st.posMap
  tree := fun v => (postProcessPool Z st.tree v).take Z
  stash := st.stash ++ (postProcessPool Z st.tree (rootNode L)).drop Z

/-- Initial capacity-`Z` Path ORAM state obtained by post-processing `initInfState`. -/
@[expose] def initPathORAMState {L N : ℕ} {Val : Type*} (Z : ℕ)
    (posMap₀ : Fin N → Fin (2 ^ L)) (mem₀ : Fin N → Val) : PathORAMState L N Val :=
  postProcess Z (initInfState posMap₀ mem₀)

/-- Overflow count exiting node `v` toward its parent for bucket-count assignment `c`. -/
@[expose] def subtreeOverflow {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) (v : PathNode L) : ℕ :=
  if h : v.level.val < L then
    (c v + subtreeOverflow Z c (leftChild v h) + subtreeOverflow Z c (rightChild v h)) - Z
  else
    c v - Z
termination_by L - v.level.val
decreasing_by
  all_goals
    simp only [leftChild, rightChild]
    omega

/-- Unfolding equation for `subtreeOverflow` at an internal node. -/
theorem subtreeOverflow_of_lt {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) {v : PathNode L}
    (h : v.level.val < L) :
    subtreeOverflow Z c v =
      (c v + subtreeOverflow Z c (leftChild v h) + subtreeOverflow Z c (rightChild v h)) - Z := by
  rw [subtreeOverflow]
  simp only [h, ↓reduceDIte]

/-- Unfolding equation for `subtreeOverflow` at a leaf node. -/
theorem subtreeOverflow_of_eq {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) {v : PathNode L}
    (h : v.level.val = L) :
    subtreeOverflow Z c v = c v - Z := by
  have hlt : ¬ v.level.val < L := by omega
  rw [subtreeOverflow]
  simp only [hlt, ↓reduceDIte]

/-- Total stash overflow count produced by bottom-up post-processing on `c`. -/
@[expose] def overflow {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) : ℕ :=
  subtreeOverflow Z c (rootNode L)

private lemma postProcessPool_drop_length {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Block N Val)) (v : PathNode L) :
    ((postProcessPool Z tree v).drop Z).length =
      subtreeOverflow Z (fun u => (tree u).length) v := by
  induction v using PathNode.ind with
  | leaf v hvL =>
    rw [postProcessPool_of_eq Z tree hvL, subtreeOverflow_of_eq Z _ hvL, List.length_drop]
  | node v hvL ihL ihR =>
    rw [postProcessPool_of_lt Z tree hvL, subtreeOverflow_of_lt Z _ hvL,
      List.length_drop, List.length_append, List.length_append, ihL, ihR]

/-- When the input state has an empty stash, the post-processed stash length equals `overflow`. -/
theorem postProcess_stash_length_eq_overflow {L N : ℕ} {Val : Type*} (Z : ℕ)
    (st : PathORAMState L N Val) (hstash : st.stash = []) :
    (postProcess Z st).stash.length = overflow Z (fun v => (st.tree v).length) := by
  simp only [postProcess, hstash, List.nil_append, overflow]
  exact postProcessPool_drop_length Z _ _

/-! ### Rooted-Subtree Characterization of Overflow (Lemma 2) -/

private lemma subtreeClosed_insert {L : ℕ} {v : PathNode L} (hvL : v.level.val < L)
    {SL SR : Finset (PathNode L)} (hSL : SubtreeClosed (leftChild v hvL) SL)
    (hSR : SubtreeClosed (rightChild v hvL) SR) :
    Disjoint SL SR ∧ v ∉ SL ∪ SR ∧ SubtreeClosed v (insert v (SL ∪ SR)) := by
  have hdisj : Disjoint SL SR := Finset.disjoint_left.mpr fun u huL huR =>
    isAncestor_leftChild_disjoint_rightChild v hvL u
      ⟨hSL.isAncestor_root u huL, hSR.isAncestor_root u huR⟩
  have hni : v ∉ SL ∪ SR := fun hm =>
    (Finset.mem_union.mp hm).elim
      (fun h => by
        have ha := hSL.isAncestor_root v h
        rw [isAncestor, decide_eq_true_eq] at ha
        simp only [leftChild] at ha
        omega)
      (fun h => by
        have ha := hSR.isAncestor_root v h
        rw [isAncestor, decide_eq_true_eq] at ha
        simp only [rightChild] at ha
        omega)
  refine ⟨hdisj, hni, ⟨fun u hu => ?_, fun u hu hne => ?_⟩⟩
  · rcases Finset.mem_insert.mp hu with rfl | huLR
    · exact isAncestor_refl _
    · rcases Finset.mem_union.mp huLR with huL | huR
      · exact isAncestor_trans (isAncestor_leftChild v hvL) (hSL.isAncestor_root u huL)
      · exact isAncestor_trans (isAncestor_rightChild v hvL) (hSR.isAncestor_root u huR)
  · rcases Finset.mem_insert.mp hu with rfl | huLR
    · exact absurd rfl hne
    · rcases Finset.mem_union.mp huLR with huL | huR
      · by_cases he : u = leftChild v hvL
        · subst he
          rw [parentNode_leftChild]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hSL.closed_parent u huL he))
      · by_cases he : u = rightChild v hvL
        · subst he
          rw [parentNode_rightChild]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hSR.closed_parent u huR he))

private lemma subtreeOverflow_ge_sub {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) (v : PathNode L) :
    ∀ S : Finset (PathNode L), SubtreeClosed v S →
      (∑ u ∈ S, c u) ≤ Z * S.card + subtreeOverflow Z c v := by
  induction v using PathNode.ind with
  | leaf v hvL =>
    intro S hScl
    by_cases hSne : S.Nonempty
    · have hvS : v ∈ S := hScl.mem_root hSne
      have hS_eq : S = {v} := Finset.ext fun u =>
        ⟨fun hu => by simpa using isAncestor_leaf_eq hvL (hScl.isAncestor_root u hu),
         fun h => by
           simp only [Finset.mem_singleton] at h
           exact h ▸ hvS⟩
      subst hS_eq
      rw [subtreeOverflow_of_eq Z c hvL]
      simp only [Finset.sum_singleton, Finset.card_singleton, mul_one]
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hSne]
  | node v hvL ihL ihR =>
    intro S hScl
    by_cases hSne : S.Nonempty
    · have hvS : v ∈ S := hScl.mem_root hSne
      set SL := S.filter (isAncestor (leftChild v hvL) · = true)
      set SR := S.filter (isAncestor (rightChild v hvL) · = true)
      have hcl_ch : ∀ (ch : PathNode L), ch.level.val = v.level.val + 1 →
          SubtreeClosed ch (S.filter (isAncestor ch · = true)) := fun ch hch =>
        ⟨fun _ hu => (Finset.mem_filter.mp hu).2, fun u hu hune => by
          simp only [Finset.mem_filter] at hu ⊢
          refine ⟨hScl.closed_parent u hu.1 fun heq => ?_, isAncestor_parent_of_ne hu.2 hune⟩
          subst heq
          have ha := hu.2
          rw [isAncestor, decide_eq_true_eq] at ha
          omega⟩
      have hL := ihL SL (hcl_ch _ rfl)
      have hR := ihR SR (hcl_ch _ rfl)
      obtain ⟨hdisj, hv_notin, _⟩ := subtreeClosed_insert hvL (hcl_ch _ rfl) (hcl_ch _ rfl)
      change Disjoint SL SR at hdisj
      change v ∉ SL ∪ SR at hv_notin
      have hSunion : S = insert v (SL ∪ SR) := Finset.ext fun u => by
        simp only [Finset.mem_insert, Finset.mem_union, SL, SR, Finset.mem_filter]
        exact ⟨fun hu => if heq : u = v then Or.inl heq else Or.inr
          (((isAncestor_sub_cases hvL).mp ⟨hScl.isAncestor_root u hu, heq⟩).elim
            (fun h => Or.inl ⟨hu, h⟩) (fun h => Or.inr ⟨hu, h⟩)),
          by rintro (rfl | ⟨hu, _⟩ | ⟨hu, _⟩) <;> assumption⟩
      have hcard : S.card = 1 + SL.card + SR.card := by
        rw [hSunion]
        finset_card [SL, SR, {v}]
      rw [subtreeOverflow_of_lt Z c hvL, hcard, hSunion, Finset.sum_insert hv_notin,
        Finset.sum_union hdisj, Nat.mul_add, Nat.mul_add, mul_one]
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hSne]

private lemma exists_subtree_ge_subtreeOverflow {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ)
    (v : PathNode L) :
    ∃ S : Finset (PathNode L), (0 < subtreeOverflow Z c v → S.Nonempty) ∧ SubtreeClosed v S ∧
      Z * S.card + subtreeOverflow Z c v ≤ ∑ u ∈ S, c u := by
  induction v using PathNode.ind with
  | leaf v hvL =>
    rw [subtreeOverflow_of_eq Z c hvL]
    by_cases hpos : c v ≤ Z
    · refine ⟨∅, fun h => by omega, ⟨fun _ h => by simp at h, fun _ h _ => by simp at h⟩, ?_⟩
      simp only [Finset.card_empty, mul_zero, zero_add, Finset.sum_empty]
      omega
    · refine ⟨{v}, fun _ => Finset.singleton_nonempty v,
        ⟨fun u hu => by
          rw [Finset.mem_singleton.mp hu]
          exact isAncestor_refl v,
         fun u hu hne => absurd (Finset.mem_singleton.mp hu) hne⟩, ?_⟩
      simp only [Finset.card_singleton, mul_one, Finset.sum_singleton]
      omega
  | node v hvL ihL ihR =>
    rw [subtreeOverflow_of_lt Z c hvL]
    obtain ⟨SL, _, hSLcl, hSLsum⟩ := ihL
    obtain ⟨SR, _, hSRcl, hSRsum⟩ := ihR
    by_cases hpos : c v + subtreeOverflow Z c (leftChild v hvL) +
        subtreeOverflow Z c (rightChild v hvL) ≤ Z
    · refine ⟨∅, fun h => by omega, ⟨fun _ h => by simp at h, fun _ h _ => by simp at h⟩, ?_⟩
      simp only [Finset.card_empty, mul_zero, zero_add, Finset.sum_empty]
      omega
    · obtain ⟨hdisj, hv_notin, hcl⟩ := subtreeClosed_insert hvL hSLcl hSRcl
      refine ⟨insert v (SL ∪ SR), fun _ => Finset.insert_nonempty _ _, hcl, ?_⟩
      have hcard : (insert v (SL ∪ SR)).card = 1 + SL.card + SR.card := by
        finset_card [SL, SR, {v}]
      rw [hcard, Finset.sum_insert hv_notin, Finset.sum_union hdisj,
        Nat.mul_add, Nat.mul_add, mul_one]
      omega

/-- **Rooted-subtree overflow characterization** (`arXiv:1202.5150v3` §5.2, Lemma 2, p. 12):
bottom-up post-processing overflows capacity `Z` by more than `R` iff some nonempty rooted
subtree `T` has total block load strictly greater than `Z * T.card + R`. -/
theorem postProcess_stash_gt_iff_exists_rootSubtree {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) (R : ℕ) :
    overflow Z c > R ↔ ∃ T : RootSubtree L, (∑ v ∈ T.nodes, c v) > Z * T.card + R := by
  rw [overflow]
  constructor
  · intro hgt
    obtain ⟨S, hSne, hcl, hsum⟩ := exists_subtree_ge_subtreeOverflow Z c (rootNode L)
    refine ⟨⟨S, hSne (by omega), fun v hv => ?_⟩, ?_⟩
    · by_cases hvrt : v = rootNode L
      · subst hvrt
        rwa [show parentNode (rootNode L) = rootNode L by simp [parentNode, rootNode]]
      · exact hcl.closed_parent v hv hvrt
    · dsimp only [RootSubtree.card]
      omega
  · rintro ⟨T, hsum⟩
    have hle := subtreeOverflow_ge_sub Z c (rootNode L) T.nodes T.subtreeClosed
    dsimp only [RootSubtree.card] at hsum
    omega

/-! ### Post-Processing Coupling with Infinite-Bucket ORAM (Lemma 1) -/

private structure CoupledStates {L N : ℕ} {Val : Type*} (Z : ℕ) (mem : Fin N → Val)
    (zSt infSt : PathORAMState L N Val) : Prop where
  zInv : ORAMInvariant (some Z) mem zSt
  infInv : ORAMInvariant none mem infSt
  infStash : infSt.stash = []
  posMap_eq : zSt.posMap = infSt.posMap
  anc : ∀ a uInf uZ, inBucket infSt a uInf → inBucket zSt a uZ → isAncestor uZ uInf = true
  full : ∀ a uInf v, inBucket infSt a uInf → isAncestor v uInf = true →
    (inStash zSt a ∨ ∃ uZ, inBucket zSt a uZ ∧ uZ ≠ v ∧ isAncestor uZ v = true) →
    (zSt.tree v).length = Z

private lemma sum_isAncestor_leaf {L : ℕ} {v : PathNode L} (hvL : v.level.val = L)
    (f : PathNode L → ℕ) : (∑ u : PathNode L, if isAncestor v u then f u else 0) = f v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    show (if isAncestor v v = true then f v else 0) = f v by simp [isAncestor_refl]]
  have h0 : (∑ u ∈ Finset.univ.erase v, if isAncestor v u then f u else 0) = 0 :=
    Finset.sum_eq_zero fun u hu => ite_eq_right_iff.mpr fun hc =>
      absurd (isAncestor_leaf_eq hvL hc) (Finset.mem_erase.mp hu).1
  omega

private lemma sum_isAncestor_split {L : ℕ} (v : PathNode L) (h : v.level.val < L)
    (f : PathNode L → ℕ) :
    (∑ u : PathNode L, if isAncestor v u then f u else 0) = f v +
      (∑ u : PathNode L, if isAncestor (leftChild v h) u then f u else 0) +
      (∑ u : PathNode L, if isAncestor (rightChild v h) u then f u else 0) := by
  have h0 : ∀ c : PathNode L, c.level.val = v.level.val + 1 → isAncestor c v = false :=
    fun c hc => Bool.eq_false_iff.mpr fun ha => by
      rw [isAncestor, decide_eq_true_eq] at ha
      omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_assoc]
  have hvv : (if isAncestor v v = true then f v else 0) = f v := by simp [isAncestor_refl]
  rw [hvv]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  simp only [h0 (leftChild v h) rfl, h0 (rightChild v h) rfl, Bool.false_eq_true, ↓reduceIte,
    add_zero, zero_add]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hne := (Finset.mem_erase.mp hu).1
  by_cases hL : isAncestor (leftChild v h) u = true
  · have hR := Bool.eq_false_iff.mpr fun hc =>
      isAncestor_leftChild_disjoint_rightChild v h u ⟨hL, hc⟩
    simp [isAncestor_trans (isAncestor_leftChild v h) hL, hL, hR]
  · have hLf := Bool.eq_false_iff.mpr hL
    by_cases hR : isAncestor (rightChild v h) u = true
    · simp [isAncestor_trans (isAncestor_rightChild v h) hR, hLf, hR]
    · have hvf := Bool.eq_false_iff.mpr fun hc => by
        rcases (isAncestor_sub_cases h).mp ⟨hc, hne⟩ with h1 | h2 <;> simp_all
      simp [hvf, hLf, Bool.eq_false_iff.mpr hR]

private lemma postProcessPool_mem_subtree {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Block N Val)) (v : PathNode L) :
    ∀ b ∈ postProcessPool Z tree v, ∃ u, isAncestor v u = true ∧ b ∈ tree u := by
  induction v using PathNode.ind with
  | leaf v hvL =>
    intro b hb
    rw [postProcessPool_of_eq Z tree hvL] at hb
    exact ⟨v, isAncestor_refl v, hb⟩
  | node v hvL ihL ihR =>
    intro b hb
    rw [postProcessPool_of_lt Z tree hvL] at hb
    rcases List.mem_append.mp hb with hb' | hbR
    · rcases List.mem_append.mp hb' with hbv | hbL
      · exact ⟨v, isAncestor_refl v, hbv⟩
      · obtain ⟨u, hu, hbu⟩ := ihL b (List.mem_of_mem_drop hbL)
        exact ⟨u, isAncestor_trans (isAncestor_leftChild v hvL) hu, hbu⟩
    · obtain ⟨u, hu, hbu⟩ := ihR b (List.mem_of_mem_drop hbR)
      exact ⟨u, isAncestor_trans (isAncestor_rightChild v hvL) hu, hbu⟩

private lemma postProcessPool_descendant_placed {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Block N Val)) (v : PathNode L) :
    ∀ u b, isAncestor v u = true → b ∈ tree u →
      (∃ w, isAncestor v w = true ∧ isAncestor w u = true ∧ w ≠ v ∧
        b ∈ (postProcessPool Z tree w).take Z) ∨ b ∈ postProcessPool Z tree v := by
  induction v using PathNode.ind with
  | leaf v hvL =>
    intro u b hvu hbu
    rw [postProcessPool_of_eq Z tree hvL]
    exact Or.inr (by rwa [isAncestor_leaf_eq hvL hvu] at hbu)
  | node v hvL ihL ihR =>
    intro u b hvu hbu
    rw [postProcessPool_of_lt Z tree hvL]
    have hch : ∀ {ch : PathNode L}, isAncestor v ch = true → ch.level.val = v.level.val + 1 →
        isAncestor ch u = true →
        ((∃ w, isAncestor ch w = true ∧ isAncestor w u = true ∧ w ≠ ch ∧
          b ∈ (postProcessPool Z tree w).take Z) ∨ b ∈ postProcessPool Z tree ch) →
        (∃ w, isAncestor v w = true ∧ isAncestor w u = true ∧ w ≠ v ∧
          b ∈ (postProcessPool Z tree w).take Z) ∨ b ∈ (postProcessPool Z tree ch).drop Z := by
      intro ch hvc hlev hcu hres
      have hne : ch ≠ v := fun hc => by
        subst hc
        omega
      rcases hres with ⟨w, hcw, hwu, _, hbw⟩ | hbch
      · exact Or.inl ⟨w, isAncestor_trans hvc hcw, hwu,
          fun hew => by
            subst hew
            exact hne (isAncestor_antisymm hvc hcw).symm,
          hbw⟩
      · by_cases hm : b ∈ (postProcessPool Z tree ch).take Z
        · exact Or.inl ⟨ch, hvc, hcu, hne, hm⟩
        · have htd := List.take_append_drop Z (postProcessPool Z tree ch)
          rw [← htd] at hbch
          exact Or.inr ((List.mem_append.mp hbch).resolve_left hm)
    by_cases heq : u = v
    · subst heq
      exact Or.inr (List.mem_append_left _ (List.mem_append_left _ hbu))
    · rcases (isAncestor_sub_cases hvL).mp ⟨hvu, heq⟩ with hLu | hRu
      · exact (hch (isAncestor_leftChild v hvL) rfl hLu (ihL u b hLu hbu)).imp_right
          (List.mem_append_left _ ∘ List.mem_append_right _)
      · exact (hch (isAncestor_rightChild v hvL) rfl hRu (ihR u b hRu hbu)).imp_right
          (List.mem_append_right _)

private lemma postProcessPool_countP_sum {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Block N Val)) (v : PathNode L) (q : Block N Val → Bool) :
    ((postProcessPool Z tree v).drop Z).countP q +
      ∑ u : PathNode L, (if isAncestor v u then
        ((postProcessPool Z tree u).take Z).countP q else 0) =
    ∑ u : PathNode L, if isAncestor v u then (tree u).countP q else 0 := by
  induction v using PathNode.ind with
  | leaf v hvL =>
    rw [sum_isAncestor_leaf hvL, sum_isAncestor_leaf hvL, postProcessPool_of_eq Z tree hvL,
      add_comm, ← List.countP_append, List.take_append_drop]
  | node v hvL ihL ihR =>
    rw [sum_isAncestor_split v hvL (fun u => ((postProcessPool Z tree u).take Z).countP q),
      sum_isAncestor_split v hvL (fun u => (tree u).countP q)]
    have hcnt : ((postProcessPool Z tree v).take Z).countP q +
        ((postProcessPool Z tree v).drop Z).countP q = (postProcessPool Z tree v).countP q := by
      rw [← List.countP_append, List.take_append_drop]
    have hpl : (postProcessPool Z tree v).countP q = (tree v).countP q +
        ((postProcessPool Z tree (leftChild v hvL)).drop Z).countP q +
        ((postProcessPool Z tree (rightChild v hvL)).drop Z).countP q := by
      rw [postProcessPool_of_lt Z tree hvL]
      simp [List.countP_append, add_assoc]
    omega

private lemma postProcess_coupled {L N : ℕ} {Val : Type*} (Z : ℕ) {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant none mem st) (hstash : st.stash = []) :
    CoupledStates Z mem (postProcess Z st) st := by
  have hzInv : ORAMInvariant (some Z) mem (postProcess Z st) := by
    refine ⟨fun _ hZ v => ?_, fun a => ?_, fun b hb => ?_, fun v b hb => ?_⟩
    · cases hZ
      exact List.length_take_le _ _
    · have h4 := postProcessPool_countP_sum Z st.tree (rootNode L) (fun b => b.addr == a)
      simp only [isAncestor_rootNode, ↓reduceIte] at h4
      have h1 := hinv.count_eq_one a
      rw [hstash, List.countP_nil, zero_add] at h1
      dsimp only [postProcess]
      rw [hstash, List.nil_append]
      omega
    · dsimp only [postProcess] at hb
      rw [hstash, List.nil_append] at hb
      obtain ⟨u, _, hbu⟩ := postProcessPool_mem_subtree Z st.tree (rootNode L) b
        (List.mem_of_mem_drop hb)
      exact (hinv.tree_mem u b hbu).2
    · obtain ⟨u, hvu, hbu⟩ := postProcessPool_mem_subtree Z st.tree v b
        (List.mem_of_mem_take hb)
      have htr := hinv.tree_mem u b hbu
      exact ⟨onPath_of_isAncestor hvu htr.1, htr.2⟩
  refine ⟨hzInv, hinv, hstash, rfl, ?_, ?_⟩
  · rintro a uInf uZ ⟨bI, hbI, rfl⟩ ⟨bZ, hbZ, hbZa⟩
    obtain ⟨u', huZ, hbu'⟩ := postProcessPool_mem_subtree Z st.tree uZ bZ
      (List.mem_of_mem_take hbZ)
    rwa [← oramInv_bucket_eq hinv ⟨bZ, hbu', hbZa⟩ ⟨bI, hbI, rfl⟩]
  · rintro a uInf v ⟨b, hb, rfl⟩ hvu hby
    rcases postProcessPool_descendant_placed Z st.tree v uInf b hvu hb with
      ⟨w, hvw, _, hne, hbw⟩ | hbv
    · have hwb : inBucket (postProcess Z st) b.addr w := ⟨b, hbw, rfl⟩
      rcases hby with hst | ⟨uZ, huZ, _, huv⟩
      · exact False.elim (oramInv_not_stash_and_bucket hzInv hst hwb)
      · have heq := oramInv_bucket_eq hzInv huZ hwb
        subst heq
        exact False.elim (hne (isAncestor_antisymm huv hvw))
    · have hnt : b ∉ (postProcessPool Z st.tree v).take Z := fun hmem => by
        have hvb : inBucket (postProcess Z st) b.addr v := ⟨b, hmem, rfl⟩
        rcases hby with hst | ⟨uZ, huZ, hne', _⟩
        · exact oramInv_not_stash_and_bucket hzInv hst hvb
        · exact hne' (oramInv_bucket_eq hzInv huZ hvb)
      have htd := List.take_append_drop Z (postProcessPool Z st.tree v)
      rw [← htd] at hbv
      have hdp := (List.mem_append.mp hbv).resolve_left hnt
      by_contra hlt
      dsimp only [postProcess] at hlt
      rw [List.length_take] at hlt
      rw [List.drop_eq_nil_of_le (by omega)] at hdp
      simp at hdp

/-- `initPathORAMState Z pm₀ mem₀` satisfies the capacity-`Z` Path ORAM invariant. -/
theorem initPathORAMState_invariant {L N : ℕ} {Val : Type*} (Z : ℕ)
    (pm₀ : Fin N → Fin (2 ^ L)) (mem₀ : Fin N → Val) :
    PathORAMInvariant Z mem₀ (initPathORAMState Z pm₀ mem₀) :=
  (postProcess_coupled Z (initInfState_invariant pm₀ mem₀) rfl).zInv

private lemma oramStep_coupled_anc {L N Z : ℕ} {Val : Type*} [Inhabited Val]
    {mem : Fin N → Val} {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt)
    (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L)) :
    let zSt' := (oramStep (some Z) zSt op newLeaf).state
    let infSt' := (oramStep none infSt op newLeaf).state
    ∀ a uI' uZ', inBucket infSt' a uI' → inBucket zSt' a uZ' → isAncestor uZ' uI' = true := by
  obtain ⟨_, hzInv', _⟩ := oramStep_invariant_preserved hc.zInv op newLeaf
  obtain ⟨_, hiInv', _⟩ := oramStep_invariant_preserved hc.infInv op newLeaf
  set oldLeaf := infSt.posMap op.addr
  set pm' := Function.update infSt.posMap op.addr newLeaf
  set zSt' := (oramStep (some Z) zSt op newLeaf).state
  set infSt' := (oramStep none infSt op newLeaf).state
  have hpos' : zSt'.posMap = infSt'.posMap := by
    simp only [zSt', infSt', oramStep, hc.posMap_eq]
  have houtZ : ∀ v, onPath oldLeaf v = false → zSt'.tree v = zSt.tree v := fun v hv =>
    oramStep_out (some Z) zSt op newLeaf (by rwa [hc.posMap_eq])
  have houtI : ∀ v, onPath oldLeaf v = false → infSt'.tree v = infSt.tree v := fun v hv =>
    oramStep_out none infSt op newLeaf hv
  dsimp only
  rintro a uI' uZ' ⟨bI, hbI, rfl⟩ ⟨bZ, hbZ, hbZa⟩
  by_cases huZ : onPath oldLeaf uZ' = true
  · by_cases huI : onPath oldLeaf uI' = true
    · dsimp only [infSt', oramStep] at hbI
      rw [eq_pathNode_of_onPath huI] at hbI
      have htr : onPath (pm' bI.addr) (pathNode oldLeaf uZ'.level) = true := by
        have h := (hzInv'.tree_mem uZ' bZ hbZ).1
        rw [hbZa, hpos'] at h
        rwa [← eq_pathNode_of_onPath huZ]
      have hle := (evictPath_spec (Val := Val) none oldLeaf pm' _ _ fun _ => by
        simp only [oldLeaf, onPath_pathNode, ↓reduceIte]).deepest_none
        rfl bI uI'.level (List.mem_finRange _) hbI uZ'.level (List.mem_finRange _) htr
      exact isAncestor_total_of_ancestor (by rwa [isAncestor_leafNode_iff])
        (by rwa [isAncestor_leafNode_iff]) hle
    · have huIf := Bool.eq_false_iff.mpr huI
      rw [houtI uI' huIf] at hbI
      have htrZ := (hzInv'.tree_mem uZ' bZ hbZ).1
      have htrI := (hiInv'.tree_mem uI' bI (by rwa [houtI uI' huIf])).1
      rw [hbZa, hpos'] at htrZ
      refine isAncestor_of_onPath_of_le htrZ htrI ?_
      by_contra hgt
      exact huI (onPath_of_isAncestor (isAncestor_of_onPath_of_le htrI htrZ (by omega)) huZ)
  · rw [houtZ uZ' (Bool.eq_false_iff.mpr huZ)] at hbZ
    have huIf : onPath oldLeaf uI' = false := Bool.eq_false_iff.mpr fun huI => by
      obtain ⟨_, hqs, _⟩ | ⟨u0, hu0, hu0b⟩ :=
        oramStep_src none infSt op newLeaf (Or.inr ⟨uI', huI, hbI⟩)
      · rw [hc.infStash] at hqs
        cases hqs
      · exact huZ (onPath_of_isAncestor (hc.anc _ u0 uZ' hu0b ⟨bZ, hbZ, hbZa⟩) hu0)
    rw [houtI uI' huIf] at hbI
    exact hc.anc _ uI' uZ' ⟨bI, hbI, rfl⟩ ⟨bZ, hbZ, hbZa⟩

private lemma oramStep_coupled_full {L N Z : ℕ} {Val : Type*} [Inhabited Val]
    {mem : Fin N → Val} {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt)
    (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L)) :
    let zSt' := (oramStep (some Z) zSt op newLeaf).state
    let infSt' := (oramStep none infSt op newLeaf).state
    ∀ a uI' v, inBucket infSt' a uI' → isAncestor v uI' = true →
      (inStash zSt' a ∨ ∃ uZ', inBucket zSt' a uZ' ∧ uZ' ≠ v ∧ isAncestor uZ' v = true) →
      (zSt'.tree v).length = Z := by
  obtain ⟨_, hiInv', _⟩ := oramStep_invariant_preserved hc.infInv op newLeaf
  set oldLeaf := infSt.posMap op.addr
  set pm' := Function.update infSt.posMap op.addr newLeaf
  set zSt' := (oramStep (some Z) zSt op newLeaf).state
  set infSt' := (oramStep none infSt op newLeaf).state
  have houtZ : ∀ v, onPath oldLeaf v = false → zSt'.tree v = zSt.tree v := fun v hv =>
    oramStep_out (some Z) zSt op newLeaf (by rwa [hc.posMap_eq])
  have houtI : ∀ v, onPath oldLeaf v = false → infSt'.tree v = infSt.tree v := fun v hv =>
    oramStep_out none infSt op newLeaf hv
  dsimp only
  rintro a uI' v ⟨bI, hbI, rfl⟩ hvu hby
  by_cases hv : onPath oldLeaf v = true
  · have hvpos : ∀ q : Block N Val, q.addr = bI.addr →
        onPath (pm' q.addr) (pathNode oldLeaf v.level) = true := fun q hq => by
      rw [hq, ← eq_pathNode_of_onPath hv]
      exact onPath_of_isAncestor hvu (hiInv'.tree_mem uI' bI hbI).1
    dsimp only [zSt', oramStep]
    rw [hc.posMap_eq, eq_pathNode_of_onPath hv]
    have hby' := fun pool => (evictPath_spec (some Z) oldLeaf pm' pool
      (fun u => if onPath oldLeaf u then [] else zSt.tree u)
      fun _ => by simp only [onPath_pathNode, ↓reduceIte]).bypass_full Z rfl
    rcases hby with ⟨bZ, hbZ, hbZa⟩ | ⟨uZ', ⟨bZ, hbZ, hbZa⟩, hne, huv⟩
    · exact hby' _ bZ v.level (List.mem_finRange _) (hvpos bZ hbZa) (Or.inl (by
        dsimp only [zSt', oramStep] at hbZ
        rwa [hc.posMap_eq] at hbZ))
    · have huv' := huv
      rw [isAncestor, decide_eq_true_eq] at huv'
      exact hby' _ bZ v.level (List.mem_finRange _) (hvpos bZ hbZa) (Or.inr
        ⟨uZ'.level, List.mem_finRange _,
          lt_of_le_of_ne huv'.1 fun he => hne (isAncestor_eq_of_level_eq huv he), by
            dsimp only [zSt', oramStep] at hbZ
            rwa [hc.posMap_eq, eq_pathNode_of_onPath (onPath_of_isAncestor huv hv)] at hbZ⟩)
  · have huIf := Bool.eq_false_iff.mpr fun h => hv (onPath_of_isAncestor hvu h)
    rw [houtI uI' huIf] at hbI
    rw [houtZ v (Bool.eq_false_iff.mpr hv)]
    have hdone : ∀ {bZ : Block N Val}, bZ.addr = bI.addr →
        (bZ ∈ zSt'.stash ∨ ∃ u0, onPath (zSt.posMap op.addr) u0 = true ∧ bZ ∈ zSt'.tree u0) →
        (zSt.tree v).length = Z := fun {bZ} hbZa hsrc => by
      have hb := oramStep_src (some Z) zSt op newLeaf hsrc
      rw [hbZa] at hb
      rcases hb with h | ⟨u0, hu0, hb0⟩
      · exact hc.full _ uI' v ⟨bI, hbI, rfl⟩ hvu (Or.inl h)
      · rw [hc.posMap_eq] at hu0
        have hu0I := hc.anc _ uI' u0 ⟨bI, hbI, rfl⟩ hb0
        have hlt : u0.level.val < v.level.val := by
          by_contra hge
          exact hv (onPath_of_isAncestor (isAncestor_total_of_ancestor hvu hu0I (by omega)) hu0)
        exact hc.full _ uI' v ⟨bI, hbI, rfl⟩ hvu (Or.inr ⟨u0, hb0,
          fun heq => by
            subst heq
            omega,
          isAncestor_total_of_ancestor hu0I hvu (Nat.le_of_lt hlt)⟩)
    rcases hby with ⟨bZ, hbZ, hbZa⟩ | ⟨uZ', ⟨bZ, hbZ, hbZa⟩, hne, huv⟩
    · exact hdone hbZa (Or.inl hbZ)
    · by_cases huZ : onPath oldLeaf uZ' = true
      · exact hdone hbZa (Or.inr ⟨uZ', by rwa [hc.posMap_eq], hbZ⟩)
      · rw [houtZ uZ' (Bool.eq_false_iff.mpr huZ)] at hbZ
        exact hc.full _ uI' v ⟨bI, hbI, rfl⟩ hvu (Or.inr ⟨uZ', ⟨bZ, hbZ, hbZa⟩, hne, huv⟩)

private lemma oramStep_coupled_preserved {L N Z : ℕ} {Val : Type*} [Inhabited Val]
    {mem : Fin N → Val} {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt)
    (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L)) :
    let zRes := oramStep (some Z) zSt op newLeaf
    let infRes := oramStep none infSt op newLeaf
    zSt.posMap op.addr = infSt.posMap op.addr ∧ zRes.outVal = infRes.outVal ∧
      CoupledStates Z (Function.update mem op.addr (op.writeVal.getD (mem op.addr)))
        zRes.state infRes.state := by
  obtain ⟨hzOut, hzInv', _⟩ := oramStep_invariant_preserved hc.zInv op newLeaf
  obtain ⟨hiOut, hiInv', hiSt'⟩ := oramStep_invariant_preserved hc.infInv op newLeaf
  have hpos' : (oramStep (some Z) zSt op newLeaf).state.posMap =
      (oramStep none infSt op newLeaf).state.posMap := by
    simp only [oramStep, hc.posMap_eq]
  exact ⟨by rw [hc.posMap_eq], by rw [hzOut, hiOut],
    ⟨hzInv', hiInv', hiSt' rfl, hpos',
      oramStep_coupled_anc hc op newLeaf, oramStep_coupled_full hc op newLeaf⟩⟩

private lemma inSub_le_one {L N : ℕ} {Val : Type*} {cap : Option ℕ} {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant cap mem st) (v : PathNode L) (a : Fin N) :
    (∑ u : PathNode L, if isAncestor v u then (st.tree u).countP (fun b => b.addr == a) else 0) ≤
      1 := by
  have huniq := hinv.count_eq_one a
  have hle := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
    (by split_ifs <;> omega :
      (if isAncestor v u then (st.tree u).countP (fun b => b.addr == a) else 0) ≤
        (st.tree u).countP (fun b => b.addr == a))
  omega

private lemma inSub_eq_one_iff {L N : ℕ} {Val : Type*} {cap : Option ℕ} {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant cap mem st) (v : PathNode L) (a : Fin N) :
    (∑ u : PathNode L, if isAncestor v u then (st.tree u).countP (fun b => b.addr == a) else 0) =
      1 ↔ ∃ u, isAncestor v u = true ∧ inBucket st a u := by
  have hle1 := inSub_le_one hinv v a
  constructor
  · intro heq
    have hne0 : (∑ u : PathNode L,
        if isAncestor v u then (st.tree u).countP (fun b => b.addr == a) else 0) ≠ 0 := by
      rw [heq]
      omega
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    split_ifs at hu with hvu
    · obtain ⟨b, hb, hba⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero hu)
      exact ⟨u, hvu, b, hb, by simpa using hba⟩
    · exact absurd rfl hu
  · rintro ⟨u, hvu, b, hb, hba⟩
    have hpos := (List.countP_pos_iff (p := fun q : Block N Val => q.addr == a)).mpr
      ⟨b, hb, by simp [hba]⟩
    have hs := Finset.single_le_sum (f := fun w : PathNode L =>
        if isAncestor v w then (st.tree w).countP (fun b => b.addr == a) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    simp only [hvu, ↓reduceIte] at hs
    omega

private def subtreeCount {L N : ℕ} {Val : Type*} (st : PathORAMState L N Val)
    (v : PathNode L) : ℕ :=
  ∑ u : PathNode L, if isAncestor v u then (st.tree u).length else 0

private lemma subtreeCount_eq_sum_countP {L N : ℕ} {Val : Type*}
    (st : PathORAMState L N Val) (v : PathNode L) :
    subtreeCount st v = ∑ a : Fin N, ∑ u : PathNode L,
      if isAncestor v u then (st.tree u).countP (fun b => b.addr == a) else 0 := by
  dsimp only [subtreeCount]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [length_eq_sum_countP]

private lemma coupled_subtreeCount_le {L N Z : ℕ} {Val : Type*} {mem : Fin N → Val}
    {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt) (v : PathNode L) :
    subtreeCount zSt v ≤ subtreeCount infSt v := by
  rw [subtreeCount_eq_sum_countP, subtreeCount_eq_sum_countP]
  refine Finset.sum_le_sum fun a _ => ?_
  have hz1 := inSub_le_one hc.zInv v a
  have hi1 := inSub_le_one hc.infInv v a
  by_cases hz : (∑ u : PathNode L,
      if isAncestor v u then (zSt.tree u).countP (fun b => b.addr == a) else 0) = 0
  · omega
  obtain ⟨uZ, hvuZ, hbuZ⟩ := (inSub_eq_one_iff hc.zInv v a).mp (by omega)
  obtain ⟨_, hb, _⟩ | ⟨uI, hbuI⟩ := oramInv_exists_loc hc.infInv a
  · rw [hc.infStash] at hb
    cases hb
  · have h1 := (inSub_eq_one_iff hc.infInv v a).mpr
      ⟨uI, isAncestor_trans hvuZ (hc.anc a uI uZ hbuI hbuZ), hbuI⟩
    omega

private lemma coupled_subtreeCount_lt_full {L N Z : ℕ} {Val : Type*} {mem : Fin N → Val}
    {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt) (v : PathNode L)
    (hlt : subtreeCount zSt v < subtreeCount infSt v) :
    (zSt.tree v).length = Z := by
  rw [subtreeCount_eq_sum_countP, subtreeCount_eq_sum_countP] at hlt
  obtain ⟨a, _, ha⟩ := Finset.exists_lt_of_sum_lt hlt
  have hz1 := inSub_le_one hc.zInv v a
  have hi1 := inSub_le_one hc.infInv v a
  obtain ⟨uI, hvuI, hbuI⟩ := (inSub_eq_one_iff hc.infInv v a).mp (by omega)
  obtain hst | ⟨uZ, hbuZ⟩ := oramInv_exists_loc hc.zInv a
  · exact hc.full a uI v hbuI hvuI (Or.inl hst)
  · have hnot : isAncestor v uZ = false := Bool.eq_false_iff.mpr fun h => by
      have := (inSub_eq_one_iff hc.zInv v a).mpr ⟨uZ, h, hbuZ⟩
      omega
    have huZI := hc.anc a uI uZ hbuI hbuZ
    have hlt' : uZ.level.val < v.level.val := by
      by_contra hge
      have := isAncestor_total_of_ancestor hvuI huZI (by omega)
      simp [this] at hnot
    exact hc.full a uI v hbuI hvuI
      (Or.inr ⟨uZ, hbuZ,
        fun heq => by
          subst heq
          omega,
        isAncestor_total_of_ancestor huZI hvuI (Nat.le_of_lt hlt')⟩)

private lemma coupled_subtree_ind {L N Z : ℕ} {Val : Type*} {mem : Fin N → Val}
    {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt) (v : PathNode L) :
    (zSt.tree v).length = ((postProcess Z infSt).tree v).length ∧
      subtreeCount infSt v - subtreeCount zSt v =
        ((postProcessPool Z infSt.tree v).drop Z).length := by
  have hfinish : ∀ u : PathNode L,
      (zSt.tree u).length + (subtreeCount infSt u - subtreeCount zSt u) =
        (postProcessPool Z infSt.tree u).length →
      (zSt.tree u).length = ((postProcess Z infSt).tree u).length ∧
        subtreeCount infSt u - subtreeCount zSt u =
          ((postProcessPool Z infSt.tree u).drop Z).length := fun u hs => by
    dsimp only [postProcess]
    have hleV := coupled_subtreeCount_le hc u
    have hzle := hc.zInv.bucket_le Z rfl u
    by_cases hpos : 0 < subtreeCount infSt u - subtreeCount zSt u
    · have heq := coupled_subtreeCount_lt_full hc u (by omega)
      simp only [List.length_take, List.length_drop]
      omega
    · have hz0 : subtreeCount infSt u - subtreeCount zSt u = 0 := by omega
      simp only [List.length_take, List.length_drop, hz0]
      omega
  induction v using PathNode.ind with
  | leaf v hvL =>
    refine hfinish v ?_
    have hle := coupled_subtreeCount_le hc v
    have hsz0 : subtreeCount zSt v = (zSt.tree v).length := sum_isAncestor_leaf hvL _
    have hsi0 : subtreeCount infSt v = (infSt.tree v).length := sum_isAncestor_leaf hvL _
    rw [postProcessPool_of_eq Z infSt.tree hvL]
    rw [hsz0, hsi0] at hle ⊢
    omega
  | node v hvL ihL ihR =>
    refine hfinish v ?_
    have hsz := sum_isAncestor_split v hvL (fun u => (zSt.tree u).length)
    have hsi := sum_isAncestor_split v hvL (fun u => (infSt.tree u).length)
    change subtreeCount zSt v = _ + subtreeCount zSt _ + subtreeCount zSt _ at hsz
    change subtreeCount infSt v = _ + subtreeCount infSt _ + subtreeCount infSt _ at hsi
    have hleL := coupled_subtreeCount_le hc (leftChild v hvL)
    have hleR := coupled_subtreeCount_le hc (rightChild v hvL)
    have hleV := coupled_subtreeCount_le hc v
    rw [postProcessPool_of_lt Z infSt.tree hvL, List.length_append, List.length_append,
      ← ihL.2, ← ihR.2, hsz, hsi]
    omega

private lemma coupled_counts_eq {L N Z : ℕ} {Val : Type*} {mem : Fin N → Val}
    {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt) :
    (∀ v : PathNode L, (zSt.tree v).length = ((postProcess Z infSt).tree v).length) ∧
      zSt.stash.length = (postProcess Z infSt).stash.length := by
  refine ⟨fun v => (coupled_subtree_ind hc v).1, ?_⟩
  have hre := (coupled_subtree_ind hc (rootNode L)).2
  have htot : ∀ {cap} {st : PathORAMState L N Val}, ORAMInvariant cap mem st →
      st.stash.length + subtreeCount st (rootNode L) = N := @fun _ st hi => by
    rw [length_eq_sum_countP, subtreeCount_eq_sum_countP, ← Finset.sum_add_distrib]
    have hs1 : ∀ a : Fin N, st.stash.countP (fun b => b.addr == a) +
        (∑ u : PathNode L,
          if isAncestor (rootNode L) u then (st.tree u).countP (fun b => b.addr == a) else 0) =
        1 := fun a => by
      simpa [isAncestor_rootNode] using hi.count_eq_one a
    simp [hs1]
  have htz := htot hc.zInv
  have hti := htot hc.infInv
  have hinf0 : infSt.stash.length = 0 := by simp [hc.infStash]
  have hpost : (postProcess Z infSt).stash.length =
      ((postProcessPool Z infSt.tree (rootNode L)).drop Z).length := by
    dsimp only [postProcess]
    rw [hc.infStash, List.nil_append]
  omega

/-- **Post-processing equivalence** (`arXiv:1202.5150v3` §5.1, Lemma 1, pp. 11–12): deterministic
step-by-step equivalence between `Z`-Path ORAM (initialized via `initPathORAMState Z pm₀ mem₀`) and
bottom-up post-processing of infinite-bucket ORAM (initialized via `initInfState pm₀ mem₀`): access
patterns, read outputs, position maps, bucket lengths, and stash length agree identically at every
step. -/
theorem pathORAM_eq_postProcess_infORAM {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (pm₀ : Fin N → Fin (2 ^ L)) (mem₀ : Fin N → Val)
    (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L)) :
    let zRes := oramRun (some Z) (initPathORAMState Z pm₀ mem₀) ops fresh
    let infRes := oramRun none (initInfState pm₀ mem₀) ops fresh
    zRes.accesses = infRes.accesses ∧ zRes.outputs = infRes.outputs ∧
      zRes.finalState.posMap = infRes.finalState.posMap ∧
      (∀ v : PathNode L,
        (zRes.finalState.tree v).length = ((postProcess Z infRes.finalState).tree v).length) ∧
      zRes.finalState.stash.length =
        overflow Z (fun v => (infRes.finalState.tree v).length) := by
  have hc0 : CoupledStates Z mem₀ (initPathORAMState Z pm₀ mem₀) (initInfState pm₀ mem₀) :=
    postProcess_coupled Z (initInfState_invariant pm₀ mem₀) rfl
  suffices hrun : ∀ (q' : ℕ) (mem : Fin N → Val) (zSt infSt : PathORAMState L N Val),
      CoupledStates Z mem zSt infSt → ∀ (ops' : Fin q' → ORAMOp N Val)
      (fresh' : Fin q' → Fin (2 ^ L)),
      let zR := oramRun (some Z) zSt ops' fresh'
      let infR := oramRun none infSt ops' fresh'
      zR.accesses = infR.accesses ∧ zR.outputs = infR.outputs ∧
        CoupledStates Z (evalMem mem ops').finalMem zR.finalState infR.finalState by
    obtain ⟨hp, hv, hc⟩ := hrun q mem₀ _ _ hc0 ops fresh
    obtain ⟨htree, hstash⟩ := coupled_counts_eq hc
    exact ⟨hp, hv, hc.posMap_eq, htree,
      hstash.trans (postProcess_stash_length_eq_overflow Z _ hc.infStash)⟩
  intro q'
  induction q' with
  | zero =>
    intro _ _ _ hc _ _
    exact ⟨rfl, rfl, hc⟩
  | succ q' ih =>
    intro mem zSt infSt hc ops' fresh'
    dsimp only [oramRun, evalMem]
    obtain ⟨hacc0, hout0, hc1⟩ := oramStep_coupled_preserved hc (ops' 0) (fresh' 0)
    obtain ⟨hp, hv, hc'⟩ := ih _ _ _ hc1 (fun i => ops' i.succ) (fun i => fresh' i.succ)
    exact ⟨funext (Fin.cases hacc0 fun j => congrFun hp j),
      funext (Fin.cases hout0 fun j => congrFun hv j), hc'⟩

end Cslib.Crypto.Protocols.ORAM.PathORAM
