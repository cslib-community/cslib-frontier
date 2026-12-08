/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Model
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.While
public import CslibFrontier.Computability.WordRAM.Realization.Loop
-- `import all` reads `Program`'s private `collectItems*`/`collectNode*` (and `shCollectCorrupted`
-- body), plus `Model`'s private `SHTree.ind`, `ItemListRep.pop`, and `whileSafe_*` lemmas.
import all CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Program
import all CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Model
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.Perm

/-!
# Corrupted-Item Collection Specification for Word-RAM Soft Heaps

Proves `shCollectCorrupted_spec`: scanning node indices `(nc₀, h.nodeCount]` appends all surviving
corrupted items (`origKey < ckey`) into `outBase[outCount..newOut)`, preserves `SHInv` and memory
framing outside the written output slice, and satisfies
`memoryCost (shCollectCorrupted ...) s ≤ 8 * (h.itemCount - ic₀)`.

## Main results

* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.shCollectCorrupted_spec`: exact permutation,
  framing, and `O(N)` memory-cost specification for corrupted-item harvesting.
-/

public section

namespace Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory

private theorem list_length_le_flatMap {α β : Type} {f : α → List β} {xs : List α} {a : α}
    (ha : a ∈ xs) : (f a).length ≤ (xs.flatMap f).length := by
  rw [List.length_flatMap]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := fun x => (f x).length) ha)

private theorem mem_forestItemIds_of_mem_entries {roots : List SHTree} {it : SHItem} {ck : ℕ}
    (h : (it, ck) ∈ forestEntries roots) : it.id ∈ forestItemIds roots := by
  obtain ⟨t, ht, hmem⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨t, ht,
    List.mem_map_of_mem (f := SHItem.id) (List.mem_map_of_mem (f := Prod.fst) hmem)⟩

private def SHTree.nodeEntries : SHTree → List (ℕ × ℕ × List SHItem)
  | .node id _ ck items l r =>
      (id, ck, items) :: (match l with | none => [] | some c => c.nodeEntries) ++
        (match r with | none => [] | some c => c.nodeEntries)

private theorem SHTree.nodeEntries_node (id r ck : ℕ) (items : List SHItem)
    (l r' : Option SHTree) :
    (SHTree.node id r ck items l r').nodeEntries =
      (id, ck, items) :: l.elim [] SHTree.nodeEntries ++
        r'.elim [] SHTree.nodeEntries := by
  cases l <;> cases r' <;> rfl

private theorem SHTree.nodeEntries_map_fst (t : SHTree) :
    t.nodeEntries.map Prod.fst = t.nodeIds := by
  induction t using SHTree.ind with
  | node id r ck items l r' ihL ihR =>
    simp only [SHTree.nodeEntries_node, SHTree.nodeIds_node, List.map_cons,
      List.map_append]
    congr 1
    · congr 1
      cases l with | none => rfl | some c => exact ihL c rfl
    · cases r' with | none => rfl | some c => exact ihR c rfl

private theorem SHTree.nodeEntries_flatMap (t : SHTree) :
    (t.nodeEntries.flatMap (fun e => e.2.2.map (fun it => (it, e.2.1)))) =
      t.allEntries := by
  induction t using SHTree.ind with
  | node id r ck items l r' ihL ihR =>
    simp only [SHTree.nodeEntries_node, SHTree.allEntries_node,
      List.flatMap_append, List.flatMap_cons]
    congr 1
    · congr 1
      cases l with | none => rfl | some c => exact ihL c rfl
    · cases r' with | none => rfl | some c => exact ihR c rfl

private def forestNodeEntries (roots : List SHTree) : List (ℕ × ℕ × List SHItem) :=
  roots.flatMap SHTree.nodeEntries

private theorem forestNodeEntries_map_fst (roots : List SHTree) :
    (forestNodeEntries roots).map Prod.fst = forestNodeIds roots := by
  simp only [forestNodeEntries, forestNodeIds, List.map_flatMap, SHTree.nodeEntries_map_fst]

private theorem forestNodeEntries_flatMap (roots : List SHTree) :
    ((forestNodeEntries roots).flatMap (fun e => e.2.2.map (fun it => (it, e.2.1)))) =
      forestEntries roots := by
  simp only [forestNodeEntries, forestEntries, List.flatMap_assoc, SHTree.nodeEntries_flatMap]

private theorem TreeMemRep.nodeEntries_rep {rt itemBase nodeBase : ℕ} {mem : ℕ → ℕ}
    {t : SHTree} (hrep : TreeMemRep rt itemBase nodeBase mem t) :
    ∀ e ∈ t.nodeEntries, e.1 ≠ 0 ∧ mem (nodeBase + 12 * e.1) = e.2.1 ∧
      ItemListRep itemBase mem (mem (nodeBase + 12 * e.1 + 4))
        (mem (nodeBase + 12 * e.1 + 5)) e.2.2 := by
  induction t using SHTree.ind with
  | node id r ck items l r' ihL ihR =>
    rcases hrep with ⟨hid, h0, _, _, _, hil, _, _, hl, hr⟩
    intro e he
    simp only [SHTree.nodeEntries_node, List.cons_append, List.mem_cons, List.mem_append] at he
    rcases he with rfl | hL | hR
    · exact ⟨hid, h0, hil⟩
    · cases l with
      | none => simp at hL
      | some c => exact ihL c rfl (hl c rfl) e hL
    · cases r' with
      | none => simp at hR
      | some c => exact ihR c rfl (hr c rfl) e hR

private theorem list_filter_fst_eq_singleton {α : Type} {xs : List (ℕ × α)}
    (hnd : (xs.map Prod.fst).Nodup) {e : ℕ × α} (he : e ∈ xs) :
    xs.filter (fun x => decide (x.1 = e.1)) = [e] := by
  classical
  have hfilter : xs.filter (fun x => decide (x.1 = e.1)) = xs.filter (· = e) :=
    List.filter_congr fun x hx => Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact ⟨List.inj_on_of_nodup_map hnd hx he, congrArg Prod.fst⟩)
  rw [hfilter, List.filter_eq, List.count_eq_one_of_mem (List.Nodup.of_map Prod.fst hnd) he,
    List.replicate_one]

private def corrVals (ck : ℕ) (items : List SHItem) : List ℕ :=
  (items.filter (fun it => decide (it.origKey < ck))).map SHItem.val

private theorem corrVals_nil (ck : ℕ) : corrVals ck [] = [] := rfl

private theorem corrVals_cons (ck : ℕ) (it : SHItem) (rest : List SHItem) :
    corrVals ck (it :: rest) =
      if it.origKey < ck then it.val :: corrVals ck rest else corrVals ck rest := by
  by_cases h : it.origKey < ck <;> simp [corrVals, h]

private theorem filter_map_entries_eq_corrVals (ck : ℕ) (items : List SHItem) :
    ((items.map (fun it => (it, ck))).filter (fun p => decide (p.1.origKey < p.2))).map
        (fun p => p.1.val) =
      corrVals ck items := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    rw [corrVals_cons, List.map_cons, List.filter_cons]
    by_cases h : it.origKey < ck <;> simp [h, ih]

private def nodeCorruptedAt (roots : List SHTree) (idx : ℕ) : List ℕ :=
  ((forestNodeEntries roots).filter (fun e => decide (e.1 = idx))).flatMap
    (fun e => corrVals e.2.1 e.2.2)

private def nodeItemCountAt (roots : List SHTree) (idx : ℕ) : ℕ :=
  ((forestNodeEntries roots).filter (fun e => decide (e.1 = idx))).map
    (fun e => e.2.2.length) |>.sum

private theorem forestNodeEntries_filter_eq_nil {roots : List SHTree} {idx : ℕ}
    (hnot : idx ∉ forestNodeIds roots) :
    (forestNodeEntries roots).filter (fun e => decide (e.1 = idx)) = [] :=
  List.filter_eq_nil_iff.mpr fun _ he hdec =>
    hnot (forestNodeEntries_map_fst roots ▸ decide_eq_true_eq.mp hdec ▸ List.mem_map_of_mem he)

private theorem collectItemsStep_spec {w itemBase ck outBase hd tail curOut : ℕ}
    {it : SHItem} {rest : List SHItem} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hil : ItemListRep itemBase s.mem hd tail (it :: rest))
    (hlt_it : itemBase + 3 * it.id + 2 < s.frontier)
    (hlt_out : it.origKey < ck → outBase + curOut < s.frontier) :
    FramedTriple w s (collectItemsStep ((itemBase, ck, outBase), (it.id, curOut))) 4
      (Set.Ico (outBase + curOut) (outBase + curOut + if it.origKey < ck then 1 else 0))
      fun r s' =>
        r = (s.mem (itemBase + 3 * it.id + 2), if it.origKey < ck then curOut + 1 else curOut) ∧
        s'.frontier = s.frontier ∧
        (it.origKey < ck → s'.mem (outBase + curOut) = it.val) := by
  rcases ItemListRep.pop hil with ⟨_, hval, hkey, _⟩
  have hval_fit : Fits w (s.mem (itemBase + 3 * it.id)) := hwf.mem_fits _
  dsimp only [collectItemsStep, collectItemBase, collectCKey, collectOutBase,
    collectCurItem, collectCurOut]
  by_cases hcor : it.origKey < ck
  · simp only [hcor, ↓reduceIte]
    have hlt := hlt_out hcor
    framed_triple
    simp [hval]
  · simp only [hcor, ↓reduceIte]
    framed_triple
    exact ⟨rfl, rfl, False.elim⟩

private theorem collectItems_while_spec {w itemBase ck outBase outCap : ℕ}
    (items : List SHItem) (hd tail curOut fuel : ℕ) {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hil : ItemListRep itemBase s.mem hd tail items)
    (hfuel : items.length ≤ fuel)
    (hcap : curOut + (corrVals ck items).length ≤ outCap)
    (hlt_items : ∀ it ∈ items, itemBase + 3 * it.id + 2 < s.frontier)
    (hout_lt : outBase + outCap ≤ s.frontier)
    (hout_fit : Fits w (outCap + 1))
    (hdisj : ∀ it ∈ items, ∀ k < 3, ∀ a, outBase + curOut ≤ a → a < outBase + outCap →
      a ≠ itemBase + 3 * it.id + k) :
    let prog := boundedWhile (fun (_ : ℕ × ℕ × ℕ) (a : ℕ × ℕ) => a.1 ≠ 0)
      collectItemsStep (itemBase, ck, outBase) fuel (hd, curOut)
    whileSafe (fun (_ : ℕ × ℕ × ℕ) (a : ℕ × ℕ) => a.1 ≠ 0)
      collectItemsStep (fun w a _ => Fits w 16 ∧ Fits w (collectCurOut a + 1))
      w (itemBase, ck, outBase) fuel (hd, curOut) s ∧
    FramedTriple w s prog (4 * items.length)
      (Set.Ico (outBase + curOut) (outBase + curOut + (corrVals ck items).length))
      fun r s' =>
        r.2 = curOut + (corrVals ck items).length ∧
        s'.frontier = s.frontier ∧
        ∀ i (hi : i < (corrVals ck items).length),
          s'.mem (outBase + curOut + i) = (corrVals ck items)[i] := by
  induction items generalizing hd tail curOut fuel s with
  | nil =>
    rcases hil with ⟨rfl, _⟩
    simp only [corrVals_nil, List.length_nil, add_zero, mul_zero]
    rw [boundedWhile_of_not _ _ _ _ _ (by simp)]
    exact ⟨whileSafe_of_not (by simp), FramedTriple.pure ⟨rfl, rfl, fun _ hi => nomatch hi⟩⟩
  | cons it rest ih =>
    cases fuel with
    | zero => simp only [List.length_cons] at hfuel; omega
    | succ fuel' =>
      have hid_ne : hd ≠ 0 := hil.head_ne_zero (List.cons_ne_nil _ _)
      rcases ItemListRep.pop hil with ⟨rfl, _, _, hrest⟩
      set nxt := s.mem (itemBase + 3 * it.id + 2)
      set curOut₁ := if it.origKey < ck then curOut + 1 else curOut
      have hstep := collectItemsStep_spec (ck := ck) (outBase := outBase) (curOut := curOut)
        hwf hil (hlt_items it List.mem_cons_self) fun hcor => by
          simp only [corrVals_cons, hcor, ↓reduceIte, List.length_cons] at hcap; omega
      obtain ⟨hv_st, -, hmod_st, hres_st, hfr_st, hval_st⟩ := framedTriple_iff_realization.mp hstep
      set s₁ := (Memory.spec 0).clientState s
        (collectItemsStep ((itemBase, ck, outBase), (it.id, curOut)))
      have hagree_rest : ∀ it' ∈ rest, ∀ k < 3,
          s.mem (itemBase + 3 * it'.id + k) = s₁.mem (itemBase + 3 * it'.id + k) := by
        intro it' hit' k hk
        have hlt' := hlt_items it' (List.mem_cons_of_mem _ hit')
        refine (hmod_st.mem_eq_of_not_mem (by omega) fun ⟨h1, h2⟩ => ?_).symm
        by_cases hcor : it.origKey < ck
        · simp only [corrVals_cons, hcor, ↓reduceIte, List.length_cons] at hcap h2
          exact hdisj it' (List.mem_cons_of_mem _ hit') k hk _ h1 (by omega) rfl
        · simp only [hcor, ↓reduceIte] at h2; omega
      have hcap₁ : curOut₁ + (corrVals ck rest).length ≤ outCap := by
        by_cases hcor : it.origKey < ck <;>
          simp only [curOut₁, corrVals_cons, hcor, ↓reduceIte, List.length_cons] at hcap ⊢ <;> omega
      obtain ⟨hsafe_ih, hft_ih⟩ := ih nxt (if nxt = 0 then 0 else tail) curOut₁ fuel'
        (wellFormed_clientState hwf hv_st) (ItemListRep.congr hagree_rest hrest)
        (by simp only [List.length_cons] at hfuel; omega) hcap₁
        (fun it' hit' => hfr_st ▸ hlt_items it' (List.mem_cons_of_mem _ hit'))
        (hfr_st ▸ hout_lt)
        (fun it' hit' k hk a ha1 ha2 =>
          hdisj it' (List.mem_cons_of_mem _ hit') k hk a
            (by dsimp only [curOut₁] at ha1; split_ifs at ha1 <;> omega) ha2)
      have hlen_eq : (corrVals ck (it :: rest)).length =
          (if it.origKey < ck then 1 else 0) + (corrVals ck rest).length := by
        by_cases hcor : it.origKey < ck <;> simp [corrVals_cons, hcor]; omega
      refine ⟨whileSafe_succ_pos hid_ne ⟨h16, hout_fit.of_le (by dsimp [collectCurOut]; omega)⟩
        (hres_st ▸ hsafe_ih), ?_⟩
      simp only [boundedWhile, ne_eq, hid_ne, not_false_eq_true, ↓reduceIte]
      refine FramedTriple.mono (c := 4 + 4 * rest.length) ?_
        (by simp only [List.length_cons]; omega) fun _ _ => id
      refine FramedTriple.seq hstep (fun a ⟨h1, h2⟩ => ⟨h1, by omega⟩) ?_
      rw [hres_st]
      refine hft_ih.weaken (fun a ⟨h1, h2⟩ => ?_) fun r s₂ ⟨hr2, hfr₂, hget₂⟩ hmod₂ => ?_
      · by_cases hcor : it.origKey < ck <;>
          simp only [curOut₁, corrVals_cons, hcor, ↓reduceIte, List.length_cons, Set.mem_Ico]
            at h1 h2 ⊢ <;> omega
      · refine ⟨by by_cases hcor : it.origKey < ck <;>
            simp only [curOut₁, corrVals_cons, hcor, ↓reduceIte, List.length_cons] at hr2 ⊢ <;>
            omega, hfr₂.trans hfr_st, fun i hi => ?_⟩
        by_cases hcor : it.origKey < ck
        · simp only [corrVals_cons, hcor, ↓reduceIte] at hi ⊢
          cases i with
          | zero =>
            have hnot : outBase + curOut + 0 ∉
                Set.Ico (outBase + curOut₁) (outBase + curOut₁ + (corrVals ck rest).length) := by
              simp only [curOut₁, hcor, ↓reduceIte, Set.mem_Ico]; omega
            have hlt0 : outBase + curOut + 0 < s₁.frontier := by
              rw [hfr_st]; simp only [corrVals_cons, hcor, ↓reduceIte, List.length_cons] at hcap
              omega
            rw [hmod₂.mem_eq_of_not_mem hlt0 hnot, Nat.add_zero, hval_st hcor]; rfl
          | succ j =>
            simp only [List.length_cons] at hi
            have hget := hget₂ j (by omega)
            simp only [curOut₁, hcor, ↓reduceIte] at hget
            rwa [show outBase + curOut + (j + 1) = outBase + (curOut + 1) + j by omega]
        · simp only [corrVals_cons, curOut₁, hcor, ↓reduceIte] at hi hget₂ ⊢
          exact hget₂ i hi

private theorem collectItems_spec {w itemBase ck outBase hd tail curOut fuel outCap : ℕ}
    {items : List SHItem} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hil : ItemListRep itemBase s.mem hd tail items)
    (hfuel : items.length ≤ fuel)
    (hcap : curOut + (corrVals ck items).length ≤ outCap)
    (hlt_items : ∀ it ∈ items, itemBase + 3 * it.id + 2 < s.frontier)
    (hout_lt : outBase + outCap ≤ s.frontier)
    (hout_fit : Fits w (outCap + 1))
    (hdisj : ∀ it ∈ items, ∀ k < 3, ∀ a, outBase + curOut ≤ a → a < outBase + outCap →
      a ≠ itemBase + 3 * it.id + k) :
    let d : Fin 6 → ℕ := ![itemBase, ck, outBase, hd, curOut, fuel]
    collectItemsSafe w d s ∧
    FramedTriple w s (collectItems d) (4 * items.length)
      (Set.Ico (outBase + curOut) (outBase + curOut + (corrVals ck items).length))
      fun r s' =>
        r = curOut + (corrVals ck items).length ∧
        s'.frontier = s.frontier ∧
        ∀ i (hi : i < (corrVals ck items).length),
          s'.mem (outBase + curOut + i) = (corrVals ck items)[i] := by
  obtain ⟨hsafe, hft⟩ := collectItems_while_spec items hd tail curOut fuel h16 hwf hil hfuel hcap
    hlt_items hout_lt hout_fit hdisj
  refine ⟨⟨h16, hsafe⟩, ?_⟩
  dsimp only [collectItems]
  exact (FramedTriple.call (c₂ := 0) hft subset_rfl fun _ _ h _ => FramedTriple.pure h).mono
    (Nat.add_zero _).le fun _ _ => id

private theorem collectNodeStep_head_zero_spec
    {w ic₀ nc₀ maxItems maxNodes outBase fuel : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (h16 : Fits w 16)
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s)
    {idx curOut : ℕ} (hidx_le : idx ≤ h.nodeCount)
    (hidx_fit : Fits w (idx + 1)) (hhd0 : s.mem (h.nodeBase + 12 * idx + 4) = 0)
    (hcor0 : nodeCorruptedAt roots idx = []) (hcnt0 : nodeItemCountAt roots idx = 0) :
    let d := ((h.itemBase, h.nodeBase, outBase, fuel), (idx, curOut))
    collectNodeStepSafe w d s ∧
    FramedTriple w s (collectNodeStep d) (2 + 4 * nodeItemCountAt roots idx)
      (Set.Ico (outBase + curOut) (outBase + curOut + (nodeCorruptedAt roots idx).length))
      fun r s' =>
        r = (idx + 1, curOut + (nodeCorruptedAt roots idx).length) ∧
        s'.frontier = s.frontier ∧
        SHInv w ic₀ nc₀ maxItems maxNodes h roots created s' ∧
        ∀ i (hi : i < (nodeCorruptedAt roots idx).length),
          s'.mem (outBase + curOut + i) = (nodeCorruptedAt roots idx)[i] := by
  have hn_lt : h.nodeBase + 12 * idx + 11 < s.frontier := by
    have := hinv.nc_max; have := hinv.node_pool_lt; omega
  rw [hcor0, hcnt0]
  refine ⟨⟨h16, hidx_fit, fun hz => absurd hhd0 hz⟩, ?_⟩
  dsimp only [collectNodeStep, collectNodeItemBase, collectNodeBase,
    collectNodeOutBase, collectNodeFuel, collectNodeIdx, collectNodeOutCount]
  refine FramedTriple.read_bind (by omega) (FramedTriple.read_bind (by omega) ?_)
  simp only [hhd0, ↓reduceIte]
  exact FramedTriple.pure ⟨rfl, rfl, hinv, fun _ hi => nomatch hi⟩

private theorem collectNodeStep_spec
    {w ic₀ nc₀ maxItems maxNodes outBase outCount outCap fuel : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ}
    (idx curOut : ℕ) {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s)
    (hidx_gt : nc₀ < idx)
    (hidx_le : idx ≤ h.nodeCount)
    (hfuel : h.itemCount - ic₀ ≤ fuel)
    (hout_ge : outCount ≤ curOut)
    (hout_lt : outBase + outCap ≤ s.frontier)
    (hout_fit : Fits w (outCap + 1))
    (hout_disj : ∀ a, outBase + outCount ≤ a → a < outBase + outCap →
      ¬ InSHPool ic₀ nc₀ maxItems maxNodes h a)
    (hcap : curOut + (nodeCorruptedAt roots idx).length ≤ outCap) :
    let d := ((h.itemBase, h.nodeBase, outBase, fuel), (idx, curOut))
    collectNodeStepSafe w d s ∧
    FramedTriple w s (collectNodeStep d) (2 + 4 * nodeItemCountAt roots idx)
      (Set.Ico (outBase + curOut) (outBase + curOut + (nodeCorruptedAt roots idx).length))
      fun r s' =>
        r = (idx + 1, curOut + (nodeCorruptedAt roots idx).length) ∧
        s'.frontier = s.frontier ∧
        SHInv w ic₀ nc₀ maxItems maxNodes h roots created s' ∧
        ∀ i (hi : i < (nodeCorruptedAt roots idx).length),
          s'.mem (outBase + curOut + i) = (nodeCorruptedAt roots idx)[i] := by
  have h16 := hinv.fits16
  have hidx_fit : Fits w (idx + 1) :=
    hinv.wf.fits_of_lt_frontier (by have := hinv.nc_max; have := hinv.node_pool_lt; omega)
  by_cases hlive : idx ∈ forestNodeIds roots
  · have hmem_fst : idx ∈ (forestNodeEntries roots).map Prod.fst :=
      forestNodeEntries_map_fst roots ▸ hlive
    rcases List.mem_map.mp hmem_fst with ⟨⟨e_id, e_ck, e_items⟩, he_in, hfst⟩
    dsimp only at hfst; subst hfst
    have hflt := list_filter_fst_eq_singleton
      (forestNodeEntries_map_fst roots ▸ hinv.nodeIds_nodup) he_in
    have hcor_eq : nodeCorruptedAt roots e_id = corrVals e_ck e_items := by
      simp [nodeCorruptedAt, hflt]
    have hcnt_eq : nodeItemCountAt roots e_id = e_items.length := by
      simp [nodeItemCountAt, hflt]
    have ⟨t, ht_in, he_t⟩ : ∃ t ∈ roots, (e_id, e_ck, e_items) ∈ t.nodeEntries := by
      simpa [forestNodeEntries, List.mem_flatMap] using he_in
    rcases (hinv.trees_mem t ht_in).nodeEntries_rep (e_id, e_ck, e_items) he_t with
      ⟨_, hck_eq, hil⟩
    dsimp only at hcor_eq hcnt_eq hck_eq hil
    rw [hcor_eq] at hcap
    rw [hcor_eq, hcnt_eq]
    cases e_items with
    | nil =>
      simpa [hcor_eq, hcnt_eq, corrVals_nil] using
        collectNodeStep_head_zero_spec h16 hinv hidx_le hidx_fit (hil.head_eq_zero_iff.mpr rfl)
          (hcor_eq.trans (by simp [corrVals_nil])) (hcnt_eq.trans rfl)
    | cons it rest =>
      have hhd_ne : s.mem (h.nodeBase + 12 * e_id + 4) ≠ 0 :=
        hil.head_ne_zero (List.cons_ne_nil _ _)
      have hlen_le : (it :: rest).length ≤ fuel := by
        have hlen_fe := hinv.forestEntries_length_le
        have hsub_len : ((it :: rest).map (fun x => (x, e_ck))).length ≤
            (forestEntries roots).length := by
          rw [← forestNodeEntries_flatMap]
          exact list_length_le_flatMap (f := fun e => e.2.2.map (fun x => (x, e.2.1))) he_in
        rw [List.length_map] at hsub_len; omega
      have hmem_fe : ∀ x ∈ it :: rest, x.id ∈ forestItemIds roots := fun x hx =>
        mem_forestItemIds_of_mem_entries (by
          rw [← forestNodeEntries_flatMap, List.mem_flatMap]
          exact ⟨(e_id, e_ck, it :: rest), he_in, List.mem_map_of_mem hx⟩)
      have hlt_items : ∀ x ∈ it :: rest, h.itemBase + 3 * x.id + 2 < s.frontier := fun x hx => by
        have := (hinv.itemIds_range x.id (hmem_fe x hx)).2
        have := hinv.ic_max; have := hinv.item_pool_lt; omega
      have hdisj_it : ∀ x ∈ it :: rest, ∀ k < 3, ∀ a,
          outBase + curOut ≤ a → a < outBase + outCap → a ≠ h.itemBase + 3 * x.id + k := by
        intro x hx k hk a ha1 ha2 heqa
        have hxr := hinv.itemIds_range x.id (hmem_fe x hx)
        have := hinv.ic_max
        exact hout_disj a (by omega) ha2 (Or.inl ⟨by omega, by omega⟩)
      obtain ⟨hsafe_c, hft_c⟩ := collectItems_spec h16 hinv.wf hil hlen_le hcap hlt_items
        hout_lt hout_fit hdisj_it
      refine ⟨⟨h16, hidx_fit, fun _ => hck_eq ▸ hsafe_c⟩, ?_⟩
      have hn_lt : h.nodeBase + 12 * e_id + 11 < s.frontier := by
        have := hinv.nc_max; have := hinv.node_pool_lt; omega
      dsimp only [collectNodeStep, collectNodeItemBase, collectNodeBase,
        collectNodeOutBase, collectNodeFuel, collectNodeIdx, collectNodeOutCount]
      refine FramedTriple.mono (c := 4 * (it :: rest).length + 1 + 1) ?_ (by omega) fun _ _ => id
      refine FramedTriple.read_bind (by omega) (FramedTriple.read_bind (by omega) ?_)
      simp only [hhd_ne, ↓reduceIte, hck_eq]
      refine FramedTriple.call (c₂ := 0) (hft_c.wellFormed hinv.wf) subset_rfl
        fun r s' ⟨⟨hr, hfr, hget⟩, hwf'⟩ hmod => ?_
      refine FramedTriple.pure ⟨by rw [hr], hfr, ?_, hget⟩
      refine hinv.congr_outside hwf' hfr fun a ha => ?_
      have ha_lt : a < s.frontier := by
        rcases ha with ⟨_, hhi⟩ | ⟨_, hhi⟩
        · exact lt_of_lt_of_le hhi hinv.item_pool_lt
        · exact lt_of_lt_of_le hhi hinv.node_pool_lt
      exact hmod.mem_eq_of_not_mem ha_lt fun ⟨h1, h2⟩ => hout_disj a (by omega) (by omega) ha
  · have hnil := forestNodeEntries_filter_eq_nil hlive
    exact collectNodeStep_head_zero_spec h16 hinv hidx_le hidx_fit
      (hinv.dead_nodes_empty idx hidx_gt hidx_le hlive)
      (by simp [nodeCorruptedAt, hnil]) (by simp [nodeItemCountAt, hnil])

private theorem sum_range_collect_cost (roots : List SHTree) (idx n : ℕ) :
    (∑ k ∈ Finset.range n, (2 + 4 * nodeItemCountAt roots (idx + k))) =
      2 * n + 4 * (((List.range n).map (fun i => idx + i)).map (nodeItemCountAt roots)).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_append,
      List.sum_append, List.map_singleton, List.map_singleton, List.sum_singleton, ih]
    omega

private theorem collectNode_iterate_spec
    {w ic₀ nc₀ maxItems maxNodes outBase outCount outCap fuel : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ}
    (n idx curOut : ℕ) {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s)
    (hidx_gt : nc₀ < idx)
    (hidx_end : idx + n ≤ h.nodeCount + 1)
    (hfuel : h.itemCount - ic₀ ≤ fuel)
    (hout_ge : outCount ≤ curOut)
    (hout_lt : outBase + outCap ≤ s.frontier)
    (hout_fit : Fits w (outCap + 1))
    (hout_disj : ∀ a, outBase + outCount ≤ a → a < outBase + outCap →
      ¬ InSHPool ic₀ nc₀ maxItems maxNodes h a)
    (hcap : curOut +
      (((List.range n).map (fun i => idx + i)).flatMap (nodeCorruptedAt roots)).length ≤
        outCap) :
    let keys := (List.range n).map (fun i => idx + i)
    let written := keys.flatMap (nodeCorruptedAt roots)
    let prog := iterate collectNodeStep (h.itemBase, h.nodeBase, outBase, fuel) n (idx, curOut)
    iterationSafe collectNodeStep collectNodeStepSafe w
      (h.itemBase, h.nodeBase, outBase, fuel) n (idx, curOut) s ∧
    FramedTriple w s prog (2 * n + 4 * (keys.map (nodeItemCountAt roots)).sum)
      (Set.Ico (outBase + curOut) (outBase + curOut + written.length))
      fun r s' =>
        r = (idx + n, curOut + written.length) ∧
        s'.frontier = s.frontier ∧
        SHInv w ic₀ nc₀ maxItems maxNodes h roots created s' ∧
        ∀ j (hj : j < written.length), s'.mem (outBase + curOut + j) = written[j] := by
  let pref : ℕ → List ℕ := fun k =>
    ((List.range k).map (fun i => idx + i)).flatMap (nodeCorruptedAt roots)
  change curOut + (pref n).length ≤ outCap at hcap
  have hpref_succ : ∀ k, pref (k + 1) = pref k ++ nodeCorruptedAt roots (idx + k) := fun k => by
    simp [pref, List.range_succ]
  have hpref_len_le : ∀ k m, k ≤ m → (pref k).length ≤ (pref m).length := by
    intro k m hk
    induction hk with
    | refl => exact le_rfl
    | @step m _ ih => rw [hpref_succ m, List.length_append]; omega
  obtain ⟨hsafe, hft⟩ := FramedTriple.iterate_sum (w := w) (s := s)
    (body := collectNodeStep) (safe := collectNodeStepSafe)
    (d := (h.itemBase, h.nodeBase, outBase, fuel)) (n := n) (a₀ := (idx, curOut))
    (S := Set.Ico (outBase + curOut) (outBase + curOut + (pref n).length))
    (cost := fun k => 2 + 4 * nodeItemCountAt roots (idx + k))
    (inv := fun k st t =>
      st = (idx + k, curOut + (pref k).length) ∧
      t.frontier = s.frontier ∧
      SHInv w ic₀ nc₀ maxItems maxNodes h roots created t ∧
      ∀ j (hj : j < (pref k).length), t.mem (outBase + curOut + j) = (pref k)[j])
    ⟨by simp [pref], rfl, hinv, fun _ hj => by simp [pref] at hj⟩
    (fun k hk a t ⟨ha, hfr, hinv_t, hget_t⟩ _ => by
      subst ha
      have hlen_next : (pref k).length + (nodeCorruptedAt roots (idx + k)).length ≤
          (pref n).length := by
        simpa [hpref_succ k, List.length_append] using hpref_len_le (k + 1) n hk
      obtain ⟨hsafe_k, hft_k⟩ := collectNodeStep_spec (idx + k) (curOut + (pref k).length)
        hinv_t (by omega) (by omega) hfuel (by omega) (hfr ▸ hout_lt) hout_fit hout_disj
        (by omega)
      refine ⟨hsafe_k, hft_k.weaken (fun x ⟨h1, h2⟩ => ⟨by omega, by omega⟩)
        fun r t' ⟨hr', hfr', hinv', hget'⟩ hmod' => ?_⟩
      refine ⟨by rw [hr', hpref_succ k, List.length_append]; ext <;> dsimp <;> omega,
        hfr'.trans hfr, hinv', fun j hj => ?_⟩
      simp only [hpref_succ k] at hj ⊢
      by_cases hjk : j < (pref k).length
      · have hnot : outBase + curOut + j ∉ Set.Ico (outBase + (curOut + (pref k).length))
            (outBase + (curOut + (pref k).length) + (nodeCorruptedAt roots (idx + k)).length) := by
          simp only [Set.mem_Ico]; omega
        rw [hmod'.mem_eq_of_not_mem (by rw [hfr]; omega) hnot, hget_t j hjk,
          List.getElem_append_left hjk]
      · have hge : (pref k).length ≤ j := Nat.le_of_not_lt hjk
        have hj' : j - (pref k).length < (nodeCorruptedAt roots (idx + k)).length := by
          rw [List.length_append] at hj; omega
        rw [show outBase + curOut + j =
              outBase + (curOut + (pref k).length) + (j - (pref k).length) by omega,
          hget' (j - (pref k).length) hj', List.getElem_append_right hge])
    (fun _ _ h _ => h)
  exact ⟨hsafe, hft.mono (sum_range_collect_cost roots idx n).le fun _ _ => id⟩

/-- Full specification of `shCollectCorrupted`: scans all allocated nodes `(nc₀, h.nodeCount]`,
appends every surviving corrupted item's `val` (`origKey < ckey`) to `outBase[outCount..]`,
preserves `SHInv` and framing outside `outBase[outCount..newOut)`, and spends
`memoryCost ≤ 8 * (h.itemCount - ic₀)` (uniformly realized via `realizes_shCollectCorrupted`). -/
theorem shCollectCorrupted_spec {w ic₀ nc₀ maxItems maxNodes outBase outCount outCap fuel : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s)
    (hfuel : h.itemCount - ic₀ ≤ fuel)
    (hout_le : outCount + ((forestEntries roots).filter
      (fun p => decide (p.1.origKey < p.2))).length ≤ outCap)
    (hout_lt : outBase + outCap ≤ s.frontier)
    (hout_fit : Fits w (outCap + 1))
    (hout_disj : ∀ a, outBase + outCount ≤ a → a < outBase + outCap →
      ¬ InSHPool ic₀ nc₀ maxItems maxNodes h a) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (shCollectCorrupted (h, nc₀, outBase, outCount, fuel))) ∧
    shCollectCorruptedSafe w (h, nc₀, outBase, outCount, fuel) s ∧
    let newOut := (Memory.spec 0).clientResult s
      (shCollectCorrupted (h, nc₀, outBase, outCount, fuel))
    let s' := (Memory.spec 0).clientState s
      (shCollectCorrupted (h, nc₀, outBase, outCount, fuel))
    newOut = outCount + ((forestEntries roots).filter
      (fun p => decide (p.1.origKey < p.2))).length ∧
    s'.frontier = s.frontier ∧
    (∀ a, s'.mem a ≠ s.mem a → outBase + outCount ≤ a ∧ a < outBase + newOut) ∧
    SHInv w ic₀ nc₀ maxItems maxNodes h roots created s' ∧
    ((List.range (newOut - outCount)).map (fun i => s'.mem (outBase + outCount + i))).Perm
      (((forestEntries roots).filter (fun p => decide (p.1.origKey < p.2))).map
        (fun p => p.1.val)) ∧
    memoryCost (shCollectCorrupted (h, nc₀, outBase, outCount, fuel)) s ≤
      8 * (h.itemCount - ic₀) := by
  let keys := (List.range (h.nodeCount - nc₀)).map (fun i => (nc₀ + 1) + i)
  let written := keys.flatMap (nodeCorruptedAt roots)
  have hkeys_nd : keys.Nodup :=
    List.Nodup.map_on (fun _ _ _ _ hab => by omega) List.nodup_range
  have hkeys_sub : ∀ e ∈ forestNodeEntries roots, e.1 ∈ keys := by
    intro e he
    have hrng := hinv.nodeIds_range e.1 (forestNodeEntries_map_fst roots ▸ List.mem_map_of_mem he)
    exact List.mem_map.mpr ⟨e.1 - (nc₀ + 1), List.mem_range.mpr (by omega), by omega⟩
  have hperm_fne :
      (keys.flatMap (fun k => (forestNodeEntries roots).filter (fun e => decide (e.1 = k)))).Perm
        (forestNodeEntries roots) :=
    List.flatMap_filter_key_perm Prod.fst hkeys_nd hkeys_sub
  have hwritten_eq : written =
      (keys.flatMap (fun k => (forestNodeEntries roots).filter (fun e => decide (e.1 = k)))).flatMap
        (fun e => corrVals e.2.1 e.2.2) :=
    (List.flatMap_assoc ..).symm
  have hcorr_flat :
      (forestNodeEntries roots).flatMap (fun e => corrVals e.2.1 e.2.2) =
        ((forestEntries roots).filter (fun p => decide (p.1.origKey < p.2))).map
          (fun p => p.1.val) := by
    rw [← forestNodeEntries_flatMap, List.filter_flatMap, List.map_flatMap]
    exact List.flatMap_congr fun ⟨_, ck, items⟩ _ => (filter_map_entries_eq_corrVals ck items).symm
  have hwritten_perm : written.Perm
      (((forestEntries roots).filter (fun p => decide (p.1.origKey < p.2))).map
        (fun p => p.1.val)) := by
    rw [hwritten_eq, ← hcorr_flat]
    exact List.Perm.flatMap_right (fun e => corrVals e.2.1 e.2.2) hperm_fne
  have hwritten_len : written.length =
      ((forestEntries roots).filter (fun p => decide (p.1.origKey < p.2))).length := by
    simpa [List.length_map] using hwritten_perm.length_eq
  obtain ⟨hsafe_it, hft_it⟩ := collectNode_iterate_spec (h.nodeCount - nc₀) (nc₀ + 1) outCount hinv
    (by omega) (by have := hinv.nc_le; omega) hfuel le_rfl hout_lt hout_fit hout_disj
    (hwritten_len.symm ▸ hout_le)
  have hsum_cnt : (keys.map (nodeItemCountAt roots)).sum = (forestEntries roots).length := by
    have hperm_len := (List.Perm.flatMap_right
      (fun ⟨_, ck, items⟩ => items.map (fun it => (it, ck))) hperm_fne).length_eq
    rw [forestNodeEntries_flatMap] at hperm_len
    simp only [List.flatMap_assoc, List.length_flatMap, List.length_map] at hperm_len
    exact hperm_len
  have hnc_fit : Fits w (nc₀ + 1) :=
    hinv.wf.fits_of_lt_frontier
      (by have := hinv.nc_le; have := hinv.nc_max; have := hinv.node_pool_lt; omega)
  have hft : FramedTriple w s (shCollectCorrupted (h, nc₀, outBase, outCount, fuel))
      (8 * (h.itemCount - ic₀))
      (Set.Ico (outBase + outCount) (outBase + outCount + written.length))
      fun newOut s' =>
        s'.frontier = s.frontier ∧
        newOut = outCount + written.length ∧
        SHInv w ic₀ nc₀ maxItems maxNodes h roots created s' ∧
        ∀ j (hj : j < written.length), s'.mem (outBase + outCount + j) = written[j] := by
    have hcost_le : 2 * (h.nodeCount - nc₀) + 4 * (keys.map (nodeItemCountAt roots)).sum ≤
        8 * (h.itemCount - ic₀) := by
      have := hinv.nc_roots_le; have := hinv.forestEntries_length_le; rw [hsum_cnt]; omega
    exact (FramedTriple.call (c₂ := 0) hft_it subset_rfl
      fun r s' ⟨hr, hfr, hinv', hget⟩ _ =>
        FramedTriple.pure ⟨hfr, congrArg Prod.snd hr, hinv', hget⟩).mono
      (by omega) fun _ _ => id
  obtain ⟨hv, hcost, hfr, hmod, hres, hinv', hget⟩ := FramedTriple.realization_of_frontier_eq hft
  refine ⟨hv, ⟨hinv.fits16, hinv.nc_le, hnc_fit, hsafe_it⟩, hres.trans (by rw [hwritten_len]), hfr,
    fun a ha => by obtain ⟨h1, h2⟩ := hmod a ha; exact ⟨h1, by rw [hres]; omega⟩, hinv', ?_, hcost⟩
  have hrange_eq : (List.range (((Memory.spec 0).clientResult s
      (shCollectCorrupted (h, nc₀, outBase, outCount, fuel))) - outCount)).map
      (fun i => ((Memory.spec 0).clientState s
        (shCollectCorrupted (h, nc₀, outBase, outCount, fuel))).mem
          (outBase + outCount + i)) = written := by
    rw [hres, Nat.add_sub_cancel_left]
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    simp only [List.length_map, List.length_range] at hi₁
    simpa only [List.getElem_map, List.getElem_range] using hget i hi₁
  exact hrange_eq.symm ▸ hwritten_perm

end Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap
