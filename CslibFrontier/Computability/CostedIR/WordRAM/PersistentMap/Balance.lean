/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.AVL
import CslibFrontier.Computability.WordRAM.Sequence
import CslibFrontier.Computability.WordRAM.Width

/-!
# AVL rebalancing, search-path zippers, and `O(1)` Word-RAM node allocation for `CostedIR`

Layers AVL rebalancing (`AVLTree.balance`), search-path zipper reconstruction (`MapAVL.ZipperValid`,
`MapAVL.rebuildBalance`), 3-word arena path stacks (`MapAVL.PathStackRep`), and the certified
`O(1)` Word-RAM node-allocation and rebalancing routines (`mkNodeCode`, `loadNode4`, `balanceCode`)
onto `CslibFrontier/Computability/CostedIR/WordRAM/PersistentMap/AVL.lean` (part of #2205).

Structural cached-height consistency (`AVLTree.heightConsistent_balance`), balance preservation, and
height bounds (`AVLTree.balanced_and_height_balance`) are reused directly from
`CslibFrontier/DataStructure/AVLTree/Basic.lean` without re-proving rotation height casework.

## Main definitions

- `MapAVL.parentTree`, `MapAVL.rebuildBalance`, `MapAVL.ZipperValid`, `MapAVL.PathStackRep`:
  search-path zipper model, upwards AVL rebalancing, validity predicate, and 3-word arena stack
  layout `[parentPtr, dirBit, nextFrame]`.
- `mkNodeBank`, `mkNodeCode`, `loadNode4`: `O(1)` 6-word node allocator (`≤ 40` instructions) and
  4-field loader (`10` instructions).
- `balHp`..`balS2`, `balanceLeftDoubleCode`, `balanceLeftSingleCode`, `balanceLeftCode`,
  `balanceRightDoubleCode`, `balanceRightSingleCode`, `balanceRightCode`, `balanceCode`: `O(1)`
  single/double AVL rebalancing routine on `Fin 24` (`≤ 168` instructions, `≤ 18` arena words;
  internal scratch indices and branch helpers are exposed solely so `@[expose] def balanceCode`
  shares one definition with its proofs and stays reducible for concrete `Code.eval` clients).

## Main results

- `MapAVL.rebuildBalance_spec`, `MapAVL.ZipperValid.hole_subset_origRoot`,
  `MapAVL.ZipperValid.hole_numNodes_le`, `MapAVL.ZipperValid.origRoot_get_eq_none_of_nil`:
  full zipper correctness preserving `MapAVL.Valid`, updating `numNodes` by `δ`, and refining
  `mSetVal` up to `MapEquiv`.
- `mkNodeCode_execWithin`, `loadNode4_exec`, `balanceCode_execWithin`: certified Word-RAM execution
  theorems for `O(1)` node creation, loading, and rebalancing.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM
open Cslib.DataStructure (AVLTree)

namespace MapAVL

/-! ## 1. Pure Rotations, Rebalancing, and Size/Height Bounds -/

section Structure

variable {α β : Type}

private theorem toList_node' (kv : α × β) (h : ℕ) (l r : MapAVL α β) :
    MapAVL.toList (.node kv h l r) = l.toList ++ kv :: r.toList := rfl

private theorem toList_mkNode (kv : α × β) (l r : MapAVL α β) :
    MapAVL.toList (AVLTree.mkNode kv l r) = l.toList ++ kv :: r.toList := rfl

private theorem toList_rotateRight (kv : α × β) (l r : MapAVL α β) :
    MapAVL.toList (AVLTree.rotateRight kv l r) = l.toList ++ kv :: r.toList := by
  cases l with
  | nil => rfl
  | node lkv _ ll lr =>
    simp [AVLTree.rotateRight, AVLTree.mkNode, toList_node', List.append_assoc]

private theorem toList_rotateLeft (kv : α × β) (l r : MapAVL α β) :
    MapAVL.toList (AVLTree.rotateLeft kv l r) = l.toList ++ kv :: r.toList := by
  cases r with
  | nil => rfl
  | node rkv _ rl rr =>
    simp [AVLTree.rotateLeft, AVLTree.mkNode, toList_node', List.append_assoc]

private theorem toList_balance (kv : α × β) (l r : MapAVL α β) :
    MapAVL.toList (AVLTree.balance kv l r) = l.toList ++ kv :: r.toList := by
  unfold AVLTree.balance
  repeat' split
  all_goals simp [toList_rotateRight, toList_rotateLeft, toList_mkNode, toList_node',
    List.append_assoc]

/-- `AVLTree.balance` preserves total node count. -/
theorem numNodes_balance (kv : α × β) (l r : MapAVL α β) :
    (AVLTree.balance kv l r).numNodes = l.numNodes + 1 + r.numNodes := by
  rw [numNodes_eq_length_toList, toList_balance, List.length_append, List.length_cons,
    ← numNodes_eq_length_toList, ← numNodes_eq_length_toList]
  omega

private theorem height_le_numNodes {t : MapAVL α β} (hc : t.HeightConsistent) :
    t.cachedHeight ≤ t.numNodes :=
  (AVLTree.cachedHeight_eq_height hc).trans_le t.toBinaryTree.height_le_numNodes

end Structure

/-! ## 2. Ordering Preservation and Zipper Reconstruction -/

section Ordered

variable {B : Type} {S : SortInterp B} {O : OpSig B} {k v : Ty B}
  {OI : OpsInterp S O} {eqE ltE : Expr O [k, k] .bool}

private theorem ordered_rotateRight (hord : LawfulMapOrd OI eqE ltE)
    {k₀ : k.denote S} {v₀ : v.denote S} {l r : MapAVL (k.denote S) (v.denote S)}
    (hl : Ordered OI ltE l) (hr : Ordered OI ltE r)
    (hl_k : ∀ p ∈ l.toList, ltE.eval OI (.cons p.1 (.cons k₀ .nil)) = true)
    (hk_r : ∀ p ∈ r.toList, ltE.eval OI (.cons k₀ (.cons p.1 .nil)) = true) :
    Ordered OI ltE (AVLTree.rotateRight (k₀, v₀) l r) := by
  cases l with
  | nil => exact ⟨hl, hr, hl_k, hk_r⟩
  | node lkv _ ll lr =>
    rcases lkv with ⟨lk, lv⟩
    obtain ⟨holl, holr, hll_lk, hlk_lr⟩ := hl
    have hlk_k := hl_k (lk, lv) (by simp)
    refine ⟨holl, ⟨holr, hr, fun p hp => hl_k p (by simp [hp]), hk_r⟩, hll_lk, fun p hp => ?_⟩
    simp only [toList_mkNode, List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | hp
    exacts [hlk_lr p hp, hlk_k, hord.lt_trans _ _ _ hlk_k (hk_r p hp)]

private theorem ordered_rotateLeft (hord : LawfulMapOrd OI eqE ltE)
    {k₀ : k.denote S} {v₀ : v.denote S} {l r : MapAVL (k.denote S) (v.denote S)}
    (hl : Ordered OI ltE l) (hr : Ordered OI ltE r)
    (hl_k : ∀ p ∈ l.toList, ltE.eval OI (.cons p.1 (.cons k₀ .nil)) = true)
    (hk_r : ∀ p ∈ r.toList, ltE.eval OI (.cons k₀ (.cons p.1 .nil)) = true) :
    Ordered OI ltE (AVLTree.rotateLeft (k₀, v₀) l r) := by
  cases r with
  | nil => exact ⟨hl, hr, hl_k, hk_r⟩
  | node rkv _ rl rr =>
    rcases rkv with ⟨rk, rv⟩
    obtain ⟨horl, horr, hrl_rk, hrk_rr⟩ := hr
    have hk_rk := hk_r (rk, rv) (by simp)
    refine ⟨⟨hl, horl, hl_k, fun p hp => hk_r p (by simp [hp])⟩, horr, fun p hp => ?_, hrk_rr⟩
    simp only [toList_mkNode, List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | hp
    exacts [hord.lt_trans _ _ _ (hl_k p hp) hk_rk, hk_rk, hrl_rk p hp]

private theorem ordered_balance (hord : LawfulMapOrd OI eqE ltE)
    {k₀ : k.denote S} {v₀ : v.denote S} {l r : MapAVL (k.denote S) (v.denote S)}
    (hl : Ordered OI ltE l) (hr : Ordered OI ltE r)
    (hl_k : ∀ p ∈ l.toList, ltE.eval OI (.cons p.1 (.cons k₀ .nil)) = true)
    (hk_r : ∀ p ∈ r.toList, ltE.eval OI (.cons k₀ (.cons p.1 .nil)) = true) :
    Ordered OI ltE (AVLTree.balance (k₀, v₀) l r) := by
  unfold AVLTree.balance
  split
  · cases l with
    | nil => exact ⟨hl, hr, hl_k, hk_r⟩
    | node lkv _ ll lr =>
      rcases lkv with ⟨lk, lv⟩
      dsimp only
      split
      · exact ordered_rotateRight hord hl hr hl_k hk_r
      · refine ordered_rotateRight hord
          (ordered_rotateLeft hord hl.1 hl.2.1 hl.2.2.1 hl.2.2.2) hr
          (fun p hp => hl_k p (by simpa [toList_rotateLeft] using hp)) hk_r
  · split
    · cases r with
      | nil => exact ⟨hl, hr, hl_k, hk_r⟩
      | node rkv _ rl rr =>
        rcases rkv with ⟨rk, rv⟩
        dsimp only
        split
        · exact ordered_rotateLeft hord hl hr hl_k hk_r
        · refine ordered_rotateLeft hord hl
            (ordered_rotateRight hord hr.1 hr.2.1 hr.2.2.1 hr.2.2.2)
            hl_k (fun p hp => hk_r p (by simpa [toList_rotateRight] using hp))
    · exact ⟨hl, hr, hl_k, hk_r⟩

private theorem valid_and_height_balance (hord : LawfulMapOrd OI eqE ltE)
    (k₀ : k.denote S) (v₀ : v.denote S) {l r : MapAVL (k.denote S) (v.denote S)}
    (hl : Valid OI ltE l) (hr : Valid OI ltE r)
    (hl_k : ∀ p ∈ l.toList, ltE.eval OI (.cons p.1 (.cons k₀ .nil)) = true)
    (hk_r : ∀ p ∈ r.toList, ltE.eval OI (.cons k₀ (.cons p.1 .nil)) = true)
    (hlr : l.cachedHeight ≤ r.cachedHeight + 2)
    (hrl : r.cachedHeight ≤ l.cachedHeight + 2) :
    Valid OI ltE (AVLTree.balance (k₀, v₀) l r) ∧
      max l.cachedHeight r.cachedHeight ≤ (AVLTree.balance (k₀, v₀) l r).cachedHeight ∧
      (AVLTree.balance (k₀, v₀) l r).cachedHeight ≤ 1 + max l.cachedHeight r.cachedHeight ∧
      (l.cachedHeight ≤ r.cachedHeight + 1 → r.cachedHeight ≤ l.cachedHeight + 1 →
        (AVLTree.balance (k₀, v₀) l r).cachedHeight = 1 + max l.cachedHeight r.cachedHeight) := by
  have hb := AVLTree.balanced_and_height_balance (k₀, v₀) hl.2.1 hr.2.1 hl.2.2 hr.2.2 hlr hrl
  exact ⟨⟨ordered_balance hord hl.1 hr.1 hl_k hk_r,
    AVLTree.heightConsistent_balance hl.2.1 hr.2.1, hb.1⟩, hb.2⟩

/-- Combine a child `hole` and sibling `sib` with parent `(pk, pv)` along direction `dir`
(`false` = `hole` is left child, `true` = `hole` is right child). -/
@[expose] def parentTree {α β : Type} (pk : α) (pv : β) (dir : Bool)
    (hole sib : MapAVL α β) : MapAVL α β :=
  if dir then .node (pk, pv) (max sib.cachedHeight hole.cachedHeight + 1) sib hole
  else .node (pk, pv) (max hole.cachedHeight sib.cachedHeight + 1) hole sib

/-- Rebalance upwards along a zipper stack of `(parentKey, parentVal, dir, sibling)`. -/
@[expose] def rebuildBalance {α β : Type} :
    List (α × β × Bool × MapAVL α β) → MapAVL α β → MapAVL α β
  | [], t => t
  | (pk, pv, false, r) :: rest, t => rebuildBalance rest (AVLTree.balance (pk, pv) t r)
  | (pk, pv, true, l) :: rest, t => rebuildBalance rest (AVLTree.balance (pk, pv) l t)

/-- Validity of a search-path zipper from `origRoot` down to `hole` for key `key`. -/
@[expose] def ZipperValid (OI : OpsInterp S O) (ltE : Expr O [k, k] .bool)
    (key : k.denote S) :
    List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S)) →
    MapAVL (k.denote S) (v.denote S) → MapAVL (k.denote S) (v.denote S) → Prop
  | [], hole, origRoot => hole = origRoot
  | (pk, pv, dir, sib) :: rest, hole, origRoot =>
    let p := parentTree pk pv dir hole sib
    Valid OI ltE p ∧
    (if dir then ltE.eval OI (.cons pk (.cons key .nil)) = true
     else ltE.eval OI (.cons key (.cons pk .nil)) = true) ∧
    ZipperValid OI ltE key rest p origRoot

private theorem rebuildBalance_step_toList {B : Type} {S : SortInterp B} {O : OpSig B}
    {k v : Ty B} {OI : OpsInterp S O} {eqE : Expr O [k, k] .bool}
    (hord : LawfulMapEq OI eqE) (pk : k.denote S) (pv : v.denote S) (dir : Bool)
    (key : k.denote S) {hole newHole sib : MapAVL (k.denote S) (v.denote S)}
    (hkeys : ∀ p ∈ newHole.toList,
      eqE.eval OI (.cons p.1 (.cons key .nil)) = true ∨
      ∃ q ∈ hole.toList, eqE.eval OI (.cons p.1 (.cons q.1 .nil)) = true) :
    let p := parentTree pk pv dir hole sib
    let p' : MapAVL (k.denote S) (v.denote S) :=
      if dir then AVLTree.balance (pk, pv) sib newHole else AVLTree.balance (pk, pv) newHole sib
    ∀ q ∈ p'.toList,
      eqE.eval OI (.cons q.1 (.cons key .nil)) = true ∨
      ∃ q₀ ∈ p.toList, eqE.eval OI (.cons q.1 (.cons q₀.1 .nil)) = true := by
  intro p p' q hq
  cases dir <;>
    simp only [p', ↓reduceIte, Bool.false_eq_true, toList_balance, List.mem_append, List.mem_cons]
      at hq
  · rcases hq with hq | rfl | hq
    · exact (hkeys q hq).imp_right fun ⟨q₀, hq₀, h⟩ => ⟨q₀, by simp [p, parentTree, hq₀], h⟩
    · exact Or.inr ⟨(pk, pv), by simp [p, parentTree], hord.eq_refl _⟩
    · exact Or.inr ⟨q, by simp [p, parentTree, hq], hord.eq_refl _⟩
  · rcases hq with hq | rfl | hq
    · exact Or.inr ⟨q, by simp [p, parentTree, hq], hord.eq_refl _⟩
    · exact Or.inr ⟨(pk, pv), by simp [p, parentTree], hord.eq_refl _⟩
    · exact (hkeys q hq).imp_right fun ⟨q₀, hq₀, h⟩ => ⟨q₀, by simp [p, parentTree, hq₀], h⟩

private theorem parent_height_bounds {α β : Type} (pk : α) (pv : β) (dir : Bool)
    {hole newHole sib p' : MapAVL α β}
    (hhLo : hole.cachedHeight ≤ newHole.cachedHeight)
    (hhHi : newHole.cachedHeight ≤ hole.cachedHeight + 1)
    (hhs : hole.cachedHeight ≤ sib.cachedHeight + 1 ∧ sib.cachedHeight ≤ hole.cachedHeight + 1)
    (hlo : max newHole.cachedHeight sib.cachedHeight ≤ p'.cachedHeight)
    (hhi : p'.cachedHeight ≤ 1 + max newHole.cachedHeight sib.cachedHeight)
    (heqH : newHole.cachedHeight ≤ sib.cachedHeight + 1 →
      sib.cachedHeight ≤ newHole.cachedHeight + 1 →
      p'.cachedHeight = 1 + max newHole.cachedHeight sib.cachedHeight) :
    (parentTree pk pv dir hole sib).cachedHeight ≤ p'.cachedHeight ∧
      p'.cachedHeight ≤ (parentTree pk pv dir hole sib).cachedHeight + 1 := by
  have hpLo : (parentTree pk pv dir hole sib).cachedHeight ≤ p'.cachedHeight := by
    by_cases hbal : newHole.cachedHeight ≤ sib.cachedHeight + 1 ∧
        sib.cachedHeight ≤ newHole.cachedHeight + 1
    · rw [heqH hbal.1 hbal.2]; cases dir <;> simp [parentTree] <;> omega
    · cases dir <;> simp [parentTree] <;> omega
  exact ⟨hpLo, by cases dir <;> simp [parentTree] <;> omega⟩

private theorem key_sep_of_equiv {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
    {k v : Ty B} {eqE : Expr O [k, k] .bool} (P : k.denote S → Prop)
    (hcongr : ∀ a b, eqE.eval OI (.cons a (.cons b .nil)) = true → P b → P a)
    {key : k.denote S} {hole newHole : MapAVL (k.denote S) (v.denote S)} (hkey : P key)
    (hhole : ∀ q ∈ hole.toList, P q.1)
    (hkeys : ∀ p ∈ newHole.toList, eqE.eval OI (.cons p.1 (.cons key .nil)) = true ∨
      ∃ q ∈ hole.toList, eqE.eval OI (.cons p.1 (.cons q.1 .nil)) = true) :
    ∀ p ∈ newHole.toList, P p.1 := fun p hp =>
  (hkeys p hp).elim (fun h => hcongr _ _ h hkey) fun ⟨q, hq, h⟩ => hcongr _ _ h (hhole q hq)

private theorem rebuildBalance_step_valid (hord : LawfulMapOrd OI eqE ltE)
    (pk : k.denote S) (pv : v.denote S) (dir : Bool) (key : k.denote S)
    {hole newHole sib : MapAVL (k.denote S) (v.denote S)}
    (hpValid : Valid OI ltE (parentTree pk pv dir hole sib))
    (hlt : if dir then ltE.eval OI (.cons pk (.cons key .nil)) = true
      else ltE.eval OI (.cons key (.cons pk .nil)) = true)
    (hnewV : Valid OI ltE newHole)
    (hhLo : hole.cachedHeight ≤ newHole.cachedHeight)
    (hhHi : newHole.cachedHeight ≤ hole.cachedHeight + 1)
    (hkeys : ∀ p ∈ newHole.toList,
      eqE.eval OI (.cons p.1 (.cons key .nil)) = true ∨
      ∃ q ∈ hole.toList, eqE.eval OI (.cons p.1 (.cons q.1 .nil)) = true) :
    let p := parentTree pk pv dir hole sib
    let p' : MapAVL (k.denote S) (v.denote S) :=
      if dir then AVLTree.balance (pk, pv) sib newHole else AVLTree.balance (pk, pv) newHole sib
    Valid OI ltE p' ∧ p.cachedHeight ≤ p'.cachedHeight ∧ p'.cachedHeight ≤ p.cachedHeight + 1 ∧
      ∀ q ∈ p'.toList,
        eqE.eval OI (.cons q.1 (.cons key .nil)) = true ∨
        ∃ q₀ ∈ p.toList, eqE.eval OI (.cons q.1 (.cons q₀.1 .nil)) = true := by
  have htl := rebuildBalance_step_toList (sib := sib) hord.toLawfulMapEq pk pv dir key hkeys
  cases dir
  · obtain ⟨⟨_, hor, hl_pk, hpk_r⟩, ⟨_, _, hcr⟩, ⟨hl1, hl2, _, hbr⟩⟩ := hpValid
    obtain ⟨hv', hlo, hhi, heqH⟩ := valid_and_height_balance hord pk pv hnewV ⟨hor, hcr, hbr⟩
      (key_sep_of_equiv (fun a => ltE.eval OI (.cons a (.cons pk .nil)) = true)
        (fun _ _ h hlt' => hord.lt_congr_left _ _ _ h ▸ hlt') hlt hl_pk hkeys)
      hpk_r (by omega) (by omega)
    have ⟨hpLo, hpHi⟩ := parent_height_bounds pk pv false hhLo hhHi ⟨hl1, hl2⟩ hlo hhi heqH
    exact ⟨hv', hpLo, hpHi, htl⟩
  · obtain ⟨⟨hol, _, hl_pk, hpk_r⟩, ⟨_, hcl, _⟩, ⟨hr1, hr2, hbl, _⟩⟩ := hpValid
    obtain ⟨hv', hlo, hhi, heqH⟩ := valid_and_height_balance hord pk pv ⟨hol, hcl, hbl⟩ hnewV
      hl_pk (key_sep_of_equiv (fun a => ltE.eval OI (.cons pk (.cons a .nil)) = true)
        (fun _ _ h hlt' => hord.lt_congr_right _ _ _ h ▸ hlt') hlt hpk_r hkeys)
      (by omega) (by omega)
    have ⟨hpLo, hpHi⟩ := parent_height_bounds pk pv true hhLo hhHi ⟨hr2, hr1⟩
      (p' := AVLTree.balance (pk, pv) sib newHole)
      (by omega) (by omega) (fun h1 h2 => by rw [heqH h2 h1]; omega)
    exact ⟨hv', hpLo, hpHi, htl⟩

private theorem rebuildBalance_step_get (hord : LawfulMapOrd OI eqE ltE)
    (pk : k.denote S) (pv : v.denote S) (dir : Bool) (key : k.denote S) (val : v.denote S)
    {hole newHole sib : MapAVL (k.denote S) (v.denote S)}
    (hpOrd : Ordered OI ltE (parentTree pk pv dir hole sib))
    (hlt : if dir then ltE.eval OI (.cons pk (.cons key .nil)) = true
      else ltE.eval OI (.cons key (.cons pk .nil)) = true)
    (hnewOrd : Ordered OI ltE newHole) (hp'Ord : Ordered OI ltE
      (if dir then AVLTree.balance (pk, pv) sib newHole
       else AVLTree.balance (pk, pv) newHole sib))
    (hget : ∀ x, newHole.get OI eqE ltE x =
      if eqE.eval OI (.cons x (.cons key .nil)) then some val else hole.get OI eqE ltE x) :
    let p := parentTree pk pv dir hole sib
    let p' : MapAVL (k.denote S) (v.denote S) :=
      if dir then AVLTree.balance (pk, pv) sib newHole else AVLTree.balance (pk, pv) newHole sib
    ∀ x, p'.get OI eqE ltE x =
      if eqE.eval OI (.cons x (.cons key .nil)) then some val else p.get OI eqE ltE x := by
  intro p p' x
  cases dir <;> dsimp only [p', parentTree] at hpOrd ⊢ <;>
    obtain ⟨hol, hor, hl_pk, hpk_r⟩ := hpOrd <;>
    simp only [↓reduceIte, Bool.false_eq_true] at hp'Ord ⊢ <;>
    rw [Ordered.get_eq_mapLookup hord x hp'Ord, toList_balance, mapLookup_append, mapLookup_cons,
      ← Ordered.get_eq_mapLookup hord x hnewOrd, hget x]
  · by_cases hxk : eqE.eval OI (.cons x (.cons key .nil)) = true
    · have hltX : ltE.eval OI (.cons x (.cons pk .nil)) = true :=
        hord.lt_congr_left x key pk hxk ▸ hlt
      have hxpk : eqE.eval OI (.cons pk (.cons x .nil)) = false :=
        (hord.eq_symm x pk).symm ▸ hord.lt_not_eq hltX
      have hxr := mapLookup_eq_none_of_gt hord fun q hq => hord.lt_trans _ _ _ (hltX) (hpk_r q hq)
      simp [hxk, hxpk, hxr]
    · have hxk' : eqE.eval OI (.cons x (.cons key .nil)) = false := Bool.eq_false_iff.2 hxk
      have hpOrdF : Ordered OI ltE (parentTree pk pv false hole sib) := ⟨hol, hor, hl_pk, hpk_r⟩
      rw [Ordered.get_eq_mapLookup hord x hpOrdF]
      simp only [hxk', Bool.false_eq_true, ↓reduceIte, parentTree, toList_node,
        mapLookup_append, mapLookup_cons, Ordered.get_eq_mapLookup hord x hol]
  · by_cases hxk : eqE.eval OI (.cons x (.cons key .nil)) = true
    · have hltX : ltE.eval OI (.cons pk (.cons x .nil)) = true :=
        hord.lt_congr_right pk x key hxk ▸ hlt
      have hpkx : eqE.eval OI (.cons pk (.cons x .nil)) = false := hord.lt_not_eq hltX
      have hxl := mapLookup_eq_none_of_lt hord fun q hq => hord.lt_trans _ _ _ (hl_pk q hq) hltX
      simp [hxk, hpkx, hxl]
    · have hxk' : eqE.eval OI (.cons x (.cons key .nil)) = false := Bool.eq_false_iff.2 hxk
      have hpOrdT : Ordered OI ltE (parentTree pk pv true hole sib) := ⟨hol, hor, hl_pk, hpk_r⟩
      rw [Ordered.get_eq_mapLookup hord x hpOrdT]
      simp only [hxk', Bool.false_eq_true, ↓reduceIte, parentTree, toList_node,
        mapLookup_append, mapLookup_cons, Ordered.get_eq_mapLookup hord x hor]

/-- Full specification of `rebuildBalance` along a valid zipper: preserves `Valid`, updates
`numNodes` by `δ`, and refines `mSetVal` up to `MapEquiv`. -/
theorem rebuildBalance_spec (hord : LawfulMapOrd OI eqE ltE) {cap δ : ℕ}
    (key : k.denote S) (val : v.denote S)
    {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    {hole origRoot newHole : MapAVL (k.denote S) (v.denote S)}
    (hz : ZipperValid OI ltE key stack hole origRoot)
    (horig : Valid OI ltE origRoot) (hcap : origRoot.numNodes ≤ cap)
    (hnewV : Valid OI ltE newHole)
    (hsz : newHole.numNodes = hole.numNodes + δ)
    (hhLo : hole.cachedHeight ≤ newHole.cachedHeight)
    (hhHi : newHole.cachedHeight ≤ hole.cachedHeight + 1)
    (hkeys : ∀ p ∈ newHole.toList,
      eqE.eval OI (.cons p.1 (.cons key .nil)) = true ∨
      ∃ q ∈ hole.toList, eqE.eval OI (.cons p.1 (.cons q.1 .nil)) = true)
    (hget : ∀ x, newHole.get OI eqE ltE x =
      if eqE.eval OI (.cons x (.cons key .nil)) then some val else hole.get OI eqE ltE x)
    (hroom : (mapLookup OI eqE origRoot.toList key).isSome ∨ origRoot.numNodes < cap) :
    let res := rebuildBalance stack newHole
    Valid OI ltE res ∧
      res.numNodes = origRoot.numNodes + δ ∧
      MapEquiv OI eqE res.toList (mSetVal OI cap eqE origRoot.toList key val) := by
  induction stack generalizing hole newHole with
  | nil =>
    obtain rfl : hole = origRoot := hz
    refine ⟨hnewV, by rw [rebuildBalance, hsz], fun x => ?_⟩
    rw [rebuildBalance, ← Ordered.get_eq_mapLookup hord x hnewV.1, hget x,
      Ordered.get_eq_mapLookup hord x horig.1,
      mapLookup_mSetVal hord.toLawfulMapEq (numNodes_eq_length_toList hole ▸ hcap)]
    simp only [numNodes_eq_length_toList hole] at hroom
    simp [hroom]
  | cons hd rest ih =>
    rcases hd with ⟨pk, pv, dir, sib⟩
    obtain ⟨hpValid, hlt, hz'⟩ := hz
    obtain ⟨hv', hpLo, hpHi, hkeys'⟩ :=
      rebuildBalance_step_valid hord pk pv dir key hpValid hlt hnewV hhLo hhHi hkeys
    have hget' :=
      rebuildBalance_step_get hord pk pv dir key val hpValid.1 hlt hnewV.1 hv'.1 hget
    cases dir
    · have hsz' : (AVLTree.balance (pk, pv) newHole sib).numNodes =
          (parentTree pk pv false hole sib).numNodes + δ := by
        simp only [numNodes_balance, parentTree, Bool.false_eq_true, ↓reduceIte,
          AVLTree.numNodes_node, hsz]
        omega
      exact ih hz' hv' hsz' hpLo hpHi hkeys' hget'
    · have hsz' : (AVLTree.balance (pk, pv) sib newHole).numNodes =
          (parentTree pk pv true hole sib).numNodes + δ := by
        simp only [numNodes_balance, parentTree, ↓reduceIte, AVLTree.numNodes_node, hsz]
        omega
      exact ih hz' hv' hsz' hpLo hpHi hkeys' hget'

/-- Every pair in `hole.toList` belongs to `origRoot.toList` along a valid zipper. -/
theorem ZipperValid.hole_subset_origRoot
    {key : k.denote S}
    {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    {hole origRoot : MapAVL (k.denote S) (v.denote S)}
    (hz : ZipperValid OI ltE key stack hole origRoot) :
    ∀ p ∈ hole.toList, p ∈ origRoot.toList := by
  induction stack generalizing hole with
  | nil =>
    obtain rfl : hole = origRoot := hz
    exact fun _ h => h
  | cons hd rest ih =>
    rcases hd with ⟨pk, pv, dir, sib⟩
    refine fun p hp => ih hz.2.2 p ?_
    cases dir <;> simp [parentTree, hp]

/-- Along a valid zipper, `hole.numNodes ≤ origRoot.numNodes`. -/
theorem ZipperValid.hole_numNodes_le
    {key : k.denote S}
    {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    {hole origRoot : MapAVL (k.denote S) (v.denote S)}
    (hz : ZipperValid OI ltE key stack hole origRoot) :
    hole.numNodes ≤ origRoot.numNodes := by
  induction stack generalizing hole with
  | nil => obtain rfl : hole = origRoot := hz; exact le_rfl
  | cons hd rest ih =>
    rcases hd with ⟨pk, pv, dir, sib⟩
    have h := ih hz.2.2
    cases dir <;> simp only [parentTree, Bool.false_eq_true, ↓reduceIte,
      AVLTree.numNodes_node] at h <;> omega

/-- If searching for `key` under a valid zipper reaches `.nil`, `origRoot.get` returns `none`. -/
theorem ZipperValid.origRoot_get_eq_none_of_nil (hord : LawfulMapOrd OI eqE ltE)
    {key : k.denote S}
    {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)}
    (hz : ZipperValid OI ltE key stack .nil origRoot) :
    origRoot.get OI eqE ltE key = none := by
  have h : ∀ hole, ZipperValid OI ltE key stack hole origRoot →
      hole.get OI eqE ltE key = none → origRoot.get OI eqE ltE key = none := by
    clear hz
    induction stack with
    | nil => intro hole rfl hg; exact hg
    | cons hd rest ih =>
      intro hole ⟨_, hlt, hz'⟩ hg
      rcases hd with ⟨pk, pv, dir, sib⟩
      refine ih (parentTree pk pv dir hole sib) hz' ?_
      cases dir
      · simp only [Bool.false_eq_true, ↓reduceIte] at hlt
        have hne : eqE.eval OI (.cons pk (.cons key .nil)) = false := by
          rw [hord.eq_symm]; exact hord.lt_not_eq hlt
        simpa only [parentTree, Bool.false_eq_true, ↓reduceIte, get, hne, hlt] using hg
      · simp only [↓reduceIte] at hlt
        have hne : eqE.eval OI (.cons pk (.cons key .nil)) = false := hord.lt_not_eq hlt
        have hnlt : ltE.eval OI (.cons key (.cons pk .nil)) = false :=
          Bool.eq_false_iff.2 fun h =>
            Bool.false_ne_true ((hord.lt_irrefl key).symm.trans (hord.lt_trans _ _ _ h hlt))
        simpa only [parentTree, Bool.false_eq_true, ↓reduceIte, get, hne, hnlt] using hg
  exact h .nil hz rfl

/-- Replacing an existing node's equivalent key and value preserves `Valid`, size, and height,
and satisfies the local update conditions for `rebuildBalance_spec` (`δ = 0`). -/
theorem Valid.replace_root_key (hord : LawfulMapOrd OI eqE ltE)
    {k₀ key : k.denote S} {v₀ val : v.denote S} {h : ℕ}
    {l r : MapAVL (k.denote S) (v.denote S)}
    (hv : Valid OI ltE (.node (k₀, v₀) h l r))
    (heq : eqE.eval OI (.cons k₀ (.cons key .nil)) = true) :
    let hole : MapAVL (k.denote S) (v.denote S) := .node (k₀, v₀) h l r
    let newHole : MapAVL (k.denote S) (v.denote S) := .node (key, val) h l r
    Valid OI ltE newHole ∧
      (∀ p ∈ newHole.toList,
        eqE.eval OI (.cons p.1 (.cons key .nil)) = true ∨
        ∃ q ∈ hole.toList, eqE.eval OI (.cons p.1 (.cons q.1 .nil)) = true) ∧
      (∀ x, newHole.get OI eqE ltE x =
        if eqE.eval OI (.cons x (.cons key .nil)) then some val else hole.get OI eqE ltE x) := by
  obtain ⟨⟨hol, hor, hl_k, hk_r⟩, hhc, hbal⟩ := hv
  refine ⟨⟨⟨hol, hor, fun p hp => by
      simpa only [hord.lt_congr_right p.1 k₀ key heq] using hl_k p hp,
      fun p hp => by
      simpa only [hord.lt_congr_left key k₀ p.1 ((hord.eq_symm _ _).trans heq)] using hk_r p hp⟩,
    hhc, hbal⟩, fun p hp => ?_, fun x => ?_⟩
  · simp only [toList_node, List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | hp
    · exact Or.inr ⟨p, by simp [hp], hord.eq_refl _⟩
    · exact Or.inl (hord.eq_refl _)
    · exact Or.inr ⟨p, by simp [hp], hord.eq_refl _⟩
  · rw [get, get]
    by_cases hxk : eqE.eval OI (.cons x (.cons key .nil)) = true
    · have hkx : eqE.eval OI (.cons key (.cons x .nil)) = true := (hord.eq_symm _ _).trans hxk
      simp [hxk, hkx]
    · have hxk' : eqE.eval OI (.cons x (.cons key .nil)) = false := Bool.eq_false_iff.2 hxk
      have hkx : eqE.eval OI (.cons key (.cons x .nil)) = false := by
        rw [hord.eq_symm]; exact hxk'
      have hk0x : eqE.eval OI (.cons k₀ (.cons x .nil)) = false :=
        Bool.eq_false_iff.2 fun h =>
          hxk (hord.eq_trans x k₀ key ((hord.eq_symm _ _).trans h) heq)
      have hltEq : ltE.eval OI (.cons x (.cons key .nil)) =
          ltE.eval OI (.cons x (.cons k₀ .nil)) := by
        rw [hord.lt_congr_right x k₀ key heq]
      simp [hxk', hkx, hk0x, hltEq]

/-- Every key in `rebuildBalance stack newHole` is either `key` or an existing key of `origRoot`,
assuming every key in `newHole` is either `key` or a key of `hole`. -/
theorem ZipperValid.rebuildBalance_keys_mem
    {key : k.denote S}
    {stack : List (k.denote S × v.denote S × Bool × MapAVL (k.denote S) (v.denote S))}
    {hole origRoot newHole : MapAVL (k.denote S) (v.denote S)}
    (hz : ZipperValid OI ltE key stack hole origRoot)
    (hnew : ∀ p ∈ newHole.toList, p.1 = key ∨ ∃ q ∈ hole.toList, p.1 = q.1) :
    ∀ p ∈ (rebuildBalance stack newHole).toList,
      p.1 = key ∨ ∃ q ∈ origRoot.toList, p.1 = q.1 := by
  induction stack generalizing hole newHole with
  | nil =>
    obtain rfl : hole = origRoot := hz
    exact hnew
  | cons hd rest ih =>
    rcases hd with ⟨pk, pv, dir, sib⟩
    cases dir
    · refine ih hz.2.2 fun q hq => ?_
      simp only [toList_balance, List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact (hnew q hq).imp_right fun ⟨q₀, hq₀, h⟩ => ⟨q₀, by simp [parentTree, hq₀], h⟩
      · exact Or.inr ⟨(pk, pv), by simp [parentTree], rfl⟩
      · exact Or.inr ⟨q, by simp [parentTree, hq], rfl⟩
    · refine ih hz.2.2 fun q hq => ?_
      simp only [toList_balance, List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact Or.inr ⟨q, by simp [parentTree, hq], rfl⟩
      · exact Or.inr ⟨(pk, pv), by simp [parentTree], rfl⟩
      · exact (hnew q hq).imp_right fun ⟨q₀, hq₀, h⟩ => ⟨q₀, by simp [parentTree, hq₀], h⟩

end Ordered

/-! ## 3. 3-Word Arena Path Stack Representation (`PathStackRep`) -/

/-- 3-word arena frame list `[parentPtr, dirBit, nextFrame]` representing a zipper stack down to
`hole` below frontier `hp` in `mem`. -/
inductive PathStackRep {α β : Type} (w hp : ℕ) (mem : ℕ → ℕ)
    (Rk : α → ℕ → Prop) (Rv : β → ℕ → Prop) :
    List (α × β × Bool × MapAVL α β) → MapAVL α β → ℕ → Prop where
  /-- Empty stack represented by `0`. -/
  | nil (hole : MapAVL α β) : PathStackRep w hp mem Rk Rv [] hole 0
  /-- Frame `[parentPtr, dirBit, nextPtr]` where `parentPtr` represents `parentTree`. -/
  | cons {pk : α} {pv : β} {dir : Bool} {sib hole : MapAVL α β}
      {rest : List (α × β × Bool × MapAVL α β)} {fPtr nPtr nextPtr : ℕ}
      (hpos : 1 ≤ fPtr) (hbound : fPtr + 3 ≤ hp) (hfitPtr : Fits w fPtr)
      (hcell : (Block.mk fPtr 3).Realizes mem ![nPtr, if dir then 1 else 0, nextPtr])
      (hnode : Rep w hp mem Rk Rv (parentTree pk pv dir hole sib) nPtr)
      (hrest : PathStackRep w hp mem Rk Rv rest (parentTree pk pv dir hole sib) nextPtr) :
      PathStackRep w hp mem Rk Rv ((pk, pv, dir, sib) :: rest) hole fPtr

/-- `PathStackRep` is preserved across append-only prefix frames. -/
theorem PathStackRep.frame {α β : Type} {w hp hp' : ℕ} {mem mem' : ℕ → ℕ}
    {Rk Rk' : α → ℕ → Prop} {Rv Rv' : β → ℕ → Prop}
    (hext : PrefixFrame hp hp hp' mem mem')
    (hRk : ∀ k p, Rk k p → Rk' k p) (hRv : ∀ v p, Rv v p → Rv' v p)
    {stack : List (α × β × Bool × MapAVL α β)} {hole : MapAVL α β} {ptr : ℕ}
    (hs : PathStackRep w hp mem Rk Rv stack hole ptr) :
    PathStackRep w hp' mem' Rk' Rv' stack hole ptr := by
  induction hs with
  | nil hole => exact .nil hole
  | cons hpos hbound hfitPtr hcell hnode _ ih =>
    exact .cons hpos (hbound.trans hext.le) hfitPtr (hext.realizes_block hbound hcell)
      (hnode.frame hext hRk hRv) ih

/-- An empty `PathStackRep` is represented by pointer `0`. -/
theorem PathStackRep.nil_ptr {α β : Type} {w hp : ℕ} {mem : ℕ → ℕ}
    {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop} {hole : MapAVL α β} {p : ℕ}
    (h : PathStackRep w hp mem Rk Rv [] hole p) : p = 0 := by
  cases h; rfl

end MapAVL

/-! ## 4. Certified `O(1)` 6-Word Node Allocation (`mkNodeCode`) and Loading (`loadNode4`) -/

section Helpers

private theorem nodup_ne {r n : ℕ} {v : Fin n → Fin r} (hnd : (List.ofFn v).Nodup)
    {i j : Fin n} (hij : i ≠ j := by decide) : v i ≠ v j :=
  fun e => hij (List.nodup_ofFn.1 hnd e)

/-- Internal 12-register implementation of 6-word persistent-map AVL node allocation. -/
@[expose] def mkNodeBank : Code .standard 12 :=
  let hp : Fin 12 := 0; let dst : Fin 12 := 1; let cur : Fin 12 := 2; let zero : Fin 12 := 3
  let one : Fin 12 := 4; let kR : Fin 12 := 5; let vR : Fin 12 := 6; let lR : Fin 12 := 7
  let rR : Fin 12 := 8; let h1 : Fin 12 := 9; let s1 : Fin 12 := 10; let s2 : Fin 12 := 11
  ram[ ⟪mapTreeHeight h1 lR cur zero⟫;
       ⟪mapTreeHeight s1 rR cur zero⟫;
       if h1 < s1 then [ h1 ← s1 + one ] else [ h1 ← h1 + one ];
       ⟪mapTreeSize s1 lR cur zero⟫;
       ⟪mapTreeSize s2 rR cur zero⟫;
       s1 ← s1 + one;
       s1 ← s1 + s2;
       ⟪allocWords hp dst cur one ![kR, vR, lR, rR, h1, s1]⟫ ]

private theorem mkNodeBank_preserves {j : Fin 12}
    (h0 : j ≠ 0) (h1 : j ≠ 1) (h2 : j ≠ 2) (h9 : j ≠ 9) (h10 : j ≠ 10) (h11 : j ≠ 11) :
    mkNodeBank.Preserves j :=
  ⟨readNullableField_preserves 9 7 2 3 4 h9 h2,
   readNullableField_preserves 10 8 2 3 4 h10 h2,
   ⟨by simp [Code.Preserves, Op.dest, Op.bin, h9.symm],
    by simp [Code.Preserves, Op.dest, Op.bin, h9.symm]⟩,
   readNullableField_preserves 10 7 2 3 5 h10 h2,
   readNullableField_preserves 11 8 2 3 5 h11 h2,
   by simp [Code.Preserves, Op.dest, Op.bin, h10.symm],
   by simp [Code.Preserves, Op.dest, Op.bin, h10.symm],
   allocWords_preserves 0 1 2 4 ![5, 6, 7, 8, 9, 10] h0 h1 h2⟩

private theorem mkNodeBank_not_readsWidth : ¬mkNodeBank.ReadsWidth := by
  simp [mkNodeBank, mapTreeHeight, mapTreeSize, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
    readNullableField_not_readsWidth, allocWords_not_readsWidth]

private theorem mkNodeBank_isRandFree : mkNodeBank.IsRandFree :=
  ⟨readNullableField_isRandFree .., readNullableField_isRandFree .., ⟨trivial, trivial⟩,
   readNullableField_isRandFree .., readNullableField_isRandFree .., trivial, trivial,
   allocWords_isRandFree ..⟩

private theorem evalTwoSubtreeFields {B : Type} {S : SortInterp B} {w r : ℕ} [NeZero r]
    {BRep : BaseRepr S w} {k v : Ty B} {l rT : MapAVL (k.denote S) (v.denote S)}
    (f : MapAVL (k.denote S) (v.denote S) → ℕ)
    (prog : Fin r → Fin r → Fin r → Fin r → Code .standard r)
    (hspec : ∀ (dst ptr cur zero : Fin r) (x : Data r) (t : MapAVL (k.denote S) (v.denote S)),
      ptr ≠ cur → x.regs zero = 0 → Fits w (x.regs 0) →
      MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
        (ValRep BRep (x.regs 0) x.mem v) t (x.regs ptr) →
      ∃ y, ExecWithin w (prog dst ptr cur zero) x y 5 ∧ y.regs dst = f t ∧
        y.mem = x.mem ∧ ∀ j, j ≠ dst → j ≠ cur → y.regs j = x.regs j)
    (d1 d2 lR rR cur zero : Fin r) (x : Data r)
    (hlc : lR ≠ cur) (hrc : rR ≠ cur) (hd1c : d1 ≠ cur) (hd12 : d1 ≠ d2)
    (h01 : (0 : Fin r) ≠ d1) (h0c : (0 : Fin r) ≠ cur)
    (hz1 : zero ≠ d1) (hzc : zero ≠ cur) (hr1 : rR ≠ d1)
    (hzero : x.regs zero = 0) (hfit0 : Fits w (x.regs 0))
    (hl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) l (x.regs lR))
    (hr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) rT (x.regs rR)) :
    ∃ x₂, ExecWithin w (.seq (prog d1 lR cur zero) (prog d2 rR cur zero)) x x₂ 10 ∧
      x₂.mem = x.mem ∧ x₂.regs d1 = f l ∧ x₂.regs d2 = f rT ∧
      ∀ j, j ≠ d1 → j ≠ d2 → j ≠ cur → x₂.regs j = x.regs j := by
  obtain ⟨x₁, hx₁, hx₁d1, hx₁m, hx₁r⟩ := hspec d1 lR cur zero x l hlc hzero hfit0 hl
  have h0_1 : x₁.regs 0 = x.regs 0 := hx₁r 0 h01 h0c
  have hr' : MapAVL.Rep w (x₁.regs 0) x₁.mem (ValRep BRep (x₁.regs 0) x₁.mem k)
      (ValRep BRep (x₁.regs 0) x₁.mem v) rT (x₁.regs rR) := by
    rw [h0_1, hx₁m, hx₁r rR hr1 hrc]; exact hr
  obtain ⟨x₂, hx₂, hx₂d2, hx₂m, hx₂r⟩ :=
    hspec d2 rR cur zero x₁ rT hrc ((hx₁r zero hz1 hzc).trans hzero) (h0_1 ▸ hfit0) hr'
  exact ⟨x₂, hx₁.seq hx₂, hx₂m.trans hx₁m, by rw [hx₂r d1 hd12 hd1c, hx₁d1], hx₂d2,
    fun j hj1 hj2 hjc => (hx₂r j hj2 hjc).trans (hx₁r j hj1 hjc)⟩

private theorem mkNodeBank_heights {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {l rT : MapAVL (k.denote S) (v.denote S)} (x : Data 12)
    (hzero : x.regs 3 = 0) (hone : x.regs 4 = 1)
    (hfit0 : Fits w (x.regs 0)) (hfitH : Fits w (max l.cachedHeight rT.cachedHeight + 1))
    (hl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) l (x.regs 7))
    (hr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) rT (x.regs 8)) :
    let r2 : Fin 12 := 2; let r3 : Fin 12 := 3; let r4 : Fin 12 := 4
    let r7 : Fin 12 := 7; let r8 : Fin 12 := 8; let r9 : Fin 12 := 9; let r10 : Fin 12 := 10
    let prepH : Code .standard 12 := ram[
      ⟪mapTreeHeight r9 r7 r2 r3⟫; ⟪mapTreeHeight r10 r8 r2 r3⟫;
      if r9 < r10 then [ r9 ← r10 + r4 ] else [ r9 ← r9 + r4 ] ]
    ∃ x₃, ExecWithin w prepH x x₃ 13 ∧ x₃.mem = x.mem ∧
      x₃.regs 9 = max l.cachedHeight rT.cachedHeight + 1 ∧
      (∀ j : Fin 12, j ≠ 2 → j ≠ 9 → j ≠ 10 → x₃.regs j = x.regs j) := by
  obtain ⟨x₂, hx₂, hx₂m', hx₂9, hx₂10, hx₂r'⟩ := evalTwoSubtreeFields AVLTree.cachedHeight
    mapTreeHeight (fun dst ptr cur zero z t hpc hz hf ht =>
      MapTreeRep.height_execWithin (Rk := ValRep BRep (z.regs 0) z.mem k)
        (Rv := ValRep BRep (z.regs 0) z.mem v) dst ptr cur zero z hpc hz hf ⟨t, ht, rfl, rfl⟩)
    9 10 7 8 2 3 x (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hzero hfit0 hl hr
  have hx₂4 : x₂.regs 4 = 1 := by rw [hx₂r' 4 (by decide) (by decide) (by decide), hone]
  by_cases hlt : l.cachedHeight < rT.cachedHeight
  · have hadd : Fits w (BinOp.add.eval (x₂.regs 10) (x₂.regs 4)) := by
      simpa only [BinOp.eval, hx₂10, hx₂4,
        show rT.cachedHeight + 1 = max l.cachedHeight rT.cachedHeight + 1 by omega] using hfitH
    refine ⟨x₂.set 9 _,
      by simpa only [ExecWithin.seq_assoc] using (hx₂.seq (ExecWithin.branch_pos
        (by simp [Cond.Holds, hx₂9, hx₂10, hlt]) (ExecWithin.bin hadd))).mono (by omega),
      hx₂m', by simp [BinOp.eval, hx₂10, hx₂4]; omega,
      fun j j2 j9 j10 => by simp [Function.update_of_ne j9, hx₂r' j j9 j10 j2]⟩
  · have hadd : Fits w (BinOp.add.eval (x₂.regs 9) (x₂.regs 4)) := by
      simpa only [BinOp.eval, hx₂9, hx₂4,
        show l.cachedHeight + 1 = max l.cachedHeight rT.cachedHeight + 1 by omega] using hfitH
    refine ⟨x₂.set 9 _,
      by simpa only [ExecWithin.seq_assoc] using (hx₂.seq (ExecWithin.branch_neg
        (by simp [Cond.Holds, hx₂9, hx₂10, hlt]) (ExecWithin.bin hadd))).mono (by omega),
      hx₂m', by simp [BinOp.eval, hx₂9, hx₂4]; omega,
      fun j j2 j9 j10 => by simp [Function.update_of_ne j9, hx₂r' j j9 j10 j2]⟩

private theorem mkNodeBank_sizes {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {l rT : MapAVL (k.denote S) (v.denote S)} (x₃ : Data 12)
    (hzero : x₃.regs 3 = 0) (hone : x₃.regs 4 = 1)
    (hfit0 : Fits w (x₃.regs 0)) (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hl : MapAVL.Rep w (x₃.regs 0) x₃.mem (ValRep BRep (x₃.regs 0) x₃.mem k)
      (ValRep BRep (x₃.regs 0) x₃.mem v) l (x₃.regs 7))
    (hr : MapAVL.Rep w (x₃.regs 0) x₃.mem (ValRep BRep (x₃.regs 0) x₃.mem k)
      (ValRep BRep (x₃.regs 0) x₃.mem v) rT (x₃.regs 8)) :
    let r2 : Fin 12 := 2; let r3 : Fin 12 := 3; let r4 : Fin 12 := 4
    let r7 : Fin 12 := 7; let r8 : Fin 12 := 8; let r10 : Fin 12 := 10; let r11 : Fin 12 := 11
    let prepS : Code .standard 12 := ram[
      ⟪mapTreeSize r10 r7 r2 r3⟫; ⟪mapTreeSize r11 r8 r2 r3⟫;
      r10 ← r10 + r4; r10 ← r10 + r11 ]
    ∃ x₇, ExecWithin w prepS x₃ x₇ 12 ∧ x₇.mem = x₃.mem ∧
      x₇.regs 10 = l.numNodes + 1 + rT.numNodes ∧
      (∀ j : Fin 12, j ≠ 2 → j ≠ 10 → j ≠ 11 → x₇.regs j = x₃.regs j) := by
  obtain ⟨x₅, hx₅, hx₅m', hx₅10, hx₅11', hx₅r⟩ := evalTwoSubtreeFields AVLTree.numNodes mapTreeSize
    (fun dst ptr cur zero z t hpc hz hf ht => by
      obtain ⟨y, hy, hlen, hm, hr⟩ :=
        MapTreeRep.size_execWithin (Rk := ValRep BRep (z.regs 0) z.mem k)
          (Rv := ValRep BRep (z.regs 0) z.mem v) dst ptr cur zero z hpc hz hf ⟨t, ht, rfl, rfl⟩
      exact ⟨y, hy, hlen.trans t.numNodes_eq_length_toList.symm, hm, hr⟩)
    10 11 7 8 2 3 x₃ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hzero hfit0 hl hr
  have hx₅4 : x₅.regs 4 = 1 := by rw [hx₅r 4 (by decide) (by decide) (by decide), hone]
  have hadd6 : Fits w (BinOp.add.eval (x₅.regs 10) (x₅.regs 4)) := by
    simpa only [BinOp.eval, hx₅10, hx₅4] using hfitSz.of_le (by omega)
  set x₆ := x₅.set 10 (BinOp.add.eval (x₅.regs 10) (x₅.regs 4))
  have h11ne : (11 : Fin 12) ≠ 10 := by decide
  have hadd7 : Fits w (BinOp.add.eval (x₆.regs 10) (x₆.regs 11)) := by
    simpa only [x₆, Data.set_regs, Function.update_self, Function.update_of_ne h11ne,
      BinOp.eval, hx₅10, hx₅4, hx₅11'] using hfitSz
  set x₇ := x₆.set 10 (BinOp.add.eval (x₆.regs 10) (x₆.regs 11))
  refine ⟨x₇,
    by simpa only [ExecWithin.seq_assoc] using
      (hx₅.seq ((ExecWithin.bin hadd6).seq (ExecWithin.bin hadd7))).mono (by omega),
    hx₅m', by simp [x₇, x₆, BinOp.eval, hx₅10, hx₅4, hx₅11'],
    fun j j2 j10 j11 => by simp [x₇, x₆, Function.update_of_ne j10, hx₅r j j10 j11 j2]⟩

private theorem mkNodeBank_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {k₀ : k.denote S} {v₀ : v.denote S}
    {l rT : MapAVL (k.denote S) (v.denote S)} (x : Data 12)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 3 = 0) (hone : x.regs 4 = 1)
    (hfitHp : Fits w (x.regs 0 + 6))
    (hfitH : Fits w (max l.cachedHeight rT.cachedHeight + 1))
    (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hk : ValRep BRep (x.regs 0) x.mem k k₀ (x.regs 5))
    (hv : ValRep BRep (x.regs 0) x.mem v v₀ (x.regs 6))
    (hl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) l (x.regs 7))
    (hr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) rT (x.regs 8)) :
    ∃ y, ExecWithin w mkNodeBank x y 40 ∧
      y.regs 0 = x.regs 0 + 6 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) (AVLTree.mkNode (k₀, v₀) l rT) (y.regs 1) := by
  have hfit0 : Fits w (x.regs 0) := hfitHp.of_le (by omega)
  obtain ⟨x₃, hx₃, hx₃m, hx₃9, hx₃r⟩ :=
    mkNodeBank_heights x hzero hone hfit0 hfitH hl hr
  have hx₃0 : x₃.regs 0 = x.regs 0 := hx₃r 0 (by decide) (by decide) (by decide)
  obtain ⟨x₇, hx₇, hx₇m, hx₇10, hx₇r⟩ := mkNodeBank_sizes x₃
    ((hx₃r 3 (by decide) (by decide) (by decide)).trans hzero)
    ((hx₃r 4 (by decide) (by decide) (by decide)).trans hone) (hx₃0 ▸ hfit0) hfitSz
    (by rw [hx₃m, hx₃0, hx₃r 7 (by decide) (by decide) (by decide)]; exact hl)
    (by rw [hx₃m, hx₃0, hx₃r 8 (by decide) (by decide) (by decide)]; exact hr)
  have hx₇0 : x₇.regs 0 = x.regs 0 := (hx₇r 0 (by decide) (by decide) (by decide)).trans hx₃0
  have hx₇4 : x₇.regs 4 = 1 := (hx₇r 4 (by decide) (by decide) (by decide)).trans
    ((hx₃r 4 (by decide) (by decide) (by decide)).trans hone)
  obtain ⟨y, hy, hydst, hyhp, -, hext, hcell, -⟩ :=
    allocWords_exec 0 1 2 4 ![5, 6, 7, 8, 9, 10] x₇ (by decide)
      (fun i => by fin_cases i <;> decide) (by decide) (by decide) (by decide) (by decide)
      hx₇4 (hx₇0 ▸ hfitHp)
  have hext' : PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem := by
    simpa only [hx₇0, hx₇m, hx₃m] using hext
  have hkeep : ∀ j : Fin 12, j ≠ 2 → j ≠ 9 → j ≠ 10 → j ≠ 11 → x₇.regs j = x.regs j :=
    fun j j2 j9 j10 j11 => (hx₇r j j2 j10 j11).trans (hx₃r j j2 j9 j10)
  have hcell' : (Block.mk (y.regs 1) 6).Realizes y.mem
      ![x.regs 5, x.regs 6, x.regs 7, x.regs 8, 1 + max l.cachedHeight rT.cachedHeight,
        l.numNodes + 1 + rT.numNodes] := by
    intro i; fin_cases i
    · simpa [Block.Realizes, Block.read, hkeep 5 (by decide) (by decide) (by decide) (by decide)]
        using hcell 0
    · simpa [Block.Realizes, Block.read, hkeep 6 (by decide) (by decide) (by decide) (by decide)]
        using hcell 1
    · simpa [Block.Realizes, Block.read, hkeep 7 (by decide) (by decide) (by decide) (by decide)]
        using hcell 2
    · simpa [Block.Realizes, Block.read, hkeep 8 (by decide) (by decide) (by decide) (by decide)]
        using hcell 3
    · simpa [Block.Realizes, Block.read, hx₇r 9 (by decide) (by decide) (by decide), hx₃9,
        Nat.add_comm 1] using hcell 4
    · simpa [Block.Realizes, Block.read, hx₇10] using hcell 5
  have hexec : ExecWithin w mkNodeBank x y 40 :=
    ExecWithin.seq_shift3 ((hx₃.seq (ExecWithin.seq_shift4 (hx₇.seq hy.within))).mono (by omega))
  have hyhp' : y.regs 0 = x.regs 0 + 6 := by rw [hyhp, hx₇0]
  exact ⟨y, hexec, hyhp', hext',
    .node (by omega) (by omega) (by rw [hydst, hx₇0]; exact hfitHp.of_le (by omega))
      (Nat.add_comm 1 _ ▸ hfitH) hfitSz (Nat.add_comm 1 _) hcell' (ValRep.frame hext' hk)
      (ValRep.frame hext' hv)
      (hl.frame hext' (fun _ _ => ValRep.frame hext') (fun _ _ => ValRep.frame hext'))
      (hr.frame hext' (fun _ _ => ValRep.frame hext') (fun _ _ => ValRep.frame hext'))⟩

/-- Allocate a 6-word height-and-size-cached `MapAVL` node in at most `40` instructions. -/
@[expose] def mkNodeCode {r : ℕ} (hp dst cur zero one kReg vReg lReg rReg h1 s1 s2 : Fin r) :
    Code .standard r :=
  mkNodeBank.rename ![hp, dst, cur, zero, one, kReg, vReg, lReg, rReg, h1, s1, s2]

private theorem mkNodeCode_preserves {r : ℕ}
    (hp dst cur zero one kReg vReg lReg rReg h1 s1 s2 : Fin r)
    {j : Fin r} (hj_hp : j ≠ hp) (hj_dst : j ≠ dst) (hj_cur : j ≠ cur)
    (hj_h1 : j ≠ h1) (hj_s1 : j ≠ s1) (hj_s2 : j ≠ s2) :
    (mkNodeCode hp dst cur zero one kReg vReg lReg rReg h1 s1 s2).Preserves j :=
  Code.preserves_rename_of_forall fun a => by
    fin_cases a <;> intro ha
    · exact absurd ha hj_hp.symm
    · exact absurd ha hj_dst.symm
    · exact absurd ha hj_cur.symm
    · exact mkNodeBank_preserves (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
    · exact mkNodeBank_preserves (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
    · exact mkNodeBank_preserves (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
    · exact mkNodeBank_preserves (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
    · exact mkNodeBank_preserves (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
    · exact mkNodeBank_preserves (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
    · exact absurd ha hj_h1.symm
    · exact absurd ha hj_s1.symm
    · exact absurd ha hj_s2.symm

private theorem mkNodeCode_not_readsWidth {r : ℕ}
    (hp dst cur zero one kReg vReg lReg rReg h1 s1 s2 : Fin r) :
    ¬(mkNodeCode hp dst cur zero one kReg vReg lReg rReg h1 s1 s2).ReadsWidth :=
  mt (Code.readsWidth_rename _ _).mp mkNodeBank_not_readsWidth

private theorem mkNodeCode_isRandFree {r : ℕ}
    (hp dst cur zero one kReg vReg lReg rReg h1 s1 s2 : Fin r) :
    (mkNodeCode hp dst cur zero one kReg vReg lReg rReg h1 s1 s2).IsRandFree :=
  Code.isRandFree_rename _ mkNodeBank_isRandFree

/-- Execute `mkNodeCode` within `40` instructions, allocating an `AVLTree.mkNode` cell and
advancing `hp` by `6`. -/
theorem mkNodeCode_execWithin {B : Type} {S : SortInterp B} {w r : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {k₀ : k.denote S} {v₀ : v.denote S}
    {l rT : MapAVL (k.denote S) (v.denote S)}
    (hp dst cur zero one kReg vReg lReg rReg h1 s1 s2 : Fin r) (x : Data r)
    (hnd : (List.ofFn ![hp, dst, cur, zero, one, kReg, vReg, lReg, rReg, h1, s1, s2]).Nodup)
    (hpos : 1 ≤ x.regs hp) (hzero : x.regs zero = 0) (hone : x.regs one = 1)
    (hfitHp : Fits w (x.regs hp + 6))
    (hfitH : Fits w (max l.cachedHeight rT.cachedHeight + 1))
    (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hk : ValRep BRep (x.regs hp) x.mem k k₀ (x.regs kReg))
    (hv : ValRep BRep (x.regs hp) x.mem v v₀ (x.regs vReg))
    (hl : MapAVL.Rep w (x.regs hp) x.mem (ValRep BRep (x.regs hp) x.mem k)
      (ValRep BRep (x.regs hp) x.mem v) l (x.regs lReg))
    (hr : MapAVL.Rep w (x.regs hp) x.mem (ValRep BRep (x.regs hp) x.mem k)
      (ValRep BRep (x.regs hp) x.mem v) rT (x.regs rReg)) :
    ∃ y, ExecWithin w (mkNodeCode hp dst cur zero one kReg vReg lReg rReg h1 s1 s2) x y 40 ∧
      y.regs hp = x.regs hp + 6 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      MapAVL.Rep w (y.regs hp) y.mem (ValRep BRep (y.regs hp) y.mem k)
        (ValRep BRep (y.regs hp) y.mem v) (AVLTree.mkNode (k₀, v₀) l rT) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ cur → j ≠ h1 → j ≠ s1 → j ≠ s2 → y.regs j = x.regs j := by
  let f : Fin 12 → Fin r := ![hp, dst, cur, zero, one, kReg, vReg, lReg, rReg, h1, s1, s2]
  have hinj : Function.Injective f := List.nodup_ofFn.1 hnd
  obtain ⟨y, hy, hyhp, hext, hrep⟩ :=
    mkNodeBank_execWithin (x.comap f) hpos hzero hone hfitHp hfitH hfitSz hk hv hl hr
  have hy' := hy.rename hinj
  have hf0 : f 0 = hp := rfl
  refine ⟨y.extend f x, hy',
    by simpa only [Data.extend_regs_of_eq hinj y x 0 hp rfl, Data.comap_regs, hf0] using hyhp,
    by simpa only [Data.extend_regs_of_eq hinj y x 0 hp rfl, Data.extend_mem,
      Data.comap_regs, Data.comap_mem, hf0] using hext,
    by simpa only [Data.extend_regs_of_eq hinj y x 0 hp rfl,
      Data.extend_regs_of_eq hinj y x 1 dst rfl, Data.extend_mem] using hrep,
    fun j jhp jdst jcur jh1 js1 js2 =>
      hy'.regs_eq (mkNodeCode_preserves hp dst cur zero one kReg vReg lReg rReg h1 s1 s2
        jhp jdst jcur jh1 js1 js2)⟩

/-- Load `[key, val, left, right]` from a non-null 6-word node into `(kDst, vDst, lDst, rDst)` in
`10` exact instructions. -/
@[expose] def loadNode4 {r : ℕ} (kDst vDst lDst rDst ptr cur : Fin r) : Code .standard r :=
  ram[ kDst ← *ptr;
       ⟪readField vDst ptr cur 1⟫;
       ⟪readField lDst ptr cur 2⟫;
       ⟪readField rDst ptr cur 3⟫ ]

/-- `loadNode4` preserves every register outside `{kDst, vDst, lDst, rDst, cur}`. -/
theorem loadNode4_preserves {r : ℕ} (kDst vDst lDst rDst ptr cur : Fin r) {j : Fin r}
    (hk : j ≠ kDst) (hv : j ≠ vDst) (hl : j ≠ lDst) (hr : j ≠ rDst) (hc : j ≠ cur) :
    (loadNode4 kDst vDst lDst rDst ptr cur).Preserves j :=
  ⟨by simp [Code.Preserves, Op.dest, hk.symm],
   readField_preserves vDst ptr cur 1 hv hc,
   readField_preserves lDst ptr cur 2 hl hc,
   readField_preserves rDst ptr cur 3 hr hc⟩

/-- `loadNode4` never reads the physical word width `w`. -/
theorem loadNode4_not_readsWidth {r : ℕ} (kDst vDst lDst rDst ptr cur : Fin r) :
    ¬(loadNode4 kDst vDst lDst rDst ptr cur).ReadsWidth := by
  simp [loadNode4, Code.ReadsWidth, Op.ReadsWidth, readField_not_readsWidth]

/-- `loadNode4` is deterministic (`rand`-free). -/
theorem loadNode4_isRandFree {r : ℕ} (kDst vDst lDst rDst ptr cur : Fin r) :
    (loadNode4 kDst vDst lDst rDst ptr cur).IsRandFree :=
  ⟨trivial, readField_isRandFree .., readField_isRandFree .., readField_isRandFree ..⟩

/-- Execute `loadNode4` in `10` exact instructions, extracting key/value and subtree reps. -/
theorem loadNode4_exec {w hp r : ℕ} {α β : Type} {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop}
    {k₀ : α} {v₀ : β} {h : ℕ} {l rT : MapAVL α β}
    (kDst vDst lDst rDst ptr cur : Fin r) (x : Data r)
    (hnd : (List.ofFn ![kDst, vDst, lDst, rDst, ptr, cur]).Nodup)
    (hfit : Fits w hp)
    (hrep : MapAVL.Rep w hp x.mem Rk Rv (.node (k₀, v₀) h l rT) (x.regs ptr)) :
    ∃ y, Exec w (loadNode4 kDst vDst lDst rDst ptr cur) x y 10 ∧
      y.mem = x.mem ∧
      Rk k₀ (y.regs kDst) ∧ Rv v₀ (y.regs vDst) ∧
      MapAVL.Rep w hp y.mem Rk Rv l (y.regs lDst) ∧
      MapAVL.Rep w hp y.mem Rk Rv rT (y.regs rDst) ∧
      ∀ j, j ≠ kDst → j ≠ vDst → j ≠ lDst → j ≠ rDst → j ≠ cur → y.regs j = x.regs j := by
  have hk_ptr : kDst ≠ ptr := nodup_ne hnd (i := 0) (j := 4)
  have hv_ptr : vDst ≠ ptr := nodup_ne hnd (i := 1) (j := 4)
  have hl_ptr : lDst ≠ ptr := nodup_ne hnd (i := 2) (j := 4)
  have hr_ptr : rDst ≠ ptr := nodup_ne hnd (i := 3) (j := 4)
  have hc_ptr : cur ≠ ptr := nodup_ne hnd (i := 5) (j := 4)
  have hk_v : kDst ≠ vDst := nodup_ne hnd (i := 0) (j := 1)
  have hk_l : kDst ≠ lDst := nodup_ne hnd (i := 0) (j := 2)
  have hk_r : kDst ≠ rDst := nodup_ne hnd (i := 0) (j := 3)
  have hv_l : vDst ≠ lDst := nodup_ne hnd (i := 1) (j := 2)
  have hv_r : vDst ≠ rDst := nodup_ne hnd (i := 1) (j := 3)
  have hl_r : lDst ≠ rDst := nodup_ne hnd (i := 2) (j := 3)
  have hk_c : kDst ≠ cur := nodup_ne hnd (i := 0) (j := 5)
  have hv_c : vDst ≠ cur := nodup_ne hnd (i := 1) (j := 5)
  have hl_c : lDst ≠ cur := nodup_ne hnd (i := 2) (j := 5)
  have hr_c : rDst ≠ cur := nodup_ne hnd (i := 3) (j := 5)
  cases hrep with
  | node _ hbound _ _ _ _ hcell hk hv hl hr =>
    have hfit6 : Fits w (x.regs ptr + 3) := hfit.of_le (by omega)
    set x₁ := x.set kDst (x.mem (x.regs ptr))
    have hx₁ptr : x₁.regs ptr = x.regs ptr := by simp [x₁, Function.update_of_ne hk_ptr.symm]
    obtain ⟨x₂, hx₂, hx₂v, hx₂mem, hx₂regs⟩ := readField_exec vDst ptr cur 1 x₁ hc_ptr.symm
      (by rw [hx₁ptr]; exact hfit6.of_le (by omega))
    have hx₂ptr : x₂.regs ptr = x.regs ptr := by rw [hx₂regs ptr hv_ptr.symm hc_ptr.symm, hx₁ptr]
    obtain ⟨x₃, hx₃, hx₃l, hx₃mem, hx₃regs⟩ := readField_exec lDst ptr cur 2 x₂ hc_ptr.symm
      (by rw [hx₂ptr]; exact hfit6.of_le (by omega))
    have hx₃ptr : x₃.regs ptr = x.regs ptr := by rw [hx₃regs ptr hl_ptr.symm hc_ptr.symm, hx₂ptr]
    obtain ⟨x₄, hx₄, hx₄r, hx₄mem, hx₄regs⟩ := readField_exec rDst ptr cur 3 x₃ hc_ptr.symm
      (by rw [hx₃ptr]; exact hfit6)
    have he := Exec.load.seq (hx₂.seq (hx₃.seq hx₄))
    have hmem : x₄.mem = x.mem := by rw [hx₄mem, hx₃mem, hx₂mem]; rfl
    have hyk : x₄.regs kDst = x.mem (x.regs ptr) := by
      rw [hx₄regs kDst hk_r hk_c, hx₃regs kDst hk_l hk_c, hx₂regs kDst hk_v hk_c]; simp [x₁]
    have hyv : x₄.regs vDst = x.mem (x.regs ptr + 1) := by
      rw [hx₄regs vDst hv_r hv_c, hx₃regs vDst hv_l hv_c, hx₂v, hx₁ptr]; rfl
    have hyl : x₄.regs lDst = x.mem (x.regs ptr + 2) := by
      rw [hx₄regs lDst hl_r hl_c, hx₃l, hx₂ptr, hx₂mem]; rfl
    have hyr : x₄.regs rDst = x.mem (x.regs ptr + 3) := by
      rw [hx₄r, hx₃ptr, hx₃mem, hx₂mem]; rfl
    have h0 := hcell 0; have h1 := hcell 1; have h2 := hcell 2; have h3 := hcell 3
    simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_zero] at h0 h1 h2 h3
    refine ⟨x₄, he, hmem, by rw [hyk, h0]; exact hk, by rw [hyv, h1]; exact hv,
      by rw [hmem, hyl, h2]; exact hl, by rw [hmem, hyr, h3]; exact hr,
      fun j jk jv jl jr jc =>
        he.regs_eq (loadNode4_preserves kDst vDst lDst rDst ptr cur jk jv jl jr jc)⟩

end Helpers

/-! ## 5. `O(1)` AVL Single/Double Rebalancing (`balanceCode`) -/

section Balance

/-- `balanceCode` frontier register (exposed solely for `balanceCode` reducibility). -/
abbrev balHp : Fin 24 := 0
/-- `balanceCode` destination register (exposed solely for `balanceCode` reducibility). -/
abbrev balDst : Fin 24 := 1
/-- `balanceCode` constant-`0` register (exposed solely for `balanceCode` reducibility). -/
abbrev balZero : Fin 24 := 2
/-- `balanceCode` constant-`1` register (exposed solely for `balanceCode` reducibility). -/
abbrev balOne : Fin 24 := 3
/-- `balanceCode` key register (exposed solely for `balanceCode` reducibility). -/
abbrev balK : Fin 24 := 4
/-- `balanceCode` value register (exposed solely for `balanceCode` reducibility). -/
abbrev balV : Fin 24 := 5
/-- `balanceCode` left subtree pointer (exposed solely for `balanceCode` reducibility). -/
abbrev balL : Fin 24 := 6
/-- `balanceCode` right subtree pointer (exposed solely for `balanceCode` reducibility). -/
abbrev balR : Fin 24 := 7
/-- `balanceCode` scratch cursor register (exposed solely for `balanceCode` reducibility). -/
abbrev balCur : Fin 24 := 8
/-- `balanceCode` left height register (exposed solely for `balanceCode` reducibility). -/
abbrev balHL : Fin 24 := 9
/-- `balanceCode` right height register (exposed solely for `balanceCode` reducibility). -/
abbrev balHR : Fin 24 := 10
/-- `balanceCode` height-difference scratch (exposed solely for `balanceCode` reducibility). -/
abbrev balDiff : Fin 24 := 11
/-- `balanceCode` child key register (exposed solely for `balanceCode` reducibility). -/
abbrev balCK : Fin 24 := 12
/-- `balanceCode` child value register (exposed solely for `balanceCode` reducibility). -/
abbrev balCV : Fin 24 := 13
/-- `balanceCode` child-left register (exposed solely for `balanceCode` reducibility). -/
abbrev balCL : Fin 24 := 14
/-- `balanceCode` child-right register (exposed solely for `balanceCode` reducibility). -/
abbrev balCR : Fin 24 := 15
/-- `balanceCode` grandchild key register (exposed solely for `balanceCode` reducibility). -/
abbrev balGK : Fin 24 := 16
/-- `balanceCode` grandchild val register (exposed solely for `balanceCode` reducibility). -/
abbrev balGV : Fin 24 := 17
/-- `balanceCode` grandchild-left register (exposed solely for `balanceCode` reducibility). -/
abbrev balGL : Fin 24 := 18
/-- `balanceCode` grandchild-right register (exposed solely for `balanceCode` reducibility). -/
abbrev balGR : Fin 24 := 19
/-- `balanceCode` left rebuilt node register (exposed solely for `balanceCode` reducibility). -/
abbrev balTmpL : Fin 24 := 20
/-- `balanceCode` right rebuilt node register (exposed solely for `balanceCode` reducibility). -/
abbrev balTmpR : Fin 24 := 21
/-- `balanceCode` size scratch `1` (exposed solely for `balanceCode` reducibility). -/
abbrev balS1 : Fin 24 := 22
/-- `balanceCode` size scratch `2` (exposed solely for `balanceCode` reducibility). -/
abbrev balS2 : Fin 24 := 23

/-- Left-right double rotation branch of `balanceCode` (exposed solely so `@[expose] def
balanceCode` remains reducible for concrete `Code.eval`). -/
@[expose] def balanceLeftDoubleCode : Code .standard 24 :=
  ram[ ⟪loadNode4 balGK balGV balGL balGR balCR balCur⟫;
       ⟪mkNodeCode balHp balTmpL balCur balZero balOne balCK balCV balCL balGL balDiff balS1 balS2⟫;
       ⟪mkNodeCode balHp balTmpR balCur balZero balOne balK balV balGR balR balDiff balS1 balS2⟫;
       ⟪mkNodeCode balHp balDst balCur balZero balOne
         balGK balGV balTmpL balTmpR balDiff balS1 balS2⟫ ]

/-- Left single right-rotation branch of `balanceCode` (exposed solely so `@[expose] def
balanceCode` remains reducible for concrete `Code.eval`). -/
@[expose] def balanceLeftSingleCode : Code .standard 24 :=
  ram[ ⟪mkNodeCode balHp balTmpR balCur balZero balOne balK balV balCR balR balDiff balS1 balS2⟫;
       ⟪mkNodeCode balHp balDst balCur balZero balOne
         balCK balCV balCL balTmpR balDiff balS1 balS2⟫ ]

/-- Left-heavy rotation branch of `balanceCode` (exposed solely so `@[expose] def balanceCode`
remains reducible for concrete `Code.eval`). -/
@[expose] def balanceLeftCode : Code .standard 24 :=
  ram[ ⟪loadNode4 balCK balCV balCL balCR balL balCur⟫;
       ⟪mapTreeHeight balHL balCL balCur balZero⟫;
       ⟪mapTreeHeight balHR balCR balCur balZero⟫;
       if balHL < balHR then [ ⟪balanceLeftDoubleCode⟫ ] else [ ⟪balanceLeftSingleCode⟫ ] ]

/-- Right-left double rotation branch of `balanceCode` (exposed solely so `@[expose] def
balanceCode` remains reducible for concrete `Code.eval`). -/
@[expose] def balanceRightDoubleCode : Code .standard 24 :=
  ram[ ⟪loadNode4 balGK balGV balGL balGR balCL balCur⟫;
       ⟪mkNodeCode balHp balTmpL balCur balZero balOne balK balV balL balGL balDiff balS1 balS2⟫;
       ⟪mkNodeCode balHp balTmpR balCur balZero balOne balCK balCV balGR balCR balDiff balS1 balS2⟫;
       ⟪mkNodeCode balHp balDst balCur balZero balOne
         balGK balGV balTmpL balTmpR balDiff balS1 balS2⟫ ]

/-- Right single left-rotation branch of `balanceCode` (exposed solely so `@[expose] def
balanceCode` remains reducible for concrete `Code.eval`). -/
@[expose] def balanceRightSingleCode : Code .standard 24 :=
  ram[ ⟪mkNodeCode balHp balTmpL balCur balZero balOne balK balV balL balCL balDiff balS1 balS2⟫;
       ⟪mkNodeCode balHp balDst balCur balZero balOne
         balCK balCV balTmpL balCR balDiff balS1 balS2⟫ ]

/-- Right-heavy rotation branch of `balanceCode` (exposed solely so `@[expose] def balanceCode`
remains reducible for concrete `Code.eval`). -/
@[expose] def balanceRightCode : Code .standard 24 :=
  ram[ ⟪loadNode4 balCK balCV balCL balCR balR balCur⟫;
       ⟪mapTreeHeight balHL balCL balCur balZero⟫;
       ⟪mapTreeHeight balHR balCR balCur balZero⟫;
       if balHR < balHL then [ ⟪balanceRightDoubleCode⟫ ] else [ ⟪balanceRightSingleCode⟫ ] ]

/-- `O(1)` AVL rebalancing routine on `Fin 24` (`≤ 168` instructions, `≤ 18` arena words).
Inputs `(k, v, l, r)` in registers `4..7`, `hp` in `0`, `zero = 0` in `2`, `one = 1` in `3`;
writes the rebalanced root into `1` (`balDst`). -/
@[expose] def balanceCode : Code .standard 24 :=
  ram[ ⟪mapTreeHeight balHL balL balCur balZero⟫;
       ⟪mapTreeHeight balHR balR balCur balZero⟫;
       balDiff ← balHR + balOne;
       if balDiff < balHL then [
         ⟪balanceLeftCode⟫
       ] else [
         balDiff ← balHL + balOne;
         if balDiff < balHR then [
           ⟪balanceRightCode⟫
         ] else [
           ⟪mkNodeCode balHp balDst balCur balZero balOne balK balV balL balR balDiff balS1 balS2⟫
         ]
       ] ]

/-- `balanceCode` never reads the physical word width `w`. -/
theorem balanceCode_not_readsWidth : ¬balanceCode.ReadsWidth := by
  simp [balanceCode, balanceLeftCode, balanceLeftDoubleCode, balanceLeftSingleCode,
    balanceRightCode, balanceRightDoubleCode, balanceRightSingleCode,
    Code.ReadsWidth, Op.ReadsWidth, Op.bin, readNullableField_not_readsWidth,
    loadNode4_not_readsWidth, mkNodeCode_not_readsWidth]

/-- `balanceCode` is deterministic (`rand`-free). -/
theorem balanceCode_isRandFree : balanceCode.IsRandFree :=
  ⟨readNullableField_isRandFree .., readNullableField_isRandFree .., trivial,
   ⟨⟨loadNode4_isRandFree .., readNullableField_isRandFree .., readNullableField_isRandFree ..,
     ⟨⟨loadNode4_isRandFree .., mkNodeCode_isRandFree .., mkNodeCode_isRandFree ..,
       mkNodeCode_isRandFree ..⟩,
      ⟨mkNodeCode_isRandFree .., mkNodeCode_isRandFree ..⟩⟩⟩,
    trivial,
    ⟨⟨loadNode4_isRandFree .., readNullableField_isRandFree .., readNullableField_isRandFree ..,
      ⟨⟨loadNode4_isRandFree .., mkNodeCode_isRandFree .., mkNodeCode_isRandFree ..,
        mkNodeCode_isRandFree ..⟩,
       ⟨mkNodeCode_isRandFree .., mkNodeCode_isRandFree ..⟩⟩⟩,
     mkNodeCode_isRandFree ..⟩⟩⟩

private theorem balLoadNode4 {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {ck : k.denote S} {cv : v.denote S} {ch : ℕ}
    {cl cr : MapAVL (k.denote S) (v.denote S)}
    (kD vD lD rD ptr : Fin 24) (x : Data 24)
    (hnd : (List.ofFn ![kD, vD, lD, rD, ptr, (8 : Fin 24)]).Nodup)
    (h0k : (0 : Fin 24) ≠ kD) (h0v : (0 : Fin 24) ≠ vD) (h0l : (0 : Fin 24) ≠ lD)
    (h0r : (0 : Fin 24) ≠ rD) (h0c : (0 : Fin 24) ≠ 8)
    (h2k : (2 : Fin 24) ≠ kD) (h2v : (2 : Fin 24) ≠ vD) (h2l : (2 : Fin 24) ≠ lD)
    (h2r : (2 : Fin 24) ≠ rD) (h2c : (2 : Fin 24) ≠ 8)
    (h3k : (3 : Fin 24) ≠ kD) (h3v : (3 : Fin 24) ≠ vD) (h3l : (3 : Fin 24) ≠ lD)
    (h3r : (3 : Fin 24) ≠ rD) (h3c : (3 : Fin 24) ≠ 8)
    (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1) (hfit0 : Fits w (x.regs 0))
    (hrep : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) (.node (ck, cv) ch cl cr) (x.regs ptr)) :
    ∃ x₁, Exec w (loadNode4 kD vD lD rD ptr 8) x x₁ 10 ∧ x₁.mem = x.mem ∧
      x₁.regs 0 = x.regs 0 ∧ x₁.regs 2 = 0 ∧ x₁.regs 3 = 1 ∧
      ValRep BRep (x.regs 0) x₁.mem k ck (x₁.regs kD) ∧
      ValRep BRep (x.regs 0) x₁.mem v cv (x₁.regs vD) ∧
      MapAVL.Rep w (x.regs 0) x₁.mem (ValRep BRep (x.regs 0) x.mem k)
        (ValRep BRep (x.regs 0) x.mem v) cl (x₁.regs lD) ∧
      MapAVL.Rep w (x.regs 0) x₁.mem (ValRep BRep (x.regs 0) x.mem k)
        (ValRep BRep (x.regs 0) x.mem v) cr (x₁.regs rD) ∧
      ∀ j : Fin 24, j ≠ kD → j ≠ vD → j ≠ lD → j ≠ rD → j ≠ 8 → x₁.regs j = x.regs j := by
  obtain ⟨x₁, hx₁, hx₁m, hx₁k, hx₁v, hx₁l, hx₁r, hx₁keep⟩ :=
    loadNode4_exec kD vD lD rD ptr 8 x hnd hfit0 hrep
  exact ⟨x₁, hx₁, hx₁m, hx₁keep 0 h0k h0v h0l h0r h0c,
    (hx₁keep 2 h2k h2v h2l h2r h2c).trans hzero,
    (hx₁keep 3 h3k h3v h3l h3r h3c).trans hone,
    hx₁m ▸ hx₁k, hx₁m ▸ hx₁v, hx₁m ▸ hx₁l, hx₁m ▸ hx₁r, hx₁keep⟩

private theorem balDoubleMk_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B}
    {gk k₁ k₂ : k.denote S} {gv v₁ v₂ : v.denote S}
    {l₁ r₁ l₂ r₂ : MapAVL (k.denote S) (v.denote S)}
    (kR₁ vR₁ lR₁ rR₁ kR₂ vR₂ lR₂ rR₂ : Fin 24) (x₁ : Data 24)
    (hnd₁ : (List.ofFn ![0, 20, 8, 2, 3, kR₁, vR₁, lR₁, rR₁, 11, 22, 23]).Nodup)
    (hnd₂ : (List.ofFn ![0, 21, 8, 2, 3, kR₂, vR₂, lR₂, rR₂, 11, 22, 23]).Nodup)
    (hk₂ : kR₂ ≠ 0 ∧ kR₂ ≠ 20 ∧ kR₂ ≠ 8 ∧ kR₂ ≠ 11 ∧ kR₂ ≠ 22 ∧ kR₂ ≠ 23)
    (hv₂ : vR₂ ≠ 0 ∧ vR₂ ≠ 20 ∧ vR₂ ≠ 8 ∧ vR₂ ≠ 11 ∧ vR₂ ≠ 22 ∧ vR₂ ≠ 23)
    (hl₂ : lR₂ ≠ 0 ∧ lR₂ ≠ 20 ∧ lR₂ ≠ 8 ∧ lR₂ ≠ 11 ∧ lR₂ ≠ 22 ∧ lR₂ ≠ 23)
    (hr₂ : rR₂ ≠ 0 ∧ rR₂ ≠ 20 ∧ rR₂ ≠ 8 ∧ rR₂ ≠ 11 ∧ rR₂ ≠ 22 ∧ rR₂ ≠ 23)
    (hpos : 1 ≤ x₁.regs 0) (hzero : x₁.regs 2 = 0) (hone : x₁.regs 3 = 1)
    (hfitHp : Fits w (x₁.regs 0 + 18))
    (hfitSz : Fits w (l₁.numNodes + 1 + r₁.numNodes + 1 + (l₂.numNodes + 1 + r₂.numNodes)))
    (hH₁ : max l₁.cachedHeight r₁.cachedHeight + 1 ≤ l₁.numNodes + 1 + r₁.numNodes)
    (hH₂ : max l₂.cachedHeight r₂.cachedHeight + 1 ≤ l₂.numNodes + 1 + r₂.numNodes)
    (hk₁ : ValRep BRep (x₁.regs 0) x₁.mem k k₁ (x₁.regs kR₁))
    (hv₁ : ValRep BRep (x₁.regs 0) x₁.mem v v₁ (x₁.regs vR₁))
    (hl₁Rep : MapAVL.Rep w (x₁.regs 0) x₁.mem (ValRep BRep (x₁.regs 0) x₁.mem k)
      (ValRep BRep (x₁.regs 0) x₁.mem v) l₁ (x₁.regs lR₁))
    (hr₁Rep : MapAVL.Rep w (x₁.regs 0) x₁.mem (ValRep BRep (x₁.regs 0) x₁.mem k)
      (ValRep BRep (x₁.regs 0) x₁.mem v) r₁ (x₁.regs rR₁))
    (hk₂Rep : ValRep BRep (x₁.regs 0) x₁.mem k k₂ (x₁.regs kR₂))
    (hv₂Rep : ValRep BRep (x₁.regs 0) x₁.mem v v₂ (x₁.regs vR₂))
    (hl₂Rep : MapAVL.Rep w (x₁.regs 0) x₁.mem (ValRep BRep (x₁.regs 0) x₁.mem k)
      (ValRep BRep (x₁.regs 0) x₁.mem v) l₂ (x₁.regs lR₂))
    (hr₂Rep : MapAVL.Rep w (x₁.regs 0) x₁.mem (ValRep BRep (x₁.regs 0) x₁.mem k)
      (ValRep BRep (x₁.regs 0) x₁.mem v) r₂ (x₁.regs rR₂))
    (hgk : ValRep BRep (x₁.regs 0) x₁.mem k gk (x₁.regs 16))
    (hgv : ValRep BRep (x₁.regs 0) x₁.mem v gv (x₁.regs 17)) :
    let prog : Code .standard 24 := ram[
      ⟪mkNodeCode balHp balTmpL balCur balZero balOne kR₁ vR₁ lR₁ rR₁ balDiff balS1 balS2⟫;
      ⟪mkNodeCode balHp balTmpR balCur balZero balOne kR₂ vR₂ lR₂ rR₂ balDiff balS1 balS2⟫;
      ⟪mkNodeCode balHp balDst balCur balZero balOne
        balGK balGV balTmpL balTmpR balDiff balS1 balS2⟫ ]
    let res := AVLTree.mkNode (gk, gv) (AVLTree.mkNode (k₁, v₁) l₁ r₁)
      (AVLTree.mkNode (k₂, v₂) l₂ r₂)
    ∃ y, ExecWithin w prog x₁ y 120 ∧ y.regs 0 ≤ x₁.regs 0 + 18 ∧
      PrefixFrame (x₁.regs 0) (x₁.regs 0) (y.regs 0) x₁.mem y.mem ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) res (y.regs 1) := by
  obtain ⟨x₂, hx₂, hx₂0, hext₂, hx₂rep, hx₂r⟩ :=
    mkNodeCode_execWithin 0 20 8 2 3 kR₁ vR₁ lR₁ rR₁ 11 22 23 x₁ hnd₁ hpos hzero hone
      (hfitHp.of_le (by omega)) (hfitSz.of_le (by omega)) (hfitSz.of_le (by omega))
      hk₁ hv₁ hl₁Rep hr₁Rep
  have h2₂ : x₂.regs 2 = 0 :=
    (hx₂r 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hzero
  have h3₂ : x₂.regs 3 = 1 :=
    (hx₂r 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone
  obtain ⟨x₃, hx₃, hx₃0, hext₃, hx₃rep, hx₃r⟩ :=
    mkNodeCode_execWithin 0 21 8 2 3 kR₂ vR₂ lR₂ rR₂ 11 22 23 x₂ hnd₂ (by omega) h2₂ h3₂
      (by rw [hx₂0]; exact hfitHp.of_le (by omega))
      (hfitSz.of_le (by omega)) (hfitSz.of_le (by omega))
      (ValRep.frame_eq hext₂ (hx₂r kR₂ hk₂.1 hk₂.2.1 hk₂.2.2.1 hk₂.2.2.2.1 hk₂.2.2.2.2.1
        hk₂.2.2.2.2.2) hk₂Rep)
      (ValRep.frame_eq hext₂ (hx₂r vR₂ hv₂.1 hv₂.2.1 hv₂.2.2.1 hv₂.2.2.2.1 hv₂.2.2.2.2.1
        hv₂.2.2.2.2.2) hv₂Rep)
      (MapAVL.Rep.frame_eq hext₂ (hx₂r lR₂ hl₂.1 hl₂.2.1 hl₂.2.2.1 hl₂.2.2.2.1 hl₂.2.2.2.2.1
        hl₂.2.2.2.2.2) hl₂Rep)
      (MapAVL.Rep.frame_eq hext₂ (hx₂r rR₂ hr₂.1 hr₂.2.1 hr₂.2.2.1 hr₂.2.2.2.1 hr₂.2.2.2.2.1
        hr₂.2.2.2.2.2) hr₂Rep)
  have hext₃' : PrefixFrame (x₁.regs 0) (x₁.regs 0) (x₃.regs 0) x₁.mem x₃.mem :=
    hext₂.trans_frontier hext₃
  have h2₃ : x₃.regs 2 = 0 :=
    (hx₃r 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2₂
  have h3₃ : x₃.regs 3 = 1 :=
    (hx₃r 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3₂
  obtain ⟨y, hy, hy0, hext₄, hyrep, -⟩ :=
    mkNodeCode_execWithin 0 1 8 2 3 16 17 20 21 11 22 23 x₃ (by decide) (by omega) h2₃ h3₃
      (by rw [hx₃0, hx₂0]; exact hfitHp.of_le (by omega))
      (by simp only [AVLTree.cachedHeight_mkNode]; exact hfitSz.of_le (by omega))
      (by simp only [AVLTree.mkNode, AVLTree.numNodes_node]; exact hfitSz.of_le (by omega))
      (ValRep.frame_eq hext₃' ((hx₃r 16 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans (hx₂r 16 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide))) hgk)
      (ValRep.frame_eq hext₃' ((hx₃r 17 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans (hx₂r 17 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide))) hgv)
      (MapAVL.Rep.frame_eq hext₃
        (hx₃r 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hx₂rep)
      hx₃rep
  exact ⟨y, (hx₂.seq (hx₃.seq hy)).mono (by omega), by omega, hext₃'.trans_frontier hext₄, hyrep⟩

private theorem balanceLeftDouble_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {k₀ lk lrk : k.denote S} {v₀ lv lrv : v.denote S}
    {lrh : ℕ} {ll lrl lrr rT : MapAVL (k.denote S) (v.denote S)} (x : Data 24)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1)
    (hfitHp : Fits w (x.regs 0 + 18))
    (hfitSz : Fits w (ll.numNodes + 1 + lrl.numNodes + 1 + lrr.numNodes + 1 + rT.numNodes))
    (hllH : ll.HeightConsistent) (hlrlH : lrl.HeightConsistent)
    (hlrrH : lrr.HeightConsistent) (hrH : rT.HeightConsistent)
    (hk : ValRep BRep (x.regs 0) x.mem k k₀ (x.regs 4))
    (hv : ValRep BRep (x.regs 0) x.mem v v₀ (x.regs 5))
    (hck : ValRep BRep (x.regs 0) x.mem k lk (x.regs 12))
    (hcv : ValRep BRep (x.regs 0) x.mem v lv (x.regs 13))
    (hll : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) ll (x.regs 14))
    (hlr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) (.node (lrk, lrv) lrh lrl lrr) (x.regs 15))
    (hr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) rT (x.regs 7)) :
    let res := AVLTree.rotateRight (k₀, v₀)
      (AVLTree.rotateLeft (lk, lv) ll (.node (lrk, lrv) lrh lrl lrr)) rT
    ∃ y, ExecWithin w balanceLeftDoubleCode x y 130 ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) res (y.regs 1) := by
  obtain ⟨x₁, hx₁, hx₁m, h0₁, h2₁, h3₁, hx₁gk, hx₁gv, hx₁gl, hx₁gr, hx₁r⟩ :=
    balLoadNode4 16 17 18 19 15 x (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hzero hone (hfitHp.of_le (by omega)) hlr
  have hkeep (j : Fin 24) (hj : j ∈ ([4, 5, 7, 12, 13, 14] : List (Fin 24))) :
      x₁.regs j = x.regs j := by
    fin_cases hj <;> exact hx₁r _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hllN := MapAVL.height_le_numNodes hllH
  have hlrlN := MapAVL.height_le_numNodes hlrlH
  have hlrrN := MapAVL.height_le_numNodes hlrrH
  have hrN := MapAVL.height_le_numNodes hrH
  obtain ⟨y, hy, hy0, hext, hyrep⟩ :=
    balDoubleMk_execWithin (l₁ := ll) (r₁ := lrl) (l₂ := lrr) (r₂ := rT) 12 13 14 18 4 5 19 7 x₁
    (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    (by omega) h2₁ h3₁ (h0₁ ▸ hfitHp) (hfitSz.of_le (by omega)) (by omega) (by omega)
    (hx₁m ▸ h0₁ ▸ hkeep 12 (by decide) ▸ hck)
    (hx₁m ▸ h0₁ ▸ hkeep 13 (by decide) ▸ hcv)
    (hx₁m ▸ h0₁ ▸ hkeep 14 (by decide) ▸ hll)
    (by simpa only [h0₁, hx₁m] using hx₁gl)
    (hx₁m ▸ h0₁ ▸ hkeep 4 (by decide) ▸ hk)
    (hx₁m ▸ h0₁ ▸ hkeep 5 (by decide) ▸ hv)
    (by simpa only [h0₁, hx₁m] using hx₁gr)
    (hx₁m ▸ h0₁ ▸ hkeep 7 (by decide) ▸ hr)
    (h0₁ ▸ hx₁gk) (h0₁ ▸ hx₁gv)
  exact ⟨y, (hx₁.within.seq hy).mono (by omega), by omega,
    by simpa only [h0₁, hx₁m] using hext, hyrep⟩

private theorem balanceRightDouble_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {k₀ rk rlk : k.denote S} {v₀ rv rlv : v.denote S}
    {rlh : ℕ} {lT rll rlr rr : MapAVL (k.denote S) (v.denote S)} (x : Data 24)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1)
    (hfitHp : Fits w (x.regs 0 + 18))
    (hfitSz : Fits w (lT.numNodes + 1 + (rll.numNodes + 1 + rlr.numNodes + 1 + rr.numNodes)))
    (hlH : lT.HeightConsistent) (hrllH : rll.HeightConsistent)
    (hrlrH : rlr.HeightConsistent) (hrrH : rr.HeightConsistent)
    (hk : ValRep BRep (x.regs 0) x.mem k k₀ (x.regs 4))
    (hv : ValRep BRep (x.regs 0) x.mem v v₀ (x.regs 5))
    (hck : ValRep BRep (x.regs 0) x.mem k rk (x.regs 12))
    (hcv : ValRep BRep (x.regs 0) x.mem v rv (x.regs 13))
    (hl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) lT (x.regs 6))
    (hrl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) (.node (rlk, rlv) rlh rll rlr) (x.regs 14))
    (hrr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) rr (x.regs 15)) :
    let res := AVLTree.rotateLeft (k₀, v₀) lT
      (AVLTree.rotateRight (rk, rv) (.node (rlk, rlv) rlh rll rlr) rr)
    ∃ y, ExecWithin w balanceRightDoubleCode x y 130 ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) res (y.regs 1) := by
  obtain ⟨x₁, hx₁, hx₁m, h0₁, h2₁, h3₁, hx₁gk, hx₁gv, hx₁gl, hx₁gr, hx₁r⟩ :=
    balLoadNode4 16 17 18 19 14 x (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hzero hone (hfitHp.of_le (by omega)) hrl
  have hkeep (j : Fin 24) (hj : j ∈ ([4, 5, 6, 12, 13, 15] : List (Fin 24))) :
      x₁.regs j = x.regs j := by
    fin_cases hj <;> exact hx₁r _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlN := MapAVL.height_le_numNodes hlH
  have hrllN := MapAVL.height_le_numNodes hrllH
  have hrlrN := MapAVL.height_le_numNodes hrlrH
  have hrrN := MapAVL.height_le_numNodes hrrH
  obtain ⟨y, hy, hy0, hext, hyrep⟩ :=
    balDoubleMk_execWithin (l₁ := lT) (r₁ := rll) (l₂ := rlr) (r₂ := rr) 4 5 6 18 12 13 19 15 x₁
    (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    (by omega) h2₁ h3₁ (h0₁ ▸ hfitHp) (hfitSz.of_le (by omega)) (by omega) (by omega)
    (hx₁m ▸ h0₁ ▸ hkeep 4 (by decide) ▸ hk)
    (hx₁m ▸ h0₁ ▸ hkeep 5 (by decide) ▸ hv)
    (hx₁m ▸ h0₁ ▸ hkeep 6 (by decide) ▸ hl)
    (by simpa only [h0₁, hx₁m] using hx₁gl)
    (hx₁m ▸ h0₁ ▸ hkeep 12 (by decide) ▸ hck)
    (hx₁m ▸ h0₁ ▸ hkeep 13 (by decide) ▸ hcv)
    (by simpa only [h0₁, hx₁m] using hx₁gr)
    (hx₁m ▸ h0₁ ▸ hkeep 15 (by decide) ▸ hrr)
    (h0₁ ▸ hx₁gk) (h0₁ ▸ hx₁gv)
  exact ⟨y, (hx₁.within.seq hy).mono (by omega), by omega,
    by simpa only [h0₁, hx₁m] using hext, hyrep⟩

private theorem balSingleMk_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B}
    {k₁ k₂ : k.denote S} {v₁ v₂ : v.denote S}
    {l₁ r₁ sib : MapAVL (k.denote S) (v.denote S)}
    (putLeft : Bool) (tmp lR₁ rR₁ kR₂ vR₂ sibR : Fin 24) (x : Data 24)
    (hnd₁ : (List.ofFn ![0, tmp, 8, 2, 3, 4, 5, lR₁, rR₁, 11, 22, 23]).Nodup)
    (hnd₂ : (List.ofFn ![0, 1, 8, 2, 3, kR₂, vR₂, if putLeft then tmp else sibR,
      if putLeft then sibR else tmp, 11, 22, 23]).Nodup)
    (hk₂ : kR₂ ≠ 0 ∧ kR₂ ≠ tmp ∧ kR₂ ≠ 8 ∧ kR₂ ≠ 11 ∧ kR₂ ≠ 22 ∧ kR₂ ≠ 23)
    (hv₂ : vR₂ ≠ 0 ∧ vR₂ ≠ tmp ∧ vR₂ ≠ 8 ∧ vR₂ ≠ 11 ∧ vR₂ ≠ 22 ∧ vR₂ ≠ 23)
    (hsib : sibR ≠ 0 ∧ sibR ≠ tmp ∧ sibR ≠ 8 ∧ sibR ≠ 11 ∧ sibR ≠ 22 ∧ sibR ≠ 23)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1)
    (hfitHp : Fits w (x.regs 0 + 18))
    (hfitSz : Fits w (if putLeft then (l₁.numNodes + 1 + r₁.numNodes) + 1 + sib.numNodes
      else sib.numNodes + 1 + (l₁.numNodes + 1 + r₁.numNodes)))
    (hH₁ : max l₁.cachedHeight r₁.cachedHeight + 1 ≤ l₁.numNodes + 1 + r₁.numNodes)
    (hsibH : sib.cachedHeight ≤ sib.numNodes)
    (hk₁ : ValRep BRep (x.regs 0) x.mem k k₁ (x.regs 4))
    (hv₁ : ValRep BRep (x.regs 0) x.mem v v₁ (x.regs 5))
    (hl₁ : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) l₁ (x.regs lR₁))
    (hr₁ : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) r₁ (x.regs rR₁))
    (hk₂Rep : ValRep BRep (x.regs 0) x.mem k k₂ (x.regs kR₂))
    (hv₂Rep : ValRep BRep (x.regs 0) x.mem v v₂ (x.regs vR₂))
    (hsibRep : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) sib (x.regs sibR)) :
    let prog : Code .standard 24 := ram[
      ⟪mkNodeCode balHp tmp balCur balZero balOne balK balV lR₁ rR₁ balDiff balS1 balS2⟫;
      ⟪mkNodeCode balHp balDst balCur balZero balOne kR₂ vR₂
        (if putLeft then tmp else sibR) (if putLeft then sibR else tmp) balDiff balS1 balS2⟫ ]
    let m := AVLTree.mkNode (k₁, v₁) l₁ r₁
    let res := if putLeft then AVLTree.mkNode (k₂, v₂) m sib else AVLTree.mkNode (k₂, v₂) sib m
    ∃ y, ExecWithin w prog x y 80 ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) res (y.regs 1) := by
  have hfitSz₁ : Fits w (l₁.numNodes + 1 + r₁.numNodes) :=
    hfitSz.of_le (by cases putLeft <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
  obtain ⟨x₁, hx₁, hx₁0, hext₁, hx₁rep, hx₁r⟩ :=
    mkNodeCode_execWithin 0 tmp 8 2 3 4 5 lR₁ rR₁ 11 22 23 x hnd₁ hpos hzero hone
      (hfitHp.of_le (by omega)) (hfitSz₁.of_le hH₁) hfitSz₁ hk₁ hv₁ hl₁ hr₁
  have h2₁ : x₁.regs 2 = 0 :=
    (hx₁r 2 (by decide) (nodup_ne hnd₁ (i := 3) (j := 1)) (by decide) (by decide)
      (by decide) (by decide)).trans hzero
  have h3₁ : x₁.regs 3 = 1 :=
    (hx₁r 3 (by decide) (nodup_ne hnd₁ (i := 4) (j := 1)) (by decide) (by decide)
      (by decide) (by decide)).trans hone
  have hk₂' := ValRep.frame_eq hext₁
    (hx₁r kR₂ hk₂.1 hk₂.2.1 hk₂.2.2.1 hk₂.2.2.2.1 hk₂.2.2.2.2.1 hk₂.2.2.2.2.2) hk₂Rep
  have hv₂' := ValRep.frame_eq hext₁
    (hx₁r vR₂ hv₂.1 hv₂.2.1 hv₂.2.2.1 hv₂.2.2.2.1 hv₂.2.2.2.2.1 hv₂.2.2.2.2.2) hv₂Rep
  have hsib' := MapAVL.Rep.frame_eq hext₁
    (hx₁r sibR hsib.1 hsib.2.1 hsib.2.2.1 hsib.2.2.2.1 hsib.2.2.2.2.1 hsib.2.2.2.2.2) hsibRep
  have hl₂' : MapAVL.Rep w (x₁.regs 0) x₁.mem (ValRep BRep (x₁.regs 0) x₁.mem k)
      (ValRep BRep (x₁.regs 0) x₁.mem v) (if putLeft then AVLTree.mkNode (k₁, v₁) l₁ r₁ else sib)
      (x₁.regs (if putLeft then tmp else sibR)) := by
    cases putLeft <;> [exact hsib'; exact hx₁rep]
  have hr₂' : MapAVL.Rep w (x₁.regs 0) x₁.mem (ValRep BRep (x₁.regs 0) x₁.mem k)
      (ValRep BRep (x₁.regs 0) x₁.mem v) (if putLeft then sib else AVLTree.mkNode (k₁, v₁) l₁ r₁)
      (x₁.regs (if putLeft then sibR else tmp)) := by
    cases putLeft <;> [exact hx₁rep; exact hsib']
  have hfitH₂ : Fits w (max (if putLeft then AVLTree.mkNode (k₁, v₁) l₁ r₁ else sib).cachedHeight
      (if putLeft then sib else AVLTree.mkNode (k₁, v₁) l₁ r₁).cachedHeight + 1) := by
    cases putLeft <;>
      simp only [↓reduceIte, Bool.false_eq_true, AVLTree.cachedHeight_mkNode] at hfitSz ⊢ <;>
      exact hfitSz.of_le (by omega)
  have hfitSz₂ : Fits w ((if putLeft then AVLTree.mkNode (k₁, v₁) l₁ r₁ else sib).numNodes + 1 +
      (if putLeft then sib else AVLTree.mkNode (k₁, v₁) l₁ r₁).numNodes) := by
    cases putLeft <;>
      simp only [↓reduceIte, Bool.false_eq_true, AVLTree.mkNode, AVLTree.numNodes_node]
        at hfitSz ⊢ <;>
      exact hfitSz.of_le (by omega)
  obtain ⟨y, hy, hy0, hext₂, hyrep, -⟩ :=
    mkNodeCode_execWithin 0 1 8 2 3 kR₂ vR₂ (if putLeft then tmp else sibR)
      (if putLeft then sibR else tmp) 11 22 23 x₁ hnd₂ (by omega) h2₁ h3₁
      (by rw [hx₁0]; exact hfitHp.of_le (by omega)) hfitH₂ hfitSz₂ hk₂' hv₂' hl₂' hr₂'
  exact ⟨y, hx₁.seq hy, by omega, hext₁.trans_frontier hext₂, by cases putLeft <;> exact hyrep⟩

private theorem loadNodeAndHeights_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {k₀ ck : k.denote S} {v₀ cv : v.denote S} {ch : ℕ}
    {cl cr other : MapAVL (k.denote S) (v.denote S)} (ptr otherPtr : Fin 24) (x : Data 24)
    (hptr : (ptr = 6 ∧ otherPtr = 7) ∨ (ptr = 7 ∧ otherPtr = 6))
    (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1) (hfit0 : Fits w (x.regs 0))
    (hk : ValRep BRep (x.regs 0) x.mem k k₀ (x.regs 4))
    (hv : ValRep BRep (x.regs 0) x.mem v v₀ (x.regs 5))
    (hrep : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) (.node (ck, cv) ch cl cr) (x.regs ptr))
    (hother : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) other (x.regs otherPtr)) :
    let prep : Code .standard 24 := ram[
      ⟪loadNode4 12 13 14 15 ptr 8⟫; ⟪mapTreeHeight 9 14 8 2⟫; ⟪mapTreeHeight 10 15 8 2⟫ ]
    ∃ x₃, ExecWithin w prep x x₃ 20 ∧ x₃.mem = x.mem ∧
      x₃.regs 0 = x.regs 0 ∧ x₃.regs 2 = 0 ∧ x₃.regs 3 = 1 ∧
      x₃.regs 9 = cl.cachedHeight ∧ x₃.regs 10 = cr.cachedHeight ∧
      ValRep BRep (x₃.regs 0) x₃.mem k k₀ (x₃.regs 4) ∧
      ValRep BRep (x₃.regs 0) x₃.mem v v₀ (x₃.regs 5) ∧
      ValRep BRep (x₃.regs 0) x₃.mem k ck (x₃.regs 12) ∧
      ValRep BRep (x₃.regs 0) x₃.mem v cv (x₃.regs 13) ∧
      MapAVL.Rep w (x₃.regs 0) x₃.mem (ValRep BRep (x₃.regs 0) x₃.mem k)
        (ValRep BRep (x₃.regs 0) x₃.mem v) cl (x₃.regs 14) ∧
      MapAVL.Rep w (x₃.regs 0) x₃.mem (ValRep BRep (x₃.regs 0) x₃.mem k)
        (ValRep BRep (x₃.regs 0) x₃.mem v) cr (x₃.regs 15) ∧
      MapAVL.Rep w (x₃.regs 0) x₃.mem (ValRep BRep (x₃.regs 0) x₃.mem k)
        (ValRep BRep (x₃.regs 0) x₃.mem v) other (x₃.regs otherPtr) := by
  have hnd : (List.ofFn ![12, 13, 14, 15, ptr, (8 : Fin 24)]).Nodup := by
    rcases hptr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨x₁, hx₁, hx₁m, h0₁, h2₁, -, hx₁ck, hx₁cv, hx₁cl, hx₁cr, hx₁r⟩ :=
    balLoadNode4 12 13 14 15 ptr x hnd (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hzero hone hfit0 hrep
  obtain ⟨x₃, hx₃, hx₃m, hx₃9, hx₃10, hx₃r⟩ := evalTwoSubtreeFields AVLTree.cachedHeight
    mapTreeHeight (fun dst ptr cur zero z t hpc hz hf ht =>
      MapTreeRep.height_execWithin (Rk := ValRep BRep (z.regs 0) z.mem k)
        (Rv := ValRep BRep (z.regs 0) z.mem v) dst ptr cur zero z hpc hz hf ⟨t, ht, rfl, rfl⟩)
    9 10 14 15 8 2 x₁ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h2₁ (h0₁ ▸ hfit0)
    (by simpa only [h0₁, hx₁m] using hx₁cl) (by simpa only [h0₁, hx₁m] using hx₁cr)
  have hkeep : ∀ j : Fin 24, j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 12 → j ≠ 13 → j ≠ 14 → j ≠ 15 →
      x₃.regs j = x.regs j := fun j j8 j9 j10 j12 j13 j14 j15 => by
    rw [hx₃r j j9 j10 j8, hx₁r j j12 j13 j14 j15 j8]
  have hx₃0 : x₃.regs 0 = x.regs 0 :=
    hkeep 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx₃m' : x₃.mem = x.mem := hx₃m.trans hx₁m
  have hoth : x₃.regs otherPtr = x.regs otherPtr := by
    rcases hptr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
  refine ⟨x₃, by simpa only [ExecWithin.seq_assoc] using (hx₁.within.seq hx₃).mono (by omega),
    hx₃m', hx₃0,
    (hkeep 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hzero,
    (hkeep 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hone,
    hx₃9, hx₃10,
    hx₃m' ▸ hx₃0 ▸ hkeep 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) ▸ hk,
    hx₃m' ▸ hx₃0 ▸ hkeep 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) ▸ hv,
    hx₃m ▸ hx₃0 ▸ hx₃r 12 (by decide) (by decide) (by decide) ▸ hx₁ck,
    hx₃m ▸ hx₃0 ▸ hx₃r 13 (by decide) (by decide) (by decide) ▸ hx₁cv,
    by simpa only [hx₃m, hx₃0, h0₁, hx₁m, hx₃r 14 (by decide) (by decide) (by decide)] using hx₁cl,
    by simpa only [hx₃m, hx₃0, h0₁, hx₁m, hx₃r 15 (by decide) (by decide) (by decide)] using hx₁cr,
    hx₃m' ▸ hx₃0 ▸ hoth ▸ hother⟩

private theorem seq_assoc_branch_wrap {B : Type} {S : SortInterp B} {w : ℕ} {BRep : BaseRepr S w}
    {k v : Ty B} {a b c : Code .standard 24} {cond : Cond 24} {tCode eCode : Code .standard 24}
    {x x₃ y : Data 24} {T₁ T₂ T : ℕ} {t tBal : MapAVL (k.denote S) (v.denote S)}
    (hx₃ : ExecWithin w (.seq a (.seq b c)) x x₃ T₁) (h0 : x₃.regs 0 = x.regs 0)
    (hx₃m : x₃.mem = x.mem) (hb : ExecWithin w (.branch cond tCode eCode) x₃ y T₂)
    (hT : T₁ + T₂ ≤ T) (hy0 : y.regs 0 ≤ x₃.regs 0 + 18)
    (hext : PrefixFrame (x₃.regs 0) (x₃.regs 0) (y.regs 0) x₃.mem y.mem) (hbal : tBal = t)
    (hrep : MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
      (ValRep BRep (y.regs 0) y.mem v) t (y.regs 1)) :
    ∃ y', ExecWithin w (.seq a (.seq b (.seq c (.branch cond tCode eCode)))) x y' T ∧
      y'.regs 0 ≤ x.regs 0 + 18 ∧ PrefixFrame (x.regs 0) (x.regs 0) (y'.regs 0) x.mem y'.mem ∧
      MapAVL.Rep w (y'.regs 0) y'.mem (ValRep BRep (y'.regs 0) y'.mem k)
        (ValRep BRep (y'.regs 0) y'.mem v) tBal (y'.regs 1) :=
  ⟨y, ExecWithin.seq_shift3 ((hx₃.seq hb).mono hT), by omega,
    by simpa only [h0, hx₃m] using hext, hbal ▸ hrep⟩

private theorem balanceLeft_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {k₀ : k.denote S} {v₀ : v.denote S}
    {l rT : MapAVL (k.denote S) (v.denote S)} (x : Data 24)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1)
    (hfitHp : Fits w (x.regs 0 + 18)) (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hlHC : l.HeightConsistent) (hrHC : rT.HeightConsistent)
    (hleft : rT.cachedHeight + 1 < l.cachedHeight)
    (hk : ValRep BRep (x.regs 0) x.mem k k₀ (x.regs 4))
    (hv : ValRep BRep (x.regs 0) x.mem v v₀ (x.regs 5))
    (hl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) l (x.regs 6))
    (hr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) rT (x.regs 7)) :
    let res := AVLTree.balance (k₀, v₀) l rT
    ∃ y, ExecWithin w balanceLeftCode x y 152 ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) res (y.regs 1) := by
  cases l with
  | nil => simp only [AVLTree.cachedHeight_nil] at hleft; omega
  | node lkv lh ll lr =>
    rcases lkv with ⟨lk, lv⟩
    obtain ⟨hlh, hllHC, hlrHC⟩ := hlHC
    obtain ⟨x₃, hx₃, hx₃m, h0, h2, h3, hx₃hl, hx₃hr, hk', hv', hck, hcv, hcl, hcr, hr'⟩ :=
      loadNodeAndHeights_execWithin 6 7 x (Or.inl ⟨rfl, rfl⟩) hzero hone (hfitHp.of_le (by omega))
        hk hv hl hr
    have hl' := hleft; simp only [AVLTree.cachedHeight_node] at hl'
    by_cases hlt : ll.cachedHeight < lr.cachedHeight
    · cases lr with
      | nil => simp only [AVLTree.cachedHeight_nil] at hlt; omega
      | node lrkv lrh lrl lrr =>
        rcases lrkv with ⟨lrk, lrv⟩
        obtain ⟨y, hy, hy0, hext, hyrep⟩ :=
          balanceLeftDouble_execWithin (ll := ll) (lrl := lrl) (lrr := lrr) (rT := rT)
            x₃ (by omega) h2 h3 (h0 ▸ hfitHp)
            (hfitSz.of_le (by simp only [AVLTree.numNodes_node]; omega))
          hllHC hlrHC.2.1 hlrHC.2.2 hrHC hk' hv' hck hcv hcl hcr hr'
        simp only [AVLTree.cachedHeight_node] at hlt
        have hbal : AVLTree.balance (k₀, v₀) (.node (lk, lv) lh ll (.node (lrk, lrv) lrh lrl lrr))
            rT = AVLTree.rotateRight (k₀, v₀)
              (AVLTree.rotateLeft (lk, lv) ll (.node (lrk, lrv) lrh lrl lrr)) rT := by
          simp [AVLTree.balance, hl', show ¬lrh ≤ ll.cachedHeight by omega]
        exact seq_assoc_branch_wrap hx₃ h0 hx₃m (ExecWithin.branch_pos
          (by simp [Cond.Holds, balHL, balHR, hx₃hl, hx₃hr, hlt]) hy)
          (by omega) hy0 hext hbal hyrep
    · obtain ⟨y, hy, hy0, hext, hyrep⟩ := balSingleMk_execWithin false 21 15 7 12 13 14 x₃
        (by decide) (by decide) ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ (by omega) h2 h3
        (h0 ▸ hfitHp)
        (hfitSz.of_le (by simp only [AVLTree.numNodes_node, ↓reduceIte, Bool.false_eq_true]; omega))
        (by have := MapAVL.height_le_numNodes hlrHC; have := MapAVL.height_le_numNodes hrHC
            omega)
        (MapAVL.height_le_numNodes hllHC) hk' hv' hcr hr' hck hcv hcl
      have hbal : AVLTree.balance (k₀, v₀) (.node (lk, lv) lh ll lr) rT =
          AVLTree.rotateRight (k₀, v₀) (.node (lk, lv) lh ll lr) rT := by
        simp [AVLTree.balance, hl', show lr.cachedHeight ≤ ll.cachedHeight by omega]
      exact seq_assoc_branch_wrap hx₃ h0 hx₃m (ExecWithin.branch_neg
        (by simp [Cond.Holds, balHL, balHR, hx₃hl, hx₃hr, hlt]) hy)
        (by omega) hy0 hext hbal hyrep

private theorem balanceRight_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {k₀ : k.denote S} {v₀ : v.denote S}
    {l rT : MapAVL (k.denote S) (v.denote S)} (x : Data 24)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1)
    (hfitHp : Fits w (x.regs 0 + 18)) (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hlHC : l.HeightConsistent) (hrHC : rT.HeightConsistent)
    (hnotleft : ¬rT.cachedHeight + 1 < l.cachedHeight)
    (hright : l.cachedHeight + 1 < rT.cachedHeight)
    (hk : ValRep BRep (x.regs 0) x.mem k k₀ (x.regs 4))
    (hv : ValRep BRep (x.regs 0) x.mem v v₀ (x.regs 5))
    (hl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) l (x.regs 6))
    (hr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) rT (x.regs 7)) :
    let res := AVLTree.balance (k₀, v₀) l rT
    ∃ y, ExecWithin w balanceRightCode x y 152 ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) res (y.regs 1) := by
  cases rT with
  | nil => simp only [AVLTree.cachedHeight_nil] at hright; omega
  | node rkv rh rl rr =>
    rcases rkv with ⟨rk, rv⟩
    obtain ⟨hrh, hrlHC, hrrHC⟩ := hrHC
    obtain ⟨x₃, hx₃, hx₃m, h0, h2, h3, hx₃hl, hx₃hr, hk', hv', hck, hcv, hcl, hcr, hl'⟩ :=
      loadNodeAndHeights_execWithin 7 6 x (Or.inr ⟨rfl, rfl⟩) hzero hone (hfitHp.of_le (by omega))
        hk hv hr hl
    have hnl' := hnotleft; have hr'' := hright; simp only [AVLTree.cachedHeight_node] at hnl' hr''
    by_cases hlt : rr.cachedHeight < rl.cachedHeight
    · cases rl with
      | nil => simp only [AVLTree.cachedHeight_nil] at hlt; omega
      | node rlkv rlh rll rlr =>
        rcases rlkv with ⟨rlk, rlv⟩
        obtain ⟨y, hy, hy0, hext, hyrep⟩ :=
          balanceRightDouble_execWithin (lT := l) (rll := rll) (rlr := rlr) (rr := rr)
            x₃ (by omega) h2 h3 (h0 ▸ hfitHp)
            (hfitSz.of_le (by simp only [AVLTree.numNodes_node]; omega))
          hlHC hrlHC.2.1 hrlHC.2.2 hrrHC hk' hv' hck hcv hl' hcl hcr
        simp only [AVLTree.cachedHeight_node] at hlt
        have hbal : AVLTree.balance (k₀, v₀) l (.node (rk, rv) rh (.node (rlk, rlv) rlh rll rlr)
            rr) = AVLTree.rotateLeft (k₀, v₀) l
              (AVLTree.rotateRight (rk, rv) (.node (rlk, rlv) rlh rll rlr) rr) := by
          simp [AVLTree.balance, hnl', hr'', show ¬rlh ≤ rr.cachedHeight by omega]
        exact seq_assoc_branch_wrap hx₃ h0 hx₃m (ExecWithin.branch_pos
          (by simp [Cond.Holds, balHL, balHR, hx₃hl, hx₃hr, hlt]) hy)
          (by omega) hy0 hext hbal hyrep
    · obtain ⟨y, hy, hy0, hext, hyrep⟩ := balSingleMk_execWithin true 20 6 14 12 13 15 x₃
        (by decide) (by decide) ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ (by omega) h2 h3
        (h0 ▸ hfitHp)
        (hfitSz.of_le (by simp only [AVLTree.numNodes_node, ↓reduceIte]; omega))
        (by have := MapAVL.height_le_numNodes hlHC; have := MapAVL.height_le_numNodes hrlHC
            omega)
        (MapAVL.height_le_numNodes hrrHC) hk' hv' hl' hcl hck hcv hcr
      have hbal : AVLTree.balance (k₀, v₀) l (.node (rk, rv) rh rl rr) =
          AVLTree.rotateLeft (k₀, v₀) l (.node (rk, rv) rh rl rr) := by
        simp [AVLTree.balance, hnl', hr'', show rl.cachedHeight ≤ rr.cachedHeight by omega]
      exact seq_assoc_branch_wrap hx₃ h0 hx₃m (ExecWithin.branch_neg
        (by simp [Cond.Holds, balHL, balHR, hx₃hl, hx₃hr, hlt]) hy)
        (by omega) hy0 hext hbal hyrep

private theorem balanceCodeHeights_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {l rT : MapAVL (k.denote S) (v.denote S)} (x : Data 24)
    (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1)
    (hfit0 : Fits w (x.regs 0)) (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hrHC : rT.HeightConsistent)
    (hl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) l (x.regs 6))
    (hr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) rT (x.regs 7)) :
    let prep : Code .standard 24 := ram[
      ⟪mapTreeHeight balHL balL balCur balZero⟫; ⟪mapTreeHeight balHR balR balCur balZero⟫;
      balDiff ← balHR + balOne ]
    ∃ x₃, ExecWithin w prep x x₃ 11 ∧ x₃.mem = x.mem ∧
      x₃.regs 9 = l.cachedHeight ∧ x₃.regs 10 = rT.cachedHeight ∧ x₃.regs 11 = rT.cachedHeight + 1 ∧
      ∀ j : Fin 24, j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → x₃.regs j = x.regs j := by
  obtain ⟨x₂, hx₂, hx₂m, hx₂9, hx₂10, hx₂keep⟩ := evalTwoSubtreeFields AVLTree.cachedHeight
    mapTreeHeight (fun dst ptr cur zero z t hpc hz hf ht =>
      MapTreeRep.height_execWithin (Rk := ValRep BRep (z.regs 0) z.mem k)
        (Rv := ValRep BRep (z.regs 0) z.mem v) dst ptr cur zero z hpc hz hf ⟨t, ht, rfl, rfl⟩)
    9 10 6 7 8 2 x (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hzero hfit0 hl hr
  have hx₂3 : x₂.regs 3 = 1 := (hx₂keep 3 (by decide) (by decide) (by decide)).trans hone
  have hrH := MapAVL.height_le_numNodes hrHC
  have haddL : Fits w (BinOp.add.eval (x₂.regs 10) (x₂.regs 3)) := by
    simpa only [BinOp.eval, hx₂10, hx₂3] using hfitSz.of_le (by omega)
  refine ⟨x₂.set 11 _,
    by simpa only [ExecWithin.seq_assoc] using (hx₂.seq (ExecWithin.bin haddL)).mono (by omega),
    hx₂m, by simp [hx₂9], by simp [hx₂10], by simp [BinOp.eval, hx₂10, hx₂3],
    fun j j8 j9 j10 j11 => by simp [Function.update_of_ne j11, hx₂keep j j9 j10 j8]⟩

private theorem balanceCode_rightOrNoRot {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {k₀ : k.denote S} {v₀ : v.denote S}
    {l rT : MapAVL (k.denote S) (v.denote S)} (x₃ : Data 24)
    (hpos : 1 ≤ x₃.regs 0) (hx₃2 : x₃.regs 2 = 0) (hx₃3 : x₃.regs 3 = 1)
    (hfitHp : Fits w (x₃.regs 0 + 18)) (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hlHC : l.HeightConsistent) (hrHC : rT.HeightConsistent)
    (hleft : ¬rT.cachedHeight + 1 < l.cachedHeight)
    (hx₃9 : x₃.regs 9 = l.cachedHeight) (hx₃10 : x₃.regs 10 = rT.cachedHeight)
    (hk₃ : ValRep BRep (x₃.regs 0) x₃.mem k k₀ (x₃.regs 4))
    (hv₃ : ValRep BRep (x₃.regs 0) x₃.mem v v₀ (x₃.regs 5))
    (hl₃ : MapAVL.Rep w (x₃.regs 0) x₃.mem (ValRep BRep (x₃.regs 0) x₃.mem k)
      (ValRep BRep (x₃.regs 0) x₃.mem v) l (x₃.regs 6))
    (hr₃ : MapAVL.Rep w (x₃.regs 0) x₃.mem (ValRep BRep (x₃.regs 0) x₃.mem k)
      (ValRep BRep (x₃.regs 0) x₃.mem v) rT (x₃.regs 7)) :
    let tail : Code .standard 24 := ram[
      balDiff ← balHL + balOne;
      if balDiff < balHR then [ ⟪balanceRightCode⟫ ] else [
        ⟪mkNodeCode balHp balDst balCur balZero balOne balK balV balL balR balDiff balS1 balS2⟫ ] ]
    ∃ y, ExecWithin w tail x₃ y 155 ∧ y.regs 0 ≤ x₃.regs 0 + 18 ∧
      PrefixFrame (x₃.regs 0) (x₃.regs 0) (y.regs 0) x₃.mem y.mem ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) (AVLTree.balance (k₀, v₀) l rT) (y.regs 1) := by
  have hlH := MapAVL.height_le_numNodes hlHC
  have hrH := MapAVL.height_le_numNodes hrHC
  have haddR : Fits w (BinOp.add.eval (x₃.regs 9) (x₃.regs 3)) := by
    simpa only [BinOp.eval, hx₃9, hx₃3] using hfitSz.of_le (by omega)
  set x₄ := x₃.set 11 (BinOp.add.eval (x₃.regs 9) (x₃.regs 3))
  have hx₄0 : x₄.regs 0 = x₃.regs 0 := rfl
  have hx₄11 : x₄.regs 11 = l.cachedHeight + 1 := by simp [x₄, BinOp.eval, hx₃9, hx₃3]
  have hx₄10 : x₄.regs 10 = rT.cachedHeight := by simp [x₄, hx₃10]
  by_cases hright : l.cachedHeight + 1 < rT.cachedHeight
  · obtain ⟨y, hy, hy0, hext, hyrep⟩ := balanceRight_execWithin x₄ hpos hx₃2 hx₃3 hfitHp hfitSz
      hlHC hrHC hleft hright hk₃ hv₃ hl₃ hr₃
    have hnr : Cond.Holds (.lt balDiff balHR) x₄ := by
      simp [Cond.Holds, balDiff, balHR, hx₄11, hx₄10, hright]
    exact ⟨y, ((ExecWithin.bin haddR).seq (ExecWithin.branch_pos hnr hy)).mono (by omega),
      by rw [hx₄0] at hy0; exact hy0, hext, hyrep⟩
  · obtain ⟨y, hy, hy0, hext, hyrep, -⟩ := mkNodeCode_execWithin 0 1 8 2 3 4 5 6 7 11 22 23 x₄
      (by decide) hpos hx₃2 hx₃3 (hfitHp.of_le (by omega)) (hfitSz.of_le (by omega)) hfitSz
      hk₃ hv₃ hl₃ hr₃
    have hbal : AVLTree.balance (k₀, v₀) l rT = AVLTree.mkNode (k₀, v₀) l rT := by
      simp [AVLTree.balance, hleft, hright]
    have hnr : ¬Cond.Holds (.lt balDiff balHR) x₄ := by
      simp [Cond.Holds, balDiff, balHR, hx₄11, hx₄10, hright]
    exact ⟨y, ((ExecWithin.bin haddR).seq (ExecWithin.branch_neg hnr hy)).mono (by omega),
      by rw [hx₄0] at hy0; omega, hext, hbal ▸ hyrep⟩

/-- Execute `balanceCode` within `168` instructions, allocating at most `18` arena words and
returning a `MapAVL.Rep` for `AVLTree.balance (k₀, v₀) l rT`. -/
theorem balanceCode_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {k₀ : k.denote S} {v₀ : v.denote S}
    {l rT : MapAVL (k.denote S) (v.denote S)} (x : Data 24)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1)
    (hfitHp : Fits w (x.regs 0 + 18)) (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hlHC : l.HeightConsistent) (hrHC : rT.HeightConsistent)
    (hk : ValRep BRep (x.regs 0) x.mem k k₀ (x.regs 4))
    (hv : ValRep BRep (x.regs 0) x.mem v v₀ (x.regs 5))
    (hl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) l (x.regs 6))
    (hr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) rT (x.regs 7)) :
    ∃ y, ExecWithin w balanceCode x y 168 ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) (AVLTree.balance (k₀, v₀) l rT) (y.regs 1) := by
  obtain ⟨x₃, hx₃, hx₃m, hx₃9, hx₃10, hx₃11, hx₃keep⟩ :=
    balanceCodeHeights_execWithin x hzero hone (hfitHp.of_le (by omega)) hfitSz hrHC hl hr
  have hx₃0 : x₃.regs 0 = x.regs 0 := hx₃keep 0 (by decide) (by decide) (by decide) (by decide)
  have hx₃2 : x₃.regs 2 = 0 :=
    (hx₃keep 2 (by decide) (by decide) (by decide) (by decide)).trans hzero
  have hx₃3 : x₃.regs 3 = 1 :=
    (hx₃keep 3 (by decide) (by decide) (by decide) (by decide)).trans hone
  have hk₃ := hx₃m ▸ hx₃0 ▸ hx₃keep 4 (by decide) (by decide) (by decide) (by decide) ▸ hk
  have hv₃ := hx₃m ▸ hx₃0 ▸ hx₃keep 5 (by decide) (by decide) (by decide) (by decide) ▸ hv
  have hl₃ := hx₃m ▸ hx₃0 ▸ hx₃keep 6 (by decide) (by decide) (by decide) (by decide) ▸ hl
  have hr₃ := hx₃m ▸ hx₃0 ▸ hx₃keep 7 (by decide) (by decide) (by decide) (by decide) ▸ hr
  have hbr : ∃ y, ExecWithin w (.branch (.lt balDiff balHL) balanceLeftCode (ram[
      balDiff ← balHL + balOne;
      if balDiff < balHR then [ ⟪balanceRightCode⟫ ] else [
        ⟪mkNodeCode balHp balDst balCur balZero balOne balK
          balV balL balR balDiff balS1 balS2⟫ ] ]))
      x₃ y 157 ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) (AVLTree.balance (k₀, v₀) l rT) (y.regs 1) := by
    by_cases hleft : rT.cachedHeight + 1 < l.cachedHeight
    · obtain ⟨y, hy, hy0, hext, hyrep⟩ := balanceLeft_execWithin x₃ (hx₃0 ▸ hpos) hx₃2 hx₃3
        (hx₃0 ▸ hfitHp) hfitSz hlHC hrHC hleft hk₃ hv₃ hl₃ hr₃
      have hc : Cond.Holds (.lt balDiff balHL) x₃ := by
        simp [Cond.Holds, balDiff, balHL, hx₃11, hx₃9, hleft]
      exact ⟨y, (ExecWithin.branch_pos hc hy).mono (by omega), by omega,
        by simpa only [hx₃0, hx₃m] using hext, hyrep⟩
    · obtain ⟨y, hy, hy0, hext, hyrep⟩ := balanceCode_rightOrNoRot x₃ (hx₃0 ▸ hpos) hx₃2 hx₃3
        (hx₃0 ▸ hfitHp) hfitSz hlHC hrHC hleft hx₃9 hx₃10 hk₃ hv₃ hl₃ hr₃
      have hnl : ¬Cond.Holds (.lt balDiff balHL) x₃ := by
        simp [Cond.Holds, balDiff, balHL, hx₃11, hx₃9, hleft]
      exact ⟨y, (ExecWithin.branch_neg hnl hy).mono (by omega), by omega,
        by simpa only [hx₃0, hx₃m] using hext, hyrep⟩
  obtain ⟨y, hy, hy0, hext, hyrep⟩ := hbr
  exact ⟨y, by simpa only [balanceCode] using ExecWithin.seq_shift3 ((hx₃.seq hy).mono (by omega)),
    hy0, hext, hyrep⟩

end Balance

end Cslib.Computability.CostedIR
