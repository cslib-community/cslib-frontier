/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.AVL
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.Width

/-!
# AVL rebalancing, search-path zippers, and `O(1)` Word-RAM rebalancing for `CostedIR`

Layers AVL rebalancing (`AVLTree.balance`), search-path zipper reconstruction (`MapAVL.ZipperFrame`,
`MapAVL.ZipperValid`, `MapAVL.rebuildBalance`), 3-word arena path stacks (`MapAVL.PathStackRep`),
and the certified `O(1)` Word-RAM rebalancing routine (`balanceCode`, using
`Cslib.WordRAM.loadRecord` and private `O(1)` node allocation `mkNodeCode`) onto
`CslibFrontier/Computability/CostedIR/WordRAM/PersistentMap/AVL.lean` (part of #2205).

Structural cached-height consistency (`AVLTree.heightConsistent_balance`), balance preservation, and
height bounds (`AVLTree.balanced_and_height_balance`) are reused directly from
`CslibFrontier/DataStructure/AVLTree/Basic.lean` without re-proving rotation height casework.

## Main definitions

- `MapAVL.ZipperFrame`, `MapAVL.parentTree`, `MapAVL.rebuildBalance`, `MapAVL.ZipperValid`,
  `MapAVL.PathStackRep`: search-path zipper frame record, upwards AVL rebalancing, validity
  predicate, and 3-word arena stack layout `[parentPtr, dirBit, nextFrame]`.
- `balanceCode`: `O(1)` single/double AVL rebalancing routine on `Fin 24` (`≤ 168` instructions,
  `≤ 18` arena words).

## Main results

- `MapAVL.rebuildBalance_spec`, `MapAVL.ZipperValid.hole_subset_origRoot`,
  `MapAVL.ZipperValid.hole_numNodes_le`, `MapAVL.ZipperValid.origRoot_get_eq_none_of_nil`,
  `MapAVL.Valid.replace_root_key`, `MapAVL.ZipperValid.rebuildBalance_keys_mem`: full zipper
  correctness preserving `MapAVL.Valid`, updating `numNodes` by `δ`, and refining `mSetVal` up to
  `MapEquiv`.
- `balanceCode_not_readsWidth`, `balanceCode_isRandFree`, `balanceCode_execWithin`: width
  independence, randomness-freeness, and certified Word-RAM execution for `O(1)` rebalancing.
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

/-- A single parent-context frame along a search-path zipper down a `MapAVL`. -/
structure ZipperFrame (α β : Type) where
  /-- Key stored at the parent node. -/
  key : α
  /-- Value stored at the parent node. -/
  val : β
  /-- Descent direction from the parent to the focused subtree (`false` = left, `true` = right). -/
  isRight : Bool
  /-- Sibling subtree on the opposite side of the focused subtree. -/
  sibling : MapAVL α β

/-- Combine a focused child `hole` with its parent frame `f` via `AVLTree.mkNode`. -/
@[expose] def parentTree {α β : Type} (f : ZipperFrame α β) (hole : MapAVL α β) : MapAVL α β :=
  AVLTree.mkNode (f.key, f.val)
    (if f.isRight then f.sibling else hole)
    (if f.isRight then hole else f.sibling)

/-- Rebalance upwards along a zipper stack of `ZipperFrame` steps. -/
@[expose] def rebuildBalance {α β : Type} : List (ZipperFrame α β) → MapAVL α β → MapAVL α β
  | [], t => t
  | f :: rest, t =>
    rebuildBalance rest <|
      if f.isRight then AVLTree.balance (f.key, f.val) f.sibling t
      else AVLTree.balance (f.key, f.val) t f.sibling

/-- Validity of a search-path zipper from `origRoot` down to `hole` for key `key`. -/
@[expose] def ZipperValid (OI : OpsInterp S O) (ltE : Expr O [k, k] .bool)
    (key : k.denote S) :
    List (ZipperFrame (k.denote S) (v.denote S)) →
    MapAVL (k.denote S) (v.denote S) → MapAVL (k.denote S) (v.denote S) → Prop
  | [], hole, origRoot => hole = origRoot
  | f :: rest, hole, origRoot =>
    let p := parentTree f hole
    Valid OI ltE p ∧
    (if f.isRight then ltE.eval OI (.cons f.key (.cons key .nil)) = true
     else ltE.eval OI (.cons key (.cons f.key .nil)) = true) ∧
    ZipperValid OI ltE key rest p origRoot

private theorem rebuildBalance_step_toList {B : Type} {S : SortInterp B} {O : OpSig B}
    {k v : Ty B} {OI : OpsInterp S O} {eqE : Expr O [k, k] .bool}
    (hord : LawfulMapEq OI eqE) (f : ZipperFrame (k.denote S) (v.denote S))
    (key : k.denote S) {hole newHole : MapAVL (k.denote S) (v.denote S)}
    (hkeys : ∀ p ∈ newHole.toList,
      eqE.eval OI (.cons p.1 (.cons key .nil)) = true ∨
      ∃ q ∈ hole.toList, eqE.eval OI (.cons p.1 (.cons q.1 .nil)) = true) :
    let p := parentTree f hole
    let p' : MapAVL (k.denote S) (v.denote S) :=
      if f.isRight then AVLTree.balance (f.key, f.val) f.sibling newHole
      else AVLTree.balance (f.key, f.val) newHole f.sibling
    ∀ q ∈ p'.toList,
      eqE.eval OI (.cons q.1 (.cons key .nil)) = true ∨
      ∃ q₀ ∈ p.toList, eqE.eval OI (.cons q.1 (.cons q₀.1 .nil)) = true := by
  intro p p' q hq
  cases hdir : f.isRight <;>
    simp only [p', hdir, ↓reduceIte, Bool.false_eq_true, toList_balance, List.mem_append,
      List.mem_cons] at hq
  · rcases hq with hq | rfl | hq
    · exact (hkeys q hq).imp_right fun ⟨q₀, hq₀, h⟩ =>
        ⟨q₀, by simp [p, parentTree, hdir, toList_mkNode, hq₀], h⟩
    · exact Or.inr ⟨(f.key, f.val), by simp [p, parentTree, hdir, toList_mkNode], hord.eq_refl _⟩
    · exact Or.inr ⟨q, by simp [p, parentTree, hdir, toList_mkNode, hq], hord.eq_refl _⟩
  · rcases hq with hq | rfl | hq
    · exact Or.inr ⟨q, by simp [p, parentTree, hdir, toList_mkNode, hq], hord.eq_refl _⟩
    · exact Or.inr ⟨(f.key, f.val), by simp [p, parentTree, hdir, toList_mkNode], hord.eq_refl _⟩
    · exact (hkeys q hq).imp_right fun ⟨q₀, hq₀, h⟩ =>
        ⟨q₀, by simp [p, parentTree, hdir, toList_mkNode, hq₀], h⟩

private theorem parent_height_bounds {α β : Type} (f : ZipperFrame α β)
    {hole newHole p' : MapAVL α β}
    (hhLo : hole.cachedHeight ≤ newHole.cachedHeight)
    (hhHi : newHole.cachedHeight ≤ hole.cachedHeight + 1)
    (hhs : hole.cachedHeight ≤ f.sibling.cachedHeight + 1 ∧
      f.sibling.cachedHeight ≤ hole.cachedHeight + 1)
    (hlo : max newHole.cachedHeight f.sibling.cachedHeight ≤ p'.cachedHeight)
    (hhi : p'.cachedHeight ≤ 1 + max newHole.cachedHeight f.sibling.cachedHeight)
    (heqH : newHole.cachedHeight ≤ f.sibling.cachedHeight + 1 →
      f.sibling.cachedHeight ≤ newHole.cachedHeight + 1 →
      p'.cachedHeight = 1 + max newHole.cachedHeight f.sibling.cachedHeight) :
    (parentTree f hole).cachedHeight ≤ p'.cachedHeight ∧
      p'.cachedHeight ≤ (parentTree f hole).cachedHeight + 1 := by
  have hpLo : (parentTree f hole).cachedHeight ≤ p'.cachedHeight := by
    by_cases hbal : newHole.cachedHeight ≤ f.sibling.cachedHeight + 1 ∧
        f.sibling.cachedHeight ≤ newHole.cachedHeight + 1
    · rw [heqH hbal.1 hbal.2]
      cases hdir : f.isRight <;> simp [parentTree, hdir, AVLTree.cachedHeight_mkNode] <;> omega
    · cases hdir : f.isRight <;> simp [parentTree, hdir, AVLTree.cachedHeight_mkNode] <;> omega
  exact ⟨hpLo, by
    cases hdir : f.isRight <;> simp [parentTree, hdir, AVLTree.cachedHeight_mkNode] <;> omega⟩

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
    (f : ZipperFrame (k.denote S) (v.denote S)) (key : k.denote S)
    {hole newHole : MapAVL (k.denote S) (v.denote S)}
    (hpValid : Valid OI ltE (parentTree f hole))
    (hlt : if f.isRight then ltE.eval OI (.cons f.key (.cons key .nil)) = true
      else ltE.eval OI (.cons key (.cons f.key .nil)) = true)
    (hnewV : Valid OI ltE newHole)
    (hhLo : hole.cachedHeight ≤ newHole.cachedHeight)
    (hhHi : newHole.cachedHeight ≤ hole.cachedHeight + 1)
    (hkeys : ∀ p ∈ newHole.toList,
      eqE.eval OI (.cons p.1 (.cons key .nil)) = true ∨
      ∃ q ∈ hole.toList, eqE.eval OI (.cons p.1 (.cons q.1 .nil)) = true) :
    let p := parentTree f hole
    let p' : MapAVL (k.denote S) (v.denote S) :=
      if f.isRight then AVLTree.balance (f.key, f.val) f.sibling newHole
      else AVLTree.balance (f.key, f.val) newHole f.sibling
    Valid OI ltE p' ∧ p.cachedHeight ≤ p'.cachedHeight ∧ p'.cachedHeight ≤ p.cachedHeight + 1 ∧
      ∀ q ∈ p'.toList,
        eqE.eval OI (.cons q.1 (.cons key .nil)) = true ∨
        ∃ q₀ ∈ p.toList, eqE.eval OI (.cons q.1 (.cons q₀.1 .nil)) = true := by
  have htl := rebuildBalance_step_toList hord.toLawfulMapEq f key hkeys
  cases hdir : f.isRight <;>
    simp only [hdir, Bool.false_eq_true, ↓reduceIte, parentTree, AVLTree.mkNode] at hpValid hlt ⊢
  · obtain ⟨⟨_, hor, hl_pk, hpk_r⟩, ⟨_, _, hcr⟩, ⟨hl1, hl2, _, hbr⟩⟩ := hpValid
    obtain ⟨hv', hlo, hhi, heqH⟩ := valid_and_height_balance hord f.key f.val hnewV ⟨hor, hcr, hbr⟩
      (key_sep_of_equiv (fun a => ltE.eval OI (.cons a (.cons f.key .nil)) = true)
        (fun _ _ h hlt' => hord.lt_congr_left _ _ _ h ▸ hlt') hlt hl_pk hkeys)
      hpk_r (by omega) (by omega)
    have ⟨hpLo', hpHi'⟩ := parent_height_bounds f hhLo hhHi ⟨hl1, hl2⟩ hlo hhi heqH
    simp only [parentTree, hdir, Bool.false_eq_true, ↓reduceIte, AVLTree.mkNode] at hpLo' hpHi'
    exact ⟨hv', hpLo', hpHi', by simpa [parentTree, hdir, AVLTree.mkNode, toList_node] using htl⟩
  · obtain ⟨⟨hol, _, hl_pk, hpk_r⟩, ⟨_, hcl, _⟩, ⟨hr1, hr2, hbl, _⟩⟩ := hpValid
    obtain ⟨hv', hlo, hhi, heqH⟩ := valid_and_height_balance hord f.key f.val ⟨hol, hcl, hbl⟩ hnewV
      hl_pk (key_sep_of_equiv (fun a => ltE.eval OI (.cons f.key (.cons a .nil)) = true)
        (fun _ _ h hlt' => hord.lt_congr_right _ _ _ h ▸ hlt') hlt hpk_r hkeys)
      (by omega) (by omega)
    have ⟨hpLo', hpHi'⟩ := parent_height_bounds f hhLo hhHi ⟨hr2, hr1⟩
      (p' := AVLTree.balance (f.key, f.val) f.sibling newHole)
      (by omega) (by omega) (fun h1 h2 => by rw [heqH h2 h1]; omega)
    simp only [parentTree, hdir, ↓reduceIte, AVLTree.mkNode] at hpLo' hpHi'
    exact ⟨hv', hpLo', hpHi', by simpa [parentTree, hdir, AVLTree.mkNode, toList_node] using htl⟩

private theorem rebuildBalance_step_get (hord : LawfulMapOrd OI eqE ltE)
    (f : ZipperFrame (k.denote S) (v.denote S)) (key : k.denote S) (val : v.denote S)
    {hole newHole : MapAVL (k.denote S) (v.denote S)}
    (hpOrd : Ordered OI ltE (parentTree f hole))
    (hlt : if f.isRight then ltE.eval OI (.cons f.key (.cons key .nil)) = true
      else ltE.eval OI (.cons key (.cons f.key .nil)) = true)
    (hnewOrd : Ordered OI ltE newHole)
    (hp'Ord : Ordered OI ltE
      (if f.isRight then AVLTree.balance (f.key, f.val) f.sibling newHole
       else AVLTree.balance (f.key, f.val) newHole f.sibling))
    (hget : ∀ x, newHole.get OI eqE ltE x =
      if eqE.eval OI (.cons x (.cons key .nil)) then some val else hole.get OI eqE ltE x) :
    let p := parentTree f hole
    let p' : MapAVL (k.denote S) (v.denote S) :=
      if f.isRight then AVLTree.balance (f.key, f.val) f.sibling newHole
      else AVLTree.balance (f.key, f.val) newHole f.sibling
    ∀ x, p'.get OI eqE ltE x =
      if eqE.eval OI (.cons x (.cons key .nil)) then some val else p.get OI eqE ltE x := by
  intro p p' x
  cases hdir : f.isRight <;> dsimp only [p'] <;>
    simp only [hdir, Bool.false_eq_true, ↓reduceIte, parentTree, AVLTree.mkNode]
      at hpOrd hp'Ord hlt ⊢ <;>
    obtain ⟨hol, hor, hl_pk, hpk_r⟩ := hpOrd <;>
    rw [Ordered.get_eq_mapLookup hord x hp'Ord, toList_balance, mapLookup_append, mapLookup_cons,
      ← Ordered.get_eq_mapLookup hord x hnewOrd, hget x]
  · by_cases hxk : eqE.eval OI (.cons x (.cons key .nil)) = true
    · have hltX : ltE.eval OI (.cons x (.cons f.key .nil)) = true :=
        hord.lt_congr_left x key f.key hxk ▸ hlt
      have hxpk : eqE.eval OI (.cons f.key (.cons x .nil)) = false :=
        (hord.eq_symm x f.key).symm ▸ hord.lt_not_eq hltX
      have hxr := mapLookup_eq_none_of_gt hord fun q hq => hord.lt_trans _ _ _ hltX (hpk_r q hq)
      simp [hxk, hxpk, hxr]
    · have hxk' : eqE.eval OI (.cons x (.cons key .nil)) = false := Bool.eq_false_iff.2 hxk
      have hpOrdF : Ordered OI ltE (AVLTree.mkNode (f.key, f.val) hole f.sibling) :=
        ⟨hol, hor, hl_pk, hpk_r⟩
      dsimp only [p]
      simp only [parentTree, hdir, Bool.false_eq_true, ↓reduceIte]
      rw [Ordered.get_eq_mapLookup hord x hpOrdF]
      simp only [hxk', Bool.false_eq_true, ↓reduceIte, AVLTree.mkNode, toList_node,
        mapLookup_append, mapLookup_cons, Ordered.get_eq_mapLookup hord x hol]
  · by_cases hxk : eqE.eval OI (.cons x (.cons key .nil)) = true
    · have hltX : ltE.eval OI (.cons f.key (.cons x .nil)) = true :=
        hord.lt_congr_right f.key x key hxk ▸ hlt
      have hpkx : eqE.eval OI (.cons f.key (.cons x .nil)) = false := hord.lt_not_eq hltX
      have hxl := mapLookup_eq_none_of_lt hord fun q hq => hord.lt_trans _ _ _ (hl_pk q hq) hltX
      simp [hxk, hpkx, hxl]
    · have hxk' : eqE.eval OI (.cons x (.cons key .nil)) = false := Bool.eq_false_iff.2 hxk
      have hpOrdT : Ordered OI ltE (AVLTree.mkNode (f.key, f.val) f.sibling hole) :=
        ⟨hol, hor, hl_pk, hpk_r⟩
      dsimp only [p]
      simp only [parentTree, hdir, ↓reduceIte]
      rw [Ordered.get_eq_mapLookup hord x hpOrdT]
      simp only [hxk', Bool.false_eq_true, ↓reduceIte, AVLTree.mkNode, toList_node,
        mapLookup_append, mapLookup_cons, Ordered.get_eq_mapLookup hord x hor]

/-- Full specification of `rebuildBalance` along a valid zipper: preserves `Valid`, updates
`numNodes` by `δ`, and refines `mSetVal` up to `MapEquiv`. -/
theorem rebuildBalance_spec (hord : LawfulMapOrd OI eqE ltE) {cap δ : ℕ}
    (key : k.denote S) (val : v.denote S)
    {stack : List (ZipperFrame (k.denote S) (v.denote S))}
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
  | cons f rest ih =>
    obtain ⟨hpValid, hlt, hz'⟩ := hz
    obtain ⟨hv', hpLo, hpHi, hkeys'⟩ :=
      rebuildBalance_step_valid hord f key hpValid hlt hnewV hhLo hhHi hkeys
    have hget' := rebuildBalance_step_get hord f key val hpValid.1 hlt hnewV.1 hv'.1 hget
    cases hdir : f.isRight <;>
      simp only [rebuildBalance, hdir, Bool.false_eq_true, ↓reduceIte]
        at hv' hpLo hpHi hkeys' hget' ⊢
    · exact ih hz' hv' (by
        simp only [numNodes_balance, parentTree, hdir, Bool.false_eq_true, ↓reduceIte,
          AVLTree.mkNode, AVLTree.numNodes_node, hsz]
        omega) hpLo hpHi hkeys' hget'
    · exact ih hz' hv' (by
        simp only [numNodes_balance, parentTree, hdir, ↓reduceIte, AVLTree.mkNode,
          AVLTree.numNodes_node, hsz]
        omega) hpLo hpHi hkeys' hget'

/-- Every pair in `hole.toList` belongs to `origRoot.toList` along a valid zipper. -/
theorem ZipperValid.hole_subset_origRoot
    {key : k.denote S}
    {stack : List (ZipperFrame (k.denote S) (v.denote S))}
    {hole origRoot : MapAVL (k.denote S) (v.denote S)}
    (hz : ZipperValid OI ltE key stack hole origRoot) :
    ∀ p ∈ hole.toList, p ∈ origRoot.toList := by
  induction stack generalizing hole with
  | nil =>
    obtain rfl : hole = origRoot := hz
    exact fun _ h => h
  | cons f rest ih =>
    refine fun p hp => ih hz.2.2 p ?_
    cases hdir : f.isRight <;> simp [parentTree, hdir, toList_mkNode, hp]

/-- Along a valid zipper, `hole.numNodes ≤ origRoot.numNodes`. -/
theorem ZipperValid.hole_numNodes_le
    {key : k.denote S}
    {stack : List (ZipperFrame (k.denote S) (v.denote S))}
    {hole origRoot : MapAVL (k.denote S) (v.denote S)}
    (hz : ZipperValid OI ltE key stack hole origRoot) :
    hole.numNodes ≤ origRoot.numNodes := by
  induction stack generalizing hole with
  | nil => obtain rfl : hole = origRoot := hz; exact le_rfl
  | cons f rest ih =>
    have h := ih hz.2.2
    cases hdir : f.isRight <;> simp only [parentTree, hdir, Bool.false_eq_true, ↓reduceIte,
      AVLTree.mkNode, AVLTree.numNodes_node] at h <;> omega

/-- If searching for `key` under a valid zipper reaches `.nil`, `origRoot.get` returns `none`. -/
theorem ZipperValid.origRoot_get_eq_none_of_nil (hord : LawfulMapOrd OI eqE ltE)
    {key : k.denote S}
    {stack : List (ZipperFrame (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)}
    (hz : ZipperValid OI ltE key stack .nil origRoot) :
    origRoot.get OI eqE ltE key = none := by
  have h : ∀ hole, ZipperValid OI ltE key stack hole origRoot →
      hole.get OI eqE ltE key = none → origRoot.get OI eqE ltE key = none := by
    clear hz
    induction stack with
    | nil => intro hole rfl hg; exact hg
    | cons f rest ih =>
      intro hole ⟨_, hlt, hz'⟩ hg
      refine ih (parentTree f hole) hz' ?_
      cases hdir : f.isRight <;> simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hlt
      · have hne : eqE.eval OI (.cons f.key (.cons key .nil)) = false := by
          rw [hord.eq_symm]; exact hord.lt_not_eq hlt
        simpa only [parentTree, hdir, Bool.false_eq_true, ↓reduceIte, AVLTree.mkNode, get, hne, hlt]
          using hg
      · have hne : eqE.eval OI (.cons f.key (.cons key .nil)) = false := hord.lt_not_eq hlt
        have hnlt : ltE.eval OI (.cons key (.cons f.key .nil)) = false :=
          Bool.eq_false_iff.2 fun h =>
            Bool.false_ne_true ((hord.lt_irrefl key).symm.trans (hord.lt_trans _ _ _ h hlt))
        simpa only [parentTree, hdir, Bool.false_eq_true, ↓reduceIte, AVLTree.mkNode, get, hne,
          hnlt] using hg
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
    {stack : List (ZipperFrame (k.denote S) (v.denote S))}
    {hole origRoot newHole : MapAVL (k.denote S) (v.denote S)}
    (hz : ZipperValid OI ltE key stack hole origRoot)
    (hnew : ∀ p ∈ newHole.toList, p.1 = key ∨ ∃ q ∈ hole.toList, p.1 = q.1) :
    ∀ p ∈ (rebuildBalance stack newHole).toList,
      p.1 = key ∨ ∃ q ∈ origRoot.toList, p.1 = q.1 := by
  induction stack generalizing hole newHole with
  | nil =>
    obtain rfl : hole = origRoot := hz
    exact hnew
  | cons f rest ih =>
    refine ih hz.2.2 fun q hq => ?_
    cases hdir : f.isRight <;>
      simp only [hdir, Bool.false_eq_true, ↓reduceIte, toList_balance, List.mem_append,
        List.mem_cons] at hq
    · rcases hq with hq | rfl | hq
      · exact (hnew q hq).imp_right fun ⟨q₀, hq₀, h⟩ =>
          ⟨q₀, by simp [parentTree, hdir, toList_mkNode, hq₀], h⟩
      · exact Or.inr ⟨(f.key, f.val), by simp [parentTree, hdir, toList_mkNode], rfl⟩
      · exact Or.inr ⟨q, by simp [parentTree, hdir, toList_mkNode, hq], rfl⟩
    · rcases hq with hq | rfl | hq
      · exact Or.inr ⟨q, by simp [parentTree, hdir, toList_mkNode, hq], rfl⟩
      · exact Or.inr ⟨(f.key, f.val), by simp [parentTree, hdir, toList_mkNode], rfl⟩
      · exact (hnew q hq).imp_right fun ⟨q₀, hq₀, h⟩ =>
          ⟨q₀, by simp [parentTree, hdir, toList_mkNode, hq₀], h⟩

end Ordered

/-! ## 3. 3-Word Arena Path Stack Representation (`PathStackRep`) -/

/-- 3-word arena frame list `[parentPtr, dirBit, nextFrame]` representing a zipper stack down to
`hole` below frontier `hp` in `mem`. -/
inductive PathStackRep {α β : Type} (w hp : ℕ) (mem : ℕ → ℕ)
    (Rk : α → ℕ → Prop) (Rv : β → ℕ → Prop) :
    List (ZipperFrame α β) → MapAVL α β → ℕ → Prop where
  /-- Empty stack represented by `0`. -/
  | nil (hole : MapAVL α β) : PathStackRep w hp mem Rk Rv [] hole 0
  /-- Frame `[parentPtr, dirBit, nextPtr]` where `parentPtr` represents `parentTree f hole`. -/
  | cons {f : ZipperFrame α β} {hole : MapAVL α β}
      {rest : List (ZipperFrame α β)} {fPtr nPtr nextPtr : ℕ}
      (hpos : 1 ≤ fPtr) (hbound : fPtr + 3 ≤ hp) (hfitPtr : Fits w fPtr)
      (hcell : (Block.mk fPtr 3).Realizes mem ![nPtr, if f.isRight then 1 else 0, nextPtr])
      (hnode : Rep w hp mem Rk Rv (parentTree f hole) nPtr)
      (hrest : PathStackRep w hp mem Rk Rv rest (parentTree f hole) nextPtr) :
      PathStackRep w hp mem Rk Rv (f :: rest) hole fPtr

/-- `PathStackRep` is preserved across append-only prefix frames. -/
theorem PathStackRep.frame {α β : Type} {w hp hp' : ℕ} {mem mem' : ℕ → ℕ}
    {Rk Rk' : α → ℕ → Prop} {Rv Rv' : β → ℕ → Prop}
    (hext : PrefixFrame hp hp hp' mem mem')
    (hRk : ∀ k p, Rk k p → Rk' k p) (hRv : ∀ v p, Rv v p → Rv' v p)
    {stack : List (ZipperFrame α β)} {hole : MapAVL α β} {ptr : ℕ}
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

/-! ## 4. Private `O(1)` 6-Word Node Allocation (`mkNodeCode`) -/

section Balance

private abbrev balHp : Fin 24 := 0
private abbrev balDst : Fin 24 := 1
private abbrev balZero : Fin 24 := 2
private abbrev balOne : Fin 24 := 3
private abbrev balK : Fin 24 := 4
private abbrev balV : Fin 24 := 5
private abbrev balL : Fin 24 := 6
private abbrev balR : Fin 24 := 7
private abbrev balCur : Fin 24 := 8
private abbrev balHL : Fin 24 := 9
private abbrev balHR : Fin 24 := 10
private abbrev balDiff : Fin 24 := 11
private abbrev balCK : Fin 24 := 12
private abbrev balCV : Fin 24 := 13
private abbrev balCL : Fin 24 := 14
private abbrev balCR : Fin 24 := 15
private abbrev balGK : Fin 24 := 16
private abbrev balGV : Fin 24 := 17
private abbrev balGL : Fin 24 := 18
private abbrev balGR : Fin 24 := 19
private abbrev balTmpL : Fin 24 := 20
private abbrev balTmpR : Fin 24 := 21
private abbrev balS1 : Fin 24 := 22
private abbrev balS2 : Fin 24 := 23

private def mkNodeBank : Code .standard 12 :=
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

private def mkNodeCode (dst kReg vReg lReg rReg : Fin 24) : Code .standard 24 :=
  mkNodeBank.rename
    ![balHp, dst, balCur, balZero, balOne, kReg, vReg, lReg, rReg, balDiff, balS1, balS2]

private theorem mkNodeCode_preserves (dst kReg vReg lReg rReg : Fin 24)
    {j : Fin 24} (hj0 : j ≠ balHp) (hjd : j ≠ dst) (hj8 : j ≠ balCur)
    (hj11 : j ≠ balDiff) (hj22 : j ≠ balS1) (hj23 : j ≠ balS2) :
    (mkNodeCode dst kReg vReg lReg rReg).Preserves j := by
  have hb : ∀ a : Fin 12,
      !(a == 0 || a == 1 || a == 2 || a == 9 || a == 10 || a == 11) = true →
        mkNodeBank.Preserves a := Code.preserves_of_preservesAllPred (by decide)
  refine Code.preserves_rename_of_forall fun a ha => ?_
  fin_cases a <;> first
    | exact hb _ rfl | exact absurd ha hj0.symm | exact absurd ha hjd.symm
    | exact absurd ha hj8.symm | exact absurd ha hj11.symm
    | exact absurd ha hj22.symm | exact absurd ha hj23.symm

private theorem mkNodeCode_isRandFree (dst kReg vReg lReg rReg : Fin 24) :
    (mkNodeCode dst kReg vReg lReg rReg).IsRandFree :=
  Code.isRandFree_rename _ ⟨readNullableField_isRandFree .., readNullableField_isRandFree ..,
    ⟨trivial, trivial⟩, readNullableField_isRandFree .., readNullableField_isRandFree ..,
    trivial, trivial, allocWords_isRandFree ..⟩

private theorem mkNodeCode_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {k₀ : k.denote S} {v₀ : v.denote S}
    {l rT : MapAVL (k.denote S) (v.denote S)} (dst kReg vReg lReg rReg : Fin 24) (x : Data 24)
    (hnd : (List.ofFn ![balHp, dst, balCur, balZero, balOne,
      kReg, vReg, lReg, rReg, balDiff, balS1, balS2]).Nodup)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1)
    (hfitHp : Fits w (x.regs 0 + 6)) (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hlN : l.cachedHeight ≤ l.numNodes) (hrN : rT.cachedHeight ≤ rT.numNodes)
    (hk : ValRep BRep (x.regs 0) x.mem k k₀ (x.regs kReg))
    (hv : ValRep BRep (x.regs 0) x.mem v v₀ (x.regs vReg))
    (hl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) l (x.regs lReg))
    (hr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) rT (x.regs rReg)) :
    ∃ y, ExecWithin w (mkNodeCode dst kReg vReg lReg rReg) x y 40 ∧
      y.regs 0 = x.regs 0 + 6 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (x.regs 0 + 6) x.mem y.mem ∧
      MapAVL.Rep w (x.regs 0 + 6) y.mem (ValRep BRep (x.regs 0 + 6) y.mem k)
        (ValRep BRep (x.regs 0 + 6) y.mem v) (AVLTree.mkNode (k₀, v₀) l rT) (y.regs dst) ∧
      ∀ j, j ≠ 0 → j ≠ dst → j ≠ balCur → j ≠ balDiff → j ≠ balS1 → j ≠ balS2 →
        y.regs j = x.regs j := by
  let f : Fin 12 → Fin 24 :=
    ![balHp, dst, balCur, balZero, balOne, kReg, vReg, lReg, rReg, balDiff, balS1, balS2]
  have hinj : Function.Injective f := List.nodup_ofFn.1 hnd
  have hbank : ∃ y, ExecWithin w mkNodeBank (x.comap f) y 40 ∧ y.regs 0 = x.regs 0 + 6 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (x.regs 0 + 6) x.mem y.mem ∧
      MapAVL.Rep w (x.regs 0 + 6) y.mem (ValRep BRep (x.regs 0 + 6) y.mem k)
        (ValRep BRep (x.regs 0 + 6) y.mem v) (AVLTree.mkNode (k₀, v₀) l rT) (y.regs 1) := by
    have hfit0 : Fits w (x.regs 0) := hfitHp.of_le (by omega)
    have hfit0C : Fits w ((x.comap f).regs 0) := hfit0
    have hzeroC : (x.comap f).regs 3 = 0 := hzero
    have honeC : (x.comap f).regs 4 = 1 := hone
    have hlC : MapAVL.Rep w ((x.comap f).regs 0) (x.comap f).mem
        (ValRep BRep ((x.comap f).regs 0) (x.comap f).mem k)
        (ValRep BRep ((x.comap f).regs 0) (x.comap f).mem v) l ((x.comap f).regs 7) := hl
    have hrC : MapAVL.Rep w ((x.comap f).regs 0) (x.comap f).mem
        (ValRep BRep ((x.comap f).regs 0) (x.comap f).mem k)
        (ValRep BRep ((x.comap f).regs 0) (x.comap f).mem v) rT ((x.comap f).regs 8) := hr
    apply WP.exists_execWithin; dsimp only [mkNodeBank]
    apply WP.seq; wram_call (MapTreeRep.height_execWithin
      (Rk := ValRep BRep ((x.comap f).regs 0) (x.comap f).mem k)
      (Rv := ValRep BRep ((x.comap f).regs 0) (x.comap f).mem v) 9 7 2 3 (x.comap f) (by decide)
      hzeroC hfit0C ⟨l, hlC, rfl, rfl⟩) framed with v₁ m₁ ⟨hh₁, rfl, hfr₁⟩
    apply WP.seq; wram_call (MapTreeRep.height_execWithin
      (Rk := ValRep BRep ((x.comap f).regs 0) (x.comap f).mem k)
      (Rv := ValRep BRep ((x.comap f).regs 0) (x.comap f).mem v) 10 8 2 3 _ (by decide) ?_ hfit0C
      ⟨rT, ?_, rfl, rfl⟩) framed [hzeroC, hrC, hfr₁] with v₂ m₂ ⟨hh₂, rfl, hfr₂⟩
    · have hif : WP w (Code.branch (.lt 9 10) (.op (.bin .add 9 10 4)) (.op (.bin .add 9 9 4)))
          ((x.comap f).havoc (mapTreeHeight 9 7 2 3) v₁ (x.comap f).mem |>.havoc
            (mapTreeHeight 10 8 2 3) v₂ (x.comap f).mem)
          (fun x₃ t₃ => t₃ ≤ 3 ∧ x₃.mem = (x.comap f).mem ∧ x₃.regs 0 = (x.comap f).regs 0 ∧
            x₃.regs 3 = 0 ∧ x₃.regs 4 = 1 ∧ x₃.regs 9 = 1 + max l.cachedHeight rT.cachedHeight ∧
            ∀ j : Fin 12, j ≠ 2 → j ≠ 9 → j ≠ 10 → x₃.regs j = (x.comap f).regs j) := by
        wram_exec * [hh₁, hh₂, honeC, hfr₁, hfr₂] <;>
          { wram_simp * [hh₁, hh₂, honeC, hfr₁, hfr₂]
            exact ⟨by omega, fun j j2 j9 j10 => by
              simpa [Data.set_regs, j9] using (hfr₂ j j10 j2).trans (hfr₁ j j9 j2)⟩ }
      refine WP.seq (WP.mono' hif fun x₃ t₃ _ ⟨ht₃, hx₃m, hx₃0, hx₃3, hx₃4, hx₃9, hx₃r⟩ => ?_)
      apply WP.seq; wram_call (MapTreeRep.size_execWithin
        (Rk := ValRep BRep ((x.comap f).regs 0) (x.comap f).mem k)
        (Rv := ValRep BRep ((x.comap f).regs 0) (x.comap f).mem v) 10 7 2 3 x₃ (by decide)
        hx₃3 (hx₃0 ▸ hfit0C)
        ⟨l, by simpa only [hx₃0, hx₃m, hx₃r 7 (by decide) (by decide) (by decide)] using hlC, rfl,
          rfl⟩)
        framed with v₃ m₃ ⟨hs₁, rfl, hfr₃⟩
      apply WP.seq; wram_call (MapTreeRep.size_execWithin (hp := (x.comap f).regs 0)
        (Rk := ValRep BRep ((x.comap f).regs 0) (x.comap f).mem k)
        (Rv := ValRep BRep ((x.comap f).regs 0) (x.comap f).mem v) 11 8 2 3 _ (by decide) ?_ ?_
        ⟨rT, ?_, rfl, rfl⟩) framed [hx₃3, hx₃0, hx₃m, hx₃r 8 (by decide) (by decide) (by decide),
          hfit0C, hfr₃, hrC] with v₄ m₄ ⟨hs₂, rfl, hfr₄⟩
      simp only [← MapAVL.numNodes_eq_length_toList] at hs₁ hs₂
      wram_exec * [hx₃0, hx₃4, hs₁, hs₂, hfr₃, hfr₄]
      have hfitHpS : Fits w ((x.comap f).regs 0 + (Nat.succ 0).succ.succ.succ.succ.succ) := hfitHp
      wram_call (Exists.imp (fun _ ⟨hy, r⟩ => ⟨hy.within, r⟩)
        (allocWords_exec (w := w) 0 1 2 4 ![5, 6, 7, 8, 9, 10] _ (by decide)
          (fun i => by fin_cases i <;> decide) (by decide) (by decide) (by decide) (by decide)
          ?_ ?_))
        framed [hx₃0, hx₃4, hfit0C, hfitHpS, hfr₃, hfr₄] with v₅ m₅ ⟨hyd, hyhp, hym, hext, hcell, -⟩
      change v₅ 1 = x.regs 0 at hyd
      change v₅ 0 = x.regs 0 + 6 at hyhp
      have hext' : PrefixFrame (x.regs 0) (x.regs 0) (x.regs 0 + 6) x.mem m₅ := hyhp ▸ hext
      refine ⟨by omega, hyhp, hext', .node (by omega) (by omega) (hyd ▸ hfit0)
        (hfitSz.of_le (by omega)) hfitSz (Nat.add_comm 1 _) (fun i => ?_)
        (ValRep.frame hext' (by simpa [f, hx₃r 5 (by decide) (by decide) (by decide)] using hk))
        (ValRep.frame hext' (by simpa [f, hx₃r 6 (by decide) (by decide) (by decide)] using hv))
        (hl.frame hext' (fun _ _ => ValRep.frame hext') (fun _ _ => ValRep.frame hext'))
        (hr.frame hext' (fun _ _ => ValRep.frame hext') (fun _ _ => ValRep.frame hext'))⟩
      simp only [Data.comap_mem] at hx₃m hfr₄
      have hx₄ (j : Fin 12) (h : j ≠ 2 ∧ j ≠ 9 ∧ j ≠ 10 ∧ j ≠ 11 := by decide) :=
        (hfr₄ j h.2.2.2 h.1).trans ((hx₃m ▸ hfr₃ j h.2.2.1 h.1).trans (hx₃r j h.1 h.2.1 h.2.2.1))
      have hx₉ := (hfr₄ 9 (by decide) (by decide)).trans
        ((hx₃m ▸ hfr₃ 9 (by decide) (by decide)).trans hx₃9)
      have h := hcell i
      fin_cases i <;> {
        dsimp only [Block.Realizes, Block.read] at h ⊢; wram_simp at h
        simpa [f, hx₄ 5, hx₄ 6, hx₄ 7, hx₄ 8, hx₉] using h }
  obtain ⟨y, hy, hyhp, hext, hrep⟩ := hbank
  refine ⟨y.extend f x, hy.rename hinj,
    by simpa only [Data.extend_regs_of_eq hinj y x 0 balHp rfl, Data.comap_regs] using hyhp,
    by simpa only [Data.extend_mem] using hext,
    by simpa only [Data.extend_regs_of_eq hinj y x 1 dst rfl, Data.extend_mem] using hrep,
    fun j jhp jdst jcur jh1 js1 js2 => (hy.rename hinj).regs_eq
      (mkNodeCode_preserves dst kReg vReg lReg rReg jhp jdst jcur jh1 js1 js2)⟩

/-! ## 5. `O(1)` AVL Single/Double Rebalancing (`balanceCode`) -/

private def balanceDoubleCode (isLeft : Bool) : Code .standard 24 :=
  let gPtr := if isLeft then balCR else balCL
  let k1 := if isLeft then balCK else balK; let v1 := if isLeft then balCV else balV
  let l1 := if isLeft then balCL else balL; let k2 := if isLeft then balK else balCK
  let v2 := if isLeft then balV else balCV; let r2 := if isLeft then balR else balCR
  ram[ ⟪loadRecord gPtr balCur balOne ![balGK, balGV, balGL, balGR]⟫;
       ⟪mkNodeCode balTmpL k1 v1 l1 balGL⟫;
       ⟪mkNodeCode balTmpR k2 v2 balGR r2⟫;
       ⟪mkNodeCode balDst balGK balGV balTmpL balTmpR⟫ ]

private def balanceSingleCode (isLeft : Bool) : Code .standard 24 :=
  let tmp := if isLeft then balTmpR else balTmpL
  let aL := if isLeft then balCR else balL; let aR := if isLeft then balR else balCL
  let rL := if isLeft then balCL else balTmpL; let rR := if isLeft then balTmpR else balCR
  ram[ ⟪mkNodeCode tmp balK balV aL aR⟫;
       ⟪mkNodeCode balDst balCK balCV rL rR⟫ ]

private def balanceHeavyCode (isLeft : Bool) : Code .standard 24 :=
  let ptr := if isLeft then balL else balR
  let c1 := if isLeft then balHL else balHR; let c2 := if isLeft then balHR else balHL
  ram[ ⟪loadRecord ptr balCur balOne ![balCK, balCV, balCL, balCR]⟫;
       ⟪mapTreeHeight balHL balCL balCur balZero⟫;
       ⟪mapTreeHeight balHR balCR balCur balZero⟫;
       if c1 < c2 then [ ⟪balanceDoubleCode isLeft⟫ ] else [ ⟪balanceSingleCode isLeft⟫ ] ]

/-- `O(1)` AVL rebalancing routine on `Fin 24` (`≤ 168` instructions, `≤ 18` arena words).
Inputs `(k, v, l, r)` in registers `4..7`, `hp` in `0`, `zero = 0` in `2`, `one = 1` in `3`;
writes the rebalanced root into `1`. -/
def balanceCode : Code .standard 24 :=
  ram[ ⟪mapTreeHeight balHL balL balCur balZero⟫;
       ⟪mapTreeHeight balHR balR balCur balZero⟫;
       balDiff ← balHR + balOne;
       if balDiff < balHL then [
         ⟪balanceHeavyCode true⟫
       ] else [
         balDiff ← balHL + balOne;
         if balDiff < balHR then [ ⟪balanceHeavyCode false⟫ ]
         else [ ⟪mkNodeCode balDst balK balV balL balR⟫ ]
       ] ]

/-- `balanceCode` never reads the physical word width `w`. -/
theorem balanceCode_not_readsWidth : ¬balanceCode.ReadsWidth :=
  Code.not_readsWidth_of_readsWidthBool (by decide)

/-- `balanceCode` is deterministic (`rand`-free). -/
theorem balanceCode_isRandFree : balanceCode.IsRandFree := by
  have hHeavy (isLeft : Bool) : (balanceHeavyCode isLeft).IsRandFree :=
    ⟨loadRecord_isRandFree .., readNullableField_isRandFree .., readNullableField_isRandFree ..,
     ⟨⟨loadRecord_isRandFree .., mkNodeCode_isRandFree .., mkNodeCode_isRandFree ..,
       mkNodeCode_isRandFree ..⟩,
      ⟨mkNodeCode_isRandFree .., mkNodeCode_isRandFree ..⟩⟩⟩
  exact ⟨readNullableField_isRandFree .., readNullableField_isRandFree .., trivial,
    ⟨hHeavy true, trivial, ⟨hHeavy false, mkNodeCode_isRandFree ..⟩⟩⟩

private theorem loadMapNode_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {nk : k.denote S} {nv : v.denote S} {nh : ℕ}
    {nl nr : MapAVL (k.denote S) (v.denote S)} (hpVal : ℕ) (addr kD vD lD rD : Fin 24)
    (x : Data 24) (hfields_cur : ∀ i, ![kD, vD, lD, rD] i ≠ balCur)
    (hfields_one : ∀ i, ![kD, vD, lD, rD] i ≠ balOne)
    (hinj : Function.Injective ![kD, vD, lD, rD]) (hone : x.regs balOne = 1)
    (hfit : Fits w (x.regs addr + 3))
    (hrep : MapAVL.Rep w hpVal x.mem (ValRep BRep hpVal x.mem k) (ValRep BRep hpVal x.mem v)
      (.node (nk, nv) nh nl nr) (x.regs addr)) :
    ∃ y, ExecWithin w (loadRecord addr balCur balOne ![kD, vD, lD, rD]) x y 8 ∧
      y.mem = x.mem ∧ ValRep BRep hpVal x.mem k nk (y.regs kD) ∧
      ValRep BRep hpVal x.mem v nv (y.regs vD) ∧
      MapAVL.Rep w hpVal x.mem (ValRep BRep hpVal x.mem k) (ValRep BRep hpVal x.mem v) nl
        (y.regs lD) ∧
      MapAVL.Rep w hpVal x.mem (ValRep BRep hpVal x.mem k) (ValRep BRep hpVal x.mem v) nr
        (y.regs rD) ∧
      ∀ j, j ≠ balCur → j ≠ kD → j ≠ vD → j ≠ lD → j ≠ rD → y.regs j = x.regs j := by
  cases hrep with
  | node _ _ _ _ _ _ hcell hk hv hl hr =>
    obtain ⟨y, hy, hm, hf, _, hfr⟩ := loadRecord_exec addr balCur balOne ![kD, vD, lD, rD] x
      (by decide) hfields_cur hfields_one hinj hone hfit
    have h0 := hcell 0; have h1 := hcell 1; have h2 := hcell 2; have h3 := hcell 3
    simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_zero] at h0 h1 h2 h3
    refine ⟨y, hy.within, hm, hf 0 ▸ h0 ▸ hk, hf 1 ▸ h1 ▸ hv, hf 2 ▸ h2 ▸ hl, hf 3 ▸ h3 ▸ hr,
      fun j jc jk jv jl jr => hfr j ?_⟩
    rintro (rfl | ⟨i, rfl⟩)
    · exact jc rfl
    · fin_cases i <;> tauto

private theorem mkNode_height_le_numNodes {α : Type*} {p : α} {l r : AVLTree α}
    (hl : l.cachedHeight ≤ l.numNodes) (hr : r.cachedHeight ≤ r.numNodes) :
    (AVLTree.mkNode p l r).cachedHeight ≤ (AVLTree.mkNode p l r).numNodes := by
  rw [AVLTree.cachedHeight_mkNode]
  dsimp only [AVLTree.mkNode]
  simp only [AVLTree.numNodes_node]
  omega

private theorem balanceDouble_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {k₀ ck : k.denote S} {v₀ cv : v.denote S} {chh : ℕ}
    {l rT cl cr : MapAVL (k.denote S) (v.denote S)} (isLeft : Bool) (x : Data 24)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1)
    (hfitHp : Fits w (x.regs 0 + 18)) (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hlHC : l.HeightConsistent) (hrHC : rT.HeightConsistent)
    (hclHC : cl.HeightConsistent) (hcrHC : cr.HeightConsistent)
    (hch : (if isLeft then l else rT) = .node (ck, cv) chh cl cr)
    (hheavy : if isLeft then rT.cachedHeight + 1 < l.cachedHeight
      else ¬rT.cachedHeight + 1 < l.cachedHeight ∧ l.cachedHeight + 1 < rT.cachedHeight)
    (hlt : if isLeft then cl.cachedHeight < cr.cachedHeight else cr.cachedHeight < cl.cachedHeight)
    (hk : ValRep BRep (x.regs 0) x.mem k k₀ (x.regs 4))
    (hv : ValRep BRep (x.regs 0) x.mem v v₀ (x.regs 5))
    (hl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) l (x.regs 6))
    (hr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) rT (x.regs 7))
    (hck : ValRep BRep (x.regs 0) x.mem k ck (x.regs balCK))
    (hcv : ValRep BRep (x.regs 0) x.mem v cv (x.regs balCV))
    (hcl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) cl (x.regs balCL))
    (hcr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) cr (x.regs balCR)) :
    ∃ y, ExecWithin w (balanceDoubleCode isLeft) x y 132 ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) (AVLTree.balance (k₀, v₀) l rT) (y.regs 1) := by
  have hfit0 : Fits w (x.regs 0) := hfitHp.of_le (by omega)
  rcases hgc : (if isLeft then cr else cl) with _ | ⟨⟨gk, gv⟩, gh, gl, gr⟩
  · cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hgc hlt <;>
      simp [hgc, AVLTree.cachedHeight] at hlt
  have ⟨hglHC, hgrHC, hgcRep⟩ : gl.HeightConsistent ∧ gr.HeightConsistent ∧
      MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
        (ValRep BRep (x.regs 0) x.mem v) (.node (gk, gv) gh gl gr)
        (x.regs (if isLeft then balCR else balCL)) := by
    cases isLeft <;> simp only [↓reduceIte, Bool.false_eq_true] at hgc ⊢
    · exact ⟨(hgc ▸ hclHC).2.1, (hgc ▸ hclHC).2.2, hgc ▸ hcl⟩
    · exact ⟨(hgc ▸ hcrHC).2.1, (hgc ▸ hcrHC).2.2, hgc ▸ hcr⟩
  have hgcBound : Fits w (x.regs (if isLeft then balCR else balCL) + 3) :=
    match hgcRep with | .node hbd .. => hfit0.of_le (by omega)
  apply WP.exists_execWithin; dsimp only [balanceDoubleCode]
  let lNew := AVLTree.mkNode (if isLeft then ck else k₀, if isLeft then cv else v₀)
    (if isLeft then cl else l) gl
  let rNew := AVLTree.mkNode (if isLeft then k₀ else ck, if isLeft then v₀ else cv) gr
    (if isLeft then rT else cr)
  have hlNew : lNew.cachedHeight ≤ lNew.numNodes := by
    cases isLeft <;> exact mkNode_height_le_numNodes
      (MapAVL.height_le_numNodes (by first | exact hclHC | exact hlHC))
      (MapAVL.height_le_numNodes hglHC)
  have hrNew : rNew.cachedHeight ≤ rNew.numNodes := by
    cases isLeft <;> exact mkNode_height_le_numNodes
      (MapAVL.height_le_numNodes hgrHC)
      (MapAVL.height_le_numNodes (by first | exact hcrHC | exact hrHC))
  have hfitNew : Fits w (lNew.numNodes + 1 + rNew.numNodes) := hfitSz.of_le (by
    dsimp only [lNew, rNew]; cases isLeft <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hch hgc ⊢ <;>
      { rw [hch, hgc]; simp only [AVLTree.mkNode, AVLTree.numNodes_node]; omega })
  apply WP.seq; wram_call (loadMapNode_execWithin (BRep := BRep) (nk := gk) (nv := gv) (nh := gh)
    (nl := gl) (nr := gr) (x.regs 0) (if isLeft then balCR else balCL) balGK balGV balGL balGR x
    (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide) (by decide) hone
    hgcBound hgcRep) framed with v₄ m₄ ⟨rfl, hgk, hgv, hgl, hgr, hfr₄⟩
  apply WP.seq; wram_call (mkNodeCode_execWithin (BRep := BRep) (k₀ := if isLeft then ck else k₀)
    (v₀ := if isLeft then cv else v₀) (l := if isLeft then cl else l) (rT := gl) balTmpL
    (if isLeft then balCK else balK) (if isLeft then balCV else balV)
    (if isLeft then balCL else balL) balGL _ (by cases isLeft <;> decide)
    (hfitSz := hfitNew.of_le (by simp only [lNew, AVLTree.mkNode, AVLTree.numNodes_node]; omega))
    (hrN := MapAVL.height_le_numNodes hglHC) ..)
    framed [hpos, hzero, hone, hfitHp, hfr₄] with v₅ m₅ ⟨hy₅, hext₅, hrep₅, hfr₅⟩
  · apply WP.seq; wram_call (mkNodeCode_execWithin (BRep := BRep) (k₀ := if isLeft then k₀ else ck)
      (v₀ := if isLeft then v₀ else cv) (l := gr) (rT := if isLeft then rT else cr) balTmpR
      (if isLeft then balK else balCK) (if isLeft then balV else balCV)
      balGR (if isLeft then balR else balCR) _ (by cases isLeft <;> decide)
      (hfitSz := hfitNew.of_le (by simp only [rNew, AVLTree.mkNode, AVLTree.numNodes_node]; omega))
      (hlN := MapAVL.height_le_numNodes hgrHC) ..)
      framed [hy₅, hzero, hone, hfitHp, hfr₅, hfr₄] with v₆ m₆ ⟨hy₆, hext₆, hrep₆, hfr₆⟩
    · wram_call (mkNodeCode_execWithin (BRep := BRep) (k₀ := gk) (v₀ := gv) (l := lNew)
        (rT := rNew) balDst balGK balGV balTmpL balTmpR _ (by decide)
        (hfitSz := hfitNew) (hlN := hlNew) (hrN := hrNew) ..)
        framed [hy₆, hy₅, hzero, hone, hfitHp, hfr₆, hfr₅, hfr₄] with v₇ m₇ ⟨hy₇, hext₇, hrep₇, -⟩
      · have hbal : AVLTree.balance (k₀, v₀) l rT = AVLTree.mkNode (gk, gv) lNew rNew := by
          dsimp only [lNew, rNew]
          cases isLeft <;>
            simp only [Bool.false_eq_true, ↓reduceIte] at hheavy hlt hch hgc ⊢ <;>
            simp only [AVLTree.balance, AVLTree.rotateLeft, AVLTree.rotateRight,
              AVLTree.cachedHeight, hch, hgc] at hheavy hlt ⊢ <;> split_ifs <;> first | rfl | omega
        exact ⟨by omega, hy₇.symm ▸ (hext₅.trans_frontier hext₆).trans_frontier hext₇,
          hy₇ ▸ hbal ▸ hrep₇⟩
      all_goals first
        | exact ValRep.frame (hext₅.trans_frontier hext₆) hgk
        | exact ValRep.frame (hext₅.trans_frontier hext₆) hgv
        | exact hrep₅.frame hext₆ (fun _ _ => ValRep.frame hext₆) (fun _ _ => ValRep.frame hext₆)
    all_goals first
      | exact MapAVL.height_le_numNodes (by cases isLeft <;> assumption)
      | exact hgr.frame hext₅ (fun _ _ => ValRep.frame hext₅) (fun _ _ => ValRep.frame hext₅)
      | cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> wram_simp * [hfr₄] <;>
          first
          | exact ValRep.frame hext₅ hk | exact ValRep.frame hext₅ hv
          | exact ValRep.frame hext₅ hck | exact ValRep.frame hext₅ hcv
          | exact hr.frame hext₅ (fun _ _ => ValRep.frame hext₅) (fun _ _ => ValRep.frame hext₅)
          | exact hcr.frame hext₅ (fun _ _ => ValRep.frame hext₅) (fun _ _ => ValRep.frame hext₅)
  all_goals first
    | exact MapAVL.height_le_numNodes (by cases isLeft <;> assumption)
    | cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> wram_simp * [hfr₄] <;>
        { wram_simp at hgk hgv hgl hgr
          first
          | exact hk | exact hv | exact hl | exact hck | exact hcv | exact hcl }

private theorem balanceSingle_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {k₀ ck : k.denote S} {v₀ cv : v.denote S} {chh : ℕ}
    {l rT cl cr : MapAVL (k.denote S) (v.denote S)} (isLeft : Bool) (x : Data 24)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1)
    (hfitHp : Fits w (x.regs 0 + 18)) (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hlHC : l.HeightConsistent) (hrHC : rT.HeightConsistent)
    (hclHC : cl.HeightConsistent) (hcrHC : cr.HeightConsistent)
    (hch : (if isLeft then l else rT) = .node (ck, cv) chh cl cr)
    (hheavy : if isLeft then rT.cachedHeight + 1 < l.cachedHeight
      else ¬rT.cachedHeight + 1 < l.cachedHeight ∧ l.cachedHeight + 1 < rT.cachedHeight)
    (hnotlt : if isLeft then ¬cl.cachedHeight < cr.cachedHeight
      else ¬cr.cachedHeight < cl.cachedHeight)
    (hk : ValRep BRep (x.regs 0) x.mem k k₀ (x.regs 4))
    (hv : ValRep BRep (x.regs 0) x.mem v v₀ (x.regs 5))
    (hl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) l (x.regs 6))
    (hr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) rT (x.regs 7))
    (hck : ValRep BRep (x.regs 0) x.mem k ck (x.regs balCK))
    (hcv : ValRep BRep (x.regs 0) x.mem v cv (x.regs balCV))
    (hcl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) cl (x.regs balCL))
    (hcr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) cr (x.regs balCR)) :
    ∃ y, ExecWithin w (balanceSingleCode isLeft) x y 132 ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) (AVLTree.balance (k₀, v₀) l rT) (y.regs 1) := by
  apply WP.exists_execWithin
  dsimp only [balanceSingleCode]
  apply WP.seq
  wram_call (mkNodeCode_execWithin (BRep := BRep) (k₀ := k₀) (v₀ := v₀)
    (l := if isLeft then cr else l) (rT := if isLeft then rT else cl)
    (if isLeft then balTmpR else balTmpL) balK balV
    (if isLeft then balCR else balL) (if isLeft then balR else balCL) x
    (by cases isLeft <;> decide) ..)
    framed [hpos, hzero, hone, hfitHp] with v₄ m₄ ⟨hy₄, hext₄, hrep₄, hfr₄⟩
  · wram_call (mkNodeCode_execWithin (BRep := BRep) (k₀ := ck) (v₀ := cv)
      (l := if isLeft then cl else AVLTree.mkNode (k₀, v₀) l cl)
      (rT := if isLeft then AVLTree.mkNode (k₀, v₀) cr rT else cr)
      balDst balCK balCV (if isLeft then balCL else balTmpL) (if isLeft then balTmpR else balCR) _
      (by cases isLeft <;> decide) ..)
      framed [hy₄, hzero, hone, hfitHp, hfr₄] with v₅ m₅ ⟨hy₅, hext₅, hrep₅, -⟩
    · have hbal : AVLTree.balance (k₀, v₀) l rT = AVLTree.mkNode (ck, cv)
          (if isLeft then cl else AVLTree.mkNode (k₀, v₀) l cl)
          (if isLeft then AVLTree.mkNode (k₀, v₀) cr rT else cr) := by
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hheavy hnotlt hch ⊢ <;>
          simp only [AVLTree.balance, AVLTree.rotateLeft, AVLTree.rotateRight,
            AVLTree.cachedHeight, hch] at hheavy hnotlt ⊢ <;> split_ifs <;> first | rfl | omega
      exact ⟨by omega, hy₅.symm ▸ hext₄.trans_frontier hext₅, hy₅ ▸ hbal ▸ hrep₅⟩
    all_goals (first
      | exact hfitSz.of_le (by cases isLeft <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at hch ⊢ <;>
          { rw [hch]; simp only [AVLTree.mkNode, AVLTree.numNodes_node]; omega })
      | (cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> first
          | exact MapAVL.height_le_numNodes hclHC | exact MapAVL.height_le_numNodes hcrHC
          | exact mkNode_height_le_numNodes (MapAVL.height_le_numNodes hlHC)
              (MapAVL.height_le_numNodes hclHC)
          | exact mkNode_height_le_numNodes (MapAVL.height_le_numNodes hcrHC)
              (MapAVL.height_le_numNodes hrHC))
      | cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> wram_simp * [hfr₄] <;>
        { wram_simp at hrep₄
          first
          | exact hrep₄ | exact ValRep.frame hext₄ hck | exact ValRep.frame hext₄ hcv
          | exact hcl.frame hext₄ (fun _ _ => ValRep.frame hext₄) (fun _ _ => ValRep.frame hext₄)
          | exact hcr.frame hext₄ (fun _ _ => ValRep.frame hext₄) (fun _ _ => ValRep.frame hext₄) })
  all_goals { cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;>
    first
    | exact MapAVL.height_le_numNodes (by assumption)
    | exact hfitSz.of_le (by rw [hch]; simp only [AVLTree.numNodes_node]; omega)
    | exact hl | exact hcr | exact hcl | exact hr }

private theorem balanceHeavy_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {k₀ : k.denote S} {v₀ : v.denote S}
    {l rT : MapAVL (k.denote S) (v.denote S)} (isLeft : Bool) (x : Data 24)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1)
    (hfitHp : Fits w (x.regs 0 + 18)) (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hlHC : l.HeightConsistent) (hrHC : rT.HeightConsistent)
    (hheavy : if isLeft then rT.cachedHeight + 1 < l.cachedHeight
      else ¬rT.cachedHeight + 1 < l.cachedHeight ∧ l.cachedHeight + 1 < rT.cachedHeight)
    (hk : ValRep BRep (x.regs 0) x.mem k k₀ (x.regs 4))
    (hv : ValRep BRep (x.regs 0) x.mem v v₀ (x.regs 5))
    (hl : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) l (x.regs 6))
    (hr : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) rT (x.regs 7)) :
    ∃ y, ExecWithin w (balanceHeavyCode isLeft) x y 152 ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v) (AVLTree.balance (k₀, v₀) l rT) (y.regs 1) := by
  have hfit0 : Fits w (x.regs 0) := hfitHp.of_le (by omega)
  obtain ⟨ck, cv, chh, cl, cr, hch, hclHC, hcrHC, hchRep⟩ : ∃ ck cv chh cl cr,
      (if isLeft then l else rT) = .node (ck, cv) chh cl cr ∧ cl.HeightConsistent ∧
      cr.HeightConsistent ∧ MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
        (ValRep BRep (x.regs 0) x.mem v) (.node (ck, cv) chh cl cr)
        (x.regs (if isLeft then balL else balR)) := by
    cases isLeft <;> simp only [↓reduceIte, Bool.false_eq_true] at hheavy ⊢
    · rcases hrT : rT with _ | ⟨⟨ck, cv⟩, chh, cl, cr⟩
      · simp [hrT, AVLTree.cachedHeight] at hheavy
      · exact ⟨ck, cv, chh, cl, cr, rfl, (hrT ▸ hrHC).2.1, (hrT ▸ hrHC).2.2, hrT ▸ hr⟩
    · rcases hlT : l with _ | ⟨⟨ck, cv⟩, chh, cl, cr⟩
      · simp [hlT, AVLTree.cachedHeight] at hheavy
      · exact ⟨ck, cv, chh, cl, cr, rfl, (hlT ▸ hlHC).2.1, (hlT ▸ hlHC).2.2, hlT ▸ hl⟩
  have hchBound : Fits w (x.regs (if isLeft then balL else balR) + 3) := by
    cases hchRep; exact hfit0.of_le (by omega)
  apply WP.exists_execWithin; dsimp only [balanceHeavyCode]
  apply WP.seq; wram_call (loadMapNode_execWithin (x.regs 0) (if isLeft then balL else balR)
    balCK balCV balCL balCR x (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide) (by decide) hone hchBound hchRep)
    framed with v₁ m₁ ⟨rfl, hck, hcv, hcl, hcr, hfr₁⟩
  apply WP.seq; wram_call (MapTreeRep.height_execWithin (hp := x.regs 0)
    (Rk := ValRep BRep (x.regs 0) x.mem k) (Rv := ValRep BRep (x.regs 0) x.mem v)
    balHL balCL balCur balZero _ (by decide) ?_ ?_ ⟨cl, ?_, rfl, rfl⟩)
    framed [hzero, hfit0, hfr₁] with v₂ m₂ ⟨hhL, rfl, hfr₂⟩
  apply WP.seq; wram_call (MapTreeRep.height_execWithin (hp := x.regs 0)
    (Rk := ValRep BRep (x.regs 0) x.mem k) (Rv := ValRep BRep (x.regs 0) x.mem v)
    balHR balCR balCur balZero _ (by decide) ?_ ?_ ⟨cr, ?_, rfl, rfl⟩)
    framed [hzero, hfit0, hfr₂, hfr₁] with v₃ m₃ ⟨hhR, rfl, hfr₃⟩
  wram_exec * [hhL, hhR, hfr₃, hfr₂, hfr₁]
  · have hlt : if isLeft then cl.cachedHeight < cr.cachedHeight
        else cr.cachedHeight < cl.cachedHeight := by
      revert hc; cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        wram_simp [hhL, hhR, hfr₃, hfr₂] <;> exact id
    wram_call (balanceDouble_execWithin (chh := chh) (cl := cl) (cr := cr) isLeft ..)
      framed [hpos, hzero, hone, hfitHp, hfr₃, hfr₂, hfr₁] with v₄ m₄ ⟨hsp, hext, hrep⟩
    exact ⟨hsp, hext, hrep⟩
  · have hnotlt : if isLeft then ¬cl.cachedHeight < cr.cachedHeight
        else ¬cr.cachedHeight < cl.cachedHeight := by
      revert hc; cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        wram_simp [hhL, hhR, hfr₃, hfr₂] <;> exact id
    wram_call (balanceSingle_execWithin (chh := chh) (cl := cl) (cr := cr) isLeft ..)
      framed [hpos, hzero, hone, hfitHp, hfr₃, hfr₂, hfr₁] with v₄ m₄ ⟨hsp, hext, hrep⟩
    exact ⟨hsp, hext, hrep⟩

/-- Execute `balanceCode` within `168` instructions, allocating at most `18` arena words and
returning a `MapAVL.Rep` for `AVLTree.balance (k₀, v₀) l rT`. -/
theorem balanceCode_execWithin {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {k₀ : k.denote S} {v₀ : v.denote S}
    {l rT : MapAVL (k.denote S) (v.denote S)} (x : Data 24)
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 2 = 0) (hone : x.regs 3 = 1)
    (hfitHp : Fits w (x.regs 0 + 18)) (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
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
  have hlHC := hl.heightConsistent; have hrHC := hr.heightConsistent
  have hlN := MapAVL.height_le_numNodes hlHC; have hrN := MapAVL.height_le_numNodes hrHC
  have hfit0 : Fits w (x.regs 0) := hfitHp.of_le (by omega)
  apply WP.exists_execWithin; dsimp only [balanceCode]
  apply WP.seq; wram_call (MapTreeRep.height_execWithin (Rk := ValRep BRep (x.regs 0) x.mem k)
    (Rv := ValRep BRep (x.regs 0) x.mem v) balHL balL balCur balZero x (by decide) hzero hfit0
    ⟨l, hl, rfl, rfl⟩) framed with v₁ m₁ ⟨hhL, rfl, -⟩
  apply WP.seq; wram_call (MapTreeRep.height_execWithin (Rk := ValRep BRep (x.regs 0) x.mem k)
    (Rv := ValRep BRep (x.regs 0) x.mem v) balHR balR balCur balZero _ (by decide) ?_ ?_
    ⟨rT, ?_, rfl, rfl⟩) framed [hzero] with v₂ m₂ ⟨hhR, rfl, -⟩
  · wram_exec * [hhL, hhR, hone]
    · wram_call (balanceHeavy_execWithin true ..) framed [hpos, hzero, hone]
        with v₃ m₃ ⟨hsp, hext, hrep⟩
      exact ⟨hsp, hext, hrep⟩
    · wram_call (balanceHeavy_execWithin false ..) framed [hpos, hzero, hone]
        with v₃ m₃ ⟨hsp, hext, hrep⟩
      · exact ⟨hsp, hext, hrep⟩
      · exact ⟨by omega, by omega⟩
    · wram_call (mkNodeCode_execWithin (BRep := BRep) (k₀ := k₀) (v₀ := v₀) (l := l) (rT := rT)
        balDst balK balV balL balR _ (by decide) ..) framed [hpos, hzero, hone] with v₃ m₃
        ⟨hy0, hext, hrep, -⟩
      have hbal : AVLTree.balance (k₀, v₀) l rT = AVLTree.mkNode (k₀, v₀) l rT := by
        simp only [hhL, hhR] at *
        have h1 : ¬rT.cachedHeight + 1 < l.cachedHeight := by omega
        have h2 : ¬l.cachedHeight + 1 < rT.cachedHeight := by omega
        simp [AVLTree.balance, h1, h2]
      exact ⟨by omega, hy0.symm ▸ hext, hy0 ▸ hbal ▸ hrep⟩

end Balance

end Cslib.Computability.CostedIR
