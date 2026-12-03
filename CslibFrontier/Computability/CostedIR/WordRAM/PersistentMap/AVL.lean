/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.Repr
import CslibFrontier.Foundations.Data.Nat.Fib

/-!
# Persistent AVL map model, arena invariants, and comparator realizations for `CostedIR`

Defines the pure key-value AVL tree model `MapAVL`, its strict-order and height-balanced
invariants (`Ordered`, `HeightConsistent`, `Balanced`, `Valid`), its logarithmic height bound, its
6-word arena layout `MapAVL.Rep` (which projects to `MapTreeRep` in
`CslibFrontier/Computability/CostedIR/WordRAM/Repr.lean`), and the compiled comparator contract
`OrdRealization`. Follow-up balanced path-copying `mSet` and `Expr` compilation are tracked under
#2205.

## Main definitions

- `MapAVL`, `MapAVL.toList`, `MapAVL.height`, `MapAVL.size`: pure height-cached key-value trees.
- `MapAVL.HeightConsistent`, `MapAVL.Balanced`, `MapAVL.Ordered`, `MapAVL.Valid`: BST ordering
  with respect to `ltE`, cached height consistency, `±1` height balance, and combined validity.
- `MapAVL.get`: pure BST lookup on `MapAVL` using `(eqE, ltE)`.
- `MapAVL.Rep`: 6-word tree representation `[keyW, valW, lPtr, rPtr, height, size]` in the bump
  arena.
- `OrdRealization`: certified Word-RAM comparator contract for `(eqE, ltE)`.

## Main results

- `MapAVL.height_le_two_mul_bitLength`: logarithmic AVL height bound
  `t.height ≤ 2 * RAM.bitLength cap` for `t.size ≤ cap`.
- `MapAVL.Ordered.mapWellFormed`, `MapAVL.Ordered.get_eq_mapLookup`: `MapWellFormed` and lookup
  agreement with `mapLookup` under `LawfulMapOrd`.
- `MapAVL.Rep.to_valRep`: lifting `MapAVL.Rep` and `Ordered` to `ValRep (.map cap k v)`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM

/-! ## 1. Pure Key-Value AVL Trees (`MapAVL`) and Height Bounds -/

/-- Height-cached key-value binary tree matching `MapTreeRep`'s 6-word layout. -/
inductive MapAVL (α β : Type) where
  /-- Empty tree of height `0`. -/
  | nil : MapAVL α β
  /-- Internal node caching subtree height `height`. -/
  | node (key : α) (val : β) (height : ℕ) (left right : MapAVL α β) : MapAVL α β

namespace MapAVL

section Structure

variable {α β : Type}

/-- Exact in-order traversal of `t` matching `MapTreeRep`. -/
@[expose] def toList : MapAVL α β → List (α × β)
  | .nil => []
  | .node k v _ l r => l.toList ++ (k, v) :: r.toList

/-- Cached subtree height (`0` for `.nil`). -/
@[expose] def height : MapAVL α β → ℕ
  | .nil => 0
  | .node _ _ h _ _ => h

/-- Number of internal nodes in `t`. -/
@[expose] def size : MapAVL α β → ℕ
  | .nil => 0
  | .node _ _ _ l r => l.size + 1 + r.size

@[simp] theorem toList_nil : (nil : MapAVL α β).toList = [] := rfl
@[simp] theorem toList_node (k : α) (v : β) (h : ℕ) (l r : MapAVL α β) :
    (node k v h l r).toList = l.toList ++ (k, v) :: r.toList := rfl
@[simp] theorem height_nil : (nil : MapAVL α β).height = 0 := rfl
@[simp] theorem height_node (k : α) (v : β) (h : ℕ) (l r : MapAVL α β) :
    (node k v h l r).height = h := rfl
@[simp] theorem size_nil : (nil : MapAVL α β).size = 0 := rfl
@[simp] theorem size_node (k : α) (v : β) (h : ℕ) (l r : MapAVL α β) :
    (node k v h l r).size = l.size + 1 + r.size := rfl

private theorem size_eq_length_toList (t : MapAVL α β) : t.size = t.toList.length := by
  induction t with
  | nil => rfl
  | node _ _ _ l r ihl ihr =>
    simp only [size_node, toList_node, List.length_append, List.length_cons, ihl, ihr]
    omega

/-- Every node caches `max left.height right.height + 1`. -/
@[expose] def HeightConsistent : MapAVL α β → Prop
  | .nil => True
  | .node _ _ h l r =>
      h = max l.height r.height + 1 ∧ HeightConsistent l ∧ HeightConsistent r

/-- Every node's sibling heights differ by at most `1`. -/
@[expose] def Balanced : MapAVL α β → Prop
  | .nil => True
  | .node _ _ _ l r =>
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 ∧ Balanced l ∧ Balanced r

private theorem fib_height_le_size_add_one {t : MapAVL α β}
    (hc : HeightConsistent t) (hb : Balanced t) :
    Nat.fib (t.height + 2) ≤ t.size + 1 := by
  induction t with
  | nil => simp
  | node _ _ h l r ihl ihr =>
    obtain ⟨rfl, hcl, hcr⟩ := hc
    obtain ⟨hlr, hrl, hbl, hbr⟩ := hb
    have := (Nat.fib_max_add_three_le hlr hrl).trans (Nat.add_le_add (ihl hcl hbl) (ihr hcr hbr))
    rw [size_node, height_node,
      show max l.height r.height + 1 + 2 = max l.height r.height + 3 by omega]
    omega

private theorem height_le_two_mul_log {t : MapAVL α β}
    (hc : HeightConsistent t) (hb : Balanced t) :
    t.height ≤ 2 * Nat.log 2 (t.size + 1) :=
  Nat.le_two_mul_log_of_fib_le (fib_height_le_size_add_one hc hb)

/-- Capacity-indexed height bound: `t.size ≤ cap` implies `t.height ≤ 2 * RAM.bitLength cap`. -/
theorem height_le_two_mul_bitLength {t : MapAVL α β}
    (hc : HeightConsistent t) (hb : Balanced t) {cap : ℕ} (hcap : t.size ≤ cap) :
    t.height ≤ 2 * RAM.bitLength cap := by
  have hlog : Nat.log 2 (t.size + 1) ≤ RAM.bitLength cap := by
    have h1 : t.size + 1 ≤ 2 ^ RAM.bitLength cap :=
      (Nat.add_le_add_right hcap 1).trans (RAM.lt_two_pow_bitLength cap)
    exact (Nat.log_mono_right h1).trans_eq (Nat.log_pow (by decide : 1 < 2) _)
  exact (height_le_two_mul_log hc hb).trans (Nat.mul_le_mul_left 2 hlog)

end Structure

/-! ## 2. Strict-Ordered Trees and Lookups -/

section Ordered

variable {B : Type} {S : SortInterp B} {O : OpSig B} {k v : Ty B}
  {OI : OpsInterp S O} {eqE ltE : Expr O [k, k] .bool}

/-- Strict BST ordering of `t` with respect to `ltE`. -/
@[expose] def Ordered (OI : OpsInterp S O) (ltE : Expr O [k, k] .bool) :
    MapAVL (k.denote S) (v.denote S) → Prop
  | .nil => True
  | .node k₀ _ _ l r =>
      Ordered OI ltE l ∧ Ordered OI ltE r ∧
      (∀ p ∈ l.toList, ltE.eval OI (.cons p.1 (.cons k₀ .nil)) = true) ∧
      (∀ p ∈ r.toList, ltE.eval OI (.cons k₀ (.cons p.1 .nil)) = true)

/-- Combined BST-ordering, cached-height, and AVL-balance validity invariant. -/
@[expose] def Valid (OI : OpsInterp S O) (ltE : Expr O [k, k] .bool)
    (t : MapAVL (k.denote S) (v.denote S)) : Prop :=
  Ordered OI ltE t ∧ t.HeightConsistent ∧ t.Balanced

private theorem lt_not_eq (hord : LawfulMapOrd OI eqE ltE) {x y : k.denote S}
    (hlt : ltE.eval OI (.cons x (.cons y .nil)) = true) :
    eqE.eval OI (.cons x (.cons y .nil)) = false := by
  by_contra h
  have heq : eqE.eval OI (.cons x (.cons y .nil)) = true := Bool.eq_true_of_not_eq_false h
  have hirr := hord.lt_irrefl y
  rw [← hord.lt_congr_left x y y heq] at hirr
  exact Bool.false_ne_true (hirr.symm.trans hlt)

private theorem Ordered.pairwise_lt (hord : LawfulMapOrd OI eqE ltE) :
    ∀ {t : MapAVL (k.denote S) (v.denote S)}, Ordered OI ltE t →
      t.toList.Pairwise fun a b => ltE.eval OI (.cons a.1 (.cons b.1 .nil)) = true
  | .nil, _ => .nil
  | .node _ _ _ l r, ⟨hol, hor, hl, hr⟩ => by
    rw [toList_node, List.pairwise_append]
    refine ⟨Ordered.pairwise_lt hord hol, List.pairwise_cons.2 ⟨hr, Ordered.pairwise_lt hord hor⟩,
      fun a ha b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hl a ha
    · exact hord.lt_trans _ _ _ (hl a ha) (hr b hb)

private theorem Ordered.pairwise_eq_false (hord : LawfulMapOrd OI eqE ltE)
    {t : MapAVL (k.denote S) (v.denote S)} (ht : Ordered OI ltE t) :
    t.toList.Pairwise fun a b => eqE.eval OI (.cons a.1 (.cons b.1 .nil)) = false :=
  (ht.pairwise_lt hord).imp (lt_not_eq hord)

private theorem Ordered.pairwise_ne (hord : LawfulMapOrd OI eqE ltE)
    {t : MapAVL (k.denote S) (v.denote S)} (ht : Ordered OI ltE t) :
    t.toList.Pairwise fun a b => a.1 ≠ b.1 :=
  (ht.pairwise_eq_false hord).imp fun {a _} h heq => by
    have := hord.eq_refl a.1; rw [← heq] at h; exact Bool.false_ne_true (h.symm.trans this)

/-- Every `Ordered` tree within capacity satisfies `MapWellFormed` under `LawfulMapOrd`. -/
theorem Ordered.mapWellFormed (hord : LawfulMapOrd OI eqE ltE) {cap : ℕ}
    {t : MapAVL (k.denote S) (v.denote S)} (ht : Ordered OI ltE t) (hcap : t.size ≤ cap) :
    MapWellFormed OI cap eqE t.toList :=
  ⟨t.size_eq_length_toList ▸ hcap, ht.pairwise_eq_false hord⟩

/-- Pure BST lookup on `MapAVL` using `(eqE, ltE)`. -/
@[expose] def get (OI : OpsInterp S O) (eqE ltE : Expr O [k, k] .bool) (key : k.denote S) :
    MapAVL (k.denote S) (v.denote S) → Option (v.denote S)
  | .nil => none
  | .node k₀ v₀ _ l r =>
    if eqE.eval OI (.cons k₀ (.cons key .nil)) then some v₀
    else if ltE.eval OI (.cons key (.cons k₀ .nil)) then get OI eqE ltE key l
    else get OI eqE ltE key r

private theorem mapLookup_append (l₁ l₂ : List (k.denote S × v.denote S)) (key : k.denote S) :
    mapLookup OI eqE (l₁ ++ l₂) key =
      (mapLookup OI eqE l₁ key).or (mapLookup OI eqE l₂ key) := by
  simp only [mapLookup, List.find?_append]
  cases l₁.find? _ <;> rfl

private theorem mapLookup_eq_none_of_lt (hord : LawfulMapOrd OI eqE ltE)
    {l : List (k.denote S × v.denote S)} {key : k.denote S}
    (hlt : ∀ p ∈ l, ltE.eval OI (.cons p.1 (.cons key .nil)) = true) :
    mapLookup OI eqE l key = none :=
  Option.not_isSome_iff_eq_none.1 fun h => by
    obtain ⟨p, hp, heq⟩ := (isSome_mapLookup OI eqE l key).1 h
    exact Bool.false_ne_true ((lt_not_eq hord (hlt p hp)).symm.trans heq)

private theorem mapLookup_eq_none_of_gt (hord : LawfulMapOrd OI eqE ltE)
    {l : List (k.denote S × v.denote S)} {key : k.denote S}
    (hgt : ∀ p ∈ l, ltE.eval OI (.cons key (.cons p.1 .nil)) = true) :
    mapLookup OI eqE l key = none :=
  Option.not_isSome_iff_eq_none.1 fun h => by
    obtain ⟨p, hp, heq⟩ := (isSome_mapLookup OI eqE l key).1 h
    exact Bool.false_ne_true
      ((lt_not_eq hord (hgt p hp)).symm.trans ((hord.eq_symm _ _).trans heq))

/-- On an `Ordered` tree under `LawfulMapOrd`, `MapAVL.get` equals `mapLookup` on its in-order
list. -/
theorem Ordered.get_eq_mapLookup (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S) :
    ∀ {t : MapAVL (k.denote S) (v.denote S)}, Ordered OI ltE t →
      t.get OI eqE ltE key = mapLookup OI eqE t.toList key
  | .nil, _ => rfl
  | .node k₀ v₀ _ l r, ⟨hol, hor, hl, hr⟩ => by
    rw [get, toList_node, mapLookup_append, mapLookup_cons]
    by_cases heq : eqE.eval OI (.cons k₀ (.cons key .nil)) = true
    · have hl0 := mapLookup_eq_none_of_lt hord fun p hp => by
        have h' := hl p hp; rwa [hord.lt_congr_right p.1 k₀ key heq] at h'
      simp [heq, hl0]
    · have heqf : eqE.eval OI (.cons k₀ (.cons key .nil)) = false :=
        Bool.eq_false_iff.2 heq
      by_cases hlt : ltE.eval OI (.cons key (.cons k₀ .nil)) = true
      · have hr0 := mapLookup_eq_none_of_gt hord fun p hp => hord.lt_trans _ _ _ hlt (hr p hp)
        simp [heqf, hlt, hr0, Ordered.get_eq_mapLookup hord key hol]
      · have hgt : ltE.eval OI (.cons k₀ (.cons key .nil)) = true := by
          rcases hord.trichotomy key k₀ with h | h | h
          · exact absurd h hlt
          · exact absurd ((hord.eq_symm _ _).trans h) heq
          · exact h
        have hl0 := mapLookup_eq_none_of_lt hord fun p hp => hord.lt_trans _ _ _ (hl p hp) hgt
        simp [heqf, hlt, hl0, Ordered.get_eq_mapLookup hord key hor]

end Ordered

/-! ## 3. Arena Layouts (`MapAVL.Rep`) -/

section ArenaRep

/-- Exact 6-word arena tree representation of `t : MapAVL α β` below frontier `hp` in `mem`. -/
inductive Rep {α β : Type} (w hp : ℕ) (mem : ℕ → ℕ)
    (Rk : α → ℕ → Prop) (Rv : β → ℕ → Prop) : MapAVL α β → ℕ → Prop where
  /-- Empty tree represented by `0`. -/
  | nil : Rep w hp mem Rk Rv .nil 0
  /-- Internal 6-word cell `[keyW, valW, lPtr, rPtr, height, size]`. -/
  | node {k : α} {v : β} {h : ℕ} {l r : MapAVL α β} {ptr kW vW lPtr rPtr : ℕ}
      (hpos : 1 ≤ ptr) (hbound : ptr + 6 ≤ hp) (hfitPtr : Fits w ptr)
      (hfitH : Fits w h) (hfitSz : Fits w (l.size + 1 + r.size))
      (hh : h = max l.height r.height + 1)
      (hcell : (Block.mk ptr 6).Realizes mem ![kW, vW, lPtr, rPtr, h, l.size + 1 + r.size])
      (hk : Rk k kW) (hv : Rv v vW)
      (hl : Rep w hp mem Rk Rv l lPtr) (hr : Rep w hp mem Rk Rv r rPtr) :
      Rep w hp mem Rk Rv (.node k v h l r) ptr

/-- `MapAVL.Rep` is preserved across append-only prefix frames. -/
theorem Rep.frame {α β : Type} {w hp hp' : ℕ} {mem mem' : ℕ → ℕ}
    {Rk Rk' : α → ℕ → Prop} {Rv Rv' : β → ℕ → Prop}
    (hext : PrefixFrame hp hp hp' mem mem')
    (hRk : ∀ k p, Rk k p → Rk' k p) (hRv : ∀ v p, Rv v p → Rv' v p)
    {t : MapAVL α β} {ptr : ℕ} (hm : Rep w hp mem Rk Rv t ptr) :
    Rep w hp' mem' Rk' Rv' t ptr := by
  induction hm with
  | nil => exact .nil
  | node hpos hbound hfitPtr hfitH hfitSz hh hcell hk hv _ _ ihl ihr =>
    exact .node hpos (hbound.trans hext.le) hfitPtr hfitH hfitSz hh
      (hext.realizes_block hbound hcell) (hRk _ _ hk) (hRv _ _ hv) ihl ihr

private theorem Rep.to_mapTreeRep {α β : Type} {w hp : ℕ} {mem : ℕ → ℕ}
    {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop} {t : MapAVL α β} {ptr : ℕ}
    (hm : Rep w hp mem Rk Rv t ptr) :
    MapTreeRep w hp mem Rk Rv t.toList t.height ptr := by
  induction hm with
  | nil => exact .nil
  | node hpos hbound hfitPtr hfitH hfitSz hh hcell hk hv _ _ ihl ihr =>
    rw [toList_node, height_node, hh]
    rw [size_eq_length_toList, size_eq_length_toList] at hfitSz hcell
    exact .node hpos hbound hfitPtr (hh ▸ hfitH) hfitSz (hh ▸ hcell) hk hv ihl ihr

/-- Every represented `Ordered` tree within capacity (`t.size ≤ cap`) satisfies
`ValRep (.map cap k v)`. -/
theorem Rep.to_valRep {B : Type} {S : SortInterp B} {O : OpSig B} {w hp cap : ℕ}
    {mem : ℕ → ℕ} {BRep : BaseRepr S w} {OI : OpsInterp S O} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (hord : LawfulMapOrd OI eqE ltE)
    {t : MapAVL (k.denote S) (v.denote S)} {ptr : ℕ}
    (ht : Ordered OI ltE t) (hcap : t.size ≤ cap)
    (hm : Rep w hp mem (ValRep BRep hp mem k) (ValRep BRep hp mem v) t ptr) :
    ValRep BRep hp mem (.map cap k v) t.toList ptr :=
  ⟨t.size_eq_length_toList ▸ hcap, ht.pairwise_ne hord, t.height, hm.to_mapTreeRep⟩

end ArenaRep

end MapAVL

/-! ## 4. Compiled Comparator Contract (`OrdRealization`) -/

/-- Certified Word-RAM realization of a map key comparator `(eqE, ltE : Expr O [k, k] .bool)`
under `OI : OpsInterp S O` and `BRep : BaseRepr S w`.

**Register framing convention:** `eq_exec` and `lt_exec` omit an explicit caller-register frame
clause because `eqCode` and `ltCode` own their private register bank `Fin r`; callers embed a
realization at an offset `Fin.natAdd base` into a larger machine register file and obtain
preservation of every register outside the bank via `Cslib.WordRAM.Code.preserves_rename_of_offset`
or `Cslib.WordRAM.Code.preserves_rename_of_forall_ne`. -/
structure OrdRealization {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) {w : ℕ} (BRep : BaseRepr S w) {k : Ty B}
    (eqE ltE : Expr O [k, k] .bool) (r : ℕ) where
  /-- Register holding the first key operand. -/
  lhsReg : Fin r
  /-- Register holding the second key operand. -/
  rhsReg : Fin r
  /-- Register receiving the Boolean result (`1` for `true`, `0` for `false`). -/
  resReg : Fin r
  /-- Register holding the append-only arena frontier `hp`. -/
  hpReg : Fin r
  /-- Register holding constant `1`. -/
  oneReg : Fin r
  /-- The four input registers `(hpReg, oneReg, lhsReg, rhsReg)` are pairwise distinct. -/
  inputs_nodup : (List.ofFn ![hpReg, oneReg, lhsReg, rhsReg]).Nodup
  /-- Instruction bound for `eqCode`. -/
  eqTime : ℕ
  /-- Instruction bound for `ltCode`. -/
  ltTime : ℕ
  /-- Arena word allocation bound for `eqCode`. -/
  eqSpace : ℕ
  /-- Arena word allocation bound for `ltCode`. -/
  ltSpace : ℕ
  /-- Compiled equality routine. -/
  eqCode : Code .standard r
  /-- Compiled strict-order routine. -/
  ltCode : Code .standard r
  /-- `eqCode` is deterministic (`rand`-free). -/
  eq_isRandFree : eqCode.IsRandFree
  /-- `ltCode` is deterministic (`rand`-free). -/
  lt_isRandFree : ltCode.IsRandFree
  /-- `eqCode` does not inspect the physical word width `w`. -/
  eq_not_readsWidth : ¬eqCode.ReadsWidth
  /-- `ltCode` does not inspect the physical word width `w`. -/
  lt_not_readsWidth : ¬ltCode.ReadsWidth
  /-- Execution certificate for `eqCode`. -/
  eq_exec : ∀ (x : Data r) (a b : k.denote S) (W : ℕ),
    1 ≤ x.regs hpReg →
    x.regs oneReg = 1 →
    k.Fits S W a →
    k.Fits S W b →
    W + eqE.cost ≤ w →
    ValRep BRep (x.regs hpReg) x.mem k a (x.regs lhsReg) →
    ValRep BRep (x.regs hpReg) x.mem k b (x.regs rhsReg) →
    Fits w (x.regs hpReg + eqSpace) →
    ∃ y, ExecWithin w eqCode x y eqTime ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + eqSpace ∧
      y.regs resReg = (if eqE.eval OI (.cons a (.cons b .nil)) then 1 else 0)
  /-- Execution certificate for `ltCode`. -/
  lt_exec : ∀ (x : Data r) (a b : k.denote S) (W : ℕ),
    1 ≤ x.regs hpReg →
    x.regs oneReg = 1 →
    k.Fits S W a →
    k.Fits S W b →
    W + ltE.cost ≤ w →
    ValRep BRep (x.regs hpReg) x.mem k a (x.regs lhsReg) →
    ValRep BRep (x.regs hpReg) x.mem k b (x.regs rhsReg) →
    Fits w (x.regs hpReg + ltSpace) →
    ∃ y, ExecWithin w ltCode x y ltTime ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + ltSpace ∧
      y.regs resReg = (if ltE.eval OI (.cons a (.cons b .nil)) then 1 else 0)

end Cslib.Computability.CostedIR
