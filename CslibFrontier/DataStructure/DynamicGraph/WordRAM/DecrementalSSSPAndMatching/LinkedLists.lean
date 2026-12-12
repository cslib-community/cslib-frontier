/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame

/-!
# Index-Encoded Singly- and Doubly-Linked Lists for Word-RAM Dynamic Graphs

This module provides pure-Lean pointer invariants for static-array linked lists over `Fin cap`
(where `0` denotes nil and `e.val + 1` encodes node `e : Fin cap`), shared between the
Even–Shiloach decremental SSSP and Neiman–Solomon dynamic matching Word-RAM implementations.

## Main definitions

* `Cslib.DataStructure.DynamicGraph.IndList`: acyclic singly-linked list invariant over
  `next : Fin cap → ℕ`.
* `Cslib.DataStructure.DynamicGraph.walkList`: fuel-bounded traversal recovering the list
  represented by `IndList`.
* `Cslib.DataStructure.DynamicGraph.DLLInv`: family of doubly-linked lists indexed by `Fin n`
  over a node pool `Fin cap`.

## Main results

* `Cslib.DataStructure.DynamicGraph.IndList.walkList_mCap`, `IndList.prepend`,
  traversal, head insertion, and arbitrary node removal for singly-linked
  lists.
* `Cslib.DataStructure.DynamicGraph.DLLInv.push`, `DLLInv.pop`: head insertion and arbitrary node
  removal preserving doubly-linked list invariants.

## Implementation notes

* All list pointers use the `0`-nil, `idx + 1`-present convention so zero-initialized Word-RAM
  arenas represent empty lists without explicit sentinel initialization.
* `IndList` and `DLLInv` are `Prop`-valued invariants parameterized over abstract arrays
  `head : Fin n → ℕ` and `prev next : Fin cap → ℕ`, decoupled from any specific register count
  via `memSlice_eq` and `DLLInv.of_mem_eq`.
-/

public section

namespace Cslib.DataStructure.DynamicGraph

open Cslib.WordRAM

/-! ### Block Framing and Memory Slice Helpers -/

/-- Transitivity of `Modifies` on a single `Block` footprint. -/
theorem esModifies_trans {base space : ℕ} {m₁ m₂ m₃ : ℕ → ℕ}
    (h₁ : Modifies (Block.mk base space).footprint m₁ m₂)
    (h₂ : Modifies (Block.mk base space).footprint m₂ m₃) :
    Modifies (Block.mk base space).footprint m₁ m₃ := by
  simpa only [Finset.union_self] using h₁.trans h₂

/-- Two `Data` states agreeing on `[off, off + k)` induce equal `Fin k → ℕ` memory slices. -/
theorem memSlice_eq {r k off : ℕ} {x y : Data r}
    (h : ∀ a, off ≤ a → a < off + k → y.mem a = x.mem a) :
    (fun i : Fin k => y.mem (off + i.val)) = (fun i : Fin k => x.mem (off + i.val)) :=
  funext fun i => h (off + i.val) (by omega) (by
    have := i.isLt
    omega)

/-! ### Singly-Linked Lists (`IndList`) -/

/-- Acyclic singly-linked list of handles in `Fin cap` encoded by `next` (`0` = nil,
`e.val + 1` = handle `e`). -/
inductive IndList {cap : ℕ} (next : Fin cap → ℕ) : ℕ → List (Fin cap) → Prop where
  | nil : IndList next 0 []
  | cons {e : Fin cap} {L : List (Fin cap)} :
      e ∉ L → IndList next (next e) L → IndList next (e.val + 1) (e :: L)

/-- Fuel-bounded traversal of a `0`-terminated `next` array over `Fin cap`. -/
@[expose] def walkList {cap : ℕ} (next : Fin cap → ℕ) : ℕ → ℕ → List (Fin cap)
  | 0, _ => []
  | fuel + 1, cur =>
      if h : 0 < cur ∧ cur - 1 < cap then
        let e : Fin cap := ⟨cur - 1, h.right⟩
        e :: walkList next fuel (next e)
      else []

section IndListLemmas

variable {cap : ℕ} {next next' : Fin cap → ℕ} {h : ℕ} {L : List (Fin cap)}

theorem IndList.nodup (hl : IndList next h L) : L.Nodup := by
  induction hl with
  | nil => exact List.nodup_nil
  | cons hne _ ih => exact List.nodup_cons.mpr ⟨hne, ih⟩

theorem IndList.length_le (hl : IndList next h L) : L.length ≤ cap := by
  have hcard : L.toFinset.card ≤ Fintype.card (Fin cap) := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hl.nodup, Fintype.card_fin] at hcard
  exact hcard

private theorem IndList.walkList_eq (hl : IndList next h L) :
    ∀ fuel, L.length ≤ fuel → walkList next fuel h = L := by
  induction hl with
  | nil =>
    intro fuel _
    cases fuel <;> simp [walkList]
  | @cons e L' _ _ ih =>
    intro fuel hlen
    cases fuel with
    | zero => simp at hlen
    | succ fuel' =>
      simp only [walkList]
      have hcond : 0 < e.val + 1 ∧ e.val + 1 - 1 < cap := ⟨by omega, by simp⟩
      rw [dite_eq_left hcond]
      have he : (⟨e.val + 1 - 1, hcond.right⟩ : Fin cap) = e :=
        Fin.ext (Nat.add_sub_cancel e.val 1)
      have hlen' : L'.length ≤ fuel' := by
        simp only [List.length_cons] at hlen
        omega
      rw [he, ih fuel' hlen']

theorem IndList.walkList_mCap (hl : IndList next h L) : walkList next cap h = L :=
  hl.walkList_eq cap hl.length_le

theorem IndList.congr_next (hl : IndList next h L)
    (heq : ∀ e ∈ L, next' e = next e) : IndList next' h L := by
  induction hl with
  | nil => exact .nil
  | @cons e L' hne _ ih =>
    refine .cons hne ?_
    rw [heq e (List.mem_cons_self ..)]
    exact ih fun e' he' => heq e' (List.mem_cons_of_mem e he')

theorem IndList.prepend (hl : IndList next h L) {e : Fin cap} (hne : e ∉ L) :
    IndList (Function.update next e h) (e.val + 1) (e :: L) := by
  refine .cons hne ?_
  rw [Function.update_self]
  exact hl.congr_next fun e' he' =>
    Function.update_of_ne (fun h' : e' = e => hne (h' ▸ he')) h next

theorem IndList.cons_inv {e : Fin cap} {rest : List (Fin cap)}
    (hl : IndList next h (e :: rest)) :
    h = e.val + 1 ∧ e ∉ rest ∧ IndList next (next e) rest := by
  generalize hh : h = h' at hl
  cases hl with
  | cons hne hr => exact ⟨rfl, hne, hr⟩

theorem IndList.cons_of_head_eq_succ {e : Fin cap}
    (hl : IndList next h L) (heq : h = e.val + 1) :
    ∃ rest, L = e :: rest ∧ IndList next (next e) rest := by
  rw [heq] at hl
  generalize hev : e.val + 1 = ev at hl
  cases hl with
  | nil => omega
  | @cons e2 r _ hr =>
    have he2 : e2 = e := Fin.ext (by omega)
    subst he2
    exact ⟨r, rfl, hr⟩

private theorem IndList.mem_of_next_eq (hl : IndList next h L) {x y : Fin cap}
    (hx : x ∈ L) (hn : next x = y.val + 1) : y ∈ L := by
  induction hl with
  | nil => cases hx
  | @cons a rest _ hrest ih =>
    rcases List.mem_cons.mp hx with rfl | hxr
    · rw [hn] at hrest
      generalize hv : y.val + 1 = v at hrest
      cases hrest with
      | nil => omega
      | @cons b _ _ _ =>
        have hb : b = y := Fin.ext (by omega)
        subst hb
        simp
    · exact List.mem_cons_of_mem a (ih hxr)

private theorem IndList.next_ne_self (hl : IndList next h L) {x : Fin cap} (hx : x ∈ L) :
    next x ≠ x.val + 1 := by
  induction hl with
  | nil => cases hx
  | @cons a rest ha hrest ih =>
    rcases List.mem_cons.mp hx with rfl | hxr
    · intro hn
      rw [hn] at hrest
      generalize hv : x.val + 1 = v at hrest
      cases hrest with
      | nil => omega
      | @cons b _ _ _ =>
        have hb : b = x := Fin.ext (by omega)
        subst hb
        exact ha (List.mem_cons_self ..)
    · exact ih hxr

private theorem IndList.erase_node {h₀ : Fin cap} (hl : IndList next h L) (hmem : h₀ ∈ L)
    (hnext : ∀ x ∈ L, x ≠ h₀ → next' x = if next x = h₀.val + 1 then next h₀ else next x) :
    IndList next' (if h = h₀.val + 1 then next h₀ else h) (L.erase h₀) := by
  induction hl with
  | nil => cases hmem
  | @cons hd rest hne hrest ih =>
    by_cases heq : hd = h₀
    · subst heq
      simp only [↓reduceIte, List.erase_cons_head]
      refine hrest.congr_next fun x hx => ?_
      have hxne : x ≠ hd := fun e => hne (e ▸ hx)
      have hnxt_ne : next x ≠ hd.val + 1 := fun hn => hne (hrest.mem_of_next_eq hx hn)
      rw [hnext x (List.mem_cons_of_mem hd hx) hxne]
      simp only [hnxt_ne, ↓reduceIte]
    · have hval_ne : hd.val + 1 ≠ h₀.val + 1 := fun e => heq (Fin.ext (by omega))
      have hmem_r : h₀ ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl heq
        · exact hr
      have hbeq : ¬(hd == h₀) = true := by simp [heq]
      simp only [hval_ne, ↓reduceIte, List.erase_cons_tail hbeq]
      refine .cons (fun hm => hne (List.mem_of_mem_erase hm)) ?_
      rw [hnext hd (List.mem_cons_self ..) heq]
      exact ih hmem_r fun x hx hxn => hnext x (List.mem_cons_of_mem hd hx) hxn

end IndListLemmas

/-! ### Doubly-Linked List Families (`DLLInv`) -/

/-- Doubly-linked list family indexed by `Fin n` over half-edge pool `Fin cap`, backed by
`IndList` plus local predecessor/successor invariants. -/
structure DLLInv (n cap : ℕ) (head : Fin n → ℕ) (prev next : Fin cap → ℕ)
    (owner : Fin cap → Option (Fin n)) (lists : Fin n → List (Fin cap)) : Prop where
  /-- Each vertex's `head`/`next` pointers form an acyclic singly-linked list `lists v`. -/
  ind : ∀ v, IndList next (head v) (lists v)
  /-- List membership coincides with ownership. -/
  mem_iff : ∀ v h, h ∈ lists v ↔ owner h = some v
  /-- A node has `prev h = 0` iff it is the head of its owner's list. -/
  prev_zero : ∀ v h, owner h = some v → (prev h = 0 ↔ head v = h.val + 1)
  /-- Nonzero `prev` pointers link to an in-bounds node owned by the same vertex with reciprocal
  `next` pointer. -/
  prev_succ : ∀ v h p, owner h = some v → prev h = p + 1 →
    ∃ hp : p < cap, owner ⟨p, hp⟩ = some v ∧ next ⟨p, hp⟩ = h.val + 1
  /-- Nonzero `next` pointers link to an in-bounds node owned by the same vertex with reciprocal
  `prev` pointer. -/
  next_succ : ∀ v h q, owner h = some v → next h = q + 1 →
    ∃ hq : q < cap, owner ⟨q, hq⟩ = some v ∧ prev ⟨q, hq⟩ = h.val + 1

section DLLInvLemmas

variable {n cap : ℕ} {head head' : Fin n → ℕ} {prev prev' next next' : Fin cap → ℕ}
  {owner : Fin cap → Option (Fin n)} {lists : Fin n → List (Fin cap)}

theorem DLLInv.of_mem_eq {r hOff pOff nOff : ℕ} {x y : Data r}
    (hh : ∀ a, hOff ≤ a → a < hOff + n → y.mem a = x.mem a)
    (hp : ∀ a, pOff ≤ a → a < pOff + cap → y.mem a = x.mem a)
    (hn : ∀ a, nOff ≤ a → a < nOff + cap → y.mem a = x.mem a)
    (hD : DLLInv n cap (fun v : Fin n => x.mem (hOff + v.val))
      (fun h : Fin cap => x.mem (pOff + h.val))
      (fun h : Fin cap => x.mem (nOff + h.val)) owner lists) :
    DLLInv n cap (fun v : Fin n => y.mem (hOff + v.val))
      (fun h : Fin cap => y.mem (pOff + h.val))
      (fun h : Fin cap => y.mem (nOff + h.val)) owner lists := by
  rw [memSlice_eq hh, memSlice_eq hp, memSlice_eq hn]
  exact hD

theorem DLLInv.head_bounds (hDll : DLLInv n cap head prev next owner lists) (v : Fin n) :
    head v ≤ cap := by
  have hi := hDll.ind v
  generalize hh : head v = hv at hi
  generalize hl : lists v = L at hi
  cases hi with
  | nil => omega
  | @cons h _ _ _ =>
    have := h.isLt
    omega

theorem DLLInv.head_mem (hDll : DLLInv n cap head prev next owner lists) {v : Fin n} {q : ℕ}
    (hq : head v = q + 1) : ∃ hlt : q < cap, owner ⟨q, hlt⟩ = some v := by
  have hi := hDll.ind v
  rw [hq] at hi
  generalize hv : q + 1 = x at hi
  generalize hl : lists v = L at hi
  cases hi with
  | nil => omega
  | @cons h _ _ _ =>
    have hq_eq : q = h.val := by omega
    subst hq_eq
    refine ⟨h.isLt, (hDll.mem_iff v h).mp ?_⟩
    rw [hl]
    exact List.mem_cons_self ..

theorem DLLInv.prev_next_bounds (hDll : DLLInv n cap head prev next owner lists)
    {v : Fin n} {h : Fin cap} (ho : owner h = some v) : prev h ≤ cap ∧ next h ≤ cap := by
  constructor
  · cases hp : prev h with
    | zero => omega
    | succ p =>
      obtain ⟨hlt, _, _⟩ := hDll.prev_succ v h p ho hp
      omega
  · cases hq : next h with
    | zero => omega
    | succ q =>
      obtain ⟨hlt, _, _⟩ := hDll.next_succ v h q ho hq
      omega

private theorem DLLInv.push_prev_succ {v₀ : Fin n} {h₀ : Fin cap}
    (hDll : DLLInv n cap head prev next owner lists) (hFresh : owner h₀ = none)
    (hnx : ∀ z, next' z = if z = h₀ then head v₀ else next z)
    (hpr : ∀ z, prev' z =
      if z = h₀ then 0 else if head v₀ = z.val + 1 then h₀.val + 1 else prev z)
    (v : Fin n) (h : Fin cap) (p : ℕ)
    (ho : Function.update owner h₀ (some v₀) h = some v) (hp : prev' h = p + 1) :
    ∃ hp : p < cap,
      Function.update owner h₀ (some v₀) ⟨p, hp⟩ = some v ∧ next' ⟨p, hp⟩ = h.val + 1 := by
  by_cases hh : h = h₀
  · subst hh
    rw [hpr h] at hp
    simp at hp
  · simp only [Function.update_of_ne hh] at ho
    rw [hpr h] at hp
    simp only [hh, ↓reduceIte] at hp
    by_cases hoh : head v₀ = h.val + 1
    · simp only [hoh, ↓reduceIte] at hp
      obtain ⟨_, hom⟩ := hDll.head_mem hoh
      have hv : v = v₀ := by
        have hfin : (⟨h.val, h.isLt⟩ : Fin cap) = h := rfl
        rw [hfin, ho, Option.some.injEq] at hom
        exact hom
      subst hv
      have hp_eq : p = h₀.val := by omega
      subst hp_eq
      refine ⟨h₀.isLt, by simp, ?_⟩
      rw [hnx h₀]
      simp [hoh]
    · simp only [hoh, ↓reduceIte] at hp
      obtain ⟨hlt, hop, hnp⟩ := hDll.prev_succ v h p ho hp
      have hpne : (⟨p, hlt⟩ : Fin cap) ≠ h₀ := fun e => by
        rw [e, hFresh] at hop
        cases hop
      refine ⟨hlt, by simp [Function.update_of_ne hpne, hop], ?_⟩
      rw [hnx]
      simp [hpne, hnp]

private theorem DLLInv.push_next_succ {v₀ : Fin n} {h₀ : Fin cap}
    (hDll : DLLInv n cap head prev next owner lists) (hFresh : owner h₀ = none)
    (hnx : ∀ z, next' z = if z = h₀ then head v₀ else next z)
    (hpr : ∀ z, prev' z =
      if z = h₀ then 0 else if head v₀ = z.val + 1 then h₀.val + 1 else prev z)
    (v : Fin n) (h : Fin cap) (q : ℕ)
    (ho : Function.update owner h₀ (some v₀) h = some v) (hq : next' h = q + 1) :
    ∃ hq : q < cap,
      Function.update owner h₀ (some v₀) ⟨q, hq⟩ = some v ∧ prev' ⟨q, hq⟩ = h.val + 1 := by
  by_cases hh : h = h₀
  · subst hh
    simp only [Function.update_self, Option.some.injEq] at ho
    subst ho
    rw [hnx h] at hq
    simp only [↓reduceIte] at hq
    obtain ⟨hlt, hoq⟩ := hDll.head_mem hq
    have hqne : (⟨q, hlt⟩ : Fin cap) ≠ h := fun e => by
      rw [e, hFresh] at hoq
      cases hoq
    refine ⟨hlt, by simp [Function.update_of_ne hqne, hoq], ?_⟩
    rw [hpr]
    simp [hqne, hq]
  · simp only [Function.update_of_ne hh] at ho
    rw [hnx h] at hq
    simp only [hh, ↓reduceIte] at hq
    obtain ⟨hlt, hoq, hpq⟩ := hDll.next_succ v h q ho hq
    have hqne : (⟨q, hlt⟩ : Fin cap) ≠ h₀ := fun e => by
      rw [e, hFresh] at hoq
      cases hoq
    have hnot_hd : head v₀ ≠ q + 1 := fun h1 => by
      obtain ⟨_, hom⟩ := hDll.head_mem h1
      have hv : v = v₀ := by
        rw [hoq, Option.some.injEq] at hom
        exact hom
      subst hv
      have := (hDll.prev_zero v ⟨q, hlt⟩ hoq).mpr h1
      omega
    refine ⟨hlt, by simp [Function.update_of_ne hqne, hoq], ?_⟩
    rw [hpr]
    simp [hqne, hnot_hd, hpq]

theorem DLLInv.push {v₀ : Fin n} {h₀ : Fin cap}
    (hDll : DLLInv n cap head prev next owner lists) (hFresh : owner h₀ = none)
    (hhd : ∀ v, head' v = if v = v₀ then h₀.val + 1 else head v)
    (hnx : ∀ z, next' z = if z = h₀ then head v₀ else next z)
    (hpr : ∀ z, prev' z =
      if z = h₀ then 0 else if head v₀ = z.val + 1 then h₀.val + 1 else prev z) :
    DLLInv n cap head' prev' next' (Function.update owner h₀ (some v₀))
      (Function.update lists v₀ (h₀ :: lists v₀)) := by
  have hnotmem : ∀ v, h₀ ∉ lists v := fun v hm => by
    rw [(hDll.mem_iff v h₀).mp hm] at hFresh
    cases hFresh
  refine ⟨?_, ?_, ?_, hDll.push_prev_succ hFresh hnx hpr, hDll.push_next_succ hFresh hnx hpr⟩
  -- Preserve `IndList` for `v₀` (prepended) and all other vertices.
  · intro v
    by_cases hv : v = v₀
    · subst hv
      simp only [Function.update_self, hhd, ↓reduceIte]
      refine .cons (hnotmem v) ?_
      rw [hnx h₀]
      simp only [↓reduceIte]
      exact (hDll.ind v).congr_next fun z hz => by
        rw [hnx z]
        have hzne : z ≠ h₀ := fun e => hnotmem v (e ▸ hz)
        simp only [hzne, ↓reduceIte]
    · simp only [Function.update_of_ne hv, hhd, hv, ↓reduceIte]
      exact (hDll.ind v).congr_next fun z hz => by
        rw [hnx z]
        have hzne : z ≠ h₀ := fun e => hnotmem v (e ▸ hz)
        simp only [hzne, ↓reduceIte]
  -- Preserve membership equivalence.
  · intro v h
    by_cases hh : h = h₀
    · subst hh
      simp only [Function.update_self, Option.some.injEq]
      by_cases hv : v = v₀
      · subst hv
        simp
      · simp [Function.update_of_ne hv, hnotmem v, Ne.symm hv]
    · simp only [Function.update_of_ne hh]
      by_cases hv : v = v₀
      · subst hv
        simp [Function.update_self, hh, hDll.mem_iff]
      · simp [Function.update_of_ne hv, hDll.mem_iff]
  -- Preserve head-iff-zero-prev characterization.
  · intro v h ho
    by_cases hh : h = h₀
    · subst hh
      simp only [Function.update_self, Option.some.injEq] at ho
      subst ho
      simp [hpr, hhd]
    · simp only [Function.update_of_ne hh] at ho
      rw [hpr h, hhd v]
      simp only [hh, ↓reduceIte]
      by_cases hv : v = v₀
      · subst hv
        simp only [↓reduceIte]
        by_cases hoh : head v = h.val + 1
        · simp only [hoh, ↓reduceIte]
          have := Fin.val_ne_of_ne hh
          omega
        · simp only [hoh, ↓reduceIte]
          have hp0 : prev h ≠ 0 := mt (hDll.prev_zero v h ho).mp hoh
          have := Fin.val_ne_of_ne hh
          omega
      · simp only [hv, ↓reduceIte]
        have hnot_oh : head v₀ ≠ h.val + 1 := fun h1 => by
          obtain ⟨_, hom⟩ := hDll.head_mem h1
          have heq : (⟨h.val, h.isLt⟩ : Fin cap) = h := rfl
          rw [heq, ho, Option.some.injEq] at hom
          exact hv hom
        simp only [hnot_oh, ↓reduceIte]
        exact hDll.prev_zero v h ho

private theorem DLLInv.pop_link_succ {v₀ : Fin n} {h₀ : Fin cap}
    (hMem : owner h₀ = some v₀) (f g f' g' : Fin cap → ℕ)
    (hf_s : ∀ v h p, owner h = some v → f h = p + 1 →
      ∃ hlt : p < cap, owner ⟨p, hlt⟩ = some v ∧ g ⟨p, hlt⟩ = h.val + 1)
    (hg_s : ∀ v h q, owner h = some v → g h = q + 1 →
      ∃ hlt : q < cap, owner ⟨q, hlt⟩ = some v ∧ f ⟨q, hlt⟩ = h.val + 1)
    (hne_self : f h₀ ≠ h₀.val + 1)
    (hf' : ∀ h, h ≠ h₀ → f' h = if g h₀ = h.val + 1 then f h₀ else f h)
    (hg' : ∀ h, h ≠ h₀ → g' h = if f h₀ = h.val + 1 then g h₀ else g h)
    (v : Fin n) (h : Fin cap) (p : ℕ)
    (ho : Function.update owner h₀ none h = some v) (hp : f' h = p + 1) :
    ∃ hlt : p < cap,
      Function.update owner h₀ none ⟨p, hlt⟩ = some v ∧ g' ⟨p, hlt⟩ = h.val + 1 := by
  have hh : h ≠ h₀ := fun e => by
    rw [e, Function.update_self] at ho
    cases ho
  simp only [Function.update_of_ne hh] at ho
  rw [hf' h hh] at hp
  by_cases hq : g h₀ = h.val + 1
  · simp only [hq, ↓reduceIte] at hp
    obtain ⟨hlt, hop, _⟩ := hf_s v₀ h₀ p hMem hp
    have hpne : (⟨p, hlt⟩ : Fin cap) ≠ h₀ := fun e => hne_self (by rw [hp, ← e])
    obtain ⟨_, hov, _⟩ := hg_s v₀ h₀ h.val hMem hq
    have hvv : v = v₀ := by
      rw [ho, Option.some.injEq] at hov
      exact hov
    subst hvv
    refine ⟨hlt, by simp [Function.update_of_ne hpne, hop], ?_⟩
    rw [hg' _ hpne]
    simp [hp, hq]
  · simp only [hq, ↓reduceIte] at hp
    obtain ⟨hlt, hop, hnp⟩ := hf_s v h p ho hp
    have hpne : (⟨p, hlt⟩ : Fin cap) ≠ h₀ := fun e => hq (by
      rw [← e]
      exact hnp)
    have hp_not : f h₀ ≠ p + 1 := fun h1 => by
      have hg_eq := (hf_s v₀ h₀ p hMem h1).choose_spec.right
      exact hh (Fin.ext (by omega))
    refine ⟨hlt, by simp [Function.update_of_ne hpne, hop], ?_⟩
    rw [hg' _ hpne]
    simp [hp_not, hnp]

theorem DLLInv.pop {v₀ : Fin n} {h₀ : Fin cap}
    (hDll : DLLInv n cap head prev next owner lists) (hMem : owner h₀ = some v₀)
    (hhd : ∀ v, head' v = if v = v₀ ∧ prev h₀ = 0 then next h₀ else head v)
    (hnx : ∀ z, next' z = if prev h₀ = z.val + 1 then next h₀ else next z)
    (hpr : ∀ z, prev' z = if next h₀ = z.val + 1 then prev h₀ else prev z) :
    DLLInv n cap head' prev' next' (Function.update owner h₀ none)
      (Function.update lists v₀ ((lists v₀).erase h₀)) := by
  have hmem_l : h₀ ∈ lists v₀ := (hDll.mem_iff v₀ h₀).mpr hMem
  have hne_self_nx : next h₀ ≠ h₀.val + 1 := (hDll.ind v₀).next_ne_self hmem_l
  have hne_self_pr : prev h₀ ≠ h₀.val + 1 := fun hp => by
    obtain ⟨_, _, hnp⟩ := hDll.prev_succ v₀ h₀ h₀.val hMem hp
    exact hne_self_nx hnp
  have hp_iff : ∀ (z : Fin cap) (v : Fin n), owner z = some v →
      (prev h₀ = z.val + 1 ↔ next z = h₀.val + 1) := fun z v hoz =>
    ⟨fun h1 => (hDll.prev_succ v₀ h₀ z.val hMem h1).choose_spec.right,
     fun h1 => (hDll.next_succ v z h₀.val hoz h1).choose_spec.right⟩
  refine ⟨?_, ?_, ?_,
    DLLInv.pop_link_succ hMem prev next prev' next' hDll.prev_succ hDll.next_succ hne_self_pr
      (fun h _ => hpr h) (fun h _ => hnx h),
    DLLInv.pop_link_succ hMem next prev next' prev' hDll.next_succ hDll.prev_succ hne_self_nx
      (fun h _ => hnx h) (fun h _ => hpr h)⟩
  -- Preserve `IndList` after splicing out `h₀`.
  · intro v
    by_cases hv : v = v₀
    · subst hv
      simp only [Function.update_self, hhd, true_and]
      have hheq : (if prev h₀ = 0 then next h₀ else head v) =
          (if head v = h₀.val + 1 then next h₀ else head v) := by
        by_cases h0 : prev h₀ = 0
        · simp [h0, (hDll.prev_zero v h₀ hMem).mp h0]
        · have h1 : head v ≠ h₀.val + 1 := mt (hDll.prev_zero v h₀ hMem).mpr h0
          simp [h0, h1]
      rw [hheq]
      exact (hDll.ind v).erase_node hmem_l fun z hz _ => by
        rw [hnx z]
        simp only [hp_iff z v ((hDll.mem_iff v z).mp hz)]
    · simp only [Function.update_of_ne hv]
      rw [hhd v]
      simp only [hv, false_and, ↓reduceIte]
      exact (hDll.ind v).congr_next fun z hz => by
        rw [hnx z]
        have hnp : prev h₀ ≠ z.val + 1 := fun h1 => by
          obtain ⟨_, hoz, _⟩ := hDll.prev_succ v₀ h₀ z.val hMem h1
          have := (hDll.mem_iff v z).mp hz
          rw [hoz, Option.some.injEq] at this
          exact hv this.symm
        simp only [hnp, ↓reduceIte]
  -- Preserve membership equivalence.
  · intro v h
    by_cases hh : h = h₀
    · subst hh
      simp only [Function.update_self, reduceCtorEq, iff_false]
      by_cases hv : v = v₀
      · subst hv
        simp only [Function.update_self]
        exact fun hm => ((List.Nodup.mem_erase_iff (hDll.ind v).nodup).mp hm).1 rfl
      · simp [Function.update_of_ne hv, hDll.mem_iff, hMem, Ne.symm hv]
    · simp only [Function.update_of_ne hh]
      by_cases hv : v = v₀
      · subst hv
        simp [Function.update_self, List.mem_erase_of_ne hh, hDll.mem_iff]
      · simp [Function.update_of_ne hv, hDll.mem_iff]
  -- Preserve head-iff-zero-prev characterization.
  · intro v h ho
    have hh : h ≠ h₀ := fun e => by
      rw [e, Function.update_self] at ho
      cases ho
    simp only [Function.update_of_ne hh] at ho
    rw [hpr h, hhd v]
    by_cases hq : next h₀ = h.val + 1
    · obtain ⟨_, hov, hp_h⟩ := hDll.next_succ v₀ h₀ h.val hMem hq
      have hvv : v = v₀ := by
        rw [ho, Option.some.injEq] at hov
        exact hov
      subst hvv
      simp only [hq, ↓reduceIte, true_and]
      by_cases hp0 : prev h₀ = 0
      · simp [hp0]
      · simp only [hp0, ↓reduceIte, false_iff]
        intro h1
        have h2 : prev h = 0 := (hDll.prev_zero v h ho).mpr h1
        have h3 : (⟨h.val, h.isLt⟩ : Fin cap) = h := rfl
        rw [h3, h2] at hp_h
        omega
    · simp only [hq, ↓reduceIte]
      by_cases hv : v = v₀ ∧ prev h₀ = 0
      · simp only [hv, and_self, ↓reduceIte]
        have hhd0 : head v = h₀.val + 1 := hv.left ▸ (hDll.prev_zero v₀ h₀ hMem).mp hv.right
        have hp_ne : prev h ≠ 0 := fun h0 => by
          have := (hDll.prev_zero v h ho).mp h0
          exact hh (Fin.ext (by omega))
        exact ⟨fun h0 => absurd h0 hp_ne, fun h1 => absurd h1 hq⟩
      · simp only [hv, ↓reduceIte]
        exact hDll.prev_zero v h ho

end DLLInvLemmas

end Cslib.DataStructure.DynamicGraph
