/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Rope.Basic

/-!
# Ropes in word-RAM memory

A rope of natural numbers is stored as linked records, one per constructor. Every record starts
with a tag and the rope's `length`:

| Rope | Words from the record's address |
| --- | --- |
| `empty` | `0, 0` |
| `leaf xs` | `1, xs.length, xs[0], …, xs[xs.length - 1]` |
| `node n h l r` | `2, n, h`, the address of `l`, the address of `r` |

At a node the length word is the cached length `n`. Programs that read it therefore agree with
the pure functions on every raw rope, not only on ropes with correct caches. Records may be shared,
as they are between versions of a persistent rope.

## Main definitions

* `Rope.WordRAM.Encodes`: the records of a rope start at a given address and lie below a bound.
* `Rope.WordRAM.words`: the number of words that the records of a rope take.
* `Rope.WordRAM.Stored`: a rope together with the address of its top record.
-/

public section

namespace Cslib.DataStructure.Rope.WordRAM

/-- `Encodes L mem a t`: the records of `t` start at address `a` of `mem` and lie below `L`. -/
@[expose] def Encodes (L : ℕ) (mem : ℕ → ℕ) (a : ℕ) : Rope ℕ → Prop
  | .empty => a + 2 ≤ L ∧ mem a = 0 ∧ mem (a + 1) = 0
  | .leaf xs => a + 2 + xs.length ≤ L ∧ mem a = 1 ∧ mem (a + 1) = xs.length ∧
      ∀ k (hk : k < xs.length), mem (a + 2 + k) = xs[k]
  | .node n h l r => a + 5 ≤ L ∧ mem a = 2 ∧ mem (a + 1) = n ∧ mem (a + 2) = h ∧
      Encodes L mem (mem (a + 3)) l ∧ Encodes L mem (mem (a + 4)) r

/-- The second word of a record is the rope's length. -/
theorem Encodes.length {L : ℕ} {mem : ℕ → ℕ} {a : ℕ} {t : Rope ℕ} (h : Encodes L mem a t) :
    mem (a + 1) = t.length := by
  cases t <;> simp_all [Encodes]

/-- The first two words of a record lie below the bound. -/
theorem Encodes.le {L : ℕ} {mem : ℕ → ℕ} {a : ℕ} {t : Rope ℕ} (h : Encodes L mem a t) :
    a + 2 ≤ L := by
  cases t <;> simp only [Encodes] at h <;> omega

/-- An encoding below `L` is an encoding below any larger bound. -/
theorem Encodes.mono {L L' : ℕ} {mem : ℕ → ℕ} (hL : L ≤ L') :
    ∀ {a : ℕ} {t : Rope ℕ}, Encodes L mem a t → Encodes L' mem a t
  | _, .empty, ⟨h, h0, h1⟩ => ⟨by omega, h0, h1⟩
  | _, .leaf _, ⟨h, h0, h1, hx⟩ => ⟨by omega, h0, h1, hx⟩
  | _, .node _ _ _ _, ⟨h, h0, h1, h2, hl, hr⟩ =>
    ⟨by omega, h0, h1, h2, Encodes.mono hL hl, Encodes.mono hL hr⟩

/-- The encoding depends only on memory below the bound. -/
theorem Encodes.congr {L : ℕ} {mem mem' : ℕ → ℕ} (hm : ∀ b < L, mem b = mem' b) :
    ∀ {a : ℕ} {t : Rope ℕ}, Encodes L mem a t → Encodes L mem' a t
  | a, .empty, ⟨h, h0, h1⟩ => ⟨h, by rw [← hm a (by omega), h0], by rw [← hm _ (by omega), h1]⟩
  | a, .leaf xs, ⟨h, h0, h1, hx⟩ => ⟨h, by rw [← hm a (by omega), h0],
      by rw [← hm _ (by omega), h1], fun k hk => by rw [← hm _ (by omega), hx k hk]⟩
  | a, .node n ht l r, ⟨h, h0, h1, h2, hl, hr⟩ => ⟨h, by rw [← hm a (by omega), h0],
      by rw [← hm _ (by omega), h1], by rw [← hm _ (by omega), h2],
      by rw [← hm _ (by omega)]; exact Encodes.congr hm hl,
      by rw [← hm _ (by omega)]; exact Encodes.congr hm hr⟩

/-- The number of words that the records of a rope take. -/
@[expose] def words : Rope ℕ → ℕ
  | .empty => 2
  | .leaf xs => xs.length + 2
  | .node _ _ l r => words l + words r + 5

/-- Every rope's records take at least two words. -/
theorem words_pos (t : Rope ℕ) : 2 ≤ words t := by
  cases t <;> simp only [words] <;> omega

/-- A non-empty rope is a leaf, of height `0`, or a node whose height word is its cached height. -/
theorem Encodes.tag {L : ℕ} {mem : ℕ → ℕ} {a : ℕ} {t : Rope ℕ} (he : Encodes L mem a t)
    (h0 : t.isEmpty = false) : mem a = 1 ∧ t.height = 0 ∨ mem a = 2 ∧ mem (a + 2) = t.height := by
  rcases t with _ | _ | _
  · simp at h0
  · exact .inl ⟨he.2.1, rfl⟩
  · exact .inr ⟨he.2.1, he.2.2.2.1⟩

/-- A rope together with the address of its top record, as programs keep it on a stack. -/
structure Stored where
  /-- The address of the rope's top record. -/
  addr : ℕ
  /-- The rope. -/
  rope : Rope ℕ

end Cslib.DataStructure.Rope.WordRAM
