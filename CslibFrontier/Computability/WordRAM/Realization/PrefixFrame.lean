/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.PrefixFrame
public import CslibFrontier.DataStructure.Memory.Spec
public import CslibFrontier.DataStructure.Memory.TripleFrame
import Mathlib.Data.List.GetD

/-!
# Framing allocated Word-RAM memory

`PreservesBelow` and `FrameOutsideRange` describe the cells retained across memory states with
nondecreasing allocation frontiers. `HoldsIn` combines a contiguous list representation with
its allocation bound, so the same assertion supplies both safe addresses and their contents.

Allocation and update rules propagate these predicates through individual memory operations.

## Main results

* `Cslib.WordRAM.Realization.HoldsIn.get`, `Cslib.WordRAM.Realization.HoldsIn.getD`: in-bounds
  readback from a materialized `HoldsIn` slice (both `xs[i]` and `xs.getD i d`).
* `Cslib.WordRAM.Realization.HoldsIn.frame_outsideRange`,
  `Cslib.WordRAM.Realization.HoldsIn.of_modifies`,
  `Cslib.WordRAM.Realization.HoldsIn.of_modifies_Ici`: preservation of a materialized `HoldsIn`
  slice across `FrameOutsideRange` and `Memory.Modifies` frames.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.WordRAM Cslib.DataStructure

/-! ### Monotone memory preservation and materialized list blocks -/

/-- `s₁` extends `s₀`'s frontier monotonically while keeping every cell below `F` unchanged. -/
@[expose] def PreservesBelow (F : ℕ) (s₀ s₁ : Memory.State) : Prop :=
  PrefixFrame F s₀.frontier s₁.frontier s₀.mem s₁.mem

/-- `PreservesBelow` preserves monotonicity of the allocation frontier. -/
theorem PreservesBelow.frontier_le {F : ℕ} {s₀ s₁ : Memory.State}
    (h : PreservesBelow F s₀ s₁) : s₀.frontier ≤ s₁.frontier :=
  h.2.1

scoped grind_pattern PreservesBelow.frontier_le => PreservesBelow F s₀ s₁

/-- `PreservesBelow` preserves every cell strictly below `F`. -/
theorem PreservesBelow.mem_eq {F : ℕ} {s₀ s₁ : Memory.State}
    (h : PreservesBelow F s₀ s₁) {a : ℕ} (ha : a < F) : s₁.mem a = s₀.mem a :=
  h.2.2 a ha

scoped grind_pattern PreservesBelow.mem_eq => PreservesBelow F s₀ s₁, s₁.mem a

theorem PreservesBelow.refl {F : ℕ} {s : Memory.State} (hF : F ≤ s.frontier) :
    PreservesBelow F s s :=
  PrefixFrame.refl hF

theorem PreservesBelow.mono_bound {F₁ F₂ : ℕ} {s₀ s₁ : Memory.State}
    (h : PreservesBelow F₂ s₀ s₁) (hle : F₁ ≤ F₂) : PreservesBelow F₁ s₀ s₁ :=
  PrefixFrame.mono_bound h hle

theorem PreservesBelow.trans {F : ℕ} {s₀ s₁ s₂ : Memory.State}
    (h₁ : PreservesBelow F s₀ s₁) (h₂ : PreservesBelow F s₁ s₂) :
    PreservesBelow F s₀ s₂ :=
  PrefixFrame.trans h₁ h₂

theorem preservesBelow_write {F a v : ℕ} {s : Memory.State}
    (hF : F ≤ a) (ha : a < s.frontier) :
    PreservesBelow F s ⟨Function.update s.mem a v, s.frontier⟩ :=
  ⟨by omega, le_rfl, fun x hx => Function.update_of_ne (by omega) v s.mem⟩

theorem preservesBelow_alloc (s : Memory.State) (k : ℕ) :
    PreservesBelow s.frontier s ((Memory.spec 0).clientState s (Memory.alloc k)) :=
  ⟨le_rfl, Nat.le_add_right _ _, fun _ ha =>
    clear_of_not_owns (fun h => Nat.not_lt.mpr h.1 ha)⟩

theorem preservesBelow_allocDirty (s : Memory.State) (k : ℕ) :
    PreservesBelow s.frontier s ((Memory.spec 0).clientState s (Memory.allocDirty k)) :=
  ⟨le_rfl, Nat.le_add_right _ _, fun _ _ => rfl⟩

/-- A step preserving all allocated cells of the intermediate state composes with a
prefix frame from the original state. -/
theorem PreservesBelow.trans_frontier {F : ℕ} {s₀ s₁ s₂ : Memory.State}
    (h₁ : PreservesBelow F s₀ s₁) (h₂ : PreservesBelow s₁.frontier s₁ s₂) :
    PreservesBelow F s₀ s₂ :=
  PrefixFrame.trans_frontier h₁ h₂

/-- `xs` is stored contiguously starting at `base` within `s`'s allocated frontier. -/
@[expose] def HoldsIn (base : ℕ) (xs : List ℕ) (s : Memory.State) : Prop :=
  base + xs.length ≤ s.frontier ∧ Block.HoldsList base xs s.mem

/-- A materialized `HoldsIn` slice lies within the allocation frontier. -/
theorem HoldsIn.bound_le {base : ℕ} {xs : List ℕ} {s : Memory.State}
    (h : HoldsIn base xs s) : base + xs.length ≤ s.frontier :=
  h.1

scoped grind_pattern HoldsIn.bound_le => HoldsIn base xs s

theorem HoldsIn.mono {base : ℕ} {xs : List ℕ} {F : ℕ} {s₀ s₁ : Memory.State}
    (h : HoldsIn base xs s₀) (hF : base + xs.length ≤ F) (hp : PreservesBelow F s₀ s₁) :
    HoldsIn base xs s₁ :=
  ⟨by grind, h.2.frame fun a _ ha => by grind⟩

theorem HoldsIn.mono_frontier {base : ℕ} {xs : List ℕ} {s₀ s₁ : Memory.State}
    (h : HoldsIn base xs s₀) (hp : PreservesBelow s₀.frontier s₀ s₁) :
    HoldsIn base xs s₁ :=
  h.mono h.1 hp

theorem HoldsIn.get {base : ℕ} {xs : List ℕ} {s : Memory.State}
    (h : HoldsIn base xs s) (i : ℕ) (hi : i < xs.length) :
    s.mem (base + i) = xs[i] :=
  h.2.get i hi

scoped grind_pattern HoldsIn.get => HoldsIn base xs s, s.mem (base + i)

/-- Read an in-bounds entry of a materialized `HoldsIn` slice in `List.getD` form. -/
theorem HoldsIn.getD {base : ℕ} {xs : List ℕ} {s : Memory.State}
    (h : HoldsIn base xs s) (i : ℕ) (hi : i < xs.length) (d : ℕ) :
    s.mem (base + i) = xs.getD i d :=
  (h.get i hi).trans (List.getElem_eq_getD d)

theorem HoldsIn.nil {base : ℕ} {s : Memory.State} (h : base ≤ s.frontier) :
    HoldsIn base [] s :=
  ⟨by simpa only [List.length_nil, Nat.add_zero] using h, Block.holdsList_nil base s.mem⟩

@[simp, scoped grind =]
theorem HoldsIn.cons_iff {base a : ℕ} {xs : List ℕ} {s : Memory.State} :
    HoldsIn base (a :: xs) s ↔
      base + 1 + xs.length ≤ s.frontier ∧ s.mem base = a ∧ HoldsIn (base + 1) xs s := by
  simp only [HoldsIn, List.length_cons, Block.holdsList_cons_iff]
  grind

/-- A nonempty represented list has a readable head cell and a represented tail. -/
theorem HoldsIn.cons {base x : ℕ} {xs : List ℕ} {s : Memory.State}
    (h : HoldsIn base (x :: xs) s) :
    base < s.frontier ∧ s.mem base = x ∧ HoldsIn (base + 1) xs s := by
  grind

@[simp, scoped grind =]
theorem HoldsIn.append_iff {base : ℕ} {xs ys : List ℕ} {s : Memory.State} :
    HoldsIn base (xs ++ ys) s ↔
      HoldsIn base xs s ∧ HoldsIn (base + xs.length) ys s := by
  simp only [HoldsIn, List.length_append, Block.holdsList_append_iff]
  grind

theorem HoldsIn.drop {base : ℕ} {xs : List ℕ} {s : Memory.State}
    (h : HoldsIn base xs s) (k : ℕ) (hk : k ≤ xs.length) :
    HoldsIn (base + k) (xs.drop k) s := by
  rw [← List.take_append_drop k xs] at h
  grind

theorem holdsIn_init (words : List ℕ) : HoldsIn 1 words (Memory.State.init words) :=
  ⟨le_of_eq (Nat.add_comm 1 words.length), fun i => by
    change (Data.init (r := 0) words).mem (1 + i.val) = words[i.val]
    rw [Nat.add_comm 1, Data.init_mem_succ, List.getD_eq_getElem _ 0 i.isLt]⟩

theorem holdsIn_alloc_zero (s : Memory.State) (k : ℕ) :
    HoldsIn s.frontier (List.replicate k 0) ((Memory.spec 0).clientState s (Memory.alloc k)) :=
  ⟨Nat.le_of_eq (congrArg (s.frontier + ·) (List.length_replicate ..)), fun i =>
    (Block.realizes_clear s.mem s.frontier k ⟨i.val, by simpa using i.isLt⟩).trans
      (List.getElem_replicate ..).symm⟩

theorem holdsIn_set {base idx v : ℕ} {xs : List ℕ} {s : Memory.State}
    (h : HoldsIn base xs s) :
    HoldsIn base (xs.set idx v) ⟨Function.update s.mem (base + idx) v, s.frontier⟩ := by
  refine ⟨by grind, fun i => ?_⟩
  change Function.update s.mem (base + idx) v (base + i.val) = (xs.set idx v)[i.val]
  grind [Function.update_apply]

theorem holdsIn_write_outside {base a v : ℕ} {xs : List ℕ} {s : Memory.State}
    (h : HoldsIn base xs s) (hout : a < base ∨ base + xs.length ≤ a) :
    HoldsIn base xs ⟨Function.update s.mem a v, s.frontier⟩ :=
  ⟨h.1, h.2.frame (fun _ _ _ => Function.update_of_ne (by omega) v s.mem)⟩

theorem holdsIn_append_one {base v : ℕ} {xs : List ℕ} {s : Memory.State}
    (h : HoldsIn base xs s) (hbound : base + xs.length + 1 ≤ s.frontier) :
    HoldsIn base (xs ++ [v]) ⟨Function.update s.mem (base + xs.length) v, s.frontier⟩ :=
  ⟨by grind, h.2.append_one v⟩

/-! ### Frames around a writable interval -/

/-- Memory framing invariant: `s₁` extends `s₀`'s frontier and preserves every previously
allocated address outside `[lo, hi)`. -/
@[expose] def FrameOutsideRange (lo hi : ℕ) (s₀ s₁ : Memory.State) : Prop :=
  s₀.frontier ≤ s₁.frontier ∧
  ∀ x < s₀.frontier, (x < lo ∨ hi ≤ x) → s₁.mem x = s₀.mem x

/-- `FrameOutsideRange` preserves monotonicity of the allocation frontier. -/
theorem FrameOutsideRange.frontier_le {lo hi : ℕ} {s₀ s₁ : Memory.State}
    (h : FrameOutsideRange lo hi s₀ s₁) : s₀.frontier ≤ s₁.frontier :=
  h.1

scoped grind_pattern FrameOutsideRange.frontier_le => FrameOutsideRange lo hi s₀ s₁

/-- `FrameOutsideRange` preserves every previously allocated cell outside `[lo, hi)`. -/
theorem FrameOutsideRange.mem_eq {lo hi : ℕ} {s₀ s₁ : Memory.State}
    (h : FrameOutsideRange lo hi s₀ s₁) {x : ℕ} (hx : x < s₀.frontier)
    (hout : x < lo ∨ hi ≤ x) : s₁.mem x = s₀.mem x :=
  h.2 x hx hout

scoped grind_pattern FrameOutsideRange.mem_eq => FrameOutsideRange lo hi s₀ s₁, s₁.mem x

theorem FrameOutsideRange.refl (lo hi : ℕ) (s : Memory.State) :
    FrameOutsideRange lo hi s s :=
  ⟨le_rfl, fun _ _ _ => rfl⟩

theorem FrameOutsideRange.of_preservesBelow (lo hi : ℕ) {s₀ s₁ : Memory.State}
    (hp : PreservesBelow s₀.frontier s₀ s₁) :
    FrameOutsideRange lo hi s₀ s₁ :=
  ⟨by grind, fun x hx _ => by grind⟩

theorem FrameOutsideRange.mono_range {lo₁ hi₁ lo₂ hi₂ : ℕ} {s₀ s₁ : Memory.State}
    (h : FrameOutsideRange lo₁ hi₁ s₀ s₁) (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    FrameOutsideRange lo₂ hi₂ s₀ s₁ :=
  ⟨by grind, fun x hx hout => by grind⟩

theorem FrameOutsideRange.trans {lo hi : ℕ} {s₀ s₁ s₂ : Memory.State}
    (h₁ : FrameOutsideRange lo hi s₀ s₁) (h₂ : FrameOutsideRange lo hi s₁ s₂) :
    FrameOutsideRange lo hi s₀ s₂ :=
  ⟨by grind, fun x hx hout => by grind⟩

theorem HoldsIn.frame_outsideRange {base lo hi : ℕ} {xs : List ℕ} {s₀ s₁ : Memory.State}
    (h : HoldsIn base xs s₀)
    (hdisj : base + xs.length ≤ lo ∨ hi ≤ base)
    (hf : FrameOutsideRange lo hi s₀ s₁) :
    HoldsIn base xs s₁ :=
  ⟨by grind, h.2.frame fun x hlo hhi => by grind⟩

/-- A represented list outside the modified set survives a `Memory.Modifies` frame. -/
theorem HoldsIn.of_modifies {base : ℕ} {xs : List ℕ} {S : Set ℕ} {s₀ s₁ : Memory.State}
    (h : HoldsIn base xs s₀) (hm : Memory.Modifies S s₀ s₁)
    (hdisj : ∀ a, base ≤ a → a < base + xs.length → a ∉ S) : HoldsIn base xs s₁ :=
  ⟨h.1.trans hm.1, h.2.frame fun a h1 h2 => hm.2 a (by grind) (hdisj a h1 h2)⟩

/-- Preserve `HoldsIn base xs` across writes restricted to `Set.Ici hi` with
`base + xs.length ≤ hi`. -/
theorem HoldsIn.of_modifies_Ici {base hi : ℕ} {xs : List ℕ} {s₀ s₁ : Memory.State}
    (h : HoldsIn base xs s₀) (hle : base + xs.length ≤ hi)
    (hm : Memory.Modifies (Set.Ici hi) s₀ s₁) : HoldsIn base xs s₁ :=
  h.of_modifies hm fun _ _ _ _ => by grind

end Cslib.WordRAM.Realization
