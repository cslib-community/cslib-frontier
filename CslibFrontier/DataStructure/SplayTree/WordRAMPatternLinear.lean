/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.WordRAM
public import CslibFrontier.DataStructure.SearchTree.Traversal
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.Basic
import CslibFrontier.DataStructure.SplayTree.PatternLinear

/-!
# Linear compiled standard word-RAM bounds for splay trees

This module combines the compiled persistent-memory standard word-RAM theorem
`Cslib.DataStructure.SplayTree.WordRAM.splayAccessSeq_correct` with the linear
pattern-avoiding (`PermutationPattern.AvoidsListPattern`) and preorder-traversal splay
bounds from `Cslib.DataStructure.SplayTree.PatternLinear`, obtaining `O_s(n)`
and `O(n)` standard word-RAM instruction bounds with the `399 * C` factor.

Adapted from [Zhou2026DynamicallySuboptimal]:
https://github.com/orbitingflea/dynamically-suboptimal/blob/cec89367d5137bf8334b522171bdb377db2ac8cf/DynamicallySuboptimal/Abstract.lean
(definitions at lines 24–66 and 68–124, theorems at lines 368–373, 392–397, and 399–404;
lifted from abstract `ℕ` tree costs to compiled persistent-memory standard word-RAM
instruction counts via `WordRAM.splayAccessSeq_correct`).

## Main results

* `Cslib.DataStructure.SplayTree.WordRAM.splayAccessSeq_patternAvoiding_linear`:
  uniform `399 * C * xs.length` standard word-RAM instruction bound on
  pattern-avoiding key sequences `xs : List ℕ`.
* `Cslib.DataStructure.SplayTree.WordRAM.splayAccessSeq_traversal_linear`:
  uniform `399 * C * (SearchTree.elements (keys tree)).card` standard word-RAM
  instruction bound on `SearchTree.preorder u` for any `SearchTree.Ordered`
  `u : BinaryTree ℕ` storing the same key set as `keys tree`.
-/

public section

namespace Cslib.DataStructure.SplayTree.WordRAM

open Cslib.PointerMachine SearchTree.PointerMachine
open Cslib.PointerMachine.WordRAM (regCount Repr Fits dataReg)
open Cslib.PointerMachine.WordRAM.Natural (model scalars)

private theorem fits_of_mem_elements {extra regs w : ℕ}
    {s : State model (layout extra regs)} {tree : BinaryTree (Label model extra)}
    {parent : Pointer} (rep : Represents s.heap parent tree)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    {x : ℕ} (hx : x ∈ SearchTree.elements (keys tree)) :
    Cslib.WordRAM.Fits w x :=
  match tree with
  | .nil => by simp [keys, BinaryTree.map, SearchTree.elements] at hx
  | .node _ _ _ => by
      rcases SearchTree.mem_elements_node.mp hx with rfl | hxl | hxr
      · exact fit.heapData _ (List.mem_of_getElem? rep.1) 0
      · exact fits_of_mem_elements rep.2.1 fit hxl
      · exact fits_of_mem_elements rep.2.2 fit hxr

/-- **Pattern-Avoiding Linear Bound on the Standard Word-RAM**: for every
pattern size `s`, there is a constant `C` (independent of `extra`, `regs`, `w`,
and tree size) such that `splayAccessProgram` serves any pattern-avoiding access
sequence `xs : List ℕ` of length `(SearchTree.elements (keys tree)).card`
storing keys of `tree` in at most `(399 * C) * xs.length` standard word-RAM
instructions on persistent memory with zero heap allocation. -/
theorem splayAccessSeq_patternAvoiding_linear (s : ℕ) :
    ∃ C : ℕ, ∀ {extra regs w : ℕ} (π : Equiv.Perm (Fin s)) (xs : List ℕ)
      (s₀ : State model (layout extra regs)) (tree : BinaryTree (Label model extra))
      (y : Cslib.WordRAM.Data (regCount (layout extra regs))),
      s₀.Valid → Repr (scalars (layout extra regs)).encode s₀ y →
      Fits (scalars (layout extra regs)).encode w s₀ →
      Represents s₀.heap none tree → AddressesDistinct tree → s₀.ptr 1 = root tree →
      SearchTree.Ordered (keys tree) →
      (∀ x ∈ xs, x ∈ SearchTree.elements (keys tree)) →
      xs.length = (SearchTree.elements (keys tree)).card →
      PermutationPattern.AvoidsListPattern π xs →
      ∃ (t : State model (layout extra regs)) (result : BinaryTree (Label model extra))
        (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (totalSteps : ℕ),
        WordRAMAccessSeq w (dataReg (layout extra regs) 0)
          (splayAccessProgram (extra := extra) (regs := regs)) xs y z totalSteps ∧
        totalSteps ≤ (399 * C) * xs.length ∧
        PointerMachine.SplaySeqResult xs s₀ t tree result ∧
        Repr (scalars (layout extra regs)).encode t z := by
  obtain ⟨C, hC⟩ := SplayTree.exists_splaySeqRotations_le_of_avoidsPattern s
  refine ⟨C, fun {extra regs w} π xs s₀ tree y valid repr fit rep distinct topReg hord hxs
      hlen havoid => ?_⟩
  obtain ⟨t, result, z, totalSteps, hwram, -, hcost, hres, hzr⟩ :=
    splayAccessSeq_correct xs s₀ tree y valid repr fit
      (fun _ hx => fits_of_mem_elements rep fit (hxs _ hx)) rep distinct topReg
  have hlin := (hC π (keys tree) xs hord hxs hlen havoid).2.2
  exact ⟨t, result, z, totalSteps, hwram,
    hcost.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 399 hlin), hres, hzr⟩

/-- **Preorder-Traversal Linear Bound on the Standard Word-RAM**: there is a
universal constant `C` such that `splayAccessProgram` serves `SearchTree.preorder u`
for any `SearchTree.Ordered` `u : BinaryTree ℕ` with the same key set as
`keys tree` in at most `(399 * C) * (SearchTree.elements (keys tree)).card`
standard word-RAM instructions on persistent memory with zero heap allocation. -/
theorem splayAccessSeq_traversal_linear :
    ∃ C : ℕ, ∀ {extra regs w : ℕ} (u : BinaryTree ℕ)
      (s₀ : State model (layout extra regs)) (tree : BinaryTree (Label model extra))
      (y : Cslib.WordRAM.Data (regCount (layout extra regs))),
      s₀.Valid → Repr (scalars (layout extra regs)).encode s₀ y →
      Fits (scalars (layout extra regs)).encode w s₀ →
      Represents s₀.heap none tree → AddressesDistinct tree → s₀.ptr 1 = root tree →
      SearchTree.Ordered (keys tree) → SearchTree.Ordered u →
      SearchTree.elements (keys tree) = SearchTree.elements u →
      ∃ (t : State model (layout extra regs)) (result : BinaryTree (Label model extra))
        (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (totalSteps : ℕ),
        WordRAMAccessSeq w (dataReg (layout extra regs) 0)
          (splayAccessProgram (extra := extra) (regs := regs))
          (SearchTree.preorder u) y z totalSteps ∧
        totalSteps ≤ (399 * C) * (SearchTree.elements (keys tree)).card ∧
        PointerMachine.SplaySeqResult (SearchTree.preorder u) s₀ t tree result ∧
        Repr (scalars (layout extra regs)).encode t z := by
  obtain ⟨C, hC⟩ := SplayTree.exists_splay_traversal_linear
  refine ⟨C, fun {extra regs w} u s₀ tree y valid repr fit rep distinct topReg hord hu
      heq => ?_⟩
  have hxs : ∀ x ∈ SearchTree.preorder u, x ∈ SearchTree.elements (keys tree) := fun _ hx =>
    heq ▸ SearchTree.mem_preorder_iff_mem_elements.mp hx
  obtain ⟨t, result, z, totalSteps, hwram, -, hcost, hres, hzr⟩ :=
    splayAccessSeq_correct (SearchTree.preorder u) s₀ tree y valid repr fit
      (fun _ hx => fits_of_mem_elements rep fit (hxs _ hx)) rep distinct topReg
  have hlin := (hC (keys tree) u hord hu heq).2.2.1
  exact ⟨t, result, z, totalSteps, hwram,
    hcost.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 399 hlin), hres, hzr⟩

end Cslib.DataStructure.SplayTree.WordRAM
