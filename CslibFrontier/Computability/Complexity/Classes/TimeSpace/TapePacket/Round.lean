/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Packing
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Writable
import Mathlib.Algebra.BigOperators.Pi

/-!
# One register call for a simultaneous writable round

The address of every load must be fixed before its contents are returned. The previous
history is itself masked at the point at which the packet is loaded. We therefore guess
the current controller as well as the cube changes and test that controller inside the
local table. This original construction uses one factor per descriptor.

## Main results

* `Kernel.round_adds` translates by the new log and restores both borrowed registers.
* `Kernel.checkpoint_adds` handles both the control and single-cell checkpoint queries.
-/

public section

namespace Cslib.TapePacket

/-- Cartesian index set of packet bits, in tape, chunk, offset order. -/
abbrev Slots (ι : Type*) (d n b : ℕ) := ι × Fin n × (Fin d → Fin (3 * b))

/-- Cartesian index set of candidate controllers and trit arrays. -/
abbrev Candidates (ι Q : Type*) (d n : ℕ) := Q × (Fin n → ι → Fin d → Fin 3)

/-- Arithmetic and data layout for all calls of a single simulation.
The two embeddings are selected independently of all initial tape contents. -/
structure Kernel (ι Q F : Type*) [Field F] (d L n b w m k : ℕ) where
  /-- Machine with positions incorporated in its controller. -/
  machine : Machine ι d Q
  /-- Prime or other field layout of a digit. -/
  layout : Layout F w
  /-- Distinct nonzero shifts. -/
  nodes : Fin k ↪ Fˣ
  /-- Enough evaluations to recover a table on the whole grid. -/
  degree : m * (2 ^ w - 1) < k
  /-- Padded presentation of histories. -/
  code : History ι Q L ↪ (Fin m → Fin w → Bool)
  /-- One bit location per packet slot. -/
  slot : Slots ι d n b ↪ Fin m × Fin w
  /-- Location for a checkpoint bit when only one old cell is needed. -/
  single : Fin m × Fin w

namespace Kernel

variable {ι Q F : Type*} [Field F] {d L n b w m k : ℕ}
  (C : Kernel ι Q F d L n b w m k)

/-- A history in the field representation of the destination register. -/
@[expose] def word (a : History ι Q L) (j : Fin m) : F := C.layout.grid (C.code a j)

include C in
private theorem enough : m * (Fintype.card (Fin w → Bool) - 1) < k := by
  simpa using C.degree

section

variable [Fintype ι] [DecidableEq ι] [DecidableEq Q]

private noncomputable def table (cap : ℕ) (y : Candidates ι Q d n)
    (a p : Fin m → Fin w → Bool) : Fin m → F :=
  Function.extend C.code (fun h =>
    if C.machine.control h = y.1 then
      replay (fun v => C.machine.pos (C.machine.control v)) (C.machine.push cap)
        h n b false C.word 0 y.2
        (fun i t u => let z := C.slot (i, t, u)
                      p z.1 z.2)
    else 0) (fun _ => 0) a

private def readPacket {A : Type*} (x : ι → (Fin d → ℤ) → A) (y : Candidates ι Q d n) :
    Slots ι d n b → A :=
  fun (i, t, u) => x i (address b (C.machine.pos y.1) y.2 i t u)

variable [Fintype Q]

private theorem sum_table (cap : ℕ) (a : History ι Q L) (x : ι → (Fin d → ℤ) → Bool)
    (j : Fin m) :
    (∑ y, C.table cap y (C.code a) (pack C.slot (C.readPacket x y)) j) =
      C.word (run (fun v => C.machine.pos (C.machine.control v)) (C.machine.push cap)
        a x (n * b)) j := by
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (C.machine.control a)]
  · simp only [table, C.code.injective.extend_apply, ite_true, pack_apply, readPacket]
    simpa only [Finset.sum_apply] using
      congrFun (sum_replay (fun v => C.machine.pos (C.machine.control v))
        (C.machine.push cap) a n b false (C.machine.push_unit cap) C.word x) j
  · intro q hq
    simp [table, C.code.injective.extend_apply, Ne.symm hq]

/-- Only the right child of this operation has a live descriptor. The bit address
depends on that descriptor and the current slot, never on a masked digit. -/
noncomputable def round (cap : ℕ) (prev : F → Bank F m → Bank F m)
    (fetch : ι → (Fin d → ℤ) → Fin m → F → Bank F m → Bank F m) :
    F → Bank F m → Bank F m :=
  gate C.layout.grid C.nodes (C.table cap) prev
    (fun y => load C.layout C.slot (C.readPacket fetch y))

/-- On genuine replies, one call adds the result of exactly `n * b` pushes,
including stationary padding after the cap. -/
theorem round_adds (cap : ℕ) {a : History ι Q L} {x : ι → (Fin d → ℤ) → Bool}
    {prev : F → Bank F m → Bank F m}
    {fetch : ι → (Fin d → ℤ) → Fin m → F → Bank F m → Bank F m}
    (hp : Adds prev (C.word a))
    (hf : ∀ (q : Q) (y : Fin n → ι → Fin d → Fin 3) (i : ι) (t : Fin n)
      (u : Fin d → Fin (3 * b)),
      let z := address b (C.machine.pos q) y i t u
      Adds (fetch i z (C.slot (i, t, u)).1) (bitAt (C.slot (i, t, u)).1 (x i z))) :
    Adds (C.round cap prev fetch) (C.word
      (run (fun v => C.machine.pos (C.machine.control v)) (C.machine.push cap) a x (n * b))) := by
  have h := gate_adds C.layout.grid C.nodes C.enough (C.table cap) (a := C.code a)
    (b := fun y => pack C.slot (C.readPacket x y)) hp
    (fun y => load_adds C.layout C.slot (cell := C.readPacket fetch y)
      (x := C.readPacket x y) (fun ⟨i, t, u⟩ => hf y.1 y.2 i t u))
  simpa only [round, sum_table] using h

end

private def oneSlot : Unit ↪ Fin m × Fin w := ⟨fun _ => C.single, fun _ _ _ => rfl⟩

/-- Apply a total function of the completed history and one old bit. For a controller
update, use the constant false bit with no recursive call. -/
noncomputable def checkpoint (f : History ι Q L → Bool → Fin m → F)
    (prev : F → Bank F m → Bank F m) (old : Fin m → F → Bank F m → Bank F m) :
    F → Bank F m → Bank F m :=
  gate C.layout.grid C.nodes
    (fun (_ : Unit) a p =>
      Function.extend C.code (fun h => f h (p (C.oneSlot ()).1 (C.oneSlot ()).2))
        (fun _ => 0) a)
    prev (fun _ => load C.layout C.oneSlot (fun _ => old))

/-- A checkpoint translation needs no other cell of the old tape. -/
theorem checkpoint_adds (f : History ι Q L → Bool → Fin m → F)
    {prev : F → Bank F m → Bank F m} {old : Fin m → F → Bank F m → Bank F m}
    {a : History ι Q L} {x : Bool}
    (hp : Adds prev (C.word a)) (ho : Adds (old C.single.1) (bitAt C.single.1 x)) :
    Adds (C.checkpoint f prev old) (f a x) := by
  unfold checkpoint
  have h := gate_adds C.layout.grid C.nodes C.enough
    (fun (_ : Unit) v p =>
      Function.extend C.code (fun h => f h (p (C.oneSlot ()).1 (C.oneSlot ()).2))
        (fun _ => 0) v)
    (a := C.code a) (b := fun _ => pack C.oneSlot (fun _ => x)) hp
    (fun _ => load_adds C.layout C.oneSlot (cell := fun _ => old) (fun _ => ho))
  simpa only [C.code.injective.extend_apply, pack_apply, Fintype.sum_unique] using h

end Kernel

end Cslib.TapePacket
