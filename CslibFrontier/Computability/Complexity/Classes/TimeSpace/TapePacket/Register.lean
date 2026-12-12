/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Computability.TreeEval.LagrangeUnmasking

/-!
# Nested shifts for joint tape packets

This original register calculation handles one packet per descriptor. It borrows a register
for the previous history before enumerating descriptors, then borrows a second register for
the current packet. Both may have arbitrary initial contents. In particular the destination
of a suspended operation may serve as scratch during a recursive call.

## Main results

* `Adds.fold` combines a family of translations, for example to load the bits of a packet.
* `gate_adds` proves that the nested folds add the sum of the local tables at the true inputs
  and restore both borrowed registers.
-/

public section

namespace Cslib.TapePacket

open Cslib.Code Cslib.TreeEval

/-- Three registers viewed in the order needed by the current call. -/
structure Bank (F : Type*) (m : ℕ) where
  /-- Destination of the scaled addition. -/
  dst : Fin m → F
  /-- Register borrowed for the history. -/
  hist : Fin m → F
  /-- Register borrowed for a packet. -/
  pkt : Fin m → F

variable {F H Y : Type*} {m k : ℕ}

/-- Enumerate a finite family of operations on a common bank with one coefficient. -/
noncomputable def accumulate [Fintype Y] (step : Y → F → Bank F m → Bank F m)
    (c : F) (b : Bank F m) : Bank F m :=
  Fin.foldl (Fintype.card Y) (fun r i => step ((Fintype.equivFin Y).symm i) c r) b

variable [Field F]

/-- Add a scalar multiple of a fixed vector to any destination while restoring both
borrowed registers, for every initial bank. -/
@[expose] def Adds (f : F → Bank F m → Bank F m) (v : Fin m → F) : Prop :=
  ∀ c b, f c b = { b with dst := fun j => b.dst j + c * v j }

-- During a loop the summand may depend on both borrowed registers, which the
-- loop body restores on each iteration.
private theorem foldl_effect (step : Bank F m → Fin k → Bank F m)
    (v : Fin k → (Fin m → F) → (Fin m → F) → Fin m → F)
    (c : F) (hs : ∀ i r, step r i = { r with dst := fun j => r.dst j + c * v i r.hist r.pkt j })
    (b : Bank F m) :
    Fin.foldl k step b =
      { b with dst := fun j => b.dst j + c * ∑ i, v i b.hist b.pkt j } := by
  induction k generalizing b with
  | zero => simp [Fin.foldl]
  | succ k ih =>
    rw [Fin.foldl_succ, hs, ih (fun r i => step r i.succ) (fun i => v i.succ)
      (fun i => hs i.succ)]
    simp only [Fin.sum_univ_succ, mul_add, add_assoc]

private theorem accumulate_effect [Fintype Y] (step : Y → F → Bank F m → Bank F m)
    (v : Y → (Fin m → F) → (Fin m → F) → Fin m → F)
    (hs : ∀ y c r, step y c r = { r with dst := fun j => r.dst j + c * v y r.hist r.pkt j })
    (c : F) (b : Bank F m) :
    accumulate step c b = { b with dst := fun j => b.dst j + c * ∑ y, v y b.hist b.pkt j } := by
  let e := (Fintype.equivFin Y).symm
  rw [accumulate, foldl_effect (fun r i => step (e i) c r) (fun i => v (e i)) c
    (fun i => hs (e i) c)]
  congr 1
  funext j
  rw [e.sum_comp (fun y => v y b.hist b.pkt j)]

/-- Successive translations add their coordinatewise sum to the destination. -/
theorem Adds.fold [Fintype Y] {step : Y → F → Bank F m → Bank F m} {v : Y → Fin m → F}
    (h : ∀ y, Adds (step y) (v y)) : Adds (accumulate step) (fun j => ∑ y, v y j) :=
  accumulate_effect step (fun y _ _ => v y) h

/-- Incorporate a digit's place value into the coefficient passed to its translation. -/
theorem Adds.scale {f : F → Bank F m → Bank F m} {v : Fin m → F}
    (h : Adds f v) (a : F) : Adds (fun c => f (c * a)) (fun j => a * v j) := by
  intro c b
  simp only [h _ b, mul_assoc]

-- Move the auxiliary register into the destination position to call the child.
-- The body receives the untouched auxiliary register first and the masked one second.
-- Using this rotation twice puts the masked history and packet in their original order.
private noncomputable def layer (α : Fin k ↪ Fˣ)
    (load body : F → Bank F m → Bank F m) (c : F) (b : Bank F m) : Bank F m :=
  Fin.foldl k (fun r s =>
    let u := α s
    let x := load 1 ⟨fun j => (u : F) * r.hist j, r.pkt, r.dst⟩
    let y := body (c * lagrangeZeroWeight α s) ⟨x.pkt, x.hist, x.dst⟩
    let z := load (-1) ⟨y.pkt, y.hist, y.dst⟩
    ⟨z.pkt, fun j => (↑u⁻¹ : F) * z.dst j, z.hist⟩) b

private theorem layer_effect (α : Fin k ↪ Fˣ)
    {load body : F → Bank F m → Bank F m} {v : Fin m → F}
    (g : (Fin m → F) → (Fin m → F) → Fin m → F) (hl : Adds load v)
    (hg : ∀ c r, body c r = { r with dst := fun j => r.dst j + c * g r.hist r.pkt j })
    (c : F) (r : Bank F m) :
    layer α load body c r = { r with
      dst := fun j => r.dst j + c * ∑ s,
        lagrangeZeroWeight α s * g r.pkt (fun i => (α s : F) * r.hist i + v i) j } := by
  unfold layer
  refine foldl_effect _
    (fun s hist pkt j => lagrangeZeroWeight α s * g pkt
      (fun i => (α s : F) * hist i + v i) j) c ?_ r
  intro s b
  simp only [hl _ _, hg, one_mul, neg_one_mul, add_neg_cancel_right, Units.inv_mul_cancel_left,
    mul_assoc]

variable [Fintype H] [DecidableEq H] [Fintype Y]

private noncomputable def lookup (h : H ↪ F)
    (f : (Fin m → H) → (Fin m → H) → Fin m → F) (c : F) (r : Bank F m) : Bank F m :=
  { r with
    dst := fun j => r.dst j + c * lowDegreeExtension h
      (fun p => lowDegreeExtension h (fun x => f x p j) r.hist) r.pkt }

/-- Shift the history before entering the descriptor loop. Each descriptor then shifts
its own packet around the same table lookup. The inverse calls occur in reverse order. -/
noncomputable def gate (h : H ↪ F) (α : Fin k ↪ Fˣ)
    (f : Y → (Fin m → H) → (Fin m → H) → Fin m → F)
    (left : F → Bank F m → Bank F m) (right : Y → F → Bank F m → Bank F m) :
    F → Bank F m → Bank F m :=
  layer α left (accumulate fun y => layer α (right y) (lookup h (f y)))

/-- If the child calls translate by the embedded history and the requested packets, the
gate adds the sum at the true inputs. The number of nodes required is independent of
the descriptor count. -/
theorem gate_adds (h : H ↪ F) (α : Fin k ↪ Fˣ) (hD : m * (Fintype.card H - 1) < k)
    (f : Y → (Fin m → H) → (Fin m → H) → Fin m → F)
    {left : F → Bank F m → Bank F m} {right : Y → F → Bank F m → Bank F m}
    {a : Fin m → H} {b : Y → Fin m → H} (hl : Adds left (fun j => h (a j)))
    (hr : ∀ y, Adds (right y) (fun j => h (b y j))) :
    Adds (gate h α f left right) (fun j => ∑ y, f y a (b y) j) := by
  let g := fun y (_ z : Fin m → F) j => lowDegreeExtension h (fun x => f y x (b y) j) z
  have hinner (y : Y) (c : F) (r : Bank F m) :
      layer α (right y) (lookup h (f y)) c r =
        { r with dst := fun j => r.dst j + c * g y r.hist r.pkt j } := by
    rw [layer_effect α (body := lookup h (f y)) (fun z w j => lowDegreeExtension h
      (fun p => lowDegreeExtension h (fun x => f y x p j) z) w) (hr y) (fun _ _ => rfl)]
    simp only [sum_lagrangeZeroWeight_lowDegreeExtension α h _ hD, g]
  intro c r
  rw [gate, layer_effect α (body := accumulate _) (fun z w j => ∑ y, g y z w j) hl
    (accumulate_effect (fun y => layer α (right y) (lookup h (f y))) g hinner)]
  congr 1
  funext j
  congr 2
  simp only [g, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum_lagrangeZeroWeight_lowDegreeExtension α h _ hD]

end Cslib.TapePacket
