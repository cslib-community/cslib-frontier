/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.ArrayFill

/-!
# Layered residual-graph breadth-first search

The Edmonds–Karp and minimum-separator solvers compose these search steps. `visitNeighbor` consults
the solver's residual capacity reader. `visitVertex`, `visitLayer` and `search` each take the
preceding step as an argument so the solver can reuse its Word-RAM realization.
`ResidualBfs.search_spec` proves that this composition records residual distances and
predecessor edges when the reader returns the residual capacities without changing memory
and the contiguous distance range ends at or before the start of the predecessor range.
-/

public section

namespace Cslib.Algorithms.WordRAM.ResidualBfs

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientResult_pure)

variable {Ctx : Type}
variable (size : Ctx → ℕ) (distAddr predAddr : Ctx → ℕ → ℕ)
variable (readCap : (Ctx × ℕ) × ℕ → Memory.Prog ℕ)

/-- Visit a candidate neighbor of the current vertex. -/
@[expose] def visitNeighbor (d : ((Ctx × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((c, layer), u), v) := d
  let dv ← Memory.read (distAddr c v)
  let rc ← readCap ((c, u), v)
  if dv = size c ∧ 0 < rc then
    Memory.write (distAddr c v) (layer + 1)
    Memory.write (predAddr c v) u
    pure (v + 1)
  else
    pure (v + 1)

/-- When the vertex is on the current layer, iterate the supplied neighbor step from index zero. -/
@[expose] def visitVertex (neighbor : ((Ctx × ℕ) × ℕ) × ℕ → Memory.Prog ℕ)
    (d : (Ctx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((c, layer), u) := d
  let du ← Memory.read (distAddr c u)
  if du = layer then
    let _ ← iterate neighbor ((c, layer), u) (size c) 0
    pure (u + 1)
  else
    pure (u + 1)

/-- Iterate the supplied vertex step `size c` times, starting at vertex zero, and advance the layer.
The initial read pays for the layer-loop control in the Word-RAM realization. -/
@[expose] def visitLayer (vertex : (Ctx × ℕ) × ℕ → Memory.Prog ℕ)
    (d : Ctx × ℕ) : Memory.Prog ℕ := do
  let (c, layer) := d
  let _ ← Memory.read 0
  let _ ← iterate vertex (c, layer) (size c) 0
  pure (layer + 1)

/-- Fill the contiguous distance range starting at `distAddr c 0` with the sentinel `size c`,
set the source's distance and predecessor, then run the supplied layer step `size c - 1` times. -/
@[expose] def search (layer : Ctx × ℕ → Memory.Prog ℕ)
    (d : Ctx × ℕ) : Memory.Prog Unit := do
  let (c, src) := d
  fillConstProg (distAddr c 0) (size c) (size c)
  Memory.write (distAddr c src) 0
  Memory.write (predAddr c src) src
  let _ ← iterate layer c (size c - 1) 0
  pure ()

/-- `visitNeighbor` always returns the next neighbor index `d.2 + 1`. -/
theorem clientResult_visitNeighbor (d : ((Ctx × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (visitNeighbor size distAddr predAddr readCap d) = d.2 + 1 := by
  unfold visitNeighbor
  rw [clientResult_bind_read, clientResult_bind]
  split_ifs <;> simp only [clientResult_bind_write, clientResult_pure]

/-- `visitVertex` always returns the next vertex index `d.2 + 1`. -/
theorem clientResult_visitVertex (neighbor : ((Ctx × ℕ) × ℕ) × ℕ → Memory.Prog ℕ)
    (d : (Ctx × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (visitVertex size distAddr neighbor d) = d.2 + 1 := by
  unfold visitVertex
  rw [clientResult_bind_read]
  split_ifs <;> simp only [clientResult_bind, clientResult_pure]

/-- `visitLayer` always returns the next layer index `d.2 + 1`. -/
theorem clientResult_visitLayer (vertex : (Ctx × ℕ) × ℕ → Memory.Prog ℕ)
    (d : Ctx × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (visitLayer size vertex d) = d.2 + 1 := by
  unfold visitLayer
  rw [clientResult_bind_read, clientResult_bind, clientResult_pure]

/-- `search` preserves any address outside the distance fill, all distance and predecessor cells,
and every address preserved by `readCap`. -/
theorem preservesAt_search {a : ℕ} {c : Ctx} {src : ℕ}
    (hsrc : src < size c)
    (hfill : a < distAddr c 0 ∨ distAddr c 0 + size c ≤ a)
    (hdist : ∀ v < size c, a ≠ distAddr c v)
    (hpred : ∀ v < size c, a ≠ predAddr c v)
    (hread : ∀ u < size c, ∀ v < size c, PreservesAt a (readCap ((c, u), v))) :
    PreservesAt a (search size distAddr predAddr
      (visitLayer size (visitVertex size distAddr
        (visitNeighbor size distAddr predAddr readCap))) (c, src)) := by
  refine preservesAt_bind (preservesAt_fillConstProg hfill) fun _ =>
    preservesAt_bind (preservesAt_write _ (hdist src hsrc)) fun _ =>
    preservesAt_bind (preservesAt_write _ (hpred src hsrc)) fun _ =>
    preservesAt_bind (preservesAt_iterate_nat fun _ _ => ⟨?_, fun _ => clientResult_visitLayer ..⟩)
      fun _ => preservesAt_pure _ _
  refine preservesAt_bind (preservesAt_read _ _) fun _ =>
    preservesAt_bind
      (preservesAt_iterate_nat fun u hu => ⟨?_, fun _ => clientResult_visitVertex ..⟩)
      fun _ => preservesAt_pure _ _
  refine preservesAt_bind (preservesAt_read _ _) fun _ =>
    preservesAt_ite _ ?_ (preservesAt_pure _ _)
  refine preservesAt_bind
    (preservesAt_iterate_nat fun v hv => ⟨?_, fun _ => clientResult_visitNeighbor ..⟩)
    fun _ => preservesAt_pure _ _
  refine preservesAt_bind (preservesAt_read _ _) fun _ =>
    preservesAt_bind (hread u hu v hv) fun _ =>
    preservesAt_ite _ ?_ (preservesAt_pure _ _)
  exact preservesAt_bind (preservesAt_write _ (hdist v hv)) fun _ =>
    preservesAt_bind (preservesAt_write _ (hpred v hv)) fun _ => preservesAt_pure _ _

/-- `search` produces a valid Word-RAM history under any monotone memory invariant `Inv` that
keeps `readCap` valid, provided the distance and predecessor cells lie below `s.frontier`. -/
theorem validHistory_search {w : ℕ} {Inv : Memory.State → Prop} [MonotoneMemInv w Inv]
    {c : Ctx} {src : ℕ} {s : Memory.State} (hs : Inv s)
    (hsrc : src < size c) (hsize : Fits w (size c))
    (hfill : distAddr c 0 + size c ≤ s.frontier)
    (hdist : ∀ v < size c, distAddr c v < s.frontier)
    (hpred : ∀ v < size c, predAddr c v < s.frontier)
    (hread : ∀ u < size c, ∀ v < size c, ∀ t, Inv t →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (readCap ((c, u), v)))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (search size distAddr predAddr
        (visitLayer size (visitVertex size distAddr
          (visitNeighbor size distAddr predAddr readCap))) (c, src))) := by
  let Inv' : Memory.State → Prop := fun t => Inv t ∧ s.frontier ≤ t.frontier
  have hs' : Inv' s := ⟨hs, le_rfl⟩
  have hfill_vh : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillConstProg (distAddr c 0) (size c) (size c))) :=
    validHistory_iterate_nat_bind (Inv := fun t => distAddr c 0 + size c ≤ t.frontier) hfill
      (fun idx hidx _ ht =>
        ⟨validHistory_write_bind (by omega) hsize (validHistory_pure _ _ _), rfl⟩)
      fun _ _ _ => validHistory_pure _ _ _
  refine validHistory_bind_inv hs' hfill_vh fun _ t1 ht1 =>
    validHistory_bind_inv ht1
      (validHistory_write ((hdist src hsrc).trans_le ht1.2) (fits_zero w)) fun _ t2 ht2 =>
    validHistory_bind_inv ht2
      (validHistory_write ((hpred src hsrc).trans_le ht2.2) (hsize.of_le hsrc.le)) fun _ t3 ht3 =>
    validHistory_iterate_nat_bind ht3 (fun layer hlayer t ht => ⟨?_, clientResult_visitLayer ..⟩)
      fun _ _ _ => validHistory_pure _ _ _
  refine validHistory_read_bind
    (Nat.lt_of_le_of_lt (Nat.zero_le _) ((hdist src hsrc).trans_le ht.2))
    (validHistory_iterate_nat_bind ht (fun u hu t' ht' => ⟨?_, clientResult_visitVertex ..⟩)
      fun _ _ _ => validHistory_pure _ _ _)
  refine validHistory_read_bind ((hdist u hu).trans_le ht'.2)
    (validHistory_ite (fun _ => ?_) fun _ => validHistory_pure _ _ _)
  refine validHistory_iterate_nat_bind ht'
    (fun v hv t'' ht'' => ⟨?_, clientResult_visitNeighbor ..⟩)
    fun _ _ _ => validHistory_pure _ _ _
  refine validHistory_read_bind ((hdist v hv).trans_le ht''.2)
    (validHistory_bind_inv ht'' (hread u hu v hv t'' ht''.1) fun _ t3 ht3 =>
      validHistory_ite (fun _ =>
        validHistory_bind_inv ht3
          (validHistory_write ((hdist v hv).trans_le ht3.2) (hsize.of_le (by omega)))
          fun _ t4 ht4 =>
          validHistory_write_bind ((hpred v hv).trans_le ht4.2) (hsize.of_le hu.le)
            (validHistory_pure _ _ _))
        fun _ => validHistory_pure _ _ _)

end Cslib.Algorithms.WordRAM.ResidualBfs
