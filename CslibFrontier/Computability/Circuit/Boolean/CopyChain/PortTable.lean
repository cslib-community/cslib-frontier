/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.CopyChain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Executable supplying-port tables for copy chains

Give each original pin one copy gate and one free spare label. The original pin reads
port zero of its copy. The copy reads from its predecessor and ignores its second input,
which uses port zero of its dedicated spare. The table lists these three blocks in order.
This is a step toward compiling the SAT circuit wiring in #8457.

## Main results

* `Cslib.getD_copyChainPortTable`: pointwise laws for the three blocks.
* `Cslib.copyChainPortTable_nodup`: valid original sources give a table with no repeated ports.
* `Cslib.computableInPolyTime_copyChainPortTable`: native polynomial-time construction on
  binary labels.
-/

public section

namespace Cslib

/-- The supplying ports for original pins, first copy inputs and second copy inputs, in
three consecutive blocks of equal length. For `k` pins, the copies start at `labels` and
the spares start at `labels + k`. Each entry gives a binary label and its port bit. -/
@[expose] def copyChainPortTable (qs : List ℕ) (labels : ℕ) : List (ℕ × Bool) :=
  let pins := List.range qs.length
  let spareBase := labels + qs.length
  (pins.map fun p => (labels + p, false)) ++
    (pins.map (copyChainPredecessor qs labels) ++
      pins.map fun p => (spareBase + p, false))

/-- Each original pin supplies three table entries, one for itself and two for its copy. -/
theorem length_copyChainPortTable (qs : List ℕ) (labels : ℕ) :
    (copyChainPortTable qs labels).length = 3 * qs.length := by
  simp only [copyChainPortTable, List.length_append, List.length_map, List.length_range]
  omega

/-- Read the original pin's supplying port and the supplying ports of its two copy inputs. -/
theorem getD_copyChainPortTable {qs : List ℕ} (labels : ℕ) {p : ℕ} (hp : p < qs.length)
    (d : ℕ × Bool) :
    (copyChainPortTable qs labels).getD p d = (labels + p, false) ∧
    (copyChainPortTable qs labels).getD (qs.length + p) d = copyChainPredecessor qs labels p ∧
    (copyChainPortTable qs labels).getD (qs.length + (qs.length + p)) d =
      (labels + qs.length + p, false) := by
  dsimp only [copyChainPortTable]
  constructor
  · rw [List.getD_append _ _ _ _ (by simpa using hp)]
    exact List.getD_map_range _ _ hp
  constructor
  · rw [List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
    rw [List.getD_append _ _ _ _ (by simpa using hp)]
    exact List.getD_map_range _ _ hp
  · rw [List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
    exact List.getD_map_range _ _ hp

/-- The table addresses belong to the original labels, copies and spares. -/
theorem fst_lt_of_mem_copyChainPortTable {qs : List ℕ} {labels : ℕ}
    (hqs : ∀ p < qs.length, qs.getD p 0 < labels) {supply : ℕ × Bool}
    (h : supply ∈ copyChainPortTable qs labels) : supply.1 < labels + 2 * qs.length := by
  simp only [copyChainPortTable, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · change labels + p < _
    omega
  · exact (copyChainPredecessor_fst_lt (hqs p hp)).trans (by omega)
  · change labels + qs.length + p < _
    omega

/-- No supplying port is used twice when each listed source is an original label. -/
theorem copyChainPortTable_nodup {qs : List ℕ} {labels : ℕ}
    (hqs : ∀ p < qs.length, qs.getD p 0 < labels) : (copyChainPortTable qs labels).Nodup := by
  dsimp only [copyChainPortTable]
  have hindex (start : ℕ) : Function.Injective (fun p : ℕ => (start + p, false)) :=
    fun _ _ h => Nat.add_left_cancel (congrArg Prod.fst h)
  refine List.nodup_append.mpr ⟨List.nodup_range.map (hindex labels), ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨List.nodup_range.map (copyChainPredecessor_injective qs labels),
      List.nodup_range.map (hindex (labels + qs.length)), ?_⟩
    intro a ha b hb h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hb
    have hlt := copyChainPredecessor_fst_lt (hqs p (List.mem_range.mp hp))
    have he : (copyChainPredecessor qs labels p).1 = labels + qs.length + q := congrArg Prod.fst h
    have hp' := List.mem_range.mp hp
    omega
  · intro a ha b hb h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hb with hfirst | hspare
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hfirst
      unfold copyChainPredecessor at h
      split at h
      · have he : labels + p = qs.getD q 0 := congrArg Prod.fst h
        have hlt := hqs q (List.mem_range.mp hq)
        omega
      · exact Bool.false_ne_true (congrArg Prod.snd h)
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hspare
      have he : labels + p = labels + qs.length + q := congrArg Prod.fst h
      have hp' := List.mem_range.mp hp
      omega

open Turing.MultiTapeTM ComputableInPolyTime

/-- Emit the whole table in native polynomial time. The input contains the framed binary
source labels followed by the binary original-label count. The output is a framed list
of binary supplying labels paired with their port bits. -/
theorem computableInPolyTime_copyChainPortTable :
    ComputableInPolyTime (fun x : List ℕ × ℕ => copyChainPortTable x.1 x.2)
      (encProd (encList encNat) encNat) (encList (encProd encNat encBool)) := by
  let inp := encProd (encList encNat) encNat
  have hqs := fst (encList encNat) encNat
  have hlabels := snd (encList encNat) encNat
  have hpins : ComputableInPolyTime (fun x : List ℕ × ℕ => List.range x.1.length) inp
      (encList encUnary) := by polytime
  have hrowQS := hqs.comp (fst inp encUnary)
  have hrowLabels := hlabels.comp (fst inp encUnary)
  have hrowPin := snd inp encUnary
  have hoffset : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 + p.2, false))
      (encProd encNat encUnary) (encProd encNat encBool) :=
    (binary_add' (fst encNat encUnary) (unary_to_binary.comp (snd encNat encUnary))).prod
      (.const false)
  have hspare := binary_add' hlabels (unary_to_binary.comp ((length_list encNat).comp hqs))
  have horiginal := mapWith hoffset hlabels hpins
  have hfirst := mapWithInput (f := fun x p => copyChainPredecessor x.1 x.2 p)
    hpins (computableInPolyTime_copyChainPredecessor hrowQS hrowLabels hrowPin)
  have hsecond := mapWith hoffset hspare hpins
  polytime [copyChainPortTable]

/-- Two uses of one input have different predecessor ports and distinct spare labels. -/
private example : copyChainPortTable [0, 0] 1 =
    [(1, false), (2, false), (0, false), (1, true), (3, false), (4, false)] := by decide

end Cslib
