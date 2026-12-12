/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Numbering

/-!
# Vertex and arc counts for the routed graph

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikSize.lean.
-/

@[expose] public section

namespace Cslib.Complexity.Plesnik

variable {A V : Type} {m n k : ℕ}
open SlotGraph

namespace Layout

private theorem slab_length (mirror : Bool) (join : A → Coupling V)
    (ks : List Nat) (xs : List A) :
    (slabOps mirror join ks xs).length ≤ xs.length := by
  simp only [slabOps, List.length_map]
  calc
    (columnPieces ks xs).length ≤ ((columnPieces ks xs).flatMap ColumnPiece.before).length := by
      induction columnPieces ks xs with
      | nil => simp
      | cons p ps ih =>
        cases p <;> simp [ColumnPiece.before] at * <;> omega
    _ = _ := congrArg List.length (columnPieces_before ks xs)

/-- The number of routed occurrences, with three literal positions per clause. -/
def width (F : Formula n) := 3 * F.length

private theorem occurrence_count (F : Formula n) : (occurrences F).length = width F := by
  simp [occurrences, width, List.length_flatMap, List.map_const', Nat.mul_comm]

theorem program_length (F : Formula n) :
    (routedProgram F).length ≤ columns F * width F + width F + n + 1 := by
  let ops := fun j : Fin (columns F) =>
    slabOps (j.val % 2 == 0) (spanLink F j) ((scheduleLayers F)[j.val]?.getD []) (orderAt F j.val)
  have bound (j) : (ops j).length ≤ width F := by
    have eq : (orderAt F j.val).length = width F := (route_perm _ _).length_eq.trans
      (occurrence_count F)
    rw [←eq];exact slab_length _ _ _ _
  have size (xs : List (Fin (columns F))) : (xs.flatMap ops).length ≤ xs.length * width F := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
      Nat.succ_mul]
                      have := bound a;omega
  have union := size (List.finRange (columns F))
  have targets := (grouped_perm F).length_eq.trans (occurrence_count F)
  simp only [List.length_finRange] at union
  dsimp only [ops] at union
  simp only [routedProgram, List.length_append, List.length_map, List.length_reverse,
    List.length_finRange, targets, List.length_singleton]
  omega

/-- A polynomial in the two explicit input parameters, the number of variable
    names and the number of three-literal clauses. -/
def vertexBound (n m : Nat) :=
  let lanes := 3 * m
  let relays := (2 * lanes + 1) * lanes
  24 * m + 2 * relays + 4 * n + 4 + 56 * (relays + lanes + n + 1)

theorem numbered_vertex_bound (F : Formula n) : (numbering F).size ≤ vertexBound n F.length := by
  have sum (ops : List (Patch (Name F))) : (ops.map Numbering.added).sum ≤ 56 * ops.length := by
    induction ops with
    | nil => simp
    | cons op rest ih => cases op <;> simp [Numbering.added, Nat.mul_succ] <;> omega
  let lanes := 3 * F.length
  let relays := (2 * lanes + 1) * lanes
  have hcols : columns F = 2 * lanes + 1 := columns_eq F
  have hcount : (relayNames F).length = relays :=
    (relay_count F).trans (congrArg (· * lanes) hcols)
  have hlen : (routedProgram F).length ≤ relays + lanes + n + 1 := by
    have h := program_length F
    change (routedProgram F).length ≤ columns F * lanes + lanes + n + 1 at h
    calc
      _ ≤ columns F * lanes + lanes + n + 1 := h
      _ = _ := congrArg (fun c => c * lanes + lanes + n + 1) hcols
  have hsum := (sum _).trans (Nat.mul_le_mul_left 56 hlen)
  change _ ≤ 24 * F.length + 2 * relays + 4 * n + 4 + 56 * (relays + lanes + n + 1)
  rw [exact_size]
  omega

/-- The emitted directed arc list retains the slot, and hence parallel arcs,
    as well as both numeric endpoints. No undecidable graph search is used. -/
def arcs (g : SlotGraph (Fin k)) : List ((Fin k × Bool) × Fin k) :=
  (List.finRange k).flatMap fun u =>
    ([false, true].filter (fun b => g.enabled u b)).map (fun b => ((u, b), g.dest u b))

theorem mem_arcs (g : SlotGraph (Fin k)) (u v : Fin k) (b : Bool) :
    ((u, b), v) ∈ arcs g ↔ g.enabled u b = true ∧ g.dest u b = v := by
  constructor
  · intro mem
    obtain ⟨x, _, more⟩ := List.mem_flatMap.mp mem
    obtain ⟨s, stored, e⟩ := List.mem_map.mp more
    cases e; exact ⟨(List.mem_filter.mp stored).2, rfl⟩
  · rintro ⟨en, rfl⟩
    exact List.mem_flatMap.mpr ⟨u, List.mem_ofFn.mpr ⟨_, rfl⟩,
      List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨by cases b <;> simp, en⟩, rfl⟩⟩

theorem arc_bound (g : SlotGraph (Fin k)) : (arcs g).length ≤ 2 * k := by
  let outgoing := fun u : Fin k => ([false, true].filter (fun b => g.enabled u b)).map (fun b =>
    ((u, b), g.dest u b))
  have bound (xs : List (Fin k)) : (xs.flatMap outgoing).length ≤ 2 * xs.length := by
    induction xs with
    | nil => simp
    | cons u rest ih =>
      have size := List.length_filter_le (fun b => g.enabled u b) [false, true]
      change _ ≤ 2 at size
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ, outgoing,
        List.length_map] at *
      omega
  simpa [arcs, outgoing] using bound (List.finRange k)

theorem output_arc_bound (F : Formula n) : (arcs (numberedGraph F)).length ≤ 2 * vertexBound n
  F.length :=
  Nat.le_trans (arc_bound _) (Nat.mul_le_mul_left 2 (numbered_vertex_bound F))

end Layout
end Cslib.Complexity.Plesnik
