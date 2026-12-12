/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Direct
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Routing
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Infix

/-!
# Installing the routed literal and variable couplings

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikRouted.lean.
-/

@[expose] public section

namespace Cslib.Complexity.Plesnik.Layout

variable {A V : Type} {m n r k : ℕ}
open SlotGraph Base

/-- The ordered, disjoint lane pairs crossing in each relay column. -/
def scheduleLayers (F : Formula n) : List (List Nat) :=
  layers (occurrences F) (grouped F)

/-- Bottom-to-top order of the occurrence wires after the first k columns. -/
def orderAt (F : Formula n) (k : Nat) : List (Occurrence F) :=
  route ((scheduleLayers F).take k).flatten (occurrences F)

/-- The first column reads literals in clause order, with three consecutive lanes per clause. -/
theorem orderAt_initial_lane (F : Formula n) (c : Fin F.length) (literal : Fin 3) :
    (orderAt F 0)[3 * c.val + literal.val]? = some (c, literal) := by
  let clauses := List.finRange F.length
  let block (j : Fin F.length) := (List.finRange 3).map fun k => (j, k)
  have hc : c.val < clauses.length := by simp [clauses]
  have hl : literal.val < (block clauses[c.val]).length := by simp [block]
  have hi : ((clauses.take c.val).flatMap block).length = 3 * c.val := by
    rw [List.length_flatMap]
    have h : (clauses.take c.val).length = c.val := by
      simp [List.length_take, Nat.min_eq_left hc.le]
    simp only [block, List.length_map, List.length_finRange, List.map_const', h]
    simp [Nat.mul_comm]
  change (clauses.flatMap block)[3 * c.val + literal.val]? = _
  rw [← hi, List.getElem?_eq_getElem (List.flatMap_prefix_add_lt clauses block hc hl),
    List.getElem_flatMap_prefix_add clauses block hc hl]
  simp only [clauses, block, List.getElem_map, List.getElem_finRange, Option.some.injEq]
  exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)

/-- The number of relay columns in the parallel layout. -/
def columns (F : Formula n) : Nat := (scheduleLayers F).length

theorem columns_eq (F : Formula n) : columns F = 2 * (3 * F.length) + 1 := by
  simp [columns, scheduleLayers, length_layers, occurrences, List.length_flatMap,
    List.map_const', Nat.mul_comm]

theorem final_order (F : Formula n) : orderAt F (columns F) = grouped F := by
  rw [orderAt, columns, List.take_length]
  exact route_layers (grouped_perm F).symm

private theorem order_all (F : Formula n) (k : Nat) (o : Occurrence F) : o ∈ orderAt F k :=
  (route_perm _ _).mem_iff.mpr (occurrences_all F o)

private theorem order_len (F : Formula n) (k : Nat) : (orderAt F k).length = 3 * F.length := by
  rw [orderAt, (route_perm _ _).length_eq]
  simp [occurrences, List.length_flatMap, List.map_const', Nat.mul_comm]

/-- The pieces of the installed relay column in bottom-to-top order. -/
def column (F : Formula n) (j : Fin (columns F)) : List (ColumnPiece (Occurrence F)) :=
  columnPieces ((scheduleLayers F)[j.val]?.getD []) (orderAt F j.val)

/-- Reading the input and output ports of the installed pieces gives the two adjacent lane
orders. In particular, the output order agrees with the input order of the next column. -/
theorem column_ports (F : Formula n) (j : Fin (columns F)) :
    (column F j).flatMap ColumnPiece.before = orderAt F j.val ∧
      (column F j).flatMap ColumnPiece.after = orderAt F (j.val + 1) := by
  have hj : j.val < (scheduleLayers F).length := j.isLt
  have hget : (scheduleLayers F)[j.val]?.getD [] = (scheduleLayers F)[j.val] := by
    simp only [List.getElem?_eq_getElem hj, Option.getD_some]
  have hs := layer_valid (grouped_perm F).symm (List.getElem_mem hj)
  refine ⟨columnPieces_before _ _, ?_⟩
  have hlen : (orderAt F j.val).length = (occurrences F).length :=
    (route_perm _ _).length_eq
  rw [column, hget, columnPieces_after _ _ (by rw [hlen]; exact hs.1) hs.2]
  simp only [orderAt, List.take_succ_eq_append_getElem hj, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, route_append]

/-- The lane index at which piece `i` starts. The prefix counts one lane for a straight
piece and two for a crossing. -/
def columnLane (F : Formula n) (j : Fin (columns F)) (i : ℕ) : ℕ :=
  (((column F j).take i).flatMap ColumnPiece.before).length

/-- The entire piece occupies the half-open interval from `columnLane F j i` to the next
piece's starting lane. -/
theorem columnLane_succ (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) :
    columnLane F j (i.val + 1) = columnLane F j i.val + ((column F j)[i.val].before).length := by
  rw [columnLane, List.take_succ_eq_append_getElem i.isLt]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, columnLane]

/-- Ordered pieces occupy disjoint lane intervals. -/
theorem columnLane_separate (F : Formula n) (j : Fin (columns F))
    (i k : Fin (column F j).length) (h : i < k) :
    columnLane F j i.val + ((column F j)[i.val].before).length ≤ columnLane F j k.val := by
  rw [← columnLane_succ]
  exact ((List.take_prefix_take_left (Nat.succ_le_of_lt h)).sublist.flatMap _).length_le

/-- Every piece finishes within the fixed number of literal lanes. -/
theorem columnLane_end_le (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) :
    columnLane F j i.val + ((column F j)[i.val].before).length ≤ 3 * F.length := by
  rw [← columnLane_succ, ← order_len F j.val, ← (column_ports F j).1]
  exact ((List.take_prefix _ _).sublist.flatMap _).length_le

/-- The absolute lane index of a tile port selects the same occurrence in the layer order. -/
theorem column_ports_at (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length) :
    let k := columnLane F j i.val + lane.val
    (orderAt F j.val)[k]? = ((column F j)[i.val].before)[lane.val]? ∧
      (orderAt F (j.val + 1))[k]? = ((column F j)[i.val].after)[lane.val]? := by
  let ps := column F j
  have same (p : ColumnPiece (Occurrence F)) : p.after.length = p.before.length := by
    cases p <;> rfl
  have offsets (xs : List (ColumnPiece (Occurrence F))) :
      (xs.flatMap ColumnPiece.after).length = (xs.flatMap ColumnPiece.before).length := by
    simp only [List.length_flatMap, List.map_congr_left (fun p _ => same p)]
  have port (f : ColumnPiece (Occurrence F) → List (Occurrence F))
      (hoffset : ((ps.take i.val).flatMap f).length = columnLane F j i.val)
      (hfit : lane.val < (f ps[i.val]).length) :
      (ps.flatMap f)[columnLane F j i.val + lane.val]? = (f ps[i.val])[lane.val]? := by
    rw [← hoffset, List.getElem?_eq_getElem (List.flatMap_prefix_add_lt ps f i.isLt hfit),
      List.getElem?_eq_getElem hfit, List.getElem_flatMap_prefix_add]
  exact ⟨(column_ports F j).1 ▸ port ColumnPiece.before rfl lane.isLt,
    (column_ports F j).2 ▸ port ColumnPiece.after (offsets _) (by simpa only [same] using lane.isLt)⟩

/-- The odd number of relay columns ends with a downward traversal. Stations are listed in
    the host cycle's actual order: first column top-to-bottom, next
    bottom-to-top, continuing in alternation. -/
def serpent (F : Formula n) (j : Fin (columns F)) :=
  if j.val % 2 = 0 then (orderAt F (j.val + 1)).reverse else orderAt F (j.val + 1)

def relayNames (F : Formula n) : List (Fin (columns F) × Occurrence F) :=
  (List.finRange (columns F)).flatMap (fun j => (serpent F j).map (j,·))

theorem relay_count (F : Formula n) : (relayNames F).length = columns F * (3 * F.length) := by
  have row (j) : (serpent F j).length = 3 * F.length := by
    dsimp [serpent];split <;> simp [order_len]
  simp [relayNames, List.length_flatMap, row, List.map_const', Nat.mul_comm]

abbrev Name (F : Formula n) := Base.Branch F.length (relayNames F).length n

private theorem lookup_idx {A : Type} [BEq A] [LawfulBEq A] {a : A} {xs : List A} (mem : a ∈ xs) :
    xs[xs.idxOf a]? = some a := by
  classical
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : x = a
    · subst x;simp
    · simpa [List.idxOf_cons, beq_eq_false_iff_ne.mpr eq] using ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))

def relayId (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) : Fin (relayNames F).length :=
  ⟨(relayNames F).idxOf (j, o), List.idxOf_lt_length_of_mem (List.mem_flatMap.mpr
    ⟨j, List.mem_ofFn.mpr ⟨_, rfl⟩, List.mem_map.mpr ⟨o, by unfold serpent;split <;> simp [order_all], rfl⟩⟩)⟩

theorem relay_lookup (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) :
    (relayNames F)[(relayId F j o).val] = (j, o) := by
  apply Option.some.inj
  rw [←List.getElem?_eq_getElem (l := relayNames F) (h := (relayId F j o).isLt)]
  change (relayNames F)[(relayNames F).idxOf (j, o)]? = some (j, o)
  apply lookup_idx
  apply List.mem_flatMap.mpr
  exact ⟨j, List.mem_ofFn.mpr ⟨_, rfl⟩, List.mem_map.mpr ⟨o, by unfold serpent;split <;> simp [order_all], rfl⟩⟩

def prior (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) : Name F :=
  if h:j.val = 0 then .literal o.1 o.2 else .relay (relayId F ⟨j.val-1, by omega⟩ o)

def lastCol (F : Formula n) : Fin (columns F) := ⟨columns F-1, by rw [columns_eq]; omega⟩

def spanLink (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) : Coupling (Name F) :=
  ((prior F j o, false), (.relay (relayId F j o), true))

def fanLink (F : Formula n) (o : Occurrence F) : Coupling (Name F) :=
  ((.relay (relayId F (lastCol F) o), false), (.variable (target F o).1 (target F o).2, true))

/-- Convert one column piece into a single XOR or a crossing of two XORs. -/
def pieceOp (flipUpper : Bool) (join : A → Coupling V) : ColumnPiece A → Patch V
  | .straight a => .single (join a)
  | .crossing a b => .crossing (join a) (if flipUpper then (join b).swap else join b)

/-- Install a patch for each straight or crossing piece of the column. -/
def slabOps (flipUpper : Bool) (join : A → Coupling V) (ks : List Nat) (xs : List A) :
    List (Patch V) :=
  (columnPieces ks xs).map (pieceOp flipUpper join)

/-- A patch property that holds on each piece exactly when it holds on the incoming lanes
lifts to the whole column. -/
theorem forall_slabOps_iff (flip : Bool) (join : A → Coupling V) (ks : List Nat) (xs : List A)
    {P : Patch V → Prop} {Q : A → Prop}
    (h : ∀ piece, P (pieceOp flip join piece) ↔ ∀ a ∈ piece.before, Q a) :
    (∀ op ∈ slabOps flip join ks xs, P op) ↔ ∀ a ∈ xs, Q a := by
  simp only [slabOps, List.forall_mem_map, h, ← List.forall_mem_flatMap, columnPieces_before]

private theorem flip_agrees {p : V → Bool} (c : Coupling V) :
    agrees p c.swap ↔ agrees p c := by
  unfold agrees
  by_cases a : selected p c.1 <;> by_cases b : selected p c.2 <;> simp [a, b]

private theorem slab_sem {p : V → Bool} (flip : Bool) (join : A → Coupling V)
    (ks : List Nat) (xs : List A) :
    (∀ op ∈ slabOps flip join ks xs, op.Satisfied p) ↔ ∀ a ∈ xs, agrees p (join a) := by
  apply forall_slabOps_iff
  intro piece
  cases piece <;> cases flip <;> simp [pieceOp, Patch.Satisfied, ColumnPiece.before, flip_agrees]

private theorem slab_valid (flip : Bool) (join : A → Coupling V)
    (different : ∀ a, (join a).1 ≠ (join a).2) (ks : List Nat) (xs : List A) :
    ∀ op ∈ slabOps flip join ks xs, op.Valid := by
  intro op hop
  obtain ⟨piece, _, rfl⟩ := List.mem_map.mp hop
  cases piece <;> exact different _

/-- Attach slabs in left-to-right order. Each slab processes the occurrence
    lanes bottom-to-top. Install the final fan in reverse target bucket order:
    each newly inserted connector touches the shared variable slot immediately
    after its source, so the exposed fan ports end up in forward vertical order.
    Finish with the variable complement lines and the fresh pair's line. -/
def routedProgram (F : Formula n) : List (Patch (Name F)) :=
  ((List.finRange (columns F)).flatMap fun j =>
    slabOps (j.val % 2 == 0) (spanLink F j) ((scheduleLayers F)[j.val]?.getD []) (orderAt F j.val)) ++
    ((grouped F).reverse.map fun o => .single (fanLink F o)) ++
    ((List.finRange n).map fun x => .single (variableLink x)) ++ [.single spareLink]

theorem routed_valid (F : Formula n) : ∀ op ∈ routedProgram F, op.Valid := by
  intro op stored
  simp only [routedProgram, List.mem_append, List.mem_map, List.mem_singleton, List.mem_flatMap] at stored
  rcases stored with ((⟨j, _, sj⟩|⟨_, _, rfl⟩)|⟨_, _, rfl⟩)|rfl
  · exact slab_valid _ _ (fun o eq => Bool.noConfusion (congrArg Prod.snd eq)) _ _ op sj
  all_goals intro eq; cases eq

private theorem opposite_slot (p : A → Bool) (u v : A) :
    agrees p ((u, false), (v, true)) ↔ p u = p v := by
  dsimp [agrees, selected]
  cases p u <;> cases p v <;> decide

def RoutedLinks (F : Formula n) (p : Name F → Bool) : Prop :=
  (∀ j o, p (prior F j o) = p (.relay (relayId F j o))) ∧
  (∀ o, p (.relay (relayId F (lastCol F) o)) = p (.variable (target F o).1 (target F o).2)) ∧ VarConsistency p

theorem program_checks (F : Formula n) (p : Name F → Bool) :
    (∀ op ∈ routedProgram F, op.Satisfied p) ↔ RoutedLinks F p := by
  simp only [routedProgram, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton,
    List.forall_mem_flatMap]
  have bridge (j : Fin (columns F)) : (∀ op ∈ slabOps (j.val % 2 == 0) (spanLink F j) ((scheduleLayers F)[j.val]?.getD []) (orderAt F j.val), op.Satisfied p)
      ↔ ∀ o ∈ orderAt F j.val, p (prior F j o) = p (.relay (relayId F j o)) := by
    rw [slab_sem]; simp only [spanLink, opposite_slot]
  constructor
  · rintro ⟨⟨⟨slab, fan⟩, var⟩, dummy⟩
    refine ⟨fun j o => (bridge j).mp (slab j (List.mem_ofFn.mpr ⟨_, rfl⟩)) o (order_all F _ _),
      fun o => (opposite_slot _ _ _).mp (fan o (List.mem_reverse.mpr ((grouped_perm F).mem_iff.mpr (occurrences_all F o)))),
      fun x => (variable_link_iff _ _).mp (var x (List.mem_ofFn.mpr ⟨_, rfl⟩)), (spare_link_iff _).mp dummy⟩
  · rintro ⟨slab, fan, var, dummy⟩
    exact ⟨⟨⟨fun j _ => (bridge j).mpr (fun o _ => slab j o), fun o _ => (opposite_slot _ _ _).mpr (fan o)⟩,
        fun x _ => (variable_link_iff _ _).mpr (var x)⟩, (spare_link_iff _).mpr dummy⟩

theorem routed_modes (F : Formula n) :
    (∃ p : Name F → Bool, ClausesHold p ∧ RoutedLinks F p) ↔ ∃ v, satisfies v F := by
  rw [←formula_modes F (relayNames F).length]
  constructor
  · rintro ⟨p, h, slab, fan, var⟩
    have carry (k : Nat) (hk : k < columns F) (o : Occurrence F) :
        p (.literal o.1 o.2) = p (.relay (relayId F ⟨k, hk⟩ o)) := by
      induction k with
      | zero => simpa [prior] using slab ⟨0, hk⟩ o
      | succ k ih =>
        exact (ih (by omega)).trans (by simpa [prior] using slab ⟨k + 1, hk⟩ o)
    exact ⟨p, h, fun o => (carry _ (lastCol F).isLt o).trans (fan o), var⟩
  · rintro ⟨p, h, links, var⟩
    let q : Name F → Bool
      | .relay i => let o := ((relayNames F)[i.val]).2; p (.literal o.1 o.2)
      | x => p x
    have relay (j) (o) : q (.relay (relayId F j o)) = p (.literal o.1 o.2) := by simp [q, relay_lookup]
    refine ⟨q, h,?_,?_, var⟩
    · intro j o
      rw [relay]; unfold prior;split <;> first | rfl | exact relay _ _
    · intro o
      exact (relay _ o).trans (links o)

def routedGraph (F : Formula n) := patchProgram (base F.length (relayNames F).length n) vertex (routedProgram F)

theorem routed_hamiltonian (F : Formula n) :
    Tour.HamiltonianCycle (routedGraph F).graph.adj (routedGraph F).graph.root ↔ ∃ v, satisfies v F := by
  exact (graph_iff_modes (m := F.length) (r := (relayNames F).length) (n := n) (routedProgram F) (routed_valid F)).trans
    ((exists_congr (fun p => and_congr_right (fun _ => program_checks F p))).trans (routed_modes F))

end Cslib.Complexity.Plesnik.Layout
