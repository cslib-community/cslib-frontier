/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.Macrocell
public import CslibFrontier.Foundations.Geometry.Orthogonal.Separation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Paired ports of a fixed square cell

Each side of `[0,240]²` has two ports, at offsets 110 and 130. Sides are ordered
left, right, bottom, top. Lane zero always has the smaller coordinate; translation
to an adjacent cell preserves the lane. Straight access routes end 20 units inside.

A rotational choice of one of the paired ports on each side gives four proper orthogonal
spokes from the center of the square. Distinct spokes meet only at that center. These are
finite certificates about entire real route supports.

## Main definitions

* `boundaryPort`, `variablePosition`, `accessRoute`: the eight paired accesses.
* `oppositeSide`, `neighbor`: matching sides and adjacent cell displacements.
* `Cslib.Orthogonal.PairedPorts.spokeLane`, `.spokeRoute`: selected ports and two-segment spokes.

## Main results

* `boundaryPort_shared`: adjacent cells share the same port in the same lane.
* `access_disjoint`, `access_boundary_isolation`: continuous access separation.
* `boundary_eq_cases`: equal boundary points in distinct cells determine adjacent opposite
  sides and the same lane.
* `boundary_not_mem_openCell`: a paired boundary belongs to no open grid cell.
* `Cslib.Orthogonal.PairedPorts.spoke_isSimple`, `.spokes_contact`: simplicity and center-only
  contacts.

## References

This fixed geometric interface is original.
These are original integer-coordinate facts about the fixed paired-port interface.
The finite offset star is original.
-/

@[expose] public section

namespace Cslib.Orthogonal.PairedPorts

/-- A side and its lower- or higher-coordinate lane. -/
abbrev Port := Fin 4 × Fin 2

/-- The two lane coordinates. -/
def offset (l : Fin 2) : ℤ := 110 + 20 * (l : ℕ)

/-- Paired boundary ports, in left/right/bottom/top side order. -/
def boundaryPort (s : Fin 4) (l : Fin 2) : Point :=
  if s = 0 then (0, offset l) else if s = 1 then (240, offset l)
    else if s = 2 then (offset l, 0) else (offset l, 240)

/-- The corresponding inner positions on the perimeter of `[20,220]²`. -/
def variablePosition (s : Fin 4) (l : Fin 2) : Point :=
  if s = 0 then (20, offset l) else if s = 1 then (220, offset l)
    else if s = 2 then (offset l, 20) else (offset l, 220)

/-- Straight access from one boundary port to its corresponding inner position. -/
def accessRoute (s : Fin 4) (l : Fin 2) : Route :=
  [boundaryPort s l, variablePosition s l]

/-- Opposite sides of neighboring cells. -/
def oppositeSide (s : Fin 4) : Fin 4 :=
  if s = 0 then 1 else if s = 1 then 0 else if s = 2 then 3 else 2

/-- Displacement to the neighboring cell on the indicated side. -/
def neighbor (s : Fin 4) : Point :=
  if s = 0 then (-1, 0) else if s = 1 then (1, 0)
    else if s = 2 then (0, -1) else (0, 1)

/-- Taking the opposite side twice recovers the original side. -/
theorem oppositeSide_involutive : Function.Involutive oppositeSide := by
  change ∀ s, oppositeSide (oppositeSide s) = s
  decide +kernel

/-- Adjacent cells match ports without reversing the lane. -/
theorem boundaryPort_shared (p : Point) (s : Fin 4) (l : Fin 2) :
    cellOrigin 120 p + boundaryPort s l =
      cellOrigin 120 (p + neighbor s) + boundaryPort (oppositeSide s) l := by
  fin_cases s <;> fin_cases l <;> ext <;>
    simp [cellOrigin, boundaryPort, oppositeSide, neighbor, offset] <;> ring

/-- All eight boundary positions are distinct. -/
theorem boundaryPort_injective : Function.Injective (fun p : Port => boundaryPort p.1 p.2) := by
  decide +kernel

/-- All eight inner positions are distinct. -/
theorem variablePosition_injective :
    Function.Injective (fun p : Port => variablePosition p.1 p.2) := by decide +kernel

/-- Every inner position lies in the smaller core square. -/
theorem variable_bounds : ∀ s l,
    20 ≤ (variablePosition s l).1 ∧ (variablePosition s l).1 ≤ 220 ∧
      20 ≤ (variablePosition s l).2 ∧ (variablePosition s l).2 ≤ 220 := by decide +kernel

/-- Every access is orthogonal, with its prescribed boundary and inner endpoints. -/
theorem access_endpoints : ∀ s l, IsOrthogonal (accessRoute s l) ∧
    (accessRoute s l).head? = some (boundaryPort s l) ∧
      (accessRoute s l).getLast? = some (variablePosition s l) := by decide +kernel

/-- Every access is simple over its full real support. -/
theorem access_isSimple (s : Fin 4) (l : Fin 2) : IsSimple (accessRoute s l) := by
  constructor
  · fin_cases s <;> fin_cases l <;> decide
  · intro a ha b hb hne
    have ht : (accessRoute s l).consecutivePairs =
        [(boundaryPort s l, variablePosition s l)] := rfl
    rw [ht, List.mem_singleton] at ha hb
    exact False.elim (hne (ha.trans hb.symm))

/-- Each access has one segment and 20 units of Manhattan length. -/
theorem access_route_sizes : ∀ s l, (accessRoute s l).consecutivePairs.length = 1 ∧
    wireLength (accessRoute s l) = 20 := by decide +kernel

/-- Finite certificate separating every pair of distinct accesses. -/
theorem access_disjoint_check : ∀ p q : Port, p ≠ q →
    routeContactCheck [] (accessRoute p.1 p.2) (accessRoute q.1 q.2) = true := by decide +kernel

/-- Distinct accesses have disjoint full real supports. -/
theorem access_disjoint {p q : Port} (h : p ≠ q) :
    Disjoint (support (accessRoute p.1 p.2)) (support (accessRoute q.1 q.2)) :=
  disjoint_support_of_routeContactCheck (access_disjoint_check p q h)

/-- An access stays in the cell and touches its boundary only at the designated port. -/
theorem access_boundary_isolation {s : Fin 4} {l : Fin 2} {p : ℝ × ℝ}
    (hp : p ∈ support (accessRoute s l)) :
    0 ≤ p.1 ∧ p.1 ≤ 240 ∧ 0 ≤ p.2 ∧ p.2 ≤ 240 ∧
      (p.1 = 0 ∨ p.1 = 240 ∨ p.2 = 0 ∨ p.2 = 240 → p = realPoint (boundaryPort s l)) := by
  unfold accessRoute at hp
  rw [mem_support_pair] at hp
  fin_cases s <;> fin_cases l <;>
    simp only [boundaryPort, variablePosition, offset, Orthogonal.segment, realPoint] at hp ⊢
  all_goals
    norm_num [mem_horizontal, mem_vertical, Set.mem_uIcc] at hp ⊢
    rcases hp with ⟨heq, hlo, hhi⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    intro h
    rcases h with h | h | h | h <;> apply Prod.ext <;> norm_num <;> linarith

end Cslib.Orthogonal.PairedPorts

/-! ### Matching paired boundaries of grid cells -/

namespace Cslib.Orthogonal.PairedPorts

/-- Equal boundary points in distinct cells identify the lane and opposite adjacent sides. -/
theorem boundary_eq_cases {c d : Point} {s t : Fin 4} {l k : Fin 2}
    (hcd : c ≠ d)
    (h : cellOrigin 120 c + boundaryPort s l = cellOrigin 120 d + boundaryPort t k) :
    l = k ∧ d = c + neighbor s ∧ t = oppositeSide s := by
  rcases c with ⟨cx, cy⟩
  rcases d with ⟨dx, dy⟩
  have hcd' : ¬ (cx = dx ∧ cy = dy) := fun h => hcd (Prod.ext h.1 h.2)
  fin_cases s <;> fin_cases t <;> fin_cases l <;> fin_cases k <;>
    norm_num [cellOrigin, boundaryPort, offset, neighbor, oppositeSide, Prod.ext_iff] at h ⊢ <;>
    omega

/-- Each translated paired boundary belongs to its own closed cell. -/
theorem boundary_mem_closedCell (c : Point) (s : Fin 4) (l : Fin 2) :
    realPoint (cellOrigin 120 c + boundaryPort s l) ∈ closedCell 120 c := by
  rw [realPoint_add, add_comm, mem_closedCell_add_origin_iff]
  fin_cases s <;> fin_cases l <;> norm_num [boundaryPort, offset, realPoint]

/-- A translated paired boundary lies outside every open grid cell. -/
theorem boundary_not_mem_openCell (c d : Point) (s : Fin 4) (l : Fin 2) :
    realPoint (cellOrigin 120 c + boundaryPort s l) ∉ openCell 120 d := by
  intro hp
  have hdc := cell_eq_of_mem_open_closed (by decide) hp (boundary_mem_closedCell c s l)
  subst d
  rw [realPoint_add, add_comm, mem_openCell_add_origin_iff] at hp
  fin_cases s <;> fin_cases l <;> norm_num [boundaryPort, offset, realPoint] at hp

end Cslib.Orthogonal.PairedPorts

/-! ### Four disjoint offset spokes -/

namespace Cslib.Orthogonal.PairedPorts

/-- One selected lane on each side, in rotational order around the center. -/
def spokeLane (s : Fin 4) : Fin 2 := if s = 1 ∨ s = 2 then 1 else 0

/-- A spoke first travels toward its bend and then toward its selected boundary point. -/
def spokeElbow (s : Fin 4) : Point :=
  match s with
  | 0 => (120, 110)
  | 1 => (120, 130)
  | 2 => (130, 120)
  | _ => (110, 120)

/-- A two-segment route from the center to the selected side port. -/
def spokeRoute (s : Fin 4) : Route :=
  [(120, 120), spokeElbow s, boundaryPort s (spokeLane s)]

/-- Every spoke is proper and orthogonal with its prescribed endpoints. -/
theorem spoke_endpoints : ∀ s, IsOrthogonal (spokeRoute s) ∧
    (spokeRoute s).head? = some (120, 120) ∧
      (spokeRoute s).getLast? = some (boundaryPort s (spokeLane s)) := by decide +kernel

/-- The two segments of a spoke meet only at their shared bend. -/
theorem spoke_bend_check : ∀ s,
    segmentContactCheck [spokeElbow s] (120, 120) (spokeElbow s)
      (spokeElbow s) (boundaryPort s (spokeLane s)) = true := by decide +kernel

/-- Each spoke is simple over its full real support. -/
theorem spoke_isSimple (s : Fin 4) : IsSimple (spokeRoute s) := by
  have hcontact : EndpointContacts (120, 120) (spokeElbow s) (spokeElbow s)
      (boundaryPort s (spokeLane s)) := by
    intro p hp hq
    obtain ⟨q, hq, heq⟩ := segmentContactCheck_sound (spoke_bend_check s) hp hq
    have hqb := List.mem_singleton.mp hq
    exact ⟨Or.inr (hqb ▸ heq), Or.inl (hqb ▸ heq)⟩
  refine ⟨?_, ?_⟩
  · fin_cases s <;> decide
  · intro e he f hf hne
    simp only [spokeRoute, List.consecutivePairs, List.tail_cons, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    · exact False.elim (hne rfl)
    · exact hcontact
    · exact hcontact.symm
    · exact False.elim (hne rfl)

/-- Distinct spokes have only the center as an allowed continuous contact. -/
theorem spokes_contact_check : ∀ s t : Fin 4, s ≠ t →
    routeContactCheck [(120, 120)] (spokeRoute s) (spokeRoute t) = true := by decide +kernel

/-- Every real intersection of distinct spokes is their common center. -/
theorem spokes_contact {s t : Fin 4} (hst : s ≠ t) {p : ℝ × ℝ}
    (hp : p ∈ support (spokeRoute s)) (hq : p ∈ support (spokeRoute t)) :
    p = realPoint (120, 120) := by
  obtain ⟨q, hq, hpq⟩ := routeContactCheck_sound (spokes_contact_check s t hst) hp hq
  exact (List.mem_singleton.mp hq) ▸ hpq

end Cslib.Orthogonal.PairedPorts
