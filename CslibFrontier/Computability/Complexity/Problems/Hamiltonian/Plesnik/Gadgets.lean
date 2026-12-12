/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Paths

/-!
# Directed clause and exclusive-or gadgets

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikGadgets.lean.
-/

@[expose] public section

namespace Cslib.Complexity.Plesnik

variable {k : ℕ}

/-! Directed arc transcriptions from J. Plesník, Information Processing Letters 8
(1979), pp. 200–201, Figs. 2–4, DOI 10.1016/0020-0190(79)90023-1. -/

namespace ExclusiveOr

/-- Figure 4. Top vertices are 0,1,2,3 from left to right. Bottom vertices
    are 4,5,6,7 in the same order. External inputs enter 0 or 7, and external
    outputs leave 3 or 4. -/
def next : Fin 8 → List (Fin 8)
  | 0 => [4] | 1 => [0, 2] | 2 => [6] | 3 => [2]
  | 4 => [5] | 5 => [1] | 6 => [5, 7] | 7 => [3]

/-- Test whether an XOR vertex is one of the two exit vertices. -/
def terminal (v : Fin 8) := v == 3 || v == 4

/-- The spanning path from the top input to the top output of the XOR gadget. -/
def top : List (Fin 8) := [0, 4, 5, 1, 2, 6, 7, 3]
/-- The spanning path from the bottom input to the bottom output of the XOR gadget. -/
def bottom : List (Fin 8) := [7, 3, 2, 6, 5, 1, 0, 4]

/-- Exactly one original directed arc is served. Its two endpoints remain
    paired, and its traversal exhausts the eight internal vertices. -/
theorem exact_paths (p q : List (Fin 8)) :
    TwoCover next terminal 0 7 p q ↔ (p = top ∧ q = []) ∨ (p = [] ∧ q = bottom) := by
  rw [← mem_twoCovers, show twoCovers next terminal 0 7 = [([], bottom), (top,[])] by decide]
  simp [and_comm, or_comm]

end ExclusiveOr

namespace ThreeOr

/-- Figure 2. Number levels from bottom to top. In each level of eight,
    offsets 0 and 1 are the two ends of the old double arc, 2 and 3 are
    bottom and top in the right column, 4 and 5 in the middle column,
    and 6 and 7 in the left column. The right bypass is the direct arc
    from offset 0 to 1. The left column closes around all three levels. -/
def next : Fin 24 → List (Fin 24)
  | 0 => [1, 2] | 1 => [8] | 2 => [4] | 3 => [1, 2]
  | 4 => [6, 5] | 5 => [3] | 6 => [23] | 7 => [5, 6]
  | 8 => [9, 10] | 9 => [16] | 10 => [12] | 11 => [9, 10]
  | 12 => [14, 13] | 13 => [11] | 14 => [7] | 15 => [13, 14]
  | 16 => [17, 18] | 17 => [] | 18 => [20] | 19 => [17, 18]
  | 20 => [22, 21] | 21 => [19] | 22 => [15] | _ => [21, 22]

/-- Test whether a clause vertex is its designated exit. -/
def terminal (v : Fin 24) := v == 17

/-- A path from the clause entry to its exit that uses every vertex exactly once. -/
def Spanning (p : List (Fin 24)) : Prop :=
  Trace next terminal [] 0 p ∧ p.Perm (List.finRange 24)

/-- The enumerated spanning paths from the clause gadget's entry to its exit. -/
def spanningPaths :=
  (traces next terminal 24 [] 0).filter (fun p => decide (p.Perm (List.finRange 24)))

theorem checked_paths (p : List (Fin 24)) : p ∈ spanningPaths ↔ Spanning p := by
  simp only [spanningPaths, List.mem_filter, mem_traces, decide_eq_true_eq, Spanning]
  constructor
  · exact fun ⟨⟨t, _⟩, perm⟩ => ⟨t, perm⟩
  · rintro ⟨t, perm⟩
    exact ⟨⟨t, by have := perm.length_eq; simp at this;omega⟩, perm⟩

/-- The three path indicators in clause-position order. -/
abbrev State := Bool × Bool × Bool
/-- The three indicators for arcs entering the literal detours. -/
def entry (p : List (Fin 24)) : State := (usesArc 0 2 p, usesArc 8 10 p, usesArc 16 18 p)
/-- The three indicators for arcs leaving the literal detours. -/
def exit (p : List (Fin 24)) : State := (usesArc 3 1 p, usesArc 11 9 p, usesArc 19 17 p)

/-- Read the indicator for one of the three clause positions. -/
def bit (state : State) : Fin 3 → Bool :=
  let (low, middle, high) := state
  fun
  | 0 => low
  | 1 => middle
  | _ => high

/-- The three indicators for arcs bypassing the literal detours. -/
def bypass (p : List (Fin 24)) : State := (usesArc 0 1 p, usesArc 8 9 p, usesArc 16 17 p)

-- The finite path enumerator recurses through the 24 gadget vertices.
private theorem check :
    spanningPaths.length = 12 ∧ (spanningPaths.all (fun p => entry p == exit p)) = true ∧
    ∀ a b c : Bool, (spanningPaths.map entry).contains (a, b, c) = (a || b || c) := by
  decide +kernel

theorem literal_endpoints {p} (h : Spanning p) : entry p = exit p :=
  beq_iff_eq.mp ((List.all_eq_true.mp check.2.1) p ((checked_paths p).mpr h))

/-- Every nonzero three-bit literal pattern is realized, and the all-false
    pattern is impossible. The clause admits 12 directed Hamiltonian paths,
    so counting paths is different from counting truth assignments. -/
theorem exact_patterns (a b c : Bool) :
    (∃ p, Spanning p ∧ entry p = (a, b, c)) ↔ (a = true ∨ b = true ∨ c = true) := by
  have eq := check.2.2 a b c
  constructor
  · rintro ⟨p, h, sig⟩
    have mem := List.mem_map.mpr ⟨p, (checked_paths p).mpr h, sig⟩
    rw [← List.contains_iff_mem] at mem
    rwa [eq, Bool.or_eq_true, Bool.or_eq_true, or_assoc] at mem
  · intro h
    have mem : (spanningPaths.map entry).contains (a, b, c) = true := by
      rwa [eq, Bool.or_eq_true, Bool.or_eq_true, or_assoc]
    obtain ⟨p, hp, pat⟩ := List.mem_map.mp (List.contains_iff_mem.mp mem)
    exact ⟨p, (checked_paths p).mp hp, pat⟩

-- The finite check evaluates the selected arc along each enumerated spanning path.
theorem bypass_opposite {p} (h : Spanning p) (i : Fin 3) :
    bit (bypass p) i = !(bit (entry p) i) := by
  have table : ∀ k : Fin 3,
      spanningPaths.all (fun v => bit (bypass v) k == !(bit (entry v) k)) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp (table i) p ((checked_paths p).mpr h))

end ThreeOr
end Cslib.Complexity.Plesnik
