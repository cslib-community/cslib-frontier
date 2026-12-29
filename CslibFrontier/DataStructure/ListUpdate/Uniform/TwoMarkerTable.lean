/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Two markers and one bit per item: the states of a pair

An item has three objects, the item itself (`0`) and its markers (`1` and `2`), and every object has
an integer key. The state of a pair `x`, `y` holds the nine comparisons between an object of `x`
and an object of `y`, the preference of the pair and both bits. The table lists the 98 states that
occur (49 up to exchanging `x` and `y`), each with its potential in units of `1 / 10000`. All
checks of the table are done by the kernel.

## Main definitions

* `Uniform.PS`, `Uniform.Act`: states of a pair and actions on a request.
* `Uniform.acts`, `Uniform.PS.next`, `Uniform.PS.flip`, `Uniform.PS.cost`: the three actions for
  each bit, their effect on a pair, the exchange of the two items and the cost of a pair.
* `Uniform.states`, `Uniform.PS.pot`, `Uniform.PS.start`: the states that occur, their potentials
  and the start state.
* `Uniform.PS.val`: cost plus change of the potential minus the bound times the growth of the pair
  optimum.

## Main results

* `start_mem`: the start state and its exchange occur, with potential `0`.
* `next_ok`, `flip_ok`: the states of the table are closed under requests and exchange.
* `weights`: the weights of the three actions add up to `10000`.
* `mean_le`: the weighted mean of the three actions meets the bound `3.2297`.

## References

* [M. Basiak et al., *A 3.3904-Competitive Online Algorithm for List Update with Uniform
  Costs*][BasiakEtAl2025]
-/

public section

namespace Cslib.DataStructure.ListUpdate.Uniform

/-- State of a pair: `m i j` says that object `i` of the first item is in front of object `j` of
the second item. -/
structure PS where
  /-- Comparisons of the objects. -/
  m : Fin 3 → Fin 3 → Bool
  /-- Preference of the pair. -/
  a : ℤ
  /-- Bit of the first item. -/
  bx : Bool
  /-- Bit of the second item. -/
  bz : Bool

theorem PS.ext' {s t : PS} (h1 : s.a = t.a) (h2 : s.bx = t.bx) (h3 : s.bz = t.bz)
    (h4 : ∀ i j, s.m i j = t.m i j) : s = t := by
  cases s; cases t
  simp only at h1 h2 h3 h4
  subst h1 h2 h3
  congr
  funext i j
  exact h4 i j

instance : DecidableEq PS := fun s t =>
  decidable_of_iff (s.a = t.a ∧ s.bx = t.bx ∧ s.bz = t.bz ∧ ∀ i j, s.m i j = t.m i j)
    ⟨fun h => PS.ext' h.1 h.2.1 h.2.2.1 h.2.2.2, fun h => by subst h; simp⟩

/-- An action on a request: the old places to which the item (`i`) and its second marker (`m`)
go, where `none` is the front, the new bit, and the weight in units of 1/10000. The first marker
always goes to the front. -/
structure Act where
  /-- Where the item goes. -/
  i : Option (Fin 3)
  /-- Where the second marker goes. -/
  m : Option (Fin 3)
  /-- The new bit. -/
  b : Bool
  /-- The weight. -/
  w : ℕ

/-- Where the three objects of the requested item go. -/
def Act.src (a : Act) : Fin 3 → Option (Fin 3)
  | 0 => a.i
  | 1 => none
  | 2 => a.m

/-- The three actions for each bit. -/
def acts : Bool → Fin 3 → Act
  | false, 0 => ⟨some 0, some 1, true, 1602⟩
  | false, 1 => ⟨some 1, some 1, false, 7506⟩
  | false, 2 => ⟨some 2, some 1, true, 892⟩
  | true, 0 => ⟨some 1, none, false, 779⟩
  | true, 1 => ⟨some 1, some 1, false, 7753⟩
  | true, 2 => ⟨some 2, none, false, 1468⟩

/-- The state after a request to the first item. -/
@[expose] def PS.next (a : Act) (s : PS) : PS where
  m i j := (a.src i).elim true fun l => s.m l j
  a := min 1 (s.a + 1)
  bx := a.b
  bz := s.bz

/-- The state with the two items exchanged. -/
@[expose] def PS.flip (s : PS) : PS where
  m i j := !s.m j i
  a := -s.a
  bx := s.bz
  bz := s.bx

/-- Cost of the pair at a request to the first item: 1 if the other item is in front, and 1 if
the two items change places. -/
@[expose] def PS.cost (a : Act) (s : PS) : ℕ :=
  (if s.m 0 0 = true then 0 else 1) + (if s.m 0 0 = (s.next a).m 0 0 then 0 else 1)

/-- Comparisons as the bits of a number, preference, bits, potential. -/
private def table : List (ℕ × ℤ × Bool × Bool × ℕ) := [
  (0, -1, false, false, 3), (0, -1, false, true, 3), (0, -1, true, false, 0),
  (0, -1, true, true, 0), (8, -1, false, false, 19642), (8, -1, false, true, 31756),
  (8, -1, true, false, 22118), (8, -1, true, true, 33225), (8, 0, false, false, 39426),
  (8, 0, true, false, 40076), (72, -1, false, false, 22055), (72, -1, false, true, 37836),
  (72, -1, true, false, 28080), (72, -1, true, true, 55666), (72, 0, false, false, 40205),
  (72, 0, true, false, 41659), (40, -1, false, false, 19106), (40, -1, false, true, 19566),
  (40, -1, true, false, 21595), (40, -1, true, true, 22028), (40, 0, false, false, 37555),
  (40, 0, false, true, 39514), (40, 0, true, false, 38048), (40, 0, true, true, 40169),
  (104, -1, true, true, 26515), (104, 0, true, true, 55011), (360, -1, false, false, 21481),
  (360, -1, false, true, 21968), (360, 0, false, false, 38151), (360, 0, false, true, 40297),
  (360, 0, true, false, 50121), (360, 0, true, true, 44772), (56, 0, false, false, 22497),
  (56, 0, false, true, 22494), (56, 0, true, false, 21707), (56, 0, true, true, 21713),
  (120, 0, true, false, 23241), (120, 0, true, true, 26198), (120, 1, true, false, 23241),
  (376, 0, true, false, 22887), (376, 0, true, true, 23247), (376, 1, true, false, 22887),
  (376, 1, true, true, 23247), (504, 0, false, false, 21606), (504, 0, false, true, 21610),
  (504, 1, false, false, 21605), (504, 1, false, true, 21602), (504, 1, true, false, 20003),
  (504, 1, true, true, 20000), (73, -1, false, false, 21605), (73, -1, false, true, 20003),
  (73, -1, true, false, 21602), (73, -1, true, true, 20000), (73, 0, false, false, 21606),
  (73, 0, true, false, 21610), (105, -1, false, true, 22887), (105, -1, true, true, 23247),
  (105, 0, false, true, 22887), (105, 0, true, true, 23247), (361, -1, false, true, 23241),
  (361, 0, false, true, 23241), (361, 0, true, true, 26198), (121, 0, false, false, 38151),
  (121, 0, false, true, 50121), (121, 0, true, false, 40297), (121, 0, true, true, 44772),
  (121, 1, false, false, 21481), (121, 1, true, false, 21968), (377, 0, true, true, 55011),
  (377, 1, true, true, 26515), (505, 0, false, false, 40205), (505, 0, false, true, 41659),
  (505, 1, false, false, 22055), (505, 1, false, true, 28080), (505, 1, true, false, 37836),
  (505, 1, true, true, 55666), (365, 0, false, false, 22497), (365, 0, false, true, 21707),
  (365, 0, true, false, 22494), (365, 0, true, true, 21713), (381, 0, false, false, 37555),
  (381, 0, false, true, 38048), (381, 0, true, false, 39514), (381, 0, true, true, 40169),
  (381, 1, false, false, 19106), (381, 1, false, true, 21595), (381, 1, true, false, 19566),
  (381, 1, true, true, 22028), (509, 0, false, false, 39426), (509, 0, false, true, 40076),
  (509, 1, false, false, 19642), (509, 1, false, true, 22118), (509, 1, true, false, 31756),
  (509, 1, true, true, 33225), (511, 1, false, false, 3), (511, 1, false, true, 0),
  (511, 1, true, false, 3), (511, 1, true, true, 0)]

/-- The state encoded by a line of the table. -/
private def toPS : ℕ × ℤ × Bool × Bool × ℕ → PS
  | (m, a, b, c, _) => ⟨fun i j => m.testBit (3 * i + j), a, b, c⟩

/-- The states that occur. -/
def states : List PS := table.map toPS

/-- The potential of a state, in units of 1/10000. -/
def PS.pot (s : PS) : ℕ :=
  ((table.find? fun e => decide (toPS e = s)).map
    fun | (_, _, _, _, p) => p).getD 0

/-- The start state of a pair with the first item in front. -/
@[expose] def PS.start : PS := ⟨fun _ _ => true, 1, true, true⟩

theorem start_mem : PS.start ∈ states ∧ PS.start.flip ∈ states ∧ PS.start.pot = 0 ∧
    PS.start.flip.pot = 0 := by decide +kernel

theorem flip_ok : ∀ s ∈ states, s.flip ∈ states ∧ s.flip.pot = s.pot := by decide +kernel

theorem next_ok : ∀ s ∈ states, ∀ c, s.next (acts s.bx c) ∈ states := by decide +kernel

/-- The 98 inequalities. -/
private theorem ineq_ok : ∀ s ∈ states,
    (acts s.bx 0).w * (10000 * s.cost (acts s.bx 0) + (s.next (acts s.bx 0)).pot)
    + (acts s.bx 1).w * (10000 * s.cost (acts s.bx 1) + (s.next (acts s.bx 1)).pot)
    + (acts s.bx 2).w * (10000 * s.cost (acts s.bx 2) + (s.next (acts s.bx 2)).pot)
    ≤ 10000 * s.pot + 32297 * 10000 * (if s.a = -1 then 1 else 0) := by decide +kernel

/-- The weights of the three actions add up to `10000`. -/
theorem weights (b : Bool) : (acts b 0).w + (acts b 1).w + (acts b 2).w = 10000 := by
  revert b; decide

/-- Pair cost plus change of the potential minus 3.2297 times the growth of the pair optimum. -/
@[expose] noncomputable def PS.val (a : Act) (s : PS) : ℝ :=
  s.cost a + (((s.next a).pot : ℝ) - s.pot) / 10000 - 3.2297 * (if s.a = -1 then 1 else 0)

/-- The weighted mean of the three actions meets the bound for every pair. -/
theorem mean_le {s : PS} (h : s ∈ states) :
    ((acts s.bx 0).w : ℝ) * s.val (acts s.bx 0) + (acts s.bx 1).w * s.val (acts s.bx 1)
      + (acts s.bx 2).w * s.val (acts s.bx 2) ≤ 0 := by
  have h1 := (Nat.cast_le (α := ℝ)).2 (ineq_ok s h)
  have h2 : ((acts s.bx 0).w : ℝ) + (acts s.bx 1).w + (acts s.bx 2).w = 10000 := by
    exact_mod_cast weights s.bx
  push_cast at h1
  unfold PS.val
  generalize ((acts s.bx 0).w : ℝ) = w0 at *
  generalize ((acts s.bx 1).w : ℝ) = w1 at *
  have h3 : ((acts s.bx 2).w : ℝ) = 10000 - w0 - w1 := by linarith
  rw [h3] at h1 ⊢
  linarith

end Cslib.DataStructure.ListUpdate.Uniform
