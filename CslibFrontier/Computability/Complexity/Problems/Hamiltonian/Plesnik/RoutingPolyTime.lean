/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Routing
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Swap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time execution of a Plesník routing schedule

The input stores a framed list of rows and a framed list of binary lane indices.
The certificate runs the requested swaps on arbitrary inputs, with the same
out-of-range behavior as the routing definition.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Turing.MultiTapeTM

/-- Renaming the lane labels commutes with executing a schedule. This allows the compiler
to run on numeric occurrence labels. -/
theorem map_route {α β : Type*} (f : α → β) (steps : List ℕ) (row : List α) :
    (route steps row).map f = route steps (row.map f) := by
  induction steps generalizing row with
  | nil => rfl
  | cons k steps ih =>
    change (route steps (row.swap k (k + 1))).map f =
      route steps ((row.map f).swap k (k + 1))
    rw [ih, List.map_swap]

/-- Execute a given routing schedule in polynomial time on the native framed encodings. -/
theorem computableInPolyTime_route {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List ℕ => route p.2 p.1)
      (encProd (encList enc) (encList encNat)) (encList enc) :=
  ComputableInPolyTime.foldl_swapAdjacent_binary enc

/-- Compute the lane order after a requested number of layers. A binary column index
past the end saturates at the actual number of layers. -/
theorem computableInPolyTime_route_prefix {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : (List α × List (List ℕ)) × ℕ =>
      route (p.1.2.take p.2).flatten p.1.1)
      (encProd (encProd (encList enc) (encList (encList encNat))) encNat)
      (encList enc) := by
  let input := encProd (encProd (encList enc) (encList (encList encNat))) encNat
  have h : ComputableInPolyTime (fun p : (List α × List (List ℕ)) × ℕ =>
      (p.1.2.take (min p.1.2.length p.2)).flatten) input (encList encNat) := by
    dsimp only [input]
    polytime
  have hprefix : ComputableInPolyTime (fun p : (List α × List (List ℕ)) × ℕ =>
      (p.1.2.take p.2).flatten) input (encList encNat) := by
    apply h.of_enc_eq
    intro p
    by_cases hs : p.2 ≤ p.1.2.length
    · simp [Nat.min_eq_right hs]
    · simp [Nat.min_eq_left (by omega : p.1.2.length ≤ p.2),
        List.take_of_length_le (by omega : p.1.2.length ≤ p.2)]
  have hrows : ComputableInPolyTime (fun p : (List α × List (List ℕ)) × ℕ => p.1.1)
      input (encList enc) := by
    dsimp only [input]
    polytime
  exact (computableInPolyTime_route enc).comp (hrows.prod hprefix)

end Cslib.Complexity.Plesnik.Layout
