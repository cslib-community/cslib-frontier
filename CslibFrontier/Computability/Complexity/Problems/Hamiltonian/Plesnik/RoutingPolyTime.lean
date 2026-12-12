/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Routing
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Swap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time generation and execution of Plesník routing schedules

The generation certificate uses framed lists of lane labels. Execution uses a framed
list of binary lane indices and preserves the routing definition's behavior at out-of-range
indices.

## Main results

* `computableInPolyTime_layers` certifies generation of the parallel schedule.
* `computableInPolyTime_route` certifies execution of a swap schedule.
* `computableInPolyTime_route_prefix` certifies execution up to a binary column index.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Turing.MultiTapeTM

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
    rw [Nat.min_comm, ← List.take_eq_take_min]
  have hrows : ComputableInPolyTime (fun p : (List α × List (List ℕ)) × ℕ => p.1.1)
      input (encList enc) := by
    dsimp only [input]
    polytime
  exact (computableInPolyTime_route enc).comp (hrows.prod hprefix)

open Turing.MultiTapeTM ComputableInPolyTime in
private theorem foldl_erase_polyTime {α : Type} [DecidableEq α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List α => p.2.foldl (fun rest y => rest.erase y) p.1)
      (encProd (encList enc) (encList enc)) (encList enc) := by
  have step : ComputableInPolyTime (fun p : List α × α => p.1.erase p.2)
      (encProd (encList enc) enc) (encList enc) := by
    have h : ComputableInPolyTime (fun p : List α × α =>
        p.1.take (p.1.idxOf p.2) ++ p.1.drop (p.1.idxOf p.2 + 1))
        (encProd (encList enc) enc) (encList enc) := by polytime
    exact h.of_enc_eq fun p => congrArg (encList enc) (by
      rw [← List.eraseIdx_eq_take_drop_succ, List.eraseIdx_idxOf_eq_erase])
  exact foldl_inv (snd _ _) (fst _ _) step (fun p acc => List.Sublist acc p.1)
    (fun _ => List.Sublist.refl _) (fun _ acc y _ h =>
      (show List.Sublist (acc.erase y) acc from List.erase_sublist).trans h)
    (fst (encList enc) (encList enc)).polyBounded_length
    (fun _ _ h => length_encList_sublist enc h)

open Turing.MultiTapeTM ComputableInPolyTime in
private theorem rankedSwaps_polyTime {α : Type} [DecidableEq α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List α => rankedSwaps p.1 p.2)
      (encProd (encList enc) (encList enc)) (encList (encProd encNat encNat)) := by
  have _ := foldl_erase_polyTime enc
  have _ := range_binary
  polytime [rankedSwaps]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Construct all layers of the parallel adjacent-swap schedule in polynomial time.
Lane requests use binary natural numbers. This certificate covers any pair of input lists. -/
theorem computableInPolyTime_layers {α : Type} [DecidableEq α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List α => layers p.1 p.2)
      (encProd (encList enc) (encList enc)) (encList (encList encNat)) := by
  let input := encProd (encList enc) (encList enc)
  have swapsTime := rankedSwaps_polyTime enc
  have times : ComputableInPolyTime (fun p : List α × List α =>
      List.range (2 * p.1.length + 1)) input (encList encNat) := by
    dsimp only [input]
    exact range_binary.comp (by polytime)
  let swapEncoding := encProd encNat encNat
  let testInput := encProd (encProd input encNat) swapEncoding
  have width : ComputableInPolyTime
      (fun p : ((List α × List α) × ℕ) × (ℕ × ℕ) => p.1.1.1.length) testInput encNat := by
    dsimp only [testInput, input, swapEncoding]
    exact unary_to_binary.comp (by polytime)
  have rank := (fst encNat encNat).comp (snd (encProd input encNat) swapEncoding)
  have lane := (snd encNat encNat).comp (snd (encProd input encNat) swapEncoding)
  have time := (snd input encNat).comp (fst (encProd input encNat) swapEncoding)
  let test (p : (List α × List α) × ℕ) (a : ℕ × ℕ) :=
    2 * a.1 + (p.1.1.length - a.2) == p.2
  have matchesTime : ComputableInPolyTime (fun p => test p.1 p.2) testInput encBool :=
    (binary_add' (binary_mul' (const 2) rank) (binary_sub' width lane)).beq time
  have bucketTime := (map (snd encNat encNat)).comp
    (filterWithInput (test := test) (swapsTime.comp (fst input encNat)) matchesTime)
  have h := mapWith bucketTime id' times
  apply h.of_enc_eq
  rintro ⟨xs, ys⟩
  apply congrArg (encList (encList encNat))
  exact layers_eq_rankedSwaps xs ys

end Cslib.Complexity.Plesnik.Layout
