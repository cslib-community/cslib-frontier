/-
Copyright (c) 2027 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Derive
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Composite finite tables and row-major conversion

`encProdFn` and `encSumFn` combine explicit table layouts in lexicographic and summand order.
`unflattenFinFn` reconstructs a rectangular array. `unflattenFinFn_flatten` recovers every cell
and `flatten_unflattenFinFn` recovers every list of the specified length.
-/

@[expose] public section

namespace Turing.MultiTapeTM

namespace EncodingPolicy.Structural

/-- A product table in outer-then-inner order, using the supplied curried table encoding. -/
derive_table_encoding encProdFn {ι : Type} {κ : Type} {α : Type}
    (rows : (ι → κ → α) ↪ List Bool) : Prod ι κ → α

/-- A framed left table followed by the right table, each in its own specified order. -/
derive_table_encoding encSumFn {ι : Type} {κ : Type} {α : Type}
    (left : (ι → α) ↪ List Bool) (right : (κ → α) ↪ List Bool) : Sum ι κ → α

end EncodingPolicy.Structural

export EncodingPolicy.Structural (encProdFn encSumFn)

variable {α : Type}

/-- Read an `m × n` table in row-major order. Missing cells use `fallback`, excess cells are
ignored. In particular a width of zero still gives exactly `m` empty rows. -/
def unflattenFinFn (m n : ℕ) (xs : List α) (fallback : α) (i : Fin m) (j : Fin n) : α :=
  xs.getD (i.val * n + j.val) fallback

/-- Reading back a flattened grid recovers every cell, independently of the padding value. -/
theorem unflattenFinFn_flatten {α : Type} {m n : ℕ} (f : Fin m → Fin n → α) (d : α) :
    unflattenFinFn m n (List.ofFn fun i => List.ofFn (f i)).flatten d = f := by
  funext i j
  simpa only [unflattenFinFn, List.ofFn_eq_map, List.flatMap_def] using
    List.getD_flatMap_ofFn f d i j

/-- On a list of the specified size, reconstruction neither pads nor discards cells. -/
theorem flatten_unflattenFinFn {α : Type} {m n : ℕ} {xs : List α} (d : α)
    (h : xs.length = m * n) :
    (List.ofFn fun i => List.ofFn (unflattenFinFn m n xs d i)).flatten = xs := by
  have eq := List.ofFn_getD_eq_of_length d h
  rw [List.ofFn_mul] at eq
  exact eq

end Turing.MultiTapeTM
