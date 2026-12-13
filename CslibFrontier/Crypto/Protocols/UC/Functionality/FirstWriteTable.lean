/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# First-Write-Wins Ciphertext Table

Shared associative table insertion `insertTableIfAbsent` used by ideal UC encryption
functionalities (`fpke` and `fae`) so that once a ciphertext `c` is bound to a plaintext `m`,
subsequent colliding insertions leave `table.lookup c` unchanged.

## Main definitions

* `Cslib.Crypto.Protocols.UC.insertTableIfAbsent`: first-write-wins insertion into a
  `List (List Bool × List Bool)` association list.

## Main results

* `Cslib.Crypto.Protocols.UC.lookup_insertTableIfAbsent`: lookup after a first-write-wins
  insertion.
* `Cslib.Crypto.Protocols.UC.lookup_insertTableIfAbsent_of_some`: existing entries are preserved.
* `Cslib.Crypto.Protocols.UC.isSome_lookup_insertTableIfAbsent`: arbitrary-key presence law.
* `Cslib.Crypto.Protocols.UC.isSome_lookup_insertTableIfAbsent_self`: self-presence after insertion.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-- Insert `(c, m)` into `table` only if `c` has no prior recorded entry, making `table.lookup c`
immutable once present. -/
def insertTableIfAbsent (table : List (List Bool × List Bool)) (c m : List Bool) :
    List (List Bool × List Bool) :=
  if (table.lookup c).isSome then table else (c, m) :: table

/-- Lookup after `insertTableIfAbsent table c m`: a prior entry for `c` leaves every lookup
unchanged; otherwise `c` now maps to `m` and every other key is unchanged. -/
theorem lookup_insertTableIfAbsent (table : List (List Bool × List Bool)) (c m c' : List Bool) :
    (insertTableIfAbsent table c m).lookup c' =
      if (table.lookup c).isSome then table.lookup c'
      else if c' = c then some m else table.lookup c' := by
  unfold insertTableIfAbsent
  split_ifs with h hc
  · rfl
  · rw [hc, List.lookup_cons_self]
  · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hc]

/-- Existing entries in `table` are preserved by `insertTableIfAbsent`. -/
theorem lookup_insertTableIfAbsent_of_some {table : List (List Bool × List Bool)}
    {c m : List Bool} (h : table.lookup c = some m) (c' m' : List Bool) :
    (insertTableIfAbsent table c' m').lookup c = some m := by
  unfold insertTableIfAbsent
  cases hsome : (table.lookup c').isSome with
  | true => simpa [hsome] using h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.lookup_cons]
    cases hEq : (c == c') with
    | false => exact h
    | true => obtain rfl : c = c' := eq_of_beq hEq; simp [h] at hsome

/-- Presence in `table.lookup` after `insertTableIfAbsent` adds `c` and preserves all prior keys. -/
theorem isSome_lookup_insertTableIfAbsent (table : List (List Bool × List Bool))
    (c c' m : List Bool) :
    ((insertTableIfAbsent table c m).lookup c').isSome =
      ((c' == c) || (table.lookup c').isSome) := by
  unfold insertTableIfAbsent
  cases hs : (table.lookup c).isSome with
  | true =>
    simp only [↓reduceIte]
    cases hcc' : (c' == c) with
    | true => obtain rfl : c' = c := eq_of_beq hcc'; simp [hs]
    | false => simp
  | false => simp only [Bool.false_eq_true, ↓reduceIte, List.lookup_cons]; cases c' == c <;> simp

/-- After `insertTableIfAbsent table c m`, looking up `c` always returns `some _`. -/
theorem isSome_lookup_insertTableIfAbsent_self (table : List (List Bool × List Bool))
    (c m : List Bool) : ((insertTableIfAbsent table c m).lookup c).isSome = true := by
  simpa using isSome_lookup_insertTableIfAbsent table c c m

end Cslib.Crypto.Protocols.UC
