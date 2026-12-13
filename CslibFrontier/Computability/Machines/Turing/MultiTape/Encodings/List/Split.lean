/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Basic

/-!
# Splitting framed list encodings at an index

Decomposes `Cslib.Encoding.encList enc l` at an arbitrary valid index `k < l.length` into the
encoded prefix, the delimited `k`-th element, and the encoded suffix (`encList_split_at`).

## Main results

* `Turing.MultiTapeTM.encList_split_at`: splits `encList enc l` at `k < l.length`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Encoding

/-- Split `encList enc l` at index `k < l.length` into the prefix encoding, the delimited `k`-th
entry, and the suffix encoding. -/
theorem encList_split_at {α : Type*} (enc : α ↪ List Bool) (l : List α)
    {k : ℕ} (hk : k < l.length) :
    encList enc l =
      encList enc (l.take k) ++ delimit (enc l[k]) ++ encList enc (l.drop (k + 1)) := by
  rw [List.append_assoc, ← encList_cons, ← encList_append, ← List.drop_eq_getElem_cons hk,
    List.take_append_drop]

end Turing.MultiTapeTM
