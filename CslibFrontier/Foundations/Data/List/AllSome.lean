/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate (Batteries, `Batteries/Data/List/Lemmas.lean`)

public import CslibFrontier.Init
public import Batteries.Data.List.Basic
import Batteries.Data.List.Lemmas

/-!
# Collecting present options

`List.allSome l` returns the entries of a list of options when all are present. Batteries
characterizes its result by `List.Forall₂`; constructions that run one program per entry and
keep the results only when every program returned one use the plain form here.

## Main results

* `List.allSome_eq_some_iff_eq_map`: `l.allSome = some ks` exactly when `l = ks.map some`.
* `List.allSome_map_some`: `(ks.map some).allSome = some ks`.
-/

public section

namespace List

variable {α : Type*}

/-- `List.allSome` reads a list of options as `ks` exactly when it is `ks` with every entry
present. -/
theorem allSome_eq_some_iff_eq_map {l : List (Option α)} {ks : List α} :
    l.allSome = some ks ↔ l = ks.map some := by
  rw [allSome_eq_some_iff_forall₂, ← forall₂_eq_eq_eq, forall₂_map_right_iff]

/-- A list of present entries collects to its entries. -/
@[simp]
theorem allSome_map_some (ks : List α) : (ks.map some).allSome = some ks :=
  allSome_eq_some_iff_eq_map.2 rfl

end List
