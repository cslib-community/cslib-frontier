/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.GetD

/-!
# Flat indexing into `List.finRange`-flattened square tables

## Main results

* `List.getElem_flatMap_finRange`: read cell `(u, v)` from an `n × n` table flattened via
  `(List.finRange n).flatMap fun a => (List.finRange n).map (f a)`.
-/

public section

namespace List

/-- Exact indexing into a row-major flattened `n × n` table via `List.finRange`. -/
theorem getElem_flatMap_finRange {α : Type*} {n : ℕ} (f : Fin n → Fin n → α) (u v : Fin n)
    (h : u.val * n + v.val <
      ((finRange n).flatMap fun a => (finRange n).map (f a)).length) :
    ((finRange n).flatMap fun a => (finRange n).map (f a))[u.val * n + v.val]'h = f u v := by
  have hget := getD_flatMap_ofFn f (f u v) u v
  simp only [ofFn_eq_map, getD_eq_getElem?_getD, getElem?_eq_getElem h, Option.getD_some] at hget
  exact hget

end List
