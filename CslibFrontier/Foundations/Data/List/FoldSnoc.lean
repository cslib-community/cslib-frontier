/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Length and Prefix Lookup for Append-One `List.foldl`

Generic invariants for `gs.foldl (fun acc g => acc ++ [f acc g]) init` with an
accumulator-dependent step function `f : List α → β → α`:

* `Cslib.ForMathlib.List.length_foldl_snoc`: appending one element per step adds `gs.length`.
* `Cslib.ForMathlib.List.getD_foldl_snoc_lt`: entries already present in `init` are preserved.
* `Cslib.ForMathlib.List.getD_foldl_snoc_append`: appending one more step places its result at
  `init.length + gs.length`.

## Main results

* `Cslib.ForMathlib.List.length_foldl_snoc`
* `Cslib.ForMathlib.List.getD_foldl_snoc_lt`
* `Cslib.ForMathlib.List.getD_foldl_snoc_append`
-/

public section

namespace Cslib.ForMathlib.List

/-- Appending one element per step in `List.foldl` increases list length by `gs.length`. -/
theorem length_foldl_snoc {α β : Type*} (f : List α → β → α) (gs : List β) (init : List α) :
    (gs.foldl (fun acc g => acc ++ [f acc g]) init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp
  | cons g _ ih =>
    simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1] using ih (init ++ [f init g])

/-- Appending elements via `List.foldl` preserves all entries at indices `< init.length`. -/
theorem getD_foldl_snoc_lt {α β : Type*} {f : List α → β → α} (gs : List β) (init : List α)
    {i : ℕ} (hi : i < init.length) (z : α) :
    (gs.foldl (fun acc g => acc ++ [f acc g]) init).getD i z = init.getD i z := by
  induction gs generalizing init with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.foldl_cons, ih _ (Nat.lt_of_lt_of_le hi (by simp))]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Appending one more element `g` via `List.foldl` puts `f (gs.foldl … init) g` at index
`init.length + gs.length`, strictly within the resulting length. -/
theorem getD_foldl_snoc_append {α β : Type*} (f : List α → β → α) (gs : List β) (g : β)
    (init : List α) (z : α) :
    let tr := gs.foldl (fun acc x => acc ++ [f acc x]) init
    init.length + gs.length < ((gs ++ [g]).foldl (fun acc x => acc ++ [f acc x]) init).length ∧
      ((gs ++ [g]).foldl (fun acc x => acc ++ [f acc x]) init).getD (init.length + gs.length) z =
        f tr g := by
  have hlen : (gs.foldl (fun acc x => acc ++ [f acc x]) init).length = init.length + gs.length :=
    length_foldl_snoc f gs init
  refine ⟨by
      rw [length_foldl_snoc, List.length_append, List.length_singleton]
      exact Nat.lt_succ_self (init.length + gs.length), ?_⟩
  rw [← hlen, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [List.getD_eq_getElem?_getD]

end Cslib.ForMathlib.List
