/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.ColumnPattern
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.MarcusTardos
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Basic

/-!
# Tests for `Cslib.PermutationPattern`

Checked positive, negative, asymmetric, and boundary witnesses for permutation-pattern containment,
the Marcus–Tardos extremal bound, and rectangular column-pattern avoidance (including empty pattern
rows and `k = 0, 1`, `a = 0` boundary cases).
-/

public section

namespace Cslib.PermutationPattern.Tests

open Cslib.PermutationPattern

/-- Asymmetric 3-cycle `231` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0`), distinct from its inverse `312`. -/
@[expose] def perm231 : Equiv.Perm (Fin 3) :=
  (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2)

/-- The point set `{(1, 0), (2, 1), (0, 2)}` in `(col, row)` coordinates realizes `perm231`. -/
@[expose] def set231 : Finset (Fin 3 × Fin 3) := {(1, 0), (2, 1), (0, 2)}

/-- Positive containment witness for `perm231`. -/
theorem contains_perm231 : ContainsPermutation perm231 set231 :=
  ⟨id, id, strictMono_id, strictMono_id, by decide⟩

/-- Asymmetry boundary check: `set231` avoids `perm231.symm` (`312`), ruling out swapped
`(col, row)` conventions. -/
theorem avoids_perm312 : AvoidsPermutation perm231.symm set231 := by
  rintro ⟨r, c, hr, hc, hmem⟩
  have hbij : ∀ f : Fin 3 → Fin 3, StrictMono f → f = id := fun f hf => by
    funext i
    have h1 : (f 0).val < (f 1).val := hf (by decide)
    have h2 : (f 1).val < (f 2).val := hf (by decide)
    have h3 : (f 2).val < 3 := (f 2).isLt
    match i with
    | 0 => exact Fin.ext (by change (f 0).val = 0; omega)
    | 1 => exact Fin.ext (by change (f 1).val = 1; omega)
    | 2 => exact Fin.ext (by change (f 2).val = 2; omega)
  rw [hbij r hr, hbij c hc] at hmem
  exact absurd (hmem 0) (by decide)

/-- Equivalence between `ContainsColumnPatternInSet perm231.symm` and `ContainsPermutation`. -/
example : ContainsColumnPatternInSet perm231.symm set231 :=
  (containsColumnPatternInSet_symm_iff perm231 set231).mpr
    ⟨id, id, strictMono_id, strictMono_id, by decide⟩

/-- Non-trivial `k = 2` avoiding set of size `3` in `Fin 2 × Fin 2` (`(1, 1)` omitted). -/
example :
    AvoidsPermutation (Equiv.refl (Fin 2))
      ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) := by
  rintro ⟨r, c, hr, hc, hmem⟩
  have h1r : r 1 = 1 := Fin.ext (by have := hr (show (0 : Fin 2) < 1 by decide); omega)
  have h1c : c 1 = 1 := Fin.ext (by have := hc (show (0 : Fin 2) < 1 by decide); omega)
  have := hmem 1
  simp [h1r, h1c] at this

/-- Degenerate `k = 0` and `k = 1` Marcus–Tardos boundary checks. -/
example (n : ℕ) : permutationExtremal (Equiv.refl (Fin 0)) n = 0 :=
  permutationExtremal_eq_zero_of_le_one (by decide) _ n

example (n : ℕ) : permutationExtremal (Equiv.refl (Fin 1)) n = 0 :=
  permutationExtremal_eq_zero_of_le_one (by decide) _ n

/-- Concrete invocation of the Marcus–Tardos bound at `k = 2` (and `k = 0`). -/
example (n : ℕ) :
    permutationExtremal (Equiv.refl (Fin 2)) n ≤ permutationLinearConstant 2 * n :=
  permutationExtremal_le_linear (Equiv.refl (Fin 2)) n

example (S : Finset (ℕ × ℕ)) (m : ℕ)
    (hc : (S.image Prod.fst).card ≤ m) (hr : (S.image Prod.snd).card ≤ m)
    (h : AvoidsPermutation perm231 S) :
    S.card ≤ permutationLinearConstant 3 * m :=
  card_le_permutationLinearConstant_mul_of_card_le m hc hr h

/-- Shared cardinality contradiction: `Fin 3` does not embed strictly into `{0, 1}`. -/
private theorem no_strictMono_fin3_into_pair {rows : Fin 3 → ℕ}
    (hr : StrictMono rows) (hR : ∀ i, rows i ∈ ({0, 1} : Finset ℕ)) : False := by
  have hcard : (Finset.univ.image rows).card ≤ ({0, 1} : Finset ℕ).card :=
    Finset.card_le_card fun _ hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hR i
  rw [Finset.card_image_of_injective _ hr.injective] at hcard
  simp at hcard

/-- Empty-row boundary check for `ContainsColumnPattern`: a `1`-column, `3`-row pattern cannot
occur when the ambient row set has only `2` rows, even if every row is full. -/
example :
    AvoidsColumnPattern (fun _ : Fin 1 => (1 : Fin 3)) ({0, 1} : Finset ℕ)
      (fun _ => (Finset.univ : Finset (Fin 2))) :=
  fun ⟨_, _, hr, _, hR, _⟩ => no_strictMono_fin3_into_pair hr hR

/-- Adding a third ambient row realizes the same `1`-column, `3`-row pattern. -/
example :
    ContainsColumnPattern (fun _ : Fin 1 => (1 : Fin 3)) ({0, 1, 2} : Finset ℕ)
      (fun _ => (Finset.univ : Finset (Fin 2))) :=
  ⟨fun i => i.val, fun _ => 0, fun _ _ hij => hij,
    fun i j hij => (lt_irrefl i (Subsingleton.elim j i ▸ hij)).elim,
    by decide, fun _ => Finset.mem_univ _⟩

/-- Degenerate `a = 0` boundary check for `columnMatrixWeight_le_rectangular`. -/
example :
    columnMatrixWeight ({0, 1} : Finset ℕ) (fun _ => (Finset.univ : Finset (Fin 4))) ≤
      columnPatternRectangularConstant 3 0 * (2 + 4 * (Nat.log2 4 + 1) ^ (0 - 1)) :=
  columnMatrixWeight_le_rectangular (h := 3) (a := 0) Fin.elim0 {0, 1} _
    fun ⟨_, _, hr, _, hR, _⟩ => no_strictMono_fin3_into_pair hr hR

end Cslib.PermutationPattern.Tests
