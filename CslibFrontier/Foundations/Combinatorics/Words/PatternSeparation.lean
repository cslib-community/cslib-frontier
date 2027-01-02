/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Words.Avoidability

import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.ThueMorse
import CslibFrontier.Foundations.Combinatorics.Words.SquareFree

/-!
# Patterns separating alphabets of sizes 1, 2 and 3

Choffrut and Karhumäki [ChoffrutKarhumaki1997, Chapter 6, §8.6, Proposition 8.8, p. 422] state
that for each `i = 1, 2, 3` some pattern is unavoidable over the `i`-letter alphabet but avoidable
over the `(i + 1)`-letter alphabet. This module proves the cases `i = 1` and `i = 2`, with the
patterns `xxx` and `xx`:

* over one letter every word of length at least `3` is a cube, while the prefixes of the
  Thue–Morse word (`Cslib.Combinatorics.Words.thueMorse_overlapFree_and_cubeFree`) are infinitely
  many cube-free binary words;
* every binary word of length at least `4` contains a square
  (`Cslib.Combinatorics.Words.binary_square_threshold_four`), while there are infinitely many
  ternary square-free words (`Cslib.Word.infinite_setOf_isSquareFree`).

"Unavoidable over the `k`-letter alphabet" is `Cslib.Word.IsUnavoidableFor` on all words over
`Fin k`: only finitely many words fail to reflect the pattern. By König's lemma this is the
negation of the source's "avoided by an infinite word over `k` letters" (p. 338).

The case `i = 3` (the 14-letter pattern `ABwBCxCAyBAzAC` cited on p. 422) is not covered.

## Main results

* `Cslib.Word.isUnavoidableFor_fin_one_cube` and `Cslib.Word.not_isUnavoidableFor_fin_two_cube`:
  `xxx` separates the alphabets of sizes 1 and 2.
* `Cslib.Word.isUnavoidableFor_fin_two_square` and
  `Cslib.Word.not_isUnavoidableFor_fin_three_square`: `xx` separates the alphabets of sizes 2
  and 3.
* `Cslib.Word.exists_pattern_separating_fin_succ`: Proposition 8.8 for `i = 1, 2`.

## References

* [C. Choffrut and J. Karhumäki, *Combinatorics of Words*, Handbook of Formal Languages, Vol. 1,
  Chapter 6, §8.6][ChoffrutKarhumaki1997]
-/

public section

namespace Cslib.Word

open Cslib.Combinatorics.Words

variable {A : Type*}

/-- Over the one-letter alphabet every word of length at least `3` is a cube, so the pattern
`xxx` is unavoidable (`[ChoffrutKarhumaki1997]`, Vol. 1, Chapter 6, Proposition 8.8, `i = 1`,
p. 422). -/
theorem isUnavoidableFor_fin_one_cube (x : A) :
    IsUnavoidableFor (Set.univ : Set (List (Fin 1))) [x, x, x] := by
  refine isUnavoidableFor_univ_iff_exists_length.mpr ⟨3, fun v hv => ?_⟩
  match v, hv with
  | a :: b :: c :: rest, _ =>
    refine reflects_iff.mpr ⟨fun _ => [a], by simp, [], rest, ?_⟩
    simp [Subsingleton.elim b a, Subsingleton.elim c a]

/-- The pattern `xxx` is avoidable over the two-letter alphabet: the prefixes of the Thue–Morse
word are infinitely many binary words without a cube (`[ChoffrutKarhumaki1997]`, Vol. 1,
Chapter 6, Proposition 8.8, `i = 1`, p. 422; Theorem 8.1, p. 413). -/
theorem not_isUnavoidableFor_fin_two_cube (x : A) :
    ¬ IsUnavoidableFor (Set.univ : Set (List (Fin 2))) [x, x, x] := by
  let f : Bool → Fin 2 := fun b => if b then 1 else 0
  have hf : Function.Injective f := by decide
  have hinj : Function.Injective fun n => (wordSlice thueMorse 0 n).map f := fun m n hmn => by
    simpa [wordSlice_length] using congrArg List.length hmn
  refine fun h => Set.infinite_range_of_injective hinj ((isUnavoidableFor_iff.mp h).subset ?_)
  rintro _ ⟨n, rfl⟩
  refine ⟨trivial, fun hr => ?_⟩
  obtain ⟨φ, hφ, hinf⟩ := reflects_iff.mp (hr.trans (Reflects.of_injective_map hf _))
  refine thueMorse_overlapFree_and_cubeFree.2 (φ x) (hφ x (by simp))
    (isInfWordFactor_of_infix_wordSlice (N := n) ?_)
  simpa [List.append_assoc] using hinf

/-- Every binary word of length at least `4` contains a square, so the pattern `xx` is
unavoidable over the two-letter alphabet (`[ChoffrutKarhumaki1997]`, Vol. 1, Chapter 6,
Proposition 8.8, `i = 2`, p. 422). -/
theorem isUnavoidableFor_fin_two_square (x : A) :
    IsUnavoidableFor (Set.univ : Set (List (Fin 2))) [x, x] := by
  refine isUnavoidableFor_univ_iff_exists_length.mpr ⟨4, fun v hv => ?_⟩
  let g : Fin 2 → Bool := fun i => decide (i = 1)
  have hg : Function.Injective g := by decide
  obtain ⟨u, hu, hinf⟩ := binary_square_threshold_four.1 (v.map g) (by simpa using hv)
  have hr : Reflects (v.map g) [x, x] :=
    reflects_iff.mpr ⟨fun _ => u, by simpa using hu, by simpa using hinf⟩
  exact hr.trans (Reflects.of_injective_map hg v)

/-- The pattern `xx` is avoidable over the three-letter alphabet: there are infinitely many
ternary square-free words (`[ChoffrutKarhumaki1997]`, Vol. 1, Chapter 6, Proposition 8.8, `i = 2`,
p. 422; Theorem 8.2, p. 413). -/
theorem not_isUnavoidableFor_fin_three_square (x : A) :
    ¬ IsUnavoidableFor (Set.univ : Set (List (Fin 3))) [x, x] := fun h =>
  infinite_setOf_isSquareFree ((isUnavoidableFor_iff.mp h).subset fun v hv => ⟨trivial, fun hr =>
    have ⟨φ, hφ, hinf⟩ := reflects_iff.mp hr
    isSquareFree_iff.mp hv (φ x) (hφ x (by simp)) (by simpa using hinf)⟩)

/-- **Patterns separating alphabets of sizes `i` and `i + 1` for `i = 1, 2`**
(`[ChoffrutKarhumaki1997]`, Vol. 1, Chapter 6, §8.6, Proposition 8.8, cases `i = 1, 2`, p. 422):
for `i = 1` and `i = 2` there is a pattern that is unavoidable over the `i`-letter alphabet but
avoidable over the `(i + 1)`-letter alphabet (`xxx` and `xx`). The case `i = 3` is not covered. -/
theorem exists_pattern_separating_fin_succ {i : ℕ} (hi : i = 1 ∨ i = 2) :
    ∃ P : List Unit, IsUnavoidableFor (Set.univ : Set (List (Fin i))) P ∧
      ¬ IsUnavoidableFor (Set.univ : Set (List (Fin (i + 1)))) P := by
  rcases hi with rfl | rfl
  · exact ⟨_, isUnavoidableFor_fin_one_cube (), not_isUnavoidableFor_fin_two_cube ()⟩
  · exact ⟨_, isUnavoidableFor_fin_two_square (), not_isUnavoidableFor_fin_three_square ()⟩

end Cslib.Word
