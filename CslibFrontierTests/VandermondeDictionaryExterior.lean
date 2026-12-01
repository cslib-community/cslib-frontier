/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.Exterior

/-! Tests for exterior forms, through an ordinary import: the orientation of the inversions between
columns and copies, which pairs across and within sites count as parity inversions, and one copy,
where the exterior form is the minor table. -/

namespace CslibFrontierTests.VandermondeDictionaryExterior

open Matrix Cslib.Circuits

-- Column `0` in copy `1` and column `1` in copy `0`: one pair listed the other way round.
example : (copyInversions (n := 2) (h := 2) fun l e => decide (l.val + e.val = 1)).card = 1 := by
  decide

-- Each column in its own copy, in the same order: no inversion.
example : (copyInversions (n := 2) (h := 2) fun l e => decide (l = e)).card = 0 := by
  decide

/-- Two sites of two slots in two copies: site `1` (columns `2, 3`) fills copy `0`, and site `0`
(columns `0, 1`) fills copy `1`. -/
abbrev evenBlocks : Fin (2 * 2) → Fin 2 → Bool := fun l e => decide ((l.val < 2) = (e.val = 1))

-- The four pairs across the sites are inversions, but every block is even: no parity inversion.
example : (copyInversions evenBlocks).card = 4 ∧
    (parityInversions (siteParity evenBlocks)).card = 0 := by
  decide

/-- One slot of each site instead: column `2` (site `1`) in copy `0`, column `0` (site `0`) in
copy `1`. -/
abbrev oddBlocks : Fin (2 * 2) → Fin 2 → Bool := fun l e =>
  decide ((l.val = 2 ∧ e.val = 0) ∨ (l.val = 0 ∧ e.val = 1))

-- One inversion across the sites, between two odd blocks: one parity inversion.
example : (copyInversions oddBlocks).card = 1 ∧
    (parityInversions (siteParity oddBlocks)).card = 1 := by
  decide

/-- Both slots of site `0`: slot `1` in copy `0` and slot `0` in copy `1`. -/
abbrev sameSite : Fin (2 * 2) → Fin 2 → Bool := fun l e =>
  decide ((l.val = 1 ∧ e.val = 0) ∨ (l.val = 0 ∧ e.val = 1))

-- The inversion is within the site: it counts for the site's own word, not as a parity inversion.
example : (copyInversions sameSite).card = 1 ∧ (copyInversions (siteWord sameSite 0)).card = 1 ∧
    (parityInversions (siteParity sameSite)).card = 0 := by
  decide

-- With one copy the exterior form is the minor table.
example {K : Type*} [Field K] {k n : ℕ} (C : Matrix (Fin k) (Fin n) K)
    (x : Fin n → Fin 1 → Bool) : C.exteriorForm 1 x = C.minorTable fun l => x l 0 := by
  have : (copyInversions x).card = 0 := Finset.card_eq_zero.mpr <|
    Finset.filter_eq_empty_iff.mpr fun ⟨P, Q⟩ _ hPQ => (Subsingleton.elim P.2 Q.2 ▸ hPQ.2.2.1).false
  rw [exteriorForm_eq_neg_one_pow_mul_prod, this, Fin.prod_univ_one, pow_zero, one_mul]

end CslibFrontierTests.VandermondeDictionaryExterior
