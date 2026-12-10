/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.BenderKnuthPieriRulesAndKostkaSchurBasis
import Mathlib.Data.ZMod.Defs

/-!
# Tests for `BenderKnuthPieriRulesAndKostkaSchurBasis`

Strict-module verification suite exercising all 25 public declarations (14 theorems and 11
definitions/abbrevs/instances) of `BenderKnuthPieriRulesAndKostkaSchurBasis` on Mathlib's
`YoungDiagram`, `SemistandardYoungTableau`, `Nat.Partition`, `MvPolynomial.hsymm`,
`MvPolynomial.esymm`, and `MvPolynomial.symmetricSubalgebra` across `ℤ`, `ZMod 1`, `ZMod 2`,
`ZMod 4`, `m = 0`, `⊥`, and nontrivial Young diagrams `[2, 1]`, `[3, 1]`, `[2, 2]`, `[1, 1, 1]`,
`[4, 1]`, `[3, 2]`, and `[2, 1, 1, 1]`, together with `100%` `#guard_msgs #print axioms` coverage
and zero-`Real`/zero-`Complex` boundary assertions.
-/

set_option linter.privateModule false

namespace Cslib.Combinatorics.PieriAndKostkaSchurBasis

section Tests

assert_not_exists Real
assert_not_exists Complex

/-! ### 1. Concrete `YoungDiagram`s and bounded SSYT membership -/

private def yd1 : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
private def yd2 : YoungDiagram := YoungDiagram.ofRowLens [2] (by decide)
private def yd11 : YoungDiagram := YoungDiagram.ofRowLens [1, 1] (by decide)
private def yd21 : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)
private def yd111 : YoungDiagram := YoungDiagram.ofRowLens [1, 1, 1] (by decide)
private def yd31 : YoungDiagram := YoungDiagram.ofRowLens [3, 1] (by decide)
private def yd22 : YoungDiagram := YoungDiagram.ofRowLens [2, 2] (by decide)
private def yd211 : YoungDiagram := YoungDiagram.ofRowLens [2, 1, 1] (by decide)
private def yd41 : YoungDiagram := YoungDiagram.ofRowLens [4, 1] (by decide)
private def yd32 : YoungDiagram := YoungDiagram.ofRowLens [3, 2] (by decide)
private def yd2111 : YoungDiagram := YoungDiagram.ofRowLens [2, 1, 1, 1] (by decide)

private theorem mem_yd21_iff (i j : ℕ) :
    (i, j) ∈ yd21 ↔ (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  rw [yd21, YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨hi, hj⟩
    match i, hi, hj with
    | 0, _, hj =>
      have hj' : j < 2 := hj
      omega
    | 1, _, hj =>
      have hj' : j < 1 := hj
      omega
    | _ + 2, hi, _ =>
      have hi' : _ + 2 < 2 := hi
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by decide, by decide⟩

private def mkTab21 (a b c : ℕ) (hab : a ≤ b) (hac : a < c) : SemistandardYoungTableau yd21 where
  entry i j :=
    if (i, j) = (0, 0) then a
    else if (i, j) = (0, 1) then b
    else if (i, j) = (1, 0) then c
    else 0
  row_weak' := by
    intro i j₁ j₂ hj hcell
    rcases (mem_yd21_iff i j₂).mp hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · have hj1 : j₁ = 0 := by omega
      subst hj1; exact hab
    · omega
  col_strict' := by
    intro i₁ i₂ j hi hcell
    rcases (mem_yd21_iff i₂ j).mp hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · omega
    · have hi1 : i₁ = 0 := by omega
      subst hi1; exact hac
  zeros' := by
    intro i j hnot
    have h00 : (i, j) ≠ (0, 0) := fun h =>
      hnot (by cases h; exact (mem_yd21_iff 0 0).mpr (Or.inl ⟨rfl, rfl⟩))
    have h01 : (i, j) ≠ (0, 1) := fun h =>
      hnot (by cases h; exact (mem_yd21_iff 0 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h10 : (i, j) ≠ (1, 0) := fun h =>
      hnot (by cases h; exact (mem_yd21_iff 1 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    simp only [h00, h01, h10, ↓reduceIte]

private def tab21 : SemistandardYoungTableau yd21 := mkTab21 0 0 1 (by decide) (by decide)
private def tab21_012 : SemistandardYoungTableau yd21 := mkTab21 0 1 2 (by decide) (by decide)
private def tab21_021 : SemistandardYoungTableau yd21 := mkTab21 0 2 1 (by decide) (by decide)

private theorem mkTab21_lt {a b c m : ℕ} (hab : a ≤ b) (hac : a < c)
    (ha : a < m) (hb : b < m) (hc : c < m) :
    ∀ x ∈ yd21, mkTab21 a b c hab hac x.fst x.snd < m := by
  intro ⟨i, j⟩ hx
  rcases (mem_yd21_iff i j).mp hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ha
  · exact hb
  · exact hc

private theorem tab21_lt_3 : ∀ c ∈ yd21, tab21 c.fst c.snd < 3 :=
  mkTab21_lt (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem test_mem_boundedSSYTFinset_iff_tab21 :
    tab21 ∈ boundedSSYTFinset yd21 3 ∧
      (tab21 ∈ boundedSSYTFinset yd21 3 ↔ ∀ c ∈ yd21, tab21 c.fst c.snd < 3) :=
  ⟨(mem_boundedSSYTFinset_iff yd21 3 tab21).mpr tab21_lt_3,
    mem_boundedSSYTFinset_iff yd21 3 tab21⟩

private theorem test_mem_boundedSSYTFinset_iff_too_small :
    tab21 ∉ boundedSSYTFinset yd21 1 := by
  rw [mem_boundedSSYTFinset_iff]
  intro h
  have h10 : (1, 0) ∈ yd21 := (mem_yd21_iff 1 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  exact absurd (h (1, 0) h10) (by decide)

private theorem test_boundedSSYTFinset_two_distinct_in_yd21_3 :
    tab21_012 ∈ boundedSSYTFinset yd21 3 ∧
    tab21_021 ∈ boundedSSYTFinset yd21 3 ∧
    tab21_012 ≠ tab21_021 := by
  refine ⟨(mem_boundedSSYTFinset_iff yd21 3 tab21_012).mpr
      (mkTab21_lt (by decide) (by decide) (by decide) (by decide) (by decide)),
    (mem_boundedSSYTFinset_iff yd21 3 tab21_021).mpr
      (mkTab21_lt (by decide) (by decide) (by decide) (by decide) (by decide)),
    fun h => ?_⟩
  have h01 := congrArg (fun T : SemistandardYoungTableau yd21 => T 0 1) h
  exact absurd h01 (by decide)

/-! ### 2. Nontrivial Bender–Knuth involution tests -/

private theorem test_benderKnuthSwap_involutive_tab21 :
    benderKnuthSwap 0 (benderKnuthSwap 0 tab21) = tab21 :=
  benderKnuthSwap_involutive yd21 0 tab21

private theorem test_benderKnuthSwap_count_and_nontrivial_tab21 :
    benderKnuthSwap 0 tab21 ≠ tab21 ∧
    (yd21.cells.filter fun c => benderKnuthSwap 0 tab21 c.fst c.snd = 0).card = 1 ∧
    (yd21.cells.filter fun c => benderKnuthSwap 0 tab21 c.fst c.snd = 1).card = 2 ∧
    (yd21.cells.filter fun c => benderKnuthSwap 0 tab21 c.fst c.snd = 2).card = 0 := by
  have h0 := benderKnuthSwap_count yd21 0 tab21 0
  have h1 := benderKnuthSwap_count yd21 0 tab21 1
  have h2 := benderKnuthSwap_count yd21 0 tab21 2
  have hc0 : (yd21.cells.filter fun c => benderKnuthSwap 0 tab21 c.fst c.snd = 0).card = 1 := by
    rw [h0, Equiv.swap_apply_left]
    decide
  have hc1 : (yd21.cells.filter fun c => benderKnuthSwap 0 tab21 c.fst c.snd = 1).card = 2 := by
    rw [h1, Equiv.swap_apply_right]
    decide
  have hc2 : (yd21.cells.filter fun c => benderKnuthSwap 0 tab21 c.fst c.snd = 2).card = 0 := by
    rw [h2, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    decide
  refine ⟨fun hEq => ?_, hc0, hc1, hc2⟩
  rw [hEq] at hc0
  exact absurd hc0 (by decide)

private theorem test_benderKnuthSwap_lt_tab21 :
    ∀ c ∈ yd21, benderKnuthSwap 0 tab21 c.fst c.snd < 3 :=
  benderKnuthSwap_lt (by decide : 0 + 1 < 3) tab21_lt_3

private theorem test_benderKnuthSwap_entry_of_ne_tab21 :
    benderKnuthSwap 1 tab21 0 0 = 0 :=
  benderKnuthSwap_entry_of_ne 1 tab21 (i := 0) (j := 0) (by decide) (by decide)

private theorem test_benderKnuthSwap_paired_fixed_tab21 :
    benderKnuthSwap 0 tab21 0 0 = 0 ∧ benderKnuthSwap 0 tab21 1 0 = 1 :=
  benderKnuthSwap_paired_fixed 0 tab21 (i := 0) (j := 0)
    ((YoungDiagram.mem_ofRowLens).mpr ⟨by decide, by decide⟩) (by decide) (by decide)

private theorem test_benderKnuthSwap_row_free_count_tab21 :
    ((yd21.row 0).filter fun c =>
      benderKnuthSwap 0 tab21 c.fst c.snd = 0 ∧
        ¬ ((c.fst + 1, c.snd) ∈ yd21 ∧ benderKnuthSwap 0 tab21 (c.fst + 1) c.snd = 1)).card =
      ((yd21.row 0).filter fun c =>
        tab21 c.fst c.snd = 1 ∧ ¬ (0 < c.fst ∧ tab21 (c.fst - 1) c.snd = 0)).card :=
  benderKnuthSwap_row_free_count 0 tab21 0

/-! ### 3. `S_m`-symmetry and vanishing criterion over `ℤ`, `ZMod 1`, `ZMod 2`, `ZMod 4`, `m = 0` -/

private def perm012 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def perm2_01 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem test_isSymmetric_schur_Z_yd21 :
    (schurMvPoly ℤ 3 yd21).IsSymmetric ∧
      MvPolynomial.rename perm012 (schurMvPoly ℤ 3 yd21) = schurMvPoly ℤ 3 yd21 :=
  ⟨isSymmetric_schurMvPoly ℤ 3 yd21, isSymmetric_schurMvPoly ℤ 3 yd21 perm012⟩

private theorem test_isSymmetric_schur_ZMod2_yd21 :
    (schurMvPoly (ZMod 2) 3 yd21).IsSymmetric :=
  isSymmetric_schurMvPoly (ZMod 2) 3 yd21

private theorem test_isSymmetric_schur_ZMod1_yd21 :
    (schurMvPoly (ZMod 1) 3 yd21).IsSymmetric :=
  isSymmetric_schurMvPoly (ZMod 1) 3 yd21

private theorem test_isSymmetric_schur_m0_bot :
    (schurMvPoly ℤ 0 (⊥ : YoungDiagram)).IsSymmetric :=
  isSymmetric_schurMvPoly ℤ 0 ⊥

private theorem test_schur_eq_zero_iff_Z_yd21 :
    schurMvPoly ℤ 3 yd21 ≠ 0 := by
  rw [ne_eq, schurMvPoly_eq_zero_iff ℤ 3 yd21]
  have hlen : yd21.colLen 0 = 2 := by
    rw [← YoungDiagram.length_rowLens, yd21, YoungDiagram.rowLens_length_ofRowLens (by decide)]
    rfl
  omega

private theorem test_schur_eq_zero_iff_ZMod4_yd111 :
    MvPolynomial.rename perm2_01 (schurMvPoly (ZMod 4) 2 yd111) = schurMvPoly (ZMod 4) 2 yd111 ∧
      schurMvPoly (ZMod 4) 2 yd111 = 0 := by
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨isSymmetric_schurMvPoly (ZMod 4) 2 yd111 perm2_01,
    (schurMvPoly_eq_zero_iff (ZMod 4) 2 yd111).mpr ?_⟩
  have hlen : yd111.colLen 0 = 3 := by
    rw [← YoungDiagram.length_rowLens, yd111, YoungDiagram.rowLens_length_ofRowLens (by decide)]
    rfl
  omega

private theorem test_schur_eq_zero_iff_m0_yd1 :
    schurMvPoly ℤ 0 yd1 = 0 := by
  rw [schurMvPoly_eq_zero_iff ℤ 0 yd1]
  have hlen : yd1.colLen 0 = 1 := by
    rw [← YoungDiagram.length_rowLens, yd1, YoungDiagram.rowLens_length_ofRowLens (by decide)]
    rfl
  omega

/-! ### 4. Horizontal and vertical strips and Pieri rules against `MvPolynomial.hsymm`/`esymm` -/

private theorem test_strips_concrete :
    IsHorizStrip yd21 yd31 1 ∧
    IsHorizStrip yd21 yd22 1 ∧
    IsHorizStrip yd21 yd211 1 ∧
    IsHorizStrip yd21 yd41 2 ∧
    IsHorizStrip yd21 yd32 2 ∧
    ¬ IsHorizStrip ⊥ yd11 2 ∧
    ¬ IsHorizStrip yd21 yd2111 2 ∧
    IsVertStrip yd21 yd211 1 ∧
    IsVertStrip yd21 yd22 1 ∧
    IsVertStrip yd21 yd2111 2 ∧
    IsVertStrip yd1 yd11 1 ∧
    ¬ IsVertStrip ⊥ yd2 2 ∧
    ¬ IsVertStrip yd21 yd41 2 := by
  decide

private theorem test_pieri_horiz_Z_yd21 :
    schurMvPoly ℤ 3 yd21 * MvPolynomial.hsymm (Fin 3) ℤ 2 =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition (yd21.card + 2))).filter
          (fun p => IsHorizStrip yd21 (YoungDiagram.ofPartition p) 2),
        schurMvPoly ℤ 3 (YoungDiagram.ofPartition mu) :=
  pieri_horizontal_schur ℤ 3 yd21 2

private theorem test_pieri_horiz_ZMod2_yd21 :
    schurMvPoly (ZMod 2) 3 yd21 * MvPolynomial.hsymm (Fin 3) (ZMod 2) 2 =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition (yd21.card + 2))).filter
          (fun p => IsHorizStrip yd21 (YoungDiagram.ofPartition p) 2),
        schurMvPoly (ZMod 2) 3 (YoungDiagram.ofPartition mu) :=
  pieri_horizontal_schur (ZMod 2) 3 yd21 2

private theorem test_pieri_horiz_ZMod4_yd21 :
    schurMvPoly (ZMod 4) 3 yd21 * MvPolynomial.hsymm (Fin 3) (ZMod 4) 1 =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition (yd21.card + 1))).filter
          (fun p => IsHorizStrip yd21 (YoungDiagram.ofPartition p) 1),
        schurMvPoly (ZMod 4) 3 (YoungDiagram.ofPartition mu) :=
  pieri_horizontal_schur (ZMod 4) 3 yd21 1

private theorem test_pieri_horiz_ZMod1_yd21 :
    schurMvPoly (ZMod 1) 2 yd21 * MvPolynomial.hsymm (Fin 2) (ZMod 1) 2 =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition (yd21.card + 2))).filter
          (fun p => IsHorizStrip yd21 (YoungDiagram.ofPartition p) 2),
        schurMvPoly (ZMod 1) 2 (YoungDiagram.ofPartition mu) :=
  pieri_horizontal_schur (ZMod 1) 2 yd21 2

private theorem test_pieri_horiz_m0_bot :
    schurMvPoly ℤ 0 ⊥ * MvPolynomial.hsymm (Fin 0) ℤ 2 =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition ((⊥ : YoungDiagram).card + 2))).filter
          (fun p => IsHorizStrip ⊥ (YoungDiagram.ofPartition p) 2),
        schurMvPoly ℤ 0 (YoungDiagram.ofPartition mu) :=
  pieri_horizontal_schur ℤ 0 ⊥ 2

private theorem test_pieri_vert_Z_yd21 :
    schurMvPoly ℤ 3 yd21 * MvPolynomial.esymm (Fin 3) ℤ 2 =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition (yd21.card + 2))).filter
          (fun p => IsVertStrip yd21 (YoungDiagram.ofPartition p) 2),
        schurMvPoly ℤ 3 (YoungDiagram.ofPartition mu) :=
  pieri_vertical_schur ℤ 3 yd21 2

private theorem test_pieri_vert_ZMod2_yd21 :
    schurMvPoly (ZMod 2) 3 yd21 * MvPolynomial.esymm (Fin 3) (ZMod 2) 2 =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition (yd21.card + 2))).filter
          (fun p => IsVertStrip yd21 (YoungDiagram.ofPartition p) 2),
        schurMvPoly (ZMod 2) 3 (YoungDiagram.ofPartition mu) :=
  pieri_vertical_schur (ZMod 2) 3 yd21 2

private theorem test_pieri_vert_ZMod4_yd21 :
    schurMvPoly (ZMod 4) 3 yd21 * MvPolynomial.esymm (Fin 3) (ZMod 4) 1 =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition (yd21.card + 1))).filter
          (fun p => IsVertStrip yd21 (YoungDiagram.ofPartition p) 1),
        schurMvPoly (ZMod 4) 3 (YoungDiagram.ofPartition mu) :=
  pieri_vertical_schur (ZMod 4) 3 yd21 1

private theorem test_pieri_vert_ZMod1_yd21 :
    schurMvPoly (ZMod 1) 2 yd21 * MvPolynomial.esymm (Fin 2) (ZMod 1) 2 =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition (yd21.card + 2))).filter
          (fun p => IsVertStrip yd21 (YoungDiagram.ofPartition p) 2),
        schurMvPoly (ZMod 1) 2 (YoungDiagram.ofPartition mu) :=
  pieri_vertical_schur (ZMod 1) 2 yd21 2

private theorem test_pieri_vert_m0_bot :
    schurMvPoly ℤ 0 ⊥ * MvPolynomial.esymm (Fin 0) ℤ 2 =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition ((⊥ : YoungDiagram).card + 2))).filter
          (fun p => IsVertStrip ⊥ (YoungDiagram.ofPartition p) 2),
        schurMvPoly ℤ 0 (YoungDiagram.ofPartition mu) :=
  pieri_vertical_schur ℤ 0 ⊥ 2

/-! ### 5. Kostka numbers and dominance unitriangularity -/

private theorem yd111_colLen0 : yd111.colLen 0 = 3 := by
  rw [YoungDiagram.colLen_eq_card]; decide

private theorem tab21_012_in_kostka_111 :
    tab21_012 ∈ (boundedSSYTFinset yd21 (yd111.colLen 0)).filter (fun T =>
      ∀ a : Fin (yd111.colLen 0),
        (yd21.cells.filter fun c => T c.fst c.snd = a.val).card = yd111.rowLen a.val) := by
  refine Finset.mem_filter.mpr ⟨(mem_boundedSSYTFinset_iff yd21 _ _).mpr ?_, fun a => ?_⟩
  · rw [yd111_colLen0]
    exact mkTab21_lt (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [YoungDiagram.rowLen_eq_card]
    have ha : a.val < 3 := yd111_colLen0 ▸ a.isLt
    match h : a.val, ha with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | _ + 3, ha => omega

private theorem tab21_021_in_kostka_111 :
    tab21_021 ∈ (boundedSSYTFinset yd21 (yd111.colLen 0)).filter (fun T =>
      ∀ a : Fin (yd111.colLen 0),
        (yd21.cells.filter fun c => T c.fst c.snd = a.val).card = yd111.rowLen a.val) := by
  refine Finset.mem_filter.mpr ⟨(mem_boundedSSYTFinset_iff yd21 _ _).mpr ?_, fun a => ?_⟩
  · rw [yd111_colLen0]
    exact mkTab21_lt (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [YoungDiagram.rowLen_eq_card]
    have ha : a.val < 3 := yd111_colLen0 ▸ a.isLt
    match h : a.val, ha with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | _ + 3, ha => omega

private theorem test_kostka_21_111_ge_two :
    2 ≤ kostkaNum yd21 yd111 := by
  unfold kostkaNum
  have hne : tab21_012 ≠ tab21_021 := fun h =>
    absurd (congrArg (fun T : SemistandardYoungTableau yd21 => T 0 1) h) (by decide)
  exact Finset.one_lt_card.mpr ⟨tab21_012, tab21_012_in_kostka_111, tab21_021,
    tab21_021_in_kostka_111, hne⟩

private theorem test_kostka_111_21_eq_zero : kostkaNum yd111 yd21 = 0 := by
  by_contra hne
  have hdom := dominatedBy_of_kostkaNum_ne_zero hne
  have hk := hdom.2 1
  simp only [Finset.sum_range_one, YoungDiagram.rowLen_eq_card] at hk
  exact absurd hk (by decide)

private theorem test_kostka_22_31_eq_zero : kostkaNum yd22 yd31 = 0 := by
  by_contra hne
  have hdom := dominatedBy_of_kostkaNum_ne_zero hne
  have hk := hdom.2 1
  simp only [Finset.sum_range_one, YoungDiagram.rowLen_eq_card] at hk
  exact absurd hk (by decide)

private theorem test_kostkaNum_self_yd21 : kostkaNum yd21 yd21 = 1 :=
  kostkaNum_self yd21

private theorem test_kostkaNum_self_bot : kostkaNum ⊥ ⊥ = 1 :=
  kostkaNum_self ⊥

private theorem test_dominatedBy_of_kostka_21_111 :
    DominatedBy yd111 yd21 :=
  dominatedBy_of_kostkaNum_ne_zero (lam := yd21) (mu := yd111) (by
    have := test_kostka_21_111_ge_two; omega)

/-! ### 6. Free `R`-module Schur basis of `MvPolynomial.symmetricSubalgebra` -/

private def bYd21 : BoundedYoungDiagram 3 :=
  ⟨yd21, by
    rw [← YoungDiagram.length_rowLens, yd21, YoungDiagram.rowLens_length_ofRowLens (by decide)]
    decide⟩

private def bYd11 : BoundedYoungDiagram 2 :=
  ⟨yd11, by
    rw [← YoungDiagram.length_rowLens, yd11, YoungDiagram.rowLens_length_ofRowLens (by decide)]
    decide⟩

private def bBot0 : BoundedYoungDiagram 0 :=
  ⟨⊥, by
    rw [← YoungDiagram.length_rowLens]
    have h0 : (⊥ : YoungDiagram).rowLens = [] := by
      have h := (⊥ : YoungDiagram).sum_rowLens_eq_card
      simp only [YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty] at h
      cases hp : (⊥ : YoungDiagram).rowLens with
      | nil => rfl
      | cons a t =>
        have ha := (⊥ : YoungDiagram).pos_of_mem_rowLens a (hp ▸ List.mem_cons_self)
        simp only [hp, List.sum_cons] at h
        omega
    rw [h0]
    decide⟩

private theorem test_schurBasis_apply_Z :
    (schurBasisSymmetricSubalgebra ℤ 3 bYd21).val = schurMvPoly ℤ 3 bYd21.val :=
  schurBasisSymmetricSubalgebra_apply ℤ 3 bYd21

private theorem test_schurBasis_apply_ZMod2 :
    (schurBasisSymmetricSubalgebra (ZMod 2) 3 bYd21).val = schurMvPoly (ZMod 2) 3 bYd21.val :=
  schurBasisSymmetricSubalgebra_apply (ZMod 2) 3 bYd21

private theorem test_schurBasis_apply_ZMod4 :
    (schurBasisSymmetricSubalgebra (ZMod 4) 2 bYd11).val = schurMvPoly (ZMod 4) 2 bYd11.val :=
  schurBasisSymmetricSubalgebra_apply (ZMod 4) 2 bYd11

private theorem test_schurBasis_apply_ZMod1 :
    (schurBasisSymmetricSubalgebra (ZMod 1) 3 bYd21).val = schurMvPoly (ZMod 1) 3 bYd21.val :=
  schurBasisSymmetricSubalgebra_apply (ZMod 1) 3 bYd21

private theorem test_schurBasis_apply_m0 :
    (schurBasisSymmetricSubalgebra ℤ 0 bBot0).val = schurMvPoly ℤ 0 bBot0.val :=
  schurBasisSymmetricSubalgebra_apply ℤ 0 bBot0

private theorem test_schurBasis_repr_self :
    (schurBasisSymmetricSubalgebra ℤ 3).repr (schurBasisSymmetricSubalgebra ℤ 3 bYd21) bYd21 = 1 :=
  by simp only [Module.Basis.repr_self, Finsupp.single_eq_same]

/-! ### 7. Exhaustive `#print axioms` guards for all 25 public declarations -/

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.boundedSSYTFinset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boundedSSYTFinset

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.mem_boundedSSYTFinset_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_boundedSSYTFinset_iff

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.schurMvPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schurMvPoly

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.benderKnuthSwap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms benderKnuthSwap

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.benderKnuthSwap_involutive'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms benderKnuthSwap_involutive

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.benderKnuthSwap_count'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms benderKnuthSwap_count

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.benderKnuthSwap_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms benderKnuthSwap_lt

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.benderKnuthSwap_entry_of_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms benderKnuthSwap_entry_of_ne

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.benderKnuthSwap_paired_fixed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms benderKnuthSwap_paired_fixed

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.benderKnuthSwap_row_free_count'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms benderKnuthSwap_row_free_count

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.isSymmetric_schurMvPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSymmetric_schurMvPoly

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.schurMvPoly_eq_zero_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schurMvPoly_eq_zero_iff

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.IsHorizStrip'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsHorizStrip

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.instDecidableIsHorizStrip'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableIsHorizStrip

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.IsVertStrip'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsVertStrip

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.instDecidableIsVertStrip'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableIsVertStrip

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.pieri_horizontal_schur'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pieri_horizontal_schur

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.pieri_vertical_schur'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pieri_vertical_schur

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.DominatedBy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DominatedBy

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.kostkaNum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kostkaNum

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.kostkaNum_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kostkaNum_self

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.dominatedBy_of_kostkaNum_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dominatedBy_of_kostkaNum_ne_zero

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.BoundedYoungDiagram'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoundedYoungDiagram

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.schurBasisSymmetricSubalgebra'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schurBasisSymmetricSubalgebra

/--
info: 'Cslib.Combinatorics.PieriAndKostkaSchurBasis.schurBasisSymmetricSubalgebra_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schurBasisSymmetricSubalgebra_apply

end Tests

end Cslib.Combinatorics.PieriAndKostkaSchurBasis
