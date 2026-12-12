/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.WittQuadratic.Basic
public import CslibFrontier.Foundations.LinearAlgebra.WittQuadratic.Hyperbolic
public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import CslibFrontier.Tactic.FinsetCard
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# C. Chevalley (1935) / L. E. Dickson Odd-Finite-Field Quadratic Forms

Formalizes the complete classification and point-counting theory of nondegenerate symmetric
quadratic forms over finite fields of odd characteristic (`ringChar F ≠ 2`, strictly zero-`Real`,
zero-`Complex`):

1. **Isotropy and binary anisotropy:** every nondegenerate symmetric matrix of size `n ≥ 3` over
   an odd finite field has a nonzero isotropic vector, whereas dimension `2` admits a nondegenerate
   anisotropic form.
2. **Chevalley–Dickson congruence classification:** `IsMatCongruent A B ↔ IsSquare (A.det * B.det)`
   for nondegenerate symmetric matrices `A, B`.
3. **Exact quadric zero counts and Witt indices:** closed-form cardinalities of
   `{x : Fin n → F | symmQuad A x = 0}` and exact values of `wittIndex A` in all four
   parity/discriminant regimes (`n = 0`, `Odd n`, `Even n` split, `Even n` non-split).

## Main results

* `Cslib.LinearAlgebra.WittAndCartanDieudonne.chevalley_exists_isotropic_and_binary_anisotropic`:
  isotropy for `n ≥ 3` and existence of an anisotropic binary form over every odd finite field.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.chevalley_dickson_isMatCongruent_iff`:
  determinant-square congruence classification for nondegenerate symmetric matrices.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.card_symmQuad_eq_zero_finiteField`: exact zero-locus
  cardinalities and Witt indices in all four parity/discriminant regimes.

## Implementation notes

* `card_symmQuad_eq_zero_hyperbolicSum_block` reuses
  `hyperbolicSum_succ_blockDiag_eq_submatrix` from
  `CslibFrontier/Foundations/LinearAlgebra/WittQuadratic/Hyperbolic.lean` to reduce `H_{w + 1} ⊕ C`
  to `H_1 ⊕ (H_w ⊕ C)` in a single rewrite, and packages its four closed forms in the private
  `Prop`-valued structure `HyperbolicQuadricCounts`.
* `not_isSquare_neg_det_of_anisotropic_two` isolates the binary discriminant criterion
  (`IsAnisotropic C → ¬ IsSquare (-C.det)` for `2 × 2` symmetric `C`).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.WittAndCartanDieudonne

universe u

section FiniteFieldSquares

variable {F : Type u} [Field F]

/-- Over a finite field of odd characteristic, the image of squaring has size `(q + 1) / 2`. -/
private theorem two_mul_card_squares_finiteField [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0) :
    2 * (Finset.univ.image fun x : F => x * x).card = Fintype.card F + 1 := by
  set S : Finset F := Finset.univ.image fun x : F => x * x
  have h0S : (0 : F) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, mul_zero 0⟩
  have hfib : (Finset.univ : Finset F).card =
      ∑ s ∈ S, (Finset.univ.filter fun x : F => x * x = s).card :=
    Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have hfib0 : (Finset.univ.filter fun x : F => x * x = 0).card = 1 := by
    have heq : (Finset.univ.filter fun x : F => x * x = 0) = {0} := by
      ext x
      simp [mul_eq_zero]
    rw [heq, Finset.card_singleton]
  have hfib_nz : ∀ s ∈ S.erase 0, (Finset.univ.filter fun x : F => x * x = s).card = 2 := by
    intro s hs
    have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).left
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hs).right
    have hr0 : r ≠ 0 := fun h => hs0 (by simp [h])
    have hr_neg : r ≠ -r := fun h => by
      have h2r : (2 : F) * r = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2r).elim h2 hr0
    have heq : (Finset.univ.filter fun x : F => x * x = r * r) = {r, -r} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        have hfac : (x - r) * (x + r) = 0 := by linear_combination h
        rcases mul_eq_zero.mp hfac with h1 | h1
        · left
          exact sub_eq_zero.mp h1
        · right
          exact eq_neg_of_add_eq_zero_left h1
      · rintro (rfl | rfl) <;> ring
    rw [heq, Finset.card_pair hr_neg]
  rw [Finset.card_univ, ← Finset.add_sum_erase S _ h0S, hfib0,
    Finset.sum_congr rfl hfib_nz, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem h0S] at hfib
  have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, h0S⟩
  omega

/-- Pigeonhole representation `a x² + b y² = c` over any finite field of odd characteristic. -/
private theorem exists_weighted_sum_two_squares [Finite F] (h2 : (2 : F) ≠ 0)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (c : F) :
    ∃ x y : F, a * (x * x) + b * (y * y) = c := by
  classical
  cases nonempty_fintype F
  set S : Finset F := Finset.univ.image fun x : F => x * x
  have h2S : 2 * S.card = Fintype.card F + 1 := two_mul_card_squares_finiteField h2
  let A : Finset F := S.image fun s => a * s
  let B : Finset F := S.image fun s => c - b * s
  have hA : A.card = S.card :=
    Finset.card_image_of_injective S fun s₁ s₂ h => mul_left_cancel₀ ha h
  have hB : B.card = S.card :=
    Finset.card_image_of_injective S fun s₁ s₂ h => by
      have hmul : b * s₁ = b * s₂ := by linear_combination -h
      exact mul_left_cancel₀ hb hmul
  have hnotdisj : ¬ Disjoint A B := by finset_card
  rw [Finset.not_disjoint_iff] at hnotdisj
  obtain ⟨z, hzA, hzB⟩ := hnotdisj
  obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hzA
  obtain ⟨s₂, hs₂, hzB'⟩ := Finset.mem_image.mp hzB
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs₁
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hs₂
  exact ⟨x, y, by linear_combination -hzB'⟩

end FiniteFieldSquares

section ChevalleyClassification

variable {F : Type u} [Field F] [Finite F]

/-- **C. Chevalley (1935) isotropy for `n ≥ 3`** over odd-characteristic finite fields, paired with
the existence of a nondegenerate anisotropic binary form in dimension `2`. -/
theorem chevalley_exists_isotropic_and_binary_anisotropic (hchar : ringChar F ≠ 2) :
    (∀ {n : ℕ}, 3 ≤ n → ∀ {A : Matrix (Fin n) (Fin n) F}, A.IsSymm → IsUnit A.det →
      ∃ x : Fin n → F, x ≠ 0 ∧ symmQuad A x = 0) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) F, A.IsSymm ∧ IsUnit A.det ∧ IsAnisotropic A) := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  constructor
  · intro n hn A hA hAdet
    obtain ⟨d, P, hPdet, hPeq⟩ := exists_isMatCongruent_diagonal h2 hA
    have hd_ne := diag_entries_ne_zero_of_isMatCongruent hAdet ⟨P, hPdet, hPeq⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    obtain ⟨x0, x1, hxy⟩ :=
      exists_weighted_sum_two_squares h2 (hd_ne i0) (hd_ne i1) (-d i2)
    let y : Fin n → F := fun i =>
      if i = i0 then x0 else if i = i1 then x1 else if i = i2 then 1 else 0
    have h01 : i0 ≠ i1 := fun h => by
      have hval := congrArg Fin.val h
      simp [i0, i1] at hval
    have h02 : i0 ≠ i2 := fun h => by
      have hval := congrArg Fin.val h
      simp [i0, i2] at hval
    have h12 : i1 ≠ i2 := fun h => by
      have hval := congrArg Fin.val h
      simp [i1, i2] at hval
    have hy_ne : y ≠ 0 := fun h0 => by
      have h2' := congrFun h0 i2
      simp [y, h02.symm, h12.symm] at h2'
    have hq_y : symmQuad (Matrix.diagonal d) y = 0 := by
      simp only [symmQuad, symmPair, dotProduct, Matrix.mulVec_diagonal]
      have hsupp : ∀ i : Fin n, i ∉ ({i0, i1, i2} : Finset (Fin n)) → y i * (d i * y i) = 0 := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        obtain ⟨hn0, hn1, hn2⟩ := hi
        simp [y, hn0, hn1, hn2]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1, i2} : Finset (Fin n)))
        (fun i _ hi => hsupp i hi)]
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      simp only [y, ↓reduceIte, h01.symm, h02.symm, h12.symm]
      linear_combination hxy
    refine ⟨P.mulVec y, ?_, ?_⟩
    · intro h0
      have h1 : y = 0 := by
        have hmul := congrArg P⁻¹.mulVec h0
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hmul
      exact hy_ne h1
    · rw [← symmQuad_conj, hPeq, hq_y]
  · cases nonempty_fintype F
    obtain ⟨u, hu_nsq⟩ := FiniteField.exists_nonsquare hchar
    have hu0 : u ≠ 0 := fun h => hu_nsq (h ▸ IsSquare.zero)
    refine ⟨Matrix.diagonal ![1, -u], Matrix.isSymm_diagonal _, ?_, ?_⟩
    · rw [Matrix.det_diagonal, Fin.prod_univ_two, isUnit_iff_ne_zero]
      simp [hu0]
    · intro x hx hq
      simp only [symmQuad, symmPair, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hq
      by_cases hx1 : x 1 = 0
      · rw [hx1, mul_zero, mul_zero, add_zero, one_mul] at hq
        have hx0 : x 0 = 0 := mul_self_eq_zero.mp hq
        exact hx (funext fun i => by fin_cases i <;> assumption)
      · refine hu_nsq ⟨x 0 * (x 1)⁻¹, ?_⟩
        field_simp [hx1]
        linear_combination -hq

/-- Any nondegenerate `2 × 2` diagonal matrix `diag(a, b)` over an odd finite field is congruent to
`diag(1, a * b)`. -/
private theorem diag_two_congr_one_mul_finiteField (h2 : (2 : F) ≠ 0)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsMatCongruent (Matrix.diagonal ![a, b]) (Matrix.diagonal ![1, a * b]) := by
  obtain ⟨x, y, hxy⟩ := exists_weighted_sum_two_squares h2 ha hb 1
  let P : Matrix (Fin 2) (Fin 2) F := !![x, -b * y; y, a * x]
  have hPdet : IsUnit P.det := by
    rw [Matrix.det_fin_two_of]
    have hdet1 : x * (a * x) - -b * y * y = 1 := by linear_combination hxy
    rw [hdet1]
    exact isUnit_one
  refine ⟨P, hPdet, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hxy
  · ring
  · ring
  · linear_combination a * b * hxy

/-- Every nondegenerate diagonal matrix over an odd finite field is congruent to
`diag(1, …, 1, ∏ d)`. -/
private theorem diag_congr_ones_last_finiteField (h2 : (2 : F) ≠ 0) :
    ∀ {m : ℕ} (d : Fin (m + 1) → F), (∀ i, d i ≠ 0) →
      IsMatCongruent (Matrix.diagonal d)
        (Matrix.diagonal (fun i : Fin (m + 1) =>
          if i.val = m then ∏ j : Fin (m + 1), d j else 1)) := by
  intro m
  induction m with
  | zero =>
    intro d _
    have heq : Matrix.diagonal d =
        Matrix.diagonal (fun i : Fin 1 => if i.val = 0 then ∏ j : Fin 1, d j else 1) := by
      congr 1
      ext i
      fin_cases i
      simp
    rw [heq]
    exact IsMatCongruent.refl _
  | succ m ih =>
    intro d hd
    -- Reduce `(d 0, d 1) ↦ (1, d 0 * d 1)`, then induct on the `(m + 1)`-tail `d_tail`.
    let d_tail : Fin (m + 1) → F := Fin.cons (d 0 * d 1) (fun i : Fin m => d i.succ.succ)
    have hdt_ne : ∀ i : Fin (m + 1), d_tail i ≠ 0 :=
      Fin.cases (mul_ne_zero (hd 0) (hd 1)) (fun i => hd i.succ.succ)
    let e2 : Fin (2 + m) ≃ Fin (m + 2) := finCongr (by omega)
    let e1 : Fin (1 + (m + 1)) ≃ Fin (m + 2) := finCongr (by omega)
    let d_rest : Fin m → F := fun i => d i.succ.succ
    have hblock_diag : ∀ {p q : ℕ} (hpq : p + q = m + 2) (a : Fin p → F) (b : Fin q → F),
        (matBlockDiag (Matrix.diagonal a) (Matrix.diagonal b)).submatrix
          (finCongr hpq).symm (finCongr hpq).symm =
          Matrix.diagonal (fun i : Fin (m + 2) =>
            if hi : i.val < p then a ⟨i.val, hi⟩ else b ⟨i.val - p, by omega⟩) := by
      intro p q hpq a b
      ext i j
      simp only [Matrix.submatrix_apply, matBlockDiag_apply, finCongr_symm, finCongr_apply,
        Fin.val_cast]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i.val < p <;> simp [hi]
      · rw [Matrix.diagonal_apply_ne _ hij]
        by_cases hi : i.val < p <;> by_cases hj : j.val < p
        · have hne : (⟨i.val, hi⟩ : Fin p) ≠ ⟨j.val, hj⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
          simp [hi, hj, hne]
        · simp [hi, hj]
        · simp [hi, hj]
        · have hne : (⟨i.val - p, by omega⟩ : Fin q) ≠ ⟨j.val - p, by omega⟩ := fun h => by
            have hval := Fin.mk.inj h
            exact hij (Fin.ext (by omega))
          simp [hi, hj, hne]
    have hsplit2 : Matrix.diagonal d =
        (matBlockDiag (Matrix.diagonal ![d 0, d 1]) (Matrix.diagonal d_rest)).submatrix
          e2.symm e2.symm := by
      rw [hblock_diag (by omega : 2 + m = m + 2)]
      congr 1
      ext i
      by_cases hi : i.val < 2
      · rw [dite_eq_left hi]
        have h01 : i.val = 0 ∨ i.val = 1 := by omega
        rcases h01 with h0 | h1
        · have hi0 : i = 0 := Fin.ext h0
          subst hi0
          simp
        · have hi1 : i = 1 := Fin.ext h1
          subst hi1
          simp
      · rw [dite_eq_right hi]
        dsimp only [d_rest]
        congr 1
        apply Fin.ext
        simp
        omega
    have hstep1 : IsMatCongruent (Matrix.diagonal d)
        ((matBlockDiag (Matrix.diagonal ![1, d 0 * d 1]) (Matrix.diagonal d_rest)).submatrix
          e2.symm e2.symm) := by
      rw [hsplit2]
      exact (matBlockDiag_congr (diag_two_congr_one_mul_finiteField h2 (hd 0) (hd 1))
        (IsMatCongruent.refl (Matrix.diagonal d_rest))).submatrix e2.symm
    have hmid_eq :
        (matBlockDiag (Matrix.diagonal ![1, d 0 * d 1]) (Matrix.diagonal d_rest)).submatrix
          e2.symm e2.symm =
        (matBlockDiag (Matrix.diagonal ![(1 : F)]) (Matrix.diagonal d_tail)).submatrix
          e1.symm e1.symm := by
      rw [hblock_diag (by omega : 2 + m = m + 2), hblock_diag (by omega : 1 + (m + 1) = m + 2)]
      congr 1
      ext i
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · by_cases hi1 : i.val = 1
        · simp [hi1, d_tail]
        · rw [dite_eq_right (by omega : ¬ i.val < 2), dite_eq_right (by omega : ¬ i.val < 1)]
          have hsucc : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) = Fin.succ ⟨i.val - 2, by omega⟩ := by
            apply Fin.ext
            simp
            omega
          rw [hsucc]
          dsimp only [d_tail, d_rest]
          rw [Fin.cons_succ]
    have hstep2 : IsMatCongruent
        ((matBlockDiag (Matrix.diagonal ![(1 : F)]) (Matrix.diagonal d_tail)).submatrix
          e1.symm e1.symm)
        ((matBlockDiag (Matrix.diagonal ![(1 : F)])
          (Matrix.diagonal fun i : Fin (m + 1) =>
            if i.val = m then ∏ j : Fin (m + 1), d_tail j else 1)).submatrix
          e1.symm e1.symm) :=
      (matBlockDiag_congr (IsMatCongruent.refl (Matrix.diagonal ![(1 : F)]))
        (ih d_tail hdt_ne)).submatrix e1.symm
    have hprod_eq : (∏ j : Fin (m + 1), d_tail j) = ∏ j : Fin (m + 2), d j := by
      rw [Fin.prod_univ_succ]
      conv_rhs => rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [d_tail, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one, mul_assoc]
    have hfinal_eq :
        (matBlockDiag (Matrix.diagonal ![(1 : F)])
          (Matrix.diagonal fun i : Fin (m + 1) =>
            if i.val = m then ∏ j : Fin (m + 1), d_tail j else 1)).submatrix
          e1.symm e1.symm =
        Matrix.diagonal (fun i : Fin (m + 2) =>
          if i.val = m + 1 then ∏ j : Fin (m + 2), d j else 1) := by
      rw [hblock_diag (by omega : 1 + (m + 1) = m + 2)]
      congr 1
      ext i
      by_cases hi0 : i.val < 1
      · have hi_eq : i.val = 0 := by omega
        simp [hi_eq]
      · rw [dite_eq_right hi0, hprod_eq]
        have hiff : i.val - 1 = m ↔ i.val = m + 1 := by omega
        simp [hiff]
    rw [hmid_eq] at hstep1
    rw [hfinal_eq] at hstep2
    exact hstep1.trans hstep2

/-- **Chevalley–Dickson complete classification (`iff`)**: two nondegenerate symmetric matrices over
an odd-characteristic finite field are congruent iff the product of their determinants is a
square. -/
theorem chevalley_dickson_isMatCongruent_iff (hchar : ringChar F ≠ 2) {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) F}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hB : B.IsSymm) (hBdet : IsUnit B.det) :
    IsMatCongruent A B ↔ IsSquare (A.det * B.det) := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  constructor
  · intro hAB
    exact hAB.isSquare_det_mul
  · intro hsq
    cases n with
    | zero =>
      have hAB : A = B := by
        ext i
        exact i.elim0
      rw [hAB]
      exact IsMatCongruent.refl B
    | succ m =>
      have hcan : ∀ {X : Matrix (Fin (m + 1)) (Fin (m + 1)) F}, X.IsSymm → IsUnit X.det →
          IsMatCongruent X (Matrix.diagonal fun i : Fin (m + 1) =>
            if i.val = m then X.det else 1) := by
        intro X hX hXdet
        obtain ⟨d, P, hPdet, hPeq⟩ := exists_isMatCongruent_diagonal h2 hX
        have hdet_d : (∏ j : Fin (m + 1), d j) = P.det * P.det * X.det := by
          rw [← Matrix.det_diagonal, ← hPeq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
          ring
        have hd_ne : ∀ i, d i ≠ 0 :=
          diag_entries_ne_zero_of_isMatCongruent hXdet ⟨P, hPdet, hPeq⟩
        have h1 : IsMatCongruent X (Matrix.diagonal fun i : Fin (m + 1) =>
            if i.val = m then ∏ j : Fin (m + 1), d j else 1) :=
          IsMatCongruent.trans ⟨P, hPdet, hPeq⟩ (diag_congr_ones_last_finiteField h2 d hd_ne)
        let s : Fin (m + 1) → F := fun i => if i.val = m then P.det⁻¹ else 1
        have hscale : IsMatCongruent
            (Matrix.diagonal fun i : Fin (m + 1) =>
              if i.val = m then ∏ j : Fin (m + 1), d j else 1)
            (Matrix.diagonal fun i : Fin (m + 1) => if i.val = m then X.det else 1) := by
          refine ⟨Matrix.diagonal s, ?_, ?_⟩
          · rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
            refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
            by_cases hi : i.val = m <;> simp [s, hi, hPdet.ne_zero]
          · ext i j
            simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_apply, s]
            by_cases hij : i = j
            · subst hij
              by_cases hi : i.val = m
              · simp only [↓reduceIte, hi, hdet_d]
                field_simp [hPdet.ne_zero]
              · simp [hi]
            · simp [hij]
        exact h1.trans hscale
      have hA_can := hcan hA hAdet
      have hB_can := hcan hB hBdet
      obtain ⟨r, hr⟩ := hsq
      have hr_ne : r ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hr
        exact mul_ne_zero hAdet.ne_zero hBdet.ne_zero hr
      let c : F := r * A.det⁻¹
      have hc_ne : c ≠ 0 := mul_ne_zero hr_ne (inv_ne_zero hAdet.ne_zero)
      have hc_eq : c * c * A.det = B.det := by
        dsimp only [c]
        have hdet : A.det * B.det = r * r := hr
        field_simp [hAdet.ne_zero]
        linear_combination -hdet
      let s : Fin (m + 1) → F := fun i => if i.val = m then c else 1
      have hAB_can : IsMatCongruent
          (Matrix.diagonal fun i : Fin (m + 1) => if i.val = m then A.det else 1)
          (Matrix.diagonal fun i : Fin (m + 1) => if i.val = m then B.det else 1) := by
        refine ⟨Matrix.diagonal s, ?_, ?_⟩
        · rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
          refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
          by_cases hi : i.val = m <;> simp [s, hi, hc_ne]
        · ext i j
          simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_apply, s]
          by_cases hij : i = j
          · subst hij
            by_cases hi : i.val = m
            · simp only [↓reduceIte, hi]
              linear_combination hc_eq
            · simp [hi]
          · simp [hij]
      exact hA_can.trans (hAB_can.trans hB_can.symm)

end ChevalleyClassification

section QuadricCounts

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

private theorem card_symmQuad_eq_zero_of_congr {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) F} (hAB : IsMatCongruent A B) :
    (Finset.univ.filter fun x : Fin n → F => symmQuad A x = 0).card =
      (Finset.univ.filter fun x : Fin n → F => symmQuad B x = 0).card := by
  rcases hAB with ⟨P, hPdet, rfl⟩
  refine Finset.card_bij (fun x _ => P⁻¹.mulVec x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [symmQuad_conj, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet, Matrix.one_mulVec]
    exact hx
  · intro x₁ _ x₂ _ h
    have hmul := congrArg P.mulVec h
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨P.mulVec y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← symmQuad_conj]⟩, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mulVec]

private theorem card_symmQuad_eq_zero_submatrix {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (e : Fin n ≃ Fin m) :
    (Finset.univ.filter fun x : Fin n → F => symmQuad (A.submatrix e e) x = 0).card =
      (Finset.univ.filter fun y : Fin m → F => symmQuad A y = 0).card := by
  have hq : ∀ x : Fin n → F, symmQuad (A.submatrix e e) x = symmQuad A (x ∘ e.symm) := by
    intro x
    simp only [symmQuad, symmPair, dotProduct, Matrix.mulVec, Matrix.submatrix_apply,
      Function.comp_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => by simp
  refine Finset.card_bij (fun x _ => x ∘ e.symm) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rwa [← hq x]
  · intro x₁ _ x₂ _ h
    ext i
    have hi := congrFun h (e i)
    simpa using hi
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y ∘ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hq]
      have hcomp : (y ∘ e) ∘ e.symm = y := by
        ext j
        simp
      rwa [hcomp]
    · ext j
      simp

/-- Recurrence for the zero count when prepending a hyperbolic plane `H_1 ⊕ B`. -/
private theorem card_symmQuad_eq_zero_hyperbolic_cons (h2 : (2 : F) ≠ 0) {m : ℕ}
    (B : Matrix (Fin m) (Fin m) F) :
    (Finset.univ.filter fun x : Fin (2 + m) → F =>
      symmQuad (matBlockDiag !![(0 : F), 1; 1, 0] B) x = 0).card =
      Fintype.card F * (Finset.univ.filter fun y : Fin m → F => symmQuad B y = 0).card +
        (Fintype.card F - 1) * Fintype.card F ^ m := by
  set Z := Finset.univ.filter fun x : Fin (2 + m) → F =>
    symmQuad (matBlockDiag !![(0 : F), 1; 1, 0] B) x = 0
  set ZB := Finset.univ.filter fun y : Fin m → F => symmQuad B y = 0
  let splitVec : (Fin (2 + m) → F) ≃ (F × F × (Fin m → F)) :=
    { toFun := fun x =>
        (x (finSumFinEquiv (Sum.inl 0)), x (finSumFinEquiv (Sum.inl 1)),
          fun j => x (finSumFinEquiv (Sum.inr j)))
      invFun := fun ⟨u, v, y⟩ i =>
        match finSumFinEquiv.symm i with
        | Sum.inl r => if r = 0 then u else v
        | Sum.inr j => y j
      left_inv := fun x => by
        ext i
        cases hi : finSumFinEquiv.symm i with
        | inl r =>
          have h : i = finSumFinEquiv (Sum.inl r) := by rw [← hi, Equiv.apply_symm_apply]
          fin_cases r <;> simp [h]
        | inr j =>
          have h : i = finSumFinEquiv (Sum.inr j) := by rw [← hi, Equiv.apply_symm_apply]
          simp [h]
      right_inv := fun ⟨u, v, y⟩ => by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Equiv.symm_apply_apply, ↓reduceIte, h10] }
  have hquad_split : ∀ (u v : F) (y : Fin m → F),
      symmQuad (matBlockDiag !![(0 : F), 1; 1, 0] B) (splitVec.symm (u, v, y)) =
        2 * u * v + symmQuad B y := by
    intro u v y
    simp only [symmQuad, symmPair, dotProduct, Matrix.mulVec, matBlockDiag, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, Fin.sum_univ_two]
    have hinner : ∀ s : Fin 2 ⊕ Fin m,
        ∑ j : Fin (2 + m),
          Matrix.fromBlocks !![(0 : F), 1; 1, 0] 0 0 B s (finSumFinEquiv.symm j) *
            splitVec.symm (u, v, y) j =
        match s with
        | Sum.inl 0 => v
        | Sum.inl 1 => u
        | Sum.inr i => ∑ k : Fin m, B i k * y k := by
      intro s
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, Fin.sum_univ_two]
      cases s with
      | inl r => fin_cases r <;> simp [splitVec]
      | inr i => simp [splitVec]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Equiv.symm_apply_apply, hinner]
    simp only [splitVec, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, ↓reduceIte, h10]
    ring
  -- Split `Z` into `u = 0` (`q * ZB.card` solutions) and `u ≠ 0` (`(q - 1) * q^m` solutions).
  let Z0 := Z.filter fun x => x (finSumFinEquiv (Sum.inl 0)) = 0
  let Z1 := Z.filter fun x => x (finSumFinEquiv (Sum.inl 0)) ≠ 0
  have hcard_split : Z.card = Z0.card + Z1.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Z0, Z1, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_filter]
      intro x _ h1 h2'
      exact h2' h1
  have hZ0 : Z0.card = Fintype.card F * ZB.card := by
    have hprod : (Finset.univ ×ˢ ZB : Finset (F × (Fin m → F))).card =
        Fintype.card F * ZB.card := by
      rw [Finset.card_product, Finset.card_univ]
    rw [← hprod]
    refine Finset.card_bij (fun x _ => ((splitVec x).snd.fst, (splitVec x).snd.snd)) ?_ ?_ ?_
    · intro x hx
      simp only [Z0, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hq := hx.left
      have hu0 : (splitVec x).fst = 0 := hx.right
      rw [← splitVec.symm_apply_apply x, hquad_split, hu0, mul_zero, zero_mul, zero_add] at hq
      exact Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h10 : (splitVec x₁).fst = 0 := (Finset.mem_filter.mp hx₁).right
      have h20 : (splitVec x₂).fst = 0 := (Finset.mem_filter.mp hx₂).right
      apply splitVec.injective
      exact Prod.ext (h10.trans h20.symm) heq
    · rintro ⟨v, y⟩ hvy
      have hy : symmQuad B y = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hvy).right).right
      refine ⟨splitVec.symm (0, v, y), ?_, by simp⟩
      simp only [Z0, Z, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by simp [splitVec]⟩
      rw [hquad_split, hy]
      ring
  have hZ1 : Z1.card = (Fintype.card F - 1) * Fintype.card F ^ m := by
    have hprod : ((Finset.univ.erase (0 : F)) ×ˢ (Finset.univ : Finset (Fin m → F))).card =
        (Fintype.card F - 1) * Fintype.card F ^ m := by
      rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [← hprod]
    refine Finset.card_bij (fun x _ => ((splitVec x).fst, (splitVec x).snd.snd)) ?_ ?_ ?_
    · intro x hx
      simp only [Z1, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hx.right, Finset.mem_univ _⟩,
        Finset.mem_univ _⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).left).right
      have hq2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).left).right
      have hu1 : (splitVec x₁).fst ≠ 0 := (Finset.mem_filter.mp hx₁).right
      rw [← splitVec.symm_apply_apply x₁, hquad_split] at hq1
      rw [← splitVec.symm_apply_apply x₂, hquad_split] at hq2
      obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq
      have hv_eq : (splitVec x₁).snd.fst = (splitVec x₂).snd.fst := by
        have hdiff : (2 * (splitVec x₁).fst) *
            ((splitVec x₁).snd.fst - (splitVec x₂).snd.fst) = 0 := by
          rw [hfst, hsnd] at hq1
          rw [hfst]
          linear_combination hq1 - hq2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero h2 hu1))
      apply splitVec.injective
      exact Prod.ext hfst (Prod.ext hv_eq hsnd)
    · rintro ⟨u, y⟩ huy
      have hu : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp huy).left).left
      let v : F := -(2 * u)⁻¹ * symmQuad B y
      refine ⟨splitVec.symm (u, v, y), ?_, by simp⟩
      simp only [Z1, Z, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by simp [splitVec, hu]⟩
      rw [hquad_split]
      dsimp only [v]
      field_simp [h2, hu]
      ring
  rw [hcard_split, hZ0, hZ1]

/-- Closed-form quadric zero counts for `H_w ⊕ C` with anisotropic kernel `C` of size
`r ∈ {0, 1, 2}`. -/
private structure HyperbolicQuadricCounts {r : ℕ}
    (C : Matrix (Fin r) (Fin r) F) (w : ℕ) : Prop where
  zero_zero : r = 0 → w = 0 →
    (Finset.univ.filter fun x : Fin (2 * w + r) → F =>
      symmQuad (matBlockDiag (hyperbolicSum F w) C) x = 0).card = 1
  zero_pos : r = 0 → 1 ≤ w →
    (Finset.univ.filter fun x : Fin (2 * w + r) → F =>
      symmQuad (matBlockDiag (hyperbolicSum F w) C) x = 0).card =
      Fintype.card F ^ (2 * w - 1) + (Fintype.card F - 1) * Fintype.card F ^ (w - 1)
  one : r = 1 →
    (Finset.univ.filter fun x : Fin (2 * w + r) → F =>
      symmQuad (matBlockDiag (hyperbolicSum F w) C) x = 0).card =
      Fintype.card F ^ (2 * w)
  two : r = 2 →
    (Finset.univ.filter fun x : Fin (2 * w + r) → F =>
      symmQuad (matBlockDiag (hyperbolicSum F w) C) x = 0).card =
      Fintype.card F ^ (2 * w + 1) - (Fintype.card F - 1) * Fintype.card F ^ w

private theorem card_symmQuad_eq_zero_hyperbolicSum_block (h2 : (2 : F) ≠ 0) {r : ℕ}
    (C : Matrix (Fin r) (Fin r) F) (hC : IsAnisotropic C) (w : ℕ) :
    HyperbolicQuadricCounts C w := by
  have hZC : (Finset.univ.filter fun y : Fin r → F => symmQuad C y = 0).card = 1 := by
    have heq : (Finset.univ.filter fun y : Fin r → F => symmQuad C y = 0) = {0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hq
        by_contra hy
        exact hC y hy hq
      · rintro rfl
        simp [symmQuad, symmPair]
    rw [heq, Finset.card_singleton]
  have hstep : ∀ w : ℕ,
      (Finset.univ.filter fun x : Fin (2 * (w + 1) + r) → F =>
        symmQuad (matBlockDiag (hyperbolicSum F (w + 1)) C) x = 0).card =
      Fintype.card F *
          (Finset.univ.filter fun x : Fin (2 * w + r) → F =>
            symmQuad (matBlockDiag (hyperbolicSum F w) C) x = 0).card +
        (Fintype.card F - 1) * Fintype.card F ^ (2 * w + r) := by
    intro w
    rw [hyperbolicSum_succ_blockDiag_eq_submatrix w C, card_symmQuad_eq_zero_submatrix,
      card_symmQuad_eq_zero_hyperbolic_cons h2]
  have hbase : (Finset.univ.filter fun x : Fin (2 * 0 + r) → F =>
      symmQuad (matBlockDiag (hyperbolicSum F 0) C) x = 0).card = 1 := by
    let e0 : Fin (2 * 0 + r) ≃ Fin r := finCongr (by omega)
    have heq : matBlockDiag (hyperbolicSum F 0) C = C.submatrix e0 e0 := by
      ext i j
      simp only [matBlockDiag_apply, Matrix.submatrix_apply, e0, finCongr_apply]
      rfl
    rw [heq, card_symmQuad_eq_zero_submatrix C e0, hZC]
  have hq_pos : 1 ≤ Fintype.card F := Fintype.card_pos
  induction w with
  | zero =>
    refine ⟨fun _ _ => hbase, fun _ h1 => by omega, fun _ => by simpa using hbase, fun _ => ?_⟩
    rw [hbase]
    simp
    omega
  | succ w ih =>
    refine ⟨fun _ h0 => by omega, fun hr _ => ?_, fun hr => ?_, fun hr => ?_⟩
    · rw [hstep w]
      subst hr
      cases w with
      | zero =>
        rw [ih.zero_zero rfl rfl]
        simp
      | succ w =>
        rw [ih.zero_pos rfl (by omega)]
        set q := Fintype.card F
        have h1 : 2 * (w + 1 + 1) - 1 = (2 * (w + 1) - 1) + 2 := by omega
        have h2' : 2 * (w + 1) + 0 = (2 * (w + 1) - 1) + 1 := by omega
        have h3 : w + 1 + 1 - 1 = (w + 1 - 1) + 1 := by omega
        rw [h1, h2', h3, pow_add, pow_add, pow_add, pow_one, pow_two]
        zify [hq_pos]
        ring
    · rw [hstep w]
      subst hr
      rw [ih.one rfl]
      set q := Fintype.card F
      have h1 : 2 * (w + 1) = 2 * w + 2 := by omega
      rw [h1, pow_add, pow_add, pow_one, pow_two]
      zify [hq_pos]
      ring
    · rw [hstep w]
      subst hr
      rw [ih.two rfl]
      set q := Fintype.card F
      have hle : (q - 1) * q ^ w ≤ q ^ (2 * w + 1) := by
        have h1 : q - 1 ≤ q := Nat.sub_le q 1
        have h2' : q ^ w ≤ q ^ (2 * w) := Nat.pow_le_pow_right hq_pos (by omega)
        calc (q - 1) * q ^ w ≤ q * q ^ (2 * w) := Nat.mul_le_mul h1 h2'
          _ = q ^ (2 * w + 1) := by rw [pow_succ']
      have hle2 : (q - 1) * q ^ (w + 1) ≤ q ^ (2 * (w + 1) + 1) := by
        have h1 : q - 1 ≤ q := Nat.sub_le q 1
        have h2' : q ^ (w + 1) ≤ q ^ (2 * (w + 1)) := Nat.pow_le_pow_right hq_pos (by omega)
        calc (q - 1) * q ^ (w + 1) ≤ q * q ^ (2 * (w + 1)) := Nat.mul_le_mul h1 h2'
          _ = q ^ (2 * (w + 1) + 1) := by rw [pow_succ']
      zify [hq_pos, hle, hle2]
      have h1 : 2 * (w + 1) + 1 = (2 * w + 1) + 2 := by omega
      have h2' : 2 * w + 2 = (2 * w + 1) + 1 := by omega
      rw [h1, h2']
      simp only [pow_add, pow_one, pow_two]
      ring

omit [Fintype F] [DecidableEq F] in
/-- An anisotropic `2 × 2` symmetric matrix over a field with `2 ≠ 0` has non-square `-C.det`. -/
private theorem not_isSquare_neg_det_of_anisotropic_two (h2 : (2 : F) ≠ 0) {r : ℕ} (hr2 : r = 2)
    {C : Matrix (Fin r) (Fin r) F} (hCsymm : C.IsSymm) (hCdet : IsUnit C.det)
    (hCan : IsAnisotropic C) :
    ¬ IsSquare (-C.det) := by
  obtain ⟨d, P, hPdet, hPeq⟩ := exists_isMatCongruent_diagonal h2 hCsymm
  have hdetC : (Matrix.diagonal d).det = P.det * P.det * C.det := by
    rw [← hPeq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hfin2 : (Finset.univ : Finset (Fin r)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    rcases hi with h0 | h1
    · left
      exact Fin.ext h0
    · right
      exact Fin.ext h1
  have h01 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := fun h => by
    have hval := congrArg Fin.val h
    simp at hval
  have hdet_prod : (Matrix.diagonal d).det = d ⟨0, by omega⟩ * d ⟨1, by omega⟩ := by
    rw [Matrix.det_diagonal, hfin2, Finset.prod_pair h01]
  have hd0 : d ⟨0, by omega⟩ ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hdet_prod
    rw [hdet_prod] at hdetC
    exact mul_ne_zero (mul_ne_zero hPdet.ne_zero hPdet.ne_zero) hCdet.ne_zero hdetC.symm
  rintro ⟨t, ht⟩
  let y : Fin r → F := fun i => if i.val = 0 then P.det * t * (d ⟨0, by omega⟩)⁻¹ else 1
  have hy_ne : y ≠ 0 := fun h0 => by
    have h1 := congrFun h0 ⟨1, by omega⟩
    simp [y] at h1
  have hy_q : symmQuad (Matrix.diagonal d) y = 0 := by
    simp only [symmQuad, symmPair, dotProduct, Matrix.mulVec_diagonal]
    rw [hfin2, Finset.sum_pair h01]
    simp only [y, ↓reduceIte, Nat.one_ne_zero, one_mul, mul_one]
    have hprod' : d ⟨0, by omega⟩ * d ⟨1, by omega⟩ = -(P.det * P.det * (t * t)) := by
      rw [← ht] at *
      linear_combination hdetC - hdet_prod
    field_simp [hd0]
    linear_combination hprod'
  have hPy_ne : P.mulVec y ≠ 0 := fun h0 => hy_ne (by
    have hmul := congrArg P⁻¹.mulVec h0
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul)
  exact hCan (P.mulVec y) hPy_ne (by rw [← symmQuad_conj, hPeq, hy_q])

/-- **Exact finite-field quadric zero-locus cardinalities and Witt indices**: over every odd-
characteristic finite field `F`, gives the exact cardinality of `{x | symmQuad A x = 0}` and
`wittIndex A` in all four parity/discriminant regimes. -/
theorem card_symmQuad_eq_zero_finiteField (hchar : ringChar F ≠ 2) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} (hA : A.IsSymm) (hAdet : IsUnit A.det) :
    (n = 0 →
      (Finset.univ.filter fun x : Fin n → F => symmQuad A x = 0).card = 1 ∧
      wittIndex A = 0) ∧
    (Odd n →
      (Finset.univ.filter fun x : Fin n → F => symmQuad A x = 0).card =
        Fintype.card F ^ (n - 1) ∧
      wittIndex A = n / 2) ∧
    (Even n → 2 ≤ n → IsSquare ((-1 : F) ^ (n / 2) * A.det) →
      (Finset.univ.filter fun x : Fin n → F => symmQuad A x = 0).card =
        Fintype.card F ^ (n - 1) + (Fintype.card F - 1) * Fintype.card F ^ (n / 2 - 1) ∧
      wittIndex A = n / 2) ∧
    (Even n → 2 ≤ n → ¬ IsSquare ((-1 : F) ^ (n / 2) * A.det) →
      (Finset.univ.filter fun x : Fin n → F => symmQuad A x = 0).card =
        Fintype.card F ^ (n - 1) - (Fintype.card F - 1) * Fintype.card F ^ (n / 2 - 1) ∧
      wittIndex A = n / 2 - 1) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  obtain ⟨hw, _, _, C, hCsymm, hCdet, hCan, hsplit⟩ := witt_hyperbolic_decomposition h2 hA hAdet
  let w : ℕ := wittIndex A
  let r : ℕ := n - 2 * w
  have hr_le : r ≤ 2 := by
    by_contra hgt
    obtain ⟨x, hx_ne, hxq⟩ :=
      (chevalley_exists_isotropic_and_binary_anisotropic hchar).left (by omega) hCsymm hCdet
    exact hCan x hx_ne hxq
  have hZ_eq : (Finset.univ.filter fun x : Fin n → F => symmQuad A x = 0).card =
      (Finset.univ.filter fun x : Fin (2 * w + r) → F =>
        symmQuad (matBlockDiag (hyperbolicSum F w) C) x = 0).card := by
    rw [card_symmQuad_eq_zero_of_congr hsplit, card_symmQuad_eq_zero_submatrix]
  have hcount := card_symmQuad_eq_zero_hyperbolicSum_block h2 C hCan w
  have hdet_sq : IsSquare (A.det * ((-1 : F) ^ w * C.det)) := by
    have hsq := hsplit.isSquare_det_mul
    rwa [Matrix.det_submatrix_equiv_self, matBlockDiag_det, hyperbolicSum_det] at hsq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hn
    have hw0 : w = 0 := by omega
    have hr0 : r = 0 := by omega
    refine ⟨?_, hw0⟩
    rw [hZ_eq]
    exact hcount.zero_zero hr0 hw0
  · intro hodd
    have hr1 : r = 1 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    have hw_eq : w = n / 2 := by omega
    have h2w : 2 * w = n - 1 := by omega
    refine ⟨?_, hw_eq⟩
    rw [hZ_eq, hcount.one hr1, h2w]
  · intro heven hn2 hsq_disc
    have hr_even : r = 0 ∨ r = 2 := by
      obtain ⟨k, hk⟩ := heven
      omega
    have hnot_r2 : r ≠ 2 := by
      intro hr2
      have hw_eq : w = n / 2 - 1 := by omega
      have hC_nsq : ¬ IsSquare (-C.det) :=
        not_isSquare_neg_det_of_anisotropic_two h2 hr2 hCsymm hCdet hCan
      have hpow : (-1 : F) ^ (n / 2) = -((-1 : F) ^ w) := by
        have hdiv : n / 2 = w + 1 := by omega
        rw [hdiv, pow_succ]
        ring
      have hmul_sq : IsSquare (((-1 : F) ^ (n / 2) * A.det) * (-C.det)) := by
        have heq : ((-1 : F) ^ (n / 2) * A.det) * (-C.det) = A.det * ((-1 : F) ^ w * C.det) := by
          rw [hpow]
          ring
        rw [heq]
        exact hdet_sq
      have hdisc_ne : (-1 : F) ^ (n / 2) * A.det ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hAdet.ne_zero
      rcases hmul_sq with ⟨t, ht⟩
      rcases hsq_disc with ⟨s, hs⟩
      have hs0 : s ≠ 0 := fun h => hdisc_ne (by simp [hs, h])
      refine hC_nsq ⟨t * s⁻¹, ?_⟩
      field_simp [hs0]
      linear_combination ht - (-C.det) * hs
    have hr0 : r = 0 := hr_even.resolve_right hnot_r2
    have hw_eq : w = n / 2 := by omega
    have hw1 : 1 ≤ w := by omega
    have h2w : 2 * w = n := by omega
    refine ⟨?_, hw_eq⟩
    rw [hZ_eq, hcount.zero_pos hr0 hw1, h2w, hw_eq]
  · intro heven hn2 hnsq_disc
    have hr_even : r = 0 ∨ r = 2 := by
      obtain ⟨k, hk⟩ := heven
      omega
    have hnot_r0 : r ≠ 0 := by
      intro hr0
      have hw_eq : w = n / 2 := by omega
      have hCdet1 : C.det = 1 := by
        have hempty : IsEmpty (Fin r) := ⟨fun i => by
          have hi := i.isLt
          omega⟩
        exact Matrix.det_isEmpty
      rw [hw_eq, hCdet1, mul_one, mul_comm] at hdet_sq
      exact hnsq_disc hdet_sq
    have hr2 : r = 2 := hr_even.resolve_left hnot_r0
    have hw_eq : w = n / 2 - 1 := by omega
    have h2w1 : 2 * w + 1 = n - 1 := by omega
    refine ⟨?_, hw_eq⟩
    rw [hZ_eq, hcount.two hr2, h2w1, hw_eq]

end QuadricCounts

end Cslib.LinearAlgebra.WittAndCartanDieudonne
