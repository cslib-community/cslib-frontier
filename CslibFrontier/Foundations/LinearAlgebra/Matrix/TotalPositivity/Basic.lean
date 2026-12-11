/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Rat.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Bareiss
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet
import CslibFrontier.Tactic.FinIndex
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordered minors, Cauchy–Binet, Desnanot–Jacobi, and total positivity closure

Purely algebraic, strictly zero-`Real` foundations for rectangular ordered minors, the
all-`CommRing` Cauchy–Binet and Desnanot–Jacobi determinantal identities, and closure laws for
totally positive and totally nonnegative matrices over linearly ordered rings and fields.

## Main definitions

* `Cslib.LinearAlgebra.TotalPositivity.orderedMinor`: square ordered minor of a matrix on
  equal-size row and column finsets.
* `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive`: strict positivity of all nonempty
  square ordered minors.
* `Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative`: nonnegativity of all square ordered
  minors.

## Main results

* `Cslib.LinearAlgebra.TotalPositivity.orderedMinor_mul`: all-`CommRing` Cauchy–Binet formula for
  ordered minors.
* `Cslib.LinearAlgebra.TotalPositivity.desnanot_jacobi_det`: all-`CommRing` Desnanot–Jacobi /
  Sylvester determinantal condensation identity.
* `Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative.mul`,
  `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.mul`,
  `Cslib.LinearAlgebra.TotalPositivity.exists_isTotallyPositive_mul_not_of_lt`: product closure
  for total nonnegativity and total positivity, together with sharpness of `min m n ≤ p`.
* `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.transpose`,
  `Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative.transpose`,
  `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.rev_submatrix`,
  `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.diagonal_mul_diagonal`,
  `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.checkerboard_inv`: symmetry and inverse
  closure laws.

## Implementation notes

* `orderedMinor` enumerates `I` and `J` through `Finset.orderEmbOfFin`; sibling modules reuse
  `orderedMinor_eq_det_of_strictMono`, `orderedMinor_congr`, `orderedMinor_univ`,
  `orderedMinor_eq_one_of_eq_empty`, `orderedMinor_transpose`, and `single_le_orderedMinor_mul`
  so every determinantal computation reduces to standard `Matrix.det` submatrix identities.
* `desnanot_jacobi_det` proves the field case by bordering via `Bareiss.lean`'s
  `Matrix.det_mul_det_fromBlocks_fin2`, then transfers to every `CommRing` by evaluating the
  generic matrix over `MvPolynomial (Fin (k + 2) × Fin (k + 2)) ℤ`.
* `IsTotallyPositive.checkerboard_inv` computes the sign of the block-shuffle permutation
  `shufflePerm S` by induction on `n` and combines it with Jacobi's complementary minor identity.
* `assert_not_exists Real` guards the strictly ordered-field scope.

## References

* A.-L. Cauchy (1812) and J. P. M. Binet (1812), Cauchy–Binet formula (exact locators not verified
  offline).
* P. Desnanot (1819), C. G. J. Jacobi (1833), and J. J. Sylvester (1851), determinantal
  condensation and complementary minor identities (exact locators not verified offline).
-/

assert_not_exists Real

public section

namespace Cslib.LinearAlgebra.TotalPositivity

open Finset _root_.Matrix
open scoped BigOperators

/-! ### 1. Square ordered minors and Cauchy–Binet -/

section OrderedMinors

variable {R : Type*} [CommRing R]

/-- The square `I.card × I.card` minor of `M : Matrix (Fin m) (Fin n) R` on rows `I` and columns
`J` (`hIJ : I.card = J.card`), both enumerated in strictly increasing order on `Fin I.card`. -/
@[expose] def orderedMinor {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hIJ : I.card = J.card) : R :=
  (M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det

private theorem orderEmbOfFin_cast {α : Type*} [LinearOrder α] (s : Finset α) {k l : ℕ}
    (hk : s.card = k) (hl : s.card = l) (a : Fin l) :
    s.orderEmbOfFin hk (finCongr (hl.symm.trans hk) a) = s.orderEmbOfFin hl a := by
  have h : (fun x : Fin l => s.orderEmbOfFin hk (finCongr (hl.symm.trans hk) x)) =
      s.orderEmbOfFin hl :=
    Finset.orderEmbOfFin_unique hl (fun x => Finset.orderEmbOfFin_mem s hk _)
      (fun _ _ hxy => (s.orderEmbOfFin hk).strictMono (Fin.cast_strictMono (hl.symm.trans hk) hxy))
  exact congrFun h a

/-- An ordered minor equals the determinant of the submatrix indexed by any strictly monotone
enumerations of `I` and `J`. -/
theorem orderedMinor_eq_det_of_strictMono {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hIJ : I.card = J.card) (hIk : I.card = k)
    {f : Fin k → Fin m} (hf_mem : ∀ a, f a ∈ I) (hf_mono : StrictMono f)
    {g : Fin k → Fin n} (hg_mem : ∀ b, g b ∈ J) (hg_mono : StrictMono g) :
    orderedMinor A I J hIJ = (A.submatrix f g).det := by
  have hJk : J.card = k := hIJ.symm.trans hIk
  have hf : f = I.orderEmbOfFin hIk := Finset.orderEmbOfFin_unique hIk hf_mem hf_mono
  have hg : g = J.orderEmbOfFin hJk := Finset.orderEmbOfFin_unique hJk hg_mem hg_mono
  unfold orderedMinor
  let e : Fin I.card ≃ Fin k := finCongr hIk
  rw [← Matrix.det_submatrix_equiv_self e.symm]
  apply congrArg Matrix.det
  ext a b
  have h1 : I.orderEmbOfFin rfl (e.symm a) = f a := by
    rw [hf]
    exact orderEmbOfFin_cast I rfl hIk a
  have h2 : J.orderEmbOfFin hIJ.symm (e.symm b) = g b := by
    rw [hg]
    exact orderEmbOfFin_cast J hIJ.symm hJk b
  simp only [Matrix.submatrix_apply, h1, h2]

/-- Ordered minors depend only on the row and column finsets, not on the equality proof. -/
theorem orderedMinor_congr {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) {I₁ I₂ : Finset (Fin m)} {J₁ J₂ : Finset (Fin n)}
    (hI : I₁ = I₂) (hJ : J₁ = J₂) (h₁ : I₁.card = J₁.card) (h₂ : I₂.card = J₂.card) :
    orderedMinor A I₁ J₁ h₁ = orderedMinor A I₂ J₂ h₂ := by
  subst hI hJ
  rfl

/-- The full ordered minor of a square matrix is its determinant. -/
theorem orderedMinor_univ {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    orderedMinor A Finset.univ Finset.univ rfl = A.det := by
  rw [orderedMinor_eq_det_of_strictMono A Finset.univ Finset.univ rfl (Fintype.card_fin n)
    (fun _ => Finset.mem_univ _) strictMono_id (fun _ => Finset.mem_univ _) strictMono_id]
  rfl

/-- The empty ordered minor of any matrix equals `1`. -/
theorem orderedMinor_eq_one_of_eq_empty {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hIJ : I.card = J.card) (hI : I = ∅) : orderedMinor M I J hIJ = 1 := by
  subst hI
  unfold orderedMinor
  let e := finCongr (Finset.card_empty : (∅ : Finset (Fin m)).card = 0)
  rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_isEmpty]

/-- Ordered minors commute with matrix transposition by swapping row and column index sets. -/
theorem orderedMinor_transpose {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (I : Finset (Fin n)) (J : Finset (Fin m))
    (hIJ : I.card = J.card) :
    orderedMinor M.transpose I J hIJ = orderedMinor M J I hIJ.symm := by
  unfold orderedMinor
  rw [← Matrix.det_transpose]
  let e : Fin I.card ≃ Fin J.card := finCongr hIJ
  rw [← Matrix.det_submatrix_equiv_self e.symm]
  apply congrArg Matrix.det
  ext a b
  have h1 : J.orderEmbOfFin hIJ.symm (e.symm a) = J.orderEmbOfFin rfl a :=
    orderEmbOfFin_cast J hIJ.symm rfl a
  have h2 : I.orderEmbOfFin rfl (e.symm b) = I.orderEmbOfFin hIJ.symm.symm b :=
    orderEmbOfFin_cast I rfl hIJ.symm.symm b
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, h1, h2]

/-- **All-`CommRing` Cauchy–Binet formula for ordered minors:** holds unconditionally for all
dimensions `m, p, n : ℕ`, including `I = ∅` and `I.card > p`. -/
theorem orderedMinor_mul {m p n : ℕ}
    (A : Matrix (Fin m) (Fin p) R) (B : Matrix (Fin p) (Fin n) R)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card) :
    orderedMinor (A * B) I J hIJ =
      ∑ S ∈ ((Finset.univ : Finset (Fin p)).powersetCard I.card).attach,
        orderedMinor A I S.val (Finset.mem_powersetCard.mp S.property).right.symm *
          orderedMinor B S.val J
            ((Finset.mem_powersetCard.mp S.property).right.trans hIJ) := by
  classical
  set k := I.card
  set eI := I.orderEmbOfFin rfl
  set eJ := J.orderEmbOfFin hIJ.symm
  have hsub : (A * B).submatrix eI eJ = A.submatrix eI id * B.submatrix id eJ := by
    ext a b
    simp [Matrix.mul_apply]
  unfold orderedMinor
  rw [hsub, Matrix.det_mul_eq_sum_powersetCard]
  -- Reindex `Set.powersetCard` onto the attached finset `powersetCard`.
  let φ : {S : Finset (Fin p) // S ∈ (Finset.univ : Finset (Fin p)).powersetCard k} ≃
      Set.powersetCard (Fin p) k :=
    { toFun := fun S => ⟨S.val, (Finset.mem_powersetCard.mp S.property).right⟩
      invFun := fun s => ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.prop⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  symm
  rw [← Finset.univ_eq_attach]
  refine Fintype.sum_equiv φ _ _ fun S => ?_
  have hcard : S.val.card = k := (Finset.mem_powersetCard.mp S.property).right
  have hemb : Set.powersetCard.ofFinEmbEquiv.symm (φ S) = S.val.orderEmbOfFin hcard := rfl
  rw [hemb]
  have hA : (A.submatrix (I.orderEmbOfFin rfl) (S.val.orderEmbOfFin hcard.symm.symm)).det =
      ((A.submatrix eI id).submatrix id (S.val.orderEmbOfFin hcard)).det := rfl
  have hB :
      (B.submatrix (S.val.orderEmbOfFin rfl) (J.orderEmbOfFin (hcard.trans hIJ).symm)).det =
        ((B.submatrix id eJ).submatrix (S.val.orderEmbOfFin hcard) id).det := by
    let fCast : Fin S.val.card ≃ Fin k := finCongr hcard
    rw [← Matrix.det_submatrix_equiv_self fCast.symm]
    apply congrArg Matrix.det
    ext a b
    have h1 : S.val.orderEmbOfFin rfl (fCast.symm a) = S.val.orderEmbOfFin hcard a :=
      orderEmbOfFin_cast S.val rfl hcard a
    have h2 : J.orderEmbOfFin (hcard.trans hIJ).symm (fCast.symm b) = eJ b :=
      orderEmbOfFin_cast J (hcard.trans hIJ).symm hIJ.symm b
    simp only [Matrix.submatrix_apply, id_eq, h1, h2]
  rw [hA, hB]

/-- Lower bound on an ordered minor of a product by a single nonnegative Cauchy–Binet term. -/
theorem single_le_orderedMinor_mul [LinearOrder R] [IsOrderedAddMonoid R] {m p n : ℕ}
    (A : Matrix (Fin m) (Fin p) R) (B : Matrix (Fin p) (Fin n) R)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card)
    (S₀ : Finset (Fin p)) (hIS : I.card = S₀.card)
    (hnonneg : ∀ (S : Finset (Fin p)) (hS : I.card = S.card),
      0 ≤ orderedMinor A I S hS * orderedMinor B S J (hS.symm.trans hIJ)) :
    orderedMinor A I S₀ hIS * orderedMinor B S₀ J (hIS.symm.trans hIJ) ≤
      orderedMinor (A * B) I J hIJ := by
  rw [orderedMinor_mul]
  let P := (Finset.univ : Finset (Fin p)).powersetCard I.card
  let f : {S // S ∈ P} → R := fun S =>
    orderedMinor A I S.val (Finset.mem_powersetCard.mp S.property).right.symm *
      orderedMinor B S.val J ((Finset.mem_powersetCard.mp S.property).right.trans hIJ)
  have hS0_mem : S₀ ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIS.symm⟩
  have hle : f ⟨S₀, hS0_mem⟩ ≤ ∑ S ∈ P.attach, f S :=
    Finset.single_le_sum
      (fun S _ => hnonneg S.val (Finset.mem_powersetCard.mp S.property).right.symm)
      (Finset.mem_attach P ⟨S₀, hS0_mem⟩)
  exact hle

end OrderedMinors

/-! ### 2. Desnanot–Jacobi / Sylvester condensation identity -/

section DesnanotJacobi

private theorem desnanot_jacobi_det_of_field {K : Type*} [Field K] {k : ℕ}
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K)
    (hinner : (A.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det ≠ 0) :
    A.det * (A.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det =
      (A.submatrix Fin.succ Fin.succ).det * (A.submatrix Fin.castSucc Fin.castSucc).det -
        (A.submatrix Fin.succ Fin.castSucc).det * (A.submatrix Fin.castSucc Fin.succ).det := by
  -- Reorder indices so the interior `k × k` block precedes the border indices `0` and `last`.
  let dropBoth : Fin k → Fin (k + 2) := Fin.succ ∘ Fin.castSucc
  let e : Fin k ⊕ Fin 2 ≃ Fin (k + 2) :=
    { toFun := Sum.elim dropBoth fun r => if r = 0 then 0 else Fin.last (k + 1)
      invFun := fun i =>
        if h0 : i = 0 then Sum.inr 0
        else if hlast : i = Fin.last (k + 1) then Sum.inr 1
        else Sum.inl ⟨i.val - 1, by
          have h1 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
          have h2 : i.val ≠ k + 1 := fun hv => hlast (Fin.ext hv)
          omega⟩
      left_inv := fun x => by
        rcases x with i | r
        · simp [dropBoth]
        · fin_cases r <;> simp
      right_inv := fun i => by
        by_cases h0 : i = 0
        · simp [h0]
        · by_cases hlast : i = Fin.last (k + 1)
          · simp [hlast]
          · simp only [h0, ↓reduceDIte, hlast, Sum.elim_inl, dropBoth, Function.comp_apply]
            ext
            have h1 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
            simp only [Fin.val_succ, Fin.val_castSucc]
            omega }
  let e₀ : Fin k ⊕ Unit ≃ Fin (k + 1) :=
    { toFun := Sum.elim Fin.succ (fun _ => 0)
      invFun := fun i => Fin.cases (Sum.inr ()) Sum.inl i
      left_inv := fun x => by rcases x with i | ⟨⟩ <;> simp
      right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
  let e₁ : Fin k ⊕ Unit ≃ Fin (k + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ => Fin.last k)
      invFun := fun i => Fin.lastCases (Sum.inr ()) Sum.inl i
      left_inv := fun x => by rcases x with i | ⟨⟩ <;> simp
      right_inv := fun i => by refine Fin.lastCases ?_ ?_ i <;> simp }
  set M := A.submatrix dropBoth dropBoth
  set b₀ : Fin k → K := fun i => A (dropBoth i) 0
  set b₁ : Fin k → K := fun i => A (dropBoth i) (Fin.last (k + 1))
  set c₀ : Fin k → K := fun j => A 0 (dropBoth j)
  set c₁ : Fin k → K := fun j => A (Fin.last (k + 1)) (dropBoth j)
  -- Identify the bordered submatrices with the four `(k + 1) × (k + 1)` corner submatrices.
  have hAe : A.submatrix e e =
      Matrix.fromBlocks M
        (Matrix.of fun i (j : Fin 2) => if j = 0 then b₀ i else b₁ i)
        (Matrix.of fun (i : Fin 2) j => if i = 0 then c₀ j else c₁ j)
        ![![A 0 0, A 0 (Fin.last (k + 1))],
          ![A (Fin.last (k + 1)) 0, A (Fin.last (k + 1)) (Fin.last (k + 1))]] := by
    ext x y
    rcases x with i | r <;> rcases y with j | s
    · rfl
    · fin_cases s <;> rfl
    · fin_cases r <;> rfl
    · fin_cases r <;> fin_cases s <;> rfl
  have hb00 : Matrix.border M b₀ c₀ (A 0 0) =
      (A.submatrix Fin.castSucc Fin.castSucc).submatrix e₀ e₀ := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
      simp [Matrix.border, M, b₀, c₀, e₀, dropBoth, Fin.castSucc_succ]
  have hb11 : Matrix.border M b₁ c₁ (A (Fin.last (k + 1)) (Fin.last (k + 1))) =
      (A.submatrix Fin.succ Fin.succ).submatrix e₁ e₁ := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
      simp [Matrix.border, M, b₁, c₁, e₁, dropBoth, Fin.succ_last]
  have hb10 : Matrix.border M b₀ c₁ (A (Fin.last (k + 1)) 0) =
      (A.submatrix Fin.succ Fin.castSucc).submatrix e₁ e₀ := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
      simp [Matrix.border, M, b₀, c₁, e₀, e₁, dropBoth, Fin.castSucc_succ, Fin.succ_last]
  have hb01 : Matrix.border M b₁ c₀ (A 0 (Fin.last (k + 1))) =
      (A.submatrix Fin.castSucc Fin.succ).submatrix e₀ e₁ := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
      simp [Matrix.border, M, b₁, c₀, e₀, e₁, dropBoth, Fin.castSucc_succ, Fin.succ_last]
  -- Apply the Bareiss `2 × 2` bordering identity and cancel the squared permutation sign.
  have hmain := Matrix.det_mul_det_fromBlocks_fin2 hinner b₀ b₁ c₀ c₁
    (A 0 0) (A 0 (Fin.last (k + 1)))
    (A (Fin.last (k + 1)) 0) (A (Fin.last (k + 1)) (Fin.last (k + 1)))
  rw [← hAe, Matrix.det_submatrix_equiv_self e A, hb00, hb11, hb10, hb01,
    Matrix.det_submatrix_equiv_self e₀, Matrix.det_submatrix_equiv_self e₁] at hmain
  let σ : Equiv.Perm (Fin (k + 1)) := e₀.symm.trans e₁
  have hdet_equiv : ∀ (B : Matrix (Fin (k + 1)) (Fin (k + 1)) K)
      (p q : Fin k ⊕ Unit ≃ Fin (k + 1)),
      (B.submatrix p q).det = (Equiv.Perm.sign (q.symm.trans p) : K) * B.det := fun B p q => by
    have hcomp : B.submatrix p q = (B.submatrix (q.symm.trans p) id).submatrix q q := by
      ext x y
      simp
    rw [hcomp, Matrix.det_submatrix_equiv_self q, Matrix.det_permute]
  have hσ_eq : e₀.symm.trans e₁ = σ := rfl
  have hσ_symm : e₁.symm.trans e₀ = σ.symm := rfl
  rw [hdet_equiv _ e₁ e₀, hdet_equiv _ e₀ e₁, hσ_eq, hσ_symm, Equiv.Perm.sign_symm] at hmain
  rw [mul_comm A.det M.det, hmain]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp only [h, Units.val_one, Int.cast_one]
    ring
  · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    ring

/-- **Desnanot–Jacobi / Sylvester determinantal identity** over every commutative ring `R` and
every size `k + 2 ≥ 2`. -/
theorem desnanot_jacobi_det {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) R) :
    A.det * (A.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det =
      (A.submatrix Fin.succ Fin.succ).det * (A.submatrix Fin.castSucc Fin.castSucc).det -
        (A.submatrix Fin.succ Fin.castSucc).det * (A.submatrix Fin.castSucc Fin.succ).det := by
  let dropBoth : Fin k → Fin (k + 2) := Fin.succ ∘ Fin.castSucc
  let P := MvPolynomial (Fin (k + 2) × Fin (k + 2)) ℤ
  let U : Matrix (Fin (k + 2)) (Fin (k + 2)) P := Matrix.of fun i j => MvPolynomial.X (i, j)
  let ι : P →+* FractionRing P := algebraMap P (FractionRing P)
  -- Check that the interior minor of the generic polynomial matrix is nonzero by evaluating at `1`.
  have hinnerP : (U.submatrix dropBoth dropBoth).det ≠ 0 := by
    intro h0
    let ev : P →+* ℤ := MvPolynomial.eval (fun p => if p.fst = p.snd then (1 : ℤ) else 0)
    have h1 := congrArg ev h0
    rw [map_zero, RingHom.map_det ev (U.submatrix dropBoth dropBoth)] at h1
    have hId : ev.mapMatrix (U.submatrix dropBoth dropBoth) = (1 : Matrix (Fin k) (Fin k) ℤ) := by
      ext i j
      change MvPolynomial.eval (fun p : Fin (k + 2) × Fin (k + 2) =>
          if p.fst = p.snd then (1 : ℤ) else 0) (MvPolynomial.X (dropBoth i, dropBoth j)) =
        (1 : Matrix (Fin k) (Fin k) ℤ) i j
      rw [MvPolynomial.eval_X]
      simp [Matrix.one_apply, dropBoth]
    rw [hId, Matrix.det_one] at h1
    exact one_ne_zero h1
  have hinnerF : ((U.map ι).submatrix dropBoth dropBoth).det ≠ 0 := by
    have hmap : (U.map ι).submatrix dropBoth dropBoth =
        ι.mapMatrix (U.submatrix dropBoth dropBoth) := rfl
    rw [hmap, ← RingHom.map_det]
    intro h0
    exact hinnerP (IsFractionRing.injective P (FractionRing P) (by rwa [map_zero]))
  -- Prove the identity in `FractionRing P`, pull back to `P`, and specialize to `A`.
  have hF := desnanot_jacobi_det_of_field (U.map ι) hinnerF
  have hP : U.det * (U.submatrix dropBoth dropBoth).det =
      (U.submatrix Fin.succ Fin.succ).det * (U.submatrix Fin.castSucc Fin.castSucc).det -
        (U.submatrix Fin.succ Fin.castSucc).det * (U.submatrix Fin.castSucc Fin.succ).det := by
    apply IsFractionRing.injective P (FractionRing P)
    simp only [map_mul, map_sub, RingHom.map_det]
    exact hF
  let φ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p => A p.fst p.snd)
  have hUA : φ.mapMatrix U = A := by
    ext i j
    change MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p : Fin (k + 2) × Fin (k + 2) =>
      A p.fst p.snd) (MvPolynomial.X (i, j)) = A i j
    exact MvPolynomial.eval₂Hom_X' _ _ (i, j)
  have hR := congrArg φ hP
  simp only [map_mul, map_sub, RingHom.map_det] at hR
  have hsubmap : ∀ {n : ℕ} (f g : Fin n → Fin (k + 2)),
      φ.mapMatrix (U.submatrix f g) = A.submatrix f g := by
    intro n f g
    rw [← hUA]
    rfl
  simpa only [hUA, hsubmap] using hR

end DesnanotJacobi

/-! ### 3. Total positivity, total nonnegativity, and closure laws -/

section TotalPositivity

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- A matrix `M` is **totally positive** if every nonempty square ordered minor is strictly
positive. -/
@[expose] def IsTotallyPositive {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
    I.Nonempty → 0 < orderedMinor M I J hIJ

/-- A matrix `M` is **totally nonnegative** if every square ordered minor is nonnegative. -/
@[expose] def IsTotallyNonnegative {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
    0 ≤ orderedMinor M I J hIJ

/-- The transpose of a totally positive matrix is totally positive. -/
theorem IsTotallyPositive.transpose {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyPositive M) : IsTotallyPositive M.transpose := by
  intro I J hIJ hI
  rw [orderedMinor_transpose]
  have hJ : J.Nonempty := Finset.card_pos.mp (hIJ ▸ Finset.card_pos.mpr hI)
  exact hM J I hIJ.symm hJ

/-- The transpose of a totally nonnegative matrix is totally nonnegative. -/
theorem IsTotallyNonnegative.transpose {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyNonnegative M) : IsTotallyNonnegative M.transpose := by
  intro I J hIJ
  rw [orderedMinor_transpose]
  exact hM J I hIJ.symm

private theorem rev_comp_orderEmbOfFin {m k : ℕ} (I : Finset (Fin m)) (hI : I.card = k)
    (a : Fin k) :
    Fin.rev (I.orderEmbOfFin hI a) =
      (I.map ⟨Fin.rev, Fin.rev_injective⟩).orderEmbOfFin (by simp [hI]) (Fin.rev a) := by
  set I' := I.map ⟨Fin.rev, Fin.rev_injective⟩
  have hcard : I'.card = k := by simp [I', hI]
  let f : Fin k → Fin m := fun x => Fin.rev (I.orderEmbOfFin hI (Fin.rev x))
  have hf_mem : ∀ x : Fin k, f x ∈ I' := fun x =>
    Finset.mem_map.mpr ⟨I.orderEmbOfFin hI (Fin.rev x), Finset.orderEmbOfFin_mem I hI _, rfl⟩
  have hf_mono : StrictMono f := fun _ _ hab =>
    Fin.rev_lt_rev.mpr ((I.orderEmbOfFin hI).strictMono (Fin.rev_lt_rev.mpr hab))
  have h := congrFun (Finset.orderEmbOfFin_unique hcard hf_mem hf_mono) (Fin.rev a)
  simpa [f, Fin.rev_rev] using h

/-- Simultaneously reversing both row and column order preserves total positivity. -/
theorem IsTotallyPositive.rev_submatrix {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyPositive M) : IsTotallyPositive (M.submatrix Fin.rev Fin.rev) := by
  intro I J hIJ hI
  let I' := I.map ⟨Fin.rev, Fin.rev_injective⟩
  let J' := J.map ⟨Fin.rev, Fin.rev_injective⟩
  have hI'card : I'.card = I.card := Finset.card_map _
  have hJ'card : J'.card = J.card := Finset.card_map _
  have hI'J' : I'.card = J'.card := hI'card.trans (hIJ.trans hJ'card.symm)
  have hI'ne : I'.Nonempty := Finset.Nonempty.map hI
  have hminor : orderedMinor (M.submatrix Fin.rev Fin.rev) I J hIJ =
      orderedMinor M I' J' hI'J' := by
    unfold orderedMinor
    rw [← Matrix.det_submatrix_equiv_self Fin.revPerm]
    let e := finCongr hI'card.symm
    rw [← Matrix.det_submatrix_equiv_self e.symm]
    congr 1
    ext a b
    have h1 := rev_comp_orderEmbOfFin I rfl (Fin.rev (e.symm a))
    have h2 := rev_comp_orderEmbOfFin J hIJ.symm (Fin.rev (e.symm b))
    have h1c : I'.orderEmbOfFin hI'card (e.symm a) = I'.orderEmbOfFin rfl a :=
      orderEmbOfFin_cast I' hI'card rfl a
    have h2c : J'.orderEmbOfFin (hJ'card.trans hIJ.symm) (e.symm b) =
        J'.orderEmbOfFin hI'J'.symm b :=
      orderEmbOfFin_cast J' (hJ'card.trans hIJ.symm) hI'J'.symm b
    simp only [Matrix.submatrix_apply, Fin.revPerm_apply]
    rw [h1, h2, Fin.rev_rev, Fin.rev_rev, h1c, h2c]
  rw [hminor]
  exact hM I' J' hI'J' hI'ne

section StrictOrderedRing

variable [IsStrictOrderedRing R]

/-- Every totally positive matrix is totally nonnegative. -/
theorem IsTotallyPositive.isTotallyNonnegative {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyPositive M) : IsTotallyNonnegative M := by
  intro I J hIJ
  rcases I.eq_empty_or_nonempty with rfl | hne
  · rw [orderedMinor_eq_one_of_eq_empty M hIJ rfl]
    exact zero_le_one
  · exact le_of_lt (hM I J hIJ hne)

/-- Products of totally nonnegative matrices are totally nonnegative for all dimensions. -/
theorem IsTotallyNonnegative.mul {m p n : ℕ} {A : Matrix (Fin m) (Fin p) R}
    {B : Matrix (Fin p) (Fin n) R} (hA : IsTotallyNonnegative A)
    (hB : IsTotallyNonnegative B) : IsTotallyNonnegative (A * B) := by
  intro I J hIJ
  rw [orderedMinor_mul]
  refine Finset.sum_nonneg fun S _ => ?_
  exact mul_nonneg (hA I S.val _) (hB S.val J _)

/-- Products of totally positive matrices are totally positive under the sharp inner-dimension
bound `min m n ≤ p`. -/
theorem IsTotallyPositive.mul {m p n : ℕ} (hp : min m n ≤ p)
    {A : Matrix (Fin m) (Fin p) R} {B : Matrix (Fin p) (Fin n) R}
    (hA : IsTotallyPositive A) (hB : IsTotallyPositive B) : IsTotallyPositive (A * B) := by
  intro I J hIJ hI
  rw [orderedMinor_mul]
  have hle_m : I.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  have hle_n : I.card ≤ n := by
    rw [hIJ]
    simpa [Fintype.card_fin] using Finset.card_le_univ J
  have hle_p : I.card ≤ (Finset.univ : Finset (Fin p)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact le_trans (le_min hle_m hle_n) hp
  have hne : (((Finset.univ : Finset (Fin p)).powersetCard I.card).attach).Nonempty := by
    rw [Finset.attach_nonempty_iff]
    exact Finset.powersetCard_nonempty.mpr hle_p
  refine Finset.sum_pos (fun S _ => ?_) hne
  have hScard : S.val.card = I.card := (Finset.mem_powersetCard.mp S.property).right
  have hSne : S.val.Nonempty := Finset.card_pos.mp (hScard.symm ▸ Finset.card_pos.mpr hI)
  exact mul_pos (hA I S.val _ hI) (hB S.val J _ hSne)

/-- Scaling rows and columns by strictly positive diagonal matrices preserves total positivity. -/
theorem IsTotallyPositive.diagonal_mul_diagonal {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyPositive M) {d₁ : Fin m → R} {d₂ : Fin n → R}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    IsTotallyPositive (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) := by
  intro I J hIJ hI
  unfold orderedMinor
  have hsub :
      (Matrix.diagonal d₁ * M * Matrix.diagonal d₂).submatrix
        (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) =
      Matrix.diagonal (d₁ ∘ I.orderEmbOfFin rfl) *
        M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) *
        Matrix.diagonal (d₂ ∘ J.orderEmbOfFin hIJ.symm) := by
    ext a b
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  exact mul_pos (mul_pos (Finset.prod_pos fun a _ => hd₁ _) (hM I J hIJ hI))
    (Finset.prod_pos fun b _ => hd₂ _)

end StrictOrderedRing

/-- Sharpness of `min m n ≤ p` in `IsTotallyPositive.mul`: there exist totally positive `2 × 1`
and `1 × 2` matrices over `ℚ` whose product is not totally positive. -/
theorem exists_isTotallyPositive_mul_not_of_lt :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℚ) (B : Matrix (Fin 1) (Fin 2) ℚ),
      IsTotallyPositive A ∧ IsTotallyPositive B ∧ ¬ IsTotallyPositive (A * B) := by
  let A : Matrix (Fin 2) (Fin 1) ℚ := !![1; 1]
  let B : Matrix (Fin 1) (Fin 2) ℚ := !![1, 1]
  have htp : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ), (m = 1 ∨ n = 1) →
      (∀ i j, 0 < M i j) → IsTotallyPositive M := by
    intro m n M h1 hpos I J hIJ hI
    have hcard : I.card = 1 := by
      have hIm : I.card ≤ m := by simpa using Finset.card_le_univ I
      have hJn : J.card ≤ n := by simpa using Finset.card_le_univ J
      have hIpos : 1 ≤ I.card := Finset.card_pos.mpr hI
      omega
    unfold orderedMinor
    let e := finCongr hcard
    rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fin_one]
    exact hpos _ _
  refine ⟨A, B, htp A (Or.inr rfl) (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [A]),
    htp B (Or.inl rfl) (fun i j => by fin_cases i; fin_cases j <;> norm_num [B]), ?_⟩
  intro hAB
  have hpos := hAB Finset.univ Finset.univ rfl Finset.univ_nonempty
  rw [orderedMinor_univ, Matrix.det_fin_two] at hpos
  norm_num [A, B, Matrix.mul_apply] at hpos

end TotalPositivity

/-! ### 4. Block-shuffle signs and checkerboard inverse preservation -/

section CheckerboardInverse

private theorem card_add_card_compl_fin {n : ℕ} (S : Finset (Fin n)) :
    S.card + Sᶜ.card = n := by
  rw [Finset.card_add_card_compl, Fintype.card_fin]

private def shuffleEquiv {n : ℕ} (S : Finset (Fin n)) : Fin S.card ⊕ Fin Sᶜ.card ≃ Fin n :=
  { toFun := Sum.elim (S.orderEmbOfFin rfl) (Sᶜ.orderEmbOfFin rfl)
    invFun := fun i =>
      if h : i ∈ S then Sum.inl ((S.orderIsoOfFin rfl).symm ⟨i, h⟩)
      else Sum.inr ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr h⟩)
    left_inv := fun x => by
      rcases x with a | b
      · have hmem : S.orderEmbOfFin rfl a ∈ S := Finset.orderEmbOfFin_mem S rfl a
        simp only [Sum.elim_inl, hmem, ↓reduceDIte]
        congr 1
        exact (S.orderIsoOfFin rfl).symm_apply_apply a
      · have hmem : Sᶜ.orderEmbOfFin rfl b ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ rfl b
        have hnmem : Sᶜ.orderEmbOfFin rfl b ∉ S := Finset.mem_compl.mp hmem
        simp only [Sum.elim_inr, hnmem, ↓reduceDIte]
        congr 1
        exact (Sᶜ.orderIsoOfFin rfl).symm_apply_apply b
    right_inv := fun i => by
      by_cases h : i ∈ S
      · simp only [h, ↓reduceDIte, Sum.elim_inl]
        exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, h⟩)
      · simp only [h, ↓reduceDIte, Sum.elim_inr]
        exact congrArg Subtype.val
          ((Sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i, Finset.mem_compl.mpr h⟩) }

private theorem shuffleEquiv_inl {n : ℕ} (S : Finset (Fin n)) (a : Fin S.card) :
    shuffleEquiv S (Sum.inl a) = S.orderEmbOfFin rfl a :=
  rfl

private theorem shuffleEquiv_inr {n : ℕ} (S : Finset (Fin n)) (b : Fin Sᶜ.card) :
    shuffleEquiv S (Sum.inr b) = Sᶜ.orderEmbOfFin rfl b :=
  rfl

private def shufflePerm {n : ℕ} (S : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  ((finCongr (card_add_card_compl_fin S).symm).trans finSumFinEquiv.symm).trans (shuffleEquiv S)

private theorem orderEmbOfFin_insert_zero {m : ℕ} {T : Finset (Fin (m + 1))} {T' : Finset (Fin m)}
    (hT : T = insert 0 (T'.map ⟨Fin.succ, Fin.succ_injective _⟩))
    (hcard : T.card = T'.card + 1) (a : Fin T.card) :
    T.orderEmbOfFin rfl a =
      Fin.cases 0 (fun b => (T'.orderEmbOfFin rfl b).succ) (finCongr hcard a) := by
  let g : Fin T.card → Fin (m + 1) :=
    fun x => Fin.cases 0 (fun b => (T'.orderEmbOfFin rfl b).succ) (finCongr hcard x)
  have hg_mem : ∀ x, g x ∈ T := fun x => by
    dsimp only [g]
    generalize finCongr hcard x = u
    refine Fin.cases (hT ▸ Finset.mem_insert_self 0 _) (fun b => ?_) u
    rw [hT]
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
      ⟨T'.orderEmbOfFin rfl b, Finset.orderEmbOfFin_mem T' rfl b, rfl⟩)
  have hg_mono : StrictMono g := by
    intro a₁ a₂ hlt
    dsimp only [g]
    have hlt' : finCongr hcard a₁ < finCongr hcard a₂ := hlt
    generalize finCongr hcard a₁ = u₁, finCongr hcard a₂ = u₂ at hlt' ⊢
    revert hlt'
    refine Fin.cases ?_ ?_ u₁ <;> refine Fin.cases ?_ ?_ u₂
    · intro hlt'
      exact absurd hlt' (lt_irrefl _)
    · intro _ _
      exact Fin.succ_pos _
    · intro _ hlt'
      exact absurd hlt' (Fin.not_lt_zero _)
    · intro b₁ b₂ hlt'
      simp only [Fin.cases_succ, Fin.succ_lt_succ_iff] at hlt' ⊢
      exact (T'.orderEmbOfFin rfl).strictMono hlt'
  exact congrFun (Finset.orderEmbOfFin_unique rfl hg_mem hg_mono).symm a

private theorem orderEmbOfFin_map_succ {m : ℕ} {T : Finset (Fin (m + 1))} {T' : Finset (Fin m)}
    (hT : T = T'.map ⟨Fin.succ, Fin.succ_injective _⟩)
    (hcard : T.card = T'.card) (b : Fin T.card) :
    T.orderEmbOfFin rfl b = (T'.orderEmbOfFin rfl (finCongr hcard b)).succ := by
  let g : Fin T.card → Fin (m + 1) :=
    fun x => (T'.orderEmbOfFin rfl (finCongr hcard x)).succ
  have hg_mem : ∀ x, g x ∈ T := fun x => by
    rw [hT]
    exact Finset.mem_map.mpr
      ⟨T'.orderEmbOfFin rfl _, Finset.orderEmbOfFin_mem T' rfl _, rfl⟩
  have hg_mono : StrictMono g := fun _ _ hlt =>
    Fin.succ_lt_succ_iff.mpr ((T'.orderEmbOfFin rfl).strictMono hlt)
  exact congrFun (Finset.orderEmbOfFin_unique rfl hg_mem hg_mono).symm b

private theorem shufflePerm_apply_lt {p : ℕ} (T : Finset (Fin p)) (x : Fin p)
    (hlt : x.val < T.card) :
    shufflePerm T x = T.orderEmbOfFin rfl ⟨x.val, hlt⟩ := by
  have hfs : finSumFinEquiv.symm (finCongr (card_add_card_compl_fin T).symm x) =
      Sum.inl ⟨x.val, hlt⟩ := by
    apply finSumFinEquiv.injective
    ext
    simp [finSumFinEquiv_apply_left]
  simp only [shufflePerm, Equiv.trans_apply, hfs, shuffleEquiv_inl]

private theorem shufflePerm_apply_ge {p : ℕ} (T : Finset (Fin p)) (x : Fin p)
    (hge : T.card ≤ x.val) (hlt : x.val - T.card < Tᶜ.card) :
    shufflePerm T x = Tᶜ.orderEmbOfFin rfl ⟨x.val - T.card, hlt⟩ := by
  have hfs : finSumFinEquiv.symm (finCongr (card_add_card_compl_fin T).symm x) =
      Sum.inr ⟨x.val - T.card, hlt⟩ := by
    apply finSumFinEquiv.injective
    ext
    simp only [Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
      Fin.val_natAdd]
    omega
  simp only [shufflePerm, Equiv.trans_apply, hfs, shuffleEquiv_inr]

private theorem sign_shufflePerm {n : ℕ} (S : Finset (Fin n)) :
    Equiv.Perm.sign (shufflePerm S) =
      (-1 : ℤˣ) ^ ((∑ i ∈ S, i.val) + ∑ a : Fin S.card, a.val) := by
  induction n with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    have hp : shufflePerm (∅ : Finset (Fin 0)) = 1 := Subsingleton.elim _ _
    have hsum0 : (∑ a : Fin (∅ : Finset (Fin 0)).card, a.val) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        have := a.isLt
        simp at this
    rw [hp, map_one, Finset.sum_empty, hsum0]
    simp
  | succ m ih =>
    let S' : Finset (Fin m) := Finset.univ.filter fun j => j.succ ∈ S
    have hsumS : S.card + Sᶜ.card = m + 1 := card_add_card_compl_fin S
    have hsumS' : S'.card + S'ᶜ.card = m := card_add_card_compl_fin S'
    have hsplit_mem : ∀ (T : Finset (Fin (m + 1))) (T' : Finset (Fin m)),
        (0 : Fin (m + 1)) ∈ T → (∀ j, j ∈ T' ↔ j.succ ∈ T) →
        T = insert 0 (T'.map ⟨Fin.succ, Fin.succ_injective _⟩) ∧ T.card = T'.card + 1 := by
      intro T T' h0T hmem
      have hEq : T = insert 0 (T'.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
        ext i
        exact Fin.cases (by simp [h0T]) (fun j => by simp [hmem]) i
      exact ⟨hEq, by rw [hEq, Finset.card_insert_of_notMem (by simp), Finset.card_map]⟩
    have hsplit_notMem : ∀ (T : Finset (Fin (m + 1))) (T' : Finset (Fin m)),
        (0 : Fin (m + 1)) ∉ T → (∀ j, j ∈ T' ↔ j.succ ∈ T) →
        T = T'.map ⟨Fin.succ, Fin.succ_injective _⟩ ∧ T.card = T'.card := by
      intro T T' h0T hmem
      have hEq : T = T'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext i
        exact Fin.cases (by simp [h0T]) (fun j => by simp [hmem]) i
      exact ⟨hEq, by rw [hEq, Finset.card_map]⟩
    by_cases h0 : (0 : Fin (m + 1)) ∈ S
    · -- Case `0 ∈ S`: `shufflePerm S` fixes `0` and restricts to `shufflePerm S'`.
      obtain ⟨hS_eq, hScard⟩ := hsplit_mem S S' h0 (by simp [S'])
      obtain ⟨hSc_eq, hSccard⟩ := hsplit_notMem Sᶜ S'ᶜ (by simp [h0]) (by simp [S'])
      have hembS := orderEmbOfFin_insert_zero hS_eq hScard
      have hembSc := orderEmbOfFin_map_succ hSc_eq hSccard
      have hperm : shufflePerm S = Equiv.Perm.decomposeFin.symm (0, shufflePerm S') := by
        ext x
        refine Fin.cases ?_ ?_ x
        · have h0lt : (0 : Fin (m + 1)).val < S.card := by simp [hScard]
          rw [Equiv.Perm.decomposeFin_symm_apply_zero, shufflePerm_apply_lt S 0 h0lt, hembS]
          have hz : finCongr hScard ⟨(0 : Fin (m + 1)).val, h0lt⟩ = 0 := Fin.ext rfl
          rw [hz, Fin.cases_zero]
        · intro y
          rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
          by_cases hy : y.val < S'.card
          · have hlt : y.succ.val < S.card := by
              simp only [Fin.val_succ, hScard]
              omega
            rw [shufflePerm_apply_lt S y.succ hlt, shufflePerm_apply_lt S' y hy, hembS]
            have hsuc : finCongr hScard ⟨y.succ.val, hlt⟩ = (⟨y.val, hy⟩ : Fin S'.card).succ :=
              Fin.ext rfl
            rw [hsuc, Fin.cases_succ]
          · have hge : S.card ≤ y.succ.val := by
              simp only [Fin.val_succ, hScard]
              omega
            have hlt : y.succ.val - S.card < Sᶜ.card := by
              have := y.isLt
              omega
            have hlt' : y.val - S'.card < S'ᶜ.card := by
              have := y.isLt
              omega
            rw [shufflePerm_apply_ge S y.succ hge hlt,
              shufflePerm_apply_ge S' y (by omega) hlt', hembSc]
            congr 2
            ext
            simp [hScard]
      rw [hperm, Equiv.Perm.decomposeFin.symm_sign, ite_eq_left rfl, one_mul, ih S']
      have hsumSval : ∑ i ∈ S, i.val = (∑ j ∈ S', j.val) + S'.card := by
        rw [hS_eq, Finset.sum_insert (by simp), Finset.sum_map]
        simp [Finset.sum_add_distrib]
      have hsumA : ∑ a : Fin S.card, a.val = (∑ a : Fin S'.card, a.val) + S'.card := by
        rw [← Equiv.sum_comp (finCongr hScard).symm]
        simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.sum_univ_castSucc,
          Fin.val_castSucc, Fin.val_last]
      rw [hsumSval, hsumA]
      have hexp :
          ((∑ j ∈ S', j.val) + S'.card) + ((∑ a : Fin S'.card, a.val) + S'.card) =
          ((∑ j ∈ S', j.val) + ∑ a : Fin S'.card, a.val) + 2 * S'.card := by omega
      rw [hexp, pow_add _ _ (2 * S'.card), pow_mul]
      simp
    · -- Case `0 ∉ S`: factor out the `S.card`-cycle moving `0` past the `S.card` elements of `S`.
      obtain ⟨hS_eq, hScard⟩ := hsplit_notMem S S' h0 (by simp [S'])
      obtain ⟨hSc_eq, hSccard⟩ := hsplit_mem Sᶜ S'ᶜ (by simp [h0]) (by simp [S'])
      have hembS := orderEmbOfFin_map_succ hS_eq hScard
      have hembSc := orderEmbOfFin_insert_zero hSc_eq hSccard
      have hk_lt : S.card < m + 1 := by omega
      let kFin : Fin (m + 1) := ⟨S.card, hk_lt⟩
      have hperm : shufflePerm S =
          Equiv.Perm.decomposeFin.symm (0, shufflePerm S') * Fin.cycleRange kFin := by
        ext x
        rw [Equiv.Perm.mul_apply]
        rcases lt_trichotomy x kFin with hlt | rfl | hgt
        · have hx_lt : x.val < S.card := hlt
          have hx_lt' : (⟨x.val, by omega⟩ : Fin m).val < S'.card := by
            dsimp
            omega
          have hcyc : Fin.cycleRange kFin x = (⟨x.val, by omega⟩ : Fin m).succ := by
            ext
            rw [Fin.coe_cycleRange_of_lt hlt, Fin.val_succ]
          rw [hcyc, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
            shufflePerm_apply_lt S x hx_lt,
            shufflePerm_apply_lt S' ⟨x.val, by omega⟩ hx_lt', hembS]
          rfl
        · rw [Fin.cycleRange_self, Equiv.Perm.decomposeFin_symm_apply_zero]
          have h0lt : kFin.val - S.card < Sᶜ.card := by
            dsimp [kFin]
            omega
          rw [shufflePerm_apply_ge S kFin (by simp [kFin]) h0lt, hembSc]
          have hz : finCongr hSccard ⟨kFin.val - S.card, h0lt⟩ = 0 := by
            ext
            simp [kFin]
          rw [hz, Fin.cases_zero]
        · have hx_gt : S.card < x.val := hgt
          have hcyc : Fin.cycleRange kFin x = x := Fin.cycleRange_of_gt hgt
          let x' : Fin m := ⟨x.val - 1, by have := x.isLt; omega⟩
          have hxsucc : x = x'.succ := by
            ext
            simp only [x', Fin.val_succ]
            omega
          rw [hcyc, hxsucc, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
            Equiv.refl_apply, ← hxsucc]
          have hlt1 : x.val - S.card < Sᶜ.card := by
            have := x.isLt
            omega
          have hge2 : S'.card ≤ x'.val := by
            dsimp [x']
            omega
          have hlt2 : x'.val - S'.card < S'ᶜ.card := by
            have := x.isLt
            dsimp [x']
            omega
          rw [shufflePerm_apply_ge S x (by omega) hlt1,
            shufflePerm_apply_ge S' x' hge2 hlt2, hembSc]
          have hsuc : finCongr hSccard ⟨x.val - S.card, hlt1⟩ =
              (⟨x'.val - S'.card, hlt2⟩ : Fin S'ᶜ.card).succ := by
            ext
            dsimp [x']
            fin_index
          rw [hsuc, Fin.cases_succ]
      rw [hperm, map_mul, Equiv.Perm.decomposeFin.symm_sign, ite_eq_left rfl, one_mul,
        Fin.sign_cycleRange, ih S']
      have hsumSval : ∑ i ∈ S, i.val = (∑ j ∈ S', j.val) + S'.card := by
        rw [hS_eq, Finset.sum_map]
        simp [Finset.sum_add_distrib]
      have hsumA : ∑ a : Fin S.card, a.val = ∑ a : Fin S'.card, a.val := by
        rw [← Equiv.sum_comp (finCongr hScard).symm]
        rfl
      rw [hsumSval, hsumA]
      have hexp :
          ((∑ j ∈ S', j.val) + S'.card) + ∑ a : Fin S'.card, a.val =
          ((∑ j ∈ S', j.val) + ∑ a : Fin S'.card, a.val) + kFin.val := by
        simp only [kFin]
        omega
      rw [hexp, pow_add _ _ kFin.val]

/-- Block Jacobi identity: if `B * C = 1` in block form, then `(toBlocks₁₁ B).det * C.det =
(toBlocks₂₂ C).det`. -/
private theorem det_toBlocks₁₁_mul_det_eq_det_toBlocks₂₂ {R : Type*} [CommRing R]
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {B C : Matrix (m ⊕ n) (m ⊕ n) R} (hBC : B * C = 1) :
    (Matrix.toBlocks₁₁ B).det * C.det = (Matrix.toBlocks₂₂ C).det := by
  let B₁₁ := Matrix.toBlocks₁₁ B
  let B₁₂ := Matrix.toBlocks₁₂ B
  let C₁₁ := Matrix.toBlocks₁₁ C
  let C₁₂ := Matrix.toBlocks₁₂ C
  let C₂₁ := Matrix.toBlocks₂₁ C
  let C₂₂ := Matrix.toBlocks₂₂ C
  have hXmul : Matrix.fromBlocks B₁₁ B₁₂ 0 1 * C = Matrix.fromBlocks 1 0 C₂₁ C₂₂ := by
    have hCeq : C = Matrix.fromBlocks C₁₁ C₁₂ C₂₁ C₂₂ := (Matrix.fromBlocks_toBlocks C).symm
    have hBeq : B = Matrix.fromBlocks B₁₁ B₁₂ (Matrix.toBlocks₂₁ B) (Matrix.toBlocks₂₂ B) :=
      (Matrix.fromBlocks_toBlocks B).symm
    have hmul1 : Matrix.fromBlocks (B₁₁ * C₁₁ + B₁₂ * C₂₁) (B₁₁ * C₁₂ + B₁₂ * C₂₂)
        (Matrix.toBlocks₂₁ B * C₁₁ + Matrix.toBlocks₂₂ B * C₂₁)
        (Matrix.toBlocks₂₁ B * C₁₂ + Matrix.toBlocks₂₂ B * C₂₂) =
        Matrix.fromBlocks (1 : Matrix m m R) 0 0 1 := by
      rw [← Matrix.fromBlocks_multiply, ← hBeq, ← hCeq, hBC, Matrix.fromBlocks_one]
    rcases Matrix.fromBlocks_inj.mp hmul1 with ⟨h11, h12, _, _⟩
    conv_lhs => rw [hCeq]
    rw [Matrix.fromBlocks_multiply, h11, h12]
    simp
  have h := congrArg Matrix.det hXmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at h
  exact h

private theorem det_checkerboard_inv_minor {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hdet : A.det ≠ 0)
    (I J : Finset (Fin n)) (hIJ : I.card = J.card) :
    orderedMinor
        (Matrix.diagonal (fun i : Fin n => (-1 : K) ^ i.val) * A⁻¹ *
          Matrix.diagonal (fun i : Fin n => (-1 : K) ^ i.val)) I J hIJ * A.det =
      orderedMinor A Jᶜ Iᶜ (by rw [Finset.card_compl, Finset.card_compl, hIJ]) := by
  set Jmat : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun i => (-1 : K) ^ i.val
  have hcompCard : Iᶜ.card = Jᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hIJ]
  let eI : Fin I.card ⊕ Fin Iᶜ.card ≃ Fin n := shuffleEquiv I
  let eJ : Fin I.card ⊕ Fin Iᶜ.card ≃ Fin n :=
    (Equiv.sumCongr (finCongr hIJ) (finCongr hcompCard)).trans (shuffleEquiv J)
  let B : Matrix (Fin I.card ⊕ Fin Iᶜ.card) (Fin I.card ⊕ Fin Iᶜ.card) K := A⁻¹.submatrix eI eJ
  let C : Matrix (Fin I.card ⊕ Fin Iᶜ.card) (Fin I.card ⊕ Fin Iᶜ.card) K := A.submatrix eJ eI
  have hBC : B * C = 1 := by
    have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
    have hsub : B * C = (A⁻¹ * A).submatrix eI eI :=
      (Matrix.submatrix_mul A⁻¹ A eI eJ eI eJ.bijective).symm
    rw [hsub, h1]
    exact Matrix.submatrix_one_equiv eI
  -- Apply Jacobi's complementary minor identity to the block-shuffled matrices `B` and `C`.
  have hjac : (Matrix.toBlocks₁₁ B).det * C.det = (Matrix.toBlocks₂₂ C).det :=
    det_toBlocks₁₁_mul_det_eq_det_toBlocks₂₂ hBC
  have hB11 : (Matrix.toBlocks₁₁ B).det = orderedMinor A⁻¹ I J hIJ := by
    unfold orderedMinor
    apply congrArg Matrix.det
    ext a b
    have hb : J.orderEmbOfFin rfl (finCongr hIJ b) = J.orderEmbOfFin hIJ.symm b :=
      orderEmbOfFin_cast J rfl hIJ.symm b
    change A⁻¹ (shuffleEquiv I (Sum.inl a))
      (shuffleEquiv J (Sum.inl (finCongr hIJ b))) = _
    rw [shuffleEquiv_inl, shuffleEquiv_inl, hb]
    rfl
  have hC22 : (Matrix.toBlocks₂₂ C).det = orderedMinor A Jᶜ Iᶜ hcompCard.symm := by
    unfold orderedMinor
    let ec := finCongr hcompCard
    rw [← Matrix.det_submatrix_equiv_self ec.symm]
    apply congrArg Matrix.det
    ext a b
    have h2 : Iᶜ.orderEmbOfFin rfl (ec.symm b) = Iᶜ.orderEmbOfFin hcompCard b :=
      orderEmbOfFin_cast Iᶜ rfl hcompCard b
    change A (shuffleEquiv J (Sum.inr (ec (ec.symm a))))
      (shuffleEquiv I (Sum.inr (ec.symm b))) = _
    rw [shuffleEquiv_inr, shuffleEquiv_inr, ec.apply_symm_apply, h2]
    rfl
  -- Compute `C.det` via the ratio of the two block-shuffle permutations.
  have hCdet : C.det =
      ((-1 : K) ^ ((∑ i ∈ I, i.val) + ∑ j ∈ J, j.val)) * A.det := by
    let σ : Equiv.Perm (Fin n) := (shufflePerm J) * (shufflePerm I)⁻¹
    have hcomp : C = (A.submatrix σ id).submatrix eI eI := by
      ext x y
      have hkey : σ (eI x) = eJ x := by
        dsimp only [σ, eI, shufflePerm]
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.trans_apply,
          Equiv.symm_trans_apply, Equiv.symm_apply_apply]
        rcases x with a | b
        · simp only [eJ, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
          exact congrArg (shuffleEquiv J) (finSumFinEquiv.injective (Fin.ext (by simp)))
        · simp only [eJ, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
          exact congrArg (shuffleEquiv J) (finSumFinEquiv.injective (Fin.ext (by simp [hIJ])))
      simp [C, hkey]
    rw [hcomp, Matrix.det_submatrix_equiv_self eI, Matrix.det_permute, map_mul, map_inv,
      Int.units_inv_eq_self, sign_shufflePerm J, sign_shufflePerm I]
    have hsumA : ∑ a : Fin J.card, a.val = ∑ a : Fin I.card, a.val := by
      rw [← Equiv.sum_comp (finCongr hIJ)]
      rfl
    have hpow :
        ((-1 : ℤˣ) ^ ((∑ j ∈ J, j.val) + ∑ a : Fin J.card, a.val) *
          (-1 : ℤˣ) ^ ((∑ i ∈ I, i.val) + ∑ a : Fin I.card, a.val) : ℤˣ) =
        (-1 : ℤˣ) ^ ((∑ i ∈ I, i.val) + ∑ j ∈ J, j.val) := by
      rw [hsumA, ← pow_add]
      have hexp :
          ((∑ j ∈ J, j.val) + ∑ a : Fin I.card, a.val) +
            ((∑ i ∈ I, i.val) + ∑ a : Fin I.card, a.val) =
          ((∑ i ∈ I, i.val) + ∑ j ∈ J, j.val) + 2 * ∑ a : Fin I.card, a.val := by omega
      rw [hexp, pow_add, pow_mul]
      simp
    rw [hpow]
    simp [Units.val_pow_eq_pow_val]
  -- Pull out the checkerboard diagonal signs from `orderedMinor (Jmat * A⁻¹ * Jmat) I J`.
  have hJminor : orderedMinor (Jmat * A⁻¹ * Jmat) I J hIJ =
      ((-1 : K) ^ ((∑ i ∈ I, i.val) + ∑ j ∈ J, j.val)) * orderedMinor A⁻¹ I J hIJ := by
    unfold orderedMinor
    have hsub :
        (Jmat * A⁻¹ * Jmat).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) =
        Matrix.diagonal (fun a => (-1 : K) ^ (I.orderEmbOfFin rfl a).val) *
          A⁻¹.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) *
          Matrix.diagonal (fun b => (-1 : K) ^ (J.orderEmbOfFin hIJ.symm b).val) := by
      ext a b
      simp [Jmat, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    have hprod : ∀ (S : Finset (Fin n)) (hS : S.card = I.card),
        ∏ a : Fin I.card, (-1 : K) ^ (S.orderEmbOfFin hS a).val =
          (-1 : K) ^ (∑ i ∈ S, i.val) := fun S hS => by
      rw [← Finset.prod_pow_eq_pow_sum]
      calc
        ∏ a : Fin I.card, (-1 : K) ^ (S.orderEmbOfFin hS a).val =
            ∏ x : S, (-1 : K) ^ x.val.val :=
          Fintype.prod_equiv (S.orderIsoOfFin hS).toEquiv _ _ (fun _ => rfl)
        _ = ∏ i ∈ S, (-1 : K) ^ i.val := Finset.prod_coe_sort S (fun i : Fin n => (-1 : K) ^ i.val)
    rw [hprod I rfl, hprod J hIJ.symm, pow_add]
    ring
  rw [hJminor, mul_right_comm, ← hCdet, ← hB11, mul_comm, hjac, hC22]

/-- Every square totally positive matrix over an ordered field is nonsingular and its
checkerboard-signed inverse `J * A⁻¹ * J` is totally positive. -/
theorem IsTotallyPositive.checkerboard_inv {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : IsTotallyPositive A) :
    IsUnit A.det ∧
      IsTotallyPositive
        (Matrix.diagonal (fun i : Fin n => (-1 : K) ^ i.val) * A⁻¹ *
          Matrix.diagonal (fun i : Fin n => (-1 : K) ^ i.val)) := by
  have hdet_pos : 0 < A.det := by
    cases n with
    | zero =>
      rw [Matrix.det_isEmpty]
      exact zero_lt_one
    | succ m =>
      have hpos := hA Finset.univ Finset.univ rfl Finset.univ_nonempty
      rwa [orderedMinor_univ] at hpos
  refine ⟨isUnit_iff_ne_zero.mpr (ne_of_gt hdet_pos), ?_⟩
  intro I Kset hIK _
  have hjac := det_checkerboard_inv_minor A (ne_of_gt hdet_pos) I Kset hIK
  have hrhs_pos : 0 < orderedMinor A Ksetᶜ Iᶜ
      (by rw [Finset.card_compl, Finset.card_compl, hIK]) := by
    rcases Ksetᶜ.eq_empty_or_nonempty with hemp | hne
    · rw [orderedMinor_eq_one_of_eq_empty A _ hemp]
      exact zero_lt_one
    · exact hA Ksetᶜ Iᶜ _ hne
  have hprod_pos :
      0 < orderedMinor
          (Matrix.diagonal (fun i : Fin n => (-1 : K) ^ i.val) * A⁻¹ *
            Matrix.diagonal (fun i : Fin n => (-1 : K) ^ i.val)) I Kset hIK * A.det :=
    hjac.symm ▸ hrhs_pos
  exact pos_of_mul_pos_left hprod_pos (le_of_lt hdet_pos)

end CheckerboardInverse

end Cslib.LinearAlgebra.TotalPositivity
