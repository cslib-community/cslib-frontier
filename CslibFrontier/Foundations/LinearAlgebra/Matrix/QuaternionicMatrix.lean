/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.InterlacingFamilies
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Pfaffian
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symplectic Matrix Embedding and Quaternionic Determinant

Implements the complex symplectic matrix representation `chiMat : ℍ^{r × c} → ℂ^{2r × 2c}`,
quaternionic outer products `quatOuter`, the normalized Pfaffian determinant `qdet`, and the
real-rooted degree-`D` characteristic polynomial `qdetCharPoly` with spectral eigenvalue pairing.

## Main definitions

* `Cslib.QuatMatrix.chiMat`, `Cslib.QuatMatrix.quatConjTrans`, `Cslib.QuatMatrix.quatOuter`,
  `Cslib.QuatMatrix.IsQuatHerm`: symplectic embedding and quaternionic Hermitian matrices.
* `Cslib.QuatMatrix.chiVec`: two-column symplectic lift of a quaternionic vector.
* `Cslib.QuatMatrix.qdet`, `Cslib.QuatMatrix.qdetCharPoly`: normalized Pfaffian determinant and its
  real degree-`D` characteristic polynomial.

## Main results

* `Cslib.QuatMatrix.chiMat_mul`, `Cslib.QuatMatrix.chiMat_conjTranspose`,
  `Cslib.QuatMatrix.chiMat_quatOuter_posSemidef`, `Cslib.QuatMatrix.chiMat_quatOuter_trace`:
  symplectic homomorphism and complex-rank-`≤ 2` PSD trace identities.
* `Cslib.QuatMatrix.qdet_sq_eq_det_of_alternating`, `Cslib.QuatMatrix.qdetCharPoly_spec`:
  Cayley square identity and real-rooted characteristic polynomial.
* `Cslib.QuatMatrix.qdet_im_zero_of_isQuatHerm`, `Cslib.QuatMatrix.qdet_pos_of_posDef`,
  `Cslib.QuatMatrix.posDef_chiMat_of_lt_minRoot`: reality and positive-definiteness bridges.
-/

public section

namespace Cslib.QuatMatrix

open _root_.Matrix Finset Polynomial Complex Cslib.InterlacingFamilies
open scoped BigOperators Matrix ComplexOrder

section SymplecticEmbedding

/-- First complex component `re + i · imI` of a real quaternion. -/
@[expose] def quatC1 (q : Quaternion ℝ) : ℂ := ⟨q.re, q.imI⟩

/-- Second complex component `imJ + i · imK` of a real quaternion. -/
@[expose] def quatC2 (q : Quaternion ℝ) : ℂ := ⟨q.imJ, q.imK⟩

/-- Even-index slot `2 * i` in the symplectic `2 * m` interleaving. -/
@[expose] def evenIdx {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨2 * i.val, by omega⟩

/-- Odd-index slot `2 * i + 1` in the symplectic `2 * m` interleaving. -/
@[expose] def oddIdx {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨2 * i.val + 1, by omega⟩

/-- Complex symplectic representation `χ : ℍ^{r × c} → ℂ^{2r × 2c}` interleaved along
`evenIdx` / `oddIdx` slots. -/
@[expose] def chiMat {r c : ℕ} (A : Matrix (Fin r) (Fin c) (Quaternion ℝ)) :
    Matrix (Fin (2 * r)) (Fin (2 * c)) ℂ :=
  Matrix.of fun a b =>
    let i : Fin r := ⟨a.val / 2, by omega⟩
    let j : Fin c := ⟨b.val / 2, by omega⟩
    if a.val % 2 = 0 then
      if b.val % 2 = 0 then quatC1 (A i j) else quatC2 (A i j)
    else
      if b.val % 2 = 0 then -star (quatC2 (A i j)) else star (quatC1 (A i j))

/-- Quaternionic conjugate transpose `Aᴴ := Aᵀ.map star`. -/
@[expose] def quatConjTrans {r c : ℕ} (A : Matrix (Fin r) (Fin c) (Quaternion ℝ)) :
    Matrix (Fin c) (Fin r) (Quaternion ℝ) :=
  Aᵀ.map star

/-- Quaternionic outer product `(u w*)_{ij} = u_i * star (w_j)` (`chiMat` complex rank `≤ 2`). -/
@[expose] def quatOuter {D : ℕ} (u w : Fin D → Quaternion ℝ) :
    Matrix (Fin D) (Fin D) (Quaternion ℝ) :=
  Matrix.of fun i j => u i * star (w j)

/-- Quaternionic Hermitian predicate `Aᴴ = A`. -/
@[expose] def IsQuatHerm {D : ℕ} (A : Matrix (Fin D) (Fin D) (Quaternion ℝ)) : Prop :=
  quatConjTrans A = A

private theorem quatC1_add (p q : Quaternion ℝ) : quatC1 (p + q) = quatC1 p + quatC1 q :=
  Complex.ext rfl rfl

private theorem quatC2_add (p q : Quaternion ℝ) : quatC2 (p + q) = quatC2 p + quatC2 q :=
  Complex.ext rfl rfl

private theorem quatC1_smul (t : ℝ) (q : Quaternion ℝ) : quatC1 (t • q) = (t : ℂ) * quatC1 q := by
  apply Complex.ext <;> simp [quatC1]

private theorem quatC2_smul (t : ℝ) (q : Quaternion ℝ) : quatC2 (t • q) = (t : ℂ) * quatC2 q := by
  apply Complex.ext <;> simp [quatC2]

private theorem quatC1_star (q : Quaternion ℝ) : quatC1 (star q) = star (quatC1 q) := by
  apply Complex.ext <;> simp [quatC1]

private theorem quatC2_star (q : Quaternion ℝ) : quatC2 (star q) = -quatC2 q := by
  apply Complex.ext <;> simp [quatC2]

private theorem quatC1_mul (p q : Quaternion ℝ) :
    quatC1 (p * q) = quatC1 p * quatC1 q - quatC2 p * star (quatC2 q) := by
  apply Complex.ext <;> simp [quatC1, quatC2] <;> ring

private theorem quatC2_mul (p q : Quaternion ℝ) :
    quatC2 (p * q) = quatC1 p * quatC2 q + quatC2 p * star (quatC1 q) := by
  apply Complex.ext <;> simp [quatC1, quatC2] <;> ring

private theorem quatC1_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    quatC1 (∑ i ∈ s, f i) = ∑ i ∈ s, quatC1 (f i) :=
  map_sum ({ toFun := quatC1, map_zero' := Complex.ext rfl rfl, map_add' := quatC1_add } :
    Quaternion ℝ →+ ℂ) f s

private theorem quatC2_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    quatC2 (∑ i ∈ s, f i) = ∑ i ∈ s, quatC2 (f i) :=
  map_sum ({ toFun := quatC2, map_zero' := Complex.ext rfl rfl, map_add' := quatC2_add } :
    Quaternion ℝ →+ ℂ) f s

private theorem sum_fin_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Fin (2 * m) → α) :
    ∑ k : Fin (2 * m), f k = ∑ j : Fin m, (f (evenIdx j) + f (oddIdx j)) := by
  let e : Fin m × Bool ≃ Fin (2 * m) :=
    { toFun := fun ⟨j, b⟩ => if b then oddIdx j else evenIdx j
      invFun := fun k => (⟨k.val / 2, by omega⟩, decide (k.val % 2 = 1))
      left_inv := fun ⟨j, b⟩ => by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, evenIdx, oddIdx]
        · exact Prod.ext (Fin.ext (by simp)) (decide_eq_false (by omega))
        · exact Prod.ext (Fin.ext (by simp; omega)) (decide_eq_true (by omega))
      right_inv := fun k => by
        rcases Nat.mod_two_eq_zero_or_one k.val with h | h
        · simp only [decide_eq_false (by omega : k.val % 2 ≠ 1), Bool.false_eq_true, ↓reduceIte]
          exact Fin.ext (by simp [evenIdx]; omega)
        · simp only [decide_eq_true (by omega : k.val % 2 = 1), ↓reduceIte]
          exact Fin.ext (by simp [oddIdx]; omega) }
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl), Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => by rw [Fintype.sum_bool, add_comm]; rfl

private theorem chiMat_even_even {r c : ℕ} (A : Matrix (Fin r) (Fin c) (Quaternion ℝ))
    (i : Fin r) (j : Fin c) :
    chiMat A (evenIdx i) (evenIdx j) = quatC1 (A i j) := by
  simp [chiMat, evenIdx]

private theorem chiMat_even_odd {r c : ℕ} (A : Matrix (Fin r) (Fin c) (Quaternion ℝ))
    (i : Fin r) (j : Fin c) :
    chiMat A (evenIdx i) (oddIdx j) = quatC2 (A i j) := by
  simp only [chiMat, Matrix.of_apply, evenIdx, oddIdx, Nat.mul_mod_right, ↓reduceIte]
  simp [show (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin c) = j from Fin.ext (by simp; omega)]

private theorem chiMat_odd_even {r c : ℕ} (A : Matrix (Fin r) (Fin c) (Quaternion ℝ))
    (i : Fin r) (j : Fin c) :
    chiMat A (oddIdx i) (evenIdx j) = -star (quatC2 (A i j)) := by
  simp only [chiMat, Matrix.of_apply, evenIdx, oddIdx, Nat.mul_mod_right, ↓reduceIte]
  simp [show (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin r) = i from Fin.ext (by simp; omega)]

private theorem chiMat_odd_odd {r c : ℕ} (A : Matrix (Fin r) (Fin c) (Quaternion ℝ))
    (i : Fin r) (j : Fin c) :
    chiMat A (oddIdx i) (oddIdx j) = star (quatC1 (A i j)) := by
  simp only [chiMat, Matrix.of_apply, oddIdx]
  simp [show (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin r) = i from Fin.ext (by simp; omega),
    show (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin c) = j from Fin.ext (by simp; omega)]

private theorem fin_two_mul_split {m : ℕ} (a : Fin (2 * m)) :
    a = evenIdx ⟨a.val / 2, by omega⟩ ∨ a = oddIdx ⟨a.val / 2, by omega⟩ := by
  rcases Nat.mod_two_eq_zero_or_one a.val with h | h
  · left; exact Fin.ext (by simp [evenIdx]; omega)
  · right; exact Fin.ext (by simp [oddIdx]; omega)

private theorem chiMat_zero (r c : ℕ) :
    chiMat (0 : Matrix (Fin r) (Fin c) (Quaternion ℝ)) = 0 := by
  ext a b; dsimp only [chiMat, Matrix.of_apply]
  have h1 : quatC1 0 = 0 := Complex.ext rfl rfl
  have h2 : quatC2 0 = 0 := Complex.ext rfl rfl
  simp only [Matrix.zero_apply, h1, h2, star_zero, neg_zero, ite_self]

theorem chiMat_add {r c : ℕ} (A B : Matrix (Fin r) (Fin c) (Quaternion ℝ)) :
    chiMat (A + B) = chiMat A + chiMat B := by
  ext a b; simp only [chiMat, Matrix.of_apply, Matrix.add_apply, quatC1_add, quatC2_add]
  split_ifs; all_goals simp [star_add, add_comm]

theorem chiMat_sub {r c : ℕ} (A B : Matrix (Fin r) (Fin c) (Quaternion ℝ)) :
    chiMat (A - B) = chiMat A - chiMat B := by
  ext a b
  have hq1 (p q : Quaternion ℝ) : quatC1 (p - q) = quatC1 p - quatC1 q := Complex.ext rfl rfl
  have hq2 (p q : Quaternion ℝ) : quatC2 (p - q) = quatC2 p - quatC2 q := Complex.ext rfl rfl
  simp only [chiMat, Matrix.of_apply, Matrix.sub_apply, hq1, hq2]
  split_ifs; all_goals simp [sub_eq_add_neg, add_comm]

theorem chiMat_smul {r c : ℕ} (t : ℝ) (A : Matrix (Fin r) (Fin c) (Quaternion ℝ)) :
    chiMat (t • A) = (t : ℂ) • chiMat A := by
  ext a b; simp only [chiMat, Matrix.of_apply, Matrix.smul_apply, quatC1_smul, quatC2_smul,
    smul_eq_mul]
  split_ifs <;> simp

theorem chiMat_sum {r c : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin r) (Fin c) (Quaternion ℝ)) :
    chiMat (∑ i ∈ s, f i) = ∑ i ∈ s, chiMat (f i) :=
  map_sum ({ toFun := chiMat, map_zero' := chiMat_zero r c, map_add' := chiMat_add } :
    Matrix (Fin r) (Fin c) (Quaternion ℝ) →+ Matrix (Fin (2 * r)) (Fin (2 * c)) ℂ) f s

@[simp] theorem chiMat_one (D : ℕ) :
    chiMat (1 : Matrix (Fin D) (Fin D) (Quaternion ℝ)) = 1 := by
  ext a b; simp only [chiMat, Matrix.of_apply, Matrix.one_apply]
  have hq : quatC1 1 = 1 ∧ quatC1 0 = 0 ∧ quatC2 1 = 0 ∧ quatC2 0 = 0 :=
    ⟨Complex.ext rfl rfl, Complex.ext rfl rfl, Complex.ext rfl rfl, Complex.ext rfl rfl⟩
  have heq (h : a.val % 2 = b.val % 2) :
      (⟨a.val / 2, by omega⟩ : Fin D) = ⟨b.val / 2, by omega⟩ ↔ a = b :=
    ⟨fun h' => Fin.ext (by have := congrArg Fin.val h'; dsimp only at this; omega),
     fun h' => by subst h'; rfl⟩
  by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
  · simp [ha, hb, heq (by omega)]; split_ifs <;> simp [hq]
  · simp [ha, hb, show a ≠ b from fun h => hb (by subst h; exact ha)]; split_ifs <;> simp [hq]
  · simp [ha, hb, show a ≠ b from fun h => ha (by subst h; exact hb)]; split_ifs <;> simp [hq]
  · simp [ha, hb, heq (by omega)]; split_ifs <;> simp [hq]

theorem chiMat_mul {r m c : ℕ} (A : Matrix (Fin r) (Fin m) (Quaternion ℝ))
    (B : Matrix (Fin m) (Fin c) (Quaternion ℝ)) :
    chiMat (A * B) = chiMat A * chiMat B := by
  ext a b
  rcases fin_two_mul_split a with ha | ha <;> rcases fin_two_mul_split b with hb | hb <;>
    rw [ha, hb] <;>
    simp only [Matrix.mul_apply, sum_fin_two_mul, chiMat_even_even, chiMat_even_odd,
      chiMat_odd_even, chiMat_odd_odd]
  · rw [quatC1_sum]; refine sum_congr rfl fun j _ => ?_; rw [quatC1_mul]; ring
  · rw [quatC2_sum]; refine sum_congr rfl fun j _ => ?_; rw [quatC2_mul]
  · rw [show -star (quatC2 (∑ j : Fin m, A _ j * B j _)) =
        -(starRingEnd ℂ) (∑ j : Fin m, quatC2 (A _ j * B j _)) by rw [quatC2_sum]; rfl,
      map_sum, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_; rw [quatC2_mul]; simp
  · rw [show star (quatC1 (∑ j : Fin m, A _ j * B j _)) =
        (starRingEnd ℂ) (∑ j : Fin m, quatC1 (A _ j * B j _)) by rw [quatC1_sum]; rfl,
      map_sum]
    refine sum_congr rfl fun j _ => ?_; rw [quatC1_mul]; simp; ring

theorem chiMat_conjTranspose {r c : ℕ} (A : Matrix (Fin r) (Fin c) (Quaternion ℝ)) :
    chiMat (quatConjTrans A) = (chiMat A)ᴴ := by
  ext a b
  rcases fin_two_mul_split a with ha | ha <;> rcases fin_two_mul_split b with hb | hb <;>
    rw [ha, hb] <;>
    simp [Matrix.conjTranspose_apply, quatConjTrans, chiMat_even_even, chiMat_even_odd,
      chiMat_odd_even, chiMat_odd_odd, quatC1_star, quatC2_star]

theorem IsQuatHerm.isHermitian {D : ℕ} {A : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hA : IsQuatHerm A) : (chiMat A).IsHermitian := by
  rw [Matrix.IsHermitian, ← chiMat_conjTranspose, hA]

private theorem IsQuatHerm.entry {D : ℕ} {A : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hA : IsQuatHerm A) (i j : Fin D) : star (A j i) = A i j := by
  have := congrFun (congrFun hA i) j; simpa [quatConjTrans] using this

theorem isQuatHerm_add {D : ℕ} {A B : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hA : IsQuatHerm A) (hB : IsQuatHerm B) : IsQuatHerm (A + B) := by
  ext1 i j; simp [quatConjTrans, star_add, hA.entry i j, hB.entry i j]

theorem isQuatHerm_smul {D : ℕ} (t : ℝ) {A : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hA : IsQuatHerm A) : IsQuatHerm (t • A) := by
  ext1 i j; simp [quatConjTrans, hA.entry i j]

theorem isQuatHerm_one (D : ℕ) : IsQuatHerm (1 : Matrix (Fin D) (Fin D) (Quaternion ℝ)) := by
  ext1 i j; simp only [quatConjTrans, Matrix.map_apply, Matrix.transpose_apply, Matrix.one_apply]
  split_ifs with h1 h2 <;> simp_all [eq_comm]

theorem isQuatHerm_zero (D : ℕ) : IsQuatHerm (0 : Matrix (Fin D) (Fin D) (Quaternion ℝ)) := by
  ext1 i j; simp [quatConjTrans]

theorem isQuatHerm_sum {D : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hf : ∀ i ∈ s, IsQuatHerm (f i)) :
    IsQuatHerm (∑ i ∈ s, f i) := by
  classical
  exact Finset.sum_induction f IsQuatHerm (fun _ _ => isQuatHerm_add) (isQuatHerm_zero D) hf

/-- Column matrix `chiMat` of a single quaternionic vector `u : Fin D → ℍ`. -/
@[expose] def chiVec {D : ℕ} (u : Fin D → Quaternion ℝ) : Matrix (Fin (2 * D)) (Fin 2) ℂ :=
  chiMat (Matrix.of fun i (_ : Fin 1) => u i)

theorem chiMat_quatOuter_eq_mul {D : ℕ} (u w : Fin D → Quaternion ℝ) :
    chiMat (quatOuter u w) = chiVec u * (chiVec w)ᴴ := by
  rw [chiVec, chiVec, ← chiMat_conjTranspose, ← chiMat_mul]
  congr 1; ext1 i j; simp [quatOuter, Matrix.mul_apply, quatConjTrans]

theorem chiMat_quatOuter_posSemidef {D : ℕ} (u : Fin D → Quaternion ℝ) :
    (chiMat (quatOuter u u)).PosSemidef := by
  rw [chiMat_quatOuter_eq_mul]
  have h := (Matrix.PosSemidef.one (R := ℂ) (n := Fin 2)).mul_mul_conjTranspose_same (chiVec u)
  simpa [Matrix.mul_one] using h

theorem isQuatHerm_quatOuter {D : ℕ} (u : Fin D → Quaternion ℝ) :
    IsQuatHerm (quatOuter u u) := by
  ext i j <;> simp [quatConjTrans, quatOuter]

theorem chiMat_quatOuter_trace {D : ℕ} (u : Fin D → Quaternion ℝ) :
    (chiMat (quatOuter u u)).trace = ((2 * ∑ i : Fin D, Quaternion.normSq (u i) : ℝ) : ℂ) := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply]; rw [sum_fin_two_mul]
  have hdiag (i : Fin D) : chiMat (quatOuter u u) (evenIdx i) (evenIdx i) +
      chiMat (quatOuter u u) (oddIdx i) (oddIdx i) =
      ((2 * Quaternion.normSq (u i) : ℝ) : ℂ) := by
    rw [chiMat_even_even, chiMat_odd_odd]
    have hns : (quatOuter u u i i).re = Quaternion.normSq (u i) := by
      simp [quatOuter, Quaternion.normSq_def]
    apply Complex.ext
    · simp only [quatC1, Complex.add_re, Complex.star_def, Complex.conj_re, hns,
        Complex.ofReal_re]; ring
    · simp [quatC1]
  simp_rw [hdiag, ← Complex.ofReal_sum, ← Finset.mul_sum]

end SymplecticEmbedding

section QdetAndCharPoly

/-- Quaternionic determinant `qdet(X) := Pf(J_{2D} X)` where `J_{2D} = Matrix.stdSkew D`. -/
@[expose] def qdet {R : Type*} [CommRing R] {D : ℕ}
    (X : Matrix (Fin (2 * D)) (Fin (2 * D)) R) : R :=
  (Matrix.stdSkew (R := R) D * X).pfaffian

theorem qdet_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {D : ℕ}
    (X : Matrix (Fin (2 * D)) (Fin (2 * D)) R) :
    qdet (X.map f) = f (qdet X) := by
  have hsk : (Matrix.stdSkew (R := R) D).map f = Matrix.stdSkew (R := S) D := by
    ext i j; simp only [Matrix.map_apply, Matrix.stdSkew, Matrix.of_apply]
    split_ifs <;> simp
  unfold qdet
  rw [← hsk, show (Matrix.stdSkew (R := R) D).map f * X.map f =
      (Matrix.stdSkew (R := R) D * X).map f from by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul], Matrix.pfaffian_map]

theorem qdet_smul {R : Type*} [CommRing R] {D : ℕ} (c : R)
    (X : Matrix (Fin (2 * D)) (Fin (2 * D)) R) :
    qdet (c • X) = c ^ D * qdet X := by
  unfold qdet Matrix.pfaffian
  rw [Matrix.mul_smul]
  simpa [Matrix.smul_apply, smul_eq_mul, List.length_finRange,
    Nat.mul_div_right D (by decide : 0 < 2)] using
    Cslib.Pfaffian.wick_const_mul
      (fun i j : Fin (2 * D) => ((Matrix.stdSkew (R := R) D * X : Matrix _ _ R) i j)) c
      (List.finRange (2 * D))

theorem qdet_smul_one {R : Type*} [CommRing R] (t : R) (D : ℕ) :
    qdet (t • (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) R)) = t ^ D := by
  rw [qdet_smul, qdet, Matrix.mul_one, Matrix.pfaffian_stdSkew, mul_one]

theorem qdet_sq_eq_det_of_alternating {R : Type*} [CommRing R] {D : ℕ}
    {X : Matrix (Fin (2 * D)) (Fin (2 * D)) R}
    (hT : (Matrix.stdSkew (R := R) D * X)ᵀ = -(Matrix.stdSkew (R := R) D * X))
    (hdiag : ∀ k, (Matrix.stdSkew (R := R) D * X) k k = 0) :
    (qdet X) ^ 2 = X.det := by
  have h1 := Matrix.pfaffian_sq hT hdiag
  change (qdet X) ^ 2 = (Matrix.stdSkew (R := R) D * X).det at h1
  have hstd : (Matrix.stdSkew (R := R) D).det = 1 := by
    rw [← Matrix.pfaffian_sq (Matrix.stdSkew_transpose D) (Matrix.stdSkew_diag D),
      Matrix.pfaffian_stdSkew, one_pow]
  rwa [Matrix.det_mul, hstd, one_mul] at h1

theorem stdSkew_mul_chiMat_alternating {D : ℕ}
    {H : Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hH : IsQuatHerm H) :
    (Matrix.stdSkew (R := ℂ) D * chiMat H)ᵀ = -(Matrix.stdSkew (R := ℂ) D * chiMat H) ∧
      ∀ k, (Matrix.stdSkew (R := ℂ) D * chiMat H) k k = 0 := by
  have hsk_even (i : Fin D) (k : Fin (2 * D)) :
      (Matrix.stdSkew (R := ℂ) D) (evenIdx i) k = if k = oddIdx i then 1 else 0 := by
    simp only [Matrix.stdSkew, Matrix.of_apply, evenIdx, oddIdx]
    by_cases hk : k.val = 2 * i.val + 1
    · simp [show k = ⟨2 * i.val + 1, by omega⟩ from Fin.ext hk]
    · simp [hk, show k ≠ ⟨2 * i.val + 1, by omega⟩ from fun h => hk (congrArg Fin.val h),
        show ¬ (k.val % 2 = 0 ∧ 2 * i.val = k.val + 1) by omega]
  have hsk_odd (i : Fin D) (k : Fin (2 * D)) :
      (Matrix.stdSkew (R := ℂ) D) (oddIdx i) k = if k = evenIdx i then -1 else 0 := by
    simp only [Matrix.stdSkew, Matrix.of_apply, evenIdx, oddIdx]
    by_cases hk : k.val = 2 * i.val
    · simp [show k = ⟨2 * i.val, by omega⟩ from Fin.ext hk]
    · simp [show k ≠ ⟨2 * i.val, by omega⟩ from fun h => hk (congrArg Fin.val h),
        show ¬ (k.val % 2 = 0 ∧ 2 * i.val = k.val) by omega]
  have hm_ee (i j : Fin D) : (Matrix.stdSkew (R := ℂ) D * chiMat H) (evenIdx i)
      (evenIdx j) = -star (quatC2 (H i j)) := by
    simp [Matrix.mul_apply, hsk_even, chiMat_odd_even]
  have hm_eo (i j : Fin D) : (Matrix.stdSkew (R := ℂ) D * chiMat H) (evenIdx i)
      (oddIdx j) = star (quatC1 (H i j)) := by
    simp [Matrix.mul_apply, hsk_even, chiMat_odd_odd]
  have hm_oe (i j : Fin D) : (Matrix.stdSkew (R := ℂ) D * chiMat H) (oddIdx i)
      (evenIdx j) = -quatC1 (H i j) := by
    simp [Matrix.mul_apply, hsk_odd, chiMat_even_even]
  have hm_oo (i j : Fin D) : (Matrix.stdSkew (R := ℂ) D * chiMat H) (oddIdx i)
      (oddIdx j) = -quatC2 (H i j) := by
    simp [Matrix.mul_apply, hsk_odd, chiMat_even_odd]
  have hji1 (i j : Fin D) : quatC1 (H j i) = star (quatC1 (H i j)) := by
    rw [← hH.entry i j, quatC1_star, star_star]
  have hji2 (i j : Fin D) : quatC2 (H j i) = -quatC2 (H i j) := by
    rw [← hH.entry i j, quatC2_star, neg_neg]
  have hdiag2 (i : Fin D) : quatC2 (H i i) = 0 := by
    have h := hji2 i i
    have hr := congrArg Complex.re h; have hi := congrArg Complex.im h
    simp only [Complex.neg_re, Complex.neg_im] at hr hi
    exact Complex.ext (by simp; linarith) (by simp; linarith)
  constructor
  · ext a b; rw [Matrix.transpose_apply, Matrix.neg_apply]
    rcases fin_two_mul_split a with ha | ha <;> rcases fin_two_mul_split b with hb | hb <;>
      rw [ha, hb]
    · rw [hm_ee, hm_ee, hji2 _ _]; simp
    · rw [hm_oe, hm_eo, hji1 _ _]
    · rw [hm_eo, hm_oe, hji1 _ _]; simp
    · rw [hm_oo, hm_oo, hji2 _ _]
  · intro k; rcases fin_two_mul_split k with hk | hk <;> rw [hk]
    · rw [hm_ee, hdiag2, star_zero, neg_zero]
    · rw [hm_oo, hdiag2, neg_zero]

theorem alternating_add {R : Type*} [CommRing R] {D : ℕ}
    {X Y : Matrix (Fin (2 * D)) (Fin (2 * D)) R}
    (hX : (Matrix.stdSkew (R := R) D * X)ᵀ = -(Matrix.stdSkew (R := R) D * X) ∧
      ∀ k, (Matrix.stdSkew (R := R) D * X) k k = 0)
    (hY : (Matrix.stdSkew (R := R) D * Y)ᵀ = -(Matrix.stdSkew (R := R) D * Y) ∧
      ∀ k, (Matrix.stdSkew (R := R) D * Y) k k = 0) :
    (Matrix.stdSkew (R := R) D * (X + Y))ᵀ = -(Matrix.stdSkew (R := R) D * (X + Y)) ∧
      ∀ k, (Matrix.stdSkew (R := R) D * (X + Y)) k k = 0 := by
  rw [Matrix.mul_add]
  exact ⟨by rw [Matrix.transpose_add, hX.1, hY.1, neg_add], fun k => by simp [hX.2 k, hY.2 k]⟩

theorem alternating_smul {R : Type*} [CommRing R] {D : ℕ} (c : R)
    {X : Matrix (Fin (2 * D)) (Fin (2 * D)) R}
    (hX : (Matrix.stdSkew (R := R) D * X)ᵀ = -(Matrix.stdSkew (R := R) D * X) ∧
      ∀ k, (Matrix.stdSkew (R := R) D * X) k k = 0) :
    (Matrix.stdSkew (R := R) D * (c • X))ᵀ = -(Matrix.stdSkew (R := R) D * (c • X)) ∧
      ∀ k, (Matrix.stdSkew (R := R) D * (c • X)) k k = 0 := by
  rw [Matrix.mul_smul]
  exact ⟨by rw [Matrix.transpose_smul, hX.1, smul_neg], fun k => by simp [hX.2 k]⟩

theorem alternating_one {R : Type*} [CommRing R] (D : ℕ) :
    (Matrix.stdSkew (R := R) D * (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) R))ᵀ =
      -(Matrix.stdSkew (R := R) D * 1) ∧
      ∀ k, (Matrix.stdSkew (R := R) D * (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) R)) k k = 0 := by
  rw [Matrix.mul_one]; exact ⟨Matrix.stdSkew_transpose D, Matrix.stdSkew_diag D⟩

theorem alternating_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {D : ℕ}
    {X : Matrix (Fin (2 * D)) (Fin (2 * D)) R}
    (hX : (Matrix.stdSkew (R := R) D * X)ᵀ = -(Matrix.stdSkew (R := R) D * X) ∧
      ∀ k, (Matrix.stdSkew (R := R) D * X) k k = 0) :
    (Matrix.stdSkew (R := S) D * X.map φ)ᵀ = -(Matrix.stdSkew (R := S) D * X.map φ) ∧
      ∀ k, (Matrix.stdSkew (R := S) D * X.map φ) k k = 0 := by
  have hsk : (Matrix.stdSkew (R := R) D).map φ = Matrix.stdSkew (R := S) D := by
    ext i j; simp only [Matrix.map_apply, Matrix.stdSkew, Matrix.of_apply]; split_ifs <;> simp
  have heq : Matrix.stdSkew (R := S) D * X.map φ = (Matrix.stdSkew (R := R) D * X).map φ := by
    rw [← hsk]; ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  rw [heq]
  refine ⟨?_, fun k => by simp [hX.2 k]⟩
  ext i j; simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply, ← map_neg]
  exact congrArg φ (by simpa using congrFun (congrFun hX.1 i) j)

private theorem wick_linear_perturb_natDegree_le_and_coeff {R : Type*} [CommRing R] {α : Type*}
    (a b : α → α → R) :
    ∀ (n : ℕ) (xs : List α), xs.length ≤ n →
      (Cslib.Pfaffian.wick (fun x y => Polynomial.C (a x y) + Polynomial.X * Polynomial.C (b x y))
        xs).natDegree ≤ xs.length / 2 ∧
      (Even xs.length →
        (Cslib.Pfaffian.wick (fun x y => Polynomial.C (a x y) + Polynomial.X * Polynomial.C (b x y))
          xs).coeff (xs.length / 2) = Cslib.Pfaffian.wick b xs) := by
  intro n
  induction n with
  | zero =>
    intro xs hlen
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp
  | succ n ih =>
    intro xs hlen
    rcases xs with _ | ⟨x, xs⟩
    · simp
    · by_cases hodd : Odd (x :: xs).length
      · have hzero : Cslib.Pfaffian.wick
            (fun u v => Polynomial.C (a u v) + Polynomial.X * Polynomial.C (b u v)) (x :: xs) = 0 :=
          Cslib.Pfaffian.wick_eq_zero_of_odd hodd
        rw [hzero]
        refine ⟨by simp, fun hev => ?_⟩
        exact absurd hev (Nat.not_even_iff_odd.2 hodd)
      · rw [Cslib.Pfaffian.wick_cons_eq_sum]
        have hev : Even (x :: xs).length := Nat.even_or_odd _ |>.resolve_right hodd
        obtain ⟨k, hk⟩ := hev
        have hxlen : xs.length + 1 = 2 * k := by simpa [List.length_cons, two_mul] using hk
        rcases k with _ | k
        · simp at hxlen
        · have hk2 : (x :: xs).length / 2 = k + 1 := by simp [List.length_cons]; omega
          have hterm : ∀ i : Fin xs.length,
              ((-1 : Polynomial R) ^ (i : ℕ) *
                (Polynomial.C (a x xs[i]) + Polynomial.X * Polynomial.C (b x xs[i])) *
                Cslib.Pfaffian.wick
                  (fun u v => Polynomial.C (a u v) + Polynomial.X * Polynomial.C (b u v))
                  (xs.eraseIdx i)).natDegree ≤ k + 1 := by
            intro i
            have her_len : (xs.eraseIdx i).length = 2 * k := by
              rw [List.length_eraseIdx_of_lt i.isLt]; omega
            have hih := (ih (xs.eraseIdx i) (by omega)).1
            rw [her_len, show 2 * k / 2 = k by omega] at hih
            have hlin :
                (Polynomial.C (a x xs[i]) + Polynomial.X * Polynomial.C (b x xs[i])).natDegree ≤
                  1 := by
              refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
              exact (Polynomial.natDegree_mul_le).trans (by
                rw [Polynomial.natDegree_C, add_zero]; exact Polynomial.natDegree_X_le)
            have hsign : (-1 : Polynomial R) ^ (i : ℕ) = Polynomial.C ((-1 : R) ^ (i : ℕ)) := by
              simp
            have hdeg1 :
                ((-1 : Polynomial R) ^ (i : ℕ) *
                  (Polynomial.C (a x xs[i]) + Polynomial.X * Polynomial.C (b x xs[i]))).natDegree ≤
                  1 := by
              rw [hsign]
              refine (Polynomial.natDegree_mul_le).trans ?_
              rw [Polynomial.natDegree_C, zero_add]
              exact hlin
            exact (Polynomial.natDegree_mul_le).trans (by omega)
          refine ⟨?_, fun _ => ?_⟩
          · rw [hk2]
            exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => hterm i
          · rw [hk2, Cslib.Pfaffian.wick_cons_eq_sum]
            rw [← Polynomial.lcoeff_apply, map_sum]
            simp only [Polynomial.lcoeff_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            have her_len : (xs.eraseIdx i).length = 2 * k := by
              rw [List.length_eraseIdx_of_lt i.isLt]; omega
            have hih := ih (xs.eraseIdx i) (by omega)
            rw [her_len, show 2 * k / 2 = k by omega] at hih
            have hWdeg := hih.1
            have hWcoeff := hih.2 ⟨k, two_mul k⟩
            set W := Cslib.Pfaffian.wick
              (fun u v => Polynomial.C (a u v) + Polynomial.X * Polynomial.C (b u v))
              (xs.eraseIdx i)
            have hsign : (-1 : Polynomial R) ^ (i : ℕ) = Polynomial.C ((-1 : R) ^ (i : ℕ)) := by
              simp
            rw [hsign, mul_assoc, Polynomial.coeff_C_mul, add_mul, Polynomial.coeff_add,
              Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
            have hW0 : W.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hW0, mul_zero, zero_add, hWcoeff, mul_assoc]

private theorem qdet_charpoly_deg {D : ℕ} (B : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ) :
    let qC : Polynomial ℂ := qdet ((Polynomial.X : Polynomial ℂ) •
      (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) (Polynomial ℂ)) - B.map Polynomial.C)
    qC.natDegree = D ∧ qC.Monic := by
  intro qC
  let M : Matrix (Fin (2 * D)) (Fin (2 * D)) (Polynomial ℂ) := Matrix.stdSkew D *
    ((Polynomial.X : Polynomial ℂ) • (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) (Polynomial ℂ)) -
      B.map Polynomial.C)
  have hsk_map : (Matrix.stdSkew (R := ℂ[X]) D) = (Matrix.stdSkew (R := ℂ) D).map Polynomial.C := by
    ext i j; simp only [Matrix.map_apply, Matrix.stdSkew, Matrix.of_apply]; split_ifs <;> simp
  have hM (u v : Fin (2 * D)) : M u v =
      Polynomial.C (-(Matrix.stdSkew (R := ℂ) D * B) u v) +
        Polynomial.X * Polynomial.C ((Matrix.stdSkew (R := ℂ) D) u v) := by
    simp only [M, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, mul_sub]
    rw [Finset.sum_ite_eq', ite_eq_left (mem_univ v), hsk_map]
    simp only [Matrix.map_apply, sub_eq_add_neg, ← map_neg, ← map_mul, ← map_sum]
    ring
  have hwick := wick_linear_perturb_natDegree_le_and_coeff
    (fun u v => -(Matrix.stdSkew (R := ℂ) D * B) u v) (Matrix.stdSkew (R := ℂ) D)
    (2 * D) (List.finRange (2 * D)) (by simp)
  have hqC_eq : qC = Cslib.Pfaffian.wick
      (fun u v => Polynomial.C (-(Matrix.stdSkew (R := ℂ) D * B) u v) +
        Polynomial.X * Polynomial.C ((Matrix.stdSkew (R := ℂ) D) u v))
      (List.finRange (2 * D)) := by
    change Matrix.pfaffian M = _
    unfold Matrix.pfaffian
    simp_rw [hM]
  have hdeg_le : qC.natDegree ≤ D := by
    have h1 := hwick.1
    rw [List.length_finRange, Nat.mul_div_right D (by decide : 0 < 2), ← hqC_eq] at h1
    exact h1
  have hcoeff_eq : qC.coeff D = 1 := by
    have hc := hwick.2 ⟨D, by simp [two_mul]⟩
    rw [List.length_finRange, Nat.mul_div_right D (by decide : 0 < 2), ← hqC_eq] at hc
    exact hc.trans (by
      change (Matrix.stdSkew (R := ℂ) D).pfaffian = 1
      exact Matrix.pfaffian_stdSkew D)
  have hdeg_eq : qC.natDegree = D :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_eq]; exact one_ne_zero))
  exact ⟨hdeg_eq, by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_eq]⟩

private theorem qdet_charpoly_complex {D : ℕ} {A : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hA : IsQuatHerm A) :
    let qC : Polynomial ℂ := qdet ((Polynomial.X : Polynomial ℂ) •
      (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) (Polynomial ℂ)) - (chiMat A).map Polynomial.C)
    qC.Monic ∧ qC.natDegree = D ∧ qC ^ 2 = (chiMat A).charpoly ∧
      ∀ r ∈ qC.roots, r.im = 0 := by
  intro qC
  have h1 := alternating_map (Polynomial.C : ℂ →+* ℂ[X]) (alternating_one (R := ℂ) D)
  have hA' := alternating_map (Polynomial.C : ℂ →+* ℂ[X]) (stdSkew_mul_chiMat_alternating hA)
  have hcomb := alternating_add (alternating_smul (Polynomial.X : ℂ[X]) h1)
    (alternating_smul (-1 : ℂ[X]) hA')
  have hmat : (Polynomial.X : ℂ[X]) • (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ[X]) -
      (chiMat A).map Polynomial.C = (Polynomial.X : ℂ[X]) •
      (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ).map Polynomial.C +
      (-1 : ℂ[X]) • (chiMat A).map Polynomial.C := by
    ext i j; simp [Matrix.one_apply, sub_eq_add_neg]
  have hsq : qC ^ 2 = (chiMat A).charpoly := by
    refine (qdet_sq_eq_det_of_alternating (hmat ▸ hcomb.1) (hmat ▸ hcomb.2)).trans ?_
    rw [Matrix.charpoly, Matrix.charmatrix]; congr 1; ext i j
    simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
  obtain ⟨hdeg_eq, hmonic⟩ := qdet_charpoly_deg (chiMat A)
  have hroots_im : ∀ r ∈ qC.roots, r.im = 0 := fun r hr => by
    have h0 : qC.eval r = 0 := (Polynomial.mem_roots hmonic.ne_zero).mp hr
    have hch : (chiMat A).charpoly.eval r = 0 := by
      rw [← hsq, Polynomial.eval_pow, h0, zero_pow two_ne_zero]
    rw [Matrix.IsHermitian.charpoly_eq hA.isHermitian, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hch
    obtain ⟨i, _, hi⟩ := hch
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    simp [hi]
  exact ⟨hmonic, hdeg_eq, hsq, hroots_im⟩

/-- Real degree-`D` characteristic polynomial `qdet(y I_{2D} - χ(A))` for quaternionic
Hermitian `A`. -/
@[expose] noncomputable def qdetCharPoly {D : ℕ}
    (A : Matrix (Fin D) (Fin D) (Quaternion ℝ)) : Polynomial ℝ :=
  let qC : Polynomial ℂ := qdet ((Polynomial.X : Polynomial ℂ) •
    (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) (Polynomial ℂ)) - (chiMat A).map Polynomial.C)
  (qC.roots.map fun r => Polynomial.X - Polynomial.C r.re).prod

theorem qdetCharPoly_spec {D : ℕ} {A : Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hA : IsQuatHerm A) :
    let qR := qdetCharPoly A
    (qR.map (algebraMap ℝ ℂ)) ^ 2 = (chiMat A).charpoly ∧
      IsRealRooted qR ∧ qR.natDegree = D ∧
      (∀ r ∈ qR.roots, ∃ i : Fin (2 * D), r = (hA.isHermitian).eigenvalues i) ∧
      (∀ i : Fin (2 * D), ((hA.isHermitian).eigenvalues i) ∈ qR.roots) ∧
      (∀ y : ℝ, ((qR.eval y : ℝ) : ℂ) = qdet ((y : ℂ) • 1 - chiMat A)) := by
  intro qR
  obtain ⟨hmonic, hdeg, hsq, hrim⟩ := qdet_charpoly_complex hA
  set qC : Polynomial ℂ := qdet ((Polynomial.X : Polynomial ℂ) •
    (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) (Polynomial ℂ)) - (chiMat A).map Polynomial.C)
  let sR : Multiset ℝ := qC.roots.map Complex.re
  have hR_eq : qR = (sR.map fun a => Polynomial.X - Polynomial.C a).prod := by
    dsimp only [qR, qdetCharPoly, sR]; rw [Multiset.map_map]; rfl
  have hsp : qC = (qC.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
    simpa [hmonic.leadingCoeff] using (IsAlgClosed.splits qC).eq_prod_roots
  have hmap : qR.map (algebraMap ℝ ℂ) = qC := by
    rw [hR_eq, Polynomial.map_multiset_prod, Multiset.map_map]
    conv_rhs => rw [hsp]
    rw [Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr => ?_)
    simp only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Complex.coe_algebraMap]
    rw [show (r.re : ℂ) = r from Complex.ext rfl (hrim r hr).symm]
  have hR_monic : qR.Monic := hR_eq ▸ Polynomial.monic_multisetProd_X_sub_C sR
  have hR_deg : qR.natDegree = D := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hmap, hdeg]
  have hR_roots : qR.roots.card = qR.natDegree := by
    rw [hR_eq, Polynomial.roots_multiset_prod_X_sub_C, Multiset.card_map, ← hR_eq, hR_deg, ← hdeg]
    exact (Polynomial.splits_iff_card_roots).mp (IsAlgClosed.splits qC)
  refine ⟨hmap ▸ hsq, ⟨hR_monic, hR_roots⟩, hR_deg, fun r hr => ?_, fun i => ?_, fun y => ?_⟩
  · have hrC : (qR.map (algebraMap ℝ ℂ)).eval (r : ℂ) = 0 := by
      rw [← Complex.coe_algebraMap, Polynomial.eval_map_algebraMap,
        Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
        (Polynomial.mem_roots hR_monic.ne_zero).mp hr, map_zero]
    have hch : (chiMat A).charpoly.eval (r : ℂ) = 0 := by
      rw [← hsq, ← hmap, Polynomial.eval_pow, hrC, zero_pow two_ne_zero]
    rw [Matrix.IsHermitian.charpoly_eq hA.isHermitian, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hch
    obtain ⟨i, _, hi⟩ := hch
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    exact ⟨i, Complex.ofReal_injective hi⟩
  · have hch : (chiMat A).charpoly.eval ((hA.isHermitian).eigenvalues i : ℂ) = 0 := by
      rw [Matrix.IsHermitian.charpoly_eq hA.isHermitian, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (mem_univ i) (by simp)
    rw [← hsq, ← hmap, Polynomial.eval_pow, pow_eq_zero_iff two_ne_zero, ← Complex.coe_algebraMap,
      Polynomial.eval_map_algebraMap,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ)] at hch
    exact (Polynomial.mem_roots hR_monic.ne_zero).mpr
      ((algebraMap ℝ ℂ).injective (by simpa using hch))
  · rw [← Complex.coe_algebraMap,
      ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) y qR,
      ← Polynomial.eval_map_algebraMap, Complex.coe_algebraMap, hmap]
    change (Polynomial.evalRingHom (y : ℂ)) qC = _
    dsimp only [qC]; rw [← qdet_map (Polynomial.evalRingHom (y : ℂ))]
    congr 1; ext a b; simp [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp

private theorem qdet_chiMat_eq_eval_zero {D : ℕ} {A : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hA : IsQuatHerm A) :
    qdet (chiMat A) = ((((-1 : ℝ) ^ D * (qdetCharPoly A).eval 0 : ℝ) : ℂ)) := by
  have hev := (qdetCharPoly_spec hA).2.2.2.2.2 0
  simp only [Complex.ofReal_zero, zero_smul, zero_sub] at hev
  have hneg : qdet (-chiMat A) = (-1 : ℂ) ^ D * qdet (chiMat A) := by
    rw [← neg_one_smul ℂ (chiMat A), qdet_smul]
  rw [hneg] at hev
  calc qdet (chiMat A) = (-1 : ℂ) ^ D * ((-1 : ℂ) ^ D * qdet (chiMat A)) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    _ = (-1 : ℂ) ^ D * (((qdetCharPoly A).eval 0 : ℝ) : ℂ) := by rw [← hev]
    _ = _ := by push_cast; rfl

theorem qdet_im_zero_of_isQuatHerm {D : ℕ} {A : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hA : IsQuatHerm A) :
    (qdet (chiMat A)).im = 0 := by
  rw [qdet_chiMat_eq_eval_zero hA, Complex.ofReal_im]

theorem qdet_pos_of_posDef {D : ℕ} {A : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hA : IsQuatHerm A) (hPD : (chiMat A).PosDef) :
    0 < (qdet (chiMat A)).re := by
  obtain ⟨_, hrr, hdeg, hmem, _, _⟩ := qdetCharPoly_spec hA
  have hprod : qdetCharPoly A =
      ((qdetCharPoly A).roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
    simpa [hrr.1.leadingCoeff] using (Polynomial.splits_iff_card_roots.mpr hrr.2).eq_prod_roots
  have hc : (qdetCharPoly A).roots.card = D := hrr.2.trans hdeg
  have hev0 : (qdetCharPoly A).eval 0 = (-1 : ℝ) ^ D * (qdetCharPoly A).roots.prod := by
    conv_lhs => rw [hprod]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub]
    have hm : ((qdetCharPoly A).roots.map fun x => -x).prod =
        (-1 : ℝ) ^ (qdetCharPoly A).roots.card * (qdetCharPoly A).roots.prod := by
      clear hc; induction (qdetCharPoly A).roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
          Multiset.card_cons, pow_succ, ih]; ring
    rw [hm, hc]
  rw [qdet_chiMat_eq_eval_zero hA, Complex.ofReal_re, hev0, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]
  exact Multiset.prod_pos fun r hr => by
    obtain ⟨i, rfl⟩ := hmem r hr; exact hPD.eigenvalues_pos i

theorem posDef_chiMat_of_lt_minRoot {D : ℕ}
    {A : Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hA : IsQuatHerm A) {y : ℝ}
    (hy : y < minRoot (qdetCharPoly A)) :
    (chiMat A - (y : ℂ) • (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ)).PosDef := by
  obtain ⟨_, _, _, _, heig, _⟩ := qdetCharPoly_spec hA
  have heig_pos : ∀ j : Fin (2 * D), y < (hA.isHermitian).eigenvalues j := fun j =>
    lt_of_lt_of_le hy (minRoot_le_and_le_maxRoot (heig j)).1
  let U : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ :=
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ)
  have hsp := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  have hUUt : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have h1 : (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ) = U * diagonal (fun _ => 1) * Uᴴ := by
    rw [diagonal_one, Matrix.mul_one, hUUt]
  have hsub : chiMat A - (y : ℂ) • 1 =
      U * diagonal (fun j => (((hA.isHermitian).eigenvalues j : ℂ) - (y : ℂ))) * Uᴴ := by
    conv_lhs => rw [hsp, h1]
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ,
      ite_true]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    change U a j * ((hA.isHermitian).eigenvalues j : ℂ) * Uᴴ j b - _ = _
    ring
  rw [hsub]
  have hd : (diagonal fun j : Fin (2 * D) =>
      ((hA.isHermitian).eigenvalues j : ℂ) - (y : ℂ)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun j => by
      rw [← Complex.ofReal_sub, Complex.lt_def]; simp [heig_pos j]
  have hinj : Function.Injective (fun v : Fin (2 * D) → ℂ => v ᵥ* U) := fun v w h => by
    have := congrArg (· ᵥ* Uᴴ) h
    simpa [Matrix.vecMul_vecMul, hUUt] using this
  simpa [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same hinj

end QdetAndCharPoly

end Cslib.QuatMatrix
