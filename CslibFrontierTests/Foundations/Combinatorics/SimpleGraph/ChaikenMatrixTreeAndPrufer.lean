/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.TypeStar

/-!
# Tests for `ChaikenMatrixTreeAndPrufer`

Strict `module` client checks (ordinary `import` only, `0 import all`, `assert_not_exists Real`,
`assert_not_exists Complex`) exercising every public theorem of
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer` with evaluated
non-zero concrete witnesses across `ℤ`, `ZMod 2`, non-domain `ZMod 4`, and `MvPolynomial`, together
with `#guard_msgs` standard-axiom checks on all public theorems and `pruferEquiv`.
-/

set_option linter.privateModule false

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer

open Cslib.Combinatorics.ChaikenAndPrufer
open scoped BigOperators

/-! ### 0. Minor-evaluation helpers for `2 × 2` and `3 × 3` deleted-set submatrices -/

private theorem orderEmbOfFin_pair {n : ℕ} {s : Finset (Fin n)} {a b : Fin n}
    (hab : a < b) (hs : s = {a, b}) (h2 : s.card = 2) :
    s.orderEmbOfFin h2 0 = a ∧ s.orderEmbOfFin h2 1 = b := by
  let f : Fin 2 → Fin n := ![a, b]
  have hmem : ∀ i : Fin 2, f i ∈ s := by
    intro i
    fin_cases i
    · rw [hs]
      exact Finset.mem_insert_self a {b}
    · rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hmono : StrictMono f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact hab
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  have heq : f = ⇑(s.orderEmbOfFin h2) := Finset.orderEmbOfFin_unique h2 hmem hmono
  exact ⟨(congrFun heq 0).symm, (congrFun heq 1).symm⟩

private theorem det_finsetComplMinor_two {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (W U : Finset (Fin n)) (hWU : W.card = U.card)
    {r₀ r₁ c₀ c₁ : Fin n} (hr : r₀ < r₁) (hc : c₀ < c₁)
    (hW : Wᶜ = {r₀, r₁}) (hU : Uᶜ = {c₀, c₁}) :
    (finsetComplMinor M W U hWU).det = M r₀ c₀ * M r₁ c₁ - M r₀ c₁ * M r₁ c₀ := by
  have h2W : Wᶜ.card = 2 := by rw [hW, Finset.card_pair hr.ne]
  have h2U : Uᶜ.card = 2 := by rw [hU, Finset.card_pair hc.ne]
  have hcompl : Uᶜ.card = Wᶜ.card := by rw [h2U, h2W]
  have hr_eq := orderEmbOfFin_pair hr hW h2W
  have hc_eq := orderEmbOfFin_pair hc hU h2U
  have hreidx : (finsetComplMinor M W U hWU).det =
      ((finsetComplMinor M W U hWU).reindex (finCongr h2W) (finCongr h2W)).det :=
    (Matrix.det_reindex_self (finCongr h2W) _).symm
  rw [hreidx, Matrix.det_fin_two]
  have hr_cast : ∀ i : Fin 2, (Wᶜ.orderEmbOfFin rfl) ((finCongr h2W).symm i) =
      (Wᶜ.orderEmbOfFin h2W) i := by
    have hfun : (fun j : Fin 2 => (Wᶜ.orderEmbOfFin rfl) ((finCongr h2W).symm j)) =
        ⇑(Wᶜ.orderEmbOfFin h2W) :=
      Finset.orderEmbOfFin_unique h2W (fun j => Finset.orderEmbOfFin_mem _ _ _)
        (fun i j hij => (Wᶜ.orderEmbOfFin rfl).strictMono hij)
    exact congrFun hfun
  have hc_cast : ∀ j : Fin 2, (Uᶜ.orderEmbOfFin hcompl) ((finCongr h2W).symm j) =
      (Uᶜ.orderEmbOfFin h2U) j := by
    have hfun : (fun j : Fin 2 => (Uᶜ.orderEmbOfFin hcompl) ((finCongr h2W).symm j)) =
        ⇑(Uᶜ.orderEmbOfFin h2U) :=
      Finset.orderEmbOfFin_unique h2U (fun j => Finset.orderEmbOfFin_mem _ _ _)
        (fun i j hij => (Uᶜ.orderEmbOfFin hcompl).strictMono hij)
    exact congrFun hfun
  simp only [Matrix.reindex_apply, finsetComplMinor, Matrix.submatrix_apply,
    hr_cast, hc_cast, hr_eq.left, hr_eq.right, hc_eq.left, hc_eq.right]

private theorem det_finsetComplMinor_three_tail {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) :
    (finsetComplMinor M ({0} : Finset (Fin 4)) {0} rfl).det =
      M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
      M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1 := by
  have h3 : ({0} : Finset (Fin 4))ᶜ.card = 3 := by decide
  let f : Fin 3 → Fin 4 := ![1, 2, 3]
  have heq : f = ⇑(({0} : Finset (Fin 4))ᶜ.orderEmbOfFin h3) :=
    Finset.orderEmbOfFin_unique h3 (fun i => by fin_cases i <;> decide)
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide)
  have hcast : ∀ i : Fin 3, (({0} : Finset (Fin 4))ᶜ.orderEmbOfFin rfl) ((finCongr h3).symm i) =
      f i := by
    have hfun : (fun j : Fin 3 =>
        (({0} : Finset (Fin 4))ᶜ.orderEmbOfFin rfl) ((finCongr h3).symm j)) =
        ⇑(({0} : Finset (Fin 4))ᶜ.orderEmbOfFin h3) :=
      Finset.orderEmbOfFin_unique h3 (fun j => Finset.orderEmbOfFin_mem _ _ _)
        (fun i j hij => (({0} : Finset (Fin 4))ᶜ.orderEmbOfFin rfl).strictMono hij)
    exact fun i => (congrFun hfun i).trans (congrFun heq i).symm
  have hreidx : (finsetComplMinor M ({0} : Finset (Fin 4)) {0} rfl).det =
      ((finsetComplMinor M ({0} : Finset (Fin 4)) {0} rfl).reindex
        (finCongr h3) (finCongr h3)).det :=
    (Matrix.det_reindex_self (finCongr h3) _).symm
  rw [hreidx, Matrix.det_fin_three]
  simp only [Matrix.reindex_apply, finsetComplMinor, Matrix.submatrix_apply, hcast, f,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-! ### 1. Concrete evaluated non-zero Chaiken all-minors, cofactor, & transfer-minor witnesses -/

private theorem chaiken_all_minors_concrete_witnesses :
    -- 1a. Non-principal W != U over Z (with nonzero self-loops), evaluated to -8, plus explicit
    --     signed Chaiken forest with chaikenInversions = 1 and chaikenSign = -1
    (let wZ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => (i.val + 2 * j.val + 1 : ℤ)
     (finsetComplMinor wZ.laplacian {0, 2} {1, 3} (by decide)).det = -8 ∧
     (∑ f ∈ Finset.univ.filter (IsChaikenForest ({0, 2} : Finset (Fin 4)) {1, 3}),
       (chaikenSign {0, 2} {1, 3} f : ℤ) * forestArcWeight wZ {0, 2} f) = -8) ∧
    (IsChaikenForest ({0, 2} : Finset (Fin 4)) {1, 3} ![0, 2, 2, 0] ∧
      chaikenInversions ({1, 3} : Finset (Fin 4)) ![0, 2, 2, 0] = 1 ∧
      chaikenSign ({0, 2} : Finset (Fin 4)) {1, 3} ![0, 2, 2, 0] = -1) ∧
    -- 1b. Non-principal W != U over ZMod 2, evaluated to nonzero 1
    (let w2 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
       Matrix.of fun i j => if (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) then 1 else 0
     (finsetComplMinor w2.laplacian {0, 1} {0, 2} (by decide)).det = 1 ∧
     (∑ f ∈ Finset.univ.filter (IsChaikenForest ({0, 1} : Finset (Fin 4)) {0, 2}),
       (chaikenSign {0, 1} {0, 2} f : ZMod 2) * forestArcWeight w2 {0, 1} f) = 1) ∧
    -- 1c. Non-principal W != U over non-domain ZMod 4, evaluated to nonzero 2
    (let w4 : Matrix (Fin 3) (Fin 3) (ZMod 4) :=
       Matrix.of fun i j => (2 * i.val + j.val + 1 : ZMod 4)
     (finsetComplMinor w4.laplacian {0} {2} (by decide)).det = 2 ∧
     (∑ f ∈ Finset.univ.filter (IsChaikenForest ({0} : Finset (Fin 3)) {2}),
       (chaikenSign {0} {2} f : ZMod 4) * forestArcWeight w4 {0} f) = 2) ∧
    -- 1d. Symbolic MvPolynomial over Z
    (let wPoly : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) ℤ) :=
       Matrix.of fun i j => MvPolynomial.X (R := ℤ) (i, j)
     (finsetComplMinor wPoly.laplacian {0} {1} (by decide)).det =
       ∑ f ∈ Finset.univ.filter (IsChaikenForest ({0} : Finset (Fin 3)) {1}),
         (chaikenSign {0} {1} f : MvPolynomial (Fin 3 × Fin 3) ℤ) * forestArcWeight wPoly {0} f) ∧
    -- 1e. Principal multi-root minors over Z (= 240) and non-domain ZMod 4 (= 3)
    (let wZ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => (i.val + 2 * j.val + 1 : ℤ)
     (finsetComplMinor wZ.laplacian {0, 2} {0, 2} rfl).det = 240 ∧
     (∑ f ∈ Finset.univ.filter (IsRootedInForest ({0, 2} : Finset (Fin 4))),
       forestArcWeight wZ {0, 2} f) = 240) ∧
    (let w4p : Matrix (Fin 4) (Fin 4) (ZMod 4) :=
       Matrix.of ![![0, 0, 0, 0], ![3, 0, 0, 1], ![0, 0, 0, 0], ![3, 1, 2, 0]]
     (finsetComplMinor w4p.laplacian {0, 2} {0, 2} rfl).det = 3 ∧
     (∑ f ∈ Finset.univ.filter (IsRootedInForest ({0, 2} : Finset (Fin 4))),
       forestArcWeight w4p {0, 2} f) = 3) ∧
    -- 1f. Single cofactor (r = 1 != u = 2) over non-domain ZMod 4, evaluated to nonzero 3
    (let w4c : Matrix (Fin 3) (Fin 3) (ZMod 4) :=
       Matrix.of ![![0, 3, 1], ![0, 0, 0], ![1, 2, 0]]
     ((-1 : ZMod 4) ^ ((1 : Fin 3).val + (2 : Fin 3).val)) *
       (finsetComplMinor w4c.laplacian {1} {2} (by simp only [Finset.card_singleton])).det = 3 ∧
     (∑ f ∈ Finset.univ.filter (IsRootedInForest ({1} : Finset (Fin 3))),
       forestArcWeight w4c {1} f) = 3) ∧
    -- 1g. Two-root transfer minor over Z (= -8) and non-domain ZMod 4 (= 1)
    (let wZ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => (i.val + 2 * j.val + 1 : ℤ)
     ((-1 : ℤ) ^ ((0 : Fin 4).val + (2 : Fin 4).val + (1 : Fin 4).val + (3 : Fin 4).val)) *
       (finsetComplMinor wZ.laplacian {0, 2} {1, 3} (by decide)).det = -8 ∧
     (∑ f ∈ Finset.univ.filter (fun f : Fin 4 → Fin 4 =>
         IsRootedInForest {0, 2} f ∧ f^[4] 1 = 0 ∧ f^[4] 3 = 2),
       forestArcWeight wZ {0, 2} f) -
     (∑ f ∈ Finset.univ.filter (fun f : Fin 4 → Fin 4 =>
         IsRootedInForest {0, 2} f ∧ f^[4] 1 = 2 ∧ f^[4] 3 = 0),
       forestArcWeight wZ {0, 2} f) = -8) ∧
    (let w4t : Matrix (Fin 4) (Fin 4) (ZMod 4) :=
       Matrix.of ![![0, 0, 0, 0], ![3, 0, 1, 0], ![0, 0, 0, 0], ![2, 0, 1, 0]]
     ((-1 : ZMod 4) ^ ((0 : Fin 4).val + (2 : Fin 4).val + (1 : Fin 4).val + (3 : Fin 4).val)) *
       (finsetComplMinor w4t.laplacian {0, 2} {1, 3} (by decide)).det = 1 ∧
     (∑ f ∈ Finset.univ.filter (fun f : Fin 4 → Fin 4 =>
         IsRootedInForest {0, 2} f ∧ f^[4] 1 = 0 ∧ f^[4] 3 = 2),
       forestArcWeight w4t {0, 2} f) -
     (∑ f ∈ Finset.univ.filter (fun f : Fin 4 → Fin 4 =>
         IsRootedInForest {0, 2} f ∧ f^[4] 1 = 2 ∧ f^[4] 3 = 0),
       forestArcWeight w4t {0, 2} f) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    let wZ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => (i.val + 2 * j.val + 1 : ℤ)
    have hdet : (finsetComplMinor wZ.laplacian {0, 2} {1, 3} (by decide)).det = -8 := by
      rw [det_finsetComplMinor_two _ _ _ _ (by decide : (1 : Fin 4) < 3)
        (by decide : (0 : Fin 4) < 2) (by decide) (by decide)]
      simp only [Matrix.laplacian_apply, wZ, Matrix.of_apply, Fin.sum_univ_four]
      decide
    exact ⟨hdet, (chaiken_all_minors_matrix_tree wZ {0, 2} {1, 3} (by decide)).symm.trans hdet⟩
  · exact ⟨by decide, by decide, by decide⟩
  · dsimp only
    let w2 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
      Matrix.of fun i j => if (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) then 1 else 0
    have hdet : (finsetComplMinor w2.laplacian {0, 1} {0, 2} (by decide)).det = 1 := by
      rw [det_finsetComplMinor_two _ _ _ _ (by decide : (2 : Fin 4) < 3)
        (by decide : (1 : Fin 4) < 3) (by decide) (by decide)]
      simp only [Matrix.laplacian_apply, w2, Matrix.of_apply, Fin.sum_univ_four]
      decide
    exact ⟨hdet, (chaiken_all_minors_matrix_tree w2 {0, 1} {0, 2} (by decide)).symm.trans hdet⟩
  · dsimp only
    let w4 : Matrix (Fin 3) (Fin 3) (ZMod 4) :=
      Matrix.of fun i j => (2 * i.val + j.val + 1 : ZMod 4)
    have hdet : (finsetComplMinor w4.laplacian {0} {2} (by decide)).det = 2 := by
      rw [det_finsetComplMinor_two _ _ _ _ (by decide : (1 : Fin 3) < 2)
        (by decide : (0 : Fin 3) < 1) (by decide) (by decide)]
      simp only [Matrix.laplacian_apply, w4, Matrix.of_apply, Fin.sum_univ_three]
      decide
    exact ⟨hdet, (chaiken_all_minors_matrix_tree w4 {0} {2} (by decide)).symm.trans hdet⟩
  · exact chaiken_all_minors_matrix_tree _ _ _ _
  · dsimp only
    let wZ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => (i.val + 2 * j.val + 1 : ℤ)
    have hdet : (finsetComplMinor wZ.laplacian {0, 2} {0, 2} rfl).det = 240 := by
      rw [det_finsetComplMinor_two _ _ _ _ (by decide : (1 : Fin 4) < 3)
        (by decide : (1 : Fin 4) < 3) (by decide) (by decide)]
      simp only [Matrix.laplacian_apply, wZ, Matrix.of_apply, Fin.sum_univ_four]
      decide
    exact ⟨hdet, (chaiken_principal_minor_inForest wZ {0, 2}).symm.trans hdet⟩
  · dsimp only
    let w4p : Matrix (Fin 4) (Fin 4) (ZMod 4) :=
      Matrix.of ![![0, 0, 0, 0], ![3, 0, 0, 1], ![0, 0, 0, 0], ![3, 1, 2, 0]]
    have hdet : (finsetComplMinor w4p.laplacian {0, 2} {0, 2} rfl).det = 3 := by
      rw [det_finsetComplMinor_two _ _ _ _ (by decide : (1 : Fin 4) < 3)
        (by decide : (1 : Fin 4) < 3) (by decide) (by decide)]
      simp only [Matrix.laplacian_apply, w4p, Matrix.of_apply, Fin.sum_univ_four]
      decide
    exact ⟨hdet, (chaiken_principal_minor_inForest w4p {0, 2}).symm.trans hdet⟩
  · dsimp only
    let w4c : Matrix (Fin 3) (Fin 3) (ZMod 4) :=
      Matrix.of ![![0, 3, 1], ![0, 0, 0], ![1, 2, 0]]
    have hdet : ((-1 : ZMod 4) ^ ((1 : Fin 3).val + (2 : Fin 3).val)) *
        (finsetComplMinor w4c.laplacian {1} {2}
          (by simp only [Finset.card_singleton])).det = 3 := by
      rw [det_finsetComplMinor_two _ _ _ _ (by decide : (0 : Fin 3) < 2)
        (by decide : (0 : Fin 3) < 1) (by decide) (by decide)]
      simp only [Matrix.laplacian_apply, w4c, Matrix.of_apply, Fin.sum_univ_three]
      decide
    exact ⟨hdet, (chaiken_single_cofactor w4c 1 2).symm.trans hdet⟩
  · dsimp only
    let wZ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => (i.val + 2 * j.val + 1 : ℤ)
    have hdet : ((-1 : ℤ) ^
        ((0 : Fin 4).val + (2 : Fin 4).val + (1 : Fin 4).val + (3 : Fin 4).val)) *
        (finsetComplMinor wZ.laplacian {0, 2} {1, 3} (by decide)).det = -8 := by
      rw [det_finsetComplMinor_two _ _ _ _ (by decide : (1 : Fin 4) < 3)
        (by decide : (0 : Fin 4) < 2) (by decide) (by decide)]
      simp only [Matrix.laplacian_apply, wZ, Matrix.of_apply, Fin.sum_univ_four]
      decide
    exact ⟨hdet, (chaiken_two_root_transfer_minor wZ
      (by decide : (0 : Fin 4) < 2) (by decide : (1 : Fin 4) < 3)).symm.trans hdet⟩
  · dsimp only
    let w4t : Matrix (Fin 4) (Fin 4) (ZMod 4) :=
      Matrix.of ![![0, 0, 0, 0], ![3, 0, 1, 0], ![0, 0, 0, 0], ![2, 0, 1, 0]]
    have hdet : ((-1 : ZMod 4) ^
        ((0 : Fin 4).val + (2 : Fin 4).val + (1 : Fin 4).val + (3 : Fin 4).val)) *
        (finsetComplMinor w4t.laplacian {0, 2} {1, 3} (by decide)).det = 1 := by
      rw [det_finsetComplMinor_two _ _ _ _ (by decide : (1 : Fin 4) < 3)
        (by decide : (0 : Fin 4) < 2) (by decide) (by decide)]
      simp only [Matrix.laplacian_apply, w4t, Matrix.of_apply, Fin.sum_univ_four]
      decide
    exact ⟨hdet, (chaiken_two_root_transfer_minor w4t
      (by decide : (0 : Fin 4) < 2) (by decide : (1 : Fin 4) < 3)).symm.trans hdet⟩

/-! ### 2. Concrete evaluated non-zero undirected Kirchhoff–Chaiken witnesses -/

private def k22Fin4 : SimpleGraph (Fin 4) where
  Adj i j := (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact Nat.not_lt.mpr h2 h1⟩

private instance instDecidableRelK22Fin4Adj : DecidableRel k22Fin4.Adj :=
  fun i j => inferInstanceAs (Decidable ((i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)))

private theorem kirchhoff_chaiken_undirected_witnesses :
    -- 2a. Explicit spanning {0, 1}-rooted forest of K_{2, 2} (non-vacuity)
    (∃ E : Finset (Sym2 (Fin 4)),
      E ∈ k22Fin4.edgeFinset.powerset ∧
      IsSpanningRootedForest k22Fin4 {0, 1}
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4))))) ∧
    -- 2b. Unweighted Kirchhoff matrix-tree on K_3 (= 3) and K_4 (= 16) over Z
    (let _ : DecidablePred fun E : Finset (Sym2 (Fin 3)) =>
       IsSpanningRootedForest (⊤ : SimpleGraph (Fin 3)) {0}
         (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 3)))) := Classical.decPred _
     (finsetComplMinor
       (Matrix.of fun i j : Fin 3 =>
         if (⊤ : SimpleGraph (Fin 3)).Adj i j then (1 : ℤ) else 0).laplacian
       ({0} : Finset (Fin 3)) {0} rfl).det = 3 ∧
     (∑ E ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset.powerset.filter
         (fun E : Finset (Sym2 (Fin 3)) =>
           IsSpanningRootedForest (⊤ : SimpleGraph (Fin 3)) {0}
             (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 3))))),
       ∏ _e ∈ E, (1 : ℤ)) = 3) ∧
    (let _ : DecidablePred fun E : Finset (Sym2 (Fin 4)) =>
       IsSpanningRootedForest (⊤ : SimpleGraph (Fin 4)) {0}
         (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4)))) := Classical.decPred _
     (finsetComplMinor
       (Matrix.of fun i j : Fin 4 =>
         if (⊤ : SimpleGraph (Fin 4)).Adj i j then (1 : ℤ) else 0).laplacian
       ({0} : Finset (Fin 4)) {0} rfl).det = 16 ∧
     (∑ E ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset.powerset.filter
         (fun E : Finset (Sym2 (Fin 4)) =>
           IsSpanningRootedForest (⊤ : SimpleGraph (Fin 4)) {0}
             (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4))))),
       ∏ _e ∈ E, (1 : ℤ)) = 16) ∧
    -- 2c. Multi-root K_{2, 2} with W = {0, 1}: unweighted over Z (= 4) & distinct edge weights
    --     wt(s(i, j)) = i + j over Z (= 35) and non-domain ZMod 4 (= 3)
    (let _ : DecidablePred fun E : Finset (Sym2 (Fin 4)) =>
       IsSpanningRootedForest k22Fin4 {0, 1}
         (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4)))) := Classical.decPred _
     (finsetComplMinor
       (Matrix.of fun i j : Fin 4 => if k22Fin4.Adj i j then (1 : ℤ) else 0).laplacian
       ({0, 1} : Finset (Fin 4)) {0, 1} rfl).det = 4 ∧
     (∑ E ∈ k22Fin4.edgeFinset.powerset.filter (fun E : Finset (Sym2 (Fin 4)) =>
         IsSpanningRootedForest k22Fin4 {0, 1}
           (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4))))),
       ∏ _e ∈ E, (1 : ℤ)) = 4) ∧
    (let wtZ : Sym2 (Fin 4) → ℤ :=
       Sym2.lift ⟨fun i j => (i.val + j.val : ℤ), fun _ _ => add_comm _ _⟩
     let _ : DecidablePred fun E : Finset (Sym2 (Fin 4)) =>
       IsSpanningRootedForest k22Fin4 {0, 1}
         (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4)))) := Classical.decPred _
     (finsetComplMinor
       (Matrix.of fun i j : Fin 4 => if k22Fin4.Adj i j then wtZ s(i, j) else 0).laplacian
       ({0, 1} : Finset (Fin 4)) {0, 1} rfl).det = 35 ∧
     (∑ E ∈ k22Fin4.edgeFinset.powerset.filter (fun E : Finset (Sym2 (Fin 4)) =>
         IsSpanningRootedForest k22Fin4 {0, 1}
           (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4))))),
       ∏ e ∈ E, wtZ e) = 35) ∧
    (let wt4 : Sym2 (Fin 4) → ZMod 4 :=
       Sym2.lift ⟨fun i j => (i.val + j.val : ZMod 4), fun _ _ => add_comm _ _⟩
     let _ : DecidablePred fun E : Finset (Sym2 (Fin 4)) =>
       IsSpanningRootedForest k22Fin4 {0, 1}
         (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4)))) := Classical.decPred _
     (finsetComplMinor
       (Matrix.of fun i j : Fin 4 => if k22Fin4.Adj i j then wt4 s(i, j) else 0).laplacian
       ({0, 1} : Finset (Fin 4)) {0, 1} rfl).det = 3 ∧
     (∑ E ∈ k22Fin4.edgeFinset.powerset.filter (fun E : Finset (Sym2 (Fin 4)) =>
         IsSpanningRootedForest k22Fin4 {0, 1}
           (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4))))),
       ∏ e ∈ E, wt4 e) = 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨{s((2 : Fin 4), 0), s((3 : Fin 4), 1)}, by decide, ?_, ?_, ?_⟩
    · intro u v huv
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp huv.left) with he0 | he1
      · rcases Sym2.eq_iff.mp he0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp he1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          decide
    · intro u c hc
      have huniq_nbr : ∀ x y z : Fin 4,
          (SimpleGraph.fromEdgeSet
            (({s((2 : Fin 4), 0), s((3 : Fin 4), 1)} : Finset (Sym2 (Fin 4))) :
              Set (Sym2 (Fin 4)))).Adj x y →
          (SimpleGraph.fromEdgeSet
            (({s((2 : Fin 4), 0), s((3 : Fin 4), 1)} : Finset (Sym2 (Fin 4))) :
              Set (Sym2 (Fin 4)))).Adj x z → y = z := by
        intro x y z hxy hxz
        rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hxy hxz
        fin_cases x <;> fin_cases y <;> fin_cases z <;>
          first | rfl | exact absurd hxy.left (by decide) | exact absurd hxz.left (by decide)
      exact hc.snd_ne_penultimate
        (huniq_nbr u c.snd c.penultimate (c.adj_snd hc.not_nil)
          (c.adj_penultimate hc.not_nil).symm)
    · intro v
      set F := SimpleGraph.fromEdgeSet
        (({s((2 : Fin 4), 0), s((3 : Fin 4), 1)} : Finset (Sym2 (Fin 4))) :
          Set (Sym2 (Fin 4)))
      have hreach_parity : ∀ x y : Fin 4, F.Reachable x y → x.val % 2 = y.val % 2 := by
        intro x y ⟨p⟩
        induction p with
        | nil => rfl
        | @cons a b _ hab _ ih =>
          rw [← ih]
          rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hab
          fin_cases a <;> fin_cases b <;>
            first | rfl | exact absurd hab.left (by decide)
      fin_cases v
      · refine ⟨0, ⟨by decide, SimpleGraph.Reachable.refl 0⟩, fun r ⟨hr, h0r⟩ => ?_⟩
        have hp := hreach_parity 0 r h0r
        fin_cases r <;> first | rfl | exact absurd hr (by decide) | exact absurd hp (by decide)
      · refine ⟨1, ⟨by decide, SimpleGraph.Reachable.refl 1⟩, fun r ⟨hr, h1r⟩ => ?_⟩
        have hp := hreach_parity 1 r h1r
        fin_cases r <;> first | rfl | exact absurd hr (by decide) | exact absurd hp (by decide)
      · have hadj20 : F.Adj 2 0 := by
          rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
          exact ⟨by decide, by decide⟩
        refine ⟨0, ⟨by decide, hadj20.reachable⟩, fun r ⟨hr, h2r⟩ => ?_⟩
        have hp := hreach_parity 2 r h2r
        fin_cases r <;> first | rfl | exact absurd hr (by decide) | exact absurd hp (by decide)
      · have hadj31 : F.Adj 3 1 := by
          rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
          exact ⟨by decide, by decide⟩
        refine ⟨1, ⟨by decide, hadj31.reachable⟩, fun r ⟨hr, h3r⟩ => ?_⟩
        have hp := hreach_parity 3 r h3r
        fin_cases r <;> first | rfl | exact absurd hr (by decide) | exact absurd hp (by decide)
  · dsimp only
    let _ : DecidablePred fun E : Finset (Sym2 (Fin 3)) =>
      IsSpanningRootedForest (⊤ : SimpleGraph (Fin 3)) {0}
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 3)))) := Classical.decPred _
    have hdet : (finsetComplMinor
        (Matrix.of fun i j : Fin 3 =>
          if (⊤ : SimpleGraph (Fin 3)).Adj i j then (1 : ℤ) else 0).laplacian
        ({0} : Finset (Fin 3)) {0} rfl).det = 3 := by
      rw [det_finsetComplMinor_two _ _ _ _ (by decide : (1 : Fin 3) < 2)
        (by decide : (1 : Fin 3) < 2) (by decide) (by decide)]
      simp only [Matrix.laplacian_apply, Matrix.of_apply, Fin.sum_univ_three]
      decide
    exact ⟨hdet, (kirchhoff_chaiken_undirected_rootedForest (⊤ : SimpleGraph (Fin 3))
      (fun _ => (1 : ℤ)) {0}).symm.trans hdet⟩
  · dsimp only
    let _ : DecidablePred fun E : Finset (Sym2 (Fin 4)) =>
      IsSpanningRootedForest (⊤ : SimpleGraph (Fin 4)) {0}
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4)))) := Classical.decPred _
    have hdet : (finsetComplMinor
        (Matrix.of fun i j : Fin 4 =>
          if (⊤ : SimpleGraph (Fin 4)).Adj i j then (1 : ℤ) else 0).laplacian
        ({0} : Finset (Fin 4)) {0} rfl).det = 16 := by
      rw [det_finsetComplMinor_three_tail]
      simp only [Matrix.laplacian_apply, Matrix.of_apply, Fin.sum_univ_four]
      decide
    exact ⟨hdet, (kirchhoff_chaiken_undirected_rootedForest (⊤ : SimpleGraph (Fin 4))
      (fun _ => (1 : ℤ)) {0}).symm.trans hdet⟩
  · dsimp only
    let _ : DecidablePred fun E : Finset (Sym2 (Fin 4)) =>
      IsSpanningRootedForest k22Fin4 {0, 1}
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4)))) := Classical.decPred _
    have hdet : (finsetComplMinor
        (Matrix.of fun i j : Fin 4 => if k22Fin4.Adj i j then (1 : ℤ) else 0).laplacian
        ({0, 1} : Finset (Fin 4)) {0, 1} rfl).det = 4 := by
      rw [det_finsetComplMinor_two _ _ _ _ (by decide : (2 : Fin 4) < 3)
        (by decide : (2 : Fin 4) < 3) (by decide) (by decide)]
      simp only [Matrix.laplacian_apply, Matrix.of_apply, Fin.sum_univ_four]
      decide
    exact ⟨hdet, (kirchhoff_chaiken_undirected_rootedForest k22Fin4
      (fun _ => (1 : ℤ)) {0, 1}).symm.trans hdet⟩
  · dsimp only
    let wtZ : Sym2 (Fin 4) → ℤ :=
      Sym2.lift ⟨fun i j => (i.val + j.val : ℤ), fun _ _ => add_comm _ _⟩
    let _ : DecidablePred fun E : Finset (Sym2 (Fin 4)) =>
      IsSpanningRootedForest k22Fin4 {0, 1}
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4)))) := Classical.decPred _
    have hdet : (finsetComplMinor
        (Matrix.of fun i j : Fin 4 => if k22Fin4.Adj i j then wtZ s(i, j) else 0).laplacian
        ({0, 1} : Finset (Fin 4)) {0, 1} rfl).det = 35 := by
      rw [det_finsetComplMinor_two _ _ _ _ (by decide : (2 : Fin 4) < 3)
        (by decide : (2 : Fin 4) < 3) (by decide) (by decide)]
      simp only [Matrix.laplacian_apply, Matrix.of_apply, Fin.sum_univ_four, wtZ, Sym2.lift_mk]
      decide
    exact ⟨hdet, (kirchhoff_chaiken_undirected_rootedForest k22Fin4 wtZ {0, 1}).symm.trans hdet⟩
  · dsimp only
    let wt4 : Sym2 (Fin 4) → ZMod 4 :=
      Sym2.lift ⟨fun i j => (i.val + j.val : ZMod 4), fun _ _ => add_comm _ _⟩
    let _ : DecidablePred fun E : Finset (Sym2 (Fin 4)) =>
      IsSpanningRootedForest k22Fin4 {0, 1}
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4)))) := Classical.decPred _
    have hdet : (finsetComplMinor
        (Matrix.of fun i j : Fin 4 => if k22Fin4.Adj i j then wt4 s(i, j) else 0).laplacian
        ({0, 1} : Finset (Fin 4)) {0, 1} rfl).det = 3 := by
      rw [det_finsetComplMinor_two _ _ _ _ (by decide : (2 : Fin 4) < 3)
        (by decide : (2 : Fin 4) < 3) (by decide) (by decide)]
      simp only [Matrix.laplacian_apply, Matrix.of_apply, Fin.sum_univ_four, wt4, Sym2.lift_mk]
      decide
    exact ⟨hdet, (kirchhoff_chaiken_undirected_rootedForest k22Fin4 wt4 {0, 1}).symm.trans hdet⟩

/-! ### 3. Concrete Cayley rooted-forest, Scoins `K_{m,n}`, Prüfer, & degree-sequence witnesses -/

/-- Explicit labelled tree on `Fin 5` with edges `{0-2, 3-2, 2-1, 1-4}` (Prüfer code `![2, 2, 1]`,
vertex `2` has degree `3`). -/
private def concreteTree5 : SimpleGraph (Fin 5) where
  Adj u v :=
    s(u, v) ∈ ({s((0 : Fin 5), 2), s(3, 2), s(2, 1), s(1, 4)} : Finset (Sym2 (Fin 5)))
  symm := ⟨fun _ _ h => by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u => by fin_cases u <;> decide⟩

private instance instDecidableRelConcreteTree5Adj : DecidableRel concreteTree5.Adj :=
  fun u v => inferInstanceAs (Decidable
    (s(u, v) ∈ ({s((0 : Fin 5), 2), s(3, 2), s(2, 1), s(1, 4)} : Finset (Sym2 (Fin 5)))))

private theorem concreteTree5_eq_pruferDecode :
    concreteTree5 = pruferDecode 3 ![2, 2, 1] := by
  ext u v
  fin_cases u <;> fin_cases v <;> decide

private theorem concreteTree5_isTree : concreteTree5.IsTree :=
  concreteTree5_eq_pruferDecode.symm ▸ isTree_pruferDecode 3 ![2, 2, 1]

private theorem cayley_scoins_and_prufer_witnesses :
    -- Cayley rooted forests: interior (#W = 2 on Fin 5 -> 50) & boundaries (#W = 3, W = empty)
    (Finset.univ.filter (IsRootedInForest ({0, 1} : Finset (Fin 5)))).card = 50 ∧
    (Finset.univ.filter (IsRootedInForest (Finset.univ : Finset (Fin 3)))).card = 1 ∧
    (Finset.univ.filter (IsRootedInForest (∅ : Finset (Fin 3)))).card = 0 ∧
    (Finset.univ.filter (IsRootedInForest (∅ : Finset (Fin 0)))).card = 1 ∧
    -- Scoins rooted forests on Mathlib's completeBipartiteGraph (Fin m) (Fin n):
    -- interior K_{2, 3} (a=1,b=1 -> 8), boundary (a=2,b=0 -> 8), and m=0 boundary (K_{0, 2})
    Nat.card {F : SimpleGraph (Fin 2 ⊕ Fin 3) //
      IsSpanningRootedForest (completeBipartiteGraph (Fin 2) (Fin 3))
        ({Sum.inl 0, Sum.inr 0} : Finset (Fin 2 ⊕ Fin 3)) F} = 8 ∧
    Nat.card {F : SimpleGraph (Fin 2 ⊕ Fin 3) //
      IsSpanningRootedForest (completeBipartiteGraph (Fin 2) (Fin 3))
        ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 3)) F} = 8 ∧
    Nat.card {F : SimpleGraph (Fin 0 ⊕ Fin 2) //
      IsSpanningRootedForest (completeBipartiteGraph (Fin 0) (Fin 2))
        (Finset.univ : Finset (Fin 0 ⊕ Fin 2)) F} = 1 ∧
    -- Scoins spanning trees on completeBipartiteGraph: K_{3, 4} (= 432), K_{2, 3} (= 12),
    -- and K_{0, 1} (= 1)
    Nat.card {T : SimpleGraph (Fin 3 ⊕ Fin 4) //
      T ≤ completeBipartiteGraph (Fin 3) (Fin 4) ∧ T.IsTree} = 432 ∧
    Nat.card {T : SimpleGraph (Fin 2 ⊕ Fin 3) //
      T ≤ completeBipartiteGraph (Fin 2) (Fin 3) ∧ T.IsTree} = 12 ∧
    Nat.card {T : SimpleGraph (Fin 0 ⊕ Fin 1) //
      T ≤ completeBipartiteGraph (Fin 0) (Fin 1) ∧ T.IsTree} = 1 ∧
    -- Prufer bijection: explicit concrete tree roundtrip, forward pruferEquiv, & degree = 3
    (pruferDecode 3 ![2, 2, 1]).IsTree ∧
    (pruferDecode 3 ![2, 2, 1]).degree 2 =
      (Finset.univ.filter fun j : Fin 3 => (![2, 2, 1] : Fin 3 → Fin 5) j = 2).card + 1 ∧
    (pruferDecode 3 ![2, 2, 1]).degree 2 = 3 ∧
    pruferEncode 3 (pruferDecode 3 ![2, 2, 1]) = ![2, 2, 1] ∧
    pruferDecode 3 (pruferEncode 3 concreteTree5) = concreteTree5 ∧
    pruferEquiv 3 ⟨concreteTree5, concreteTree5_isTree⟩ = ![2, 2, 1] ∧
    ((pruferEquiv 3).symm ![2, 2, 1]).val = concreteTree5 ∧
    concreteTree5.degree 2 =
      (Finset.univ.filter fun j : Fin 3 =>
        pruferEquiv 3 ⟨concreteTree5, concreteTree5_isTree⟩ j = 2).card + 1 ∧
    concreteTree5.degree 2 = 3 ∧
    -- Cayley multinomial count & both directions of exists_tree_with_degreeSeq_iff
    Nat.card {T : SimpleGraph (Fin 5) //
      T.IsTree ∧
        ∀ v : Fin 5, Set.ncard (T.neighborSet v) = (![1, 2, 3, 1, 1] : Fin 5 → ℕ) v} = 3 ∧
    (∃ T : SimpleGraph (Fin 5),
      T.IsTree ∧ ∀ v : Fin 5, Set.ncard (T.neighborSet v) = (![1, 2, 3, 1, 1] : Fin 5 → ℕ) v) ∧
    ¬ (∃ T : SimpleGraph (Fin 5),
      T.IsTree ∧ ∀ v : Fin 5, Set.ncard (T.neighborSet v) = (![0, 2, 3, 2, 1] : Fin 5 → ℕ) v) ∧
    ¬ (∃ T : SimpleGraph (Fin 5),
      T.IsTree ∧ ∀ v : Fin 5, Set.ncard (T.neighborSet v) = (![1, 1, 1, 1, 1] : Fin 5 → ℕ) v) ∧
    -- Cayley vertex-weight polynomial: nonzero over non-domain ZMod 4 (= 3) and over Z (= 100)
    (∑ c : Fin 3 → Fin 5,
      ∏ v : Fin 5, (![1, 1, 1, 0, 0] : Fin 5 → ZMod 4) v ^ ((pruferDecode 3 c).degree v - 1)) = 3 ∧
    (∑ c : Fin 2 → Fin 4,
      ∏ v : Fin 4, (![1, 2, 3, 4] : Fin 4 → ℤ) v ^ ((pruferDecode 2 c).degree v - 1)) = 100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    isTree_pruferDecode 3 ![2, 2, 1],
    degree_pruferDecode 3 ![2, 2, 1] 2,
    ?_,
    pruferEncode_pruferDecode 3 ![2, 2, 1],
    pruferDecode_pruferEncode concreteTree5 concreteTree5_isTree,
    ?_, ?_,
    degree_eq_count_pruferEquiv_add_one ⟨concreteTree5, concreteTree5_isTree⟩ 2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_rootedInForests_complete ({0, 1} : Finset (Fin 5))]
    decide
  · have h := card_rootedInForests_complete (Finset.univ : Finset (Fin 3))
    simpa only [show (Finset.univ : Finset (Fin 3)).card = 3 by decide, ↓reduceIte] using h
  · rw [card_rootedInForests_complete (∅ : Finset (Fin 3))]
    decide
  · rw [card_rootedInForests_complete (∅ : Finset (Fin 0))]
    decide
  · have h := scoins_card_rootedForests_completeBipartite (m := 2) (n := 3)
      ({Sum.inl 0, Sum.inr 0} : Finset (Fin 2 ⊕ Fin 3))
    dsimp only at h
    have ha : (({Sum.inl 0, Sum.inr 0} : Finset (Fin 2 ⊕ Fin 3)).filter fun v => v.isLeft).card =
        1 := by decide
    have hb : (({Sum.inl 0, Sum.inr 0} : Finset (Fin 2 ⊕ Fin 3)).filter fun v => v.isRight).card =
        1 := by decide
    rw [ha, hb] at h
    exact h
  · have h := scoins_card_rootedForests_completeBipartite (m := 2) (n := 3)
      ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 3))
    dsimp only at h
    have ha : (({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 3)).filter fun v => v.isLeft).card =
        2 := by decide
    have hb : (({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 3)).filter fun v => v.isRight).card =
        0 := by decide
    rw [ha, hb] at h
    exact h
  · have h := scoins_card_rootedForests_completeBipartite (m := 0) (n := 2)
      (Finset.univ : Finset (Fin 0 ⊕ Fin 2))
    dsimp only at h
    have ha : ((Finset.univ : Finset (Fin 0 ⊕ Fin 2)).filter fun v => v.isLeft).card = 0 := by
      decide
    have hb : ((Finset.univ : Finset (Fin 0 ⊕ Fin 2)).filter fun v => v.isRight).card = 2 := by
      decide
    rw [ha, hb] at h
    exact h
  · exact scoins_card_spanningTrees_completeBipartite 3 4 (by decide)
  · exact scoins_card_spanningTrees_completeBipartite 2 3 (by decide)
  · exact scoins_card_spanningTrees_completeBipartite 0 1 (by decide)
  · rw [degree_pruferDecode 3 ![2, 2, 1] 2]
    decide
  · rw [pruferEquiv_apply ⟨concreteTree5, concreteTree5_isTree⟩]
    decide
  · exact (pruferEquiv_symm_apply 3 ![2, 2, 1]).trans concreteTree5_eq_pruferDecode.symm
  · rw [degree_eq_count_pruferEquiv_add_one ⟨concreteTree5, concreteTree5_isTree⟩ 2,
      pruferEquiv_apply ⟨concreteTree5, concreteTree5_isTree⟩]
    decide
  · rw [cayley_card_trees_with_degreeSeq (![1, 2, 3, 1, 1] : Fin 5 → ℕ) (by decide) (by decide)]
    decide
  · exact (exists_tree_with_degreeSeq_iff (![1, 2, 3, 1, 1] : Fin 5 → ℕ)).mpr
      ⟨by decide, by decide⟩
  · intro hex
    have h := ((exists_tree_with_degreeSeq_iff (![0, 2, 3, 2, 1] : Fin 5 → ℕ)).mp hex).left 0
    exact absurd h (by decide)
  · intro hex
    have h := ((exists_tree_with_degreeSeq_iff (![1, 1, 1, 1, 1] : Fin 5 → ℕ)).mp hex).right
    exact absurd h (by decide)
  · rw [cayley_sum_prod_vertexWeight_trees]
    decide
  · rw [cayley_sum_prod_vertexWeight_trees]
    decide

/-! ### 4. Standard-axiom verification on all 18 public theorems and `pruferEquiv` -/

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.chaiken_all_minors_matrix_tree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chaiken_all_minors_matrix_tree

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.chaiken_principal_minor_inForest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chaiken_principal_minor_inForest

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.chaiken_single_cofactor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chaiken_single_cofactor

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.chaiken_two_root_transfer_minor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chaiken_two_root_transfer_minor

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.kirchhoff_chaiken_undirected_rootedForest' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kirchhoff_chaiken_undirected_rootedForest

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.card_rootedInForests_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_rootedInForests_complete

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.scoins_card_rootedForests_completeBipartite' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scoins_card_rootedForests_completeBipartite

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.scoins_card_spanningTrees_completeBipartite' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scoins_card_spanningTrees_completeBipartite

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.isTree_pruferDecode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isTree_pruferDecode

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.degree_pruferDecode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms degree_pruferDecode

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.pruferEncode_pruferDecode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pruferEncode_pruferDecode

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.pruferDecode_pruferEncode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pruferDecode_pruferEncode

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.pruferEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pruferEquiv

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.pruferEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pruferEquiv_apply

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.pruferEquiv_symm_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pruferEquiv_symm_apply

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.degree_eq_count_pruferEquiv_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms degree_eq_count_pruferEquiv_add_one

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.cayley_card_trees_with_degreeSeq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cayley_card_trees_with_degreeSeq

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.exists_tree_with_degreeSeq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_tree_with_degreeSeq_iff

/--
info: 'Cslib.Combinatorics.ChaikenAndPrufer.cayley_sum_prod_vertexWeight_trees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cayley_sum_prod_vertexWeight_trees

end CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer
