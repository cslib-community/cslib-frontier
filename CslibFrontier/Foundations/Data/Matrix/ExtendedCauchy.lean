/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
import CslibFrontier.Foundations.Data.Matrix.CauchyRecognition
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination

/-!
# Extended Cauchy matrices

An extended Cauchy matrix is a scaled Cauchy matrix whose column nodes are distinct points of the
projective line, so that at most one column has its node at infinity. The entries in that column
are `t / s i`. A change of nodes moves infinity to any chosen column. In particular an ordinary
Cauchy matrix is an extended Cauchy matrix with infinity in the last column.

For at least two rows and two columns, a matrix with nonzero entries is extended Cauchy exactly
when the matrix of inverses has nonzero minors of order two and zero minors of order three.
It follows that a totally regular matrix with at least four columns is extended Cauchy when this
holds after the removal of either of two columns.

## Main definitions

* `Cslib.ForMathlib.Matrix.IsExtendedCauchy`: extended Cauchy matrices.

## Main results

* `Cslib.ForMathlib.Matrix.isExtendedCauchy_option_iff`: infinity can be moved to any column.
* `Cslib.ForMathlib.Matrix.isExtendedCauchy_iff_minors`: the criterion by minors of inverses.
* `Cslib.ForMathlib.Matrix.IsExtendedCauchy.of_two_deletions`: the criterion by two deletions.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §11.2 and Problems 11.8 and 11.13][Roth2006]
-/

open Matrix Finset

public section

namespace Cslib.ForMathlib.Matrix

variable {F m n n' : Type*} [Field F]

/-- A matrix is *extended Cauchy* if its entries are `t j / (s i * (y j - x i))` for distinct row
nodes `x i`, distinct column nodes `y j` on the projective line that avoid the row nodes, and
nonzero scales. For `y j = ∞` the entry is `t j / s i`, [Roth2006], §11.2, p. 336. In the source
infinity is the node of the last column. By `isExtendedCauchy_option_iff` this is no restriction. -/
def IsExtendedCauchy (A : Matrix m n F) : Prop :=
  ∃ (x : m → F) (y : n → Option F) (s : m → F) (t : n → F),
    x.Injective ∧ y.Injective ∧ (∀ i j, y j ≠ some (x i)) ∧ (∀ i, s i ≠ 0) ∧ (∀ j, t j ≠ 0) ∧
      ∀ i j, A i j = (y j).elim (t j / s i) fun b => t j / (s i * (b - x i))

/-- Columns on distinct positions of an extended Cauchy matrix form an extended Cauchy matrix. -/
theorem IsExtendedCauchy.submatrix {A : Matrix m n F} (h : IsExtendedCauchy A) {g : n' → n}
    (hg : g.Injective) : IsExtendedCauchy (A.submatrix id g) := by
  obtain ⟨x, y, s, t, hx, hy, hxy, hs, ht, hA⟩ := h
  exact ⟨x, y ∘ g, s, t ∘ g, hx, hy.comp hg, fun i j => hxy i _, hs, fun j => ht _,
    fun i j => hA i _⟩

/-- A matrix with nonzero entries and at most one column is extended Cauchy if the field has enough
elements for the row nodes. The node of the column is infinity. -/
theorem IsExtendedCauchy.of_subsingleton [Subsingleton n] (x : m ↪ F) {A : Matrix m n F}
    (hA : ∀ i j, A i j ≠ 0) : IsExtendedCauchy A := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j₀⟩⟩
  · exact ⟨x, fun _ => none, 1, 1, x.injective, Function.injective_of_subsingleton _, by simp,
      by simp, by simp, fun _ j => hn.elim j⟩
  · exact ⟨x, fun _ => none, fun i => (A i j₀)⁻¹, 1, x.injective,
      Function.injective_of_subsingleton _, by simp, fun i => inv_ne_zero (hA i j₀), by simp,
      fun i j => by simp [Subsingleton.elim j j₀]⟩

/-- The node of any chosen column of an extended Cauchy matrix can be moved to infinity. This
includes [Roth2006], Problem 11.8, p. 356: every Cauchy matrix is an extended Cauchy matrix with
infinity in the last column. -/
theorem isExtendedCauchy_option_iff {A : Matrix m (Option n) F} :
    IsExtendedCauchy A ↔
      ∃ (x : m → F) (y : n → F) (s : m → F) (t : n → F) (tInfinity : F),
        x.Injective ∧ y.Injective ∧ (∀ i j, x i ≠ y j) ∧ (∀ i, s i ≠ 0) ∧ (∀ j, t j ≠ 0) ∧
          tInfinity ≠ 0 ∧
            A = Matrix.of fun i j => j.elim (tInfinity / s i) (scaledCauchy x y s t i) := by
  constructor
  · rintro ⟨x, y, s, t, hx, hy, hxy, hs, ht, hA⟩
    cases h0 : y none with
    | none =>
      have hsome (j : n) : ∃ b, y (some j) = some b :=
        Option.ne_none_iff_exists'.mp fun h => Option.some_ne_none j (hy (h.trans h0.symm))
      choose b hb using hsome
      refine ⟨x, b, s, t ∘ some, t none, hx, fun i j h => Option.some_injective _
        (hy (by rw [hb, hb, h])), fun i j h => hxy i (some j) (by rw [hb, h]), hs,
        fun j => ht _, ht none, ?_⟩
      ext i j
      cases j with
      | none => rw [hA, h0]; rfl
      | some j => rw [hA, hb]; simp
    | some c =>
      have hc (i : m) : x i - c ≠ 0 := sub_ne_zero.mpr fun h => hxy i none (by rw [h0, h])
      have hyc (j : n) : y (some j) ≠ some c :=
        fun h => Option.some_ne_none j (hy (h.trans h0.symm))
      let b (j : n) : F := (y (some j)).elim 0 fun z => (z - c)⁻¹
      let u (j : n) : F := (y (some j)).elim (-t (some j)) fun z => -t (some j) / (z - c)
      refine ⟨fun i => (x i - c)⁻¹, b, fun i => s i * (x i - c), u, -t none,
        fun i j h => hx (sub_left_injective (inv_injective h)), ?_, ?_,
        fun i => mul_ne_zero (hs i) (hc i), ?_, neg_ne_zero.mpr (ht none), ?_⟩
      · intro i j h
        have hi := hyc i
        have hj := hyc j
        refine Option.some_injective _ (hy ?_)
        dsimp only [b] at h
        cases h1 : y (some i) with
        | none =>
          cases h2 : y (some j) with
          | none => rfl
          | some z =>
            rw [h1, h2] at h
            exact (inv_ne_zero (sub_ne_zero.mpr fun h' => hj (by rw [h2, h'])) h.symm).elim
        | some w =>
          cases h2 : y (some j) with
          | none =>
            rw [h1, h2] at h
            exact (inv_ne_zero (sub_ne_zero.mpr fun h' => hi (by rw [h1, h'])) h).elim
          | some z =>
            rw [h1, h2] at h
            exact congrArg some (sub_left_injective (inv_injective h))
      · intro i j h
        dsimp only [b] at h
        cases h1 : y (some j) with
        | none => rw [h1] at h; exact inv_ne_zero (hc i) h
        | some z =>
          rw [h1] at h
          exact hxy i (some j) (by rw [h1, sub_left_injective (inv_injective h)])
      · intro j
        have hj := hyc j
        dsimp only [u]
        cases h1 : y (some j) with
        | none => exact neg_ne_zero.mpr (ht _)
        | some z =>
          have hz : z - c ≠ 0 := sub_ne_zero.mpr fun h' => hj (by rw [h1, h'])
          exact div_ne_zero (neg_ne_zero.mpr (ht _)) hz
      · ext i j
        have hi := hc i
        have hsi := hs i
        cases j with
        | none =>
          have hi' : c - x i ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hi
          rw [hA, h0]
          simp only [Option.elim_some, Option.elim_none, Matrix.of_apply]
          field_simp
          ring
        | some j =>
          have hj := hyc j
          rw [hA]
          simp only [Option.elim_some, Matrix.of_apply, scaledCauchy_apply, b, u]
          cases h1 : y (some j) with
          | none =>
            simp only [Option.elim_none, zero_sub]
            field_simp
          | some z =>
            have hz : z - c ≠ 0 := sub_ne_zero.mpr fun h' => hj (by rw [h1, h'])
            have hzx : z - x i ≠ 0 := sub_ne_zero.mpr fun h' => hxy i (some j) (by rw [h1, h'])
            have hd : (z - c)⁻¹ - (x i - c)⁻¹ = -(z - x i) / ((z - c) * (x i - c)) := by
              field_simp
              ring
            simp only [Option.elim_some]
            rw [hd]
            field_simp
  · rintro ⟨x, y, s, t, tInfinity, hx, hy, hxy, hs, ht, hInfinity, rfl⟩
    refine ⟨x, Option.map y, s, fun j => j.elim tInfinity t, hx, Option.map_injective hy, ?_, hs,
      Option.rec hInfinity ht, ?_⟩
    · rintro i (_ | j) h
      · cases h
      · exact hxy i j (Option.some_injective _ h).symm
    · rintro i (_ | j) <;> simp

/-- Relabelling the columns preserves the extended Cauchy property. -/
theorem isExtendedCauchy_submatrix_equiv {A : Matrix m n F} (e : n' ≃ n) :
    IsExtendedCauchy (A.submatrix id e) ↔ IsExtendedCauchy A :=
  ⟨fun h => by simpa using h.submatrix e.symm.injective, fun h => h.submatrix e.injective⟩

/-- The order-two minors of the inverses of an extended Cauchy matrix are nonzero, and the
order-three minors are zero. -/
theorem IsExtendedCauchy.minors {A : Matrix m n F} (h : IsExtendedCauchy A) :
    (∀ (e : Fin 2 ↪ m) (f : Fin 2 ↪ n), ((A.map (·⁻¹)).submatrix e f).det ≠ 0) ∧
      ∀ (e : Fin 3 ↪ m) (f : Fin 3 ↪ n), ((A.map (·⁻¹)).submatrix e f).det = 0 := by
  classical
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j⟩⟩
  · exact ⟨fun _ f => hn.elim (f 0), fun _ f => hn.elim (f 0)⟩
  obtain ⟨x, y, s, t, tInfinity, hx, hy, -, hs, ht, hInfinity, hA⟩ :=
    isExtendedCauchy_option_iff.mp
      ((isExtendedCauchy_submatrix_equiv (Equiv.optionSubtypeNe j)).mpr h)
  have hB := reciprocal_extendedCauchy_minors hx hy hs ht hInfinity
  have hf {l : ℕ} (e : Fin l ↪ m) (f : Fin l ↪ n) : (A.map (·⁻¹)).submatrix e f =
      (Matrix.of fun i j => (j.elim (tInfinity / s i) (scaledCauchy x y s t i))⁻¹).submatrix e
        (f.trans (Equiv.optionSubtypeNe j).symm.toEmbedding) := by
    ext a b
    have := congrFun (congrFun hA (e a)) ((Equiv.optionSubtypeNe j).symm (f b))
    rw [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
    exact congrArg (·⁻¹) this
  exact ⟨fun e f => hf e f ▸ hB.1 _ _, fun e f => hf e f ▸ hB.2 _ _⟩

/-- **Recognition of extended Cauchy matrices**, [Roth2006], Proposition 11.5, p. 336. A matrix
with nonzero entries is extended Cauchy iff every order-two minor of the matrix of inverses is
nonzero and every order-three minor is zero. Both dimensions must be at least two. For a single
row the minor conditions are empty, but a long row needs more nodes than the field has. -/
theorem isExtendedCauchy_iff_minors {k r : ℕ} {A : Matrix (Fin k) (Fin r) F} (hk : 2 ≤ k)
    (hr : 2 ≤ r) (hA : ∀ i j, A i j ≠ 0) :
    IsExtendedCauchy A ↔
      (∀ (e : Fin 2 ↪ Fin k) (f : Fin 2 ↪ Fin r), ((A.map (·⁻¹)).submatrix e f).det ≠ 0) ∧
        ∀ (e : Fin 3 ↪ Fin k) (f : Fin 3 ↪ Fin r), ((A.map (·⁻¹)).submatrix e f).det = 0 := by
  refine ⟨IsExtendedCauchy.minors, fun h => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact (isExtendedCauchy_submatrix_equiv (Equiv.optionSubtypeNe 0)).mp
    (isExtendedCauchy_option_iff.mpr (exists_extendedCauchy_of_reciprocal_minors A hA h.1 h.2))

/-- Every square submatrix of an extended Cauchy matrix is nonsingular, [Roth2006], §11.2,
p. 337. -/
theorem IsExtendedCauchy.isTotallyRegular {A : Matrix m n F} (h : IsExtendedCauchy A) :
    A.IsTotallyRegular := by
  classical
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j⟩⟩
  · intro l f g _ _
    cases l with
    | zero => simp
    | succ l => exact hn.elim (g 0)
  obtain ⟨x, y, s, t, tInfinity, hx, hy, hxy, hs, ht, hInfinity, hA⟩ :=
    isExtendedCauchy_option_iff.mp
      ((isExtendedCauchy_submatrix_equiv (Equiv.optionSubtypeNe j)).mpr h)
  have hB : (A.submatrix id (Equiv.optionSubtypeNe j)).IsTotallyRegular := by
    rw [hA]
    have hC := (isTotallyRegular_cauchyWithInfinityRow hy hx (fun j i => (hxy i j).symm)).transpose
    convert IsTotallyRegular.row_column_scale hC (a := fun i => (s i)⁻¹)
      (b := fun j => j.elim tInfinity t)
      (fun i => inv_ne_zero (hs i)) (Option.rec hInfinity ht) using 1
    ext i (_ | j)
    · simp [div_eq_mul_inv, mul_comm]
    · simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  simpa using hB.submatrix Function.injective_id (Equiv.optionSubtypeNe j).symm.injective

private theorem det_map_inv_submatrix_ne_zero {A : Matrix m n F} (hA : A.IsTotallyRegular)
    (e : Fin 2 ↪ m) (f : Fin 2 ↪ n) : ((A.map (·⁻¹)).submatrix e f).det ≠ 0 := by
  have h := hA 2 e f e.injective f.injective
  have h00 := hA.apply_ne_zero (e 0) (f 0)
  have h01 := hA.apply_ne_zero (e 0) (f 1)
  have h10 := hA.apply_ne_zero (e 1) (f 0)
  have h11 := hA.apply_ne_zero (e 1) (f 1)
  rw [Matrix.det_fin_two] at h ⊢
  simp only [Matrix.submatrix_apply, Matrix.map_apply] at h ⊢
  intro h0
  apply h
  field_simp at h0
  linear_combination -h0

/-- A totally regular matrix with at least two rows and columns is extended Cauchy as soon as the
order-three minors of the matrix of inverses are zero. -/
theorem IsExtendedCauchy.of_isTotallyRegular {k r : ℕ} {A : Matrix (Fin k) (Fin r) F}
    (hA : A.IsTotallyRegular) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (h : ∀ (e : Fin 3 ↪ Fin k) (f : Fin 3 ↪ Fin r), ((A.map (·⁻¹)).submatrix e f).det = 0) :
    IsExtendedCauchy A :=
  (isExtendedCauchy_iff_minors hk hr hA.apply_ne_zero).mpr
    ⟨det_map_inv_submatrix_ne_zero hA, h⟩

/-- **Two deletions**, [Roth2006], Problem 11.13, p. 359. Let `A` be totally regular with at least
two rows and four columns. If `A` is extended Cauchy after the removal of column `i`, and also
after the removal of a different column `j`, then it is extended Cauchy. The source does not
exclude a single row. That case fails for a row with one more column than the field allows. -/
theorem IsExtendedCauchy.of_two_deletions {k r : ℕ} {A : Matrix (Fin k) (Fin r) F}
    (hA : A.IsTotallyRegular) (hk : 2 ≤ k) (hr : 3 < r) {i j : Fin r} (hij : i ≠ j)
    (hi : IsExtendedCauchy (A.submatrix id ((↑) : {l // l ≠ i} → Fin r)))
    (hj : IsExtendedCauchy (A.submatrix id ((↑) : {l // l ≠ j} → Fin r))) :
    IsExtendedCauchy A := by
  classical
  let B := A.map (·⁻¹)
  have hB2 (e : Fin 2 ↪ Fin k) (f : Fin 2 ↪ Fin r) : (B.submatrix e f).det ≠ 0 :=
    det_map_inv_submatrix_ne_zero hA e f
  have hdel {l : Fin r} (h : IsExtendedCauchy (A.submatrix id ((↑) : {c // c ≠ l} → Fin r)))
      (e : Fin 3 ↪ Fin k) (f : Fin 3 ↪ Fin r) (hf : ∀ a, f a ≠ l) : (B.submatrix e f).det = 0 :=
    h.minors.2 e ⟨fun a => ⟨f a, hf a⟩, fun a b hab => f.injective (congrArg Subtype.val hab)⟩
  refine .of_isTotallyRegular hA hk (by omega) fun e f => ?_
  -- Two further columns span the remaining ones on the rows `e`.
  obtain ⟨p, hpi, hpj⟩ : ∃ p, p ≠ i ∧ p ≠ j := by
    have : ({i, j} : Finset (Fin r)).card < Fintype.card (Fin r) :=
      (card_le_two).trans_lt (by simpa using by omega)
    obtain ⟨p, hp⟩ := exists_mem_notMem_of_card_lt_card (this.trans_eq card_univ.symm)
    exact ⟨p, by simpa using hp.2⟩
  obtain ⟨q, hqi, hqj, hqp⟩ : ∃ q, q ≠ i ∧ q ≠ j ∧ q ≠ p := by
    have : ({i, j, p} : Finset (Fin r)).card < Fintype.card (Fin r) :=
      (card_le_three).trans_lt (by simpa using hr)
    obtain ⟨p, hp⟩ := exists_mem_notMem_of_card_lt_card (this.trans_eq card_univ.symm)
    exact ⟨p, by simpa using hp.2⟩
  let w (c : Fin r) (a : Fin 3) : F := B (e a) c
  have hind : LinearIndependent F ![w p, w q] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h := hB2 ((Fin.castSuccEmb).trans e) ⟨![p, q], by
      intro c d hcd; fin_cases c <;> fin_cases d <;> simp_all [Ne.symm hqp]⟩
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w] at h0 h1
    have hv : (B.submatrix ((Fin.castSuccEmb).trans e) ![p, q]) *ᵥ ![a, b] = 0 := by
      ext c
      fin_cases c
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using h0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using h1
    have := Matrix.eq_zero_of_mulVec_eq_zero h hv
    exact ⟨congrFun this 0, congrFun this 1⟩
  have hspan (c : Fin r) : w c ∈ Submodule.span F (Set.range ![w p, w q]) := by
    by_cases hcp : c = p
    · exact Submodule.subset_span ⟨0, by simp [hcp]⟩
    by_cases hcq : c = q
    · exact Submodule.subset_span ⟨1, by simp [hcq]⟩
    by_contra hc
    have h3 := linearIndependent_finCons.mpr ⟨hind, hc⟩
    have hdet : (B.submatrix e ![c, p, q]).det = 0 := by
      have hinj : Function.Injective ![c, p, q] := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hqp, Ne.symm hcp, Ne.symm hcq]
      by_cases hci : c = i
      · refine hdel hj e ⟨_, hinj⟩ fun a => ?_
        fin_cases a
        exacts [hci ▸ hij, hpj, hqj]
      · refine hdel hi e ⟨_, hinj⟩ fun a => ?_
        fin_cases a
        exacts [hci, hpi, hqi]
    have hcols : LinearIndependent F (B.submatrix e ![c, p, q]).col := by
      convert h3 using 1
      ext a b
      fin_cases a <;> rfl
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp hcols)).ne_zero hdet
  by_contra hne
  have hli := Matrix.linearIndependent_cols_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  have hle := (linearIndependent_span (hs := hli)).fintype_card_le_finrank
  have hsub : Submodule.span F (Set.range (B.submatrix e f).col) ≤
      Submodule.span F (Set.range ![w p, w q]) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact hspan (f a)
  have := hle.trans (Submodule.finrank_mono hsub)
  have h2 := finrank_range_le_card (R := F) ![w p, w q]
  simp only [Set.finrank, Fintype.card_fin] at this h2
  omega

end Cslib.ForMathlib.Matrix
