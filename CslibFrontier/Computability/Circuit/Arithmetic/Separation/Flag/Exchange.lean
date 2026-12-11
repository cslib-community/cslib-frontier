/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Flag.Len
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.SumRing

/-!
# Quadrangles, transversal matrices, and rank-one exchange over `F₂`

Linear algebra over `F₂` for the steps "Flat or contracting" and "Rank one" of Theorem `thm:alt`:
quadrangle defects and frames (`Flag.defect`, `Flag.X`, `Flag.MD`, `Flag.BB`), transversal families
of matrices characterized as `p · dg(S_k) · q` (`Flag.transversal_iff`), and rank-one matrices
`u xᵀ` with connectivity of vectors outside a subspace of codimension at least `2` (`Flag.connect`).

## Main definitions

* `Flag.Mt`, `Flag.nn`, `Flag.defect`, `Flag.X`, `Flag.MD`, `Flag.BB`: quadrangle defects and
  frames.
* `Flag.colSpace`, `Flag.rowSpace`, `Flag.Transversal`: transversal matrices over `F₂`.
* `Flag.Indep2`: independence of two vectors modulo a subspace.

## Main results

* `Flag.sum_defect`, `Flag.sum_all_defect`, `Flag.X_union`, `Flag.exists_X`.
* `Flag.transversal_iff`: transversal matrices are simultaneously diagonalizable by `(p, q)`.
* `Flag.transversal_vec_iff`, `Flag.connect`: rank-one transversality and subspace-complement
  connectivity.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  modules `Nc.Flag.Para`, `Nc.Flag.Transversal`, and `Nc.Flag.Exchange`
-/

/-! ## Quadrangles and frames -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

variable {m : ℕ}

/-- Square matrices over F₂. -/
abbrev Mt (m : ℕ) := Matrix (Fin m) (Fin m) F2

variable {w : Mt m → Mt m → ℝ}

theorem madd_self (M : Mt m) : M + M = 0 := by
  ext
  exact CharTwo.add_self_eq_zero _

/-- The squared sides minus the squared diagonals of the quadrangle a, a+M, a+M+N, a+N. -/
@[expose] def defect (w : Mt m → Mt m → ℝ) (a M N : Mt m) : ℝ :=
  w a (a + M) ^ 2 + w (a + M) (a + M + N) ^ 2 + w (a + M + N) (a + N) ^ 2 + w a (a + N) ^ 2 -
    (w a (a + M + N) ^ 2 + w (a + M) (a + N) ^ 2)

/-- The squared distance n_a(M) from `a` to `a + M`. -/
@[expose] def nn (w : Mt m → Mt m → ℝ) (a M : Mt m) : ℝ := w a (a + M) ^ 2

theorem sum_defect (hw : ∀ a b, w a b = w b a) (M N : Mt m) :
    ∑ a, defect w a M N = 2 * (∑ a, nn w a M + ∑ a, nn w a N - ∑ a, nn w a (M + N)) := by
  have h1 : ∑ a, w (a + M) (a + M + N) ^ 2 = ∑ a, nn w a N :=
    Equiv.sum_comp (Equiv.addRight M) (fun a => nn w a N)
  have h2 : ∑ a, w (a + M + N) (a + N) ^ 2 = ∑ a, nn w a M := by
    rw [← Equiv.sum_comp (Equiv.addRight N) (fun a => nn w a M)]
    refine sum_congr rfl fun a _ => ?_
    change w (a + M + N) (a + N) ^ 2 = w (a + N) (a + N + M) ^ 2
    rw [hw, add_right_comm]
  have h3 : ∑ a, w (a + M) (a + N) ^ 2 = ∑ a, nn w a (M + N) := by
    rw [← Equiv.sum_comp (Equiv.addRight M) (fun a => nn w a (M + N))]
    refine sum_congr rfl fun a _ => ?_
    change w (a + M) (a + N) ^ 2 = w (a + M) (a + M + (M + N)) ^ 2
    rw [add_assoc, ← add_assoc M M N, madd_self, zero_add]
  have h4 : ∑ a, w a (a + M + N) ^ 2 = ∑ a, nn w a (M + N) :=
    sum_congr rfl fun a _ => by rw [nn, add_assoc]
  unfold defect
  simp only [sum_sub_distrib, sum_add_distrib, h1, h2, h3, h4]
  change ∑ a, nn w a M + _ + _ + ∑ a, nn w a N - _ = _
  ring

/-- The matrix of a set of indices in a frame. -/
@[expose] def X (p q : GLM (Fin m)) (S : Finset (Fin m)) : Mt m := (p : Mt m) * dg S * (q : Mt m)

theorem X_one (S : Finset (Fin m)) : X 1 1 S = dg S := by
  simp [X]

theorem X_empty (p q : GLM (Fin m)) : X p q ∅ = 0 := by
  simp [X, dg_empty]

theorem X_union (p q : GLM (Fin m)) {S T : Finset (Fin m)} (h : Disjoint S T) :
    X p q (S ∪ T) = X p q S + X p q T := by
  rw [X, dg_union h, Matrix.mul_add, Matrix.add_mul]; rfl

/-- Every matrix is diagonal with entries 0 and 1 in some frame. -/
theorem exists_factor (M : Mt m) :
    ∃ (p q : GLM (Fin m)) (S : Finset (Fin m)), M = (p : Mt m) * dg S * (q : Mt m) := by
  obtain ⟨L, L', D, hM⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hu (L : List (TransvectionStruct (Fin m) F2)) :
      ∃ u : GLM (Fin m), (u : Mt m) = (L.map TransvectionStruct.toMatrix).prod := by
    induction L with
    | nil => exact ⟨1, by simp⟩
    | cons t L ih =>
      obtain ⟨u, hu⟩ := ih
      exact ⟨⟨t.toMatrix, t.inv.toMatrix, t.mul_inv, t.inv_mul⟩ * u,
        by rw [Units.val_mul, hu, List.map_cons, List.prod_cons]⟩
  obtain ⟨u, hu1⟩ := hu L
  obtain ⟨v, hv1⟩ := hu L'
  refine ⟨u, v, univ.filter fun i => D i ≠ 0, ?_⟩
  have hD : Matrix.diagonal D = dg (univ.filter fun i => D i ≠ 0) :=
    congrArg Matrix.diagonal (funext fun i => by
      simpa using (by decide : ∀ a : F2, a = if a ≠ 0 then 1 else 0) (D i))
  rw [hM, hu1, hv1, hD]

theorem exists_X (M : Mt m) : ∃ (p q : GLM (Fin m)) (S : Finset (Fin m)),
    M = X p q S := exists_factor M

/-- The sum of |a, a + p·E·q|² over all a and all invertible p, q. -/
@[expose] noncomputable def MD (w : Mt m → Mt m → ℝ) (E : Mt m) : ℝ :=
  ∑ a, DM (fun M => w a (a + M)) E

theorem MD_eq (S : Finset (Fin m)) : MD w (dg S) =
    ∑ p : GLM (Fin m), ∑ q : GLM (Fin m), ∑ a, nn w a (X p q S) := by
  sum_ring [MD, DM, nn, X]

/-- The defects of the quadrangles with sides W = X p q S and W' = X p q T, added over all frames
and all a. -/
theorem sum_all_defect (hw : ∀ a b, w a b = w b a) {S T : Finset (Fin m)} (h : Disjoint S T) :
    ∑ p : GLM (Fin m), ∑ q : GLM (Fin m), ∑ a, defect w a (X p q S) (X p q T) =
      2 * (MD w (dg S) + MD w (dg T) - MD w (dg (S ∪ T))) := by
  sum_ring [sum_defect hw, MD_eq, X_union _ _ h]

/-- The scalar product B_a(M, N) = ½(n_a(M+N) − n_a(M) − n_a(N)). -/
@[expose] noncomputable def BB (w : Mt m → Mt m → ℝ) (a M N : Mt m) : ℝ :=
    (nn w a (M + N) - nn w a M - nn w a N) / 2

theorem BB_comm (a M N : Mt m) : BB w a M N = BB w a N M := by
  unfold BB
  rw [add_comm]; ring

theorem add_cancel_left (M N : Mt m) : M + (M + N) = N := by
  rw [← add_assoc, madd_self, zero_add]

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Transversal matrices -/

public section

open Finset Matrix Submodule

namespace Cslib.Circuits.Arithmetic.Separation.Flag

variable {m : ℕ}

/-- The column space of a matrix. -/
@[expose] def colSpace (W : Mt m) : Submodule F2 (Fin m → F2) := span F2 (Set.range W.col)

/-- The row space of a matrix. -/
@[expose] def rowSpace (W : Mt m) : Submodule F2 (Fin m → F2) := span F2 (Set.range W.row)

/-- "We call W₁, W₂, … transversal if both their column spaces and their row spaces are
independent." -/
@[expose] def Transversal {ι : Type} (W : ι → Mt m) : Prop :=
  iSupIndep (fun k => colSpace (W k)) ∧ iSupIndep fun k => rowSpace (W k)

theorem rowSpace_eq (W : Mt m) : rowSpace W = colSpace Wᵀ := by
  rw [rowSpace, colSpace, Matrix.col_transpose]

/-- The transpose of an invertible matrix: Mathlib's `transposeMulEquiv`, unwrapped from the
opposite group. -/
@[expose] def trU (p : GLM (Fin m)) : GLM (Fin m) :=
  MulOpposite.unop (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin m) p)

theorem X_transpose (p q : GLM (Fin m)) (S : Finset (Fin m)) : (X p q S)ᵀ = X (trU q) (trU p) S :=
    by
  rw [X, X, Matrix.transpose_mul, Matrix.transpose_mul, dg, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  rfl

theorem X_apply (p q : GLM (Fin m)) (S : Finset (Fin m)) (a b : Fin m) :
    X p q S a b = ∑ i ∈ S, (p : Mt m) a i * (q : Mt m) i b := by
  rw [X, Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ S),
    Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_eq_zero (s := univ.filter fun i => i ∉ S), add_zero]
  · exact Finset.sum_congr rfl fun i hi => by rw [dg, Matrix.mul_diagonal, ite_eq_left hi, mul_one]
  · exact fun i hi => by
      rw [dg, Matrix.mul_diagonal, ite_eq_right (Finset.mem_filter.1 hi).2, mul_zero, zero_mul]

theorem linearIndependent_col (p : GLM (Fin m)) : LinearIndependent F2 (p : Mt m).col :=
  Matrix.linearIndependent_col_iff_isUnit.2 p.isUnit

/-- The column space of p·dg(S)·q is spanned by the columns of p in S. -/
theorem colSpace_X (p q : GLM (Fin m)) (S : Finset (Fin m)) :
    colSpace (X p q S) = span F2 ((p : Mt m).col '' S) := by
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨b, rfl⟩
    have h : (X p q S).col b = ∑ i ∈ S, (q : Mt m) i b • (p : Mt m).col i :=
      funext fun a => by simp [Matrix.col, X_apply, mul_comm]
    rw [h]
    exact sum_mem fun i hi => smul_mem _ _ (subset_span (Set.mem_image_of_mem _ hi))
  · rintro _ ⟨i, hi, rfl⟩
    have h : (p : Mt m).col i = ∑ b, ((q⁻¹ : GLM (Fin m)) : Mt m) b i • (X p q S).col b :=
      funext fun a => by
        have h1 : (X p q S * ((q⁻¹ : GLM (Fin m)) : Mt m)) a i = (p : Mt m) a i := by
          rw [X, Units.mul_inv_cancel_right, dg, Matrix.mul_diagonal,
            ite_eq_left (Finset.mem_coe.1 hi), mul_one]
        simp only [Matrix.col, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← h1, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [SetLike.mem_coe, h]
    exact sum_mem fun b _ => smul_mem _ _ (subset_span (Set.mem_range_self b))

theorem iSupIndep_colSpace {ι : Type} (p q : GLM (Fin m)) (S : ι → Finset (Fin m))
    (hd : ∀ k l, k ≠ l → Disjoint (S k) (S l)) : iSupIndep fun k => colSpace (X p q (S k)) := by
  intro k
  simp only [colSpace_X]
  refine Disjoint.mono_right (iSup₂_le fun j hj => span_mono (Set.image_mono
      (Set.subset_iUnion₂ (s := fun j (_ : j ≠ k) => (S j : Set (Fin m))) j hj)))
    ((linearIndependent_col p).disjoint_span_image ?_)
  exact Set.disjoint_iUnion₂_right.2 fun j hj => Finset.disjoint_coe.2 (hd k j hj.symm)

/-- Linearly independent vectors are columns, at given places, of an invertible matrix. -/
theorem exists_glm_col {α : Type} (v : α → Fin m → F2) (hv : LinearIndependent F2 v) (ε : α → Fin m)
    (hε : ε.Injective) : ∃ P : GLM (Fin m), ∀ k, (P : Mt m).col (ε k) = v k := by
  classical
  have hs := hv.linearIndepOn_id
  let b := Module.Basis.extend hs
  have : Fintype (hs.extend (Set.subset_univ _)) := FiniteDimensional.fintypeBasisIndex b
  let e₀ := Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun] :
      Fintype.card (hs.extend (Set.subset_univ _)) = m)
  let u : α → hs.extend (Set.subset_univ _) := fun k => ⟨v k, hs.subset_extend _ ⟨k, rfl⟩⟩
  have : Finite α := Finite.of_injective ε hε
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun k => e₀ (u k)) ε
    (fun _ _ h => hv.injective (congrArg Subtype.val (e₀.injective h))) hε
  let c : Module.Basis (Fin m) F2 (Fin m → F2) := b.reindex (e₀.trans σ)
  refine ⟨(Matrix.linearIndependent_col_iff_isUnit.1 c.linearIndependent).unit, fun k => ?_⟩
  change c (ε k) = v k
  rw [Module.Basis.reindex_apply, Equiv.symm_trans_apply,
    (Equiv.symm_apply_eq σ).2 (hσ k).symm, e₀.symm_apply_apply]
  exact Module.Basis.extend_apply_self hs _

/-- Linearly independent vectors are rows, at given places, of an invertible matrix. -/
theorem exists_glm_row {α : Type} (v : α → Fin m → F2) (hv : LinearIndependent F2 v) (ε : α → Fin m)
    (hε : ε.Injective) : ∃ Q : GLM (Fin m), ∀ k, (Q : Mt m).row (ε k) = v k := by
  obtain ⟨P, hP⟩ := exists_glm_col v hv ε hε
  exact ⟨trU P, hP⟩

theorem linearIndependent_sigma {ι : Type} {W : ι → Mt m} (h : iSupIndep fun k => colSpace (W k))
    (p q : ι → GLM (Fin m)) (S : ι → Finset (Fin m)) (hW : ∀ k, W k = X (p k) (q k) (S k)) :
    LinearIndependent F2 fun x : Σ k, S k => (p x.1 : Mt m).col x.2 := by
  have hle (k : ι) : span F2 (Set.range fun i : S k => (p k : Mt m).col i) ≤ colSpace (W k) := by
    rw [hW k, colSpace_X]
    exact span_mono fun _ ⟨i, hi⟩ => hi ▸ Set.mem_image_of_mem _ i.property
  refine linearIndependent_iUnion_finite (f := fun k (i : S k) => (p k : Mt m).col i)
    (fun k => (linearIndependent_col (p k)).comp _ Subtype.val_injective) fun k _ _ hk =>
    (h k).mono (hle k) (iSup₂_le fun j hj =>
      le_iSup₂_of_le (f := fun j (_ : j ≠ k) => colSpace (W j)) j (fun e => hk (e ▸ hj)) (hle j))

/-- Matrices are transversal if and only if in some frame (p, q) they are diagonal, with entries 0
and 1 and with
disjoint supports. -/
theorem transversal_iff {ι : Type} [Finite ι] (W : ι → Mt m) :
    Transversal W ↔ ∃ (p q : GLM (Fin m)) (S : ι → Finset (Fin m)),
      (∀ k l, k ≠ l → Disjoint (S k) (S l)) ∧ ∀ k, W k = X p q (S k) := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨hc, hr⟩
    choose p q S hW using fun k => exists_X (W k)
    have hv := linearIndependent_sigma hc p q S hW
    have hv' : LinearIndependent F2 fun x : Σ k, S k => (q x.1 : Mt m).row x.2 := by
      simp only [rowSpace_eq] at hr
      exact linearIndependent_sigma hr (fun k => trU (q k)) (fun k => trU (p k)) S
        fun k => by rw [hW k, X_transpose]
    obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := Σ k, S k) (β := Fin m)
      (by simpa only [Module.finrank_fin_fun, Fintype.card_fin] using hv.fintype_card_le_finrank)
    obtain ⟨P, hP⟩ := exists_glm_col _ hv ε ε.injective
    obtain ⟨Q, hQ⟩ := exists_glm_row _ hv' ε ε.injective
    refine ⟨P, Q, fun k => univ.image fun i : S k => ε ⟨k, i⟩, fun k l hkl =>
      Finset.disjoint_left.2 fun _ hx hx' => ?_, fun k => ?_⟩
    · obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨_, -, hj⟩ := Finset.mem_image.1 hx'
      exact hkl (congrArg Sigma.fst (ε.injective hj)).symm
    · ext a b
      rw [hW k, X_apply, X_apply, Finset.sum_image fun _ _ _ _ h => by simpa using ε.injective h,
        ← Finset.sum_coe_sort (S k)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := congrFun (hP ⟨k, i⟩) a
      have h2 := congrFun (hQ ⟨k, i⟩) b
      simp only [Matrix.col, Matrix.row, Matrix.transpose_apply] at h1 h2
      rw [h1, h2]
  · rintro ⟨p, q, S, hd, hW⟩
    have e : W = fun k => X p q (S k) := funext hW
    subst e
    exact ⟨iSupIndep_colSpace p q S hd, by
      simp only [rowSpace_eq, X_transpose]
      exact iSupIndep_colSpace _ _ S hd⟩

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Rank-one matrices and exchange -/

public section

open Finset Matrix Submodule

namespace Cslib.Circuits.Arithmetic.Separation.Flag

variable {m : ℕ} {A : Submodule F2 (Fin m → F2)}

theorem vadd_self (u : Fin m → F2) : u + u = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero _

theorem vadd_cancel_left (u v : Fin m → F2) : u + (u + v) = v := by
  rw [← add_assoc, vadd_self, zero_add]

theorem mem_span_singleton_F2 {u v : Fin m → F2} : v ∈ span F2 {u} ↔ v = 0 ∨ v = u := by
  rw [mem_span_singleton]
  refine ⟨fun ⟨a, ha⟩ => ?_, ?_⟩
  · rcases (by decide : ∀ a : F2, a = 0 ∨ a = 1) a with rfl | rfl <;> simp [← ha]
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

theorem mem_sup_span_F2 {u v : Fin m → F2} : v ∈ A ⊔ span F2 {u} ↔ v ∈ A ∨ v + u ∈ A := by
  rw [Submodule.mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    rcases mem_span_singleton_F2.1 hz with rfl | rfl
    · exact Or.inl (by rwa [add_zero])
    · exact Or.inr (by rwa [add_assoc, vadd_self, add_zero])
  · rintro (h | h)
    · exact ⟨v, h, 0, zero_mem _, add_zero _⟩
    · exact ⟨v + u, h, u, mem_span_singleton_self u, by rw [add_assoc, vadd_self, add_zero]⟩

/-- The vectors u₁, u₂ are independent modulo the subspace A: none of u₁, u₂, u₁ + u₂ lies in A. In
other words, u₁ is
outside A, and u₂ is outside the span of u₁ with A. -/
def Indep2 (A : Submodule F2 (Fin m → F2)) (u₁ u₂ : Fin m → F2) : Prop := u₁ ∉ A ∧ u₂ ∉ A ∧ u₁ +
    u₂ ∉ A

theorem indep2_iff {u₁ u₂ : Fin m → F2} : Indep2 A u₁ u₂ ↔ u₁ ∉ A ∧ u₂ ∉ A ⊔ span F2 {u₁} := by
  simp only [Indep2, mem_sup_span_F2, not_or, add_comm u₂ u₁]

theorem Indep2.symm {u₁ u₂ : Fin m → F2} (h : Indep2 A u₁ u₂) : Indep2 A u₂ u₁ :=
  ⟨h.2.1, h.1, by rw [add_comm]; exact h.2.2⟩

theorem Indep2.add_right {u₁ u₂ : Fin m → F2} (h : Indep2 A u₁ u₂) : Indep2 A u₁ (u₁ + u₂) :=
  ⟨h.1, h.2.2, by rw [vadd_cancel_left]; exact h.2.1⟩

theorem Indep2.add_left {u₁ u₂ : Fin m → F2} (h : Indep2 A u₁ u₂) : Indep2 A (u₁ + u₂) u₂ :=
  ⟨h.2.2, h.2.1, by rw [add_assoc, vadd_self, add_zero]; exact h.1⟩

theorem exists_notMem (hA : Module.finrank F2 A < m) : ∃ u, u ∉ A := by
  by_contra! h
  rw [show A = ⊤ from eq_top_iff.2 fun u _ => h u, finrank_top, Module.finrank_fin_fun] at hA
  exact lt_irrefl _ hA

/-- Outside a subspace of codimension at least 2, every vector has a second one that is independent
of it. -/
theorem exists_indep2 (hA : Module.finrank F2 A + 2 ≤ m) {u : Fin m → F2} (hu : u ∉ A) : ∃ v,
    Indep2 A u v := by
  have h2 := Submodule.finrank_add_le_finrank_add_finrank A (span F2 {u})
  have h3 : Module.finrank F2 (span F2 {u}) ≤ 1 := by
    simpa using finrank_span_le_card (R := F2) ({u} : Set (Fin m → F2))
  obtain ⟨v, hv⟩ := exists_notMem (A := A ⊔ span F2 {u}) (by omega)
  exact ⟨v, indep2_iff.2 ⟨hu, hv⟩⟩

/-- "Such moves connect all vectors outside" a subspace R of codimension at least 2: a function
that does not change when x
becomes x + y, for x, y independent modulo R, has one value outside R. -/
theorem connect {R : Submodule F2 (Fin m → F2)} (hR : Module.finrank F2 R + 2 ≤ m)
    {g : (Fin m → F2) → ℝ}
    (hg : ∀ x y, Indep2 R x y → g (x + y) = g x) {x x' : Fin m → F2} (hx : x ∉ R)
        (hx' : x' ∉ R) : g x = g x' := by
  by_cases h : x + x' ∈ R
  · obtain ⟨z, hz⟩ := exists_indep2 hR hx
    have h1 : z + (x + x') ∉ R := fun h2 => hz.2.1 (by simpa using R.sub_mem h2 h)
    have e : x + z + (z + (x + x')) = x' := by rw [add_assoc, vadd_cancel_left, vadd_cancel_left]
    simpa only [e, hg x z hz] using (hg (x + z) (z + (x + x')) ⟨hz.2.2, h1, by rwa [e]⟩).symm
  · simpa only [vadd_cancel_left] using (hg x (x + x') ⟨hx, h, by rwa [vadd_cancel_left]⟩).symm

/-! ### Matrices u xᵀ -/

theorem vec_ne_zero {u x : Fin m → F2} : vecMulVec u x ≠ 0 ↔ u ≠ 0 ∧ x ≠ 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> simp at h
  · rintro ⟨hu, hx⟩ h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    exact mul_ne_zero hi hj (by simpa [vecMulVec_apply] using congrFun (congrFun h i) j)

theorem colSpace_vec (u : Fin m → F2) {x : Fin m → F2} (hx : x ≠ 0) : colSpace (vecMulVec u x) =
    span F2 {u} := by
  have hc : ∀ j, (vecMulVec u x).col j = x j • u := fun j =>
    funext fun i => by simp [Matrix.col, vecMulVec_apply, mul_comm]
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨j, rfl⟩
    exact hc j ▸ smul_mem _ _ (mem_span_singleton_self u)
  · rintro _ rfl
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have h1 : x j = 1 := (by decide : ∀ a : F2, a ≠ 0 → a = 1) _ hj
    exact subset_span ⟨j, by rw [hc, h1, one_smul]⟩

theorem rowSpace_vec {u : Fin m → F2} (hu : u ≠ 0) (x : Fin m → F2) : rowSpace (vecMulVec u x) =
    span F2 {x} := by
  rw [rowSpace_eq, transpose_vecMulVec, colSpace_vec x hu]

theorem colSpace_zero : colSpace (0 : Mt m) = ⊥ := by
  exact span_eq_bot.2 fun _ ⟨_, h⟩ => h.symm

theorem rowSpace_zero : rowSpace (0 : Mt m) = ⊥ := by
  rw [rowSpace_eq, transpose_zero, colSpace_zero]

theorem finrank_colSpace (W : Mt m) : Module.finrank F2 (colSpace W) = W.rank :=
  Matrix.finrank_span_range_col W

theorem finrank_rowSpace (W : Mt m) : Module.finrank F2 (rowSpace W) = W.rank :=
  Matrix.finrank_span_range_row W

theorem rank_vec {u x : Fin m → F2} (hu : u ≠ 0) (hx : x ≠ 0) : (vecMulVec u x).rank = 1 := by
  rw [← finrank_colSpace, colSpace_vec u hx, finrank_span_singleton hu]

/-! ### Independent subspaces -/

theorem disjoint_span_F2 {u : Fin m → F2} (hu : u ≠ 0) : Disjoint A (span F2 {u}) ↔ u ∉ A := by
  rw [disjoint_def]
  refine ⟨fun h hA => hu (h u hA (mem_span_singleton_self u)), fun h v hv hv' => ?_⟩
  rcases mem_span_singleton_F2.1 hv' with rfl | rfl
  · rfl
  · exact absurd hv h

theorem iSupIndep_of_indep2 {u₁ u₂ : Fin m → F2} (h : Indep2 A u₁ u₂) :
    iSupIndep ![A, span F2 {u₁}, span F2 {u₂}] := by
  rw [iSupIndep_fin_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [sup_comm (span F2 {u₂})]
  refine ⟨disjoint_def.2 fun v hv hv' => ?_,
    disjoint_comm.2 ((disjoint_span_F2 fun e : u₁ = 0 => h.1 (e ▸ A.zero_mem)).2
      (indep2_iff.1 h.symm).2),
    disjoint_comm.2 ((disjoint_span_F2 fun e : u₂ = 0 => h.2.1 (e ▸ A.zero_mem)).2
      (indep2_iff.1 h).2)⟩
  rcases mem_sup_span_F2.1 hv' with h1 | h1 <;> rcases mem_span_singleton_F2.1 h1 with h2 | h2
  · exact h2
  · exact absurd (h2 ▸ hv) h.1
  · exact absurd (by rwa [← vadd_cancel_left u₂ v, add_comm u₂ v, h2, add_zero] at hv) h.2.1
  · exact absurd (by rwa [← h2, add_assoc, vadd_self, add_zero]) h.2.2

theorem indep2_of_iSupIndep {u₁ u₂ : Fin m → F2} (h1 : u₁ ≠ 0) (h2 : u₂ ≠ 0)
    (h : iSupIndep ![A, span F2 {u₁}, span F2 {u₂}]) : Indep2 A u₁ u₂ := by
  obtain ⟨d0, -, d2⟩ := iSupIndep_fin_three.1 h
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at d0 d2
  exact indep2_iff.2 ⟨(disjoint_span_F2 h1).1 (d0.mono_right le_sup_left),
    (disjoint_span_F2 h2).1 d2.symm⟩

/-! ### Transversal matrices of rank one -/

theorem transversal_two {W V : Mt m} :
    Transversal ![W, V] ↔ Disjoint (colSpace W) (colSpace V) ∧ Disjoint (rowSpace W)
        (rowSpace V) := by
  have e (f : Mt m → Submodule F2 (Fin m → F2)) : (fun k => f (![W, V] k)) = ![f W, f V] :=
    funext fun k => by fin_cases k <;> rfl
  rw [Transversal, e colSpace, e rowSpace,
    iSupIndep_pair (i := 0) (j := 1) (by decide) (by decide),
    iSupIndep_pair (i := 0) (j := 1) (by decide) (by decide)]
  rfl

theorem transversal_three {W V V' : Mt m} : Transversal ![W, V, V'] ↔
    iSupIndep ![colSpace W, colSpace V, colSpace V'] ∧
        iSupIndep ![rowSpace W, rowSpace V, rowSpace V'] := by
  have e (f : Mt m → Submodule F2 (Fin m → F2)) :
      (fun k => f (![W, V, V'] k)) = ![f W, f V, f V'] :=
    funext fun k => by fin_cases k <;> rfl
  rw [Transversal, e colSpace, e rowSpace]

/-- W and u xᵀ ≠ 0 are transversal if and only if u is outside the column space and x outside the
row space of W. -/
theorem transversal_vec {W : Mt m} {u x : Fin m → F2} (hu : u ≠ 0) (hx : x ≠ 0) :
    Transversal ![W, vecMulVec u x] ↔ u ∉ colSpace W ∧ x ∉ rowSpace W := by
  rw [transversal_two, colSpace_vec u hx, rowSpace_vec hu x, disjoint_span_F2 hu,
      disjoint_span_F2 hx]

/-- W, u₁x₁ᵀ ≠ 0 and u₂x₂ᵀ ≠ 0 are transversal if and only if u₁, u₂ are independent modulo the
column space of W and x₁, x₂
modulo its row space. -/
theorem transversal_vec_iff {W : Mt m} {u₁ u₂ x₁ x₂ : Fin m → F2} (h1 : vecMulVec u₁ x₁ ≠ 0)
    (h2 : vecMulVec u₂ x₂ ≠ 0) : Transversal ![W, vecMulVec u₁ x₁, vecMulVec u₂ x₂] ↔
      Indep2 (colSpace W) u₁ u₂ ∧ Indep2 (rowSpace W) x₁ x₂ := by
  obtain ⟨hu₁, hx₁⟩ := vec_ne_zero.1 h1
  obtain ⟨hu₂, hx₂⟩ := vec_ne_zero.1 h2
  rw [transversal_three, colSpace_vec u₁ hx₁, colSpace_vec u₂ hx₂, rowSpace_vec hu₁ x₁,
      rowSpace_vec hu₂ x₂]
  exact ⟨fun h => ⟨indep2_of_iSupIndep hu₁ hu₂ h.1, indep2_of_iSupIndep hx₁ hx₂ h.2⟩,
    fun h => ⟨iSupIndep_of_indep2 h.1, iSupIndep_of_indep2 h.2⟩⟩

theorem Indep2.ne_zero {u₁ u₂ : Fin m → F2} (h : Indep2 A u₁ u₂) : u₁ ≠ 0 ∧ u₂ ≠ 0 :=
  ⟨fun e => h.1 (e ▸ A.zero_mem), fun e => h.2.1 (e ▸ A.zero_mem)⟩

theorem transversal_of_indep2 {W : Mt m} {u₁ u₂ x₁ x₂ : Fin m → F2} (hu : Indep2 (colSpace W) u₁ u₂)
    (hx : Indep2 (rowSpace W) x₁ x₂) : Transversal ![W, vecMulVec u₁ x₁, vecMulVec u₂ x₂] :=
  (transversal_vec_iff (vec_ne_zero.2 ⟨hu.ne_zero.1, hx.ne_zero.1⟩)
      (vec_ne_zero.2 ⟨hu.ne_zero.2, hx.ne_zero.2⟩)).2
    ⟨hu, hx⟩

/-- The zero matrix is transversal to every matrix. -/
theorem transversal_zero (V : Mt m) : Transversal ![0, V] := by
  rw [transversal_two, colSpace_zero, rowSpace_zero]
  exact ⟨disjoint_bot_left, disjoint_bot_left⟩

/-- The last two of three transversal matrices are transversal. -/
theorem Transversal.tail {W V V' : Mt m} (h : Transversal ![W, V, V']) : Transversal ![V, V'] := by
  obtain ⟨h1, h2⟩ := transversal_three.1 h
  rw [iSupIndep_fin_three] at h1 h2
  exact transversal_two.2 ⟨h1.2.1.mono_right le_sup_left, h2.2.1.mono_right le_sup_left⟩

/-- The matrix p·dg{i}·q is u xᵀ for the column u of p and the row x of q with the index i. -/
theorem X_singleton (p q : GLM (Fin m)) (i : Fin m) : X p q {i} = vecMulVec ((p : Mt m).col i)
    ((q : Mt m).row i) := by
  ext a b
  rw [X_apply, sum_singleton, vecMulVec_apply]
  rfl

theorem col_ne_zero (p : GLM (Fin m)) (i : Fin m) : (p : Mt m).col i ≠ 0 :=
    (linearIndependent_col p).ne_zero i

theorem row_ne_zero (q : GLM (Fin m)) (i : Fin m) : (q : Mt m).row i ≠ 0 :=
  (Matrix.linearIndependent_row_iff_isUnit.2 q.isUnit).ne_zero i

end Cslib.Circuits.Arithmetic.Separation.Flag

end
