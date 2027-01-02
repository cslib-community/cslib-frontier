/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.SecondEigenvalue
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Spectra of Cayley graphs of finite abelian groups

Let `S` be a symmetric set of nonzero elements of a finite abelian group. The characters of the
group are eigenvectors of the adjacency matrix of the Cayley graph of `S`, and the eigenvalue of `ψ`
is the sum of `ψ` over `S`. This determines the characteristic polynomial.

For the group `F₂ᵏ` the characters are the real functions `u ↦ (-1) ^ (u ⬝ᵥ v)`. If `S` consists of
the columns of a generator matrix of a binary linear code of length `n`, the eigenvalues are
`n - 2 w`, where `w` ranges over the weights of the codewords, and the second eigenvalue is
determined by the minimum distance of the code.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.signChar`: the real characters of `F₂ᵏ`.

## Main results

* `Cslib.ForMathlib.Matrix.charpoly_eq_prod_of_linearIndependent`: the characteristic polynomial of
  a matrix with a basis of eigenvectors.
* `Cslib.ForMathlib.SimpleGraph.charpoly_adjMatrix_addCayley`: the spectrum for a finite abelian
  group.
* `Cslib.ForMathlib.SimpleGraph.charpoly_adjMatrix_addCayley_zmod_two`: [Roth2006],
  Proposition 13.13.
* `Cslib.ForMathlib.SimpleGraph.connected_addCayley_columns`,
  `Cslib.ForMathlib.SimpleGraph.isRegularOfDegree_addCayley_columns`,
  `Cslib.ForMathlib.SimpleGraph.charpoly_adjMatrix_addCayley_columns` and
  `Cslib.ForMathlib.SimpleGraph.secondEigenvalueRatio_addCayley_columns`: the four claims of
  [Roth2006], Corollary 13.14.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

open Finset Matrix SimpleGraph Polynomial

namespace Cslib.ForMathlib

/-- A square matrix over a field with linearly independent eigenvectors `b i`, as many as its size,
for the eigenvalues `μ i` has characteristic polynomial `∏ i, (X - μ i)`. -/
theorem Matrix.charpoly_eq_prod_of_linearIndependent {K V ι : Type*} [Field K] [Fintype V]
    [DecidableEq V] [Fintype ι] {A : Matrix V V K} {b : ι → V → K} {μ : ι → K}
    (hb : LinearIndependent K b) (hcard : Fintype.card ι = Fintype.card V)
    (hA : ∀ i, A *ᵥ b i = μ i • b i) : A.charpoly = ∏ i, (X - C (μ i)) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 (hcard ▸ Fintype.card_eq_zero)
    simp [Matrix.charpoly, Matrix.det_isEmpty]
  let B := basisOfLinearIndependentOfCardEqFinrank hb
    (by rw [hcard, Module.finrank_fintype_fun_eq_card])
  have hB (i : ι) : B i = b i := by simp [B]
  have hdiag : LinearMap.toMatrix B B A.mulVecLin = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, hB, hA, ← hB, map_smul, smul_apply,
      Module.Basis.repr_self, Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [← Matrix.charpoly_diagonal, ← hdiag, LinearMap.charpoly_toMatrix, ← Matrix.charpoly_mulVecLin]

namespace SimpleGraph

section Abelian

variable {A : Type*} [AddCommGroup A] {S : Finset A}

/-- In the Cayley graph of a symmetric set of nonzero elements, `u` and `v` are adjacent exactly
when `v - u` lies in the set. -/
theorem addCayley_adj_iff (h₀ : 0 ∉ S) (hS : ∀ a ∈ S, -a ∈ S) {u v : A} :
    (addCayley (S : Set A)).Adj u v ↔ v - u ∈ S := by
  rw [addCayley_adj, mem_coe, mem_coe, neg_add_eq_sub, neg_add_eq_sub]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · simpa using hS _ h
  · refine fun h => ⟨?_, .inl h⟩
    rintro rfl
    exact h₀ (by simpa using h)

variable [Fintype A]

private theorem sum_neighborFinset_addCayley {M : Type*} [AddCommMonoid M] (h₀ : 0 ∉ S)
    (hS : ∀ a ∈ S, -a ∈ S) [DecidableRel (addCayley (S : Set A)).Adj] (f : A → M) (u : A) :
    ∑ v ∈ (addCayley (S : Set A)).neighborFinset u, f v = ∑ a ∈ S, f (u + a) := by
  refine sum_bij' (fun v _ => v - u) (fun a _ => u + a) (fun v hv => ?_) (fun a ha => ?_)
    (by simp) (by simp) (by simp)
  · exact (addCayley_adj_iff h₀ hS).1 ((mem_neighborFinset _ _ _).1 hv)
  · exact (mem_neighborFinset _ _ _).2 ((addCayley_adj_iff h₀ hS).2 (by simpa using ha))

/-- The Cayley graph of a symmetric set `S` of nonzero elements is `|S|`-regular. -/
theorem isRegularOfDegree_addCayley (h₀ : 0 ∉ S) (hS : ∀ a ∈ S, -a ∈ S)
    [DecidableRel (addCayley (S : Set A)).Adj] :
    (addCayley (S : Set A)).IsRegularOfDegree #S := fun u => by
  rw [← card_neighborFinset_eq_degree, card_eq_sum_ones, sum_neighborFinset_addCayley h₀ hS,
    card_eq_sum_ones]

/-- A character `ψ` is an eigenvector of the adjacency matrix of a Cayley graph, and its eigenvalue
is the sum of `ψ` over the connection set. -/
theorem adjMatrix_addCayley_mulVec {K : Type*} [CommRing K] (h₀ : 0 ∉ S) (hS : ∀ a ∈ S, -a ∈ S)
    [DecidableRel (addCayley (S : Set A)).Adj] (ψ : AddChar A K) :
    (addCayley (S : Set A)).adjMatrix K *ᵥ ψ = (∑ a ∈ S, ψ a) • ⇑ψ := by
  funext u
  rw [adjMatrix_mulVec_apply, sum_neighborFinset_addCayley h₀ hS, Pi.smul_apply, smul_eq_mul,
    sum_mul]
  exact sum_congr rfl fun a _ => by rw [AddChar.map_add_eq_mul, mul_comm]

/-- **Spectrum of a Cayley graph of a finite abelian group**: the eigenvalues of the adjacency
matrix, with multiplicities, are the sums of the complex characters over the connection set. The
characters of `F_pᵏ` give the eigenvalues in [Roth2006], Problem 13.26, p. 436. -/
theorem charpoly_adjMatrix_addCayley (h₀ : 0 ∉ S) (hS : ∀ a ∈ S, -a ∈ S)
    [DecidableEq A] [DecidableRel (addCayley (S : Set A)).Adj] [Fintype (AddChar A ℂ)] :
    ((addCayley (S : Set A)).adjMatrix ℂ).charpoly =
      ∏ ψ : AddChar A ℂ, (X - C (∑ a ∈ S, ψ a)) :=
  Matrix.charpoly_eq_prod_of_linearIndependent (AddChar.linearIndependent A ℂ)
    (by have h := AddChar.card_eq (α := A); convert h)
    fun ψ => adjMatrix_addCayley_mulVec h₀ hS ψ

omit [Fintype A] in
/-- The Cayley graph of a generating set is connected. -/
theorem connected_addCayley (hgen : AddSubgroup.closure (S : Set A) = ⊤) :
    (addCayley (S : Set A)).Connected := by
  have key (a : A) : ∀ u, (addCayley (S : Set A)).Reachable u (u + a) := by
    have ha : a ∈ AddSubgroup.closure (S : Set A) := hgen ▸ AddSubgroup.mem_top a
    induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      intro u
      by_cases h : u = u + a
      · rw [← h]
      · exact ((addCayley_adj' _ _ _).2 ⟨h, a, ha, .inl rfl⟩).reachable
    | zero => intro u; rw [add_zero]
    | add a b _ _ iha ihb => intro u; rw [← add_assoc]; exact (iha u).trans (ihb _)
    | neg a _ ih => intro u; simpa using (ih (u + -a)).symm
  exact (connected_iff _).2 ⟨fun u v => by simpa using key (v - u) u, ⟨0⟩⟩

end Abelian

/-! ### Binary codes -/

section Binary

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The character `u ↦ (-1) ^ (u ⬝ᵥ v)` of `F₂ᵏ` with real values. -/
@[expose] def signChar (v : κ → ZMod 2) : AddChar (κ → ZMod 2) ℝ where
  toFun u := (-1) ^ (u ⬝ᵥ v).val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [add_dotProduct, ← pow_add, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two]

omit [DecidableEq κ] in
@[simp]
theorem signChar_apply (v u : κ → ZMod 2) : signChar v u = (-1) ^ (u ⬝ᵥ v).val :=
  rfl

omit [DecidableEq κ] in
private theorem signChar_injective : Function.Injective (signChar (κ := κ)) := fun v w h => by
  classical
  funext i
  have h' := DFunLike.congr_fun h (Pi.single i 1)
  simp only [signChar_apply, single_dotProduct, one_mul] at h'
  have key : ∀ a b : ZMod 2, (-1 : ℝ) ^ a.val = (-1) ^ b.val → a = b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; norm_num [ZMod.val])
  exact key _ _ h'

omit [Fintype κ] [DecidableEq κ] in
private theorem neg_mem_of_mem {S : Finset (κ → ZMod 2)} (a : κ → ZMod 2) (ha : a ∈ S) :
    -a ∈ S := by
  rwa [show -a = a from funext fun i => ZMod.neg_eq_self_mod_two (a i)]

/-- **[Roth2006], Proposition 13.13**: for a set `S` of nonzero vectors of `F₂ᵏ`, the eigenvalues of
the adjacency matrix of the Cayley graph of `S` are the sums over `u ∈ S` of `(-1) ^ (u ⬝ᵥ v)`, one
for each vector `v`. -/
theorem charpoly_adjMatrix_addCayley_zmod_two {S : Finset (κ → ZMod 2)} (h₀ : 0 ∉ S)
    [DecidableRel (addCayley (S : Set (κ → ZMod 2))).Adj] :
    ((addCayley (S : Set (κ → ZMod 2))).adjMatrix ℝ).charpoly =
      ∏ v : κ → ZMod 2, (X - C (∑ u ∈ S, (-1 : ℝ) ^ (u ⬝ᵥ v).val)) :=
  Matrix.charpoly_eq_prod_of_linearIndependent
    ((AddChar.linearIndependent (κ → ZMod 2) ℝ).comp _ signChar_injective) rfl
    fun v => adjMatrix_addCayley_mulVec h₀ neg_mem_of_mem (signChar v)

variable {ι : Type*} [Fintype ι]

omit [DecidableEq κ] in
/-- The set of columns of a matrix over `F₂`. -/
private theorem columns_properties {M : Matrix κ ι (ZMod 2)}
    (hdual : ∀ x : ι → ZMod 2, M *ᵥ x = 0 → x ≠ 0 → 3 ≤ hammingNorm x) :
    Function.Injective Mᵀ ∧ 0 ∉ univ.image Mᵀ := by
  classical
  have hsingle (i : ι) : M *ᵥ Pi.single i 1 = Mᵀ i := by rw [mulVec_single_one]; rfl
  constructor
  · intro i j hij
    by_contra hne
    have h := hdual (Pi.single i 1 + Pi.single j 1) (by
      rw [mulVec_add, hsingle, hsingle, hij]
      exact funext fun _ => CharTwo.add_self_eq_zero _) (Function.ne_iff.2 ⟨i, by simp [hne]⟩)
    have hsub : hammingNorm (Pi.single i 1 + Pi.single j 1 : ι → ZMod 2) ≤ #{i, j} :=
      card_le_card fun a ha => by
        have ha := (mem_filter.1 ha).2
        by_contra h'
        simp only [mem_insert, mem_singleton, not_or] at h'
        exact ha (by simp [h'.1, h'.2])
    have := card_le_two (a := i) (b := j)
    omega
  · intro h
    obtain ⟨i, -, hi⟩ := mem_image.1 h
    have h := hdual (Pi.single i 1) (by rw [hsingle, hi]) (Function.ne_iff.2 ⟨i, by simp⟩)
    have hsub : hammingNorm (Pi.single i 1 : ι → ZMod 2) ≤ #{i} :=
      card_le_card fun a ha => by
        have ha := (mem_filter.1 ha).2
        by_contra h'
        exact ha (by simp [mem_singleton.not.1 h'])
    simp at hsub
    omega

omit [DecidableEq κ] in
/-- **[Roth2006], Corollary 13.14, connectedness**: if the rows of `M` are linearly independent, the
Cayley graph of the set of columns of `M` is connected. -/
theorem connected_addCayley_columns {M : Matrix κ ι (ZMod 2)}
    (hrows : ∀ v : κ → ZMod 2, v ᵥ* M = 0 → v = 0) :
    (addCayley ((univ.image Mᵀ : Finset (κ → ZMod 2)) : Set (κ → ZMod 2))).Connected := by
  classical
  refine connected_addCayley ?_
  by_contra hne
  let W := AddSubgroup.toZModSubmodule 2
    (AddSubgroup.closure ((univ.image Mᵀ : Finset (κ → ZMod 2)) : Set (κ → ZMod 2)))
  have hW : W < ⊤ := lt_top_iff_ne_top.2 fun h => hne (by
    ext u
    have : u ∈ W := h ▸ Submodule.mem_top
    simpa [W] using this)
  obtain ⟨f, hf₀, hf⟩ := Submodule.exists_le_ker_of_lt_top W hW
  have hfv (u : κ → ZMod 2) : f u = (fun i => f (Pi.single i 1)) ⬝ᵥ u := by
    conv_lhs => rw [← univ_sum_single u]
    rw [map_sum, dotProduct]
    refine sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (u i) : κ → ZMod 2) = u i • Pi.single i 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  have hv := hrows (fun i => f (Pi.single i 1)) (funext fun j => by
    have hj : Mᵀ j ∈ W := by
      have : Mᵀ j ∈ AddSubgroup.closure
          ((univ.image Mᵀ : Finset (κ → ZMod 2)) : Set (κ → ZMod 2)) :=
        AddSubgroup.subset_closure (mem_coe.2 (mem_image_of_mem _ (mem_univ j)))
      simpa [W] using this
    have := hf hj
    rw [LinearMap.mem_ker, hfv] at this
    exact this)
  exact hf₀ (LinearMap.ext fun u => by rw [hfv, hv]; simp)

/-- **[Roth2006], Corollary 13.14, regularity**: if the code with parity-check matrix `M` has
minimum distance at least three, the Cayley graph of the set of columns of `M` is regular, and
its degree is the number of columns. -/
theorem isRegularOfDegree_addCayley_columns {M : Matrix κ ι (ZMod 2)}
    (hdual : ∀ x : ι → ZMod 2, M *ᵥ x = 0 → x ≠ 0 → 3 ≤ hammingNorm x)
    [DecidableRel
      (addCayley ((univ.image Mᵀ : Finset (κ → ZMod 2)) : Set (κ → ZMod 2))).Adj] :
    (addCayley ((univ.image Mᵀ : Finset (κ → ZMod 2)) : Set (κ → ZMod 2))).IsRegularOfDegree
      (Fintype.card ι) := by
  have h := isRegularOfDegree_addCayley (columns_properties hdual).2 neg_mem_of_mem
  rwa [card_image_of_injective _ (columns_properties hdual).1, card_univ] at h

/-- **[Roth2006], Corollary 13.14, spectrum**: under the same condition, the eigenvalues are
`n - 2 w(c)`, where `c = v ᵥ* M` runs over the words of the code generated by the rows of `M`. The
map `v ↦ v ᵥ* M` is a bijection to this code if the rows are linearly independent. -/
theorem charpoly_adjMatrix_addCayley_columns {M : Matrix κ ι (ZMod 2)}
    (hdual : ∀ x : ι → ZMod 2, M *ᵥ x = 0 → x ≠ 0 → 3 ≤ hammingNorm x)
    [DecidableRel
      (addCayley ((univ.image Mᵀ : Finset (κ → ZMod 2)) : Set (κ → ZMod 2))).Adj] :
    ((addCayley ((univ.image Mᵀ : Finset (κ → ZMod 2)) :
      Set (κ → ZMod 2))).adjMatrix ℝ).charpoly =
        ∏ v : κ → ZMod 2, (X - C ((Fintype.card ι : ℝ) - 2 * hammingNorm (v ᵥ* M))) := by
  rw [charpoly_adjMatrix_addCayley_zmod_two (columns_properties hdual).2]
  refine prod_congr rfl fun v _ => ?_
  congr 2
  rw [sum_image (columns_properties hdual).1.injOn]
  have hsign : ∀ a : ZMod 2, (-1 : ℝ) ^ a.val = 1 - 2 * if a ≠ 0 then 1 else 0 := by
    intro a
    obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
    · simp
    · rw [ite_eq_left (by decide), show (1 : ZMod 2).val = 1 from rfl]; norm_num
  calc ∑ i, (-1 : ℝ) ^ (Mᵀ i ⬝ᵥ v).val
      = ∑ i, (1 - 2 * if (v ᵥ* M) i ≠ 0 then (1 : ℝ) else 0) :=
        sum_congr rfl fun i _ => by rw [hsign, dotProduct_comm]; rfl
    _ = _ := by
        rw [sum_sub_distrib, ← mul_sum, sum_boole]
        simp [hammingNorm]

/-- **[Roth2006], Corollary 13.14, second eigenvalue**: if moreover the rows of `M` are linearly
independent and the code generated by them has minimum distance `d`, then the ratio of the second
eigenvalue to the degree is `1 - 2 d / n`. The code has a nonzero word, so that `d` is defined. -/
theorem secondEigenvalueRatio_addCayley_columns [Nontrivial (κ → ZMod 2)]
    {M : Matrix κ ι (ZMod 2)} (hrows : ∀ v : κ → ZMod 2, v ᵥ* M = 0 → v = 0)
    (hdual : ∀ x : ι → ZMod 2, M *ᵥ x = 0 → x ≠ 0 → 3 ≤ hammingNorm x) {d : ℕ}
    (hd : IsLeast {w | ∃ v : κ → ZMod 2, v ≠ 0 ∧ hammingNorm (v ᵥ* M) = w} d)
    [DecidableRel
      (addCayley ((univ.image Mᵀ : Finset (κ → ZMod 2)) : Set (κ → ZMod 2))).Adj] :
    secondEigenvalueRatio
      (addCayley ((univ.image Mᵀ : Finset (κ → ZMod 2)) : Set (κ → ZMod 2)))
      (Fintype.card ι) = 1 - 2 * d / Fintype.card ι := by
  let H := addCayley ((univ.image Mᵀ : Finset (κ → ZMod 2)) : Set (κ → ZMod 2))
  have hreg : H.IsRegularOfDegree (Fintype.card ι) := isRegularOfDegree_addCayley_columns hdual
  have hconn : H.Connected := connected_addCayley_columns hrows
  have hroots : (H.adjMatrix ℝ).charpoly.roots =
      Multiset.map (fun v : κ → ZMod 2 => (Fintype.card ι : ℝ) - 2 * hammingNorm (v ᵥ* M))
        univ.val := by
    refine (congrArg Polynomial.roots (charpoly_adjMatrix_addCayley_columns hdual)).trans ?_
    rw [← Polynomial.roots_multiset_prod_X_sub_C
      (Multiset.map _ _), Multiset.map_map]
    rfl
  have hroots' := (H.isHermitian_adjMatrix ℝ).roots_charpoly_eq_eigenvalues₀
  rw [hroots'] at hroots
  have hn : 0 < Fintype.card ι := by
    obtain ⟨v, hv, -⟩ := hd.1
    by_contra h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (Nat.eq_zero_of_not_pos h0)
    exact hv (hrows v (Subsingleton.elim _ _))
  have hfwd (i : Fin (Fintype.card (κ → ZMod 2))) : ∃ v : κ → ZMod 2,
      (Fintype.card ι : ℝ) - 2 * hammingNorm (v ᵥ* M) =
        (H.isHermitian_adjMatrix ℝ).eigenvalues₀ i := by
    have : (H.isHermitian_adjMatrix ℝ).eigenvalues₀ i ∈ Multiset.map
        (RCLike.ofReal ∘ (H.isHermitian_adjMatrix ℝ).eigenvalues₀ : _ → ℝ) univ.val :=
      Multiset.mem_map.2 ⟨i, mem_univ_val i, rfl⟩
    rw [hroots] at this
    obtain ⟨v, -, hv⟩ := Multiset.mem_map.1 this
    exact ⟨v, hv⟩
  have hbwd (v : κ → ZMod 2) : ∃ i, (H.isHermitian_adjMatrix ℝ).eigenvalues₀ i =
      (Fintype.card ι : ℝ) - 2 * hammingNorm (v ᵥ* M) := by
    have : (Fintype.card ι : ℝ) - 2 * hammingNorm (v ᵥ* M) ∈ Multiset.map
        (fun v : κ → ZMod 2 => (Fintype.card ι : ℝ) - 2 * hammingNorm (v ᵥ* M)) univ.val :=
      Multiset.mem_map.2 ⟨v, mem_univ_val v, rfl⟩
    rw [← hroots] at this
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 this
    exact ⟨i, hi⟩
  have h₁ : (H.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ =
      Fintype.card ι - 2 * d := by
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv⟩ := hfwd ⟨1, Fintype.one_lt_card⟩
      have hlt := adjMatrix_eigenvalues₀_lt hreg hconn (i := ⟨1, Fintype.one_lt_card⟩) one_pos
      rw [← hv] at hlt ⊢
      have hv₀ : v ≠ 0 := by rintro rfl; simp at hlt
      have : (d : ℝ) ≤ hammingNorm (v ᵥ* M) := mod_cast hd.2 ⟨v, hv₀, rfl⟩
      linarith
    · obtain ⟨v, hv₀, hv⟩ := hd.1
      obtain ⟨i, hi⟩ := hbwd v
      rw [hv] at hi
      rw [← hi]
      refine (H.isHermitian_adjMatrix ℝ).eigenvalues₀_antitone ?_
      rw [Fin.le_def, Nat.one_le_iff_ne_zero]
      intro h0
      have hi0 : i = ⟨0, Fintype.card_pos⟩ := Fin.ext h0
      rw [hi0, adjMatrix_eigenvalues₀_zero hreg] at hi
      have hpos : (0 : ℝ) < d := by
        rw [← hv]
        exact_mod_cast hammingNorm_pos_iff.2 fun h => hv₀ (hrows v h)
      linarith
  rw [secondEigenvalueRatio]
  trans ((Fintype.card ι : ℝ) - 2 * d) / Fintype.card ι
  · exact congrArg (· / (Fintype.card ι : ℝ)) h₁
  rw [sub_div, div_self (by positivity)]

end Binary

end SimpleGraph

end Cslib.ForMathlib
