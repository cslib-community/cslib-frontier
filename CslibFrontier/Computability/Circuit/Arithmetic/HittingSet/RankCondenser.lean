/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.Data.Polynomial.CoeffProd
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Folded-Wronskian lossless rank condensers across all characteristics

Over an arbitrary field `F` (of any characteristic) and an element `ω : F` whose powers
`1, ω, …, ω ^ (N - 1)` are pairwise distinct, the `r × N` **folded Wronskian matrix**
`foldedWronskianMatrix ω r N` has `(i, j)` entry `(ω ^ i * X) ^ j ∈ F[X]`.
This construction is a polynomial lossless rank condenser after Forbes and Shpilka
[ForbesShpilka2012, ForbesShpilka2013] and Forbes and Guruswami [ForbesGuruswami2015]
(related to arithmetic PIT and ROABP hitting-set work tracked on `#4693` and `#891`).

Because the proof relies on multiplicative shifts `X ↦ ω ^ i * X` rather than ordinary
derivatives, it requires no characteristic-zero hypothesis: it holds over every field of
characteristic zero (taking `ω = 2`) and over every finite field `𝔽_q` of arbitrary
characteristic `p` with `q > N` (taking `ω` to be a generator of `𝔽_qˣ`).

## Main definitions

* `Cslib.Circuits.Arithmetic.IsLosslessRankCondenser`: a polynomial matrix
  `E : Matrix (Fin r) (Fin N) F[X]` preserves the column rank of every `N × m` matrix over `F`
  of full column rank `m ≤ r` (some `m × m` minor of `E * M` has nonzero determinant in `F[X]`).
* `Cslib.Circuits.Arithmetic.foldedWronskianMatrix`: the `r × N` matrix over `F[X]` with entries
  `C (ω ^ (i * j)) * X ^ j`.
* `Cslib.Circuits.Arithmetic.foldedWronskianPolyMatrix`: the `m × m` folded Wronskian matrix
  `((p k).comp (C (ω ^ i) * X))` of a family of univariate polynomials `p : Fin m → F[X]`.

## Main results

* `Cslib.Circuits.Arithmetic.det_foldedWronskianPolyMatrix_ne_zero`: for any `m` linearly
  independent polynomials `p : Fin m → F[X]` of degree `< N` and any `ω : F` with
  `j ↦ ω ^ j` injective on `Fin N`, the folded Wronskian determinant is nonzero in `F[X]`.
* `Cslib.Circuits.Arithmetic.isLosslessRankCondenser_foldedWronskianMatrix`: the folded
  Wronskian matrix is a lossless rank condenser over any field with such `ω`.
* `Cslib.Circuits.Arithmetic.span_eval_foldedWronskian_eq`: over any field extension
  `emb : F →+* K` with a transcendental element `t : K`, the `r` evaluations of a vector of
  polynomials `P : ι → F[X]` (with `|ι| ≤ r` and degree `< N`) at `ω ^ j * t` span the full
  coefficient span of `P` over `K`.
* `Cslib.Circuits.Arithmetic.injective_two_pow_of_charZero`,
  `Cslib.Circuits.Arithmetic.exists_injective_pow_of_finite`: existence of `ω` in every
  characteristic-zero field and in every finite field of cardinality `> N` (any characteristic).

## References

* [M. A. Forbes, A. Shpilka, *On identity testing of tensors, low-rank recovery and compressed
  sensing*, STOC 2012][ForbesShpilka2012]
* [M. A. Forbes, A. Shpilka, *Quasipolynomial-time identity testing of non-commutative and
  read-once oblivious algebraic branching programs*, FOCS 2013][ForbesShpilka2013]
* [M. A. Forbes, V. Guruswami, *Dimension expanders via rank condensers*,
  RANDOM 2015][ForbesGuruswami2015]
-/

public section

open scoped Polynomial

namespace Cslib.Circuits.Arithmetic

open Finset Matrix Polynomial

variable {F : Type*} [Field F]

/-- A polynomial matrix `E : Matrix (Fin r) (Fin N) F[X]` is a *lossless rank condenser* if for
every `m ≤ r` and every `N × m` matrix `M` over `F` with linearly independent columns, some
`m × m` minor of `E * M` has nonzero determinant in `F[X]`. -/
@[expose] def IsLosslessRankCondenser {r N : ℕ} (E : Matrix (Fin r) (Fin N) F[X]) : Prop :=
  ∀ {m : ℕ} (_hm : m ≤ r) (M : Matrix (Fin N) (Fin m) F),
    LinearIndependent F (fun k : Fin m => fun j : Fin N => M j k) →
    ∃ I : Fin m ↪ Fin r, ((E.submatrix I id) * M.map Polynomial.C).det ≠ 0

/-- The `r × N` **folded Wronskian matrix** over `F[X]` with parameter `ω : F`, having `(i, j)`
entry `(ω ^ i * X) ^ j = C (ω ^ (i * j)) * X ^ j`. -/
@[expose] noncomputable def foldedWronskianMatrix (ω : F) (r N : ℕ) :
    Matrix (Fin r) (Fin N) F[X] :=
  Matrix.of fun i j => Polynomial.C (ω ^ ((i : ℕ) * (j : ℕ))) * Polynomial.X ^ (j : ℕ)

/-- The `m × m` folded Wronskian matrix of a family of univariate polynomials `p : Fin m → F[X]`,
with `(i, k)` entry `(p k).comp (C (ω ^ i) * X)`. -/
@[expose] noncomputable def foldedWronskianPolyMatrix (ω : F) {m : ℕ} (p : Fin m → F[X]) :
    Matrix (Fin m) (Fin m) F[X] :=
  Matrix.of fun i k => (p k).comp (Polynomial.C (ω ^ (i : ℕ)) * Polynomial.X)

/-! ### Polynomial scaling and coefficient helpers -/

private theorem coeff_comp_C_mul_X (p : F[X]) (c : F) (n : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff n = p.coeff n * c ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial k a =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · simp [Ne.symm h]

private theorem natDegree_comp_C_mul_X_le (p : F[X]) (c : F) :
    (p.comp (Polynomial.C c * Polynomial.X)).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
  rw [coeff_comp_C_mul_X, Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]

private theorem natDegree_lt_of_coeff_eq_zero {p : F[X]} {N : ℕ}
    (hp : p ≠ 0) (h : ∀ d, N ≤ d → p.coeff d = 0) : p.natDegree < N := by
  by_contra hle
  push Not at hle
  exact Polynomial.leadingCoeff_ne_zero.2 hp (h p.natDegree hle)

/-! ### Folded Wronskian non-vanishing and rank condensation -/

private theorem linearIndependent_update_sub_smul {m : ℕ} {p : Fin m → F[X]}
    (hp : LinearIndependent F p) {j k : Fin m} (hjk : j ≠ k) (c : F) :
    LinearIndependent F (Function.update p k (p k - c • p j)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hp ⊢
  intro g hg
  have hsum : ∑ i : Fin m, (g i - if i = j then g k * c else 0) • p i =
      ∑ i : Fin m, g i • Function.update p k (p k - c • p j) i := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ (fun i => g i • Function.update p k (p k - c • p j) i)
        (Finset.mem_univ k),
      Function.update_self, smul_sub, mul_smul]
    have hrest : ∑ i ∈ Finset.univ.erase k, g i • Function.update p k (p k - c • p j) i =
        ∑ i ∈ Finset.univ.erase k, g i • p i :=
      Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]
    abel
  have h0 := hp _ (hsum.trans hg)
  have hk0 : g k = 0 := by simpa [hjk.symm] using h0 k
  intro i
  simpa [hk0] using h0 i

private theorem det_foldedWronskianPolyMatrix_update_sub (ω : F) {m : ℕ} (p : Fin m → F[X])
    {j k : Fin m} (hjk : j ≠ k) (c : F) :
    (foldedWronskianPolyMatrix ω (Function.update p k (p k - c • p j))).det =
      (foldedWronskianPolyMatrix ω p).det := by
  classical
  have hcol : foldedWronskianPolyMatrix ω (Function.update p k (p k - c • p j)) =
      (foldedWronskianPolyMatrix ω p).updateCol k fun i =>
        foldedWronskianPolyMatrix ω p i k +
          (-Polynomial.C c) • foldedWronskianPolyMatrix ω p i j := by
    refine Matrix.ext fun i l => ?_
    by_cases hlk : l = k
    · subst hlk
      simp only [foldedWronskianPolyMatrix, Matrix.of_apply, Matrix.updateCol_self,
        Function.update_self, Polynomial.sub_comp, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
        Polynomial.C_comp, smul_eq_mul]
      rw [sub_eq_add_neg, neg_mul]
    · simp [foldedWronskianPolyMatrix, hlk]
  rw [hcol]
  exact Matrix.det_updateCol_add_smul_self _ hjk.symm (-Polynomial.C c)

private theorem det_foldedWronskianPolyMatrix_ne_zero_of_distinct_deg {N m : ℕ} {ω : F}
    (hω : Function.Injective (fun j : Fin N => ω ^ (j : ℕ)))
    {p : Fin m → F[X]} (hp_ne : ∀ k, p k ≠ 0) (hp_deg : ∀ k, (p k).natDegree < N)
    (hp_inj : Function.Injective fun k => (p k).natDegree) :
    (foldedWronskianPolyMatrix ω p).det ≠ 0 := by
  let d : Fin m → ℕ := fun k => (p k).natDegree
  set S := ∑ k : Fin m, d k
  have hcoeff :
      (foldedWronskianPolyMatrix ω p).det.coeff S =
        (∏ k : Fin m, (p k).leadingCoeff) *
          (Matrix.vandermonde (fun k : Fin m => ω ^ d k))ᵀ.det := by
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    have hterm : ∀ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ • ∏ k : Fin m, foldedWronskianPolyMatrix ω p (σ k) k).coeff S =
          (∏ k : Fin m, (p k).leadingCoeff) *
            (Equiv.Perm.sign σ • ∏ k : Fin m, (ω ^ d k) ^ (σ k : ℕ)) := by
      intro σ
      rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
        ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul,
        coeff_prod_sum_of_natDegree_le Finset.univ
          (fun k => foldedWronskianPolyMatrix ω p (σ k) k) d
          (fun k _ => natDegree_comp_C_mul_X_le (p k) (ω ^ (σ k : ℕ)))]
      have hprod :
          ∏ k : Fin m, (foldedWronskianPolyMatrix ω p (σ k) k).coeff (d k) =
            (∏ k : Fin m, (p k).leadingCoeff) * ∏ k : Fin m, (ω ^ d k) ^ (σ k : ℕ) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        simp only [foldedWronskianPolyMatrix, Matrix.of_apply, coeff_comp_C_mul_X,
          Polynomial.leadingCoeff, d]
        rw [← pow_mul, ← pow_mul, mul_comm (σ k : ℕ)]
      rw [hprod]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
  have hvan_ne : (Matrix.vandermonde (fun k : Fin m => ω ^ d k))ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    intro i j heq
    exact hp_inj (congrArg Fin.val (hω (a₁ := ⟨d i, hp_deg i⟩) (a₂ := ⟨d j, hp_deg j⟩) heq))
  have hlc_prod_ne : (∏ k : Fin m, (p k).leadingCoeff) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => Polynomial.leadingCoeff_ne_zero.2 (hp_ne k)
  intro h0
  exact mul_ne_zero hlc_prod_ne hvan_ne (by rw [← hcoeff, h0, Polynomial.coeff_zero])

/-- **Folded Wronskian determinant non-vanishing** (after [ForbesShpilka2012, ForbesShpilka2013]
and [ForbesGuruswami2015]). Over any field `F` of arbitrary characteristic, if `ω : F` has pairwise
distinct powers `ω ^ 0, …, ω ^ (N - 1)` and `p : Fin m → F[X]` are `F`-linearly independent
polynomials of degree `< N`, then the `m × m` folded Wronskian matrix
`((p k).comp (C (ω ^ i) * X))` has nonzero determinant in `F[X]`. -/
theorem det_foldedWronskianPolyMatrix_ne_zero {N m : ℕ} {ω : F}
    (hω : Function.Injective (fun j : Fin N => ω ^ (j : ℕ)))
    {p : Fin m → F[X]} (hp_li : LinearIndependent F p)
    (hp_deg : ∀ k, (p k).natDegree < N) :
    (foldedWronskianPolyMatrix ω p).det ≠ 0 := by
  classical
  suffices h : ∀ S : ℕ, ∀ p : Fin m → F[X], (∑ k, (p k).natDegree) = S →
      LinearIndependent F p → (∀ k, (p k).natDegree < N) →
      (foldedWronskianPolyMatrix ω p).det ≠ 0 from h _ p rfl hp_li hp_deg
  intro S
  induction S using Nat.strongRecOn with
  | ind S ih =>
    intro p hS hli hdeg
    by_cases hinj : Function.Injective fun k => (p k).natDegree
    · exact det_foldedWronskianPolyMatrix_ne_zero_of_distinct_deg hω hli.ne_zero hdeg hinj
    · unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨j, k, hdeq, hjk⟩ := hinj
      let c : F := (p k).leadingCoeff / (p j).leadingCoeff
      let p' : Fin m → F[X] := Function.update p k (p k - c • p j)
      have hli' : LinearIndependent F p' := linearIndependent_update_sub_smul hli hjk c
      have hlj : (p j).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 (hli.ne_zero j)
      have hc0 : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.2 (hli.ne_zero k)) hlj
      have hpk'_lt : (p' k).natDegree < (p k).natDegree := by
        have hdeg_eq : (p k).degree = (c • p j).degree := by
          rw [Polynomial.smul_eq_C_mul, Polynomial.degree_C_mul hc0,
            Polynomial.degree_eq_natDegree (hli.ne_zero k),
            Polynomial.degree_eq_natDegree (hli.ne_zero j), hdeq]
        have hlc_eq : (p k).leadingCoeff = (c • p j).leadingCoeff := by
          rw [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            div_mul_cancel₀ _ hlj]
        simpa only [p', Function.update_self] using
          Polynomial.natDegree_lt_natDegree (by simpa [p'] using hli'.ne_zero k)
            (Polynomial.degree_sub_lt_left hdeg_eq (hli.ne_zero k) hlc_eq)
      have hS' : (∑ i, (p' i).natDegree) < S := by
        rw [← hS, ← Finset.add_sum_erase _ (fun i => (p' i).natDegree) (Finset.mem_univ k),
          ← Finset.add_sum_erase _ (fun i => (p i).natDegree) (Finset.mem_univ k)]
        have hrest : ∑ i ∈ Finset.univ.erase k, (p' i).natDegree =
            ∑ i ∈ Finset.univ.erase k, (p i).natDegree :=
          Finset.sum_congr rfl fun i hi => by simp [p', Finset.ne_of_mem_erase hi]
        rw [hrest]
        omega
      have hdeg' : ∀ i, (p' i).natDegree < N := fun i => by
        by_cases hik : i = k
        · subst hik; exact hpk'_lt.trans (hdeg i)
        · simp [p', hik, hdeg i]
      rw [← det_foldedWronskianPolyMatrix_update_sub ω p hjk c]
      exact ih _ hS' p' rfl hli' hdeg'

/-- Multiplication of a submatrix of `foldedWronskianMatrix` with `M.map C` equals
`foldedWronskianPolyMatrix` applied to the column polynomials of `M`. -/
theorem foldedWronskianMatrix_submatrix_mul (ω : F) {r N m : ℕ} (hm : m ≤ r)
    (M : Matrix (Fin N) (Fin m) F) :
    (foldedWronskianMatrix ω r N).submatrix (Fin.castLE hm) id * M.map Polynomial.C =
      foldedWronskianPolyMatrix ω
        (fun k => ∑ j : Fin N, Polynomial.C (M j k) * Polynomial.X ^ (j : ℕ)) := by
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.map_apply,
    foldedWronskianMatrix, foldedWronskianPolyMatrix, Matrix.of_apply]
  rw [← Polynomial.coe_compRingHom_apply, map_sum]
  simp_rw [Polynomial.coe_compRingHom_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    mul_pow, ← Polynomial.C_pow, ← pow_mul]
  simp only [Fin.val_castLE]
  ring

/-- **The folded Wronskian matrix is a lossless rank condenser across all characteristics**
(after [ForbesShpilka2012, ForbesShpilka2013] and [ForbesGuruswami2015]). -/
theorem isLosslessRankCondenser_foldedWronskianMatrix {r N : ℕ} {ω : F}
    (hω : Function.Injective (fun j : Fin N => ω ^ (j : ℕ))) :
    IsLosslessRankCondenser (foldedWronskianMatrix ω r N) := by
  intro m hm M hM
  refine ⟨Fin.castLEEmb hm, ?_⟩
  change ((foldedWronskianMatrix ω r N).submatrix (Fin.castLE hm) id * M.map Polynomial.C).det ≠ 0
  rw [foldedWronskianMatrix_submatrix_mul ω hm M]
  let p : Fin m → F[X] := fun k => ∑ j : Fin N, Polynomial.C (M j k) * Polynomial.X ^ (j : ℕ)
  have hp_coeff : ∀ (k : Fin m) (j : Fin N), (p k).coeff (j : ℕ) = M j k := by
    intro k j
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      have hval : (j' : ℕ) ≠ (j : ℕ) := fun h => hj' (Fin.ext h)
      simp [hval.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hp_li : LinearIndependent F p := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine (Fintype.linearIndependent_iff.1 hM) g (funext fun j => ?_)
    have h0 := congrArg (fun q : F[X] => q.coeff (j : ℕ)) hg
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at h0
    simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hp_coeff] at h0
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
  have hp_deg : ∀ k : Fin m, (p k).natDegree < N := by
    intro k
    refine natDegree_lt_of_coeff_eq_zero (hp_li.ne_zero k) fun d hd => ?_
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun j _ => by
      have hne : d ≠ (j : ℕ) := ne_of_gt (j.isLt.trans_le hd)
      simp [hne]
  exact det_foldedWronskianPolyMatrix_ne_zero hω hp_li hp_deg

/-! ### Span preservation under transcendental folded-Wronskian evaluations -/

/-- Helper extracting the `m` linearly independent degree-`< N` coordinate polynomials from a
polynomial tuple `P : ι → F[X]` with respect to a basis `B` of its coefficient span `V`. -/
private theorem exists_basis_poly_decomp {ι : Type*} [Finite ι] {N : ℕ}
    (P : ι → F[X]) (hP : ∀ a, (P a).natDegree < N) :
    let V : Submodule F (ι → F) :=
      Submodule.span F (Set.range fun e : ℕ => fun a : ι => (P a).coeff e)
    ∃ p : Fin (Module.finrank F V) → F[X],
      LinearIndependent F p ∧
      (∀ k, (p k).natDegree < N) ∧
      (∀ a, P a = ∑ k, ((Module.finBasis F V k : ι → F) a) • p k) := by
  classical
  intro V
  let B := Module.finBasis F V
  let m := Module.finrank F V
  let c : ℕ → Fin m → F := fun e k =>
    B.repr ⟨fun a => (P a).coeff e, Submodule.subset_span ⟨e, rfl⟩⟩ k
  have hc_repr (e : ℕ) (a : ι) : (P a).coeff e = ∑ k : Fin m, c e k * (B k : ι → F) a := by
    have hval := congrArg (fun x : V => (x : ι → F) a)
      (B.sum_repr ⟨fun a => (P a).coeff e, Submodule.subset_span ⟨e, rfl⟩⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hval
    exact hval.symm
  let p : Fin m → F[X] := fun k => ∑ e ∈ Finset.range N, Polynomial.C (c e k) * Polynomial.X ^ e
  have hp_coeff (k : Fin m) (e : ℕ) (he : e < N) : (p k).coeff e = c e k := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single e]
    · simp
    · intro e' _ he'
      simp [he'.symm]
    · intro h
      exact absurd (Finset.mem_range.2 he) h
  have hp_coeff_ge (k : Fin m) (e : ℕ) (he : N ≤ e) : (p k).coeff e = 0 := by
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun e' he' => by
      have hne : e ≠ e' := ne_of_gt ((Finset.mem_range.1 he').trans_le he)
      simp [hne]
  have hp_li : LinearIndependent F p := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let φ : V →ₗ[F] F := B.constr F g
    have hφ_zero : ∀ x (hx : x ∈ V), φ ⟨x, hx⟩ = 0 := fun x hx =>
      Submodule.span_induction (p := fun y hy => φ ⟨y, hy⟩ = 0)
        (by
          rintro _ ⟨e, rfl⟩
          by_cases he : e < N
          · have hrepr := B.sum_repr ⟨fun a => (P a).coeff e, Submodule.subset_span ⟨e, rfl⟩⟩
            rw [← hrepr, map_sum]
            have h0 := congrArg (fun q : F[X] => q.coeff e) hg
            rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at h0
            simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hp_coeff _ e he] at h0
            simpa [φ, c, mul_comm] using h0
          · push Not at he
            have hzero : (⟨fun a => (P a).coeff e, Submodule.subset_span ⟨e, rfl⟩⟩ : V) = 0 := by
              ext a
              exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hP a).trans_le he)
            rw [hzero, map_zero])
        (map_zero φ)
        (fun y z hy hz h1 h2 => by
          change φ (⟨y, hy⟩ + ⟨z, hz⟩) = 0
          rw [map_add, h1, h2, add_zero])
        (fun s y hy h1 => by
          change φ (s • ⟨y, hy⟩) = 0
          rw [map_smul, h1, smul_zero]) hx
    intro k
    simpa [φ] using hφ_zero (B k : ι → F) (B k).property
  refine ⟨p, hp_li, fun k => natDegree_lt_of_coeff_eq_zero (hp_li.ne_zero k) (hp_coeff_ge k),
    fun a => ?_⟩
  ext e
  rw [Polynomial.finsetSum_coeff]
  by_cases he : e < N
  · rw [hc_repr e a]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hp_coeff k e he, mul_comm]
  · push Not at he
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hP a).trans_le he)]
    exact (Finset.sum_eq_zero fun k _ => by
      rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hp_coeff_ge k e he, mul_zero]).symm

/-- Over any field extension `emb : F →+* K` with an element `t : K` transcendental over `emb`,
evaluating a tuple of polynomials `P : ι → F[X]` (with `|ι| ≤ r` and every `(P a).natDegree < N`)
at the `r` folded-Wronskian points `ω ^ j * t` (`j : Fin r`) spans the exact same `K`-subspace of
`ι → K` as the embedded coefficient vectors of `P`. -/
theorem span_eval_foldedWronskian_eq {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (emb : F →+* K) {t : K} (ht : ∀ p : F[X], p ≠ 0 → Polynomial.eval₂ emb t p ≠ 0)
    {r N : ℕ} (hr : Fintype.card ι ≤ r) {ω : F}
    (hω : Function.Injective (fun j : Fin N => ω ^ (j : ℕ)))
    (P : ι → F[X]) (hP : ∀ a, (P a).natDegree < N) :
    Submodule.span K (Set.range fun j : Fin r =>
        fun a : ι => Polynomial.eval₂ emb (emb (ω ^ (j : ℕ)) * t) (P a)) =
      Submodule.span K (Set.range fun e : ℕ => fun a : ι => emb ((P a).coeff e)) := by
  classical
  have hle :
      Submodule.span K (Set.range fun j : Fin r =>
          fun a : ι => Polynomial.eval₂ emb (emb (ω ^ (j : ℕ)) * t) (P a)) ≤
        Submodule.span K (Set.range fun e : ℕ => fun a : ι => emb ((P a).coeff e)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have heq : (fun a : ι => Polynomial.eval₂ emb (emb (ω ^ (j : ℕ)) * t) (P a)) =
        ∑ e ∈ Finset.range N, ((emb (ω ^ (j : ℕ)) * t) ^ e) •
          (fun a : ι => emb ((P a).coeff e)) := by
      ext a
      rw [Polynomial.eval₂_eq_sum_range' emb (hP a)]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    change (fun a : ι => Polynomial.eval₂ emb (emb (ω ^ (j : ℕ)) * t) (P a)) ∈ _
    rw [heq]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  refine le_antisymm hle ?_
  let V : Submodule F (ι → F) :=
    Submodule.span F (Set.range fun e : ℕ => fun a : ι => (P a).coeff e)
  let B := Module.finBasis F V
  let m := Module.finrank F V
  have hm_le : m ≤ r := by
    have h1 : Module.finrank F V ≤ Module.finrank F (ι → F) := Submodule.finrank_le V
    rw [Module.finrank_pi] at h1
    exact h1.trans hr
  obtain ⟨p, hp_li, hp_deg, hP_decomp⟩ := exists_basis_poly_decomp P hP
  let ev : F[X] →+* K := Polynomial.eval₂RingHom emb t
  let A : Matrix (Fin m) (Fin m) K := (foldedWronskianPolyMatrix ω p).map ev
  have hA_det : A.det ≠ 0 := by
    have hmap : A.det = ev (foldedWronskianPolyMatrix ω p).det :=
      (RingHom.map_det ev (foldedWronskianPolyMatrix ω p)).symm
    rw [hmap]
    exact ht _ (det_foldedWronskianPolyMatrix_ne_zero hω hp_li hp_deg)
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hA_det)
  have hA_entry (i k : Fin m) :
      A i k = Polynomial.eval₂ emb (emb (ω ^ (i : ℕ)) * t) (p k) := by
    simp only [A, Matrix.map_apply, foldedWronskianPolyMatrix, Matrix.of_apply, ev,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_comp, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
  have hB_mem : ∀ k : Fin m, (fun a : ι => emb ((B k : ι → F) a)) ∈
      Submodule.span K (Set.range fun j : Fin r =>
        fun a : ι => Polynomial.eval₂ emb (emb (ω ^ (j : ℕ)) * t) (P a)) := fun k => by
    have hrecover : (fun a : ι => emb ((B k : ι → F) a)) = ∑ i : Fin m, A⁻¹ k i •
        (fun a : ι => Polynomial.eval₂ emb (emb (ω ^ (Fin.castLE hm_le i : ℕ)) * t) (P a)) := by
      ext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have heval_P (i : Fin m) :
          Polynomial.eval₂ emb (emb (ω ^ (Fin.castLE hm_le i : ℕ)) * t) (P a) =
            ∑ l : Fin m, A i l * emb ((B l : ι → F) a) := by
        rw [hP_decomp a]
        change Polynomial.eval₂RingHom emb (emb (ω ^ (Fin.castLE hm_le i : ℕ)) * t)
            (∑ l : Fin m, ((B l : ι → F) a) • p l) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun l _ => by
          simp only [Polynomial.coe_eval₂RingHom, Polynomial.smul_eq_C_mul, Polynomial.eval₂_mul,
            Polynomial.eval₂_C, Fin.val_castLE, hA_entry, mul_comm]
      simp_rw [heval_P, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner (l : Fin m) : ∑ i : Fin m, A⁻¹ k i * (A i l * emb ((B l : ι → F) a)) =
          (A⁻¹ * A) k l * emb ((B l : ι → F) a) := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hinner, hA_inv, Matrix.one_apply]
      simp
    rw [hrecover]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castLE hm_le i, rfl⟩)
  rw [Submodule.span_le]
  rintro _ ⟨e, rfl⟩
  let c : Fin m → F := B.repr ⟨fun a => (P a).coeff e, Submodule.subset_span ⟨e, rfl⟩⟩
  have hgen : (fun a : ι => emb ((P a).coeff e)) =
      ∑ k : Fin m, emb (c k) • (fun a : ι => emb ((B k : ι → F) a)) := by
    ext a
    have hval := congrArg (fun x : V => (x : ι → F) a)
      (B.sum_repr ⟨fun a => (P a).coeff e, Submodule.subset_span ⟨e, rfl⟩⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hval
    rw [← hval, map_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, c]
    rfl
  change (fun a : ι => emb ((P a).coeff e)) ∈ _
  rw [hgen]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hB_mem k)

/-! ### Existence of high-order elements across all characteristics -/

/-- Over any field of characteristic zero, `ω = 2` has pairwise distinct powers on `Fin N` for
every `N : ℕ`. -/
theorem injective_two_pow_of_charZero [CharZero F] (N : ℕ) :
    Function.Injective (fun j : Fin N => (2 : F) ^ (j : ℕ)) := by
  intro a b hab
  have hnat : ((2 ^ (a : ℕ) : ℕ) : F) = ((2 ^ (b : ℕ) : ℕ) : F) := by
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hab
  have hpow : (2 : ℕ) ^ (a : ℕ) = (2 : ℕ) ^ (b : ℕ) := Nat.cast_injective hnat
  exact Fin.ext (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow)

/-- Over any finite field `F` of arbitrary characteristic with `N < |F|`, a generator of `Fˣ`
has pairwise distinct powers on `Fin N`. -/
theorem exists_injective_pow_of_finite [Fintype F] {N : ℕ} (hN : N < Fintype.card F) :
    ∃ ω : F, Function.Injective (fun j : Fin N => ω ^ (j : ℕ)) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨(g : F), fun a b hab => ?_⟩
  have hord : orderOf g = Fintype.card F - 1 := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [Nat.card_eq_fintype_card, Fintype.card_units F] at h1
    exact h1
  have ha_lt : (a : ℕ) < orderOf g := by omega
  have hb_lt : (b : ℕ) < orderOf g := by omega
  have hg_pow : g ^ (a : ℕ) = g ^ (b : ℕ) := Units.ext (by simpa using hab)
  have hmod : (a : ℕ) % orderOf g = (b : ℕ) % orderOf g :=
    (pow_eq_pow_iff_modEq.1 hg_pow)
  rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
  exact Fin.ext hmod

end Cslib.Circuits.Arithmetic
