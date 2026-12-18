/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.FRD
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.SamplePre

import CslibFrontier.Crypto.Game.CloseTo
import Mathlib.FieldTheory.Finite.Basic

/-!
# Micciancio–Peikert (`MP12`) Gram–Schmidt Bounds, Trapdoor Extension, and Preimage Sampling

This module closes the exact Gram–Schmidt and preimage-sampling gaps left open in
`CslibFrontier.Crypto.Computational.LWE.Trapdoor.{Gadget,Basic,SamplePre}` for the
power-of-two Micciancio–Peikert lattice trapdoor construction ([MicciancioPeikert2012],
Sections 4–6):

1. **Exact Gram–Schmidt orthogonalization of `scalarBasis` and `gadgetBasis` (Proposition 4.2):**
   Because `scalarBasis w` is lower-bidiagonal with `2` on the diagonal and `-1` on the first
   subdiagonal, orthogonalizing its columns in **reverse order** (`scalarBasisColsRev w k =
   col (Fin.rev k)`) renders the basis upper-triangular with diagonal `2`, yielding the exact
   orthogonalization `gramSchmidt ℝ (scalarBasisColsRev w) k = 2 • e_{Fin.rev k}`
   (`gramSchmidt_scalarBasisColsRev`, norm `2` everywhere via
   `norm_gramSchmidt_scalarBasisColsRev`). The block-diagonal extension `gadgetBasisColsRev n w`
   satisfies `‖gramSchmidt ℝ (gadgetBasisColsRev n w) k‖ = 2` for every `k : Fin (n * w)`
   (`norm_gramSchmidt_gadgetBasisColsRev`). For comparison, the forward column order
   `scalarBasisCols w` (used in `SamplePre.lean`'s `gpvMPFullBasis`) satisfies the uniform bound
   `≤ √5` (`norm_gramSchmidt_gadgetBasisCols_le_sqrt_five`) and achieves `‖b*₀‖ = √5 > 2` for
   `w ≥ 2` (`norm_gramSchmidt_scalarBasisCols_zero_of_two_le`), proving that reverse column order
   is mathematically necessary for the sharp constant `2`.
2. **Trapdoor spectral norm `s₁(R)` and MP12 Lemma 5.3 Gram–Schmidt norm bounds:**
   Define `trapdoorSpectralNorm R` as the Euclidean `ℓ²` operator norm of `x ↦ R x`
   (`intMatrixCLM R`), and prove the Frobenius / entrywise bound
   `trapdoorSpectralNorm R ≤ √(|μ| * |κ|) * η_R` (`trapdoorSpectralNorm_le_of_entry_bound`).
   Define `mpFullBasis Abar R hH` by reversing the `n * w` gadget columns of `gpvMPFullBasis`
   (leaving the `mbar` correction columns `[I + R W; W]` last). Because `[R; I]` stretches
   Euclidean norms by at most `√(1 + s₁(R)²)` and `[I + R W; W] - [I; 0] = [R; I] W` lies in the
   real span of the first block, every Gram–Schmidt vector satisfies:
   * `‖gramSchmidt ℝ (mpFullBasis Abar R hH).vecs i‖ ≤ 2 * √(1 + s₁(R)²)` (first block) and `≤ 1`
     (second block), hence uniformly `≤ 2 * √(1 + s₁(R)²)` (`norm_gramSchmidt_mpFullBasis_le`) and
     `≤ 2 * √(1 + mbar * n * w * η_R²)` (`norm_gramSchmidt_mpFullBasis_le_of_entry_bound`).
   * For `SamplePre.lean`'s existing forward-ordered `gpvMPFullBasis`, the same argument yields
     `≤ √5 * √(1 + s₁(R)²)` (`norm_gramSchmidt_gpvMPFullBasis_le`) and
     `≤ √5 * √(1 + mbar * n * w * η_R²)` (`norm_gramSchmidt_gpvMPFullBasis_le_of_entry_bound`).
3. **Trapdoor extension (`extendTrapdoor`) and FRD tag switching:**
   * Appending arbitrary columns `A'` via `extendMatrixCols` extends any `H`-tag `G`-trapdoor `R`
     by zero rows `extendTrapdoor R = [R; 0]` (`isHTagTrapdoor_extendMatrixCols`) with **exact**
     spectral-norm preservation `trapdoorSpectralNorm (extendTrapdoor R) = trapdoorSpectralNorm R`
     (`trapdoorSpectralNorm_extendTrapdoor`).
   * Shifting a tagged matrix by `ΔH * G` shifts its tag additively
     (`tagSwitchMatrix_taggedMatrix`), and pairing with `FRD.frdMatrix_sub_isUnit` gives the
     standard ABE/IBE tag-partitioning property (`isHTagTrapdoor_frdTaggedMatrix`,
     `frdTaggedMatrix_self`).
4. **Unified MP12 preimage sampling soundness & statistical closeness (no `gsNorm` premise):**
   Combines `Regularity.closeTo_genTrap_fst_uniform`, `SamplePre`, and Lemma 5.3 so that the
   smoothing condition on `s` is stated purely in terms of `(n, mbar, w, η_R, ε)` (with zero
   unproved Gram–Schmidt norm hypothesis and pure `ℝ≥0` distance bounds). Packages a unified
   `MP12Trapdoor` interface with a clean adapter into `DualRegev.GPVTrapdoor`.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.scalarBasisCols`, `Cslib.Crypto.LWE.Trapdoor.scalarBasisColsRev`,
  `Cslib.Crypto.LWE.Trapdoor.gadgetBasisCols`, `Cslib.Crypto.LWE.Trapdoor.gadgetBasisColsRev`:
  Euclidean column embeddings of `scalarBasis` and `gadgetBasis`.
* `Cslib.Crypto.LWE.Trapdoor.intMatrixCLM`, `Cslib.Crypto.LWE.Trapdoor.trapdoorSpectralNorm`:
  Euclidean operator `x ↦ R x` and largest singular value `s₁(R)`.
* `Cslib.Crypto.LWE.Trapdoor.mpFullBasis`: full-rank `q`-ary kernel basis with reversed gadget
  columns achieving the sharp Lemma 5.3 constant `2`.
* `Cslib.Crypto.LWE.Trapdoor.extendMatrixCols`, `Cslib.Crypto.LWE.Trapdoor.extendTrapdoor`,
  `Cslib.Crypto.LWE.Trapdoor.tagSwitchMatrix`, `Cslib.Crypto.LWE.Trapdoor.frdTaggedMatrix`:
  trapdoor column extension and FRD tag switching.
* `Cslib.Crypto.LWE.Trapdoor.mp12SampleDBound`, `Cslib.Crypto.LWE.Trapdoor.mp12QuantBound`,
  `Cslib.Crypto.LWE.Trapdoor.mp12TruncationTail`, `Cslib.Crypto.LWE.Trapdoor.MP12Trapdoor`:
  `ℝ≥0` statistical closeness bounds and unified MP12 trapdoor bundle with `DualRegev.GPVTrapdoor`
  adapter (`MP12Trapdoor.toDualRegev`).

## Main results

* `Cslib.Crypto.LWE.Trapdoor.gramSchmidt_scalarBasisColsRev`,
  `Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_scalarBasisColsRev`,
  `Cslib.Crypto.LWE.Trapdoor.gramSchmidt_gadgetBasisColsRev`,
  `Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_gadgetBasisColsRev`: MP12 Proposition 4.2.
* `Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_mpFullBasis_le`,
  `Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_mpFullBasis_le_of_entry_bound`,
  `Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_gpvMPFullBasis_le`,
  `Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_gpvMPFullBasis_le_of_entry_bound`: MP12 Lemma 5.3.
* `Cslib.Crypto.LWE.Trapdoor.isHTagTrapdoor_extendMatrixCols`,
  `Cslib.Crypto.LWE.Trapdoor.trapdoorSpectralNorm_extendTrapdoor`,
  `Cslib.Crypto.LWE.Trapdoor.isHTagTrapdoor_frdTaggedMatrix`,
  `Cslib.Crypto.LWE.Trapdoor.frdTaggedMatrix_self`: extension and FRD tag-switching lemmas.
* `Cslib.Crypto.LWE.Trapdoor.mp12SamplePreIdeal_closeTo_cosetGaussian`,
  `Cslib.Crypto.LWE.Trapdoor.mp12SamplePreIdeal_closeTo_cosetGaussian_of_entry_bound`,
  `Cslib.Crypto.LWE.Trapdoor.gpvMPTrapdoorIdeal_publicMatrix_closeTo_uniform`,
  `Cslib.Crypto.LWE.Trapdoor.gpvMPTrapdoorIdeal_samplePre_closeTo_cosetGaussian_of_smoothing`,
  `Cslib.Crypto.LWE.Trapdoor.MP12Trapdoor.unified_soundness`: end-to-end sampling closeness and
  unified `DualRegev.GPVTrapdoor` soundness.

## References

* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Sections 4–6 (bibliographic metadata recorded in
  `references.bib` and `manual/sources.md`).
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open InnerProductSpace ProbabilityTheory Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev
open scoped BigOperators NNReal RealInnerProductSpace _root_.Matrix

/-! ### 1. Exact Gram–Schmidt orthogonalization of `scalarBasis` and `gadgetBasis` (Prop. 4.2) -/

section Proposition42

private theorem gramSchmidt_of_upperTriangular {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Fin N ≃ ι) (d : Fin N → ℝ) (hd : ∀ k, d k ≠ 0) (f : Fin N → EuclideanSpace ℝ ι)
    (htri : ∀ k : Fin N,
      f k - d k • EuclideanSpace.single (φ k) (1 : ℝ) ∈
        Submodule.span ℝ ((fun l => EuclideanSpace.single (φ l) (1 : ℝ)) '' Set.Iio k)) :
    ∀ k : Fin N, gramSchmidt ℝ f k = d k • EuclideanSpace.single (φ k) (1 : ℝ) := by
  let e : Fin N → EuclideanSpace ℝ ι := fun l => EuclideanSpace.single (φ l) (1 : ℝ)
  have hspan : ∀ k : Fin N, Submodule.span ℝ (f '' Set.Iio k) = Submodule.span ℝ (e '' Set.Iio k) :=
    fun k => by
      induction k using WellFoundedLT.induction with
      | _ k ih =>
        refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
        · rintro _ ⟨l, hlk, rfl⟩
          have hmem : f l - d l • e l ∈ Submodule.span ℝ (e '' Set.Iio k) :=
            Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hlk.le)) (htri l)
          have hlead : d l • e l ∈ Submodule.span ℝ (e '' Set.Iio k) :=
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hlk, rfl⟩)
          exact (sub_add_cancel (f l) (d l • e l)) ▸ Submodule.add_mem _ hmem hlead
        · rintro _ ⟨l, hlk, rfl⟩
          have hmem : f l - d l • e l ∈ Submodule.span ℝ (f '' Set.Iio k) :=
            Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hlk.le))
              ((ih l hlk).symm ▸ htri l)
          have hfl : f l ∈ Submodule.span ℝ (f '' Set.Iio k) :=
            Submodule.subset_span ⟨l, hlk, rfl⟩
          have hdl : d l • e l ∈ Submodule.span ℝ (f '' Set.Iio k) := by
            simpa only [sub_sub_cancel] using Submodule.sub_mem _ hfl hmem
          have he : (d l)⁻¹ • (d l • e l) ∈ Submodule.span ℝ (f '' Set.Iio k) :=
            Submodule.smul_mem _ _ hdl
          rwa [smul_smul, inv_mul_cancel₀ (hd l), one_smul] at he
  intro k
  symm
  refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
  · rw [hspan k, ← neg_sub]
    exact Submodule.neg_mem _ (htri k)
  · rw [hspan k, Submodule.mem_orthogonal']
    intro u hu
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx => by rw [inner_smul_right, hx, mul_zero]) hu
    rintro _ ⟨l, hlk, rfl⟩
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
    have hne : φ k ≠ φ l := fun h => hlk.ne (φ.injective h.symm)
    simp [e, hne]

/-- Forward-ordered columns of `scalarBasis w` embedded in `EuclideanSpace ℝ (Fin w)`. -/
@[expose] noncomputable def scalarBasisCols (w : ℕ) (j : Fin w) : EuclideanSpace ℝ (Fin w) :=
  gpvIntToEuclid (fun i => scalarBasis w i j)

/-- Reverse-ordered columns of `scalarBasis w` (`k ↦ col (Fin.rev k)`), in which `scalarBasis w`
is upper-triangular with diagonal `2` ([MicciancioPeikert2012], Proposition 4.2). -/
@[expose] noncomputable def scalarBasisColsRev (w : ℕ) (k : Fin w) : EuclideanSpace ℝ (Fin w) :=
  scalarBasisCols w (Fin.rev k)

/-- Forward-ordered columns of `gadgetBasis w` embedded in `EuclideanSpace ℝ (Fin n × Fin w)`. -/
@[expose] noncomputable def gadgetBasisCols (n w : ℕ) (k : Fin (n * w)) :
    EuclideanSpace ℝ (Fin n × Fin w) :=
  WithLp.toLp 2 (fun p => (gadgetBasis w p (finProdFinEquiv.symm k) : ℝ))

/-- Reverse-ordered columns of `gadgetBasis w` (`k ↦ col (finProdFinEquiv.symm (Fin.rev k))`),
in which `gadgetBasis w` is upper-triangular with diagonal `2`
([MicciancioPeikert2012], Proposition 4.2). -/
@[expose] noncomputable def gadgetBasisColsRev (n w : ℕ) (k : Fin (n * w)) :
    EuclideanSpace ℝ (Fin n × Fin w) :=
  gadgetBasisCols n w (Fin.rev k)

@[simp, scoped grind =] theorem scalarBasisCols_apply (w : ℕ) (j i : Fin w) :
    scalarBasisCols w j i = (scalarBasis w i j : ℝ) := rfl

@[simp, scoped grind =] theorem scalarBasisColsRev_apply (w : ℕ) (k i : Fin w) :
    scalarBasisColsRev w k i = (scalarBasis w i (Fin.rev k) : ℝ) := rfl

@[simp, scoped grind =] theorem gadgetBasisCols_apply (n w : ℕ) (k : Fin (n * w))
    (p : Fin n × Fin w) :
    gadgetBasisCols n w k p = (gadgetBasis w p (finProdFinEquiv.symm k) : ℝ) := rfl

@[simp, scoped grind =] theorem gadgetBasisColsRev_apply (n w : ℕ) (k : Fin (n * w))
    (p : Fin n × Fin w) :
    gadgetBasisColsRev n w k p = (gadgetBasis w p (finProdFinEquiv.symm (Fin.rev k)) : ℝ) := rfl

private theorem scalarBasisColsRev_sub_diag (w : ℕ) (j : Fin w) :
    scalarBasisColsRev w j - (2 : ℝ) • EuclideanSpace.single (Fin.rev j) 1 =
      if hr : (Fin.rev j).val + 1 < w then
        -(EuclideanSpace.single ⟨(Fin.rev j).val + 1, hr⟩ (1 : ℝ))
      else 0 := by
  set r : Fin w := Fin.rev j
  ext i
  by_cases hr : r.val + 1 < w
  · simp only [hr, ↓reduceDIte]
    let r' : Fin w := ⟨r.val + 1, hr⟩
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      scalarBasisColsRev_apply, scalarBasis, PiLp.single_apply, show Fin.rev j = r from rfl]
    by_cases hi1 : i = r
    · subst hi1
      have hne : r ≠ r' := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self _))
      simp [r', hne]
    · have hval1 : i.val ≠ r.val := fun h => hi1 (Fin.ext h)
      by_cases hi2 : i = r'
      · subst hi2
        simp [r', hi1]
      · have hval2 : i.val ≠ r.val + 1 := fun h => hi2 (Fin.ext h)
        simp [r', hi1, hi2, hval1, hval2]
  · simp only [hr, ↓reduceDIte]
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      scalarBasisColsRev_apply, scalarBasis, PiLp.single_apply, show Fin.rev j = r from rfl]
    by_cases hi1 : i = r
    · subst hi1
      simp
    · have hval1 : i.val ≠ r.val := fun h => hi1 (Fin.ext h)
      have hval2 : i.val ≠ r.val + 1 := fun h => hr (h ▸ i.isLt)
      simp [hi1, hval1, hval2]

/-- [MicciancioPeikert2012], Proposition 4.2 (scalar gadget basis `S_w`): the Gram–Schmidt
orthogonalization of the reverse-ordered columns of `scalarBasis w` is
`gramSchmidt ℝ (scalarBasisColsRev w) k = 2 • e_{Fin.rev k}`. -/
theorem gramSchmidt_scalarBasisColsRev (w : ℕ) (k : Fin w) :
    gramSchmidt ℝ (scalarBasisColsRev w) k = (2 : ℝ) • EuclideanSpace.single (Fin.rev k) 1 := by
  refine gramSchmidt_of_upperTriangular Fin.revPerm (fun _ => (2 : ℝ)) (fun _ => by norm_num)
    (scalarBasisColsRev w) (fun j => ?_) k
  change scalarBasisColsRev w j - (2 : ℝ) • EuclideanSpace.single (Fin.rev j) 1 ∈ _
  rw [scalarBasisColsRev_sub_diag]
  split_ifs with hr
  · let r' : Fin w := ⟨(Fin.rev j).val + 1, hr⟩
    let l : Fin w := Fin.rev r'
    have hlj : l < j := by
      have hrr' : Fin.rev j < r' := Fin.mk_lt_mk.2 (Nat.lt_succ_self _)
      simpa [l] using Fin.rev_lt_rev.2 hrr'
    have hrevl : (⟨(Fin.rev j).val + 1, hr⟩ : Fin w) = Fin.revPerm l := (Fin.rev_rev r').symm
    rw [hrevl]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨l, hlj, rfl⟩)
  · exact Submodule.zero_mem _

/-- [MicciancioPeikert2012], Proposition 4.2 (scalar norm): every Gram–Schmidt vector of
`scalarBasisColsRev w` has Euclidean norm exactly `2`. -/
@[simp, scoped grind =] theorem norm_gramSchmidt_scalarBasisColsRev (w : ℕ) (k : Fin w) :
    ‖gramSchmidt ℝ (scalarBasisColsRev w) k‖ = 2 := by
  rw [gramSchmidt_scalarBasisColsRev, norm_smul, PiLp.norm_single, Real.norm_eq_abs,
    Real.norm_eq_abs]
  norm_num

private theorem gadgetBasisColsRev_sub_diag (n w : ℕ) (j : Fin (n * w)) :
    let p : Fin n × Fin w := finProdFinEquiv.symm (Fin.rev j)
    gadgetBasisColsRev n w j - (2 : ℝ) • EuclideanSpace.single p 1 =
      if hr : p.2.val + 1 < w then
        -(EuclideanSpace.single (p.1, ⟨p.2.val + 1, hr⟩) (1 : ℝ))
      else 0 := by
  intro p
  ext q
  by_cases hq1 : q.1 = p.1
  · have hs := congrFun (congrArg WithLp.ofLp (scalarBasisColsRev_sub_diag w (Fin.rev p.2))) q.2
    simp only [Fin.rev_rev] at hs
    have hqp : (q = p) ↔ (q.2 = p.2) := by
      simp [Prod.ext_iff, hq1]
    split_ifs with hr
    · have hqp' : (q = (p.1, ⟨p.2.val + 1, hr⟩)) ↔ (q.2 = ⟨p.2.val + 1, hr⟩) := by
        simp [Prod.ext_iff, hq1]
      simpa [hr, hq1, hqp, hqp', PiLp.single_apply,
        show finProdFinEquiv.symm (Fin.rev j) = p from rfl] using hs
    · simpa [hr, hq1, hqp, PiLp.single_apply,
        show finProdFinEquiv.symm (Fin.rev j) = p from rfl] using hs
  · have hqp : q ≠ p := fun h => hq1 (congrArg Prod.fst h)
    split_ifs with hr
    · have hqp' : q ≠ (p.1, ⟨p.2.val + 1, hr⟩) := fun h => hq1 (by simpa using congrArg Prod.fst h)
      simp [hq1, hqp, hqp', show finProdFinEquiv.symm (Fin.rev j) = p from rfl]
    · simp [hq1, hqp, show finProdFinEquiv.symm (Fin.rev j) = p from rfl]

/-- [MicciancioPeikert2012], Proposition 4.2 (block-diagonal gadget basis `S = I_n ⊗ S_w`):
the Gram–Schmidt orthogonalization of `gadgetBasisColsRev n w` is
`2 • e_{finProdFinEquiv.symm (Fin.rev k)}`. -/
theorem gramSchmidt_gadgetBasisColsRev (n w : ℕ) (k : Fin (n * w)) :
    gramSchmidt ℝ (gadgetBasisColsRev n w) k =
      (2 : ℝ) • EuclideanSpace.single (finProdFinEquiv.symm (Fin.rev k)) 1 := by
  let φ : Fin (n * w) ≃ Fin n × Fin w := Fin.revPerm.trans finProdFinEquiv.symm
  refine gramSchmidt_of_upperTriangular φ (fun _ => (2 : ℝ)) (fun _ => by norm_num)
    (gadgetBasisColsRev n w) (fun j => ?_) k
  set p : Fin n × Fin w := φ j
  have hp_eq : finProdFinEquiv p = Fin.rev j := finProdFinEquiv.apply_symm_apply (Fin.rev j)
  have hsub := gadgetBasisColsRev_sub_diag n w j
  change gadgetBasisColsRev n w j - (2 : ℝ) • EuclideanSpace.single p 1 = _ at hsub
  change gadgetBasisColsRev n w j - (2 : ℝ) • EuclideanSpace.single p 1 ∈ _
  rw [hsub]
  split_ifs with hr
  · let p' : Fin n × Fin w := (p.1, ⟨p.2.val + 1, hr⟩)
    let l : Fin (n * w) := Fin.rev (finProdFinEquiv p')
    have hlt_rev : Fin.rev j < finProdFinEquiv p' := by
      rw [← hp_eq, Fin.lt_def]
      simp [finProdFinEquiv, p']
    have hlj : l < j := by
      simpa [l] using Fin.rev_lt_rev.2 hlt_rev
    have hφl : ((finProdFinEquiv.symm (Fin.rev j)).1,
        ⟨(finProdFinEquiv.symm (Fin.rev j)).2.val + 1, hr⟩) = φ l := by
      simp [φ, l, p', p]
    rw [hφl]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨l, hlj, rfl⟩)
  · exact Submodule.zero_mem _

/-- [MicciancioPeikert2012], Proposition 4.2 (block-diagonal norm): every Gram–Schmidt vector of
`gadgetBasisColsRev n w` has Euclidean norm exactly `2`. -/
@[simp, scoped grind =] theorem norm_gramSchmidt_gadgetBasisColsRev (n w : ℕ) (k : Fin (n * w)) :
    ‖gramSchmidt ℝ (gadgetBasisColsRev n w) k‖ = 2 := by
  rw [gramSchmidt_gadgetBasisColsRev, norm_smul, PiLp.norm_single, Real.norm_eq_abs,
    Real.norm_eq_abs]
  norm_num

/-- Every forward-ordered column of `gadgetBasis w` has Euclidean norm at most `√5`. -/
theorem norm_gadgetBasisCols_le_sqrt_five (n w : ℕ) (k : Fin (n * w)) :
    ‖gadgetBasisCols n w k‖ ≤ Real.sqrt 5 := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have h5 : ((∑ p : Fin n × Fin w, gadgetBasis w p (finProdFinEquiv.symm k) ^ 2 : ℤ) : ℝ) ≤ 5 := by
    exact_mod_cast sum_sq_gadgetBasis_col_le_five w (finProdFinEquiv.symm k)
  simpa [Real.norm_eq_abs, sq_abs] using h5

/-- Every Gram–Schmidt vector of forward-ordered `gadgetBasisCols n w` has norm at most `√5`. -/
theorem norm_gramSchmidt_gadgetBasisCols_le_sqrt_five (n w : ℕ) (k : Fin (n * w)) :
    ‖gramSchmidt ℝ (gadgetBasisCols n w) k‖ ≤ Real.sqrt 5 :=
  (norm_gramSchmidt_le ℝ (gadgetBasisCols n w) k).trans (norm_gadgetBasisCols_le_sqrt_five n w k)

/-- Sharpness contrast for forward vs reverse ordering of `scalarBasis w`: for `w ≥ 2`, the first
Gram–Schmidt vector in forward order has exact norm `√5` (strictly exceeding `2`). -/
theorem norm_gramSchmidt_scalarBasisCols_zero_of_two_le {w : ℕ} (hw : 2 ≤ w) :
    ‖gramSchmidt ℝ (scalarBasisCols w) ⟨0, by omega⟩‖ = Real.sqrt 5 := by
  let i₀ : Fin w := ⟨0, by omega⟩
  let i₁ : Fin w := ⟨1, by omega⟩
  have hgs0 : gramSchmidt ℝ (scalarBasisCols w) i₀ = scalarBasisCols w i₀ := by
    rw [gramSchmidt_def, Finset.sum_eq_zero, sub_zero]
    intro i hi
    exact (Nat.not_lt_zero i.val (Fin.lt_def.1 (Finset.mem_Iio.1 hi))).elim
  rw [hgs0, EuclideanSpace.norm_eq]
  congr 1
  have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  rw [Finset.sum_eq_add i₀ i₁ hne (fun i _ ⟨h0, h1⟩ => by
      have hv0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
      have hv1 : i.val ≠ 1 := fun h => h1 (Fin.ext h)
      simp [scalarBasisCols_apply, scalarBasis, hv0, hv1, i₀])
    (fun h => (h (Finset.mem_univ _)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [scalarBasisCols_apply, scalarBasis, i₀, i₁]
  norm_num

end Proposition42

/-! ### 2. Trapdoor spectral norm `s₁(R)` and Frobenius / entrywise bounds -/

section SpectralNorm

variable {μ κ : Type*} [Fintype μ] [Fintype κ]

/-- The real Euclidean linear operator `x ↦ R x` associated with an integer matrix
`R : Matrix μ κ ℤ`. -/
noncomputable def intMatrixCLM (R : Matrix μ κ ℤ) :
    EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ μ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (R.map (Int.cast : ℤ → ℝ) *ᵥ WithLp.ofLp x)
      map_add' := fun x y => by
        ext j
        simp [Matrix.mulVec_add]
      map_smul' := fun c x => by
        ext j
        simp [Matrix.mulVec_smul] }

@[simp, scoped grind =] theorem intMatrixCLM_apply (R : Matrix μ κ ℤ) (x : EuclideanSpace ℝ κ)
    (j : μ) :
    intMatrixCLM R x j = (R.map (Int.cast : ℤ → ℝ) *ᵥ WithLp.ofLp x) j := by
  simp [intMatrixCLM]

/-- Largest singular value (Euclidean `ℓ²` operator norm) `s₁(R) = sup_{‖x‖₂ ≤ 1} ‖R x‖₂` of an
integer matrix `R : Matrix μ κ ℤ` ([MicciancioPeikert2012], Section 2.1). -/
noncomputable def trapdoorSpectralNorm (R : Matrix μ κ ℤ) : ℝ :=
  ‖intMatrixCLM R‖

/-- Nonnegativity of `trapdoorSpectralNorm`. -/
theorem trapdoorSpectralNorm_nonneg (R : Matrix μ κ ℤ) : 0 ≤ trapdoorSpectralNorm R :=
  norm_nonneg _

scoped grind_pattern trapdoorSpectralNorm_nonneg => trapdoorSpectralNorm R

/-- Operator-norm inequality `‖R x‖₂ ≤ s₁(R) * ‖x‖₂`. -/
theorem norm_intMatrixCLM_le (R : Matrix μ κ ℤ) (x : EuclideanSpace ℝ κ) :
    ‖intMatrixCLM R x‖ ≤ trapdoorSpectralNorm R * ‖x‖ :=
  (intMatrixCLM R).le_opNorm x

/-- The spectral norm of the zero matrix is `0`. -/
@[simp, scoped grind =] theorem trapdoorSpectralNorm_zero :
    trapdoorSpectralNorm (0 : Matrix μ κ ℤ) = 0 := by
  rw [trapdoorSpectralNorm]
  have h0 : intMatrixCLM (0 : Matrix μ κ ℤ) = 0 := by
    ext x j
    simp [intMatrixCLM_apply]
  rw [h0, norm_zero]

/-- Frobenius upper bound on the spectral norm: `s₁(R) ≤ √(∑ j, ∑ p, (R j p) ^ 2)`. -/
theorem trapdoorSpectralNorm_le_frobenius (R : Matrix μ κ ℤ) :
    trapdoorSpectralNorm R ≤ Real.sqrt (∑ j : μ, ∑ p : κ, (R j p : ℝ) ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have hsq : ‖intMatrixCLM R x‖ ^ 2 ≤ (∑ j : μ, ∑ p : κ, (R j p : ℝ) ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Real.norm_eq_abs, sq_abs, intMatrixCLM_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => (R j p : ℝ)) (fun p => x p)
  have hrhs : (Real.sqrt (∑ j : μ, ∑ p : κ, (R j p : ℝ) ^ 2) * ‖x‖) ^ 2 =
      (∑ j : μ, ∑ p : κ, (R j p : ℝ) ^ 2) * ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [← hrhs] at hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).1 hsq

/-- Entrywise spectral-norm bound: if every entry of `R : Matrix μ κ ℤ` satisfies `|R j p| ≤ η_R`,
then `s₁(R) ^ 2 ≤ |μ| * |κ| * η_R ^ 2`. -/
theorem trapdoorSpectralNorm_sq_le_of_entry_bound (R : Matrix μ κ ℤ) {η_R : ℕ}
    (hR : ∀ j p, (R j p).natAbs ≤ η_R) :
    trapdoorSpectralNorm R ^ 2 ≤ (Fintype.card μ : ℝ) * (Fintype.card κ : ℝ) * (η_R : ℝ) ^ 2 := by
  have hfrob : ∑ j : μ, ∑ p : κ, (R j p : ℝ) ^ 2 ≤
      (Fintype.card μ : ℝ) * (Fintype.card κ : ℝ) * (η_R : ℝ) ^ 2 := by
    calc
      ∑ j : μ, ∑ p : κ, (R j p : ℝ) ^ 2
          ≤ ∑ _j : μ, ∑ _p : κ, (η_R : ℝ) ^ 2 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p _ => by
              have hle : |(R j p : ℝ)| ≤ (η_R : ℝ) := by
                have h1 : ((R j p).natAbs : ℝ) ≤ (η_R : ℝ) := by exact_mod_cast hR j p
                rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at h1
              rw [← sq_abs (R j p : ℝ)]
              exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = (Fintype.card μ : ℝ) * (Fintype.card κ : ℝ) * (η_R : ℝ) ^ 2 := by
            simp [mul_assoc]
  calc
    trapdoorSpectralNorm R ^ 2
        ≤ (Real.sqrt (∑ j : μ, ∑ p : κ, (R j p : ℝ) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (trapdoorSpectralNorm_nonneg R) (trapdoorSpectralNorm_le_frobenius R) 2
    _ = ∑ j : μ, ∑ p : κ, (R j p : ℝ) ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ (Fintype.card μ : ℝ) * (Fintype.card κ : ℝ) * (η_R : ℝ) ^ 2 := hfrob

/-- Entrywise spectral-norm bound: if `|R j p| ≤ η_R` for all `(j, p)`, then
`s₁(R) ≤ √(|μ| * |κ|) * η_R`. -/
theorem trapdoorSpectralNorm_le_of_entry_bound (R : Matrix μ κ ℤ) {η_R : ℕ}
    (hR : ∀ j p, (R j p).natAbs ≤ η_R) :
    trapdoorSpectralNorm R ≤
      Real.sqrt ((Fintype.card μ : ℝ) * (Fintype.card κ : ℝ)) * (η_R : ℝ) := by
  have hsq := trapdoorSpectralNorm_sq_le_of_entry_bound R hR
  have hrhs : (Real.sqrt ((Fintype.card μ : ℝ) * (Fintype.card κ : ℝ)) * (η_R : ℝ)) ^ 2 =
      (Fintype.card μ : ℝ) * (Fintype.card κ : ℝ) * (η_R : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [← hrhs] at hsq
  exact (pow_le_pow_iff_left₀ (trapdoorSpectralNorm_nonneg R) (by positivity) two_ne_zero).1 hsq

end SpectralNorm

/-! ### 3. Full kernel basis `mpFullBasis` and MP12 Lemma 5.3 Gram–Schmidt norm bounds -/

section Lemma53

private def mpIndexEquiv (n mbar w : ℕ) : Fin (mbar + n * w) ≃ Fin mbar ⊕ (Fin n × Fin w) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)

private def mpColEquiv (n mbar w : ℕ) : Fin (mbar + n * w) ≃ (Fin n × Fin w) ⊕ Fin mbar :=
  (finCongr (add_comm mbar (n * w))).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)))

/-- Column permutation reversing the first `n * w` gadget-basis columns of `gpvMPFullBasis` and
fixing the trailing `mbar` correction columns. -/
private def mpColPerm (n mbar w : ℕ) : Equiv.Perm (Fin (mbar + n * w)) :=
  (finCongr (add_comm mbar (n * w))).trans <|
    (finSumFinEquiv.symm.trans <|
      (Equiv.sumCongr Fin.revPerm (Equiv.refl (Fin mbar))).trans finSumFinEquiv).trans
        (finCongr (add_comm (n * w) mbar))

/-- Full-rank `q`-ary kernel basis `S_A = [R S_rev | I + R W; S_rev | W]` for
`gpvMPToDualRegevMatrix (taggedMatrix w Abar R H)`, obtained by reversing the `n * w` gadget
columns of `gpvMPFullBasis` so that the Gram–Schmidt orthogonalization of `S_rev` has exact norm
`2` ([MicciancioPeikert2012], Proposition 4.2 and Lemma 5.3). -/
noncomputable def mpFullBasis {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1) :
    GPVKernelBasis (gpvMPToDualRegevMatrix (taggedMatrix w Abar R H)) where
  vecs := (gpvMPFullBasis Abar R hH).vecs ∘ mpColPerm n mbar w
  linearIndependent :=
    (gpvMPFullBasis Abar R hH).linearIndependent.comp _ (mpColPerm n mbar w).injective
  span_eq := by
    rw [Set.range_comp, (mpColPerm n mbar w).range_eq_univ, Set.image_univ]
    exact (gpvMPFullBasis Abar R hH).span_eq

private noncomputable def liftLinearMap {n mbar w : ℕ}
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) :
    EuclideanSpace ℝ (Fin n × Fin w) →ₗ[ℝ] EuclideanSpace ℝ (Fin (mbar + n * w)) where
  toFun x := WithLp.toLp 2 fun i =>
    match mpIndexEquiv n mbar w i with
    | Sum.inl j => intMatrixCLM R x j
    | Sum.inr p => x p
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    cases mpIndexEquiv n mbar w i with
    | inl j => simp [map_add]
    | inr p => simp
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases mpIndexEquiv n mbar w i with
    | inl j => simp [map_smul]
    | inr p => simp

private theorem norm_liftLinearMap_sq {n mbar w : ℕ}
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (x : EuclideanSpace ℝ (Fin n × Fin w)) :
    ‖liftLinearMap R x‖ ^ 2 = ‖intMatrixCLM R x‖ ^ 2 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [← (mpIndexEquiv n mbar w).symm.sum_comp]
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [liftLinearMap]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp [liftLinearMap]

private theorem norm_liftLinearMap_le {n mbar w : ℕ}
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ) (x : EuclideanSpace ℝ (Fin n × Fin w)) :
    ‖liftLinearMap R x‖ ≤ Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * ‖x‖ := by
  have hsq : ‖liftLinearMap R x‖ ^ 2 ≤ (1 + trapdoorSpectralNorm R ^ 2) * ‖x‖ ^ 2 := by
    rw [norm_liftLinearMap_sq]
    have h1 : ‖intMatrixCLM R x‖ ^ 2 ≤ trapdoorSpectralNorm R ^ 2 * ‖x‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_intMatrixCLM_le R x) 2
      rwa [mul_pow] at this
    linarith
  have hrhs : (Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * ‖x‖) ^ 2 =
      (1 + trapdoorSpectralNorm R ^ 2) * ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [← hrhs] at hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

private theorem norm_gramSchmidt_le_of_sub_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (g : Fin k → E) (j : Fin k) {u : E}
    (hdiff : u - g j ∈ Submodule.span ℝ (g '' Set.Iio j)) :
    ‖gramSchmidt ℝ g j‖ ≤ ‖u‖ := by
  set W := Submodule.span ℝ (g '' Set.Iio j)
  have : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ (Set.Finite.image _ (Set.toFinite _))
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hsub : Wᗮ.starProjection u - u ∈ W := by
    have heq : Wᗮ.starProjection u - u = -W.starProjection u := by
      calc
        Wᗮ.starProjection u - u
            = Wᗮ.starProjection u - (W.starProjection u + Wᗮ.starProjection u) := by
              rw [Submodule.starProjection_add_starProjection_orthogonal (K := W) u]
        _ = -W.starProjection u := by abel
    exact heq ▸ W.neg_mem (Submodule.starProjection_apply_mem W u)
  have hmem : Wᗮ.starProjection u - g j ∈ W := by
    have heq : Wᗮ.starProjection u - g j = (Wᗮ.starProjection u - u) + (u - g j) := by abel
    exact heq ▸ W.add_mem hsub hdiff
  have hproj : gramSchmidt ℝ g j = Wᗮ.starProjection u :=
    (eq_gramSchmidt_of_sub_mem_of_mem_orthogonal hmem
      (Submodule.starProjection_apply_mem _ _)).symm
  exact hproj ▸ Wᗮ.norm_starProjection_apply_le u

private theorem span_gadgetBasisCols_eq_top (n w : ℕ) :
    Submodule.span ℝ (Set.range (gadgetBasisCols n w)) = ⊤ := by
  have hrev_li : LinearIndependent ℝ (gadgetBasisColsRev n w) := by
    rw [← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ),
      det_gram_eq_prod_norm_gramSchmidt_sq]
    simp only [RCLike.ofReal_real_eq_id, id_eq, norm_gramSchmidt_gadgetBasisColsRev]
    positivity
  have hli : LinearIndependent ℝ (gadgetBasisCols n w) := by
    have hcomp : gadgetBasisCols n w = gadgetBasisColsRev n w ∘ Fin.rev := by
      funext k
      simp [gadgetBasisColsRev]
    rw [hcomp]
    exact hrev_li.comp Fin.rev Fin.rev_injective
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_span_eq_card hli, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]

private theorem gpvMPFullBasis_vec_inl {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (k : Fin (n * w)) :
    (gpvMPFullBasis Abar R hH).vecs (Fin.castAdd mbar k |>.cast (add_comm (n * w) mbar)) =
      liftLinearMap R (gadgetBasisCols n w k) := by
  ext i
  rw [gpvMPFullBasis_vecs]
  have hcol : mpColEquiv n mbar w ((Fin.castAdd mbar k).cast (add_comm (n * w) mbar)) =
      Sum.inl (finProdFinEquiv.symm k) := by
    simp [mpColEquiv]
  change ((Matrix.fromCols (extendedGadgetBasis w R) _ : Matrix _ _ ℤ)
    (mpIndexEquiv n mbar w i) (mpColEquiv n mbar w _) : ℝ) = _
  rw [hcol]
  cases hidx : mpIndexEquiv n mbar w i with
  | inl j =>
    simp only [Matrix.fromCols_apply_inl, extendedGadgetBasis_eq_fromRows,
      Matrix.fromRows_apply_inl, Matrix.mul_apply, liftLinearMap, LinearMap.coe_mk,
      AddHom.coe_mk, hidx, intMatrixCLM_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      gadgetBasisCols_apply, Int.cast_sum, Int.cast_mul]
  | inr p =>
    simp only [Matrix.fromCols_apply_inl, extendedGadgetBasis_eq_fromRows,
      Matrix.fromRows_apply_inr, liftLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hidx,
      gadgetBasisCols_apply]

private theorem gpvMPFullBasis_vec_inr {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (j : Fin mbar) :
    let W := gadgetDecompMatrix w (-(Hinv * Abar))
    (gpvMPFullBasis Abar R hH).vecs (Fin.natAdd (n * w) j |>.cast (add_comm (n * w) mbar)) =
      EuclideanSpace.single ((mpIndexEquiv n mbar w).symm (Sum.inl j)) 1 +
        liftLinearMap R (WithLp.toLp 2 fun p => (W p j : ℝ)) := by
  intro W
  ext i
  rw [gpvMPFullBasis_vecs]
  have hcol : mpColEquiv n mbar w ((Fin.natAdd (n * w) j).cast (add_comm (n * w) mbar)) =
      Sum.inr j := by
    simp [mpColEquiv]
  change ((Matrix.fromCols (extendedGadgetBasis w R) _ : Matrix _ _ ℤ)
    (mpIndexEquiv n mbar w i) (mpColEquiv n mbar w _) : ℝ) = _
  rw [hcol]
  simp only [PiLp.add_apply, PiLp.single_apply]
  cases hidx : mpIndexEquiv n mbar w i with
  | inl r =>
    have heq_iff : i = (mpIndexEquiv n mbar w).symm (Sum.inl j) ↔ r = j := by
      constructor
      · intro h
        have := congrArg (mpIndexEquiv n mbar w) h
        simpa [hidx] using this
      · intro h
        subst h
        exact ((mpIndexEquiv n mbar w).eq_symm_apply).2 hidx
    simp only [Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.add_apply,
      Matrix.one_apply, Matrix.mul_apply, liftLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hidx,
      intMatrixCLM_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_add, Int.cast_sum,
      Int.cast_mul, heq_iff, W]
    by_cases hrj : r = j <;> simp [hrj]
  | inr p =>
    have hne : i ≠ (mpIndexEquiv n mbar w).symm (Sum.inl j) := by
      intro h
      have := congrArg (mpIndexEquiv n mbar w) h
      simp [hidx] at this
    simp only [Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inr, liftLinearMap,
      LinearMap.coe_mk, AddHom.coe_mk, hidx, hne, ↓reduceIte, zero_add, W]

private theorem norm_gramSchmidt_block_fst_le {n mbar w : ℕ}
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (b : Fin (mbar + n * w) → EuclideanSpace ℝ (Fin (mbar + n * w)))
    (f : Fin (n * w) → EuclideanSpace ℝ (Fin n × Fin w))
    (hfst : ∀ k : Fin (n * w),
      b ((Fin.castAdd mbar k).cast (add_comm (n * w) mbar)) = liftLinearMap R (f k))
    (i : Fin (mbar + n * w)) (hi : i.val < n * w) :
    ‖gramSchmidt ℝ b i‖ ≤
      Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * ‖gramSchmidt ℝ f ⟨i.val, hi⟩‖ := by
  let emb : Fin (n * w) → Fin (mbar + n * w) := fun k =>
    (Fin.castAdd mbar k).cast (add_comm (n * w) mbar)
  have hemb_mono : StrictMono emb := fun _ _ h => h
  have hemb_low : IsLowerSet (Set.range emb) := by
    rintro _ a ha ⟨k, rfl⟩
    exact ⟨⟨a.val, lt_of_le_of_lt ha k.isLt⟩, Fin.ext rfl⟩
  have hbi : gramSchmidt ℝ b i = gramSchmidt ℝ (liftLinearMap R ∘ f) ⟨i.val, hi⟩ := by
    have hi_eq : i = emb ⟨i.val, hi⟩ := Fin.ext rfl
    conv_lhs => rw [hi_eq]
    rw [← gramSchmidt_comp (𝕜 := ℝ) b hemb_mono hemb_low ⟨i.val, hi⟩]
    congr 1
    exact funext hfst
  rw [hbi]
  have hdiff : liftLinearMap R (gramSchmidt ℝ f ⟨i.val, hi⟩) - (liftLinearMap R ∘ f) ⟨i.val, hi⟩ ∈
      Submodule.span ℝ ((liftLinearMap R ∘ f) '' Set.Iio ⟨i.val, hi⟩) := by
    change liftLinearMap R (gramSchmidt ℝ f ⟨i.val, hi⟩) - liftLinearMap R (f ⟨i.val, hi⟩) ∈ _
    rw [← map_sub]
    have h1 := Submodule.mem_map_of_mem (f := liftLinearMap R)
      (gramSchmidt_sub_mem_span_Iio ℝ f ⟨i.val, hi⟩)
    rwa [Submodule.map_span, ← Set.image_comp] at h1
  exact (norm_gramSchmidt_le_of_sub_mem (liftLinearMap R ∘ f) ⟨i.val, hi⟩ hdiff).trans
    (norm_liftLinearMap_le R _)

private theorem norm_gramSchmidt_block_snd_le_one {n mbar w : ℕ}
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (b : Fin (mbar + n * w) → EuclideanSpace ℝ (Fin (mbar + n * w)))
    (f : Fin (n * w) → EuclideanSpace ℝ (Fin n × Fin w))
    (hf_span : Submodule.span ℝ (Set.range f) = ⊤)
    (hfst : ∀ k : Fin (n * w),
      b ((Fin.castAdd mbar k).cast (add_comm (n * w) mbar)) = liftLinearMap R (f k))
    (i : Fin (mbar + n * w)) (hi : n * w ≤ i.val)
    (e_u : EuclideanSpace ℝ (Fin (mbar + n * w))) (he_norm : ‖e_u‖ = 1)
    (w_vec : EuclideanSpace ℝ (Fin n × Fin w)) (hbi : b i = e_u + liftLinearMap R w_vec) :
    ‖gramSchmidt ℝ b i‖ ≤ 1 := by
  have hw_mem : liftLinearMap R w_vec ∈ Submodule.span ℝ (b '' Set.Iio i) := by
    have hw_top : w_vec ∈ Submodule.span ℝ (Set.range f) := hf_span.symm ▸ Submodule.mem_top
    have hmap := Submodule.mem_map_of_mem (f := liftLinearMap R) hw_top
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨(Fin.castAdd mbar k).cast (add_comm (n * w) mbar), ?_, hfst k⟩
    exact Fin.lt_def.2 (lt_of_lt_of_le k.isLt hi)
  have hdiff : e_u - b i ∈ Submodule.span ℝ (b '' Set.Iio i) := by
    rw [hbi, sub_add_cancel_left]
    exact Submodule.neg_mem _ hw_mem
  exact (norm_gramSchmidt_le_of_sub_mem b i hdiff).trans he_norm.le

private theorem mpColPerm_fst {n mbar w : ℕ} (k : Fin (n * w)) :
    mpColPerm n mbar w ((Fin.castAdd mbar k).cast (add_comm (n * w) mbar)) =
      (Fin.castAdd mbar (Fin.rev k)).cast (add_comm (n * w) mbar) := by
  simp [mpColPerm]

private theorem mpColPerm_snd {n mbar w : ℕ} (j : Fin mbar) :
    mpColPerm n mbar w ((Fin.natAdd (n * w) j).cast (add_comm (n * w) mbar)) =
      (Fin.natAdd (n * w) j).cast (add_comm (n * w) mbar) := by
  simp [mpColPerm]

/-- First-block Gram–Schmidt bound for `mpFullBasis` ([MicciancioPeikert2012], Lemma 5.3):
for every gadget-block index `i < n * w`,
`‖gramSchmidt ℝ (mpFullBasis Abar R hH).vecs i‖ ≤ 2 * √(1 + s₁(R)²)`. -/
theorem norm_gramSchmidt_mpFullBasis_fst_le {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (i : Fin (mbar + n * w)) (hi : i.val < n * w) :
    ‖gramSchmidt ℝ (mpFullBasis Abar R hH).vecs i‖ ≤
      2 * Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) := by
  have h := norm_gramSchmidt_block_fst_le R (mpFullBasis Abar R hH).vecs (gadgetBasisColsRev n w)
    (fun k => by
      change (gpvMPFullBasis Abar R hH).vecs (mpColPerm n mbar w _) = _
      rw [mpColPerm_fst, gpvMPFullBasis_vec_inl]
      rfl) i hi
  rw [norm_gramSchmidt_gadgetBasisColsRev] at h
  linarith

/-- Second-block Gram–Schmidt bound for `mpFullBasis` ([MicciancioPeikert2012], Lemma 5.3):
for every correction-block index `n * w ≤ i`,
`‖gramSchmidt ℝ (mpFullBasis Abar R hH).vecs i‖ ≤ 1`. -/
theorem norm_gramSchmidt_mpFullBasis_snd_le {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (i : Fin (mbar + n * w)) (hi : n * w ≤ i.val) :
    ‖gramSchmidt ℝ (mpFullBasis Abar R hH).vecs i‖ ≤ 1 := by
  let j : Fin mbar := ⟨i.val - n * w, by omega⟩
  have hi_eq : i = (Fin.natAdd (n * w) j).cast (add_comm (n * w) mbar) :=
    Fin.ext (by
      simp only [Fin.val_cast, Fin.val_natAdd, j]
      omega)
  have hf_span : Submodule.span ℝ (Set.range (gadgetBasisColsRev n w)) = ⊤ := by
    have hrange : Set.range (gadgetBasisColsRev n w) = Set.range (gadgetBasisCols n w) := by
      change Set.range (gadgetBasisCols n w ∘ Fin.rev) = _
      rw [Set.range_comp, Fin.rev_surjective.range_eq, Set.image_univ]
    rw [hrange]
    exact span_gadgetBasisCols_eq_top n w
  have hnorm1 : ‖EuclideanSpace.single ((mpIndexEquiv n mbar w).symm (Sum.inl j)) (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  refine norm_gramSchmidt_block_snd_le_one R (mpFullBasis Abar R hH).vecs (gadgetBasisColsRev n w)
    hf_span (fun k => by
      change (gpvMPFullBasis Abar R hH).vecs (mpColPerm n mbar w _) = _
      rw [mpColPerm_fst, gpvMPFullBasis_vec_inl]
      rfl) i hi (EuclideanSpace.single ((mpIndexEquiv n mbar w).symm (Sum.inl j)) 1)
    hnorm1
    (WithLp.toLp 2 fun p => (gadgetDecompMatrix w (-(Hinv * Abar)) p j : ℝ)) ?_
  rw [hi_eq]
  change (gpvMPFullBasis Abar R hH).vecs (mpColPerm n mbar w _) = _
  rw [mpColPerm_snd]
  exact gpvMPFullBasis_vec_inr Abar R hH j

/-- **[MicciancioPeikert2012], Lemma 5.3 (exact spectral-norm form):** every Gram–Schmidt vector
of `mpFullBasis Abar R hH` satisfies `‖b*ᵢ‖ ≤ 2 * √(1 + s₁(R)²)`. -/
theorem norm_gramSchmidt_mpFullBasis_le {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (i : Fin (mbar + n * w)) :
    ‖gramSchmidt ℝ (mpFullBasis Abar R hH).vecs i‖ ≤
      2 * Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) := by
  by_cases hi : i.val < n * w
  · exact norm_gramSchmidt_mpFullBasis_fst_le Abar R hH i hi
  · refine (norm_gramSchmidt_mpFullBasis_snd_le Abar R hH i (not_lt.1 hi)).trans ?_
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) :=
      Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (trapdoorSpectralNorm R)])
    linarith

/-- **[MicciancioPeikert2012], Lemma 5.3 (entrywise bound corollary):** if `|R j p| ≤ η_R` for all
entries of `R`, then every Gram–Schmidt vector of `mpFullBasis Abar R hH` satisfies
`‖b*ᵢ‖ ≤ 2 * √(1 + mbar * n * w * η_R²)`. -/
theorem norm_gramSchmidt_mpFullBasis_le_of_entry_bound {n mbar w η_R : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (hR : ∀ j p, (R j p).natAbs ≤ η_R) (i : Fin (mbar + n * w)) :
    ‖gramSchmidt ℝ (mpFullBasis Abar R hH).vecs i‖ ≤
      2 * Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (η_R : ℝ) ^ 2) := by
  refine (norm_gramSchmidt_mpFullBasis_le Abar R hH i).trans ?_
  have hsp := trapdoorSpectralNorm_sq_le_of_entry_bound R hR
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hsp
  have hle : 1 + trapdoorSpectralNorm R ^ 2 ≤
      1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (η_R : ℝ) ^ 2 := by
    linarith
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by norm_num)

/-- Second-block Gram–Schmidt bound for `SamplePre.lean`'s forward-ordered `gpvMPFullBasis`:
for every correction-block index `n * w ≤ i`,
`‖gramSchmidt ℝ (gpvMPFullBasis Abar R hH).vecs i‖ ≤ 1`. -/
theorem norm_gramSchmidt_gpvMPFullBasis_snd_le {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (i : Fin (mbar + n * w)) (hi : n * w ≤ i.val) :
    ‖gramSchmidt ℝ (gpvMPFullBasis Abar R hH).vecs i‖ ≤ 1 := by
  let j : Fin mbar := ⟨i.val - n * w, by omega⟩
  have hi_eq : i = (Fin.natAdd (n * w) j).cast (add_comm (n * w) mbar) :=
    Fin.ext (by
      simp only [Fin.val_cast, Fin.val_natAdd, j]
      omega)
  have hnorm1 : ‖EuclideanSpace.single ((mpIndexEquiv n mbar w).symm (Sum.inl j)) (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  refine norm_gramSchmidt_block_snd_le_one R (gpvMPFullBasis Abar R hH).vecs (gadgetBasisCols n w)
    (span_gadgetBasisCols_eq_top n w) (gpvMPFullBasis_vec_inl Abar R hH) i hi
    (EuclideanSpace.single ((mpIndexEquiv n mbar w).symm (Sum.inl j)) 1)
    hnorm1
    (WithLp.toLp 2 fun p => (gadgetDecompMatrix w (-(Hinv * Abar)) p j : ℝ)) ?_
  rw [hi_eq]
  exact gpvMPFullBasis_vec_inr Abar R hH j

/-- Lemma 5.3 Gram–Schmidt norm bound directly on `SamplePre.lean`'s forward-ordered
`gpvMPFullBasis`: `‖b*ᵢ‖ ≤ √5 * √(1 + s₁(R)²)`. -/
theorem norm_gramSchmidt_gpvMPFullBasis_le {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (i : Fin (mbar + n * w)) :
    ‖gramSchmidt ℝ (gpvMPFullBasis Abar R hH).vecs i‖ ≤
      Real.sqrt 5 * Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) := by
  by_cases hi : i.val < n * w
  · have h := norm_gramSchmidt_block_fst_le R (gpvMPFullBasis Abar R hH).vecs (gadgetBasisCols n w)
      (gpvMPFullBasis_vec_inl Abar R hH) i hi
    calc
      ‖gramSchmidt ℝ (gpvMPFullBasis Abar R hH).vecs i‖
          ≤ Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) *
              ‖gramSchmidt ℝ (gadgetBasisCols n w) ⟨i.val, hi⟩‖ := h
      _ ≤ Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * Real.sqrt 5 :=
            mul_le_mul_of_nonneg_left
              (norm_gramSchmidt_gadgetBasisCols_le_sqrt_five n w _) (Real.sqrt_nonneg _)
      _ = Real.sqrt 5 * Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) := mul_comm _ _
  · refine (norm_gramSchmidt_gpvMPFullBasis_snd_le Abar R hH i (not_lt.1 hi)).trans ?_
    have h1 : (1 : ℝ) ≤ Real.sqrt 5 := Real.one_le_sqrt.2 (by norm_num)
    have h2 : (1 : ℝ) ≤ Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) :=
      Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (trapdoorSpectralNorm R)])
    nlinarith

/-- Concrete entrywise Gram–Schmidt bound on `gpvMPFullBasis`: if `|R j p| ≤ η_R`, then
`‖b*ᵢ‖ ≤ √5 * √(1 + mbar * n * w * η_R²)`. -/
theorem norm_gramSchmidt_gpvMPFullBasis_le_of_entry_bound {n mbar w η_R : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (hR : ∀ j p, (R j p).natAbs ≤ η_R) (i : Fin (mbar + n * w)) :
    ‖gramSchmidt ℝ (gpvMPFullBasis Abar R hH).vecs i‖ ≤
      Real.sqrt 5 * Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (η_R : ℝ) ^ 2) := by
  refine (norm_gramSchmidt_gpvMPFullBasis_le Abar R hH i).trans ?_
  have hsp := trapdoorSpectralNorm_sq_le_of_entry_bound R hR
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hsp
  have hle : 1 + trapdoorSpectralNorm R ^ 2 ≤
      1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (η_R : ℝ) ^ 2 := by
    linarith
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)

end Lemma53

/-! ### 4. Trapdoor extension (`[A | A']`) and FRD tag switching -/

section ExtensionAndTagSwitching

variable {ι μ μ' : Type*}

/-- Horizontal trapdoor-matrix extension: insert an arbitrary additional column block `A'` beside
the left block of `A = [Abar | A₁]` to form `[[Abar | A'] | A₁]`. -/
@[expose] def extendMatrixCols {w : ℕ}
    (A : Matrix ι (μ ⊕ (ι × Fin w)) (ZMod (2 ^ w)))
    (A' : Matrix ι μ' (ZMod (2 ^ w))) :
    Matrix ι ((μ ⊕ μ') ⊕ (ι × Fin w)) (ZMod (2 ^ w)) :=
  Matrix.fromCols (Matrix.fromCols A.toCols₁ A') A.toCols₂

/-- Zero-row trapdoor extension `R_ext = [R; 0]` corresponding to `extendMatrixCols`. -/
@[expose] def extendTrapdoor {w : ℕ} (R : Matrix μ (ι × Fin w) ℤ) :
    Matrix (μ ⊕ μ') (ι × Fin w) ℤ :=
  Matrix.fromRows R 0

/-- Extending `A` with arbitrary columns `A'` and extending `R` with zero rows preserves the
product `A * [R; I]` identically. -/
theorem extendMatrixCols_mul_extendTrapdoor (w : ℕ) [Fintype ι] [DecidableEq ι]
    [Fintype μ] [Fintype μ']
    (A : Matrix ι (μ ⊕ (ι × Fin w)) (ZMod (2 ^ w)))
    (A' : Matrix ι μ' (ZMod (2 ^ w)))
    (R : Matrix μ (ι × Fin w) ℤ) :
    extendMatrixCols A A' *
        (trapdoorTransform (extendTrapdoor (μ' := μ') R)).map (Int.cast : ℤ → ZMod (2 ^ w)) =
      A * (trapdoorTransform R).map (Int.cast : ℤ → ZMod (2 ^ w)) := by
  have hA : A = Matrix.fromCols A.toCols₁ A.toCols₂ := by simp
  conv_rhs => rw [hA]
  rw [extendMatrixCols, trapdoorTransform_map_intCast, trapdoorTransform_map_intCast,
    Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows, extendTrapdoor,
    Matrix.fromRows_map, Matrix.map_zero _ Int.cast_zero, Matrix.fromCols_mul_fromRows,
    Matrix.mul_zero, add_zero]

/-- **Trapdoor extension lemma**: if `R` is an `H`-tag `G`-trapdoor for `A`, then
`extendTrapdoor R = [R; 0]` is an `H`-tag `G`-trapdoor for `extendMatrixCols A A'`, for any
additional column block `A'`. -/
theorem isHTagTrapdoor_extendMatrixCols (w : ℕ) [Fintype ι] [DecidableEq ι]
    [Fintype μ] [Fintype μ']
    {A : Matrix ι (μ ⊕ (ι × Fin w)) (ZMod (2 ^ w))}
    {R : Matrix μ (ι × Fin w) ℤ} {H : Matrix ι ι (ZMod (2 ^ w))}
    (h : IsHTagTrapdoor w A R H) (A' : Matrix ι μ' (ZMod (2 ^ w))) :
    IsHTagTrapdoor w (extendMatrixCols A A') (extendTrapdoor (μ' := μ') R) H :=
  ⟨(extendMatrixCols_mul_extendTrapdoor w A A' R).trans h.1, h.2⟩

/-- Entrywise norm preservation under `extendTrapdoor`. -/
theorem natAbs_extendTrapdoor_le {w B : ℕ} {R : Matrix μ (ι × Fin w) ℤ}
    (hR : ∀ j p, (R j p).natAbs ≤ B) (j : μ ⊕ μ') (p : ι × Fin w) :
    (extendTrapdoor (μ' := μ') R j p).natAbs ≤ B := by
  cases j with
  | inl j => exact hR j p
  | inr j' => simp [extendTrapdoor]

/-- Exact spectral-norm preservation under `extendTrapdoor`: appending zero rows preserves `s₁(R)`
with zero quality loss. -/
@[simp, scoped grind =] theorem trapdoorSpectralNorm_extendTrapdoor {w : ℕ}
    [Fintype ι] [Fintype μ] [Fintype μ']
    (R : Matrix μ (ι × Fin w) ℤ) :
    trapdoorSpectralNorm (extendTrapdoor (μ' := μ') R) = trapdoorSpectralNorm R := by
  have hnorm (x : EuclideanSpace ℝ (ι × Fin w)) :
      ‖intMatrixCLM (extendTrapdoor (μ' := μ') R) x‖ = ‖intMatrixCLM R x‖ := by
    have hsq : ‖intMatrixCLM (extendTrapdoor (μ' := μ') R) x‖ ^ 2 = ‖intMatrixCLM R x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have h0 : ∑ j' : μ', ‖intMatrixCLM (extendTrapdoor (μ' := μ') R) x (Sum.inr j')‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j' _ => by
          simp [intMatrixCLM_apply, extendTrapdoor, Matrix.mulVec, dotProduct]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [intMatrixCLM_apply, extendTrapdoor, Matrix.mulVec, dotProduct]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (trapdoorSpectralNorm_nonneg R) fun x => ?_
    rw [hnorm]
    exact norm_intMatrixCLM_le R x
  · refine ContinuousLinearMap.opNorm_le_bound _
      (trapdoorSpectralNorm_nonneg (extendTrapdoor (μ' := μ') R)) fun x => ?_
    rw [← hnorm]
    exact norm_intMatrixCLM_le (extendTrapdoor (μ' := μ') R) x

/-- Shift the right block of `A = [Abar | A₁]` by adding `ΔH * G`. -/
@[expose] def tagSwitchMatrix (w : ℕ) [Fintype ι] [DecidableEq ι]
    (A : Matrix ι (μ ⊕ (ι × Fin w)) (ZMod (2 ^ w)))
    (ΔH : Matrix ι ι (ZMod (2 ^ w))) :
    Matrix ι (μ ⊕ (ι × Fin w)) (ZMod (2 ^ w)) :=
  Matrix.fromCols A.toCols₁ (A.toCols₂ + ΔH * gadgetMatrix w)

/-- Adding `ΔH * G` to the right block of `taggedMatrix w Abar R H₀` produces
`taggedMatrix w Abar R (H₀ + ΔH)`. -/
@[simp, scoped grind =] theorem tagSwitchMatrix_taggedMatrix (w : ℕ) [Fintype ι] [DecidableEq ι]
    [Fintype μ]
    (Abar : Matrix ι μ (ZMod (2 ^ w))) (R : Matrix μ (ι × Fin w) ℤ)
    (H₀ ΔH : Matrix ι ι (ZMod (2 ^ w))) :
    tagSwitchMatrix w (taggedMatrix w Abar R H₀) ΔH = taggedMatrix w Abar R (H₀ + ΔH) := by
  ext i c
  cases c with
  | inl j => simp [tagSwitchMatrix, taggedMatrix]
  | inr p =>
    simp only [tagSwitchMatrix, taggedMatrix, taggedRightBlock, Matrix.toCols₂_fromCols,
      Matrix.fromCols_apply_inr, Matrix.add_apply, Matrix.sub_apply, Matrix.add_mul]
    abel

/-- **Tag-switching lemma**: shifting `taggedMatrix w Abar R H₀` by `ΔH * G` yields an
`(H₀ + ΔH)`-tag `G`-trapdoor whenever `H₀ + ΔH` is invertible. -/
theorem isHTagTrapdoor_tagSwitchMatrix (w : ℕ) [Fintype ι] [DecidableEq ι] [Fintype μ]
    (Abar : Matrix ι μ (ZMod (2 ^ w))) (R : Matrix μ (ι × Fin w) ℤ)
    {H₀ ΔH : Matrix ι ι (ZMod (2 ^ w))} (hunit : IsUnit (H₀ + ΔH)) :
    IsHTagTrapdoor w (tagSwitchMatrix w (taggedMatrix w Abar R H₀) ΔH) R (H₀ + ΔH) := by
  rw [tagSwitchMatrix_taggedMatrix]
  exact isHTagTrapdoor_taggedMatrix w Abar R hunit

/-- FRD-partitioned matrix `A_u = [Abar | (H(u) - H(u₀)) G - Abar R]` for identity/attribute tag
`u` relative to challenge tag `u₀` ([MicciancioPeikert2012], Section 6.3). -/
@[expose] noncomputable def frdTaggedMatrix (w : ℕ) (f : Polynomial (ZMod 2)) {n : ℕ} [Fintype μ]
    (Abar : Matrix (Fin n) μ (ZMod (2 ^ w))) (R : Matrix μ (Fin n × Fin w) ℤ)
    (u₀ u : Fin n → ZMod 2) :
    Matrix (Fin n) (μ ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) :=
  taggedMatrix w Abar R (frdMatrix w f u - frdMatrix w f u₀)

/-- `frdTaggedMatrix` is obtained from the master matrix `[Abar | -H(u₀) G - Abar R]` by adding
`H(u) * G` to the right block. -/
theorem frdTaggedMatrix_eq_tagSwitch (w : ℕ) (f : Polynomial (ZMod 2)) {n : ℕ} [Fintype μ]
    (Abar : Matrix (Fin n) μ (ZMod (2 ^ w))) (R : Matrix μ (Fin n × Fin w) ℤ)
    (u₀ u : Fin n → ZMod 2) :
    frdTaggedMatrix w f Abar R u₀ u =
      tagSwitchMatrix w (taggedMatrix w Abar R (-frdMatrix w f u₀)) (frdMatrix w f u) := by
  rw [tagSwitchMatrix_taggedMatrix, frdTaggedMatrix, neg_add_eq_sub]

/-- At the challenge tag `u = u₀`, the gadget term vanishes: `A_{u₀} = [Abar | -Abar R]`. -/
@[simp, scoped grind =] theorem frdTaggedMatrix_self (w : ℕ) (f : Polynomial (ZMod 2)) {n : ℕ}
    [Fintype μ]
    (Abar : Matrix (Fin n) μ (ZMod (2 ^ w))) (R : Matrix μ (Fin n × Fin w) ℤ)
    (u₀ : Fin n → ZMod 2) :
    frdTaggedMatrix w f Abar R u₀ u₀ = taggedMatrix w Abar R 0 := by
  rw [frdTaggedMatrix, sub_self]

/-- **FRD tag-switching trapdoor theorem**: for any irreducible degree-`n` polynomial `f` over
`ZMod 2` and any tag `u ≠ u₀`, `R` is an invertible `(H(u) - H(u₀))`-tag `G`-trapdoor for
`frdTaggedMatrix w f Abar R u₀ u`. -/
theorem isHTagTrapdoor_frdTaggedMatrix (w : ℕ) {n : ℕ} [Fintype μ] {f : Polynomial (ZMod 2)}
    (hirr : Irreducible f) (hn : f.natDegree = n)
    (Abar : Matrix (Fin n) μ (ZMod (2 ^ w))) (R : Matrix μ (Fin n × Fin w) ℤ)
    {u₀ u : Fin n → ZMod 2} (huv : u ≠ u₀) :
    IsHTagTrapdoor w (frdTaggedMatrix w f Abar R u₀ u) R (frdMatrix w f u - frdMatrix w f u₀) :=
  isHTagTrapdoor_taggedMatrix w Abar R (frdMatrix_sub_isUnit hirr hn huv)

end ExtensionAndTagSwitching

/-! ### 5. Unified MP12 preimage sampling soundness, closeness, and `DualRegev` integration -/

section PreimageSampling

/-- Nonnegative `SampleD` statistical distance bound `1 - ((1 - ε) / (1 + ε)) ^ m` in `ℝ≥0`. -/
@[expose] noncomputable def mp12SampleDBound (m : ℕ) (ε : ℝ) : ℝ≥0 :=
  Real.toNNReal (1 - ((1 - ε) / (1 + ε)) ^ m)

/-- Nonnegative quantization error bound `(2 * bound + 1) ^ m / N` in `ℝ≥0`. -/
@[expose] noncomputable def mp12QuantBound (m bound N : ℕ) : ℝ≥0 :=
  ((2 * bound + 1 : ℕ) : ℝ≥0) ^ m / (N : ℝ≥0)

/-- Nonnegative truncation tail probability of `gpvSamplePreIdeal` outside `[-bound, bound]^m`
in `ℝ≥0`. -/
noncomputable def mp12TruncationTail {n m w : ℕ} {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) (bound : ℕ) : ℝ≥0 :=
  ((gpvSamplePreIdeal T s hs t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ bound}ᶜ).toNNReal

/-- Explicit real value of `mp12SampleDBound m ε` for `0 < ε < 1`. -/
theorem coe_mp12SampleDBound {m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (mp12SampleDBound m ε : ℝ) = 1 - ((1 - ε) / (1 + ε)) ^ m := by
  have hle : ((1 - ε) / (1 + ε)) ^ m ≤ 1 :=
    pow_le_one₀ (div_nonneg (by linarith) (by linarith))
      ((div_le_one (by linarith)).2 (by linarith))
  exact Real.coe_toNNReal _ (sub_nonneg.2 hle)

/-- `mp12SampleDBound m ε` is strictly less than `1` whenever `0 < ε < 1`. -/
theorem mp12SampleDBound_lt_one (m : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    mp12SampleDBound m ε < 1 := by
  rw [← NNReal.coe_lt_coe, coe_mp12SampleDBound hε0 hε1, NNReal.coe_one]
  have hpos : 0 < ((1 - ε) / (1 + ε)) ^ m := pow_pos (div_pos (by linarith) (by linarith)) m
  linarith

private theorem smoothing_div_le_of_gs_bound {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {vecs : Fin m → E} (hli : LinearIndependent ℝ vecs)
    {s M ε : ℝ} (hMpos : 0 < M) (hs : M * ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s)
    (hgs : ∀ i : Fin m, ‖gramSchmidt ℝ vecs i‖ ≤ M) (i : Fin m) :
    ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s / ‖gramSchmidt ℝ vecs i‖ := by
  have hgi_pos : 0 < ‖gramSchmidt ℝ vecs i‖ := norm_pos_iff.2 (gramSchmidt_ne_zero i hli)
  have hη0 : 0 ≤ ZLattice.smoothingParameter ZLattice.intLatticeReal ε :=
    ZLattice.smoothingParameter_nonneg _ _
  calc
    ZLattice.smoothingParameter ZLattice.intLatticeReal ε
        ≤ s / M := (le_div_iff₀' hMpos).2 hs
    _ ≤ s / ‖gramSchmidt ℝ vecs i‖ :=
          div_le_div_of_nonneg_left (le_trans (mul_nonneg hMpos.le hη0) hs) hgi_pos (hgs i)

/-- **MP12 untrimmed preimage syndrome correctness:** every vector `e` in the support of
`gpvSamplePreIdeal (mpFullBasis Abar R hH) s hs (gpvMPInvertSyndrome Hinv R u)` satisfies
`eᵀ · A = u` (in `DualRegev` orientation). -/
theorem mp12SamplePreIdeal_syndrome_eq {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (s : ℝ) (hs : 0 < s) (u : Fin n → ZMod (2 ^ w)) {e : Fin (mbar + n * w) → ℤ}
    (he : e ∈ (gpvSamplePreIdeal (mpFullBasis Abar R hH) s hs
      (gpvMPInvertSyndrome Hinv R u)).support) :
    castVector w e ᵥ* gpvMPToDualRegevMatrix (taggedMatrix w Abar R H) = u := by
  refine gpvSamplePreIdeal_syndrome_eq (mpFullBasis Abar R hH) s hs ?_ he
  have hvec : castVector w (gpvMPInvertSyndrome Hinv R u) ᵥ*
      gpvMPToDualRegevMatrix (taggedMatrix w Abar R H) =
      taggedMatrix w Abar R H *ᵥ (fun c => (invertSyndrome w Hinv R u c : ZMod (2 ^ w))) := by
    ext i
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, gpvMPToDualRegevMatrix, castVector,
      gpvMPInvertSyndrome]
    simpa [mul_comm, mpIndexEquiv] using (mpIndexEquiv n mbar w).sum_comp
      (fun c => (invertSyndrome w Hinv R u c : ZMod (2 ^ w)) * taggedMatrix w Abar R H i c)
  rw [hvec]
  exact taggedMatrix_mulVec_invertSyndrome w Abar R hH u

/-- **MP12 untrimmed preimage sampling closeness (spectral-norm form, zero `gsNorm` premise):**
using `mpFullBasis Abar R hH` (Lemma 5.3 constant `2`), whenever
`2 * √(1 + s₁(R)²) * η_ε(ℤ) ≤ s`, `gpvSamplePreIdeal` is within `mp12SampleDBound (mbar + n * w) ε`
of the exact coset discrete Gaussian `gpvCosetGaussian`. -/
theorem mp12SamplePreIdeal_closeTo_cosetGaussian {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsmooth : 2 * Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s)
    (u : Fin n → ZMod (2 ^ w)) :
    let T := mpFullBasis Abar R hH
    let t := gpvMPInvertSyndrome Hinv R u
    CloseTo (gpvSamplePreIdeal T s hs t)
      (gpvCosetGaussian (gpvMPToDualRegevMatrix (taggedMatrix w Abar R H)) s hs t)
      (mp12SampleDBound (mbar + n * w) ε) := by
  intro T t
  have hMpos : 0 < 2 * Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) :=
    mul_pos (by norm_num) (Real.sqrt_pos.2 (by positivity))
  have hη := smoothing_div_le_of_gs_bound T.linearIndependent hMpos hsmooth
    (norm_gramSchmidt_mpFullBasis_le Abar R hH)
  have h := gpvSamplePreIdeal_closeTo_cosetGaussian T s hs ε hε0 hε1 hη t
  exact h

/-- **MP12 untrimmed preimage sampling closeness (concrete entrywise form, zero `gsNorm` premise):**
purely in terms of `(n, mbar, w, η_R, ε)` whenever `|R j p| ≤ η_R` and
`2 * √(1 + mbar * n * w * η_R²) * η_ε(ℤ) ≤ s`. -/
theorem mp12SamplePreIdeal_closeTo_cosetGaussian_of_entry_bound {n mbar w η_R : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (hR : ∀ j p, (R j p).natAbs ≤ η_R)
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsmooth : 2 * Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (η_R : ℝ) ^ 2) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s)
    (u : Fin n → ZMod (2 ^ w)) :
    let T := mpFullBasis Abar R hH
    let t := gpvMPInvertSyndrome Hinv R u
    CloseTo (gpvSamplePreIdeal T s hs t)
      (gpvCosetGaussian (gpvMPToDualRegevMatrix (taggedMatrix w Abar R H)) s hs t)
      (mp12SampleDBound (mbar + n * w) ε) := by
  intro T t
  have hMpos : 0 < 2 * Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (η_R : ℝ) ^ 2) :=
    mul_pos (by norm_num) (Real.sqrt_pos.2 (by positivity))
  have hη := smoothing_div_le_of_gs_bound T.linearIndependent hMpos hsmooth
    (norm_gramSchmidt_mpFullBasis_le_of_entry_bound Abar R hH hR)
  have h := gpvSamplePreIdeal_closeTo_cosetGaussian T s hs ε hε0 hε1 hη t
  exact h

/-- Pure `ℝ≥0` distinguishing-advantage bound for `mpFullBasis` preimage sampling against any
boolean distinguisher `D`. -/
theorem mp12SamplePreIdeal_advantage_le {n mbar w η_R : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (hR : ∀ j p, (R j p).natAbs ≤ η_R)
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsmooth : 2 * Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (η_R : ℝ) ^ 2) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s)
    (u : Fin n → ZMod (2 ^ w)) (D : (Fin (mbar + n * w) → ℤ) → Game) :
    let T := mpFullBasis Abar R hH
    let t := gpvMPInvertSyndrome Hinv R u
    Game.advantage ((gpvSamplePreIdeal T s hs t).bind D)
      ((gpvCosetGaussian (gpvMPToDualRegevMatrix (taggedMatrix w Abar R H)) s hs t).bind D) ≤
      mp12SampleDBound (mbar + n * w) ε :=
  Game.advantage_bind_le_of_closeTo
    (mp12SamplePreIdeal_closeTo_cosetGaussian_of_entry_bound Abar R hH hR s hs ε hε0 hε1 hsmooth u)
    D

private def mpDualRegevMatrixEquiv (n mbar w : ℕ) :
    Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) ≃
      Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w)) where
  toFun := gpvMPToDualRegevMatrix
  invFun M j c := M ((mpIndexEquiv n mbar w).symm c) j
  left_inv A := by
    ext j c
    change A j (mpIndexEquiv n mbar w ((mpIndexEquiv n mbar w).symm c)) = A j c
    simp
  right_inv M := by
    ext i j
    change M ((mpIndexEquiv n mbar w).symm (mpIndexEquiv n mbar w i)) j = M i j
    simp

/-- **Regularity bridge to `DualRegev` orientation:** for every `1 ≤ η_R`, the public matrix of
`gpvMPTrapdoorIdeal` is within `lhlBound n mbar w` of the uniform distribution on
`Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w))`. -/
theorem gpvMPTrapdoorIdeal_publicMatrix_closeTo_uniform (n mbar w η_R bound N : ℕ)
    (hN : 0 < N) (s : ℝ) (hs : 0 < s) (hη : 1 ≤ η_R) :
    CloseTo
      ((ProbComp.eval (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).trapGen).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w))))
      (lhlBound n mbar w) := by
  have hreg := (closeTo_genTrap_fst_uniform n mbar w hη 1).map (mpDualRegevMatrixEquiv n mbar w)
  rw [PMF.uniformOfFintype_map_equiv] at hreg
  convert hreg using 1
  simp only [gpvMPTrapdoorIdeal_trapGen, genTrap, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, mpDualRegevMatrixEquiv, untaggedMatrix]
  rfl

/-- **End-to-end `gpvMPTrapdoorIdeal` preimage closeness (zero `gsNorm` premise, pure `ℝ≥0`):**
eliminates the unproved `hη` Gram–Schmidt norm hypothesis of
`gpvMPTrapdoorIdeal_samplePre_closeTo_cosetGaussian` using our Lemma 5.3 bound
`√5 * √(1 + mbar * n * w * η_R²)` on `gpvMPFullBasis`. -/
theorem gpvMPTrapdoorIdeal_samplePre_closeTo_cosetGaussian_of_smoothing
    (n mbar w η_R bound N : ℕ) (hN : 0 < N) (s : ℝ) (hs : 0 < s)
    (hbound : max 1 (n * w * η_R) ≤ bound)
    {A : Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w))}
    {Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))}
    {R : Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    (hkeys : (A, ⟨Abar, R⟩) ∈
      (ProbComp.eval (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).trapGen).support)
    (u : Fin n → ZMod (2 ^ w)) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsmooth : Real.sqrt 5 * Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (η_R : ℝ) ^ 2) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s) :
    let t := gpvMPInvertSyndrome (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) R u
    let T := gpvMPFullBasis Abar R (mul_one _)
    CloseTo
      (ProbComp.eval ((gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).samplePre ⟨Abar, R⟩ u))
      (gpvCosetGaussian A s hs t)
      (mp12QuantBound (mbar + n * w) bound N +
        mp12TruncationTail T s hs t bound +
        mp12SampleDBound (mbar + n * w) ε) := by
  intro t T
  have hR : ∀ j p, (R j p).natAbs ≤ η_R :=
    ((mem_support_gpvMPTrapdoorIdeal_trapGen_iff n mbar w η_R bound N hN s hs A ⟨Abar, R⟩).1
      hkeys).1
  have hMpos : 0 < Real.sqrt 5 * Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (η_R : ℝ) ^ 2) :=
    mul_pos (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 (by positivity))
  have hη := smoothing_div_le_of_gs_bound T.linearIndependent hMpos hsmooth
    (norm_gramSchmidt_gpvMPFullBasis_le_of_entry_bound Abar R (mul_one _) hR)
  have h := gpvMPTrapdoorIdeal_samplePre_closeTo_cosetGaussian n mbar w η_R bound N hN s hs
    hbound hkeys u ε hε0 hε1 hη
  dsimp only at h
  have hquant : ENNReal.ofReal (((2 * bound + 1 : ℕ) ^ (mbar + n * w) : ℝ) / (N : ℝ)) =
      (mp12QuantBound (mbar + n * w) bound N : ℝ≥0) := by
    rw [mp12QuantBound, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hN),
      ENNReal.coe_div (Nat.cast_ne_zero.2 hN.ne'), ← Nat.cast_pow, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
    push_cast
    rfl
  have htail_le :
      (gpvSamplePreIdeal T s hs t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ bound}ᶜ ≤ 1 := by
    calc (gpvSamplePreIdeal T s hs t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ bound}ᶜ
        ≤ (gpvSamplePreIdeal T s hs t).toOuterMeasure Set.univ :=
          (gpvSamplePreIdeal T s hs t).toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
  have htail : (gpvSamplePreIdeal T s hs t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ bound}ᶜ =
      (mp12TruncationTail T s hs t bound : ℝ≥0) :=
    (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top htail_le)).symm
  have hsd : ENNReal.ofReal (1 - ((1 - ε) / (1 + ε)) ^ (mbar + n * w)) =
      (mp12SampleDBound (mbar + n * w) ε : ℝ≥0) := rfl
  change CloseTo _ (gpvCosetGaussian A s hs t)
    (ENNReal.ofReal (((2 * bound + 1 : ℕ) ^ (mbar + n * w) : ℝ) / (N : ℝ)) +
      (gpvSamplePreIdeal T s hs t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ bound}ᶜ +
      ENNReal.ofReal (1 - ((1 - ε) / (1 + ε)) ^ (mbar + n * w))) at h
  rw [hquant, htail, hsd, ← ENNReal.coe_add, ← ENNReal.coe_add] at h
  exact h

/-- Unified Micciancio–Peikert trapdoor configuration bundling parameters `(n, mbar, w,
trapdoorBound, bound, N, s)` for clean adaptation into `DualRegev.GPVTrapdoor` (usable directly by
`GPVIBE`, `GPVSignature`, and ABE-style constructions). -/
structure MP12Trapdoor (n mbar w : ℕ) where
  /-- Centered-binomial trapdoor entry bound `η_R`. -/
  trapdoorBound : ℕ
  /-- Coordinatewise `ℓ_∞` truncation bound on sampled preimages. -/
  bound : ℕ
  /-- Finite-table quantization precision `N`. -/
  quantPrecision : ℕ
  /-- Positivity of quantization precision. -/
  quantPrecision_pos : 0 < quantPrecision
  /-- Discrete-Gaussian sampling width `s`. -/
  width : ℝ
  /-- Positivity of sampling width. -/
  width_pos : 0 < width

/-- Canonical adapter from `MP12Trapdoor` to `DualRegev.GPVTrapdoor`. -/
noncomputable def MP12Trapdoor.toDualRegev {n mbar w : ℕ} (P : MP12Trapdoor n mbar w) :
    DualRegev.GPVTrapdoor n (mbar + n * w) w (GPVMPTrapdoorData n mbar w) :=
  gpvMPTrapdoorIdeal n mbar w P.trapdoorBound P.bound P.quantPrecision P.quantPrecision_pos P.width
    P.width_pos

/-- **Unified MP12 trapdoor soundness theorem**: for any `P : MP12Trapdoor n mbar w` with
`1 ≤ P.trapdoorBound`, `max 1 (n * w * P.trapdoorBound) ≤ P.bound`, and
`√5 * √(1 + mbar * n * w * P.trapdoorBound²) * η_ε(ℤ) ≤ P.width`, `P.toDualRegev` simultaneously
satisfies:
1. public-matrix regularity within `lhlBound n mbar w` of uniform;
2. `DualRegev.GPVTrapdoor.SamplesShortPreimages P.bound`;
3. preimage closeness to `gpvCosetGaussian` within the explicit `ℝ≥0` bound
   `mp12QuantBound + mp12TruncationTail + mp12SampleDBound`, with zero unproved Gram–Schmidt
   hypothesis. -/
theorem MP12Trapdoor.unified_soundness {n mbar w : ℕ} (P : MP12Trapdoor n mbar w)
    (hη : 1 ≤ P.trapdoorBound) (hbound : max 1 (n * w * P.trapdoorBound) ≤ P.bound)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsmooth : Real.sqrt 5 *
      Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (P.trapdoorBound : ℝ) ^ 2) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ P.width) :
    CloseTo ((ProbComp.eval P.toDualRegev.trapGen).map Prod.fst)
        (PMF.uniformOfFintype (Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w))))
        (lhlBound n mbar w) ∧
      P.toDualRegev.SamplesShortPreimages P.bound ∧
      ∀ {A : Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w))}
        {Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))}
        {R : Matrix (Fin mbar) (Fin n × Fin w) ℤ},
        (A, ⟨Abar, R⟩) ∈ (ProbComp.eval P.toDualRegev.trapGen).support →
        ∀ u : Fin n → ZMod (2 ^ w),
          let t := gpvMPInvertSyndrome (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) R u
          let T := gpvMPFullBasis Abar R (mul_one _)
          CloseTo (ProbComp.eval (P.toDualRegev.samplePre ⟨Abar, R⟩ u))
            (gpvCosetGaussian A P.width P.width_pos t)
            (mp12QuantBound (mbar + n * w) P.bound P.quantPrecision +
              mp12TruncationTail T P.width P.width_pos t P.bound +
              mp12SampleDBound (mbar + n * w) ε) :=
  ⟨gpvMPTrapdoorIdeal_publicMatrix_closeTo_uniform n mbar w P.trapdoorBound P.bound
      P.quantPrecision P.quantPrecision_pos P.width P.width_pos hη,
   gpvMPTrapdoorIdeal_samplesShortPreimages n mbar w P.trapdoorBound P.bound P.quantPrecision
      P.quantPrecision_pos P.width P.width_pos hbound,
   fun hkeys u => gpvMPTrapdoorIdeal_samplePre_closeTo_cosetGaussian_of_smoothing n mbar w
      P.trapdoorBound P.bound P.quantPrecision P.quantPrecision_pos P.width P.width_pos hbound
      hkeys u ε hε0 hε1 hsmooth⟩

end PreimageSampling

/-! ### 6. Checked concrete non-vacuity witnesses -/

/-- Non-vacuity witness for Proposition 4.2: exact norm `2` for `scalarBasisColsRev 3` and
strictly larger norm `√5` for forward-ordered `scalarBasisCols 2` at index `0`. -/
private example :
    (∀ k : Fin 3, ‖gramSchmidt ℝ (scalarBasisColsRev 3) k‖ = 2) ∧
      ‖gramSchmidt ℝ (scalarBasisCols 2) ⟨0, by decide⟩‖ = Real.sqrt 5 :=
  ⟨norm_gramSchmidt_scalarBasisColsRev 3, norm_gramSchmidt_scalarBasisCols_zero_of_two_le le_rfl⟩

/-- Non-vacuity witness for FRD tag switching at `n = 1, w = 2` using `f = X`: distinct tags
produce an invertible `H`-tag trapdoor while equal tags cancel the gadget block. -/
private example (Abar : Matrix (Fin 1) (Fin 2) (ZMod (2 ^ 2)))
    (R : Matrix (Fin 2) (Fin 1 × Fin 2) ℤ) :
    let f : Polynomial (ZMod 2) := Polynomial.X
    let u₀ : Fin 1 → ZMod 2 := fun _ => 0
    let u₁ : Fin 1 → ZMod 2 := fun _ => 1
    IsHTagTrapdoor 2 (frdTaggedMatrix 2 f Abar R u₀ u₁) R
        (frdMatrix 2 f u₁ - frdMatrix 2 f u₀) ∧
      frdTaggedMatrix 2 f Abar R u₀ u₀ = taggedMatrix 2 Abar R 0 := by
  intro f u₀ u₁
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : u₁ ≠ u₀ := fun h => by
    have h0 := congrFun h 0
    simp [u₀, u₁] at h0
  exact ⟨isHTagTrapdoor_frdTaggedMatrix 2 Polynomial.irreducible_X Polynomial.natDegree_X
    Abar R hne, frdTaggedMatrix_self 2 f Abar R u₀⟩

/-- Concrete non-vacuity witness for `MP12Trapdoor.unified_soundness` at `(n = 1, mbar = 8, w = 2,
η_R = 1, bound = 2, N = 10^8, ε = 1/100)`: all MP12 hypotheses hold simultaneously and the
leftover-hash, quantization, and `SampleD` statistical distance bounds are all strictly `< 1`. -/
private example :
    ∃ P : MP12Trapdoor 1 8 2,
      1 ≤ P.trapdoorBound ∧
      max 1 (1 * 2 * P.trapdoorBound) ≤ P.bound ∧
      lhlBound 1 8 2 < 1 ∧
      mp12QuantBound (8 + 1 * 2) P.bound P.quantPrecision < 1 ∧
      mp12SampleDBound (8 + 1 * 2) (1 / 100 : ℝ) < 1 ∧
      Real.sqrt 5 * Real.sqrt (1 + (8 : ℝ) * 1 * 2 * (P.trapdoorBound : ℝ) ^ 2) *
        ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 100 : ℝ) ≤ P.width := by
  let s : ℝ := Real.sqrt 5 * Real.sqrt (1 + (8 : ℝ) * 1 * 2 * (1 : ℝ) ^ 2) *
    ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 100 : ℝ) + 1
  have hs_pos : 0 < s := by
    have hη0 := ZLattice.smoothingParameter_nonneg ZLattice.intLatticeReal (1 / 100 : ℝ)
    have hmul : 0 ≤ Real.sqrt 5 * Real.sqrt (1 + (8 : ℝ) * 1 * 2 * (1 : ℝ) ^ 2) *
        ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 100 : ℝ) := by
      positivity
    dsimp only [s]
    linarith
  let P : MP12Trapdoor 1 8 2 := ⟨1, 2, 10 ^ 8, by decide, s, hs_pos⟩
  refine ⟨P, le_rfl, by simp [P], ?_, ?_, mp12SampleDBound_lt_one 10 (by norm_num) (by norm_num),
    by simp [P, s]⟩
  · rw [← NNReal.coe_lt_coe]
    simp only [lhlBound, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat,
      NNReal.coe_one, Real.coe_sqrt, NNReal.coe_pow]
    have hsqrt : Real.sqrt ((2 : ℝ) ^ (2 * 1) / (2 : ℝ) ^ 8) = 1 / 8 := by
      rw [show (2 : ℝ) ^ (2 * 1) / (2 : ℝ) ^ 8 = (1 / 8) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  · rw [← NNReal.coe_lt_coe]
    simp only [mp12QuantBound, P, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
      NNReal.coe_one]
    norm_num

end Cslib.Crypto.LWE.Trapdoor
