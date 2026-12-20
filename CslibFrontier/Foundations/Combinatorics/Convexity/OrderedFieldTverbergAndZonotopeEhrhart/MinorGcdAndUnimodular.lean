/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart.FourierMotzkin
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zonotope Minor-GCDs, Generator Rank, and Unimodular Matrix Reduction

Purely algebraic, zero-`Real` (`assert_not_exists Real`) algebraic-combinatorial core for integer
zonotopes `V : Fin m → Fin d → ℤ`:

1. **Minor-GCD and Ehrhart polynomial definitions:** `minorGcd`, `zonotopeEhrhartPoly`, and
   `generatorRank`, together with the characterization `minorGcd V I ≠ 0 ↔ LinearIndependent ℚ V_I`
   and `generatorRank_spec`.
2. **Unimodular `GL(d, ℤ)` invariance:** left multiplication `applyMat U V` preserves `minorGcd`,
   `generatorRank`, `zonotopeEhrhartPoly`, and both closed and relative-interior lattice-point
   counts.
3. **2×2 Bézout unimodular reduction:** `exists_unimodular_vec_to_last` maps any nonzero integer
   vector `v ∈ ℤ^{d'+1}` by an invertible integer matrix to a positive multiple of the last basis
   vector `g · e_{d'}`.

## Main definitions

* `Cslib.Combinatorics.OrderedFieldConvexity.minorGcd`: greatest common divisor of all
  `|I| × |I|` minor determinants of `V` on row subset `I`.
* `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeEhrhartPoly`: the Shephard–Stanley Ehrhart
  polynomial `∑_{I ⊆ Fin m} minorGcd(V_I) X^{|I|}`.
* `Cslib.Combinatorics.OrderedFieldConvexity.generatorRank`: computable `ℚ`-rank of `V`.
* `Cslib.Combinatorics.OrderedFieldConvexity.applyMat`: action of an integer matrix `U` on the
  generator family `V`.

## Main results

* `Cslib.Combinatorics.OrderedFieldConvexity.minorGcd_empty`: `minorGcd V ∅ = 1`.
* `Cslib.Combinatorics.OrderedFieldConvexity.minorGcd_ne_zero_iff_linearIndependent`:
  `minorGcd V I ≠ 0` iff the rows indexed by `I` are `ℚ`-linearly independent.
* `Cslib.Combinatorics.OrderedFieldConvexity.generatorRank_spec`: `generatorRank V` equals the
  maximum size of a `ℚ`-linearly independent row subset of `V`.
* `Cslib.Combinatorics.OrderedFieldConvexity.exists_unimodular_vec_to_last`: every nonzero integer
  vector reduces by `GL(d' + 1, ℤ)` to `g · e_{d'}` with `g > 0`.

## Implementation notes

The inductive `GL(d' + 1, ℤ)` reduction factors out the block-diagonal lift `liftMatrix` cleanly so
the recursion composes an inductive lift with a `2 × 2` Bézout elimination on `(0, Fin.last d')`.

## References

* G. C. Shephard, *Combinatorial properties of associated zonotopes*, Canad. J. Math. 26:302–321,
  1974 [Shephard1974].
* R. P. Stanley, *A zonotope associated with graphical degree sequences*, in *Applied Geometry
  and Discrete Mathematics*, DIMACS Ser. Discrete Math. Theoret. Comput. Sci. 4:555–570, AMS,
  1991 [Stanley1991].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.OrderedFieldConvexity

open Finset

/-! ### Minor-GCD, Zonotope Ehrhart Polynomial, and Generator Rank -/

section MinorGcdAndRank

/-- Exact greatest common divisor of all `|I| × |I|` minor determinants of `V` on row set `I`. -/
@[expose] def minorGcd {m d : ℕ} (V : Fin m → Fin d → ℤ) (I : Finset (Fin m)) : ℕ :=
  (univ.filter fun C : Finset (Fin d) => C.card = I.card).gcd fun C =>
    if h : C.card = I.card then
      (Matrix.of fun (r c : Fin I.card) =>
        V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin h c)).det.natAbs
    else 0

/-- Shephard–Stanley zonotope Ehrhart polynomial
`L_{Z(V)}(X) = ∑_{I ⊆ Fin m} minorGcd(V_I) X^{|I|}`. -/
@[expose] noncomputable def zonotopeEhrhartPoly {m d : ℕ} (V : Fin m → Fin d → ℤ) : Polynomial ℤ :=
  ∑ I : Finset (Fin m), Polynomial.C (minorGcd V I : ℤ) * Polynomial.X ^ I.card

/-- Computable rank of `V : Fin m → Fin d → ℤ` over `ℚ`, uniquely pinned by
`generatorRank_spec`. -/
@[expose] def generatorRank {m d : ℕ} (V : Fin m → Fin d → ℤ) : ℕ :=
  ((univ : Finset (Finset (Fin m))).filter fun I => minorGcd V I ≠ 0).sup Finset.card

/-- The empty generator subset has `minorGcd V ∅ = 1`. -/
theorem minorGcd_empty {m d : ℕ} (V : Fin m → Fin d → ℤ) :
    minorGcd V ∅ = 1 := by
  unfold minorGcd
  have hfilt : (univ.filter fun C : Finset (Fin d) =>
      C.card = (∅ : Finset (Fin m)).card) = {∅} := by
    ext C
    simp [Finset.card_eq_zero]
  rw [hfilt, Finset.gcd_singleton]
  simp only [normalize_eq]
  split_ifs with h
  · have hempty : IsEmpty (Fin (∅ : Finset (Fin m)).card) :=
      ⟨fun x => by
        have hx := x.isLt
        simp at hx⟩
    rw [@Matrix.det_isEmpty _ _ _ _ _ hempty]
    rfl
  · exact (h rfl).elim

/-- `minorGcd V I` divides the absolute determinant of every `|I| × |I|` column submatrix. -/
theorem minorGcd_dvd_det {m d : ℕ} (V : Fin m → Fin d → ℤ) (I : Finset (Fin m))
    (C : Finset (Fin d)) (hC : C.card = I.card) :
    minorGcd V I ∣
      (Matrix.of fun (r c : Fin I.card) =>
        V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hC c)).det.natAbs := by
  unfold minorGcd
  have hmem : C ∈ univ.filter (fun D : Finset (Fin d) => D.card = I.card) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩
  have h1 := Finset.gcd_dvd
    (f := fun D : Finset (Fin d) =>
      if h : D.card = I.card then
        (Matrix.of fun (r c : Fin I.card) =>
          V (I.orderEmbOfFin rfl r) (D.orderEmbOfFin h c)).det.natAbs
      else 0)
    hmem
  rwa [dite_eq_left hC] at h1

private theorem col_span_eq_top_of_row_linearIndependent {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℚ)
    (hli : LinearIndependent ℚ fun r : Fin k => M r) :
    Submodule.span ℚ (Set.range fun j : Fin d => fun r : Fin k => M r j) = ⊤ := by
  let cols : Fin d → (Fin k → ℚ) := fun j r => M r j
  by_contra hne
  let S := Submodule.span ℚ (Set.range cols)
  have hdual_lt : Module.finrank ℚ S < k := by
    have hlt := Submodule.finrank_lt hne
    rwa [Module.finrank_fin_fun] at hlt
  let L : (Fin k → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
    { toFun := fun c j => ∑ r : Fin k, c r * M r j
      map_add' := fun _ _ => funext fun _ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => funext fun _ => by simp [mul_assoc, Finset.mul_sum] }
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have h0 : L c = 0 := LinearMap.mem_ker.mp hc
    have hcomb : ∑ r : Fin k, c r • M r = 0 := funext fun j => by
      simpa [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun h0 j
    exact funext (Fintype.linearIndependent_iff.mp hli c hcomb)
  -- Pairing with a basis of `S` injects `ℚ^k` into `ℚ^{finrank S}`, contradicting `finrank S < k`.
  let b := Module.finBasis ℚ S
  let L' : (Fin k → ℚ) →ₗ[ℚ] (Fin (Module.finrank ℚ S) → ℚ) :=
    { toFun := fun c i => dotProduct c (b i).val
      map_add' := fun c₁ c₂ => funext fun i => add_dotProduct c₁ c₂ (b i).val
      map_smul' := fun _ _ => funext fun _ => by simp [smul_dotProduct] }
  have hL'_inj : Function.Injective L' := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have h0 : L' c = 0 := LinearMap.mem_ker.mp hc
    have hdot_S : ∀ v : S, dotProduct c v.val = 0 := fun v => by
      have hval : v.val = ∑ i, b.repr v i • (b i).val := by
        conv_lhs => rw [← b.sum_repr v]
        rw [Submodule.coe_sum]
        rfl
      rw [hval, dotProduct_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dotProduct_smul, smul_eq_mul]
      change b.repr v i * L' c i = 0
      rw [congrFun h0 i, Pi.zero_apply, mul_zero]
    apply hL_inj
    funext j
    simpa [L, dotProduct, cols] using hdot_S ⟨cols j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hrank_le : Module.finrank ℚ (Fin k → ℚ) ≤
      Module.finrank ℚ (Fin (Module.finrank ℚ S) → ℚ) :=
    LinearMap.finrank_le_finrank_of_injective hL'_inj
  simp only [Module.finrank_fin_fun] at hrank_le
  omega

private theorem exists_col_basis_of_span_top {k d : ℕ} (cols : Fin d → (Fin k → ℚ))
    (hspan : Submodule.span ℚ (Set.range cols) = ⊤) :
    ∃ C : Finset (Fin d), LinearIndependent ℚ (fun j : C => cols j.val) ∧ C.card = k := by
  let P (C : Finset (Fin d)) : Prop := LinearIndependent ℚ (fun j : C => cols j.val)
  let _ : DecidablePred P := Classical.decPred P
  let F : Finset (Finset (Fin d)) := univ.filter P
  have hFne : F.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, linearIndependent_empty_type⟩⟩
  obtain ⟨C, hCF, hCmax⟩ := Finset.exists_max_image F Finset.card hFne
  have hCli : LinearIndependent ℚ (fun j : C => cols j.val) := (Finset.mem_filter.mp hCF).right
  have hCspan : Submodule.span ℚ (Set.range fun j : C => cols j.val) = ⊤ := by
    rw [← hspan]
    refine le_antisymm (Submodule.span_mono fun _ ⟨j, hj⟩ => ⟨j.val, hj⟩) (Submodule.span_le.mpr ?_)
    rintro _ ⟨j₀, rfl⟩
    by_cases hj₀ : j₀ ∈ C
    · exact Submodule.subset_span ⟨⟨j₀, hj₀⟩, rfl⟩
    · by_contra hnot
      have hli_ins : LinearIndependent ℚ (fun j : ↥(insert j₀ C) => cols j.val) := by
        have h := LinearIndepOn.insert (s := (C : Set (Fin d))) hCli
          (by simpa [Set.image_eq_range] using hnot)
        rwa [← Finset.coe_insert] at h
      have hle := hCmax (insert j₀ C) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli_ins⟩)
      rw [Finset.card_insert_of_notMem hj₀] at hle
      omega
  have hCcard : C.card = k := by
    have h1 := finrank_span_eq_card hCli
    rw [Fintype.card_coe, hCspan, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.symm
  exact ⟨C, hCli, hCcard⟩

private theorem exists_full_row_minor_ne_zero {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℚ)
    (hli : LinearIndependent ℚ fun r : Fin k => M r) :
    ∃ C : Finset (Fin d), ∃ hC : C.card = k,
      (Matrix.of fun (r c : Fin k) => M r (C.orderEmbOfFin hC c)).det ≠ 0 := by
  let cols : Fin d → (Fin k → ℚ) := fun j r => M r j
  obtain ⟨C, hCli, hCcard⟩ :=
    exists_col_basis_of_span_top cols (col_span_eq_top_of_row_linearIndependent M hli)
  refine ⟨C, hCcard, ?_⟩
  let A : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun r c => M r (C.orderEmbOfFin hCcard c)
  intro hdet0
  have hnot_inj : ¬ Function.Injective A.mulVecLin := fun hinj => by
    let e := LinearEquiv.ofBijective A.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let B : Matrix (Fin k) (Fin k) ℚ := LinearMap.toMatrix' e.symm.toLinearMap
    have hAB : A * B = 1 := by
      apply Matrix.mulVecLin_injective
      apply LinearMap.ext
      intro v
      rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_one, LinearMap.id_apply]
      dsimp only [B]
      rw [LinearMap.mulVecLin_toMatrix']
      exact e.apply_symm_apply v
    have hdet1 : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
    rw [hdet0, zero_mul] at hdet1
    exact zero_ne_one hdet1
  have hker_ne : LinearMap.ker A.mulVecLin ≠ ⊥ := fun hbot =>
    hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hAw : A.mulVec w = 0 := LinearMap.mem_ker.mp hw_ker
  have hli_emb : LinearIndependent ℚ (fun c : Fin k => cols (C.orderEmbOfFin hCcard c)) :=
    hCli.comp (fun c : Fin k => ⟨C.orderEmbOfFin hCcard c, C.orderEmbOfFin_mem hCcard c⟩)
      (fun _ _ h => (C.orderEmbOfFin hCcard).injective (congrArg Subtype.val h))
  have hcomb : ∑ c : Fin k, w c • cols (C.orderEmbOfFin hCcard c) = 0 := funext fun r => by
    have hr := congrFun hAw r
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply] at hr
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols, Pi.zero_apply]
    have hcomm : ∑ c : Fin k, w c * M r (C.orderEmbOfFin hCcard c) =
        ∑ c : Fin k, M r (C.orderEmbOfFin hCcard c) * w c :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, hr]
  exact hw_ne (funext (Fintype.linearIndependent_iff.mp hli_emb w hcomb))

/-- `minorGcd V I` is nonzero iff the rows indexed by `I` are `ℚ`-linearly independent. -/
theorem minorGcd_ne_zero_iff_linearIndependent {m d : ℕ} (V : Fin m → Fin d → ℤ)
    (I : Finset (Fin m)) :
    minorGcd V I ≠ 0 ↔
      LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ)) := by
  constructor
  · -- A nonzero minor gcd yields an invertible `|I| × |I|` submatrix, hence independent rows.
    intro hne
    unfold minorGcd at hne
    have hex : ∃ C ∈ univ.filter (fun C : Finset (Fin d) => C.card = I.card),
        (if h : C.card = I.card then
          (Matrix.of fun (r c : Fin I.card) =>
            V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin h c)).det.natAbs
         else 0) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Finset.gcd_eq_zero_iff.mpr hall)
    obtain ⟨C, hCmem, hCne⟩ := hex
    have hCcard : C.card = I.card := (Finset.mem_filter.mp hCmem).right
    rw [dite_eq_left hCcard] at hCne
    let A : Matrix (Fin I.card) (Fin I.card) ℤ :=
      Matrix.of fun r c => V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hCcard c)
    have hdet_int : A.det ≠ 0 := Int.natAbs_ne_zero.mp hCne
    let AQ : Matrix (Fin I.card) (Fin I.card) ℚ := A.map (Int.castRingHom ℚ)
    have hdet_Q : AQ.det ≠ 0 := by
      have hdet_eq : AQ.det = (A.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) A).symm
      rw [hdet_eq]
      exact Int.cast_ne_zero.mpr hdet_int
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let g' : Fin I.card → ℚ := fun r => g ⟨I.orderEmbOfFin rfl r, I.orderEmbOfFin_mem rfl r⟩
    have hvec : AQ.transpose.mulVec g' = 0 := by
      funext c
      have hc := congrFun hg (C.orderEmbOfFin hCcard c)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
      have hLHS : AQ.transpose.mulVec g' c =
          ∑ r : Fin I.card, (V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hCcard c) : ℚ) * g' r := by
        simp [Matrix.mulVec, dotProduct, AQ, A]
      rw [hLHS, Pi.zero_apply]
      have hbij : ∑ r : Fin I.card, (V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hCcard c) : ℚ) *
          g' r = ∑ i : I, g i * (V i.val (C.orderEmbOfFin hCcard c) : ℚ) := by
        refine Fintype.sum_equiv
          (Equiv.ofBijective
            (fun r : Fin I.card => (⟨I.orderEmbOfFin rfl r, I.orderEmbOfFin_mem rfl r⟩ : I))
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun r₁ r₂ h => (I.orderEmbOfFin rfl).injective (congrArg Subtype.val h),
               by simp⟩)) _ _ fun r => by
          dsimp only [g']
          exact mul_comm _ _
      rw [hbij, hc]
    have hg'_zero : g' = 0 := by
      have hdet_tr : AQ.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
      have hinv := Matrix.nonsing_inv_mul AQ.transpose (isUnit_iff_ne_zero.mpr hdet_tr)
      have h1 := congrArg (AQ.transpose⁻¹.mulVec) hvec
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    intro i
    have hmem : i.val ∈ Set.range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact i.property
    obtain ⟨r, hr⟩ := hmem
    have hi_eq : i = ⟨I.orderEmbOfFin rfl r, I.orderEmbOfFin_mem rfl r⟩ := Subtype.ext hr.symm
    rw [hi_eq]
    exact congrFun hg'_zero r
  · -- Conversely, linearly independent rows admit a nonzero `|I| × |I|` column minor.
    intro hli
    let M : Matrix (Fin I.card) (Fin d) ℚ :=
      Matrix.of fun r j => (V (I.orderEmbOfFin rfl r) j : ℚ)
    have hMli : LinearIndependent ℚ fun r : Fin I.card => M r :=
      hli.comp (fun r : Fin I.card => ⟨I.orderEmbOfFin rfl r, I.orderEmbOfFin_mem rfl r⟩)
        (fun r₁ r₂ h => (I.orderEmbOfFin rfl).injective (congrArg Subtype.val h))
    obtain ⟨C, hCcard, hCdet⟩ := exists_full_row_minor_ne_zero M hMli
    have hdet_int : (Matrix.of fun (r c : Fin I.card) =>
        V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hCcard c)).det ≠ 0 := by
      intro h0
      apply hCdet
      have hmap : (Matrix.of fun (r c : Fin I.card) => M r (C.orderEmbOfFin hCcard c)) =
          (Matrix.of fun (r c : Fin I.card) =>
            V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hCcard c)).map (Int.castRingHom ℚ) := by
        ext r c
        simp [M]
      rw [hmap]
      have hdet_eq :
          ((Matrix.of fun (r c : Fin I.card) =>
            V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hCcard c)).map
              (Int.castRingHom ℚ)).det =
          ((Matrix.of fun (r c : Fin I.card) =>
            V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hCcard c)).det : ℚ) :=
        (RingHom.map_det (Int.castRingHom ℚ) _).symm
      rw [hdet_eq, h0, Int.cast_zero]
    intro hg0
    have hzero := Finset.gcd_eq_zero_iff.mp hg0 C
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCcard⟩)
    rw [dite_eq_left hCcard] at hzero
    exact hdet_int (Int.natAbs_eq_zero.mp hzero)

/-- Exact characterization of `generatorRank V` as the maximum size of a `ℚ`-linearly independent
row subset of `V`. -/
theorem generatorRank_spec {m d : ℕ} (V : Fin m → Fin d → ℤ) :
    generatorRank V ≤ d ∧
      (∀ I : Finset (Fin m),
        LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ)) →
        I.card ≤ generatorRank V) ∧
      ∃ I : Finset (Fin m),
        LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ)) ∧
        I.card = generatorRank V := by
  let F : Finset (Finset (Fin m)) := univ.filter fun I => minorGcd V I ≠ 0
  have hFne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [minorGcd_empty]
    exact one_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.sup_le fun I hI => ?_
    have hli := (minorGcd_ne_zero_iff_linearIndependent V I).mp (Finset.mem_filter.mp hI).right
    have hcard := hli.fintype_card_le_finrank
    rwa [Fintype.card_coe, Module.finrank_fin_fun] at hcard
  · intro I hli
    have hmem : I ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (minorGcd_ne_zero_iff_linearIndependent V I).mpr hli⟩
    exact Finset.le_sup (f := Finset.card) hmem
  · obtain ⟨I, hIF, hImax⟩ := Finset.exists_max_image F Finset.card hFne
    refine ⟨I, (minorGcd_ne_zero_iff_linearIndependent V I).mp (Finset.mem_filter.mp hIF).right, ?_⟩
    exact le_antisymm (Finset.le_sup (f := Finset.card) hIF) (Finset.sup_le hImax)

end MinorGcdAndRank

/-! ### Unimodular Matrix Action, Invariance, and `2 × 2` Bézout Reduction -/

section UnimodularAction

/-- Left action of a `d × d` integer matrix `U` on an integer generator family `V`. -/
@[expose] def applyMat {m d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ) (V : Fin m → Fin d → ℤ) :
    Fin m → Fin d → ℤ :=
  fun i => U.mulVec (V i)

private theorem minorGcd_applyMat_dvd {m d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ)
    (V : Fin m → Fin d → ℤ) (I : Finset (Fin m)) :
    minorGcd V I ∣ minorGcd (applyMat U V) I := by
  conv_rhs => unfold minorGcd
  rw [Finset.dvd_gcd_iff]
  intro C hCmem
  have hCcard : C.card = I.card := (Finset.mem_filter.mp hCmem).right
  rw [dite_eq_left hCcard]
  let k := I.card
  let eI : Fin k ↪o Fin m := I.orderEmbOfFin rfl
  let eC : Fin k ↪o Fin d := C.orderEmbOfFin hCcard
  let M : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of fun r c => (applyMat U V) (eI r) (eC c)
  suffices hdvd : (minorGcd V I : ℤ) ∣ M.det by
    simpa [Int.natCast_dvd] using hdvd
  -- Expand `M.det` by multilinearity into a sum over column tuples `f : Fin k → Fin d`.
  have hdet_exp : M.det = ∑ f : Fin k → Fin d,
      (∏ c : Fin k, U (eC c) (f c)) * (Matrix.of fun r c => V (eI r) (f c)).det := by
    rw [Matrix.det_apply]
    have hstep1 : ∀ σ : Equiv.Perm (Fin k),
        ∏ c : Fin k, M (σ c) c =
          ∑ f : Fin k → Fin d,
            (∏ c : Fin k, U (eC c) (f c)) * (∏ c : Fin k, V (eI (σ c)) (f c)) := by
      intro σ
      have hM : ∀ c : Fin k, M (σ c) c = ∑ l : Fin d, U (eC c) l * V (eI (σ c)) l := by
        intro c
        change (U.mulVec (V (eI (σ c)))) (eC c) = _
        rfl
      calc ∏ c : Fin k, M (σ c) c
          = ∏ c : Fin k, ∑ l : Fin d, U (eC c) l * V (eI (σ c)) l :=
            Finset.prod_congr rfl fun c _ => hM c
        _ = ∑ f : Fin k → Fin d, ∏ c : Fin k, U (eC c) (f c) * V (eI (σ c)) (f c) :=
            Fintype.prod_sum (fun c l => U (eC c) l * V (eI (σ c)) l)
        _ = ∑ f : Fin k → Fin d,
              (∏ c : Fin k, U (eC c) (f c)) * (∏ c : Fin k, V (eI (σ c)) (f c)) :=
            Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib
    have hstep2 : ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ c : Fin k, M (σ c) c =
        ∑ σ : Equiv.Perm (Fin k), ∑ f : Fin k → Fin d,
          (Equiv.Perm.sign σ : ℤ) *
            ((∏ c : Fin k, U (eC c) (f c)) * (∏ c : Fin k, V (eI (σ c)) (f c))) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hstep1 σ, Units.smul_def, zsmul_eq_mul, Int.cast_id, Finset.mul_sum]
    rw [hstep2]
    sum_ring [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Int.cast_id]
  -- Injective column tuples yield signed minors of `V`; non-injective ones have determinant 0.
  rw [hdet_exp]
  refine Finset.dvd_sum fun f _ => dvd_mul_of_dvd_right ?_ _
  by_cases hinj : Function.Injective f
  · let C' : Finset (Fin d) := univ.image f
    have hC'card : C'.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let eC' := C'.orderEmbOfFin hC'card
    have hmem_range : ∀ c : Fin k, f c ∈ Set.range eC' := by
      intro c
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem f (Finset.mem_univ c)
    let τFun : Fin k → Fin k := fun c => Classical.choose (hmem_range c)
    have hτSpec : ∀ c : Fin k, eC' (τFun c) = f c := fun c => Classical.choose_spec (hmem_range c)
    have hτInj : Function.Injective τFun := fun c₁ c₂ h => by
      apply hinj
      rw [← hτSpec c₁, ← hτSpec c₂, h]
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτInj)
    let A' : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun r c => V (eI r) (eC' c)
    have hsub : (Matrix.of fun r c => V (eI r) (f c)) = A'.submatrix id τ := by
      ext r c
      simp [A', τ, hτSpec c]
    rw [hsub, Matrix.det_permute']
    refine dvd_mul_of_dvd_right ?_ _
    exact Int.natCast_dvd.mpr (minorGcd_dvd_det V I C' hC'card)
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨c₁, c₂, heq, hne⟩ := hinj
    have hzero : (Matrix.of fun r c => V (eI r) (f c)).det = 0 :=
      Matrix.det_zero_of_column_eq hne fun r => by simp [heq]
    rw [hzero]
    exact dvd_zero _

/-- Unimodular matrix action preserves every minor gcd `minorGcd V I`. -/
private theorem minorGcd_applyMat {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) (I : Finset (Fin m)) :
    minorGcd (applyMat U V) I = minorGcd V I := by
  have hback : applyMat Uinv (applyMat U V) = V := by
    funext i
    simp [applyMat, Matrix.mulVec_mulVec, hUinvU]
  have h1 := minorGcd_applyMat_dvd U V I
  have h2 := minorGcd_applyMat_dvd Uinv (applyMat U V) I
  rw [hback] at h2
  exact Nat.dvd_antisymm h2 h1

/-- Unimodular matrix action preserves `generatorRank V`. -/
theorem generatorRank_applyMat {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) :
    generatorRank (applyMat U V) = generatorRank V := by
  unfold generatorRank
  congr 1
  ext I
  simp [minorGcd_applyMat hUinvU V I]

/-- Unimodular matrix action preserves the Shephard–Stanley Ehrhart polynomial. -/
theorem zonotopeEhrhartPoly_applyMat {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) :
    zonotopeEhrhartPoly (applyMat U V) = zonotopeEhrhartPoly V := by
  unfold zonotopeEhrhartPoly
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [minorGcd_applyMat hUinvU V I]

private theorem applyMat_linComb_iff {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) (z : Fin d → ℤ) (lam : Fin m → ℚ) :
    (∀ j : Fin d, ((U.mulVec z) j : ℚ) = ∑ i : Fin m, lam i * ((applyMat U V) i j : ℚ)) ↔
      (∀ j : Fin d, (z j : ℚ) = ∑ i : Fin m, lam i * (V i j : ℚ)) := by
  have hmulQ : ∀ (A : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℤ) (j : Fin d),
      ((A.mulVec w) j : ℚ) = ∑ k : Fin d, (A j k : ℚ) * (w k : ℚ) := by
    intro A w j
    simp [Matrix.mulVec, dotProduct]
  constructor
  · intro heq j
    have hz : z = Uinv.mulVec (U.mulVec z) := by
      rw [Matrix.mulVec_mulVec, hUinvU, Matrix.one_mulVec]
    conv_lhs => rw [hz]
    rw [hmulQ Uinv]
    have hsub : ∀ k : Fin d, ((U.mulVec z) k : ℚ) =
        ∑ i : Fin m, lam i * ((U.mulVec (V i)) k : ℚ) := heq
    simp_rw [hsub, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hvi : V i = Uinv.mulVec (U.mulVec (V i)) := by
      rw [Matrix.mulVec_mulVec, hUinvU, Matrix.one_mulVec]
    conv_rhs => rw [hvi, hmulQ Uinv]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · intro heq j
    rw [hmulQ U]
    sum_ring [heq, applyMat, hmulQ U]

private theorem inZonotope_applyMat_iff {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ) :
    InZonotope (applyMat U V) t (U.mulVec z) ↔ InZonotope V t z :=
  exists_congr fun lam => and_congr_right fun _ => applyMat_linComb_iff hUinvU V z lam

private theorem inZonotopeRelInt_applyMat_iff {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ) :
    InZonotopeRelInt (applyMat U V) t (U.mulVec z) ↔ InZonotopeRelInt V t z :=
  exists_congr fun lam => and_congr_right fun _ => applyMat_linComb_iff hUinvU V z lam

/-- Unimodular matrix action preserves the closed zonotope lattice-point count. -/
theorem card_zonotopeLatticePts_applyMat {m d : ℕ} {U Uinv : Matrix (Fin d) (Fin d) ℤ}
    (hUinvU : Uinv * U = 1) (V : Fin m → Fin d → ℤ) (t : ℕ) :
    (zonotopeLatticePts (applyMat U V) t).card = (zonotopeLatticePts V t).card := by
  have hUUinv : U * Uinv = 1 := mul_eq_one_comm.mp hUinvU
  symm
  refine Finset.card_bij (fun z _ => U.mulVec z) ?_ ?_ ?_
  · intro z hz
    rw [(mem_zonotopeLatticePts_iff _ _ _).left] at hz ⊢
    exact (inZonotope_applyMat_iff hUinvU V t z).mpr hz
  · intro z₁ _ z₂ _ heq
    have h := congrArg Uinv.mulVec heq
    simpa [Matrix.mulVec_mulVec, hUinvU] using h
  · intro w hw
    refine ⟨Uinv.mulVec w, ?_, by simp [Matrix.mulVec_mulVec, hUUinv]⟩
    rw [(mem_zonotopeLatticePts_iff _ _ _).left] at hw ⊢
    have hw' : InZonotope (applyMat U V) t (U.mulVec (Uinv.mulVec w)) := by
      simpa [Matrix.mulVec_mulVec, hUUinv] using hw
    exact (inZonotope_applyMat_iff hUinvU V t (Uinv.mulVec w)).mp hw'

/-- Unimodular matrix action preserves the relative-interior zonotope lattice-point count. -/
theorem card_zonotopeRelIntLatticePts_applyMat {m d : ℕ}
    {U Uinv : Matrix (Fin d) (Fin d) ℤ} (hUinvU : Uinv * U = 1)
    (V : Fin m → Fin d → ℤ) (t : ℕ) :
    (zonotopeRelIntLatticePts (applyMat U V) t).card = (zonotopeRelIntLatticePts V t).card := by
  have hUUinv : U * Uinv = 1 := mul_eq_one_comm.mp hUinvU
  symm
  refine Finset.card_bij (fun z _ => U.mulVec z) ?_ ?_ ?_
  · intro z hz
    rw [(mem_zonotopeLatticePts_iff _ _ _).right] at hz ⊢
    exact (inZonotopeRelInt_applyMat_iff hUinvU V t z).mpr hz
  · intro z₁ _ z₂ _ heq
    have h := congrArg Uinv.mulVec heq
    simpa [Matrix.mulVec_mulVec, hUinvU] using h
  · intro w hw
    refine ⟨Uinv.mulVec w, ?_, by simp [Matrix.mulVec_mulVec, hUUinv]⟩
    rw [(mem_zonotopeLatticePts_iff _ _ _).right] at hw ⊢
    have hw' : InZonotopeRelInt (applyMat U V) t (U.mulVec (Uinv.mulVec w)) := by
      simpa [Matrix.mulVec_mulVec, hUUinv] using hw
    exact (inZonotopeRelInt_applyMat_iff hUinvU V t (Uinv.mulVec w)).mp hw'

/-- Block-diagonal lift `1 ⊕ M` embedding a `(d' + 1) × (d' + 1)` matrix on tail coordinates. -/
private def liftMatrix {d' : ℕ} (M : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℤ) :
    Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℤ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => M i' j') j) i

private theorem liftMatrix_mul {d' : ℕ} (A B : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℤ) :
    liftMatrix A * liftMatrix B = liftMatrix (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, liftMatrix, Matrix.of_apply]
  rw [Fin.sum_univ_succ]
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;> simp

private theorem liftMatrix_one {d' : ℕ} :
    liftMatrix (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℤ) = 1 := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;>
    simp [liftMatrix, Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _)]

/-- Signed permutation matrix swapping coordinate `0` and `Fin.last (d' + 1)` to send a vector
supported solely at coordinate `0` to `(0, …, |v 0|)`. -/
private theorem unimodular_swap_zero_last {d' : ℕ} (v : Fin (d' + 2) → ℤ)
    (hv_tail : ∀ j : Fin (d' + 1), v j.succ = 0) :
    ∃ (U : Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℤ),
      U * U = 1 ∧
      U.mulVec v = fun j => if j = Fin.last (d' + 1) then ((v 0).natAbs : ℤ) else 0 := by
  let s : ℤ := if 0 < v 0 then 1 else -1
  have hs2 : s * s = 1 := by
    dsimp only [s]
    split_ifs <;> norm_num
  have hsv0 : s * v 0 = ((v 0).natAbs : ℤ) := by
    dsimp only [s]
    split_ifs with hp
    · rw [one_mul, Int.natAbs_of_nonneg hp.le]
    · rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (not_lt.mp hp)]
  let L := Fin.last (d' + 1)
  have h0neL : (0 : Fin (d' + 2)) ≠ L := fun h => by
    have hv := congrArg Fin.val h
    simp [L] at hv
  let U : Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℤ :=
    Matrix.of fun i j =>
      if i = 0 then if j = L then s else 0
      else if i = L then if j = 0 then s else 0
      else if i = j then 1 else 0
  have hU2 : U * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, U, Matrix.of_apply]
    by_cases hi0 : i = 0
    · subst hi0
      rw [Finset.sum_eq_single L]
      · by_cases hj0 : j = 0
        · subst hj0
          simp [h0neL.symm, hs2]
        · simp [h0neL.symm, hj0, Ne.symm hj0]
      · intro k _ hk
        simp [hk]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    · by_cases hiL : i = L
      · subst hiL
        rw [Finset.sum_eq_single 0]
        · by_cases hjL : j = L
          · subst hjL
            simp [h0neL.symm, hs2]
          · simp [h0neL.symm, hjL, Ne.symm hjL]
        · intro k _ hk
          simp [h0neL.symm, hk]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij
            simp [hi0, hiL]
          · simp [hi0, hiL, hij]
        · intro k _ hk
          simp [hi0, hiL, hk.symm]
        · intro h
          exact (h (Finset.mem_univ _)).elim
  -- Evaluate `U.mulVec v` on `0`, `L`, and interior coordinates.
  refine ⟨U, hU2, funext fun i => ?_⟩
  simp only [Matrix.mulVec, dotProduct, U, Matrix.of_apply]
  have hv_ne0 : ∀ k : Fin (d' + 2), k ≠ 0 → v k = 0 := fun k hk =>
    Fin.cases (fun h => (h rfl).elim) (fun j _ => hv_tail j) k hk
  by_cases hi0 : i = 0
  · subst hi0
    rw [Finset.sum_eq_single L]
    · simp [L, h0neL, hv_ne0 L h0neL.symm]
    · intro k _ hk
      simp [hk]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · by_cases hiL : i = L
    · subst hiL
      rw [Finset.sum_eq_single 0]
      · simp [L, h0neL.symm, hsv0]
      · intro k _ hk
        simp [h0neL.symm, hk]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single i]
      · simp [L, hi0, hiL, hv_ne0 i hi0]
      · intro k _ hk
        simp [hi0, hiL, hk.symm]
      · intro h
        exact (h (Finset.mem_univ _)).elim

/-- Unimodular 2×2 Bézout elimination on coordinates `(0, Fin.last (d' + 1))` mapping
`(a, 0, …, g')` (`g' > 0`) to `(0, …, gcd a g')`. -/
private theorem unimodular_bezout_zero_last {d' : ℕ} (a : ℤ) {g' : ℕ} (hg'pos : 0 < g') :
    ∃ (E Einv : Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℤ) (g : ℕ),
      E * Einv = 1 ∧ Einv * E = 1 ∧ 0 < g ∧
      E.mulVec (fun j : Fin (d' + 2) =>
          if j = 0 then a else if j = Fin.last (d' + 1) then (g' : ℤ) else 0) =
        fun j => if j = Fin.last (d' + 1) then (g : ℤ) else 0 := by
  let L := Fin.last (d' + 1)
  have h0neL : (0 : Fin (d' + 2)) ≠ L := fun h => by
    have hv := congrArg Fin.val h
    simp [L] at hv
  -- Construct Bézout coefficients `p * x + q * y = 1` with `a = p * g` and `g' = q * g`.
  let b : ℤ := (g' : ℤ)
  let g : ℕ := a.gcd b
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right a (Int.natCast_ne_zero.mpr hg'pos.ne')
  have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
  let p : ℤ := a / (g : ℤ)
  let q : ℤ := b / (g : ℤ)
  have hp : p * (g : ℤ) = a := Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
  have hq : q * (g : ℤ) = b := Int.ediv_mul_cancel (Int.gcd_dvd_right a b)
  let x : ℤ := Int.gcdA a b
  let y : ℤ := Int.gcdB a b
  have hbez : a * x + b * y = (g : ℤ) := (Int.gcd_eq_gcd_ab a b).symm
  have hpxqy : p * x + q * y = 1 := by
    apply mul_right_cancel₀ hg_ne
    calc (p * x + q * y) * (g : ℤ) = (p * (g : ℤ)) * x + (q * (g : ℤ)) * y := by ring
      _ = a * x + b * y := by rw [hp, hq]
      _ = 1 * (g : ℤ) := by rw [hbez, one_mul]
  let E : Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℤ :=
    Matrix.of fun i j =>
      if i = 0 then if j = 0 then q else if j = L then -p else 0
      else if i = L then if j = 0 then x else if j = L then y else 0
      else if i = j then 1 else 0
  let Einv : Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℤ :=
    Matrix.of fun i j =>
      if i = 0 then if j = 0 then y else if j = L then p else 0
      else if i = L then if j = 0 then -x else if j = L then q else 0
      else if i = j then 1 else 0
  have hsum_0L : ∀ (f : Fin (d' + 2) → ℤ),
      (∀ k, k ≠ 0 → k ≠ L → f k = 0) → ∑ k, f k = f 0 + f L := fun f hf => by
    have h1 : ∑ k : Fin (d' + 2), f k = ∑ k ∈ ({0, L} : Finset (Fin (d' + 2))), f k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hf k hk.left hk.right
    rw [h1, Finset.sum_pair h0neL]
  -- Verify `E * Einv = 1` entrywise by splitting rows `0`, `L`, and interior indices.
  have hEEinv : E * Einv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, E, Einv, Matrix.of_apply]
    by_cases hi0 : i = 0
    · subst hi0
      rw [hsum_0L _ (fun k hk0 hkL => by simp [hk0, hkL])]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [↓reduceIte, h0neL.symm]
        linarith
      · by_cases hjL : j = L
        · subst hjL
          simp only [h0neL, h0neL.symm, ↓reduceIte]
          ring
        · simp [h0neL.symm, hj0, Ne.symm hj0, hjL]
    · by_cases hiL : i = L
      · subst hiL
        rw [hsum_0L _ (fun k hk0 hkL => by simp [h0neL.symm, hk0, hkL])]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [h0neL.symm, ↓reduceIte]
          ring
        · by_cases hjL : j = L
          · subst hjL
            simp only [h0neL.symm, ↓reduceIte]
            linarith
          · simp [h0neL.symm, hj0, hjL, Ne.symm hjL]
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij
            simp [hi0, hiL]
          · simp [hi0, hiL, hij]
        · intro k _ hk
          simp [hi0, hiL, hk.symm]
        · intro h
          exact (h (Finset.mem_univ _)).elim
  -- Evaluate `E.mulVec` on `(a, 0, …, g')`.
  refine ⟨E, Einv, g, hEEinv, mul_eq_one_comm.mp hEEinv, hg_pos, funext fun i => ?_⟩
  simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply]
  by_cases hi0 : i = 0
  · subst hi0
    rw [hsum_0L _ (fun k hk0 hkL => by simp [hk0, hkL])]
    simp only [L, ↓reduceIte, h0neL.symm]
    change q * a + -p * b = 0
    calc q * a + -p * b = q * (p * (g : ℤ)) + -p * (q * (g : ℤ)) := by rw [hp, hq]
      _ = 0 := by ring
  · by_cases hiL : i = L
    · subst hiL
      rw [hsum_0L _ (fun k hk0 hkL => by simp [h0neL.symm, hk0, hkL])]
      simp only [L, h0neL.symm, ↓reduceIte]
      linarith [hbez]
    · rw [Finset.sum_eq_single i]
      · simp [L, hi0, hiL]
      · intro k _ hk
        simp [hi0, hiL, hk.symm]
      · intro h
        exact (h (Finset.mem_univ _)).elim

/-- Every nonzero vector `v ∈ ℤ^{d'+1}` maps by a unimodular matrix `U ∈ GL(d'+1, ℤ)`
to `g · e_{d'}` for a positive natural number `g`. -/
theorem exists_unimodular_vec_to_last :
    ∀ {d' : ℕ} (v : Fin (d' + 1) → ℤ), v ≠ 0 →
      ∃ (U Uinv : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℤ) (g : ℕ),
        U * Uinv = 1 ∧ Uinv * U = 1 ∧ 0 < g ∧
        U.mulVec v = fun j => if j = Fin.last d' then (g : ℤ) else 0
  | 0, v, hv => by
    have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun j => by
      fin_cases j
      exact h0)
    by_cases hpos : 0 < v 0
    · refine ⟨1, 1, (v 0).natAbs, by simp, by simp, Int.natAbs_pos.mpr hv0, funext fun j => ?_⟩
      fin_cases j
      simp [Int.natAbs_of_nonneg hpos.le]
    · have hneg : v 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv0
      refine ⟨-1, -1, (v 0).natAbs, by simp, by simp, Int.natAbs_pos.mpr hv0, funext fun j => ?_⟩
      fin_cases j
      simp [Matrix.neg_mulVec, Int.ofNat_natAbs_of_nonpos hneg.le]
  | d' + 1, v, hv => by
    by_cases hv' : (fun j : Fin (d' + 1) => v j.succ) = 0
    · have hv0 : v 0 ≠ 0 := fun h0 =>
        hv (funext fun j => Fin.cases h0 (fun j' => congrFun hv' j') j)
      obtain ⟨U, hU2, hUv⟩ := unimodular_swap_zero_last v (fun j => congrFun hv' j)
      exact ⟨U, U, (v 0).natAbs, hU2, hU2, Int.natAbs_pos.mpr hv0, hUv⟩
    · -- Reduce the tail inductively, lift to `Fin (d' + 2)`, then clear coordinate `0` via Bézout.
      obtain ⟨U', Uinv', g', hU'inv, hUinv'U, hg'pos, hU'v⟩ :=
        exists_unimodular_vec_to_last (fun j : Fin (d' + 1) => v j.succ) hv'
      let B := liftMatrix U'
      let Binv := liftMatrix Uinv'
      have hBBinv : B * Binv = 1 := by rw [liftMatrix_mul, hU'inv, liftMatrix_one]
      have hBinvB : Binv * B = 1 := by rw [liftMatrix_mul, hUinv'U, liftMatrix_one]
      let L := Fin.last (d' + 1)
      have hBv : B.mulVec v = fun j : Fin (d' + 2) =>
          if j = 0 then v 0 else if j = L then (g' : ℤ) else 0 := by
        funext j
        simp only [Matrix.mulVec, dotProduct, B, liftMatrix, Matrix.of_apply]
        rw [Fin.sum_univ_succ]
        refine Fin.cases (by simp) (fun j' => ?_) j
        have hlast_eq : (j'.succ = L) ↔ (j' = Fin.last d') := by
          constructor
          · intro h
            apply Fin.ext
            have hv := congrArg Fin.val h
            simp only [L, Fin.val_succ, Fin.val_last] at hv ⊢
            omega
          · intro h
            subst h
            exact Fin.ext (by simp [L])
        have h1 : ∑ k : Fin (d' + 1), U' j' k * v k.succ =
            (U'.mulVec fun k => v k.succ) j' := rfl
        simp only [Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add]
        rw [h1, hU'v]
        simp [Fin.succ_ne_zero, hlast_eq]
      obtain ⟨E, Einv, g, hEEinv, hEinvE, hg_pos, hEv⟩ :=
        unimodular_bezout_zero_last (d' := d') (v 0) hg'pos
      refine ⟨E * B, Binv * Einv, g, ?_, ?_, hg_pos, ?_⟩
      · calc (E * B) * (Binv * Einv) = E * (B * Binv) * Einv := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hBBinv, Matrix.mul_one, hEEinv]
      · calc (Binv * Einv) * (E * B) = Binv * (Einv * E) * B := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hEinvE, Matrix.mul_one, hBinvB]
      · rw [← Matrix.mulVec_mulVec, hBv]
        exact hEv

end UnimodularAction

end Cslib.Combinatorics.OrderedFieldConvexity
